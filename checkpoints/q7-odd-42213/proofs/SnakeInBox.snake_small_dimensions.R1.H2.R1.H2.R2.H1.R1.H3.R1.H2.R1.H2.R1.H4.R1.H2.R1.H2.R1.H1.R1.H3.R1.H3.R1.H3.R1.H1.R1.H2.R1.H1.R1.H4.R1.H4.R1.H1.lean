import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2719865 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 10994736881380318609442) (lf 139653412798566) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 15503843527) (lf 16175145191)) (node (node (lf 25840603766799) (lf 3449251) (lf 25840603766799) (lf 25840603766799)) (lf 132503030800529) (lf 16040845519) (lf 62129856946225)) (node (node (lf 10404369013426366930962) (lf 123155906297886) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 9224227824150620029082) (lf 6241869907) (lf 974935)) (node (node (lf 15101075617) (lf 105565330604086) (lf 15101075617) (lf 15101075617)) (lf 140200686117039) (lf 1843297) (lf 141304358904033))) (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (lf 7315365933) (lf 114362498449544) (lf 1941613)) (node (node (lf 7674638256168252850312) (lf 3441023) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 132506252353743) (lf 9445818464106941382832)) (node (node (lf 51131384602653) (lf 548899) (lf 51131384602653) (lf 51131384602653)) (lf 68723570810909) (lf 12839366271999406604316) (lf 2056315)) (node (node (lf 10773348923200854310916) (lf 125357211287616) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 35738356228145) (lf 1153045214564941984) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3490145) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 1925339) (lf 139104127590605)) (node (node (lf 30238650327047) (lf 125353990062096) (lf 30238650327047) (lf 30238650327047)) (lf 1098981675319574692) (lf 1728659) (lf 2023669)) (node (node (lf 122608365609119) (lf 16107462768) (lf 122608365609119) (lf 122608365609119)) (lf 139100905971885) (lf 1826911) (lf 14020088513050675216444)) (node (node (lf 10846928735012479320070) (lf 1925187) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 141300197630113) (lf 130307766132933) (lf 3408159))) (node (node (node (lf 1122437) (lf 3342701) (lf 1122437) (lf 1122437)) (lf 35737416622097) (lf 14832738445) (lf 110621361578709332567638062)) (node (node (lf 100615985488007) (lf 123155772080156) (lf 100615985488007) (lf 100615985488007)) (lf 9076653868811560468630) (lf 52232641470535) (lf 2007157)) (node (node (lf 53330676293661) (lf 16107503728) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956063) (lf 123710025162959) (lf 2089087)) (node (node (lf 97318121824421) (lf 125359358771296) (lf 97318121824421) (lf 97318121824421)) (lf 1459208065340948484) (lf 128108608413863) (lf 3375413)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1925293) (lf 17046683755) (lf 1925293) (lf 1925293)) (lf 15503777927) (lf 132506789388457)) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (lf 8855301943827497320592) (lf 1712209) (lf 62129722499121)) (node (node (lf 120407060603027) (lf 15771877406) (lf 120407060603027) (lf 120407060603027)) (lf 68723839311931) (lf 14832853203) (lf 8523800631)) (node (node (lf 303139) (lf 123157516910646) (lf 303139) (lf 303139)) (lf 140200551866527) (lf 12986944728738600452128) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 15906250925) (lf 127557309071496) (lf 68727060930637)) (node (node (lf 82814444134824463330082835) (lf 85771570872336) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661834773) (lf 14027432081) (lf 958515)) (node (node (lf 121508719763613) (lf 14362001443) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187741) (lf 16980353243) (lf 8523833435)) (node (node (lf 99517145063557) (lf 131954281152576) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779568160) (lf 6913040483) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3391845) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 7315529805) (lf 8855504637150434525356)) (node (node (lf 10671546515) (lf 138548129792016) (lf 10671546515) (lf 10671546515)) (lf 93694038668630720082395158) (lf 16443482309) (lf 2007219)) (node (node (lf 7010483411371519295630) (lf 17046986878) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 9298023808194401697964) (lf 53332690001951) (lf 139105067180221)) (node (node (lf 127005338443943) (lf 16912449603) (lf 127005338443943) (lf 127005338443943)) (lf 1153027620231053472) (lf 8707908163813707907236) (lf 3227941))) (node (node (node (lf 11342585993) (lf 3342703) (lf 11342585993) (lf 11342585993)) (lf 62125695672337) (lf 5436465223) (lf 140203907735759)) (node (node (lf 7896026205551422750854) (lf 131951865233436) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4362543157) (lf 135804653068439) (lf 8389566565)) (node (node (lf 10805829777) (lf 105565196386356) (lf 10805829777) (lf 10805829777)) (lf 34638307647519) (lf 123710025097375) (lf 14093884496544902398014)) (node (node (lf 128104984289447) (lf 131956428636256) (lf 128104984289447) (lf 128104984289447)) (lf 1876165) (lf 8781695141208057757862) (lf 3522869)))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 1597573) (lf 1597573)) (node (lf 1532067) (lf 139654889193596) (lf 1532067) (lf 1532067)) (lf 127008023044231) (lf 893035)) (node (node (lf 927828394321764486) (lf 3416479) (lf 927828394321764486) (lf 927828394321764486)) (lf 3557187603) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 981871590655615122) (lf 1376291) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738221977645) (lf 14967070875) (lf 17114783975)) (node (node (lf 1351843) (lf 15772074038) (lf 1351843) (lf 1351843)) (lf 140200551768223) (lf 123710025113761) (lf 1157564759124345024))) (node (node (node (lf 13221601413) (lf 3227993) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 1695949) (lf 110016382146554406048989228)) (node (node (lf 14161240211) (lf 11275468816) (lf 14161240211) (lf 14161240211)) (lf 93091568025198314593337364) (lf 15101206673) (lf 974899)) (node (node (lf 990895282853224588) (lf 15301640227) (lf 990895282853224588) (lf 990895282853224588)) (lf 139100906021021) (lf 15101304989) (lf 16980598971)) (node (node (lf 125906229436549) (lf 14362894422) (lf 125906229436549) (lf 125906229436549)) (lf 106115691421873) (lf 59930430971941) (lf 3293455))) (node (node (node (lf 9731907719) (lf 3359079) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 7315628109) (lf 69826572574823)) (node (node (lf 12282224791) (lf 10940022812) (lf 12282224791) (lf 12282224791)) (lf 93696104730989123407757334) (lf 16376283332) (lf 2023603)) (node (node (lf 18144022470673) (lf 1376323) (lf 18144022470673) (lf 18144022470673)) (lf 35738356244535) (lf 69825364451415) (lf 139104664395965)) (node (node (lf 100617059360903) (lf 123159664394326) (lf 100617059360903) (lf 100617059360903)) (lf 581699) (lf 1892455) (lf 3162411))) (node (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (lf 97318524493969) (lf 7449731143) (lf 140203773452463)) (node (node (lf 1310870) (lf 10940039198) (lf 1310870) (lf 1310870)) (lf 94905178124558541550665754) (lf 1108007568553951382) (lf 2072821)) (node (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 96114251527134608856825886) (lf 140202699612319) (lf 9445881521099734106302)) (node (node (lf 128104984289417) (lf 15772450916) (lf 128104984289417) (lf 128104984289417)) (lf 13758931077) (lf 1908841) (lf 3506487)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (lf 3288703013) (lf 13356277897) (lf 1941739)) (node (node (lf 6493974569610265067656) (lf 3539325) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 12396644407632502292496) (lf 9445818464107210014928)) (node (node (lf 33537051025429) (lf 12214255651) (lf 33537051025429) (lf 33537051025429)) (lf 68723839311917) (lf 1810525) (lf 16577781943)) (node (node (lf 1351717) (lf 12885450816) (lf 1351717) (lf 1351717)) (lf 9371806279240076607646) (lf 141302345474209) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3318163) (lf 2617434119) (lf 2617434119)) (lf 3288719399) (lf 1695939) (lf 132507057823917)) (node (node (lf 1243008891726479364) (lf 9664225296) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103366241173668) (lf 1728595) (lf 811091)) (node (node (lf 86441664369572614550765582) (lf 1925155) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 106115557073053) (lf 16980353229) (lf 68727732019293)) (node (node (lf 8412526040113556504708) (lf 15302418532) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744801) (lf 107598382910851810972958756) (lf 3195157))) (node (node (node (lf 11342520455) (lf 3506535) (lf 11342520455) (lf 11342520455)) (lf 16040583343) (lf 14832738501) (lf 69826572574767)) (node (node (lf 14429905047) (lf 105563585773596) (lf 14429905047) (lf 14429905047)) (lf 1107989974220161190) (lf 5839151175) (lf 1859795)) (node (node (lf 53328528793617) (lf 15302197348) (lf 53328528793617) (lf 53328528793617)) (lf 35738356211743) (lf 105785658228184424664121374) (lf 9445872513900345000124)) (node (node (lf 6715398561535624495238) (lf 15772336214) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630403) (lf 108203214755541699262988326) (lf 3326251))) (node (node (node (lf 918828891648401540) (lf 3252619) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833321) (lf 16040730831) (lf 8855513644349823500462)) (node (node (lf 1269787) (lf 105563719991326) (lf 1269787) (lf 1269787)) (lf 16845873339) (lf 794711) (lf 2007221)) (node (node (lf 123705863938193) (lf 15772057652) (lf 123705863938193) (lf 123705863938193)) (lf 106115691372719) (lf 140202699514015) (lf 9408965512754617893054)) (node (node (lf 1044928033423917192) (lf 15435915366) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 56630151012359) (lf 7584161893) (lf 3211583))))) (node (node (node (node (node (lf 286725) (lf 3522881) (lf 286725) (lf 286725)) (node (lf 1433773) (lf 16108052592) (lf 1433773) (lf 1433773)) (lf 13893165191) (lf 132506789404841)) (node (node (lf 43432789811215) (lf 3473785) (lf 43432789811215) (lf 43432789811215)) (lf 7084346957107568115856) (lf 14966972559) (lf 62129856913489)) (node (node (lf 87421711769747) (lf 125354929586206) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 8255152219) (lf 974903)) (node (node (lf 123708011454609) (lf 12214362166) (lf 123708011454609) (lf 123708011454609)) (lf 140200686117023) (lf 6510338141) (lf 141304358904001))) (node (node (node (lf 4630618117) (lf 3277139) (lf 4630618117) (lf 4630618117)) (lf 11879686309) (lf 1044949476048404616) (lf 68727060930661)) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 123709085573265) (lf 9445818463007429755056)) (node (node (lf 85837127663781805736280084) (lf 1597475) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570745373) (lf 15101305051) (lf 8523849851)) (node (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (lf 35738222010417) (lf 1153045214564843680) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (lf 3154436111) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 47832447049751) (lf 126453501706256) (lf 47832447049751) (lf 47832447049751)) (lf 134153036538020) (lf 14698602707) (lf 2056437)) (node (node (lf 105014031999119) (lf 16912449571) (lf 105014031999119) (lf 105014031999119)) (lf 139100905971869) (lf 69825498701915) (lf 14020088513050138345532)) (node (node (lf 10847144907794593103878) (lf 1925315) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 869299194305052832) (lf 130307497435301) (lf 3490079))) (node (node (node (lf 11342520453) (lf 3211631) (lf 11342520453) (lf 11342520453)) (lf 62126769446959) (lf 15906480269) (lf 140203907735783)) (node (node (lf 118208171532423) (lf 125354795368476) (lf 118208171532423) (lf 118208171532423)) (lf 35737953558581) (lf 103367511432038389123694614) (lf 1024117)) (node (node (lf 53330676293649) (lf 16912810108) (lf 53330676293649) (lf 53330676293649)) (lf 34638576148511) (lf 140202833862871) (lf 69826438225983)) (node (node (lf 92919941079177) (lf 126458870415456) (lf 92919941079177) (lf 92919941079177)) (lf 1679557) (lf 131407143297191) (lf 3391797)))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1106053) (lf 1106053)) (node (lf 1433763) (lf 17047576702) (lf 1433763) (lf 1433763)) (lf 127008023109831) (lf 15638241449)) (node (node (lf 113810124955783) (lf 3219847) (lf 113810124955783) (lf 113810124955783)) (lf 1466419) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 120409073885339) (lf 131951999451166) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504349) (lf 16846135515) (lf 7986798679)) (node (node (lf 319523) (lf 125356540198966) (lf 319523) (lf 319523)) (lf 105015642808479) (lf 141302345490653) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3539287) (lf 9463472261) (lf 9463472261)) (lf 12684992677) (lf 630851) (lf 68727060930605)) (node (node (lf 10403111059) (lf 86871082516496) (lf 10403111059) (lf 10403111059)) (lf 33538930286629) (lf 132506252353741) (lf 1007735)) (node (node (lf 990879889489084556) (lf 14362632278) (lf 990879889489084556) (lf 990879889489084556)) (lf 139101174472891) (lf 14832853149) (lf 8523833403)) (node (node (lf 125906229469349) (lf 138551351017536) (lf 125906229469349) (lf 125906229469349)) (lf 11806208975238779502624) (lf 15504023779) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3424613) (lf 13355901063) (lf 13355901063)) (lf 91277957943850287122137102) (lf 6241755205) (lf 9298240007368015970476)) (node (node (lf 12282159251) (lf 139647641436176) (lf 12282159251) (lf 12282159251)) (lf 93696104730989123407855654) (lf 134155184259268) (lf 2056439)) (node (node (lf 8191075032088930599054) (lf 12080971828) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 9298023808194401632412) (lf 69825498701903) (lf 141304224653501)) (node (node (lf 100616656707719) (lf 16913031292) (lf 100616656707719) (lf 100616656707719)) (lf 1153027620096835744) (lf 9003056068993060733092) (lf 3211559))) (node (node (node (lf 1384585) (lf 3375473) (lf 1384585) (lf 1384585)) (lf 62126769446929) (lf 6376005711) (lf 140203907735727)) (node (node (lf 10805764233) (lf 138548935098396) (lf 10805764233) (lf 10805764233)) (lf 1531963) (lf 135804116066455) (lf 8389566517)) (node (node (lf 12953329823) (lf 12080144436) (lf 12953329823) (lf 12953329823)) (lf 69823216672815) (lf 140202833862815) (lf 14093884496544365527102)) (node (node (lf 97318121808009) (lf 138553498501216) (lf 97318121808009) (lf 97318121808009)) (lf 1613957) (lf 9076843046387410583718) (lf 3359031)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (lf 1925307) (lf 8486466157489704943750) (lf 909419)) (node (node (lf 927837190414786694) (lf 3441021) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959873587) (lf 53331750395921) (lf 132507192107217)) (node (node (lf 981886983952629915) (lf 1376419) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738221977629) (lf 14698569883) (lf 17114783959)) (node (node (lf 1368227) (lf 131953610063926) (lf 1368227) (lf 1368227)) (lf 7084410014100092207262) (lf 141302345490593) (lf 1157564759124213952))) (node (node (node (lf 13221798021) (lf 3178845) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 1679555) (lf 110016824881924623630434348)) (node (node (lf 945853788618670227) (lf 98965710602256) (lf 945853788618670227) (lf 945853788618670227)) (lf 93091568007182266614972436) (lf 16174948497) (lf 1007715)) (node (node (lf 1302559) (lf 15302156388) (lf 1302559) (lf 1302559)) (lf 106115557138605) (lf 139103322218701) (lf 17114816731)) (node (node (lf 6641602578041397330052) (lf 15033172035) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691421857) (lf 59930162274341) (lf 3522833))) (node (node (node (lf 9731907719) (lf 3408231) (lf 9731907719) (lf 9731907719)) (lf 12819226791) (lf 14027432133) (lf 62129856897103)) (node (node (lf 14429708439) (lf 11275567132) (lf 14429708439) (lf 14429708439)) (lf 105015642841239) (lf 134155184259268) (lf 2056419)) (node (node (lf 35736342749213) (lf 1597608) (lf 35736342749213) (lf 35736342749213)) (lf 35738356244511) (lf 69825364418639) (lf 139104127525053)) (node (node (lf 127005875364007) (lf 125358687682646) (lf 127005875364007) (lf 127005875364007)) (lf 680003) (lf 61029942616103) (lf 3195179))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 7449862223) (lf 131407143362735)) (node (node (lf 1228936) (lf 11275583518) (lf 1228936) (lf 1228936)) (lf 12819341499) (lf 1108003719927611542) (lf 16980549813)) (node (node (lf 10805813393) (lf 125356405981236) (lf 10805813393) (lf 10805813393)) (lf 106115691405495) (lf 140202699579599) (lf 9445881521099733975230)) (node (node (lf 792726454291169416) (lf 131956697071716) (lf 792726454291169416) (lf 792726454291169416)) (lf 15369543813) (lf 62129454243941) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (lf 4094042157) (lf 15637995657) (lf 1958123)) (node (node (lf 7674566190327676371080) (lf 3359103) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 15101206735) (lf 9445818464107210014896)) (node (node (lf 51129237069845) (lf 12215148598) (lf 51129237069845) (lf 51129237069845)) (lf 68723839311901) (lf 68725718605853) (lf 16577650871)) (node (node (lf 55528894341157) (lf 13087801408) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 141302345375905) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3375457) (lf 4764917767) (lf 4764917767)) (lf 4228259887) (lf 1794255) (lf 139104396091597)) (node (node (lf 1237015) (lf 13087408144) (lf 1237015) (lf 1237015)) (lf 1098981675319574692) (lf 12470404365078690807826) (lf 811059)) (node (node (lf 88521357582479) (lf 1335403) (lf 88521357582479) (lf 88521357582479)) (lf 139101174472877) (lf 14832738461) (lf 68727329366109)) (node (node (lf 1368103) (lf 15435874371) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 107598678058756990325784612) (lf 3277079))) (node (node (node (lf 9731907717) (lf 3539303) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 15906480325) (lf 69826438291535)) (node (node (lf 100615985488019) (lf 10469531676) (lf 100615985488019) (lf 100615985488019)) (lf 1107989974220161174) (lf 6376054855) (lf 1859763)) (node (node (lf 53330676293663) (lf 15436415078) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956087) (lf 123710025195735) (lf 9445872513899808129212)) (node (node (lf 8486322024707362447522) (lf 131955757547606) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1728707) (lf 108203214782563297027211302) (lf 3457327))) (node (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607917) (lf 14027448463) (lf 9372026984762365821102)) (node (node (lf 17044376608787) (lf 10603749406) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 23086235734) (lf 2023543)) (node (node (lf 123708011454621) (lf 131953475846196) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 8265145767599913156766) (lf 141304359002353)) (node (node (lf 1044931881915957384) (lf 15772467302) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 56630687883271) (lf 132506789404901) (lf 3375425))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 286727) (lf 286727)) (node (lf 1417379) (lf 16912449643) (lf 1417379) (lf 1417379)) (lf 15503909063) (lf 15638257833)) (node (node (lf 9961593105864873598982) (lf 3506553) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 8855301943827497320616) (lf 16040714383) (lf 62129856913457)) (node (node (lf 102815008792731) (lf 126454441230366) (lf 102815008792731) (lf 102815008792731)) (lf 35738222026805) (lf 6376087635) (lf 8523800679)) (node (node (lf 8265006124671624773776) (lf 13087719478) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309471) (lf 6510338081) (lf 141304358772929))) (node (node (node (lf 2483200005) (lf 3424599) (lf 2483200005) (lf 2483200005)) (lf 12685025453) (lf 127556637982856) (lf 62129722662989)) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (lf 33538930286643) (lf 15101206733) (lf 974965)) (node (node (lf 85837127663781805736230924) (lf 1335363) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 95507501207548606221221916) (lf 139103322218715) (lf 8389615707)) (node (node (lf 95119098552453) (lf 12885778496) (lf 95119098552453) (lf 95119098552453)) (lf 96716463925156082222497824) (lf 1153045214430625952) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3539297) (lf 10134610055) (lf 10134610055)) (lf 7449468967) (lf 5436448837) (lf 130307497500845)) (node (node (lf 47832446984199) (lf 15771762704) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 14430134419) (lf 2007267)) (node (node (lf 122606218043535) (lf 16912769148) (lf 122606218043535) (lf 122606218043535)) (lf 139100905906333) (lf 53332690034719) (lf 14020088509751603462204)) (node (node (lf 100617059377319) (lf 16107044931) (lf 100617059377319) (lf 100617059377319)) (lf 1153027620231151792) (lf 9003074085041039229124) (lf 3522847))) (node (node (node (lf 11342585993) (lf 3244399) (lf 11342585993) (lf 11342585993)) (lf 35737416605713) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 118209782210711) (lf 126454307012636) (lf 118209782210711) (lf 118209782210711)) (lf 3825655861) (lf 135804653068487) (lf 958565)) (node (node (lf 10805829789) (lf 17047027838) (lf 10805829789) (lf 10805829789)) (lf 69823216705591) (lf 123710025162911) (lf 14093884496544902529118)) (node (node (lf 128104447402149) (lf 15033262176) (lf 128104447402149) (lf 128104447402149)) (lf 15369609413) (lf 9076870068535266394310) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1204357) (lf 1204357)) (node (lf 1532079) (lf 138554572243056) (lf 1532079) (lf 1532079)) (lf 118211393151111) (lf 16175145129)) (node (node (lf 113811198828687) (lf 3375485) (lf 113811198828687) (lf 113811198828687)) (lf 3691421747) (lf 53331750412305) (lf 13577312605488510992432)) (node (node (lf 120407194820755) (lf 138549069316126) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 14832853147) (lf 7986798647)) (node (node (lf 417827) (lf 126456051843126) (lf 417827) (lf 417827)) (lf 140200551833775) (lf 123710025212065) (lf 141303419248833))) (node (node (node (lf 11074084997) (lf 3178841) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 647235) (lf 68726792429645)) (node (node (lf 12013723795) (lf 9663963152) (lf 12013723795) (lf 12013723795)) (lf 31339638464533) (lf 123709085556881) (lf 974947)) (node (node (lf 990895282853224602) (lf 15033172003) (lf 990895282853224602) (lf 990895282853224602)) (lf 103916399665309) (lf 15101305037) (lf 17114833147)) (node (node (lf 125905424130181) (lf 139650862661696) (lf 125905424130181) (lf 125905424130181)) (lf 11806208975238511067168) (lf 8634112179769926238370) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3457381) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 7315497029) (lf 9298226494919463764140)) (node (node (lf 14429642899) (lf 86871887822876) (lf 14429642899) (lf 14429642899)) (lf 93696104730989123407855638) (lf 14765670596) (lf 2023651)) (node (node (lf 8191210140627843072142) (lf 12215189558) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 9298010295745849426076) (lf 53332689936415) (lf 141304224522429)) (node (node (lf 127005875314855) (lf 17046683715) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 9003074083391570215076) (lf 3227943))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (lf 11216124826914795126800) (lf 7449747535) (lf 132507191861423)) (node (node (lf 10738647176) (lf 139648446742556) (lf 10738647176) (lf 10738647176)) (lf 4228358203) (lf 1108007568553951430) (lf 7852564533)) (node (node (lf 15100813471) (lf 13087703092) (lf 15100813471) (lf 15100813471)) (lf 69823216672799) (lf 140202699612375) (lf 14093884494345342271550)) (node (node (lf 128104984289445) (lf 139653010145376) (lf 128104984289445) (lf 128104984289445)) (lf 15369543813) (lf 9076870068535266164902) (lf 3408183)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (lf 1053944579064430754) (lf 14027382981) (lf 876643)) (node (node (lf 927837191354310790) (lf 3473789) (lf 927837191354310790) (lf 927837191354310790)) (lf 3691405331) (lf 62127843418129) (lf 141303419363537)) (node (node (lf 981886983818403986) (lf 12080021539) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723839311925) (lf 16846119067) (lf 17114783927)) (node (node (lf 1466531) (lf 138550679928886) (lf 1466531) (lf 1466531)) (lf 9371810785588751548590) (lf 141302345474257) (lf 1157564758318907584))) (node (node (node (lf 882795696314450053) (lf 3244381) (lf 882795696314450053) (lf 882795696314450053)) (lf 8707709976289488437388) (lf 1794253) (lf 139104396091621)) (node (node (lf 29139004465171) (lf 100065222246416) (lf 29139004465171) (lf 29139004465171)) (lf 93091568025196665124454420) (lf 132506252353681) (lf 1007699)) (node (node (lf 86441664369572614550798358) (lf 15435874339) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138589) (lf 123709890863261) (lf 17114816699)) (node (node (lf 8412490009117514285188) (lf 15033983072) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691323553) (lf 107598678076773038304280644) (lf 3522835))) (node (node (node (lf 11342520455) (lf 3424615) (lf 11342520455) (lf 11342520455)) (lf 11745419407) (lf 14832771277) (lf 62129856897071)) (node (node (lf 12282159239) (lf 98966515908636) (lf 12282159239) (lf 12282159239)) (lf 105015642742935) (lf 16376365252) (lf 2056403)) (node (node (lf 53328528793629) (lf 14362673238) (lf 53328528793629) (lf 53328528793629)) (lf 69823350956091) (lf 69825364418591) (lf 9445872513900345131228)) (node (node (lf 127005338427527) (lf 126458199326806) (lf 127005338427527) (lf 127005338427527)) (lf 811075) (lf 108203214782563847118798918) (lf 3244331))) (node (node (node (lf 112711552966797) (lf 3359091) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607919) (lf 14027448519) (lf 140203773255855)) (node (node (lf 10738647176) (lf 98966650126366) (lf 10738647176) (lf 10738647176)) (lf 12685107379) (lf 1108007568553853078) (lf 2007269)) (node (node (lf 12953329821) (lf 126455917625396) (lf 12953329821) (lf 12953329821)) (lf 106115691405471) (lf 122609976598687) (lf 9445881521099197104318)) (node (node (lf 1044931881915957412) (lf 138553766936676) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1630279) (lf 7047274597) (lf 3522875)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315267629) (lf 15637979273) (lf 1925347)) (node (node (lf 7674638247921714299016) (lf 3383707) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 16174948559) (lf 8892402629997261095088)) (node (node (lf 51131384569883) (lf 12885426211) (lf 51131384569883) (lf 51131384569883)) (lf 33538661785629) (lf 68725987057693) (lf 860217)) (node (node (lf 55528894275589) (lf 117660629778496) (lf 55528894275589) (lf 55528894275589)) (lf 35738356260921) (lf 1153045214564942032) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3408225) (lf 4765048839) (lf 4765048839)) (lf 3288719375) (lf 1925327) (lf 139104396091565)) (node (node (lf 30238650327059) (lf 117657408552976) (lf 30238650327059) (lf 30238650327059)) (lf 134153036538034) (lf 1761491) (lf 679987)) (node (node (lf 105014166282391) (lf 1925283) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472861) (lf 16980353181) (lf 14020088513050675347548)) (node (node (lf 56628540203047) (lf 15436636262) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728433) (lf 107598678076771388835266596) (lf 3244315))) (node (node (node (lf 9731907717) (lf 3178861) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715618958) (lf 13758931085) (lf 69826438291503)) (node (node (lf 118208171532435) (lf 13087506460) (lf 118208171532435) (lf 118208171532435)) (lf 1107986125593821334) (lf 6376054807) (lf 1728691)) (node (node (lf 35736342732817) (lf 1376363) (lf 35736342732817) (lf 35736342732817)) (lf 35738356146207) (lf 140202833862875) (lf 9335178535360133824700)) (node (node (lf 8486285992611741450374) (lf 138552827412566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1859779) (lf 131407277777095) (lf 3178801))) (node (node (node (lf 918828892453707908) (lf 3408249) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751733905) (lf 14966972615) (lf 9372022478413690945710)) (node (node (lf 32437673631771) (lf 13087522846) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 1794139) (lf 1040503)) (node (node (lf 12953329809) (lf 138550545711156) (lf 12953329809) (lf 12953329809)) (lf 140200686117047) (lf 9371954918371161129118) (lf 141304359002337)) (node (node (lf 1044931881915941000) (lf 131956831289446) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 12027664488512300269574) (lf 15638257893) (lf 3408193))))) (node (node (node (node (node (lf 286739) (lf 3178821) (lf 286739) (lf 286739)) (node (lf 1532077) (lf 16913358972) (lf 1532077) (lf 1532077)) (lf 14430036103) (lf 16175145189)) (node (node (lf 87420906365063) (lf 3539321) (lf 87420906365063) (lf 87420906365063)) (lf 8855234388183685070992) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 120407194837147) (lf 10604077086) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026781) (lf 14967087323) (lf 8523800663)) (node (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 140200551866551) (lf 6510321697) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3473751) (lf 4630683653) (lf 4630683653)) (lf 11879686285) (lf 127557309087880) (lf 62129722662957)) (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (lf 31339638579237) (lf 16174948557) (lf 1007733)) (node (node (lf 121506840682651) (lf 1597603) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187765) (lf 123709890977949) (lf 8389615675)) (node (node (lf 125905692598437) (lf 15772155968) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779568176) (lf 1859683) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3375461) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 6241787981) (lf 139104127393965)) (node (node (lf 10256777031044682629126) (lf 131951059927056) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638441930791) (lf 14698569875) (lf 2007251)) (node (node (lf 122608365592727) (lf 17046683683) (lf 122608365592727) (lf 122608365592727)) (lf 7084401006900703232156) (lf 69825498701911) (lf 141304224768221)) (node (node (lf 96218610196615) (lf 16107724912) (lf 96218610196615) (lf 96218610196615)) (lf 1153027620231151776) (lf 9003074085041039229092) (lf 3178789))) (node (node (node (lf 1187977) (lf 3285391) (lf 1187977) (lf 1187977)) (lf 62126769446957) (lf 1695823) (lf 132507192058031)) (node (node (lf 118209782145159) (lf 15771861020) (lf 118209782145159) (lf 118209782145159)) (lf 4362543159) (lf 122609976533143) (lf 958517)) (node (node (lf 123705863954589) (lf 100067638165556) (lf 123705863954589) (lf 123705863954589)) (lf 69823216705567) (lf 140202833862863) (lf 14093884496544902529086)) (node (node (lf 97318121824393) (lf 15772418144) (lf 97318121824393) (lf 97318121824393)) (lf 13758931077) (lf 9076870068535266394278) (lf 3473717)))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1335429) (lf 1335429)) (node (lf 1925295) (lf 139654083887216) (lf 1925295) (lf 1925295)) (lf 127007486173319) (lf 1925227)) (node (node (lf 783713206245908614) (lf 3391869) (lf 783713206245908614) (lf 783713206245908614)) (lf 3959857203) (lf 62127843434513) (lf 13577312605488242360368)) (node (node (lf 837756402579759250) (lf 139648580960286) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 14967070931) (lf 7986667575)) (node (node (lf 811043) (lf 12214689846) (lf 811043) (lf 811043)) (lf 140200551833759) (lf 141302345490641) (lf 1157564759124345056))) (node (node (node (lf 13221568645) (lf 3211609) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 12175328519692063703106) (lf 68726792429613)) (node (node (lf 14161207443) (lf 10939924496) (lf 14161207443) (lf 14161207443)) (lf 93091568025198314593337380) (lf 16175079633) (lf 974931)) (node (node (lf 990895282651873420) (lf 15033720928) (lf 990895282651873420) (lf 990895282651873420)) (lf 139100906021045) (lf 16980386013) (lf 16980599003)) (node (node (lf 125905692565637) (lf 14362001475) (lf 125905692565637) (lf 125905692565637)) (lf 11806208974138999439392) (lf 59930162520101) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 3539301) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 5167947789) (lf 1957999)) (node (node (lf 10671546503) (lf 10469269532) (lf 10671546503) (lf 10671546503)) (lf 93696104703966975552176150) (lf 16376365266) (lf 2023635)) (node (node (lf 1318945) (lf 12886278208) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 69825498701855) (lf 139104664527037)) (node (node (lf 127004935774343) (lf 17047249022) (lf 127004935774343) (lf 127004935774343)) (lf 565315) (lf 9003074085041038983332) (lf 3309863))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783081) (lf 6375989319) (lf 140203773452495)) (node (node (lf 10738647176) (lf 10603487262) (lf 10738647176) (lf 10738647176)) (lf 4094124083) (lf 999917328870719638) (lf 16980549861)) (node (node (lf 123705863954577) (lf 117659824472116) (lf 123705863954577) (lf 123705863954577)) (lf 69823216607263) (lf 122610245099679) (lf 9445881521099734106334)) (node (node (lf 128104447385737) (lf 126459138850916) (lf 128104447385737) (lf 128104447385737)) (lf 15369609413) (lf 9076870067985174806694) (lf 3424567)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 15637995717) (lf 1007723)) (node (node (lf 82208726765350394861289480) (lf 3506557) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12282405043) (lf 62128917192721) (lf 141303419314353)) (node (node (lf 1286173) (lf 12080930868) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 9224371956933029675162) (lf 16577781975)) (node (node (lf 1859747) (lf 139650191573046) (lf 1859747) (lf 1859747)) (lf 9371810785588751483038) (lf 123709890896033) (lf 1157563658807279808))) (node (node (node (lf 1105927) (lf 3211615) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 1925325) (lf 132507057823949)) (node (node (lf 29139004465157) (lf 105562780467216) (lf 29139004465157) (lf 29139004465157)) (lf 134702859460773) (lf 8855446076609906966672) (lf 1007667)) (node (node (lf 86441664369572614550798350) (lf 15436374118) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139101174472885) (lf 139103322218653) (lf 2072701)) (node (node (lf 8412526037914533249156) (lf 15301640259) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744817) (lf 107598678076773038304280612) (lf 3178773))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (lf 16040452263) (lf 15906513101) (lf 69826572574799)) (node (node (lf 14429642887) (lf 100066027552796) (lf 14429642887) (lf 14429642887)) (lf 855784546461073558) (lf 1761367) (lf 2056371)) (node (node (lf 35736342749201) (lf 15033761888) (lf 35736342749201) (lf 35736342749201)) (lf 35738356211759) (lf 69825364353055) (lf 9445872513900345131196)) (node (node (lf 127005875298439) (lf 14362173526) (lf 127005875298439) (lf 127005875298439)) (lf 1614019) (lf 108203214782563847118798886) (lf 3309867))) (node (node (node (lf 918820095555379332) (lf 3391859) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766697) (lf 14966989007) (lf 9372026984762366017742)) (node (node (lf 1310856) (lf 100066161770526) (lf 1310856) (lf 1310856)) (lf 12685107355) (lf 9076798001593970114710) (lf 16443547829)) (node (node (lf 15100813469) (lf 12080472116) (lf 15100813469) (lf 15100813469)) (lf 140200686117051) (lf 140202699579551) (lf 9445881518900173848766)) (node (node (lf 8560081976655523119240) (lf 139653278580836) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687948871) (lf 7584161895) (lf 3178813)))) (node (node (node (node (lf 1089541) (lf 3342673) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 127557309087940) (lf 2056427)) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 14027448465) (lf 9445818464107209818288)) (node (node (lf 51129505521685) (lf 12886237248) (lf 51129505521685) (lf 51129505521685)) (lf 68723570810925) (lf 68725718491165) (lf 1693418338862825528)) (node (node (lf 10773132750418740527108) (lf 123158187999296) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 35738356260913) (lf 1013431976714698912) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3473761) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 1794243) (lf 132507057627309)) (node (node (lf 47832446984211) (lf 123154966773776) (lf 47832446984211) (lf 47832446984211)) (lf 134152566751396) (lf 1794259) (lf 111830139851395718072385586)) (node (node (lf 122606352326807) (lf 16107044899) (lf 122606352326807) (lf 122606352326807)) (lf 103915996946589) (lf 9298167940976811278492) (lf 14020088513050675347516)) (node (node (lf 56628540137479) (lf 876611) (lf 56628540137479) (lf 56628540137479)) (lf 141300197728417) (lf 107598678076773038304034852) (lf 3522845))) (node (node (node (lf 11342520453) (lf 3309933) (lf 11342520453) (lf 11342520453)) (lf 1450033) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (lf 1107989974220062870) (lf 5839052823) (lf 9224480056518695862450)) (node (node (lf 53328528777233) (lf 1925288) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956079) (lf 123710025195679) (lf 9445872510601273245884)) (node (node (lf 8486322024707295297670) (lf 139652339056726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1613893) (lf 131407277777063) (lf 3211569))) (node (node (node (lf 17043571204103) (lf 3424633) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607913) (lf 16040714439) (lf 1974385)) (node (node (lf 50029859676187) (lf 117658348077086) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 6376104027) (lf 974951)) (node (node (lf 15100813457) (lf 139650057355316) (lf 15100813457) (lf 15100813457)) (lf 106115691307167) (lf 9371950412022486253726) (lf 141304359002305)) (node (node (lf 385069) (lf 138553901154406) (lf 385069) (lf 385069)) (lf 14430101703) (lf 128108608659625) (lf 3440961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x54c509c3590751 0x285e173894c942b 0x28664ce84f9133d 0x286e4c384f91311) (w 0xb5e16b86d105bd 0xae615c86c90585 0x1da2161c29705b5 0x1c241b682df8e46)) (q (w 0xddc1c08214943b 0x1abc35a876886ef 0x28863c285a4943f 0x21b4424c8911091) (w 0x117622e80789447 0x1d6e3af86c30eb5 0x1d7e389857309d9 0x2872512c89d0fd5))) (q (q (w 0x22444474a278a9e 0x173a515c83d1453 0x6822e4c5c90d8a 0x243cc879b0f8e) (w 0x28b60f383c28b9f 0x28be36886db0bcd 0x1dba518c6510ecd 0xb32519c6cf0daa)) (q (w 0x28de3b48a358d6e 0x1ea43d588a10fe2 0x110a3d4c8251052 0x13323d5c5690abe) (w 0x133a266c4d50d8e 0x1bc43aa84d58daa 0x28e614682cc904b 0x1cb43aa4a3b8186)))) (q (q (q (w 0x1c4c2784a3d8de2 0x226a520c0d3147f 0x29164468a43913a 0x1c1c2aa87410ed2) (w 0x33c00e4a478e46 0x1b3c27a4a498192 0x15841ff84ef89de 0x292e1f584d089eb)) (q (w 0x1cf4526ca2910d9 0x5b407a4a4f8d16 0xdd41bf821494a3 0xdfe0b580f486eb) (w 0x21ea529c5a90ba9 0x1d6252ac89b113a 0x1ff252bc72d0efe 0x222c40a4a599122))) (q (q (w 0x6040b5890094b7 0x167252fc0f514bb 0x1cb43ac4a61895e 0x226c44e883a94c7) (w 0x1ebc43a86be94cb 0x299e3c285a090eb 0x1a3a3f2c8810fc9 0x297c4cf4a698bee)) (q (w 0x6040b688f894bf 0x1f8252fc0f514be 0xb5a535c2cb144a 0xe3c16d4a6d871e) (w 0x182c2e24a6f8e2a 0x29ce17282b294e3 0x21443d7883b0b11 0x1ebe3d787e094eb))))) (q (q (q (q (w 0x210253bc4050bd5 0x29643f148419086 0x2294420858894f3 0x29f620284f294f7) (w 0x13c253fc7230ec9 0xf8c2654a818aca 0x2a1639187669507 0x133a543c72d0ead)) (q (w 0x27c410a4a898df2 0x2a2e0c881a30356 0x1da2546c40709dd 0x22743fd4a8f86b6) (w 0x298e3be8a629523 0x2332549c5f513c1 0x22744464a9582ea 0x2a6651287fa952f))) (q (q (w 0xaf254dc1a30429 0x9dc10a4a9d8da2 0x91c12182ca953f 0x91e1f184cc8487) (w 0x1692550c27f0795 0xa345394aa3895e 0x2a9644e886a94e7 0x15042c44aa790a2)) (q (w 0x1b2436b87569553 0x2ab637887589557 0x206a511ca230d21 0x80421787d71072) (w 0x2ac614d82bc955f 0x72559c27f0789 0xe0c1e44ab5880e 0xc0c3ac4ab782d6)))) (q (q (q (w 0x8043d287d89573 0xb945358a728f4b 0x1f8c448887c8fb3 0x2aee25e84ce94d7) (w 0x1f6614687030fb1 0xb5a55ec71505b5 0xddc1e24abf8396 0xb6a560c3370346)) (q (w 0x1bcc3ac4ac3853e 0x1cc410a4ac58686 0x29062bb8a40958f 0x29962c48a651439) (w 0x133a564c16501dd 0x2b3629e8acb8de2 0x109a567c16511e5 0x852568c42508a6))) (q (q (w 0x22443f14ad38446 0x2b5e29d84cc95ab 0x14442be4ad987c6 0x2b760e282d695b7) (w 0x226a56fc3870429 0x2b861d68a919522 0x25a2571ca79075d 0x2ad2572c9710302)) (q (w 0x6044ce4ab587b2 0x9fc0fe4ae793a2 0x5dc0ba899e95d3 0x5dc0b2890095d7) (w 0x6440c981f895db 0x2bc6440887e95df 0x2bd638f8af38ffe 0x156c5464af7875a)))))) (q (q (q (q (q (w 0x5b429785a095f3 0x2bf60bb80ee95f7 0x1da257fc89d10a1 0x1b7416e4b018e52) (w 0x1cbc28b4b038d9e 0x1f5e3eb8200960b 0x2c1e0b6856b0b45 0xe62552caa51135)) (q (w 0x1d9a584c2f304a6 0x73c0fd4b0b954a 0x11fc33e4b0d8c0a 0x2c4622d8698961f) (w 0x11f428384590885 0x1d52589c5a30b4a 0x42428b4b158d92 0x68c0fe4b17898e))) (q (q (w 0x9fc1e44b1984ee 0x12413781fa9637 0x2b414c80e9042a 0x3da58ccb1915de) (w 0x23f400e4b1d82ea 0x35c06688fd91e2 0x292447f4b1f81a6 0x292658f892b1362)) (q (w 0x65448d871b05b9 0x32c00e4b218326 0x9fc0fd4b2381aa 0x2c8c4cb4b258c1a) (w 0x2a641d44b23939e 0x2ca63f28892964f 0x1d02595c8811125 0x14743a04b299652)))) (q (q (q (w 0x2cbe28586de965b 0x1d02598c06701dd 0xfcc2684b338a32 0x2cde522873e966b) (w 0xd6450a8a990591 0xea42c387409673 0x1fac44e87fb111a 0x1c8c1ad87090596)) (q (w 0x2cee1ac83a68fd7 0xea259ec35b0595 0x2c9c1654b3f8ff6 0x223a5a0c70906b6) (w 0x2d0e1d48a5994b2 0x1fcc27187ad1055 0xc5437587ea968b 0x2d1e1f485ca8fd7))) (q (q (w 0xc8428e8b29055d 0x296c4314b298dd6 0xeb252dc65f085e 0x1dba5a4c15b06c2) (w 0x22043f74b4b8e5a 0x1da416587ef9142 0x1f5443c879c969b 0x8b43254b4f8012)) (q (w 0x8525a8c5c50b96 0x1d025a9c32f0682 0xafa5aac7a7111e 0xa341574a9b9536) (w 0x2d6635985b696af 0xb2a5adc6410b89 0x2d7e1718b5d851a 0xd1410a4b618e12))))) (q (q (q (q (w 0xbec1ca43318662 0x8520a5c14d0296 0xafc15e83850456 0x1b7a1a2c2970586) (w 0x210c4144395853a 0x2d8e14e82149053 0x2d825b2c7230e79 0xd6c5a64b6186b6)) (q (w 0x2da6391874096cf 0x1c242a7836d1699 0xdcc1e34b6b8e46 0x2dbe446874096db) (w 0x2dc64c586231325 0xea25b9cb430e81 0x2dd61588a7994f2 0x1a6c23a863f0885))) (q (q (w 0x1a625bbc3d90d42 0x28ea5bcc6a10452 0x2de43264a3b8e1e 0x1cd410a4b7b8d32) (w 0x296652c873e96fb 0x1cfa5bfc25f075d 0x1e740044b818d02 0x9341e2479d8f3e)) (q (w 0x115c326479f84a6 0x21a25c1c69b0d42 0x113439e4b858f4a 0x74c5b182da970f) (w 0xa5c15d4b898326 0x1fce3d687f29717 0x1fa25c6c1c90429 0x2d3c10047ad8f5a)))) (q (q (q (w 0x2d3e310873c8fd3 0x16d23eac7d50401 0x205c2174b8f8d66 0x2e461938214902f) (w 0xcb619f832d0429 0x187c36b82f91535 0x21c64398870867f 0x1ccc2b881070a2d)) (q (w 0x2e4e11582bc9537 0x1da25cac6430b8d 0x1e640044b978d6e 0xdf43b847998f36) (w 0x2df630f8b7c8f37 0x2e6639985710ef1 0x1dc25cdc29d0601 0x1ac41644b9d8e5a))) (q (q (w 0xfcc2e542c985a2 0x2e7e1c7877885a3 0x4b2593cb2716bd 0x1adc3a04ba18206) (w 0x1e9c3f1888f0562 0x1f8e1f984cc8f4f 0x223e260829f0dbd 0xa7c5d1c1030165)) (q (w 0x16c04d4ba58982 0x2d9e3848b66974f 0x133a5d4c0650141 0x53c07b4bab8a7a) (w 0x2ebe0b280f0975b 0xaba5d8c35916bd 0x188c39e4bb394f2 0x2ede25e84f0976b))))))) (q (q (q (q (q (q (w 0x2ee6315831f0e7d 0x2e9a04cc2550131 0xbdc1a44ba780e2 0x7641c387789777) (w 0x2ef60c9820d0e6a 0x3da12ac2550125 0x9ac1d54bbf80d6 0x2f0e19088d89783)) (q (w 0xd2a5c8c3331721 0xa045d44bc58456 0x1d94552868c9753 0x2f1e1ef84cc954b) (w 0x16d25e4c4bd09a1 0x227442346ad8d5a 0x15541b08768913b 0x1a8422b869a9797))) (q (q (w 0x2c2e585868c979b 0x1d5c36b82230575 0x19443b24bcf8452 0x3f407f8aae97a3) (w 0x227644e889a81ff 0xe5a5e9c8811141 0x212a5eac203040e 0x2f6639f8bd79656)) (q (w 0xd325edc56109d9 0x13b25eec3c902f6 0x13ca5efc4c30ab6 0x2f8638d80df098a) (w 0x1c6c1be85630ee5 0xcdc5038b9097c7 0xca419c821497cb 0xce654b88508653)))) (q (q (q (w 0x16a431185d70e7e 0x13416e48518dd2 0x66415c4a978096 0x2fa623f867a97cf) (w 0x2fae32d865d155d 0x3d25f6c25303b9 0x2a5c5f64bef8082 0x36427982dd05b6)) (q (w 0x1c8c328885097db 0x3dc01682be90a3 0x2fce2aa8a1c97e3 0xf241e583790651) (w 0x8541948b6c97eb 0x2db65fa827b04ea 0x16925fac6b30ba9 0x2fe62998bf7894a))) (q (q (w 0x226a425c8811095 0x2f4c42a47af8f5e 0x25e43d588f49137 0x9ec1ba47ab92da) (w 0x215a5e9c3c70796 0x12842d1485790e6 0x2ff62b285a297f7 0x2fb45ffc0d91641)) (q (w 0x12842b085a297db 0x93406a81dc9803 0x300e16c82db0326 0x3fa602c06101ed) (w 0x2043f44c078102 0x4e407e80fb00fe 0x1cfa03fc151026a 0x155448640818c46))))) (q (q (q (q (w 0xb7207ec9dd1422 0x2132604c4f30bc2 0x1464266484d90e6 0xaf41798bc49817) (w 0x9341e44bc5857e 0xde413d8214981b 0x303e1e383cb06e6 0x1d0443fcb2b10fd)) (q (w 0x30461fa85d89657 0x304e38a837d05b1 0x7625f1c78517c5 0x305612982d50092) (w 0x281a60bc6350ead 0x93c5694c198eae 0x306e02185ea95a7 0xafa60ec7110bd5))) (q (q (w 0x2f2260fc6c50db6 0xdb45234c218df2 0x49403680fe9847 0x179a036c1510246) (w 0x158c27740ff8e22 0x3096436868a8247 0x309e4c980c31215 0xe5a614c7071795)) (q (w 0xd845234c2b85e6 0x2b7e1c68ade948f 0xafa616c20d0695 0xb62617c6f70362) (w 0xe343b88c3184ae 0xb72619c7150e5a 0x30d614b82c304a6 0x19441d58a910ed9)))) (q (q (q (w 0x30e62d485d6986f 0x30ee1618c351855 0x109a61ec6cf0165 0x2e4c15f4c3f8812) (w 0x31062b18a3e9727 0x310e006800b01d1 0x3116452882909c5 0x311e0dd834f05ad)) (q (w 0x2f9a624c6510d19 0x166407b4be78606 0x200e40288029897 0xb5a626c8a70756) (w 0x2b7c1614c4f849a 0x314e2d485d898a3 0x30ea62ac7530d3d 0xa5c15e8c35068a))) (q (q (w 0x30ee38a8c50868b 0x30ce14b8c3316a5 0x6d2628cb7d0ee1 0x315e15f84d107d2) (w 0x31662578601084d 0x316e0b883750791 0x2ffa42ac88110a9 0x14bc2674881858a)) (q (w 0x317e2a085a098bb 0x318619d832b0429 0x318e101820d0699 0x319663082511739) (w 0xf22633c6d70ee1 0xb5a627c379189e 0x31345e54c6986f6 0x31ae38383610e46)))))) (q (q (q (q (q (w 0xb7a3e2c8050f89 0x102462c4b37966e 0x2f2e3918bca98db 0x31be4ca831b11ad) (w 0x1ddc3b9866b16f9 0x31ce1a7877298e3 0x2b865e5836115c1 0x31d614b80d114dd)) (q (w 0x31de48680c31329 0x2df410a83890ee5 0x1dd4365877698f3 0x2414061898c8eeb) (w 0x2f3c56387588eef 0xa5c14d80e898f7 0x31fe2aa82de98fb 0x95222ec03108b9))) (q (q (w 0x64c60a4047808e 0x76e0c981da84ab 0x19f2150c1950541 0x186c33b467d8c36) (w 0x104e1ec84128cef 0x16b233cc61b0cf1 0x64c0ec45ad87ba 0x77e0c981de83b3)) (q (w 0x19ea0eec19303b9 0x1864324467b8c36 0x192e30c864a8c93 0x6d2326c6190c99) (w 0x6440d941b58322 0x6de0c881b68367 0x2c3a0dcc1910371 0x6445694b0f8c36)))) (q (q (q (w 0x2fa630d8be895a7 0x18c2319c6110c65 0x62c0e046318c22 0x70e0c581c28383) (w 0xff225dc3d30975 0x6240cf43fd87a2 0x19863098660833f 0x197a1f0c3cf07c1)) (q (w 0x6240d0465f8c26 0x29ce3738a728343 0x2c8a586c0591619 0x1bd45a34b239292) (w 0x2e563778b94968f 0xb425d3c173174d 0x1be426842d18dea 0x32063828a30982b))) (q (q (w 0x2a3a641c6fd0ed1 0x1b9c3ec4a8f8e12 0x2cf63848b3c8fb3 0x2f3a5e5c7071795) (w 0x1c1c63f4bcf8682 0x1ea638487a898ff 0x2e22589c3d71625 0x8245bb4b898e32)) (q (w 0xcfe361833e96ef 0x2d32428c5f310a1 0xef46324b4d8e12 0x30de3828c3698cb) (w 0x2faa570c70715c1 0x6445604beb8c26 0x2fb61628bec9583 0x222e7c1890b9d))))) (q (q (q (q (w 0x1e8400447a38f46 0x2a63da80a88013 0x8023d0c7d10401 0x1f6c12542018fa6) (w 0xbc63fa82f08497 0x10ba3dac813085d 0x206421747d1902a 0x1f6e40d842e8fa7)) (q (w 0x12ea217c81d085d 0x208c25d47f59042 0x224443b86be8977 0x92e439824a8d7f) (w 0x1efa3e1c8430f85 0x20143d947bf900a 0x2a640280a88f67 0x2032178c80505e1))) (q (q (w 0x22243d048059112 0x1ed644487b48f43 0x8023dcc88b0f71 0x222c3e842019116) (w 0x1f2643c87c88fa3 0x20423e6c8790f99 0x21e4418480d90f2 0x1fd643c87f49023)) (q (w 0x1f4a004c8670011 0x20e43d847d390ce 0x202641c88088f63 0x1f6a3d1c8390f45) (w 0x270c00e47db9072 0x10e621c801c9027 0x721edc3db0039 0x248c00e43d787ae)))) (q (q (q (w 0xf361e6801c902b 0x721ecc3d90039 0x10cc00e43dd87ba 0x10fe21f801c8867) (w 0x7240cc9530039 0x266c00e481b9372 0x20864e5801c903b 0x72411c9cf0039)) (q (w 0x26c400e4831938e 0x210e4c2801c9073 0x72433c9bd0039 0x25b400e4873936a) (w 0x21e645d801c90ef 0x110a00ec8dd0039 0x249c221401b8036 0x4600884429113))) (q (q (w 0x222200bc0170885 0x24f44094443927a 0x16b60cb85ac9027 0xf3240ac1871029) (w 0x65c1ee43cd924a 0x2066489881887bb 0x207240dc9331035 0x2514410481d923e)) (q (w 0x208e4a488229043 0x20e2418c9411061 0x246c42148399256 0x219e49b88669087) (w 0x21da439c92f10e5 0x22bc43c4877922e 0x76468801c90f3 0xb5a444c6f3179d)))))))) (q (q (q (q (q (q (q (w 0x1c14428488b9712 0x22461d88c6490a3 0x2c62457c71b17d9 0x441ed48bb852e) (w 0x28cc33488d1802e 0x32c40e48dd8982 0x18842e6492381aa 0x134428c86d90e8a)) (q (w 0xeba493c6f5099a 0x2a641d2493d95ea 0x23421d2c3591476 0x186431d88dd0ace) (w 0x133c41284c1097e 0x2bda468c6f10a5e 0x15c63648dd86c2 0x13041f583da92a7))) (q (q (w 0x1bc429784cf099a 0xc4c18a88ea92db 0x181c1f48428930b 0xb40da499b895e) (w 0x10a24d8c2bf1726 0x26d630384af07da 0x26e606a80cb07ad 0x26f61ac80c30599)) (q (w 0x17aa040c6e90101 0xb324e1c1cd0e32 0x2fcc17288a70fe6 0x1c04061828d06da) (w 0xa6431c834a938f 0x307c15c82bf0b8e 0x272e30481ab0dee 0x273e2ae8567002d)))) (q (q (q (w 0x1924519c2310eb1 0x2e2622d86d51633 0x209437884cf099a 0x93c1444bcf8a5e) (w 0x20408e873c97db 0x227c3e28a29026a 0x15541b68bf3114e 0x6e208ec6230e46)) (q (w 0x181458681f90446 0xb9451d4c65839e 0xd2c15e4c8586da 0x321e36b87351726) (w 0xa3438f8a6b0561 0x2b7c55e4a6b85ca 0x322e1ef84d09913 0x24f2579caf30751))) (q (q (w 0x1c7a646c2e90626 0x323e1b08af395e6 0x3246257860d084d 0x324e17382e912cd) (w 0x325630186630d35 0x325e4bd865112e9 0x32661b08359132d 0x326e4c9828d1379)) (q (w 0x285257bc26b15ed 0x109257ac2e715ea 0x32c06a89b907b2 0x327e0d482be993b) (w 0x328e3798ca1852e 0x32964bd85f912e5 0x329e4fb85f9141d 0x32a64c585f91325))))) (q (q (q (q (w 0x32ae4fa85f91419 0x27f2643c6c3190d 0x2352656c5f50bf2 0xf6a657c3150636) (w 0x1d52658cb030396 0x1b944fa4b199632 0x12842ce4cb38dc6 0x13041eb4cb58ace)) (q (w 0x32e62668a89196f 0x32ee37286e712e5 0x4e208ec6e90239 0x4e40418135180e) (w 0xc4c17183a48107 0x3540658818874b 0x3540658876980f 0x32fe1898a14997b))) (q (q (w 0x179c31c81c916f9 0x1c443318c950ee2 0x179a660c6090b56 0xf22661c663039a) (w 0x31844488cc58702 0x2b8e57182ae9123 0xf1a663c3790791 0x193c3b348919122)) (q (w 0x332e40383e09993 0x28a42db86b30e79 0x16ea666c6e91092 0x8b43244ccf8332) (w 0x1d641148ac699a3 0x1cb43b94ac78eb6 0x150e2a18b0099a7 0x10be2458491085d)))) (q (q (q (w 0x2ca66ac6250d15 0xa6c66bc4c501ba 0xa541664cd98206 0x33763898cd299b7) (w 0x1d6266fc45f0c91 0x153c3b64ce18e62 0x100c2104ce386da 0x150405d8a3699cb)) (q (w 0x339e38484ed09e6 0x1d7a674c6f31755 0x14e45414ceb87fe 0x5c00d881c99db) (w 0x1adc1654cef8022 0x33ce05d84f099e3 0x282c00880171045 0x33de3bf8cd299eb))) (q (q (w 0x33e62d486510ba9 0x24c267dc3670ed1 0x33f60c4818f0b6e 0xb3a67fc40511c9) (w 0x12f40c5818d19e6 0x34060718a8c99e7 0x16d2681c7c50269 0x26dc4e48d058c46)) (q (w 0x2812683c3cf07aa 0x342630886170e7e 0xc92685c7230101 0x15d427743258fee) (w 0x343639387408fef 0xfac2144d0f861e 0x344e37c8a4a9a23 0x345611d823f0ecd)))))) (q (q (q (q (q (w 0x13ca68bc77f150d 0x21743194d1981ca 0x184410e84490f6a 0x8e46788d1490bb) (w 0x10142764cf18476 0x8743194d1b8e2e 0x347614b82bc8c67 0x334a68fc77b1695)) (q (w 0x18542db4d21871e 0x348e1848d0c8c2b 0x349647c85771359 0x30e201dc03b0bb1) (w 0x220a693c23f0472 0xe401d4d29909a 0x34ae33186a08077 0x4da696c5a90b69))) (q (q (w 0x11442df41018202 0x1e9443041378896 0x320a319c6110c66 0x4e2430c3550e56) (w 0x1a7209cc23b047a 0x10142f24d2f8966 0x1bfc2d4803a9a63 0x34d62bb88f69a67)) (q (w 0x1852629c6ff18a5 0x86c39f46158c22 0x16bc43a4d378c5e 0x2e3c39f47398e72) (w 0x34d669a89969a73 0xea269dc03307ad 0x40269ec30906a6 0x2d6469b4101847a)))) (q (q (q (w 0x5c40d423d8c5e 0x1e5a69fc0110036 0x35063b987790cc6 0x30e26a1c4bd14f9) (w 0x25145f24d458dfe 0xd3c3b44be5866e 0x34ee0c88d3a9a8f 0x33ba6a4c0bb09dd)) (q (w 0x21404b4cef934e 0x25e3958766810b 0x352e26884590a7d 0x220a6a6c6691695) (w 0x18f45434d4f90ae 0x354e0dd82e09aa3 0x13426aac01b07b1 0x217c3184d57882e))) (q (q (w 0x198c2f346318fb6 0x74c2f3485f8c02 0x5c41c4d598cce 0x356e4ec801b0022) (w 0x1da43b587050cbd 0x357e36987789abb 0x1be414d8b9318ad 0x39c2794c579a26)) (q (w 0x35726b0c71b080e 0x2abc43183550e56 0x1aac3b54d5d8fa2 0xeb4548876b8eda) (w 0x358e44d876a8edb 0x290c16686b7151d 0xddc6384d65944a 0xddc6284d678f06))))) (q (q (q (q (w 0x31463c1827b04ea 0x121a6b4ca430ed1 0x12f468d4d6b893a 0x35be20284269adb) (w 0x2d0c5b44d718c02 0x1d5a6b9c35b1687 0x5c69d4d758e62 0x35e63f9885a9aef)) (q (w 0x2dca6bdc39118e1 0xea25b9c51d0636 0x10042f64a5994b2 0x6c67a4d7d8cca) (w 0x1c243b34cf59416 0x15bc2ba8cee9aff 0x360e1168b8a9b03 0x361613d82750429))) (q (q (w 0x361e0ca81910575 0x2e441bb86710ee9 0x101c6aa4d898666 0x5c4184d5587fe) (w 0xb326c5ca030036 0x35926c6c7fb144a 0x12f46894d658e12 0xf9e1f384289b1f)) (q (w 0x13b26c8c40509dd 0x35926c9c3ff0aea 0x95c0ec4d6586b6 0x109a6cac5eb0bca) (w 0x12da6cbc0530966 0x16b26ccc42715a2 0xbc20f45ad8c3a 0x96433c4d9b884e)))) (q (q (q (w 0x101c07384ee9b3b 0x368626283da9b3f 0x28f26d1c66916f5 0xaf26d2c63b0a72) (w 0x1b3c2674da7865a 0x6f45c286609b53 0x349e69383ac970b 0xff26d5c70d06ae)) (q (w 0x6f41654dad807a 0xb3a6d7c70d06ae 0x11a42ea4db1837e 0xac04f446988da) (w 0x71416c402b8142 0xfe40df85d888db 0x36ce2b684ec87f3 0x36d633186010bc9))) (q (q (w 0xfe2661c6031985 0xc5439f43f98e1a 0x36e61f481b49b6f 0x168a6ddc52f1511) (w 0x36fe2b48dbd8936 0x293e3288723149d 0x2a926e0c6bf113d 0x2a9638286510e46)) (q (w 0x1a326e1c6790ee1 0x371631180810746 0x3c26e3c06701ed 0x30c08e4dc9980e) (w 0x120c0228094823b 0x373623e84129b97 0x2c2e31187231615 0x301a6e7c52f0eb5))))))) (q (q (q (q (q (q (w 0xb944a680f1180a 0x20640578c569ba3 0x301407880f700ae 0x2be4898dd11296) (w 0x20626e9c7151739 0x13326eac0c9019e 0x1cdc326869f0b32 0x1e1c62a859c9baf)) (q (w 0x11f423f8dd712c6 0x108430084130862 0x9ac4b084af0852 0x3544b64c5584be) (w 0x10826ecc9131baf 0x166c2c98bbd0bc6 0x366a2cdc20d03ba 0x1dcc2ef85e30b22))) (q (q (w 0xb640ee859b0ee2 0xbe463589650e2a 0x258c5e2834b041a 0xcc1818c551bb2) (w 0x2e4c15e8c2f12aa 0x36406a80eb057e 0x22c40c0894f180e 0x5b4479817702fe)) (q (w 0xbe637c8297029e 0x244c4af8b931911 0x252c17c86f9052e 0x291c28c8a888b37) (w 0xc6c367871b12aa 0x178e2a08c828bbf 0x166c4b285df0689 0x253c489895f0dc6)))) (q (q (q (w 0x23cc0bb88d30302 0x252c17c86f902da 0x244c4af83448b37 0x1d844a582f90df2) (w 0x1e1c3aa45df8302 0x177c3678dba977b 0x177e2cd89631296 0x1cb46198d830ead)) (q (w 0x177c4b2877d1912 0x1be417c859b12c6 0x285c174894b052e 0x257c0578181129e) (w 0x14bc26640af9226 0x166e31a875485f3 0xdec6278c61078d 0x1c5444845df81a2))) (q (q (w 0x3614663489186fa 0x285e607832b18c2 0x255406c8c09115d 0x30ce36e8c149813) (w 0x34e25f8cbf1005e 0x3640784c558c46 0x1c443318c5098d7 0x36ee17b81149b07)) (q (w 0x2a026ecc3031665 0x10460d4a8181a6 0x376e31b86a29837 0x3d26eec02d05a1) (w 0x37860678ddf80ae 0x13e44aa4de391e6 0x29ee53d876a9bcb 0x3ca515ca2b0b11))))) (q (q (q (q (w 0x258a6f3c2dd0082 0x20626f4c8d30a3a 0xc5462a4deb819a 0x12f46b04c558dda) (w 0x37be31085b49bdb 0x13ca6f8c71b1bc9 0x13e44aa80d91aae 0x37ce06c84f09aaf)) (q (w 0x37926abcdf11aad 0x355e6ab8df5897a 0x1b1c36484f91811 0x2582604cdf11aae) (w 0x20626abc9590bf2 0xa7c2688df787d6 0x255406c8d6105b6 0x74416b4df989f2))) (q (q (w 0xb6c06c8de49bf7 0x37c66f88df90d92 0x2d5444f4df99bea 0x147419082df0e46) (w 0x258431e86a296ab 0x4926fec489092e 0xaac156844f889e 0x195c2da85b7155e)) (q (w 0x25844ac85f90cb2 0x1d5c310863d0c86 0x150c39086b30e56 0x2124521876b0ed2) (w 0x211441e883b0f7e 0x25744a889110b12 0x1bf45aa8963042e 0x146426742ab8dce)))) (q (q (q (w 0x1bc46fe82ab108b 0x1bf42a78b5512c6 0xdcc1be821512ca 0xd3c1d983b506f2) (w 0x3024489895f1bf2 0x22c40b588f31bea 0x25340ba88d302fa 0x1b9c174894f05ca)) (q (w 0x2bc4ab8dd1029e 0xaac1dc8df08557 0xb944a7894d1bea 0x2bc4ab8dd105d2) (w 0x30263bf8b9c8557 0x3da6e8c789142d 0x2c0c2794df180b6 0x10c40c4df981b2))) (q (q (w 0x17762ee86789bfb 0x1daa6ffc05707b5 0xd842a78e018ca2 0x381605d80f29c07) (w 0x15c07980d71bc9 0x382606b80f29c0f 0x3da705cbd70e89 0x2062706c0f1007e)) (q (w 0xefc15c4e079c0e 0x383e017803301ee 0x244c6898c571c0d 0xaac4a580af12ae) (w 0x36e61f58db88557 0x2bc4ab8df50555 0xaae231864a815f 0x37d615f8b930369)))))) (q (q (q (q (q (w 0x256c703c5f712c1 0x384e37c82bc9c23 0xb7a70ac5ab0b8d 0x9646184e178e0e) (w 0x386625e84f29863 0x7726dccdb90999 0x195c3b24e1b8092 0x2f463828bd09c3b)) (q (w 0x34162d486e91a09 0xafa70fc3e90995 0x9340ee4e219b72 0x12bc3514e2385ae) (w 0x389e0738e189c4b 0x38a62d485f30b6d 0xb2a715c4af0b45 0x2722716c18b031a))) (q (q (w 0x1e143c589cd0e46 0x289443d4e2f8b42 0x38ce1f584ca9c63 0x34ea71ac05f01ed) (w 0x38de15c82bd0536 0x38e62aa87a909c5 0x31125c0cb810ecd 0xf440618bcb0aaa)) (q (w 0x1dd2622c70f07a6 0x2ac1e64e3b8cd6 0x13344d783eb176e 0x143426786c109f2) (w 0x3c271ec5130a22 0x211c6834e3f8156 0xa344db88750bf2 0x2a24267896b0dea)))) (q (q (q (w 0x1e2c4e289c90dc6 0xf4c2d08e2f0f1a 0x26cc0c0870307aa 0x143428885131c7a) (w 0xfac2664d079306 0x390636084ce9c5f 0x1bc44e44e4389e2 0x143428984ce9c8b)) (q (w 0x16d2722ce451c8f 0x17e4724c71f1a52 0x392e1ea83cf0dca 0x392a726c4b10b3d) (w 0x21d459f4e4f8c46 0x1e044e6872306b6 0xf4c2cf859d029e 0x2cfe18a828d07aa))) (q (q (w 0x26dc72789c5095e 0x1b8c17387030dea 0x260c28685111ca3 0x341e68389991c8a) (w 0x391c68386f912d5 0x391627c89ae9a0f 0x341e6838e3d1365 0x19bc71ec4010bc9)) (q (w 0xbfc15e4e538e22 0x6ac15c42ff822a 0x1c44331876e9cab 0x20ae681882a9caf) (w 0x42520c4bd1481 0xf3408883eb15ae 0x17d457a4ad79382 0x236c4e48315136e))))) (q (q (q (q (w 0x14e44b586e10dea 0x308426889bb0a76 0x13cc1f18405099a 0x23ec56b80ab0036) (w 0x27043898a4119d6 0x2dba56bc4bd0e06 0xf4c146831510ea 0x10745bd4b6f87aa)) (q (w 0x120407789c508ee 0x6c0938e4f09de 0x14fc6aa89b70156 0x344c22c83e9079a) (w 0x1e4c5b7896b182a 0x249439b86e30e46 0x12f417387031382 0x14644cc8ad7139a))) (q (q (w 0x33e410d8632824f 0xea41d68dab0b6a 0x212457f8a4310c2 0x221c43e887b1006) (w 0x24841e885f50e3e 0x1c0c21583d5079e 0x1076372835b05ce 0x150420e87171375)) (q (w 0x355405584f309de 0xfac0b089b7079a 0x14e426888db07d2 0x49c4e486f10a7a) (w 0x273425e89c1124a 0x49e4cc89b315ae 0xf346aa80ab09e5 0x133436083eb07c6)))) (q (q (q (w 0x26bc25e8127099e 0x270449289b309f2 0x6a093cd071306 0xf8c59f83cd0ac2) (w 0x27144e084af07d6 0x1bd44e489b71c9e 0x13344b586e10de2 0x1c0c25e8a89099e)) (q (w 0x5b4088441d85ce 0x1c5c698442b82ee 0x1e4e03589508c67 0x30c1e983d11c71) (w 0xf4441584e295af 0x39444e4482b87a6 0x2a24267896d12d6 0xd64061882b0a82))) (q (q (w 0x5b421588fb0162 0x1c0c07c8925029e 0x254207cc41d135e 0x38fc1e6441d80be) (w 0x49c07c84cd07d6 0x3e64c18d071332 0x20ae33485670ee9 0x444089801b05f6)) (q (w 0x6c00883cc9a07 0x270422a84a11b57 0x14b42988d029c73 0x340e4e08781160e) (w 0x52c04f820300f9 0x34055801b0112 0x27c6dd82fe813f 0xe9c16f825f0a82))))))))) (q (q (q (q (q (q (q (q (w 0x22e437c88031486 0x25ac44c888d11f6 0x1d040a7815302ba 0x1c8c18d8b4316de) (w 0x14c44e488db0dc6 0x14644e0852f0a5a 0x27341ad870305ce 0x49c07c8e391a06)) (q (w 0x27e4c189991a0e 0x173417fc02d01ed 0x81c268864b0db2 0xf34215811507e6) (w 0x134245cc6f51a0e 0x22e40588b4387d2 0x272472789b70dea 0x3e4297852d0a62))) (q (q (w 0x1c0c4cc82e7024e 0x27e04f89c51306 0x2c6371852f1391 0x3c207cc47b0299) (w 0x1e4c079412782d6 0x3da45cc0ab08f7 0x5ac088441d883a 0xf3420e8b6f82ea)) (q (w 0x27e683809f1172 0x1c7a20ec71709e5 0x1c8c35f88b990fa 0x341e11681b29a07) (w 0x2dba493c3e9124d 0x36ee07980f70156 0x36ea71cc06b01e5 0x1c5c53e4dbb80d6)))) (q (q (q (w 0xa6c0d483cc94fb 0x254271fc2bd0572 0x393c4e24e518356 0x10142124e598f1a) (w 0x39762bc87749cb7 0x14f43ae4e5f8cd2 0xcec3ab4e618de2 0x190e32186ef0e5a)) (q (w 0x3172731c7c90341 0x38141664e658de2 0x399e25185a29c0b 0x3c2734c3ff09e5) (w 0x5a45984e6b8302 0x5a403280ec9cdb 0x133c22c84d09cdf 0x352e6a584ce88b3))) (q (q (w 0x1d7a738c02f01ed 0x36341d44e738816 0x39d632785d49b1b 0x254273bc723151d) (w 0x1c3c5a24e79977e 0x26bc1ac80c31476 0xf442b5856311f6 0x31ca73dc54107a6)) (q (w 0x14642cf4c738e42 0x14b42664e7d8912 0x13b402584f09cff 0x3a0e22d86489d03) (w 0x38c206c40d09dd 0xd640ad83ac81c7 0x1f0e3e187f09d0b 0x13ca743c477002d))))) (q (q (q (q (w 0x59c2d04e898092 0x1dbc6ce87729d17 0x3a361f485c49b3b 0xa3437582e30561) (w 0x1b743a682bc9d1f 0xac2748cc15099a 0xfa45e44e938626 0x3a5637086e5136e)) (q (w 0x5a5a1c6f51685 0x1bc46764e978aea 0x45274cc4bd19db 0x2b3228ac7310a2a) (w 0x3a5c0884e9b897a 0x101c74c84ef0a22 0x12f406b8acd0026 0x3a7624e84289d2f))) (q (q (w 0x13bc2888b6f01e9 0x35c009840700ae 0x3a865a189b69d3f 0x2284578871f0bea) (w 0x1c4c37189cd1cee 0x13cc4e489bb0a82 0x101c74b8a7d09de 0xb9c06b87031382)) (q (w 0x27c74f8999097a 0x1544a84e979306 0x36ee7238dba9d3f 0x2a2274bce971c89) (w 0x8c408a83470a26 0x14543ac875505ee 0x3a8e1cd86f10a5e 0x2b5c47d816d1bc1)))) (q (q (q (w 0x3a8c3be89cd06b6 0x1c0c04f801305ce 0x3a8e74b89b31306 0x43c28881710b41) (w 0x1e2c3ac82f7022a 0x14bc3788ea31332 0x4c28a8e971366 0x1bbc2cd410f813e)) (q (w 0x16ac0e78c1c822b 0x116c74345158812 0x166e3aa85a50b42 0x23ec0678e9f01dd) (w 0x2734173835b15ae 0x166c3c5877d1332 0x391c26782f90daa 0x27c4e081770de2))) (q (q (w 0x43c29b89830e06 0x1d62087ce971366 0x1594088459b8daa 0x1f0c1664c1d8a22) (w 0x3a6c60e4135826a 0x1a9c38f47c38026 0x1c0c173835b1902 0x1e2c0c085a0983b)) (q (w 0x35c3e18a8c9d0f 0x26cc04f810f135e 0x35c57c410f9d2e 0x167c25787908f87) (w 0x311447d816d0b42 0x14444e4839b0ec2 0x2a644de4a8d8a1a 0x5dc47d88db142a)))))) (q (q (q (q (q (w 0x393c7504c4582da 0x31142d08781138a 0x2a244b5828d062a 0xb9c3818a8d139a) (w 0x143428885131392 0x3832289c7c3135e 0x43c28980130856 0x260c04f8e971366)) (q (w 0x10ae14682b0821f 0x15c289c18101ed 0x12941f284208f87 0x43c3e18998951b) (w 0x27e04f8e971366 0x2a22087c4bd1c3d 0x3a5e4d787c3897a 0x254274fc3e90999))) (q (q (w 0x12c65c4ea18c1a 0x2ca751c3eb01e6 0x3a96066829b098a 0x1ac2148ea3084d) (w 0x12bc4928ea112a2 0x13d457c80169d47 0x3a9e26084ce95f3 0x3aa617381811331)) (q (w 0xf226d5c0171b55 0x35d2755c1f504a6 0x27046d54d758c6a 0x3ab643d871e9b57) (w 0x2732757c06b1921 0x236c334831b1ae6 0x14b44e48b7b1b56 0x270429785230a62)))) (q (q (q (w 0x16471f4eb18a32 0x19b423f8b911922 0x3ac45bd8dab1332 0x14bc37c85230a5a) (w 0x2c44e089250c1a 0x3aa42cc8597029e 0x260c7518951177e 0x103606b840c8163)) (q (w 0x2d0c260806107b5 0x266c1f4841f0086 0x3a8e30384af124a 0x2c24dac0611369) (w 0x2a3457c40b19d46 0x2a3602b80d7080e 0x339257cc60b12a1 0x14b41f48dab0936))) (q (q (w 0x3ac602b8e9f0a46 0x1c7a759c2330c95 0x2be42e44d4f9a9e 0x2be42144eb59d66) (w 0x145a75cc49b1d6f 0x172c75a86d30a4a 0x156c1e681b1006a 0x1bdc04f8ea50986)) (q (w 0x2c47588eb91b56 0x39442e54eb595f2 0x109475a84130b56 0x3ac475c86f715f2) (w 0x3ad42528eb69d6b 0xa6c72882be9d6b 0x1bdc75a83ed079a 0x13045a14e519d62))))) (q (q (q (q (w 0x39463c98e509d63 0x3aa67278ea91cf1 0x15a42cf4eb58e06 0x2b5c47d816d1d6f) (w 0x27344cc835b05ce 0x5c3be878b0936 0xbe44b68bcf07c6 0x26bc75a89c90a5e)) (q (w 0x270449284bd097e 0x2b5e4db89c50e06 0x2b5c62e8ea91391 0x1be44db89c50e06) (w 0x2c60588e511306 0xe9a56bc6ef182d 0x1ccc28b4c1786b6 0x11e43ba4e518aba))) (q (q (w 0x6644934ea988ee 0x21f43d68a29055e 0x1b9c146871f110e 0x26dc29888db0642) (w 0x14bc4e482e51c9e 0x100420f4eb58e06 0x17c42fb89bb07d2 0x1c0c72789b71d6a)) (q (w 0x36ac29789c905ca 0x26da75ac52d0a46 0x10044dd85f51d46 0x3a8c3c984269d47) (w 0x17c429685231b56 0xf541e98d029d47 0x23ec57a89989a07 0x159c2d18b070302)))) (q (q (q (w 0x3a8c68189cd0f02 0x236c1908eb5138a 0x14c429689c91b56 0xa34381852f0a46) (w 0x36aa751c6e705ca 0x3a8c22a85230936 0x3ad603584269d47 0x26bc2f8895107fe)) (q (w 0x23ec1898c4515ea 0x6040b688db1332 0xb94146870302ee 0x126c2cf896b0dce) (w 0x3212622c96b1d46 0x26bc5a2c0c3168a 0x159c2b088fb139a 0xf4462285410ad2))) (q (q (w 0x31164b5870307a6 0x1c0c1e983d11689 0x157c1238daa968b 0x2c4622896b1d46) (w 0x6045fb4eb99306 0x15744cc8dab0f0a 0x23ec5a289cd1cf6 0x25ac75182e51d72)) (q (w 0x15044c180b1188a 0x1c8c6e08a1c968b 0x370638183d507a6 0x36ac6e08e991391) (w 0x158c2ad88fb139a 0x15045a289af0aca 0x31144b586e7051a 0x1d525a2c9830162))))))) (q (q (q (q (q (q (w 0x114c22b84cb0daa 0x12fc5824dc18de2 0x1b0c2674e7b9b56 0x266275cc4bf0a2e) (w 0x12ac59f859d1cb2 0xb943818e4f138a 0xfbc2664b3f8dce 0x3ae46d58b3f136e)) (q (w 0x25ac7518c45168a 0x2cfe04f89830162 0x272473d8ea3048d 0x27c6228b45167e) (w 0x260c058896b1d46 0x1c5c20285ec8163 0x2d160b6857e967f 0xb32622c1670b3d))) (q (q (w 0x130c7404e5986b6 0x3a8e25f84ce9cf7 0xc541574eb98a46 0x3af62628a7c9d77) (w 0x1a824d8c06b1361 0x11e434d4ebf893a 0xfa420f4ec18d46 0xffc24e86071d87)) (q (w 0x3b1e336869a9d8b 0xea2764c401084d 0x35c71f4ecb82c2 0x25ac035833701e6) (w 0xb9c17280af1332 0x292271fc6f11306 0x29f46738ecd86da 0x271467c89bb0e2e)))) (q (q (q (w 0x1fcc57f8a431d42 0x26dc1f5888710f6 0x3a545a184d10e3e 0x12f44c1870307a2) (w 0x10e2673c5f1135e 0x109c0598e9580ae 0x13bc27984770da2 0x3341e64ecf87fe)) (q (w 0xfac7678ed181ae 0x273471f84d119ce 0x26bc1ff84bd0ebe 0x14a429c8dab09f2) (w 0x26cc04f89250de2 0x3b4423d4ce78162 0x26bc25e84d107d6 0x38fe05889b309f2))) (q (q (w 0x13cc05984070799 0x2e12767c09f1da2 0x1c9c62985d50336 0x212435f8aff0b76) (w 0x1c7c681887d10f6 0xf4c21683d10bea 0xf541e789bf1242 0xa343818e4f0dc6)) (q (w 0x180472d43d19306 0x3b3c03083d11376 0x1324727896b138a 0x26dc36086c90df2) (w 0x26bc25e8b431c7e 0x1c0c05889b309f2 0x10b667389c91306 0x132602a805f0799))))) (q (q (q (q (w 0x26cc04f8ea51c89 0x13e44d9409f8162 0x3b424dfc0b11243 0x25ac4df89af1b1e) (w 0x3cc4c1842d05ca 0x25444b5809f0992 0x27e4c1842d05ca 0x2c44d984f91d2d)) (q (w 0x1b24767442d813e 0x27c26684cf07d6 0xf444db44c9897a 0x1c5c26589bb07d2) (w 0x27c25e84c90d82 0x260c216896b05ca 0x2c44d98e451392 0xf463788aba8163))) (q (q (w 0x26fc4d780b1013e 0x2f8474a8424813f 0x27044928d551b56 0x1ac45740b1813e) (w 0xf3414f80b2885b 0x130c2788d610a22 0x27c06c871b0162 0x69c644857c8163)) (q (w 0xb6c07a88af0282 0x10d421889c1124a 0x27c06c871b09e2 0x17241e6829f098a) (w 0x129422b8407080a 0x2c404f8429084a 0x130c27840b18f26 0x132603080f28283)))) (q (q (q (w 0x2c604f80d90162 0x1b642e58d070b89 0x12bc21449838d8e 0x26cc24d8428937f) (w 0x1b646ee4b8589f2 0xfc06584d1079a 0x26ba673c6f5013e 0x7e2490c0b11242)) (q (w 0x3ac421c4d03839a 0x10a46d5806100ae 0x13342cb85230a5a 0x339c0784597924a) (w 0x2c44d78597170a 0x3546ef40b19242 0x91e29682468b2f 0x1bd40588eb91b56))) (q (q (w 0x3546f340b19242 0x48c2f08b029243 0x2be405845e19882 0x2be60a9893c8163) (w 0x1d525c2c1cd12a1 0x1bbc39686350ef6 0x3cc364842c99cf 0x36425e8a7d09a2)) (q (w 0x10b627c89af013e 0x10a2683c37d05ad 0x25442578ddd80d6 0x26dc2fc89c51bcf) (w 0x38fe21689b30162 0x27142168de71365 0xba405889b71c9e 0x31045c28b029bcf)))))) (q (q (q (q (q (w 0x26bc4e689bb01b2 0x379c38086fd0dfe 0x2c0e21689b3013e 0x2c0c4cc81811cf1) (w 0x2712581c42d1366 0x26641748e4f1d42 0x26cc3c980f70302 0x2c0c05889b7085a)) (q (w 0x26ec06c85e0938b 0x1bf437f89af139a 0x27c58189c50e02 0x1d522f0c42d1366) (w 0x36ac56f85330c8e 0x102c36384c319ba 0x310409185630efa 0x27344dd80d90e5a))) (q (q (w 0x1c0437e86ff135e 0x26cc04f89c1124a 0x17c471f4647885a 0x236c1898c8e938b) (w 0x53c0c081771332 0x26dc372842d1366 0x17844e486470162 0x2c0e3c980f491b7)) (q (w 0x2e1629786f10995 0x2734297877d1479 0x3d452888fb11b6 0x21f442485b50c42) (w 0xf541e787930e3e 0x26dc372842d1366 0x17844e486470162 0x60458140b1938a)))) (q (q (q (w 0x26cc05882e91332 0x27c4928dd7085a 0x17844e4842d1366 0x10b60e682dc8163) (w 0xf322f0c6f9057d 0x178436781a91242 0x25ac14b8c150982 0x2c64a8809f0162)) (q (w 0x1c6c02080431bf1 0xfac4dc847a879b 0x2c6058809f124a 0xafa23dc4350af9) (w 0xafa323c2970dee 0x3d23c9c6f70356 0x26c407948db80d6 0x26662b1876e91f7))) (q (q (w 0x2e7a4d8c5671a99 0x6ac32349b78e2a 0x181403181f8938b 0x17602e84209393) (w 0x1e0421884a11b45 0x13c42088da0939b 0x1fa2581c71709de 0x36bc1678351014a)) (q (w 0xa6415d47e98596 0x2a7a66ec1ab173f 0x9cc0fd4a9f84de 0x1c6416c4d4d8392) (w 0x11fc02184129b43 0x350a6d1c41f0852 0x1c641ca4d438e2e 0x198c38885ec872b))))) (q (q (q (q (w 0xd941b58aae9b57 0x379e01981b29baf 0x38fe0b1815b1155 0x1a9635486a50599) (w 0x391624d84a5002d 0x8526e9cadf1ba5 0x1d541188e4f85e6 0x446c54e798eb2)) (q (w 0x1bd40874d8b9406 0x1c4c2618db2821f 0x2b260678ac89b67 0x2cb639183211659) (w 0x13ba74ac31f0e81 0x14b45414e9781b2 0x398e73187d49507 0x19e2750c21f0e89))) (q (q (w 0xaba12dc25b090a 0x28a456a831f1d42 0x6240c68eba9d43 0x1bac18a8a791d73) (w 0x53c0774a79922a 0x3b3e0d589309d77 0x3da75cc6eb1d71 0x30bc40a4ed182da)) (q (w 0x3b4e14b80d50196 0x11b276ac0e511dd 0x2f5c39e4ed786f2 0x2f5e498862319fa) (w 0x2f5a76cc0d909e5 0x17f449f8db90a32 0x2f5e2f886010c0a 0x214449f860d1221)))) (q (q (q (w 0xaf4181818b1262 0x1be45c98bd7126a 0x1b8c39182970bc2 0x3cc02b881490a3) (w 0x21447698eb1185e 0x19442eb4851852e 0x36e637c8c9e97af 0x2e4c0f28adf05b1)) (q (w 0xa5c49c8187057e 0x1be442889470e2a 0xc6c0a98af290a3 0x214642889109da7) (w 0x3b6e06a80cb1029 0xa5c15f81ef01e5 0x24446518edb0de6 0x23ea428c8511286))) (q (q (w 0x27164e286c1052e 0x1b044e28c9f1db5 0x36e476d49c5852e 0x8947274edd852e) (w 0x6a402f82b903fa 0x1782727c939030e 0x1b1c0594edf852e 0x8541b982fb068a)) (q (w 0x205476f81a31876 0x214449c81871c9e 0xb740e582c3186a 0x21464e282971dba) (w 0x36e24e2cccd10f9 0x54c1d44e4f852e 0x3b86257869c9dbb 0x2442771c723128d)))))))) (q (q (q (q (q (q (q (w 0x14645a7485190a2 0x12d40bf80a0969f 0x3b9600888148143 0x2ce2773c9cf0036) (w 0x38dc47788cf0606 0x10a405d80d302ee 0x1ac25780f301ee 0x214448c818d0316)) (q (w 0x1bcc2978aba9dd3 0x3bb65128eac9dd7 0x23ba777c6dd057d 0x3bc605d80c314a2) (w 0xf2c0f68b9f153d 0x24e40c383370302 0x3bb41674b9f8de6 0x3bc45cf891d05ce))) (q (q (w 0x1ac30589310dca 0x1c3c0c6818b1222 0x214448c8eeb1252 0x5b40784b9f8be2) (w 0x2ec06188ef1de3 0x3b3a779c8511232 0xf7c31085e10b72 0x317417c88250dba)) (q (w 0xb3c3f688490a5e 0x63c0c4818d0316 0x214448c870f0de6 0x3bac49489111de6) (w 0x14cc32487568b73 0x2a7c63d82fd19ba 0xf1c550888904de 0x247419b81810796)))) (q (q (q (w 0x61c48885b905ce 0x1bcc42889191272 0x16e65a98e3685fb 0x1ac6a689530852) (w 0x17e449a893f095e 0x1bcc49c81870bea 0x171a444c2fd173e 0x6ac3798635183e)) (q (w 0x7240e785b898f7 0x1ac2d581f90b96 0x31ec49f85f7126a 0x61c44489310356) (w 0xbf45cf86f31272 0x1d2c66e42fd9222 0x2e542e381c9042a 0x1ac2d581ab03f2))) (q (q (w 0x17dc2fc89351262 0x1bcc49c81870be2 0x6ac2ff8b468b73 0x1b9449a89310b56) (w 0x24442dc871f183a 0x28943f9887b114e 0x24744a382e7167a 0x1e1c3c5877d127e)) (q (w 0x1c3c0c6818b05fa 0x214448c8eeb1252 0x16e62b58afa85fb 0x4400b801b1029) (w 0x1d2e0b583c68b97 0x2e72444c4bd1685 0x205257dc6630e22 0x2e7e6c780d7019a))))) (q (q (q (q (w 0x24b427c89291a86 0x62c1738b3c98f7 0x38e44884ecf831a 0x3bd45cf89289deb) (w 0xbf44968b9f89f2 0x24c41f48c2085fb 0x1c7c27c86e51252 0x3bde42889190e06)) (q (w 0x12ea698c5ab1a61 0x358c2eb4ef98fa6 0x251c1fa81229ac7 0xb3c59e85d90176) (w 0x6340c58a2515fe 0x1fbc3b34123831e 0x1de436a84f69df7 0x3b9600b8ee49dfb))) (q (q (w 0x24e42b785750b95 0x3c060c083c89dff 0x2f5e0c7818b17ad 0x23bc467831b1671) (w 0x3bcc5df816d02ee 0xbf44a1818d0316 0x24b4428891905ce 0x2d9a59cc91109f2)) (q (w 0x15042b189470e46 0xbf44a1818d0316 0x24a4428891905ce 0x48c43d4b679672) (w 0x250c37187030e3e 0x214448c82e705fa 0x3ba2091cb391252 0x24641738939151a)))) (q (q (q (w 0x1bdc59c892910a2 0x17d4488893f1262 0x48e09185f10bee 0x13bc5688eff0309) (w 0x35c203832d01ea 0x9cc10a81df19ba 0x7e40fe82790502 0x24c40d5806b0dee)) (q (w 0x17dc2fa8911127e 0x214449c81870be2 0x48c59c89290736 0x15dc77e4a8d926a) (w 0x193c1fa871311de 0x251c05d834f06b2 0xb3c71685d70bb2 0x21ec3f98aff1d9e))) (q (q (w 0x24b45468ef7110e 0x6340c589350246 0x24641738703031e 0x48e59c892910a2) (w 0x34c0784a8d98f6 0x24a466ec16d18f7 0x2052774ca8d1672 0x1b7436c8d95193e)) (q (w 0x13b406b80cd0d8e 0x24a4091871709de 0x17c45468b671672 0x38b4512887b0e3e) (w 0x1c0c77488ef06b2 0xb9c17e89430dc6 0x48c20288511232 0x2052091cb391252)))))) (q (q (q (q (q (w 0x1c7a17ec0cd00be 0x33f2428c623138a 0x2efa4e2c71f1a52 0x2ce64968a8d8302) (w 0x33f25b3c4c118ad 0x2ce262bc9310c46 0x48c48e8911173e 0x2e7e5df89108247)) (q (w 0x16ec2db862d07c1 0x1bac0c781890006 0x2e7a001c123122a 0x24744678b9f82ea) (w 0x48c48a83150642 0x3b6c17289189a53 0x48c48a84cd07d6 0x28a403580f31666))) (q (q (w 0x48c48a86eb055e 0x24440c68ad50312 0xdf458d4b339a52 0x35402a80ec9a53) (w 0x24543758c569b2b 0x5c40a4c578246 0x14ec29585ca9dd3 0x1bd470f4ef39272)) (q (w 0x3bf662b893e9def 0x12742de8ef3178d 0x198c64a86a10c42 0x2d0c49885f5126a) (w 0x1e0c2f8818f0312 0x48c48a86eb04fe 0x2d42779c723128e 0xfa477b85ab0a76)))) (q (q (q (w 0x17e449a89310dea 0x17c449c893f0bee 0x24541748eb89dff 0x3bcc77f4eb98246) (w 0x1c741578321119e 0x1bac39b8189031a 0x3ae448e8123122a 0x3afe3348ebe9de7)) (q (w 0x2d1c31b81ad1dd1 0x198c49a85f51262 0x1b6449c86a10d46 0x17c475f84c1097e) (w 0x18dc2538ee48c6f 0x24e413f87831d7e 0x18de26084bf0be2 0x3b960e784090bd5))) (q (q (w 0x24c45a381ad102a 0x24fc2fb85f9126a 0x1b3c36c84c10c6e 0x3ae448e8ef30be2) (w 0x18de4888723128e 0x233c75c8b9f1239 0x6340c482af0642 0x2b5409189150dd6)) (q (w 0x17c0d281fc973f 0x2a7c40a82151dd3 0xa7c14e81cb038a 0x24e40c38abd05ae) (w 0x104c2124abd86fa 0x315c49f87831d7e 0x7f40e68033035a 0x17c06a84d703f6))))) (q (q (q (q (w 0xd2779cabd1db6 0xfcc0d685c90556 0x9fc13b893f18ae 0x2af476d805f1de6) (w 0x2e7c17289111232 0x251c39b8123122a 0x247442486370e46 0xaae56a8b331d72)) (q (w 0x2444306860b1df9 0x2b5459988490c6e 0x17e449842ab8556 0x246231bc3e9127e) (w 0x3cc05d8edb059e 0x1ac257842907d6 0x17c40c6818b1222 0xaac27c892d0fda))) (q (q (w 0x251c63f88ee957b 0x315e1a7837d06f6 0xf2238ec71d1579 0x13e449681810f1a) (w 0x246448e827f18ae 0x245417282e91222 0x1c7c155889f0246 0x48c48a86eb0e3a)) (q (w 0x10a238ec2ab10fa 0x1ac5a885c508ae 0x24d437a83e90b56 0x17e42fb89111262) (w 0x1cdc49c871f0be2 0x21f409189150dd6 0xaae38e893f0556 0x244448e84f91671)))) (q (q (q (w 0x48c48a82ab05d2 0x118c11986488557 0x13e42dc892c8e3b 0xaac4a18b61128e) (w 0x30c4778123122a 0x16e60c6818b059e 0x37042b4855f0b95 0x24e429785a50b42)) (q (w 0x2ce63358c60957b 0x2af462bc4f91259 0x23bc2dc891d02d6 0x6340c582cf0186) (w 0x315a2dcc2ab1286 0x3b6e15589430f16 0x2d844a3877d18ad 0x62c2dc8edb123a))) (q (q (w 0x48c48a82ab1286 0x1e1c31b82f88b73 0x250c38f84f9125a 0x48c48a86e70556) (w 0x14bc2cd8c5c8c6f 0x18dc62b859b8de2 0x2b5443d82af0606 0x6342dc87ed144a)) (q (w 0x1b9c15589430312 0x16922dcc123122a 0xc0c2cd463788ee 0x1cbc70f8b188b37) (w 0x370423b857f097e 0x177c2d28891142e 0x24e40c381811d0e 0xea22efc52f0de2))))))) (q (q (q (q (q (q (w 0x24e4773489186c2 0x17e449f4a178aba 0x190431d893119fa 0x374c6698481142e) (w 0x28f4310823115be 0x24e40c3871514c6 0x48c48a86e70de2 0x5b455e4a178a5e)) (q (w 0x169425888ac957b 0x23bc448814f02ae 0x247450b8947157a 0x2b5442687fd0bbe) (w 0x14bc2cd82af0fce 0x6240c684f9125a 0x1b9c155894309ae 0x16e448c8123122a))) (q (q (w 0xc4c1358ae28b37 0x5dc0bf88cf115a 0x24fc4888bbf029e 0x6343c58787123a) (w 0x1b9c15589430312 0x315c2cd8123122a 0x24c42fa89348b37 0x315c3c585de8b73)) (q (w 0xb941748919123a 0x245415589430b36 0xaae38084d70246 0x233a2cdc12314f1) (w 0x1b2445745df9756 0x15dc4774a178d8e 0x24e42e54a7999e6 0x2af606c8e388b97)))) (q (q (q (w 0x2444571c2ab1252 0x48c48a82e51232 0x315e0668ebc9757 0x24543738d4f17ad) (w 0x2f5e2fb86ff0246 0x36448c8703059d 0x24a40c6818b0176 0xde433d4c5d8556)) (q (w 0xb7416b840b145e 0x36438d81cd1bf2 0x1a8c23c867c99e7 0x3a6c4674cfd8d36) (w 0x23bc25a8bfc9a9f 0x53c0ae8153115a 0x48c48a83130752 0x292a456c2ab1252))) (q (q (w 0xaac4948dc1897a 0x3bd406b80cd102a 0x205615589290de2 0x48c48a86e71389) (w 0x24a406c8e6a938b 0x3645db4ebd8556 0x20544a14edb8e36 0x193c12f869a902b)) (q (w 0x17c43108765075e 0x1c7c39f85830b0e 0x1b9c37e872316d2 0x48c48a831505d2) (w 0x21f43fe87e11486 0x3ae43d6889915aa 0x2d0c2dc4583902a 0x1c7c62e84bd1a86))))) (q (q (q (q (w 0x245437382ab1252 0x31746a145878246 0x2f322dcc2ab1252 0xebc2f8864f04be) (w 0x56c37f85d90bb6 0x24d42b685cb07ea 0x2edc67584f311de 0x317452084bd0b72)) (q (w 0x62c2c189470e26 0xba41558929031e 0x28940918915062a 0x2b543fe87e115fe) (w 0x1d022c1c8151d72 0x53c28c859b18e6 0x1c4c2b18e2b0b3a 0xba437382ab1252))) (q (q (w 0x22640918915062a 0x12bc40a8eb90f5a 0x43a2cdc583125a 0x166c4a38b690a32) (w 0x1bfc38f85f51262 0xba437382ab1252 0x21f40918915062a 0x3ae43d6889915aa)) (q (w 0x3b546a14c73902a 0x20d429088ad06c2 0x246422885010fea 0x3b3c5b4873f10ea) (w 0x1c0c686fd0e46 0x1b9c1558929031e 0x48c48a831505d2 0x2b543fe87e1144a)))) (q (q (q (w 0x205475c87ad1132 0x31cc49a8583125a 0x1c2cd8946800f 0x1fb443e8586800f) (w 0x21ec2c345839666 0x13cc1fa85db15fe 0x24a40c7818b18ba 0x31445e645878556)) (q (w 0x172c2ec864f0be2 0x13cc2b683f50b0e 0x62c3898ceb147e 0x24740c78939030e) (w 0xaac49484bd000e 0x24d437f8c5d10a6 0x20545cf87ed0b72 0x24d437f85831dc6))) (q (q (w 0x20545cf87ed0b72 0x244455e8918800f 0x48c48a800705ca 0xf1a003c2ab1252) (w 0x117c32541878606 0x1bfc2fb871e831f 0x1fb443e85b9126a 0x24543738bab173e)) (q (w 0x2054003893f0246 0x24d45d58bd6800f 0x24a43c4893f19e6 0x161e3b080070556) (w 0x160a2cdc89b17a1 0x161c4a187231756 0x201440345838dfa 0x314c001847107fa)))))) (q (q (q (q (q (w 0x140c585f51872 0x188c4e240038556 0x36473440059262 0x116429485cb0b0f) (w 0x24a425e871b099e 0x1e3a2dcc6f10556 0x1d8400385810c1a 0x3af449645b98b72)) (q (w 0x177a2c1c5830b72 0x35c17e45b98de2 0xaac49480f101ee 0xdfa2e5c18105fb) (w 0x2894477806b18ba 0x29cc3ec87e106da 0x246417281890316 0x176e09189150b06))) (q (q (w 0x350c49880031269 0xaac49484bd1686 0x2ec09388ee8007 0x289471682cf06da) (w 0xb9437e818d0316 0x48c48a85831232 0x153c1b681348bbf 0x233c47780bb0232)) (q (w 0x53c0ba816b01e6 0x1f8415782fd00d6 0x172c49685db0bbe 0x6342c1891905ca) (w 0x48c48a86e70312 0x353c4a142fd8dfa 0x2b541578eb90626 0x6240c68c5d0fda)))) (q (q (q (w 0xba437382ab1252 0x247471c8123122a 0x17c07942fd85fa 0xabc18985b88b07) (w 0xb943738189031a 0x48c48a8ae31232 0x24741558929097a 0xbf44a380070efe)) (q (w 0x28945d88a788b73 0x1dfc48e85b90fc2 0x251c38980070316 0xb94155892905fa) (w 0x24643818123122a 0x2ec00145b995c6 0x289457f884d059e 0x6340c587e10fce))) (q (q (w 0x1c0c091891505ca 0x16e44a18ae31232 0x2d0c77f80048007 0xaac49484bd0e06) (w 0xb941578321119e 0x1b9c0c48ae31232 0x24fc0918915031a 0xc75c891d0f06)) (q (w 0x251c00385b91286 0x372a001c91105fa 0x118c7594005828a 0x48e3bf8642800f) (w 0x32d20c4c77b15f5 0x17d4629418b8f02 0xaae2fa8d44831b 0x330a17ec5f51a65))))) (q (q (q (q (w 0x1bbc6ba45b98e22 0x176e38d8e268b97 0x338a2efc6031a99 0x17cc67c46438e12) (w 0x1fd638789bc8f1f 0x321a1d2c1530749 0x645b348058e5a 0x2056344885c900f)) (q (w 0x37e241ac6e91a6d 0x10f44e6485d8e36 0x22b63758b2c9137 0x2342467c77f1581) (w 0x2c63248d18f02 0x24463818a6a91df 0x33c248ac16116e5 0x1be46d349198e12))) (q (q (w 0x24a61378eaa923b 0x3072496c6f91d21 0x1b9c64649318bee 0x24e637e8c8e926b) (w 0x237249fc70315e9 0x1ba469c48dd8dfa 0x8f610c823c9287 0x350239cc73b0e71)) (q (w 0x2e4c710473b8e22 0x17a436685ec928f 0x17b614d87928bd3 0x23ba3c7c7050f1d) (w 0x1b9c488405980b2 0x8f6374823c8f27 0x251a477c6eb16a9 0x2c8465849118df2)))) (q (q (q (w 0x251e5f0871b09e6 0x35da4dec7051ac5 0x135456249c58036 0x4c24e6c6f10a7a) (w 0x29ae3ad871d8e3a 0x184c3ea86270cc1 0xaca432c00310ca 0x1df45a542b3833a)) (q (w 0x2b0638a8d2094f3 0x1d6a562c9f11a7d 0x7e2571c63d0682 0x259257ac0550396) (w 0x208a57dc2b90352 0xf12590c0d7019a 0x80c10382230732 0xf361e68055036a))) (q (q (w 0x13cc278847d15b5 0x3a9426282bd0d82 0x3cc1e688230536 0x5ac0c08afb1642) (w 0x13e44ef43cd8572 0xf360c089ed079a 0x15663e888370ab1 0x38ea41bc0cd01e1)) (q (w 0x2b6e1998b9106ee 0x344a57dc6f91be9 0x1ea596cdb90dba 0x14fc2694b3388c2) (w 0x2d56219843f07ae 0x15262a7854913bd 0x152447f8547121d 0x1c0438189868a8f)))))))))) (q (q (w 0x2d9e0e381f28a93 0x188c5b9cb590101 0x2eae3718c22973f 0x32b43118e0b0b7d) (w 0x27b456d8d8913d2 0x141c4e889891756 0x352c75280cb0dc6 0xf7c6dd88fb13d6)) (q (w 0x6641818337077e 0xaf426889e10a32 0x13042f68cb90bc2 0x279c37c80130536) (w 0x5ac4808175125e 0x2f6cb2d177e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,122607224676495),(3,138554573168781),(4,14794586003383372529668),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(21,7674638256168252850309),(29,108203214755541699262603271),(35,113260906021007),(44,1040456870329131143),(46,936857587298738309),(54,25942836127355921462632720756362311845709443399697),(63,3189150858733221330172583010611119795462086660),(64,14020088513050473963580),(65,26125523834744210752942738446213621525698821931025),(66,370272078236985594391291418254612587675654),(75,14093884494345342009403),(76,53199193175658590463164552),(79,1491011),(80,8892344050210917433480),(84,130869245464505973024653331),(87,1376313),(88,67),(113,999917328669073543),(124,67103094659984316997820566),(126,9372081014208897974367),(127,9408911461862038323366),(128,3189390417520020448685580660267959151621275666),(135,15369732311),(138,9445872513900143747292),(142,2576175538829464527169595507990557),(145,1148557008569901229),(147,12953313430),(154,19608019637851744244579809760379093014),(155,107598678058756989990314020),(156,86441664311034065799340054),(160,1108007568822427798),(165,5152281742740121736583994464714894),(195,1153027620230922301),(196,1148557009375518910),(197,1148550411231920335),(198,1612345298226036774),(199,1135039063399309484),(207,1315079681447600132),(208,1315106069726666756),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(224,1324087980348203014),(225,1324114368627269638),(236,819750800968704134),(237,1035927981531660455),(238,1035923583082487942),(239,1035927981531652230),(256,14499618255385133416482),(286,114861087508177387602190381),(289,93696104703966975552249871),(291,1843405),(293,128452426897000134244352014),(298,105014636109975),(301,131957436235919),(336,837769598330101906),(341,1612349146651205670),(345,762606126775057607192802918405),(348,12617949348),(353,1107989974220185750),(356,11437260579666835849238),(360,1044961022799282309),(363,104465886920854),(367,14093884498194169839678),(376,130870721258093759498174490),(380,16980385988),(382,1612345298225651719),(383,11074273413),(402,117268165960611931365933084),(404,8633945525139679756445),(406,8633927506343123763357),(408,9335106447525364908189),(412,3121511),(415,9261116804849248575650),(418,5152341179579961632288473840107670),(442,8633945526239057166495),(443,9408893426020367302818),(447,106113543618696),(458,75566866777478066511241399),(466,26296534901074886576562205),(486,633902075316244825406824521854),(488,16980345047),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(499,1044949476517675141),(508,108202698242201285713911815),(510,1468220762757849094),(518,122060220784775),(521,1035945575865442438),(526,1040449725517054102),(533,93091568025198314727579668),(534,9076838516396282683542),(535,123314603042287727034376258),(537,923326993851793540),(540,932334193106534532),(543,986377388634980484),(545,119860593524899),(551,703177750449056501326776868884),(556,16376283341),(558,108313439240333),(564,108203214755541699263078479),(566,9076653868811560542377),(573,9371954918370355814558),(605,1801489334743490578),(612,1228933),(614,1802436),(618,16846323932),(631,122060220711062),(634,123709488226454),(649,15101075592),(650,9408884439714383601799),(673,14093884494344469831742),(675,1144031963700273247),(676,14362787959),(684,2555846082366163931527589801771038),(705,11342626949),(707,1108003719927685303),(715,12282232967),(717,13245334269153927553118),(726,15436906723),(732,9408924972110828724393),(740,1062977070777794724),(741,9445872508951535780027),(743,30225580658762184805892100),(749,118210789040263),(750,8855513643798457016494),(751,1085494515534733448),(752,12148162724),(753,1720497661725851710),(756,1071984270166769830),(758,8265010639267106545760),(778,13134604256868827963428),(792,2271899778577775274351287710793772),(793,1071984270166999255),(795,9445746398265760932000),(801,14093884489946423025695),(803,125906363785380),(804,1080994217999302828),(805,1135039063399170220),(806,1135037413527748780),(815,13503521126143398363182),(816,13503584177088541343790),(827,1144046262788341966),(828,1080995317645164718),(829,1144046262788145326),(830,1144045712428351662),(850,11437508280944943357974),(854,107598788793268476805161028),(863,126035018231867610875183154),(910,72544293960510362747142301),(924,8376944686985294753913264056713253),(925,631425591586592153365460287678),(933,1153027620231151775),(941,1153060608667254972),(943,1148536116574019782),(949,1720444884026638398),(950,314470018906806646048475709472),(954,1153061708313116862),(955,8486322015906839584791),(967,13208440776058035019846),(969,468407350286786580),(972,14351864145614343290884),(973,77380661420849021798850743),(974,14647012050793696116740),(975,1153027620096827559),(976,14352044302795457003554),(977,14942159955973048942596),(978,15089914065743839068194),(979,1032479775975929095683020595220),(980,103670074928321627548999702),(981,8302039248048467902494),(982,3547445),(983,3137845),(984,3318031),(985,3547409),(986,14352044320389790793794),(988,3219733),(991,3547421),(993,14765711541),(994,3547423),(996,3252517),(998,3252519),(1000,14499618272979467206722),(1001,14794766178158820032578),(1002,14610298719827390726178),(1003,14905446625006743552034),(1004,2287643992259098345492),(1005,14942340130748496445506),(1009,15369732229),(1010,3449141),(1012,1900382778440220093735358648225070998687973622632926986244),(1013,2576175533992432943526184682405926),(1015,3137847),(1017,3547447),(1018,93694961046367352297766943),(1019,968387732626989206),(1025,3547457),(1026,1148555906575147164),(1027,12148080787),(1028,3318085),(1030,3252551),(1032,3252569),(1033,129202415255684),(1034,37480722203630075017445425),(1035,14610298737421724516418),(1036,92368775725188),(1037,1026900988382969956),(1038,864771401797632064),(1040,1134987379439861884),(1041,1143994578694602878),(1042,140754468831452),(1044,3514711),(1045,9445881516150522241214),(1048,1080944183911415920),(1050,14020088513049668231213),(1051,14429716627),(1052,963850593599782998),(1056,3514721),(1057,819735405523927094),(1058,16376283229),(1060,3416421),(1061,3449189),(1062,3481957),(1064,2535593389368748354153079787421732),(1066,3449191),(1067,3481959),(1070,118210789040294),(1071,9408947495606859612326),(1072,1720444882952659003),(1074,980486596373007170792585642030),(1075,1035908187637710950),(1080,3481969),(1081,1008886589873487968),(1082,124826092412252981700476978),(1083,810728206269186100),(1084,657604719426961424),(1087,3121529),(1088,14429905059),(1092,1876183),(1093,8634116662475879710870),(1095,9224480056518695641235),(1096,96718751334932021088878623),(1101,77078319244940828349309135),(1102,3137893),(1110,14020097521897922011165),(1111,8486470663287281696936),(1116,1873562323957645368),(1117,38884624925633510633441467725497163912),(1127,631425893227580086235621040293),(1128,1148557009375469730),(1133,11342708886),(1134,314471832664470946167356915743),(1143,314474553264218049226603929629),(1149,1099003665552130198),(1150,711649014467035166),(1160,120958427218088),(1162,309521886338924824917369618461),(1164,115463853326510728799461423),(1166,8633891475896837357725),(1168,135252212596871),(1169,864791743903596608),(1171,14020556910502270107708),(1172,77379812613877415105822880),(1174,141304224317621),(1176,115466288296759797763022903),(1178,35667148894162008299274269),(1180,314471832664470948366917042207),(1182,292188911957334103418732937248),(1183,35062685984358542472372253),(1185,940942028867007175288410374204),(1187,64987068539191157731655734),(1193,132506655137927),(1206,139103321735302),(1217,70126147096801536703266948),(1218,1134992872366907445),(1228,77380661420849021799112919),(1229,132506520920200),(1240,77380661434359820882550991),(1242,132506520920197),(1243,9408965508355497320607),(1244,887309742778802308),(1246,314470019275912684102266372134),(1247,1085495068646211720),(1249,8560329705973257527465),(1250,8634058124478226407589),(1251,4686035992508094652447),(1252,1040424433796546693),(1253,76171218997795045942567068),(1254,140754468380829),(1255,9408893443614701092999),(1289,96716463916146683877261343),(1290,96716463916146683877253149),(1291,1103508366972870824),(1292,123159665180736),(1293,123159665098806),(1294,14093884498192558907423),(1295,1720444882952806462),(1296,9408852908468268966048),(1297,13171484234767120597040),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,14056855885013754445856),(1302,58337681405923517195878537),(1303,1071984270166614182),(1304,115457101795695841719935038),(1305,77380587633871627382128813),(1306,93696289450634738238152726),(1307,7748648029807043665456612791214102),(1308,93696104730989123407880214),(1309,93694961032856553415680031),(1310,1153061709319864540),(1311,1148539965200285846),(1312,17114521759),(1313,3383679),(1314,3137917),(1315,314474553190408551085539557407),(1316,83021986971678),(1317,16376283269),(1318,3121521),(1319,2576175539736601708340871393149008),(1320,123705729663112),(1321,108203214782563847118823494),(1322,3137913),(1323,9408979022452780179644),(1324,2535603292888877994092713793224736),(1325,2271904730338006202848682145497134),(1326,106113677393950),(1327,675614717339238430),(1328,1153054010859307228),(1329,9408979022453115945148),(1330,2576175533993503016825790451154975),(1331,9408852909568585900192),(1332,13577312605488175251504),(1333,633901773527669423098173849757),(1334,1148518521434792086),(1335,1148518522240098454),(1336,9003074083391570215081),(1337,1387138925356941332),(1338,13245199145770534174752),(1339,9076843046387410722982),(1340,9408979023553500029150),(1341,314470019017617731374211907616),(1342,127008023134358),(1343,14093884498194169970782),(1344,1108009217821393055),(1345,134155519803597),(1346,14093884498194169970750),(1347,9445881522748867313852),(1348,14765670581),(1349,6863004042621361627236),(1350,15101075625),(1351,14093884496543291547703),(1352,3137857),(1353,1026943867390058592),(1354,869283249371987996),(1355,1107994922022486151),(1356,2629943),(1357,9408830389920510238877),(1358,135806062133429),(1359,8633945523490613698722),(1360,9445818439364976648352),(1361,1153054010859290784),(1362,314474553079800153585719427120),(1363,3023207),(1364,12987512183940916576288),(1365,1153060608666992819),(1366,1153060609606779068),(1367,2150158270771006118241827568320546),(1368,134153036538003),(1369,9445818439365111021737),(1370,968383332164452484),(1371,1153061705292841119),(1372,9445872513900344999997),(1373,16376365271),(1374,14429905065),(1375,855784545856962695),(1376,9445881522747390484639),(1377,1107989974219931795),(1378,1026940575633997924),(1379,5192923329947815094563755007525026),(1380,87421711614087),(1381,16980345042),(1382,16980263069),(1383,92369782546462),(1384,127557107761288),(1385,1053947328648847525),(1386,3416373),(1387,9445872513900143747260),(1388,1679517),(1390,855784546259771542),(1391,9408893424920318804130),(1392,314474552120375780576875249695),(1393,9445872508950931742893),(1394,810736450055700532),(1395,963858837386477632),(1396,8892375584755768656008),(1397,88521222914112),(1398,88521222914078),(1399,127554691555464),(1400,3449209),(1401,292188911957334104518513066016),(1402,1044935730206638215),(1403,2393611569476002937898222418657297),(1404,2393611566754480975206260221927453),(1405,1026920232789540996),(1406,123705595445384),(1407,3383655),(1408,14093884494344268505150),(1409,8523395679379461947524),(1410,9335052421375286984858),(1411,1153061707440586911),(1412,9371806280889343991966),(1413,2576175540341064627155385100779568),(1414,127005405552775),(1415,1144045712428294318),(1416,77380144857964063808397509),(1417,77379886544987041975279776),(1418,9445872513899808129203),(1419,9224371956933029240979),(1420,633901773896676373164203933900),(1421,9445818439365110866080),(1422,12953297032),(1423,118207634505758),(1424,1144032512986611838),(1425,1143997327339405366),(1426,1085473624411127944),(1427,2393485284176568275008929151631392),(1428,309521885637763895933809229853),(1429,13909408048608417906748),(1430,12148088965),(1431,74357940935342691024781490),(1432,10738647185),(1433,995390086119030925),(1434,134155788238981),(1435,2576175541550174941234547688718396),(1436,631425893486041697988612956322),(1437,96716463916146683877392415),(1438,93696436785893249061896230),(1439,1071984270166909094),(1440,314456417236916848212670988320),(1441,1876178),(1442,76775091584784699926102177),(1443,127558718603428),(1444,96718751479049957943935007),(1445,9445881522749001547998),(1446,314473645684251975838515740710),(1447,14020592970635370512500),(1448,5111771407403575510474127448834244),(1449,9335106447525834768546),(1450,5111771402566986473007961231900804),(1451,93091568025198314727579684),(1452,107598936367221066481573924),(1453,76473561146694288360972484),(1454,93696104730989123407880230),(1455,93696104744503220824875046),(1456,11437553318590417379366),(1457,8633900483645847994530),(1458,14020097521899197530204),(1459,6494042136800291520647),(1460,14020097521899197399100),(1461,314474552489270129104798400543),(1462,633898146528692003996467200157),(1463,981890832444645522),(1464,8855464076159572877366),(1465,63145550647122476797166260155119534116),(1466,2352920464969264934159934936055828),(1467,633898146676441616215547707565),(1468,9445818464106941382829),(1469,5192920853161189796119410466488524),(1470,1148555905367113890),(1471,11806713380046312505376),(1472,520014597561169297226174272228399463759921),(1473,5192920853161189796119410466226348),(1474,139103322128580),(1475,114852565098911131373248581),(1476,5192923329948036532075826305982661),(1477,1098981675453816996),(1478,70730683680981960566825122),(1479,107598936367221066481573956),(1480,8633945525140149616802),(1481,134152566751405),(1482,9335097462319832473764),(1483,14093884494344268267571),(1484,9408947493956786569375),(1485,9224227824150620070042),(1486,9445881522749001547966),(1487,7708197100478817968401885266673700),(1488,8117414157133750182035),(1489,7748434239113395355795),(1490,824246153520529555),(1491,936835043887792261),(1492,8892267485169968095374),(1494,1114145),(1495,10671595670),(1496,93696104744499372399837215),(1497,2352920464969264934159934936088608),(1498,114852565098911132782731356),(1499,135254830145686),(1500,114852565098911132782338093),(1501,9298023808193998979227),(1502,76473782561672966145056988),(1503,1384608),(1504,96718234826099057001496593),(1505,7084252354570109820981),(1506,76171329511625752231428252),(1507,1802309),(1508,16376324292),(1509,14093884498192089227295),(1510,9445818464106941358256),(1511,1153060608935756001),(1512,14093884496544566927454),(1513,633898146528692006745246269599),(1514,1144019871287582878),(1516,13171538285660035973180),(1517,9076811512392852299974),(1518,42540407589468783513700220804445634732),(1519,1108009218089869510),(1520,118210789040275),(1521,9408965501208202059959),(1522,869298644079460476),(1523,12147204133),(1524,1144046262788087982),(1525,2576140873485644109582156943425570),(1526,8855301951524280041616),(1527,91819959566471),(1528,1098977825619255429),(1529,14093884498192089145375),(1530,108203399286036679835312198),(1531,1153045214430601376),(1532,1153060607928934560),(1533,9445818456959444705440),(1534,9445746393866908729503),(1535,118209782243382),(1536,9445818456958974943392),(1537,74357424264358147099336872),(1538,1310853),(1539,100616589467780),(1540,9408979023553499766974),(1541,1605725),(1542,9445602264932722991264),(1543,633898146528692006746655572128),(1544,108206203191132585085124646),(1545,1148524020133937318),(1546,14094467253),(1547,96718751334932021089067056),(1548,77380476926381189179605116),(1549,9076843046387410083975),(1551,15235195044),(1552,14430011573),(1554,15348200036564627947600),(1555,8855256897381701705751),(1556,14093884496542821785631),(1557,9371810785588952809630),(1558,9298023808193663434908),(1559,125906229543045),(1560,1108016912255041711),(1561,13154820275),(1562,1107986125795221654),(1563,2576145825245948775514051426254880),(1564,108203214782563847118823462),(1565,77077654900917355112841366),(1566,1112486974831378579),(1567,1044962121102721159),(1568,1148541614467727510),(1569,963870386419851397),(1570,8302034753246813479069),(1571,100615380787239),(1572,111225861386506744800010288),(1573,141302345474184),(1574,14130498728526183006240),(1575,9445602261084432236694),(1578,7708197100478707247403394881036341),(1579,15503909011),(1580,1085494518890414216),(1581,633896030576466281221019943071),(1583,1153045214430232671),(1584,9335106449725394895010),(1585,1135011022027219100),(1587,9445881518900173586611),(1588,869295344537821334),(1589,14429905056),(1590,1085494518889906311),(1591,9297978754048064987190),(1592,633902378211998707192077582498),(1594,140200014946463),(1595,9297978755151536250903),(1596,5192928282312435154891671529078943),(1597,14429716639),(1598,7896021713497137275014),(1599,14093884498192089202719),(1600,14093884496544566927422),(1601,1720444884831944766),(1602,11437553330685045284895),(1604,77077654900915705845399702),(1605,16376283205),(1608,1085491218543353992),(1609,100067638255673),(1610,77380661380311127124476073),(1611,8855473082259450224692),(1612,1144014365272825887),(1613,51512453065616208219943843966514274335),(1614,8560113498003617153156),(1615,1098977826827477125),(1616,1098978926540431493),(1617,1139511323186765957),(1618,1080989266974941236),(1619,1144046262049292393),(1620,1080989267109158966),(1621,1135039062794535017),(1622,131956831232101),(1623,810733703222796349),(1624,63777589254200074196631684),(1625,16913301621),(1627,950367834143244420),(1628,990891434696556676),(1629,15302295669),(1630,824257697989820468),(1631,96716463898131735477739549),(1632,5192928280801167231442936556495010),(1634,9445881489758954578080),(1635,9445602261084499468448),(1636,14094388902452215595070),(1637,213310356627460),(1638,126035128867289459990429732),(1639,107600485893721058859302980),(1640,1080994217999302821),(1641,9445881522749001416894),(1642,111225344864159682825683021),(1643,968371787091099795),(1644,968373436358566035),(1645,93696104730989123407626259),(1646,15101255839),(1647,1080994217999442092),(1648,9445872510600199241915),(1650,936862535100989575),(1651,1148557009375502556),(1652,139102315258013),(1653,140202162667727),(1654,16980263117),(1655,981897982156210240),(1658,1144034165945630846),(1659,9408979023552426025150),(1661,115457101795695840444506143),(1662,633902075796053850299794063534),(1663,968383331761438748),(1664,122060220391559),(1665,8560329682331811217544),(1666,107599010140684363347304516),(1667,1148524020133838998),(1668,1711506404651393084),(1669,14020097521898996146236),(1670,14020088509750529458235),(1671,14020088509750529450013),(1672,127557308579973),(1673,14094344325),(1674,14093884496544902029359),(1675,9408979022453853921468),(1676,9076766473646994022559),(1677,127008492937426),(1678,134153036554421),(1679,9408979023553701462238),(1681,14020088509750529499195),(1682,8228216236355917185054),(1683,487337520944197132207103449395312938311712),(1684,77380661380287484403196064),(1685,77380661380308928101482672),(1686,107598678076773038438522948),(1687,8892402629997260832913),(1688,9076870068535266418903),(1690,8228216230858358964254),(1693,108312969494662),(1694,96718677547955176494858271),(1697,15503909014),(1699,14094172729670101811294),(1700,122060220710935),(1701,9298258014618626179228),(1704,77380661434358721370620077),(1705,9076653868811560337447),(1706,70730204196258027511496836),(1707,131956697530473),(1708,74357830281905344559374511),(1709,981902380337037398),(1710,34894767841059528424976400193305442996530736103458),(1711,9408947493957323702462),(1712,118211594346631),(1714,124826276771579287373799446),(1715,631423777865834847792350462114),(1716,15237582629114894598206),(1717,8892402622299001897102),(1718,15503966423),(1719,1044962121573073032),(1720,1085494518219407496),(1721,2576175539735826751410799204818976),(1724,2941239),(1725,5192928282312693409309253218615455),(1726,9076883579334148350118),(1727,14093884496544365264951),(1728,8228216242957416915008),(1729,77077913385045457242562722),(1730,8892384591956164354210),(1731,134153036538019),(1733,1080983771162443888),(1734,2393485284176568275008928950255638),(1735,14429888645),(1736,127008492937366),(1737,1108003719927685279),(1738,100616656650375),(1739,1085495066833854599),(1740,72544109475047531231707272),(1741,127557309087877),(1742,633902378359595187678180262094),(1743,122060220588167),(1744,1040435979809603750),(1745,8818588628804915822788),(1746,1153061709319905485),(1748,16577888476),(1749,9408924972660920205478),(1750,1468220762757849127),(1751,93695551342177711003418671),(1752,767558491468895913001336619015),(1753,140202431144134),(1754,9408947495606859612358),(1755,114852565098911132446892085),(1756,99517749076101),(1757,134153371984027),(1758,1153045214564835488),(1759,1153045213557817503),(1760,16376324229),(1761,5192928283521803777459651633201326),(1762,63145794036039534005949776665151807545),(1763,1310865),(1764,100616589541508),(1766,1035950524204638342),(1767,1153060608667295932),(1768,76473450475217251263070368),(1769,633902378470239620021729198242),(1770,92369648279684),(1771,21103644591356310488466181658901839906),(1772,14020520895449146540148),(1773,77380144830940816776732848),(1774,127557309071529),(1775,10738647175),(1776,10738720903),(1777,92369715257374),(1778,14362673249),(1779,887308094182588581),(1780,1134999475543875677),(1781,968366288995926148),(1782,14429905031),(1783,107603142224867673034735684),(1784,10738606213),(1785,1108007568553951415),(1786,9003038028203050729604),(1787,108313170821254),(1789,855784546259615879),(1790,896308694622478468),(1791,950348591616041092),(1792,14093884491596093440062),(1793,115457101755155197662339103),(1794,93696769065980654686494770),(1795,131952670482535),(1796,14429520007),(1797,13171538282360964087868),(1798,1310855),(1799,1157533419083047045),(1800,131956831748201),(1801,12617949362),(1802,9003074085041173471396),(1803,14093884498192559169598),(1804,135254360244374),(1805,1035923583082487959),(1806,115457101795695841719861327),(1807,134155788320978),(1809,69520245214845237038596230),(1810,9445818463007429894320),(1812,107598678099293235598630948),(1813,1153054010859307168),(1815,1802373),(1816,3088695),(1817,134155184259205),(1818,11342708869),(1819,1098986623591686278),(1820,1384598),(1822,9076870068535266394319),(1823,711647912471830561),(1824,16577691858),(1825,999920077985431702),(1826,1053966022494265479),(1827,16376357019),(1828,292188912105083718936683905080),(1829,4353940567533753491512),(1830,1013431976714305681),(1831,100617462030469),(1832,9408852908469007302810),(1833,1148545463832297679),(1834,125906699329705),(1835,9445881521099398504670),(1836,767561212105432901075004178454),(1837,1044962121572974728),(1838,9445881514500046700703),(1839,9445881516149314142367),(1840,1139548160517439645),(1841,262473513614020486332888137732),(1842,16980386002),(1843,9445746397715132317841),(1844,1108003719927685270),(1845,15101075606),(1846,10671538321),(1847,92919404085393),(1848,13221757061),(1849,1148544913002610895),(1850,108207678930658481849253958),(1851,14093884498192558989367),(1852,5192923331761572821935160869372066),(1853,1108007568822427783),(1854,1013431972687224913),(1855,15101173956),(1856,1108007568553951367),(1857,1080994217999245484),(1858,96717644530285399425548319),(1859,1139534415682830529),(1860,9076766473646993891463),(1861,9445746397716004724893),(1862,1099008067021611234),(1863,93091900089111838659616788),(1865,762606125446892033885715275796),(1866,114852565098911131373051949),(1867,122060220711095),(1868,16980304077),(1869,16980304029),(1870,1085495067438252168),(1871,1876188),(1872,1032479775975929093483795988525),(1873,16376365275),(1874,118209647952019),(1875,16376365203),(1876,1153061706366836926),(1878,1855547925448163384),(1879,132506252263593),(1880,1876115),(1882,127557309087913),(1883,8302025739450421870751),(1885,10067443745),(1887,9445881516150992003248),(1888,9445818463007429746864),(1889,127558718456006),(1890,132506520838351),(1891,77380144848956864486310063),(1892,1044962121103302792),(1893,96717644530288698296041501),(1894,5571511255235857735735),(1896,15100797064),(1897,2535593389368416137097924655177757),(1899,9076667379610442653865),(1900,1108003719927611575),(1901,14899929271),(1902,96716463925156082222358557),(1903,12282405028),(1904,8892402629997261234352),(1906,9076843046387410346119),(1908,1044931882184417413),(1909,139103322169525),(1910,1400684363083743288),(1911,134154580041892),(1912,15100797078),(1915,15369732306),(1916,262470492332655769768214151186),(1917,11474446838078146199614),(1920,1153045212618539184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2719865,get4 s2719865 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2719865 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x111c13482c70105 0x1a3438f874509b6 0x22542ea8c390d16 0x1f1457f886d10fa) (w 0x213c4238849109a 0x278431185a91c52 0x6640d589e913c6 0x17c4327866b0ce2)) (q (w 0x7ec12e81f30dc6 0x2e441d983bb13d6 0x27944f38303066e 0xc387814f125e) (w 0x12541348aae8107 0x1a2c3468d0f07ee 0x214c43688950baa 0x13f42de8ccd109a))) (q (q (w 0x27ac6a585a90c46 0x8dc4f189e90c9e 0x2c34592825d119e 0x17c41bb83df0a32) (w 0x13445448a9f042a 0x22ec0cc81a30dca 0xae44f086dd0532 0x2c40418e55057a)) (q (w 0x24bc4f289e70df2 0x5f445f817511c2 0x2ec5df816b1202 0x26243878049008a) (w 0x3cc06b89d101aa 0x2cb42f6887300aa 0x22743b540838006 0x16a432882378b76)))) (q (q (q (w 0x2c3459289e313d2 0x134454f85f107be 0xa6445d81990dca 0xaf415c89e10dba) (w 0x24bc4f386f91caa 0x35c4e885550092 0x240404189ed06da 0x3544c48bbf02d6)) (q (w 0x17b4439805501e6 0x2c944f442c7965a 0x7cc0d589e1023a 0xb1c19b83bb13d6) (w 0x23840a7808313da 0x2efc0b5890102ea 0x262406b89d10092 0x21cc02a80f301aa))) (q (q (w 0x38a2041cb2d0bda 0x7ac07b42c79c16 0x1ac0fd44fd8776 0x104c6cc45ed89fa) (w 0x2a7c5b38214908f 0x352c5aa844100aa 0xcd40ca86dd0536 0xafc1998337064e)) (q (w 0xcce59686f90572 0x211a44ec3db16a9 0x85412b81c91706 0x3346a584410876) (w 0xc9c1df889d0982 0x64459686f9066e 0x7940f081a30356 0x12407b817d163a))))) (q (q (q (q (w 0x78619981e301e6 0xaf471b8c2118f9 0x3cc0b5804903c2 0xccc37c81e301ee) (w 0x125c3118a4e83c3 0x276c4ee89d5117a 0xddc1e684f913a6 0xf36659817d078a)) (q (w 0x125c3118ccd1849 0x211e27c89db117a 0x274a467c4f913b9 0x193c467884709f2) (w 0x17c41e683b904ba 0x2a7c10a88bb161a 0x6640418d4b0882 0x2a2428c82990346))) (q (q (w 0x5d40f081ab164a 0x114706816b02fa 0xf5c02a80f301ae 0xaf414d86dd09a2) (w 0x1be41998191165a 0x19441b68a7a879b 0x27544ef88bd092e 0x13e450d89db11fe)) (q (w 0x1d5c2a383c1161a 0x192406b83cd1a2e 0x53c0be816b01e6 0x14647068055164a) (w 0x11642688a8907ae 0x347436b86dd0536 0x20c59686f9057a 0xccc0d181ab0322)))) (q (q (q (w 0x193c12e43cd83c2 0x27644ee8215108e 0x2772423c4f913a6 0x211c27c88df0a3a) (w 0x20c06b8045164a 0xc9c0d181990322 0x6ac19b84fd066a 0x3dc1d9817d0be2)) (q (w 0xf342f681ef01e6 0x211a45dc33303c2 0x352c592843b0122 0x227428c84c1019a) (w 0x5ac1d988bb1972 0x7bc07b80f302fa 0xcd427e85ed0be2 0x7841e68337064e))) (q (q (w 0x6440cc81ab0346 0x1be459680830666 0x1b24360842c8107 0x7be14687ea83c3) (w 0x5c008801b10f1 0x18dc2d04327918a 0xf3629b875c8667 0x17b611c82450d1d)) (q (w 0xb341658039018d 0xfc02184ee8c6f 0x211e52a871e8fd7 0x227637e82e5143a) (w 0x342b280dd1605 0x189c55748bb8032 0xc2dd85b7089a 0x1c5c2028bde94f7)))))) (q (q (q (q (q (w 0xdb406182c895b7 0x1761f5805c961b 0x2d5639485510ec9 0x2d9e64c82e70f51) (w 0xc2a88553155d 0x2eae3be8ac09707 0x2f5e36286d909a5 0x1b203fc00300fd)) (q (w 0xc5f5406d8006 0x1e66001879897d7 0x1e72004c0030011 0xc3d1479d8006) (w 0x1f5e00187d68f47 0x1f523d2c0030f49 0xc3d047d58006 0x80600182008f43))) (q (q (w 0x2aba60ec0031ab9 0xc3f44aaf8006 0x308e0018dd68fd3 0x15ea001c0031cc5) (w 0x1ac45cb4c258a0e 0x18f401981b88d63 0x1a740fe84290c6a 0x3a6c4724b978c1a)) (q (w 0x314e03581fc98a3 0x1ac40ad82e916e9 0xd842a787690d4e 0x1e8c3e781c298bb) (w 0x30412285d30f9f 0x153c6b28b61014a 0xf4450d4c65944a 0x262c2fa898c98e7)))) (q (q (q (w 0x10a41f58c9c98fb 0x321e03580f315de 0x1ac5cb82810309 0x286c4c98e9b177e) (w 0x16042448683190e 0x3272341c5f10c9e 0x1ac0798aef1c5e 0x1a0c2c4851918e6)) (q (w 0x3ca341c5f10b02 0x2af44ee4b9781b2 0x13e46328683132a 0xa8c1cd80b10e3e) (w 0x1a9c16f876b0266 0x1fec012854f0ed2 0x200442087ff15e2 0xd8462e82ad0752))) (q (q (w 0xba4157468382b6 0x1da435386830fca 0x1a0e1b0854f0d62 0x1ffc3f2c2e90751) (w 0x1a0e1b0815b0d06 0x11f4400c5070af9 0x2edc2678c7389e6 0x36438d84bd0de2)) (q (w 0x13e46328955129a 0x4cc3b089630e3e 0x319605880af0b02 0x1daa643c5fd1a61) (w 0x1da435382df18ca 0x2bc43fd83610a9e 0x2b5415780250ffe 0x1a0c05783a90ffa))))) (q (q (q (q (w 0x1da435386b102b6 0x1a0e62e83610a9e 0x1f5a62ec3e913a5 0x204440b4c658f46) (w 0x323651782dc9023 0x1f92341c6fd0d05 0xd8434188a71006 0x17cc4de468382b6)) (q (w 0x4023f2c5a90ca2 0x1e8c3ce87d70f7a 0x1f543e681c08203 0x4400b88728383) (w 0x2d723dec9e70036 0x6f432e836b1df6 0x1c6c06f84f08f9b 0x2ce460449bd898a))) (q (q (w 0x7ec01681f49673 0x2c5636b8b14991f 0x32d637e86ff1401 0x1b6c36886050bcd) (w 0x2e360c98b8c9987 0x1fae06b87eb01dd 0x1b3c671c0d905b5 0x20cc2904cf18dba)) (q (w 0x942e745218f6a 0x1a2a2e7c2af0562 0x290c32b876508d6 0x11ae441887110f6) (w 0x20ce101820d068d 0xb5c64481c516c5 0x33ce56f877896c7 0x285267cc23300f5)))) (q (q (q (w 0x34761ac82cd1532 0x257a216c7190859 0x17e4690ca0304fe 0x186c25786989a63) (w 0x17f47464d338c32 0x34de30e86190dea 0x1fcc16680bb1a85 0xa34381871f110e)) (q (w 0x35b269cc6e705ca 0x10f41be837b0afa 0x34e44c84d3f8882 0xd3c27c8d5b1a7e) (w 0x110421b843d0f7a 0x187c37887569a73 0x15941cc4d3f8c32 0xb3405d84f11882))) (q (q (w 0x1c0c38f88870fe6 0x83c4c882e5051a 0x1b04373834f0426 0x3640f04d418d8e) (w 0x239a0f0cd4112be 0x14c451487410642 0x31fc2d0889f0a32 0x282c484857f0e46)) (q (w 0x110421e837d06f6 0x17ba6a0c9d9069e 0x2ec52885e70836 0x2d7416689090376) (w 0x1c7c44387f31476 0x35044c882e5051a 0x1b040f089d90e02 0x1b9c1a7861d0c36))))))) (q (q (q (q (q (q (w 0x351605d80f083c3 0x1c7c44387f3059a 0x26446a6c2e5051a 0xd3c26b87011a82) (w 0x31041cc4d418dce 0x83c15088bb015a 0xb4c6a142a18426 0x1c5c25e86df0542)) (q (w 0x187c0f08d411ab6 0x1874220843d086e 0x281c1da8d390546 0x7861db83b11a7e) (w 0x34c4150cd3713e1 0x31fc48441e183c2 0xaf471b8c3285a7 0xed41dbc6f91c1a))) (q (q (w 0x7860f089790762 0x257a45dc1e912bd 0xb72619c2b90352 0x1d5a698c29701b2) (w 0x34de30c861f0de6 0xae407b81eb0369 0xed41d88c330412 0xaf40568812836b)) (q (w 0x6d437b8e0d01e2 0x2b61da83b11866 0xb941468eed0599 0x2ec06a8991036b) (w 0x15450180f50bee 0xed41a7895f04fe 0x1b9c0f089fb0dfe 0x35320f5c0ad12f2)))) (q (q (q (w 0x27ec2fb86e70dfe 0x34e606580f09867 0x9fc5018c331322 0x25e40f083b5069e) (w 0x257c0f58813015a 0x32c06a8812815b 0x7ae71a895e83c3 0x3482056c3b5015a)) (q (w 0x1c8c5184c338bee 0xfa437a85c49463 0x2c2a690c61d0c32 0xcdc3ab4d418ca2) (w 0x1b8c3738a0712f2 0x1c7a19bc6190c3e 0x35363918b2b9656 0x25e26a7c2d91321))) (q (q (w 0x1c7c3738d5d876e 0x14bc51e4d638dfe 0x35de3158aae9aeb 0x2a244c8889d12f1) (w 0x281c29f854f1db6 0x5ac69f89090afa 0x10dc0ba83c10776 0x282c2c08441087a)) (q (w 0x386c16d4d3f897a 0x1842894d8985b2 0x1d5c1dd8bbe9b33 0x18643bf8c090d82) (w 0x187c30d80ad12be 0x125c54689e69b4f 0x1c7c44188710d22 0x97c6d38a070c46))))) (q (q (q (q (w 0x110421e827d064e 0x257c13f8a03086e 0x369e3728c330dfe 0x1c543b883c1177d) (w 0x257c6d382e51322 0x369e30f861b015a 0x25e41de83c1076d 0x13f42f04dcb9b4e)) (q (w 0x1b440418181078e 0x2b44af8dcb0ee2 0x369c4bc861f0c36 0x369e3058d2089fb) (w 0x13e44ec4dcb93e2 0x13f46e5895e9baf 0xcde370833689fb 0x6041e387510b49))) (q (q (w 0x1d46244849713ce 0x1c7c0dd82e51a9d 0x21bc57f8af11872 0x2b143a88a6910d6) (w 0x1b2437986ef12f2 0x110421e84370d82 0x38d40f04751866e 0xb5c0f380f49a9f)) (q (w 0x1c7c17289911a9e 0x125c29789e69bf3 0x37e4441887114d2 0x1d541dd8be512f2) (w 0x97c19b87510eae 0x2b430c820f0c3e 0x110421e827d064e 0x281c3288705086e)))) (q (q (q (w 0x257c13f8a031866 0x3d219bc4fd1416 0x1d466a782d7145a 0x1d444c882e51ab9) (w 0x29a44378af11ac6 0xf043c587bd092e 0x97c6198337077a 0x10f413e8327015a)) (q (w 0x282c32884370882 0x257c13f8a0309fa 0x188c6e54327940e 0xcde44188711892) (w 0x187c25e871b0dbd 0x20a1dec2970c3a 0x34fc6eb43c1951a 0x25e46fc81810f7a))) (q (q (w 0x30cc38283370782 0x280c27e8a0b0dc6 0x10dc220843d04fe 0xc9c12f80ad12be) (w 0xc9e69089f0815b 0xa1a19bc7110ee1 0x239a21bc6050c02 0x1a3227eca071cc2)) (q (w 0x2f9469b47518c46 0x1712516ca07041e 0x2b0a534c5c71bce 0x3022561c81303c2) (w 0x106c07b4be58e22 0xa1c3c68d328837 0x106c07b806b00ce 0xa1e0c0820f0412)))))) (q (q (q (q (q (w 0x276414384f913cd 0xa1e05689fb080a 0x15c27c851313cd 0x76421b85e88837) (w 0x60407b806b00ce 0x82438c84f913ce 0x27ec143820f0c36 0x3da20dc41b015a)) (q (w 0x10dc0338c0982fa 0x186c104841b0bca 0x2b44fd861d041e 0x1240ec441b850e) (w 0x179427981e901b2 0x276438b84bd0bde 0x1874107861b0836 0x2b614380ad13f6))) (q (q (w 0xa12143c04917dd 0x83c10486010c0a 0x5fc5df441b815a 0x2fbe27c89e7086f) (w 0x2422619c40513b2 0x3dc0a7816d15c2 0x1e1c3c08a071416 0x97c27c89e71a66)) (q (w 0x3ca69bc0ad134e 0x10144ec4d3f819a 0xb9c61982891a6e 0x8240f381cd1322) (w 0x179c05689a7041e 0x187430d841b0bca 0x358e578871e9abb 0x34da6aecd5d12bd)))) (q (q (q (w 0x1ac05689a705ce 0x34dc61982889a6f 0x1c644c8820f0412 0x27644af841b015a) (w 0xa22619cd5d0e2e 0x30cc62c84270962 0x279c20d895f00d6 0x357438b89d909f2)) (q (w 0x106e056820f0412 0x30ce1d6815b1211 0x1d5257dc29715f5 0x34de30c861f0de2) (w 0x83c4f88a8b0b8d 0x2a2e30e86190426 0x1fcc52186b10595 0x239a6aec88710f6))) (q (q (w 0xc541898a07079a 0x12f45c24dcb92f2 0x37e60688a509bcf 0x28c460c4e0b80d6) (w 0x23141408a030f2a 0x186430f89e702c6 0x27ec37f80ad134e 0x2aba60cc7610836)) (q (w 0x112411084691b5e 0x25c35b86b30e52 0x19446408c490d1e 0x97c4e0860f0bee) (w 0x289420d89fb0dfe 0xd6c1738a4315fe 0x25e2110c0ad134e 0xf3415e8a07062a))))) (q (q (q (q (w 0xa04462815d11ce 0xc0c60c82211406 0xb9c1ad8c17075a 0x269c12f86190c3e) (w 0x290c36886c1015a 0x220c43888871006 0x112606882d6879b 0xc0c189831509f9)) (q (w 0x104a27ec6190c3e 0x3344094e1b8096 0x1a42144e2181ae 0x282c2bb87789c4f) (w 0x187c2b187789c5b 0xb9c60b4e3b8c36 0x27c437b8a8a9cc7 0xd6c71689089517))) (q (q (w 0x186c30f834f06b2 0xd6c3898a0a9c5b 0x2e2c4c88e2d9c5a 0x97c49e83ad0606) (w 0x221c40180ad134e 0x106c4fd86ff0e3e 0x34fc70488129d1b 0xa2470d8c909d23)) (q (w 0x279c5df80f302fe 0x6a474889d909f2 0x83c104806b03f2 0x386e20d80ad087a) (w 0x27c42fa8bad1279 0x97c03584fd1a42 0x1b9c20d89fb0dfe 0x269c70d897905d2)))) (q (q (q (w 0x17d41934d21815a 0x187c38989989c37 0x78416e49998c36 0x25e414b8ca30e2a) (w 0x3aae17382e91322 0x3502759c0e505ad 0x6a40fc4d418be6 0x1b2416c4eb980be)) (q (w 0x24241b08c829d7b 0x1c6c76d8a810a82 0x1b941934ecf897a 0xd3c1c78c32864f) (w 0x30ce05689a704be 0x10f406880d90af5 0x34844af4ed58882 0x1dbc2bb8dd69a43))) (q (q (w 0x30cc1c9861b0c3e 0x221c401820f0426 0x27ec37f85f10e3e 0x182c4f886e50836) (w 0x30ce056895f1a42 0x30cc771c7131bad 0x1dbc76a82dc9867 0x26444bc8715052e)) (q (w 0x186c30f82e705d2 0x30cc77187709dab 0x160476a861b0c3e 0x239a619c0ad134e) (w 0x1b9438f4ed58636 0xa140f880f69dc7 0x30cc34b828902e6 0x82410780ad1a42)))))))) (q (q (q (q (q (q (q (w 0x1bcc7468dd69dcf 0x24d475586e512f2 0x182c3cb89f10dfe 0x7b45d68ee711ce) (w 0x30cc34b828503e2 0x97c10782090b02 0x106c4fd80ad134e 0x25e2619cd210be2)) (q (w 0x45c49a834b0572 0x269c12f82130412 0x106c4fd86ff015a 0x239c0bc8bbe9d1b) (w 0x53c5df4e8d9d1a 0x7b44f385f11d1a 0x3aae2b587789d1b 0xa12773c3f30b99))) (q (q (w 0x1a5c3be82891d1a 0x3484056820f0412 0x2422779cc3313ce 0x1c542b5899106b2) (w 0x187c1a787710eea 0x3a341444ef58c36 0x83c104860d1aea 0x257c4f380ad0c32)) (q (w 0x30ce6198ef31a42 0xd6c4848eb31321 0x13ba6bac34f06c2 0x18345014e8d81a6) (w 0x27ec12f876d0ca2 0x282c1ad8d210836 0x2b44d382e71866 0x34840f885411d76)))) (q (q (q (w 0x282c1e6887a83e3 0xafc4bc43cd9866 0x1b441e6871f0dce 0x7b40f88bb70d82) (w 0x27ec3828d210be2 0xb9c6198a0b0836 0x2d320f6c0ad134e 0x357438f86a90d4e)) (q (w 0x34c0f6895e83e3 0x2314140895e83db 0xeb411081571406 0x220c40188711cc6) (w 0xd6c12f888710f6 0x269c1738c331416 0x18244af4221815a 0x1fec52189311406))) (q (q (w 0x33a44738153075a 0x281c4bc89f1097a 0x1c7c37186e70dca 0x34842f8825f0442) (w 0xd6c20d89fb0e0a 0x269c1738c331416 0x7b44844221815a 0x372c60c41ed8442)) (q (w 0x186430f86c9052e 0x30cc50580ad134e 0x3941cb42218606 0xe9c11082dd05b2) (w 0x290c4af8d75075a 0x83c443887b1006 0x2b44d3825f0426 0x264438d8c331416))))) (q (q (q (q (w 0xef44bc422183da 0x1c7a1dec6e10dce 0x1c1469085f10442 0x30cc505841b13f6) (w 0x8860f68991077a 0x8841748d3112f1 0x269c0f689910e36 0x2fbc14241ed815a)) (q (w 0x276410782090512 0x34820f6c0ad03da 0x7b64af81ed0c1a 0x32cc391831b1655) (w 0x14c429788e7140e 0x5fc2d286070a32 0x8862f884f913ce 0x12c421382870825))) (q (q (w 0x135c27c89e702fe 0x7a4144841b087a 0x2b4104828503ce 0x77a1dec1ed041e) (w 0xa1e07a828701b2 0x153c4bc87e51515 0x239c4f38361126a 0x5a40b9817f1212)) (q (w 0x97c1078287029e 0x2b44d386ff0376 0x7a420d89fb0bee 0xef44ec81ed03ce) (w 0x8245018289050a 0x24f2142c0ad041e 0x176c4ec428989fa 0x12cc6cb86970442)))) (q (q (q (w 0xa0c14289fb0dfe 0x2b44d380af0412 0x83c0ee804d03b6 0x3a420edc1ed0836) (w 0xa22110c4bd1a26 0x53c110897905d2 0x269c12f820f050e 0x27ec37f81ed015a)) (q (w 0x13420940ad8836 0x276427c89e71922 0x79c142841b087a 0x2b2141c1ed03b6) (w 0xc9c20d89fb1c36 0x7a40f38283050b 0xe4a0edc1ed03b6 0x83c2b18e3b1db6))) (q (q (w 0x7a652087130426 0x1b9c14285f10159 0x772056c22112f2 0x3a220eec04103ce) (w 0x1bfc38f41e7809a 0x7b40ee80ac8443 0x34ca056c20f0836 0xef44f387811176)) (q (w 0x7b405689d909f2 0xaba056c1db1416 0x195455741db8332 0xa0e391873e83db) (w 0xf12142cbbf12bd 0x2b4109820917ba 0xa2603288c4850f 0xae436e874d1511)))))) (q (q (q (q (q (w 0x189c3128aae864f 0xf361ef8c0a877b 0x186c30f87150f35 0xa7c06d8ba28837) (w 0xe3c75540db8982 0x1c9427f873c8bb7 0x1c9c186873e8d2f 0x1e6e2978d368edb)) (q (w 0x86c55748bb8f16 0x186c30f85da9517 0x1c8c5e845db8e2a 0x106e3c2841a9657) (w 0x1b8c37e884705bd 0xa8615089fa969b 0x1f2a5d1c5f70bf2 0x111c3454bdd8402))) (q (q (w 0x21f451486290e7a 0x1de239ec88310e2 0x76c0f94bef8e2a 0x30665ee81c283b7) (w 0x1f5a619c5191ded 0x23ea648c35f06aa 0x14bc74f8e2f03c2 0xea2690c2970de6)) (q (w 0x28b2698c8c502ba 0x1d72516ca070f16 0x187c1d383030a5e 0x1945284d338c32) (w 0x204c1458c9e9a6f 0x2ec06480cf059a 0x9ac4af88c51a6e 0x1bcc40187f31a66)))) (q (q (q (w 0x327e51689a7140e 0x1c7c49886e50541 0xa8637e8887114e 0x30c6b286a51d59) (w 0x1fcc64f89090aaa 0x26441ad86fd0542 0x28b44d38a071a42 0x28b63c3879a8543)) (q (w 0xa8650382a11406 0x281c1508eeb13b1 0x327e0688ef08543 0x21ec5218bcb1212) (w 0xa843718d218e3e 0xe5a699c9a70dfa 0x1c6c06c82c31de2 0x84c1078d3313b2))) (q (q (w 0x1540494d338ec2 0x10f41078e6f01da 0x7ca049c20f0296 0x204c0dd805f0352) (w 0x2ec06480cf0592 0x24240b6895f0126 0x1fcc3b080ad17e6 0x39dc2a0835b110e)) (q (w 0x290c4d38d331322 0x1bf4371871f10f6 0x24c4af414b8542 0x15043b080d302da) (w 0x269c69989911cee 0x1b8c38f887b1486 0x52c4ec82a10dfa 0x3340f588128127))))) (q (q (q (q (w 0x52c4ec80f101ae 0x5dc76a88908297 0x24c484814b029e 0x1c7c4438803134e) (w 0x24e37e82a10dc6 0x52e1a7837b05a5 0x280c0408c2f13e1 0x39ac3c6830303c2)) (q (w 0x2b40a583c90786 0x7ae14b81810e46 0x7ac169cc6b13b1 0x2e0c70e41eb8302) (w 0x146c314862b1846 0x280c3a0873f11ce 0xf0c3c68303066a 0xd3c1b2836b0792))) (q (q (w 0x1bf405689c10c1e 0xcd60c087230dc6 0x183c53d8be70101 0x1a7a21ec6e31382) (w 0x10f4501878d095e 0xa4c1228c2f13e2 0xb24409828b0d76 0x2ec06480cf059a)) (q (w 0x1d9c23985511cd6 0x2fcc4848335169a 0x1c8c05686190c36 0x264442488870fe6) (w 0x21ec521809303d6 0x1b8c38f887d1452 0x308219ac2a10dfa 0xe6440983c91c1e)))) (q (q (q (w 0x20dc07880d301ae 0x6040f5833513b2 0x21ec5148a430126 0xa84371871f10fa) (w 0x1d840568213041e 0x28b450340938dfa 0xa860dc81f283d7 0x7842978e710999)) (q (w 0xcd64f38a0701e2 0x2424462826b11b9 0x1b9c0a7816d02fe 0x3ba21ec09312f2) (w 0x200c60b826b0512 0x1fcc1ad82cd0176 0x1bf4373871f110e 0x280c21e84fd051a))) (q (q (w 0x279c049897903d6 0x10f419a899112be 0x279c4d381eb1406 0x1bf43738d2083d7) (w 0x24c0f58979134e 0x3b3c4ec428993ce 0x1c8c43d8a430512 0x24c4bc86e70e3e)) (q (w 0x7ac4d386fd13ce 0x13fc08f85208513 0x1e4c3b383a908e6 0xa244c8835b1cee) (w 0xc5439f8b6908a2 0x28a452181eb0e46 0x221c43e887b1006 0x270430789a70e3e))))))) (q (q (q (q (q (q (w 0x24c4bc86e70dfa 0x1f8c0f041eb93ce 0x20428c89f101e2 0x1e341818a030e82) (w 0x2b40a582870786 0x21f451487230302 0x281c38f887b1486 0x24c4bc86e71176)) (q (w 0x52e0c082d30dfa 0x3dc064805f1025 0x6044af81271c1a 0x22ec50389c71212) (w 0x52c4c8809312f2 0x204c0288ac8850f 0x4c4081803108ba 0x82429884cd025a))) (q (q (w 0xb341b6890880a3 0x3c437e80bb01a6 0x2644146828713b2 0x1c7c44387f30296) (w 0x25e437381eb0302 0x24e37e89e70126 0x44c4098c3d1585 0x5dc02a805f072e)) (q (w 0x83c07880f302da 0x44e14b84410426 0x52e14b8db903c1 0x26440a587610225) (w 0x2a3405789a705ce 0x353c0784113815e 0xb944c880af0297 0x25e417489a70302)))) (q (q (q (w 0x24e4f380930226 0xd2a089c77d0f35 0x6a407b82b902ee 0x38e40f081eb80be) (w 0x44c109820912be 0x239c18d8a14850f 0xa260b681771212 0x200c1438991050a)) (q (w 0x281c371871f110e 0x24c50589e70226 0xae2142c9a70e02 0x44c079834b03c6) (w 0x82407882dd02ee 0xa1e38a82970426 0xa1c0f08ca303d5 0xa1405782e71322))) (q (q (w 0x279c1098209134e 0x201a0f5c0931416 0x383407880e90782 0x60420d8785156e) (w 0x282c4f380ad03d6 0x52a0f5c4d70126 0xac462414b82ee 0x3c413581e1000a)) (q (w 0x1e042c9858f1406 0xebc1a78ef50ef2 0x52c47381530752 0x1c7c443880312be) (w 0x24240898a07062a 0x186c30f87150bb6 0x1b9c38080ad041e 0x164bc89a705d2))))) (q (q (q (q (w 0x3a8410c8e7d0d21 0x1c9c040402b843e 0x183c01585cf0faa 0x1b9c1578a291382) (w 0xb3411c80390f3a 0x21f44e083a716ba 0xa2444188710fe6 0x1eb415780251006)) (q (w 0x1b9c146871f110e 0x52e18a879305d2 0x1b043678c8b18a9 0xd441ab87790006) (w 0x187c015814b069e 0x28a4424860f0c36 0xa24441887110fa 0x1eb415780251006))) (q (q (w 0x24242b583150f26 0x1c7c44387f30fea 0x1c043738113140e 0x34c2001c28d05d2) (w 0x1e0434f84b51dea 0x239c05a80031406 0xa243fa890900a2 0x1e4c44388030fe6)) (q (w 0x281c1a483150e3e 0x144c8828d0226 0x186c10489a705d2 0x279c05686190426) (w 0x1b9c38080931416 0x257a001c1eb12f2 0xe4f38003151a 0x27644cc878503d1)))) (q (q (q (w 0x279c0498a0b0006 0x186430d8ee08007 0xc2f889e7015a 0xe5d18002800b) (w 0xe00180051405 0x19445e886b30bad 0x7cc30181de800b 0x3143ce402b83fa)) (q (w 0x90412485d680a3 0x44e27c80028127 0x204a0a5c28b1aa5 0xb6c364829f1496) (w 0x3641a784bd1ac2 0x78608989d90e36 0x3640f4ce3912bd 0x1eea0f5c11313b2))) (q (q (w 0x39b2104c6370012 0x58c48488c501a6 0x221c40183a902b6 0x369c4f886e50e3e) (w 0x1c0c71682e712be 0xc4d381eb1322 0x20a0f5c11313b2 0x7ac4af80030b02)) (q (w 0x6ec02f81f283d7 0x35c06682cf1026 0x38e438180ad0176 0x1fcc3d682af0332) (w 0x1c0c146871f110e 0x44c4ec81e11322 0x7ac4bc86e712be 0x72c2c18ac2815b)))))) (q (q (q (q (q (w 0x264406c871b05ae 0x7ac4bc80ad05ca 0x44c4ec834f12be 0x786172871e815b) (w 0x3644c887030369 0x44c4ec81e90176 0x7ac4bc86e7015a 0x6d63818ee2815b)) (q (w 0xae40d48e211c71 0x2b4181811313b2 0x83e4bc81eb92be 0x83a109c48d155d) (w 0x83e05689a709fa 0x292a10fc17501e1 0x239c1908a070de2 0x17c25e80f702ea))) (q (q (w 0x7a406b80cd1026 0x83c0f5897912be 0x2b608989d9015a 0xa089c1bb16b9) (w 0x386c4fd86331bae 0x186c30e80ad0be2 0x2b62b58baa8007 0x7a60c684710cc1)) (q (w 0x1cfa0f5c50310e9 0x1fe41b8420f8c5e 0xa1613586908493 0x2a8a107c319041d) (w 0x31d448042878f0e 0x1804257841e8513 0xa26144898885a7 0x380219ac37d05b5)))) (q (q (q (w 0x351c16d4349988e 0x8521b8c6cb0e42 0xb741b983790326 0x36aa1cbc00305b6) (w 0x5fc45543c38c02 0x1cac67d441b82da 0x12bc303841e887b 0x11c61bd83c68883)) (q (w 0x13a246c6590ed5 0x1c5419a44fd810e 0x140e0bb8aa2866b 0xc1be891f15bd) (w 0xd4c1ae87d48b1f 0x1df43bd89e88bb7 0x140e29b85028c1f 0x267a29bc16d1199))) (q (q (w 0x33da30cc7870f12 0x27b230dc71506fa 0x64c16c461d8f16 0x1df44cf461f832a) (w 0x18744d646378efe 0xa3c43a461d8c6e 0x1c541be8772851f 0x1cae06a88728e4f)) (q (w 0x20823cdc15d1279 0x30ec06587f981aa 0x191c6178b930322 0x265450886f7052e) (w 0x204e001897d13ea 0x336a45dc6d30b89 0xc1bb48c5817e 0x856001821486ef))))) (q (q (q (q (w 0xdd2473c0031625 0xc44543758006 0xcc600183309117 0x2d42196c0030659) (w 0xc5c849098006 0xca6001832892bf 0x2f4a4bcc00316f5 0xc56949918006)) (q (w 0x269e0018ade9333 0x316a4e0c003181d 0xc63049d98006 0x27c60018b5293cf) (w 0xd124fdc00318f1 0xc64443458006 0x4600180109407 0x5a503c003158d))) (q (q (w 0xc00d40178006 0x273e00189ce8037 0x2472505c0031acd 0xc6c2491d8006) (w 0x2ade0018d82945b 0x2db2561c0031ba1 0xc6aa4ac78006 0x2b7e0018e7895a7)) (q (w 0x2a7a589c0031ba5 0xc7224a9f8006 0x271600189c496a3 0x2e325a9c00319e5) (w 0xc59c4b6d8006 0xe0018b629673 0x27b25b1c0c91041 0x21da144c9710512)))) (q (q (q (w 0xd5c3eb4b7b8022 0x2e466098842971b 0x1562192c7a10649 0x15666118aaf06c6) (w 0x2e8e008801b1085 0x20825d5c169117d 0x5c4334bd38036 0x10825f3c0110036)) (q (w 0x181420f4c0f80d2 0x2a607d80a8982f 0x3ee035860d137d 0x308e00d801716f5) (w 0xf1c1e5827706ed 0x69c31c85c6985f 0x64c5c84c3b8c12 0x640ca800f002a))) (q (q (w 0x29bc36b87729723 0x30f638a80d1071e 0x311e38a858f18e1 0x316e008801b1031) (w 0xddc630ca9f0791 0x1dfc617833b0656 0x2a560b58a94985f 0xf2c1e38373153d)) (q (w 0x279c54f8cc698e3 0x852638cc710656 0x1ac0f943918722 0x2a763608a9c98eb) (w 0xaba63cc3150e89 0x5c5e94c898d6e 0x8641d34bd38022 0x234a645c2af0b9e))))))))) (q (q (q (q (q (q (q (q (w 0x5dc5df4cc78636 0x33ce644874099b7 0x33ee0ca8191057d 0x532690c5a90b75) (w 0x14dc470414d84b6 0x1834712425b95da 0x6400788fc8a6f 0x5fc57b88a89a63)) (q (w 0x234a699c14f02ee 0x18440c4acf959e 0x351e31185be9a6f 0x85255fc0d5157d) (w 0x7dc6a7c27304f2 0x59447c4d538c1a 0x5dc46c4a95952a 0xe1410a4d558302))) (q (q (w 0x11fc3b743858716 0x2e74240857a8717 0x269c0014d6799a6 0x35d630684248007) (w 0x726c1c64f14a5 0x3616008801b002e 0x1b5c0e685791b85 0xe3c5378a6d187a)) (q (w 0x15e43de4c3d8e2a 0x18343504d978ae2 0x1fe44ca4da7895e 0x108430684b68ff3) (w 0xa440544dab884a 0xa463068ebe8153 0x370e188819b055d 0x2cc26e5c29f0859)))) (q (q (q (w 0x374646988b102ee 0x374e0bb817f1151 0x180c33182790d35 0x316e00b8c5a9baf) (w 0x8525d1c0171745 0xa5c2164e0f86e6 0x10b436d89c29c37 0x9ac49a4e1d8c0a)) (q (w 0x18346d18da69c43 0x9dc1ba4e2d84fe 0x27623a5c74b0796 0x1d2c19d832b153e) (w 0xde470749d98f16 0x38ee49c88f29c1f 0x2942722c6590ecd 0x15a46114e6f80d6))) (q (q (w 0x27644c04e718abe 0x2b1e3c68ac693b3 0x27660b6891b13b1 0x22ea73cc6590d19) (w 0x45430486350dde 0x64c6348d309177 0x1c01a4c69802a 0xb5c12c8be8800f)) (q (w 0x73470e842d1986 0x2e4c1cb83449987 0x3b5c4af4d31852e 0x22940024e1d852e) (w 0x209e413882910ae 0x2020d3c1a71729 0x199c2f34a4d949a 0x183413981fc972b))))) (q (q (q (q (w 0x9cc0e381fa9cfb 0x3a46336869e9d13 0x2fd2755c7870229 0x18242e34bf58ca2) (w 0x3244214eb38c6a 0x2e3e5c78bb49d9f 0x3b5602f80551041 0x1672196c32d0571)) (q (w 0x10d422b85a5168a 0x3b5e58c87550862 0x3b863b3864f0bcd 0x1a3273ccd151cf1) (w 0x68c10a4eeb8432 0x3bce15e82b90532 0x3bd632a81bd0bad 0x21da6bbc6291aed))) (q (q (w 0x1acc53d4efb8192 0x3bfe3f986a49dfb 0x294a4fdcd7b13f5 0x1c4453c4d7b95fe) (w 0xe246a74a798cde 0x14942998c229e07 0x2d8e0678b629e0b 0x109421484750825)) (q (w 0x6b41f685c89e0f 0x6b41f680070c16 0x17260678ece800f 0x3b3e06780c91045) (w 0x77a54bca9707b1 0x7f40fc8f09849a 0x3c360dd82ce9e17 0x12bc75788e701f5)))) (q (q (q (w 0xc1018c3c91cf 0x3c3e25585a4987b 0x3a2a788c4a70d45 0xca41e54f138ad6) (w 0x6fc6324f1582ea 0x2fa65f489c29e2f 0x3c660b1826b0759 0x1a4228ac60b0a29)) (q (w 0xb8c72c4f1b90e2 0x18146814e59851a 0x2e361a88b8c9a07 0xcec195837518c1) (w 0x38023a5c16b0e96 0x9ac61b4c6186c2 0x324067881c986f 0x30f60688c3c9e3b))) (q (q (w 0x250278fc3310eb1 0x281a759c1911d66 0x10042f54a07849e 0x48e09183769e43) (w 0x12046694f238ee6 0x2f72669c72d0ee2 0x36225eec1c30336 0x17a23cfc2d90f3e)) (q (w 0x18f41bb4f258cca 0x3ca60b888f29e4f 0x11c2795c6650d41 0x195c77e447182d6) (w 0x10f43b587690cb2 0x624793869a8caf 0x271277ecab70cc6 0x1cbc51683e51d82)))))) (q (q (q (q (q (w 0x36822e3c5c70b8a 0x2a7c0fd49c5853a 0x1b4c2e34ec195de 0x18d43778ad70b96) (w 0x172e3388be48b8f 0x2b5e4f485f913c1 0x179a577c06b15dd 0x32c4454be58ce2)) (q (w 0x2db47604f2d9c1e 0x290c0024f2f80d6 0x344627400595fe 0x2bbc4894c4f82d6) (w 0x494037806c9e63 0x1be20085e880db 0x279c19d83770b95 0x171e30385c6824b))) (q (q (w 0x27ba2e5c5f512b5 0x3c92799c9f30bee 0xb942154f258802 0x375e31e8dd68857) (w 0x1c4410a8b6d17c9 0xf961f28b5a96db 0x8525adc49d1e55 0x1c646464be58c7a)) (q (w 0x38f63328e3c991b 0x3cae12b824d0d35 0x2d041d48a910d61 0xd545f54f3586b6) (w 0xe4279bc7690eca 0x356410a43898712 0x38521c8c6d30e62 0x19c45894e158bf6)))) (q (q (q (w 0x3cee06880f49e73 0x316a560cd971581 0x1f6c6484d978ae2 0x324605d8eba8fb7) (w 0x262275dc4571631 0x3aec3aa4f3d8186 0x3cfe3908ab89d77 0x7b262fc17718bd)) (q (w 0x5344db41ed8ca6 0x7720a6c38f01a2 0x118c67c41dd849a 0x118e38b8c86849b) (w 0x17224dbc1171529 0x180479245c981a2 0x26c63be89b0952b 0x29fa5aac70716a9))) (q (q (w 0x1b8c5b24c878dfa 0x140e3c3850296cb 0x3932462c70f1189 0x1c2472c4cf982fe) (w 0x39660cb8eb29c9b 0x3562215c6e70855 0x180471e4d598e32 0x3a563758e949c7b)) (q (w 0x3122159c6ed0565 0xb8c0f74c498bee 0x35063828d4083df 0x2d4a518c7051461) (w 0x1bac5dc4b538e2a 0x2ed63728bb49773 0x351a6e1c6ed1b85 0x5ec5634d478dd2))))) (q (q (q (q (w 0x2b1e3c18d2882f7 0x36da054c0b50151 0x1bac63c4d298dd6 0x36de3868ef498f3) (w 0x3bf2003c063000d 0x647964eb38f06 0x3bf63028f2e9deb 0x2b026c3cd871de5)) (q (w 0x1bac75040ad815a 0x251e16289469583 0x35723e6c7090f99 0x27644a64d5d8e12) (w 0x35de3088d7693b3 0x209a1dec6110779 0x1c1400248278e0a 0x7b630981ec800b))) (q (q (w 0x22721a2ccfb0689 0x1b5c1b8489d8dce 0x2d9e1628b6686e3 0x29ea750c7051e6d) (w 0x1c343f44a7b8c2a 0xaf436e84ce8fd3 0x3bce1a186f30a7a 0x2d9a72cc6ef1cb1)) (q (w 0x5b46df4b678ec2 0x3c9623a85e49b7f 0x1d643ad873117c9 0x127433686a097cb) (w 0x3cb62aa8c608cdb 0x3b5a797cda30d31 0x1dd276bc72f0a4a 0x3c0e3348ebf1e06)))) (q (q (q (w 0x192279bc057084d 0x2340ec4f4184ee 0x273c00d8b7a9e87 0x3d162b38b7b8aba) (w 0x39327a3c9f11b0d 0x172c4ac4f498fe6 0x3ade24d8eb68b97 0x3d2e36686db05b5)) (q (w 0x29a27a6c35b1299 0x38562d58e150456 0x269a7a7c40907b1 0x375e3bd81891bae) (w 0x16e66eb81970b71 0x375e4fb85f51401 0x3d464b985f512e9 0x239a549ca9313c5))) (q (q (w 0x328c5914f5382da 0x1bcc7a34f55858a 0x27c467082149e8f 0x17d449b4ce18de6) (w 0x198c07f4f579266 0x3fe0c981971292 0x1d62799ccad1e65 0x23a27acc6d30d8a)) (q (w 0x2db27adc8e30bf2 0x269c6d086db053a 0x17dc4ba4b6d839a 0x33c77d4f5d92f6) (w 0x3d7e2ae8d8a9df7 0x1d527b0c72f1631 0xfa417c4f638e5e 0x3d9e251859e9ecb))))))) (q (q (q (q (q (q (w 0x3da6294853918b5 0x13f27b5c4c11599 0xdf466944fd80a6 0x1cb45198a3c9edb) (w 0x102427e4a338de2 0x1dec4f644fd83ae 0x17f45a34f6f8f0e 0x281c1e54f718b56)) (q (w 0x8b40dc4a07878e 0x852647c1f5191e 0x6b41684f73849e 0x2fa42f34f758b56) (w 0xf741ec89c297d3 0x65c1058be89eef 0x132a105c1cd0e32 0xc743eb4be988b6))) (q (q (w 0x1b545de431d8616 0x10a25dec63b19da 0x25c27bcc3e90962 0x13042654f7b89f2) (w 0x1bc429e8f1e9efb 0x1b4c3908ee09e3f 0x2e244124ee18d96 0x14f43788acd099a)) (q (w 0x5c00d83d69713 0x3dfe1f983ef0886 0x2e2629e8e9f1711 0x14f45198f391e3d) (w 0x3ce6470892f0e5a 0x3e0621884350af5 0x3e0e29485391845 0x2d8406282630f9d)))) (q (q (q (w 0x1fcc4018e4d1cc6 0x1e643db80b89f0b 0xd3c69947998162 0x35402a8abf01ea) (w 0x34ce13588b08f6f 0x32c6e54f8792c2 0xd3c57b88be9b97 0x365455f814f02e6)) (q (w 0x3e2605a87a29b2b 0x103c2f78485009d 0x3e2e661894a890b 0x96a043c0870135) (w 0x53c485841b1c42 0x1e2c503409b82da 0x10ac05b8f84940f 0x393405f87ad0626))) (q (q (w 0x947c24f8d8fe6 0xa34373842b055e 0x1fcc72680bf0f5a 0x3b842e084d29f0b) (w 0x1d643ad8a6b0daa 0x96c29e8f850606 0x1e540dd8f8d11c2 0x17441cd8b6106b6)) (q (w 0x27a438086f10162 0x134e4f687f3190a 0x2e142ff85c31251 0x1cbc25f8ed70eaa) (w 0x281c19989e70afe 0x27640c0878b1d0e 0x324c172891b1302 0x170629780af0de2))))) (q (q (q (q (w 0x170e2e082e51311 0x1d6412d87211851 0x2e12494c3030626 0x6c22183db07ae) (w 0x281e00b89d98022 0x29ae3c3852f1545 0x1e8a224c1cd0891 0x2e1618e80b5016e)) (q (w 0x37ee4f383b31bf5 0xaca743c7151ed9 0x14a458c42b3816e 0xdf47c08d671daf) (w 0x1cb437887150c36 0x14a425f84ca8c37 0x3445364ee18de2 0x345c79383c49edb))) (q (q (w 0x38cc4dc80029e4f 0x14a425f8ee11466 0x1ac59240038de2 0x3e3e3788ea29f0b) (w 0x17ee31a85fb1c29 0x385636786dd05b1 0x81c1cc4f9189a2 0xddc59c43998406)) (q (w 0x12fc36f4b398676 0x3e4e0ca81970886 0x16b41a382f50dbd 0x14a425f8ce71466) (w 0x1cb437881891ace 0x18f4112869e99cf 0x1d6478f8ce69f2b 0x359c5ce85290cd6)))) (q (q (q (w 0x3e52335c72d0de2 0x1cbc7bf4b9d88ee 0x133245dc1151176 0x1bc451e8b1908b6) (w 0x6045354f958e5a 0x3e6636a84ca9f2f 0x3a427cdc4810d3d 0x3a4619589e7145a)) (q (w 0x1c5405689a70cd5 0x2d2a056cda5125e 0x19a438a8b13173a 0x25942ae8a608cd7) (w 0x157472b4b138a5e 0x2594297818a973b 0x2c4e31d8b1318b6 0x2c4c2978a3d12c9))) (q (q (w 0x23440c58f929627 0x24427cec52f0de2 0x24462978e650dba 0x1ef47cfc60d0cd9) (w 0x20947c7863b1f43 0x279c5f2482584fe 0x1bc4497882517cb 0x1ef413f8f9e904b)) (q (w 0x1a827c7c5390a52 0x12745ad8427161e 0x279c793860d00d6 0x1ef449786f11f1e) (w 0x3c9e13f85390a52 0x2b347b581c707b5 0x1ac10688331aa6 0x4cc6d48ce6838f)))))) (q (q (q (q (q (w 0x1bc4396875909ae 0x12fc2b88b04841b 0x8344808e5f0f7a 0xcc456f821505ee) (w 0x24bc71781b9038e 0x1cb43ac8a331b4a 0x12fc7d041c78de2 0x71c67082731512)) (q (w 0x71e6d2892f1466 0x1bc4056866b1aa1 0x127421340ad925e 0x2a4c200806b041b) (w 0x3c0c48045718be2 0x109c12f847d074a 0x1834035849d1d7e 0x135c4b880ad1312))) (q (q (w 0x2b64f6899f125e 0x2b47a382730521 0x14f429488e10f7a 0x27b46d2892f038e) (w 0x14a429c87bc815b 0x353c7638214838f 0x18d43698731034e 0xbdc72841a78c12)) (q (w 0x28cc6118347097e 0x29ac0bb8da514c6 0xa4629786f112fe 0xf8c4688ea319e9) (w 0xbde29786f101f6 0xd1e0b68ea30afd 0x14bc530847d1d5d 0x19ae0d388ba874b)))) (q (q (q (w 0x33b2419c92f0e95 0x255c4198d670d9e 0x2c64519843506ee 0x1cb449786f109ae) (w 0xf12419c99f13da 0x972531cd171e82 0xeec33a87750906 0x6045104b0593ce)) (q (w 0x35460c0833299cf 0x19cc0ea840f0bdd 0x103e25f8ef683ab 0x1672339c49b0b39) (w 0x3e5c4d14d53894a 0x394633e869e9b53 0x168a72fc44307b5 0x29e2751c4a10ad2))) (q (q (w 0x2b8c6704a798ace 0x338613a89e695c7 0x365a763c18111cd 0x256c72b88f30af2) (w 0xa343fa8da50e5a 0x3bc2608dfe9b2f 0xf5a781ce2f099e 0x3c0c26680cf0192)) (q (w 0x223c40c4f419c5e 0x3e7e29e8f409f1f 0x255a5adc60116b5 0x19c2104fa189f2) (w 0x3e9603384289f47 0x1d627d3c6210b89 0x5a7ccc6f11f32 0xd3c66941d583aa))))) (q (q (q (q (w 0xd3c72e89009f53 0x2b3272ec3a7142a 0x5d438e8e610daa 0x2e3219ec33d0a7a) (w 0x1c761d783a904ce 0x194e32983f714a5 0x3eae4a7878912c1 0x3eb6254849f18b5)) (q (w 0x3e12027c1d7009d 0x47c3c94faf8326 0x3a2465c41218242 0x2b8c035860d1c5e) (w 0x3e7a571c8f511e2 0x33c0794f9f8de2 0x1ac4bd8e2f1972 0x3540794fb19282))) (q (q (w 0x1ac4bd8e2f1972 0x3ca7d9c9411326 0x3ede2668fb59372 0x3eee0358fb99c5e) (w 0x1e4a7dec9411326 0x3a27dfc313016e 0x182c2144fc18156 0x3ca7e1c3e900d6)) (q (w 0x23e40358e2f1e3a 0x14605f80509f8b 0x1e4a05fc77f0e95 0xe3c2244fc7816a) (w 0x3f2624f8ec88893 0x3e7a1f2c6d907c9 0x13842ea4f9f82ca 0x182c5a344e18d72)))) (q (q (q (w 0xfa47a784248d73 0x6447ba806b1d62 0x3241ec4f4f9ee2 0x9c42f481850812) (w 0x72475c81fb04a2 0x2efc7798f4701e6 0x17d44d0425180d6 0xf946764fcb9346)) (q (w 0x109423a8413002e 0x1bc40358fc31dc2 0x17dc47443e587d2 0xf947994fcd91ca) (w 0x441ed4fcf8be2 0x3b041b989c49fa3 0x26a42fc89a0938b 0x3f567cb894e9fa7))) (q (q (w 0x32fc4794fd79f42 0x253a65fc94b11a6 0x181c7974f299e52 0x2c4a797c63507d2) (w 0x24a471d4b138f0e 0x21ec521814f02da 0x2c4c05787010e3e 0x2a8c27c86f11296)) (q (w 0x2c4e65d852f0f0e 0x2ef629786f11779 0x38ee4488f3f1851 0x172c7eb89111625) (w 0x3e843c384af1e5e 0xfa4770491189ae 0x35445fc8c5b179e 0x2c4e297878b0302)))))))) (q (q (q (q (q (q (q (w 0x3cbe297877d1f29 0x23cc79fc16d1e81 0x290c79789651e5a 0x2564372871f10f6) (w 0x2bc70387010de2 0x253c29789611226 0x244427c89571626 0x13e44ab852f1d3e)) (q (w 0x2a6e25f8a9a9223 0x10e2148043083d 0x2092488c91112b5 0x13e44cf86191e4e) (w 0x2c4e7db8988904b 0x20cc3a58901190a 0x267c0418971125e 0x221c3f984f9104a))) (q (q (w 0x26246428a5c9c0f 0x18744978fb701ee 0x25c444387f31c0e 0x381e27c899f0106) (w 0x381c38f82e51625 0x1b9449787011c5e 0x267c041897113c2 0x298a589c06b09f2)) (q (w 0xb3c1a781bb160a 0x3a1c4c4828d059a 0x66c53d4a63925e 0x10f41fd82410382) (w 0x1e3c61c8b551c02 0x1c043288555190a 0x221c3f985a90dca 0x290c57f887d1092)))) (q (q (q (w 0x3cf45314a7b90f6 0x29ec4f68c2f1d0e 0x1c0438f88870fe6 0x2784372892f13ca) (w 0x11b2531c46713d2 0x1b7436789e70766 0x934116803488db 0x1b5423687570c92)) (q (w 0x32c43983eb09a2 0xcf437880f301aa 0x24bc638817d00d6 0x240453182e51312) (w 0x25c449786f10e96 0x13e40e385390106 0x267c52e8bbe849b 0x1f5c1fd87a288db))) (q (q (w 0xdbc27182170152 0x209c10a885b06ce 0x6ec0e28c390fca 0x1b7425c82d90602) (w 0x7c1f584d10d9e 0x35406583b910e6 0x36ec07980f70176 0x20c4b8892f13ca)) (q (w 0x26242aa865100d6 0x11b453d871f05ca 0x93430e874d0e8e 0x238458981c708ce) (w 0x25c441289e9067a 0x27844cf86e50106 0x1c0437889e51526 0x2a6058891109f2))))) (q (q (q (q (w 0x3abc23e88d1068d 0x3e5c535891f14c2 0x186429786f109ae 0x2a4488824d89f2) (w 0xcf63c58bce8603 0x236a1b3c4950d15 0x29ec47c816d1e3a 0x1c7c43d8aff0ca6)) (q (w 0x26942978e2f0e02 0x2fb4150436f8dca 0xb947db89808543 0x14bc717806b06de) (w 0x26b44d089a9123e 0x66411b436f867a 0xf7c4c085e106da 0x13342aa8fb70dba))) (q (q (w 0xdbc4b48fc51512 0x1b942d489ad0ca2 0x247c4d489a11e5e 0x24440358e2f067a) (w 0x3ccc054852f0162 0x6a465c40a98602 0x19b47448e7d038e 0x3d1c139860d00d6)) (q (w 0x21846324237925e 0x3bc12d8dc30566 0x6fc46280bb09ba 0x3934642828d037a) (w 0xba44f2835b16c2 0x1ac4978fb88603 0x10a41f58fb486df 0xdbc1fdc1c7093a)))) (q (q (q (w 0x1eb452183011312 0x1c7c443887b0fe6 0x1834035897105d2 0xe6c38080ad046e) (w 0x13e44f086e5125e 0xf7c6678e7c846f 0xc044b8892d1e8e 0x1fcc3d688491486)) (q (w 0x1c7c443887d10f6 0x1b94497870105ce 0x1ac27c8f6f0b52 0xdbc49783fa8603) (w 0x183403583011312 0x8de27c89e1046e 0x2e3438e8c910599 0x3efc3c980b50f46))) (q (q (w 0x2e246e188e10626 0x200c4f489e5051a 0xc0617387ad0fe6 0x23841b7c3131db9) (w 0x359c1a7838d1e3e 0x66419385e087f7 0xc9e49683df0b76 0xa3418080c51b61)) (q (w 0x1c7c44387f309f2 0x1256372870105ce 0x3974480826b1755 0x19d45438303127e) (w 0x3e5429c81c70c92 0x27a44f086e50de2 0x359230cc20305ce 0x18644f6878f09b6)))))) (q (q (q (q (q (w 0x23845df80f30176 0x12544b889cd1e8e 0x1ac11b89e9125e 0x21ec57f88871006) (w 0x1b9438082e70e3e 0x36c224ac4f913c2 0x2e343ea87a300a2 0x32441d4405186a2)) (q (w 0x1e4c05a8051059a 0x3e7c47083131f7e 0xa346e187f51202 0x200c27c892f13ca) (w 0x1c7c44387ad0fe6 0xd46372870105ce 0x12541a8832712e1 0x21ec4248aff1b6e))) (q (q (w 0x1c04173871f10fa 0x27a44f085a90dca 0xc9e03584f9046e 0xc61e83fb1201) (w 0x24bc26b872d0e2a 0x136c06883488007 0x19443c789011872 0x290c00189ed1e5a)) (q (w 0x221c43d880315fe 0x1b9438082e90e3e 0x71a001c4f913d2 0x3edc06a80cb0872) (w 0xd264978e4f01e6 0xb6421081bb1821 0x13440c286dd093e 0xfac068853d038e)))) (q (q (q (w 0x21cc5df80f31c5e 0xd4603586f1157e 0xdbc470853d1f71 0xd441a7838f1202) (w 0x1c544018aff111e 0x1e54443887b0e5a 0x25c417480030e3e 0x1ac19389890692)) (q (w 0x278437285a9046e 0x1c04378892f1526 0xe6c2d6891109f2 0x2efa001c0b10152) (w 0xd64487823782da 0x2bdc465432786b6 0x283c5df814f02fe 0x1e1c1d282f68693))) (q (q (w 0xe9447882f686a3 0xbde3c3835b06b2 0x3abc209801506a1 0x1e1c48884d7074a) (w 0x290c49483a8871f 0x1c7c443887b1006 0xfee0a787010dce 0x38ec38f8eff114d)) (q (w 0x30c6b287fb10f6 0xe3c1fd8ae30aaa 0x29ac0a7816d05ee 0x13e438086f10f0e) (w 0xe3e173852f1222 0x27dc37283270691 0x236a193c2e70e02 0x28ec726809b0176))))) (q (q (q (q (w 0x1b9c38f88870fe6 0xd6c17384f90e02 0x15540618d648693 0x1e3c26d8e0087f7) (w 0x12547d8890a892b 0x21ec57f8a4307f6 0xb9c38086e50e3e 0x155461b449f86b6)) (q (w 0xaf448188c10606 0x1b740a7816d02fe 0x25cc4f98a89177e 0xc9c1ad8349093e) (w 0x2444378838f1e5e 0xd26001852f0152 0x1cb46d287151f25 0xe941a8891b1292))) (q (q (w 0x3aba1c7c7870de2 0xd1a1d2ca611b9a 0x298475783a50806 0x29ac3c3852f0de2) (w 0x1d8448884d7093f 0xd240018911071e 0x3dac71a8822871f 0xdbc47687b702ee)) (q (w 0x1b3c698461985d2 0x1bc44bf8a891eaa 0x243a324c9490a5e 0x2afc4b6466d993e) (w 0x221c4018619069e 0x1924174866d0e3e 0x27dc4a489970dca 0x24443808f2f141e)))) (q (q (q (w 0xe3c1a480030152 0x382c4788fb68c33 0x8de11b88f68c93 0x2afc70588f112d9) (w 0x19b61a78361046e 0x2bfc52184951f79 0x333c2f0449590f6 0x2a2449686dd07be)) (q (w 0x1b942978c93179e 0x2f540bf82a08e8f 0x1ac65e82d711b6 0xa8467d8fb68543) (w 0x21243a3806b1c5e 0x3cb43f2889f0376 0x125438f82e91f66 0x1c0437881330aaa))) (q (q (w 0x1b943b0852f0736 0x38bc32442a18b52 0x19b4150823700d6 0x24cc7dd42378a5e) (w 0x186429782371316 0x2a44888349071e 0x273c1d240a98006 0x1e1c5de8a61093e)) (q (w 0xc29780a91e66 0x42001c91109ae 0x3aaa054c49d094e 0x19fc72c852f0cd6) (w 0xa8630583e4846f 0xe488800309ae 0x3d7a11bc787046d 0xa8419e43498ace))))))) (q (q (q (w 0x244426b89a31b52 0xe3e00184f913c6 0x244450083511e5d 0xc49b84f913c6) (w 0x3dac71a8866874b 0xf9647287b702ee 0x39344728f9f0eed 0x24dc4dd82c51f1a)) (q (w 0x12563f9838f0006 0xf94482836106dd 0x200c24a898d1c16 0x1c04174871f110e) (w 0x27f44f786e5071e 0x278c1d28761093e 0xc26b891109f2 0xb9c181893887cb))) (q (q (w 0x5b44c682bd120a 0x2efc7db86dd029e 0x38bc1f289751512 0x27bc37283a500d6) (w 0x14bc49b89110de2 0xe3c27c800313c6 0xa8626b89110542 0x3f3c1a88761093d)) (w 0x13e44f1891109ae 0xe1508003126e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16980426839),(2,124826276857169123925016614),(3,1135039062862012549),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(21,596742111554383391329491157126),(29,108203214755541699262603271),(33,127557309071495),(35,113260906021007),(39,69822771817639228533178503),(40,1900382778440220122319243805644870331383765364067153362948),(44,1040456870329131143),(46,114362498031749),(54,3166850113202627106908418604445470220431294481),(55,1071984270166843558),(63,389300641935207681905832873525591345864708),(64,14020088513050473963580),(65,123158255804585),(66,370272078236985594391291418254612587675654),(67,62870046294216368882516103),(73,108203214755541699262930991),(75,14093884494345342009403),(76,53199193175658590463164552),(77,4868335426557697462388406817824798),(79,1491011),(80,8892344050210917433480),(84,132505782591621),(86,42540427911503047777816540015405826135),(87,1376313),(88,67),(95,9408978994411810865311),(109,100615985537171),(113,999917328669073543),(124,67103094659984316997820566),(125,132506252247209),(126,9372081014208897974367),(127,1085495069048594558),(128,1753254225954763819422961832527388271059811970501207703556),(135,15369732311),(137,93697912764113224678694965),(138,9445872513900143747292),(142,2576175538829464527169595507990557),(144,3837341632337058996253),(145,9408979014204631015586),(146,9408979015304142626978),(147,12953313430),(154,19608019637851744244579809760379093014),(155,107598678058756989990314020),(156,86441664311034065799340054),(160,1108007568822427798),(165,9076653868809680478247),(166,631424986754742959874925396127),(189,8892344059559316570269),(195,1153027620230922301),(196,1148557009375518910),(197,1148550411231920335),(198,1612345298226036774),(199,1135039063399309484),(207,1315079681447600132),(208,1315106069726666756),(211,633901773933556344464017268898),(217,810742502202318980),(218,1693410641274404919),(219,1026919682362613892),(220,1026919682631049348),(224,32038674285319895036256262),(225,1324114368627269638),(227,1139533865859792992),(234,74357461319995124302078087),(236,819750800968704134),(237,51178847960283412518800565158554279986),(238,126455716831369),(239,1035927981531652230),(240,13872483031964266717237),(243,1108003719927357575),(244,7424248318089935595931041951760422),(245,1022574140041488767624826994738),(246,279808000370424893023302664236),(247,38388006895667805359087654),(248,314472437127511361170209955878),(256,1769972931565568044),(260,3456776133339973017135969551267913723860271108),(261,76775645027646452603887779),(262,1085495067438268552),(263,114852565098911131977130029),(265,17614238560735380151424580822902341649),(266,102266259734690),(271,12953297046),(272,1693417238545883192),(283,1139543212245655721),(286,114861087508177387602190381),(289,93696104703966975552249871),(291,1843405),(292,118479379190005248588890142),(293,128452426897000134244352014),(294,9335137992513629642816),(296,626467786099344741526698008738),(298,105014636109975),(301,88517128732700),(321,14020097521899197530172),(322,111225344855152482161532945),(323,1139543211977179296),(324,8264708851355110244382),(327,1022575349041176426090307477557),(328,5192923329040788625411260795568180),(341,1612349146651205670),(345,93091014604860055328366597),(348,12617949348),(353,1107989974220185750),(355,2535588436701712375976671587041316),(356,11437260579666835849238),(360,1044961022799282309),(361,1085494518890414276),(363,104465886920854),(367,14093884498194169839678),(376,130870721258093759498174490),(379,626470505960830228878837932087),(380,16980385988),(382,1612345298225651719),(383,11074273413),(384,2654473861834998773418277943946542119205051060398296834054),(398,14905446626656480772125),(402,262462633392378466706752110620),(403,42207857209044621592651357396608229431),(404,869298643609600157),(406,815247201072857245),(408,1139514621251829917),(409,1153045214430617760),(410,1148524020133937302),(411,9445881521099197178046),(412,3121511),(414,1139542662422732993),(415,9261116804849248575650),(418,76775866442597092170309782),(419,628947292734008928875256070305),(420,9408920465212465315952),(424,9335137992513630257278),(435,111225344864161882050240529),(439,96716463925153882997776413),(440,115461676862963292084027486),(442,869299742987010207),(443,1148524020670759074),(447,106113543618696),(450,860288145685758111),(452,1148522919883980959),(453,77380661420849020725223623),(456,5132071149981424160061995609325730),(458,75566866777478066511241399),(459,9076667379610442629270),(460,1144019320927789214),(475,12617949344),(478,279807395833728110513388732462),(480,12953493673),(481,1148550411634393254),(486,761925),(488,16980345047),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(499,1044949476517675141),(508,108202698242201285713911815),(509,124826276740054089982205983),(510,1468220762757849094),(518,122060220784775),(519,15369732315),(521,1035945575865442438),(525,123705862897680),(526,1040449725517054102),(533,1387141674270367764),(534,1040432131183288470),(535,123314603042287727034376258),(537,923326993851793540),(539,15100878993),(540,932334193106534532),(542,14093884494344268242975),(543,986377388634980484),(544,1085493419378786500),(545,119860593524899),(548,1148544910854791327),(551,703177750449056501326776868884),(556,16376283341),(558,108313439240333),(561,130857387729111),(564,108203214755541699263078479),(565,933445177517486532621052477519),(566,1008899231706513438),(568,1153027620096893087),(573,9371954918370355814558),(578,609136323133350497794323972231),(582,14093884491595489198127),(605,1801489334743490578),(612,1228933),(614,1802436),(617,39556147848369406068297731828782481670079374614581),(618,16846323932),(624,886400735498763035596999549011),(631,122060220711062),(634,123709488226454),(638,8523220008206863573127),(641,139104395993245),(649,15101075592),(650,1148544913941799047),(656,262472305979671133941301526556),(667,9445818463006959730857),(673,14093884494344469831742),(675,1144031963700273247),(676,14362787959),(684,144295676237479092629783422816950273032236),(696,72846193355999146658308192),(705,11342626949),(707,1108003719927685303),(711,1148522920622260288),(715,12282232967),(717,13245334269153927553118),(726,15436906723),(732,9408979020804250853545),(736,42208120910081845462377113162088914997),(737,42208120910081845056404627247254151221),(739,77380587593330981445533858),(740,87421308928054),(741,126459139391593),(743,419247151880939454853340902423288399151110),(749,14610298723676822274079),(750,8855513643798457016494),(751,1085494515534733448),(752,12148162724),(753,1720497661725851710),(756,1071984270166769830),(758,13577312602188096593959),(765,626471413245770012427306827944),(775,1157565308946219104),(778,13134604256868827963428),(781,42540468506036442949183450916272398494),(782,1157564200911634496),(783,135252682399907),(792,2271899778577775274351287710793772),(793,1071984270166999255),(795,1157565308946088000),(801,14093884489946423025695),(803,125906363785380),(805,1135039063399170220),(806,1135037413527748780),(809,886400735609443500039659511887),(811,2341919588871502902098812046483449289775921500833964130335),(815,13503521126143398363182),(816,13503584177088541343790),(825,1153045214564942031),(827,1144046262788341966),(828,1080995317645164718),(829,1144046262788145326),(830,1144045712428351662),(833,4685909879624235917343),(843,14020088509751603486811),(850,11437508280944943357974),(854,107598788793268476805161028),(856,1720444882952634419),(860,125909249368228),(863,126035018231867610875183154),(910,8194885795656482901274490455908384),(915,9445881521098123124919),(917,8264965586776614797408),(924,8376944686985294753913264056713253),(925,631425591586592153365460287678),(926,933444573054567718107344601165),(936,111225787599531549473415216),(941,1153060608667254972),(943,1148536116574019782),(949,1720444884026638398),(950,14020088509751603191861),(954,1153061708313116862),(967,13208440776058035019846),(969,468407350286786580),(972,126112335646474244),(973,2393611566754480975206260221911057),(974,1787965337157812228),(975,5192905994554511962466671706652840),(976,1751958533056086060),(977,1823994134176776196),(978,1842030525603495980),(979,1032479775975929095683020595220),(980,103670074928321627548999702),(981,8302039248048467902494),(982,3547445),(983,3137845),(984,3318031),(985,3547409),(986,14352044320389790793794),(988,3219733),(990,1008926177124515936),(991,3547421),(993,14765711541),(994,3547423),(996,3252517),(998,38387896242220013063675951),(999,30830043577577798159613956),(1000,14499618272979467206722),(1001,14794766178158820032578),(1002,1783483730447679532),(1003,1819512527466643500),(1004,2287643992259098345492),(1005,2576128490155799620174094575067180),(1009,15369732229),(1010,38387564200851427920691238),(1012,28317776302989068784110057676141660974287203385348),(1013,122060220399751),(1015,3137847),(1017,3547447),(1018,93694961046367352297766943),(1019,968387732626989206),(1020,9297839136966555172918),(1024,9371954918371362455710),(1025,3547457),(1026,1148555906575147164),(1027,12148080787),(1028,3318085),(1030,3252551),(1032,12728730841903350251586),(1033,9297726534879094947892),(1034,37480722203630075017445425),(1035,14610298737421724516418),(1036,92368775725188),(1037,1026900988382969956),(1038,864771401797632064),(1040,1134987379439861884),(1041,1143994578694602878),(1042,9335137991963873828928),(1044,3514711),(1045,9445881516150522241214),(1048,1080944183911415920),(1049,42540427909027167699371856613660614720),(1050,14020088513049668231213),(1051,14429716627),(1052,963850593599782998),(1056,3514721),(1057,819735405523927094),(1058,16376283229),(1059,1724943536254419000),(1060,3416421),(1061,3449189),(1062,3481957),(1064,2535593389368748354153079787421732),(1066,3449191),(1067,3481959),(1070,118210789040294),(1071,9408947495606859612326),(1072,1720444882952659003),(1074,980486596373007170792585642030),(1075,1035908187637710950),(1080,3481969),(1081,1008886589873487968),(1082,124826092412252981700476978),(1083,810728206269186100),(1084,657604719426961424),(1087,3121529),(1088,14429905059),(1092,1876183),(1093,1040435979809554582),(1095,9224480056518695641235),(1096,96718751334932021088878623),(1101,77078319244940828349309135),(1102,38388006927208945669283871),(1110,14020097521897922011165),(1111,8486470663287281696936),(1116,1873562323957645368),(1117,77380587593330983257620649),(1122,11437373172956122243091),(1127,138552827412577),(1133,11342708886),(1134,314471832664470946167356915743),(1139,1153054010858872992),(1143,314474553264218049226603929629),(1149,1099003665552130198),(1150,711649014467035166),(1156,623995533130310267332200071364),(1162,309521886338924824917369618461),(1164,115463853326510728799461423),(1166,815249400767201437),(1168,135252212596871),(1169,864791743903596608),(1171,14020556910502270107708),(1176,115466288296759797763022903),(1178,35667148894162008299274269),(1180,314471832664470948366917042207),(1182,292188911957334103418732937248),(1183,35062685984358542472372253),(1185,940942028867007175288410374204),(1187,7932991765037983121540),(1193,132506655137927),(1199,869298644079460514),(1206,139103321735302),(1212,633901471333153050184327495884),(1217,70126147096801536703266948),(1218,1134992872366907445),(1224,77380144655277888233537695),(1228,105015844151461),(1229,132506520920200),(1235,1148522920622260386),(1240,9408979023553701355727),(1242,132506520920197),(1243,88521222651934),(1244,887309742778802308),(1246,122060220588179),(1247,1085495068646211720),(1248,77380144655277889642840224),(1249,8560329705973257527465),(1250,70126220802705890685010056),(1251,4686035992508094652447),(1252,1040424433796546693),(1253,76171218997795045942567068),(1255,1148541615004549255),(1260,9335065931073785004166),(1267,1139516821281816738),(1272,1139514621721690274),(1277,633902378211998707190869541023),(1281,9408663734191759048854),(1283,1139534415414280396),(1285,77078097884006443927306402),(1289,96716463916146683877261343),(1290,96716463916146683877253149),(1291,1103508366972870824),(1292,123159665180736),(1293,123159665098806),(1294,14093884498192558907423),(1295,1720444882952806462),(1296,9408852908468268966048),(1297,13171484234767120597040),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,14056855885013754445856),(1302,1085473625552068770),(1303,1071984270166614182),(1304,14093884498193834369086),(1305,1153061709319733421),(1306,93696289450634738238152726),(1307,7748648029807043665456612791214102),(1308,93696104730989123407880214),(1309,93694961032856553415680031),(1310,1153061709319864540),(1311,1148539965200285846),(1312,17114521759),(1313,3383679),(1314,3137917),(1315,314474553190408551085539557407),(1316,83021986971678),(1317,16376283269),(1318,13614260143428863828028),(1319,2576175539736601708340871393149008),(1320,123705729663112),(1321,108203214782563847118823494),(1322,3137913),(1323,9408979022452780179644),(1324,2535603292888877994092713793224736),(1325,2271904730338006202848682145497134),(1326,106113677393950),(1327,675614717339238430),(1328,1153054010859307228),(1330,2576175533993503016825790451154975),(1331,9408852909568585900192),(1332,604186074354943536044875022504),(1333,139104395993248),(1334,1148518521434792086),(1335,1148518522240098454),(1336,9003074083391570215081),(1337,1387138925356941332),(1338,13245199145770534174752),(1339,9076843046387410722982),(1340,1148557008704381135),(1342,127008023134358),(1343,14093884498194169970782),(1344,1108009217821393055),(1345,134155519803597),(1346,14093884498194169970750),(1348,14765670581),(1349,2150158270771006118243477641109550),(1350,15101075625),(1351,14093884496543291547703),(1352,3137857),(1353,1035953273654026336),(1354,132506654990502),(1355,74356280534697629862477956),(1356,2629943),(1357,1148538865956675741),(1358,16577429685),(1359,869296994543542434),(1360,9445818439364976648352),(1361,1153054010859290784),(1362,314474553079800153585719427120),(1363,3023207),(1364,12987512183940916576288),(1365,1153060608666992819),(1366,1153060609606779068),(1367,262470492037476332793191841836),(1368,134153036538003),(1369,9445818439365111021737),(1370,968383332164452484),(1371,9408924972108614082722),(1372,9445872513900344999997),(1373,16376365271),(1374,14429905065),(1375,104465886945415),(1376,126035128795205474451865645),(1377,9335137974922383736992),(1378,1026940575633997924),(1379,9408924951217222000800),(1380,87421711614087),(1381,16980345042),(1382,16980263069),(1383,92369781506076),(1384,127557107761288),(1385,8043748802220791185540),(1386,3416373),(1387,1080989269927731296),(1388,1679517),(1389,127008694296791),(1390,855784546259771542),(1391,633901773896676362166604251298),(1392,314474552120375780576875249695),(1394,810736450055700532),(1395,963858837386477632),(1396,8892375584755768656008),(1397,88521222914112),(1398,88521222914078),(1399,15570641059),(1400,3449209),(1401,292188911957334104518513066016),(1402,1044935730206638215),(1403,2393611569476002937898222418657297),(1404,2393611566754480975206260221927453),(1405,1026921332502495364),(1406,123705595445384),(1407,3383655),(1408,14093884494344268505150),(1409,8523395679379461947524),(1411,1153061707440586911),(1412,9371806280889343991966),(1413,2576175540341064627155385100779568),(1414,93696436884972440863948831),(1415,1144045712428294318),(1416,77380144857964063808397509),(1418,1153060608667254963),(1419,9224371956933029240979),(1420,633901773896676373164203933900),(1421,9445818439365110866080),(1422,12953297032),(1423,118207634505758),(1424,1144032512986611838),(1425,1143997327339405366),(1426,1085473624411127944),(1427,2393485284176568275008929151631392),(1428,309521885637763895933809229853),(1429,14093884498193834369118),(1430,12148088965),(1431,74357940935342691024781490),(1432,10738647185),(1433,995390086119030925),(1434,134155788238981),(1435,2576175541550174941234547688718396),(1436,77078356160951919358484642),(1437,96716463916146683877392415),(1438,93696436785893249061896230),(1439,1071984270166909094),(1440,314456417236916848212670988320),(1441,1876178),(1442,76775091584784699926102177),(1443,127558718603428),(1444,96718751479049957943935007),(1445,9445881522749001547998),(1446,4686036001856560807992),(1447,14020592970635370512500),(1448,123709689569415),(1449,77078245444448234050519202),(1450,1720444884026613847),(1451,93091568025198314727579684),(1452,107598936367221066481573924),(1453,1153054011261837488),(1454,93696104730989123407880230),(1455,93696104744503220824875046),(1456,11437553318590417379366),(1457,1134994527406293116),(1458,1711437685778645084),(1459,103670074928323276749135894),(1460,14020097521899197399100),(1461,314474552489270129104798400543),(1462,77077581330114941900103842),(1463,981890832444645522),(1464,8855464076159572877366),(1465,63145550647122476797166260155119534116),(1466,2352920464969264934159934936055828),(1467,633898146676441616215547707565),(1468,9445818464106941382829),(1469,77077323039681759478710324),(1470,1148555905367113890),(1471,11806713380046312505376),(1472,520014597561169297226174272228399463759921),(1473,2576128491667288936085707345477676),(1474,262463237855265752723526688774),(1475,114852565098911131373248581),(1477,1098981675453816996),(1478,14905446628856175190060),(1479,63145550647122476797166260155119796292),(1480,140200685887542),(1481,134152566751405),(1482,74357830281905344559308966),(1483,14429905032),(1484,9408947493956786569375),(1485,9224227824150620070042),(1486,77380661420846272550281435),(1487,7708197100478817968401885266673700),(1488,8117414157133750182035),(1489,981897982156128310),(1490,824246153520529555),(1491,936835043887792261),(1492,8892267485169968095374),(1494,1114145),(1495,10671595670),(1496,93696104744499372399837215),(1497,2352920464969264934159934936088608),(1498,14020088513050473963612),(1499,135254830145686),(1500,14020088513050473570349),(1501,9298023808193998979227),(1502,139104395993293),(1503,1384608),(1504,96718234826099057001496593),(1505,7084252354570109820981),(1506,76171329511625752231428252),(1507,1802309),(1508,16376324292),(1509,14093884498192089227295),(1510,9445818464106941358256),(1511,1153060608935756001),(1512,14093884496544566927454),(1513,1135026966690889852),(1515,15235514564),(1516,13171538285660035973180),(1517,9076811512392852299974),(1518,2150187988282608288812496662601734),(1519,1108009218089869510),(1520,118210789040275),(1521,9408965501208202059959),(1522,633901773675301922483341738146),(1523,1035947774888738918),(1524,1099008615971963085),(1525,314470321470415540720478142508),(1526,8855301951524280041616),(1527,9408965508355497377975),(1528,1098977825619255429),(1529,14093884498192089145375),(1530,886403456061535570322036416582),(1531,1153045214430601376),(1532,1153060607928934560),(1533,9445818456959444705440),(1534,9445746393866908729503),(1535,118209782243382),(1536,9445818456958974943392),(1537,74357424264358147099336872),(1538,1310853),(1539,100616589467780),(1540,12953198728),(1541,1605725),(1542,9445602264932722991264),(1543,936857587298934929),(1545,1148524020133937318),(1546,14094467253),(1547,1040445876421034153),(1548,32040297616812779986280454),(1549,9076843046387410083975),(1550,4259615214973086965939501976721855834537443372),(1551,15235195044),(1552,14430011573),(1553,981897982156111924),(1554,8265145769249180598430),(1555,8855256897381701705751),(1556,14093884496542821785631),(1557,9371810785588952809630),(1558,9298023808193663434908),(1560,1108016912255041711),(1561,15369650269),(1562,1107986125795221654),(1564,108203214782563847118823462),(1565,9003096601389706879145),(1567,1044962121102721159),(1568,1148541614467727510),(1569,963870386419851397),(1570,8302034753246813479069),(1571,633902378027445676620377243712),(1572,13577375657532561612848),(1573,141302345474184),(1574,14130498728526183006240),(1575,1153027619761283231),(1576,1139537163991171100),(1577,127555161366692),(1578,7708197100478707247403394881036341),(1579,15503909011),(1580,1085494518890414216),(1581,119860593524904),(1582,117660965437526),(1583,1153045214430208095),(1584,115457101755155197461012511),(1585,1135011022027219100),(1586,262463237744553761983627837444),(1587,9445881518900173586611),(1588,869295344336420894),(1589,14429905056),(1590,1085494518889906311),(1591,9297978754048064987190),(1592,77380587377132908953485472),(1593,5152341173534926836467689682354326),(1594,96768366002340),(1595,9297978755151536250903),(1596,14020088505352482988085),(1597,14429716639),(1598,1035953270835454006),(1599,14093884498192089202719),(1600,14093884496544566927422),(1601,1720444884831944766),(1602,11437553330685045284895),(1603,1720444885033402462),(1604,93091826531819124884414500),(1605,29233467219286267020100236437038176639956897906694),(1606,8781695141205171814550),(1607,71637415128336662732808358),(1609,100067638255673),(1610,77380661380311127124476073),(1611,8855473082259450224692),(1612,1144014365272825887),(1613,51512453065616208219943843966514274335),(1614,8560113498003617153156),(1615,15100993695),(1616,1098978926540431493),(1617,1139511323186765957),(1618,1080989266974941236),(1619,1144046262049292393),(1620,1080989267109158966),(1621,1135039062794535017),(1622,131956831232101),(1623,810733703222796349),(1624,63777589254200074196631684),(1625,16913301621),(1626,17047535735),(1627,950367834143244420),(1628,990891434696556676),(1629,15302295669),(1630,824257697989820468),(1631,792336033003343697522104664119),(1632,5192928280801167231442936556495010),(1633,9372026980360896454806),(1634,9445881489758954578080),(1635,756690507694350397),(1636,14094388902452215595070),(1637,213310356627460),(1638,126035128867289459990429732),(1640,1080994217999302821),(1641,9445881522749001294014),(1642,111225344864159682825683021),(1643,968371787091099795),(1644,968373436358566035),(1645,15100879005),(1646,15101255839),(1647,1080994217999442092),(1648,9335137974922786513058),(1649,1108003718585311410),(1650,936862535100989575),(1651,1148541614803255489),(1652,139102315258013),(1653,140202162667727),(1654,16980263117),(1655,981897982156210240),(1656,118211661512887),(1657,7708078258235046477295710500200484),(1658,1144034165945630846),(1659,9408979023552426025150),(1660,123709958094993),(1661,16376045731),(1662,633902075796053850299794063534),(1663,968383331761438748),(1664,122060220391559),(1665,1040432130579267720),(1666,107599010140684363347304516),(1667,1148524020133838998),(1668,1711506404651393084),(1669,14020097521898996146236),(1670,14020088509750529458235),(1671,14020088509750529450013),(1672,127557308579973),(1673,14094344325),(1674,14093884496544902029359),(1675,9408979022453853921468),(1676,9076766473646994022559),(1677,127008492937426),(1678,2393485283571957786742675004956694),(1679,9408979023553701462238),(1680,107598678058758090038738980),(1681,14020088509750529499195),(1682,8228216236355917185054),(1683,487337520944197132207103449395312938311712),(1684,14020088513050138124341),(1685,77380661380308928101482672),(1686,107598678076773038438522948),(1687,8892402629997260832913),(1688,76775866442592144233611414),(1689,756683909819277361),(1690,8228216230858358964254),(1691,92368775749766),(1692,12282232979),(1693,108312969494662),(1694,96718677547955176494858271),(1695,14429610120),(1696,38388006967746293205024816),(1697,15503909014),(1698,1310743),(1699,107599010140684363212816420),(1700,122060220710935),(1701,9298258014618626179228),(1702,314474553264303623119095431224),(1703,1085469776657326242),(1704,1153045214430617793),(1705,1153045214564942029),(1706,123705863176220),(1707,131956697530473),(1708,8892375605650314944687),(1709,981902380337037398),(1710,113945944395045975534002214),(1711,9408947493957323702462),(1712,118211594346631),(1713,1896080322094497848),(1714,124826276771579287373799446),(1715,5192928284428498070106432943407262),(1716,15237582629114894598206),(1717,8892402622299001897102),(1718,15503966423),(1719,1044962121573073032),(1720,1085494518219407496),(1721,2576175539735826751410799204818976),(1722,1085476375002161288),(1723,309519165997544756919495245870),(1724,2941239),(1725,124825944802264998271033414),(1726,9076883579334148350118),(1727,14093884496544365264951),(1728,8228216242957416915008),(1729,108207678930658481849278534),(1730,981897982155915292),(1731,1098981675319541929),(1732,74357424264358147099312296),(1733,1080983771162443888),(1734,2393485284176568275008928950255638),(1735,14429888645),(1736,127008492937366),(1737,1108003719927685279),(1738,2497932577011142002350854962983635232848617528),(1739,3456963997290248039936417732789361734018588725),(1740,15101075589),(1741,127557309087877),(1742,633902378359595187678180262094),(1743,122060220588167),(1744,1040435979809603750),(1745,8818588628804915822788),(1746,1153061709319905485),(1747,9445818464106471358633),(1749,554659404806723919120503537800),(1750,1468220762757849127),(1751,93695551342177711003418671),(1752,767558491468895913001336619015),(1753,140202431144134),(1754,9408947495606859612358),(1755,108203030288100962167349295),(1756,99517749076101),(1757,134153371984027),(1758,1153045214564835488),(1759,140752589545631),(1760,16376324229),(1761,93091014645394101443641389),(1762,63145794036039534005949776665151807545),(1763,1310865),(1764,100616589541508),(1765,127005875314835),(1766,1035950524204638342),(1767,1153060608667295932),(1768,1013402285201653776),(1769,123705862881296),(1770,92369648279684),(1771,1144040764491153513),(1772,14020520895449146540148),(1773,77380144830940816776732848),(1774,127557309071529),(1775,10738647175),(1776,10738720903),(1777,92369715257374),(1778,14362673249),(1779,139103322169540),(1780,1134999475543875677),(1781,968366288995926148),(1782,14429905031),(1783,107603142224867673034735684),(1784,10738606213),(1785,1108007568553951415),(1786,9003038028203050729604),(1787,108313170821254),(1788,123707340349576),(1789,626455997522892332621903347847),(1790,896308694622478468),(1791,950348591616041092),(1792,14093884491596093440062),(1793,115457101755155197662339103),(1794,93696769065980654686494770),(1796,14429520007),(1797,123707340431519),(1798,1310855),(1799,869299743725289634),(1800,131956831748201),(1801,12617949362),(1802,116011228913830),(1803,14093884498192559169598),(1804,135254360244374),(1805,1040432131384615062),(1806,74356059200793093166407842),(1807,134155788320978),(1808,292188005262969388596950442001),(1809,69520245214845237038596230),(1810,9445818463007429894320),(1811,1044949475913965713),(1812,107598678099293235598630948),(1813,1153054010859307168),(1814,5192893615155299808382027172421801),(1815,1802373),(1816,3088695),(1817,134155184259205),(1818,11342708869),(1819,1098986623591686278),(1820,1384598),(1822,1108018014988288207),(1823,711647912471830561),(1824,16577691858),(1825,999920077985431702),(1826,115457101795695841719599151),(1827,16376357019),(1828,292188912105083718936683905080),(1829,4353940567533753491512),(1830,11437553318590417379350),(1831,100617462030469),(1832,5192925804921273132636621099106478),(1833,1148545463832297679),(1834,125906699329705),(1835,9445881521099398504670),(1837,1044962121572974728),(1839,65894242622850078675615876),(1840,1139548160517439645),(1841,11806488200064943972400),(1842,16980386002),(1843,9445746397715132317841),(1844,1108003719927685270),(1845,15101075606),(1846,10671538321),(1847,123706400825494),(1848,8302039248048468779060),(1849,1148544913002610895),(1850,108207678930658481849253958),(1851,14093884498192558989367),(1852,7748791630851748451635522859499567),(1853,1108007568822427783),(1855,15101173956),(1856,1108007568553951367),(1857,1080994217999245484),(1858,96717644530285399425548319),(1859,9445881522746383933623),(1861,9445746397716004724893),(1862,122060220711071),(1863,93091900089111838659616788),(1864,5192923329041194462796328870584482),(1865,762606125446892033885715275796),(1866,14020088513049064284205),(1867,122060220711095),(1868,16980304077),(1869,16980304029),(1870,1085495067438252168),(1871,1876188),(1872,63473212966837899587181743815665393708),(1873,9445818456958437687455),(1874,118209647952019),(1875,16376365203),(1876,1153061706366836926),(1878,1855547925448163384),(1879,132506252263593),(1880,1876115),(1881,77078356138428975969476770),(1882,127557309087913),(1883,1013430876330262687),(1884,1044934630695026821),(1885,633901773896676373164203933905),(1886,1108020211259728038),(1887,9445881516150992003248),(1888,8560158547195238596744),(1889,127558718456006),(1890,132506520838351),(1891,1153054010859069609),(1892,1044962121103302792),(1893,96717644530288698296041501),(1894,5571511255235857735735),(1895,1144001726661034110),(1896,15100797064),(1897,2535593389368416137097924655177757),(1898,1135000024628928636),(1899,633901773896676373164203925708),(1900,1108003719927611575),(1901,14899929271),(1903,12282405028),(1904,16980336836),(1905,1693418338057494584),(1906,9076843046387410346119),(1907,9003074083391569952901),(1908,1044931882184417413),(1909,111225344864161882049978405),(1910,1400684363083743288),(1911,134154580041892),(1912,15100797078),(1913,16980025501),(1914,1040437629076996243),(1915,15369732306),(1916,262470492332655769768214151186),(1917,810735354235617332),(1918,1040437629278322857),(1920,1153045212618539184),(1921,1098999266230403222),(1922,9335065932723052249140),(1923,8560325195776425787526),(1924,1035927981732978822),(1925,70126183859670450447646854),(1926,93697912764109926076661782),(1927,9445818456959310471328),(1928,9445818463007429730480),(1929,9445881507354093281437),(1930,9445602257236074447005),(1931,17614360195764928077432756408097587204),(1932,96718234970215894479208465),(1933,15680241428791619616816),(1934,864778549764063296),(1936,9076843046387410657446),(1937,5192928284428645743144262272819362),(1938,74357719601440902302277839),(1940,1013402285940146206),(1941,9445818463007429484711),(1942,115457101755155196991250463),(1943,1148557009308385505),(1944,1900707),(1945,131956832239721),(1946,314465182133594509959883964448),(1947,127557309087879),(1948,633902378470208089326778843164),(1949,100616052662408),(1951,1099002018901803167),(1952,1098999266230403231),(1953,62568626536596447358476422),(1954,9408852910117267865652),(1956,15975452360722967076886),(1957,124807321936022),(1958,819747499681521727),(1959,127558852845737),(1960,1035953270701236276),(1961,1153054010858872991),(1963,126459139350633),(1964,1153060608063275196),(1965,1080989265364328476),(1966,1080990366486569012),(1968,633901773675297423283573186764),(1969,9445872510601273245915),(1970,16980418785),(1971,8302034753246746378385),(1972,139103053660328),(1973,16979828883),(1974,140200014823583),(1976,15504023716),(1977,860289795288826018),(1978,1044962122512277637),(1979,574474000446768720772995268740),(1980,1044961022732017800),(1981,123157382619188),(1982,134155184144531),(1983,125908712800453),(1984,1008928926440464542),(1985,1139532215585505332),(1986,132504104542374),(1987,1080956279209861169),(1988,122406174444905658178387972),(1989,76775645023116464495968308),(1991,619044377583625459246442791044),(1992,1098986073970106534),(1993,9224480056517353636003),(1994,9445881522748598812892),(1996,1153060607593316540),(1997,77380144848951916751347888),(1998,77078356178969069868556492),(1999,139099093852317),(2000,15033761879),(2001,114362498449553),(2002,127557309071505),(2003,9003056068993060733037),(2004,9445881522749001293887),(2005,1157564203730337856),(2006,119860794556561),(2007,132504104542371),(2011,990892534208200836),(2012,120958561304712),(2015,3837215531547492589573),(2016,7896026205551691227270),(2017,15369633961),(2019,3837193013549355737107),(2020,1044962121035686024),(2021,1035953271506542656),(2022,1080990364875956252),(2024,65894242622850079749456006),(2025,1080989267780247616),(2026,1139543211976753216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2719865 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ea150cea710e5 0x26241a782e51dda 0x14a4480861b1ace 0x18744198711017e) (w 0xc38084d713da 0x20944f086e5125e 0x3e844cf808312e2 0xdcc5cd40bf89f2)) (q (w 0x3b04398832b071f 0x3bb4642432b839a 0x36ec19589890b86 0x1d84302806b08da) (w 0x20940418971017e 0xc38086f109ae 0x13e44cf89e10dca 0x12cc76440bf9f42))) (q (q (w 0x3d0445f81c700ce 0x24bc378814f02ba 0x3ea4166432b8c02 0xc047ca80c5038e) (w 0x1fcc1cd89b3015a 0x221c14689ed0e22 0x278437287010e3e 0x13e403580bf12e2)) (q (w 0x71a056cfa10006 0x5747a088bf1f92 0xc0649786f1029e 0x1e8c0fb80c51e19) (w 0xc0449a871d04be 0x181403580ad0c1e 0x1fcc7d089e51366 0x2d47df800313da)))) (q (q (q (w 0x200c50a89010f26 0x1eb414682af0332 0xc4c380871f110e 0x25c44f086e5017e) (w 0x17c0ed40ad89f2 0x368412f88730516 0x54c1a78935157e 0x372c224890106de)) (q (w 0xc4c0568989039a 0x1eb44018fa1017e 0x1b94380871f110e 0x27b44b8800313c2) (w 0x3e7c48040ad89f2 0x2fc497828d0fea 0x1c0438f88870fe6 0x23844b889e10dca))) (q (q (w 0x21ca0edc4f9015a 0x372c3078d951c5e 0x14f40ed89891e72 0x2fc4f680ad11c2) (w 0x278437287011f42 0x2402056c00309f2 0xd6c1fd83a90656 0x200c00184f909a6)) (q (w 0x76e18987611486 0x38bc2128401038d 0x340c02c8f771a76 0x1ac302892f1b96) (w 0x24047cf88e080b3 0x1644c483fb03b6 0x24bc0018971015a 0x21ec4438fa1017e))))) (q (q (q (q (w 0x278437287010e3e 0x1814128405989f2 0x16427c892f0006 0x1667d080bf0736) (w 0x328c6e5872b1c35 0xb9c174898912e2 0x13e405f8fa100b2 0x1a4c7b140598006)) (q (w 0x109c2f487bd0d2a 0xa8420481cf15a2 0x15c403581c71c5e 0x2b5c4ab85f10de2) (w 0x16600184f900b2 0x1647ea833d129d 0x2bc6cb8290815b 0x2f3c3be87610736))) (q (q (w 0x2fe2e8877d14f2 0x29ac0bb816d197d 0x1c7c4438803015a 0x16465d8701015e) (w 0x393404d8d4483b7 0x76c4b283fb1296 0x21ec00184f9017e 0x2bc38f88870fe6)) (q (w 0x2b465d870100b2 0x15c06a8484815b 0x316c40c894d03ae 0x1b6426084bf07c6) (w 0x38bc73282f90d9e 0xc02c80ad0a5e 0x5b478e80f0815b 0x38bc4d68c8511f2)))) (q (q (q (w 0x330a05fc52f12d2 0x76e0358605193a 0x260438f8e31017d 0x3cbc71781db0b82) (w 0x93419e891f12d2 0x32ec297870109ae 0x2fe05680590006 0x1d8479780ff06a1)) (q (w 0x2ae207fc0590006 0xbdc2bf83a90e5e 0x3d4c757814f08fa 0x135c3c38a6b14c2) (w 0xb9c02c852f0de2 0x76e001860501fe 0x393404d80bb01dd 0x21ec1fd88870fe6))) (q (q (w 0x26e17387010e3e 0x26c48b8f3f11e9 0x3fc0ed832707f6 0x21ec401860500d6) (w 0x1bc4173871f110e 0x32ec29784f90e02 0x2fc05680590006 0x3abc23e83468137)) (q (w 0x1bc43c38a6b14c2 0x181477240bf8a5e 0x210a0edc6d90d9e 0x13040ed896d0416) (w 0x3fc05f86051cca 0x2b404d86051c5e 0x164297800309ae 0x38f47ce8b448137)))))) (q (q (q (q (q (w 0x14bc3c38a6b14c2 0xb02056c2f907c6 0x27c205fc75d19a2 0x2fc489896d03aa) (w 0x1b6425f83e3015a 0xbe436786d50dba 0xc37884d71512 0x2b602c809b0a5e)) (q (w 0x39940ed8cfb12d9 0x3c847c940ff8de2 0x76c1f1896d0326 0xbe436786d50db2) (w 0x75630286f11cca 0xc04d80ff0159 0x254c4b6409b80b2 0xc0ea89131aae))) (q (q (w 0x1e6202cc0590136 0x6c4773409b814a 0x3d3c7b28fa0814b 0xe02c80030bfa) (w 0x16618981611765 0x2592056cb010cad 0x116c05f40ff9e9a 0x133436a86dd1cc2)) (q (w 0x1bc429e834319d2 0x80418282ae817f 0x70c3e787cb033a 0xb340628dc30dda) (w 0x1fcc3d68b5f118a 0x7ca062c2e3051a 0x6a419682710132 0x1940b9800f00e2)))) (q (q (q (w 0x26606c8a7c80e3 0x35642f28b770429 0xcdc36987330e6a 0xdf43c18663156e) (w 0x101430285ea8387 0x76e25e809883ab 0x275c06c8e3912b9 0x21fc38f420b931e)) (q (w 0x94625e84ec849b 0x9c64bb8d291349 0xf5a148c6c709d9 0x15342c442a19b36) (w 0x205c28d879885ef 0x167a17cc0b10f3a 0x3d9a180c55f0a46 0x3e42cf43278ad2))) (q (q (w 0x94c60640f98ad2 0x12bc77b8eba84a7 0x1bc425f85250e5e 0x13c2195c5250b3a) (w 0xc4c49c432d8d82 0xd0e001899c867b 0xd1e0ca81970dbd 0x26b44878a13132d)) (q (w 0xe962ad832a86a3 0x1b0475e43e58f16 0x116e2ae87268893 0x2552236c00312a9) (w 0xf943c5892b18e2 0x13b21f2c0030302 0x1584339448587fe 0x9a6134868c892b))))) (q (q (q (q (w 0x121224fc6fd13bd 0x366c1ed44858ac2 0xffc2428d9f137a 0x134e2b0871b0936) (w 0xb4a2a6c5611b79 0x362c5f383d715a6 0x15c600b801b0022 0x27622e0c71b1db1)) (q (w 0x165c5fc852f0666 0xf960c083e50f16 0x1c5c27686d90bdd 0x183e06b88188b87) (w 0x399a30cc3d71bcd 0x1b04148461b8ac2 0x15341d28a068523 0x15360c0878b17f2))) (q (q (w 0x18763a186a70e89 0x13bc279850f0af9 0x195e2958a9a8c93 0x19ae07380df07ad) (w 0x173e31586230b9d 0x19b618c83091705 0x133426885090a7d 0xcec1ba45098df2)) (q (w 0x3dfc29684ca86eb 0x1c842f184f08d27 0x11622f1c6cb0daa 0x2ca38ec6c90dba) (w 0x1cae262829f01be 0x1cc636886dd09d9 0x1cd61ec83db09d9 0x1c7a3a1c5411699)))) (q (q (q (w 0x1b94578884b0d5a 0x212435588b88d5b 0x224c37289430e7e 0x1a9438f47478d5a) (w 0x1fec3ff8a2515e2 0x12462488cd48d4b 0x1fea3a5c3030579 0xc4c341474d9ad2)) (q (w 0x1a0e18a86828eef 0xf243dbc29d1459 0x1c946bb47cb9b12 0x1f3e28e8d0f0e82) (w 0x7e457a805f1eed 0x17aa412cdcb039a 0x1c5c2028193032e 0x15b461148279256))) (q (q (w 0x79c15048338ae6 0x101438b8c57083e 0x216e001896e8543 0xff61fe880d0fa9) (w 0x3bf44a0865110cd 0x3c00c82051f5e 0x210a406c211002a 0x6440c48d197fe)) (q (w 0xd1a488c015001e 0xd1e39684bd0de2 0x3c00c82e711a1 0x211c3b3491b802a) (w 0x247e37187230dfa 0xb02494ccaf16d1 0xc0c18a89170df2 0x245a160c191032a))))))) (q (q (q (q (q (q (w 0x654174892d8bc2 0x181440c496d8322 0x540078019131f 0x26ec57788189377) (w 0x24dc0078019002a 0x133428c861c9377 0x27663068818939b 0x281e0c881950bc1)) (q (w 0x188c62a83cd0c39 0x206c489860d1282 0x28a45038877124e 0x1c7c160887d1092) (w 0x26ec37f81910be2 0x207400189450dc6 0x3cc400a800f0032 0x6400a881d12da))) (q (q (w 0x16cc4e643cd801e 0xfe43e945b387be 0x140405384bb0012 0x16a449d89250e72) (w 0x2cec47e43f995fe 0x208c0fb8a4104be 0xfe44188b690c1a 0x1d1c62a806b0c5a)) (q (w 0x2d5c0ce85b31226 0xb040c98191051a 0x212444387ad1006 0x1c7c43d887d1452) (w 0x246c37386ff0bea 0x5400c800f1072 0x64007883911a2 0x1e4c46843f9802a)))) (q (q (q (w 0xfe400a800f0032 0x6400788390582 0x1fda160c5f5002a 0x25243bb88f11492) (w 0x24bc2218ceb07fe 0x12f41e88e650a52 0x20e474d801d1d32 0x25140078019002a)) (q (w 0x3c40e89bb0582 0xd1a160c0150032 0x17c45a343478e26 0x20621fcc1970322) (w 0x64416089330d72 0x540078019032e 0x12ee50389168583 0x11bc55742c18582))) (q (q (w 0x6fc17e82ce8e73 0x1f543e4879d0342 0xbf637f893b124a 0x3d5a160c3cd0581) (w 0xb021e6c5d107f2 0x181c5a343f9824e 0xbf23e9c1970322 0x2d5c5608d0f016a)) (q (w 0xacc190851d0856 0x24bc00e8a29051a 0x250428981751b6e 0x244c7d7806b177e) (w 0x64444881b0b52 0x1b9c1608015001e 0x1eb43f983cd05ca 0x244c406864285fb))))) (q (q (q (q (w 0x234643d8a430582 0x23444788a4907f1 0xf341a389490e3e 0xc41c854d125e) (w 0xb0400a800f0032 0xd1e17286e70e1a 0x21f443d8aff05f9 0x1c341e6871f110e)) (q (w 0xd1c4a282e50dce 0xfe62f88f3085fb 0xfe448f880d1031 0xb0400a800f0032) (w 0x126c221491b85ca 0x16842d185230a5a 0x25b62968bf6924f 0x249c2b3855d0886))) (q (q (w 0x1e3455149bb8f0a 0x110c41889cd8a5a 0x15042af85691656 0x60400a800f0032) (w 0x2d542ac4a078582 0x19445958bb90e7a 0x281c493878d1282 0x21f443d8a291486)) (q (w 0x246c47887cd0e3e 0x26ec4a489c70e46 0x13e449783f90302 0xd1c4a282fd1256) (w 0x24ec49286e705ca 0x2c2a1a3c70d0582 0x250440d81f304be 0x3ebc35c806b101a)))) (q (q (q (w 0x23f42aa8b4d015e 0xe5c30f85c9069e 0x64c0c88195040a 0x25145c88949032e) (w 0xb04440892b0006 0x3c00c80151086 0x244c12f8c74872f 0x64c0c88623154a)) (q (w 0x23c42e48c688327 0x3ebc4a081930aaa 0xf3400189451222 0x3c42188811256) (w 0x2e444a480150032 0x63c2e641938582 0x24cc3e983e91c3e 0xe5c36086cf0326))) (q (q (w 0x1c140cb8191040a 0xf340018b911292 0x210c16088811256 0x63e00a8019001e) (w 0x236c40c4193868e 0x6440c9892c832f 0x236c4894193832a 0x5ac4a280031492)) (q (w 0x234452188f1190e 0x1b9c172871f10f6 0x1c14160800f031e 0x12ec0c9854b0cb6) (w 0x13e4495419587f2 0x208c5c884bb05fa 0x3c00a8019032a 0x1b9c11041958582)))))) (q (q (q (q (q (w 0x3b34166422185ca 0x250405d881b0ca6 0x2bbc7d788db0c16 0x21ec3f98aff1226) (w 0xa341728221110e 0x6040c984bb031e 0x1bfc1608195125e 0x5400c800f07f2)) (q (w 0x63c4dd8822831f 0xb040ca892f0302 0x63e00a8019001e 0x64e3c285630b45) (w 0x25a0cac6231e35 0xb9451c422186ca 0x24dc77e881885fb 0x6410282c1031e))) (q (q (w 0x8161088015001e 0x8462eb8dad0ba9 0x13321a3c98f104d 0x5c45fe43978a62) (w 0x1c8c526868c879b 0xfe631185f30ca2 0x2d9225dc5230b41 0x188c3a3454b8c42)) (q (w 0xd6c5c08e628ab3 0x110a30fc6e30e46 0x3bda35cc52d0a46 0x81430c47cd8a46) (w 0x1f4e2b187348c33 0x247a406c71710cd 0x209e17385f70ca2 0x1c4c42188671046)))) (q (q (q (w 0xf64276871b0e2e 0x1864410820507b6 0x1b8c2fb8d628c33 0x210c43388a105ce) (w 0x1bec38d871705be 0x3dc032881891a3 0x23f40ab88f190f2 0x18660a786190aca)) (q (w 0x8141ed83d909e5 0x247c74d88209223 0x208c17385f70ca2 0x1c5c389884310ce) (w 0x361452489110e36 0x18643de815b02c2 0x8142198439087e 0xd6c411461989ae))) (q (q (w 0x246e38d87131086 0xd844218d1911f9 0xf6c1ec882306b6 0x249630c891b040a) (w 0x23f4524857709ed 0x1ef227bc4d702b6 0x246c49284f70fa6 0x10e41ec843f0c32)) (q (w 0x13de10283db0866 0x308400e831310ed 0xf5c26846199d36 0x1bc410287d387b6) (w 0x249e6108876924b 0xb9c42180d9128d 0x24b610283d9015e 0x8141ed83d91db1))))) (q (q (q (q (w 0xc546c649338e26 0x308443b893b851a 0x210c38184f30176 0xf641eb892d1266) (w 0x81438984f707b6 0x1cd2492c9251042 0x210c1ac88fd0aee 0x249410287131266)) (q (w 0x20642588c0e924b 0x1fec1d6826b10f2 0xf641eb82e71aca 0x249441184f7040a) (w 0x34c06c857d1086 0xf6c1ec84f30176 0x81421f8439124a 0x18641d4492d8a82))) (q (q (w 0x380430cc8a71006 0x210c433882105ce 0x24b438d871711a2 0x208c27b83d70a82) (w 0xb32468c205124a 0x1adc3f9892d9a92 0x18644988c81110e 0x17dc328891f1042)) (q (w 0x81427b83d907ae 0x249441186fd11a2 0x1c5c421886705ce 0x81446887350e36) (w 0xd8452484f289ef 0x249441184f71236 0x135c10283db07b2 0x29241b6884289ef)))) (q (q (q (w 0x65a30cc4d701b2 0x210c1b688fd02d6 0xf6c1ec84f30e36 0x10fc21c84f719de) (w 0x65e30c82050866 0x17ac2f282570cf5 0x186637c84ca89ef 0x1cd610283d71841)) (q (w 0x17c42fb84f710cd 0x10e41ec83dd0cfe 0x1d842fb880d040a 0x1c7c3738926901b) (w 0x150435b892c91a3 0x1fcc5218e010ece 0x1944468888710f6 0x1c6c38b884310ce))) (q (q (w 0x65c10283d907ae 0x244248dc80d0dfa 0x6ec5ae884301ca 0x21dc433864f0bde) (w 0x290c39a8e010ed6 0x221c43d857d0fe6 0x2d3441088d11bce 0xf641eb83dd0a82)) (q (w 0x1bf43b0843f0872 0x8140cb880d1236 0xf6c1ec891b09da 0x17044214197840a) (w 0x1cd443b82e50b83 0x8141ed83d9032e 0xb9476c8842832f 0x208c38983db07b2)))))))) (q (q (q (q (q (q (q (w 0xf5c4938205032e 0x3e8c43c4735840a 0xf641eb8489092e 0x564478480d840a) (w 0x22144208589029e 0x20342bb88fd0a82 0x208c2b187bd1816 0x10fc2198439032e)) (q (w 0x12da0acc20507ae 0x17c420f842500ce 0x210c38181590e3e 0x13cc43b80d90dce) (w 0xf641eb867f1842 0x158c39a871307b6 0x10cc21c81971046 0xf6c1ec84ed040a))) (q (q (w 0x65c4118713040a 0xc7c0cd8c8882b3 0x13320cbc6ed1772 0x33ba376c20507ae) (w 0x2bc438f82e9151a 0x74190861d1126 0x1ef239ac5190a62 0x17e4311873509f2)) (q (w 0x1bd4378881b1042 0x10fc0ac8d5b0dc2 0x206410284330872 0x356c38587d30dda) (w 0x10fc219843902b2 0x1ac2124159840a 0xf5c0ac88670c0a 0x56640c820507b2)))) (q (q (q (w 0x8141ed83d71829 0x2aba0acc15910ee 0x146c18783231cf2 0x1584740430f8a3e) (w 0x1b862ad8e808867 0x2b82376c18114cd 0x1df4195473582ae 0x6cc01684228657)) (q (w 0x24242e2822d08ae 0x33459a83dc8847 0x1b1436684f11d02 0xc3c04047d38db2) (w 0x188c3918b6508d6 0x21ec521887d1452 0x3802187c88310e2 0x35441c480d9486))) (q (q (w 0xadc47d481b8196 0x6a440d8e130356 0xba44b78297015e 0xa5c2f082e7130e) (w 0xb9c4c382e912de 0x1e042988f12856f 0x16a40498d2690f3 0x362c008815891a3)) (q (w 0x12945a8801b11e3 0x14e02980869223 0x21e56a8a2919e5 0x246e1f489831ded) (w 0x502492c0330999 0xc545d949278ade 0x115425b492d8dd6 0xbfc76780f09267))))) (q (q (q (q (w 0x1adc04042ff82da 0x3264146892c9283 0x329c5cf4947932e 0x260e5088a0f13ee) (w 0x158426883ff0521 0x26fc653498f897a 0x277c380871f0be2 0x17c438f498f931e)) (q (w 0x11fc24084ee9377 0x14ec2958010940f 0x1c5c2058bda9427 0x14b429180108817) (w 0x148c7214a39924a 0x38e2526c4bd0ab6 0x25940198a639642 0x7542838bd694cf))) (q (q (w 0x127425381e319ea 0x10146b6841f084a 0x17c46538dd70e2e 0x6e411181fa83ab) (w 0x23b253dc1bb182a 0x14ac4048087063a 0x24941f0897f0a32 0x91453d801f0352)) (q (w 0x16dc2ec8a53089a 0x21ec4248aff0b76 0x3b84508871f10fa 0x280465a8cf50b52) (w 0xfd41ff8405094e 0x183403584250852 0x1b9425e81991412 0x259453381d513ee)))) (q (q (q (w 0x1b14268431d9112 0x181460b847709ee 0x12f438b84051ada 0x1bc44288a10889b) (w 0x1b9426684d10a32 0xc742268cb5141e 0x7544fb84bd0332 0x756444896514ce)) (q (w 0x25fa18ec52d1e1d 0x1332226c2e51842 0x3c40b5857d0a0e 0x39a417489ad1cd6) (w 0x308476d80d912fe 0x11344cb871b097a 0x30520eaca6703aa 0x18ac30e444d8982))) (q (q (w 0x26e471c44f78646 0x9ac50780fb0066 0x232c4cb8949075e 0x263c51c4851886e) (w 0x3cc5918033035a 0x1b8c42887ff15e2 0x7544ef80031422 0x254c65c485180d6)) (q (w 0x1d044c18dd70a32 0x28a435b81ab0352 0x1ff468e897f1092 0xd440618947127e) (w 0x1c040cc8949121e 0x284418d839b0dc6 0x214417f82c50006 0x284418d84f913da)))))) (q (q (q (q (q (w 0x25940ea89df0006 0xd4627c89ec8357 0x277c27c8cdb13d9 0x25940d588ed03aa) (w 0x243c17f89ec8357 0x4ac5dd813085ff 0x58c0ab82fe90a3 0x25945d680651196)) (q (w 0x2c8c71c41638356 0xba4173897f0352 0x26b20b1c163015e 0x277c1a88163151a) (w 0xeba0b1c96503aa 0x5020d5c31b02ba 0x250415a41d58ab6 0x213c42687ad112a))) (q (q (w 0xad631186eb1c52 0xb4a17fc27f03e9 0x292c4114351880a 0x2644578a17053e) (w 0x36471c84bd1ac2 0xfac72d8f0a909f 0x18340358a630016 0x13e44ef8965109e)) (q (w 0x14ac267484f82c6 0x251e298859e9283 0x1d9a4a4c6f91d4d 0x290c17c8e7708e6) (w 0x1fec01280b50072 0x24b45ba8d8d0a3e 0xb8c5a08d730752 0xd6c3848723051a)))) (q (q (q (w 0x28ea17cc31b0dd6 0x258a4c1c35905c6 0xbc65b498f9daa 0xe5c70680f7099e) (w 0x34aa017c1770a62 0x18fc7884a638f02 0x29ee06684f294cf 0x2a1e218843b0a7d)) (q (w 0x2a3656983ff0021 0x141c23b84551845 0xfbe1f78e7e88ef 0x12b625684a31845) (w 0x2ed2540c6dd1501 0x28763918a1d148a 0x21da54dc6b71b19 0x252a552c0d7019a))) (q (q (w 0xd3c3f24ab980d6 0x150436e81bb05b6 0x36427784f310ba 0x15bc54684f295a7) (w 0x39425e8e99176e 0x2bbe6b287fa95c7 0x30047828f0f1845 0x12ac6114af5874a)) (q (w 0x156c2564b018942 0x308a256c5a10b4a 0x12b4293861b0a6a 0x2b9407b44ad82f2) (w 0x3f0c4b9453580d6 0x123c31383fc8c37 0x1a3c34688b305d6 0x245c12f827d153e))))) (q (q (q (q (w 0x864714427d92ee 0xff637286271892 0x153c50e85191c5d 0x2a9406c88f512ce) (w 0x1e3c4ba448f81a6 0xf1254fc3f5080a 0x331478a4b058f6e 0x159c6114b0b82ea)) (q (w 0x64a589c5070a5a 0x64e1cd897115ca 0x2372591c4a71bb5 0x313416f4b3582ae) (w 0x1bd43498c229677 0x2d160358d708d27 0x11dc5a3ce2f1549 0x252c6b68a7d168a))) (q (q (w 0x12f44448ca51ea2 0x20ce4198a3e968b 0x2a925bbce8d11e9 0x11dc27782911b82) (w 0x37ca5c0c47510b6 0x2e047c14b898e36 0x2e4624d8c229703 0x3dec5cdc4550a46)) (q (w 0x24225cfcb4512de 0x2eae1f486f50b56 0x36aa5d6c5f1194a 0x126c7bd4bb3809a) (w 0x35b44b784551846 0x148c7bd4bbb88ee 0x11dc6b6896f1776 0x222424789729777)))) (q (q (q (w 0x33ac277897b12fe 0x245c6118a8d093a 0x12f44be845508ee 0x36746048796979f) (w 0x188c527897f0e26 0x12dc033888912e6 0x11dc28c848912f6 0x2e044be86e308aa)) (q (w 0x10ec5dd8975173e 0x3e144a5450b8a16 0x245c505820303be 0x1b8c657893e949f) (w 0x25fc2a78a6497ab 0x23d45ea8969149e 0x3b6c4b384eb01a6 0x1342275c40711aa))) (q (q (w 0x10542758bb70d82 0x2e7c23b85190912 0x22cc0af84bd1776 0x16044be850b0966) (w 0x2e045e7852b11aa 0xa445258aa482bf 0x25bc25e815f09de 0x25c20afc47709f2)) (q (w 0x35fa0afc15f1736 0x9ac511447786b6 0x22cc37486231a5a 0x122477b84b112e6) (w 0x17dc0af8bc702be 0x142e1358b3489d7 0x3532511cedb1925 0x259a527c6e30dfa))))))) (q (q (q (q (q (q (w 0x1bfc38189750132 0x2bc55e8c9294cb 0x1a2417b87ce957b 0x2104520861d11ea) (w 0x22144bf82631452 0x1c7c527893d10fa 0x25bc25e8a65157a 0x25ac28e816109f2)) (q (w 0x23d2344c31b0dc6 0x1e84520826315f2 0x293c27b8d2312fe 0x1c7c43e8a2912ee) (w 0x25fa27bc31b168a 0x2d1c4b98c41061e 0x20b427b85191dee 0x25ac344897109f6))) (q (q (w 0x1c7c25e84d712ee 0x25d227bcabd168a 0x133453e83df1a5a 0x25fa344c4bd168e) (w 0x14ec5b28c2319d6 0x188c34485190a56 0x13dc46a888912e6 0x21f45148849097a)) (q (w 0x13de55e8b450e3e 0x1a262a0854f16ed 0x13ca3e7c605084d 0x12f40af8b471c82) (w 0x7cc13e8968905b 0x1c7c3c78199157a 0x2bc442a88710b76 0x6ec0de81bf1092)))) (q (q (q (w 0x1f9444f88a11146 0x18344bd8c971c02 0x20b4210842707be 0x1bf45a284d700d6) (w 0x25cc4ba85a91976 0x13961b684e504fb 0x252c2ddc60d1bb9 0x2156306894a8fcb)) (q (w 0x29f201dc03b1b61 0x279c2e34a65954a 0x15d461145c78f12 0x2d1442d4abd8ade) (w 0x216c0af810e95f3 0x2dde087885a966b 0x48e389812319a5 0x3c8a1bfc0d306fd))) (q (q (w 0x2dda5c0c77f0e26 0x2a3420f4b778a52 0x245c5bb8e9907d2 0x252a59acb3510b6) (w 0x48a59acb350c16 0xfd42ea41238efe 0x17f412b85ea96ef 0x19ec38b84050b56)) (q (w 0x15c21046778cee 0x2e6e74b885a8cf7 0x324c1ad8a3508ed 0x28945218b9b12ce) (w 0x216c27780bb0dfa 0x1c7c06c8c92946b 0x216c2778a3510f6 0x1bf459a8cbb15f2))))) (q (q (q (q (w 0x288c38f4a358a82 0x28d454f8aff10f6 0x25cc57c885b0a82 0x28d637e8b351976) (w 0x1a3c0b6842f12e1 0x23d406c88db0f4a 0x2bc1af83a10e52 0x1d944308c611926)) (q (w 0x228c1fe871f0ed6 0x215c424886b10f6 0x2a7c4ba885315fe 0x216c4bb896b080a) (w 0x2cd465d897315f2 0x25d2217ca350dfa 0x2bc06c8cc315a6 0x1d8433f8b3512e6))) (q (q (w 0x2b8a347c85b0e36 0xd8447a871b122e 0x1c7c43d8a430ed6 0x2be437e842f0d1e) (w 0x216c51a8b351976 0xf601e81c0885f 0xd6c38f8a550ed5 0x28d421789671926)) (q (w 0x1bf459a8cbb15f2 0x17a4302894a8383 0x193c6ae842f8376 0x216c0e08c97080a) (w 0x324c38f896706b6 0x32ec33f8af90dfa 0x364464b468f966a 0x150433f885b0382)))) (q (q (q (w 0x10bc164468f8d1e 0x221c3f9868f0176 0x259c649835b0e3e 0x1bf459a8cbb15f2) (w 0x70464b84050c9e 0x3e2c217c85b0cfe 0x19fc3b081c1192e 0x70642d842f01b2)) (q (w 0x2354459877d0959 0x56c0a9815712e2 0x34ec212442f90b6 0x252c30281f7095b) (w 0x6ec21783ad04be 0x1a9444387f30592 0x18438183590e3e 0x35c4b38c9311ea))) (q (q (w 0x3640698c57154a 0x32ec57c885b080a 0x2ec0e0897f166a 0xa4c14a8c648d1f) (w 0x98c16482cd037e 0x221c1d687f304ce 0xd6438f842f0d4a 0x259c64988f5003e)) (q (w 0x25ac06c80d3154a 0x32ec57c885b12ee 0x2ec0e0897f166a 0x98e34789750dfe) (w 0x216c25e8e991065 0xeb66bd887a852b 0xa52217c0611bfd 0x7060e0897f04c6)))))) (q (q (q (q (q (w 0x216a131c4bd10b5 0xa560e089690a9a 0x1a3e0698abd09dd 0x252c03587cf04f9) (w 0x20b434788f506da 0xa544b88b350d12 0x33ac4bf8917151a 0x1a26131885b1846)) (q (w 0x1a244b3871b0b0d 0x161e131885b1846 0x161c39786f11dad 0x216c74c867f166a) (w 0x259c272894a8b0f 0x2a9427784f30e36 0x98c59a885b14ca 0x161c3bf897f0a9e))) (q (q (w 0xa544b881c112d2 0x1841f5842084c7 0x98e42d882d04c6 0xa561ff8f8307a1) (w 0x252a131c85b04c6 0x216c0b580d311b6 0x98c47a81c112d2 0x98e218847a8383)) (q (w 0x216a23dc7131a3d 0xa5442d44e587a2 0x9f613e894a852b 0x366a272cf8309c9) (w 0x13bc552858790aa 0x25ec272849d052a 0x21da344c85b0382 0xa545f08d610b0e)))) (q (q (q (w 0x216c0e0897b093a 0xa5413e458789ca 0x161c4b3836d0a82 0x23d42b9897f166a) (w 0x216c27286890aea 0x18041508d7c84fb 0x216c48b827d0e2e 0x7044bd84e5093a)) (q (w 0x19a42b9847a8383 0x216c25e81c084fb 0xcac580859c8383 0x1dec42d8f050ac6) (w 0x168c0af85a0852b 0x14140538ef88543 0x11ee3898a0a814f 0x14fa20ec4110839))) (q (q (w 0x38d4131850702ea 0x34fc43b8d991c5e 0x324c4a5896900d6 0x2d143b08541169a) (w 0x25ea131c1c112fa 0x3cc2dd8973091e 0xfac4b8815f1112 0x25a443b8d991c5e)) (q (w 0x2d34511894b1a7e 0x123e0e0897d168a 0x57c2918a8d0841 0x139648b8e2f07d6) (w 0x2a942778a4d1519 0xcb2272c91709ca 0x13942968a83168e 0x12f4247854f12e2))))) (q (q (q (q (w 0x4cc162836d04c6 0x2f5446a42639572 0x123e3c282a0865b 0x193c5298aa70d15) (w 0xee44598779092e 0x25a407b819302fa 0x33ac6ce870309ee 0x252c2dd897b0c46)) (q (w 0xfd4273840512ea 0x1b043618ab90842 0x98c4bf84bd09a2 0x32ec06988f501ae) (w 0x57c06c8967168a 0x7044be83eb168e 0x64e552888912e6 0x64c131cab901e5))) (q (q (w 0x13960e0897c8327 0xa0a27bc52d1845 0x3d2c2e242838dc6 0x161e3998d9c8a0b) (w 0x2d2a2ddc77b1b49 0x1cb43b98adf04b2 0x1a260bc859e84b3 0x1a2e378877b04b1)) (q (w 0x250a27bc52309ed 0x13a347c8491452 0xea2027c0570812 0x1b5c16c47299522) (w 0x12b23b2c7150ef2 0x173a256cc57080a 0x1d043a286b30076 0x1fcc3d68a2915fe)))) (q (q (q (w 0x221c43e887b016a 0x1b8c2fb871f0f26 0xc84172828d0e06 0xbcc1128f728b9f) (w 0x1b14360885e844b 0x14e25480528e8b 0x41417080470291 0x1c0424f4047853a)) (q (w 0x8601083e0820b 0x1b943fa8c291025 0x2bc438f86a90d4e 0x1fec3ff8a251486) (w 0xd4c3d041498e02 0x131c597449f86ba 0x131e0ac88308953 0xd12354c36111e5))) (q (q (w 0xd1614b8b931406 0x1dee45f81571201 0xfa437a86090a09 0xf4c1ea828e8a0b) (w 0x197c43187d10402 0x8fc3428451043a 0x34a4684847309fe 0x1d9c1d3871f16d2)) (q (w 0x1ff443e88991906 0x1f8456a87ad1486 0x1c8c37187370dfa 0x296a147c31505d2) (w 0x8fc340847309fe 0x1bf41d38c830ece 0x21ec52188871006 0x34a422887371a12))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c18a8b690e46 0x2ca11fc87d1452 0xf5c62d84c1021a 0x6aa086c3eb07c6) (w 0x2a1c45882d31f0e 0x258c05784cd1cda 0x10e21eac1170802 0x234c0778ba500c2)) (q (w 0x107a27fc8f3159e 0x1ffc24d8af11376 0x13fc08b83d5150e 0x23cc0578401099a) (w 0xc4b186e30e02 0x316a1eacd4312aa 0x3e8427fc5230a5a 0x2e9469b465f899a))) (q (q (w 0x23cc56788d301de 0xf5c14f810c8d03 0x436479865f07d6 0x22c46998d570f35) (w 0xf54736831b07d2 0x1c0447980af0d02 0x255400189630dc6 0x13a1eac9611a86)) (q (w 0x23cc54a83d50116 0x252c18a8746809f 0x25646ab8afb0c46 0x258405783df07d2) (w 0x25640ca88828117 0x12242f885fd0e3e 0x34cc0458421084a 0x22e37180af12c2)))) (q (q (q (w 0x15c04589531f41 0x1c04005840909fa 0x350c4aa800312c6 0x350c4aa804f021a) (w 0x13e1cd82c111e6 0x7ec045c29d1331 0x2094035842d05ae 0x5b418041958c0a)) (q (w 0x131c3008424885b 0x10a227ec3d907ae 0x65232fc3e3094e 0x327c6a54195839a) (w 0x38f408b86c50db2 0x434340843b07aa 0x654027895503ae 0x4cc39b87191a86))) (q (q (w 0x13e1cd82c101a2 0x2df2086c20506ed 0x75e5318e57049e 0x1c843598e750ef1) (w 0xe9c10e873e849f 0x54c570421d8632 0xf563bf8e8686ef 0x3dd20e3c52f038d)) (q (w 0x36440d46818bfe 0x1cfe37c8ab08d0b 0x2b72195c55d0655 0x14b46a9479b86f2) (w 0x1f463c68ec68f9f 0x2923f0c60b1e9d 0x1ccc22d40a58dee 0x1bde375876c88b7))))) (q (q (q (q (w 0x2c8a370c4c30dc1 0x131453d476d8c0e 0x8863848220898b 0x69a409c16b1e75) (w 0x1bbc2fd41a7840a 0x206e3c48be48bf7 0x1382329c70b0ca5 0x1c540e144e18d5e)) (q (w 0x1abe67d8d308387 0x3a421c8c6cb0721 0x546fd482d8f12 0x1a9638186a4802b) (w 0x21a2b8c4430ae1 0x33ec1a240878dd6 0xee386803a868b 0xc3a11fc2e9047d))) (q (q (w 0x1bf430f430f8bf2 0x1b60a8806c8c3f 0x2b2062c70f0189 0x1c2c02840ad8c2a) (w 0xcc4df8ca480a3 0x20940e68c9d1d72 0x20c603585f1032a 0x20ce48285f51205)) (q (w 0x215e4ff85f513e9 0x242a42fc5f713fd 0x2142435c9050bee 0x217c506445d88ba) (w 0x217e0c08e2a90a3 0x184413848bf8f1a 0x1e043998b9c84e3 0x22fc2838aa29287)))) (q (q (q (w 0xb044d349998302 0x2c444bc49bb821a 0x28d655b8a629447 0x1482526c4a1090d) (w 0xc8e5b282830646 0x2c1a52dc2031859 0xf6c2e04a638f02 0x2bbc44845c187b2)) (q (w 0x1d431f846494cb 0x33406b887280eb 0xbbc17682cc88cb 0x16ac2fe8a7685df) (w 0x1cc0294a778e2e 0x1ce3c38dce80a7 0xccc2cf84a10f21 0x290c664869c94f7))) (q (q (w 0x29643fd85f10c42 0x1b8c39183a915e6 0x2a4600189d48d3b 0x30ec10a4a9f9d36) (w 0x258a552c6db053a 0x157c25d4aa78006 0x2ac62988e8a8977 0x38ba55ec6d714dd)) (q (w 0x149c28b4ad38a62 0x12fc3e64527820e 0x13e46c789dc8f9b 0x2b7e0d681fc95bb) (w 0x325466086390219 0x142570c27f0f06 0x32c3fc40519b5e 0x2b8e4ca8ca10ff3)))))) (q (q (q (q (q (w 0x1fd4181828b1c25 0x1c7c44387f3127e 0x32ca577c2e70e02 0x285457783031caa) (w 0x52617382a30292 0x52465587e110a1 0x2b8c5968b63121a 0x1be41e08e391356)) (q (w 0x27ac3c083368fc3 0xfec50884f90cc6 0x285414587fb178a 0x361c181833f1a3a) (w 0x52442b806b0bbe 0xb9c05d8701128a 0x272c37c8ae31356 0x52648688eb0fc2))) (q (q (w 0xa6452d8d4f0055 0x17c0d48db90572 0xf040a48b63019e 0x1be44a28ae3058a) (w 0xae71c88eb0fc2 0x2fc45b1414992c6 0x177e3fc8994866f 0x1b9c5ab8b8514e5)) (q (w 0x1e0c69547e185ca 0x3dc41f484228ff3 0x2082211c6f50b56 0x2a22410c0d7019a) (w 0x37d2428c4bf0a46 0x27741f8802f0056 0x1c741f787c3099a 0xfbe37c89450a5a)))) (q (q (q (w 0x1be44a2802f0291 0x5264f587c313ba 0x5b4768833701e1 0x24e219bc9eb0df2) (w 0x28344e58cb310ae 0x1ffc5218af11262 0xb9c4ff88910ff6 0xe2c3af47ff9356)) (q (w 0xcfc3ff8a110e26 0x25140c0859914b6 0x10dc46481510816 0x15845c4899511d6) (w 0x2efc181802b13ba 0x12f42b0840d1c6e 0x258c01589dd1842 0x5242988337121a))) (q (q (w 0x27ac42883ef17a6 0x201c4c7402b8df2 0x20820a4c0f31c72 0x524467802b15ba) (w 0x53c49e402b8056 0x5463638eee8293 0x28da19bc0d71bbd 0x100c213433f86da)) (q (w 0x17d42d48e488717 0x66416343ef8dca 0x188c15e82bf0606 0x1ffe0e689c4858f) (w 0x208648b8fb712cd 0x25ba467c4af14c5 0xa82498c4f90326 0x25163c0831d1e8a))))) (q (q (q (q (w 0x308c1f180fb1295 0x263e4b8855d0ace 0x1dd45808b7903ad 0x1e0448b86631286) (w 0x266e55c899a83af 0x75e2f881d71ea2 0x25c44b48ae5091d 0x27167e1894a891f)) (q (w 0x272e30e862312e6 0x2bc438f8bbf015d 0x14640af89cb1126 0x64c4b787010dc6) (w 0x25c4150878112f6 0x1ac7178820946f 0x2982410c2e7015e 0x9ac0d54a5b8f02))) (q (q (w 0x298c67c88b294c7 0x1b8c38f88871006 0x246a410c8210e02 0x332a48dc5311c5e) (w 0xfc426647b58f6a 0x11c0e8821487e3 0x15fc070838505c2 0x3866188d88808f)) (q (w 0x10a20e8c47f12f1 0xf9a1f6c3ed00c6 0x2df43bc43e780c6 0x6944e44ab98cf2) (w 0x2a963648aa49393 0x2174208858310ed 0x252c0e68dcb01b2 0x217648b81948823)))) (q (q (q (w 0x8f403f4add9296 0x2cec3e288491452 0x235465788a7113e 0x53c0bb8bcb06c2) (w 0x3dc2aa88b312d2 0x23d44b984370a26 0x34400f805f0d02 0x25f456e80bb197a)) (q (w 0x25c4208896f10b6 0x1bf44b589771262 0x25c200fc94b12fe 0x6b4418807f9262) (w 0x7c2f88825197a 0x252c0ca894b122e 0x272465e401f922e 0x245c42e860516da))) (q (q (w 0xe5200fc1cd003e 0x252a11ec21516fa 0x59c150401f803e 0x10460b682a0872b) (w 0x2bc438f8e6f015d 0x10442a08bd11142 0x1c8c37189750dfe 0x1e447ae897b12fa)) (q (w 0xe6c3b0819310b6 0x3714275861a8823 0x228c0578a2910e2 0x3cb42aa8b4d113e) (w 0x25c420888f506c2 0x25ec7ae8c971262 0x25f4391896f12ea 0x2ba208c19310b6))))))) (q (q (q (q (q (q (w 0x27147a844379c72 0x1bfc25784370e3e 0x25f4371801f12ea 0x152a21bc19310b6) (w 0x252c77b85050a32 0x216c4be801f1ea2 0x52c35f45058326 0x2bfc43e85a91872)) (q (w 0x1464494414b90f6 0x181c77b891b0a97 0x1384705814b12e6 0x21f451486e30a0a) (w 0x25bc5e588f515fe 0x290c3b3834f14fe 0x1bfc208843710f6 0x25f4391801f12ea))) (q (q (w 0x167a0a5c19310b6 0x15040b689470a96 0x2f2c47a86e31c2e 0x64c4b7885b12fa) (w 0x3074107897289c3 0x146428d851f1dee 0x25dc46a8caf16d2 0x25f439186e312d6)) (q (w 0x11a107c19310b6 0xf8c02986c900ea 0x3e443b87ab1506 0x59c71789470602) (w 0x1d8c107853101b6 0x196c25784e1069e 0x2f2c47a814b0cba 0x21f443d8a291486)))) (q (q (q (w 0x1d844ba8917086e 0x64c42d897d12de 0x11e00f84110cfe 0x1b0446a8531099d) (w 0x14e4988971008e 0x25c402386c11505 0x12bc2cf40479262 0x5b402387ab00eb)) (q (w 0x14c18d8b690a32 0x28a45218bcb11ea 0x25c421b887d10f6 0x25bc00f84111262) (w 0x64c42d897d0dc6 0x12bc1f587e4808f 0x25ca029c047197a 0x28a44388dc5000e))) (q (q (w 0x247c44f88a3015e 0x32f447a83611e5a 0x25ec7ae8c9701a2 0x25bc00f897500a6) (w 0x64c42d897d0e46 0x226a003c07f008e 0x266c52d84f710aa 0x25cc6c18774808f)) (q (w 0x2bc1d58fc3069e 0x2bfc4598a6304d6 0x53c2cc817f1006 0x272c51b8899111a) (w 0x146429888d5195e 0x98a029c5810dfe 0x1d4207cce2f197a 0x3f0c3ba89730c9e))))) (q (q (q (q (w 0x298c1d580af069e 0x22cc401887104d6 0x16640bf8899112a 0x32bc51b89cb029e) (w 0x13dc298856711aa 0x3d7427580f90a32 0x25fc00f897512f6 0x25f403f8581000e)) (q (w 0x11a07cc19310b6 0x64c42d80f9131e 0x1fc2c0800712fe 0x252c2c18cb0800f) (w 0x3e600384c1122e 0x1634523805312fd 0x3dc28c815f195e 0x32f447a8e2f15a6))) (q (q (w 0x10bc4a580f91c16 0x25bc2608975122e 0x12f442d897d0dc6 0x7c7ae897b000e) (w 0xfac0af842080a7 0x32f407c414b9c5e 0x14c1fa842f0296 0x14e00384c1122e)) (q (w 0x83e2608917085d 0x3734523804712fd 0x2b4c0a58519195e 0x35447a820f1c5e) (w 0x14c07c80d1197a 0x25f4371896f003e 0x1fc00384bd10b6 0x7e6788b88800f)))) (q (q (q (w 0x2a9416d404786fa 0x18c56f40538f36 0xf240ee82d680c7 0x3e61bd80d114a2) (w 0x2b946cc8cbd11b5 0x25c400389691296 0x17f421140079262 0x7763c18b1a8297)) (q (w 0xa52107c94500fd 0xcb44be885b04fa 0x263c0bb88f503ae 0x1c4b3820f02da) (w 0x29920ebc07f0b02 0x30c2aa897d195e 0x23d40c9896f10b6 0x259c0a7816d02ee))) (q (q (w 0x25fc0038c9300fe 0x1d2107c96903ae 0x1fec52182df0a82 0x1c0c6b983a90a32) (w 0x259c1ad8c9300fe 0x1b8c0eb897f000e 0x5140774263995e 0x22403f84f70b3e)) (q (w 0x22cc25a80651752 0x98c0a9815d11ea 0x2bd2044c8d500fe 0x51603f885b0f0e) (w 0x138c3f986bd0fe9 0x2ec73b8b67114e 0x236c1fa85410f56 0x12bc757894715b2)))))) (q (q (q (q (q (w 0x1c64989670e06 0x64c4b781d712fe 0x5144be808900fe 0x2264a58969041e) (w 0x2b943c688e71295 0x1fc2c080890736 0x2bc2c085348113 0x1c4b382e700fe)) (q (w 0x1bb46a88b7a828b 0x1fa0ebc07f0f0a 0xa14459420f9e8a 0x188c35684b110de) (w 0x133c37a8973194a 0x216c4be8145097e 0xf7c244808912f6 0x2e4403f815f099a))) (q (q (w 0x133422981d712d2 0x1a220ebc15f00fe 0x2c4c51042638a62 0x1fc3c281830542) (w 0x259c1cb832c850b 0x216c4be807f000e 0x17c4713894a852b 0x83c47a83e3052a)) (q (w 0x75c14289690ad6 0x1a47bc420f80fe 0x1fc2f8894b194a 0x5bc51b40698112) (w 0x1a4196882111ea 0x83c13188d5195e 0x1c4b3828512d2 0x25f403f896f0b02)))) (q (q (q (w 0x75c044897b10b6 0x15ac0b3894680d3 0xd640ab8af682df 0x15ac622420f8e06) (w 0x2354298820f11ea 0x1c7c443880314c6 0x51400389670e06 0x216c4be86e300fe)) (q (w 0x22cc0eb808912f6 0x3df443b406980d2 0x145437a83ed0a5a 0x3d746528bad07d2) (w 0x216c04485f11296 0x339a142c1d700fe 0xa14034896903ae 0x159c24741d780fe))) (q (q (w 0xa1403481d709ee 0x64c4bf807f0b02 0x75e21d858680d3 0x12941f18c171295) (w 0x1fc738828580fe 0x21ec5218bf311ea 0x64c4b7800712ce 0x23d214ac06909ca)) (q (w 0x21ec5218bf3024e 0x51437187030e3e 0x1a4272800712ce 0x121c7a185ee8543) (w 0x13440af84f70d9e 0x33c71a83f3099a 0x5c432782a11df6 0x21ec5218bf311ea))))) (q (q (q (q (w 0x259c381871f052a 0x13943718069000e 0x64c4b786f5028a 0x49a0afc5ab00fe) (w 0x20d419282ef0176 0x14642cf84890d22 0x342c3118bb5061e 0x5c414a815f12e6)) (q (w 0x290c4388bf311ea 0x21ec44187f31452 0x25dc38f888710fa 0x1c4b3870312d6) (w 0x139439186e3028a 0x25ec034865912d2 0x1fc0c9896f0112 0xa161428bac82bf))) (q (q (w 0x139439b808902be 0x139439b828482bf 0x18ac19142858112 0x25bc5c18b550aa6) (w 0x290c53f82958326 0x21ec1b2836b1452 0x1c7c48f873d10fa 0x25ac4bb815f050a)) (q (w 0x160400389670e06 0x2244bd814500fe 0x1a427287230dc6 0x25ac4bb829482bf) (w 0x1c8c39e807f0b02 0x28a448f836b06ca 0x21ec5218a7f10fa 0x5143718f5d0e3e)))) (q (q (q (w 0x1a40448c9712f6 0xa5600389670e06 0x247a0afc4e502be 0x5140448c971eba) (w 0x259c0af835b09ca 0x23d2150c069000e 0x187c5f98caf072a 0x200c5148a4312de)) (q (w 0x21f443d81930a82 0xa1438f8b4d110e 0xe6c1ad87910542 0x139439b86e302be) (w 0x1fc00389670e06 0x25ec0348761028a 0x2ac4657415f8112 0x1fc1cd861f0f22))) (q (q (w 0x221c40187370ec2 0x21ec521887d1452 0x1c4b387030e3e 0x1b8c044897b00d2) (w 0x10542664285828a 0x57c20084f70b3e 0xa144b4817100fe 0x1fc4b78c7f11ea)) (q (w 0x1c0c38f887b1486 0x1504371800712ce 0x64c0348145169a 0x38bc77d8126828b) (w 0x57c03f840109ee 0xd6c1b6896911ea 0x1a40038967028a 0x1a4c2608876800f)))))))) (q (q (q (q (q (q (w 0x100420486810f9a 0x22403f894b194a 0x1e272800702be 0x1c0e0829512f9) (w 0x1a60c08082800f 0x94c7c2407f9542 0x24ac03f895f00d2 0x1a43c6808280d3)) (q (w 0x115c23a8d5a80d3 0x3f0c3058a71084a 0x2fea03fc3e90dea 0x20b43ab40898ace) (w 0x1d6c112869e828b 0xc84215415f8c76 0xf243db8c0282e3 0x7062ae86ec8327))) (q (q (w 0x17d4350866513a9 0x11bc2ea42538be2 0x12bc3008a34850b 0xa862578e2c852b) (w 0x356c2c8858d02bd 0x250c3318a791cae 0x57e396892b0312 0xbbe29285331ab5)) (q (w 0x2e1a180c2b715e5 0x159c6ad430f8896 0x2d3c34c43238aba 0xc9625083330902) (w 0xcb63708433002d 0xcce36386cf0689 0x9405e80c10f31 0xd964968b751b1a)))) (q (q (q (w 0x355a1bdc14f01e1 0x18c20cacf33032a 0x1d9c2398aaf1c8a 0x2fd45e8439585be) (w 0xfb625e8e648757 0x10721f8c52d07e1 0x201400343f381ae 0x1be40758bf08823)) (q (w 0x10765df8960882b 0x108e6f080c9098d 0x75a215cc05098d 0x1c8c59b44338ada) (w 0x114e2af8526886f 0x40c5db86d119ad 0x364c509410381ba 0x131c5258e2f0d82))) (q (q (w 0x40e25e8d010206 0x19740de89190495 0x2ad2121c36b0486 0x92e399856d162e) (w 0x10aa1b5c8db12c1 0x10ae1b580cd01ae 0x2cca237ce3912c1 0x6ec01a81f3044e)) (q (w 0x1fcc04382cf0332 0x89e146888710fa 0x123e2f88e5b1e65 0x123c38f822712c1) (w 0x222426383eb1c5e 0x2ec07580cd01ae 0x5d4474851d08de 0x1b9c381842b02fa))))) (q (q (q (q (w 0x276a113ca0d05ca 0x89e113842b89f2 0xc8447481750839 0x3c5a113ca0d044e) (w 0x1c0c17e82cf0482 0x131a247c28d05ca 0x12c606b80cd1b82 0xc4ed86f108de)) (q (w 0x1c4c2b6814088df 0x89e2378226896b 0x89c4f481810839 0x20dc19b84c6844f) (w 0x10ac4f44337980a 0x89c1e08006883b 0xa7c263422792c2 0x350c26488af1ac2))) (q (q (w 0x131a215c0d9097a 0x12f469f84c91ac2 0x2584035841d01b2 0x65220ec2271326) (w 0xc5064195840a 0x9462b0825088df 0xdac6cc80cb098d 0x264c20e81810b2e)) (q (w 0x3ba43264227844e 0x1834712806307ce 0x12bc3c683e504fe 0xd3417a8d8886d7) (w 0x2c143cf43e798c6 0xa0e1268282883b 0x15842ad83f10021 0x117e22f864c89c3)))) (q (q (q (w 0x1804070829707cd 0xf941dd8e250d3e 0x366a272c4af0f1a 0x942275c601080a) (w 0x121a128c67d161e 0x2d9227bc3ff0ac2 0x148c2ce424d849a 0x18fc27b80110ab6)) (q (w 0xde404782510d3e 0x60c1da8e0f06fa 0x1c6c00589c1083a 0x13ac007878d079a) (w 0x1a7a047c36b095e 0xde41d8823104a2 0x1c6c257878d1c1e 0x9d41dd87ca8307))) (q (q (w 0x139410182508763 0xf2438d84af0d3e 0x138453042518f1a 0xf943c6823108be) (w 0x60c1d8825088bf 0x9460bd871b0f1a 0x2f8c3ba86d701c1 0xec638d837d0ac6)) (q (w 0x117c1f381b10c8d 0xf9420e82510462 0xec4007817b0e36 0x1e341b584af09d6) (w 0x5ec0c1808e82f7 0xdac007878d0762 0xa0a007c4af09d6 0x2752047c6e70642)))))) (q (q (q (q (w 0x299a0bdc7010dfe 0x148c717418384f6 0x100416942518022 0xec61da8e2286d7) (w 0xdac0058dcd117d 0x1082128c3eb04a2 0x12bc1f5825100c2 0x3e113800f07e2)) (q (w 0xa541eb82a118b5 0x20ac22180170036 0x9463c6837d08b6 0x60445f80f90afd) (w 0xf5c1ec82d30f1a 0x94422180170036 0x10401f82d681f3 0x25e433285ca852b))) (q (q (w 0x28a40c387408543 0x2d3438f834f10fa 0xa820c3c7230dc6 0x3c2150c5f11d86) (w 0x11f415081870bbe 0x2a8c2d185190a82 0xf9416289650302 0x1f4438084af0f1a)) (q (w 0xbfa07cc25101f2 0x80c116867d039a 0x18346d385370c9a 0x61e3c683e504fe) (w 0x3e607c878d1331 0x116c3e6818712a9 0x368a0c3c78d0876 0x369c5ad825318ba)))) (w 0x2554257878d04fe 0x4a3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2072663),(2,124826276857169123925016614),(3,1474612),(4,1805979735667294212),(7,1013416031312453744),(8,119860593524869),(10,76471679385118692879810695),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,122060220645559),(16,178125984538633),(21,16912916604),(23,134155519410333),(29,7261870192367526728186649626689543),(30,32039153918684608174850087),(33,127557309071495),(35,1148539965200146615),(39,1040432129907859521),(40,28317776302992558027903688022739890441053253287940),(41,4990069518815370949518043190149270),(44,2352999694038547350184795199275037),(46,114362498031749),(49,1044961019443880069),(52,8892294519963281334358),(54,386578382959305066761281567924922548912145),(55,1071984270166843558),(56,815244451823886469),(57,1139543212715417788),(58,1085491220154384544),(63,69219342083161214822711382),(64,14020088513050473963580),(65,123158255804585),(66,370272078236985594391291418254612587675654),(67,126035128795207673676472356),(68,9445881516150522241184),(69,860288146155643045),(71,314474553264267594319660490781),(73,108203214755541699262930991),(75,14093884494345342009403),(76,127008023134391),(77,126113435359428612),(79,1491011),(80,8892344050210917433480),(82,1062975421308903557),(83,262472003489930288054682533909),(84,132505782591621),(86,34897321296803696484846055595743661010020081106975),(87,1376313),(88,67),(95,1139542662422372509),(98,589386673847065438610858665177499052711982),(109,100615985537171),(112,74357756485899307592335528),(113,999917328669073543),(124,4888617852182789483555068765200440),(125,132506252247209),(126,9372081014208897974367),(127,1144014372185055295),(128,1753254225954763819422961832527388271059811970501207703556),(129,1080985970789310621),(130,17047404663),(134,140200686117036),(135,15369732311),(137,93697912764113224678694965),(138,9445872513900143747292),(142,2576175538829464527169595507990557),(144,3837341632337058996253),(145,77078356084376432981581986),(146,9408979015304142626978),(147,12953313430),(154,19608019637851744244579809760379093014),(155,107598678058756989990314020),(156,86441664311034065799340054),(160,1108007568822427798),(162,42540427933790804815619321815931297954),(164,398652360241684115278189232176),(165,76171182113334439884259496),(166,631424986754742959874925396127),(168,14161453220),(172,80273342496881),(175,5192928284428313634194741529944150),(177,17047003262),(183,1148541613997547677),(184,11363757329598631878676),(189,15436791927),(193,9445818460806594437293),(195,596755109093544402160635535446),(196,1148557009375518910),(197,1148550411231920335),(198,1612345298226036774),(199,1335399),(201,42540285934636425535326247629387743392),(202,1080989267176636521),(203,940927521757194316084163289133),(207,1315079681447600132),(208,1315106069726666756),(211,77380587638373577205080233),(213,96718677547953526690521105),(217,810742502202318980),(218,1693410641274404919),(219,1026919682362613892),(220,1026919682631049348),(224,1148541614803345601),(225,77077913376038257987870882),(227,139103053660256),(232,5192920853160968408155732638793927),(234,1108009218089869462),(235,77380661402831324217852123),(236,819750800968704134),(237,15503909047),(238,9408924951217691762848),(239,1035927981531652230),(240,13872483031964266717237),(243,1108003719927357575),(244,7424248318089935595931041951760422),(245,1022574140041488767624826994738),(246,279808000370424893023302664236),(247,38388006895667805359087654),(248,314472437127511361170209955878),(256,1769972931565568044),(258,163),(260,3456776133339973017135969551267913723860271108),(261,7181353014),(262,1085495067438268552),(263,287236245105827869148164907025),(264,7261909810680282510471119617310798),(265,17614238560735380151424580822902341649),(266,102266259734690),(270,7708107968796210795440332832440365),(271,12953297046),(272,1720444884026351671),(274,105016045478050),(275,16107708528),(283,1139543212245655721),(286,5172618633494152180603390147264674),(287,933445177628094913627862581301),(289,70622985924103462791720735788228821039),(291,1843405),(292,118479379190005248588890142),(293,631415919036265032420110344324),(294,314474553264303625318924255288),(295,59488125434957518210115935308151054406),(296,596757224935089658295472693334),(298,105014636109975),(300,633902378470275654318923940002),(301,88517128732700),(305,1013431975908974737),(308,111225344864161882049978385),(312,14020390286112150470763),(318,1148557009375387855),(321,314474553264303625318923993144),(322,886400735498763035597200941135),(323,1139543211977179296),(324,8264708851355110244382),(327,93394205601230858849075253),(328,134705074331846),(330,104465886683271),(341,1612349146651205670),(345,93091014604860055328366597),(346,309519165776233357734404456468),(347,117653516066873),(348,12617949348),(352,1573027),(353,1107989974220185750),(355,4949356131387040072451754554073180),(356,11437260579666835849238),(360,1044961022799282309),(363,104465886920854),(367,14093884498194169839678),(375,9335065932723589333078),(376,130870721258093759498174490),(379,106389051208812818512216095),(380,314474552821352054828417941533),(382,11437512784544503603222),(384,4340727844093414899406471864746016),(391,14020088513050675093573),(398,1153054010859167904),(401,9408852910117939150934),(402,517271737904326768440848847253915128774772),(403,8302025738897511932049),(404,869298643609600157),(405,140204712927451),(406,9076811512392852275335),(408,1139514621251829917),(409,950365086773846166),(410,1148524020133937302),(411,16107888800),(412,3121511),(414,2576153253187345991005736632836125),(415,7748648029807043665453314189025302),(417,139102583783488),(418,9076897068139576467606),(419,8523129929066416734294),(420,9408920465212465315952),(424,1085494518890553540),(434,11419297443516211841670803009555875714000214024220),(435,111225344864161882050240529),(437,1085494518890488004),(439,96716463925153882997776413),(440,115461676862963292084027486),(442,9334921801041160978591),(443,314474552120375780576875241501),(445,1228833),(447,118210453299336),(450,860288145685758111),(452,1148522919883980959),(453,1044949476651892871),(455,9224241334949502181530),(456,626473528865958842727098843298),(458,285857938298936282707408083334315654616395251412582444),(459,15101100189),(460,1144019320927789214),(466,1153060607929049303),(469,7748766872050815147554488925798470),(470,113945612425733335698677830),(472,569510755494376892792799674502),(475,12617949344),(478,279807395833728110513388732462),(480,12953493673),(481,1148550411634393254),(486,9445746393866908999839),(488,16980345047),(490,1148557007093506231),(491,887298196832829572),(492,896305396087570564),(493,950348591616016516),(494,124804368744580),(496,178125984538628),(498,139103321989303),(502,16980386007),(503,4353918046786837577784),(505,127008023134343),(508,38388006967746293205008432),(509,124826276740054089982205983),(510,111234310058345647269781549),(517,1040455223410835663),(518,122060220784775),(519,15369732315),(520,1148555906574942260),(521,1035945575865442438),(522,99515936874629),(525,123705862897680),(526,42540285934636425535326250379173494946),(529,1080951882170687620),(533,131955825238184),(534,123709756670111),(535,116009349562505),(537,77380661402831324217827543),(539,314474553264303625318252920892),(540,932334193106534532),(542,14093884494344268242975),(543,986377388634980484),(544,1085493419378786500),(545,119860593524899),(548,134702926586022),(550,13154820243),(551,703177750449056501326776868884),(553,9224385467181551575197),(556,16376283341),(558,5111711973284187490642955926216848),(561,130857387729111),(562,1008924524165496928),(564,108203214755541699263078479),(565,933445177517486532621052477519),(566,16980295848),(567,131949717749847),(568,1153027620096893087),(571,14093884496544365289527),(573,77077913330993465621053602),(578,1108009217821393103),(582,14093884491595489198127),(583,421967749342159459622661977496996930535428),(584,111225344864159682825822285),(586,1153045214430683343),(591,14352044306644888551455),(596,74357940935342691024519315),(598,8560329699923728597126),(600,134156526477463),(602,140202431144086),(605,1153045214363123871),(610,135254360244371),(611,131951194325124),(612,1228933),(614,1802436),(617,8560302678328783331490),(618,16846323932),(629,1085494518219407493),(631,122060220711062),(634,123709488226454),(638,8523125425466923597956),(639,123709890871464),(641,139104395993245),(644,9298167931629485858972),(645,314471832996687984827935481873),(649,15101075592),(656,262472305979671133941301526556),(667,9445818463006959730857),(673,14093884494344469831742),(675,1144031963700273247),(676,14362787959),(678,139103322169537),(684,37783101295547711215861816),(696,68010121102126211715170406),(711,1148522920622260288),(717,13245334269153927553118),(726,15436906723),(729,14020088501502648746021),(732,9408979020804250853545),(733,140204713058509),(736,7932829615108083712054),(737,8781690632659889864870),(739,9335137994714264223906),(740,87421308928054),(741,126459139391593),(743,309519165776192828636427362333),(749,14610298723676822274079),(750,8855513643798457016494),(752,12148162724),(753,14094442994028134785086),(756,1071984270166769830),(758,13577312602188096593959),(765,76473450461726243993059496),(775,968366288996024452),(778,13134604256868827963428),(780,120960373522613),(782,1711436585126035516),(793,1071984270166999255),(795,1157565308946088000),(801,14093884489946423025695),(804,628947897159989211547749826710),(805,1135039063399170220),(806,1135037413527748780),(809,108203030288100962368938063),(811,140202430685341),(815,132506722082952),(816,13503584177088541343790),(821,7932987261437885997188),(822,21104029996757999467943174895263260718),(825,1153045214564942031),(827,9372026984762030350542),(828,1080995317645164718),(829,114362498449543),(830,1144045712428351662),(833,4686035998006323879967),(834,100615448461398),(837,77078356160951921304895650),(839,126035128867289459990233148),(843,14020088509751603486811),(846,328066765209693651387346689078954278977568),(850,11843278103771397677078),(852,756691607340195903),(855,9372054009105486356630),(856,1720444882952634419),(860,123709890871459),(863,126035018231867610875183154),(880,1108009218089869447),(891,1711436585125765173),(910,1679539),(915,9445881521098123124919),(916,14130498728526183071776),(917,118209782169747),(920,122060220711091),(922,314474552120375780576875241489),(924,2150170653798176453410861072367660),(925,631425591586592153365460287678),(926,933444573054567718107344601165),(927,12617949331),(929,8227819882753592639544),(930,1148552611329007782),(931,37782916828106974120345656),(933,134152566751293),(934,11843381719552337100862),(941,1153060608667254972),(943,1148536116574019782),(946,9408911456361728368806),(949,1720444884026638398),(950,1153054011127603376),(954,1153061708313116862),(955,4685909879623765975069),(957,8264852992934283845665),(967,13208440776058035019846),(969,468407350286786580),(974,1787965337157812228),(976,1751958533056086060),(977,1823994134176776196),(978,1842030525603495980),(979,1032479775975929095683020595220),(980,103670074928321627548999702),(982,3547445),(983,3137845),(984,3318031),(985,3547409),(986,32039854985043497856811012),(988,3219733),(990,1008926177124515936),(991,3547421),(993,14765711541),(994,3547423),(996,3252517),(998,15369773275),(999,140752589668557),(1000,132506252222633),(1001,125909316911319),(1002,1783483730447679532),(1003,1819512527466643500),(1004,2287643992259098345492),(1005,2576128490155799620174094575067180),(1008,6247244621162348395399592877989894),(1009,15369732229),(1012,28317776302989068784110057676141660974287203385348),(1013,122060220399751),(1015,3137847),(1017,3547447),(1018,93694961046367352297766943),(1019,968387732626989206),(1020,77077913376038258994585776),(1023,8560329687830308921480),(1024,9371954918371362455710),(1025,3547457),(1027,12148080787),(1028,3318085),(1030,15237582624166085640254),(1032,12728730841903350251586),(1033,106115154305160),(1034,37480722203630075017445425),(1035,14610298737421724516418),(1036,92368775725188),(1037,76473561187221734990135458),(1038,864771401797632064),(1041,1143994578694602878),(1042,8560329682331811217570),(1043,38388006967746290789105719),(1044,3514711),(1045,9445881516150522241214),(1049,1035953269224841246),(1051,14429716627),(1052,963850593599782998),(1056,3514721),(1057,819735405523927094),(1058,16376283229),(1059,1724943536254419000),(1060,3416421),(1061,3449189),(1062,3481957),(1063,139654150996065),(1064,15101288629),(1067,1135033565236396137),(1071,1153054010859307201),(1072,1720444882952659003),(1074,980486596373007170792585642030),(1075,1035908187637710950),(1077,1080990365010173982),(1080,3481969),(1081,1008886589873487968),(1082,124826092412252981700476978),(1084,1148550411231420573),(1087,3121529),(1088,14429905059),(1092,1876183),(1093,1040435979809554582),(1095,9224480056518695641235),(1096,96718751334932021088878623),(1101,77078319244940828349309135),(1102,38388006927208945669283871),(1110,14020097521897922011165),(1116,1873562323957645368),(1117,77380587593330983257620649),(1119,132506252460225),(1122,11437373172956122243091),(1127,140203907621023),(1128,59489443474633438990124932787111059488),(1134,314471832664470946167356915743),(1143,314474553264218049226603929629),(1144,8855419053362740609158),(1149,1099003665552130198),(1150,711649014467035166),(1156,623995533130310267332200071364),(1160,1080987620258488526),(1162,309521886338924824917369618461),(1166,815249400767201437),(1167,4686036005155766779960),(1168,135252212596871),(1169,864791743903596608),(1170,14765301893),(1171,1108005919286091926),(1174,309504657153562302308401053728),(1177,8855446083207178076304),(1178,35667148894162008299274269),(1180,314471832664470948366917042207),(1181,2535593373953062369972965936988182),(1182,292188911957334103418732937248),(1183,35062685984358542472372253),(1184,134155117150365),(1185,1148550411634614491),(1188,14765432979),(1193,132506655137927),(1199,869298644079460514),(1206,140752589529248),(1212,633901471333153050184327495884),(1217,11437373174605322559519),(1218,1134992872366907445),(1224,77380144655277888233537695),(1228,1153054010859282625),(1235,1148522920622260386),(1240,9408979023553701355727),(1242,132506520920197),(1243,88521222651934),(1244,887309742778802308),(1245,140200551833772),(1246,122060220588179),(1247,1085495068646211720),(1249,8560329705973257527465),(1251,4686035992508094652447),(1254,1085491219013312672),(1255,1148541615004549255),(1260,1085495613099917444),(1267,1139516821281816738),(1272,1139514621721690274),(1277,633902378211998707190869541023),(1281,9408663734191759048854),(1283,131406069620886),(1285,77078097884006443927306402),(1289,121509860581509),(1290,96716463916146683877253149),(1291,1103508366972870824),(1292,123159665180736),(1293,123159665098806),(1294,314474553079768622890031177759),(1295,1720444882952806462),(1297,633901471333153050184327495877),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1301,14056855885013754445856),(1302,1085473625552068770),(1303,1071984270166614182),(1304,14093884498193834369086),(1305,1153061709319733421),(1308,123708883902597),(1309,93694961032856553415680031),(1310,1153061709319864540),(1311,1148539965200285846),(1312,17114521759),(1313,3383679),(1314,3137917),(1315,314474553190408551085539557407),(1316,83021986971678),(1317,16376283269),(1318,72846562295392469364818062),(1319,4686036001856426573880),(1321,108203214782563847118823494),(1322,3137913),(1323,9408979022452780179644),(1324,2535603292888877994092713793224736),(1325,1148550411231936732),(1326,106113677393950),(1327,675614717339238430),(1328,1153054010859307228),(1329,96718677764131257143500817),(1330,2576098772038406225591369034096662),(1331,9445818460806594298029),(1332,604186074354943536044875022504),(1333,139104395993248),(1334,1148518521434792086),(1335,1148518522240098454),(1336,9003074083391570215081),(1337,1387138925356941332),(1338,13245199145770534174752),(1339,127008962699430),(1340,1148557008704381135),(1341,628949710585643654533508235424),(1342,127008023134358),(1343,14093884498194169970782),(1344,1108009217821139103),(1346,14093884498194169970750),(1347,1135030266232430748),(1348,14765670581),(1349,2150158270771006118243477641109550),(1350,981902929958592674),(1351,14093884496543291547703),(1352,139103657705574),(1353,1035953273654026336),(1354,132506654990502),(1355,74356280534697629862477956),(1356,2629943),(1357,2495028554745759047140019833929750),(1358,16577429685),(1359,139103657238630),(1361,1153054010859290784),(1363,11275305047),(1364,12987512183940916576288),(1365,1153060608666992819),(1366,1153060609606779068),(1367,262470492037476332793191841836),(1369,9445818439365111021737),(1370,968383332164452484),(1371,9408924972108614082722),(1372,42374132432687432042625728914939805858),(1373,16376365271),(1374,1148555905970987158),(1375,104465886945415),(1376,126035128795205474451865645),(1377,9335137974922383736992),(1378,1026940575633997924),(1379,9408924951217222000800),(1380,87421711614087),(1381,16980345042),(1382,16980263069),(1383,92369781506076),(1384,127557107761288),(1386,3416373),(1387,1080989269927731296),(1388,1679517),(1389,127008694296791),(1392,77077913371533558848757922),(1395,963858837386477632),(1396,8892375584755768656008),(1397,88521222914112),(1398,88521222914078),(1400,3449209),(1401,292188911957334104518513066016),(1406,123705595445384),(1407,3383655),(1409,8523395679379461947524),(1412,9371806280889343991966),(1413,9445881489758954471581),(1414,93696436884972440863948831),(1418,1153060608667254963),(1419,9224371956933029240979),(1420,633901773896676373164203933900),(1422,12953297032),(1423,118207634505758),(1424,1144032512986611838),(1426,1085473624411127944),(1427,2393485284176568275008929151631392),(1428,309521885637763895933809229853),(1429,14093884498193834369118),(1432,10738647185),(1436,77078356160951919358484642),(1438,93696436785893249061896230),(1439,1071984270166909094),(1440,314456417236916848212670988320),(1441,1876178),(1444,96718751479049957943935007),(1445,9445881522749001547998),(1446,4686036001856560807992),(1448,123709689569415),(1449,77078245444448234050519202),(1451,93091568025198314727579684),(1452,107598936367221066481573924),(1453,1153054011261837488),(1454,93696104730989123407880230),(1455,93696104744503220824875046),(1456,11437553318590417379366),(1458,1711437685778645084),(1460,14020097521899197399100),(1461,314474552489270129104798400543),(1463,981890832444645522),(1464,8855464076159572877366),(1465,63145550647122476797166260155119534116),(1466,2352920464969264934159934936055828),(1467,108206203191135883687157858),(1468,9445818464106941382829),(1471,11806713380046312505376),(1472,631425893818038048723517841570),(1473,2576128491667288936085707345477676),(1476,122060220809399),(1477,1098981675453816996),(1478,14905446628856175190060),(1479,63145550647122476797166260155119796292),(1481,134152566751405),(1482,74357830281905344559308966),(1483,14429905032),(1484,9408947493956786569375),(1488,8117414157133750182035),(1489,981897982156128310),(1491,936835043887792261),(1493,9298240004619035779276),(1495,10671595670),(1496,93696104744499372399837215),(1497,4543769844176608436860580692820103),(1498,14020088513050473963612),(1499,135254830145686),(1500,14020088513050473570349),(1502,139104395993293),(1503,1384608),(1504,96718234826099057001496593),(1505,7084252354570109820981),(1506,76171329511625752231428252),(1508,16376324292),(1509,14093884498192089227295),(1510,9445818464106941358256),(1514,445705566861856298027951841309),(1516,13171538285660035973180),(1518,2150187988282608288812496662601734),(1519,1108009218089869510),(1520,118210789040275),(1524,1099008615971963085),(1525,314470321470415540720478142508),(1526,8855301951524280041616),(1527,9408965508355497377975),(1529,14093884498192089145375),(1532,1153060607928934560),(1536,9445818456958974943392),(1538,1310853),(1539,100616589467780),(1541,1605725),(1545,1148524020133937318),(1546,14094467253),(1548,32040297616812779986280454),(1549,9076843046387410083975),(1551,15235195044),(1552,14430011573),(1554,8265145769249180598430),(1555,8855256897381701705751),(1556,14093884496542821785631),(1557,9371810785588952809630),(1561,15369650269),(1562,1107986125795221654),(1564,108203214782563847118823462),(1567,1044962121102721159),(1569,963870386419851397),(1571,633902378027445676620377243712),(1573,141302345474184),(1575,1153027619761283231),(1576,1139537163991171100),(1577,127555161366692),(1578,7708197100478707247403394881036341),(1579,15503909011),(1580,1085494518890414216),(1581,119860593524904),(1583,1153045214430208095),(1585,1135011022027219100),(1587,9445881518900173586611),(1589,14429905056),(1590,1085494518889906311),(1591,9297978754048064987190),(1593,5152341173534926836467689682354326),(1595,9297978755151536250903),(1596,14020088505352482988085),(1597,14429716639),(1598,1035953270835454006),(1601,1720444884831944766),(1602,11437553330685045284895),(1605,29233467219286267020100236437038176639956897906694),(1606,8781695141205171814550),(1607,71637415128336662732808358),(1610,77380661380311127124476073),(1612,1144014365272825887),(1613,51512453065616208219943843966514274335),(1614,8560113498003617153156),(1615,15100993695),(1619,1144046262049292393),(1620,1080989267109158966),(1621,1135039062794535017),(1622,131956831232101),(1625,16913301621),(1626,17047535735),(1628,990891434696556676),(1635,756690507694350397),(1638,126035128867289459990429732),(1641,9445881522749001294014),(1644,968373436358566035),(1646,15101255839),(1647,1080994217999442092),(1648,9335137974922786513058),(1649,1108003718585311410),(1650,936862535100989575),(1653,140202162667727),(1654,16980263117),(1656,118211661512887),(1659,9408979023552426025150),(1660,123709958094993),(1662,633902075796053850299794063534),(1663,968383331761438748),(1666,107599010140684363347304516),(1667,1148524020133838998),(1669,14020097521898996146236),(1670,14020088509750529458235),(1671,14020088509750529450013),(1672,127557308579973),(1673,14094344325),(1674,14093884496544902029359),(1675,9408979022453853921468),(1677,127008492937426),(1678,2393485283571957786742675004956694),(1680,107598678058758090038738980),(1681,14020088509750529499195),(1682,8228216236355917185054),(1684,14020088513050138124341),(1687,8892402629997260832913),(1690,8228216230858358964254),(1691,92368775749766),(1692,12282232979),(1693,108312969494662),(1694,96718677547955176494858271),(1695,14429610120),(1696,38388006967746293205024816),(1697,15503909014),(1698,1310743),(1699,107599010140684363212816420),(1701,9298258014618626179228),(1703,1085469776657326242),(1704,1153045214430617793),(1706,123705863176220),(1707,131956697530473),(1708,8892375605650314944687),(1709,981902380337037398),(1710,113945944395045975534002214),(1711,9408947493957323702462),(1712,118211594346631),(1714,124826276771579287373799446),(1717,8892402622299001897102),(1718,15503966423),(1719,1044962121573073032),(1720,1085494518219407496),(1721,2576175539735826751410799204818976),(1722,1085476375002161288),(1724,2941239),(1726,9076883579334148350118),(1728,8228216242957416915008),(1734,2393485284176568275008928950255638),(1735,14429888645),(1740,15101075589),(1741,127557309087877),(1742,633902378359595187678180262094),(1744,1040435979809603750),(1747,9445818464106471358633),(1751,93695551342177711003418671),(1753,140202431144134),(1754,9408947495606859612358),(1755,108203030288100962167349295),(1759,140752589545631),(1761,93091014645394101443641389),(1763,1310865),(1764,100616589541508),(1766,1035950524204638342),(1768,1013402285201653776),(1769,123705862881296),(1770,92369648279684),(1771,1144040764491153513),(1772,14020520895449146540148),(1776,10738720903),(1777,92369715257374),(1778,14362673249),(1780,1134999475543875677),(1781,968366288995926148),(1782,14429905031),(1783,107603142224867673034735684),(1784,10738606213),(1787,108313170821254),(1788,123707340349576),(1790,896308694622478468),(1792,14093884491596093440062),(1793,115457101755155197662339103),(1794,93696769065980654686494770),(1796,14429520007),(1798,1310855),(1799,869299743725289634),(1800,131956831748201),(1801,12617949362),(1802,116011228913830),(1803,14093884498192559169598),(1804,135254360244374),(1806,74356059200793093166407842),(1808,292188005262969388596950442001),(1812,107598678099293235598630948),(1815,1802373),(1817,134155184259205),(1819,1098986623591686278),(1822,1108018014988288207),(1823,711647912471830561),(1824,16577691858),(1827,16376357019),(1829,4353940567533753491512),(1830,11437553318590417379350),(1831,100617462030469),(1832,5192925804921273132636621099106478),(1833,1148545463832297679),(1839,65894242622850078675615876),(1841,11806488200064943972400),(1842,16980386002),(1844,1108003719927685270),(1846,10671538321),(1849,1148544913002610895),(1852,7748791630851748451635522859499567),(1853,1108007568822427783),(1856,1108007568553951367),(1857,1080994217999245484),(1858,96717644530285399425548319),(1863,93091900089111838659616788),(1865,762606125446892033885715275796),(1866,14020088513049064284205),(1868,16980304077),(1869,16980304029),(1870,1085495067438252168),(1871,1876188),(1872,63473212966837899587181743815665393708),(1873,9445818456958437687455),(1874,118209647952019),(1876,1153061706366836926),(1878,1855547925448163384),(1879,132506252263593),(1880,1876115),(1881,77078356138428975969476770),(1882,127557309087913),(1883,1013430876330262687),(1887,9445881516150992003248),(1890,132506520838351),(1892,1044962121103302792),(1893,96717644530288698296041501),(1897,2535593389368416137097924655177757),(1901,14899929271),(1903,12282405028),(1905,1693418338057494584),(1909,111225344864161882049978405),(1910,1400684363083743288),(1912,15100797078),(1913,16980025501),(1914,1040437629076996243),(1915,15369732306),(1920,1153045212618539184),(1921,1098999266230403222),(1923,8560325195776425787526),(1924,1035927981732978822),(1932,96718234970215894479208465),(1938,74357719601440902302277839),(1940,1013402285940146206),(1941,9445818463007429484711),(1943,1148557009308385505),(1945,131956832239721),(1946,314465182133594509959883964448),(1947,127557309087879),(1956,15975452360722967076886),(1964,1153060608063275196),(1965,1080989265364328476),(1968,633901773675297423283573186764),(1972,139103053660328),(1973,16979828883),(1974,140200014823583),(1976,15504023716),(1983,125908712800453),(1984,1008928926440464542),(1986,132504104542374),(1988,122406174444905658178387972),(1991,619044377583625459246442791044),(1992,1098986073970106534),(1996,1153060607593316540),(1997,77380144848951916751347888),(1999,139099093852317),(2000,15033761879),(2002,127557309071505),(2003,9003056068993060733037),(2005,1157564203730337856),(2006,119860794556561),(2011,990892534208200836),(2012,120958561304712),(2016,7896026205551691227270),(2017,15369633961),(2019,3837193013549355737107),(2020,1044962121035686024),(2021,1035953271506542656),(2022,1080990364875956252),(2024,65894242622850079749456006),(2025,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2719865 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188453085190499 0x9fc6d385370902 0x1b8c3c6825112aa 0x277c08283e513ba) (w 0x94e306895484a3 0xdf4415425184a2 0x3e40c38d5b04a2 0x3e600782270f1a)) (q (w 0x89c07c87d1015d 0x19ac1ec841e81f3 0x107a0c3c0e701be 0x2a3400b801b07ae) (w 0x1c6c269818703aa 0x2f840ea8a8c830f 0x5a0eac71b01be 0x1c6c07386e109ea))) (q (q (w 0x61c0ea89d881cf 0x2982073c0e7095e 0x121422186b90ab6 0x3e438d80e7097a) (w 0x3e00782270f1a 0xde4516863f1ca1 0x39e21883731c1e 0x1e34007818112d9)) (q (w 0x153c16f400f844e 0x252449283da81f3 0x384a0c3c6f9099e 0x3644408c3512be) (w 0x2552128c2970e36 0x1c12884f900d2 0xf044ab4251844e 0x946003800f04a2)))) (q (q (q (w 0x129c533860101cd 0xcc26840e786fa 0x5f403b4033836e 0x39c01982351496) (w 0x1b541b98a2d1c1e 0x1d5c1bc85c71586 0x383c31e875b0a7a 0x12747cd40338f12)) (q (w 0x1bc401940778afa 0xce11382510546 0x183467e806b0ffd 0x383c516863d0066) (w 0xde41b982270f12 0xce1bc820513ce 0xec2073c00313a1 0x14345b780130196))) (q (q (w 0x1b04365838f1036 0x2b0c1e2841d145a 0x89c3c480331566 0x32742868e2e8027) (w 0x222c1c7811101d6 0xf1413d8a2d1dea 0x1e242388ac302ea 0x60c62d40eb8c02)) (q (w 0x1b4c39783911c7a 0x4c300871901d6 0x89c3c480331566 0x11425980908027) (w 0x97435082e10276 0x199c0e98b5b0db6 0x24630087191ab2 0xcc00982750789))))) (q (q (q (q (w 0x2b0a009c2270f12 0x24613a87890122 0xa7c54684c9087d 0x18ec3a4874f0dbe) (w 0x1c6c06c84f30b5a 0xb6c2838b1481d7 0x36400a80eb00ee 0x11b438d801f19e2)) (q (w 0x9d43c48c4f1586 0x274a00ac9e70122 0x3c00a40778006 0x5611380130066) (w 0x1a6c36686db01c1 0x1bbc31a85fb14d2 0x94415180150c0e 0x9d419d80330f12))) (q (q (w 0x56113801313ce 0x279c00a81c51f09 0x4e10282270026 0x22d200aceb71745) (w 0x34c47b403382ae 0x38618c87a48123 0x2dca075c3e318b5 0x188c37488491452)) (q (w 0x4ee118864c8223 0x1ba44248a29171d 0x8e406241b78c46 0x8c65148c7883a7) (w 0x2c0c11ac0d7098d 0x9440668b0284a3 0x97606987f684a3 0x44213ac4bf1281)))) (q (q (q (w 0x28a4311868f0b66 0xb4e60d8c3e8543 0xbfe3748b591a51 0x129424d8b511fa1) (w 0xe3e0088e5e86e7 0xe464a78cc712c5 0xec64ce831b11bd 0xed600d801711e1)) (q (w 0xe3a1e0c7ef08ed 0xc1460c438f802e 0x14a429c83b487cb 0x1c8c1e08e4c87cf) (w 0x213444c82fe8783 0x1bac15787e70f5a 0xd6449d42ff862a 0x110e171893a87e3))) (q (q (w 0x2cac22dca451a15 0x2da408f82b088bf 0x1bac14682e305f2 0x111c0f6411f8636) (w 0x2c620f6c68d0d22 0xd6c49d42f999da 0xa341ad8b74888f 0x10a4260837288db)) (q (w 0x11c61f487cd1dee 0xe2e1da8b510715 0x172c27c888912a9 0x13861f58f0689a7) (w 0x316a272c53d1c5d 0x1c4c0eb44f78ab6 0x1416708891e83af 0x2ab2286c5291595)))))) (q (q (q (q (q (w 0x3a8c62d45159ed2 0x23cc79484bb139a 0x10d47b045258736 0xede1db8006886b) (w 0x10d2293c5f31a09 0x11fc5a544358a52 0x14ce38985730ebe 0x2ce42b68f7f1d05)) (q (w 0x28f412c8a330996 0x12f42998f690a2a 0xc37889550e26 0x966489877f0e5a) (w 0x34da28ac4bd1a95 0x3864262842101ae 0x6f423488648a6b 0x63452985890f3a))) (q (q (w 0x210401d8d0f0c3a 0x22143f98a2915fe 0x2dc443887d10f6 0x16a43c98ee3016a) (w 0xfd4202895b0b96 0x2bc371870312a2 0x2564190828d0a3a 0x206422a8e2e837b)) (q (w 0x3864262853501ae 0x1c28a86f5037a 0x316c0aa83e31842 0x15042bb856d11e6) (w 0x1c4c4b181170b02 0x1fcc17e41bd92ca 0x1dcc771834f110e 0x1c36189590b96)))) (q (q (q (w 0x2bc6108bc91112 0x1c4c27880bb0e06 0x1422234cd6d097a 0x37da262c6f908b2) (w 0x12f42788e81019a 0xcda234c4690e26 0x16042628e37077e 0x1c4c7408259022e)) (q (w 0xefe2348783097a 0x1c2e7840512b5 0x258c28e8951077e 0x1c4c25e84ed04b2) (w 0xefe234878312c2 0x188c771887f0c39 0x1c4ac8d570642 0x25841df86f90dea))) (q (q (w 0x2bc0de84690f06 0x9644b1851d0e06 0x259425e8ceb12ca 0x34c09341bd9bca) (w 0x1c7c08785ca824f 0x284c7174259815e 0x11a625e8ceb077f 0x1fac51f80cd1032)) (q (w 0x316a262c175097a 0x13142b9856d15b2 0x37944b281bd11a6 0x5d47178dc8837b) (w 0x1c7419a44c5929a 0x15cc62d451581b2 0x253428a80470ada 0xaf615e8006808f))))) (q (q (q (q (w 0x145636186d509a1 0x25940de80471bc9 0x16942b384fe808f 0x11c4ab87850b46) (w 0x1f3462d41bd92ca 0x14d66ab84a50936 0x126c62d84ff0381 0x11c4ab8965094a)) (q (w 0x11c4ab8181037a 0x2664192857e808f 0x28a42f88181117e 0x2fcc1b6889f169a) (w 0x1c8c29281330aaa 0x2bc4aa8aa70dc6 0x25343c680470ec2 0xd420dec67f001e))) (q (q (w 0x29842e5855b01d6 0x1e3425e84ff1dee 0x1d0c4b140eb837a 0xdb40578bbd0f9e) (w 0x3c4a680eb008e 0x12bc1e688f30cfe 0x2982075c1bd0f1a 0x1e3427f80eb09ee)) (q (w 0x60460040eb837a 0x3ae3c681bd01d6 0x3ac0decde512ad 0x13bc6cd8dea864b) (w 0x127419283ff081a 0x3b142e543258be2 0x109c02b881918ae 0x11f42f8849d1b36)))) (q (q (q (w 0x3ac4ab8de5064a 0x2a9c1e88954864b 0x1bf416f835192c6 0xf3643d8a43008e) (w 0x253426280131bd1 0x1d8428c83cd06da 0x3ac4ab854f0cfe 0x11143da44a5808e)) (q (w 0x16242db85b50052 0x234c0a281550c42 0x1acc7d5853d0de2 0x150c1e689630e42) (w 0x25744a882df0ed2 0x119c33f839b1226 0x2124372854f093a 0x210443d8a4310fa))) (q (q (w 0x2bc1928ee3110a 0x11c37e80eb12ae 0x36438d8e18828b 0x12940a2836d129a) (w 0xffc76289591dc6 0x1bf405784f912aa 0xc9402380eb12ae 0x9761ff825c828b)) (q (w 0x514192c8f31bca 0x20620a2c0eb12ae 0x350c06b80cd1c5e 0x256437284a504b2) (w 0x11c37e8519021e 0x350c62b860e888b 0xdc450b8f8e894b 0x253438d8d61180e))))))) (q (q (q (q (q (q (w 0x21ec1e68a4306da 0x38bc25285ad04b2 0x3ac4ab854f0dfa 0x256437284bd008e) (w 0x3e9c5b24259821e 0x28a437a83e90fa6 0x2d3444f85f10b96 0x35b44a6836d144e)) (q (w 0x3da44b188011712 0x2bc25e844504b2 0x153c09981450ec2 0x379402380eb12ae) (w 0x2cfa0a2c0eb12ae 0x33841e342598c02 0x20dc40c43718792 0xf1e0b58c051bc2))) (q (q (w 0x15c08380b31031 0x3bc62d86c70d92 0x13346ea83e31e06 0x2552083c9131c5e) (w 0x23cc1e3c4f9078e 0x5160758957028a 0x355c479854f1139 0x2d0c08384c5000e)) (q (w 0x316c25f852b1512 0x2b640ba8145008e 0xdb46ab8b4c8793 0x11c05784c51d3e) (w 0x2eac70843cd828a 0x28745a689590be2 0x258402380af06da 0x2552222c737028a)))) (q (q (q (w 0x11144a684f90856 0x5142a783cd0a32 0xf241928ad9008e 0xf264448958864b) (w 0x3794215894d143a 0x14741e388f30a9e 0x5144b0832511a6 0x36646e44325808e)) (q (w 0xf1e19289570302 0x255c0a28181066d 0x114c4694337864a 0x188c36188f3011e) (w 0x25646ab84cf138e 0x32e474f84bf000e 0x2bc27f8c5b1c5e 0x258402386fd1226))) (q (q (w 0x25541e3894d028a 0xc944ab8247066e 0x52c6ab871e879b 0x224c4ad8af10802) (w 0x3adc28c87410b9e 0x1c4e3832111e6 0x258437e80af12a2 0x1c8c3718737028a)) (q (w 0x25341928957008e 0x52e19b8955078e 0x111660288071031 0x234c47985311d6d) (w 0x1114003814b138e 0xf1c4a68047079a 0x255c0c0833712aa 0x3adc479414b864a))))) (q (q (q (q (w 0x6dc521851917e6 0x1c7c4ac887d10f6 0x10842f883df07d2 0x10ec24d84030716) (w 0x258437e80af0862 0x25343718047028a 0x60419b8955078e 0x52c02b832512ae)) (q (w 0x17c42388d568717 0x290c5f98de2879b 0x13fc1e6871f10f6 0x6040a580570716) (w 0x51437e8913015e 0xc944ab86e3008e 0xcdc4aa83c7129a 0x20644a481b28297))) (q (q (w 0x242401686450a5a 0x3dc42d584290b8a 0x384429a86f507d2 0x316a0d9c5f11aae) (w 0x14bc3c58495074a 0x258c55389551d32 0x52c1a843258296 0xd4606e84ee866f)) (q (w 0x129443d880d12b5 0xfac2a7836d1dc6 0x222426888f312b2 0x2bc215825d129a) (w 0x11c0a289610dfa 0x2a9c4aa84bd0de2 0xcdc7b4832512ae 0x355a192c14b12c6)))) (q (q (q (w 0x2a9c4aa83251112 0x16da0a2c1450296 0x37f20a5c6271dd6 0x130420f84290fc6) (w 0xc9637a83e90996 0x255c0b684ff00e9 0xcde1238c5a80eb 0x1d64ab80750abe)) (q (w 0x25921c5c4bd08b1 0x3b8c675887b1aca 0x11644ac8d5718b6 0x1c0c25e80af1112) (w 0xe960a2894f0cfe 0x1bfc4a6809912b5 0x21f477183c78e06 0x1c18a84bd0542))) (q (q (w 0x258c0a2894f0df2 0x1bd46ab89590de2 0x316a1e6c0af0cfe 0x10ae25e8ceb0716) (w 0xfac33583a51299 0xf3448985071792 0x2ec25e84ed0a82 0x359443d43a59c32)) (q (w 0x355c4a686e50e3e 0x38cc087866b12b2 0x150405d83a50996 0x244c05784ed1c32) (w 0x5144a7867f097a 0xe964b286fd079a 0x10347d6805d1031 0x255c78c88b1019a)))))) (q (q (q (q (q (w 0x2aec7b4852f0a52 0xf3405d84e90d4a 0x14144b18e11129a 0x1c5c4b2895b0ca2) (w 0xe9438d80ff0cfe 0x1760578145129e 0x22845788ee30791 0x17427785411c02)) (q (w 0x1c5c07f895b1c22 0x259437e83a50e36 0x5144a7867f015e 0x1746d9842a80bb) (w 0x172c771405d879a 0x1c7a07fc0af12b2 0x255c4b186e309a6 0xe9605784ff1ed2))) (q (q (w 0xffc762805d12c1 0x17607f810f074a 0x26d47588dfd0881 0x1c7c2f88e11137e) (w 0x2a9c27c86e312ae 0x2bc1f4805d12aa 0x24fa02ec70901fe 0x258c371894f0722)) (q (w 0x15dc4fd43a591a6 0xb1e16380068793 0x316a1e6c6eb0f4d 0xa6c003442b8aea) (w 0x2cac52288ac8537 0x11160018a048883 0x1a238c0d71a85 0xaec00341a38346)))) (q (q (q (w 0xafe15f80068577 0x1a161c2c3000d 0x1bcc00342b98572 0x131637c8006892b) (w 0x1a0d4c1a9000d 0xa8c1a64297852e 0xa6614c8006869b 0x1a197c32f000d)) (q (w 0xa8c0dc41b18362 0xd061a080068373 0x1a265ca89000d 0x305400344d39716) (w 0x13de610800689d3 0x1a282cb93000d 0x27c40034525978a 0x152e61a80068a6f))) (q (q (w 0x318a2afcc1f000d 0x3364003457d8546 0x161e65c80068b07 0x1a2c8cd13000d) (w 0x38dc0034597923a 0x16ce75280068b4b 0x1a2e2c5e1000d 0x363c00345c791f6)) (q (w 0x17863e180068bbf 0x1a041c083000d 0x1abc00345ef9c9e 0x17f670e80068bf7) (w 0x1a307ca9d000d 0x384c003461b9de6 0x189e1518c8e8c3f 0x1a052c0a5000d))))) (q (q (q (q (w 0x1d2c003407180e2 0x142628480068c57 0x1a05fc0bf000d 0x186400346319292) (w 0x113622680068c33 0x9c231ec73f000d 0xd1400342718546 0x1176151845c868b)) (q (w 0x1a151c2a317a9 0x544003464590a2 0x191e76f800682a3 0x1a015c02b000d) (w 0xccc003406980d2 0x105620a80068667 0xaea003c187000d 0x30c1f841878332))) (q (q (w 0x3ae3e880ea87e3 0x31c1b183690fad 0x2600487a30f76 0x31e295853b0769) (w 0x17e44ea8bab13a5 0x196e33f85f10bee 0x1a5c1768d151515 0x28a4141846b0d1a)) (q (w 0x247c441887110fa 0x1cf443d8a4314fe 0x1c8c37186fd0e3e 0x19766cc89d085db) (w 0x2b9c32e868501e1 0x1b9c19e465d8736 0x199e53188c0867b 0x382340c49b1221)))) (q (q (q (w 0x9543bc40e18612 0x394c33786050b86 0x13b436c86d509de 0x22b212ac4050e2e) (w 0x33aa2e1c51d1456 0x16c44964689897a 0xd6c14682e314b2 0x1a3e18a87230dd2)) (q (w 0x562349c56314b5 0x12f46b0800f1c5e 0x6412381d482b3 0x17020acc1590033) (w 0x35841628e2f0582 0x6600c8159097a 0x5662b8867f0769 0x1e340a784471345))) (q (q (w 0x1a4c530859f1402 0x156c1728703095e 0x75600c8adb131a 0x31e40ce844b07c1) (w 0xbfe31182ff18aa 0xdb467f81031209 0x40e1728703011e 0x40c500878503ad)) (q (w 0x1f5c40482ff1346 0xb3c0cb86f70482 0x1eb44248a2905fa 0x3b8c443887d0fe6) (w 0x75479989fd0c46 0x2ec14682e513fe 0x2f7c0a084cb0a1a 0x43c4f789f9097a)))))))) (q (q (q (q (q (q (q (w 0x2b6c4c6855b0e06 0x6625e8e410032 0x40e25e8e410909 0x91c081801902b1) (w 0x640c783d68033 0x1b0419684cd07d6 0x6612384bd099e 0x156c0a080ab0a2d)) (q (w 0x1b0c24280190036 0x12f412384cf0d82 0x6c06684f48033 0x40e00c852d0a46) (w 0x3802087c2271351 0xfac11a4159908e 0x13d42b0829109a2 0x12f410283b5151a))) (q (q (w 0x40c00c852d0a46 0xfac06b886683ab 0x102c27a810309a2 0x12f41ff85610522) (w 0x12f4525843883af 0x10340c783ff0522 0x75e081856103ae 0xf5c20f860d09fd)) (q (w 0x5c35c801107b2 0x40c0ea84af03ae 0x6600c85230a5a 0x40e3b783b90ef1) (w 0xb3a0eac3030571 0x261a0ebc28d05ca 0x5fc6f842358032 0x1b0436882be8483)))) (q (q (q (w 0xb3e171846c8523 0xbfe14683131b19 0x12fc217807f12a9 0x24ac7588b430db2) (w 0xdc41ba899080ff 0x116c518432d8f12 0x285454c8bb086e3 0x102e18a8b2686eb)) (q (w 0x192a206cbbf12a9 0x7744aa441f8ea6 0x70a0eec16b0706 0x175a0e1c92b0c02) (w 0x1a8c0dd848914ea 0x274c09d8d070b52 0x1dc477b86850c9e 0x3094399850f1c5e))) (q (q (w 0x7742a08f810af6 0x5ec4ea837d0cba 0x1c544958b390386 0x356a1c1c7831d7e) (w 0x1c9c62387330306 0x14741298ebf0706 0x24ac1dd8b3913ba 0x1c54007865d0f06)) (q (w 0x5d446f814f13b6 0x2acc20e400f933a 0x14c031868484a7 0x17c42fa895513a6) (w 0x94c4ea83bb001e 0x1e0c1be87150386 0x3e495899d13b6 0x70c0078ac70325))))) (q (q (q (q (w 0x1e0c495837d0e2a 0x314a007c9db133a 0x2f34759864d045a 0x198c5708c950c06) (w 0x14e13f87831256 0x2d740eb80bd0011 0x189c2db81bb0336 0xb94373869b0c42)) (q (w 0x2bfc159803b0c1a 0x21ec3f987ad1092 0x16a438f888710fa 0x26bc4eb89d30bea) (w 0x9fc0ee88ff0f06 0x1a4172828d0dce 0x5d446f805313aa 0x30942074009933a))) (q (q (w 0x4343ba8ea91ab6 0x1a6c3508bcd0c72 0x7743c180090c12 0x264ce827f0302) (w 0x3e140358bb31e0d 0x1e0c30483e90eda 0x14c13f817d0302 0x6ec7c24063881a)) (q (w 0x1c7c43d8aff0556 0x19a403189d30bea 0x14c4ea80090c9e 0x255403486e705ca) (w 0x3c4c38549081a 0x3da004c9db133a 0x3e0798c43027a 0x6bc2e682330069)))) (q (q (q (w 0x1de45a9800e80a7 0x2a9c18a8a4e801f 0x2bc4aa894f12ca 0x261429889ea80c7) (w 0x14640314069862a 0x14c0078e9f0be2 0x11f41ec86f50db2 0x1084214847f0806)) (q (w 0x3ac42178fc307d2 0x81436786d5097a 0x5d40018a86801f 0x3c03f80f71b32) (w 0x100c1ec8e9f097a 0x3ac4102842f0842 0x107c15d400f87d2 0x14c00781b1014a))) (q (q (w 0x10c420183d91d3e 0x108436c86dd0dea 0x81421784290c0e 0x6f2007c3e91d62) (w 0x12fc1c78fc3048e 0x3e75884bd001e 0x14e46b83211329 0x6f2031c4550a7d)) (q (w 0x8140078373097a 0xf3203fceb1097e 0xe3a052c3210a3a 0x29c4212845708ea) (w 0x1b641f486f50c16 0x3ac4102842f097e 0xed2007c07f001e 0x1f342968b5119ca)))))) (q (q (q (q (q (w 0x131c02b8ef707d2 0x1bd40078a4b1d62 0x3e0078b4280ff 0x35ca0c9c52f01cd) (w 0x12fc1c741af8636 0xa6c36f41b18982 0x15e43668d5e837b 0x7764d387708387)) (q (w 0xe92119c00f0b95 0x25344798bf3008e 0x21ec5218c071baa 0x2bc55386e30e3e) (w 0x255400180f10e02 0x94e0bf80191be2 0x2e9c5f98dc91299 0x159c24188f312ca))) (q (q (w 0x94c2988263064e 0x1c7c43d8a4302fe 0x1c040578aa70dc6 0x94e251801912aa) (w 0x1f6a131c7811055 0x2594527851f0a36 0x2584132834f04c6 0x298c0ae81ab0752)) (q (w 0x2bc4ae894f0722 0x514469846712a2 0x1c7c44388030006 0x1c040578aa70dc6) (w 0x94c458801912aa 0x15a40b38a7a8357 0x1d843918c2911e6 0x1a042cf4253929e)))) (q (q (q (w 0x25942b3818b02ee 0x6ac298814504a6 0x2bc38f887b1486 0x2a9c37180030e02) (w 0x6ae21d801912aa 0x159c0c585350b3d 0xc0c18a83b686e7 0x200c1b081570752)) (q (w 0x94c2b488a711e6 0x5dc1b9896514f6 0x25540018aa7015e 0x253c29881ab0032) (w 0x25346038dd084a7 0x1fcc5d381bb161a 0x2f2c11988a70bd2 0x1204241847d12ca))) (q (q (w 0xc9c2cf837311e6 0x94c45884a302f2 0x255455380af129e 0x45c0d585f10032) (w 0x1a720bcc1450a62 0x1c041bb836104be 0x94c0b688f284a7 0xc9e55380af029e)) (q (w 0x15a4479815304a5 0x253c1c883270b3e 0x12840c58965028a 0x25540018aa7015e) (w 0xc9e0bc88d30032 0xc9c6ab85350649 0x10a192c1ab0be2 0x6cc6ab853507d2))))) (q (q (q (q (w 0x17c400c89550006 0x23402781d88087 0x162c5238a4d11e6 0x226c511804112ca) (w 0x316454a894f0722 0x514007840106d6 0x255455386e30006 0x14640bc85f10032)) (q (w 0x8cc33284a1064a 0x1172020c1ab0086 0x4b407b822f00ce 0x15fc28886450256) (w 0xe5c0bb859f020e 0x644aa8003095e 0x1d840a2804109fe 0x54c257825280cf))) (q (q (w 0x644aa8aa7015e 0x160403a408d91a6 0xe4404688f30082 0x19c00c89550006) (w 0xcda033c145129e 0x19c4b28a5b0aba 0x1312033c04109fe 0xf7c4ac84cf18aa)) (q (w 0x91c2668e9f0362 0x1040a2894f09fe 0x21f4514884912c2 0x1b8c03380430e3e) (w 0x255438080af154e 0xdc60c40418032 0x10e0208fa0806f 0x18b42c4821304d9)))) (q (q (q (w 0x3b6c0d085410c46 0x127c4a687c90fba 0xebc50a835d0bb6 0x221440188411d96) (w 0x2544057895d110e 0x58428e804312aa 0x2562033c04112ae 0x19c38f85b1001e)) (q (w 0x2940438ac1016e 0x147418a86e3015e 0x8ca033c04112ae 0x1c7c4a680d91a86) (w 0x19c3fe887d142a 0x1aac3928a4111e6 0x31e468787410d6e 0x1044ab80af0a3a))) (q (q (w 0x2594371804312aa 0x11e023894f062a 0x1ccc58b8e7b087d 0x11a462d852b0ada) (w 0x12f44898ceb15b2 0x19e02189550e26 0x11e4b2804711a6 0x10f203ac56f0855)) (q (w 0x2b3c63d408d8a9e 0x5144a7868311e6 0x1044ab8047115a 0xd12023c04312aa) (w 0x296262871b01b2 0x23cc3f585831a75 0x290c5478a270a82 0x174181887b0576))))))) (q (q (q (q (q (q (w 0x1c4c4b2872316d2 0x2062083c6d10e2e 0x12f406b80cd0b22 0x289a0bcc04312aa) (w 0x2594567805d14aa 0x39a438b8713020e 0x316c052894d02f2 0x13dc371811704ea)) (q (w 0x11640208957108a 0x13140218955097a 0x347202ec94f008e 0x28fc4a688f30176) (w 0x1aac4b28edb1482 0x1d045b485070d6e 0x17446983911a96 0x1b8c39b80af129e))) (q (q (w 0x11c26288450bc2 0x10c4aa84bd0082 0x1c0c07f4047828a 0x255476d8d6d129a) (w 0x129202ec00f0086 0x1c7c07f8d5709d6 0x15042c48489078e 0x3c4a7816100ba)) (q (w 0x255c057851d028a 0x10c4aa84bd0082 0x21044498af10dc6 0x253a052c047112e) (w 0x51416f80750d52 0x1744b2854115b2 0x290c021895500ce 0x11c4498af1111a)))) (q (q (q (w 0x2592023c0a511a6 0x234c02386fd00ce 0x1b9c7494047814a 0x258c12e8f6880bb) (w 0x19e0218955008e 0x21042a188150b11 0x21ec44288dd1486 0x3fc2e583df07de)) (q (w 0x177c25284f712b6 0x23cc3bb83610a9e 0x3c4ac86e500ce 0x1a240b089650dfa) (w 0x14f47b488d308ce 0x255c4a880af0a32 0x258c02189550082 0xf440a2894f008e))) (q (q (w 0x10c4aa804712c6 0xd6406182fe8083 0x2f2c1b087288087 0xd843a68890808f) (w 0x1d61af848c80cf 0x842052c21916ad 0x1d9c10086b3101e 0xbf204bc705012e)) (q (w 0x2b02057cb5d0072 0xd6c76540ff8d6e 0x1acc6f7875c820f 0x10d41da41458e42) (w 0x14bc0078d5114d6 0x1bc43c5818117f2 0x686137804082f3 0xae20d5c4791e49))))) (q (q (q (q (w 0x19041da41b38352 0x13344dc833283b3 0x84632384cb124a 0xb8c38781530085) (w 0x84e14b85c68087 0x28ea117c59b0f1d 0x337c3ac423386c6 0x29145e542538eae)) (q (w 0x1b8c769426f9a16 0x7360e68040864b 0x8fa193c519148d 0x194020433786b6) (w 0x4540d388ba80cb 0x1cb43be8754822b 0x16ec1918a5a834f 0x370c197435d8a5e))) (q (q (w 0x9146d38c191a9e 0x1ac43b580390c9e 0x290c6b28ad510c2 0x1fec3fe85f512aa) (w 0xc0c1d483011e6a 0xadc3c3892b13ae 0x1b940bc899d06b6 0x38f4548432f93a6)) (q (w 0x1cbc1ef8d5b07de 0x1d647cc86210d96 0x150419780731eb2 0x2a8c5de8a61029e) (w 0x1e1c378852f13a6 0x15240bc899d056e 0x1ce4c3835d13be 0x14bc03981150081)))) (q (q (q (w 0x8dc02040738f0e 0x8de3018040822b 0x3aba197c60d0081 0x12843c3869908fe) (w 0xf7c07d435d8c1a 0xd7431086e50b6a 0x274c771887d1092 0x5e44ce82b7022a)) (q (w 0x6ec59e898686bb 0x19942f489df1386 0x16a45488a790802 0x18341ae86bb0b4e) (w 0x274c77188870fe6 0x5e44ce82b7022a 0x18342098eb486bb 0x1c5466985b9157e))) (q (q (w 0xd3c4ef89870082 0xc4c1b78891142a 0x237c2578787056e 0x5b447f814f0a06) (w 0x5ec2fa8ee286bf 0x169407d43639522 0x277c44889550606 0x23fc1af849502be)) (q (w 0x1ff43c3814f02da 0x274c43e836312a6 0xdae53582b7022a 0x1254443880306bd) (w 0x18ec0af81a706c6 0xadc1778d5b050e 0xcac08a89d30f0e 0x17d41ae804082bf)))))) (q (q (q (q (q (w 0x26c453c86fb1522 0x57e08a89d302be 0x1ca0d3c6cf1cc9 0x18842de8199104a) (w 0xf7c359864f0d32 0x2a4407d8c830ed6 0x17c42fa89551486 0x24ac44889390ff6)) (q (w 0x4544e986e5056e 0x15040a7836b1092 0xd8425787870b3a 0x277c143816d11fe) (w 0x12543ac40fb82be 0x1cbc07d83030626 0xa1c2ce816d0afe 0x237c257878705de))) (q (q (w 0xcf207dc15f0a06 0x64c03982110bea 0x1b640a98e3d1522 0x3ec6df8e6511fe) (w 0x237c0af89df034e 0x1e1c08a89d30a06 0xadc1cd892b0b02 0x20e041804081f7)) (q (w 0x108208ac1a90081 0x7f4020415f8152 0x6a60d98040834f 0x1020d1c1a30081) (w 0x73c020405580aa 0x1b1436d82bc8367 0x63e0c78936839f 0x152a0fec34709f9)))) (q (q (q (w 0x7cc020428781b2 0x7260e4804083e7 0x131a177c2970c3d 0xb670680f7005a) (w 0x6041a3cbbf0081 0x1712041c08306bb 0x17f4020435f8516 0xdce2aa845e86d7)) (q (w 0x262a1bbc54f0b85 0x147430e4383801e 0x38242e0438f8642 0x17021c8cd3f031e) (w 0xe421d2c8431102 0xe4669f83a507e6 0x28f20fcc1f90081 0x18dc3de81c717d2))) (q (q (w 0x1021ddc4b50ae6 0xcbc21243c7964a 0x7f40c783d707b2 0x135c69f8e09098e) (w 0x135c62b81fc831f 0xf5c1ec8d7483fb 0x1ac57443cd898e 0x180434d822d0082)) (q (w 0x24bc55b87830cc6 0x3aa43de43d7821a 0x24bc55b8bcd0ff2 0x1c441eb87710e66) (w 0xf5e11b87830cc6 0x74e3f981d316bd 0x17dc56b8a7713c5 0x2b443de43e993d2))))) (q (q (q (q (w 0x1b64287842f1c7a 0x1ef2207c601125e 0x2a3220ec5750ade 0x107e25e8e990a1a) (w 0x10ae18a82e30751 0x23f204dc0250135 0xe5a038c8cd00e2 0x32c06a801d1372)) (q (w 0x56c4664415882a 0x16c455443182c2 0x10d646688fd02ba 0x55c00e805b1151) (w 0x3dc065843502a6 0x327c0a780f11c1a 0xb0420a837a803b 0x3dc00e81170736))) (q (q (w 0x56c47e401d829e 0x38fc3bd405b90e6 0x56c2f789568583 0x34406a80cb00b6) (w 0x1c4479405b803a 0xb0402d890102c2 0x7406880d50196 0x72c020401d86f6)) (q (w 0x1c600188de80b7 0x13b20e5c1a309a5 0x27b21bdc4bd083e 0xc4c344158032) (w 0x15b42b983b4886b 0x70425d83988873 0xf320e0c5230302 0x7dc02043cd80d6)))) (q (q (q (w 0xf361e6804083ef 0x12bc340443d840a 0xc8e2b18322887f 0x1072071c57501c5) (w 0x17cc329441d8aca 0x9c630b8270888f 0x10ca17ec70305f9 0x20c19944338e26)) (q (w 0x9562b982548667 0x2e020ebc70303ad 0x1bfc1f7444b8e5a 0x1e0c8800687df) (w 0xf220c8c20504a1 0xba402e42518e26 0x2be38180ae80bb 0x6d20eec71503b9))) (q (q (w 0xc5431541b585ce 0x29e1e980a68793 0x9321e7c3cf0f69 0xb9c107424d8dfa) (w 0x23e37e808e841f 0xa8a141c6fd0505 0x54c19e42a3822e 0x8460418210867b)) (q (w 0x2992109c00f0425 0x1aac12743d385ce 0xeae38283aa849f 0xbfa1f8c70f07e1) (w 0xb8c20542ff85c6 0xcfe384833e8817 0x512171c2e306e9 0x1bc417c41458d4e))))))))) (q (q (q (q (q (q (q (q (w 0x56637e815885f3 0xb1a121c70d0485 0x9dc02042c78dd2 0x9e613c804084ef) (w 0x1020d2c1a50081 0x17fc020427f84fe 0x1156302804086eb 0x102140c2810081)) (q (w 0x1ac020427384e6 0x17e02f804080d7 0x1020e2c1c50081 0x78c02041ad835a) (w 0x7960f2804083c7 0x1020fac1f50081 0x18441ca404183f6 0xe5613f804083f7))) (q (q (w 0x268222bc06b0849 0x1c540b1445b801e 0x260402d881c88bb 0x11b63888db488d3) (w 0x11d638a8c6705b1 0x179223ec36d05f9 0x131c331820507b2 0x131c11b882307ba)) (q (w 0xf76140818487b3 0x26fc07b8a1301a2 0xfac71784c90082 0x1ac0fc447f872a) (w 0x120e2578d6e8903 0x7e46d081a51c1d 0x9e41398214890b 0x229442c83aa891b)))) (q (q (q (w 0xbde24582f68757 0x3ba245c3151d1d 0x2c270449f80d6 0x1ac19784268943) (w 0x12960e68c128947 0xb361ad87090599 0x12fe4ee828313bd 0x10f2270c0550879)) (q (w 0x138214ac0f7052a 0x604270c0f71a72 0x5d463544f59b32 0x13fe0d281f289fb) (w 0x13ba281c0d90991 0x2ec2a086b316ee 0xdb417e81590ece 0x290c57f88870fe6))) (q (q (w 0x1bf4373871f10f6 0x15470441598ca2 0x267432e89868a1b 0x133a287c2e905ca) (w 0x3647348517838e 0x1bc42a689890e36 0x11e46cd4535897a 0x6cc0fe84050cee)) (q (w 0xfa403589e308c6 0x19fc2f885f715ae 0x36423e898887d3 0xb9475644638176) (w 0x3642318989144a 0x18ca23cc6e70dfa 0x192450386d908aa 0x27a41f4847914fa))))) (q (q (q (q (w 0x101438b81330ec2 0x2384198812e88f3 0x1b1440d899f06de 0x193c12c85e50392) (w 0x320c39189eb0ed6 0xb941b687fb114e 0x1fcc2a088010a22 0x118c2768989144a)) (q (w 0x1924261803101b2 0x18424e80a9084a 0x24bc099876109d6 0x11e430084050e2e) (w 0x29f42078b02825f 0x315c23c812f08ca 0x4be4978717080a 0x386454685110e55))) (q (q (w 0xf8c33584f110e6 0x358438d892f07d6 0x9d43de4259897a 0x92a198c4c515b2) (w 0x1a241df8db30a56 0x92c34487bc8497 0xb844c4440f925e 0xc5457983f1069e)) (q (w 0x2a4c077814f15d6 0x1b94204804b009a 0xca2026c70113c2 0x2bac2f3812d0ce2) (w 0x75c3fa81bb133e 0x2d5a170c28d125e 0x267c18a8d290b62 0x1ad438f8ad707ae)))) (q (q (q (w 0x28a4414887b09c6 0x1fb43f88a2515aa 0x2ec065898905c2 0x42458b80b30a82) (w 0x106402683cd0826 0x1b9449783f5082e 0x2744380800f13c2 0xefc20780e713d6)) (q (w 0x133439981b10662 0x1b0432b89010a56 0x1ef413a86c90d8a 0x2bac096404d95b2) (w 0x1562170c303062a 0xca64f089e915ae 0x8cc5ab819d091d 0x18bc44387f30f5a))) (q (q (w 0x1c0437283ef0e3e 0xca423689e31526 0x2ec065898905c2 0x26cc05181090166) (w 0x69a084c9e113ca 0x27a40cc848d065e 0x24bc4f185271a42 0x6cc2f5432993c2)) (q (w 0x69a20bc455079b 0x53c575893d04be 0xcbc25980790256 0x27a40cc82e10946) (w 0x149c69082070216 0x212420b89e30652 0x2784372871f10fa 0x42443980570e02)))))) (q (q (q (q (q (w 0x1b2426683df009a 0x240413a86c10d8a 0x6c43de852b0cae 0x274407389eb0662) (w 0xefc0078ad9081e 0x17c41e68a9280af 0x134084887300ae 0x39c4f589d1001e)) (q (w 0x6c419883bf081e 0x1b1436086571202 0x13341ef82750d92 0x13656c87bd0a56) (w 0xb9457584e11311 0xefc198804d05d2 0x15e57580f6809b 0x32c21e407985d2))) (q (q (w 0xfc44c4810981aa 0x3dc079814f15da 0x33c064843c8217 0x15c03c810a8257) (w 0x3a7456b410b80d6 0x100478342078be2 0xa844f4815f065e 0xfac103871f10fa)) (q (w 0x15c18a810b0016 0x2784372806b00f2 0x27ac4e88701001e 0x2b64207843b01ce) (w 0x4a42c3400b809a 0x3dc20183eb0b4a 0x1ac19784a30852 0x134497849d098a)))) (q (q (q (w 0x4a4016404d8016 0x84c49080cb000e 0x1c5432382ef052e 0x1b742744007898a) (w 0x6dc0cc83df0576 0xc0c31184c5199a 0x61c2df402d8542 0x133426583df0dba)) (q (w 0xa84181802d0a32 0xb9c38f887d1092 0x2b5c31180071312 0x13144cf804d13d2) (w 0x1c044f5800b0106 0x1b9420789d101ce 0x1e00789e115b2 0x2e06c806b01e5))) (q (q (w 0x13ba016c35915e5 0x24bc54687bd0ae6 0xd64221404d896a 0x71c3f1846480af) (w 0x24bc091844b0776 0x1e64cf84bd0dea 0x18dc52b8533038d 0xc4c4f5899f0de2)) (q (w 0x42e25e83030642 0x1bc425e8e730a2d 0x1b543998d4a830f 0xb9c14441b78d86) (w 0x4ac079420785d2 0xa844f4832f0942 0xc6c1038ee310fa 0x3c03589eb13c2))))) (q (q (q (q (w 0x1c470876101ce 0x29044e8870b0ba2 0x3c54942079202 0x81e10385d10427) (w 0x3dc09f813d0e75 0x290407386c301e6 0x1cec36a8a4a8513 0x4fc067813d07b2)) (q (w 0x1d8407980f70192 0x17a2067c06b0e22 0x2ca09ec4090366 0x292c72383d90192) (w 0x179c51786d91a96 0x4f438887610e8a 0xe6c06740b38cc6 0x1ac52080e70512))) (q (q (w 0x81c4f189010736 0x26ec14b82d8819f 0x10412f8223126a 0x24fc4c481cd0902) (w 0x2744380806b02a6 0x1c4407389eb0636 0xa04697413f88aa 0x3dc2d281850276)) (q (w 0x197c00784c50a12 0x32c54b413b80d6 0x2a545178c8d08fe 0x10c4c481cd0786) (w 0x2b5c331813d0276 0x24bc3888455027e 0x1ac099839b11c2 0x274400789e10dca)))) (q (q (q (w 0x3274079413b81ce 0x1ac497813d8942 0x81e08a8646827f 0x32c38f887305d2) (w 0xa84079887d01aa 0x262409f832f13d2 0xc6c09d8a93127e 0x2744073870113d6)) (q (w 0x2784372806b11c2 0x71c4f5413b801e 0xb9c1ac8e2f064a 0x2c079898908ca) (w 0x1bfc0078a930d12 0x115a09fc06b13c6 0x350c202846507d6 0x238409d813f08aa))) (q (q (w 0x3c403281848277 0x4ec067406581e6 0x34ec78340cf800e 0x129402481e50196) (w 0x1ac3648449066a 0x794250404986fa 0x292c36e8e15094a 0x341a09dc37d00d6)) (q (w 0x3ca09fc0d500b6 0x4ec09f843d0196 0x1c7c17289890092 0x1b9c0cc811110fa) (w 0x1ac4e887010106 0x27a40078ad713c2 0x2622024c0e713d6 0xa84065887d03c2))))))) (q (q (q (q (q (q (w 0x21f2088c6e701e6 0xb94771813b8542 0x10842ee8bee83c3 0x1ec25b82030852) (w 0x6dc5438461184a 0x38bc1f5803502fa 0x204c09f843d01ee 0x4440f0898906fa)) (q (w 0x1c044f48ad70092 0x27ac190806b13a2 0x278404188e101ce 0x35e45ae4049801e) (w 0x193c4c48c3905ca 0xf1434d834f06fa 0x6e40dd822b045a 0x2a4c2508041034e))) (q (q (w 0x1e0c13f832f13c6 0x1ac4f0804907ae 0x1c4e88701001e 0x126067899f0106) (w 0x77c0c180d70099 0xf5c1be810d0702 0x101c0ef404d8f06 0xbd43de8ce315a2)) (q (w 0x15f423d834d0ada 0x1341e28b390456 0xcbc75f8041034e 0x1c4c041892f00d6) (w 0x1363c1827f07ae 0x132088c1e703bd 0x124067899f000e 0x16ac0d682d0809b)))) (q (q (q (w 0x2b5c0f0418386ea 0x2624381818313c2 0x3cc43989eb01b2 0x27a40858d3f030e) (w 0x20c00388e107e6 0x13402480cf133e 0x60e02484bd00d6 0x14cc03c81c705f1)) (q (w 0x1e625e872d0c6e 0x12f44c485030721 0x78461989e0830f 0x1e44f581870b9e) (w 0x1bfc2fb810b097a 0x27a4035818313c6 0x267c0418049009a 0x1c47089b3019e))) (q (q (w 0x1260318420800f 0x28a457f824f1769 0x1362fb887d10f6 0x1e615382a50569) (w 0x8bc44f84d90d7d 0x1ba439187051656 0x376415e40cf8b52 0x117a085c4c5099e)) (q (w 0x23842a089e30642 0x13f476d809913d6 0x1c4f689890a6a 0x12f44f4899f0106) (w 0x80204cc00f13c2 0x194412183fd0442 0x34c480418390e2 0x60c4f1812f14fa))))) (q (q (q (q (w 0x220c3f988491486 0x3b8c443887d10f6 0x20bc04c82e5051a 0x12f400784fb13c2) (w 0x135c37e808313ca 0x267c4f483e913da 0x1ac52f4099800e 0x61e48080d30307)) (q (w 0x129c31f83b90d3d 0x2a3407a867d04f6 0x26f421783791c1e 0x1c6c5c4801f0282) (w 0x7e1ff840501b2 0x5ac40082590999 0x267c04c801f07fe 0x36424f892f000e))) (q (q (w 0x7e06c871b1c32 0x366c06989270151 0x1c5c3008901087a 0x27b40978c57080a) (w 0x2644cf8083000e 0x9fc0d341418a1a 0x1842128d3b035b 0x143404c899f001a)) (q (w 0x184035818e80c3 0x6de197809880c3 0x6ec1658d790319 0xa34172827f0082) (w 0x3c4f0418d8106 0x1c4f686fd031a 0x267c00f89890132 0x1841fa814113c6)))) (q (q (q (w 0x61a030c06b036e 0x7c4c4806106da 0x3da00fc00713da 0x1c4f689c714ba) (w 0x274407389eb0106 0x186035899f003e 0x2b5c54981cd0729 0xa7424240998be2)) (q (w 0x9dc0d081b9042a 0x11540e6804103f2 0xaa403c82ec8283 0x33c311845f0ca2) (w 0x27a4197813c80f3 0x26cc0a089e300f2 0x27ac04189e5125e 0x24042aa89e101ce))) (q (q (w 0x26400389ed1026 0x3c03580611312 0x7e4cf801f13a2 0x24bc52785191f71) (w 0xc4f5831505d2 0x18600f800713da 0x10402382810581 0x2a4c02781cd1202)) (q (w 0xc5403085f115ae 0x1c4f6800313d6 0x2742030c01f05d2 0x10f2030c061172e) (w 0x3cc06580d5040e 0x832030c00f00c2 0x1e649787bd151a 0xb041e9812f03a9)))))) (q (q (q (q (q (w 0x34c2a084ad1202 0x29f468d83f30176 0x12cc25380790986 0x17c456b8a931ae2) (w 0x262400f800713da 0xd7a03cc00f00c2 0x2ec72682cd022a 0x3b8c44387f30992)) (q (w 0x1844c482e700f2 0x7c00789e10dfa 0x3ca03cc00713da 0x16d203cc07908ca) (w 0x9145c1862d061e 0xb2410e86bb0526 0x1fcc4248a29059a 0x221c43e84dd1006))) (q (q (w 0x1bf47718b4d123e 0x1c8c372835b05ce 0x6c428c84ca8133 0x6ec1e48a951ae6) (w 0xd6c16682c90516 0xc6c12d40cf898a 0x1fec45383a917e6 0x53c0678a250fe6)) (q (w 0xd6c07980f70176 0x2ec7a48898819f 0x53c2d880ef1a52 0xa3c347831516ae) (w 0x2a4c2fa865f019e 0x1c8c04c85f115ae 0x1e44e880e713d6 0xd6c00789e10dca)))) (q (q (q (w 0x26cc030898905ce 0x7c00389ed13ca 0x13142fd401f80d6 0x69c78481f880c3) (w 0xb74045804080f3 0x71410a408b85ae 0x280c4d3829d05ae 0x33e13c81a68133)) (q (w 0x23146d781d31915 0xd5c14680af074e 0x1fcc40182e90e02 0x8dc02040d58f5a) (w 0xa7c19a412f839a 0x9dc02f84fe827b 0x1b7414f823d087a 0x4fc0e686c90db6))) (q (q (w 0x9c5394187894a 0x80412440278052 0x1b6c22a85e68053 0x61c25281cd0ce2) (w 0x32c09e41878e22 0x22e04581f8827b 0x294c53f80930e71 0x1c142d48beb0ece)) (q (w 0x66c2db40938e46 0x2f640c6c6eb0c5e 0x6de375831f0c5e 0x11ec0e3c1a503ed) (w 0x17c47e5827f00be 0x11ec13f81c683a7 0x7ca0e3c05f065e 0x8ac0dc41d58332))))) (q (q (q (q (w 0x796007885683bf 0xf2c1e2816b0731 0x292c0c741e78676 0x8dc0e48b94841b) (w 0x15b40ec8a3c843b 0x48e091844b07ce 0xa520ecc29f08d1 0xdf40c08d99027a)) (q (w 0x8ae0c083ca8443 0x4400d80170879 0xd340e080890023 0x8ac780831d05e6) (w 0x20c0c082051616 0x18fc34f401784fe 0x15a4008401b8956 0x2c2478040898976))) (q (q (w 0x9fc11584f503ea 0x217c18e8089046e 0x148c21f41c18302 0x420fac5a30b42) (w 0x7d42b3822f8aba 0x17c21e423d92da 0x8b40d3424580aa 0xa7c12242298452)) (q (w 0x12541a081ca845b 0x9261388a048397 0x2af20f5c50103d5 0x5b42b5814d01a2) (w 0x9660ae8af2829b 0xd1a12dc0bb091d 0x3e245c6427182ee 0xc4c765805d0566)))) (q (q (q (w 0x33e0d180ce84f7 0x7ca144c0cd0879 0x2c72112c2d5044a 0x1c0c4c6429380d6) (w 0x3f1c3ce42958dfe 0xa7655788170616 0xf92152c623071d 0x8e41d480af0436)) (q (w 0x2ec40ad83591d0a 0x95456883b48437 0x101422a806b1b66 0x914246812e8473) (w 0x32346d080cb070e 0x198c11b81cd145e 0xc8c13c801a825f 0x179c369876f03ba))) (q (q (w 0x8dc3318711039a 0x324122401b8f02 0x72402041dd81ee 0x6420e4c23704e6) (w 0x20c4c041918482 0x95606c82c28483 0x2682139c30d1a19 0xb944c042798106)) (q (w 0xc4c49f42a985d2 0xad6373890b11d2 0x1c4c74c843906f5 0xc5415042bd840a) (w 0x26041c189950583 0x14546ce42c39326 0x10cc1da83e30e26 0x19ec26342c98d12)))))))) (q (q (q (q (q (q (w 0x11340638063156a 0x81425e85df0c32 0x2ad2031c3b507c6 0x1ac26484f31a7e) (w 0x42063c4bd01b2 0x9f434582cb8a52 0x238213ec7130b76 0x43455c42cd8546)) (q (w 0x43610282770342 0xa4c5b8838f11ad 0x16b40de41a1801e 0x18c0078ab50e66) (w 0xb22031c4c50bbe 0x6f600c82bd0f2e 0x27d417283ad1dc5 0x9de14a899513fe))) (q (q (w 0xe0c0d0833914a5 0x3c13b8295131a 0x13447141a1857a 0x21f4043832119fe) (w 0x9dc0d082e50e3e 0x19e412b81f30332 0x1b0c1dc81030c9e 0x38bc52580f70a32)) (q (w 0x1ac066843d0526 0x3a0427882c9001e 0xaf425e84ed07ea 0xa543738019003e) (w 0x1a240de810d044e 0x3b6c0078f330e26 0x6434482bd00c6 0x81425e871309da)))) (q (q (q (w 0x18e3fe8b7e809b 0x2a32026cd6d0099 0x21e102824b15b2 0x24344758985127d) (w 0x40e37389951356 0xba418a84310059 0x1b9c46c88d7119a 0x263449f8904805b)) (q (w 0x28a457f8741049e 0x2bcc43e887b069e 0x1b9c17484310e3e 0x43628e8321052a) (w 0x28a45608d0f091d 0x2d4443887d0fe6 0xb943c98ee3016e 0x26944d189a1051a))) (q (q (w 0xc8428e810d1302 0xa54373809f005a 0x267c1668900821b 0x436081810d1312) (w 0x9441c486950ef1 0x1e405481a50e66 0x2ad41f5805f0852 0xfd4043810d01ba)) (q (w 0x2edc74084ed0176 0x12f4389832f001e 0x2a6102804d04fa 0x4440e380cd1569) (w 0x282c1018bb709da 0x13425e87130152 0x352a054cd6d040a 0x21c265829b0952))))) (q (q (q (q (w 0x177c27685ad156a 0x9f425e8713001e 0x2a4043c205098a 0x15a054cd6d009a) (w 0x20cc63e80bb02b6 0x1c4c0078bb71f96 0x13413e81e5052a 0x15e10280a90426)) (q (w 0x3a0408881d30511 0x282c101800f176e 0x12f438980570736 0x21c10280a9009a) (w 0x3b6c6b68a41009a 0x48c17c404d8032 0x1cb42dd85390efe 0xe2a02bc205097a))) (q (q (w 0x3a6c46c4087898a 0x2a60ad81551356 0x81438980c70551 0x3a64063810281bb) (w 0x442bb871315b2 0x81402685730ada 0x15b456c80108207 0x21f2086c04d0ae6)) (q (w 0xb438f82a30586 0x1c4c11c80c7052a 0x374373804d0aee 0x2602016c2050e6e) (w 0x31c28e89a30b9e 0xb44d488d90472 0x40c08682050e26 0x3c799402d8162)))) (q (q (q (w 0xb601680dd8472 0xa54481898503c1 0x2b6406e81031a6a 0x3a6411c80c7001e) (w 0x1d840168d251216 0x15b400885770e26 0xb6102804d0ae6 0x31e197806b0cbd)) (q (w 0x3763fe85b10461 0xb2081c0c70021 0x15cc2b68011018e 0x139c024402d809a) (w 0x1ac0c784c91c5e 0x158c56c805707c6 0x1342b9856d0022 0xc545e1402d805a))) (q (q (w 0x23640aa88f88093 0x131422c40578862 0x15b400884bd005a 0x158c003804d0ae6) (w 0x5ac1964007809a 0x11dc105402d840a 0x29b2026c6170c26 0x17b401e410d839a)) (q (w 0x48e3a683a88223 0x24a0c7c17f1661 0x442049caff1486 0x141d5808d0296) (w 0x153c38286510b52 0x42002c5f31486 0x57a088c53b0a56 0x17c1f5843b07fe)))))) (q (q (q (q (w 0x249c008405f877e 0x57e2ca84288297 0x14da0d0c2050429 0x81464e41a5840a) (w 0x71e10283da837b 0x165a0e9c2051371 0x8145464203840a 0x85610283848417)) (q (w 0x3e7a092c2050249 0x8147db4231840a 0x92e10285868473 0x2ad2017c205005d) (w 0x81420f424f840a 0x846102821084a3 0x892097c205025d 0x8140a04225840a))) (q (q (w 0x95e102836a8283 0x26200dc2050035 0x8140c34099840a 0x5560aa8376830f) (w 0x1ac37884bd0419 0x2d405b8208840b 0xffc25140b7851a 0x2f43ce4209893a)) (q (w 0x14b4008420d8182 0x41e189810684ef 0x5ba13ec6c309a9 0x14c452d416f887e) (w 0x345c11482528513 0x4963968455024a 0xecc3678f8119ed 0x1cb452b82f91632)))) (q (q (q (w 0x6e462184c88453 0x91407641b983ce 0x6c42018f3681db 0x22a0f3c32f018e) (w 0x8dc0e682dd045a 0x36c076422d8e32 0x8e206dc0d102ca 0x8f2076c53d09ca)) (q (w 0x19bc03742398f0a 0x94e065824480df 0x436068810d0299 0x371a0a6c153008d) (w 0x3c4fa42a382d2 0xb260bf8dc6857b 0x5940eec1dd01e1 0x19a45bc89ba859b))) (w 0x2a444ff426384c6 0x1c603888ea85a3 0x28a43738c0b04e5 0x27390fa))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2072663),(2,320305351912980045539036358937456181776089499176452127),(3,2089175),(4,1148535560240545856),(5,1761463),(7,229),(8,14631420108),(9,1144053406526529648),(10,557139516642199178836859674678),(11,77380661429853471402107062),(12,1843415),(13,9408924972110761615446),(14,100609676443681),(15,1835104),(16,178125984538633),(19,1387146622072692741),(20,311992928795602617047980539934),(21,16912449588),(22,139104395731103),(23,16376406173),(25,6715263396914370191391),(27,40805157581136411987640359),(29,7261870192367526728186649626689543),(30,32039153918684608174850087),(32,127555161342088),(33,3210026233041367851037),(35,314474552120375782776435376159),(36,864776898751209525),(38,1720444883825246273),(39,1040432129907859521),(40,28317776302992558027903688022739890441053253287940),(41,9297978754047796494389),(42,1122439),(43,864778000343506977),(44,2352999694038547350184795199275037),(45,12282290311),(46,11363487112521276694548),(47,132505580839045),(48,1144049557564473396),(49,15348488242198546415648),(50,1008911880251736214),(51,2576168112700127735912759235444767),(52,9298154361448183603253),(53,137),(54,386578382959305066761281567924922548912145),(55,1148545463832141990),(56,117658214170652),(57,9335137992516650319958),(58,14093884491595489222703),(59,139103523487844),(60,8560325178182092259462),(63,16108003553),(64,14020088513050473963580),(65,1581108),(66,370272078236985594391291418254612587675654),(67,14430085172),(68,9445746398264686805151),(69,9076843019995104592008),(70,14093884494344469569567),(71,38388006945228841804013597),(72,968373985576665118),(73,4605276767710307142546524546651228236683886636),(75,4259929638372505564529667108835480893705797676),(76,140200014872726),(77,166648580919173126),(79,1491011),(80,8892344050210917433480),(82,762606125262424594248332877869),(83,32040039488516880866050069),(84,7932964710999793082399),(86,34897321296803696484846055595743661010020081106975),(87,11437260579666835972103),(88,67),(89,5172638443557316751251377610809500),(91,3456776133339973017135969551281424523480702982),(95,1139542662422175796),(98,589386673847065438610858665177499052711982),(99,1974477),(103,1085495065156059188),(106,71946818293842180115027956176467173423),(109,12282224797),(110,794795288027348263270214967333),(112,15089999660526313381934),(113,118211392823431),(115,139103255052384),(117,16175079617),(118,139100503122056),(124,115457101809206639527968799),(125,9335137992516649533505),(126,9372081014208897974367),(127,126035128934836854311002157),(128,1753254225954763819422961832527388271059811970501207703556),(129,16175022286),(130,17047404663),(131,792320012116377255477185519645),(132,12282159236),(133,114855701297610190945681460),(134,1148549861475803295),(135,16107044928),(136,14832746653),(137,93697912764113224678694965),(138,11074052148),(142,2576175538829464527169595507990557),(143,7708078258839841491549495354630173),(144,3837341632337058996253),(145,2576168112700127735913859015704608),(146,5192928284428424355194879908257928),(147,14429986975),(149,10671546500),(151,140203907670199),(154,19608019637851744244579809760379093014),(155,107598678058756989990314020),(156,86441664311034065799340054),(157,13909408043659810349116),(158,140200686051475),(159,140200686051463),(160,8523422688884007436341),(162,7221164290312465483973489165377604),(164,398652360241684115278189232176),(165,9076766471448373223574),(166,314474552120375782776435367965),(168,14161313844),(170,38388006895676051561898013),(172,4361032535711079418520640812392479),(175,9482671412710150275208),(177,17047003262),(183,1148541614668636317),(184,11363757329598631878676),(188,16980385985),(189,15436791927),(193,82469815058462),(195,140203236270263),(196,1148557009375518910),(197,1148550411231920335),(198,107599010100150317097590829),(199,15100723345),(200,8855477610604465414289),(201,139103053725792),(202,1080989267176636521),(203,940927521757194316084163289133),(207,1315079681447600132),(208,12483674284),(209,11611185204),(210,139100905914420),(211,127555161325704),(212,12617556020),(213,9076843046387410673871),(214,1085495066498465928),(215,2576175539735826751408600114266141),(216,14161658060),(217,15503515783),(218,1693410641274478647),(219,37783433336941040000999469),(220,348491351847921352731899656895316138115125),(222,1044935728998449284),(224,77380624486820230523789476),(225,9408911459111648346271),(226,12282355879),(227,116008275722372),(228,132506654728328),(229,139100503253044),(230,15503646887),(231,15235252276),(232,5192920853160968408155732638793927),(233,108314177495172),(234,96768164429861),(235,1396146124611698710),(236,58035191656069329460920374),(237,15503909047),(238,1310879),(239,1026924629963341877),(240,309520677302456290834404270133),(241,11208532105),(242,138553901154409),(243,132505312821383),(244,7424248318089935595931041951760422),(245,124825944829283296829202482),(246,500914421643819640010615308132436888911916),(247,38388006895667805359087654),(248,314472437127511361170209955878),(249,96768164659336),(250,140752589668512),(251,1044931881714614408),(252,127554490237064),(253,34894767858756870447681648983888226573354873077804),(254,1040449720550473860),(256,1769972931565568044),(257,97868213100596),(258,2072791),(259,12282011700),(260,16174997711),(261,119861197504711),(262,14647012062339440762884),(263,35063018201395003490820113),(264,14765449268),(265,126458870440032),(266,105015642783903),(269,435612939637224706073607491968412844204063),(270,1108018014988288175),(271,12953297046),(272,140202833617079),(274,7047507517102942773384),(275,16107708528),(276,2854842515467963988270695962997732502156877982),(277,1153045212618522800),(278,132506654793878),(279,1148541615004565708),(280,16979845277),(281,93694961019345754533568543),(282,123707272642614),(283,16175145191),(284,140202833617056),(286,140754602959008),(287,933445177628094913627862581301),(288,100059853537332),(289,8620969961438410917737639629439023),(290,1196169),(291,1843405),(292,1711506409751666741),(293,120955272724532),(294,38388006981259841067778104),(295,118210855846020),(296,16980304071),(297,12282159241),(298,1108003718585311284),(299,1107991623890296884),(300,2393611566754480984215659036778513),(301,421975226310574588566271519529744436707332),(302,14430101663),(305,633902378027490735708811419831),(308,111225344864161882049978385),(311,314474553079768619039928582175),(312,1843357),(313,1697964820047290421),(314,16376357021),(315,123709890969806),(316,125351036977204),(317,239480563348890739716254478440975937341570007578157062),(318,2056412),(319,16174817457),(320,16174686353),(321,38388006981259841067515960),(322,886400735498763035597200941135),(323,1108003718115483700),(324,1148550411231936669),(327,93394205601230858849075253),(328,16577232948),(329,1581213),(330,15436529783),(331,12282388532),(332,12550823988),(333,12013690932),(334,9683608108582169031626076238069427693309361438724),(336,15385147569556574478396),(337,1302673),(338,114852565058370488725053469),(340,105565330546741),(341,1612349146651205670),(345,93091014604860055328366597),(346,594258977182745921138593292341),(347,117653516066873),(348,12617809972),(349,1098981675118133300),(350,16912449636),(351,134152365310004),(352,126035128889807458127061045),(353,1032518163945944817475453894709),(355,604168540982433406965955395636),(356,1843345),(357,139103053660364),(358,1302685),(359,314471831225602389870454767636),(360,126458199507046),(361,9076843046387410665607),(363,104465886920854),(367,14093884498194169839678),(368,66496713050066817942790197),(369,292173496529775498564542390301),(375,12617965620),(376,130870721258093759498174490),(379,106389641527147772424486943),(382,1396149973036736534),(383,292173496603562474858977927190),(384,4340727844093414899406471864746016),(391,14020088513050675093573),(401,1148541615004549206),(402,309520676970239235681419517981),(403,547207885371119329798991085599),(405,140204712927451),(407,1974505),(409,116010758881332),(411,933445177628094913627862523957),(414,38387231988296573545340957),(415,945879886450947027661186392086),(417,139102583783488),(418,9076897068139576213556),(419,160),(420,9408920465212465315952),(424,999917328065093779),(430,1843393),(433,13873091080593506869304),(434,11419297443516211841670803009555875714000214024220),(435,111225344864161882050240529),(439,96716463925153882997776413),(440,38388006967746293205024828),(441,314474553079777633937241112607),(447,118210453299336),(449,12214632502),(456,968389377733460022),(459,15101100189),(466,968354193227153462),(472,7896071240446439505981),(475,12617777204),(478,279807395833728110513388732462),(480,38388006954214600514904086),(483,132504104517768),(484,1098976174002413629),(487,3911115110478942609412),(488,16980345047),(489,314465182133594509408584589334),(490,1148557007093506231),(494,72846045637914875695186076),(496,178125984538628),(499,139104328851662),(502,16980386007),(503,486445391383396408),(504,309511306356250648310832168991),(508,38388006967746293205008432),(509,124826276740054089982205983),(517,309520675531379683284700413984),(518,14362607702),(520,1148555906574942260),(521,1035945575865442438),(522,139652406165600),(525,123705862897680),(526,1004420928095117408),(529,1080951882170687620),(533,96718677547956825695363104),(534,123709756670111),(536,711654509541597217),(538,139102583701558),(539,314474553264303625318252920892),(542,9798992004),(543,15101280465),(544,314474553079777631738687561757),(546,8322375767),(547,13208377720165559361615),(548,134702926586022),(551,703177750449056501326776868884),(553,9224385467181551575197),(554,1908967),(555,15570878660),(557,12885721152),(558,135801968304254),(559,38388006967746293205286972),(565,933445177517486532621052477519),(567,131949717749847),(568,15503908999),(570,9445881514498905792678),(571,14093884496544365289527),(575,72846340848873748701446277),(576,15570616484),(577,8892375605650248097928),(581,11363757335096324431892),(583,421967749342159459622661977496996930535428),(584,111225344864159682825822285),(591,1310870),(592,1044961571749560453),(593,16174940358),(600,134156526477463),(607,5152356025789135599794852580524088),(610,2007092),(611,131951194325124),(612,1228933),(613,14765670452),(614,1802436),(617,1098981675453677620),(626,16979828869),(631,122060220711062),(634,15101075639),(635,14430011444),(642,134152365383732),(645,314471832996687984827935481873),(646,1761415),(647,963823102587248693),(649,15101075592),(656,262472305979671133941301526556),(658,76171329511625752029921332),(659,13134644792563942072388),(673,14093884494344469831742),(675,1144031963700273247),(676,14362787959),(687,15235055668),(711,1148522920622260288),(712,14093951028),(722,1098986623591301172),(726,15436906723),(729,118207835955252),(738,11946721332),(739,1099003665350574132),(740,87421308928054),(751,14429495348),(752,14765711412),(753,14094442994028134785086),(758,13577312602188096593959),(775,16577429556),(778,13134604256868827963428),(781,16979828788),(782,1711436585126035516),(783,12617924660),(792,14765154356),(798,12617670708),(801,14093884489946423025695),(802,15101288500),(803,12282265652),(811,140202430685341),(813,9298122895627641495638),(814,963876435411075158),(815,132506722082952),(816,13503584177088541343790),(819,6490935617352390370175289926287389),(822,21104029996757999467943174895263260718),(825,1153045214564942031),(833,4686035998006323879967),(834,100615448461398),(839,314474552784620701765276704800),(863,126035018231867610875183154),(891,1711436585125765173),(920,122060220711091),(922,314474552120375780576875241489),(931,37782916828106974120345656),(946,9408911456361728368806),(949,1720444884026638398),(954,1153061708313116862),(955,4685909879623765975069),(969,468407350286786580),(976,1751958533056086060),(978,1842030525603495980),(980,103670074928321627548999702),(982,3547445),(983,3137845),(984,3318031),(985,3547409),(988,3219733),(991,3547421),(994,3547423),(1002,1783483730447679532),(1003,1819512527466643500),(1004,2287643992259098345492),(1008,6247244621162348395399592877989894),(1012,28317776302989068784110057676141660974287203385348),(1017,3547447),(1018,93694961046367352297766943),(1024,9371954918371362455710),(1025,3547457),(1032,12728730841903350251586),(1033,106115154305160),(1043,38388006967746290789105719),(1049,1035953269224841246),(1052,963850593599782998),(1056,3514721),(1060,3416421),(1061,3449189),(1063,139654150996065),(1077,1080990365010173982),(1080,3481969),(1082,124826092412252981700476978),(1084,1148550411231420573),(1095,9224480056518695641235),(1096,96718751334932021088878623),(1101,77078319244940828349309135),(1102,38388006927208945669283871),(1110,14020097521897922011165),(1116,1873562323957645368),(1127,140203907621023),(1128,59489443474633438990124932787111059488),(1134,314471832664470946167356915743),(1143,314474553264218049226603929629),(1162,309521886338924824917369618461),(1167,4686036005155766779960),(1169,864791743903596608),(1177,8855446083207178076304),(1178,35667148894162008299274269),(1180,314471832664470948366917042207),(1182,292188911957334103418732937248),(1183,35062685984358542472372253),(1185,1148550411634614491),(1193,132506655137927),(1206,140752589529248),(1212,633901471333153050184327495884),(1217,11437373174605322559519),(1218,1134992872366907445),(1243,88521222651934),(1245,140200551833772),(1246,122060220588179),(1247,1085495068646211720),(1251,4686035992508094652447),(1255,1148541615004549255),(1292,123159665180736),(1293,123159665098806),(1295,1720444882952806462),(1298,3383607),(1299,14093884498192760234015),(1300,3416445),(1308,123708883902597),(1309,93694961032856553415680031),(1313,3383679),(1315,314474553190408551085539557407),(1316,83021986971678),(1317,16376283269),(1319,4686036001856426573880),(1321,108203214782563847118823494),(1324,2535603292888877994092713793224736),(1325,1148550411231936732),(1329,96718677764131257143500817),(1335,1148518522240098454),(1344,1108009217821139103),(1346,14093884498194169970750),(1347,1135030266232430748),(1352,139103657705574),(1357,2495028554745759047140019833929750),(1359,139103657238630),(1364,12987512183940916576288),(1365,1153060608666992819),(1367,262470492037476332793191841836),(1378,1026940575633997924),(1380,87421711614087),(1382,16980263069),(1386,3416373),(1387,1080989269927731296),(1388,1679517),(1389,127008694296791),(1395,963858837386477632),(1397,88521222914112),(1401,292188911957334104518513066016),(1406,123705595445384),(1407,3383655),(1422,12953297032),(1423,118207634505758),(1424,1144032512986611838),(1428,309521885637763895933809229853),(1438,93696436785893249061896230),(1440,314456417236916848212670988320),(1444,96718751479049957943935007),(1446,4686036001856560807992),(1451,93091568025198314727579684),(1454,93696104730989123407880230),(1456,11437553318590417379366),(1460,14020097521899197399100),(1461,314474552489270129104798400543),(1464,8855464076159572877366),(1466,2352920464969264934159934936055828),(1473,2576128491667288936085707345477676),(1484,9408947493956786569375),(1488,8117414157133750182035),(1495,10671595670),(1500,14020088513050473570349),(1504,96718234826099057001496593),(1509,14093884498192089227295),(1518,2150187988282608288812496662601734),(1525,314470321470415540720478142508),(1526,8855301951524280041616),(1529,14093884498192089145375),(1538,1310853),(1548,32040297616812779986280454),(1555,8855256897381701705751),(1557,9371810785588952809630),(1569,963870386419851397),(1573,141302345474184),(1576,1139537163991171100),(1580,1085494518890414216),(1583,1153045214430208095),(1590,1085494518889906311),(1591,9297978754048064987190),(1593,5152341173534926836467689682354326),(1595,9297978755151536250903),(1597,14429716639),(1598,1035953270835454006),(1602,11437553330685045284895),(1612,1144014365272825887),(1613,51512453065616208219943843966514274335),(1615,15100993695),(1619,1144046262049292393),(1620,1080989267109158966),(1621,1135039062794535017),(1622,131956831232101),(1625,16913301621),(1626,17047535735),(1646,15101255839),(1654,16980263117),(1660,123709958094993),(1662,633902075796053850299794063534),(1669,14020097521898996146236),(1672,127557308579973),(1678,2393485283571957786742675004956694),(1681,14020088509750529499195),(1684,14020088513050138124341),(1693,108312969494662),(1694,96718677547955176494858271),(1696,38388006967746293205024816),(1697,15503909014),(1698,1310743),(1699,107599010140684363212816420),(1701,9298258014618626179228),(1706,123705863176220),(1709,981902380337037398),(1710,113945944395045975534002214),(1712,118211594346631),(1717,8892402622299001897102),(1718,15503966423),(1719,1044962121573073032),(1721,2576175539735826751410799204818976),(1726,9076883579334148350118),(1728,8228216242957416915008),(1740,15101075589),(1744,1040435979809603750),(1755,108203030288100962167349295),(1761,93091014645394101443641389),(1766,1035950524204638342),(1769,123705862881296),(1771,1144040764491153513),(1782,14429905031),(1788,123707340349576),(1793,115457101755155197662339103),(1794,93696769065980654686494770),(1798,1310855),(1803,14093884498192559169598),(1808,292188005262969388596950442001),(1812,107598678099293235598630948),(1815,1802373),(1822,1108018014988288207),(1827,16376357019),(1829,4353940567533753491512),(1830,11437553318590417379350),(1833,1148545463832297679),(1841,11806488200064943972400),(1844,1108003719927685270),(1846,10671538321),(1852,7748791630851748451635522859499567),(1858,96717644530285399425548319),(1866,14020088513049064284205),(1869,16980304029),(1872,63473212966837899587181743815665393708),(1883,1013430876330262687),(1892,1044962121103302792),(1893,96717644530288698296041501),(1905,1693418338057494584),(1910,1400684363083743288),(1912,15100797078),(1932,96718234970215894479208465),(1941,9445818463007429484711),(1943,1148557009308385505),(1945,131956832239721),(1965,1080989265364328476),(1973,16979828883),(1974,140200014823583),(1992,1098986073970106534),(2002,127557309071505),(2016,7896026205551691227270),(2020,1044962121035686024),(2021,1035953271506542656),(2022,1080990364875956252),(2025,1080989267780247616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2719865 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175a0bcc1791339 0xb6201ec5d5007a 0x5e44ee42d5838a 0xbb60018a1082f3) (w 0x265a004c00913bd 0x2752179c987000e 0x277217aca01000e 0x243a17cca11000e)) (q (w 0x2672185c8ff000e 0x27b2186c9ad000e 0x282218ec9d1000e 0x265218fc9d7000e) (w 0x2947314329886a 0x29618882e90dce 0x122c5ab80af0135 0x1b9c1ad8e4d023e))) (q (q (w 0x6da08fc31505d2 0x14e416541b78b52 0x27fc54f88e48597 0xcb62d786be8623) (w 0xcc655783bd06cd 0x21f4373832d055d 0x2742196c8870f5a 0x3a6c476417982f2)) (q (w 0x10fc6b7433593be 0x274a19dcadb0673 0x261a1a0c9f7000e 0x283a009c99d0026) (w 0x7a1a6c9db000e 0x19bc0e143578032 0x195c0b741c39ca6 0xd7e22289d682df)))) (q (q (q (w 0x25c3b586b30509 0x25e1ad804d08ee 0xc8a142c0070829 0x1df421f859d048e) (w 0xc0c989df0656 0x222073c28501ce 0x237a044c1f512da 0x420c9c8ed000e)) (q (w 0x3a520fac1c30cae 0x4207fca2901fe 0x3adc13e81b108a6 0x23a13ec531048e) (w 0x9f2191c6230bf2 0x242c474816782ce 0xa240c5822e84fb 0x91c2988167121e))) (q (q (w 0x442918a5a8317 0x23b4466889b0ad6 0x9f4197800f0316 0x148c13b418b848e) (w 0x21ec1aa809284ef 0xc040db851b0a3e 0x1b9c2fa8a4f0e3e 0x24e39186fd062a)) (q (w 0x3c52d889b04ed 0x59c47141b7865e 0x8343ea42779206 0x38c1a8843c841b) (w 0xb2c1f5820b0aea 0x12f41e884d10a52 0xfac21e40e38de2 0xcbc12289bf18da))))) (q (q (q (q (w 0x9f628f844e8417 0x276c3428d7d08fd 0x1c6403581db0116 0xcae2f88289839a) (w 0xd464f1801913a9 0x76c4e9432b8656 0xd9e2fc867f1e66 0x19fc1b3807f003d)) (q (w 0x347405c407f8656 0x67405d8a490f72 0xabc15880ef105e 0x1a3c147814f09f6) (w 0x444a189df06b6 0xfac20080a3062a 0x3164105828d133a 0x261c2a480eb137e))) (q (q (w 0x17c4373801f13a6 0x28e063806b00fe 0x7f420e88011c5d 0x11c46b684830412) (w 0x28a05cc06b000e 0x7c03989dd0a1e 0x1fc2f880c70172 0x277407d817880ff)) (q (w 0x644f440a3803e 0x28203fc07f13b6 0x1fc1a840a18502 0x1ac19d407f801e) (w 0x19fc2f88ad713a6 0x126c21340b98bf2 0x351472640ef8802 0x1fc00780b881f7)))) (q (q (q (w 0x3341228b1c8173 0x3c4f7432b81e2 0x1fe05c807f0bf2 0x237c4ef833d11fd) (w 0x1ac138801b1bf2 0x40a00dc0eb133a 0x1c7c19b89df1286 0x267400d89870a92)) (q (w 0x1b9c03580eb01de 0x276c4ea82370162 0x8ac0ef81c08037 0x2e613f878d1b32) (w 0x143c4ed801b0145 0x17200dc07f003e 0x1eb4058833d016e 0x1fcc1ad80af051a))) (q (q (w 0x1b9c174871f110e 0x28e12f814880bb 0x3be03584550671 0x241200dc0190035) (w 0xd3c1b082db1502 0x962081c71b01b2 0x40c11f83110626 0x2c406c818f1186)) (q (w 0x32d437382e90e3e 0x1741884103800e 0x28a4081898d023e 0x221c43e87f30f5a) (w 0x1fc37382e90e3e 0x1c65a82f513f2 0x6e00d801e8207 0x188c694835d1339)))))) (q (q (q (q (q (w 0x327c47f41498e46 0x3014342418f867a 0x63c46f817701e2 0x21f4514814902f2) (w 0x274c37386fd0e3e 0x3ea0c7c01f0a1e 0x261c02e88df02ee 0x28a40a48179031e)) (q (w 0x1c7c443887d0fe6 0x143c00f86e70dfa 0x298c45e40fb93a6 0xf7c1cb82c911be) (w 0xb0418a87fd0e8e 0x3cbc4ee41498c46 0x274c287867f0292 0x3ee00f80fb13be))) (q (q (w 0x1fc07d8ae70819 0x2b6c077401b8036 0x3be00d810300ff 0xdb428d82f103f5) (w 0x240c3a0811b0c52 0xc8c1908171011e 0x290c44387ad0162 0x28a43918bb910f6)) (q (w 0x1bf4373871f10fa 0x1fc00d40fb851a 0x35c6cc843c80ff 0x268c0c080f1019a) (w 0x6e00d80ef00fe 0x6046cc8b2101e1 0x3c00d801e80ff 0x3be0e9822c8037)))) (q (q (q (w 0x25402380a10065 0x874077842d11ee 0x148c26786c10d8a 0x100400684c10022) (w 0x3164063820b137e 0xba40358953095e 0x6c00f8315046e 0x8b4065820a801b)) (q (w 0x7c00689950067 0x11a006c01b0006 0xc54463890b02ae 0x264c50682c9193e) (w 0x6c00f8003001a 0xcc00f400d85d2 0x3bc05c898081df 0x26a2077c761003e))) (q (q (w 0x7c077899309ea 0x354062400d801a 0x241c2d88d291132 0xc5405886e71206) (w 0x82c064849e81ab 0x2d5c06a80c982da 0xc544e3828f0e3e 0x2c43738723066e)) (q (w 0xb9400d801f0e02 0x229c50f40ef86b6 0x39343d484e30fe6 0xfd40648c7701fa) (w 0x1c0426b806b18b2 0xc17282c50ec2 0x6c00f80ef06b6 0x3ac06488f881df))))) (q (q (q (q (w 0x3bc05c89ab138e 0xc0068761003e 0x1e4404440b98036 0x5b43b0839b01df) (w 0x271c485810f01fb 0x7c00180b9141a 0x1cd2006c00d0036 0x327c460890304d6)) (q (w 0x19fc65485f90592 0x327c48140b985d2 0x8fc3118b7106c2 0xc5405c871f0506) (w 0x7c38080b10dce 0x2e6174867f0036 0x327c464850b1219 0x2e465589950592))) (q (q (w 0x7c001867f0dce 0x2d5a05cc2e90036 0x3f4147871f01aa 0x1c8c4e38337062a) (w 0x7c38080b10dce 0xd6c174801b0006 0x15040b685a281ab 0x17b403a890d0912)) (q (w 0x290c1fd887116c2 0x21ec44187f3018a 0x27d4222871f110e 0x2e41ad80d51956) (w 0x1b9c1cd82e90f22 0x19fc3b087010162 0x2e600d801f0006 0x31627a8c9f11f1)))) (q (q (q (w 0x366406ac5c901e1 0x3144c088f70302 0xfac2248f9081fb 0x104111892317da) (w 0x13d416484810116 0x11540358719039a 0x40c28989808207 0x46e33f801f00d6)) (q (w 0x5b433f876101dd 0x3664211818281df 0xc33f816d01de 0x3be05c801b003e) (w 0x7c077835d11f1 0x32ac77640ef8172 0xb9407789c7190a 0x1b9c00180b90236))) (q (q (w 0x3433f801b0e02 0x12bc0638978801b 0xcc4cb87810cc6 0x9140fc4033846e) (w 0x4bc11681630196 0x6f205cc237039a 0x1ac03784811472 0x32e0e685f1032a)) (q (w 0xa7c157824503a9 0xd3c3d682d90516 0x24f4579888704be 0x231c0ab80cb0e3e) (w 0x73408682c91216 0x28344c98711062a 0xba43738033141e 0x232c04a80a08067))))))) (q (q (q (q (q (q (w 0x1b043628157043a 0xbb448784cf07e2 0x440d889430a46 0x254c62c80c70802) (w 0xcc06482e900d6 0x7c00680030e02 0xfac0af40958036 0x4ac07a40a19c5e)) (q (w 0x3260b680890142 0x33e2077c06b003e 0x14c456c88c70692 0x34741f88f5b02ae) (w 0x17c40778c271216 0xcc14682c505d2 0x283418a8a0f0e02 0x7c0068003012a))) (q (q (w 0x115407740f58036 0x1fcc64d890b01df 0x25407a871f110e 0x1c043738033058a) (w 0x6c00f800d0006 0xb0445c403385d2 0x1b9c194898b1952 0x19fc174870109ae)) (q (w 0x32e0658ca6812b 0x3dc02089850145 0x1b9c035845504e2 0x1c0406581cd05d2) (w 0x322051c67f0006 0x8ba064c06b0be2 0x2b644608cf91f92 0xfc47ad81570a62)))) (q (q (q (w 0x1ac06489030086 0x17c465585f9194e 0x25433f82e90006 0xb0448640438146) (w 0x1fcc3fa80ef1206 0x10c38f888710fa 0xcc0518095051a 0xc38086e705d2)) (q (w 0xce00d801f001a 0x26044cb8785002d 0xcc00181030172 0x5e00d801f001a) (w 0x265c021c1810471 0x7c00680171302 0x250c00840178066 0x316406389ad0802))) (q (q (w 0x3f4a051c06b01d6 0xb82064cca70086 0xb3410f8e0d1f82 0x60419088ed0a62) (w 0x283c17689ad03c2 0xb1438084d713ee 0x3a2065c01f0192 0x2ac0eb8369006e)) (q (w 0x23e409680bb1476 0x35540b7853115fa 0x1bdc18183210092 0x26ac31181e1032e) (w 0xc26b89a1134a 0x1eb43f982c5003e 0x1c7c43e8a29110e 0xb9400d87010dce))))) (q (q (q (q (w 0x7c087804300d6 0x5c05180c90196 0x6c00f800d0066 0x6cc02585ea801b) (w 0x36007800c802f 0x109c13189cf0825 0xcbc0638781036e 0x24f2019c06b095e)) (q (w 0xcc4fe8f3304d6 0x23940a7814d1402 0x9c407b88c3120a 0x1c0437382c9193e) (w 0xc54174801f1522 0x6c26b800d05a2 0x4ac24f403780d6 0x271c48280a382da))) (q (q (w 0x2ae4c684d705a2 0x28040db89cf1b99 0x31c21384a10156 0x3454884af065e) (w 0x1ac00d801f09ae 0x27f479981e08157 0x1c0401b898d0156 0x6c26b82d1062a)) (q (w 0xde007800d13de 0x24144e382391401 0x13d424f898d0256 0xdc4d181811b32) (w 0x135c00f800d05a2 0x13c47f400d8036 0x2446a14037930e 0x18a01bc03703b6)))) (q (q (q (w 0xa2402085f90582 0x56c1a082f3039a 0xba418a80370d06 0x23fa01bc45500d6) (w 0x53c12f80d111ba 0x3dc020808b0bf2 0x274c38c81cd0512 0x1ac17486e7130e)) (q (w 0xfac0fe404f88aa 0x1ac202847108ae 0xf9c717406388aa 0x277c045806f0d0a) (w 0x13c38c81cd0172 0xdc031898713ba 0x34007806b08aa 0x59406a40378ba2))) (q (q (w 0x3427c8036809f 0x13e400640378ba2 0x32045c5d100df 0x24638182e90436) (w 0x1b9c157809b0561 0x16c42c284368137 0x39b445e40ab8d1e 0x17e4524893504d6)) (q (w 0x624165834d1c5e 0x274c4ef87030386 0x2da05cc133001e 0x2dd43fd8a25015e) (w 0x4cc05c834f1d96 0xa3417480b10dce 0x2e618981610e06 0xd340fb83dd093d)))))) (q (q (q (q (q (w 0x17e40dd80bb0332 0x24fc1718d1d00b2 0xc4c05c830b06b2 0x342c086e7022e) (w 0xa34174839b0ba2 0x115403580370e06 0x2e6031800f13a6 0x2b3436c8e530361)) (q (w 0x115405c819315b2 0x78205cc06313be 0x2e6400840c98bf2 0x6ec205834f0386) (w 0xdc38185810166 0x198c063871108aa 0x17440068161022e 0x24fc06e80588167))) (q (q (w 0x2cc185835906de 0x174400686e70a3a 0xd344ef828d05d2 0x277418a87030192) (w 0x18c00789d30172 0x10046b54059806e 0x127c6ad8143028e 0x198c0fa81650cae)) (q (w 0x56c1ac83648167 0x1640c980b30616 0xc54064834d018e 0x277c4e980b913ba) (w 0xba42e8800d0dce 0x3c01b8703051a 0x3427c845500c6 0x289405b40598ba2)))) (q (q (q (w 0x2d0416787fb0072 0xc4c3bb810705fe 0xba405886e702c2 0xe61ad8703051a) (w 0x6c40e381ab05a5 0x3dac27286cf0db2 0x27740388ad9159a 0xabc055871e8167)) (q (w 0x2cc18a823f051e 0x2c437389d30072 0xa3417485d1001a 0x1154031800f0e06) (w 0x13e401b805906b6 0x103201bc5d1001a 0x49202cc1750656 0x322055c6f10efe))) (q (q (w 0x19fc05582f90642 0x1ac1a089df0012 0x1640c9800f00c6 0x2ae3818037061a) (w 0x2aa059c163034d 0x2ae2e8800d09f2 0xc340c381db13bd 0xdc055808b05e6)) (q (w 0xdc031899c8157 0x6b411340b78116 0x237c59483230332 0x1ac22a89d3163a) (w 0x1c8c05b800f00c6 0x22c05585d1001a 0x69a05cc28d05ca 0x9fc3c4802d0372))))) (q (q (q (q (w 0x3560b580f6805b 0x2bc6ae865917b9 0xdb4321808d015a 0x290c06a88ff0a8e) (w 0x21f443d87f31092 0x89c2fc871f110e 0x274c4eb89dd005a 0x3c031806b08aa)) (q (w 0xb1417280b9016e 0x174400680b10dce 0x22c05586fd0ec2 0x26740ed8980805b) (w 0x1ac0a089868157 0xb4055800f00c6 0x52a016c0370116 0x131a01bc0d304ba))) (q (q (w 0x21e401882451592 0x26140988ba1099a 0xc60b6830300d2 0xbf41f582730051) (w 0x26dc24f80bb0256 0xa644387f311f2 0x233c02480c91351 0x26b44d288f90052)) (q (w 0x36dc4d4402988b6 0x26b447c8029119e 0x21240c6887b15fe 0xb94373871f10fa) (w 0x26a2014c45b0b52 0xe5c3c083df0a4e 0x116c6aa88d9047a 0xacc05a848e80c7)))) (q (q (q (w 0x8cc061806302e2 0x1eb4424818d0052 0x16a4443887d0fe6 0x26b47e5845b0e3e) (w 0xb9405886e7134a 0x9da014c00f051a 0x18e007818b0542 0x127c07f8d2304b5)) (q (w 0x2c4373814f0242 0x1e4c05a8a2905ca 0x8640284069862a 0x2d4034893d0856) (w 0x2d5c124802500c6 0x1fcc3d68a291306 0x1e4c443887d1006 0xb9405886e70e3e))) (q (q (w 0x1bc0148315051a 0x2b12014c02d0006 0x6dc063889b0aba 0x17c46eb85f51e66) (w 0x5ec27c801f0052 0xc037800f005a 0x2d402882fc8053 0x23ac3c980bb0566)) (q (w 0x5b40b78031093e 0x370c48684f9003e 0x221c3f987ad1306 0x26ac50882bd0e3e) (w 0x1bc01481e506be 0xb40bd80b10dce 0xa6001828d05ca 0x60407582390195)))))))) (q (q (q (q (q (q (q (w 0xa41cd800f003e 0x292424f402989f2 0xebc1d3814f06b2 0x12840dd81f704be) (w 0x664012832f0fd2 0xb042458b57069a 0x275c03580b1062a 0x1fcc01d880310fa)) (q (w 0x370c43d8aff0b52 0x221c3d6828d133a 0x3c1a085f50e3e 0x5ec373802905ea) (w 0x9ea012c2e5005a 0xb941468dc30162 0xc0418181448063 0xf7c0ad835910ea))) (q (q (w 0x2b3426688ff0972 0xc4038853d0462 0x944ee80e70de2 0x1eb440189d7133a) (w 0x1fcc01d887d1092 0x21ec57f85a9110e 0x3c1a085f50e3e 0xa340bd82e50dce)) (q (w 0x96016802905ea 0x97c1a7811303e5 0x189432786910eea 0x15042a2829d0922) (w 0x8a428c858905ee 0xa944ee86f10efe 0x22f40cc819b092e 0x6040be82b30fc2)))) (q (q (q (w 0x36dc47f814f15ce 0x35420688df0cfe 0x941cd80590012 0x2bfc42088710076) (w 0x220c3f987ad1452 0x221c43e887b110a 0xd042fa85a90e3e 0xa44ef89d705ea)) (q (w 0xb94146800f00d6 0xb40bd80b10dce 0x3dc129849e804b 0x29bc26481d88053) (w 0x1464c080d11eda 0x166373813b0e3d 0x2abc49182170131 0x1c9428c851f1c5e))) (q (q (w 0x2c404086f70c3a 0x18e22d8623134a 0x1b413e81eb079d 0x38a415382ad033a) (w 0x224c3df884b0a4e 0x19540318899111a 0x2c4373844714a6 0x53c4d185a9134a)) (q (w 0x2bac02480590c46 0x116c03580f709f2 0x26ac016800f1f96 0x4e40f640698006) (w 0x1874031872503fe 0x268c05880810dee 0x53c016800f1f96 0x116c311806b01ee))))) (q (q (q (q (w 0x9f439283ce80c7 0xa9c156819d10ea 0x1efc42585271c52 0x18c44c888d1126) (w 0x1a426f84d909b6 0x1f04429886d088e 0x22dc31180590542 0xb246aa80491352)) (q (w 0x13e400f8aeb0066 0x16a40a7805111f2 0x26ac7e5845b01ee 0x268c4d289ad1302) (w 0x94016817b0dce 0x146035800f0006 0x12bc4e78dcd084d 0x31c27c801f036e))) (q (q (w 0x265c04a8993065e 0x3c0018025005a 0x23a202cc05100d6 0x374c476826b0066) (w 0xcc059406384e2 0x1d92034c06b065e 0x17640dd84750b26 0x193c434866107ee)) (q (w 0x9942d4803d0f4a 0x231c4f98a0f1a7a 0x199a036c14f1216 0x18c034806d0582) (w 0x200c5148aff0492 0x21ec1a7823b04be 0x2bcc49e888710fa 0xc01286e70e3e)))) (q (q (q (w 0x53c18a82e9001e 0x327c164800d0052 0x5ec02884f9003e 0x3cca031c059005a) (w 0x7c0318dd70066 0xc016805909f2 0x6f40794033801e 0x18e03580598942)) (q (w 0xb244758e211191 0x283427c801f04e2 0xa40a78063065e 0x14401981e50652) (w 0xc012802d02f6 0x265c0218a1a8067 0x14627c801e8087 0x94021806989ea))) (q (q (w 0x2aa43bc40338066 0x38bc32786870a32 0x1941a98685007a 0xd3c45e816911fe) (w 0x24d4765826b04ce 0x160407688df0626 0x23444ee80e70e5a 0x200c1608aff1082)) (q (w 0x221c43e887b110a 0x53c2d4871f069a 0xa41a085f1065e 0xba4007806b00c6) (w 0x275c0bd86e7133a 0x277c38a802d05ea 0xf60128033130e 0x10e20989330841)))))) (q (q (q (q (q (w 0x5f402183d5150d 0x2c741f58e2f0052 0x2441c82450cfe 0xe6c09f8221027a) (w 0xcc4ef8987007a 0x1482012c02d004a 0x11442a985510242 0x293c5a68af30c22)) (q (w 0xc5405886e70506 0xcbc050403386b6 0x127c044812b0f22 0x1d8401988f902da) (w 0x13e4154806b0006 0x12840514033938e 0x271c01985f11066 0x3c27c801f00d6))) (q (q (w 0xce016817b004a 0x23dc0b6842d0029 0x21ec28c8a431796 0x1c7c52780c7095e) (w 0x25463e83151326 0x13e400f80331302 0xb40bd86e70552 0x233200ac00f004a)) (q (w 0xce17289c701f6 0x3f41c1805306e5 0x3ac79982270066 0x2c7427c800d003e) (w 0xb400a839b01aa 0x1ac0078003004a 0x2ec778801e802b 0x24344d58e4d09f2)))) (q (q (q (w 0x1c7c44387f3190a 0xc19486e705ca 0x1fcc642890d01aa 0xca4172871f110e) (w 0x1b9c035801503ca 0xc012802d02f6 0xce1978058802b 0x116c2aa845f1352)) (q (w 0x124006806b018a 0x9427c801f04e2 0x3a8201ec015005a 0x18b428d8b831486) (w 0x984132835510f6 0x2bcc38f8283149e 0x1c8c05886e7127a 0x22ac481883305d2))) (q (q (w 0xba40238907119a 0xb2464f8049007a 0x13e4006801f04e2 0x5ec0078029029e) (w 0x1a400a8025005a 0xcf4486400d802a 0x7c1388c9f11d6 0x944d582e909f2)) (q (w 0xb400681e5002a 0x3600a80690006 0x18b41968473014d 0xa0c3c98b4d123e) (w 0x3c4e985f50e3e 0x275c373828d06b6 0x5618a82e90e46 0x24e447f80db11bd))))) (q (q (q (q (w 0x274c0a785f50126 0x544c3800f0052 0x2c437382e9062a 0x27544eb802502f6) (w 0xcb200ac02d001a 0x155c3c9862d014e 0xc84047871f113a 0x35446f85f511fe)) (q (w 0x3c0358b1d13a6 0x5ec37382e5051a 0x1c8c01689d513ae 0x3400a899d004a) (w 0x110401989da807b 0x2c7440988df0a8e 0xf44c3865d00d6 0x943b08015133a))) (q (q (w 0x56016800d13aa 0x10f46ad849d03cd 0x3dac566827513b6 0x1c432884e515b2) (w 0x5ec02e80a5012e 0x1eb440185f50de2 0x221c3f9824315fe 0x94146887b1486)) (q (w 0x274c1b1888313aa 0x544ee82e5001e 0x832019c02d001a 0xacc046833f0336) (w 0x237c47f85470fc2 0x26740bc8b1d01aa 0x290c121803b0066 0x220c3f987ad15fe)))) (q (q (q (w 0x16a41b1888710f6 0x3c03589d30bea 0x5ec05882e5051a 0x27544eb80250ec2) (w 0x3400a89dd005a 0x23fc06880f28067 0x237c01282e9067a 0xca403589dd01da)) (q (w 0x274c2fa80150066 0xb400689d5001e 0x21244388004807b 0x20f441d883f1082) (w 0x1a1471785190b12 0x151c45e849701e6 0x4c409817d11fe 0x53c01e899d02f2))) (q (q (w 0x3c035802913a6 0x544ee80330652 0x1d8400689d713aa 0x1601686e7004a) (w 0xec17c80310669 0x3c1a085a90582 0x282426b884f069a 0xc341428007051a)) (q (w 0x21f426b8a0105e6 0x221c3d687f31006 0x1b9c38f887b15fe 0xb40038cb50552) (w 0x944277400d800a 0x2ebc47540139b02 0x2ec26b805d121a 0x1c7c44387f31c9a))))))) (q (q (q (q (q (q (w 0x1c65a82a90dce 0x56006802d000a 0x236447c89b718f5 0x21f451488ad144e) (w 0x964c0887b1486 0x33b447c8b1f0025 0x4e25e86f11496 0x153c046820d067d)) (q (w 0xacc3f0819b0026 0x944d58e9b11b2 0xa3412185a90076 0x268c4d2898108b6) (w 0x1eb43f988830162 0x21ec5218aff110e 0x32d415486e70e3e 0x340168005000e))) (q (q (w 0x23dc02f804e8027 0x22b434182c311ae 0x1eb43f98737023e 0x13443e8a29110e) (w 0x1c7c43d8a430026 0x1c65a82a90dce 0x1426b800d005a 0x33b407188cc804b)) (q (w 0x9425e80151d36 0x3400984d700ba 0x140168007196a 0xad431a88e2802b) (w 0xaf43788e9b0eba 0x162428c845107de 0x9c3ef826d0926 0x90c0808beb0402)))) (q (q (q (w 0x3a142a78643017a 0x4cc054809102b2 0x178c1818305002a 0x2bc2a180bb0136) (w 0xd6c02e80a51c9a 0x200c44180b1051a 0x221c3d687c50fe6 0x4c02688851082)) (q (w 0x1b9c38f887b1486 0xb40038cb50552 0x9400284d7001a 0x1ddc07188f6802b) (w 0x265474d8ced11ae 0x12f40098025002a 0x141ab800d000a 0x3c56688e2801b))) (q (q (w 0x1401684bd03ca 0x31444ff40138bea 0x135c01c8012802b 0xb401c8015000a) (w 0x56006800509ae 0x54012c3570009 0x9e0078c7c802b 0x5600a802d001a)) (q (w 0xa64d185f508b5 0x560068015005a 0xf0454287af0135 0xa3418a81bf0ba6) (w 0x34c5d7403186b6 0xe4018890511ca 0x32d426b81ef0d06 0xaa40168005000e))))) (q (q (q (q (w 0x9c0128015001a 0xb4014800d005a 0x3c6eb4015801a 0x1c016800d002a) (w 0x6ec1e3400d800a 0xdb40ac8b5d021e 0x1c7c44387f30736 0x1c65a82e50dce)) (q (w 0x560358005005a 0x2434012c2050009 0x14035837f002a 0xa601289fe804f) (w 0x9e006802d004e 0x2ec09a81190025 0x3dc0798b57029e 0x2d743ec87ed15aa))) (q (q (w 0x1040d381bb0332 0x1b9c2fb810f04fe 0xe6c0168007196a 0x142f8828d05ca) (w 0xa42a7836d00d6 0x3cac0204013805a 0x18d413f878919fa 0x4c486883310d6)) (q (w 0x1c016806b06fe 0x3401385f1000a 0x49c14988cc8027 0x28a452188ad144e) (w 0x9e002887d10f6 0x23bc020827f1f99 0xdb45b5854f0376 0x1b9c38f85f1051a)))) (q (q (q (w 0x32d417280270526 0xa60168005000e 0xdfc014800f1065 0x9c373871f00d6) (w 0x140038cb505ca 0x4e0068013005a 0xbe419782a50699 0x940b180790682)) (q (w 0xa4c0c9850d001e 0x4c00684d700d6 0x1b9c38f887d1452 0x140038cb505ca) (w 0x213c1a64025805a 0x4c50080250bee 0x1400384d7005a 0xdfc00c89008027))) (q (q (w 0x135c00d806b002a 0x3ac1094015800a 0x6c2fb810f005a 0x541cd800509ae) (w 0x5403f831c802b 0x1400384d70026 0x292c1c84013801a 0x4c03584bd0de2)) (q (w 0x34441c84015800a 0x11044c984bd065e 0x23dc0aa854f0912 0x1ac149837f11ae) (w 0x140038997001a 0x544ca802d131a 0x3341d240158026 0x6042868d99093e)))))) (q (q (q (q (q (w 0x4c00a8989001a 0x16002800b000a 0xafa005c0d900c1 0x644ed400d8536) (w 0x36002800c8027 0x2e002871b0015 0x267200ac54f00cd 0xaea00dc0050106)) (q (w 0x1415f4025800a 0xa600282b8804f 0x1312016c005033d 0x1414b4031800a) (w 0xe600282988067 0x134a01dc0050995 0x1427b403d800a 0x11e00285048087))) (q (q (w 0x692024c0050a49 0x142af404d800a 0x14e0028410809f 0x169202cc0050405) (w 0x142d9405d800a 0x18600285c480bf 0x177a031c0050b8d 0x142c84067800a)) (q (w 0x1b600285e080d3 0x183a037c005076d 0x1405f4071800a 0x1fe002861e80f3) (w 0x18f2040c0050c61 0x141a24089800a 0x23e00282c68117 0x191a048c00502a1)))) (q (q (q (w 0x140154093800a 0x25600283328057 0x191204bc0050c35 0x141254099800a) (w 0x28600282908137 0x73a041c0050105 0x1408a40a3800a 0x76002801c814b)) (q (w 0x68a053c0050421 0x1414340a9800a 0x2b600282ee8157 0x72a057c0050351) (w 0x1406740b3800a 0x2de002810a816b 0x81a05cc00504ad 0x1413c40bd800a))) (q (q (w 0x30e0028240817f 0x952043c005010d 0xd6c4134005800a 0x3260ae8bc0818b) (w 0xb2a065c16d03b9 0x102067c06d0412 0x8240884041848a 0x1cc41e440d180da)) (q (w 0xc400a8067049e 0x1b940d740d58e46 0x35448188f7119a 0x3c03685190dfa) (w 0x32cc6378b6881ab 0x3e206cc00f05ce 0x23da06dc7611932 0x223452180db05ce))))) (q (q (q (q (w 0x141c02f80d501b2 0x1bf402b8d4b1c8e 0x1b428c84bd0062 0x19c127873080af) (w 0x289c44f8a29016e 0x30c47c805f0dca 0x15c72385071342 0xac39180d11a96)) (q (w 0x3c03684bd0062 0x2aac03f4057819e 0x24e4310802b0606 0x27f465683ef169a) (w 0x153c1ef84b11a86 0xd6c173804302b6 0x26a43ca890b0dca 0xc402b89f31326))) (q (q (w 0x4202bc00f0ec2 0x9d403880a31c7a 0x237c18180c713aa 0x2d3448a80150bea) (w 0x274c37280310e46 0x34ea00ac00f02b6 0x69c7d280450112 0xa04259809d0606)) (q (w 0x310c0c2807d07a6 0x3cc07b80b50176 0x25c035832f018e 0xb9c0ad80150056) (w 0x276c47f854706b6 0x1d8402b8987133a 0x18a00ac01f0dfa 0x21c06980370da2)))) (q (q (q (w 0xd201bc00f0062 0x4ac03d80a507d6 0x3cc05a816502d2 0x1ac19780c703ba) (w 0x5401b89db006b 0x37c63989bc802b 0x19c6b0843d099e 0x12f43b080310e36)) (q (w 0x1c6c018808a80af 0x9a02bc05701ca 0x52013c031014a 0xd447f405780ae) (w 0x27542fa8939006b 0x2f4342808b0e32 0xadc01889db003a 0x2b418189d30dca))) (q (q (w 0x13403f407b801e 0x2cc10a82d7038a 0x15c03d407d8066 0x37c0454057802a) (w 0xcc6f68027087a 0x267403dc71b0062 0x1c200ac01500ae 0x15e0788e690252)) (q (w 0x17421e81291809 0x44402b80d7019a 0x10c03684bd0062 0x334033843c8087) (w 0xdc021806501ae 0x99c0608c18806f 0x23470181f100ea 0xd6c2a78b49067e))))))))) (q (q (q (q (q (q (q (w 0x221c3f9880305ce 0x10e0da887b1486 0x275c02182a311fd 0x221c4018f19117a) (w 0xb9c4e985f9036a 0xdc4c3800f06b6 0x10e00f80150dfa 0xde02180371339)) (q (w 0x1a1403e404380f6 0x224405e802b11fe 0x7405683031a16 0x21f451488871006) (w 0x1d8408282b71dc6 0x15e00789d30bf2 0x5401b8043133a 0xbec05481a0802b))) (q (q (w 0x2bc21e805f0052 0x224057843c806f 0x5604180148087 0x2040d884030879) (w 0x31c71784a30076 0x196001802a80bf 0x52033c1d10021 0xe403f401589f2)) (q (w 0x72405a804d0342 0xc4d5404d846e 0x3c03b89f480db 0x5600a801e80e3) (w 0x3c4e980758032 0x1dc26b807080ef 0x534065890280f7 0xc401788e30636)))) (q (q (q (w 0x1dc0078015017e 0x291c481407d80f6 0x327c18d80878a32 0xbc4c588e3014e) (w 0x1b8c05f807d05ce 0x1dc00a803100f6 0x640394077801e 0x1cc1f689da80e7)) (q (w 0x23600c88de80f7 0x18442ab881109f5 0x2964091851f0a36 0x23418d81531ae6) (w 0x1b9437e80b10b02 0x54138872306b6 0x5400c8034811b 0x1ec015808d0026))) (q (q (w 0x4e00a8077058a 0xcc013868500c5 0x3c0188015046a 0x2e3b0800a806b) (w 0x6a009c0130069 0x4e009803580ea 0x140558c2b006d 0x160418ded0e36)) (q (w 0x4c03a82b70035 0x23dc5e583288027 0x248c04a401b89ae 0x30c01980bd016e) (w 0x32c39188f917e6 0x5404183430056 0xc6c0a6403789ae 0x1ee04188f880c7))))) (q (q (q (q (w 0x12bc015852f00bd 0x91c03384a2811b 0x3c19784af0132 0x1ac625805e80cf) (w 0x1cdc033c067095e 0x25600a808d811a 0xbc485806311d1 0xc423782e70196)) (q (w 0x18e04a8013002a 0x29c1e483271215 0x18c4c980330196 0xc403b86e508de) (w 0x43c04a8013002a 0xc0c03f4013812a 0x1b9436e81531272 0x274c01d88df0bf2))) (q (q (w 0x5400c852f00f2 0xac00780130cfe 0x541f688fe8033 0x5406580190056) (w 0xec428c8c5e8033 0x17e425f824d169a 0x1d44e986e50c46 0x6439b879106b6)) (q (w 0x1d841cd80130cfe 0x5200cc00f002a 0x4a00cc019046a 0x64005801900ae) (w 0x541f6802a8017 0x22d42a081908033 0x290c4c680c905be 0x226444683711006)))) (q (q (q (w 0x31bc47b8d0b06c2 0x4c33f898b11ae 0x3c39b801519ba 0x2c138801905ce) (w 0x1200cc6fd002a 0x543b0801919ba 0xdc2002c00b056e 0x2e0098d410746)) (q (w 0x4c00583a107f1 0xb2005c00b073a 0x2fa00cc7a10f8e 0x1401a402d801e) (w 0x2cf201ac065000b 0x6435d80011832 0x28a418781370b6a 0x19645c187f31092))) (q (q (w 0xc64443887d0c26 0x1c7c48f8b4d0612 0x188c2fc824d0506 0x1b8c39180050e0e) (w 0xd6c01a8013018a 0x59c00d401980fa 0xa0c43d8c6f1486 0x646548b710e3e)) (q (w 0x143838015013e 0x1cdc009867f0dc6 0xf200cc00f006a 0x8c042401b8062) (w 0x12641f080210002 0x1ec470b839f0d22 0x1f5c336880b103e 0x351c30a813701c2)))))) (q (q (q (q (q (w 0xc2437180150b02 0x1c8c73c8bcb0632 0x1438380350c46 0x6a000c0130bf2) (w 0x290c43880010332 0x11ac18187b31092 0x221c43e887b1106 0x934725871f0506)) (q (w 0x4c03e86230bf2 0x1b8c39180050e0e 0x600c801d006a 0xd437180370009) (w 0x21ec521887d1452 0x4c03e85f90e3e 0xd437180050e0e 0x31bc13740018002))) (q (q (w 0xc4065802f11ee 0x1cdc00280131316 0x41738015006a 0x21c0534019801e) (w 0x1401880cb0792 0xcc00a80350dc6 0x368200dc00f0032 0x1241378905039a)) (q (w 0xc4065802f0792 0x5439b80050026 0x2c00c80330736 0x600080350036) (w 0x23e446c814f0239 0x4c065802f00de 0x400a8035000a 0xb406180830062)))) (q (q (q (w 0x1ea005c3030002 0x22345218bf30196 0x14061800b1a16 0x40168015006a) (w 0x78c07940058026 0x248c030804905ae 0xcc0138031005e 0x5401a87370106)) (q (w 0x10a000c0050002 0x19c4f040058172 0x3c1a0800309f2 0xbc471400b8002) (w 0xd6427c832513c2 0x3c1a0803105ce 0x13e44f040138002 0x3ccc00989030196))) (q (q (w 0x1c03885d10016 0x4007834113ee 0x3c2e8898b052a 0x40f482aa8017) (w 0x6ec19780408027 0x97c10088630026 0x2bfc0448e8511a2 0xc0c18383171006)) (q (w 0x1c7c49f888710f6 0x1b941a6819305ce 0xa54179831f0bea 0xc2c21880010ba2) (w 0x1cc18e40138002 0x2c04b834d0026 0x4e01580030002 0x15403f828b1c09))))) (q (q (q (q (w 0x402182f305ce 0x221c00cc7f3002b 0x174414a86e50e3e 0xbcc173800b0be6) (w 0xd6449f83030002 0xbcc372830b0326 0x404b800b0be6 0x4e01580130006)) (q (w 0x2924052809100d1 0x4cc00dc06b01e6 0x4e01580130006 0x56c57983030029) (w 0xbcc173801b06b2 0x1fcc00986e90002 0xbcc1738ee3110e 0x2c2fa85d1052a))) (q (q (w 0xd6419240158002 0x32c017830b0326 0xc7400082e70062 0xa542fa82f3002a) (w 0x400580130ba2 0x13e4138801e802b 0x4a4201805c803b 0x127402f84a30852)) (q (w 0xd1c03582750022 0x86197803115b2 0x23a200ec01d0029 0xa2c03383c90542) (w 0x1cdc1ac87f5064a 0x221c3f9887d0062 0x298c20d40239dc6 0x32c07b890b119a)))) (q (q (q (w 0x8c39b806b00ce 0x17d477188871006 0x4c00e84f9003e 0xb600580150e02) (w 0x7c15080671325 0xb400e8c6f09f2 0x4c39b8ee310fa 0x5400585f50e02)) (q (w 0x1b3c2cc803a805b 0xd3c32787790eea 0x22d413580c90d1a 0x5fc2b387fd10da) (w 0x2dc407b80110542 0x23403582471326 0x40078099132e 0x31bc02984f9003e))) (q (q (w 0xb9c4cb801d11ae 0x4c39b839b005a 0x400a800b0bea 0xc6c54d89148017) (w 0x10f4029888e8027 0x42422e808a802b 0xcc01880270126 0x2c00ec39b0002)) (q (w 0xcc1c682d48017 0xc400a402d8e2a 0x89401e40158e2a 0xb6401f89bb0152) (w 0x16400a805b05ba 0x1c540198031004e 0x5c21e4015805a 0x1ac22a806901e6))))))) (q (q (q (q (q (w 0x340508091009e 0x2c50081630062 0xc0c00c40178002 0x17e438f893f110e) (w 0x1ac1ac804d069a 0x1c15b89870036 0x25c0c983410dca 0xbd42a4800f0002)) (q (w 0x400b80070016 0x196c10788bc8033 0x8456c8173069a 0x3c00083410dca) (w 0xc74033834c8043 0x64c19280130bf2 0x3dc05d814f0042 0x6c035835901e6))) (q (q (w 0x27741a086e5056e 0x261c00c800f0002 0x4e00b80070a92 0x238c4668f5b0045) (w 0x7c13880cb00ce 0xb9c001802b09f2 0x8c4824019801e 0xc01589ef1e66)) (q (w 0x3b2200dc00f05ce 0x4421f801b08aa 0x19c12380990196 0x45c028806b0006) (w 0x3b2200cc00b0032 0x26400dc011087e 0x1ac27c801f048e 0x2c00c898d08aa)))) (q (q (q (w 0x5c00980070a92 0x1ac123801a8017 0x2a009c09908aa 0xfc112400b803a) (w 0xc40068025087a 0x20c4d6400d8066 0x286200bc0010016 0x5c00385810016)) (q (w 0x91432f40198106 0x15742c680110102 0x6dc197823d0ace 0x20c005899f0f02) (w 0x240018019021e 0x40058017000e 0xc0c0cc80288003 0x188c42482a11c52))) (q (q (w 0x1dcc33a83928007 0x23c36880390ede 0x159c01886730a32 0xbac13483308013) (w 0x121c28d834b0c9e 0x11403f808f008e 0xec04d86dd0096 0x21b46db80090b32)) (q (w 0x159c2d4800310a6 0x268c62188b708ce 0xb24029843f0022 0x32c00980f301ee) (w 0xc403582470132 0x26944c08007013e 0x2364372867f1fa6 0x2c4d0862304e2))))) (q (q (w 0x26740368343001e 0x400c800b133e 0x60418017000e 0xb742c780a90019) (w 0x1c5400581cd1b42 0x12001c033004e 0xc2d68015027e 0x3c00b80010e2a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h60 h64 h74 h76 h92 h100 h106
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2719865 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4153,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u100 Z1797 100),(R u100 Z2679 100)⟩,⟨⟨Z308,Z3861,Z308,Z308⟩,Z1227,(R u101 Z1998 101),Z2863⟩,⟨⟨(R Z643 u5 5),Z3972,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1496,(R u37 Z2281 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u76 Z822 76),Z4050,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1588,Z2435,Z3298⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1085 21),(R (R u100 Z1866 100) u108 108),Z2753⟩,⟨⟨Z404,Z3883,Z404,Z404⟩,Z1282,Z2045,Z2910⟩,⟨⟨Z687,Z3989,Z687,Z687⟩,Z1519,(R Z2351 u42 42),Z3105⟩,⟨⟨(R Z906 u20 20),Z4071,(R Z906 u20 20),(R Z906 u20 20)⟩,Z1611,(R Z2484 u108 108),Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R u101 Z1901 101),Z2796⟩,⟨⟨Z529,Z3910,Z529,Z529⟩,(R Z1339 u74 74),(R u121 (R u106 Z2100 106) 121),(R u121 Z2930 121)⟩,⟨⟨Z760,Z4010,Z760,Z760⟩,Z1544,Z2382,(R Z3181 u64 64)⟩,⟨⟨(R Z957 u20 20),Z4092,(R Z957 u20 20),(R Z957 u20 20)⟩,Z1652,Z2579,Z3462⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3817,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z1190,(R u101 Z1940 101),Z2830⟩,⟨⟨Z555,Z3952,Z555,Z555⟩,Z1393,Z2181,Z2946⟩,⟨⟨Z793,(R Z4030 u20 20),Z793,Z793⟩,Z1563,Z2413,Z3211⟩,⟨⟨Z1016,Z4133,Z1016,Z1016⟩,(R (R Z1734 u36 36) u42 42),Z2630,Z3563⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3639,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 Z1064 85),Z4160,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u100 Z1801 100),Z2686⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,Z1232,Z2011,Z2875⟩,⟨⟨Z651,Z3976,Z651,Z651⟩,Z1504,(R u101 Z2307 101),(R u57 Z3012 57)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4056,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1595,(R Z2459 u64 64),Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1106 85),(R (R u100 Z1870 100) u108 108),Z2767⟩,⟨⟨Z429,Z3896,Z429,Z429⟩,Z1294,(R u100 Z2050 100),(R u57 Z2918 57)⟩,⟨⟨Z713,Z3997,Z713,Z713⟩,Z1529,(R u106 Z2361 106),(R u57 Z3117 57)⟩,⟨⟨Z923,Z4075,Z923,Z923⟩,(R Z1629 u64 64),(R u57 Z2490 57),Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3776,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R u37 Z1908 37),Z2802⟩,⟨⟨(R u76 Z539 76),Z3916,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1362,(R u106 Z2160 106),(R u121 Z2934 121)⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,Z1548,Z2389,Z3193⟩,⟨⟨Z969,Z4099,Z969,Z969⟩,(R Z1657 u92 92),Z2590,Z3491⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3825,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1198,(R u37 Z1959 37),Z2840⟩,⟨⟨Z564,Z3957,Z564,Z564⟩,(R u60 Z1407 60),Z2215,(R u57 Z2951 57)⟩,⟨⟨(R u76 Z808 76),Z4035,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1570,Z2417,(R Z3234 u64 64)⟩,⟨⟨Z1022,Z4137,Z1022,Z1022⟩,(R u106 (R u100 Z1752 100) 106),Z2643,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 Z1069 85),Z4167,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z1811,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z348 u69 69),Z3875,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u57 Z1245 57),Z2025,(R Z2885 u64 64)⟩,⟨⟨(R Z666 u69 69),(R Z3981 u20 20),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1511,(R u101 Z2317 101),(R u121 Z3036 121)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4060,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1599,Z2470,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3727,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),(R u101 Z1889 101),Z2776⟩,⟨⟨(R u65 Z450 65),(R Z3900 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1311,(R u100 Z2055 100),(R u57 Z2922 57)⟩,⟨⟨(R Z723 u74 74),Z4001,(R Z723 u74 74),(R Z723 u74 74)⟩,Z1536,(R u106 Z2368 106),(R u121 Z3138 121)⟩,⟨⟨Z929,Z4084,Z929,Z929⟩,Z1634,Z2554,Z3388⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3784,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1159 85),(R u37 Z1913 37),Z2811⟩,⟨⟨(R u76 Z544 76),Z3942,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1366,(R (R u106 (R Z2167 u74 74) 106) u108 108),(R u121 Z2938 121)⟩,⟨⟨Z779,(R Z4020 u20 20),Z779,Z779⟩,Z1554,Z2394,Z3203⟩,⟨⟨Z979,Z4124,Z979,Z979⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3517⟩⟩,⟨⟨⟨Z284,Z3829,Z284,Z284⟩,Z1214,(R u37 Z1970 37),Z2850⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),Z3962,(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108)⟩,Z1470,(R Z2219 u108 108),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z813,Z4041,Z813,Z813⟩,Z1577,Z2424,Z3259⟩,⟨⟨Z1034,Z4143,Z1034,Z1034⟩,(R u106 Z1756 106),Z2647,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1077 21),(R u100 Z1848 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z400,Z3879,Z400,Z400⟩,(R u121 Z1268 121),(R Z2033 u36 36),Z2906⟩,⟨⟨Z677,Z3985,Z677,Z677⟩,Z1515,Z2329,(R u121 Z3040 121)⟩,⟨⟨Z883,Z4065,Z883,Z883⟩,Z1605,Z2477,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1130 21),(R u101 Z1894 101),Z2792⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3904,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R (R Z1335 u74 74) u92 92),Z2064,(R u57 Z2926 57)⟩,⟨⟨Z749,Z4006,Z749,Z749⟩,Z1540,(R u106 Z2372 106),Z3166⟩,⟨⟨Z934,Z4088,Z934,Z934⟩,Z1642,Z2564,Z3413⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3791,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1170 85),(R u101 Z1936 101),Z2815⟩,⟨⟨(R u76 Z548 76),Z3946,(R u76 Z548 76),(R u76 Z548 76)⟩,(R Z1389 u92 92),(R u44 Z2172 44),(R u121 Z2942 121)⟩,⟨⟨Z786,(R Z4026 u20 20),Z786,Z786⟩,Z1559,Z2406,Z3207⟩,⟨⟨Z983,Z4128,Z983,Z983⟩,(R u101 (R u65 Z1698 65) 101),Z2618,Z3525⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3854,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1221,(R u101 Z1987 101),Z2855⟩,⟨⟨Z618,Z3966,Z618,Z618⟩,(R u85 Z1482 85),(R u60 (R u44 Z2229 44) 60),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z818,Z4045,Z818,Z818⟩,Z1584,Z2428,Z3263⟩,⟨⟨(R Z1039 u92 92),Z4148,(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z1784,(R u60 Z2658 60),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3619,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1060 85),Z4155,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u100 Z1798 100),Z2680⟩,⟨⟨Z309,Z3862,Z309,Z309⟩,Z1229,(R u101 Z1999 101),Z2865⟩,⟨⟨Z645,Z3973,Z645,Z645⟩,Z1500,(R u37 Z2284 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z823,Z4051,Z823,Z823⟩,Z1589,(R u44 Z2436 44),Z3299⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3703,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1103 85),(R u100 Z1867 100),Z2764⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,Z1288,Z2046,Z2911⟩,⟨⟨Z694,Z3990,Z694,Z694⟩,Z1520,(R u106 Z2356 106),(R u57 Z3106 57)⟩,⟨⟨Z920,Z4072,Z920,Z920⟩,Z1617,(R Z2486 u108 108),Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1141 21),(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z531,Z3911,Z531,Z531⟩,(R (R Z1340 u74 74) u92 92),(R u121 Z2102 121),(R u121 Z2931 121)⟩,⟨⟨Z767,Z4013,Z767,Z767⟩,Z1545,Z2385,(R Z3182 u64 64)⟩,⟨⟨(R Z959 u20 20),Z4094,(R Z959 u20 20),(R Z959 u20 20)⟩,(R Z1653 u92 92),Z2586,Z3465⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3820,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1191,(R u101 Z1941 101),Z2837⟩,⟨⟨Z556,Z3953,Z556,Z556⟩,Z1395,Z2196,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z797,(R Z4032 u20 20),Z797,Z797⟩,Z1565,Z2414,Z3231⟩,⟨⟨Z1018,Z4134,Z1018,Z1018⟩,(R u106 (R u100 Z1749 100) 106),Z2639,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 Z1065 85),Z4161,(R u85 Z1065 85),(R u85 Z1065 85)⟩,Z1808,(R u100 Z2689 100)⟩,⟨⟨Z344,Z3868,Z344,Z344⟩,Z1235,Z2019,(R Z2880 u64 64)⟩,⟨⟨Z654,Z3977,Z654,Z654⟩,Z1506,(R u101 Z2310 101),(R u57 Z3013 57)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4057,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1596,Z2464,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3724,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1107 85),(R u37 Z1874 37),Z2768⟩,⟨⟨(R u65 Z443 65),Z3897,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1299,Z2051,(R u57 Z2919 57)⟩,⟨⟨(R Z719 u74 74),Z3998,(R Z719 u74 74),(R Z719 u74 74)⟩,Z1530,(R u106 Z2362 106),(R u57 Z3118 57)⟩,⟨⟨Z924,Z4077,Z924,Z924⟩,(R Z1630 u64 64),(R u121 Z2516 121),Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3778,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1154,(R u37 Z1910 37),Z2803⟩,⟨⟨(R u76 Z541 76),Z3917,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1363,(R (R u106 Z2164 106) u108 108),(R u121 Z2935 121)⟩,⟨⟨Z772,(R Z4017 u20 20),Z772,Z772⟩,Z1550,Z2390,Z3199⟩,⟨⟨Z970,Z4100,Z970,Z970⟩,(R Z1658 u92 92),Z2591,Z3500⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3826,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1202,(R u37 Z1960 37),Z2841⟩,⟨⟨(R u76 Z596 76),Z3959,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1447,Z2216,(R u57 Z2953 57)⟩,⟨⟨(R u76 Z809 76),Z4036,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1571,Z2418,(R Z3235 u64 64)⟩,⟨⟨Z1027,Z4139,Z1027,Z1027⟩,(R u106 (R u100 Z1753 100) 106),Z2644,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1073 85),Z1817,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3876,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1248 57),Z2026,Z2888⟩,⟨⟨(R Z668 u69 69),(R Z3982 u20 20),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1512,(R u101 Z2320 101),(R u121 Z3037 121)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4061,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1600,Z2471,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3742,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),(R u101 Z1890 101),Z2777⟩,⟨⟨(R Z455 u74 74),Z3901,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1312,(R u100 Z2056 100),(R u57 Z2923 57)⟩,⟨⟨Z724,Z4002,Z724,Z724⟩,Z1537,Z2369,(R u121 Z3143 121)⟩,⟨⟨Z930,Z4085,Z930,Z930⟩,Z1635,Z2560,Z3399⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3786,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1166 85),(R u101 Z1932 101),Z2812⟩,⟨⟨(R u76 Z545 76),(R Z3943 u20 20),(R u76 Z545 76),(R u76 Z545 76)⟩,Z1379,(R u106 (R Z2168 u74 74) 106),(R u121 Z2939 121)⟩,⟨⟨Z780,(R Z4021 u20 20),Z780,Z780⟩,Z1556,Z2399,Z3204⟩,⟨⟨Z980,Z4125,Z980,Z980⟩,(R u37 (R u1 Z1677 1) 37),Z2601,Z3519⟩⟩,⟨⟨⟨Z288,Z3830,Z288,Z288⟩,Z1215,(R u37 Z1972 37),Z2851⟩,⟨⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R Z3963 u20 20),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108)⟩,(R u85 Z1475 85),(R Z2220 u108 108),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z814 76),Z4042,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1580,Z2425,Z3260⟩,⟨⟨(R Z1036 u92 92),Z4144,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u106 Z1758 106),Z2648,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1078 21),(R u100 Z1854 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z401,Z3880,Z401,Z401⟩,(R u121 Z1271 121),(R u100 Z2042 100),Z2907⟩,⟨⟨Z678,Z3986,Z678,Z678⟩,Z1516,Z2339,(R u121 Z3041 121)⟩,⟨⟨Z901,Z4066,Z901,Z901⟩,Z1606,Z2481,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1131 21),(R u101 Z1895 101),Z2793⟩,⟨⟨Z512,Z3905,Z512,Z512⟩,(R Z1336 u92 92),(R Z2086 u42 42),(R u57 Z2927 57)⟩,⟨⟨Z755,Z4007,Z755,Z755⟩,Z1541,(R u106 Z2373 106),Z3175⟩,⟨⟨Z936,Z4089,Z936,Z936⟩,Z1646,Z2565,Z3427⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3792,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R u101 Z1937 101),Z2823⟩,⟨⟨Z550,Z3947,Z550,Z550⟩,(R Z1390 u92 92),(R u44 Z2175 44),(R u121 Z2943 121)⟩,⟨⟨Z787,(R Z4027 u20 20),Z787,Z787⟩,Z1560,Z2409,Z3208⟩,⟨⟨Z984,Z4129,Z984,Z984⟩,(R u101 (R u65 Z1703 65) 101),Z2620,Z3540⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3858,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1223,(R u101 Z1988 101),Z2856⟩,⟨⟨Z619,Z3967,Z619,Z619⟩,(R u85 Z1487 85),(R u44 (R (R (R Z2245 u12 12) u36 36) u42 42) 44),Z2999⟩,⟨⟨Z819,Z4046,Z819,Z819⟩,Z1585,Z2430,Z3292⟩,⟨⟨(R Z1040 u92 92),Z4149,(R Z1040 u92 92),(R Z1040 u92 92)⟩,Z1785,Z2674,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3620,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1061 85),Z4158,(R u85 Z1061 85),(R u85 Z1061 85)⟩,(R u100 Z1799 100),(R u100 Z2683 100)⟩,⟨⟨(R Z326 u5 5),Z3863,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1230,(R u101 Z2000 101),Z2866⟩,⟨⟨Z647,Z3974,Z647,Z647⟩,Z1501,(R u37 Z2287 37),(R u57 Z3010 57)⟩,⟨⟨Z827,Z4052,Z827,Z827⟩,Z1591,(R u44 Z2442 44),Z3300⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1104 85),(R (R u100 Z1868 100) u108 108),Z2765⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1289,(R u100 Z2048 100),(R u57 Z2914 57)⟩,⟨⟨Z697,Z3991,Z697,Z697⟩,Z1521,Z2358,(R u57 Z3111 57)⟩,⟨⟨Z921,Z4073,Z921,Z921⟩,Z1627,(R Z2487 u108 108),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1142 21),(R u37 Z1906 37),Z2798⟩,⟨⟨Z532,Z3913,Z532,Z532⟩,Z1341,(R u121 Z2106 121),(R u121 Z2932 121)⟩,⟨⟨Z768,Z4014,Z768,Z768⟩,Z1546,Z2386,(R Z3184 u64 64)⟩,⟨⟨Z967,Z4095,Z967,Z967⟩,(R Z1654 u92 92),Z2588,Z3467⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3821,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1196,Z1957,Z2838⟩,⟨⟨Z557,Z3954,Z557,Z557⟩,(R u60 Z1398 60),Z2213,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u76 Z804 76),(R Z4033 u20 20),(R u76 Z804 76),(R u76 Z804 76)⟩,Z1566,Z2415,(R Z3232 u64 64)⟩,⟨⟨Z1019,Z4135,Z1019,Z1019⟩,(R u100 Z1750 100),Z2641,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1066 85),Z4163,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z1809,(R u100 Z2692 100)⟩,⟨⟨Z346,Z3873,Z346,Z346⟩,(R u57 Z1239 57),Z2020,(R Z2881 u64 64)⟩,⟨⟨Z657,Z3979,Z657,Z657⟩,Z1507,(R u101 Z2311 101),(R u57 Z3014 57)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4058,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1597,Z2465,Z3310⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3725,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),(R u37 Z1878 37),Z2770⟩,⟨⟨(R u65 Z446 65),Z3898,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1302,Z2052,(R u57 Z2920 57)⟩,⟨⟨(R Z720 u74 74),Z3999,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1532,(R u106 Z2366 106),(R u121 Z3132 121)⟩,⟨⟨Z925,Z4078,Z925,Z925⟩,(R Z1631 u64 64),Z2537,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3780,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u37 Z1911 37),Z2804⟩,⟨⟨(R u76 Z542 76),Z3940,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1364,(R (R u106 (R Z2165 u74 74) 106) u108 108),(R u121 Z2936 121)⟩,⟨⟨Z775,(R Z4018 u20 20),Z775,Z775⟩,Z1551,Z2391,Z3200⟩,⟨⟨Z971,Z4101,Z971,Z971⟩,Z1659,Z2592,Z3501⟩⟩,⟨⟨⟨Z261,Z3827,Z261,Z261⟩,(R Z1205 u20 20),(R u37 Z1961 37),Z2842⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z3960,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,(R u21 Z1449 21),(R Z2217 u108 108),(R u57 Z2955 57)⟩,⟨⟨(R u76 Z810 76),Z4037,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1572,Z2420,(R Z3236 u64 64)⟩,⟨⟨Z1028,Z4140,Z1028,Z1028⟩,(R u100 Z1754 100),Z2645,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z1845 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3877,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1251 57),Z2027,Z2893⟩,⟨⟨(R Z669 u69 69),Z3983,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1513,(R u101 Z2322 101),(R u121 Z3038 121)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4063,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1601,Z2475,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3745,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1128,(R u101 Z1891 101),Z2790⟩,⟨⟨Z465,Z3902,Z465,Z465⟩,Z1313,Z2057,(R u57 Z2924 57)⟩,⟨⟨Z747,Z4003,Z747,Z747⟩,Z1538,Z2370,(R u121 Z3144 121)⟩,⟨⟨Z932,Z4086,Z932,Z932⟩,Z1640,Z2562,Z3410⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3787,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1167 85),(R u101 Z1933 101),Z2813⟩,⟨⟨(R u76 Z546 76),Z3944,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1384,(R (R u106 (R Z2169 u74 74) 106) u108 108),(R u121 Z2940 121)⟩,⟨⟨Z781,(R Z4024 u20 20),Z781,Z781⟩,Z1557,Z2401,Z3205⟩,⟨⟨Z981,Z4126,Z981,Z981⟩,(R u37 (R u1 Z1678 1) 37),Z2615,Z3521⟩⟩,⟨⟨⟨Z293,Z3833,Z293,Z293⟩,Z1217,(R u101 Z1985 101),Z2852⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3964,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R u85 Z1478 85),(R Z2221 u108 108),(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u76 Z815 76),Z4043,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1582,Z2426,Z3261⟩,⟨⟨(R Z1037 u92 92),Z4146,(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z1765,(R u60 Z2649 60),Z3596⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1080 21),(R u100 Z1860 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z402,Z3881,Z402,Z402⟩,(R u121 Z1274 121),(R u100 Z2043 100),Z2908⟩,⟨⟨Z681,Z3987,Z681,Z681⟩,Z1517,Z2345,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z903,Z4069,Z903,Z903⟩,Z1607,(R Z2482 u108 108),Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1132 21),(R u101 Z1896 101),Z2794⟩,⟨⟨Z524,Z3908,Z524,Z524⟩,(R (R Z1337 u74 74) u92 92),(R u121 (R u106 Z2093 106) 121),(R u57 Z2928 57)⟩,⟨⟨Z756,Z4008,Z756,Z756⟩,Z1542,(R u106 Z2374 106),(R Z3179 u64 64)⟩,⟨⟨Z954,Z4090,Z954,Z954⟩,Z1647,Z2566,Z3445⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3810,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1180,(R u101 Z1938 101),Z2824⟩,⟨⟨Z551,Z3948,Z551,Z551⟩,(R Z1391 u92 92),(R u44 Z2177 44),(R u121 Z2944 121)⟩,⟨⟨Z791,(R Z4028 u20 20),Z791,Z791⟩,Z1561,Z2411,Z3209⟩,⟨⟨Z985,Z4131,Z985,Z985⟩,(R u101 (R u65 Z1704 65) 101),Z2626,Z3545⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3859,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1225,(R u101 Z1995 101),Z2858⟩,⟨⟨Z621,Z3968,Z621,Z621⟩,(R u85 Z1488 85),Z2276,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u76 Z820 76),Z4048,(R u76 Z820 76),(R u76 Z820 76)⟩,Z1586,Z2432,Z3293⟩,⟨⟨(R Z1041 u92 92),Z4150,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R Z1787 u36 36),(R u100 Z2676 100),Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u85 Z1062 85),Z4159,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u100 Z1800 100),(R u100 Z2685 100)⟩,⟨⟨Z331,Z3864,Z331,Z331⟩,Z1231,Z2009,Z2869⟩,⟨⟨Z648,Z3975,Z648,Z648⟩,Z1503,(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨⟨Z830,Z4055,Z830,Z830⟩,Z1592,(R u44 Z2448 44),Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1105 85),(R (R u100 Z1869 100) u108 108),Z2766⟩,⟨⟨(R u1 Z415 1),Z3886,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1290,(R u100 Z2049 100),(R u57 Z2915 57)⟩,⟨⟨Z701,Z3992,Z701,Z701⟩,Z1527,Z2359,(R u57 Z3112 57)⟩,⟨⟨Z922,Z4074,Z922,Z922⟩,(R Z1628 u64 64),Z2488,Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3775,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R u37 Z1907 37),Z2799⟩,⟨⟨(R Z534 u12 12),Z3914,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1346,(R u121 Z2109 121),(R u121 Z2933 121)⟩,⟨⟨Z769,Z4015,Z769,Z769⟩,Z1547,Z2388,Z3187⟩,⟨⟨Z968,Z4096,Z968,Z968⟩,(R Z1655 u92 92),Z2589,Z3488⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3823,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1197,Z1958,Z2839⟩,⟨⟨Z558,Z3956,Z558,Z558⟩,(R u60 Z1401 60),Z2214,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z807,Z4034,Z807,Z807⟩,Z1569,Z2416,(R Z3233 u64 64)⟩,⟨⟨Z1021,Z4136,Z1021,Z1021⟩,(R u100 Z1751 100),Z2642,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 Z1068 85),Z4164,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1810,Z2700⟩,⟨⟨(R Z347 u69 69),Z3874,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u57 Z1242 57),Z2021,(R Z2884 u64 64)⟩,⟨⟨(R Z665 u69 69),Z3980,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1510,(R u101 Z2313 101),(R u57 Z3015 57)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4059,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1598,Z2469,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),(R u37 (R Z1888 u5 5) 37),Z2771⟩,⟨⟨(R u65 Z447 65),Z3899,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1310,(R u100 Z2054 100),(R u57 Z2921 57)⟩,⟨⟨(R Z722 u74 74),Z4000,(R Z722 u74 74),(R Z722 u74 74)⟩,Z1533,(R u106 Z2367 106),(R u121 Z3137 121)⟩,⟨⟨Z928,Z4083,Z928,Z928⟩,(R Z1632 u64 64),Z2548,Z3341⟩⟩,⟨⟨⟨Z139,Z3783,Z139,Z139⟩,(R u85 Z1157 85),(R u37 Z1912 37),Z2806⟩,⟨⟨(R u76 Z543 76),Z3941,(R u76 Z543 76),(R u76 Z543 76)⟩,Z1365,(R (R u106 (R Z2166 u74 74) 106) u108 108),(R u121 Z2937 121)⟩,⟨⟨Z777,(R Z4019 u20 20),Z777,Z777⟩,Z1553,Z2392,Z3202⟩,⟨⟨Z972,Z4102,Z972,Z972⟩,(R u37 (R u1 Z1666 1) 37),Z2593,Z3505⟩⟩,⟨⟨⟨Z262,Z3828,Z262,Z262⟩,Z1213,(R u37 Z1969 37),Z2849⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z3961,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,(R u21 Z1452 21),(R Z2218 u108 108),(R u121 Z2977 121)⟩,⟨⟨Z812,Z4040,Z812,Z812⟩,Z1573,Z2421,Z3258⟩,⟨⟨Z1031,Z4141,Z1031,Z1031⟩,(R u106 Z1755 106),Z2646,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1076,(R u100 Z1847 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z374,Z3878,Z374,Z374⟩,(R u121 Z1265 121),Z2031,Z2903⟩,⟨⟨Z671,Z3984,Z671,Z671⟩,Z1514,Z2325,(R u121 Z3039 121)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4064,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1603,Z2476,(R Z3316 u124 124)⟩⟩,⟨⟨⟨Z88,Z3752,Z88,Z88⟩,Z1129,(R u101 Z1892 101),Z2791⟩,⟨⟨Z476,Z3903,Z476,Z476⟩,Z1332,Z2061,(R u57 Z2925 57)⟩,⟨⟨Z748,Z4004,Z748,Z748⟩,Z1539,Z2371,Z3158⟩,⟨⟨Z933,Z4087,Z933,Z933⟩,Z1641,Z2563,Z3412⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3789,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1168 85),(R u101 Z1934 101),Z2814⟩,⟨⟨(R u76 Z547 76),Z3945,(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1388 u92 92),Z2170,(R u121 Z2941 121)⟩,⟨⟨Z785,(R Z4025 u20 20),Z785,Z785⟩,Z1558,Z2402,Z3206⟩,⟨⟨Z982,Z4127,Z982,Z982⟩,(R u101 (R u65 Z1692 65) 101),Z2616,Z3524⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3835,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1219,(R u101 Z1986 101),Z2853⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z3965,(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108)⟩,(R u85 Z1481 85),Z2222,(R u121 Z2981 121)⟩,⟨⟨(R u76 Z816 76),Z4044,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1583,Z2427,Z3262⟩,⟨⟨Z1038,Z4147,Z1038,Z1038⟩,Z1782,(R u60 Z2652 60),Z3598⟩⟩⟩,⟨⟨⟨⟨Z35,Z3696,Z35,Z35⟩,(R u21 Z1083 21),(R (R u100 Z1865 100) u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z403,Z3882,Z403,Z403⟩,(R u121 Z1277 121),(R u100 Z2044 100),Z2909⟩,⟨⟨Z684,Z3988,Z684,Z684⟩,Z1518,Z2349,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z904 u20 20),Z4070,(R Z904 u20 20),(R Z904 u20 20)⟩,Z1608,(R Z2483 u108 108),Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R u101 Z1898 101),Z2795⟩,⟨⟨Z528,Z3909,Z528,Z528⟩,(R (R Z1338 u74 74) u92 92),(R u121 (R u106 Z2096 106) 121),(R u57 Z2929 57)⟩,⟨⟨Z757,Z4009,Z757,Z757⟩,Z1543,Z2379,(R Z3180 u64 64)⟩,⟨⟨Z956,Z4091,Z956,Z956⟩,Z1648,Z2567,Z3458⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3816,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1182,(R u101 Z1939 101),Z2829⟩,⟨⟨Z554,Z3951,Z554,Z554⟩,(R Z1392 u92 92),(R u44 Z2179 44),(R u121 Z2945 121)⟩,⟨⟨Z792,(R Z4029 u20 20),Z792,Z792⟩,Z1562,Z2412,Z3210⟩,⟨⟨Z988,Z4132,Z988,Z988⟩,Z1712,Z2627,Z3546⟩⟩,⟨⟨⟨Z305,Z3860,Z305,Z305⟩,Z1226,(R u101 Z1996 101),Z2859⟩,⟨⟨Z622,Z3971,Z622,Z622⟩,(R u85 Z1490 85),(R u37 Z2278 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u76 Z821 76),Z4049,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1587,Z2434,Z3294⟩,⟨⟨(R u21 Z1044 21),Z4152,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u100 Z1796 100),Z2677,Z3616⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
