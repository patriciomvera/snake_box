import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2720930 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472877) (lf 16040911023) (lf 12885778496)) (node (lf 117110136283283) (lf 113812943986823) (lf 2056315) (lf 117110136283283)) (node (lf 1253521) (lf 117112149942421) (lf 3359035) (lf 1253521)) (node (lf 7084346957107568115856) (lf 17114587343) (lf 15771828248) (lf 7084346957107568115856))) (node (node (lf 13221798021) (lf 106115691405495) (lf 2007219) (lf 16643981379)) (node (lf 47832447049751) (lf 114912455598217) (lf 1139548161054703836) (lf 47832447049751)) (node (lf 1026915284316102788) (lf 1108007568553951382) (lf 3375461) (lf 1026915284316102788)) (node (lf 1098981675319574676) (lf 13134568224772871192612) (lf 12214255651) (lf 1098981675319574676))) (node (node (lf 92919001325701) (lf 11806208975238779568176) (lf 16980582645) (lf 136353669906516)) (node (lf 84122774184073) (lf 15906480325) (lf 8523849793) (lf 84122774184073)) (node (lf 1433773) (lf 14698569883) (lf 3252619) (lf 1433773)) (node (lf 1107989974220062870) (lf 16711999657) (lf 1597608) (lf 1107989974220062870))) (node (node (lf 10134659219) (lf 55530505183301) (lf 8523800631) (lf 16643981419)) (node (lf 10478164998020038557708) (lf 14027448465) (lf 3408159) (lf 10478164998020038557708)) (node (lf 16040468655) (lf 16980353181) (lf 136349106503696) (lf 16040468655)) (node (lf 12685107355) (lf 68726792429645) (lf 117659824472116) (lf 12685107355)))) (node (node (node (lf 1204359) (lf 139100905971869) (lf 140203773255855) (lf 139650862661696)) (node (lf 99516339626117) (lf 118211393151111) (lf 16980599003) (lf 99516339626117)) (node (lf 303139) (lf 1098999269653364884) (lf 3195211) (lf 303139)) (node (lf 12550840499) (lf 140202699579599) (lf 10469269532) (lf 12550840499))) (node (node (lf 11208302727) (lf 140200686117039) (lf 2056403) (lf 17046683715)) (node (lf 100615582834823) (lf 1679555) (lf 1139544861982818492) (lf 100615582834823)) (node (lf 10846928735012479320070) (lf 8120885333) (lf 3506533) (lf 10846928735012479320070)) (node (lf 1499191) (lf 15369543845) (lf 14227767331) (lf 1499191))) (node (node (lf 7379382255801213173892) (lf 12953559217) (lf 16980549845) (lf 15772336214)) (node (lf 32437673631771) (lf 1695823) (lf 3326211) (lf 32437673631771)) (node (lf 1417261) (lf 51133398294557) (lf 3391869) (lf 1417261)) (node (lf 66524279136309) (lf 16711983273) (lf 15302197348) (lf 66524279136309))) (node (node (lf 14161240211) (lf 125907840344261) (lf 17114800375) (lf 17047576702)) (node (lf 10551816850382935736334) (lf 1712329) (lf 3244331) (lf 10551816850382935736334)) (node (lf 16040583343) (lf 9298154428528259072156) (lf 11275534360) (lf 16040583343)) (node (lf 1548349) (lf 16980484301) (lf 105565330604086) (lf 1548349)))) (node (node (node (lf 1089541) (lf 1564735) (lf 1941713) (lf 14228676692)) (node (lf 6641530511650192507012) (lf 8486466157489704943750) (lf 9372081034554964132026) (lf 6641530511650192507012)) (node (lf 1351717) (lf 1761367) (lf 3490125) (lf 1351717)) (node (lf 1482805) (lf 1827025) (lf 136349911810076) (lf 1482805))) (node (node (lf 13355901063) (lf 140200551866527) (lf 2007157) (lf 13422649416)) (node (lf 118208171532423) (lf 1794243) (lf 115457101795695841518534718) (lf 118208171532423)) (node (lf 127005875314855) (lf 8120885273) (lf 3424615) (lf 127005875314855)) (node (lf 93696104730988573316399126) (lf 13208400238163494748198) (lf 1925155) (lf 93696104730988573316399126))) (node (node (lf 1171471) (lf 581699) (lf 16443416757) (lf 15772450916)) (node (lf 120409073901723) (lf 14966972615) (lf 3547567) (lf 120409073901723)) (node (lf 12684992677) (lf 68725718491165) (lf 3359103) (lf 12684992677)) (node (lf 35737953542169) (lf 16711753897) (lf 16644374648) (lf 35737953542169))) (node (node (lf 46731190542357) (lf 125908377247941) (lf 17114783975) (lf 46731190542357)) (node (lf 10671579279) (lf 14430150867) (lf 3473717) (lf 10671579279)) (node (lf 106114751783081) (lf 52232641437727) (lf 10201096216) (lf 106114751783081)) (node (lf 68723570745373) (lf 139104127590573) (lf 136351656640566) (lf 68723570745373)))) (node (node (node (lf 10000375941) (lf 69823350956063) (lf 111830139851395718072385586) (lf 15302418532)) (node (lf 7822230220957885309060) (lf 5436416069) (lf 8389500989) (lf 7822230220957885309060)) (node (lf 99517145063557) (lf 122609976533143) (lf 3490135) (lf 99517145063557)) (node (lf 93091568025196665124454420) (lf 1053968771944571074) (lf 136350046027806) (lf 93091568025196665124454420))) (node (node (lf 92919001325703) (lf 7084410014100092207262) (lf 8389566565) (lf 139651399532616)) (node (lf 7895918115861830975622) (lf 14027432133) (lf 1148555360443547838) (lf 7895918115861830975622)) (node (lf 11879653541) (lf 8120770585) (lf 3211631) (lf 11879653541)) (node (lf 855784546461073558) (lf 15503777959) (lf 12080971828) (lf 855784546461073558))) (node (node (lf 96216999387271) (lf 1630403) (lf 8121147479) (lf 15435915366)) (node (lf 981886983818403986) (lf 8781650092566125265038) (lf 3490073) (lf 981886983818403986)) (node (lf 1433647) (lf 14832804045) (lf 3473791) (lf 1433647)) (node (lf 1531963) (lf 1958123) (lf 12080144436) (lf 1531963))) (node (node (lf 99516071190675) (lf 8412634141899923931268) (lf 16577781943) (lf 99516071190675)) (node (lf 1302681) (lf 14430134419) (lf 3408183) (lf 1302681)) (node (lf 11879686313) (lf 17114587355) (lf 117657945423896) (lf 11879686313)) (node (lf 139100906021045) (lf 69826438291535) (lf 13087801408) (lf 139100906021045))))) (node (node (node (node (lf 1106053) (lf 139101174472861) (lf 17114718415) (lf 15772155968)) (node (lf 99516071190661) (lf 127008023060679) (lf 8523849851) (lf 99516071190661)) (node (lf 1581209) (lf 121510330671253) (lf 3375425) (lf 1581209)) (node (lf 1466419) (lf 14966972575) (lf 136349643374616) (lf 1466419))) (node (node (lf 1105927) (lf 140200686117051) (lf 2056439) (lf 16644595832)) (node (lf 100615582834835) (lf 936859236700815496) (lf 1139548161054703804) (lf 100615582834835)) (node (lf 1026919682631049348) (lf 1108003719927611542) (lf 3391845) (lf 1026919682631049348)) (node (lf 1098977826827436180) (lf 13134604253569890156580) (lf 12885426211) (lf 1098977826827436180))) (node (node (lf 110512261111941) (lf 106115691421873) (lf 16712114389) (lf 138552693194836)) (node (lf 84122707067016) (lf 13758931085) (lf 8523817025) (lf 84122707067016)) (node (lf 1532077) (lf 16846119067) (lf 3449251) (lf 1532077)) (node (lf 9076653868811560468630) (lf 2040037) (lf 13423149128) (lf 9076653868811560468630))) (node (node (lf 10403094675) (lf 55531042054213) (lf 7986798679) (lf 16644923512)) (node (lf 12684861595) (lf 14027432137) (lf 3490079) (lf 12684861595)) (node (lf 12819226791) (lf 139103053717709) (lf 85772107743256) (lf 12819226791)) (node (lf 16845873339) (lf 68726792429613) (lf 136351522422836) (lf 16845873339)))) (node (node (node (lf 1597575) (lf 7084401006900703232156) (lf 9372022478413690945710) (lf 13422362691)) (node (lf 117108525670533) (lf 127008023044231) (lf 16980598971) (lf 117108525670533)) (node (lf 319523) (lf 1098995421161226388) (lf 3293515) (lf 319523)) (node (lf 12148170899) (lf 140202699579551) (lf 98966515908636) (lf 12148170899))) (node (node (lf 13355786375) (lf 140200686117023) (lf 2056371) (lf 17047249022)) (node (lf 118207768879239) (lf 1794253) (lf 2089087) (lf 118207768879239)) (node (lf 100617059377319) (lf 5839167513) (lf 3539301) (lf 100617059377319)) (node (lf 93696104730989123407855654) (lf 1892455) (lf 14362001443) (lf 93696104730989123407855654))) (node (node (lf 24740957921293) (lf 106115624304816) (lf 16980549813) (lf 136353804124246)) (node (lf 50029859676187) (lf 100949364644900102929432590) (lf 3350935) (lf 50029859676187)) (node (lf 3288703013) (lf 68725718605853) (lf 3416479) (lf 3288703013)) (node (lf 35737953558553) (lf 2040009) (lf 15436415078) (lf 35737953558553))) (node (node (lf 7748434236364146507923) (lf 112713432342661) (lf 16712130791) (lf 138555109113976)) (node (lf 10551960982613777399830) (lf 14027399313) (lf 3309867) (lf 10551960982613777399830)) (node (lf 16040452239) (lf 1826911) (lf 98966247473176) (lf 16040452239)) (node (lf 35738221977629) (lf 16980484269) (lf 12214362166) (lf 35738221977629)))) (node (node (node (lf 9463472261) (lf 35738356211759) (lf 15906513073) (lf 14362001475)) (node (lf 7822122132367603810436) (lf 1646665) (lf 2072701) (lf 7822122132367603810436)) (node (lf 55528894341157) (lf 103367511432038389123694614) (lf 3440975) (lf 55528894341157)) (node (lf 93091568025198314593337380) (lf 1810641) (lf 138548935098396) (lf 93091568025198314593337380))) (node (node (lf 13356032135) (lf 140200551833775) (lf 8121131109) (lf 15772221512)) (node (lf 118209782210711) (lf 1053962173398220994) (lf 140203773386943) (lf 118209782210711)) (node (lf 1035923583082487942) (lf 8120868937) (lf 3457383) (lf 1035923583082487942)) (node (lf 105015642841255) (lf 15504007367) (lf 16643981347) (lf 105015642841255))) (node (node (lf 17043571204103) (lf 680003) (lf 9298276040562678857908) (lf 136354743648356)) (node (lf 837756402579759250) (lf 16040714439) (lf 3383707) (lf 837756402579759250)) (node (lf 15906218149) (lf 14832853205) (lf 3383707) (lf 15906218149)) (node (lf 66524816023605) (lf 1117019166727536808) (lf 16912810108) (lf 66524816023605))) (node (node (lf 46732801155093) (lf 117111747289221) (lf 17114783959) (lf 46732801155093)) (node (lf 12819095707) (lf 14698586323) (lf 3506485) (lf 12819095707)) (node (lf 11879702697) (lf 69825364418591) (lf 13087473688) (lf 11879702697)) (node (lf 106115557187765) (lf 139104127393965) (lf 138550679928886) (lf 106115557187765)))) (node (node (node (lf 11074117765) (lf 69823216705567) (lf 2023669) (lf 15436636262)) (node (lf 1237015) (lf 13490512069) (lf 114852565098911132447113276) (lf 1237015)) (node (lf 125906229469349) (lf 135804653068439) (lf 3539287) (lf 125906229469349)) (node (lf 103915996881045) (lf 1876069) (lf 138549069316126) (lf 103915996881045))) (node (node (lf 110511187370119) (lf 9371810785588751483038) (lf 8389566517) (lf 117661971955796)) (node (lf 1253401) (lf 14832771277) (lf 1148555359906676926) (lf 1253401)) (node (lf 11342749833) (lf 16846135515) (lf 3482023) (lf 11342749833)) (node (lf 1107989974220161190) (lf 2040039) (lf 12215189558) (lf 1107989974220161190))) (node (node (lf 783713206245908614) (lf 1728707) (lf 8121147447) (lf 136354877866086)) (node (lf 1286173) (lf 44535388905489) (lf 3391773) (lf 1286173)) (node (lf 7449468967) (lf 16980353237) (lf 3539327) (lf 7449468967)) (node (lf 94905178124558541550665754) (lf 1925347) (lf 13087703092) (lf 94905178124558541550665754))) (node (node (lf 117108257235091) (lf 1630279) (lf 16577650871) (lf 117108257235091)) (node (lf 1581215) (lf 14698569875) (lf 3473719) (lf 1581215)) (node (lf 12953460909) (lf 14967038159) (lf 125354526933016) (lf 12953460909)) (node (lf 106115557138605) (lf 69826438291503) (lf 109964048269376) (lf 106115557138605))))) (node (node (node (node (lf 1204357) (lf 103915996946589) (lf 17114718383) (lf 136352327729216)) (node (lf 117108257235077) (lf 118210990497927) (lf 8389615675) (lf 117108257235077)) (node (lf 1581201) (lf 1098999269653364932) (lf 3408193) (lf 1581201)) (node (lf 3691421747) (lf 17114587295) (lf 138548666662936) (lf 3691421747))) (node (node (lf 4764852231) (lf 106115691372719) (lf 2023635) (lf 16912449603)) (node (lf 118207768879251) (lf 12175328519692063703106) (lf 1139548161054572732) (lf 118207768879251)) (node (lf 1368103) (lf 1108007568553853078) (lf 3424613) (lf 1368103)) (node (lf 9002857884217955877012) (lf 15906676933) (lf 1597475) (lf 9002857884217955877012))) (node (node (lf 92919001391241) (lf 12953575613) (lf 16712114357) (lf 139652204838996)) (node (lf 1269787) (lf 15906611405) (lf 8389599297) (lf 1269787)) (node (lf 1532079) (lf 9224371956933029675162) (lf 3219847) (lf 1532079)) (node (lf 35737953558581) (lf 1876169) (lf 14228455508) (lf 35737953558581))) (node (node (lf 10403111059) (lf 55530236715013) (lf 7986798647) (lf 16912449643)) (node (lf 12684861589) (lf 1712333) (lf 3522847) (lf 12684861589)) (node (lf 16040452263) (lf 139103053717661) (lf 86871619387416) (lf 16040452263)) (node (lf 12819325083) (lf 16980484325) (lf 138550545711156) (lf 12819325083)))) (node (node (node (lf 1597587) (lf 9298023808194401632412) (lf 1958125) (lf 13423370312)) (node (lf 117110136348821) (lf 8486430125394151096454) (lf 17114816731) (lf 117110136348821)) (node (lf 417827) (lf 9003002017000365523092) (lf 3342667) (lf 417827)) (node (lf 12550856883) (lf 9371950412022486253726) (lf 10469531676) (lf 12550856883))) (node (node (lf 13355835527) (lf 105015911309471) (lf 1728691) (lf 116561655005256)) (node (lf 118209782161559) (lf 1695939) (lf 8523735135) (lf 118209782161559)) (node (lf 96218610196615) (lf 8120885321) (lf 3359079) (lf 96218610196615)) (node (lf 93696104730989123407855638) (lf 13208400242012121219142) (lf 15301640227) (lf 93696104730989123407855638))) (node (node (lf 42333143965709) (lf 1597507) (lf 16443547861) (lf 138552827412566)) (node (lf 120407060603027) (lf 14027448519) (lf 3416479) (lf 120407060603027)) (node (lf 11879686309) (lf 51132995575837) (lf 3441021) (lf 11879686309)) (node (lf 66524816023607) (lf 2039977) (lf 1376363) (lf 66524816023607))) (node (node (lf 1220629) (lf 125908377215173) (lf 16712130775) (lf 139654620758136)) (node (lf 10551960982613777367054) (lf 1712273) (lf 3375413) (lf 10551960982613777367054)) (node (lf 8781505959783715618958) (lf 52232909938719) (lf 100065759117336) (lf 8781505959783715618958)) (node (lf 68723839311925) (lf 15906480301) (lf 117659958689846) (lf 68723839311925)))) (node (node (node (lf 10000343173) (lf 35738356211743) (lf 130857723101360) (lf 14362894422)) (node (lf 7822230220957885309074) (lf 4899528773) (lf 8389615725) (lf 7822230220957885309074)) (node (lf 99517413531813) (lf 122609976631495) (lf 3375445) (lf 99517413531813)) (node (lf 93091568025198314593337364) (lf 14899970256) (lf 10603487262) (lf 93091568025198314593337364))) (node (node (lf 7305658333200028598407) (lf 140200551833759) (lf 8121131093) (lf 136352864600136)) (node (lf 118209782145159) (lf 1679437) (lf 1148555360443678942) (lf 118209782145159)) (node (lf 11342766245) (lf 5704851481) (lf 3506535) (lf 11342766245)) (node (lf 105015642841239) (lf 16040911047) (lf 16912449571) (lf 105015642841239))) (node (node (lf 25840603766799) (lf 811075) (lf 8523817079) (lf 138553766936676)) (node (lf 981871590655615122) (lf 13893165199) (lf 3375385) (lf 981871590655615122)) (node (lf 15906349229) (lf 16980353243) (lf 3408255) (lf 15906349229)) (node (lf 66524279119897) (lf 909419) (lf 17047027838) (lf 66524279119897))) (node (node (lf 29139004465157) (lf 125908377182341) (lf 17114783927) (lf 29139004465157)) (node (lf 12819095703) (lf 14295916691) (lf 3522869) (lf 12819095703)) (node (lf 12953460911) (lf 69825364353055) (lf 109961363914776) (lf 12953460911)) (node (lf 139101174472891) (lf 9298226494919463764140) (lf 139650191573046) (lf 139101174472891)))) (node (node (node (lf 11074183301) (lf 69823216672799) (lf 2056437) (lf 1925187)) (node (lf 30238650343447) (lf 110514274869385) (lf 139105067180253) (lf 30238650343447)) (node (lf 125906229502117) (lf 1108007568553951430) (lf 3318163) (lf 125906229502117)) (node (lf 846776247694688404) (lf 13134604257418382426180) (lf 1376291) (lf 846776247694688404))) (node (node (lf 110512261111943) (lf 9371806279240076607646) (lf 7852564565) (lf 14227955796)) (node (lf 10330428896601853558792) (lf 15906513101) (lf 1148553160883421374) (lf 10330428896601853558792)) (node (lf 792726454291169416) (lf 14832853147) (lf 3359091) (lf 792726454291169416)) (node (lf 1107989974220161174) (lf 1892553) (lf 12886278208) (lf 1107989974220161174))) (node (node (lf 927837191354318991) (lf 1859779) (lf 8523800679) (lf 138553901154406)) (node (lf 51131384569883) (lf 14027448521) (lf 3490077) (lf 51131384569883)) (node (lf 11879702695) (lf 14832803997) (lf 83572547584016) (lf 11879702695)) (node (lf 12819341499) (lf 2056427) (lf 109963242962996) (lf 12819341499))) (node (node (lf 99516339626131) (lf 56630687899719) (lf 2039929) (lf 99516339626131)) (node (lf 1286297) (lf 1744981) (lf 3506487) (lf 1286297)) (node (lf 12953460905) (lf 17114587351) (lf 126454038577176) (lf 12953460905)) (node (lf 106115557138589) (lf 13503584176538449985582) (lf 116561118134336) (lf 106115557138589))))) (node (node (node (node (lf 1597573) (lf 139100905971885) (lf 16040714415) (lf 138551351017536)) (node (lf 117110136316053) (lf 127008023109831) (lf 17114833147) (lf 117110136316053)) (node (lf 864778000343957648) (lf 990909030104334484) (lf 3547567) (lf 864778000343957648)) (node (lf 12282405043) (lf 140202699612375) (lf 139648178307096) (lf 12282405043))) (node (node (lf 10134560903) (lf 140200686117047) (lf 2023603) (lf 16913031292)) (node (lf 118208171548823) (lf 1695949) (lf 1139548160517701820) (lf 118208171548823)) (node (lf 56628540203047) (lf 5839167561) (lf 3457381) (lf 56628540203047)) (node (lf 1098981675319459988) (lf 15906676901) (lf 13422362659) (lf 1098981675319459988))) (node (node (lf 110512261243017) (lf 12953575601) (lf 16980549861) (lf 14362173526)) (node (lf 17044376608787) (lf 8707854109071898083468) (lf 3227907) (lf 17044376608787)) (node (lf 128655344124076) (lf 1810525) (lf 3375485) (lf 128655344124076)) (node (lf 31339772813337) (lf 1876137) (lf 14362673238) (lf 31339772813337))) (node (node (lf 12013756563) (lf 117111747322053) (lf 7986667575) (lf 17046683755)) (node (lf 1302559) (lf 14027432081) (lf 3227943) (lf 1302559)) (node (lf 12819226767) (lf 139103053652125) (lf 10200834072) (lf 12819226767)) (node (lf 9224227824150620029082) (lf 15906676909) (lf 139650057355316) (lf 9224227824150620029082)))) (node (node (node (lf 106662426886276) (lf 9298010295745849426076) (lf 16040960209) (lf 14227767363)) (node (lf 117110136283269) (lf 8486466154191170060422) (lf 17114816699) (lf 117110136283269)) (node (lf 811043) (lf 1098999269653250196) (lf 3391821) (lf 811043)) (node (lf 12282388627) (lf 1827037) (lf 116558702215196) (lf 12282388627))) (node (node (lf 11208417415) (lf 140200551866551) (lf 9224480056518695862450) (lf 117661166649416)) (node (lf 118209782145171) (lf 1794255) (lf 8523735103) (lf 118209782145171)) (node (lf 100616656707719) (lf 5839069209) (lf 3408231) (lf 100616656707719)) (node (lf 93696104703966975552176150) (lf 13208400242012121219110) (lf 15435874339) (lf 93696104703966975552176150))) (node (node (lf 95117487743109) (lf 565315) (lf 16443547829) (lf 139652339056726)) (node (lf 120407194820755) (lf 14966989007) (lf 3514795) (lf 120407194820755)) (node (lf 12685025453) (lf 68725718556701) (lf 3539325) (lf 12685025453)) (node (lf 66524279136281) (lf 1646761) (lf 1925288) (lf 66524279136281))) (node (node (lf 29139004497941) (lf 117111478853765) (lf 16712130743) (lf 139654889193596)) (node (lf 10671579287) (lf 1728595) (lf 3391797) (lf 10671579287)) (node (lf 1450033) (lf 69825364451359) (lf 105563317338136) (lf 1450033)) (node (lf 68723570810909) (lf 139104127590605) (lf 12214689846) (lf 68723570810909)))) (node (node (node (lf 13221568645) (lf 69823350956087) (lf 811059) (lf 15301640259)) (node (lf 7822230220957683957892) (lf 5436416071) (lf 8389501021) (lf 7822230220957683957892)) (node (lf 95119098552453) (lf 122609976631447) (lf 3490133) (lf 95119098552453)) (node (lf 93091568007182266614972436) (lf 6913040483) (lf 10603749406) (lf 93091568007182266614972436))) (node (node (lf 40133852274697) (lf 140200551768223) (lf 8121131061) (lf 138551887888456)) (node (lf 6715326495144419672198) (lf 100344827939109294114897932) (lf 1148555360443678910) (lf 6715326495144419672198)) (node (lf 11879653543) (lf 8120868889) (lf 3539303) (lf 11879653543)) (node (lf 105015642742935) (lf 16040911015) (lf 17046683683) (lf 105015642742935))) (node (node (lf 43432789811215) (lf 1614019) (lf 8121147495) (lf 139653278580836)) (node (lf 981886983952629915) (lf 16040845519) (lf 3408153) (lf 981886983952629915)) (node (lf 8707709976289488437388) (lf 139103053766869) (lf 3441023) (lf 8707709976289488437388)) (node (lf 66524816023577) (lf 1941739) (lf 105565196386356) (lf 66524816023577))) (node (node (lf 46732801187861) (lf 8412670172896167502018) (lf 16577781975) (lf 46732801187861)) (node (lf 1302685) (lf 14698602707) (lf 3359031) (lf 1302685)) (node (lf 106114751766697) (lf 14967070935) (lf 116558433779736) (lf 106114751766697)) (node (lf 103916399665309) (lf 1957999) (lf 12885450816) (lf 103916399665309)))) (node (node (node (lf 13221666949) (lf 69823216607263) (lf 2007251) (lf 1597547)) (node (lf 47832447000599) (lf 14027399365) (lf 139104127525053) (lf 47832447000599)) (node (lf 125906229436549) (lf 999917328870719638) (lf 3514795) (lf 125906229436549)) (node (lf 1098981675319574692) (lf 13134604257418382426148) (lf 12080021539) (lf 1098981675319574692))) (node (node (lf 92918464454789) (lf 1581121) (lf 7852433461) (lf 15772319828)) (node (lf 10268893333) (lf 14832738501) (lf 8523849849) (lf 10268893333)) (node (lf 10994736881380318609442) (lf 14967070875) (lf 3391859) (lf 10994736881380318609442)) (node (lf 1107986125593821334) (lf 1892521) (lf 1376323) (lf 1107986125593821334))) (node (node (lf 7674638247921714299016) (lf 1613893) (lf 8523800663) (lf 139653412798566)) (node (lf 10478164998020038606868) (lf 1712335) (lf 3522845) (lf 10478164998020038606868)) (node (lf 12819243183) (lf 16980353229) (lf 116557896908816) (lf 12819243183)) (node (lf 12685107379) (lf 1941613) (lf 116560312827956) (lf 12685107379))) (node (node (lf 117108525670547) (lf 118211393167559) (lf 16712122612) (lf 117108525670547)) (node (lf 1581213) (lf 102762974726246480931749908) (lf 3522871) (lf 1581213)) (node (lf 11879653521) (lf 14967038111) (lf 10201423896) (lf 11879653521)) (node (lf 139101174472885) (lf 17114718439) (lf 117660629778496) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x702338c1cd0b75 0x69a0dcc1b9084e 0x6f20cec19d0842 0x8a40a341a7830e) (w 0x152c29141c18446 0x12a420e84a68447 0x11cc1c4831c894f 0x13de2a984f68953)) (q (w 0x12d2291c54b0a91 0x9e22a4c4250852 0xc1418483e5003e 0xbcc22484890942) (w 0xc3c20f83068ce7 0x12842148308860f 0x6140d6430f8892 0x121c25046758142))) (q (q (w 0x11cc19046778892 0x15462a985508cf3 0xc7e18f84250649 0xc2a192c37b04fe) (w 0x107433dc08f04de 0x1bc0ca467d8852 0x1114225866a8cff 0x1a0e21184a08d03)) (q (w 0x136a342c3970759 0x121c25244db8a96 0x1a2604383088d0f 0x1a2e2cc80fb0c09) (w 0x19da282c54b0a09 0x17542e985c907ca 0xba41ca45c98b8a 0x1a3e22586868d1b)))) (q (q (q (w 0x134e269853d0831 0x14f624382070949 0x6ac348c4f709d9 0x65e0e481968d27) (w 0x1416120850509dd 0xc8a34ac47b0379 0x110423f42838506 0x1a661bf83208d2f)) (q (w 0x128a34dc2670609 0x1144344469d890e 0x1a86142831e8d3f 0x10d417f46a386fa) (w 0x140e27b85028d4b 0x51a353c115028d 0x99c183417782ee 0x65e0c281968d53))) (q (q (w 0x1aae2e280870b71 0x1372356c3e5094d 0x112432044cf899e 0x147428544dd8882) (w 0x13ae09f82a509d6 0x18bc285c46d08fd 0x11042f1451d8c6a 0x4bc0df46af8896)) (q (w 0x1ace237847e8d63 0x20435ac18b0341 0x1ae622484a48d6f 0x112c35dc1ff0949) (w 0x72434981968d7b 0x1afe20f83228d27 0x1a4a360c2f10611 0x6f2349c18508b6))))) (q (q (q (q (w 0x112c25246c388ea 0x117c33646c58412 0xd94224830888bf 0x1b262a584ee8d8f) (w 0x129a311c623001d 0x147c27946cb87d2 0x8240d046cd8a2e 0x1b4609581b88d9f)) (q (w 0x145a369c22f028d 0x40c2ff45178a3e 0x1b5e1bb86a08dab 0x1484296c5530a59) (w 0x109421681be8db3 0x1b7636c83b08db7 0xe5236fc4890689 0x11d40df46e186be))) (q (q (w 0x1b96234847e8dc7 0x1b9e224835b0d0d 0x1282374c2d30815 0x3341a246eb8842) (w 0x108c25240cd85f6 0x6b426684f885f7 0x65c0e4818509de 0x1b3a266c45b086e)) (q (w 0x6aa277c1870896 0x134428d46cf842e 0x12d2376c4ff0626 0x150426346ef890e) (w 0x51a263c00109d2 0x68a378c1f9040e 0x6140c946a78d4e 0x132626584c88de7)))) (q (q (q (w 0x6841168151028d 0x8b60c381a70346 0x1ad2265c51f0a31 0x224277407d80fa) (w 0x13be244842e8113 0x51a28cc4670ce9 0x1c42c54675891e 0x58c0ae824a80e3)) (q (w 0x162e0c3819e82bb 0x13d227fc4d109fd 0x131c09f44d189a2 0x4fe274813e898f) (w 0x51a274c1f3028d 0x1a9a0fbc20503ee 0x8161ee842b03c6 0x1c227ac1510341))) (q (q (w 0x89c25b407180e6 0x19d61ee867480e7 0x1a9e2dd81cb0b79 0x12da35ac18d03cd) (w 0x9d418346f5890e 0xbd40c7842e8def 0x1bee17883208df3 0x832274c1fb09d1)) (q (w 0x1a440ca415182a2 0x1bf6178830a8d23 0x13aa37fc2f9085d 0xa8a380c0c90196) (w 0x110c23f470385d2 0x5040a1823a8e0b 0x1400180b88e0f 0x1c2e222850a8e13)))))) (q (q (q (q (q (w 0xc8a386c37b0639 0x1c3e23d80af05f2 0x1052388c0af0c45 0xdf425c43b7876e) (w 0x67a389c47b044e 0x1c560a181890242 0x1c5e0188033037d 0xfee1fc83fb09d5)) (q (w 0x4ca38cc0210241 0x1b6c0de871b82c6 0x1c5c38d471d885a 0x2b419181bf037a) (w 0x14962a185248e37 0x1c02299c53b0a65 0x154263471f80aa 0x3b406480c700a6))) (q (q (w 0xee40df405381d6 0xee605680558646 0x542263c53b0a4d 0x5460d181a103ba) (w 0x51a293c42b0341 0x89c0dd453b8442 0x97c1d1472188ea 0x1c961f284a28e47)) (q (w 0x114417880870615 0x626480008e4f 0x37c070804b0e01 0x13261bb831e8097) (w 0x17d2394c37d063d 0x106c03945f5897e 0x77411d4073883a 0x1b4e11986d28e57)))) (q (q (q (w 0x604396c1450419 0x47c0d14181829e 0x5940dd411f889e 0x121c11984b70e5f) (w 0x58c0df473188ea 0x51c0b1c187034e 0xeba399c4230916 0x58c3954735872e)) (q (w 0x13d40d1472b834e 0x1cde1be867889eb 0x69a39cc4cb0625 0xe5c1d8473b8da6) (w 0x8b4395473d84fa 0x8b60c381a102c6 0x1cf239dc4750e75 0x11d40d3473d88c6))) (q (q (w 0x1cc4378473f844e 0x11143594731830e 0x1d0619786348d67 0xc22298c5430a61) (w 0x7d40a3454386b6 0x51410747438402 0x141c27247458282 0x117e22c845e89cb)) (q (w 0x12f425c84050ce9 0xf9438c81a28e8f 0xc1c187842d07d6 0x1a26043835b0d12) (w 0x19d40a382310971 0x12ec21184bc8463 0x12461ee84908977 0xa42205c3d90815))))) (q (q (q (q (w 0x964146429184b2 0x97612e8398851b 0x9e213bc25704ed 0x964147427984ae) (w 0xe661eb83f4851f 0x4a21fac3d90dd1 0xf541fe41298216 0x65e21b819687fb)) (q (w 0x1a4a25ec44b0a79 0x1184367453d886e 0x81620e82048d27 0x19ca367c4250e39) (w 0x11dc1dc46738562 0xfee1ea83fa8773 0xa920edc50103b5 0x143415245018a12))) (q (q (w 0x142628782b6854b 0xb2a15bc511056d 0x14fc20c42cb8a26 0x76e2a981da8833) (w 0x1062284c54b0a11 0x147c26c44198a96 0x138e28f84e289b3 0x137a15bc51f056d)) (q (w 0x151428044df8a0e 0x139e2a084e68a03 0x3a156c2ad001d 0x95c007425b84b6) (w 0x141e2d2800e84af 0x3a286c61f001d 0x964007424d849a 0xaa6154800e84b3)))) (q (q (q (w 0x3a158c2b1001d 0x1864007450f8b82 0x144e306800e8a23 0x3a28fc611001d) (w 0x189c007453f8bf2 0x1516315800e8a83 0x3a2a5c615001d 0x15cc00745538c36)) (q (w 0x3e2ed800e8ae7 0xaca006c00d0565 0x2c1594007800e 0xace15586728017) (w 0x9022d2c47b0e35 0x90610a85190a06 0xc1c17a826f04b5 0x140e224835b0612))) (q (q (w 0x1c005800d0c45 0x28c12b45c18cc6 0x28c31145db8152 0xe0400545f98152) (w 0x554252460d86f2 0x8740e485188c23 0x13d410681a08c2b 0x1b0a30cc42b091e)) (q (w 0xcb4316461b8da6 0x5a411c461f8652 0x189e24386ef0972 0x98402682db0a11) (w 0x68a130c3e106a2 0x112c0c382db8232 0x1314261866e86a3 0x142620e861887c3))))))) (q (q (q (q (q (q (w 0xe0430cc2df0729 0x3ac38f80ec8c57 0x902339c0ed00ae 0x1462120c1eb038a) (w 0x8540e281850d22 0x2a4051850e8d23 0x1ba600e819e8d87 0x1c1238ac7150312)) (q (w 0x121c25c471988da 0x740a981208e37 0x1294215819f0342 0x10a4191471d894e) (w 0x1d26239871a8e3f 0x1d2e040808f0499 0x1a6a3a6c27f0951 0x23c184474f86c6))) (q (q (w 0x1a8605886a08ea3 0x19ea3a9c4e501d5 0x2d4388467b88a2 0x1d561f5869c8e23) (w 0x1bc23abc1870341 0x1d5a3acc3d902ca 0xe723adc44b03fe 0x7fc2c5475d872e)) (q (w 0x8412b475f8896 0x3400585108ec3 0xbc41414511800e 0x1d8e23d81a68507) (w 0x1bba3b2c09d035d 0x81c3aa47678806 0x3412c47558896 0x1c005854a8ed3)))) (q (q (q (w 0x92a3b5c649001a 0x1c44190476d844a 0x2d4191476f88f6 0x1d1a3b8c47b050a) (w 0xafc13c47738382 0x2043bac3090616 0x122c2514777800a 0x1bbc0b482308ef3)) (q (w 0x2da118c7550e92 0x1d56190831d0062 0xc2c15f800704f1 0x13fc29b477b8612) (w 0x1df60a9858a8a6f 0x5ee0bd8175028d 0x1da613f82850ed1 0x19ea3bfc08104b1))) (q (q (w 0xf6c12e478185e2 0xf6e040830a84bb 0x962374c6e90341 0xbc4142829b07b6) (w 0x9c151429b8f02 0xcee19d849087b7 0x124614280b5063d 0x19da3c1c2f904b5)) (q (w 0x6823c2c3e906c6 0xc720fbc08d03ee 0x9e214dc2f10536 0x49c0d547878582) (w 0xff2109c4650426 0x4ac0dd43fd8a72 0x1e261c3831c8a73 0xa323c5c3f7075d))))) (q (q (q (q (w 0xed61da878d85a6 0xd4c030800704b1 0xc4182830b06b2 0x1e4625f85d48f1f) (w 0x17423c9c4750de9 0x174a3cac6710796 0x17442258797898a 0x1e6608185bd0796)) (q (w 0x173c39884c30ba9 0x17443cc81870342 0x2fc08185bd0796 0x16f41e585d10f2e) (w 0x13142e847978206 0x40c2de83cb0f37 0x1e7e26085d48f3b 0x17423d0c38f0949))) (q (q (w 0x16f41e587a38986 0x1df425147a58206 0x175430d84870e62 0x1e5c3ce85d30f4a) (w 0x74c2dc81870f32 0x16f43ca83cb0ba2 0x1a723bec5cf0206 0x162c0c3861b02a6)) (q (w 0xf9409047958896 0x8ec0de479782a6 0x61c211848b02c6 0x112c3cb84a28f33) (w 0x1ba405f87950f32 0x61c2e781a10b16 0x1e5608180f90896 0x1e5e05683270b8d)))) (q (q (q (w 0x1e5c0b1846f0f45 0x1a2439885c50baa 0x40c2de87950de2 0x1df42e1844b0b9e) (w 0x1e5623786968e63 0x16f23cbc35b060d 0x1e542e881d30206 0x1712398c7310b72)) (q (w 0x1a242e38799864e 0x17442dc86af0a16 0x40c2de8671038a 0x1df42e187310b76) (w 0x1e76372879e8e63 0x171c05680550b49 0x16e40e285bb064e 0x106c20f8421088a))) (q (q (w 0x174c3be85c30f3a 0x15608185bd0e62 0x54408f86c3034d 0x1e6a08fc44f030e) (w 0x174c08185bd00aa 0x11d43cf40558e62 0xd641cc83b68d87 0x8409983070726)) (q (w 0x69c0dd81210152 0x6040a286c3023e 0x5440d081a3041a 0x1aac0c3845109ea) (w 0x4040e986710b72 0x174c07e81030b7a 0x47e02a85c50e62 0x174438284690f3d)))))) (q (q (q (q (q (w 0x16f402a85c5023e 0x15639885d30206 0x1a6208fc4bf0ba5 0xa406140a7814e) (w 0x2b41904181837e 0x2b436d8322841b 0xc84168828c876f 0x68c27a81208ce3)) (q (w 0x1aae22881a08d33 0x1cba361c1ff023d 0xbc4191472f82d2 0x1df601781328e63) (w 0x6ec030802f0a1d 0xbc4182479b837a 0x12e439786748f3b 0x1d5a33ac6d30976))) (q (q (w 0x1d5e0c386e90f36 0x174422883370b89 0x1e6e02a8569088a 0xdf43cfc3310b8d) (w 0x61c0fd84750cea 0x1542b481cf0b76 0x9b418246758b9e 0x19d436185d48f47)) (q (w 0xf2c19785c28ceb 0x142c2e380550ad2 0x19d63cd86750ba2 0x1b0e11384750ead) (w 0x16ec0e786e50ba1 0x1e6c02a85690d86 0x1e463c886c38cea 0x1543d2c3370ad1)))) (q (q (q (w 0x1e9e35985d10b8a 0x171a3d4c3cb0b85 0x17442e2850b0656 0x1e6c3d385bb039e) (w 0x4823d3c0550ad2 0x1ba40cf814d0786 0x1e9c3cd8705084e 0x4840a0823c829b)) (q (w 0x6840cf83c30e2a 0x174438284270dd2 0x1542b485bb039e 0x1eae1ad84a68e2b) (w 0x54c35985d1023e 0x162c1128221028e 0x19d43cd85cf0e2a 0x3ec3d386c30baa))) (q (q (w 0x1b0c0a6824a8d87 0xd6c17d414d8cea 0x1e442dd85d30eae 0x1b0c0a685d1039e) (w 0x19d43cd80550ad2 0xcd42e2414d8f4e 0x7542e8846f0e0a 0x5342dc81c70b76)) (q (w 0x17443d480550ad2 0x15a40a685b903aa 0x1acc353414d80aa 0x75c2e881d10b72) (w 0x1542b4814d0b7a 0x53605a873080ab 0xdec0e8c2dd0729 0x42c08681aa85f7))))) (q (q (q (q (w 0x92c3b6853a8357 0x16ee13783048a77 0x19d6182801f0611 0x3bc05b46a78886) (w 0xcfc19080650176 0x18a2359c34108da 0x34c0f284b90982 0x1b0e19f834301b6)) (q (w 0x17dc36180fd0b19 0x1c5634b86250206 0x1d5e25a83cb0769 0x1acc2b880a70e29) (w 0xcfc1a0832100ca 0xf0414646b388da 0x62c3b0471587a2 0x182a3c8c19d0342))) (q (q (w 0x16fa3cdc613065e 0x18c12647a787a2 0xd0422186a70612 0x1e9c3cd47ad867a) (w 0x1e9e1e685be8f37 0x16342cb80770d21 0xcfc1a180cd019e 0x3e436140cd867a)) (q (w 0x3f408185f70b1a 0x176431281ed019a 0x11fc21884450882 0x1eb430781030bee) (w 0x184c2f5879b0ae2 0x3e42b840cd8d66 0x146a218c32b019f 0x2841b983130ea6)))) (q (q (q (w 0x94c12884310b2e 0x31610b8467018a 0x31606287ad0c1d 0x183c19581030ae1) (w 0x18a406285f70f5a 0x1acc30980cd08d2 0x101425d40c58bd6 0x1d2c2288308819b)) (q (w 0xcf41a083370c1e 0x3ec03280b68657 0x184a1b9c3410e6e 0x15c41b984318662) (w 0x188425f86290206 0xcdc3074373818a 0x18c00f8090888b 0xcf41a08309060a))) (q (q (w 0x183c22484a50406 0xd0c1b98625066e 0x40c2b8832b067a 0xc1a195c0c50c42) (w 0x16321b9c08b04de 0x7a4101819500de 0xe7223fc625094a 0xf7c1f286170866)) (q (w 0x183a28dc255049e 0xba430582b30666 0x1a4619e833f072a 0x1ace06286210c4a) (w 0x1aca361c4c50c41 0x188419585f7098a 0xffc25a40c5818a 0x1314312432b88e2)))))))) (q (q (q (q (q (q (q (w 0x1d2e26186288d67 0x1cdc3a5475388e6 0x3f406a80650f37 0x3523a9c753014e) (w 0xbe43d6c0fd01f2 0x1b0c31247538ea6 0x183c30585030d87 0x1eb40318329065a)) (q (w 0x3143a9861308fa 0xe0425d45038bee 0x9323d7c4030ea7 0xb7c3d8c00d000e) (w 0x65436686a48f67 0x94c0c2807703d6 0x1a9621a81cd049e 0x652366c1190b7d))) (q (q (w 0x7f406c47b580ee 0x40c28141fd83c2 0x1ede23b83228a07 0x11e2df80470185) (w 0x9323d9c2e50f65 0x78406b46cd8d9a 0x1ee60d080fb01fe 0x19c3dc84510889)) (q (w 0x182c3c0861280cf 0xcdc19c83310c1e 0x15c403386cc8f03 0x672033c0c50a06) (w 0xf3c2df41fd83fa 0x323dcc60b0d9b 0xc94228830906b2 0xcc4307860b0c26)))) (q (q (q (w 0x1a403283370672 0x314033861d03fa 0x932033c5030ae2 0x15c403380630f02) (w 0x22c22240678a06 0x1e0607d80d483fb 0x934031857103fa 0x7f628180c500c6)) (q (w 0x10a429584d108fd 0xd6c18783090a36 0x124c21b8185039e 0x12541ce447f8892) (w 0x13b427884d3098e 0x11fc31281ef032a 0x94c07f858d00de 0x73c22d8255049e))) (q (q (w 0x17ac0c285030ae2 0x185c03385d9086e 0x140c2b8844503fa 0x7f607d80d680cf) (w 0xdf43b9814301fe 0x93e062861d08e6 0x11fe1f287ab0889 0x11fc0f0820303f9)) (q (w 0x93c31484bf0c4a 0x31403385030ae2 0x19e28185710862 0x19c062c6b30bed) (w 0x7f6224854280cf 0x18c03483370c1e 0x1a603385030ae2 0xbc4224835b0b75))))) (q (q (q (q (w 0xcc4307860b0c26 0x140c2b883370672 0x19e034824d00ce 0x1a619082d10645) (w 0x61404e81c70359 0x10c63d38620849f 0xafc185406780ce 0x18743d9447f8612)) (q (w 0x146423386ec892b 0x165c30982150142 0x94c128838506fa 0xf2c30544c786d6) (w 0x87412744d3864e 0x13c61ac8306849f 0xc618e80310641 0x2c4144c289063d))) (q (q (w 0xd841af80d50016 0x138c27e45038012 0x16ee01783228a37 0x108c13c82c10941) (w 0xf941f482788c2f 0x10ec0e281948d67 0x11243a74773830a 0x3623ddc2f10f67)) (q (w 0x3621a1c48b0686 0xd0c25281e10d22 0x19c004844906b6 0x183a348c7a70c42) (w 0x188434887bd8652 0x1292348c0fd0f4e 0xcc42b847bf8852 0x1a463d386210d22)))) (q (q (q (w 0x1f0619f837f01a9 0x111625284490889 0xd0c07d80d303c2 0xcf428143438012) (w 0x187407f87c10686 0x18a21a1c5710012 0x7960f284c30e92 0x36600487c101b2)) (q (w 0x17dc00487c103c9 0xd043cd41e58686 0x2c41a185f701b2 0x2c600481e501a6) (w 0xc206cc4730461 0x11120f2c4230852 0x15c40f2836101c6 0x188434886130162))) (q (q (w 0x1d2a058c0670f4e 0xd0c2fb80b106fa 0x184c3d3862100ce 0x146c0d640b18d22) (w 0x243d6423181d6 0x40c26185f68687 0x1cdc281c629088b 0x2ac1a183410a37)) (q (w 0x19c34886130162 0x1a82058c7a70c42 0x2c4361434186fe 0xcf434640b18f4e) (w 0x17dc0048781067e 0xa8a033c0670162 0x19a134c2e304d2 0x19e05885f701fe)))))) (q (q (q (q (q (w 0x15c403383390c15 0x188405885f70206 0x13142fb40678f4e 0xcfe00584948163) (w 0x184c1a1c2f10d3d 0x1ee4199832d0c1e 0xc9436b800a892b 0x1a861be83948d23)) (q (w 0x12542b883390f71 0x2c608180b0892b 0x2c3d846c38ae2 0xf961f287788daf) (w 0xcfe16f861d067d 0x105236bc61d0dad 0xd6c062477982be 0xccc2b8860f0206))) (q (q (w 0x1254366860b0672 0xa260558288818b 0x9a4348449586f6 0x9a601d80ab050a) (w 0x1c92348c3770dbd 0xdec36b46cd888e 0x12341a2472586ee 0x1eb6179878186f2)) (q (w 0x13e23d8c03104b1 0x26c0d684810832 0x11cc39b8211096a 0x94c178837b0976) (w 0xcc436147b984aa 0x18a420187b90c26 0xd6431286d7097e 0x61422d835b06a6)))) (q (q (q (w 0x17da361c4370392 0x3f4081858d0d4a 0x1b0c30783370ae2 0x19d4126458d868e) (w 0xc7405580a50836 0x15c430982f1063e 0xb343058339065a 0x16341ca82cf05ba)) (q (w 0x1bb430a42cf8bb2 0x18a430986158142 0xe0c1c0837b0b2e 0x94c12882cf06d6) (w 0x1852167c5d908b6 0x94622d825304a2 0x17da067c331019d 0x94431484c70206))) (q (q (w 0xcc42b880cf0b2e 0x17ac06285d90392 0x11142b840cf86d6 0x18943dd860b0672) (w 0xddc31486d7097e 0xb3c067861306fa 0x1282067c5eb018a 0x131e18282518852)) (q (w 0x185622482b9057a 0x185436b82f30dbd 0xb943d6833e8d4b 0x1a9431284bf0c52) (w 0x19c16780cf072a 0x17ac06285d90b1a 0x13e410e81ac819f 0xc8420c85970136))))) (q (q (q (q (w 0x18a42118481014e 0x94c17b8781068a 0x61422d806704aa 0x17642c684370392) (w 0xca430985eb018a 0x33c30783370ae2 0x19c0e886d680cf 0x17ac06285d90b1a)) (q (w 0x33c30783330c16 0x183c19486130e4a 0xdf42814067819e 0xcdc2b883290c26) (w 0xb8c1ca80cf0c1e 0x183c199860b00ce 0x3142ec858d019e 0x110428540678bd6))) (q (q (w 0x31610b81ac814f 0xc2033c0670861 0x1ec12640cf85ee 0xa3418e41ad810a) (w 0x94e04386c0842f 0xc8212ac26d0f39 0x121c389426d85ee 0x6060548180859f)) (q (w 0x2c63d380b10c41 0x1b5c1af83f30941 0x1d2437786d305a6 0x10a4033847b0c3a) (w 0xc5618a82f7083e 0x18a43d384450c41 0x2c43128315067f 0xc543948502862b)))) (q (q (q (w 0x19c05687a70c42 0x2b439b833e862b 0xc1218ac067062a 0x1ef419fc35b0892) (w 0x2c431287a70c42 0x1b5a20cc3150c26 0x19dc179862b07d2 0x1064194860f06b6)) (q (w 0x40c2fb84c30c52 0x2c431287a70c42 0x19da058c3150c26 0x4c40df441986b6) (w 0x21c22881a28863 0x176c39d8502888b 0x114422284f50042 0x61c058861d010e))) (q (q (w 0xa74387448180ce 0x11ec0c080c30ec2 0x40c3834181815a 0x1a8c1a0812f0242) (w 0x60403c876104d2 0x69c058861d0042 0x2b40c3847b037e 0x1cac0cf412180ce)) (q (w 0x1a8c1a0841f0206 0x2b423d81870ee2 0x5c00f80c28303 0x1e414e80c2802f) (w 0x60400b824d0e1e 0x184c30580ad0242 0x120430783290666 0x146a090c0b100ce))))))) (q (q (q (q (q (q (w 0x2b400b824d05f2 0x1e6a0c0c0b100ce 0x3f42fb80970602 0x19c05680170206) (w 0xeda00bc0090162 0xa623d80290056 0x60401480170185 0x5e0908067015a)) (q (w 0x8ec02e838103a1 0x6e401a818d02ce 0x4bc2df4029837e 0x11d43a5403580ce) (w 0x1e043a5405d80ce 0xa040c686d701a6 0xd402e8029037e 0x3f418083030bee))) (q (q (w 0x30c07c81030202 0x176c13380090076 0xa6058806704de 0x176c01481ad008d) (w 0xca4305860f04de 0x19c00b8613065a 0x11bc38240178162 0x1884269860e8053)) (q (w 0x1c1418a8613002e 0x19c00b862108de 0xd623d86fa802f 0x1d9a01dc37d0969) (w 0x3428f40478702 0x17631f800b000e 0xc7c190828b0f05 0x5c40bb409788ee)))) (q (q (q (w 0x48623c81ba8163 0x15ca0bbc4770505 0x1604003800b001a 0xd5417b86908303) (w 0xb74171800a834f 0x7463698792835b 0x12840aa81dd028d 0x4c09e423b894a)) (q (w 0x5409e40138036 0x113412a401b803a 0x11cc17b8788849b 0x9a6056831e84ab) (w 0x16b2140c3590d35 0xf342ce42838236 0xc061128538853b 0x42c231827d0761))) (q (q (w 0xee42d24303821e 0xd061e7859c862b 0xb6e228808f05b5 0x16ca1dbc0b50d61) (w 0x6ea1dcc29d097e 0x68c27a81350da6 0x11be23a81870b62 0x16ca240c37d04d1)) (q (w 0xe8a269c29d098a 0x140e087810904c6 0x4ac09b84e90495 0x168c11387210b3a) (w 0x16c41dc85b709a6 0x4e429d4137830e 0x16c40ff875f022a 0x6fa28dc1370b6a))))) (q (q (q (q (w 0x20c283812f0152 0x61c23a846f00f2 0x11be09b85b50896 0x16ba28dc51b0b39) (w 0x10340e8453b8f16 0x130c2db84bd0cee 0xa742d985b106b6 0x146c2d181370b6a)) (q (w 0x12f619b85a8826f 0x4de14e85b3026e 0x16da2c6c08306a1 0x159c23785978986) (w 0xa742d9859d026e 0x168a09bc51b0b46 0x40c2d1446f8986 0x3400385068a37))) (q (q (w 0xfa434e45a58c1a 0x176628585b28b7f 0x94e225835b04a5 0x176e239837d0e35) (w 0x1a4c0d585b70422 0x73422d810d0216 0x1bbc1de853a8357 0x16dc2d3847306fa)) (q (w 0x13ec29984c30666 0x16a4087810b0356 0x40c2d1845b04a6 0x112c2ec81370b42) (w 0xc0c1e585a68a77 0x16a421e85028bb3 0xf2c34485ad0b4e 0x88c22583cd0786)))) (q (q (q (w 0x11ac2d785d90a5e 0xf0e29d85ab0d2e 0x1652235c42d0345 0x16842ecc0a101f2) (w 0xe8414145eb826e 0x10b412f83df088a 0xd6c2a18797061e 0x88c19485a9010e)) (q (w 0x43408581af09f2 0x119c225810f0212 0xf0c2d981370b42 0x14ec2d5859d0bd6) (w 0xa0c0e6851a8507 0xf0c2d981370b42 0x2c00685068507 0x27c2d543c3800e))) (q (q (w 0x43408581ab035e 0x159a04fc1cf08b6 0x1c8a222c283066e 0xbc42d6833f0866) (w 0xce42d585a7049a 0x11142d4835b0662 0x42404f84f90446 0x16841418567021e)) (q (w 0x1d942ca409f826e 0x14ac1ca838309fe 0x141c1d081ad0016 0x1d3c040825f0b5a) (w 0x19f42a1833f0f46 0x1aec1ef84290912 0x434085835b0f56 0x112c08781090b62)))))) (q (q (q (q (q (w 0xa0c2b381cf08b6 0x168c0ff81370b42 0xa0c2b384bd013e 0x27c19c85a6813f) (w 0x16aa04fc2830ace 0xf4428585a7065e 0x159c04f85b30b3a 0x9e204fc44b0506)) (q (w 0x134c2da41378006 0xcc42d941ad813e 0x40c2b34283853a 0xa7419c85b28743) (w 0x27c25f85b48867 0xa6a04fc29d0b66 0xcdc2d4837d08a2 0x169c04f85b708e6))) (q (q (w 0x16cc14185ab0866 0x6b42d183a1053a 0x6b60e9851a813f 0xa0e03780ff0b11) (w 0x75414dc3a10b45 0xcc414d43a183a6 0xa742d9429b898a 0x1b64281429b8536)) (q (w 0x11162ec81ae8867 0x6b604f81ad0b3d 0xc0a22dc3290b65 0x16bc2d685a70866) (w 0x10fc1e083c907a2 0x116c2ce809f0b3e 0x43408584448607 0xf2620287428783)))) (q (q (q (w 0x150a1e0c3c10acd 0x7a4224835b0f7e 0x1b240cb819300da 0x42408683c109f2) (w 0xa6c2da83030b52 0x167c14e85b3086e 0x16c42d24197813e 0x1c6c16b83e906f2)) (q (w 0x19dc0aa86d303a2 0x11242d884750d0e 0x168c2cb81d186b6 0x16a414d85b50206) (w 0x159c14e85b30606 0x16cc19881970b42 0xa742d983a1053a 0x16ca0cbc09f0b3e))) (q (q (w 0x118c2d784590776 0x16c41e14197832e 0xb5e1f584a68537 0x6b614e81ad0b65) (w 0x16dc0e883330b51 0x13dc0d584c30b42 0x16cc0cb85ab09da 0x168c1a085a7053a)) (q (w 0x16240f581930206 0x6b408180fd0b46 0x16cc21b8109021a 0x6ae04f859f053a) (w 0xa6a0d6c2f103f9 0xa7c30a82df0566 0x11241ad8305072a 0x16a40cb85ab05e2))))) (q (q (q (q (w 0x16cc0d58567066e 0x1eec2d341ab853a 0xa6c19b83390b52 0x65c2d5837b06ee) (w 0x7460d5829d0b66 0xdf42db810308dd 0x16d40d581d10ace 0xa742d981970b56)) (q (w 0x6aa0e8c4d30357 0x74428d429b8772 0x1684141853c853f 0x4240858211044e) (w 0x27c2cf829d0b66 0x13b429683ae8507 0x7bc2d7819308ae 0x12ec2c483f707fe))) (q (q (w 0x434085837d01fe 0x16ac21b810f0212 0xa742d981d5032e 0x159c141809f0b3e) (w 0xa6c2db81ab053e 0x15c204fc1d10b46 0xaec30a4017802e 0x42e22383e48213)) (q (w 0x1d42086c47b0299 0x11ec1db410f88a2 0x64e1ab82b2829b 0x1dda0cbc4870a11) (w 0x11440fb41ab88a2 0x7de225871c83a3 0x25604a80050131 0x1d7a04cc2f50355)))) (q (q (q (w 0x149c36241ab822a 0x11241b2808d0412 0xa6e12e842e8507 0x9e214ec2c1094d) (w 0xa7e23f80210752 0xace22c84630cb5 0xe5c181c27d0759 0xd9632885108683)) (q (w 0x119c39e8537035d 0xea6047877e8743 0xc7a1dbc2790619 0xc7a1dcc02f0066) (w 0x14a1e0c0270056 0x27c3804053813e 0x12e04f804a8787 0x21f2c09f07f5))) (q (q (w 0x27c3394001813e 0x4fe04f813e87f7 0x4a204fc09f09d5 0xeba094c13f09ce) (w 0x4fe29681af082e 0xbe423d80af0641 0xa7615f829c835f 0x1baa15fc3c90de9)) (q (w 0xcd42e143af8856 0xcd432043c98b8a 0xd220bc33907ff 0xa3418f4035815a) (w 0x5141054097812e 0x7ac3da41458282 0xccc31d4433887e 0x10c2222c61f0c5e))))))))) (q (q (q (q (q (q (q (q (w 0x214183443188f2 0x54151445984de 0x173a22dc26f060e 0x1df40de446782fa) (w 0x1ec12c446f8376 0x7c031825888f3 0x18e178833e803f 0xd6c22482f10ce9)) (q (w 0x134e36d8320897b 0xea273c4c30cc5 0xee1ec83dd08e6 0x18ca1eec031042d) (w 0xec324832d079e 0xf342e7403b8b9e 0xee01d866309d7 0x13fe20d8427033d))) (q (q (w 0xec33484eb09cd 0x180a233c4670c06 0xcc2dd44e78986 0xce019828c8a07) (w 0x18ca016c02d0519 0xf6420a82e90672 0x198c2c0846707ae 0x139c33143d789d6)) (q (w 0x40c1eb43d989d6 0x22e04586f687af 0x19a21ebc3d707b1 0x24a01dc3d70076) (w 0x24e3ad875f003a 0x1cca1ebc1ff03ed 0x8940a343d98076 0x119e01d81bd0442)))) (q (q (q (w 0x139e26184bf0c0d 0x1b4a0e1c4750385 0x3fc2b144eb8076 0x142608186008a0f) (w 0x144623a82270971 0x51a0e0c03b0381 0xec27441478076 0x146e01d874289d3)) (q (w 0x8b2293c03b0de1 0xec30d422d8076 0x1e01d80068a6f 0x32005c03b0015) (w 0xec06c400d8076 0x14ee01d877a81b3 0x5ea0e8c03b03a1 0xec3c7417b8076))) (q (q (w 0x150e01d87688a7b 0x2c211dc03b0475 0xec15f40b18076 0x3e003800e8077) (w 0x154a15fc00d0a81 0x154e003800d0016 0x3a2b3c3cf0ae9 0x1d1a007c00d0016)) (q (w 0x143a2b8c47509d6 0x3322c0c007001a 0x8de29380cd846e 0x162621381890c4d) (w 0xafe003800b057d 0xe8a2cac3cf0c6d 0x1dc2b543a3872e 0x15b2038c0710ac6))))) (q (q (q (q (w 0x1a3a2b1c1d7039a 0x13142b74237846e 0x167609786e28b2f 0x167e0b98179028d) (w 0x46e227811b0b15 0x1052227c2d30969 0x7e4293859f080a 0xfa425084a30576)) (q (w 0x16722cfc44b090e 0xe1411b459d830e 0xe160058580846f 0x1db42c0c221028d) (w 0x7fc0be85a18496 0xf3c2ea45a38356 0x48609881208b4b 0x160200dc1730035))) (q (q (w 0xf1c0914581844a 0x3ec2b745a7827a 0x16ae1e786308b53 0x9ae171826b0545) (w 0xc060c3830109d1 0x51a2d6c4070829 0x6840ce8189022a 0x16c626086048b5f)) (q (w 0x18122d9c0fd0b21 0x14b434245b58206 0x16ee195865a8b6f 0x173e1bc83810b81) (w 0x17661aa835f001d 0x494098873d0cb5 0x17de38b82588bd7 0x19b2301c4c10cd5)))) (q (q (q (w 0x3fc2c8460b8982 0x10ca307c34f0c1b 0x1702309c4f90d92 0x160a30ac35506be) (w 0x714062461b8b6a 0xfac0a340c5830a 0x5f41f585a08c3b 0x15a230fc4a70b43)) (q (w 0x57423746258206 0x118c18146278376 0x18c41e885cc8607 0x384026804a87a3) (w 0x38624586b48097 0x122314c3cf0ba1 0x2c2894633804e 0x146a31fc00d000e))) (q (q (w 0x42c0bd44018802 0xfbc1b384a08217 0x19260ee820a86cf 0xb6a219c1850865) (w 0x11840624651830e 0xd9e2238366818b 0xd0206cc38b01b1 0x11ec269434188c6)) (q (w 0x111e0c385888717 0x1f6225820900f9 0xe9435383cb04f1 0x128421283050582) (w 0x1104382842306b6 0x8241b081f6874b 0x129c245861c83ef 0xc9c3d44209894a)))))) (q (q (q (q (q (w 0xf3c2e88361879a 0x194c1e385d088c7 0xc9c231863489a7 0xfcc003432786c2) (w 0xfce29385ae86c3 0xfca231c329064d 0x118c2e243f38896 0xd5c1b183848b13)) (q (w 0x1fc17a86c68b5f 0x7600e83068c3b 0x112424386110ced 0xd541af805c8c23) (w 0xd5c1b185c08cc7 0x19a60af814686c7 0x1eca339c2b904f1 0x188a128c3e904a2))) (q (q (w 0xcc43a0467d80fe 0x2c00682568d13 0xcfa347c27504e2 0xf342e1469184f2) (w 0xd8c1a285c08d27 0x1c6c25d84250806 0x51c0f08785090e 0x121c22486110476)) (q (w 0x158401b863486c7 0x5040a1823c8d2f 0x8040e0803a8d37 0x1a763c3830c8077) (w 0x1a960a081430471 0x2c12d80910619 0xfbc347800d000e 0xb0418343ef8892)))) (q (q (q (w 0x174419885688583 0x38c10546a78206 0x17543c0820b83c2 0xcaa358c2f306b6) (w 0xfac35846b586f2 0x1aee1ad862a8d63 0xfa435883850baa 0xd6c33b85d48d63)) (q (w 0x130c2de46778d62 0x174435386770d63 0x174435885d48cef 0x1a9c22486770d0e) (w 0xd6c1eb467786b6 0x20434e46a78cee 0x1e0434680d3000a 0x1aec1c282f306f2))) (q (q (w 0x17543c28419046e 0x7e41ad82830892 0x17541ad84490d0e 0x174435386770d62) (w 0x118c24985c883f3 0x7fc358835b0736 0xd6c33b81f90d5a 0x146c10441f98ba2)) (q (w 0x8a611487528413 0x40c198832d0acd 0x1c2431985a6846f 0x160409586d1079e) (w 0x5040be80fb020a 0x8de11b81f88737 0x1066198832d0ae9 0x40c2c183cf0d11))))) (q (q (q (q (w 0x18e211bc1f9046e 0xf3c0c9863f0f0a 0xb941ca4567865a 0x1404083b68b93) (w 0xede179878101a6 0x18e2319c3310ae5 0xcb42fd4677865a 0x159c26183cf0d3b)) (q (w 0xd6c31586768acf 0xa3c09b830c8cef 0x59c32482d901ca 0x109423884bb0476) (w 0x11c20186110702 0xd6c22484870d0e 0x9e2023c2df054e 0x21c3cb842d05b6))) (q (q (w 0x19da09bc35b0d3e 0x19d43484167879e 0x1a7216dc35b0892 0xf3c2b381670986) (w 0x82c14183b682cf 0x1e041b181e1019a 0x18442e082f306f2 0xd6c22487850d0e)) (q (w 0xe342e485c0819b 0x82e1ad80f90326 0x82c141c6890b05 0x7e40b38311019a) (w 0x3360fc83cf046e 0x17ac04d87390a69 0x82e2f881bb037a 0x82c05086ed0189)))) (q (q (q (w 0x19241df865b04fa 0xbbc25084a507d6 0xb6c2128429085a 0x194c1ad844901fa) (w 0xa0c2f186350c0a 0xa9c1b583830b32 0xc44023866d08be 0x33416f835b072a)) (q (w 0x11e0fc823702ce 0x59c02381370505 0x334153823703f2 0x7e41e381f9079e) (w 0x3362048228808f 0xe5209bc0610121 0x102c20a416785c6 0x1a3c1f784c683f3))) (q (q (w 0x96a105c35b0892 0x22c21483670016 0x1a3c105833f0c3a 0xe94023408b86b6) (w 0x1902105c589008f 0x118c0238311088a 0x11c1e6820a808f 0x1962023c20b079e)) (q (w 0xff2105c3d50682 0xd0439e850102b6 0x1124128420b8416 0x91429c422986b6) (w 0x8de21684250a36 0x1732128c37d0639 0x1b92141c659077e 0xccc2d5430d883e))))))) (q (q (q (q (q (q (w 0x1b9438b86610d9e 0x18f424083ab08f6 0x10b420f837d006a 0xcfe2f780ad0e6e) (w 0x107418e80310ead 0xdf423d86e5061a 0x1c4c2628600861b 0x9bc332853d083a)) (q (w 0x124413f850d097a 0x18c417886fb04a2 0x198419b83390c7a 0x6bc19f857f061a) (w 0x17bc323847b06fa 0x1432141c2830cce 0xbc418e430d801a 0xd062618508867f))) (q (q (w 0x140c16887150b99 0x6f421683210646 0x1c521b1c0ad08f6 0xc84191850305a2) (w 0x6cc285841f062a 0x6ce056847b06c6 0x6cc0df84210a15 0x19820d9c0ad08f6)) (q (w 0x6ce2f781b30682 0x1dc41bd83770619 0x1eec17884bd0d1a 0x199431e863106b6) (w 0xb4625f83370672 0x1c6431e833507a1 0xb462bf82d10cc2 0xb42186c41f0639)))) (q (q (q (w 0x17bc32382830366 0x93e230824e8367 0x1940f080e301a5 0xba40c9428381de) (w 0xc561aa868c85a3 0x18d21a0c2d10c81 0xbf418a8363882e 0x3e41ca85830682)) (q (w 0x1044250434186aa 0xd9e24483550882 0xd061aa83950682 0x18b41c0c4170aed) (w 0xcc0b681468707 0xabc136831f08ee 0xc54209840f088a 0x34407780f301e2))) (q (q (w 0x5541ca82d10682 0x12241aa84a1094a 0x3c6174844481a3 0xb441a080d1034e) (w 0x3c2068c355072a 0x107c1a280ef0642 0xd0416880d10836 0x3461aa83950912)) (q (w 0x3be0ea81c90ad9 0x34c18f80090519 0xa32078c1e10506 0x106c1ee40f38062) (w 0x129a078c0f1094a 0x9b414181c98822 0xbdc0d380f108ee 0xabc1ca80fd01a2))))) (q (q (q (q (w 0xd0618a83550912 0x11121dbc4c30c9d 0xd0618a82fd0682 0xe540d380e30391) (w 0xccc2ba40e386aa 0x104c12541c9866e 0x2dc06984a70442 0x9b401880650506)) (q (w 0xbdc0d380f108ee 0x3441ca8489055e 0x7221e8c35501fe 0x41a1a0c3150682) (w 0xd541ca82ed07a2 0x192a071c0e301a2 0xd541ca80e306ce 0xe54174834108c6))) (q (q (w 0xf342e342ed86aa 0x3121e8c64b06cf 0x17c40c281c50c26 0x18142c8866d018b) (w 0x2b425283bb0d5e 0xcac136809b0506 0xbdc0d380f108ee 0x40c07e831507a2)) (q (w 0xabc231834105da 0xbb606883550912 0xa0c25284c309b9 0xcac2fe826d0c8a) (w 0x3f407882d108ee 0xbdc0d380e30206 0xd541ca8489055e 0x18ea068c2ed01a2)))) (q (q (q (w 0xe5416880e3808e 0xba406882ed06aa 0xd12068c355072a 0x73c2f440f1884a) (w 0x80416b41a783ae 0xb461bb80d0839f 0x48e09e83a70245 0x106c252839b0a35)) (q (w 0xb4424483550d7a 0xf405c42d78206 0x6ec384818f0246 0x92428d812b0da2) (w 0x12942508201048a 0x1124071403d8d7a 0x18ec19b85788247 0xbb4231812285db))) (q (q (w 0xc9c26e41238892 0x40c16881230c96 0xf42e341238796 0x48c16880fb0206) (w 0xf6023848906aa 0xf416b80470b8d 0xde4288403d85a2 0xce43ca864a8247)) (q (w 0x40c16885790c5e 0x157c01b862c85af 0xf402382d6806f 0x168c1cd8208807b) (w 0x92a16bc44906b6 0x42c12542ed8162 0x1d7c0ff811d0b02 0x18ec0d780928217)))))) (q (q (q (q (q (w 0x7dc1eb835b071e 0x1e1a085c0470216 0x171403187ab02ee 0x6fc0a082010266) (w 0x1423d80af08ce 0x11c2e3818f0012 0x5de13f831c823b 0xbc425e809103f9)) (q (w 0x171407f85c703ef 0x4760858047023a 0xdec19f81af0f61 0x11ec17884bd0116) (w 0x4742e2803d0b8e 0xb5c085c0470216 0x91414e800c823b 0x2bc0d781bd06f6))) (q (q (w 0x168c07f81f7031e 0xf408e847b00c6 0xf3c13b411d8216 0x10c15641f7853a) (w 0xb7413f82a30922 0x18b2100c37b035e 0x198c30f42778672 0x19040fb82770402)) (q (w 0xda0fbc3c7014e 0x13cc26c80bd079e 0x6ec04d8183032a 0x91428d812b0da2) (w 0x10dc03781f703d2 0x41423d85df03aa 0x29c32080ff0b1e 0x24c0578466806f)))) (q (q (q (w 0xdc049c1870356 0x18ec2bb847b01fe 0xde023810b023a 0x35a049c47b0125) (w 0x2bc0de806b0442 0x42e23d818f05f2 0xe3c12c8361094d 0x47619283210646)) (q (w 0x47419180690065 0xd8a08ec47b007a 0x168425141ab866e 0x91408e8429083e) (w 0x10c40de8467037e 0x3ec085847b029a 0x146a08ec03d01fe 0xc820eac2450da2))) (q (q (w 0x108421681d50f42 0x47623d811d0856 0x7de0c681b505d9 0x79e12581e70161) (w 0xc7421783b304b9 0x96c02181aa8403 0xfc40a9813d0402 0x79c2c08247036e)) (q (w 0x11ec17e84a30f42 0x3ec07f80d5014e 0x10e0fb80b5007a 0x96408b801302ad) (w 0xe3c24e8153863a 0xcdc2e042778852 0x6dc13b82088547 0x2c412582250b02))))) (q (q (q (q (w 0x2d423d80430916 0x129c1c781528087 0x160412381b70b42 0x10c20e841f03ce) (w 0x42c06a847b03ee 0x2d401e80fb01fe 0xb4c0b64043823a 0xc7412c800705aa)) (q (w 0x1a0a9c35f071e 0xc741ca82cd057a 0x6ae17e81aa83cf 0x79c1bd83e9000d) (w 0xab415482a283cf 0x79e0a980a703ce 0xeba0fbc2630eb9 0x4ac0dd815303ce))) (q (q (w 0x914124851b046e 0x42c08e80b50086 0x3fc07d8093012a 0x11ec01b82fd007a) (w 0x2c412480e08087 0x1e841c540b1848e 0x4bc0ea842b0842 0x55a070c0b5029a)) (q (w 0x4e08b80130b42 0xc7c08ec2d30829 0xd7c1c783930302 0x35405885a1094e) (w 0xbf404980950216 0x36c11f85a9006e 0x6dc021803d0a0e 0x2c412585810026)))) (q (q (q (w 0x42c070857301aa 0xdc17e8093012a 0x141c06d823f0b52 0x3a2009c03d0086) (w 0xd241e1809f0436 0x6640258113069a 0x14ac27284d109be 0x5b40fb82c900a2)) (q (w 0x15d42bd857d0302 0xf1c1df83e9081a 0xebc0c183df079e 0x4ac0a9809b0376) (w 0x146c11b81d502b2 0x6cc00981e9048a 0x5c23d81a908c6 0x160c21a82cf0b0e))) (q (q (w 0x15740388565014e 0x354058856b020a 0x24c04a810b01c2 0x8fc2d4803705fa) (w 0xf4021850701b6 0x192c1e5862e8027 0x15e42318337066a 0x4e01b84630026)) (q (w 0x4c01b84630b8d 0xf61bd8176802f 0x5c05380130ba1 0x5c19b8036802f) (w 0xde1de8552802f 0x40c00980170ad1 0x1dac231805c8027 0x10e23986ee802f)))))))) (q (q (q (q (q (q (q (w 0x1a0a038c25700c5 0x106c18640938836 0x2c62398250812b 0x1c7a06ac0fb016d) (w 0x1afc25040db8846 0x2da06dc0db0126 0x10b423f40e18006 0x23436040e98842)) (q (w 0x130c2a2408d88a2 0x54e0c6817a8217 0x14fa0abc0470bc1 0xf3c28741778986) (w 0x6ce146833e8303 0x1bea0eac2cd0519 0x35419041e786fa 0xabc1bb81b281ab))) (q (q (w 0x2361ae808c8367 0x35416982270975 0x3561be8473051a 0xc1210dc4bf0a81) (w 0xdec018423788a2 0x9de1bb803084a3 0x61c39f802f0e41 0xa8e262864c805f)) (q (w 0x17b40e985e10b1a 0x1540eb8579039a 0xb3e054859c857b 0x2a605180a90a95) (w 0xa8a16bc0870d55 0x2a403c816307e6 0x11d416782bd0a96 0x15e42f685e1076e)))) (q (q (q (w 0x75c02a81cd03a6 0x73614f830a8153 0x51a00ec0210039 0x1c32010c467031a) (w 0x1822143c477050e 0xddc136429f87c2 0xbd404083088547 0x71428c42bd88a2)) (q (w 0xf342e942cf842a 0x150c13f800685bb 0x9c613884f085db 0xc8a186c3cd0b71) (w 0xc048431585da 0xc9e09b87748647 0x3e16f82e5001d 0x2ce23d80b30df5))) (q (q (w 0xa320a9c1530495 0x9e2067c255019e 0xc2415c82a1089a 0x11ec1064255860e) (w 0x9e61e785b8841b 0x10e20183890085 0xdf4068800f0729 0x1eda007c1570bb2)) (q (w 0x2bc0df428b8516 0x1772150c47b031e 0x1a1213cc2790672 0x2419142b987ca) (w 0xc1400f83448647 0xd062218304803f 0x12e411d81690ddd 0xd362248349890e))))) (q (q (q (q (w 0x198c06885c900b9 0x11c31d804306fa 0x131426186430c8a 0x7740a7866880bb) (w 0x7761d5820a829f 0x82e32684bf0c9d 0x13ba1b0c4c30c0d 0xce4317438f85ee)) (q (w 0xe6e344864b0832 0x61c27a85370459 0x15dc2318578845b 0x1904231864a874f) (w 0xd4c1ac83848767 0x79e23981e6876f 0xf0e1a983590b81 0x2ca1eac4510d6d))) (q (q (w 0xde406840b386fe 0xe6e05d839a81a3 0x48a0b3c35902cd 0xbdc13b4123891a) (w 0x7de21e81f684ef 0x161a06ac0d5051d 0x482147c585097e 0x123435a41218b02)) (q (w 0xf76262858487af 0x19fa1f5c1410e59 0xc21f7c43b03de 0x18fa1f8c47306fa) (w 0x18621f9c35306b2 0x11c2e943fd86f6 0x3ce07980948813 0x18da206c35d06e5)))) (q (q (q (w 0xcdc19c86430cf6 0xb74194866a881f 0x5763a2815c8823 0xb74335832d0b29) (w 0xa4221ac5d30827 0x2942a04291877a 0xd4c34f44378156 0x104c34c42f385e6)) (q (w 0xd0c183864d04e6 0x21c1ac80e904e2 0x10d4326427188a2 0x113c25443438686) (w 0x8141b0866f08e6 0xb74335810307d6 0x1e44209864d06f6 0x1c9c178837b0512))) (q (q (w 0xd742e984130c9a 0xbcc13882bf0686 0x17da102c451010e 0x9c60c3808300f2) (w 0x190c208870b0c99 0xccc3354289840a 0x190c1e786370512 0xbe439b4205840a)) (q (w 0x8142e94289814a 0xafe1e785c6840b 0x11ba1a1c273060d 0x107c07943618e5e) (w 0x55c021800e81e7 0x131426185e50bce 0x178a007c30d0bc6 0x40c2b5830d04f2)))))) (q (q (q (q (q (w 0xb2007c00f0bae 0x13a4007402d85aa 0x11f415f839a82af 0xb5608182798af2) (w 0x9e2186c47d0735 0xf3c22242798daa 0x3c438d43eb8b8e 0x3c6243837906aa)) (q (w 0x6140f585050329 0x18ac3b5441180ee 0xf3c199862e8827 0xd6c0688412886b) (w 0x19342cf84350c76 0x17fc261864f098a 0x3462e3800f05aa 0x1daa1f5c2fd07d5))) (q (q (w 0x51c3d781e101e2 0x1b9c3c286110476 0xfac31d844906b6 0x1934261864f090e) (w 0x3c616a85ff098a 0x3f41e7830d0af1 0x18ec37381450b8e 0x3440c880f107d6)) (q (w 0x130c262864f0c9a 0x3a068c2d50bfe 0x103c2c240f183fe 0x94400541e1840a) (w 0x109411641ff84ee 0x78c0a3422d883e 0x8ee1ac834283c7 0x3a128c0ab0515)))) (q (q (q (w 0xf2c3494197832e 0xc360b4840a8517 0x15c21a1c3590d51 0x57401043eb86fa) (w 0x160423d87630372 0x83c0ef846e8043 0x54c313415d8e8a 0x161c19b864482a7)) (q (w 0x5740efc1e1097e 0xef400a823b02a6 0xc5c18c800704d6 0xf3c23d837b06ee) (w 0x8405683eb0b02 0xe620f0c01301fe 0x61c0ae426b858a 0x92420a83bd06c2))) (q (q (w 0xda20aec2e90026 0xb161bd82fb067e 0x102c1fa82a7055e 0x9fc1bd82d8862f) (w 0x8040ef845285b3 0xe540da833b06a6 0x1c17b83770546 0xc5c20a83ed05b2)) (q (w 0x1604113822500b6 0x40c08282470442 0x3ec23d800302a6 0xba41de801301fe) (w 0xc5c20a405b879e 0x1604112824302aa 0x6d623d82e90026 0x10540ae8141062d))))) (q (q (q (q (w 0x50623d82e90026 0x55413581e10d19 0x9240a0415d8026 0xd820a0c0ff036a) (w 0xdf438984bb0856 0x5720efc47b044e 0x11ec0a98141078a 0x5061e783bd03be)) (q (w 0x5040da83c500b5 0xef41e780ff03be 0xabc13f82c480b7 0xca42e24141854e) (w 0x16c0a9c3cf0b8e 0xd64148845a82bb 0xc17482a702ba 0x1ebc003415d80b6))) (q (q (w 0xa3a091c2270246 0x48c081820b0662 0xa2c02d815d0026 0xcc41e7862480b7) (w 0x13602682b68247 0xbb2091c123057d 0x11ec057870f0546 0x9dc192800a82bb)) (q (w 0x6020dac47b016a 0x16c09181b502ba 0x10b405a86948247 0xfb40fc41818ee2) (w 0x8842c0822502f6 0x2d4351818102f7 0x5ea05ac2a705d2 0xbe439b81bd054e)))) (q (q (q (w 0x2d4154818f015e 0x2d623d82e90756 0x2d41e783bd0b95 0xe3401780b8816b) (w 0x3ec0818061026e 0xa9c07f81670686 0x1ca017c1530556 0x70c140813302ca)) (q (w 0x63c17a83cf077a 0x89c39f80910646 0xd0c07d8103071a 0xbc0a980ff02ce) (w 0x48c15382ab016a 0x12fc31c402f80b6 0x40c198857480b7 0x170a039c02f0c5e))) (q (q (w 0xd1406981430242 0x144c33a841d0842 0x18fc0d98377035e 0x11ec0ff80b307e6) (w 0x35402d40b585e2 0xdec14381af067e 0x4c31b81ff016a 0x3fc08182f108f6)) (q (w 0xe541be805a816b 0x1cc05a82e506b2 0x16e009802f0c6e 0x1ce31683370ae9) (w 0xbe081802f00b6 0xb5202dc2050b09 0x5541cc40b5808e 0x23c00e846a8173))))))) (q (q (q (q (q (q (w 0x7340d2410f821e 0x48625a85490856 0x107404a844f01e5 0xda2091c37d012b) (w 0xabc153839501fa 0x54e1bb83848267 0x48a0bdc5af0d71 0xa2c23482930776)) (q (w 0x171c38287988303 0x1b920d2c4690516 0x15a20c0c1a50302 0x1c642e38103065e) (w 0xf242b441a58516 0x69414582930206 0x6ce3478304834b 0xe2425482d30ddd))) (q (q (w 0xec0bd41b588e6 0x171c23982f1036a 0x3a01dc487008e 0x10a4185417b8dd2) (w 0xce42b441b5883a 0x170c0d285d10206 0x174408187a48387 0x5041db41cd834a)) (q (w 0x1e7c1be84730d1a 0x3fc0e685c50076 0x17540e181030ad2 0x102201dc1a50ba2) (w 0x174401d85c7097e 0xcdc2e84141834a 0x47a0e1c569034a 0x70c2e2803b0452)))) (q (q (q (w 0x73608181a50ba2 0xedc0e681530d19 0x50408181c30b8a 0x17141ad811e82a7) (w 0x6942e8803b0386 0x5040a982fb0206 0x236046800e8283 0x17541e581230dc9)) (q (w 0x11b405385d30982 0x54e0d285bd0776 0x174c26081810ba9 0x6942de85c7008e) (w 0x3240ed415382a6 0x69617286e08303 0xb441be8043070a 0x131426185d30baa))) (q (q (w 0x170a0e1c1530ba2 0x40c2b481410672 0x54c2e881c30b7a 0x12fc01d85bc8283) (w 0x5042e3403b898a 0x174401d85d3008e 0x1de425b403b82a6 0xe1c0674141880a)) (q (w 0x62c00740cf855e 0x62e042823a82a7 0x3a08ac115001d 0x68c007419f833e) (w 0x6860d0800e8347 0x3a0e1c1f3001d 0x21c00741cd83f6 0x6760ce800e810f))))) (q (q (q (q (w 0x3a048c1910121 0x204007407980f2 0x20e041800e8103 0x3a047c08f001d) (w 0x114400741db8896 0x46608c800e83bf 0x83a0c3c187001d 0x62400741e18322)) (q (w 0x66e0cd800e8313 0x3a0f9c207001d 0x162c00741f98d02 0x226044800e83f7) (w 0x3a100c4f5001d 0x149c007415182a2 0x58e0b1800e840b 0x3a103c351001d))) (q (q (w 0x26400740d981b2 0x82e3ac800e8133 0x3a0e8c1d1001d 0x94c007420f8d7a) (w 0x90e1d4800e844b 0x3a129c651001d 0x6440a2427789fe 0x9fe1ec800e828b)) (q (w 0x3a145c447001d 0x6442d342918602 0x46e08d800e8557 0x192203ec07d001d) (w 0x64404542af8322 0x4de0c881368117 0x3a15bc2d7001d 0x8dc00742bd857a)))) (q (q (q (w 0xafe385800e846f 0xc9a162c3d5001d 0x64419142d78322 0xb66179800e8323) (w 0x3a138c271001d 0x8b4007405b80b6 0x43e087800e845b 0x192a007c121001d)) (q (w 0x624217412181a2 0xf3401d42ed891e 0xbde19e80d685e7 0x6ce178844d0365) (w 0x19f2180c37b0785 0xbc43a6430b86e6 0xc661bb868c862f 0x194a191c37d0d19))) (q (q (w 0x99c32a8341097e 0xdec1bb83650452 0x93417886570d1a 0xc8c30442298646) (w 0x99c1a08605097e 0x93617887bb0c0e 0x99c1a084bf0c51 0xbc335432785e2)) (q (w 0x1eec14983270677 0xc9e17882670682 0xa4c193802f0cd9 0x107438982670682) (w 0x19d2193c2f10502 0x19b43118713083a 0xa4c017802905e2 0xcea017c2f10ee2)))))) (q (q (q (q (q (w 0x4e00980290526 0x18a400984bf005d 0xc9c0ae40138052 0x180c33640138026) (w 0x9341a083e10053 0x5741be87bb04ce 0xbe00982f1035e 0x1eec26183230cdd)) (q (w 0x9342628013049a 0xd0419180290026 0xbc43dd8267049a 0xbac083415d8026) (w 0x11640038377072a 0x11ec01e80b3081a 0x4e0ae801305e2 0x12fc038c0710a81))) (q (q (w 0xc8c2a287190c46 0xbc17887710026 0x1eec25f865c8027 0xbc191865e805f) (w 0xbec18c8036805f 0xd04017865a806f 0xef4178803704ce 0xa141ed8730805f)) (q (w 0x32429982b8806f 0x8c427d81130196 0x874127809d099a 0x12fc2cd85850b26) (w 0x2ce2d2818508ae 0x3bc05985f50be5 0x116423c40b380ce 0x1fc10d85448193)))) (q (q (q (w 0xdc1a187bb06e6 0x99c17882810836 0xaa2065c32305c6 0x4da077c45900f6) (w 0x59a0aec73108b6 0x57413d80b306fe 0x8dc3dd82b50026 0x3bc114832300da)) (q (w 0xbc4140841b006e 0xbc1a182e304ce 0x1304345402f8196 0xfbc27684f7049e) (w 0xc2c2c881c7030a 0x19ac2c1866d0be2 0xd043dd8013005e 0xdc0778323046e))) (q (q (w 0x99c17882810836 0x59a017c34305c6 0x32017c02f06d6 0x244192831f003e) (w 0x106c2118675026e 0xc5200fc02f05e2 0xde0ff80b70546 0xa1419284c90015)) (q (w 0x2cc18d868c8167 0x19d418282570197 0x4c17880370836 0x7c13640ef805e) (w 0x184192800d06ee 0x260178009057a 0x24077837f0d19 0x1cc406087028013))))) (q (q (q (w 0xbc40ff80c904ae 0x7e03d8459005e 0xc1412b80ab0165 0x116403d801f0836) (w 0x32a00fc02f05e2 0x3fc0bb4061805e 0x11cc03086230a8a 0x2403f837308da)) (q (w 0x3dc01b4061803e 0x7c004807f00c2 0x26017801305e2 0x95a009c4bf0a89) (w 0x106c0ff830704de 0xbc17880090612 0x9b40328344803f 0xf400f800d06ee))) (w 0x24184841b083a 0xea004c2f1005e 0x1f879e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1842008532686258180),(3,119860593524869),(4,120960709206217),(5,119860593524871),(6,119860593524883),(7,42374132442593370208579531068371271732),(9,9371603588666186768505),(11,981902380739707084),(13,788222854663676037),(14,120960574595205),(15,201),(16,76170259604968678054133910),(20,1144052860461187137),(22,126457260597391),(24,1108007568553951367),(25,1035941177416278183),(26,999917329071923353),(29,168),(33,140204712845519),(35,2072663),(37,386578382959305066761281567924922548912145),(38,1062185198098547110719674097681),(41,389300641935207681905832873525591345864708),(42,1376313),(45,138546787024920),(46,116556353404993),(49,139102651064516),(51,1491011),(52,1108003719927685270),(56,7933059298689079607420),(57,954873082366861384),(60,84122639949876),(62,139098758209588),(64,117107988783156),(65,84122639835188),(67,117108257234996),(68,1139511321575858228),(69,76473007681312884855603253),(70,118211795460148),(71,117107988668468),(72,5756068780064155664437),(73,139104798736604),(74,77078097902025242429808840),(75,67103316016415098771914884),(76,1026937826451808308),(79,262470492037476332793191841836),(83,16980582615),(84,963836846482661433),(88,140202162667718),(90,139102583791737),(92,1135037413527748797),(98,5030488230267736517742854200860694),(102,140201625657519),(103,9408947489558740263112),(104,14362288214),(106,5172583964825232356752957088350342),(108,1148557007630098484),(109,9335115471769801638038),(112,6715326495144419672197),(113,139102583947348),(116,117111747141780),(120,139101174472756),(121,74357977846845786440712392),(132,139102516814029),(133,9371603588666186735681),(134,968391031162069127),(135,1098999269652734004),(138,95119098552372),(140,92919806599220),(141,1031427681043161140),(142,1062963875161890992),(143,138549740429433),(144,16644751446),(145,9408947497805815668936),(148,32038674285319895036256262),(153,9298158928829083148441),(155,5756068781163868618805),(159,8377402724799867247089980629368854),(160,9408965512754483560623),(162,864795044049289269),(163,12483674284),(166,968374537145360519),(167,12819341489),(168,623995531359238160629116338228),(169,12013690932),(171,106115557081140),(177,1107986125392363572),(189,1098981675117879348),(192,1022575346974888866813080494109),(195,12282388532),(196,12550823988),(197,117111746928773),(200,702645114753835061),(201,139102919499976),(203,9408969986661927780404),(205,103914923008052),(206,103365100077108),(207,1098981675118133300),(208,1098981675118002228),(209,1098976176620339252),(210,16980361421),(211,864791192133902361),(213,136352864313369),(214,139102651064468),(217,8449599697538193727694),(218,138003005079700),(220,104465886920854),(224,140200686117036),(225,106115557187636),(228,109961364316245),(230,106115557072948),(231,139102986444973),(232,959364588843016244),(234,1035942826683719814),(237,16980549684),(238,59485508650031222213458178638443257922),(239,16443416628),(240,9298010295745312423989),(241,138001394286764),(242,138003609215111),(243,140202162692246),(249,139100905906228),(251,13134568225872584286281),(252,134698496884788),(253,1098981675453677620),(254,139102516822164),(255,1108003719927660679),(256,1098976177224319028),(258,139100905914420),(259,9334876752947507666996),(260,1139544860908855470),(261,1139542110049198132),(262,999917328870596761),(263,1139548159443738676),(265,93695551342177711003418671),(267,609136020754357694537387278470),(273,3416421),(274,1139528917520162868),(278,7785390790849267400756),(280,2393557084698699248605933741490198),(285,117111746887813),(288,26296534901074886576562205),(289,959376132037197876),(295,11437553313092724842521),(296,1040449725516685447),(297,959367337286344756),(298,66498779337650835523969156),(299,108311694327940),(300,109411205955716),(301,116008275722372),(302,15436906723),(304,126035128835749417312296977),(308,999917328065290393),(309,1135037413527888044),(312,9076694401206528942132),(315,135802303840308),(316,117655865049152),(319,9335183005420361007156),(321,12684845207),(323,127008023134415),(324,140202162200723),(325,77078356052838589326934068),(326,1035941177416278150),(327,1144052854018744344),(328,9076667382909313032244),(333,75566940623003356736667826),(334,139101979844796),(335,1144052856703139961),(336,118209782268051),(338,15053020595190753755202),(340,112709740839044),(341,53199082504204645391433781),(342,113809252466820),(343,7084410015748688412725),(344,120406322233476),(345,136354877857879),(347,959370086669557812),(350,120960574447668),(351,16711868468),(352,1067474072261730452),(354,117110606028852),(357,126941269766614630185615374),(359,11437373174605322559519),(360,16980336855),(362,117660697174102),(363,40546078788255499424924815049251389493),(364,120410818682932),(365,9335079439124156481736),(366,16913473660),(374,77078097897519442973646900),(377,249),(379,995397782834741403),(384,9150589484787306242168),(385,13208364209366475923529),(390,1144045712428351679),(391,1139540462862508180),(395,1148536116775346377),(399,122060220711062),(405,140204511650014),(415,1108007568553976006),(420,9408979023553902657756),(422,9408979023552426246357),(433,1117009269243183129),(435,16711860310),(448,1117009266021662793),(449,1117009269243445332),(453,999917327058518166),(455,76473634987712128990503090),(461,136353804779545),(464,2089338279360887753966861708214294),(465,13134604254669603110948),(466,16980582613),(467,117661972496408),(471,139104060407987),(473,136353804877944),(474,131405062922374),(475,121510330745000),(476,122060220457095),(480,122060220211335),(481,1117014217918627960),(488,14362280022),(491,17114652891),(494,1134990677101781016),(498,314470321470415540720478142508),(503,93091900048575593386844185),(504,140202162667655),(509,389300641935232441916208542080267184160785),(510,14765711567),(511,1117009263874088985),(512,1139542112867983549),(517,1144045712428351662),(520,2352969983477604501059297333346333),(523,136353669521433),(524,109961364316247),(536,1040432131183288470),(537,93090424349583742872231965),(539,9298127371192272715900),(551,9408965512753544028359),(561,712789),(575,1098995421161300116),(576,1148536115768516761),(586,118211392774279),(595,139104060407996),(605,140203706269886),(606,139102651064453),(613,3514711),(615,3514653),(617,16643981412),(621,3416349),(622,139104663568468),(623,3547421),(625,3514655),(626,3547423),(627,138551351042169),(629,140200551833772),(635,3383607),(649,900800198816596040),(651,3514709),(654,1098988268294946888),(655,954843394345042004),(657,3416445),(658,3449189),(662,3383655),(664,3449191),(665,3481959),(667,1148518522240204950),(669,604183655986723406334272274580),(671,864771401797632064),(672,1134987379439861884),(674,1143994578694602878),(676,140203706269907),(677,963850593599782998),(680,3383679),(689,819738703185846329),(696,140202632208556),(697,684627416702812184),(704,106115691372716),(715,864774699728445464),(726,1062963875161702575),(728,1116998269227999352),(729,136349710483484),(730,136349710483520),(731,15237542090120171921478),(733,9408965513853054943334),(735,1148557009576632508),(736,1117012568181407864),(743,1148554259388268664),(749,140204712845502),(763,9076694401208206639236),(764,9150409303414520447096),(769,1135043454063018049),(773,1144050653183541313),(774,136352394838044),(775,9150454324015550668885),(778,1139547059999326328),(779,626472320050801672095499067524),(781,136347495432216),(785,1116972980930379896),(789,17114562767),(793,5608467797629438206039),(799,981897982156275784),(824,609136020496080754009288392838),(825,1026935627428962436),(826,1098999269653364869),(828,1148539965200285846),(834,13208400242012121243718),(836,136352864329753),(837,136347495432222),(838,14899970249),(839,1031444175731146949),(841,16711745608),(842,968378385771675798),(843,9150485859658302169097),(845,1144019320927789214),(846,900825486711251008),(848,140202498253008),(850,864796144030818462),(857,1139541011276013700),(868,3416373),(869,139102986543292),(870,139105000005820),(878,13171506750016075644966),(889,93091568025198314727579684),(892,75566940623001156706558099),(893,1108007568553975958),(894,1098996520874180756),(895,75566940623001156840734867),(899,1144019871287582878),(904,9150553435095270719608),(907,1107994922022486151),(908,16711868629),(916,140202162569366),(920,1108003720128938134),(922,13208400242012121243686),(923,140202162667670),(938,609133602644441514852582883474),(942,13134604257418516668484),(951,74961592138865116760277112),(953,93091900089111838659616788),(954,73752887671172173986431108),(962,140204712829133),(963,1067478469435760772),(966,1076486768202145926),(971,139102516707476),(974,1098999269787607236),(981,139104060350652),(983,17114456254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2720930,get4 s2720930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2720930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xf3c2ea811f0ba1 0xc5c38c800906b6 0xbc1e783b6805f 0xe1c25a40098012) (w 0x18a017c473091a 0x243d584bd0d66 0x834056822c806f 0x18606883d0807b)) (q (w 0xa7a03fc1530341 0x11c32540b389ce 0x32620d80f28183 0x32e1b783750549) (w 0x92a077c35f0d95 0x1407040f38d36 0x2d605a80c0800b 0x7c070c3a50735))) (q (q (w 0x47e0b8803a81ef 0xc7a0aec37b01ed 0x3dc25e8167826e 0x40c0ae8395059a) (w 0x38207bc35b01fe 0x7c07b830905e2 0x59a070c35b0892 0x3fc1ca8309059a)) (q (w 0x15e41bd84bd05e2 0x112408180e1008e 0xccc2bb40e186b6 0x40c070801f0aea) (w 0xe9c053858281ef 0x3de08180f701c2 0x3840aec01f06c5 0x29c1b3416781ee)))) (q (q (q (w 0xcbc31d417188c6 0x59c0708171014e 0x7c0b3869301ee 0x59c19c80f682cf) (w 0x18b419b816682e3 0x3dc070801f02e2 0x3de02383d081c3 0x160a0b3c3770b81)) (q (w 0x5de081817182ba 0xfa420a83b501b5 0x17040c881370212 0xb440fe820302ea) (w 0x12f417880370412 0x7c30a81770892 0x29c07b810301c2 0x10041e940db81ee))) (q (q (w 0x129c1728249082a 0xe0207bc35f07d2 0x1ce039847d0666 0x42608180db003e) (w 0x12420a81650555 0x3dc3398787028e 0x80c124819105b6 0xb44045810503ea)) (q (w 0x12f4178803703fa 0x73c08182d500c6 0x11f4084835b008e 0x126070801f01b6) (w 0x38c15f81030705 0x2d2045c01f0092 0x95a05ac08b074a 0x12f414e82bd03fe))))) (q (q (q (q (w 0x108c21480b500c6 0x3c4045835b041e 0x6ac2c1408b8092 0x12415f80b58392) (w 0x12600f81030116 0x18ba06dc1190339 0x118c02483a7066a 0x7c081808b05fa)) (q (w 0x15cc13f86fe8093 0x7ec0bd825d022a 0x10c40ed82050236 0x11ec0b18187029a) (w 0x158c02a81d307ba 0x11c1ee408b8ade 0x15bc045857901c3 0x386070856e8117))) (q (q (w 0x15cc0bd81db07b9 0x384054814d015e 0x158c0e9818700aa 0x6a070c08b0ade) (w 0x161410282070256 0x53405785730b2e 0x61c02a83290152 0x22c2b7856303a6)) (q (w 0x5342b9401b81c2 0x11c09580a90542 0x74c1298187040a 0x15407083dd0ac6) (w 0x6e00d85770ade 0xea02ac3c70075 0xefc01d408b8262 0x116022803a81c3)))) (q (q (q (w 0xea071c1190075 0x45401d40db81b6 0xe601c803a81e3 0x3de03c81530345) (w 0x188a03cc07900fd 0xea03fc0a50156 0x10ac0d040a5827a 0xa4401d40ab883a)) (q (w 0x4561f384148213 0x4661d882950eb9 0x46e0c3814d0075 0x7ea097c12f0075) (w 0x11c2a0413181e2 0x4f4038854a827b 0x2c4085853e80e3 0x188c12d82590092))) (q (q (w 0x1c400b863f0796 0x150415682a90562 0x1c4199851e8163 0x29c2e040b18162) (w 0xac403880170162 0x5e15682a90a82 0x43a038c473019d 0x71421940b183be)) (q (w 0xf6081803c819f 0x48a04ac41b0129 0x714208410b88e6 0x8040f180aa821f) (w 0xea055c42b083a 0x45c01d412382f2 0x4f60be803a822f 0xea0a6c17f0075)))))) (q (q (q (q (q (w 0x4e401d415382e6 0x106020803a8273 0xea01fc03f0075 0x4b401d412b8256) (w 0x4ee09d803a825b 0x3a01dc1350075 0x12fc00b400f83be 0x5962628016826b)) (q (w 0x5c26281030a7d 0x5d6179862282e7 0xcdc2b9417382e6 0x147a0bbc17502e6) (w 0x188a0bcc1770e32 0x188a0b2c17902ca 0x6d209ac179026a 0x1cdc19580ff026e))) (q (q (w 0x95c09a854506fa 0x5dc28f82f102e6 0xcfa09ac1650a7e 0xbc4239837d01aa) (w 0x14fc09a80130012 0x5cc0bb851f02ca 0x4e0bc8623002e 0x15cc00983310a95)) (q (w 0x144a009c17502e6 0xcdc19c851f0012 0x5e0ba81730ae6 0x5c2a581730c65) (w 0x54c0a340d582ea 0x7b43b941358246 0x59e1bd816682cb 0x4da0bbc6710e61)))) (q (q (q (w 0x20c06d41378cea 0x17dc08681748107 0x436178817681b7 0xae013802b0e61) (w 0x6340dc812b028d 0x3520bbc53709d6 0xe4020813b01ee 0xf8c089839e81ef)) (q (w 0xb3408e41138876 0x81415d8140823b 0x121c1f485bf0942 0x10dc33c413b83b6) (w 0x1054070840a8283 0x2c006801682f3 0x5e1af8355000e 0x5c34680c90691))) (q (q (w 0x121c23980430656 0x11c06880c986fa 0xf6138803c82fb 0x7c26183330c71) (w 0x5f60be84c30c8a 0x5f419980490bf9 0x5f60be81030bf6 0x1ca0bfc1350829)) (q (w 0x47418e417d82fa 0x1ce0818072831b 0x17a0bec01f02f9 0x26408380d50056) (w 0x5ac0a28161044a 0x394245817f0816 0xb0c04984a106fe 0x1e1c3398785034a))))) (q (q (q (q (w 0xdc1fe868f05b6 0xd6c0d682f10892 0xb4403184bd0012 0x38402380d102fa) (w 0xccc2fd41618092 0xccc31b416b8bfa 0x1760b084c500ba 0x85a099c2df0265)) (q (w 0x5f6239837d07e2 0x17600f805d02d5 0x57c13a826b0239 0x57e35282390dfa) (w 0xbc401a8141017e 0xb4c25a848f01ea 0xce42c2414188e6 0x1ebc08586370282))) (q (q (w 0x5f419f862b03ce 0x11cc02e800905e2 0x5060b080b306fa 0xd405f815f01a9) (w 0x18ac17883f10512 0x123c0f387af01ea 0x11cc19f82d3096a 0xce42b7415f86fa)) (q (w 0x50426285fb02be 0xbc4004817d0216 0x17602e81610166 0x584262832d0c6d) (w 0x34434e805d01a2 0x176070801f00ba 0x90c06680ab0969 0xcfc0be83f105a6)))) (q (q (q (w 0x2ae1be847305e2 0xcfc25d82d302f9 0x172059c37d05e2 0xb5c055407380e6) (w 0x40c1238005022a 0x70411581d50806 0x2541f8817d01fe 0xbc40f3833f0166)) (q (w 0x1cc02e837d08e6 0x33420c80d0819b 0x1062066c05d0206 0x352068c0d10206) (w 0x1e006800b000e 0x384066400b85be 0xb941f68414801b 0x63c04880e8819b))) (q (q (w 0x1cc05980d08123 0x174006822708ea 0x12fc31b400d81c2 0x1ce00681610c72) (w 0x1ca068c161051d 0x17408180d10672 0x4a006c01f001a 0x4c2009c0390082)) (q (w 0xc7201cc1db03e6 0x12ec21481e50f1a 0x120202ec4730972 0xf61be8473007a) (w 0x1ce0db814f0149 0x1a068c0ad0715 0xbe021813b005e 0x1a074c37d01a1))))))) (q (q (q (q (q (q (w 0x1e14021834d06ae 0x1416b411588e6 0x15413586a50206 0xd742478135023a) (w 0x100c31580f5096a 0xbc40be80950166 0xcfc0f38009022a 0xfc02f400588e6)) (q (w 0x15408382d7009e 0x8d41138035026a 0x79c002822f09d6 0x75401680b3012a) (w 0xd74239833f07e2 0xbc4070817d0c56 0x2140b940058012 0xd60d3801a805b))) (q (q (w 0x77c178808708fd 0x1ec1288174807f 0x39401b404f85e2 0xbcc3208085835a) (w 0x1204ac2f30c06 0x254059c66d06fa 0x18d204ac2f30c82 0x160c072c01f066a)) (q (w 0x25607e82f3012a 0x5e207ac707055d 0x3bc0a28107029a 0x59c01482e507d2) (w 0x8fc1bd837d06fe 0xb441fe80068053 0x143054115834a 0x454335834f0c82)))) (q (q (q (w 0xbcc04a80290b22 0x4dc1844131868e 0x122c205817e826f 0x6b425e84a1009e) (w 0xe441bd864109ba 0x13e08a816707d2 0x17c420a816f021d 0x38421f86950816)) (q (w 0x312087c3e9075e 0x13c087809b015a 0x3bc10c814501ea 0xdfc0b383910b32) (w 0x164411f811506f6 0x2541a3804f8956 0xbcc30182f30262 0x1c1eb8070812b))) (q (q (w 0x1a8431582e905ca 0xbcc04a866d018b 0x3740ca4095868e 0x87427c82310d92) (w 0x614230824f013a 0xdec0d940dd80de 0x64404b410f86ee 0xbc433a8309026e)) (q (w 0x2dc110824a812f 0xd1403280d30506 0x106c20e86fb0062 0xff417285c1012e) (w 0x190417880fb072a 0x19ac1a38591069e 0x254302813d0092 0x254302806581fe))))) (q (q (q (q (w 0x88c08940978526 0x2f40ec84d707ca 0x84125809b03c2 0xad41fb80cd0b02) (w 0xa543424021872e 0x88c296839d016f 0x3361cb84d709aa 0x1cc400180910e2d)) (q (w 0x2f404d8091821a 0x11ec24b8021019a 0x10ec31080dd0be2 0xd2c037836b027a) (w 0x41434b837f0b32 0x19ac2c8834f0c82 0x11742c182930092 0x154329865b0cda))) (q (q (w 0x254302809702ce 0x1be23d80908043 0xec406380250001 0x139429680eb01da) (w 0x44c2958521095e 0x11741fc83e5054a 0x15c1654025872e 0xa6414a821f013e)) (q (w 0x1564089839d0962 0x14bc29985310446 0x51c0ec80250e6a 0xf7c1f681250256) (w 0x6400a82c7014a 0x4400e82730476 0x17c4037809b0e22 0x11741cb8021038e)))) (q (q (q (w 0x10ec31086610cb6 0xdac3368483027a 0x15432982e5056a 0xdfc2cc834b02ce) (w 0x19040828561012e 0x1243358591069e 0xa4c1a380950c0a 0x181407f80e10b06)) (q (w 0xdf40324021812a 0x25430282930042 0x2430786408043 0x18d2012c0490cd6) (w 0x25430280250042 0x254302810305e6 0x93c345402185e6 0x6141f784ed09ee))) (q (q (w 0x71c30280490cd6 0x1420b40258b06 0x94002c66d06fa 0x18d4302860d0b06) (w 0x14c25683ac804b 0x151c10884e50a5a 0x126c0a4824b0a9e 0x4741ef826b0172)) (q (w 0x11741cb8395054e 0x194c32d81d5051a 0x9ec008805501c2 0xcfc018876f0136) (w 0x11ec31086610df6 0x4142b080ff0b22 0x1243358483027a 0x4617880fb0b32)))))) (q (q (q (q (q (w 0x153429685250231 0xf7c092849b0a8e 0x6400a82c7014a 0x1c4400e823b04e6) (w 0x196c037845d072e 0x7bc31a843b0042 0x194c07084830b22 0xc040b38391021e)) (q (w 0x7bc21d80210022 0x164409e80490cd6 0x181401285f101fe 0x142c18635082e) (w 0x1600f85830c6a 0x12f416b80290641 0x1432084dd05e2 0x2cc26080048023))) (q (q (w 0x18c1ad86168033 0x190426e8011097a 0x4400c866a8023 0x4602a80b50c82) (w 0x141ae80c50c15 0x160c0428416800b 0x19ac00283fe8033 0x18d42c180110032)) (q (w 0x462da8005803e 0x3241ad804f0cd9 0x13040594019800a 0x166200ec0190cd6) (w 0x40407c85610096 0x19b402786150592 0x188433080210192 0x96002859103d6)))) (q (q (q (w 0xbbc17f826309a5 0x19b41be813302fa 0x84c012866b0982 0x13cc27b84cf0a2e) (w 0x10fc03b80cf09da 0x1644010801d0c82 0x440e281850c6a 0x7da00ec0050cb6)) (q (w 0x194c1ef83970dba 0x6f407a86cd0946 0x107c216827b024a 0x9a406880f90852) (w 0x13c30a837b00d2 0x64336864108ba 0x4411f86350192 0x17c4056847b0cb6))) (q (q (w 0x182a00cc005003a 0x8600280ad03ce 0x120407481330065 0x84260866d06fa) (w 0x17c400880190cd6 0x7c0708005003a 0x4407e80048023 0x46060800585e6)) (q (w 0x192c00cc01f0d11 0x196a00ec583000a 0x12342e0402181c2 0xa603d802c804b) (w 0x1814016c1030039 0x13e07c801c8067 0x98420e81dd0b75 0x18d431086530eea))))) (q (q (q (q (w 0xdb41b880550cda 0xbd42b0805306d6 0x18840098041008a 0x28410a801d0cc2) (w 0x13f427184fb0a66 0x59403a806d0982 0x13e436486f30296 0x19ac21d81c5059e)) (q (w 0x166412081eb008e 0x192c2f88033009e 0xe8432d4045800a 0x15407081250ca6) (w 0x4440508185014a 0xb3c27c86c90de6 0xcc0e280050c96 0x19ac21d80450be2))) (q (q (w 0x1664120804702de 0x1432581eb009e 0x16cc31a85f10066 0x118c3204033803a) (w 0x143258033008b 0x182c3024033803e 0x4a42428180809f 0x14b418183b102b6)) (q (w 0x4441cb819909da 0x60c02a80a50ca6 0x5dc0df81490246 0x6e4108804f08ea) (w 0xacc011812f04fa 0x38403680290cb6 0x1432586610186 0x7ac07c85990352)))) (q (q (q (w 0x7401980fd0b22 0xa621d802d0c0a 0x6dc3d780250971 0x15c40918117014a) (w 0x130433684750b9e 0x19ac01485f90316 0x18d401686050022 0xe52008c01d0066)) (q (w 0x35c17b837904aa 0x130433681770286 0x7f4035866b01fa 0x1ec17a80a3031e) (w 0x3e400880130082 0xb4302801d0066 0x7c002864b008a 0x461ad83b2800b))) (q (q (w 0x1a002c2f30009 0x34002401385ce 0x7609581ba800b 0x2a012c35b0229) (w 0xdec0c6400b85ca 0x55a014c0070172 0xee413b80a5023e 0xb600280310782)) (q (w 0x1902018c4f7027d 0x140cf4033801a 0x13e00281a28083 0x732029c0050385) (w 0x140ce4057800a 0x1a6002808080cb 0x76a035c005011d 0x140ef406f800a)))))))) (q (q (q (q (q (q (w 0x1de002818680eb 0x66a03dc0050311 0x140fc4081800a 0x23e00281fa810b) (w 0x55a044c0050111 0x140a84091800a 0x25e0028204812b 0x65a04dc00502c5)) (q (w 0x1406c40a3800a 0x2660028098815b 0x742059c0050415 0x140bd40b5800a) (w 0x316002827e8183 0x1f2064c0050515 0x14046407d800a 0x33600282b6811b))) (q (q (w 0x16a067c0050589 0x1416c405b800a 0x3e002800e81a3 0x2c2043c005010d) (w 0x1417640b1800a 0x1e6002807881a7 0x3c206bc00501c5 0x1407b40d9800a)) (q (w 0x38e002813a81bb 0xe2041c0050105 0x1408d4039800a 0x3ae002810881d3) (w 0xba055c0050155 0x1401f402f800a 0x16002803c807f 0x19aa01ec183009d)))) (q (q (q (w 0xbcc2c140f185ba 0x3de179865a81eb 0x4a080c00d0c09 0x17c2009c05f05c2) (w 0x35202fc45508c2 0x42603a80cf0182 0x1a6034806b01a9 0x1d403580d7009d)) (q (w 0x1f404480d4821b 0x19606b806480fb 0x11ec07480eb0211 0x1ac032408980ee) (w 0x16a032c0cf01aa 0x10b43ba40cf8982 0x426006865281d7 0x15400682f30ca5))) (q (q (w 0x1c24a80d4821f 0x1bc077808300f2 0xb7c2d6407985a2 0x5e04b8017093e) (w 0x35c040807f0185 0x105406e80b3014a 0x4540b3839107d2 0x1e404b8153002e)) (q (w 0x16c0428017814e 0x341e880f50982 0x15e02b80f280b7 0x15417880990ea9) (w 0x40c179860480f3 0x16e02d800d01ea 0xa84062808b0535 0x30406a82f9015e))))) (q (q (q (q (w 0x1dc23d80e90072 0x4a01cc05500de 0x54c02c80930056 0x1e1c1618069020e) (w 0xd6c16d8193012e 0xdc25e8063035a 0x15400f82f1011a 0x12405d80e7082e)) (q (w 0x3c4053801f0c6a 0xdfc01284168027 0x7c31a80130b32 0x3402d80f1014e) (w 0x1304009c00d07a2 0xdac2a884b0804b 0xe5426a802b87ee 0x1e1c33980bd082a))) (q (q (w 0x1e7418480b100da 0xde02a82f100ea 0xe7c09384990095 0x135426d82230062) (w 0x1b408880bd09ae 0x43404887750082 0x109c1fb8407072e 0xa1c03c84150cb6)) (q (w 0xc0413583930592 0x1a5c01b83470786 0x1d417881050ac2 0x10e424184930176) (w 0x15c330806708c2 0x27425581a9027a 0x166407f8591043a 0x18d420b805501f6)))) (q (q (q (w 0x43c00f80250c0a 0xbcc009800d00b6 0x9241a98028804b 0x30403580b10476) (w 0x1d4178809901b6 0x18d42608605082e 0x17c403b847b003e 0x4c249800d00b6)) (q (w 0x1841798055004a 0x3f400d85828027 0x3a403e401b81fe 0x72c07885f1004b) (w 0x9401a403183ae 0x2ec01886050c0e 0x40426080ff0036 0x5c2c1401b81fe))) (q (q (w 0x5e067800d00de 0x19cc3c3830d0829 0x1d4255879d07fa 0x186a012c0550012) (w 0xe8a00bc017001a 0x155c1118531016e 0x31c06f40318aaa 0x32c13284990002)) (q (w 0x88c13083a3073e 0x61cb843909b6 0x12640f8804d013d 0x14ac29484df0096) (w 0x10e414a82970746 0x14bc39a8685024e 0xc4258836f0002 0xfdc0b4823d03b2)))))) (q (q (q (q (q (w 0xb2401684150222 0xf0c180826b0726 0x19841d58025068e 0x17c00d85910c42) (w 0x12ac02b8599043a 0x12433584390906 0x4f412581050ac2 0x8c2f881cb0c0a)) (q (w 0x194001877500da 0x15400482f100ea 0xe07080f68003 0xf8c1fd40018002) (w 0x5fc01585208047 0x19cc3c3875d072a 0x125c3ce80b104be 0x1d421c8483068e))) (q (q (w 0x5fa012c0550012 0x1b41ef83090726 0x136c291804b0936 0x1a401e402b80ea) (w 0x494096803b0362 0x1384076805102da 0x12b41fc802b09f2 0x1d4241821d07ee)) (q (w 0x204016402b82b2 0x109c086877501aa 0x26417880750eaa 0x8c3ae402d80aa) (w 0x156c2aa84e50446 0x874012802b0962 0xc17884390906 0x59c3ce82b504be)))) (q (q (q (w 0x914016836b0602 0x40f4809100a6 0x24082851d0ac2 0x188433080bb00ea) (w 0x27402f801b0b22 0x4f4024866b0b32 0x5c42f881cb0c0a 0x5405240018176)) (q (w 0x26c38880d7009e 0xe404b81530256 0x11ec03b80f1010a 0x5c2004c5b10007) (w 0x3400080090112 0x4c08780170176 0x17c426080028003 0x342c186050396))) (q (q (w 0x4c00080f901f6 0x192c05482788003 0x617980130002 0xc3c058801f0f0d) (w 0x15404380110f2e 0x40c3028311019e 0x400680450b06 0x617980010032)) (q (w 0x3aa001c0550211 0x2602a80cd0106 0x12cc00380c9071d 0xbc2ed804301c6) (w 0x97411f847300de 0x192c335866d0756 0x19b405680550002 0x4006864b0cd6))))) (q (q (q (q (w 0x46006866b008e 0xcfc051844f000d 0xdf42398087007e 0x145413d85b6800f) (w 0x1b405f82ff0e52 0xbbc2a4809507ee 0x4cc02e817d085a 0xcc131834f0216)) (q (w 0x7c31a8071000e 0x119407e837d0b22 0x19b42f885830c96 0x124c1d5823f001a) (w 0x400180110872 0x4d4014800e800f 0xdf419f82d3054e 0xbc41f8806908e6))) (q (q (w 0x34c0be807100aa 0xeac12e807505e2 0x7c23980110926 0x4006866d0c96) (w 0x7c31a841700aa 0xb02003c007001a 0x15405c815504d6 0x132c1b58312801f)) (q (w 0x14ec29a839505de 0xfdc20183030786 0x19b403a83ab0566 0x15431a827d0016) (w 0x1ec02740138002 0x4c20a817f0272 0x7c0058009001e 0x34407c85990142)))) (q (q (q (w 0x124c1cb8075010e 0xc00385830be2 0x1c0228011001a 0x7c0038689001a) (w 0x35405186f88007 0x1dc119801c800f 0x1a4003400988ea 0x23a003c47500ea)) (q (w 0x9c27580d900e6 0x1c09781bf0376 0x1dc03a810d016a 0x160a003c00908ea) (w 0x34001866d000a 0xcc09080e50002 0xc006866d000e 0x411f83ab04ba))) (q (q (w 0x1c019846300aa 0x974001800d0cda 0x154000823f0756 0xe179800d0042) (w 0x6000800d0cd9 0x38400f80ab0735 0xc006861b0c0a 0x186a000c0330002)) (w 0xbf4006800302ba 0x2f30002 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h44 h64 h80 h81 h92 h112 h116 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720930 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1541,(R u120 Z2839 120),Z4073⟩,⟨Z495,Z1798,Z3105,Z495⟩,⟨(R u112 (R u80 Z821 80) 112),Z2152,Z3589,(R u112 (R u80 Z821 80) 112)⟩,⟨Z1229,(R u112 Z2416 112),Z3935,Z1229⟩⟩,⟨⟨(R u65 Z71 65),Z1580,(R u121 Z2934 121),Z4097⟩,⟨Z531,Z1857,(R Z3205 u128 128),Z531⟩,⟨(R Z932 u81 81),(R Z2219 u108 108),Z3775,(R Z932 u81 81)⟩,⟨(R Z1337 u92 92),(R Z2564 u52 52),Z3985,(R Z1337 u92 92)⟩⟩,⟨⟨Z181,(R Z1627 u16 16),(R u121 Z2973 121),Z4121⟩,⟨Z593,(R u101 Z1937 101),(R u64 Z3268 64),Z593⟩,⟨(R u85 Z1060 85),(R u101 Z2320 101),Z3854,(R u85 Z1060 85)⟩,⟨(R Z1392 u92 92),(R u116 Z2682 116),(R Z4021 u20 20),(R Z1392 u92 92)⟩⟩,⟨⟨(R u65 Z434 65),Z1724,(R u57 Z3012 57),Z4156⟩,⟨(R Z697 u16 16),(R u120 Z2047 120),Z3462,(R Z697 u16 16)⟩,⟨(R u85 Z1159 85),(R u112 Z2371 112),Z3915,(R u85 Z1159 85)⟩,⟨(R u85 Z1481 85),Z2770,Z4040,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1545,Z2852,Z4078⟩,⟨Z502,Z1809,(R u121 Z3137 121),Z502⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2166 u108 108),Z3663,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1268 121),Z2425,Z3941,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z117 65),Z1588,(R u121 Z2940 121),Z4101⟩,⟨Z546,(R u101 Z1890 101),(R Z3210 u128 128),Z546⟩,⟨(R Z957 u20 20),(R u44 Z2226 44),Z3782,(R Z957 u20 20)⟩,⟨Z1341,(R u116 Z2583 116),Z3995,Z1341⟩⟩,⟨⟨Z189,(R u80 Z1646 80),(R u121 Z2978 121),Z4128⟩,⟨Z621,Z1958,Z3327,Z621⟩,⟨Z1076,Z2336,Z3874,Z1076⟩,⟨Z1398,(R u116 Z2688 116),(R Z4026 u20 20),Z1398⟩⟩,⟨⟨(R u65 Z450 65),Z1750,(R u121 Z3026 121),Z4161⟩,⟨(R Z745 u16 16),(R u120 (R u112 Z2054 112) 120),Z3521,(R Z745 u16 16)⟩,⟨(R u85 Z1170 85),Z2380,(R Z3922 u20 20),(R u85 Z1170 85)⟩,⟨Z1500,(R u120 Z2793 120),Z4050,Z1500⟩⟩⟩,⟨⟨⟨Z35,Z1553,(R u120 (R u116 Z2897 116) 120),Z4082⟩,⟨Z506,Z1817,Z3155,Z506⟩,⟨Z883,Z2170,Z3677,Z883⟩,⟨Z1288,(R u112 (R u80 Z2470 80) 112),Z3958,Z1288⟩⟩,⟨⟨(R u65 Z129 65),Z1595,Z2946,Z4108⟩,⟨Z556,(R u101 Z1898 101),Z3237,Z556⟩,⟨Z971,(R u44 Z2233 44),Z3787,Z971⟩,⟨Z1367,(R Z2618 u52 52),Z4006,Z1367⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1672 1) 37),(R u121 Z2982 121),Z4143⟩,⟨Z660,(R u101 Z1995 101),Z3339,Z660⟩,⟨(R u85 Z1107 85),Z2349,Z3880,(R u85 Z1107 85)⟩,⟨Z1406,(R u116 Z2693 116),(R Z4031 u20 20),Z1406⟩⟩,⟨⟨Z472,Z1755,(R u121 Z3036 121),Z472⟩,⟨(R u80 Z752 80),(R u121 Z2093 121),Z3568,(R u80 Z752 80)⟩,⟨Z1213,Z2400,Z3926,Z1213⟩,⟨Z1520,Z2797,Z4062,Z1520⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1563,(R u57 Z2929 57),Z4088⟩,⟨Z511,(R u44 Z1829 44),(R u64 Z3173 64),Z511⟩,⟨Z923,Z2214,Z3722,Z923⟩,⟨Z1313,(R Z2537 u81 81),Z3978,Z1313⟩⟩,⟨⟨Z175,Z1600,(R u57 Z2951 57),Z4113⟩,⟨Z560,(R u101 Z1932 101),(R Z3260 u128 128),Z560⟩,⟨(R u116 Z1028 116),(R u44 Z2243 44),Z3820,(R u116 Z1028 116)⟩,⟨(R Z1388 u92 92),(R u116 Z2630 116),(R Z4017 u20 20),(R Z1388 u92 92)⟩⟩,⟨⟨Z332,(R u101 (R u65 Z1698 65) 101),(R u57 Z3002 57),Z4148⟩,⟨(R Z669 u69 69),Z2009,Z3437,(R Z669 u69 69)⟩,⟨Z1129,(R u112 Z2366 112),Z3884,Z1129⟩,⟨Z1447,(R u101 (R u85 Z2742 85) 101),Z4036,Z1447⟩⟩,⟨⟨Z488,Z1761,(R u121 Z3040 121),Z488⟩,⟨(R u112 (R u80 Z810 80) 112),(R u121 Z2106 121),Z3574,(R u112 (R u80 Z810 80) 112)⟩,⟨(R u120 Z1221 120),(R u112 Z2411 112),Z3930,(R u120 Z1221 120)⟩,⟨Z1533,Z2823,Z4066,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1542,(R u120 Z2840 120),Z4074⟩,⟨Z499,Z1799,(R u57 Z3106 57),Z499⟩,⟨(R u112 (R u80 Z822 80) 112),Z2161,Z3614,(R u112 (R u80 Z822 80) 112)⟩,⟨Z1235,(R u112 Z2417 112),Z3937,Z1235⟩⟩,⟨⟨Z88,Z1583,(R u121 Z2935 121),Z4098⟩,⟨Z541,(R Z1866 u108 108),(R Z3206 u128 128),Z541⟩,⟨(R Z934 u81 81),(R Z2220 u108 108),Z3776,(R Z934 u81 81)⟩,⟨(R Z1338 u92 92),(R Z2565 u52 52),Z3987,(R Z1338 u92 92)⟩⟩,⟨⟨Z183,Z1634,(R u121 Z2975 121),Z4122⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 Z1938 101),(R u64 Z3271 64),(R (R Z615 u92 92) u108 108)⟩,⟨(R u85 Z1062 85),(R u101 Z2322 101),Z3861,(R u85 Z1062 85)⟩,⟨Z1393,(R u120 (R u116 Z2684 116) 120),(R Z4022 u20 20),Z1393⟩⟩,⟨⟨(R u65 Z437 65),Z1726,(R u57 Z3013 57),Z4157⟩,⟨(R u80 Z700 80),(R u112 Z2048 112),Z3465,(R u80 Z700 80)⟩,⟨(R u85 Z1166 85),Z2372,Z3918,(R u85 Z1166 85)⟩,⟨(R u85 Z1482 85),Z2771,Z4047,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1547,Z2858,Z4079⟩,⟨Z503,Z1811,(R u121 Z3138 121),Z503⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2167 u108 108),Z3668,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1271 121),Z2427,Z3944,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z118 65),Z1589,(R u121 Z2941 121),Z4102⟩,⟨Z547,(R u101 Z1891 101),Z3211,Z547⟩,⟨Z967,(R u44 Z2227 44),Z3783,Z967⟩,⟨Z1363,Z2594,Z3997,Z1363⟩⟩,⟨⟨Z261,(R (R Z1654 u92 92) u128 128),(R u121 Z2979 121),Z4130⟩,⟨Z622,Z1983,Z3328,Z622⟩,⟨(R u21 Z1077 21),Z2339,Z3875,(R u21 Z1077 21)⟩,⟨Z1400,(R u120 (R u116 Z2690 116) 120),(R Z4027 u20 20),Z1400⟩⟩,⟨⟨Z455,Z1751,(R u121 Z3027 121),Z4165⟩,⟨(R Z747 u16 16),(R u112 Z2055 112),Z3524,(R Z747 u16 16)⟩,⟨(R u85 Z1171 85),Z2382,Z3923,(R u85 Z1171 85)⟩,⟨Z1512,(R u120 Z2794 120),Z4051,Z1512⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1558,(R u120 Z2901 120),Z4083⟩,⟨Z507,Z1818,Z3158,Z507⟩,⟨Z901,Z2196,Z3683,Z901⟩,⟨Z1310,(R u112 (R u80 Z2476 80) 112),Z3959,Z1310⟩⟩,⟨⟨(R u65 Z130 65),Z1597,(R u57 Z2948 57),Z4109⟩,⟨Z557,(R u101 (R Z1904 u69 69) 101),Z3257,Z557⟩,⟨(R Z985 u81 81),(R u44 Z2237 44),Z3789,(R Z985 u81 81)⟩,⟨Z1378,(R u116 Z2623 116),Z4011,Z1378⟩⟩,⟨⟨Z305,(R u37 (R u1 Z1677 1) 37),Z2998,Z4145⟩,⟨(R Z665 u69 69),(R u101 Z1996 101),Z3341,(R Z665 u69 69)⟩,⟨(R u85 Z1109 85),(R u112 Z2356 112),Z3881,(R u85 Z1109 85)⟩,⟨Z1407,(R u116 Z2697 116),(R Z4032 u20 20),Z1407⟩⟩,⟨⟨Z475,Z1756,(R u121 Z3037 121),Z475⟩,⟨(R u80 Z753 80),(R u121 Z2096 121),Z3569,(R u80 Z753 80)⟩,⟨(R u120 Z1215 120),Z2401,Z3927,(R u120 Z1215 120)⟩,⟨Z1527,Z2799,Z4063,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1569,(R u121 Z2930 121),Z4090⟩,⟨Z512,(R u116 Z1847 116),Z3183,Z512⟩,⟨Z924,Z2215,Z3724,Z924⟩,⟨Z1331,Z2541,Z3979,Z1331⟩⟩,⟨⟨Z176,Z1603,(R u57 Z2953 57),Z4114⟩,⟨Z565,(R u101 Z1933 101),(R Z3261 u128 128),Z565⟩,⟨(R u116 Z1031 116),(R u101 Z2310 101),Z3830,(R u116 Z1031 116)⟩,⟨(R Z1389 u92 92),(R u120 (R u116 Z2678 116) 120),(R Z4018 u20 20),(R Z1389 u92 92)⟩⟩,⟨⟨(R Z347 u69 69),(R u101 (R u65 Z1703 65) 101),(R u57 Z3003 57),Z4151⟩,⟨Z671,Z2024,Z3452,Z671⟩,⟨(R u21 Z1142 21),(R u112 Z2367 112),Z3886,(R u21 Z1142 21)⟩,⟨Z1470,(R u101 (R u85 Z2745 85) 101),Z4037,Z1470⟩⟩,⟨⟨Z489,Z1765,(R u121 Z3041 121),Z489⟩,⟨(R u112 (R u80 Z813 80) 112),(R u121 Z2109 121),Z3577,(R u112 (R u80 Z813 80) 112)⟩,⟨(R u120 Z1223 120),(R u112 Z2413 112),Z3932,(R u120 Z1223 120)⟩,⟨Z1537,Z2824,Z4067,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1543,(R u120 Z2841 120),Z4076⟩,⟨Z500,Z1800,(R u57 Z3112 57),Z500⟩,⟨(R u112 (R u80 Z823 80) 112),(R Z2164 u108 108),Z3615,(R u112 (R u80 Z823 80) 112)⟩,⟨(R u57 Z1239 57),(R u112 Z2418 112),Z3938,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z101 1),Z1584,(R u121 Z2937 121),Z4099⟩,⟨Z542,(R u37 (R Z1888 u5 5) 37),(R Z3207 u128 128),Z542⟩,⟨Z936,(R Z2221 u108 108),Z3778,Z936⟩,⟨Z1339,(R u116 Z2579 116),Z3990,Z1339⟩⟩,⟨⟨Z184,(R u80 Z1635 80),(R u121 Z2976 121),Z4123⟩,⟨Z618,(R u101 Z1939 101),(R u64 Z3277 64),Z618⟩,⟨(R u85 Z1066 85),Z2325,Z3868,(R u85 Z1066 85)⟩,⟨Z1395,(R u120 (R u116 Z2685 116) 120),(R Z4023 u20 20),Z1395⟩⟩,⟨⟨(R u65 Z443 65),Z1728,(R u57 Z3014 57),Z4158⟩,⟨(R u80 Z709 80),(R u120 (R u112 Z2051 112) 120),Z3467,(R u80 Z709 80)⟩,⟨(R u85 Z1168 85),Z2374,Z3919,(R u85 Z1168 85)⟩,⟨(R u85 Z1487 85),(R u120 Z2790 120),Z4048,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1550,(R u120 (R u116 Z2886 116) 120),Z4080⟩,⟨Z504,Z1814,(R u121 Z3143 121),Z504⟩,⟨(R u21 (R u1 Z847 1) 21),Z2168,Z3670,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 Z1274 121),Z2434,Z3947,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z127 65),Z1591,(R u121 Z2944 121),Z4103⟩,⟨Z548,(R u101 Z1894 101),(R u64 Z3219 64),Z548⟩,⟨Z968,(R u44 Z2231 44),Z3784,Z968⟩,⟨Z1364,(R Z2615 u52 52),Z4001,Z1364⟩⟩,⟨⟨Z262,Z1659,(R u121 Z2980 121),Z4131⟩,⟨Z651,(R u101 Z1985 101),Z3331,Z651⟩,⟨(R u85 Z1103 85),Z2347,Z3876,(R u85 Z1103 85)⟩,⟨Z1401,(R u120 (R u116 Z2691 116) 120),(R Z4028 u20 20),Z1401⟩⟩,⟨⟨Z459,Z1752,(R u121 Z3028 121),Z4166⟩,⟨(R Z749 u16 16),(R u120 (R u112 Z2057 112) 120),Z3563,(R Z749 u16 16)⟩,⟨Z1180,Z2395,Z3924,Z1180⟩,⟨Z1513,(R u120 Z2795 120),Z4055,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1559,(R (R u120 Z2909 120) u128 128),Z4084⟩,⟨Z508,(R u44 Z1820 44),(R u64 Z3160 64),Z508⟩,⟨Z920,Z2207,Z3707,Z920⟩,⟨Z1311,(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3961,Z1311⟩⟩,⟨⟨Z139,Z1598,(R u57 Z2949 57),Z4111⟩,⟨Z558,Z1905,(R Z3258 u128 128),Z558⟩,⟨(R u116 Z1019 116),(R u44 Z2238 44),Z3791,(R u116 Z1019 116)⟩,⟨Z1379,(R u116 Z2626 116),Z4013,Z1379⟩⟩,⟨⟨Z308,(R u37 (R u1 Z1678 1) 37),(R u57 Z3000 57),Z4146⟩,⟨(R Z666 u69 69),(R u101 Z1997 101),Z3432,(R Z666 u69 69)⟩,⟨(R u85 Z1111 85),(R u112 Z2358 112),Z3882,(R u85 Z1111 85)⟩,⟨Z1410,(R u37 (R u21 Z2716 21) 37),(R Z4033 u20 20),Z1410⟩⟩,⟨⟨Z476,Z1758,(R u121 Z3038 121),Z476⟩,⟨(R u80 Z756 80),(R u121 Z2100 121),Z3570,(R u80 Z756 80)⟩,⟨(R u120 Z1217 120),Z2402,Z3928,(R u120 Z1217 120)⟩,⟨Z1530,Z2804,Z4064,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1572,(R u121 Z2931 121),Z4092⟩,⟨Z518,Z1848,Z3192,Z518⟩,⟨Z927,(R Z2217 u108 108),Z3756,Z927⟩,⟨(R Z1335 u92 92),(R Z2562 u52 52),(R Z3981 u20 20),(R Z1335 u92 92)⟩⟩,⟨⟨Z177,Z1605,(R u57 Z2954 57),Z4118⟩,⟨(R Z586 u16 16),(R u101 Z1934 101),(R Z3262 u128 128),(R Z586 u16 16)⟩,⟨(R Z1036 u92 92),(R u101 Z2311 101),Z3833,(R Z1036 u92 92)⟩,⟨(R Z1390 u92 92),(R u120 (R u116 Z2679 116) 120),(R Z4019 u20 20),(R Z1390 u92 92)⟩⟩,⟨⟨(R Z350 u69 69),(R u101 (R u65 Z1704 65) 101),(R u57 Z3010 57),Z4152⟩,⟨Z681,(R u112 Z2042 112),Z3456,Z681⟩,⟨(R u85 Z1156 85),(R u112 Z2368 112),Z3895,(R u85 Z1156 85)⟩,⟨(R u85 Z1475 85),(R u101 (R u85 Z2746 85) 101),Z4038,(R u85 Z1475 85)⟩⟩,⟨⟨Z491,Z1773,Z3052,Z491⟩,⟨(R u112 (R u80 Z816 80) 112),Z2117,Z3578,(R u112 (R u80 Z816 80) 112)⟩,⟨(R u120 Z1226 120),(R u112 Z2414 112),Z3933,(R u120 Z1226 120)⟩,⟨Z1538,(R Z2830 u56 56),Z4068,Z1538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1544,(R u120 Z2842 120),Z4077⟩,⟨Z501,Z1808,(R u121 Z3132 121),Z501⟩,⟨(R u80 Z824 80),(R Z2165 u108 108),Z3620,(R u80 Z824 80)⟩,⟨(R u121 Z1265 121),Z2420,Z3939,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z116 65),Z1586,(R u121 Z2938 121),Z4100⟩,⟨Z545,(R u101 Z1889 101),(R Z3208 u128 128),Z545⟩,⟨Z954,(R u44 Z2225 44),Z3780,Z954⟩,⟨(R Z1340 u92 92),(R u116 Z2580 116),Z3993,(R Z1340 u92 92)⟩⟩,⟨⟨Z187,(R u80 Z1640 80),(R u121 Z2977 121),Z4127⟩,⟨Z619,Z1957,Z3321,Z619⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2329,Z3873,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨Z1397,(R u120 (R u116 Z2686 116) 120),(R Z4024 u20 20),Z1397⟩⟩,⟨⟨(R u65 Z449 65),Z1749,(R u57 Z3015 57),Z4160⟩,⟨Z724,(R u120 Z2053 120),Z3501,Z724⟩,⟨(R u85 Z1169 85),Z2375,Z3920,(R u85 Z1169 85)⟩,⟨Z1496,(R u120 Z2792 120),Z4049,Z1496⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1551,(R u120 Z2888 120),Z4081⟩,⟨Z505,Z1815,(R u121 Z3144 121),Z505⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z2169 u108 108),Z3672,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u121 Z1277 121),(R u112 (R u80 Z2465 80) 112),Z3950,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1592,(R u121 Z2945 121),Z4104⟩,⟨Z554,(R u101 Z1895 101),(R u64 Z3220 64),Z554⟩,⟨Z970,(R u44 Z2232 44),Z3786,Z970⟩,⟨Z1365,(R Z2616 u52 52),Z4003,Z1365⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1666 1) 37),(R u121 Z2981 121),Z4132⟩,⟨Z657,(R u101 Z1986 101),Z3337,Z657⟩,⟨(R u85 Z1104 85),Z2348,Z3879,(R u85 Z1104 85)⟩,⟨Z1404,(R u120 (R u116 Z2692 116) 120),(R Z4029 u20 20),Z1404⟩⟩,⟨⟨Z471,Z1753,(R u121 Z3029 121),Z4167⟩,⟨(R u80 Z751 80),Z2064,Z3564,(R u80 Z751 80)⟩,⟨Z1182,Z2398,Z3925,Z1182⟩,⟨Z1519,Z2796,Z4059,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1560,(R u57 Z2927 57),Z4087⟩,⟨Z510,(R u44 Z1823 44),(R u64 Z3172 64),Z510⟩,⟨Z921,Z2209,Z3713,Z921⟩,⟨Z1312,(R u57 Z2490 57),Z3967,Z1312⟩⟩,⟨⟨Z159,Z1599,(R u57 Z2950 57),Z4112⟩,⟨Z559,Z1931,(R Z3259 u128 128),Z559⟩,⟨(R u116 Z1022 116),(R u44 Z2239 44),Z3792,(R u116 Z1022 116)⟩,⟨Z1384,(R u116 Z2627 116),Z4015,Z1384⟩⟩,⟨⟨Z309,(R u101 (R u65 Z1692 65) 101),(R u57 Z3001 57),Z4147⟩,⟨(R Z668 u69 69),(R u101 Z1998 101),Z3433,(R Z668 u69 69)⟩,⟨Z1128,Z2361,Z3883,Z1128⟩,⟨Z1413,(R u101 (R u85 Z2736 85) 101),Z4035,Z1413⟩⟩,⟨⟨Z478,Z1759,(R u121 Z3039 121),Z478⟩,⟨(R u112 (R u80 Z807 80) 112),(R u121 Z2102 121),Z3572,(R u112 (R u80 Z807 80) 112)⟩,⟨Z1219,(R u112 Z2409 112),Z3929,Z1219⟩,⟨Z1532,Z2806,Z4065,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1573,(R u121 Z2933 121),Z4093⟩,⟨Z522,(R u116 Z1856 116),Z3204,Z522⟩,⟨Z929,(R Z2218 u108 108),Z3763,Z929⟩,⟨(R Z1336 u92 92),(R Z2563 u52 52),Z3983,(R Z1336 u92 92)⟩⟩,⟨⟨Z179,Z1606,(R u57 Z2956 57),Z4119⟩,⟨(R u80 Z592 80),(R u101 Z1936 101),(R u64 Z3265 64),(R u80 Z592 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2317 101),Z3835,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1391 u92 92),(R u120 (R u116 Z2680 116) 120),(R Z4020 u20 20),(R Z1391 u92 92)⟩⟩,⟨⟨Z402,Z1712,(R u57 Z3011 57),Z4153⟩,⟨(R Z694 u16 16),(R u120 (R u112 Z2045 112) 120),Z3458,(R Z694 u16 16)⟩,⟨(R u85 Z1157 85),(R u112 Z2369 112),Z3907,(R u85 Z1157 85)⟩,⟨(R u85 Z1478 85),Z2753,Z4039,(R u85 Z1478 85)⟩⟩,⟨⟨Z492,Z1796,(R (R (R Z3101 u92 92) u108 108) u128 128),Z492⟩,⟨(R u112 (R u80 Z819 80) 112),Z2142,Z3579,(R u112 (R u80 Z819 80) 112)⟩,⟨(R u120 Z1227 120),(R u112 Z2415 112),Z3934,(R u120 Z1227 120)⟩,⟨Z1539,(R u120 Z2837 120),Z4069,Z1539⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
