import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s2735361 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723839311931) (lf 139104127590605) (lf 105565196386356)) (node (lf 29139004465157) (lf 14027382921) (lf 1153060609606910172) (lf 138553498501216)) (node (lf 1318945) (lf 14698569875) (lf 3424565) (lf 1318945)) (node (lf 1053944579064430754) (lf 141302345474257) (lf 105563585773596) (lf 1053944579064430754))) (node (node (lf 11074183301) (lf 69823350956087) (lf 140203773255855) (lf 125356540198966)) (node (lf 30238650327047) (lf 1794255) (lf 141304359002353) (lf 16913358972)) (node (lf 15100813457) (lf 14967087323) (lf 3293515) (lf 15100813457)) (node (lf 16040452263) (lf 1062975421309026468) (lf 131951999451166) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 1441187619047702576) (lf 9445818463007429755056) (lf 138551351017536)) (node (lf 118208171532423) (lf 1695823) (lf 141303956119745) (lf 118208171532423)) (node (lf 125905692565637) (lf 16980386013) (lf 3457381) (lf 125905692565637)) (node (lf 169328817643556) (lf 66528037642281) (lf 14362632278) (lf 169328817643556))) (node (node (lf 112710479093893) (lf 1613957) (lf 712759) (lf 16913031292)) (node (lf 981886983952621714) (lf 14027448465) (lf 3178773) (lf 981886983952621714)) (node (lf 1384489) (lf 123710025162959) (lf 3383707) (lf 1384489)) (node (lf 2039991) (lf 9150666052579048063144) (lf 17046986878) (lf 2039991)))) (node (node (node (lf 1597573) (lf 68723839311917) (lf 9298240007368015970476) (lf 123157382692916)) (node (lf 1220755) (lf 1044949476048404616) (lf 1153060608667254972) (lf 136354743648356)) (node (lf 53328528793617) (lf 14765670548) (lf 3359031) (lf 53328528793617)) (node (lf 12685025453) (lf 1153045214564843680) (lf 125354795368476) (lf 12685025453))) (node (node (lf 1105927) (lf 140200686117051) (lf 9372022478413690945710) (lf 136351656640566)) (node (lf 10671546515) (lf 7315529805) (lf 141304358969569) (lf 139654083887216)) (node (lf 319523) (lf 16846151899) (lf 3342673) (lf 319523)) (node (lf 62125695688745) (lf 127008828350631) (lf 11274616867) (lf 62125695688745))) (node (node (lf 11342520455) (lf 17248559265) (lf 1859763) (lf 15033172035)) (node (lf 1237141) (lf 14966989007) (lf 9482761497348356702400) (lf 1237141)) (node (lf 8412526037914533249156) (lf 139103322218653) (lf 3457393) (lf 8412526037914533249156)) (node (lf 12148056213) (lf 136905372803303) (lf 15302156388) (lf 12148056213))) (node (node (lf 113810124972175) (lf 15503843527) (lf 17114833147) (lf 125358687682646)) (node (lf 85837127663781805736280076) (lf 14027432081) (lf 3408159) (lf 85837127663781805736280076)) (node (lf 10920940892388331913224) (lf 123710025097375) (lf 9663963152) (lf 10920940892388331913224)) (node (lf 16711590057) (lf 1925347) (lf 11274838056) (lf 16711590057)))) (node (node (node (lf 1597587) (lf 139101174472877) (lf 62129856897071) (lf 136351522422836)) (node (lf 1286293) (lf 745549) (lf 141304358756543) (lf 131956831289446)) (node (lf 53330676293661) (lf 122609976533143) (lf 3350935) (lf 53330676293661)) (node (lf 15906218149) (lf 1876069) (lf 138548935098396) (lf 15906218149))) (node (node (lf 4764917767) (lf 140200551866527) (lf 13577312605488242360368) (lf 13087801408)) (node (lf 12282224791) (lf 14832771277) (lf 141304358772929) (lf 12282224791)) (node (lf 1859747) (lf 68725987057693) (lf 3318163) (lf 1859747)) (node (lf 62125695639569) (lf 1044962122311188646) (lf 12214255651) (lf 62125695639569))) (node (node (lf 11342585993) (lf 1630403) (lf 991335) (lf 15435874371)) (node (lf 1269787) (lf 16040714439) (lf 3227907) (lf 1269787)) (node (lf 56628540153895) (lf 139103053652125) (lf 3449251) (lf 56628540153895)) (node (lf 12282290327) (lf 136905372803301) (lf 1925283) (lf 12282290327))) (node (node (lf 7674638256168252833928) (lf 15503777927) (lf 2072701) (lf 136353804124246)) (node (lf 17044242358287) (lf 16174948497) (lf 3457321) (lf 17044242358287)) (node (lf 1433773) (lf 140202699612319) (lf 131951059927056) (lf 1433773)) (node (lf 2040001) (lf 68727060930637) (lf 125355600674856) (lf 2040001)))) (node (node (node (lf 11074084997) (lf 1564735) (lf 140203907735759) (lf 12214362166)) (node (lf 12147990677) (lf 1679555) (lf 1153061709118423230) (lf 16108052592)) (node (lf 15100813471) (lf 122060220711062) (lf 3473729) (lf 15100813471)) (node (lf 91277957943850287122137102) (lf 13134568226422339960868) (lf 100066161770526) (lf 91277957943850287122137102))) (node (node (lf 13355835527) (lf 7084410014100092207262) (lf 9445818464107210014896) (lf 126456722931776)) (node (lf 14429905047) (lf 13758931085) (lf 141304224686305) (lf 14429905047)) (node (lf 55528894308389) (lf 16980353243) (lf 3514795) (lf 55528894308389)) (node (lf 12148170899) (lf 62129454243941) (lf 1597475) (lf 12148170899))) (node (node (lf 42333143965709) (lf 1679557) (lf 1040471) (lf 16107724912)) (node (lf 120407194837147) (lf 62128917192721) (lf 3350935) (lf 120407194837147)) (node (lf 127005875298439) (lf 69825498701855) (lf 3416479) (lf 127005875298439)) (node (lf 16711606453) (lf 15638241449) (lf 16644333688) (lf 16711606453))) (node (node (lf 12013723795) (lf 8486466157489704943750) (lf 1711436585126035516) (lf 126458870415456)) (node (lf 86441664369572614550798350) (lf 1794259) (lf 3309867) (lf 86441664369572614550798350)) (node (lf 1433763) (lf 9371954918371161194702) (lf 10940022812) (lf 1433763)) (node (lf 12819341499) (lf 139104396091621) (lf 136350717116456) (lf 12819341499))))) (node (node (node (node (lf 1106053) (lf 35738221977645) (lf 139104127590573) (lf 12080144436)) (node (lf 1243008891726479364) (lf 14027366537) (lf 1153060609606910140) (lf 139653010145376)) (node (lf 18144022470673) (lf 14832787605) (lf 3473717) (lf 18144022470673)) (node (lf 4094042157) (lf 1153045214564942032) (lf 13087506460) (lf 4094042157))) (node (node (lf 13221666949) (lf 35738356146207) (lf 9372026984762366017742) (lf 126456051843126)) (node (lf 47830836371463) (lf 1925327) (lf 141304359002337) (lf 17047576702)) (node (lf 15101075617) (lf 16846135515) (lf 3342667) (lf 15101075617)) (node (lf 16040583343) (lf 1062977070777794724) (lf 136350046027806) (lf 16040583343))) (node (node (lf 1122313) (lf 1441187619047702560) (lf 2056419) (lf 139650862661696)) (node (lf 118209782210711) (lf 7449862223) (lf 9482770506747171700928) (lf 118209782210711)) (node (lf 125906229436549) (lf 15101304989) (lf 3539301) (lf 125906229436549)) (node (lf 169328817643540) (lf 132506789404901) (lf 15033172003) (lf 169328817643540))) (node (node (lf 43432789794823) (lf 15369609413) (lf 2039929) (lf 17046683715)) (node (lf 1286173) (lf 132506252353743) (lf 3211543) (lf 1286173)) (node (lf 10920688686960707141640) (lf 140202833862871) (lf 3539327) (lf 10920688686960707141640)) (node (lf 1581237) (lf 893035) (lf 98967321215016) (lf 1581237)))) (node (node (node (lf 1335431) (lf 68723839311901) (lf 9298226494919463764140) (lf 126455917625396)) (node (lf 10537312403) (lf 127556637982856) (lf 2089087) (lf 138553766936676)) (node (lf 53330676293663) (lf 14094467220) (lf 3408183) (lf 53330676293663)) (node (lf 15906250925) (lf 1153045214430625952) (lf 126454307012636) (lf 15906250925))) (node (node (lf 1543577607) (lf 140200686117039) (lf 1974385) (lf 138550679928886)) (node (lf 12282159251) (lf 5436448781) (lf 141304358969537) (lf 138555109113976)) (node (lf 1351843) (lf 9224371956933029675162) (lf 3178841) (lf 1351843)) (node (lf 35737416605737) (lf 131407143297191) (lf 11275624488) (lf 35737416605737))) (node (node (lf 9731907717) (lf 1597507) (lf 1728691) (lf 15033983072)) (node (lf 1237129) (lf 16040730831) (lf 3162371) (lf 1237129)) (node (lf 1368103) (lf 16980353229) (lf 3482023) (lf 1368103)) (node (lf 846776247694688404) (lf 16175145191) (lf 15435874339) (lf 846776247694688404))) (node (node (lf 927837191354310790) (lf 13893165191) (lf 16980599003) (lf 126458199326806)) (node (lf 85837127663781805736230924) (lf 132506252353741) (lf 3227943) (lf 85837127663781805736230924)) (node (lf 11879653543) (lf 140202833862815) (lf 100065222246416) (lf 11879653543)) (node (lf 2039989) (lf 2056427) (lf 13087604776) (lf 2039989)))) (node (node (node (lf 873787397950718084) (lf 139100905906333) (lf 69826572574767) (lf 138550545711156)) (node (lf 1220741) (lf 745551) (lf 140203773386943) (lf 136354877866086)) (node (lf 53330676293649) (lf 122060220809414) (lf 3375425) (lf 53330676293649)) (node (lf 15906349229) (lf 1603340847951945796) (lf 139648446742556) (lf 15906349229))) (node (node (lf 10134560903) (lf 140200551833775) (lf 13577312604388730732592) (lf 117660629778496)) (node (lf 14429708439) (lf 15906513101) (lf 141304224751857) (lf 14429708439)) (node (lf 1351717) (lf 15101305051) (lf 3408225) (lf 1351717)) (node (lf 62126769446929) (lf 1071984270166769830) (lf 12215148598) (lf 62126769446929))) (node (node (lf 1187977) (lf 1728707) (lf 991319) (lf 15436636262)) (node (lf 32437673631771) (lf 13893165199) (lf 3252619) (lf 32437673631771)) (node (lf 88859811120685952352403462) (lf 9298167940976811278492) (lf 3187075) (lf 88859811120685952352403462)) (node (lf 105015642742935) (lf 16175145189) (lf 16107044899) (lf 105015642742935))) (node (node (lf 10134659219) (lf 127008023109831) (lf 208915598770268) (lf 138552827412566)) (node (lf 52228882915351) (lf 132506252353681) (lf 3162411) (lf 52228882915351)) (node (lf 1417379) (lf 140202699579599) (lf 136349106503696) (lf 1417379)) (node (lf 2039977) (lf 68727060930605) (lf 126455112319016) (lf 2039977)))) (node (node (node (lf 13221568645) (lf 35738356244511) (lf 140203907735727) (lf 13087719478)) (node (lf 12147925125) (lf 1794253) (lf 1153061708313116862) (lf 16643981419)) (node (lf 10805813393) (lf 8120967255) (lf 3522881) (lf 10805813393)) (node (lf 11879702695) (lf 1062977070778040516) (lf 117658348077086) (lf 11879702695))) (node (node (lf 11208417415) (lf 9371810785588751548590) (lf 8892402629997261095088) (lf 15772155968)) (node (lf 100615985488019) (lf 15906611405) (lf 141304224555201) (lf 100615985488019)) (node (lf 125905692598437) (lf 14832853149) (lf 3539297) (lf 125905692598437)) (node (lf 12550856883) (lf 62129454243881) (lf 1335363) (lf 12550856883))) (node (node (lf 9887797121270329483268) (lf 15369609413) (lf 1040439) (lf 16643981379)) (node (lf 120407060603027) (lf 12396716465226540220432) (lf 3416479) (lf 120407060603027)) (node (lf 6715398561535624495238) (lf 105785658228184424664186910) (lf 3441021) (lf 6715398561535624495238)) (node (lf 1581239) (lf 16712081641) (lf 16912449571) (lf 1581239))) (node (node (lf 7748434236364146507923) (lf 14027382981) (lf 1711436585126035516) (lf 15772418144)) (node (lf 8191075032088930599054) (lf 1728659) (lf 3326251) (lf 8191075032088930599054)) (node (lf 1532079) (lf 9371954918371161129118) (lf 92369446043676) (lf 1532079)) (node (lf 12685107355) (lf 132507057823949) (lf 138549740404776) (lf 12685107355))))) (node (node (node (node (lf 1204357) (lf 35738221977629) (lf 130307497500845) (lf 13087703092)) (node (lf 10537312403) (lf 127557309087940) (lf 1153060609606779068) (lf 126459138850916)) (node (lf 35736342749213) (lf 14832672917) (lf 3506485) (lf 35736342749213)) (node (lf 7315267629) (lf 1013431976714698912) (lf 117658213859356) (lf 7315267629))) (node (node (lf 13221798021) (lf 69823350956079) (lf 8855513644349823500462) (lf 15772074038)) (node (lf 47832447049751) (lf 1794243) (lf 141304359002305) (lf 136355548954736)) (node (lf 1335331) (lf 14832853147) (lf 3359055) (lf 1335331)) (node (lf 1450033) (lf 1892455) (lf 138549069316126) (lf 1450033))) (node (node (lf 9731907719) (lf 1441187619047604256) (lf 2056403) (lf 14362001475)) (node (lf 118209782145159) (lf 100949364644900102929432590) (lf 9482770506746634698944) (lf 118209782145159)) (node (lf 6641602578041397330052) (lf 139103322218701) (lf 3178861) (lf 6641602578041397330052)) (node (lf 169328347742228) (lf 136904835916005) (lf 15033720928) (lf 169328347742228))) (node (node (lf 43433863667727) (lf 15369543813) (lf 17249018089) (lf 17047249022)) (node (lf 51129237069845) (lf 15101206733) (lf 3522845) (lf 51129237069845)) (node (lf 10920940892388331929636) (lf 123710025162911) (lf 85771570872336) (lf 10920940892388331929636)) (node (lf 16711688373) (lf 1941739) (lf 100066832859176) (lf 16711688373)))) (node (node (node (lf 1597575) (lf 68723570810909) (lf 1957999) (lf 15772057652)) (node (lf 12147925139) (lf 127557309087880) (lf 1720444884026638398) (lf 139653278580836)) (node (lf 35736342732817) (lf 14765555860) (lf 3359035) (lf 35736342732817)) (node (lf 12684992677) (lf 15504023779) (lf 131951865233436) (lf 12684992677))) (node (node (lf 2617319431) (lf 140200686117023) (lf 62129856946281) (lf 139650191573046)) (node (lf 14429642899) (lf 7315628109) (lf 141304358904033) (lf 139654620758136)) (node (lf 1368227) (lf 1810525) (lf 3342681) (lf 1368227)) (node (lf 35737416572945) (lf 1071984270166999238) (lf 12080021539) (lf 35737416572945))) (node (node (lf 9731907717) (lf 565315) (lf 137454121795762) (lf 15301640259)) (node (lf 1319061) (lf 14027448463) (lf 3187075) (lf 1319061)) (node (lf 30239724216359) (lf 14832738461) (lf 3539313) (lf 30239724216359)) (node (lf 1499191) (lf 16712016103) (lf 15436374118) (lf 1499191))) (node (node (lf 7674566190327676371080) (lf 15503909063) (lf 17114816731) (lf 15772336214)) (node (lf 8117288054694580748428) (lf 16175079633) (lf 3408169) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 140202699612375) (lf 105562780467216) (lf 11342766217)) (node (lf 1581225) (lf 1941613) (lf 117659019165736) (lf 1581225)))) (node (node (node (lf 2483200005) (lf 9298023808194401697964) (lf 140203907735783) (lf 139650057355316)) (node (lf 1482901) (lf 12175328519692063703106) (lf 1153061709118554334) (lf 138553901154406)) (node (lf 10805829789) (lf 122060220809366) (lf 3408193) (lf 10805829789)) (node (lf 15906218125) (lf 1603340847951945764) (lf 10603487262) (lf 15906218125))) (node (node (lf 11208302727) (lf 140200551833759) (lf 141303419347153) (lf 123158187999296)) (node (lf 12282159239) (lf 14832738501) (lf 141304224751841) (lf 12282159239)) (node (lf 29140078370853) (lf 139103322218715) (lf 3473761) (lf 29140078370853)) (node (lf 132504104607919) (lf 1071983720075411622) (lf 12885426211) (lf 132504104607919))) (node (node (lf 1384585) (lf 1859779) (lf 991287) (lf 1925187)) (node (lf 50029859676187) (lf 16040845519) (lf 3293443) (lf 50029859676187)) (node (lf 127005875314855) (lf 69825498701911) (lf 3219847) (lf 127005875314855)) (node (lf 855784546461073558) (lf 16712016101) (lf 16107462768) (lf 855784546461073558))) (node (node (lf 10403094675) (lf 127007486173319) (lf 208915598770236) (lf 139652339056726)) (node (lf 52228882882575) (lf 8855446076609906966672) (lf 3195179) (lf 52228882882575)) (node (lf 1532077) (lf 122609976598687) (lf 86871887822876) (lf 1532077)) (node (lf 1116998272919437480) (lf 68726792429613) (lf 15771959336) (lf 1116998272919437480)))) (node (node (node (lf 11074117765) (lf 69823350956091) (lf 140203773452495) (lf 117659958689846)) (node (lf 1237015) (lf 1925325) (lf 1148555359906676926) (lf 16644923512)) (node (lf 15100813469) (lf 23086432342) (lf 3547567) (lf 15100813469)) (node (lf 11879702671) (lf 1062977070778040484) (lf 123155906297886) (lf 11879702671))) (node (node (lf 13355901063) (lf 1581121) (lf 9445818464107209818288) (lf 131954281152576)) (node (lf 118208171532435) (lf 15906480269) (lf 141303956250849) (lf 118208171532435)) (node (lf 125905424130181) (lf 139103053766813) (lf 3391845) (lf 125905424130181)) (node (lf 12282388627) (lf 62129454227497) (lf 1597603) (lf 12282388627))) (node (node (lf 86321394720901) (lf 13758931077) (lf 843863) (lf 16644595832)) (node (lf 981886983952629915) (lf 15101206735) (lf 3547567) (lf 981886983952629915)) (node (lf 8486322024707362447522) (lf 123710025195735) (lf 3539325) (lf 8486322024707362447522)) (node (lf 16711688375) (lf 136905372803241) (lf 16912769148) (lf 16711688375))) (node (node (lf 1220629) (lf 13356277897) (lf 141304224522429) (lf 131956428636256)) (node (lf 8191210140627843072142) (lf 14698602707) (lf 3457327) (lf 8191210140627843072142)) (node (lf 1925295) (lf 1843297) (lf 98966515908636) (lf 1925295)) (node (lf 1548349) (lf 139104396091597) (lf 139649252048936) (lf 1548349))))) (node (node (node (node (lf 1335429) (lf 68723839311925) (lf 8855504637150434525356) (lf 117659824472116)) (node (lf 12147925139) (lf 114362498449544) (lf 1139548160517701820) (lf 15772450916)) (node (lf 53328528793629) (lf 14765670596) (lf 3522869) (lf 53328528793629)) (node (lf 11879686309) (lf 1153045214564941984) (lf 123155772080156) (lf 11879686309))) (node (node (lf 7231862348606289805445) (lf 69823350956063) (lf 9372026984762365821102) (lf 131953610063926)) (node (lf 10256777031044682629126) (lf 1053962173398220994) (lf 141304358969585) (lf 138554572243056)) (node (lf 303139) (lf 14967070931) (lf 3178833) (lf 303139)) (node (lf 35737416622121) (lf 128108608413863) (lf 139648580960286) (lf 35737416622121))) (node (node (lf 1122439) (lf 1441187618913386528) (lf 1859795) (lf 14362894422)) (node (lf 7896026205551422750854) (lf 14027448519) (lf 9482770504547611443392) (lf 7896026205551422750854)) (node (lf 8412490009117514285188) (lf 123709890863261) (lf 3408241) (lf 8412490009117514285188)) (node (lf 1387141674136010772) (lf 15638257893) (lf 15301640227) (lf 1387141674136010772))) (node (node (lf 87420906365063) (lf 14430101703) (lf 17181909224) (lf 123159664394326)) (node (lf 85837127663781805736280084) (lf 16174948557) (lf 3359007) (lf 85837127663781805736280084)) (node (lf 10920940892388331929608) (lf 140202833862863) (lf 86871082516496) (lf 10920940892388331929608)) (node (lf 1482921) (lf 1958123) (lf 105564391079976) (lf 1482921)))) (node (node (node (lf 1335443) (lf 139100906021021) (lf 69826572574823) (lf 131953475846196)) (node (lf 10537312389) (lf 127557309071496) (lf 141304358887647) (lf 15772467302)) (node (lf 53328528777233) (lf 1761367) (lf 3391803) (lf 53328528777233)) (node (lf 11611185293) (lf 8634112179769926238370) (lf 136349911810076) (lf 11611185293))) (node (node (lf 1543626759) (lf 140200551866551) (lf 62129722695761) (lf 12885450816)) (node (lf 10671546503) (lf 14027432133) (lf 141304358904001) (lf 139654889193596)) (node (lf 1466531) (lf 68725718605853) (lf 3211615) (lf 1466531)) (node (lf 62126769446953) (lf 1071984270166999206) (lf 12080930868) (lf 62126769446953))) (node (node (lf 1122437) (lf 1614019) (lf 1040505) (lf 15302418532)) (node (lf 87970997764232) (lf 14966972615) (lf 3195139) (lf 87970997764232)) (node (lf 30239321546759) (lf 16980353181) (lf 3252619) (lf 30239321546759)) (node (lf 1396149973036613654) (lf 15638257833) (lf 1925155) (lf 1396149973036613654))) (node (node (lf 7674638256168252850312) (lf 14430036103) (lf 17114816699) (lf 131955757547606)) (node (lf 8117414157133615890572) (lf 15101206673) (lf 3424553) (lf 8117414157133615890572)) (node (lf 10994736881380318609442) (lf 122610245099679) (lf 117657408552976) (lf 10994736881380318609442)) (node (lf 16711688361) (lf 68727060930661) (lf 123156577386536) (lf 16711688361)))) (node (node (node (lf 10000343173) (lf 9298023808194401632412) (lf 132507192058063) (lf 105565330604086)) (node (lf 10537312389) (lf 1695949) (lf 1153061709118554302) (lf 139653412798566)) (node (lf 10805829777) (lf 118211594469526) (lf 3440961) (lf 10805829777)) (node (lf 4228259887) (lf 1603338648727093284) (lf 92369580261406) (lf 4228259887))) (node (node (lf 13355786375) (lf 140200551768223) (lf 9445818464107210014928) (lf 125357211287616)) (node (lf 14429642887) (lf 15906480325) (lf 141304224751809) (lf 14429642887)) (node (lf 29139809902597) (lf 123709890977949) (lf 3490145) (lf 29139809902597)) (node (lf 132504104607917) (lf 1908841) (lf 12886237248) (lf 132504104607917))) (node (node (lf 24740957921293) (lf 1613893) (lf 1040487) (lf 16107044931)) (node (lf 87421711769747) (lf 1712209) (lf 3326211) (lf 87421711769747)) (node (lf 127005338427527) (lf 53332690001951) (lf 3391869) (lf 127005338427527)) (node (lf 1499317) (lf 136904835899561) (lf 16643981347) (lf 1499317))) (node (node (lf 12013707411) (lf 127008023044231) (lf 208915598639164) (lf 125359358771296)) (node (lf 86441664234464075638292494) (lf 1761491) (lf 3244331) (lf 86441664234464075638292494)) (node (lf 1925293) (lf 140202699579551) (lf 10469269532) (lf 1925293)) (node (lf 1414164371881811994) (lf 110016382146554406048989228) (lf 131952670539816) (lf 1414164371881811994)))) (node (node (node (lf 13221601413) (lf 35738356211743) (lf 131407143362735) (lf 123157516910646)) (node (lf 30238650327059) (lf 1695939) (lf 141304359002361) (lf 16912449643)) (node (lf 12953329809) (lf 6376104027) (lf 3244363) (lf 12953329809)) (node (lf 12819226791) (lf 1044961022799544484) (lf 125354929586206) (lf 12819226791))) (node (node (lf 13356032135) (lf 11806208975238779502624) (lf 9445818464106941382832) (lf 136352327729216)) (node (lf 118209782145171) (lf 8707854109071898083468) (lf 141303956250817) (lf 118209782145171)) (node (lf 125906229502117) (lf 15101305037) (lf 3424613) (lf 125906229502117)) (node (lf 1482805) (lf 66527500738601) (lf 14362001443) (lf 1482805))) (node (node (lf 112709673787525) (lf 1876165) (lf 843831) (lf 16912449603)) (node (lf 981886983818403986) (lf 16174948559) (lf 3326221) (lf 981886983818403986)) (node (lf 8486285992611741450374) (lf 140202833862875) (lf 3359103) (lf 8486285992611741450374)) (node (lf 1499305) (lf 16175145129) (lf 17046683683) (lf 1499305))) (node (node (lf 29139004465171) (lf 15638077639) (lf 139104127525053) (lf 136354475212896)) (node (lf 8191210140077751713934) (lf 14430134419) (lf 3391797) (lf 8191210140077751713934)) (node (lf 1925307) (lf 12986944728738600452128) (lf 100066027552796) (lf 1925307)) (node (lf 35738222026805) (lf 139104396091565) (lf 100067638165556) (lf 35738222026805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ac6082821f0485 0x814243834f0b1d 0x8ac0c046b383fa 0x13c00942298452) (w 0x12c41c5422b808e 0x14f62ac853c8d6b 0xdcc18946b78a8e 0x14262b085088d73)) (q (w 0x14cc35dc5590aad 0x3bc0fd80e08d7b 0x22c00940e181da 0x1afe18383090046) (w 0x1b0624084450611 0xc52361c4690901 0x99c18c46c58166 0x7cc2f346c786c2))) (q (q (w 0x12d431a46c98c7e 0x130432046cb896e 0x1452365c6cb0d02 0x7c436446cd8ab2) (w 0x12ac24f86408d9f 0x1abc25b86428da3 0x7b42fc44b78da2 0xe0a364c6c90d9e)) (q (w 0x11a424246cf85da 0x1b4e24f84668da3 0x154428046d5879a 0x1ab4252863e8a03) (w 0xe6a25bc4b70d56 0x14e429b46d787b2 0x14e636684fe8a6f 0xdfa29bc53706fd)))) (q (q (q (w 0x9b418b46d98a66 0x1b761b283148db7 0x120a36fc259060d 0x9bc18c46e188d2) (w 0x158428946e386c6 0x1b4625186d08dcb 0x15f2373c5090a25 0x138c05346e9812a)) (q (w 0x138e12c830c814f 0x178a375c2ed0715 0x25430a46ed812a 0x13e429885208ddf) (w 0x4a290c16f052a 0x9bc00946f1811a 0x5bc26c84fa8de7 0x1bd617b830889f7))) (q (q (w 0x1b1237bc4590d59 0x24437446c586ee 0x1be61a783088dd3 0x1bee19d834d054d) (w 0x1bf614582af0519 0x4a37fc55909fd 0xc5a32ec5d90cba 0x8bc0c0470184de)) (q (w 0x157e372855e845f 0x1bca372c539048d 0x47406746f384a2 0x13e627c816e8e07) (w 0xe22382c3410da1 0x19fa383c11906d6 0xcaa384c5ef03e6 0x156a06dc30101b6))))) (q (q (q (q (w 0x1bec35f43018a02 0x156e2a8855a8a03 0x71c180c30108ed 0x26e04d86f08d7f) (w 0x72a378c33108ed 0xac410b828f0032 0x4c12c830d0696 0x112c17c82fb054e)) (q (w 0x6e4191844c842f 0x98412c8013054e 0x26c10b830b0612 0x85e1a684e28137) (w 0xc3237dc2f9054e 0x8ac12c828f0562 0x8ae17c82fb054e 0x1274205843b0989))) (q (q (w 0xa9c19083390646 0xc2412c825f04f6 0x8ae128822b0616 0x8ac04980890025) (w 0x14c067422b84a2 0x1c2e17b831484f7 0x1c360f081eb0bfd 0x90c366c6cd0aad)) (q (w 0x13fc2ac84ec8e1f 0xef40e081650e23 0x8aa389c139035e 0xe9c01f812d04d2) (w 0x5f40cf819b0756 0x7840f9815b02e2 0xfc096837d03e2 0xe7a115c3a708ce)))) (q (q (q (w 0x13742ae43ab84be 0x26437d471588ee 0x5c40bd809b0a02 0xc040e0409b82b6) (w 0x140610683310603 0x7940f481d90135 0x89c122409b825a 0x11a424a41d98216)) (q (w 0xe7c0c8840883cb 0x154427741e98736 0x136c2ab847689df 0x155e13281e88aa3) (w 0x36606c833d0655 0x60237dc4010735 0x135a107c20f0426 0x6ec226421389b2))) (q (q (w 0xef409c81648377 0x1366387847689af 0x70c387c5390485 0x10fc0c584368e2f) (w 0x56a0c5c4370816 0x6020b5c19b02d6 0x1344000419b88de 0x940a2443789a6)) (q (w 0x134626e850688df 0xa52269c4f702dd 0x1b3423d44dd8a3e 0x147e2a5854889ef) (w 0x127c34645498a6a 0x129c35347198d16 0x12cc354471b893e 0x135a38dc71b0d5e)))))) (q (q (q (q (q (w 0x14f427644d7835e 0x133426580008e3b 0x13362a584f08997 0x125a0cdc3eb0335) (w 0x4b40b544f188d2 0x944134809a82d7 0x26e1d483a7007e 0x146a38fc265073d)) (q (w 0x8d424e47158e2a 0x136c27f81c28e43 0x22c06b807a89b7 0x13fe28281c281af) (w 0x702025c04b00d9 0xfbc23945058e1e 0x12e02e804a8e1f 0x91a10ac1fb0429))) (q (q (w 0x8342c04723835a 0x1c4e10387128b03 0x1b9e12286e7039d 0x512392c3a708cd) (w 0xe6c1cf8019080a 0x6fc172825b051e 0x11bc1ce472783e6 0x1c9c237c40903d2)) (q (w 0x17f40b887130d1a 0x52c0f081f302b6 0x190c351803f025a 0x1aa425a86af0982) (w 0xea41d381bf097a 0x1c9e392822b0d06 0x1c9c30a86a30135 0xacc027828e8137)))) (q (q (q (w 0x96c1cf839b028a 0x1824389867708de 0x1a0433d812d0296 0x5c40f5867d02c2) (w 0xfc09681e102b6 0x58424f83a9074e 0x8ac2558635094e 0xe9e392809b0952)) (q (w 0x1c221d4c2f70615 0x26c254822b08c6 0x71204dc3a70e4a 0xe9e2ae851d0a0e) (w 0x11be21f82b30871 0x35606980d50a41 0xc4a255c55b0a7d 0xc5a283c2fd06ba))) (q (q (w 0xbdc18b453f85fe 0x1c2616884268ab7 0xd14389c2e50715 0xd7419b83868e4b) (w 0x15062a585408e4f 0x67c0e9803b02b5 0xde01b83b0833f 0x125a0e9c0950615)) (q (w 0xbdc0e947298886 0x84e10980008e57 0x39c075805701a9 0xd7418c40578206) (w 0x39e1b1831881ab 0xa32117c233045d 0xd8c18a472d84e2 0x1400180c68e5f))))) (q (q (q (q (w 0x6bc0d68570818f 0x146e28e851a8ae3 0xa320cdc19b092d 0xeb2398c2ed0796) (w 0x6c431e4733871a 0x114c37b456d8ada 0x1cc613887308def 0x1cd6315820b0afd)) (q (w 0x5720cfc12d033d 0xf9c214415d825a 0x108e1f384228853 0x109213cc25104f1) (w 0x9541c7442587ce 0x56e096815a871f 0x109a0afc12d02bd 0xf94203442787ce))) (q (q (w 0x10261f28408880f 0x51a205c3e50815 0x4ac0a241478256 0x5260958148828b) (w 0xfda384c3e70e11 0x4a40a943f787c6 0x12e08d804a82a7 0x226ac4d50001)) (q (w 0x13cc0b74001899e 0x5be27a816e899f 0x7da0ccc4fd0331 0x143c0fb44f38a1a) (w 0xa56291829483ef 0x139a162c5250589 0x158427944e78ac2 0xb162b082c489e7)))) (q (q (q (w 0x6620fbc55903ed 0x147427241998a96 0x133e2a984ce89cb 0x5ba000c5550001) (w 0x153c275416f8aaa 0x135629884d489d7 0x4a26fc51109bd 0x94c009429f853e)) (q (w 0x93e127801284a7 0x4a27ac5b90025 0x944009424b8496 0x95612a801284a3) (w 0x4a14cc2990025 0x17ac00942a5854a 0x1436327801289fb 0x4a287c6310025))) (q (q (w 0x199400945118cc2 0x148e32c80128a3b 0x4a292c6470025 0x194c00945318c36) (w 0x153e32580128a97 0x4a2a9c6050025 0x4415340138b06 0x15562de82a68023)) (q (w 0xa9a004c009054d 0x17442aa400d801a 0xe3e098838e854f 0x92a092c12509e9) (w 0x4c412a424b8b76 0x13d62d584fc84ab 0x143a27ec5c90a19 0x1774288450d8b6e))))))) (q (q (q (q (q (q (w 0x14462f0851c8a1f 0x149228ec5d50a45 0x16cc29845238b82 0x14c62e6854a8a4b) (w 0x154a2a5c5c50a9d 0x15e4009454f8b5e 0x154e09c83988027 0x1cc22aac1390381)) (q (w 0x81c2c84559808e 0x1bfc2aa4561840a 0x34008865c8b07 0x19722dbc69d0012) (w 0x7022dcc0b50156 0xfbc23a855d09a2 0x64c24245bb8272 0x11142e8c4070b7b))) (q (q (w 0x1b04184830d056e 0x24c27a45eb8682 0x87c31646058112 0x1744240461b844e) (w 0x18c610286b08ba3 0x1222323c155075d 0x1b940e04489869e 0x193e23484988c97)) (q (w 0x194e099814b02c9 0x91a32cc445062d 0x49c0b24661835e 0xbf406c46658252) (w 0x1a2206cc46b06de 0x16da1e0c3c1077a 0xddc18946c186da 0x1cde13582868e63)))) (q (q (q (w 0x1ae204cc0990611 0xd2c36f473984ce 0xdd41b785b68e77 0x34008850c8e7b) (w 0x34288473f8012 0x1c23a0c6a30012 0x171a02ec05d009a 0x162a1cac127072a)) (q (w 0x11d434f474384da 0xbdc04c469f87c6 0xdd61ba83188133 0x2f605e80c10cb9) (w 0xc4a060c4a50dc1 0x12840f2474584da 0x1d2611a864e8e8f 0x11ea239c3e308e5))) (q (q (w 0x80423b41838306 0xa4c14882da8403 0xa4e13683ac8523 0x24008800d09f9) (w 0x60e0c281828e97 0x1cfa04cc0990afd 0x137c29441858c76 0x16e155805b05b6)) (q (w 0xaae18582b506a5 0x94215ac3ff0dc1 0x3429142db8022 0x137e33680110012) (w 0x14a613780c5062d 0x16dc1738259050d 0xc4c18b836d0066 0x1b8613782f70e72))))) (q (q (q (q (w 0x123239fc51b0485 0x16da2afc2450abe 0xc6219ec351067a 0x66a05ec0bd0e7a) (w 0x12bc0db81b50452 0x6d61a585b68337 0x11ba0dbc4ab0725 0x10540cd83cb082a)) (q (w 0x964185419b895e 0x1d1617b8744895f 0x1d361e5826d0519 0x1d3e16f82e70b6d) (w 0xeba3a8c22109b1 0x129c20a84950886 0x110c1d647538792 0x1d4c20a822b092a))) (q (q (w 0x1362221c4a70792 0xeca3a9c3310416 0xe5a3aac41704d2 0x443a0471d8e3a) (w 0xcb437a47418d46 0x129c233475780fa 0xfac24a86a28eb3 0x9dc18b475b87ce)) (q (w 0x99c13782da8ebb 0x44006851c85b7 0x123c1d9475f8d32 0xdfa3b0c26d0e8a) (w 0x1d8e21985498a92 0xa3227bc4f7048d 0x6840ad4765808a 0xa323b3c3b1075a)))) (q (q (q (w 0xbd23b4c04505e2 0xa323b5c28d0dfa 0xe3a3b5c76b0592 0x6c142438f87d2) (w 0x234185476d851a 0x1dc60d184248edf 0x62a3b9c2ff04a5 0xd2c361418b8832)) (q (w 0x89c2af43fd87fa 0xb2c213455f86b2 0x1dde1b683128eeb 0x1de620a83cb0759) (w 0xeb404dc09b075d 0x81c23a477b8916 0x1dfe16e83888efb 0xda36ec0b30db9))) (q (q (w 0x1af41bf4037806a 0xfbc0db847a8d7b 0x2e418a41b7840e 0xb6616c84328f03) (w 0xeba3c1c04704a5 0xe72115c3ad0456 0xe341cd4785871a 0xe341154787878a)) (q (w 0xbdc1834789878a 0x1e3612f83068f17 0x60e1048183048d 0xc1a3c7c2ed0711) (w 0x81c2dd479184c2 0x25c130830c8f27 0x1e5613483ac812f 0xbdc3624797883a)))))) (q (q (q (q (q (w 0x1e6e22a86188f33 0xe12030c06101c1 0x7d23cec36105ba 0x126a3cfc0cf00aa) (w 0x92a24dc41906ce 0xc2a3d0c0110012 0x6440a247a384be 0x1e9e20e83b48f4b)) (q (w 0x100c23482110905 0x1ea612f83a28423 0x198a3d5c4d10385 0xf3432847ad88b6) (w 0x1ec626885428f5f 0x9ea3d9c267062d 0xf6c3ac427b822e 0x180e0f586028f6b))) (q (q (w 0x119a3dbc1f10c5d 0xaac18447b9879a 0x1eee0d682448557 0x1ef613683cd0df9) (w 0x119a3dfc2f70db9 0xf5423347c18952 0x1f161e484668f87 0x1c7a3e3c3c508cd)) (q (w 0xbdc18947c98286 0xc4c01e83148f97 0x1c023e7c2f70f9b 0x1f4e17b87d1816e) (w 0x55c3eac2d5084d 0x320abc3b1075a 0xc5c18c82c905fa 0xd401d828d0dfa)))) (q (q (q (w 0x1f6625e84668faf 0xec073831902ae 0xc5a073c2770762 0x118430c41578076) (w 0x1f7620281448fb7 0x1dc624a87710931 0x1cea3efc25f0751 0x1b6c32847e185ee)) (q (w 0x1be604886f88fc7 0x92406747e585ee 0x1f9e22a865a8493 0x19123f4c2710515) (w 0xb941c247eb88a6 0x1fb612f830c870b 0xbfc03d47ef812a 0x21e05680870372))) (q (q (w 0x1b6a3f8c2fb0611 0x343d047f385ee 0x65420446558caa 0x1fd617d87a28f43) (w 0x1fde1ae83610ca9 0xeca3fcc04f050d 0x1eb23fdc3cf04da 0xbdc36f47fd8952)) (q (w 0x119c32d47ff867e 0x117c30c48018f36 0x196c3d7c8010f5e 0x1d643d648018f36) (w 0x20043fe86189007 0x1f323cdc79b0cb6 0x81c0e047fd85fa 0x32422f87e29003))))) (q (q (q (q (w 0x1b6a3f1c2f70f46 0x1f5c1d8480585fe 0x1f5e1e6826d0ece 0x18643d7849f0f59) (w 0x1f6c3f186448f5b 0x1d5c3d547e38c32 0xee41c981b70a86 0x81c3f1864d07de)) (q (w 0x197c3ed8645049a 0x19520dbc7b70f5a 0x1d841b6816d0f7a 0x16ec2f487450e72) (w 0x936232820705ee 0x19343c4848f0e89 0x7c431784c5049a 0x1eb432f81b70ca2))) (q (q (w 0x1ebc215879b0c92 0x1f5a0dbc7db0c8a 0x6dc301424d871a 0xf6c4018618836f) (w 0x119a0dbc1b70cae 0x150e25983b987b6 0x1f9a2f4c1110485 0xa1a0dbc619036e)) (q (w 0x2dc18c80470592 0x1866137824a8c07 0xc52317c2f70e71 0x19543fb864d85fa) (w 0x195e05c870a8cab 0x197e1cf87a50735 0x2243fa4757888e 0x1e6e19f84e28ec3)))) (q (q (q (w 0xc5c04480930c31 0x196c3f582f70616 0x1faa30cc1b703c2 0x78432d86190172) (w 0x12842404619836e 0x19421fcc46907f2 0x78432d84510fe6 0xc1a328c1b70172)) (q (w 0x128c36147a58682 0x198a3d7c3410f5b 0xbfc3978663889e 0x1b1c32a825d0496) (w 0x1fac30c81b70172 0x2d437186628497 0x92e12587eb036e 0x192418d86510c89))) (q (q (w 0x78432d424b8496 0x5120dbc1b70496 0x134143418f831e 0xa5c171818a8497) (w 0x9dc3b9418b895a 0xa52171c319062a 0xeca14ac2ad063e 0x940a242ff882a)) (q (w 0xb74172800c863f 0x191611784f08c33 0x12040c981f90301 0x243af41f9890a) (w 0x84c14a44858d32 0x11dc0e18475002a 0xbf43bb40158382 0xa5610686f08427)))))))) (q (q (q (q (q (q (q (w 0x200217ec33f0dbd 0x7842d84475824e 0x78422d85b08c93 0x15a402885a88ca3) (w 0x11d2028c1b3035e 0x11d22b4c2070dca 0x16b42d481630e22 0x49c09481eb03e6)) (q (w 0x7c42da804300a2 0x127c2ed84a70ba6 0x16b2021c6510bbe 0x33c08081eb0ad2) (w 0x16a2028c1f10b6a 0x10c02881af03e6 0x129c24f85d30bb6 0x7c42da86510bbe))) (q (q (w 0x7ac2d6404380fa 0x16c423085be80a3 0x177a0b1c0b10166 0x11d42ed849f08b6) (w 0x87c0e7850b0dfe 0x165409481e10b62 0x7c42da809d02c6 0xc5a021c04300a2)) (q (w 0x14a409240518172 0x4960828242813b 0x13c20b1c1af0cc9 0x11542eb450b882a) (w 0x14a60eb85b103d6 0x16a22b4c4550b61 0xe34149416382c6 0x165629e83968527)))) (q (q (q (w 0x1e12328c24d0b95 0xfbc2e9465587da 0xf5c1ee85c7072a 0x11d42d64395876e) (w 0xf7637f83d78a52 0x1dea331c2b30735 0x65420346df882a 0x7c42da4407857a)) (q (w 0x1b96164838a8dc7 0x114c2eb84610c91 0x1c461e487588c93 0x27236fc3c90dbd) (w 0xcb437a87910116 0x16c42ae857708ee 0x11d422d84d10a02 0x176c2e185df040e))) (q (q (w 0x49c25984bd094e 0x16b432485bf05ee 0xee204ec3b90a52 0x27604e85b5097e) (w 0x199426685030381 0x7c42da81af040a 0x1be42bb81f30b52 0x174c29485ad024e)) (q (w 0x19242df82f7013a 0xf5c2ed4475876e 0xe540b144bf88ea 0x13b425f85030a82) (w 0xedc04e85d307ba 0x58e37184750bb6 0x176c10286f90aed 0x16b409383d7038e))))) (q (q (q (q (w 0x19242df82f70a52 0xeec32885c6824f 0x140c266866509ae 0x10c2d481af024e) (w 0x7c40f981e10b6a 0x173c094816308ce 0x19242df85290b5a 0x2012021c09d0ba6)) (q (w 0x11442eb409d815a 0x2e42b441278086 0x10c2eb86490b7e 0x110416584288087) (w 0x1fcc2df41298872 0x172a021c0430c92 0xe22021c043024e 0x1e82093c12105e6))) (q (q (w 0x12941084163857a 0xaf6250850a8423 0x1d4a0c5c2a30315 0x42c2af42a38222) (w 0x66e14e819a872b 0x3ba14ec0730a7d 0x1ec41cb43d7880e 0x1a4a0e2c1c5072f)) (q (w 0x1d2a1eec45308ba 0x2b428844078d0e 0x45406f4441816e 0x19d206fc0fd01fe) (w 0x169a07fc35906ae 0x3fe07f859b06aa 0x11d622784550c59 0x12fe22984550c39)))) (q (q (q (w 0x18a4276c4610ce1 0x43c2ba450b897e 0x4242b245298ace 0xe1a084c529020e) (w 0x9b428345298dca 0x92e130824a8a0f 0x15a29fc4a30e91 0x10c26540578086)) (q (w 0x602180008997 0x135221bc043086d 0x10c27c44d58086 0x13ee02184fa89f3) (w 0x133a269c04309a5 0x10c0b744cf8086 0x1486021852082df 0x162a00ac0430029))) (q (q (w 0x23c32e40438fca 0x9841454541810a 0xb3c190837a8abf 0xbdc3858309062e) (w 0xf1c14945658172 0x17e409c85048527 0x159c0aa87fa8acf 0x1a4c31482930d12)) (q (w 0x116c0f981558ce2 0x103422c8457089e 0x89c0858359091a 0x4e43ef86848acf) (w 0xeca2b4c5f30cd6 0x7463f9826d03a2 0x15de33481390bd9 0x18820e8c3cd03a1)))))) (q (q (q (q (q (w 0x15dc0e885e50272 0x141403e85690f12 0x116c0aa85670e2e 0x103422c8457089e) (w 0x42c1ac8227091a 0x55439f856282ab 0x10ea0aac10b044e 0x152a0e8c191030e)) (q (w 0x19ec0088009001a 0xd661588286844f 0x9642578791002e 0x113c2288696881b) (w 0x6540c980ee891b 0x159e117849c8ac7 0x15a613080930619 0xf9c1d7803f0759))) (q (q (w 0xfcc290457787d2 0x16a622f862487e7 0xe6a2d6c4570d45 0x5dc18fc39d063e) (w 0xe820bbc3e907ca 0x115431243e584ca 0x16d6229869c8b63 0x1d6011807504a1)) (q (w 0x16fe1f483e70c8d 0x13ea2e1c4510d1d 0x9022e3c1ff0406 0x115c34745cb8a72) (w 0x174e029828c8b9f 0xc62000c001014d 0xfc0ab40a78166 0xebc2bb815a82af)))) (q (q (q (w 0x15de1f4817d07ce 0x7bc2bb845f0d1d 0x16b20eec1dd0c4a 0x19ec115868f093e) (w 0xfa41f38467096a 0x1a3c0f085a883df 0xfa61f483e70456 0x16fc2bbc45b0c49)) (q (w 0x19ec25486a30b9e 0x17d22d4c46707d2 0x12f434c85a90b76 0x7ac306820708ce) (w 0x7bc35083e90cf6 0x5da0eec1dd0c76 0x7ac0ee868703e6 0xddc230866c82ef))) (q (q (w 0x7c40f086250472 0xfac351875b092e 0x11940bf817d07ce 0x7842bb417782ee) (w 0x2ec06b417782ee 0x10da05dc2fb037a 0x16d206bc4d3029e 0x1384041414f82ee)) (q (w 0x1fcc2e140838996 0x1a740a7866d0172 0x5dc34e85b102ee 0x5de08987ba829f) (w 0x14fa0bec03901f5 0x8140e3417f86d6 0xbb414241dd8272 0xf2c14241ef8796))))) (q (q (q (q (w 0xdae0eb862a8473 0xe8217fc3cb05fd 0x47437543e78806 0x86c11184d287d3) (w 0x63e00e818e87d7 0x100c0a244e18742 0x8a60a782288807 0x155a0c0c14f0301)) (q (w 0x53c107453f829e 0x7a60a781e8841f 0x22117c14f045d 0x53c0064009829e) (w 0x460a78010801b 0x7e216dc14f05b5 0x53c3eb41f9829e 0x15de0a786448aaf))) (q (q (w 0x1862126c14f0499 0x53c2b345a9829e 0x159e004854e829f 0x14922d6c1af0865) (w 0x143a2d8c0090022 0x16a400485b58022 0x1d022dfc2e505ba 0x14c22e1c2e505ba)) (q (w 0x173e0048011001a 0x159e008800d0acd 0x175e004801109e9 0x11ea2edc2370301) (w 0x342da45df840e 0x82c2bd45b58012 0xe661f783988beb 0x9e416782d10929)))) (q (q (q (w 0x175e00685d68c1b 0x10c22d8c00d0b61 0x1c241d744118822 0x189611981f88c33) (w 0x18ee05480af0cb9 0x16da19bc3370b6d 0x19161b3835f068e 0x1492179c2f30715)) (q (w 0xadc20446478152 0xfca324c39f073a 0xf40be43f387e2 0xcde1a3833682fb) (w 0xfee1fd825b0745 0x19461af83670b6d 0xa2c14782c704f1 0x19b617285b68ccb))) (q (q (w 0xa1a323c0af0c8d 0xbac1c542d385a6 0x19ee1af85b685d7 0x1a1e22e84610c45) (w 0xd1619a83450b6d 0xb62347c7250cfd 0x83c36841b38366 0x784311420f8692)) (q (w 0x846108822885b3 0xb5432742298932 0x51224bc469092e 0x100c1cf464f831a) (w 0x11c32e44038736 0xee01d83b08d33 0x15e075805900ad 0x1bea02cc6190761))))))) (q (q (q (q (q (q (w 0x62421c40eb84b6 0x13c34c443987fe 0x1a6620b87948c33 0x33a118c2310bb5) (w 0x78431345db8162 0x109621284f08d3b 0x174211dc1750475 0x125c21246a18566)) (q (w 0x1a863508480884b 0x191a33dc67b070d 0xf4c1fd46478162 0x1a8e1e5875487f7) (w 0xfca34cc3cb0d31 0x12d43dc43e387c6 0x1b461ea868c87e7 0x1b8e17282dd0011))) (q (q (w 0x59206fc23701bd 0x14a433d42378776 0xd141b3877e8777 0x19fc251868f0776) (w 0xf1420e877a868b 0x12cc3e243bb871a 0xffc21c84828cf7 0x128415e8415045e)) (q (w 0x9c4128443988d2 0x5a401681528907 0x11ac2e8402d89ae 0x5a6010830c82a7) (w 0x1b0a347c2650e3e 0x3f22dec4690b7a 0xeaa07ec36900d2 0x6d21b4c38d078e)))) (q (q (q (w 0x4f438f41b58672 0x9642d8413d871a 0x1bee045865c8dcb 0xa9c0068011049d) (w 0x942384c26504c6 0x96417d82f9054e 0xc24134827104c2 0x1cbe1e6828d051e)) (q (w 0xec401b812d04a5 0x6c13e844705f6 0xf343978309061a 0x20e0db808284fb) (w 0x7c00d85db01c1 0x224049854a8037 0xabc165800c803f 0x94c12787a4855f))) (q (q (w 0x340048011054e 0x12e41a086ea8bb7 0x172e2e585548973 0xc1a375c1f10c85) (w 0x1cfe19c872f85f2 0xb241ff81890879 0x4c436f85cc8313 0x15dc0c481e487ff)) (q (w 0xd2c11341898832 0x48c35a443d8672 0x14a609185288d6b 0x9123a4c2a704a5) (w 0xbec3c141a7834e 0x9162b48309019e 0xc3405780a9049d 0x2441a78569048a))))) (q (q (q (q (w 0x2be11281a68153 0xa3a0d3c07d038d 0xf1c147422580a6 0x1d2e048830c848b) (w 0x1d0617482e10e81 0xa3a054c1150151 0x1d4e12f805507b2 0xeaa3aac44701d5)) (q (w 0x120c145475b87b2 0x4f402a876104be 0x1cea09ec3690256 0xb1c13c800d0eaa) (w 0x1543a9873f0516 0x24129448384be 0x15ec31885968eab 0x24c3ab46318bc6))) (q (q (w 0x49610281248ebf 0x1dce16f82e70011 0x1a5a1f2c14307c9 0x444282477788be) (w 0x14e42aa477b840a 0x4441028539848e 0x1e5605c86da8f0b 0x93a399c4170e65)) (q (w 0x10a40e847a18eda 0x7460b8829705ce 0x1c6c2d2856102a9 0x118433944298c82) (w 0x6bc2f245a58c56 0x42c1218247043e 0x12a422d86148c83 0x1ede10f82a28f63)))) (q (q (q (w 0x182a3ddc25f0f0d 0x1c54123460b84da 0x129c30781af0f7b 0x44419887510c2a) (w 0x7cc2f1870d0416 0x178e0f581f10c02 0x1c342f187b10c11 0x15f60f5857d0c26)) (q (w 0xb1206bc14d01ad 0xd6c0b3842d085e 0x14bc015802f0062 0x134c0b783e3086e) (w 0x59c21681988063 0xc4000802b005e 0x35c22d81cf08c2 0x11dc19780e509e6))) (q (q (w 0x142428c81b70efa 0x145c27786bb0a26 0x1fc0e08137026a 0x90428a86ff0386) (w 0xfb43be4001835e 0x16242c5838d073a 0x70434f81330002 0x1aec37f85cb08ca)) (q (w 0x6bc120845f0a2a 0x116c35740018ac2 0x4015c6810952 0x66426940018afa) (w 0x5427982c301ae 0x70409b8437026a 0x27c05080f501e6 0x13741978082802b)))))) (q (q (q (q (q (w 0x13e2017c1b7086e 0xc603280f109e6 0x1962c384a90b25 0xbc01880e501f1) (w 0x1df423b83f1002a 0x6dc050809f09aa 0x1aec28984e70a32 0x70409b81350386)) (q (w 0x6bc12085150dfe 0x34c0fb4015820a 0x5403f81cf01ae 0x4d409b845b00ca) (w 0xac0e081c30d3e 0x142437f86bb0002 0x6bc12085130a2a 0x62be8561036e))) (q (q (w 0x35c26580a1039d 0x3941fb84f30a8a 0x2043be8477055a 0x494289850900fe) (w 0x41428281350272 0x1aec08287170d3e 0x1aa200ac1250a2a 0xae25484bd08b6)) (q (w 0x19f4253845b0d05 0x17f2000c0010056 0x42f784a908b6 0x1184333400183e6) (w 0x1f0410f859d0f32 0x19d2015c4650002 0x8842d384610f7e 0x1d7c183402f843e)))) (q (q (q (w 0x1a0a018c25f061a 0x4110802b005e 0xc7c0b8823a8003 0x1aec1c6877d07da) (w 0x90422b85150c46 0x18840d7862d0432 0xe8a015c5e50f26 0x1b4132801d02c6)) (q (w 0x3f403480cb0c8e 0x146c123810d0ad6 0xe0423b85b10aba 0xc41968333067e) (w 0x6bc2bf85610232 0x18ac31387930c42 0x39c292401d8bca 0x1bd41c680930112))) (q (q (w 0x136430e8623065a 0x41430d845908ae 0x1884015801d0b32 0x12f431686270f26) (w 0x15fc315861f0952 0x7cc0f880010bca 0x15840f581e108ca 0x1c5432040018afa)) (q (w 0x55431684a70c4e 0x15fc31585990662 0xfb43d4401d8ac2 0x1aec0e0847b0266) (w 0x44412385150dfe 0x19542c5402b8ac2 0x4cc35d845f08f6 0x42c32085050a2a))))) (q (q (q (q (w 0x7cc0158575043e 0x1612015c56103c2 0x1c5c03e86f508c2 0xcc42ba821f0216) (w 0x1edc2cb402f865a 0xbc01581af0af6 0x52015c56103e6 0x16842c68015843e)) (q (w 0x6dc01580658bee 0x1a52015c56103e6 0xac2d2845f049a 0x11940f0857d003a) (w 0x1e12015c00103e6 0x164438d8069835e 0x167a041c5fb0d16 0x11ea04fc7930f6e))) (q (q (w 0x17c428a83ef0d76 0x27c2c440a18c62 0x19401780a10f26 0x15840f5802b0106) (w 0x6dc0f981e1003a 0xdf4262848b0afa 0x17f2015c1f10002 0xcc43a885a7002a)) (q (w 0x5542c940158222 0x129c21480150aea 0x6dc00e802b0856 0x15840f081f303e2) (w 0x75200ac0010afa 0x1e34350401d8172 0xbe419a846b05da 0x752015c3350706)))) (q (q (q (w 0xd74015402f807e 0x20e22985c080cb 0x19d204fc2670625 0xd8404f40a1889e) (w 0x34e1b0877e813f 0x173c12782db03dd 0x340088009090a 0xc4c22383b481af)) (q (w 0x19439285da81cb 0x19625d812301a6 0xdea073c6590901 0x3c618c8317064e) (w 0x3ce1c683c50759 0xe7a07ac20502a9 0x81c0aa40f9878a 0x4b409883b081fb))) (q (q (w 0x159a08cc5c104da 0x1e8209ac37306da 0x9b404e828502ae 0x5362298606826f) (w 0x197a0abc4bd0f89 0x4b41da416787a2 0xf14324416f8262 0x5cc23887930b92)) (q (w 0x5ce2ea81310256 0x3c0ccc1e10a49 0x117c0e7c00b000e 0xffc22d85e083df) (w 0x17640f781cf0bb2 0x7be0f785d8839f 0x6620fbc2070481 0x127c02c419988be))))))))) (q (q (q (q (q (q (q (q (w 0x4c409687b9079a 0x13d40b985dd02f2 0x73c0f785cd03e6 0x14342ec81eb0a9e) (w 0x1660058007001e 0x7405c84930631 0x4b409784550a4a 0x1c00784530a46)) (q (w 0x113c2f0412f8016 0x148c136812f02e7 0x2c003800f08a6 0x9b40b7412f8b9a) (w 0x1734097808302df 0xa9a02cc05908a2 0xe12041c36d06e6 0xf4c1d5412f868e))) (q (q (w 0xa9a098c1310256 0xe24199833f05ba 0xcfc38941cf870e 0xd9c1af82a703df) (w 0x19720e7c4b1039e 0x3c02c81f108a2 0x16ea11dc0070016 0x7c402c4241841a)) (q (w 0x15e41a6874a855b 0x16ec213820d0106 0x153c27a84fd05aa 0x7b41b4816f0e8a) (w 0x8ec29185cd0e56 0xab432e831b00b2 0x2c003800f0856 0x4ae2ee81790256)))) (q (q (q (w 0x5bc3a280830fa9 0x8ec29185cd04b2 0x2c003800f0636 0xab42ec408382f2) (w 0x4ae215812b0106 0xa9c0b782d50e89 0x8ec39f85cd0fc2 0x197422980830a46)) (q (w 0x3c215812b055a 0xc32041c00b000e 0xd843e5412b8686 0x171409181ce82df) (w 0x19740b980590106 0x2c0078007055a 0x5ce199878c8107 0x93c18b80c90615))) (q (q (w 0x326041825304a2 0x101c0bcc3d503d1 0x1e9428741cf8f26 0xb0e0f88184855b) (w 0xa7c064845309bd 0xb1604182a50532 0x16dc0f881cf0a19 0xa9412a842b058a)) (q (w 0x20c14c829f049e 0x94c12782ad08e2 0xe9c38741cf8106 0x11c40bc84fd0272) (w 0x1f414c82550856 0x94c183832d0616 0xb0a0bcc083049e 0xa9414f829900d2))))) (q (q (q (q (w 0xf5420142ad8106 0xd3c00982ad080e 0x95418381790a1e 0x5840df8253049e) (w 0xa6414f81cf044e 0x1972009c083054a 0x73c11380130636 0xa7c15280c909be)) (q (w 0x137a009c0830532 0xa6414f80c908ba 0xa2a064c083054a 0x32429883cf00aa) (w 0x13d40418251049e 0x93c0e940138026 0x4c2a7808304a6 0xae251802a8027))) (q (q (w 0x326142866303d1 0xacc0a280190511 0x5e60f4839b0322 0x148a0e7c0930615) (w 0x4a055c0ab016a 0x44144c4850012 0x1c8a14cc2e50b52 0x7ac30a42ad8226)) (q (w 0x61c0c881288587 0xb0c356412982e2 0xb0e12f81e8830f 0x1d5a0b4c02502d1) (w 0xf4409442c584be 0xb1616287a28253 0x164a197c3910da2 0x81c10286af0912)))) (q (q (q (w 0x71c03e832e866b 0x63419a81490266 0x190c0df81450322 0x6bc11b41c783e2) (w 0x140c26681290d52 0x1f1c34b8151038e 0x7c432185fd0266 0x4a60df81450292)) (q (w 0x14120e3c36f0c99 0x1eec34b4237840e 0x5240a2819108be 0xcbe0f0862d037e) (w 0x1dcc3a082b105e9 0xa2c332828f04d2 0xbe4001837d08ca 0xcd6049830b05ee))) (q (q (w 0x18b419a87b90eed 0x64012816903c2 0x5a40944019865e 0x6434184b50682) (w 0x5a60f0862c8253 0x55c35481af03ed 0x186c28a845f0d2e 0x1b740e085a70dfe)) (q (w 0x1abc33a820705ee 0x5a40e6812908c2 0x7c432180190d06 0x6635681330bfa) (w 0x6600c81f30d59 0x94094c0210615 0x640c3416985ee 0x61e22986748033)))))) (q (q (q (q (q (w 0xbdc22086db0919 0x863ef80210383 0x620fbc75d0919 0xb3c38440218042) (w 0xbdc17183170642 0xeb416a8312865f 0xee01d876685ab 0xcd61a6833b0011)) (q (w 0x840a481d708e9 0x4a2010c1690032 0x940e0412985ee 0xa7418540258032) (w 0xf3c14580490a22 0x4a424682f704da 0x8600c8021004a 0x1dba012c33f05d5))) (q (q (w 0x840c3404985f6 0x11c28840198032 0x3b410a80ee8043 0x82c086824681db) (w 0x4a609c81c4821b 0x3e20a4c35d0c99 0x9840e740f9871a 0x70619d8308830f)) (q (w 0x118431641c58122 0x73e18d86ad03c2 0x1b6c22080cb0abd 0x82e17b826d0796) (w 0x8560e786750eee 0x784105848d0d59 0x73c33a82150c5a 0x4ae048812a839f)))) (q (q (q (w 0x26e1c6809b01e5 0xc027824504f1 0x82e25487b881e7 0x85614b82a106a5) (w 0x91616d82670011 0x18614d834700c1 0xb6e047804f019d 0xbae30384610e19)) (q (w 0x153a179c12105e5 0x12a1a3c0b7015a 0x12e02782e105a6 0x1c2c1b78245062d) (w 0x30e06182f70fc2 0x8aa169c45b0bfd 0x38c374435b8e52 0xc54194844c81c7))) (q (q (w 0x113203bc07300ee 0xc8c197807980f2 0xbdc03b83090616 0x4d418a4077871a) (w 0xc8e17b8186826b 0x19c07d4329868e 0xd1e059864c865f 0x8a2108c211092d)) (q (w 0x12941084229894a 0x9ee059827a8423 0xe341e381a10761 0xd86211842704da) (w 0x1e0a1bdc047050d 0xdcc3a34385809e 0x12841fe439f8832 0xeae17b8700874f))))) (q (q (q (q (w 0xbdc18b84510c15 0x24438143ad8652 0x24c04486f28763 0x16bc30a8135095e) (w 0x4d617b8329062e 0x184409a81e105a5 0x1cc1284135875a 0x1ce3e587cf0e16)) (q (w 0x1d618380750655 0x792169c46d0ee1 0x11a424c81f90346 0x1e4403986f483f3) (w 0x12840fc407385ee 0x68e0d1842683f3 0x474002808f00c1 0x23e27082be80c3))) (q (q (w 0x133a050c6f70141 0x72a10dc2230436 0x4c42ea408d811a 0x4c28e41318106) (w 0x20e04185d48447 0xf9a15fc34b090d 0x15c42b6413f827e 0xcae384839a8653)) (q (w 0x9d43d3439b880a 0x1f7407c43ad82b2 0xf141c687090656 0x224049829e8657) (w 0xf4618d85ee853f 0x4321f1c4530bd9 0x3cc0a2410d835a 0x88c1e5828a81e7)))) (q (q (q (w 0xa3a1f3c251049e 0xfde12c83f185ce 0x11ec0cb82a90a41 0x60c10082470486) (w 0xa5c14d83788307 0x26e1e2809a832f 0x806199833f0b6d 0x10f2050c4630141)) (q (w 0x2e405542a98682 0xae1af802a8157 0x4f21a3c36f068d 0x128415a413d87b2) (w 0xf0e1e18732856b 0xb520c4c4a10311 0x7dc050427384e6 0x4f609e848283ef))) (q (q (w 0x4da06bc2a701ad 0x8c00d412d825a 0x8e08180568037 0x1aa02bc4730305) (w 0x1ae038806d033a 0x63c076818d01dd 0x58c2b180ec80db 0x3b6256870680e3)) (q (w 0x94412980510a49 0x107c3ba828480a3 0x3be1e6822b04d2 0x4de05680b70a95) (w 0x340f482750785 0x12415d82f904a6 0x58e1c6830d0616 0x1f62045c08b0fe1))))))) (q (q (q (q (q (q (w 0x115c34a418387b6 0xccc122418d879a 0x177403987cb067e 0x1a3c195418f86c6) (w 0x18aa0cec3c5071a 0x63c33981e108c2 0x1abc0c68466831f 0x16fc13e418d831e)) (q (w 0xc2417c84570d2a 0x1abc00080910686 0xdf40c684a90d96 0x5ce17c8172831b) (w 0x63e253841506b5 0x9e213ac31b0d01 0x97c0bc427d8796 0x1aaa0bcc38d06d2))) (q (q (w 0x1154355427584ea 0x18aa153c36b03d6 0x13da16ac69508be 0x8260d5820907ea) (w 0xeba076c2ed01d9 0xf1c1c683690ca6 0xdae25686ce86b7 0x1d921c9c6b70725)) (q (w 0x131423343af84e2 0x1ee068807a8787 0x3ca068c13505d5 0x7a406481910566) (w 0x1842064c0f90f0e 0x34609a80d1029a 0xb4a079c3c702f1 0x78c06840f98542)))) (q (q (q (w 0xd7c1b384de826b 0x5e61b986c0829b 0x1d720c8c75d0445 0x7ac06841e3816e) (w 0x26e20a809a83d3 0xb4e0f884550d49 0x274136837b0445 0xfd61b6864c85d7)) (q (w 0x76c31343fd8556 0xd414342d385a6 0x2fc111403f807e 0x99c0b740bf818a) (w 0x114c228866a818b 0x5c60b8840a82df 0x199a08cc3cb0231 0x114c33443ff88a6))) (q (q (w 0xa6c15d819c880f 0x67618f8409052e 0xb0a18fc39b0b61 0x6741c6831f0536) (w 0x7cc3e384c50776 0x6760f883c5071a 0x129c161c4590c59 0x67630e87c7033a)) (q (w 0x244038806d0739 0x185c000811d0686 0x6741be84bd0982 0x7cc3e383c5071a) (w 0x7240b187868003 0xe341b4825f0f92 0x600085b3078a 0xee13b803b0eb9))))) (q (q (q (q (w 0x16c438480490655 0x9cc2d9852500ee 0xf140f982f70076 0x5a438f403b871a) (w 0x41e2838d0076 0x3bc39f85b08003 0x12cc1c6825f01d6 0x12d430f83c50da6)) (q (w 0x1e1a000c7c70002 0x1a3c29f82650576 0x201dc3c5071a 0x634340400183c2) (w 0x25c04580128093 0xf3436982c280db 0x189c30b87930c56 0x431081f30bca))) (q (q (w 0xa2c130801280e3 0x9b404e80b70196 0x1c430e83cd0fe6 0x4e313870d03e2) (w 0xc4c18b80cb0ed5 0x1c62ab826d088e 0x642009c1e10025 0x8742e54077817e)) (q (w 0x1e4c33940bf83fe 0x78430f41638c66 0x4c1e487d902d3 0xb7c17385b08323) (w 0x674065874c833b 0x32e30e87f30026 0x3f4151809901a1 0xc841b785990c36)))) (q (q (q (w 0x185c0c887450196 0x1874388862d03e2 0x9a437240998026 0x712065c28f051a) (w 0x110c16141c585f2 0x72604c81910026 0x1c3426881dd0bc9 0xcc423b855d03e6)) (q (w 0xc242bf873500fa 0x11c41908327038a 0x7c430b80010c42 0x10ea0e2c1c90322) (w 0x5b40b5815b02e2 0x105c35180cb006a 0x65c0e28379033a 0xf2400083b9094e))) (q (q (w 0x4c238819106fa 0x60e48099061e 0x4c000867b0c55 0x8f4375400183c2) (w 0x27423086748027 0x6e404640998002 0x1340228510811b 0x1f409486ee808b)) (q (w 0xef419c804d8612 0x1aa412b82f9098a 0x1da4145874105de 0xf343dc8271075e) (w 0x17f400c83690d1a 0x1312065c01303e6 0xbc43a082ef0e7e 0x32c1f38261051e)))))) (q (q (q (q (q (w 0x2643dc83cd0bc2 0x73c17a40cb8026 0xac41c081298d06 0x9c413483e70ad2) (w 0x56e2f0828f0516 0x4a626282df0251 0x1a4068416b8702 0x164c11584490396)) (q (w 0xd3c23e871b055e 0x1a0c0b584710672 0xda43468381060a 0x96432185fd0032) (w 0x9841f38271051a 0x7cc00980cb02b6 0xf342f080990f72 0x8ac223804c82db))) (q (q (w 0x1c6c17a83bd0596 0xda434684710a86 0x96412b85fd0032 0x9841f38271051a) (w 0x2643dc81f302b6 0x1a0c0b683cd0bc2 0xa3412c81290196 0x56c13083e704e2)) (q (w 0x2643dc80130196 0x16b2026c3cd0bc2 0x1aa41de83ef0726 0x1341f98157031a) (w 0xf9c138828d05ae 0x32c0ad825704c2 0x1a343dc83cd0bc2 0x7cc2fe801906d2)))) (q (q (q (w 0x13600986430132 0x32e1c0872f0b85 0x15a4223803704a5 0x1442094c3cd060e) (w 0xecc1858035002e 0xbd407782cb088e 0x4a4158816b0a86 0xa0414180cb0d06)) (q (w 0x1141e687b90bc2 0x4e0098099009a 0xa14138804f0a21 0x4c04c804d079a) (w 0x4c13080208027 0x88a009c099009a 0x1b540244017816e 0x1c4433e86770f26))) (q (q (w 0x18d40f580d10bde 0x118412686668043 0x7c400081cd0042 0x116c000402183e6) (w 0x84026c013008b 0x5e00b82e28043 0x84022820b0025 0x2240f1824e8043)) (q (w 0xbdc37a878b0f22 0x1ee402284b68133 0x122c1e1404588c6 0x84022837d08e2) (w 0x7ac0644045879a 0xeec12f838d079a 0x423086328193 0x5c05682e28197))))) (q (q (q (q (w 0xee247803b002f 0x84c2e982e90309 0x9b403884470d72 0x4c06583cd0aae) (w 0x7cc00081cd008a 0x85a022c02106fa 0x116c00940718122 0x114077c7110197)) (q (w 0xcb404c40458002 0x2cc1ba409988ee 0x1160f880448253 0x1cb20abc2f90381) (w 0xdc42214037806e 0x5ae230800082b7 0xdf43dc80c90989 0x1140f98471047a))) (q (q (w 0x5b60b580210cd2 0x5b400086df0195 0x5ae0b58669071a 0x8da0b6c79303d1) (w 0x42c0f580d10272 0x17b40b58021043e 0x5c6000804503e6 0x11bc21f82c909bd)) (q (w 0x129c221815b082a 0x116c2e58013034a 0x7cc2f6816b0042 0x41e481710b36) (w 0x4a0adc045040e 0x410c8221031e 0x4e1e480450042 0x4e009815b03d1)))) (q (q (q (w 0x17b4009816d0cdd 0x4e0b5804503e6 0x4a04ac09501a1 0x2009c00108c2) (w 0x9342cf40ef81de 0x165c0f580d10f26 0x7cc00081cd0b42 0x13120adc0450026)) (q (w 0x9b43dc84470e62 0x7cc00081cd0aae 0x11411e802106fa 0x56e0ad801308e2) (w 0x90c28a86bb0131 0x8f402c80d1040e 0x42c000821f0026 0x7ac010804502b6))) (q (q (w 0x4e00080cb0e22 0x4c04cc7190f71 0x1b4c01d415b8916 0x56c1e287890f8e) (w 0x8f402c80210e22 0x1b4c064403b808a 0x122c04d83c503e6 0x122c009803b0132)) (q (w 0xd44070403b809a 0x1ee424f80ca809b 0x1c7426b40018002 0xecc185814b04ae) (w 0x1e5c134841d088e 0x2440ab82170b6a 0x13141de80690b22 0x34409c80ef0d4e)))))))) (q (q (q (q (q (q (q (w 0x1ee400085fb054e 0x8f4010837d03e6 0xf3401d8013008a 0x4e371876c8003) (w 0xb9416e85a90ea9 0xee00487488043 0x1162f385f50bf5 0x266008800d0511)) (q (w 0x26201dc00d0075 0x174204dc3390696 0x79c06840c98e76 0x22e1a1808a8197) (w 0x7ac33280030589 0xf54000830b070a 0x1792001c76104be 0x15ea070c1e108c2))) (q (q (w 0x13442ae80910de2 0x118c36440ef8386 0x1d4184415b847a 0x9e203ac46b0672) (w 0xa6c0a9416b82fa 0x9bc1bd41538672 0xaac18386050562 0x15a20b6c25905ee)) (q (w 0xcd42b441718562 0x616222830a82fb 0x180a094c2670251 0xa7427a418d84ce) (w 0x63e17b84af081a 0x63c183803306b1 0x1ce42eb855b04b2 0x17f2019c21305ee)))) (q (q (q (w 0x81c071418f88ae 0x1162f38471008a 0xa6c1be809102d9 0x17b2071c2f7095e) (w 0x3ba070c0e301c2 0x56c2fd86ed008a 0x1e427a404580fa 0x175c137846d07ea)) (q (w 0x1ce41308033071e 0x38400082f70fbe 0x17cc0c780450752 0x3343cd40458002) (w 0x38605b87f280f3 0x342071c1cb01a1 0x50c06840ef83ae 0x56e0df81f48287))) (q (q (w 0x3420a2c1bf0289 0x1fbc068416d83a6 0x21e04380d08323 0x100a0cbc1bf0ead) (w 0xf94068419d837e 0x59e0df81668373 0x193a0e0c1bf0f3d 0x6fc04741c3837e)) (q (w 0x4fe09f80d0811f 0x342079c1bf01e5 0x6fc018408d811a 0x198426d85148063) (w 0x6fe16e829881a3 0x3e206ec32501b9 0xe243c781bf0a0e 0x19b41c541c586c6))))) (q (q (q (q (w 0x34e06983370e4e 0x72613687f905d5 0xf3c072819f0939 0x111418c8797083a) (w 0x3961368313088e 0x67e19082b10b6d 0x72e19886bd0529 0xe8204bc0970df5)) (q (w 0xc3422380930386 0x10ac04c41c3860e 0x173403940d781ae 0x31406b850706ba) (w 0x32039c2f705fa 0x2dc13786c701aa 0x22411d8307049e 0x1ffc03982f70ad2))) (q (q (w 0x262039c2f70612 0xcfc19982f7013e 0x114406b409f80e6 0x27c0c180c50402) (w 0x1ce0398333067e 0x187204fc1a30769 0x4335845f03c2 0x41c0e540c58ce2)) (q (w 0x35e23f840881ab 0x3120c1c1db0c65 0x1e8a0d1c183097e 0x9240ad41cb8122) (w 0x31c116815a839f 0x65401340c7839e 0x31a013c1410742 0x1834063c49d029e)))) (q (q (q (w 0x65622b86928283 0x1a4c0e7c4570d59 0x5040ebc16f03a7 0xa7c1288447004e) (w 0xf1c168826b059e 0x97c143828f07aa 0xbdc3b083850ea6 0x38a0a0c131088a)) (q (w 0x5040a181b901ae 0xa7c12887ed004e 0x111c225829704d6 0xe1414783d3050e) (w 0x35e12f87610262 0xbdc1ea80ef0a15 0x4c41c2825f051e 0xf7431940e38ec2))) (q (q (w 0x50617b850b03b6 0x14542a882750ce5 0x56c0ea82190486 0x4040a0823d0ac2) (w 0xd341a5833f019e 0xf54225832d0606 0xbdc13c803d007e 0x97c143828f078e)) (q (w 0xec0718131070a 0x1d4c3b082f901ae 0x75411781d68283 0x8f40ad8279007a) (w 0x6e617b816e8287 0x15720ebc6b503a5 0xcc40eec4790f56 0x1aac10681d70cfe)))))) (q (q (q (q (q (w 0x50c0dc863f0b1e 0x1f41f684050802 0x5043f6808f0e96 0xec13c803f01c6) (w 0xa1c1ea83c701ae 0x112c12f8753051e 0xe1417b82f9088e 0x34201fc7610262)) (q (w 0x4cc280408f8222 0xcc40ee83ed0742 0x1aac33f858f041a 0x1f4049819707aa) (w 0xfc010844704be 0x3463b082f90262 0x13fa06bc2b106a5 0x168c08383570a6e))) (q (q (w 0x38e198820d0c76 0x1fb2047c20d011d 0xfc01080d701a2 0x346098876105f2) (w 0x4ec3a782b30811 0x97c3ad81f30dae 0x4ee01f82f9088e 0x1d3c16380f307b9)) (q (w 0x24410b80030076 0xbe4098803f01a2 0x4ec17b80c50ec2 0x4ee163800881a3) (w 0xb7c16380f302dd 0xfc17b82b10076 0x3ce068876105f2 0x136a0a0c1a90821)))) (q (q (q (w 0xf1c0b74143841a 0x34417b80f30062 0xacc163803a8063 0x97c1ec86d70516) (w 0x4c41c282f9088e 0x4ea068c03f0ec2 0x111c145819701d6 0xacc0e182be81d7)) (q (w 0xbe4222803b0136 0x4ee0e1848681e7 0x16e40cbc45f0c51 0x2d402041a98492) (w 0x117c0b286290296 0x1acc156851709de 0x1a940d881a90c7e 0x10c205ac44504a6))) (q (q (w 0x52e20783550a92 0x9c0a580c70d59 0x163c08781b1016a 0x19fc35286930ae6) (w 0xbdc0b780c50bf2 0xcb422383a10266 0x111409d834f0606 0x43c0d8814a804f)) (q (w 0x1a9434985730b1e 0x2d606285f90cfe 0x9c0f2801902de 0xe8409d832d069e) (w 0x9e17b8447088a 0x127425b821902ed 0x146c22b86ad03ca 0x15cc0d884330a9a))))) (q (q (q (q (w 0x17e433f86a50d26 0xb2401383ed02de 0x3cc16582cd05c2 0xf541e983c704fe) (w 0xc423880eb076e 0xe1417b844504be 0x4c401f802105ae 0x9e068876105f2)) (q (w 0x168c0a880a50dcd 0x12dc10c82310c52 0x1ab40f2849d029e 0xd3c2c780b5021e) (w 0x3141968471027e 0x15cc0d886930cfe 0x1ab2018c5f90d4a 0x132408984950296))) (q (q (w 0xb5c01881350c7e 0x1a4c33f80c5065a 0x17e435285730362 0xa2c1db83c702de) (w 0xb2c17082c70592 0xac4001803b05be 0x3440138191012a 0xbdc1c2803f0042)) (q (w 0x4c4222844705f2 0x262001c76104be 0x5cc19f85a90e6e 0x88c023878d04be) (w 0x8600181870ec2 0x35a013c3c70fd1 0xc64143809b0642 0x11c05b826f031a)))) (q (q (q (w 0x11c013816f0063 0x61c3b082230042 0x97c00181cb0f1a 0x1a4c07c81ce807f) (w 0xc840f681f30992 0xf6409e875301ae 0x840188047004e 0x1e340c387610446)) (q (w 0xfc12f80030396 0x168c07f80d4814b 0x3e433f858f0d56 0xd5c36c40c78f86) (w 0x1aac2d18143020e 0x18e2068c67f0b1e 0x78400a861708be 0x3ec06380d103e2))) (q (q (w 0xc94062807d019a 0xe404d80990642 0x1e8c0b682c7007a 0xc40238027065a) (w 0x61c3b082230042 0xb5c01f825f0396 0xe6001878d0562 0x18fc08f832f01a1)) (q (w 0x1aac192808f01c6 0x26c17a8099033e 0x19fc15882d7065a 0x23e2fc858f0d4a) (w 0x1c840ae817b01bd 0x814060863e818f 0x147c0a0802303fa 0x14ec29a83ed09ca))))))) (q (q (q (q (q (q (w 0x1a6c1ab837f0ec6 0x102011c10f0362 0x8c2d1863b018e 0x15cc05a86ad08d2) (w 0xb2410a82cb059a 0x23c15082c105c2 0x1a94349858f0bf2 0xa2c1db83d50cfe)) (q (w 0x5b40db82d70072 0x9c19687a300fa 0xc401f80c5008e 0x61c3b082230042) (w 0x97c00181cb0f1a 0xf541ee4023814a 0xfc0628023051e 0x11c01080270062))) (q (q (w 0x72c12f87610446 0x8e001878d030e 0xa3c142804704a1 0xa2c02a81668063) (w 0x4c4128865d04aa 0x61c12f816d0ec2 0xe601183d30006 0x6400a845b0c2d)) (q (w 0x10d406683a302d6 0x7c43da81e108ce 0xc8401387a30396 0xac40068339064a) (w 0x1d840c3803105be 0x9bc001878d0262 0x8c1e980470516 0x5ac068401584be)))) (q (q (q (w 0x54062807d019a 0xc84192833904de 0x11c00680270516 0x1e8c0e5816d0072) (w 0x1e3415882d7065a 0xf4c01882df05da 0x97c3b08003030e 0x5ba00ac0230262)) (q (w 0x11c013828b04de 0x97c00a802307a6 0xd4c02a819c802b 0x94415282550516) (w 0xc415882ed002a 0x1e340c3802307a6 0x1d84001816d0396 0xea001c25f0262))) (q (q (w 0xba00ac2fb05f2 0x12443124019807a 0x12b424d402388d2 0xf4403983e2804f) (w 0x36c3fe82a4805f 0xc619d836d08da 0x11442f287950be5 0xbc2f682f708aa)) (q (w 0x9141b68074805f 0x1cec2d5803304de 0x42f9818f05ee 0x17ba019c02f0bf2) (w 0x17e4019804500e6 0x11742f64033805e 0x17e400085f30066 0x54c04c402f805e))))) (q (q (q (q (w 0xd0400185290972 0xce25d81230e4a 0x109201cc4010131 0x15dc1178421083a) (w 0xe9c0a6836a8077 0x77c017403d8682 0x312020c61d007f 0xf601e8675089e)) (q (w 0xa1a022c1370755 0x88a023c2b70566 0x1972047c3e70232 0x19da052c0ad016e) (w 0xc34440b58006 0x3060ed8524816f 0x23e187809d011d 0xbdc3f080750489))) (q (q (w 0x6ac27d407584de 0x171c1218247043a 0x433540af815e 0x31e0e6845f0a16) (w 0xc4a068c4530b09 0x1a0a03ac2f700ea 0xdcc04c40d580e6 0xa6c02640db86da)) (q (w 0x148c22a8050809b 0xf7c017405188a6 0x31e23080c681bf 0xb62071c2ed037d) (w 0xdcc07240eb8002 0x3ce234822881cb 0x6a00bc083002d 0x7cc0174005800a)))) (q (q (q (w 0x3e61e7802e8037 0xba02ac055005d 0x5840af402f8196 0x3ee0b081468197) (w 0xf8207fc1610289 0x5840ad410782c2 0x44e02a828a821f 0x30208cc0030c6d)) (q (w 0x16402840c188aa 0x66429840518182 0x146028865d0002 0x16600081f10c71) (w 0x142060c08900a1 0xd8416580370eda 0x9b414983c7071a 0x18bc0be8030806f))) (q (q (w 0xc431782268063 0x24410b83ff0b8a 0x4c62288678823f 0x19fa099c7b50cf9) (w 0x6a09ac11f03d2 0x4cc0f886350f26 0x2d408f867f026a 0x24410b85d0816b)) (q (w 0x127c2a1834f07aa 0x2d402486d308d2 0xc32024c11f0cfe 0xff205ac34d04c6) (w 0x7c22a861f0172 0xbdc024813103c6 0x1e44022801e8093 0x12431782a90612)))))) (q (q (q (q (q (w 0x19fa00fc3ff05ee 0x117c33c404582d2 0x7c33f80450002 0x7c2278682803f) (w 0x1260e880fe808b 0x3fe12d83d307e1 0x19e201bc09d006d 0x11433f800108ae)) (q (w 0x1b0a022c01f0d06 0x3cc04d836d0072 0x3402840398422 0x142004c0090022) (w 0x1e00780070016 0xe241c3833301c5 0xd9c1af80088017 0x188a005c1ef0016))) (q (q (w 0x262006c45108aa 0x15410980e50dfa 0x32a007c26d01f2 0x6424e81d50342) (w 0x48c0e240118896 0x10043d640198962 0x84c12e80988137 0x9b407281c9002e)) (q (w 0x1e040088318802f 0x81c18040118172 0x1f8406d80748133 0x61c02840758106) (w 0xbdc3e68315015a 0x2b622a862a8107 0x322065c4510e85 0xe9c1a584a50072)))) (q (q (q (w 0xe600382f708d2 0x12ba064c09300a1 0x1c40044095812a 0x36e041837306da) (w 0x24c079c7d100a1 0x22049c2f70112 0x20c1b9836d09c6 0x3c01f800c823f)) (q (w 0x37c02a83f68263 0xdcc1b680090262 0x114434a40df8106 0x1f8405687950263) (w 0xdcc1b6800905ee 0xe5c2aa40ad8106 0x4e428041338272 0x89419487bc826b))) (q (q (w 0xcc4049811f01ae 0x3405c83170196 0xd8c17b8463020e 0xc12c80ad08e2) (w 0xdcc1b6800900e2 0x5c402840938106 0xbdc0f1809d0392 0x16ec31e40d784b2)) (q (w 0x35c05680930232 0x20c1b9836d0012 0x41e10385808127 0x4d408cc4510d09) (w 0x3405c83170196 0x24038800305ee 0x2b4041837306da 0x32c13682388197))))) (q (q (q (q (w 0x41c12c809305ce 0xdcc1b6800900e2 0x24e06f80ad0106 0x24c01c80d70261) (w 0x20c1b9836d0012 0x66c0ed82d4815b 0x240498039015a 0x1c041837306da)) (q (w 0x35c2dd81188073 0x20c1b9836d0012 0x11442c540ad8006 0x1c406b80ad041a) (w 0xdcc1b6800905a6 0x76c00640ad8106 0x37c01c80ad0336 0xdcc1b680090126))) (q (q (w 0x302006c0070106 0xc4403580cf00be 0x14c174828704de 0xddc12c80710212) (w 0x20c1b9836d0012 0xbdc04a800d0202 0x20c1b9836d0012 0x360418363003e)) (q (w 0x1c0fc83a702f1 0x25c10b85b6803f 0xbdc37087390062 0x151c0d94039800e) (w 0x154c08d853d0ae6 0xef41c883ed07ae 0x1f4c028405f8d4a 0xbdc3c886f50112)))) (q (q (w 0x22041c32d00d7 0xe43178031069a 0x6d400f4031800e 0x5242db401f873e) (w 0x1c0c040398d8e 0x256003822e8127 0x62204bc007041d 0x1c05440ad800e)) (q (w 0x30600383848153 0x30a065c00703f1 0x1c01140c3800e 0x35e00386f28047) (w 0x10e201dc0070075 0x1b6c0ca4007800e 0x1d40c386ad014a 0xa585ee)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(1,229),(2,66498963746530484617977989),(3,9408979020804318355639),(4,14631420108),(5,140754602959008),(6,17114521721),(7,1148549861878718504),(8,631424986385772045755894652969),(9,1044958823239434373),(10,14161658060),(11,9408920468510933180624),(12,140202833797313),(13,2039848),(14,968378385771675814),(15,9408979024653212901496),(16,16108003553),(17,9408979010907908071607),(18,1153054010859167904),(19,1148550411231813822),(21,140204712927451),(22,27041058653990799869635227655073473096724599087140),(23,426024),(24,9408956502805040046200),(25,16980385985),(27,1144046262251462871),(28,9150598488687287386232),(29,77380661434356520065622188),(30,1139543211977130070),(31,1499176),(32,117653515976744),(33,1139537163991171100),(34,1835104),(35,130305886830728),(36,5152328796552643804226143910273065),(37,932352885542494341),(38,626459623230327427493937692812),(40,9798992004),(42,1122344),(43,517282369375186869726752533728843304239136),(44,16710942784),(45,33852911673054519103692804),(46,7674638256169058181253),(47,185597557069226478234416014431123337148712645414002729),(48,1013422626704695429),(50,139103322169537),(52,34155881083301065054822429),(53,1802455),(54,120956816244849),(56,1679517),(57,1843415),(58,140204713050327),(59,72544072541029185182908548),(60,15101173921),(61,7748434234164989026331),(65,1761373),(67,118207835955252),(69,15100780691),(70,103365100068916),(71,1040449720550473860),(73,12483674284),(74,140200551833772),(75,1148557008301310109),(76,563000535318700068),(77,9408979014206778736845),(78,15503909011),(79,628946084029563746231822835878),(80,17047404665),(82,1139547061274468472),(83,122060220711071),(84,16979845277),(85,100615448461398),(86,9408979020802640289975),(87,1012731670886960647221872500768),(90,125907839983764),(91,16643981412),(93,100615985537171),(94,74961333834901890245099640),(95,38387121307833780555612201),(96,14161166473),(97,139102650818719),(98,14362280022),(99,1753143),(100,10000416902),(101,1148557009375445212),(104,117658214146076),(105,77380403053824951515848824),(106,139652406165600),(107,118210855846020),(108,1139531116677685405),(109,17114521757),(110,995397782834741403),(112,15503908999),(113,15101280465),(114,140203236450511),(115,77380587570808036982833302),(117,16710942774),(118,140203907621023),(119,1499188),(120,76775054655261157344133270),(121,118211594043524),(122,4685909879623765975069),(124,15638257704),(125,1026915284114505769),(126,4686035998006323879967),(127,132506520756360),(134,11806479192864413949969),(135,1116998272918396969),(137,127556637982760),(146,11806208975238309601309),(147,1153054010859307153),(148,14430101663),(149,15101100189),(150,8560329699926749085863),(151,1013431975707672733),(153,3837377668281373466665),(170,4685909879624235917343),(171,14698127508),(177,623986464415239727803475075113),(183,15436791929),(188,9408956492909435781240),(190,13825712261),(191,1148557008301383839),(193,117660025798720),(194,16845930644),(195,1720453),(197,77078319244940828349309135),(203,136351656640615),(209,14362001472),(211,1387190602873348132),(218,1139547059999326328),(221,1126024165750956215),(224,74960485185574416478797877),(227,120410952949910),(228,1080990918592037060),(231,139654620708967),(233,139654621610104),(236,11806488217657465503775),(244,2039860),(251,1144029764140458105),(256,1117016417478754424),(260,37782658519626953905217568),(265,140202431144134),(266,1135030266232430748),(269,14352044306644888551455),(274,127557309071505),(288,4612194980714175078429),(293,114362498031749),(317,118208171507857),(318,8892380099902751432838),(328,1513271053555212304),(330,1711436584387518493),(342,11806353092076122742801),(346,1148557009375166637),(350,1148557009375518910),(365,87971467542661),(377,1153054010859290769),(383,1148550411634393254),(401,1761413),(414,9335169515514481582200),(418,9408979024647776305248),(419,14698602655),(429,89469292342119059658506281),(455,15436906723),(458,4685968444011913281567),(460,107599010140684363212816420),(467,140204713058509),(470,9408879933364500881543),(472,123705595445384),(480,1117018059497611305),(500,1153054010859290781),(501,14610298723676822274079),(508,1148557009375502556),(509,132506520756388),(515,125358687854692),(539,1787965337157812228),(570,17047142521),(582,17047535737),(587,1153061709319626942),(597,3121509),(599,14094540948),(607,14362787961),(616,3547445),(617,1783483730447679532),(623,981902380337037398),(626,3547421),(629,3252519),(630,136353804124215),(631,3449129),(632,1153061709319880894),(643,127008694296791),(653,3547457),(668,30527775292244086824968224),(672,1116979029250982008),(673,16980582641),(680,229256563753020),(682,1387164214594281513),(684,132506655137927),(690,9371954913970765414548),(692,1802373),(705,1878056573977665577),(714,1878058225996693540),(731,1117012568181407864),(732,1116993323036344440),(734,1153061709319733421),(751,14020088505352482988085),(756,11806353092076257116189),(757,9445872508401713160340),(780,136349240860792),(802,77078171598925696362324088),(805,2398346974700163596320),(808,9408956494009484279928),(811,14899929271),(814,1116972980930379896),(835,15436529751),(844,132506655146191),(846,136905304703030),(856,11806208974138932191261),(857,626473226892776309469433274421),(861,3416445),(863,4612100382582011887636),(866,140202162667679),(868,8053588008),(870,3121473),(877,127008023134358),(891,17047683159),(892,16980263069),(894,127557107761288),(895,3416373),(898,140204712927420),(902,16710549556),(903,1711436585461653596),(926,9150589481488032718968),(933,14765555869),(934,1085494518219407496),(935,1117025213370474616),(940,140204444623080),(955,139653412798519),(956,1148550411634622662),(957,3578961118363849621533),(967,1153054010859307168),(969,4612194980714980483113),(970,127008023134391),(972,17114521759),(974,1013430876867518624),(983,140204713017569),(985,118211594543254),(1010,16980304029)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735361,get4 s2735361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x2da06fc45b0c51 0x1a942c786c90482 0x177a052c0a50d56 0x168c1f786b10d9a) (w 0x1ab403a87990d56 0x20c001868908ae 0x40634982050d4a 0x404083c03f0c51)) (q (w 0x1aaa084c58f014a 0x3d414a85a30186 0x1b1422280108187 0x1aaa008c377046a) (w 0xc03a86890482 0x1aec06186ad0d4a 0x4240d782470a2a 0x44435281010c52))) (q (q (w 0x19fc052858f040a 0x168c39e80a68187 0x3c37e86ad01ea 0x29e136805501f2) (w 0x30c0538069016d 0x1a942c7867f014a 0x116c35640a580e6 0x76c0cb8692814f)) (q (w 0x145405740b78c7e 0x1a2418e85830a5a 0x44434d830f0006 0x122057c58f040a) (w 0xf4c07f83fb009e 0x18a4057803e8093 0x13e34986ad08be 0x1a4c057c45f020d)))) (q (q (q (w 0x49410d852a8187 0x15441048515063a 0xc00f86890d56 0x29434d8083061e) (w 0x168c2c78111040a 0x30c22f86290022 0x19fc34980b7009e 0x1d3c060874c8023)) (q (w 0x27405981c70db6 0xbdc0c3865c803f 0x46008809d01c2 0x1e5407884470d31) (w 0x4b2027c26d0172 0xbfc10984470e9e 0x1cc00840a58ef2 0x195c05a81788023))) (q (q (w 0x117c3c986290d12 0x443f280910d56 0x35c02380e6816b 0xb6c19e85b7010a) (w 0x2cc09480d9019e 0x1f943554047822a 0x2bc05a80b68187 0x2be34986a5039e)) (q (w 0x2bc008803103a5 0x35c37e80bc8063 0x2cc0e082db010a 0x30a057c011022a) (w 0x4bc01c40b581fa 0xe608e80b306ca 0x112c223809f0039 0x150403b827702b2))))) (q (q (q (q (w 0x2d4008401d810a 0x19fc28380e280ef 0x8f405785a300ee 0xfc364828d0d5a) (w 0x9b407c8055001e 0x29c314400f8062 0x1c42db407783b6 0x1dc07280858426)) (q (w 0x1de018826d0022 0x2cc02380c10db5 0x13ac0164047813a 0x104c28b84d309de) (w 0xe540ec845b0406 0x1aac02385a302aa 0xf0409c8793017e 0x1ab401b84c70d12))) (q (q (w 0xc41d280110d36 0x18fc00786a5035e 0x212016c67f00ee 0xc401680e504da) (w 0x12ac1cc402d8022 0x1a241e0870f0272 0x19400c86ab006e 0x95c00786a50106)) (q (w 0xb428380e30392 0x7408740198062 0x16dc03082b9009a 0x27426183490f3a) (w 0x4740698039001e 0x141c07181c90022 0x3e00c8031005a 0x38c0078363002d)))) (q (q (q (w 0x3e018802d0a0e 0x7c356804f01bd 0x292008c031001e 0x197200bc3cb04da) (w 0x4428385590026 0x9b400783cb002e 0x187a007c031013a 0x78430b401180e6)) (q (w 0x4e0f8805908be 0x88433c877b0085 0x1a5409c869700e6 0x1a44009801b0f26) (w 0x434280eb0002 0x6622d8776802f 0x400c84570c59 0x3c001801703c2))) (q (q (w 0x1e4c03a8694802f 0x7600086910d0a 0x1d4315401f88be 0x78400f86210f26) (w 0x1a7200fc01b0026 0x5c00e801f08be 0x3c00d80130006 0x7609c8098802f)) (q (w 0x69a00cc0010031 0x15ac310827b0272 0x134400482ad0092 0x157409483470a36) (w 0x3f410384770b32 0x4c00c862d0c56 0x150c000801b03c2 0x4c22d80d48027)))))) (q (q (q (q (q (w 0x1d6400981e10022 0x20c007801707b6 0x18a2008c0c7001f 0x4631f801103b6) (w 0x4e314800f09d9 0x19c200bc1db0c7d 0x32200cc00f0dee 0x7e033801b8112)) (q (w 0x2ec0488619019d 0x6d2016c1150162 0x11a406584950832 0x6ec04940318942) (w 0x106c1fc85bd071e 0x125c27881b5002a 0xe9c2508469057a 0xe601f8012806f))) (q (q (w 0x14e40fe805f0d65 0x168c3a5810b04ae 0x163c04880a9069e 0x1e4c355846900d2) (w 0xc3448039035e 0x10e35280110032 0x8c15a80ad0369 0x8e0188037012a)) (q (w 0x45c067801f00dd 0x4e435f401f8162 0x9f41124031840a 0x15a4130824b042a) (w 0x1394074403785e2 0x18c02b805b0aba 0x16e403d404781ee 0x14417d81bd008e)))) (q (q (q (w 0x10dc01480a3006e 0xc403e807f0102 0x86c1bf85270522 0x7c2d1835707d6) (w 0x15cc0d2805305e2 0x14cc08685e9048e 0x8242a8851509d2 0x163c08882050662)) (q (w 0x19c41be869b0cb6 0xe4008842b001e 0x8c35580030d12 0x7e00c80130086) (w 0xe400185830d11 0x10c01186ab040e 0xa600880190026 0xbc402e85b9019d))) (q (q (w 0x15cc0d2811b00a6 0xa428a82ad048e 0x24401685a30216 0x8c355801f040e) (w 0x4c00880190072 0x194409340118086 0x15cc09084ad004a 0x1e4c0108688803f)) (q (w 0x8406685ea804b 0x8633f83450946 0x8435580250cfd 0x4400c80390d4a) (w 0x165200bc013002e 0x8fc0c2851504ae 0x62c10c8495076e 0xe0c10080270832))))) (q (q (q (q (w 0x4e434482ed095a 0x40c06680030d12 0x6b40098023040a 0x168c01c81230c7e) (w 0x5c00c858f01da 0x1942009c0110cfe 0x19fc00c801300f2 0x5c256800b0022)) (q (w 0x7c008867f0032 0x4433f8019002e 0xfa4322878e8017 0x5c256800b023a) (w 0x2e008867f0032 0x4343800f0189 0x78400540018016 0xcc31940018002))) (q (q (w 0xf2c003400b8ce6 0xfc25f8000800f 0x11401e8672801f 0x4e039800e8023) (w 0x11200bc00d0919 0x113c00040138026 0x44c130808e8033 0x3e402a826d01c2)) (q (w 0x4009831b0082 0x400b800108aa 0x118c087400f801e 0x1592009c00f0002) (w 0x6a00bc001001a 0x400682f703ee 0x5e00b801b8172 0xbdc3d984af0011)))) (q (q (q (w 0x2e400b81c70172 0x1cc009801b0026 0x400684748013 0x4c0ed80088027) (w 0x4229859a8013 0xc20340138012 0x6e0018668802f 0x7e0008009097d)) (q (w 0x8600480110cdd 0x4004800702dd 0x7c33780190cea 0x5ba003c0090ce6) (w 0x1b42238015075a 0x2400086f900e2 0x19d400f80d1069e 0x400486730032))) (q (q (w 0x1a400b4015800e 0x11400381a3002a 0x1e0048001001e 0x6433a8233012d) (w 0x1441d8803503aa 0x55c002844b0156 0x244095808b0df2 0x19cc1a0801f023a)) (q (w 0x101a002c0070012 0x41404d864b0272 0x64c009803b09be 0x5fc25187af0056) (w 0x81400c86750e0a 0x440d780050b0a 0xdf400583410042 0x7c000800f000e))))))) (q (q (q (q (w 0x19a2002c0090ce6 0x13bc2aa841506b6 0x145c050816f0dfe 0x3c0d682ad0a2a) (w 0x1410380090002 0x984025817c800f 0x24402980cf0156 0x7c003856f0236)) (q (w 0x1e004866f0b0a 0x2e31981db003d 0x1e0228009000e 0x1400787930035) (w 0x7c0c180070012 0x4cc00740078012 0x4ac12b801b040e 0x76c3198585000a))) (q (q (w 0x1e004801f000e 0xcc4001801d0cd1 0x1c0028009001e 0xcb4179856e8023) (w 0x145404c84ad021a 0x19a409c85830142 0x4007866f0006 0x1140028007041a)) (q (w 0x6a003c0090022 0x3c11e800702c6 0x1600284710012 0x114c00280090015) (w 0x2400b40058002 0x3c0008005077e 0x3ba002c1e90003 0x438640078002)))) (q (q (w 0x2e00080868013 0xba007c0010119 0x3ec00740018002 0x2c06e817503f6) (w 0x37a001c00300d6 0x2e0028007089e 0xc8c3cc800301e5 0x600082f701b6)) (q (w 0x1ab2001c00d097d 0x2c3168455000a 0x18a2001c003000b 0xc00080c70012) (w 0x7000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h59 h64 h76 h92 h100 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735361 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1504,Z2796,Z4035⟩,⟨Z476,(R u100 Z1851 100),(R Z3205 u122 122),Z4139⟩,⟨Z777,(R u121 Z2109 121),Z3566,Z777⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2475,Z3946,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1560,Z2852,Z4057⟩,⟨Z529,(R u101 Z1895 101),Z3292,Z4159⟩,⟨(R u76 Z821 76),(R u101 Z2304 101),Z3668,(R u76 Z821 76)⟩,⟨(R u85 Z1168 85),(R Z2592 u122 122),Z3977,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,(R (R Z1628 u28 28) u64 64),Z2911,Z4077⟩,⟨Z556,Z1958,Z3309,Z556⟩,⟨Z928,(R u106 Z2367 106),Z3780,Z928⟩,⟨(R (R (R Z1310 u25 25) u28 28) u58 58),Z2665,Z3998,(R (R (R Z1310 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z291,(R u106 (R u100 Z1753 100) 106),(R u59 (R u57 Z3015 57) 59),Z4100⟩,⟨(R Z670 u69 69),(R u100 Z2044 100),Z3412,(R Z670 u69 69)⟩,⟨Z989,Z2413,Z3881,Z989⟩,⟨(R u92 (R u76 Z1430 76) 92),Z2695,Z4016,(R u92 (R u76 Z1430 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1515,Z2803,Z4041⟩,⟨(R u106 (R u76 Z489 76) 106),(R u100 Z1867 100),(R Z3210 u122 122),Z4145⟩,⟨Z786,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3572,Z786⟩,⟨(R u85 Z1104 85),(R Z2486 u108 108),Z3953,(R u85 Z1104 85)⟩⟩,⟨⟨Z88,Z1583,Z2858,Z4062⟩,⟨(R u76 Z539 76),(R u37 Z1908 37),Z3296,Z4164⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z2316 101),Z3696,(R u21 (R u1 Z842 1) 21)⟩,⟨Z1189,Z2636,Z3981,Z1189⟩⟩,⟨⟨(R u100 Z177 100),(R u92 Z1651 92),(R u121 Z2943 121),Z4085⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1986 101),Z3316,(R u92 (R u76 Z594 76) 92)⟩,⟨Z933,Z2371,Z3829,Z933⟩,⟨(R u92 Z1328 92),Z2678,Z4002,(R u92 Z1328 92)⟩⟩,⟨⟨Z335,(R u100 Z1797 100),(R u121 Z3132 121),Z4125⟩,⟨Z695,(R u100 Z2050 100),Z3462,Z695⟩,⟨(R Z1015 u28 28),Z2417,Z3898,(R Z1015 u28 28)⟩,⟨(R u92 Z1435 92),(R u101 (R u85 Z2745 85) 101),Z4020,(R u92 Z1435 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1541,Z2813,Z4047⟩,⟨(R u106 (R u76 Z498 76) 106),(R u37 Z1875 37),Z3247,Z4150⟩,⟨Z793,Z2214,Z3613,Z793⟩,⟨(R u85 Z1109 85),Z2541,Z3959,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1595,(R Z2884 u64 64),Z4066⟩,⟨(R u76 Z544 76),(R u101 Z1933 101),Z3300,(R u76 Z544 76)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2345,Z3756,(R u85 (R u65 Z875 65) 85)⟩,⟨Z1201,(R Z2644 u123 123),Z3985,Z1201⟩⟩,⟨⟨(R u76 Z184 76),(R u101 (R u65 Z1698 65) 101),(R u59 (R u57 Z3001 57) 59),Z4089⟩,⟨Z618,(R u101 Z1996 101),Z3321,Z618⟩,⟨Z945,Z2375,Z3861,Z945⟩,⟨(R u92 Z1375 92),Z2684,Z4008,(R u92 Z1375 92)⟩⟩,⟨⟨Z405,(R u100 Z1801 100),Z3158,Z4130⟩,⟨Z735,(R u100 Z2056 100),Z3512,Z735⟩,⟨(R u85 Z1060 85),Z2424,Z3914,(R u85 Z1060 85)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z2767,Z4026,(R u92 (R u76 Z1439 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1553,Z2840,Z4051⟩,⟨(R u106 Z504 106),(R u101 Z1890 101),(R Z3260 u123 123),Z4155⟩,⟨(R u76 Z810 76),(R (R Z2221 u108 108) u123 123),Z3617,(R u76 Z810 76)⟩,⟨Z1154,(R Z2567 u58 58),Z3965,Z1154⟩⟩,⟨⟨(R u65 Z127 65),Z1600,Z2907,Z4072⟩,⟨(R u76 Z548 76),(R u101 Z1938 101),Z3304,(R u76 Z548 76)⟩,⟨Z898,(R u106 Z2361 106),Z3763,Z898⟩,⟨(R u121 Z1271 121),Z2648,Z3990,(R u121 Z1271 121)⟩⟩,⟨⟨Z262,(R u106 (R u100 Z1749 100) 106),(R u59 (R u57 Z3011 57) 59),Z4096⟩,⟨Z648,Z2031,Z3328,Z648⟩,⟨Z982,Z2392,Z3875,Z982⟩,⟨(R u92 Z1424 92),(R u100 Z2689 100),Z4012,(R u92 Z1424 92)⟩⟩,⟨⟨(R u65 Z446 65),Z1817,(R (R Z3182 u61 61) u64 64),Z4134⟩,⟨Z748,(R u121 (R u106 Z2096 106) 121),Z3524,Z748⟩,⟨(R u85 Z1065 85),Z2429,Z3942,(R u85 Z1065 85)⟩,⟨(R u85 Z1475 85),Z2790,Z4031,(R u85 Z1475 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1511,Z2797,Z4036⟩,⟨(R (R Z481 u12 12) u42 42),(R u100 Z1857 100),(R Z3206 u122 122),Z4140⟩,⟨Z779,(R u106 Z2150 106),Z3568,Z779⟩,⟨(R u21 Z1078 21),(R Z2482 u108 108),Z3948,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1561,Z2853,Z4058⟩,⟨Z530,(R u101 Z1896 101),Z3293,Z4161⟩,⟨(R u76 Z822 76),(R u101 Z2310 101),Z3670,(R u76 Z822 76)⟩,⟨(R u85 Z1170 85),(R Z2593 u122 122),Z3978,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,(R (R Z1629 u28 28) u64 64),(R u121 Z2939 121),Z4078⟩,⟨Z557,(R u37 Z1972 37),Z3312,Z557⟩,⟨Z929,(R u106 Z2368 106),Z3783,Z929⟩,⟨(R (R (R Z1311 u25 25) u28 28) u58 58),Z2674,Z3999,(R (R (R Z1311 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z318,(R u106 Z1755 106),Z3052,Z4101⟩,⟨Z671,Z2045,Z3424,Z671⟩,⟨(R Z1010 u28 28),Z2414,Z3886,(R Z1010 u28 28)⟩,⟨(R u92 (R u76 Z1432 76) 92),(R u37 (R u21 Z2710 21) 37),Z4017,(R u92 (R u76 Z1432 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1516,Z2804,Z4043⟩,⟨(R u106 Z492 106),(R (R u100 Z1868 100) u108 108),Z3211,Z4146⟩,⟨Z787,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3574,Z787⟩,⟨(R u85 Z1106 85),(R Z2487 u108 108),Z3954,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z90 1),Z1588,Z2859,Z4063⟩,⟨(R u76 Z541 76),(R u37 Z1909 37),Z3297,Z4165⟩,⟨(R u85 (R u65 Z862 65) 85),Z2325,Z3725,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1193,Z2639,Z3982,Z1193⟩⟩,⟨⟨(R u76 Z178 76),Z1659,(R u121 Z2944 121),Z4086⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 Z1987 101),Z3317,(R u92 (R u76 Z599 76) 92)⟩,⟨Z936,(R u106 Z2372 106),Z3830,Z936⟩,⟨(R Z1339 u122 122),(R u100 Z2679 100),Z4003,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z352 u69 69),(R u100 Z1798 100),(R u121 Z3137 121),Z4126⟩,⟨Z697,Z2051,Z3501,Z697⟩,⟨(R u92 Z1020 92),Z2418,Z3902,(R u92 Z1020 92)⟩,⟨(R u92 (R u76 Z1436 76) 92),(R u101 (R u85 Z2746 85) 101),Z4021,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1546,Z2815,Z4048⟩,⟨(R u106 (R u76 Z500 76) 106),(R u37 Z1879 37),Z3257,Z4151⟩,⟨Z797,(R (R Z2217 u108 108) u123 123),Z3614,Z797⟩,⟨(R u85 Z1111 85),(R (R Z2562 u49 49) u58 58),Z3960,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1597,(R Z2885 u64 64),Z4069⟩,⟨(R u76 Z545 76),(R u101 Z1934 101),Z3301,(R u76 Z545 76)⟩,⟨Z883,(R u106 Z2356 106),Z3759,Z883⟩,⟨Z1202,(R Z2645 u123 123),Z3986,Z1202⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u101 (R u65 Z1703 65) 101),(R u59 (R u57 Z3002 57) 59),Z4090⟩,⟨Z621,(R u101 Z1997 101),Z3322,Z621⟩,⟨Z962,Z2379,Z3866,Z962⟩,⟨Z1384,(R u100 Z2685 100),Z4009,Z1384⟩⟩,⟨⟨(R u65 Z434 65),Z1808,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4131⟩,⟨Z737,Z2057,Z3517,Z737⟩,⟨(R u85 Z1061 85),Z2425,Z3915,(R u85 Z1061 85)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z2768,Z4027,(R u92 (R u76 Z1440 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1556,Z2841,Z4052⟩,⟨(R u106 Z505 106),(R u101 Z1891 101),(R Z3262 u123 123),Z4156⟩,⟨(R u76 Z814 76),(R u44 Z2229 44),Z3619,(R u76 Z814 76)⟩,⟨(R u85 Z1156 85),(R Z2588 u122 122),Z3971,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1601,Z2908,Z4074⟩,⟨Z550,(R u101 Z1939 101),Z3306,Z550⟩,⟨Z922,(R u106 Z2362 106),Z3764,Z922⟩,⟨(R u121 Z1274 121),Z2654,Z3991,(R u121 Z1274 121)⟩⟩,⟨⟨(R Z270 u5 5),(R u100 Z1750 100),(R u59 (R u57 Z3012 57) 59),Z4097⟩,⟨Z651,(R Z2034 u36 36),Z3331,Z651⟩,⟨Z983,Z2405,Z3876,Z983⟩,⟨(R u92 (R u76 Z1426 76) 92),(R u100 Z2690 100),Z4013,(R u92 (R u76 Z1426 76) 92)⟩⟩,⟨⟨Z455,(R u100 Z1845 100),(R (R Z3184 u58 58) u64 64),Z4136⟩,⟨Z772,(R u121 (R u106 Z2100 106) 121),Z3525,Z772⟩,⟨(R u85 Z1066 85),Z2432,Z3943,(R u85 Z1066 85)⟩,⟨(R u85 Z1481 85),Z2791,Z4032,(R u85 Z1481 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1512,Z2798,Z4037⟩,⟨(R u76 Z486 76),(R (R u100 Z1865 100) u108 108),(R Z3207 u122 122),Z4141⟩,⟨Z780,(R u106 Z2161 106),Z3569,Z780⟩,⟨(R u21 Z1080 21),(R Z2483 u108 108),Z3951,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z71 65),Z1562,Z2855,Z4060⟩,⟨Z531,(R u101 Z1898 101),Z3294,Z4162⟩,⟨Z830,(R u101 Z2311 101),Z3680,Z830⟩,⟨Z1182,Z2594,Z3979,Z1182⟩⟩,⟨⟨(R u100 Z174 100),(R (R Z1631 u28 28) u64 64),(R u121 Z2940 121),Z4083⟩,⟨Z558,Z1983,Z3314,Z558⟩,⟨Z930,Z2369,Z3810,Z930⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z2675,Z4000,(R (R (R Z1312 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z320,(R u106 Z1758 106),(R u92 Z3096 92),Z4102⟩,⟨Z678,(R u100 Z2048 100),Z3458,Z678⟩,⟨(R Z1011 u28 28),Z2415,Z3896,(R Z1011 u28 28)⟩,⟨(R u92 Z1433 92),(R u101 (R u85 Z2736 85) 101),Z4018,(R u92 Z1433 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1519,Z2806,Z4045⟩,⟨(R u106 Z495 106),(R (R u100 Z1869 100) u108 108),(R (R Z3235 u61 61) u64 64),Z4147⟩,⟨Z791,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3589,Z791⟩,⟨(R u85 Z1107 85),(R u121 Z2516 121),Z3957,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1589,Z2860,Z4064⟩,⟨(R u76 Z542 76),(R u37 Z1913 37),Z3298,Z4166⟩,⟨(R u85 (R u65 Z868 65) 85),Z2329,Z3732,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1199,(R Z2641 u123 123),Z3983,Z1199⟩⟩,⟨⟨(R u100 Z180 100),(R u37 (R u1 Z1666 1) 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4087⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 Z1988 101),Z3318,(R u92 (R u76 Z603 76) 92)⟩,⟨Z941,(R u106 Z2373 106),Z3832,Z941⟩,⟨Z1341,(R u100 Z2681 100),Z4004,Z1341⟩⟩,⟨⟨Z401,(R u100 Z1799 100),(R u121 Z3143 121),Z4128⟩,⟨Z719,(R u100 Z2054 100),Z3509,Z719⟩,⟨(R u92 Z1023 92),Z2420,Z3903,(R u92 Z1023 92)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z2753,Z4024,(R u92 (R u76 Z1437 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1548,Z2837,Z4049⟩,⟨(R u106 (R u76 Z501 76) 106),(R u37 (R Z1888 u5 5) 37),(R Z3258 u123 123),Z4152⟩,⟨(R u76 Z804 76),(R (R Z2219 u108 108) u123 123),Z3615,(R u76 Z804 76)⟩,⟨(R u85 Z1112 85),(R (R Z2563 u49 49) u58 58),Z3961,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1598,Z2899,Z4070⟩,⟨(R u76 Z546 76),(R u101 Z1936 101),Z3302,(R u76 Z546 76)⟩,⟨Z894,Z2358,Z3761,Z894⟩,⟨Z1217,(R Z2646 u123 123),Z3987,Z1217⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u101 (R u65 Z1704 65) 101),(R u59 (R u57 Z3003 57) 59),Z4092⟩,⟨Z622,(R u101 Z1998 101),Z3325,Z622⟩,⟨Z971,Z2388,Z3868,Z971⟩,⟨(R Z1393 u123 123),(R u100 Z2687 100),Z4010,(R Z1393 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z1810,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4132⟩,⟨Z742,Z2061,Z3519,Z742⟩,⟨(R u85 Z1062 85),Z2426,Z3940,(R u85 Z1062 85)⟩,⟨(R u92 Z1442 92),Z2771,Z4029,(R u92 Z1442 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1557,Z2849,Z4055⟩,⟨Z512,(R u101 Z1892 101),(R Z3263 u123 123),Z4157⟩,⟨(R u76 Z816 76),(R u44 (R (R (R Z2247 u12 12) u36 36) u42 42) 44),Z3620,(R u76 Z816 76)⟩,⟨(R u85 Z1158 85),(R Z2589 u122 122),Z3972,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1606,Z2909,Z4075⟩,⟨Z551,(R u101 Z1941 101),Z3307,Z551⟩,⟨Z925,Z2365,Z3776,Z925⟩,⟨(R u121 Z1277 121),Z2660,Z3992,(R u121 Z1277 121)⟩⟩,⟨⟨Z284,(R u100 Z1751 100),(R u59 (R u57 Z3013 57) 59),Z4098⟩,⟨(R Z668 u69 69),(R u100 Z2042 100),Z3339,(R Z668 u69 69)⟩,⟨Z984,Z2409,Z3879,Z984⟩,⟨(R u92 Z1427 92),Z2691,Z4014,(R u92 Z1427 92)⟩⟩,⟨⟨Z459,(R u100 Z1848 100),Z3200,Z4137⟩,⟨Z775,(R u121 Z2102 121),Z3540,Z775⟩,⟨(R u85 Z1068 85),Z2435,Z3944,(R u85 Z1068 85)⟩,⟨Z1500,Z2793,Z4033,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1513,Z2802,Z4040⟩,⟨(R u76 Z488 76),(R (R u100 Z1866 100) u108 108),(R Z3209 u122 122),Z4143⟩,⟨Z781,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3570,Z781⟩,⟨(R u85 Z1103 85),(R Z2484 u108 108),Z3952,(R u85 Z1103 85)⟩⟩,⟨⟨Z87,Z1563,Z2856,Z4061⟩,⟨(R Z534 u12 12),(R u101 (R Z1904 u69 69) 101),Z3295,Z4163⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2313 101),Z3689,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1187,Z2630,Z3980,Z1187⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z1632 u28 28) u64 64),(R u121 Z2942 121),Z4084⟩,⟨Z564,(R u101 Z1985 101),Z3315,Z564⟩,⟨Z932,Z2370,Z3827,Z932⟩,⟨(R (R Z1314 u28 28) u58 58),(R u100 Z2676 100),Z4001,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z331,(R u100 Z1796 100),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4124⟩,⟨Z694,(R u100 Z2049 100),Z3460,Z694⟩,⟨(R Z1014 u28 28),Z2416,Z3897,(R Z1014 u28 28)⟩,⟨(R u92 (R u76 Z1434 76) 92),(R u101 (R u85 Z2742 85) 101),Z4019,(R u92 (R u76 Z1434 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1536,Z2811,Z4046⟩,⟨(R u76 Z496 76),(R (R u100 Z1870 100) u108 108),Z3245,Z4149⟩,⟨Z792,Z2170,Z3591,Z792⟩,⟨(R u85 Z1108 85),Z2537,Z3958,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1592,Z2871,Z4065⟩,⟨(R u76 Z543 76),(R u101 Z1932 101),Z3299,Z4167⟩,⟨(R u85 (R u65 Z873 65) 85),Z2339,Z3752,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1200,(R Z2642 u123 123),Z3984,Z1200⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u101 (R u65 Z1692 65) 101),(R u59 (R u57 Z3000 57) 59),Z4088⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 Z1995 101),Z3319,(R (R u76 Z613 76) u108 108)⟩,⟨Z944,(R u106 Z2374 106),Z3854,Z944⟩,⟨(R (R Z1362 u25 25) u28 28),(R u100 Z2683 100),Z4006,(R (R Z1362 u25 25) u28 28)⟩⟩,⟨⟨Z404,(R u100 Z1800 100),(R u121 Z3144 121),Z4129⟩,⟨Z723,(R u100 Z2055 100),Z3510,Z723⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2421,Z3908,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1438 92),Z2764,Z4025,(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1550,Z2838,Z4050⟩,⟨(R u106 Z503 106),(R u101 Z1889 101),(R Z3259 u123 123),Z4153⟩,⟨(R u76 Z808 76),(R (R Z2220 u108 108) u123 123),Z3616,(R u76 Z808 76)⟩,⟨(R u21 Z1131 21),(R (R Z2565 u49 49) u58 58),Z3963,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1599,Z2906,Z4071⟩,⟨(R u76 Z547 76),(R u101 Z1937 101),Z3303,(R u76 Z547 76)⟩,⟨Z897,Z2359,Z3762,Z897⟩,⟨Z1223,Z2647,Z3988,Z1223⟩⟩,⟨⟨Z261,Z1712,(R u59 (R u57 Z3010 57) 59),Z4095⟩,⟨Z645,Z2011,Z3327,Z645⟩,⟨Z981,Z2389,Z3874,Z981⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2688,Z4011,(R u92 (R u76 Z1423 76) 92)⟩⟩,⟨⟨(R u65 Z440 65),Z1811,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4133⟩,⟨Z746,(R u121 (R u106 Z2093 106) 121),Z3521,Z746⟩,⟨(R u85 Z1064 85),Z2427,Z3941,(R u85 Z1064 85)⟩,⟨(R (R Z1470 u25 25) u61 61),Z2776,Z4030,(R (R Z1470 u25 25) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1559,Z2851,Z4056⟩,⟨Z524,(R u101 Z1894 101),Z3291,Z4158⟩,⟨(R u76 Z820 76),(R u37 Z2278 37),Z3665,(R u76 Z820 76)⟩,⟨(R u85 Z1166 85),(R Z2591 u122 122),Z3973,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1627 u28 28),Z2910,Z4076⟩,⟨Z554,Z1957,Z3308,Z554⟩,⟨Z927,(R u106 Z2366 106),Z3778,Z927⟩,⟨Z1288,Z2662,Z3997,Z1288⟩⟩,⟨⟨Z286,(R u106 (R u100 Z1752 100) 106),(R u59 (R u57 Z3014 57) 59),Z4099⟩,⟨(R Z669 u69 69),(R u100 Z2043 100),Z3380,(R Z669 u69 69)⟩,⟨Z985,Z2411,Z3880,Z985⟩,⟨(R u92 (R u76 Z1428 76) 92),(R u100 Z2692 100),Z4015,(R u92 (R u76 Z1428 76) 92)⟩⟩,⟨⟨Z465,(R u100 Z1850 100),Z3204,Z4138⟩,⟨Z776,(R u121 Z2106 121),Z3564,Z776⟩,⟨(R u85 Z1073 85),(R Z2459 u64 64),Z3945,(R u85 Z1073 85)⟩,⟨Z1501,Z2794,Z4034,Z1501⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
