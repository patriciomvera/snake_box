import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2716423 : Store4 := (node (node (node (node (node (lf 57349) (lf 11745419407) (lf 139103322218715) (lf 3219847)) (node (lf 113811198713999) (lf 851282596235411612) (lf 495453140528414758) (lf 10604036126)) (node (lf 972865490711117960) (lf 8560262142083443769480) (lf 508967238281003088) (lf 14228676692)) (node (lf 99517145063557) (lf 132506252353737) (lf 3293443) (lf 16913358972))) (node (node (lf 2483200005) (lf 132503030833321) (lf 69825498701903) (lf 131951059927056)) (node (lf 3422740499) (lf 680003) (lf 7047028777) (lf 16107044899)) (node (lf 51129505521685) (lf 6241787981) (lf 1007699) (lf 1597566)) (node (lf 1384489) (lf 522468140014665748) (lf 3211559) (lf 1384489))) (node (node (lf 9597689991) (lf 434217) (lf 53332622835744) (lf 10201382936)) (node (lf 86321931657363) (lf 117111478853765) (lf 62129722662957) (lf 138549740404776)) (node (lf 53328528793629) (lf 6375989319) (lf 8389615675) (lf 15772319828)) (node (lf 1532077) (lf 123159866671304) (lf 3227973) (lf 1532077))) (node (node (lf 110511187370119) (lf 68723570860061) (lf 59930430971973) (lf 125354795368476)) (node (lf 7822122132367603810436) (lf 113812943986823) (lf 9298240007368015970476) (lf 548928)) (node (lf 88521223381137) (lf 53331750395977) (lf 69827243663455) (lf 131956428636256)) (node (lf 15906250925) (lf 51133398294557) (lf 3277149) (lf 15906250925)))) (node (node (node (lf 548871) (lf 8781505959783715618958) (lf 123709890928797) (lf 92368640737296)) (node (lf 927837191354318991) (lf 69823350956079) (lf 62129454243941) (lf 10604232734)) (node (lf 972865490711117960) (lf 745551) (lf 141303419347177) (lf 15033983072)) (node (lf 125906229436549) (lf 8855446076609906966728) (lf 3211529) (lf 16107159664))) (node (node (lf 11074084997) (lf 1080961229026328720) (lf 69825364418639) (lf 86871619387416)) (node (lf 1220629) (lf 1613893) (lf 132506789159081) (lf 11274813480)) (node (lf 8117414157133615939732) (lf 7315628109) (lf 1024117) (lf 125357748158536)) (node (lf 92919941079177) (lf 118761551593620) (lf 3162411) (lf 92919941079177))) (node (node (lf 13355835527) (lf 532505) (lf 123709890896033) (lf 138548666662936)) (node (lf 117108525670547) (lf 7822338331541218279556) (lf 68726792429645) (lf 13087703092)) (node (lf 53328528777241) (lf 7449731087) (lf 68727732019293) (lf 15033172054)) (node (lf 1925307) (lf 6376104027) (lf 3342663) (lf 1925307))) (node (node (lf 110511187370117) (lf 68723839311901) (lf 4280113054993776934948) (lf 138548935098396)) (node (lf 47830433718279) (lf 1646665) (lf 62129856897103) (lf 704576)) (node (lf 1008894837821505680) (lf 62128917192721) (lf 69827176415294) (lf 15301697636)) (node (lf 12684992653) (lf 53332555767837) (lf 3228003) (lf 12684992653)))) (node (node (node (lf 1204359) (lf 35737416605713) (lf 139103053717661) (lf 13087408144)) (node (lf 6493974569610265067656) (lf 11732417495893935505438) (lf 62129454243913) (lf 1597475)) (node (lf 102815008792731) (lf 1794253) (lf 9445818464107210014896) (lf 1597542)) (node (lf 1368103) (lf 6107603027) (lf 3211543) (lf 1368103))) (node (node (lf 11074183301) (lf 33538661834773) (lf 123710025195679) (lf 10201071640)) (node (lf 15944596496389) (lf 46734143692805) (lf 909419) (lf 116559507521576)) (node (lf 34636696870935) (lf 14027432077) (lf 8389566565) (lf 131954818023496)) (node (lf 792726454291169416) (lf 51682885648454) (lf 3326251) (lf 792726454291169416))) (node (node (lf 40133852209159) (lf 4228341811) (lf 8302034753247350751392) (lf 98966515908636)) (node (lf 117108525703317) (lf 1630279) (lf 110016824881924623630434348) (lf 123157382692916)) (node (lf 35736342700049) (lf 14966972615) (lf 563017030879117372) (lf 1925206)) (node (lf 4094042157) (lf 14967087323) (lf 3260747) (lf 4094042157))) (node (node (lf 110512261177481) (lf 95507501207548606221221916) (lf 129757943210180) (lf 10603724830)) (node (lf 1253401) (lf 468418346611163144) (lf 69826438291535) (lf 876608)) (node (lf 811043) (lf 132505178595529) (lf 17249042656) (lf 15301853284)) (node (lf 3288719399) (lf 68725718556749) (lf 3309933) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 97318524493969) (lf 69825498701915) (lf 123154966773776)) (node (lf 7674638256168252833928) (lf 292768064666468384) (lf 7047258185) (lf 15033172003)) (node (lf 981886983818403986) (lf 1925339) (lf 9445818463007429755056) (lf 16107724912)) (node (lf 96218610196615) (lf 51132995510293) (lf 3326231) (lf 96218610196615))) (node (node (lf 1543577607) (lf 12617949332) (lf 122610177917086) (lf 116558433779736)) (node (lf 46731190509573) (lf 97926681079912863791333380) (lf 1958123) (lf 11275124776)) (node (lf 999903581619609754) (lf 1695823) (lf 7852564533) (lf 123159530176596)) (node (lf 1044931881915957384) (lf 123709622493385) (lf 3211583) (lf 1044931881915957384))) (node (node (lf 79790579942186610048679940) (lf 104466222637210) (lf 6913040483) (lf 109961632350236)) (node (lf 99516339626117) (lf 47833655336967) (lf 139104396091597) (lf 15772057652)) (node (lf 123705863954589) (lf 8781650092566125265038) (lf 140754468831420) (lf 125359358771296)) (node (lf 7315365933) (lf 53332555817045) (lf 3211601) (lf 7315365933))) (node (node (lf 87420906365063) (lf 103915996946589) (lf 129757741613220) (lf 116558836432926)) (node (lf 88520954912905) (lf 8560262142083443769540) (lf 132507191861423) (lf 1032256)) (node (lf 55528357404677) (lf 123709085556937) (lf 3195139) (lf 16912449638)) (node (lf 7449468967) (lf 105180088500219139439820828) (lf 3285391) (lf 7449468967))))) (node (node (node (node (lf 155653) (lf 16040452263) (lf 139103053766869) (lf 83572547584016)) (node (lf 113810124955783) (lf 1135011022429847708) (lf 468430992672604198) (lf 10604077086)) (node (lf 118757994471572) (lf 8560262142083443753096) (lf 508967238281003056) (lf 704579)) (node (lf 125906229469349) (lf 123709085524113) (lf 3318163) (lf 1032299))) (node (node (lf 4630683653) (lf 132503030833297) (lf 69825498701855) (lf 138548129792016)) (node (lf 3025491222364862709779) (lf 811075) (lf 132506789388489) (lf 16912449571)) (node (lf 103914654638235) (lf 7315529805) (lf 1007667) (lf 116561655005256)) (node (lf 2751782921) (lf 121510330671253) (lf 3227943) (lf 2751782921))) (node (node (lf 11208302727) (lf 434201) (lf 53332488618016) (lf 10201423896)) (node (lf 99516071190675) (lf 125907571875973) (lf 68727060930637) (lf 11275321384)) (node (lf 35736342749201) (lf 7449731143) (lf 8523833435) (lf 131955623329876)) (node (lf 1925293) (lf 123159866671256) (lf 3293509) (lf 1925293))) (node (node (lf 110512261111943) (lf 68723839311925) (lf 59930162274341) (lf 10469818396)) (node (lf 7822230220957683957892) (lf 113263121064130) (lf 9298226494919463764140) (lf 1597504)) (node (lf 123705863938201) (lf 62128917192777) (lf 69827243663423) (lf 138553498501216)) (node (lf 12684992677) (lf 68725718605853) (lf 3342685) (lf 12684992677)))) (node (node (node (lf 9518817198302440767492) (lf 1450033) (lf 139103322218701) (lf 98965710602256)) (node (lf 44533509398543) (lf 69823350956063) (lf 7047274597) (lf 11274616867)) (node (lf 17044376608787) (lf 12175328519692063703106) (lf 141303419347153) (lf 15301640259)) (node (lf 810742502202318980) (lf 8855378520966094717072) (lf 3293449) (lf 16912466044))) (node (node (lf 13221568645) (lf 3959840787) (lf 52232641437727) (lf 10200834072)) (node (lf 46730922074131) (lf 46734412161093) (lf 131957033566376) (lf 11274838056)) (node (lf 1302559) (lf 14027432133) (lf 958565) (lf 13422608456)) (node (lf 128104984289447) (lf 120960574849172) (lf 3195179) (lf 128104984289447))) (node (node (lf 13356032135) (lf 335897) (lf 141302345474209) (lf 10201579544)) (node (lf 117110136283283) (lf 8412634141899923931268) (lf 68726792429613) (lf 109963242962996)) (node (lf 35736342732817) (lf 4058707078566841466894) (lf 563017031416119388) (lf 15301640278)) (node (lf 128655344124076) (lf 8255152219) (lf 3162443) (lf 128655344124076))) (node (node (lf 110512261111941) (lf 68723570810925) (lf 4280131071041755185188) (lf 10470015004)) (node (lf 47830836371475) (lf 44535120453701) (lf 62129856897071) (lf 15033172032)) (node (lf 303139) (lf 101553310987325458780586000) (lf 69826371108926) (lf 15772450916)) (node (lf 15906349229) (lf 68725987057741) (lf 3309923) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 62126769446957) (lf 9298167940976811278492) (lf 109960827043856)) (node (lf 7674638247921714299016) (lf 12819325087) (lf 7047274569) (lf 13422362659)) (node (lf 120407194837147) (lf 1695939) (lf 8892402629997261095088) (lf 1925187)) (node (lf 56628003266567) (lf 6107619411) (lf 3227927) (lf 56628003266567))) (node (node (lf 13221666949) (lf 103915996881045) (lf 123710025097375) (lf 10201096216)) (node (lf 46731190542357) (lf 55530236715013) (lf 876643) (lf 11274993704)) (node (lf 3468267126628559306766) (lf 14832738501) (lf 8389566549) (lf 138551887888456)) (node (lf 1044931881915957412) (lf 51682885648406) (lf 3195187) (lf 1044931881915957412))) (node (node (lf 40133852209157) (lf 12819341499) (lf 9445746397716005191840) (lf 10469507100)) (node (lf 99516071190661) (lf 47834058006599) (lf 110016824868412175078228012) (lf 125356405981236)) (node (lf 53330676293657) (lf 16040714439) (lf 563013732344234044) (lf 16107044950)) (node (lf 7315267629) (lf 14832853147) (lf 3293515) (lf 7315267629))) (node (node (lf 110512261243017) (lf 103916399665309) (lf 129757943210148) (lf 10603749406)) (node (lf 18143619768341) (lf 468418346611146760) (lf 69826438291503) (lf 1925184)) (node (lf 1351717) (lf 132506252353743) (lf 17248944352) (lf 876646)) (node (lf 4228259887) (lf 51132995575837) (lf 3211631) (lf 4228259887)))) (node (node (node (lf 1409359877) (lf 132503030849705) (lf 53332690001999) (lf 125353990062096)) (node (lf 1204243) (lf 1597507) (lf 7047258153) (lf 15301640227)) (node (lf 1286173) (lf 1053962173398220994) (lf 1007733) (lf 16912449603)) (node (lf 11342766215) (lf 522468140014780484) (lf 3326235) (lf 11342766215))) (node (node (lf 2617319431) (lf 12148048020) (lf 1843297) (lf 10201251864)) (node (lf 46732801187861) (lf 97926681115943859833552900) (lf 1941613) (lf 11275165736)) (node (lf 999903581619609742) (lf 5436465223) (lf 7852433461) (lf 125358553464916)) (node (lf 1044931881915941000) (lf 123709622493337) (lf 3309887) (lf 1044931881915941000))) (node (node (lf 84122371432583) (lf 1548349) (lf 106993846205060452603936802) (lf 116558702215196)) (node (lf 117110136348821) (lf 56630687948871) (lf 139104396091565) (lf 131953475846196)) (node (lf 88521357598865) (lf 1712209) (lf 140754468700348) (lf 15033221216)) (node (lf 3984766962290204639244) (lf 68725987057755) (lf 3293521) (lf 3984766962290204639244))) (node (node (lf 113809185431687) (lf 139100905971885) (lf 61029942616135) (lf 10603905054)) (node (lf 119307817394325) (lf 7969930299079227113608) (lf 131407344681134) (lf 13422362691)) (node (lf 88253503491431971867082756) (lf 132505178579145) (lf 3227907) (lf 1032294)) (node (lf 7449600047) (lf 105181121531399715726917660) (lf 3342703) (lf 7449600047))))) (node (node (node (node (lf 548869) (lf 12819226767) (lf 123709890928845) (lf 85771570872336)) (node (lf 113811198828687) (lf 1564735) (lf 495453140528185382) (lf 131951999451166)) (node (lf 118757524668552) (lf 647245) (lf 508967238012370992) (lf 1597526)) (node (lf 125905424130181) (lf 132505178546321) (lf 3326211) (lf 1925246))) (node (node (lf 4630814725) (lf 132503030800529) (lf 69825364451415) (lf 9664708624)) (node (lf 10403094675) (lf 1614019) (lf 132506789388457) (lf 1032227)) (node (lf 121508719730843) (lf 6241755205) (lf 811091) (lf 13422477384)) (node (lf 3837138962656239321096) (lf 120960776315076) (lf 3309863) (lf 3837138962656239321096))) (node (node (lf 13355786375) (lf 4362412057) (lf 123710025212065) (lf 15771828248)) (node (lf 117108257235091) (lf 125908377247941) (lf 68727060930605) (lf 12080119860)) (node (lf 53328528793617) (lf 5302181903) (lf 8523833403) (lf 138552693194836)) (node (lf 1532079) (lf 119311240331416) (lf 3211591) (lf 1532079))) (node (node (lf 84122371432581) (lf 35738221912093) (lf 4280131071041755430980) (lf 15771861020)) (node (lf 47830433718291) (lf 109964519030918) (lf 1957999) (lf 13422362688)) (node (lf 123705863905425) (lf 53331750363153) (lf 69827176546398) (lf 15033417824)) (node (lf 11611185293) (lf 53332555767885) (lf 3211615) (lf 11611185293)))) (node (node (node (lf 1106053) (lf 62126769446959) (lf 139103322218653) (lf 9664200720)) (node (lf 97317584773263) (lf 69823216705567) (lf 57731273498697) (lf 12080021539)) (node (lf 10404369013426366930962) (lf 1695949) (lf 141303419347121) (lf 15302418532)) (node (lf 1026915284316102788) (lf 8855446076609906966672) (lf 3178773) (lf 1026915284316102788))) (node (node (lf 10000375941) (lf 11289668610479358230546) (lf 69825364418591) (lf 92369177608216)) (node (lf 46731190509587) (lf 55530505183301) (lf 1925227) (lf 13087604776)) (node (lf 34636831121435) (lf 14832771277) (lf 958549) (lf 13422649416)) (node (lf 97318121808009) (lf 990910679573102740) (lf 3244331) (lf 97318121808009))) (node (node (lf 891803995215036551) (lf 1531963) (lf 141302345441489) (lf 86871887822876)) (node (lf 86321931657349) (lf 8412670170696942895236) (lf 110016824881924623630630988) (lf 116560312827956)) (node (lf 53328528777233) (lf 14027448519) (lf 563017031416119356) (lf 835670)) (node (lf 1417261) (lf 6376087635) (lf 3195211) (lf 1417261))) (node (node (lf 92919001391241) (lf 68723570810909) (lf 128108474179749) (lf 92369580261406)) (node (lf 47830836371463) (lf 468418346611163204) (lf 69826572574799) (lf 15301640256)) (node (lf 319523) (lf 101553901283135817486237712) (lf 141304224686305) (lf 131956697071716)) (node (lf 15906218125) (lf 53332555702301) (lf 3342691) (lf 15906218125)))) (node (node (node (lf 1597587) (lf 62125695639569) (lf 1826911) (lf 116557896908816)) (node (lf 7674638256168252850316) (lf 12819226783) (lf 7047274537) (lf 14227767331)) (node (lf 120407194820755) (lf 1794255) (lf 9445818464107209818288) (lf 1925315)) (node (lf 10846892702916925472774) (lf 5839151123) (lf 3277079) (lf 10846892702916925472774))) (node (node (lf 13221798021) (lf 103366241058964) (lf 123160269373598) (lf 13087473688)) (node (lf 46730922074117) (lf 55531042086981) (lf 1007723) (lf 123156577386536)) (node (lf 855771900802187406) (lf 13758931085) (lf 8389566517) (lf 13422805064)) (node (lf 8560081976655523119240) (lf 47834259308566) (lf 3309875) (lf 8560081976655523119240))) (node (node (lf 40134926016521) (lf 12685107355) (lf 9445746397716005126304) (lf 10469531676)) (node (lf 117108257235077) (lf 56630151028807) (lf 139104396091621) (lf 12080431156)) (node (lf 53330676293649) (lf 13893165199) (lf 141304224522429) (lf 16912449622)) (node (lf 4094009381) (lf 122060556427418) (lf 3342667) (lf 4094009381))) (node (node (lf 7379454313395251101828) (lf 139100906021045) (lf 1062977070777794724) (lf 13087522846)) (node (lf 13745439023113) (lf 110514274869385) (lf 110620845065368920025317422) (lf 16107044928)) (node (lf 55528894308389) (lf 123709085573265) (lf 3162371) (lf 1925222)) (node (lf 7449485359) (lf 68725718556701) (lf 3244399) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 132503030849681) (lf 69825498701911) (lf 9664512016)) (node (lf 1543675923) (lf 565315) (lf 7584161865) (lf 835619)) (node (lf 33537319477275) (lf 1679437) (lf 958547) (lf 16913031292)) (node (lf 11745419399) (lf 522468140014780436) (lf 3227941) (lf 11745419399))) (node (node (lf 2617434119) (lf 1556646) (lf 53332622934096) (lf 123155503644696)) (node (lf 46732801122309) (lf 117111747322053) (lf 68727060930661) (lf 15771959336)) (node (lf 1318945) (lf 6376005711) (lf 8523849851) (lf 14227914836)) (node (lf 10994736881380318609442) (lf 119311307448473) (lf 3350935) (lf 10994736881380318609442))) (node (node (lf 92918464454791) (lf 68723839311931) (lf 1876069) (lf 10469687324)) (node (lf 117110136283269) (lf 56630687883271) (lf 139104127590605) (lf 138550545711156)) (node (lf 123705863954585) (lf 53331750412361) (lf 139104060407996) (lf 15033262176)) (node (lf 11879686309) (lf 53332555816989) (lf 3178845) (lf 11879686309))) (node (node (lf 96217938927759) (lf 139100905971869) (lf 61029808365639) (lf 123155906297886)) (node (lf 119307280490633) (lf 8560226109437932765320) (lf 1974385) (lf 13423370312)) (node (lf 99517413531813) (lf 132506252353741) (lf 3252619) (lf 16108052592)) (node (lf 11879702695) (lf 105181121517887267174711324) (lf 3252619) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040583343) (lf 139103322218709) (lf 86871082516496)) (node (lf 927837190414786694) (lf 69823350956091) (lf 1908841) (lf 138549069316126)) (node (lf 118757994471560) (lf 745549) (lf 508966138500743216) (lf 15033172035)) (node (lf 125906229502117) (lf 132506252353681) (lf 3350935) (lf 138554572243056))) (node (node (lf 10000343173) (lf 1080961229026328744) (lf 52232909938719) (lf 85772107743256)) (node (lf 10335977619) (lf 1630403) (lf 128108474212521) (lf 98967321215016)) (node (lf 8117288054694580748428) (lf 7315497029) (lf 549502932790951986) (lf 123158724870216)) (node (lf 97318121824421) (lf 120960776315028) (lf 3326247) (lf 97318121824421))) (node (node (lf 11208351879) (lf 532521) (lf 123709890961617) (lf 131951596797976)) (node (lf 99516339626131) (lf 125908377182341) (lf 62129722466349) (lf 12080144436)) (node (lf 53330676293663) (lf 7449862223) (lf 2072701) (lf 14228111444)) (node (lf 1925295) (lf 1794139) (lf 3227975) (lf 1925295))) (node (node (lf 92919001325701) (lf 68723839311917) (lf 4280131071041755430948) (lf 131951865233436)) (node (lf 47830836387863) (lf 113263053914246) (lf 69826572574823) (lf 14227767360)) (node (lf 725166411895472272) (lf 62127843385361) (lf 69827176546366) (lf 15301656676)) (node (lf 15906218149) (lf 68725987057749) (lf 3318163) (lf 15906218149)))) (node (node (node (lf 1597573) (lf 62125695688721) (lf 139103053717709) (lf 9664225296)) (node (lf 114910844690577) (lf 69823216607263) (lf 7584161895) (lf 524323)) (node (lf 87421711769747) (lf 1679555) (lf 9445818464107210014928) (lf 835651)) (node (lf 1026919682631049348) (lf 5839167571) (lf 3326229) (lf 1026919682631049348))) (node (node (lf 13221601413) (lf 1482805) (lf 105785658228184424664121374) (lf 98966247473176)) (node (lf 46732801122323) (lf 55531042054213) (lf 893035) (lf 109962437656616)) (node (lf 34636831121431) (lf 15906513101) (lf 958517) (lf 15772221512)) (node (lf 128104984289445) (lf 52232641372183) (lf 3309867) (lf 128104984289445))) (node (node (lf 1122313) (lf 4228358203) (lf 9445746397716005191888) (lf 92369446043676)) (node (lf 99516339658901) (lf 8412670172895966150788) (lf 110016382146554406048989228) (lf 12080300084)) (node (lf 53330676293661) (lf 14966989007) (lf 563017031415988284) (lf 876630)) (node (lf 3288703013) (lf 4501428942933745877018) (lf 3244363) (lf 3288703013))) (node (node (lf 110511187435657) (lf 68723570745373) (lf 130307497435301) (lf 98966650126366)) (node (lf 10256524826167014998022) (lf 468414498119122952) (lf 69826572574767) (lf 835648)) (node (lf 417827) (lf 123709085573321) (lf 17249042672) (lf 138553766936676)) (node (lf 1433647) (lf 68725987057693) (lf 3178861) (lf 1433647)))) (node (node (node (lf 106662426886276) (lf 62126769446929) (lf 53332690034775) (lf 9664380944)) (node (lf 7674638256168252850312) (lf 105015844126878) (lf 7584161893) (lf 704547)) (node (lf 981886983952629915) (lf 1794243) (lf 9445818464106941382832) (lf 16107044931)) (node (lf 11745435815) (lf 1744981) (lf 3293463) (lf 11745435815))) (node (node (lf 1105927) (lf 12617949348) (lf 123160269275294) (lf 109961363914776)) (node (lf 46732801155093) (lf 55531042021381) (lf 1941739) (lf 125355600674856)) (node (lf 999887088878043278) (lf 15906480269) (lf 7852564565) (lf 14227783764)) (node (lf 1044928033423917192) (lf 51682885550102) (lf 3178813) (lf 1044928033423917192))) (node (node (lf 40134926082057) (lf 12819325083) (lf 9445746396616225063072) (lf 13087506460)) (node (lf 117110136316053) (lf 56630687899719) (lf 132507057823917) (lf 12080472116)) (node (lf 88521357631641) (lf 16040845519) (lf 140754468831452) (lf 1032278)) (node (lf 7315234853) (lf 1810525) (lf 3178833) (lf 7315234853))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 127558718357668) (lf 109961766567966)) (node (lf 144128933447761928) (lf 119310502109321) (lf 110621361578709332567638062) (lf 16912449600)) (node (lf 55528894341157) (lf 132505178595473) (lf 3187075) (lf 16107044966)) (node (lf 4228243495) (lf 68725718491165) (lf 3260783) (lf 4228243495)))) (node (node (node (lf 1409392645) (lf 97318390276241) (lf 53332690001951) (lf 15771762704)) (node (lf 3422724115) (lf 581699) (lf 7584161833) (lf 1925155)) (node (lf 51129237069845) (lf 5436448837) (lf 1007715) (lf 1032259)) (node (lf 95668787273862) (lf 522464291522641940) (lf 3326245) (lf 95668787273862))) (node (node (lf 4764917767) (lf 532533) (lf 53332622934048) (lf 125354526933016)) (node (lf 83417800140907063963435012) (lf 125908377215173) (lf 62129722662989) (lf 131952670539816)) (node (lf 35736342749213) (lf 7449747535) (lf 8389615707) (lf 14227955796)) (node (lf 1433773) (lf 123709622395033) (lf 3178821) (lf 1433773))) (node (node (lf 92919001325703) (lf 68723570860085) (lf 59930162520133) (lf 123155772080156)) (node (lf 6641530511650192507012) (lf 98531217785703672605851654) (lf 139104127590573) (lf 12080627764)) (node (lf 123705863954577) (lf 62127843434569) (lf 1153060608667254972) (lf 15772418144)) (node (lf 12685025453) (lf 68725718605909) (lf 3195229) (lf 12685025453))) (node (node (lf 113810124972175) (lf 139100905906333) (lf 495453140528414790) (lf 125354929586206)) (node (lf 87971199090824) (lf 8560262138234951729288) (lf 62129856946257) (lf 14227767363)) (node (lf 125905692598437) (lf 123709085556881) (lf 3260675) (lf 16912449643)) (node (lf 12819243183) (lf 123709890978005) (lf 3187075) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec23c6c2d70761 0x5a3c7c2db0836 0x15a2032c05b00ca 0xe3c1d947918a7a) (w 0x1e5629085688f27 0x1e5e0308069002d 0x159a3ccc2d7076d 0x1ec049479b89ce)) (q (w 0xb2a03dc31b00ee 0xe941d384d50066 0x10c418d40938aae 0xe3c1ce479d8866) (w 0x30c06980168f3f 0x1e8e29e854e8f43 0x1e9606e82c10751 0x1b6c36e84d50da5))) (q (q (w 0x1ea60ae81068f4f 0xe9a3d5c45908fd 0xe3c1d847ad81ae 0x1ec630085cc8f5f) (w 0x1ece35883bb0d69 0x1ed639383bd0e71 0x1ed41df83bb0e45 0x1ede24785048f6b)) (q (w 0x1ee63a483bf0e49 0x41c375815d0ce1 0x1b9425386ec8f77 0xef437347bd8d52) (w 0x14f42b247bf8dca 0x1f0e29085648f83 0x107422047c58762 0xe8629683a08f8f)))) (q (q (q (w 0x1baa3e4c2bd0749 0x1d923e5c6e5077e 0x19f23e6c735077e 0x72a3e7c677077e) (w 0x1f460be81830ed6 0x3ba3e9c48b0eb1 0x35c32d47d58b22 0xaf41d647d78ca2)) (q (w 0x1f6e0ab81368fb3 0x197a3eec38108ad 0x1a9a3efc659077e 0x1b2a3f0c6b101ae) (w 0x11a23f1c72301ae 0x160c2cb47e58a3e 0x165e06b81048b07 0x1f9e36f80d70e8d))) (q (q (w 0x1fa636d80d70e85 0xc2c2d785e70ba5 0x32c11c47eb837a 0xd141a487c48fdb) (w 0x6f42c385b08693 0x1f1602581b68b63 0x8f23f7c7950761 0x66c02647f18336)) (q (w 0x1fd613e855a8fe7 0x164a3fbc1570201 0x34436645938bfa 0x16623ebc7d7019e) (w 0x7740e545998b0e 0x1fee13e82388ff3 0x11a23fec1970479 0x58c37547ff88b2))))) (q (q (q (q (w 0x58c0ab867c9003 0x20162a185689007 0x15aa2d7c5af0379 0xd4c27d480789ce) (w 0x202e273847e9013 0x88428c480d88b2 0x1e541d9480f89b6 0x19d633a80169023)) (q (w 0x153a409c06f0201 0x30400b481587ae 0x3340844817819a 0xc2c3d885f29033) (w 0x17f42bd47b189ea 0x207600585ad1037 0x11c423b81e709c1 0x9d413d81ca89c3))) (q (q (w 0x2c40d85ce903f 0x17f42e7481b8616 0x208e20e83b09043 0x9de13b827f0395) (w 0x11922c2c5870b09 0x8e22c3c39b0a4a 0x3643fd4825818e 0x20a629e854a904f)) (q (w 0x14ec1f480bb0739 0x1bb415786e49057 0x145c0f0850e905b 0x15320f0c50f09c6) (w 0xabc1cd482f898a 0x20ce05986509063 0x15ee2be857b0015 0x144428b832f09c5)))) (q (q (q (w 0x138e0888138865f 0x144636582af0da5 0xb322bec3270a95 0x20740de4835806a) (w 0x20de0c38236903b 0xbb241cc3650885 0x16b40de483b86c6 0x173e2e7830a8b5b)) (q (w 0x9ce13c82730395 0x153a41ec6f30ca6 0x8e241fc39b0a42 0x2dc419484183c6) (w 0x210e154839e9067 0x21160a981490ca5 0x2a423c5230ad1 0x10fa2bac5770aea))) (q (q (w 0x10743d7457787d2 0xb1e16384769093 0x212e359841d0d85 0x324426c10f014d) (w 0x213e1f4879e8193 0x25a29dc0bb0a76 0x20b41cd485180da 0x2156039810890a7)) (q (w 0xa0a42bc26d0ca5 0x894428485983c6 0x216e25d850290a3 0x2176216828b0ad1) (w 0x14d405d83f50f3d 0xb5c21683b68a6b 0xed4292847e90bf 0x218e03e809690c3)))))) (q (q (q (q (q (w 0xe72432c4e70ac9 0x70414b486787ea 0x139c28241c1837e 0x20b429b839e90d3) (w 0x1164240486b8dda 0x14f41fa854e90db 0x1faa438c53310df 0x120a439c4f109e6)) (q (w 0x139c24048758a4a 0x102c1bc845690ef 0x1b643ce866e90f3 0x1a440c479d8d92) (w 0x21ee25e854c9033 0x1d543c5842d0d0d 0x41c013810290fb 0x1b9c29a865290ff))) (q (q (w 0x14d637180d5102e 0x8ec11c825310b1 0x40c0618064902f 0x120a032c165020e) (w 0x220622c885985ae 0xf5c441c5290f45 0x221e2168790910b 0xec2444c2a908d1)) (q (w 0x18c2445c2d710ea 0x14a41ce488d8496 0x1d12447c3f5071e 0x1562448c5290a5a) (w 0x15643c0489389aa 0x1d0c273873c912b 0x1d4c16b8730912f 0x219e433864c9133)))) (q (q (q (w 0x1fe244dc2d70769 0x10b443347f983fe 0x219e296838f0f22 0x1f0244ec0d70751) (w 0xaa4179489f89ce 0x128c1c085169143 0xcde19b80769147 0x141a2c2c5850015)) (q (w 0xa40c648a586ce 0x22a60e28282914f 0xd62455c1890475 0x13e400b80450082) (w 0x111408b831b014e 0x155c20584010892 0xa40c6804189aa 0x58c0ae81050476))) (q (q (w 0x136c2ac44458396 0x1124449818c8893 0xd9c4344449846e 0xbe40e2880890d3) (w 0x146426a846f0506 0x78c1c088a30946 0x94c2228282915b 0x22b403a8043047a)) (q (w 0x8e40f18029031a 0x58c03281050476 0x13416883b080eb 0x1ba4102842d071e) (w 0x72c456c19d047a 0x1bcc224827b04ea 0x223c37444498ce2 0x1b9c22488af8dee))))) (q (q (q (q (w 0x34c06b80f90f42 0x1bcc37180750152 0x1bd40b1865302ba 0x18340d0820b042a) (w 0x1d612386e300ca 0x139c200885b0aad 0x1bbc37a8117092a 0x9d40e58041014e)) (q (w 0x58c0ae86f30dc6 0x6840828029031a 0x10611c823b03c6 0x1041418255014d) (w 0x8e411d81e302c6 0x10b440386f48083 0xa0c37786e9088a 0x10c11e828504a6))) (q (q (w 0x78c0148041002e 0x684082823b0472 0x19c40b186e30de6 0x91c456404182ba) (w 0x11161eb879e83c7 0x78c40f855b0dd2 0x14b412386710de6 0x3e43d086e7115e)) (q (w 0x1b8c02080a901ae 0x91c0b1865302ba 0x210411d404180ea 0x78e44786f680eb) (w 0x10612380410df1 0xa54338842d0f5d 0x1bbc16b86f3103e 0x11142ad44498dca)))) (q (q (q (w 0x78c29680a90892 0x10c11e86f90dd2 0x1e8432987970dce 0x2a406780c301ae) (w 0x1b8c0208103020e 0xa1411e4041848e 0x15ac3cbc1910893 0x85427381a51083)) (q (w 0x21c437b856d0dea 0xe9c37786e7092a 0x8ec11c817304b6 0x13c3298671085a) (w 0x4140ae81630896 0x1b8c032860d0206 0x216e2738502834b 0x8cc18184790955))) (q (q (w 0xf5c372855d00c2 0xd6c1b384bb0552 0x1edc281839f073a 0x15b437a821509ce) (w 0x1bbc24a888f0dee 0x33c32980a90342 0x35c373838f0a5a 0x19430681a50f42)) (q (w 0x91c37c86e90dc6 0x9a443840418082 0x69616b86ee80cb 0xfd4255c2690f45) (w 0x112e22581088f43 0xa5411e82010275 0x10b4338815d115b 0x1bbc16b83b1082a))))))) (q (q (q (q (q (q (w 0x1bcc11c881f115f 0xeec37386e9071e 0x22c6020843b0f96 0x8e412d88711079) (w 0xe3c45886f7115e 0x1f2c1dd86e70dd2 0x2292458c0410876 0x1dc04c860d042a)) (q (w 0x12ec26e86f5044e 0x156c2ae844d0ada 0xf5c40f8237030e 0x6841ce886b115e) (w 0x12841c7852d0de6 0x1f2c1dd86e70dd2 0x3ec05483bf0876 0x22c407e80d3019e))) (q (q (w 0x33c32981e30082 0xeec37388b10152 0x120a020c0410dd2 0x10437c40fd88b2) (w 0x155c22385148083 0x85629e885c83c7 0xbba020c2470081 0x104446422785ae)) (q (w 0xea415f818c8083 0x91c02044478476 0x113620383a68083 0x10412082470d89) (w 0xc2c41085c08083 0x101c3d644a18572 0xabc3b744dd8776 0x12e427d48218e66)))) (q (q (q (w 0xb9e15382e689f7 0xb3a171c2a705c5 0xa9416442cf854a 0xb2e15282ca8593) (w 0xb92166c2a50599 0x12e440442e5854e 0x20d615288349013 0x134a266c4af0999)) (q (w 0x12bc26844d3895e 0x133e25784ce89a3 0x8b20cac16d0329 0xa7415d416f82de) (w 0xae614e82b8845b 0x5ea15dc29f05bd 0x12c427b417b82d6 0x13d625884f485bf))) (q (q (w 0x220222dc4b308b5 0x39c42f44f7891a 0x24e18b80929103 0x21ca1a4c4290691) (w 0x124443448738962 0x1ee009807a90d3 0x2a29ac00d0a69 0x15e400545818b02)) (q (w 0x2e2bf800a8af3 0x6f22bfc5a90379 0x16cc0b741bd8b56 0x5be2da816e8b53) (w 0xc2a2d5c5cb0615 0x174418545b38b9a 0x172e2e9830a8b6b 0x116a185c5d50615))))) (q (q (q (q (w 0x17b422d45cd8bd2 0x116e2f5845a8ba3 0x16aa2bfc5ff0afd 0x18042ef45ab8bfe) (w 0x15e630085788ba7 0x16a20dec6010379 0x18042d945a98c02 0x16762fe859c8b67)) (q (w 0x17022d1c5fd0b45 0x17f42e345c18bfa 0x17362fe85cc8b8f 0x2a2eac5f90bed) (w 0x17e42da400b8bf2 0x162e2f3858a8b6b 0x176a2e1c5e70b85 0x179c2c045db8bce))) (q (q (w 0x172e2f385ca8b03 0x166a2cfc5bd0b3d 0x16f42d3459b8b7a 0x163e2de858e8b4f) (w 0x5a2dec715002d 0xa9400b43138626 0x177e3488016854b 0x5a14dc29b002d)) (q (w 0xc3c00b42a7854e 0xc5e18b8016861f 0x5a2f3c6ad002d 0x1bf400b45e98e1a) (w 0x17b638080168bd7 0x5a2fbc6e3002d 0x1c8400b45f98e3a 0x17fe38c80168bfb)))) (q (q (q (w 0x5a300c705002d 0x18d400b46918e22 0x1ab638480168c6b 0x5a364c6c9002d) (w 0x195c00b46118c22 0x5600a831a802f 0xc6a007c00f0635 0x5c42e840138026)) (q (w 0x116e0b8845a8637 0x24a2e6c1710b99 0x3403d40938622 0x8ec03a88a680f7) (w 0x195e298887a8ba3 0x1b8e273884110d9 0x8ea37ec1ff0451 0x2ec1cf47018306))) (q (q (w 0xe0425483008e0b 0x74c19387ea8e13 0x1c362338469095e 0x1b2c388c2d70da9) (w 0xe5416c857a8e2b 0x172a38cc3b3076e 0x1b5238ec42b084e 0x1cd2390c6db09ce)) (q (w 0x8ea420c771055e 0x12643b8487b8302 0x126433b48a58e6a 0x126439148a78cfe) (w 0x125c3bb48af8e76 0x9a432848b18916 0x14ac3b748b384c6 0x14bc36948b58a52)))))) (q (q (q (q (q (w 0x126436948b78a56 0x126439948b98d96 0xc411b48bb8ede 0x119c28f854a917b) (w 0x5cc23448bf8a62 0xe6c0548525046a 0x2012460c5370742 0x150c1e748058832)) (q (w 0x172c2f884d29187 0x231e22f8526918b 0x10fa464c0a9073d 0x232e1ec84198832) (w 0x1da20cc3dd0831 0xb8417d48cd866a 0x233e20787c885c3 0x3c00980150bed))) (q (q (w 0x3c00985fc91a3 0xf5c1ce48d38f0a 0x235e146856891ab 0x5ac0b884670d35) (w 0x236e273850091b3 0x1c6c46ec4bd08c9 0x237e14e82a30e16 0x9c2470c53d0cad)) (q (w 0x12d42a542718b6e 0x238e2a0854e8b6f 0x7d42b348e584c2 0xa741cd41f383e6) (w 0x17bc26841f58542 0x74c473c4af0b56 0x175e2d585d691d3 0x12cc23348eb86da)))) (q (q (q (w 0x12e4101881e91db 0x16de25785b68407 0x161a477c4590a4d 0x238a2c3c4c9056a) (w 0xfc24148e384ba 0xd041a3847e91e3 0x23c601e88f091e7 0x173a47ac45908c9)) (q (w 0xca447448f786ba 0x12d4258856491d3 0xa1c2a2856891f3 0x23f6194846491f7) (w 0xbf247fc45911e1 0x15c1784901870a 0x23b625788ec9207 0x632482c0350549))) (q (q (w 0x4c2f4490789b6 0x2342484c00f002a 0x15142b348d18de6 0x2561bb80949217) (w 0xdde2e585f1099d 0x2072486c5fb09e9 0xf9c21f481d84ce 0x244629f854e921f)) (q (w 0x5400780130c01 0x1d422349138ea2 0xe6a223c7a50196 0xa4c0e547a58722) (w 0x245e15982ee922b 0xe9c1d483330595 0x23a6474843e9233 0x10fa48dc423087d))))) (q (q (q (q (w 0x3c165491d87de 0x1e1400a88d2923f 0x24861eb843e91a7 0x20fe460825b107d) (w 0x230606d80dd002d 0x2302491c53f0a95 0x22f411c48c18196 0x36c1398238917b)) (q (w 0x22f44838236924b 0x23cc22045598ab2 0x170e2e185f091e7 0x76401184cf0572) (w 0xcec23f42b9873a 0x23ce4798907867e 0x1bea493c5f305bd 0x24a614f829d05da))) (q (q (w 0x5ea41fc531107d 0x2d41d0417b83ae 0x165407743a1856e 0x24b606787fa9257) (w 0x1ae40c8848f0901 0x15ac28f8285047a 0x139c35c492f8aca 0x224c2ac492f925e)) (q (w 0x156649786bf0ada 0x1ad4497c14f0aed 0x8bc11c87e10ab2 0x1e322acc92d0c9e) (w 0x159435c89318a42 0x182410e851309ca 0xd94237846d0d7e 0x1abc359818d06c6)))) (q (q (q (w 0x1eb41d583bd006a 0x10fc22083d706b6 0x156413d881f0476 0x15dc3f086b10d7a) (w 0x8bc496864f029e 0x73c15a887288db 0x1adc25d846708ca 0x1abc1c088a30a2a)) (q (w 0x1acc1d882d708f6 0x158c2a182990416 0x1aac345851f0a42 0x14b42ac825b11f6) (w 0x13942b684dd0d62 0x21e400a8118839f 0x1abc2198431077e 0x80416b813b026a))) (q (q (w 0x5741c7823d0762 0xa14145866d0d66 0x9d449681cf0ad2 0x1ac435e8559103e) (w 0x145a09ac56d09ba 0x7f41c08481090e 0x8f435781910406 0xec428f828505ae)) (q (w 0x4d41c785650ad6 0x207c2b684dd0d62 0x156435986b90d7a 0x73e0c8823c826b) (w 0x15ac28f82850902 0x806273848f0aca 0x4d635c81350d7e 0xb9a101c0cf0471)))))))) (q (q (q (q (q (q (q (w 0x1842f3446f86a2 0x156608181070186 0x42235fc23f0d51 0x156443cc06901a6) (w 0x15661df86bf0d4e 0x1eb2451c3bf0205 0x1e843d186b107ae 0x14a43d0c6c304d2)) (q (w 0xefc0b1864f0d52 0x15b42ab49338d4e 0x4d249bc4d5126b 0x24ee3598939885a) (w 0x4f40ae866d0d52 0x1b0c49986c10d4e 0x15662ac86a9047e 0x19b4354893b0d85))) (q (q (w 0x1b0a499c13d02ba 0x1f8408149399272 0x11142ae493b8f66 0x8dc0f3852d088b) (w 0xa54149881f0396 0x24520f3c6bd047a 0x105435b813b030e 0xb5c24983b101fa)) (q (w 0x11c40f86b9046e 0x179c0f38191033a 0x1af405480c301a6 0x8bc499893b071e) (w 0x105445640478876 0x11c11c8135103e 0x1b0c35e89390cda 0xec209ac9330d66)))) (q (q (q (w 0xa5403e813b082a 0x52c16b866d0c12 0x207c32786b9027e 0xe3c35e82390ff6) (w 0x8bc499893b0d66 0x19b203ec1350876 0x33c023864f027e 0x1abc359813500fa)) (q (w 0x155a023c6a90ab2 0x1afc353407d89aa 0x20fa023c047026b 0x220c361419d855e) (w 0x9a435bc3f503cf 0x1b040b1864f0d52 0x1e84353483f808e 0x193c354823f0a52))) (q (q (w 0x1ecc02386c102c6 0x40a3d0c43b107e 0x174407f47b3819e 0x1054456866c907f) (w 0xe3c16b83b1042a 0x24ec36186b30d72 0x1af4067823904e6 0x67a48ac6a70876)) (q (w 0x8f407f81c50086 0x1d411c88170506 0x67c35b87e0833f 0x1a9c48a864f04d2) (w 0x1b042ac86af047e 0x159a023c7a1008e 0x14f427384850f2e 0x11c354419f85ae))))) (q (q (q (q (w 0x156612d8814808f 0x1b0a35bc3630881 0x1fec36083e71236 0x55408181570cda) (w 0x33c35880470d6a 0x1e8635f86a70d52 0x1e8430481610205 0x1e8635f86a7019e)) (q (w 0x1f861458423100d 0x53c358884b0aed 0x1e8432780470d6a 0x212c23647a18d52) (w 0x11c35a86a90d86 0x79a236c6bf0d4e 0x1eb411c83d704b6 0x1afc35387a101ae))) (q (q (w 0x1ad20f3c46d0d82 0x1fec32747a1887e 0x1ac41f383e90d82 0x11c35a81e7077a) (w 0x24561ad82fc902b 0x1e8248dc0750319 0x55421f47a1827a 0x1e8407f806f0c12)) (q (w 0x1ad440a86a91096 0x213c3274609808e 0x1ad430480a9019e 0xef4358852d008e) (w 0x1e7a0f3c1e70d66 0x10fa304c52d0152 0x123c42d47a1827a 0x4d60f38134902b)))) (q (q (q (w 0x1e32043c0870275 0xa1411e819110ea 0x79e16b84930f22 0x51c427c41f0881) (w 0x14de29b883090eb 0x1b0a0cec4990339 0x1acc42586b903ce 0x11b436081350d5e)) (q (w 0x1452023c0470d6a 0x2dc1ce413586b6 0x394074858488db 0x1ace2e7830b0e32) (w 0xb4c1a4c3490695 0x14c446e434b89da 0x20c612486a88d73 0xe92425c2af08d1))) (q (q (w 0x20da46ec3b9057e 0x364455427984f2 0x18b6418862c906f 0x12242334047808e) (w 0x14f42b3483188b2 0x1c2c24b88de9267 0x14b405b839e91bf 0xe9a49cc29d0542)) (q (w 0x24ba49dc3a50066 0xeec3d6492f883a 0xa7c24e883a927b 0x1c1432a483b853a) (w 0x250624d8468927f 0x208a4a1c1830469 0x12aa4a2c2a1053e 0x101c37f44ab8a52)))))) (q (q (q (q (q (w 0x251e294852d0e36 0xa8c14e81751281 0x1cc08241758a5e 0x252615f83a89283) (w 0x1bfa4a5c0fd0e1d 0x1b407f494d873e 0x10fa4a8c15b129f 0xf5c3d04953828e)) (q (w 0x255e273893292ab 0x256614e829f05dd 0x256e14e82a11191 0x1412417c267105d) (w 0x17424aec21706ce 0x19c14d495f80e6 0x35c4a6496180be 0x258e0618700929b))) (q (q (w 0x8fc35586c712c2 0xe041814961848e 0x259e11f86c692cb 0x1b841cf86ff01ae) (w 0xa7415081050152 0xa84054894c92d3 0x25844b4494d853a 0x3144a449618dc2)) (q (w 0x25ae030810692d3 0x14bc37f889d0d8d 0x1b824b0c9610a5a 0x25be355896d848e) (w 0x202a4b8c3bf0df5 0x202e24982a3053e 0x162e02c858b0b49 0x6dc370818312cd)))) (q (q (q (w 0x68c35584a512cf 0x256402784830322 0x1c5c24982a3053e 0x1c7a0d1c71f1016) (w 0x202e150829f1046 0xefc38389738e06 0x1c3c4b081a30df6 0x25d60c8848292c3)) (q (w 0xc0a4a5c1911295 0x1bec355838100e6 0x125c24c849b0e2e 0x25cc38389610e16) (w 0x25de11f86e08937 0x126a49fc163127d 0x101c1d2449b890e 0x25ee06b823a92f3))) (q (q (w 0x1c2c24c89710935 0x126e4b9870712c2 0x253423481730475 0x1c2c29582a3053a) (w 0x126c4bb86c712c2 0x251c3d1871a8937 0x1c7c49e844d07ae 0x1c6e06b823904b6)) (q (w 0xa8414f841f0761 0x252e14f894a928f 0x202c38383bb0e35 0x1b8411f86c70e06) (w 0x68c17b86fa8e37 0x68e24d810301fe 0x55c33989470e05 0x19541cf80a90346))))) (q (q (q (q (w 0xa7415081f507d2 0x1c3c38d86ff0a5a 0x19ce061823a85ef 0xefc405c073020d) (w 0x1bfc296895a928f 0x24fc0d1495b8e36 0xa6c4b186c712b6 0x1bfc296829d0542)) (q (w 0x1c3c4b686ab0e36 0x25d20d1c2f70e0e 0xd437d81b70926 0xa8c14f802b0586) (w 0x1c3c4b686ab0936 0x66c02f896685ef 0x25b435582f70346 0x6541b3858a8347))) (q (q (w 0x11fc241892909d6 0x1c5c37d870f12b2 0xa7c0d084a5094e 0x3c41518009000a) (w 0x164b781a3090e 0x2532004c95f0209 0x68e38d86ff0a5a 0x41403980410d55)) (q (w 0x25cc38383bf0346 0xa8449f81028347 0x1c6c37f852d053a 0x1b1c4b98707077e) (w 0xa7415088c90346 0x68e38d86ff0a5a 0xb3401988350475 0x126c38d80050346)))) (q (q (q (w 0x162e0b180fe85ef 0xbdc36387050caa 0x1bfc296829d0542 0x68c16680330056) (w 0xa8624d871b000a 0xd9438b82250c1d 0x252c494883b0362 0x5d435586fb0932)) (q (w 0xb34015870b106a 0x126c38d80050346 0x1b1a015c2a10e0e 0x20d4019802b0476) (w 0x126c00281a3059a 0x92437040058e36 0x17b2015c0050c66 0x1d04009800f002a))) (q (q (w 0x30c06985ec82eb 0x30406685ec8347 0xb360c182368543 0xb9a17bc2db1091) (w 0xbe41818353008a 0xcc1d182ce8937 0xe8e13e86528067 0x11fc24181f90329)) (q (w 0x5540a386068c1f 0x2bc05e85848cab 0x1bee06580a68d57 0x4a08cc2570231) (w 0x1dda12bc36f06f2 0x72a382c493093a 0x155c0f5870b84a6 0x46409b41eb8ab6))))))) (q (q (q (q (q (q (w 0x1c3e07383b28233 0x1bc1e04717871e 0x1f2238dc0ff0206 0xa2c40847c9880a) (w 0x1c0434d4811885a 0x20d624a848b0d16 0x6c241dc0d31155 0x5b442c48c983be)) (q (w 0x21dc34e485982e2 0x24a606e887a90ef 0x1a4c34e88590d2d 0x18ac124868e927f) (w 0x1a2c123868e8c57 0x25360a7891c9297 0x21da345c2470d15 0x21de243817102da))) (q (q (w 0x24fe24384a9127d 0x24fc35288770d41 0x21ea345c68f0d16 0x12ec46c46a181a6) (w 0x1e7c35183d70aba 0x1a6c149848b10ce 0xa1411981830ff2 0x17c11e81b9036e)) (q (w 0x1a542ef852d0336 0x35c06180cf01a6 0x1a94345869f0152 0x1a622efc69d0d2e) (w 0xefc09e835b0f8e 0x1cc00480ff05fa 0x120c154869305a2 0x5ac0b6846910b2)))) (q (q (q (w 0x1a5c352868b02e2 0x1a6c295869d106a 0x20420b5c5df0e02 0x5ac315416d81ce) (w 0x5c6059888e82d7 0x1e7a2efc3810a25 0x5ac4a5462b8a5a 0x1a2e3e183b282d7)) (q (w 0x1a4e25d825b0ab9 0x219234ac32705d9 0x10742b24697882a 0xf9c3cf46998a7a) (w 0x1a76267854c8d37 0x1a3234fc05f01fd 0x25020b5c16b047e 0x5ac347468d877a))) (q (q (w 0x1a3e1df87dc82d7 0xf02351c3bf10a9 0x1a9608180ff00e6 0x218a3e1c40d0ab5) (w 0xd3c22b47c78432 0x1f7620e843e869f 0xff2408c5430a4d 0xee422b43fd8642)) (q (w 0x122c07e48358702 0x215602782f281fb 0x116a002c0050c65 0xa8c2e6445b8546) (w 0xa8e151831a8b9b 0x12019c3330065 0x35c0d1431b9272 0xcce1de89688347))))) (q (q (q (q (w 0x23fa319c48b10d9 0x100c04948598916 0x1226244880c8127 0x161a406c4af1189) (w 0x22d446f45878a66 0x1ae624b86b890c7 0x10da1a5c4290695 0x11a21ac435062a)) (q (w 0xfc42c34437848e 0xd2e1af834a8b0f 0xd7e1ec83e50615 0xb5c1ca80e50769) (w 0x11541c083c490cf 0xb5c23f487788a6 0x2422462c459116b 0x9ec2af48d98ed6))) (q (q (w 0xee422744db89b6 0xf4242455f8702 0x116c16c84e7076a 0xd2c18585cb0b0a) (w 0x65246fc16b0a4a 0x66c0db48ff8076 0x34071490980be 0xb6c40d40e38022)) (q (w 0x5ac3c983b101ca 0x16cc2f2842e9037 0x179638f8783085f 0x24e61f8857d0735) (w 0xe6c2a780231039 0x2fa40ec16b073a 0x15d60b585750b1a 0x163606b891b12f5)))) (q (q (q (w 0x246e211841f0ead 0x246c33d841d0d11 0x3c00a86109237 0x114a49fc61f0026) (w 0x10342ae434f869e 0x7c40fc85049297 0x14140e9880c83e3 0x99c2a741d38a02)) (q (w 0x8140f4870a901b 0x4e43ed81270252 0xc9c26087ea824f 0x7a60b5846908ce) (w 0x13062a184250ac9 0x1c2e073842d0d15 0x1f6e07384270765 0x1faa4adc5c90575))) (q (q (w 0x257e0b584250852 0x25862208321087d 0x1c32439c16b10e5 0x5ac005470d82d6) (w 0x15e60b585788017 0x15ea2c2c16b0b09 0x5ac2c0457b82d6 0x16be0b585ae8b03)) (q (w 0x16b22d8c16b0b61 0x5ac2bf45ad82d6 0x6f60b581bc8aff 0x1faa38cc16b0e31) (w 0x5ac35947eb82d6 0x5ae0b586aa8d67 0x1aae02f819b0371 0x259e320806d0c39)))))) (q (q (q (q (q (w 0x1faa4b4c17710e5 0x2584475c8eb0422 0xd94311496d8882 0x13542b946238e66) (w 0x41a4b7c55d0ab6 0x168c0ca497180da 0x10742b549738b5a 0x25de22c884a92eb)) (q (w 0x5400780130d59 0x1614185497d8ebe 0xf9c2ae864892ff 0x17741fc498187ae) (w 0xcf428043f98b56 0x1212276c4ed0aca 0x173416c819309e6 0x1fac18585cf02d6))) (q (q (w 0x10a416983b08327 0xb640b582a28b9b 0x15e43ea42a385ae 0x6fc0e282808fab) (w 0xa0604e8574838b 0x260e20d84170b9d 0xeb24c2c2ab12fd 0x261e16080d5077a)) (q (w 0xb041d6802705f5 0x262e06e83aa9313 0xaea387c42d0e1d 0x19924c6c5cf0b8e) (w 0x1d0405480cf111e 0x175c1b5498f81ae 0x130420e84290646 0x139c42d868b0a0a)))) (q (q (q (w 0x1faa1b5c713095a 0xb4424445d7898a 0x256e2c2895a8d17 0x16f24c8c0cd01fd) (w 0x11a4c9c0c301a6 0x15743c049958082 0x10dc379499787ae 0x266e11f86d89333)) (q (w 0x71c3b587d108e5 0x19124cec4b70392 0xefc3d4499f8492 0x92432289a180e6) (w 0x15cc4ab88949347 0x55430f82250efa 0x1dd437984b70ebe 0x11fc1d7836a912b))) (q (q (w 0x1e6c2b5851f116a 0x8943be848f09ce 0xdae3ba820b0c3e 0xa5c4bb89a30e5d) (w 0x35c0b9823d0e82 0x8e411b852b0916 0x92436c8645133a 0x1bcc0e481c7047e)) (q (w 0x265a4bbc25b0eea 0x225420e843f0f22 0x12dc12d89770ebe 0x6b411d48958ea2) (w 0x191436c80cf01fe 0x52c0a8823f0cca 0xdac44a8299027a 0x11243a886f30416))))) (q (q (q (q (w 0x1d04222878082a3 0x199405480d704d2 0x96c25b82030472 0x111644483aa835b) (w 0x1bca0a8c1510f09 0x7642334889847e 0x33c14141d583aa 0x7240e182370476)) (q (w 0x5460a889988387 0x152a141c0c112a1 0x199244ac53f07be 0x9f41b582990296) (w 0xa1411b81c3035a 0x25ec3a0852d047a 0x9240d786d90c8a 0x5441058437047e))) (q (q (w 0x5463a887850de6 0x6ae0d581a708e9 0x122c35e899d1335 0xb5c39741ad892a) (w 0x1faa0d7c3bf0ea2 0x264c11d436b89d6 0x69c36c86450336 0x1bcc21b823f0492)) (q (w 0x14f42a6415182a2 0x191620e86b6834f 0x199630785810b49 0x10f235ec3db10e5) (w 0x265e1b18977883a 0x6724ccc2af073d 0x10740f3419d87ce 0x11a40bd846483cf)))) (q (q (q (w 0x108427885649337 0x26764cf86f28843 0x110a4cfc02108d1 0xd861b082ad11fa) (w 0x252a485c2871215 0x11424a5c4b704fa 0x3a42c249a38706 0x97c2a640e981ca)) (q (w 0xc8428349a58a82 0x152c1908500934f 0xa1c2d749a98986 0x1c043b545af8512) (w 0x6440cd80fd1326 0xe3c49c476b933a 0x26724d5c5291273 0x11243cd498f931e))) (q (q (w 0x22d4242851f0322 0xefc39784e7035e 0x63c0d841af933a 0x12e42b681e2935b) (w 0x6520f1c151096e 0x13dc42c81f90b4e 0x26ac3e885670616 0x78c3c081c30a7a)) (q (w 0x1df411e8425050a 0x6bc44d876b0762 0xe3c3ba85cd05ae 0xefc1dd872f0e82) (w 0x1c4c25681c9038e 0x17c4c941af933a 0x70e4ce8103020e 0x264c0f1c0a70b79))))))))) (q (q (q (q (q (q (q (q (w 0xa5c08b823d0336 0x252c35081c302ba 0x267418c81c9038e 0x19c08b81e2838f) (w 0x4140ae816300be 0x267418c81c90386 0x45c4c78780822f 0x1043a881af038e)) (q (w 0x6442424117932a 0x1b620d7c4e7047a 0x1e143af81171112 0x1df42ef872e822f) (w 0x12dc25c848f0926 0x45c243875f02a2 0x55430f41178eea 0x45c1ad83850882))) (q (q (w 0x147c24041c38a26 0x1dd40e3c4e710ca 0x45c20e823d0322 0xa1440387748393) (w 0x72608b841d0392 0x12dc25c84a90385 0x222c3ba415182a2 0x1dd20e1c23d0322)) (q (w 0x70c14287950f1a 0x7243be81510e5e 0x1bcc21b8117083a 0x19c4c841178f0a) (w 0x7dc0fd848082a3 0x45e08b87508387 0x4da0e4c1d90a0d 0x6b43ba40498092)))) (q (q (q (w 0x45e3798117090e 0x4de1a3833d0a09 0xed20d6c03f0501 0x78e074858505ba) (w 0xa5e2b6827d0f85 0xc6615a88fd0735 0x12062da85e107f5 0x25c1aa807905cd)) (q (w 0xc241fd435585fa 0x14b41ef8910895b 0xcec1ec85ce896f 0x11041d88961087e) (w 0x132c2a644b9871e 0x177e128816e8b7b 0xfea2f0c24b008d 0x150434e43fb8bba))) (q (q (w 0xf7c2d587eb0bde 0x15062a0854c8bbb 0xfee2d585dd07f5 0x141a2eec31f0885) (w 0x16040b74507842e 0x14f449c830a8b03 0x16f230fc4250852 0x23bc15d45bd84ce)) (q (w 0x16142e380a10d3b 0x14f41a1830b0b9e 0x1eca2e3c03f0f82 0x1b663e5865302c6) (w 0x149a379c0610bf1 0xf2c26082bb08fa 0x9741fd43098612 0x25fa1fdc3df0fd6))))) (q (q (q (q (w 0xbe2389c2b105a6 0x1fd42b9850b0a12 0x9f421d83d71302 0xf9c32483e90c4e) (w 0x1bdc49686528a13 0x1cbe496866a8ae7 0x12842cc800301dd 0x142431b474186be)) (q (w 0x1d02284c2d10552 0x1d061ec8325000a 0x71e0e38797100d 0xf9c2b9c5730c61) (w 0x1bac2f086c507d2 0x1b123a8c041086e 0x1d4431545738ae6 0xf841f9897e8ea3))) (q (q (w 0x594303475f8172 0x10dc375476b82ba 0xc2a3bec0410eeb 0x96c11c47818556) (w 0x1e5e2a288d68f0b 0x15a41a185430615 0x130425047b38ad6 0x1f0e16b82db09ce)) (q (w 0x15ac2a183430901 0xa8c40847f58ad2 0xe3c15782ab0e26 0x1e402642a3815e) (w 0x2e40a087d49113 0x235e04e80050aee 0x15942ef83430b95 0x177e47c8523108e)))) (q (q (q (w 0x1ecc19d812f0881 0x15141278568825f 0xf94097835e8a8b 0xf9c2b9412f91f2) (w 0x2742ba80230736 0x10dc120875111ae 0x1df43c983b1007e 0x1784002838f0a5a)) (q (w 0x211e22d85268ea3 0x235e1f883df0b9d 0x23be393840d0cb1 0x23f626a84a308e9) (w 0x47c3af83450265 0xc14256411f8242 0x1a1c206864c8243 0xd163c0839a860b))) (q (q (w 0xe6c1d880230359 0x141c7852d0f26 0xaac16c8712835b 0xed4076816a895b) (w 0xe3c15584ad0616 0x109e2158427015e 0x1baa389c15d0c99 0xca44d347818ada)) (q (w 0x4de09b83c90902 0xd0421580ef0769 0x5ac005830b0b2a 0x2bc05e8005071e) (w 0x42c07580a28017 0x1b442b686da8147 0x158427388468217 0x211e0ae88a28ac3)))))) (q (q (q (q (q (w 0x1be23afc0ad0ebd 0x1d443be841d086e 0x1df600d82f28ea3 0x72a0c5c4df0315) (w 0x45c03d41cb822e 0xcbe08b832e80f7 0x9ca13bc11704ed 0x45c2704273822e)) (q (w 0x78608b81e089bf 0x207a270c1170ff1 0x45c00747f9822e 0x4e08b8012801f) (w 0x247a00ac1170029 0x45c492481f822e 0x7ae08b81ea9147 0x49a12bc11704ad))) (q (q (w 0xc843be4117822e 0x53c2ee830a824f 0x8c00285750b0a 0x17760d087508aeb) (w 0x1d46002809d0fa9 0x3fc36c804f044d 0x18c4375867102ba 0x13c17887ca844f)) (q (w 0x18aa36cc0ff0206 0x3c364477d87ce 0x203449c87ea9223 0x231a48fc52d11c6) (w 0x15fc13845498a92 0x15fe3af839e84e3 0x1d8c43e88470e65 0x215407f48478c92)))) (q (q (q (w 0x18b62ee862c90ab 0xad443ec1e30615 0xe741cd81f50156 0xe86296838f0742) (w 0x2e405682dd0af5 0x161c1ce85cf076a 0x192a2c3c52d071e 0x231e29686df08da)) (q (w 0x24963b186a30e65 0x252e03984a912c9 0x24424a0c3bf1281 0x11a488c0150026) (w 0x4f435249818bba 0x5fc26b8474931f 0x2a438044d7894a 0x26763fd86529327))) (q (q (w 0x20e04181190275 0x46631480b70cdd 0x18bc36a80ab03c5 0x23c430749a7871e) (w 0x161c42c8574935f 0x55c3bd866b015a 0x246c38087710d4a 0x8bc3c586c30c96)) (q (w 0x2a421d85dd072e 0x7d41c7839b0c56 0x106c20b82490a5a 0x8fc36f41f58df2) (w 0x7d637c81f50aeb 0x192c2c3c2490df1 0x1d944a087349363 0x2a40fa838f0a6e))))) (q (q (q (q (w 0x1dc44d889810c56 0x18ac05489810e02 0x18f405b86d083eb 0x26d611f862e9367) (w 0x92431749b78492 0x8fc0fa86de9373 0x1cc38441f58df2 0x135423a4709877e)) (q (w 0x92432549bb894a 0x26fe16c83b4937b 0x1ea24e0c15d0d45 0x270432c49c380e6) (w 0xefc4a549c58c9a 0x271e14a823c9297 0x1fe436181971236 0x177431580a90472))) (q (q (w 0x272e2ee86c29393 0x14dc42087cd0011 0xe3c38087710736 0x272c30485378a5a) (w 0x18260fa89b11392 0x20cc31380bb0c5d 0x210625284709067 0x1c4e40187130cbd)) (q (w 0x200e0ab815b0c09 0x200c32681610c0d 0x246c0ab86a49007 0x43c2fe49c98876) (w 0x1a2407f811700ce 0x1a7c3518735084e 0x27243b28163081a 0xe6c05480bb0cd6)))) (q (q (q (w 0x1c7c46386df073a 0xe5c0fa86090d86 0x10542ee852d071e 0x109e49286c083eb) (w 0x179a304c9c50cbd 0x1144080825700d2 0x129c0db4101877e 0x92437b48c78306)) (q (w 0x272612486c4924b 0x1baa4e5c23f1001 0x8840e549cd847e 0x12a40da89cf8436) (w 0x274e11f863093a3 0x55c33849d58486 0x4de10b813693af 0x1b924ecc1630ca5))) (q (q (w 0x6944edc7cb1016 0xefc4d149dd8876 0x26fe07689be9347 0x277e14a82930395) (w 0x6443b8823d04f2 0x1a243bd84850f56 0x9e61a083470856 0xb5c4f0c4590c1d)) (q (w 0x1cd43b889bf0ef6 0x58c06786a30e02 0x235c12485a30c96 0x1b7c37c82790bca) (w 0x177436183c9071e 0xf9c3b283f10e3e 0x9e60fa83f50cd6 0x17963e6880b0e69))))))) (q (q (q (q (q (q (w 0x15ec075889b0ef5 0xe3c4df871f0562 0x279611f86f893c7 0x1cbc2ba427984f2) (w 0x1e2c4d886f907d2 0x1cd24f3c1f504f2 0x2a43af8941137e 0x2224dfc71f071e)) (q (w 0xbec026836f040a 0x11644638770809b 0x1fc402682d10c1e 0x30c2fe80370336) (w 0x1f3439a80731282 0xe3c1cf82a913c6 0x1b0c3bd87650a5a 0x26fc044c6890bba))) (q (q (w 0x5942ee86c30d42 0x16941e4842b0b9e 0x1d940ae86890e3a 0x1e2c39783f313ce) (w 0x1c7c0fa89b104f2 0xe7c4f187348e3b 0x14b41c780891346 0x26fc09585a30eca)) (q (w 0xf5c20a85cf085e 0x279c3b2871f0792 0x1a840fa872f07e6 0x1b0c4d882790f16) (w 0x1fe20fac71d0bba 0xb3411e83c9852a 0x1eac24287710322 0xd041a3842b0d12)))) (q (q (q (w 0x7d42ee86c30ef6 0x1be42ba82790f16 0x1f344e1873483eb 0x14b423642798eca) (w 0xadc40d86ee868f 0x1d42215c38f0f7a 0x53c0d6442f817a 0x14b41c7839d087e)) (q (w 0x11b625482fc835b 0xb4417586e500e6 0x10fa38ec35b0552 0xe5c31580a9131e) (w 0x8fc0d647cd8876 0x5541c2860a835b 0x4c00b48c785fa 0x1d624d1c00f002a))) (q (q (w 0x214a4dfc6d10e02 0x18ac05487011282 0xec2429c52d071e 0x43c08b49c3834a) (w 0x31c06c863493c7 0x14fc1e749e78c4e 0x186c4b1861093d3 0x186e02f806d00ce)) (q (w 0x19c02f810f0d91 0x145a4f5c0ff022e 0x15fa4f6c3810952 0x14b41c782d3095a) (w 0x251c39942d387c2 0x27be1f387cc8aff 0x14da4f8c2d70ef5 0x3c437c81f5035a))))) (q (q (q (q (w 0x26c42ee86c30152 0x14dc1cc84688a6f 0x1dc40b9877b08b2 0x14b405487010476) (w 0x18ac29bc5dd0d86 0xfa4397878a93e7 0x1cbe2ee86c313de 0x172c2e785a50111)) (q (w 0x1c7c1c783b105b6 0x59413c877b0a6e 0xf8439a894101a6 0x17940b1866b07e6) (w 0x1cbc3b285dd0d86 0x1e344f981f51362 0x15d40fa838f0ef6 0x245443a40898df2))) (q (q (w 0xc2a0fac741094e 0x232c4b080e90676 0x107407980b50882 0x1e4c31880f3853e) (w 0xe3c0448823083a 0xfce4ce86f684f3 0x31c17f80630bed 0x1bdc329842b104e)) (q (w 0x1b9415485dd0c62 0xe5c21d83c307e6 0x208c01f82d1053e 0xc943be841d0f26) (w 0xe741f483d9073e 0x14b4044838f04f2 0x1acc318442b9302 0x107421585cd0562)))) (q (q (q (w 0xe7c1928823053e 0xe3c13c839d07b2 0x9e6362852d0112 0x10ae29680e90c3d) (w 0x2ac05a81e30ddd 0xe3c37086310c3e 0x78a29bc52d0112 0x132c4af86ef0456)) (q (w 0x20f42a681ef0a92 0x1bb415b823904b6 0x14f4296838f0e02 0x5f411b422b853a) (w 0xa4c41e81cb0a9b 0x17dc0cd823d052a 0x194c11580c701b2 0xa7430f86310ce2))) (q (q (w 0x14dc1cf839d111e 0x24e42168981071e 0x1b1429680890a7a 0x8ae0cb89c681b3) (w 0x179611c85378ff2 0x11a415a82b710f9 0x38404d86ef08b2 0x8dc45e86ed02e6)) (q (w 0x14b41c78397059a 0x18c40448429084a 0x17940ac85370dc2 0x1ace044842d0ce2) (w 0x1fc42fb80a50271 0x8dc45e817d13be 0x179435985370d87 0x260437586f70ce2)))))) (q (q (q (q (q (w 0x224216841504f2 0x116a06cc6c501b2 0x9442a4852708fa 0x14f42b285450a82) (w 0x149c23e898c84a3 0xa4407585df095a 0x16ec0fd803f0a5a 0x15941a1829d0b96)) (q (w 0x172c128838f0762 0xec42b2829d0686 0x1e4c1f883df073e 0xe3c29e87910c56) (w 0x8e2128c0890a5a 0xa1411e8197107a 0x2a405983f30f22 0x29412c81ca84f3))) (q (q (w 0x1fc411e85f7032e 0x8dc45e817d13be 0x96629b80a58bca 0x1bdc12c87170ce1) (w 0x224318827904a2 0x36636280d91302 0x9e63af85850689 0x33c380882d044d)) (q (w 0x1bbc17483f50ca6 0x57407889db10a6 0x107421686eb0ce2 0x2b413c42278112) (w 0x179433840ad8172 0x89c37b8089085a 0x1b0c1e487f084f3 0xd1606180d30bee)))) (q (q (q (w 0x57411386f704f2 0x3644c086eb0ce2 0x224216841d082a 0x1e1443842278d8a) (w 0x94440080a90ca6 0x3644c0808913de 0xfa43e64251844e 0x1b94169885284f3)) (q (w 0x3ac07689410762 0x3c4002838f0f26 0x57433882790dd6 0x8e41d182790dd6) (w 0xb44026882c8793 0xb343f8819b0552 0x14b41c7839f0762 0x6c40ff87fc87e7))) (q (q (w 0x8cc2a4c7f90332 0x1bac0ae816507e6 0x3e432985f704f2 0x33c06180d301f6) (w 0x94437b83c90152 0x3e611380d91302 0x1bac4f782790ae5 0x270c4ed40fb81e2)) (q (w 0x3e407d843b071e 0x36611380d91302 0x6c40dc84a5031d 0x36606c86c481f3) (w 0x278a07dc3bf12d5 0x2612113c15d081a 0x92431e42518562 0x22420e80d904f3))))) (q (q (q (q (w 0x2ac05a85848793 0x149c04f816e87e7 0x1284471882908be 0x14f429680230732) (w 0x21ec31a416f8b96 0x1b0e43d86908d67 0x1acc05580b503c6 0x5ea055c29f071e)) (q (w 0x116423484650042 0x9ca0bdc63f0c82 0x43c0ac8129115a 0xdc16e80ab0cc6) (w 0xf5c1fa817b07e6 0x17741c7816f0736 0xf242148425082a 0x187c2cf853d1272))) (q (q (w 0x14b404480d9053e 0x8e2055c9810e02 0x189c0ac88ad04e6 0x1054055888f0492) (w 0x3641c783b50792 0x1d9c1f989988157 0x2ac44d82d90c82 0xa7c30f89810e02)) (q (w 0x14b4044838f076a 0x18a412480d88157 0x2ae044842d0156 0x198a359c5e50c91) (w 0x198238bc7790ff6 0x18a2397c76f0ff6 0x1e1612486b38d66 0x10b44c080d90156)))) (q (q (q (w 0x167c0bd40ab8112 0x1430f816f02f7 0x10a421285dd071e 0x14f429680d91272) (w 0xac215459f8112 0x1c04044859f016a 0x5ea015c9810156 0x1431f861f055e)) (q (w 0x5ee29680890bba 0x3d405a89590855 0x1c04044802b02f6 0x2782015c9810156) (w 0x3d631f864110b2 0x4a411a81110fa1 0x19fc0ac88ad04e6 0xadc088c7010cc2))) (q (q (w 0x187c2d380f50856 0xe7c44783d7053a 0x17741c7802b0c56 0x22421684150a5a) (w 0x2ac38083af0792 0x260406c87851302 0xfea015c089085a 0x11da055c95709e6)) (q (w 0xad431f8183094e 0x9442c286370616 0x1532094c2a90046 0x56445689df04e6) (w 0x18a44f386270fe2 0x105444782490c7a 0x224054842d083a 0x18cc273864682f7)))))))) (q (q (q (q (q (q (q (w 0x7bc0cb819513a2 0x9c45e82750ff2 0x161404d80e10302 0xc2c25086370576) (w 0x16cc2e285cb0b4a 0x14dc1664027853a 0x8d615b863f01c3 0x109401382dd0c81)) (q (w 0x226c32042b58852 0xe3c1cb83b5056a 0xad62168629046a 0xad41d780e101e9) (w 0x10b42ee86290c92 0x10a421285cb0b4a 0x46c124829d0112 0xc9420e817b0902))) (q (q (w 0xa7421484250c56 0x2241c780a9073e 0x260406c802b0a5a 0x38627785668057) (w 0x20a415785af099e 0xe640b7880d123e 0x24e42e585f1071e 0x1ca207ac53d0a5a)) (q (w 0x1a720b7c9bf0d46 0xaea003c007013e 0x2fc00080210ffe 0x3c4380816f000e) (w 0x27e04d86c2800f 0x198c34089e30d21 0x1a7c04f80bf0032 0x10541da80071136)))) (q (q (q (w 0x10a42d985c50a7a 0x1c4c21280f1000a 0x2fa003c41d085a 0x1c04e80ef0002) (w 0x3d41cd83d707ea 0x10942168981071e 0x163c29e89390852 0x3c4002861f0b32)) (q (w 0x14b404480d90056 0xabc08889be8003 0x1d6c351872a800f 0x278c2f5409f8e26) (w 0x1c4e28677017f 0x250407f806700be 0x223c1eb87130d4a 0xe5c000862b073e))) (q (q (w 0x107420a852d071e 0xac4c08089085a 0x109c49686088003 0x1c4c240832110aa) (w 0x1e07880050bba 0xb641da803905dd 0x19f44a086768223 0x8e43fc87fd052a)) (q (w 0x4440bdc84702df 0xe3c1cc80070ebe 0x10a4212842d083a 0x3c400289810112) (w 0x8e215ac0010056 0x57445682bb8ff2 0x1c044df88210cfe 0x105416cc2e9055e))))) (q (q (q (q (w 0xac4c0842d083a 0x22415a839b0002 0x10740bd852d071e 0xac0788089085a) (w 0x8f215ac0011302 0xb640bd43af93be 0xe3c00082b5073e 0x10b420e84150a5a)) (q (w 0x260401580f10112 0x73415780aa8003 0x277c32c86630ace 0x5c3f880fb050a) (w 0x223c389865f0c9a 0xc9407880050a7a 0x18ac296838f073e 0x1fe416640ab8112))) (q (q (w 0x6c40ef89de82f7 0xb3402f87f10336 0x7363b785f90306 0x1fc411b817d13bd) (w 0x30c2f482b58ff2 0x147c3cd42d981a6 0x7340bd82d88793 0x73611580c301a6)) (q (w 0xb663fc81ff0361 0x60c166805f0a91 0x734343867f0cea 0xabc0e6c0d30186) (w 0x14b41c780a9073e 0x1d8c0ae857e87f7 0x17ac4d086ac8857 0x1fc414a82b48a6f)))) (q (q (q (w 0x134a15ac42b0a6e 0xa6442d848904ca 0x13410b868105a2 0x5943b58685050a) (w 0x252c3f8819b027a 0x1f3c33a807312d6 0x134e15a867d0cee 0x17c4055848107f6)) (q (w 0xe7c15483250b96 0x33c06180d30c56 0x3641c780010152 0x1094216841d0a5a) (w 0x144c080890852 0x1d62000c02b01e2 0x202a015c7291282 0xfee38986590fbe))) (q (q (w 0xa242c988d71039 0x85429e879101de 0xec401f829f11f6 0x2243c9852d071e) (w 0x13d427f846a8a6f 0x149c3d981fb08b6 0x175418383cb0982 0xe6c00382f30b52)) (q (w 0x16442ca85990b06 0xac405c801b0042 0x23ec4c087d501de 0xec416b803f053e) (w 0x17343c9809d0a6e 0x3c4044852d071e 0x1fd2003c0d90002 0x2b41cd8281024e)))))) (q (q (q (q (q (w 0x2174145854304a2 0xec401f829f000e 0x17343c9809d0a6e 0x3c4044852d071e) (w 0x186a003c0d90002 0x3bc1b2885d0fca 0x41409e80210882 0x1a9414083990b32)) (q (w 0x24bc0d6835f0782 0xe5c04e80070876 0x1e4c1d8803f053e 0xba44c080f10002) (w 0x14b406c838f0b9a 0x1c042f440078112 0x57407f869f00ce 0x6c380867e8037))) (q (q (w 0x6e07887d50136 0xa2c07582d30fe9 0x26fc00d8127842a 0x110200dc03f053e) (w 0xbac00d843b131e 0xe7c19282b1055e 0xec41cb80070c56 0x43c9852d071e)) (q (w 0x1e4c0808901b2 0x33c2e680ab0399 0xe7c15780d30186 0x14b4044838f0152) (w 0xec401f829f024e 0xe3c1cf83250f26 0x224054862b0a5a 0x27bc43a81cc8037)))) (q (q (q (w 0xe7c15782eb0036 0x41d880070152 0x260429680d9071e 0x109c16d8536800f) (w 0xfec38987fb013e 0xa7c2ee87d50172 0x3c41c783b1007e 0xaa00dc793013a)) (q (w 0x8c4cf402b8e02 0xac18c830b0b0a 0x147c2a1856b0686 0x260400d885d0516) (w 0xe3c1d8803f053e 0x1e4c04e80070a5a 0x6e04480d90002 0xa6412d89430e5d))) (q (q (w 0x4cc234808b013f 0xa2c086836d0a3e 0x166c2ec87e110ba 0xd7c2d9898d01de) (w 0x110425c833b0b26 0xa041cc813d0042 0x27bc1f283d90d4a 0x6c21d892f035a)) (q (w 0xa7c47d8397013a 0x14b41c783b1007e 0x22406c80010f26 0x6e003898101e2) (w 0xa7c29683df0b8d 0x5bc21586868157 0x3ac2c287b28173 0xadc05580b90516))))) (q (q (q (q (w 0xec401f829f0056 0xa62015c325071e 0x13cc439896d03aa 0x21b2055c4590ad6) (w 0x2e61448563032a 0x149c05c88070155 0x3bc3a080a108b2 0x27a05cc3d9064a)) (q (w 0x15ac05584f312da 0x263405c87e10516 0x12e419d85930b46 0xf64352813d0882) (w 0xac21d892f13de 0x6c315839f064a 0xa7c47d85dd072e 0x14b41c783b1007e))) (q (q (w 0x22406c80010f26 0x6e003898101e2 0x17bc34082db0b55 0xf8414f84d3056a) (w 0xae04483fb07ea 0x15fc44c89370e51 0x129c355409f877e 0x49e39387590d5a)) (q (w 0x188204fc09f020d 0x27c0b286130e12 0x844093861b05a2 0x21cc13282990416) (w 0x16144c682b7100e 0x1fd43d98343027e 0xa2c07585430ad6 0x23ec015821510ba)))) (q (q (q (w 0xe3c1d8803f053e 0xaa41eb80890f26 0x142c236402b864a 0x1fe40f586670aba) (w 0x198c1428205100e 0x5c03987f10fe6 0x24bc4f786590cd2 0xe7c1eb82a90056)) (q (w 0x33c06180d30c56 0x2604003801b0152 0xe3c00083b105a2 0x1e296808901b2) (w 0xf7c18580b501d1 0xa7c29e89390a6e 0xe7c04e839b0762 0x2243c9852d071e))) (q (q (w 0xb5c12486408037 0x364000838f0762 0xd0c00d402b800e 0x2241c783b10f82) (w 0xe7c05487848037 0xc6204fc52d071e 0x190431f87f508b2 0x27c0b6828b023e)) (q (w 0xfc14f89810e02 0x2a41cd80070762 0x14b41c7839f013a 0x400d80890f26) (w 0x1fec324409f81b2 0x27c49780f30c4e 0x1e4c1cf80a90036 0x3641c780010762))))))) (q (q (q (q (q (w 0x27e003852d0112 0x47e04e83991039 0x11f429380a10bbd 0x47c31583df131a) (w 0x1f0449c82890686 0xa7c47d853d0f22 0x14b41c783b1007e 0x47e04480d90f26)) (q (w 0xb6c22c88110741 0xe3c38087170e5e 0xfc3a880b30a5a 0xb6c09441278152) (w 0x5b442e86410a86 0x49a094c29f0112 0xfc09480230732 0x1e4c04e838f0762))) (q (q (w 0x27401185810112 0xfc14f88fb1302 0x3643c9838f0762 0x27c08f80070112) (w 0x18a2093c0010056 0x4a61248649046a 0xfc14f82490fa9 0x26020b7c38f0762)) (q (w 0x47c0b780070252 0x36400087930056 0x1f431f4129813e 0x161432382b70ada) (w 0x192432087b3100e 0x4a40b6828b0c7a 0xe3c1d8803f053e 0xac08f80070f26)))) (q (q (q (w 0x18ac19283d70002 0x27c04480d9024e 0xa5c2a180268253 0x1b8c22c86470a4e) (w 0x191c0c188fc804f 0xb6c01387c30c7e 0x192432086370d66 0x39407580a10c7a)) (q (w 0x17741cb81290006 0xec401f829f1302 0x1c3c9852d071e 0x4015811f0552) (w 0x224093862b064a 0x9242844003813e 0x18ac001843b0786 0x1c015809f024e))) (q (q (w 0x41c783b1072e 0x27ac353400181b2 0x1e38a82ec8007 0xc1e2845106b6) (w 0x444056865102b2 0x1774363839705d2 0x1b442148425082a 0x4216866f083a)) (q (w 0xe6c1eb839f0152 0xe296838f0112 0x1b1c29689a70c3d 0x1b6a013c62f016a) (w 0xae368810b10ee 0xac27e87210a01 0x1b7424083290642 0x20cc0598159004e))))) (q (q (q (q (w 0xc36589c10c5e 0xe7c1cd80a907ae 0x1b1c296838f072e 0x109420a85dd0d4e) (w 0x19bc20e86d10852 0xe0008089085a 0xd9c36d87a71081 0x1b2404d84ad05e2)) (q (w 0x1a7c305804f00ce 0x2a407a895101fe 0x10a421286c701b2 0x1b2c15785110552) (w 0x1074368815d128e 0x1a9c044842d0cde 0x9e00180010bba 0x277c2b384d70e41))) (q (q (w 0x30436487f1050a 0xfd432889eb019a 0x115204fc3d70a7a 0xbc41ad83670216) (w 0x19c364809b095a 0x3fc34f860b009e 0x251c36586c712a2 0x1b52056c6d102ba)) (q (w 0x115408588df11e2 0x94401c82f106b6 0xac400086d10d8e 0x2241da82af0556) (w 0x12ec0d54039871e 0x82c10f8503075e 0x25741ad860b0132 0x26ec36d856103a6)))) (q (q (w 0x1b24033802d0062 0xed401c809b0142 0x46c05680e30e2a 0xf5c04f86dd0902) (w 0xabc2e580270c56 0x251c36585110556 0x3641c7839702ba 0x177435386c70a5a)) (w 0x1b442148425082a 0x224216866f083a 0x26e400182a90002 0x1c00101b2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6678198793423802769460),(1,3911178170220312961076),(2,548888),(3,495230421213349392757044052020),(4,8412688185644134113428),(5,17614197995917986568899581444951810054),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,309517050192911009928930951233),(21,42041338606387672146972436919244030004),(25,125359158239381),(32,1843241),(35,1376296),(36,8191250673024489439367),(38,306290023461985423679560880318872357503111),(50,572025877857574941),(58,12148121748),(61,4422080338314117699579800034803847),(62,1153060609002873052),(65,549711271537550549223010877575),(67,549707644132965457774102315142),(68,567511834144989269),(73,77380587593325485431103688),(74,72845418376549428609794188),(81,26297162067843298661400595),(82,9334899277544123785280),(85,428036878598111732562803187591456042904314450642843882894028289032224),(92,299478854413806660451383785216639556499526040919682081728100039614555026237738344862468726790),(95,302207299652555550345481209023756193792072),(100,117108659953811),(108,3911178165822132060212),(112,572024230469156911),(113,954862087519248519),(116,15089828501747556081668),(121,2576128492271751886428165143453717),(124,596741507091464576815783280772),(125,1013420427815624839),(126,56631627399206),(128,306291020768397563947727408706710861398056),(136,3837314625584044212231),(139,549711874266461908909627220116),(140,6641539518845151330325),(143,2535563675180326993337802620969012),(144,12839492374438441771036),(151,67793203891239154089839961206641909783),(154,9445818464107209556049),(155,168798831488418878347511966592629746139153),(168,761196308493181061),(181,15089819494550180372486),(182,572004985794191385),(184,562997787881611289),(186,981901280825409620),(189,1139536611954245801),(197,76473302878739515617616004),(201,6378185219093369466771746161303119284288754260086903527538709),(202,1324083581899038726),(206,6678284360168126455881),(207,38388006967746843095261257),(209,815235655193903188),(210,47833655337024),(211,572025879938302012),(215,7010334767291692802118),(222,1769972931565568044),(224,12819210398),(225,468430992672546863),(226,103915929854108),(227,572019282063188062),(228,4169432579004164341805),(229,12483674284),(231,1556519),(233,20605326119329653072614739004164243522),(234,4280113054993776877613),(240,633901471333153050184327495884),(241,1012666085185398941849200246788),(243,4686036001307006525513),(244,1293597046759004971236982133828322460260745252),(248,508963937866604583),(249,69827176046639),(250,6322677103782487708104625371623496041484049716949447158931721284527251462),(256,69826572509278),(257,103366241001625),(266,572025877991792671),(275,626465670146826269379758555283),(277,11745435807),(278,11953940565911115702276),(296,2150158272886700121074969509773318),(299,1013429776953188487),(300,1139510222869749824),(312,262462633392378466706752110620),(313,103915996954781),(315,139100905914525),(316,123155503644737),(320,163423802254450953630540414980),(321,6235715655576511996049),(333,80273342496835),(336,7822126636516986896468),(337,11601962833829737342501603917040870190543802638342),(338,108311694327940),(339,109411205955716),(348,157909629654286698483545790378371950616637),(349,139100369043604),(355,1044961021926867077),(356,954875284611965060),(357,1026932878649892996),(358,125906699329705),(359,1026937276964839556),(364,626455393059973521956687609992),(367,13503584177088541343790),(368,65289669037080275546341511),(369,13826064583),(370,13423403142),(371,13826056326),(379,4685936918815998386255),(386,8302030215556687446044),(388,443749310312326640272896184973515899158534),(389,15053020595190753755202),(391,112709740839044),(393,113809252466820),(395,120406322233476),(397,5704802357),(407,633901471333153050184327233708),(409,1031441426146336915),(411,1067447680156934276),(418,5131999329811444383822955592982592),(419,414377900465627161),(420,38387453479846891496267846),(421,572019280922140745),(423,9445746396616225054880),(426,4706034071859284608583636526178440),(431,123314344747336099095494722),(432,287233524912201913119432843296),(437,18777597050402363529304283675741339692),(443,2271899778577775274351287710793772),(465,1139514621720789020),(471,11544084639),(484,572019281996046398),(505,15089819494548301324294),(508,2150173130585465956269840052797468),(510,105181121517887267174752284),(524,572010485097168925),(528,572024229798355023),(533,76168562351375013548654664),(535,25691629156803867679301638),(538,15034212510),(539,1376321),(546,544757998046220520515353460772),(547,7969952817076222886035),(548,1359935),(549,77681785940487368946647176),(550,1139534415280119956),(567,14966907014),(576,2515281263158786803703400460992540),(580,572019281996062790),(589,8818588621107931717828),(592,2150183033198643116711202311913476),(597,572025878327336989),(598,2150158273491421285300415744196626),(603,68725584339004),(608,69826371084375),(614,13429788193594314358860),(615,13429734148748914294828),(616,13429788193594314162220),(619,1085493417432424617),(621,9445872508950931742893),(622,1139534415078531225),(623,9298240004618901356740),(624,105015844151461),(625,8191210155471317229725),(630,4686022496006420889679),(635,463926292795432998),(637,16040706222),(643,4169450606598088564753),(666,46246910329041007134900277),(669,436896998315434013),(672,563013732343971899),(674,69825297096763),(684,995399429887311988),(687,77380144799411771899814089),(697,558481541655920664),(698,12080627777),(699,436900846605959197),(700,1769950938648330244),(701,1787965337157812228),(702,4612235521359776161861),(704,19949416080169151068422148),(706,1842008532686258180),(707,1032217),(709,1013396238090010760),(710,8412674663849263308932),(715,972894629648343176),(716,3350807),(717,3350811),(718,3252517),(721,3252519),(723,3350823),(725,14352044320389790793794),(726,1783483730447679532),(727,14905541226988472623148),(728,1842030525603495980),(729,14499618272979467206722),(730,14794766178158820032578),(731,68727262240860),(734,4612235521360380043309),(736,3252549),(737,2990405),(741,14942340130748496445506),(742,572004986935435337),(743,14610298737421724516418),(744,1026920232118288521),(745,3219805),(747,20771479616327491572077834781940203566),(749,3318097),(750,5839167529),(752,1376281),(754,1139510222869749908),(755,756685010740740136),(756,1026900988382969956),(757,900800198816596040),(758,954843394345042004),(763,80273342496832),(764,1134987379439861884),(766,80273342496894),(767,1080944183911415920),(768,80273342496854),(775,88859885128367218314510342),(776,657604719426961424),(785,9298059812248247607377),(789,50583374045204),(790,92369177993301),(794,684627416702812184),(802,4685981954812271992864),(810,711647912471830561),(811,563017031214735420),(818,2109625644049131934415444317880324),(825,99516809420947),(826,711649014467035166),(837,896286152419237989),(838,959377232891158676),(839,77380144799410671112683673),(840,80273342496870),(841,139102985756733),(842,4021858626415561875526),(843,1004372544080191591),(844,572025879535558743),(845,4612208489316315996180),(847,761196308224704647),(848,99517144965253),(849,8301940149613870915732),(850,8265096201062352887956),(853,1044931881915850887),(854,1008886589873487968),(859,508960090515644448),(860,563012082607079492),(862,21104030009139818081447655068085469228),(863,11274723368),(868,810728206269186100),(876,396187059444626620494853488704),(881,4685981958661636661342),(889,76169742915970285777748092),(893,117110136324243),(894,1080968925809049744),(896,125906229469332),(898,16106987593),(900,8892344063958369771673),(901,572017631654305817),(902,157908300264026684373581145366796356141092),(903,572004986935042073),(904,810695766582026292),(905,725163659088871452),(906,900818887359651892),(907,815232904736849948),(908,119989355976491107170304004),(909,8265096196114080759953),(910,72844016320373599578398784),(912,1080962875139153972),(954,15033761888),(958,563003285574426644),(960,1157564208629153856),(966,463922444504809545),(967,463924093772251215),(968,69827377741886),(969,51682885672982),(970,69825297276990),(971,69825297080351),(972,463922444504735766),(974,8302039248048467902494),(975,522468140149022740),(976,88517196365916),(977,572025879938170940),(978,522468140417458244),(980,1013428674085724296),(981,495453140528439366),(982,990910679572979865),(983,51682885673030),(984,2271904730338006202848682145497134),(985,1010197459362776192571587182654),(986,977365238222061640),(987,508967237945262128),(988,977365238222078024),(989,7969682565358747648030),(990,1049393693591076904),(991,977365237416656960),(992,69827377872990),(994,8560185559446818193543),(995,62870599741582824055120008),(996,1013428677710029001),(997,977365238221963328),(998,51082761019305484830302293),(1001,1026943867390058592),(1002,19948382936384840604368900),(1003,689132662241525788),(1004,8117540287063462060180),(1005,409875400349704217),(1006,572010485164728352),(1008,4685981958111477899295),(1009,7379386762146062336052),(1011,689132665060360244),(1012,8855126288044705611828),(1013,262470492037476332793191841836),(1014,117110606307475),(1015,572008835561603134),(1016,12752068743),(1017,891805644482478215),(1019,7969709598505209856136),(1020,139100905971886),(1022,12752117929),(1023,4280113056093489889316),(1025,725163654659670032),(1026,69825498669118),(1027,572019281996005438),(1028,16040648878),(1029,972888031773327513),(1030,4612235521359776063533),(1031,77380587593332631719485609),(1033,7969898751338826858641),(1034,572019282331623472),(1035,1135012121605800084),(1036,7969898751339095335045),(1037,1182079707477549035912689670677829907248103428),(1039,8412697195593711812805),(1040,9298185943824139460677),(1041,572010484829143110),(1042,103366241001619),(1044,572025879938302044),(1045,436895898602479645),(1047,4612235521361185349677),(1048,4280153591239049781284),(1049,810733705034899477),(1050,77380144799410671918325920),(1051,125906229371013),(1052,436899746289025041),(1053,125906229338245),(1054,851279847052804124),(1055,8412530541513825001620),(1057,887272903971323924),(1058,85768416796697),(1060,572010484829167686),(1061,35062686146509021792247844),(1062,87421711712403),(1063,436896997979717663),(1064,72845455238512379174199438),(1066,48362678154861646935826500),(1067,702630265642000437),(1070,572024228724351007),(1071,4685936913317500280854),(1072,4058752127208035762198),(1073,138553766846531),(1074,572024230469492830),(1075,463918595274121235),(1076,4685981958109867147281),(1077,8412616064271777267732),(1078,495453140528439334),(1079,4686036008453026578461),(1081,314470321470415540720478142508),(1084,7969898762884168753285),(1085,99517144924293),(1087,118757994471557),(1088,4685936913317500280857),(1089,69827377725500),(1090,121504558719036),(1091,572025877991768095),(1092,7305658338148032249991),(1093,3837386689776091471910),(1094,10201071657),(1096,16913170549),(1097,1153060609002873020),(1098,563013732344225877),(1099,1080980467325198420),(1102,972894630655205529),(1103,572025879736934494),(1104,887266306565939208),(1105,117110136488093),(1106,125357748371561),(1107,1026930676807311390),(1108,1135011021691650204),(1109,125906229297285),(1110,122057536045215),(1111,1026937276695650388),(1112,16106987621),(1113,810733703222796349),(1114,4058752127208774099017),(1115,15302295669),(1116,1026930678283706420),(1117,1135032463845720169),(1119,4612172464368527310884),(1120,959366236432547868),(1121,4685896383670841393178),(1122,4058752127208975425609),(1123,328070753400917055172556699297475245539361),(1124,6973648475517619568776),(1126,887303695062114436),(1127,1139529467276402889),(1128,119860593524800),(1129,119860593524862),(1130,995359295028215828),(1132,1026940575633997924),(1133,4685981960860727042128),(1134,1031448024491663561),(1135,11601929382714764460358457239573048944642750562308),(1136,572025879736918076),(1137,563013731270271035),(1138,563013731270221853),(1139,307042983687519092713074475052),(1140,20605305834442053500828298921227198496),(1141,1248986025796747394734326425294449235749904430),(1142,522476387627212836),(1143,9335047906772287815708),(1144,468430992672219143),(1145,3837386691975785865248),(1146,4280131071041889673284),(1147,980480551227314684194674253890),(1148,8523702366),(1149,69825297129531),(1151,1324083581899038729),(1152,72846340826363998915141768),(1153,3837283095438648746009),(1154,108312969494662),(1155,468430992672694351),(1156,1044928033289609351),(1157,69826370871355),(1158,15053047628335000698926),(1159,563003286044188704),(1160,981897982156111924),(1161,119860593524822),(1163,3837377671030823256069),(1164,8412688192242478907524),(1165,10603995231),(1166,563003286043754525),(1168,121502545199136),(1169,563013732344234075),(1170,16912449561),(1171,14462814868921438027822),(1172,117110136447109),(1173,14757530380152145592326),(1174,139100368904345),(1175,4685909891720541642781),(1176,553999385324347465),(1177,69827377872958),(1178,1139543212715417820),(1179,1139543212245655772),(1180,4612235521359440683085),(1181,120960776315013),(1182,1013430876733087897),(1183,981897982155816976),(1184,1013420428419604628),(1186,69825498636355),(1187,1013420428419661977),(1188,1031443076219478164),(1189,8892344063958235553945),(1190,563003286044024861),(1191,761196308224704657),(1192,761195758468890769),(1193,436900847075991583),(1194,121506840191070),(1195,572025879736934462),(1197,252563344724350999821138575364),(1199,2576128491667288936085707345477676),(1200,53332622811168),(1201,1031423831812808851),(1202,72846340934460285912645768),(1203,761183660417417232),(1204,21103746035597721608254844369900052517),(1207,1139536614840303804),(1208,972870438983245969),(1209,32038674249289998237229062),(1210,572017632325853246),(1211,572010485164728400),(1212,1139534415280120004),(1213,117110136406169),(1214,1008926177124515936),(1215,262470492037476332790507159556),(1216,11275001941),(1217,119687567288493311217205314),(1219,990909029500002437),(1220,66498890031625530464845957),(1221,990909029164687493),(1224,720662262310830213),(1225,125906229469205),(1226,1843368),(1227,4685981954812607651913),(1229,5922750837791199965689772211765252),(1232,1013420428419653785),(1233,981897982155915292),(1234,563013732343963701),(1236,37783433390990833404936269),(1237,563017029469773901),(1238,564555066070044689668406050948),(1239,88859885128367218314510359),(1241,8264952076524132671509),(1242,98966247579672),(1243,12080840769),(1244,98966247579700),(1245,9335137994714465509540),(1246,10201579585),(1247,8264902534729476866100),(1250,557124100550373124896297566236),(1251,11745411231),(1252,12080021529),(1253,725165861937872949),(1254,15033172021),(1255,132503634845865),(1257,10200981528),(1258,1245237),(1259,725165861937610782),(1260,1013398437112578076),(1261,6235720156973290291264),(1262,68008313073479863763525696),(1263,12819202207),(1264,88859885128368867581952006),(1265,549711874266461908909560070291),(1266,1032245),(1267,6678405983748827086872),(1268,4612109407376003186714),(1270,77380144857960215047700649),(1272,69275071619143)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716423,get4 s2716423 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716423 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c1d880010e21 0x96c4b740278006 0x21cc04586d303b6 0x15ac09980ab099a) (w 0x3bc305828b0fc2 0x8400f85f1021a 0x172c2cd859902c2 0xd7c22086510502)) (q (w 0xbdc49783e507b2 0x3fc36a86d1027a 0x9c36580731282 0x177435386c701e2) (w 0x2a41d8803f11f6 0xf5c3c9839f013a 0x14b41c780890736 0x364001801b0dba))) (q (q (w 0x1c441d8401f8002 0x10c421989108043 0x9c46d802a804f 0x206c18e83290642) (w 0x484010895b0612 0x16042e485e302b2 0x2cc1f9866f0da2 0x20cc0b680f3016a)) (q (w 0xf5c36e801f0c5e 0xe7c1cd801b013a 0x23ec00086c7072e 0x14b41c783b1007e) (w 0x22406c80030f26 0x25043e686d08037 0x177435380a90732 0x13041ad81d2803f)))) (q (q (q (w 0x1b6c39082fb0dc6 0x1cc3638709077e 0x231c05c40218daa 0x161436d80eb0952) (w 0xfc47d82b70dc6 0x16642d3807301e2 0xc9401086d106be 0xb6c15482e9023e)) (q (w 0x1b1c3c982d10daa 0xec438a801f0c56 0x1774353852d071e 0x36400080030036) (w 0x7d436940278112 0xc9401086d1004e 0x1b5416d801f0c56 0xfc16880f100e6))) (q (q (w 0xba408f82a90f26 0x3641c783b10e2a 0x42ee86a70112 0x44dc80030036) (w 0xc8442a400181b2 0x2ec00587130007 0xe3c088839f0152 0x10b420e80010a5a)) (q (w 0x6e0788089084a 0x15b431881370c8d 0x114c32482f300b2 0x5641f883210b12) (w 0x26cc08c800b0af2 0x2bc05d80bd1066 0xc6c088839f016e 0x8bc2ee852d071e))))) (q (q (q (q (w 0x10b420e84150002 0xf141eb8089084a 0xe6c00d839705d2 0x2fa00dc52d071e) (w 0x271433b80ff00ce 0x2ec389869f0d46 0xe3c1cf801f8152 0x107420a80010a5a)) (q (w 0x22400d83d7085a 0x2ec38980fe8043 0x1cc1cf80278152 0x14b41c780210e4e) (w 0x224216841d0002 0x14b41c7839b0036 0x862d789328037 0x18c4015c23f0001))) (q (q (w 0x14b41c7839f016e 0x6e00d802d8002 0x1abc08880030015 0x278c08b81130202) (w 0x2a405d83d70c9e 0x19b40ae839f0736 0x6c2f0862d0d6a 0x42ee852d071e)) (q (w 0x1094216841d082a 0x138c0e540038112 0x21ac26b800b93be 0x1fc200dc8ad0ca6) (w 0x1bbc2fb8957050a 0xd6c36c85350182 0x194c2b789dd08aa 0xfd411f801b0dea)))) (q (q (q (w 0x4044838f0a8e 0x251c1cc83d70552 0x15b437b401b82ba 0x38c4ef80868063) (w 0xe1c178804f01fe 0xc422a835b06e6 0x1bd40ae88ad09ae 0x159a018c1a50dda)) (q (w 0x147c01e819503ee 0x1bbc27388b5090a 0xc201cc1a5076a 0x46c0158039082a) (w 0xe5c157801b0902 0x411785dd071e 0x16841eb82a9083a 0x10a421283250b66))) (q (q (w 0x1054001829d0112 0xc611f86e48037 0xac4ed4039928e 0x22420e815d0036) (w 0x411f86708037 0x6e00d8089085a 0x20a4372845f0325 0x9ac12f85271272)) (q (w 0x220c315823104c6 0x224296838f0a7a 0x17e202cc29d0002 0x5744f184550ada) (w 0x43c4ef8138810f 0x103441085f909ae 0x1a7c4a382a9010e 0x89c2ff408782ba)))))) (q (q (q (q (q (w 0x57434f80870f0e 0x26ec0d483ae810f 0x19a4330866709ae 0x21e03382a9010e) (w 0x237c1b388f112cd 0xed4178835b010e 0x9c0b584ad009e 0x18ac05480af0176)) (q (w 0xa740008089071e 0xabc15582b101e2 0x107420a82ab0616 0x251c02c829d085a) (w 0x10a4001801b02ba 0x7a043c089084a 0x10ac31580bb11de 0x5744a38059010e))) (q (q (w 0x10b420e84150002 0xc0448429084a 0x98c338401f8036 0x16600080891106) (w 0xd9c22a856d0d09 0x1b4178860706b6 0x9c2568305009e 0x431580af0176)) (q (w 0x1a8c33b8687053a 0x18ac05480bb0e26 0x400d801f00b2 0x1094216841d082a) (w 0x2001c0030112 0x22420e8003139a 0x6e12180008007 0x140a00fc2430c69)))) (q (q (q (w 0xc4ea402789de 0x6c31840038002 0x1afc000401b8056 0x1b92001c5dd0006) (w 0x250411f86ef05ae 0xe3c1cf83b10152 0x16600180010a5a 0x21e37287090de9)) (q (w 0x4bc045c9cb0cbd 0xfc35287d50b0a 0x2a405780bb017a 0xe5c3c9839f0762) (w 0x4044852d071e 0x16407880050006 0x26e05b89d280b3 0x1ef2016c0590059))) (q (q (w 0xbfc37a86ef0dc6 0x1b943e580730e12 0xec4168823f034a 0x404485dd071e) (w 0x10ec01682a90006 0x1b944a586f480b3 0x6e02c801a813f 0xec416b802b0ddd)) (q (w 0x1382015c003071e 0x1fc448486ab0526 0x3040a283170ce2 0x1a9430688d1019a) (w 0x4f41c2837106f6 0x1c74254844105fa 0xaa437586f50ca6 0x17e202cc07305a2))))) (q (q (q (q (w 0x16437240ab8182 0x20ac3754059872e 0x1661c78059015b 0x8fc02c81c70ddd) (w 0x2241c783b10056 0x6c01680030002 0x173a00dc00113aa 0xf3a015c1950b46)) (q (w 0x9443d985230262 0xe6c15585cd0546 0xec401f816b015e 0xb61c7852d073a) (w 0xb432c81630071 0x25041d8803f085e 0x1400180890f26 0xe7405d80a9068e))) (q (q (w 0x400d838f0a5a 0x2ec04586a4805b 0xe5c31587cd0152 0x6c001802d0002) (w 0x6c04d862a8007 0x64c080030002 0x1dca001c32105d9 0x425984b1116a)) (q (w 0x190c12486f08037 0x10b43ae86831342 0x12c425a8565083a 0x6c39685dd0d76) (w 0x600087830002 0x5cc0c188ed0ed1 0xb60ae81028037 0x7ec01cc1d904e1)))) (q (q (q (w 0x5f4464823680b3 0x22e11982d88113 0x26e11c87f9102d 0x20e2057c1570d3d) (w 0x107c4a940b382aa 0x86c0cc81b8816b 0x135425284728173 0x1c2425487c48177)) (q (w 0xc4421c40bd80e6 0xe0422782cf06a2 0x2fe2b6894b0e12 0x252c05f840b059d) (w 0x6ec0fe817a817f 0x1cc25380cd836e 0x1e8408440d98306 0x19c02f85f881cb))) (q (q (w 0x3360c180cc81df 0x175a013c1f3004d 0x60c05d40f38986 0x100420589108177) (w 0xc0c1a682e681eb 0xb5c244410185fe 0x42e02f85e88213 0x129c0c282c308e9)) (q (w 0x6141618476821b 0x4460aa836c821f 0x260a089c15702a1 0xb6c4bf41178b46) (w 0x87c0d8411985ba 0x47e03683af02fe 0x48610f82190395 0x43a093c28b100d))))))) (q (q (q (q (q (q (w 0x1a44c8410f894e 0x11c40c584768253 0x4c61208046825f 0x5400780130bd5) (w 0x1db424787668267 0x4e624a86ee826f 0x40b5c48b0ddd 0x5b444986ec82db)) (q (w 0x123c377416f8dea 0x5be000816f02f7 0x3e20c2c4930ddd 0x9dc13f821b032e) (w 0xe04404850e81f3 0x2b427e86e5010e 0x43407c8653038a 0x1b14243838f09aa))) (q (q (w 0x1cc0b686ed02de 0x409c86a90c62 0x5ec37a40ad8dca 0x90c00080ad02df) (w 0x2b600081850d8a 0x4e4354818308e5 0x121c0b686ed09aa 0x18c2056c0ad0002)) (q (w 0x5ba06cc6a901b2 0x2056c001015a 0x1c7421e417b8272 0x208c2ae83d70736) (w 0x1e0420e852d071e 0x1bb426a80ad0df2 0x62e0b6817b0d52 0x62c07c853b0ca5)))) (q (q (q (w 0x434121863100e6 0x1bb426a86c50dca 0x1aa4056878102da 0x5bc000818502f6) (w 0x5ac376416d8002 0x15da0c5c00102d7 0x8dc13e83a3108a 0x1b940c5818301b2)) (q (w 0x10740bd86a902da 0x61405686f90f02 0x2b6000816f0002 0x3661b78433089d) (w 0x23320b6c4e906d5 0x344150402f805e 0x616294882882f7 0x28a0c5c3930fb5))) (q (q (w 0x2dc21740a3872a 0x64e14e84a0816f 0x3ca008c0110105 0xa7c08c4083895e) (w 0x466258816c81e7 0x17920b6c5290a9d 0x23b40f44199868a 0x2fe1df80be834b)) (q (w 0x6a613e80db0471 0x420d5c48d1189 0x3044f14011862a 0x1d6c49786628183) (w 0xdc427c8516835b 0x49e2168126838b 0x1fe44e781970371 0x2b20e6c23904ea))))) (q (q (q (q (w 0x122c3bd41d3886e 0x122c36a41db8ee2 0x1d6a0f4c23f0da6 0x8fc05641eb8fa6) (w 0x7d611f86d283e7 0x7de05681e90001 0xec20fec1f30dbd 0x23542ae420b88f6)) (q (w 0xe3c497865101f2 0x18bc03986d10a5a 0x7f426a810d0492 0x124c36580ad03ee) (w 0x74c0f980010daa 0x157407c86508423 0x4f43ee83d707d2 0x1cc10880a90d4a))) (q (q (w 0x7f41cb82490c5e 0x1b2c08686d1015a 0x7cc00086d50926 0x3e60e981f709aa) (w 0x3d41a987091371 0x1b2c1c0850f126e 0x15b40f986d50926 0x121c0fb84d501f2)) (q (w 0x3d60e980ad0002 0x3e631f848b0c81 0x1982086c1db0001 0x3e449681ad0916) (w 0x7ac056892f0492 0x2ec08680f50002 0x156a0d6c0f503a6 0x92407c41f38ff2)))) (q (q (q (w 0x7f6056800103ef 0x84624c848b0e55 0x84439484930ecd 0x8444d080be8423) (w 0x41cb81fd0d42 0x2ec0d680f503a6 0x4da05fc1d301ea 0x405f80f59162)) (q (w 0x1b6c24786d4826f 0x2fc000823f035b 0x60c23b40ad815a 0x191c0398730817f) (w 0xe3c42180be83fb 0x4dc0e984870a5a 0x2b44c98001015a 0x1caa056c1d3026e))) (q (q (w 0x1d9209bc731091e 0xa2407041d38ada 0x8660ff81ca81c3 0x26dc10fc2430d89) (w 0x10941c988c2844f 0x17602e88888463 0x89e11389b70c61 0xbba11ac81f0755)) (q (w 0x3b438c4251863e 0x106447b40ed8af6 0x19c212fc9610882 0x25e2135c6f9085a) (w 0x4c0078015054a 0x115c1a7809306fa 0x15b41dd84070d1e 0x9f62d8890c84e3)))))) (q (q (q (q (q (w 0xe9213fc2cb12f1 0xaa447a42818806 0x149422242938976 0x116022807a852f) (w 0xa5a03dc4db13bd 0x8fc36842978a3a 0x100c207897c853b 0x19040d58636853f)) (q (w 0x155c26c82348543 0xdf422742358126 0x24c46982a38872 0x101c1dd827102ba) (w 0x63c48482e68557 0x12a43848987101e 0x101c32582ab0702 0xac612189c88557))) (q (q (w 0x101c1dd80d70469 0x1be449e89bc846b 0xa8c46842b5880e 0xeec138815d0126) (w 0x6ac3774093880e 0x18c2151c51509ca 0x24e049821f843e 0xe9c06280bd054d)) (q (w 0xee43848987031e 0x12a4407821f017b 0x24e20380930702 0x1b94073885f0ddd) (w 0x277c3f885f6856f 0xf5408a89290587 0x136c15b86710862 0xdf41514115880e)))) (q (q (q (w 0x18c408a88d109b2 0x86c37682350dca 0x456203809303e6 0xb9211ac5750df1) (w 0x1c62022c359008a 0x16cc07481e3079a 0xb7c2f985fb0bea 0x219c3d582b3055a)) (q (w 0x14ac22c82d708ca 0x1c7c39a864b0ef6 0x12ec24387710f06 0x86c27c85150a2e) (w 0xce427e81f303de 0x101c11a84dd06e6 0x156c13b816681d3 0x27b4384821b044a))) (q (q (w 0x157c06c835706a2 0x101c07483b9106a 0x101c49d827e81b3 0xc3410f83bb01d3) (w 0xc34040804482cf 0xef44674045862a 0x4de38281368103 0x8d61dc836f089d)) (q (w 0x9de1dc8379089d 0x1c6404e80a10145 0x163412f801901da 0x3c42b986710282) (w 0x664a2841d0a8e 0x23e437286c5111a 0x4c437c841d0d52 0x11041b2860c813b))))) (q (q (q (q (w 0x35c41f813d02b6 0x1aa4362888d0143 0x27409886f9083a 0x27621b86eb0dca) (w 0x1632051c1310d89 0x255443c425f930e 0x18c41de858d04be 0x1074098824b0d8a)) (q (w 0x1bac04e80470df2 0xef406b8008813b 0x27621b809c84bf 0x9fe37287bf1291) (w 0x19c403f821d0129 0x4f40a681410c1a 0x1d43fc8077087e 0x20ec06b841d1126))) (q (q (w 0x18c42b988d10df2 0x1044201840f0d8a 0x11c125807d07ae 0x10dc04e85470262) (w 0x1efc1d6407d8eea 0x28400c409581ae 0xf5c0724019883a 0xd400c80950f7e)) (q (w 0x163406b897b0ba2 0x107405186f10c62 0x4c4023824b0df2 0x9fa00cc437015a) (w 0x1b1431880d70c8a 0x25605681310496 0x1bbc04ec93110c9 0x18c406b81030f7e)))) (q (q (q (w 0x4f4098824b0d8a 0x2b402386f5012a 0x1be420e801900fa 0xafc1de83a48033) (w 0x2561de894880fb 0xeaa00cc4370031 0x643ba40a181ae 0x1c6407580ec8033)) (q (w 0x13a416d87aa8147 0x3ae47c878281cb 0x1e340c884490f29 0x87620e80ed9116) (w 0x3441d642a38df2 0x14944d783b6855b 0x10fa15bc78d05ae 0x1e32165c41707ba))) (q (q (w 0xd44c542cf8f2a 0x1bba169c97b0b1a 0x2b4169827f0546 0x18c406b82390aaa) (w 0x6436280470496 0x4e409884370876 0xff200cc047086e 0xadc1c985a10ba6)) (q (w 0x3b437741398f1a 0x168c21085ce84ff 0x1e3415b85210726 0x254430e42a391f2) (w 0xe4c4b442d38d02 0x11641d887ab08d2 0xc0c37782d10552 0x1efc03984a90602)))))))) (q (q (q (q (q (q (q (w 0x3c400286ed0dca 0xb66220835b12c2 0x12a40e6c0d70399 0xb9637286c500e6) (w 0xbae37287bf1015 0x1964179c0d112a1 0xef440542f78c26 0x1be217bc2f7060b)) (q (w 0x1bd43778309838e 0x1fa41de81048633 0x7f607881fd0e62 0x2bc0a880c90bed) (w 0x2be338865301a2 0xc6e30289510c99 0x21443e3807f09f5 0x1fe289815b00da))) (q (q (w 0x5a13fc27f0df1 0x47c06a80c50336 0x47e32686050636 0xef403984a70605) (w 0xd6c372831d857e 0x151c09c86ee8643 0xca600c81a1015a 0xc2c2d382b70ddd)) (q (w 0xd7419483dd0de2 0x684220843f12c2 0xca607880050032 0x68436f82a30da9) (w 0x147c42e877a8673 0xadc3b382b308d2 0xc2c2e785a70146 0x3c400281a10036)))) (q (q (q (w 0x1e343b3401b82e6 0x25ec00d851d0a56 0x3c400280190672 0xd744b08329047e) (w 0x1c5c36f401b8882 0x2b42a3813910ba 0xf741e587d70342 0x8fc00c80ad0036)) (q (w 0x6e21f84410652 0xc2c2d382b70da9 0x3c400281a10dae 0xc2c2d382b68147) (w 0xebc34186810273 0x35c15d81bf032e 0x3c400281a10146 0x1e343eb82d28147))) (q (q (w 0x2b4051839307ba 0x25841ae83650036 0x8fc00c8441087e 0x3444a7401b8652) (w 0x5040a286530c1a 0x28e00c801b027a 0xa1416887ef0df1 0x17dc0cd87f100ba)) (q (w 0x18344a880d5018a 0x6c02ec14d0ce2 0x28c05780a30032 0x28e00d813d0032) (w 0x6a433789510c15 0x8fc3eb831b0283 0x28c0a3814f02aa 0x6e00c80ad0036))))) (q (q (q (q (w 0x28e36d87e90e01 0x89403f414d8d6e 0x1b5407686de80ff 0x8fc0a6823f0176) (w 0x6c00c80ad0652 0x2ec0a3827e8177 0x4f402e80ae81db 0x17607680bb0032)) (q (w 0x8fc3eb8141023d 0x3b402e814f02aa 0x64056801b0176 0x6c17283188037) (w 0x204488405d8032 0xa0417f80cd069a 0x2be18e82bf094e 0x93415389cf0d55))) (q (q (w 0x41416c8301018a 0x1cc4c386f90952 0x2b437287bf0632 0x11041ad801b0032) (w 0x174297843f07ae 0x6c00c84410642 0x1ca406b868c80bb 0xa6205dc52b116e)) (q (w 0x116447987970e1a 0x1cac39a8677050a 0xebc11e82cb02e6 0x65c32c825b12f6) (w 0x6a411c81bf03de 0x1ca436587e30576 0x8fc0788005015a 0x6400d80bb00ba)))) (q (q (q (w 0xda4046860a819b 0xb440d888e70fe6 0x1194307817303ae 0xc2c15485a708d2) (w 0x23cc1d280370336 0x1b5436482cb08b2 0x41408380c50fae 0x140d086d70da6)) (q (w 0x1cc1de823f01e2 0xef40398597130e 0x2ec2208961019a 0x6c00c80ad0a8e) (w 0x1c02046c92100ba 0x2ba05dc6cb0fc6 0x23405d83bd00e6 0x64056805d047e))) (q (q (w 0x4f4182405d8036 0x55417b8676811b 0xbac09e8147029e 0x6c02e813d011a) (w 0x1dca00dc019015a 0x249a02ec4b10356 0x6ac27b85b303f2 0x74116405d80ba)) (q (w 0x23fa046c2f105da 0x13ac1788361022e 0xb5c0d584f708b2 0x11641b040af86c6) (w 0x1427e877b00ba 0x2bc3bd405d81e2 0x1dc4295805d0f12 0x1400c81a10f06)))))) (q (q (q (q (q (w 0x105c20d841d01e2 0x17044c1405d8036 0x110c1768325011a 0xd9403f8624815f) (w 0x1dec16b80af06b6 0x1405684a509aa 0x10743c1845d01e2 0xd8c3c4407f9236)) (q (w 0x14056807f015e 0x27c43c1845d01e2 0x6c00c805d083a 0x6c20e86f880bb) (w 0x19ac179862480ff 0x246c03f814f02aa 0x17400d841d0032 0x41411f87e680bb))) (q (q (w 0x1cd41de80730df2 0x2b400d841d00ba 0x176318801b8032 0xfb421f407f847e) (w 0x32c31a40af8546 0x8f43fe819b0576 0x99414c40bb9252 0x11044b088eb10e6)) (q (w 0x1e542b5878f09e6 0x2bc05d8285100a 0x190c00281a111f6 0x640d4862700ba) (w 0x6c03f862f0c96 0x190203fc01b0c82 0x6c325807f038e 0x6c4db805c80ff)))) (q (q (q (w 0x1fc20e864a815f 0x6a4057407f8036 0x17403f814f0c4e 0x6c113405d8036) (w 0x39c12c86708037 0x13c05880f680ff 0x12a41db81b901e6 0x1e641d986e5072a)) (q (w 0x1fe44e78197015f 0x1572058c07f04ea 0x66c057855b0a1a 0x2c411c80cb0bee) (w 0x1be4329841900fe 0x6c0d4892900ba 0x10fc1eb89610032 0x92407583090dea))) (q (q (w 0x10742c3407f80ba 0x1fc203fc05d00fe 0x1fc37740af93be 0x211203fc05d0492) (w 0x17403f801b0352 0x17612181ac8037 0x1fe320848f0c8d 0xd3417380810025)) (q (w 0x1cc18e828105fe 0x1fc040c2bf077a 0x2c624380f5026e 0x1b92066c16b0035) (w 0x204075c6ef0926 0x6c2438019019a 0xafc05f821e81db 0x6407680cd01d6))))) (q (q (q (q (w 0x7a4066c01b090e 0x6403981cd0036 0x7dc00d8211090e 0x1b2a076c0cd0036) (w 0x8fc079c6d50926 0x26da07bc0cd0036 0x6c24380f70102 0x33600c80ed019a)) (q (w 0x273c07bc1970365 0x60c16682750ff2 0x121c00c80ed019a 0x2fc02e40cd8036) (w 0x3d409b80b1057e 0x33400d84870032 0x6e1de82ac8033 0x17642e842d1261))) (q (q (w 0x2fe09d822313bd 0x10dc066c0190dd5 0x1f9c32540ed932a 0x1e040b38092822f) (w 0x47e26e80938032 0xe0426e880f0179 0x101c08f80bd8952 0x3b431880190f02)) (q (w 0x42437c411f819a 0x47c37a86ed0dca 0x70437e89ac826f 0x3142fb819b0fe2) (w 0xbac0ae8165020a 0xba41dd80ad045e 0x4ee203898700e6 0x4dc09d893d0d89)))) (q (q (q (w 0x47c066840701da 0xa54104411f8c62 0x220408a8671010a 0x24c0f9821b0df2) (w 0x6ac27b84e50322 0x643c080ed0dca 0x1bb408f80cd080e 0x1464149849a810b)) (q (w 0x1b140f9821b13da 0x12a41dc83810486 0x1bb40b5852b010a 0x643c080cd080e) (w 0xaa042c11f01da 0xae28081f1097e 0x18c3f8808b0149 0x1b142f280cb0bee))) (q (q (w 0xac1ad89890486 0xb740c886710772 0x1c2c26086e505a2 0x139c084848910da) (w 0x1bb420380e50df2 0x1bac37086f10dea 0x6408f808501ea 0x1eb2042c0ed0342)) (q (w 0x1ed425481c5053e 0x35c15d821b0e4e 0x19f40c883ae8117 0x6fc045805d09ee) (w 0x8fc36880d70576 0x1d643b28019015a 0xa5433e408b8032 0xaec39387fd00ba))))))) (q (q (q (q (q (q (w 0x8fc36880d704be 0x22e00c808b03a6 0x424393825f0539 0x18f404587610eca) (w 0x643ac80ed010a 0x1a2408486768117 0x36415540938d0a 0x18d2052c2b50ada)) (q (w 0x11bc38440d981ba 0x73c27b41158abe 0x19fc3f881150cee 0x1b2a08ac2850516) (w 0xec4168870909ba 0x10b402e8795047e 0x113c1be80e8823f 0x101c33b82cf082a))) (q (q (w 0x9c40ae83bb0ada 0x214076811f017a 0x3b408a856d080e 0x5742b68407010a) (w 0x101c05e40e984e2 0xa4c17c40bd8ada 0x12a41c0893505a2 0x1e5431b83b10772)) (q (w 0x101c145842d00ba 0x26d403d80ba822b 0x15b420381150c52 0x294074863f0a56) (w 0x1ee045808501da 0x8fc203893d0dbd 0x296325808b010a 0x49c02e823f03f9)))) (q (q (q (w 0x17ac08485fe81d3 0x21fc08380c500be 0xeec049815d005a 0x35c11f866e8127) (w 0x24c03989a1020a 0x24e05683bb01d2 0x1cc08280d703e9 0x42a074c3bb0e52)) (q (w 0xb443f8107018a 0x274216867f02ba 0xeec049876d01d2 0x6940bb862e8127) (w 0xa1c14480bb12e6 0x190c00281a1050a 0xa6434988148177 0x4f40af8603042e))) (q (q (w 0x2ec403841508a2 0xb74314802b06b6 0x39443681270982 0x101c00281a10912) (w 0x139c22c852b0c86 0x191c27382a10772 0x1ec05280930c7e 0xae045808501da)) (q (w 0x3d410880bd01f1 0x924076808b0056 0x14c48b402b810a 0xb5c433866480f7) (w 0x22e2038936810b 0x1bd2049c4a70101 0x24c37282d7035e 0x18c4076802b0116))))) (q (q (q (q (w 0x29606689e5050a 0x159c28f88b50dc9 0x22c04986f509ce 0x29431880ed0056) (w 0x29611f89e5019a 0x84c2d984c71029 0xf40ca89730b42 0xb5c1a58861090a)) (q (w 0xa2414384e70982 0x1c9c040863c8177 0x121c05884930116 0x2f61e488b48163) (w 0x18f436880d7137d 0xac05880a508ba 0x1b12072c01901da 0x1054135815d0332))) (q (q (w 0x1be437a86e5013a 0x22c00c80b1014a 0x3b4015809301ca 0xeec08b844c81d3) (w 0x2f627380bc81eb 0x2ea084c93d0d95 0x2f427388b50966 0x3a407a81090146)) (q (w 0x140d080ad0126 0x101c00c80b1014a 0x3b401580e50116 0x10b405786288127) (w 0x9ec31a864b013a 0x1c0449482cd0196 0x191c31788dd0c6e 0x394203808b0126)))) (q (q (q (w 0x3b400c80b1014a 0x92406640938056 0x9ec16186708147 0x24a4166842d0196) (w 0x1bd4362809d0e02 0x22e12180a30116 0x1be404588dd0dc9 0xac04980a3080e)) (q (w 0xae049824901da 0x1b52045c23f0dde 0x1904203808b127a 0x6601580190eb6) (w 0x6401582490ddd 0xae06e88aa8033 0x133a045c28b0ad5 0x14941d84093864e))) (q (q (w 0x277a051c907067a 0x1fc40cd80e30112 0x2be12486e6814b 0x1ba2058c0ad0dd1) (w 0xeaa05dc6e70032 0x2b436740cd9142 0x2b42f640e38d9a 0x2b40ba40e58032)) (q (w 0x146c2a940e99226 0x24242f540ed8aa2 0x8444b181831076 0x9744af40f5890e) (w 0x624163410984ce 0x4561ed830a8217 0x2ec08fc0010dd1 0x9a43eb8238826f)))))) (q (q (q (q (q (w 0x1e3209dc22f04b6 0x1ce20a0c393084a 0x38a0a6c0ad0032 0xa071c6cf0032) (w 0xb541764003864a 0xd043f5415f920e 0x626136801682cf 0x248a0cac2490bed)) (q (w 0xcac04c419987b6 0x18d20d2c2c9066a 0x137c46c41a98496 0x6be27e8487092e) (w 0xc5c09983bd003d 0x4620e2c30f0626 0x14040bb853f07ee 0x20c44d2865701da))) (q (q (w 0x5de13684bd0a72 0x73615281c50749 0x39420980d1003d 0xc3c18983171226) (w 0x5dc2f4401f839a 0xbfc1ad8487094e 0x5c06f807305f6 0x7c4bc84090bf2)) (q (w 0xa9c152829b0752 0x9042f3822f0266 0xc5c1878313039a 0x37e25384de803f) (w 0x7e34881c5003d 0x17b4000848f0d21 0xc3c18b801f1226 0x23041d5401f8626)))) (q (q (q (w 0x8da0bbc3d707de 0x22fc076817304b6 0x7162f480ed897a 0x25f40bb84fd09be) (w 0x6bc00085ed0772 0x17e4152801f0d92 0xc5c099891301ca 0x7120e6c30f0626)) (q (w 0x25f40bb81cd094e 0x17b42fc81330772 0xa9407281af0002 0xc5c18783131226) (w 0x23620bbc01f0d92 0xe941eb80ed01be 0x17e400085ed02ee 0xa9427e80e5035e))) (q (q (w 0xc4c18b81331226 0x37e00f86c9061e 0x179c152889d0351 0x6a2076c0010bda) (w 0xc4c18b8133077a 0x3b406f85e7061e 0x17b406f801f0d92 0xc3c18989130002)) (q (w 0x37c2f3849f062e 0x9bc01387ea803f 0x9e1fb83e304c2 0x17f206fc1950c69) (w 0xc3c1898913132e 0xeaa076c01f062e 0xf5c1f789a302f6 0x42f682a501da))))) (q (q (q (q (w 0x244c07285f9093a 0x7c18b830f0626 0xeec1d240ed81be 0x17b406f80ed12fa) (w 0x244c00f849d0002 0xa9418b830f0626 0x10240c4854e8267 0x2274364813307ae)) (q (w 0xa94076897d0776 0x127400085ed0a52 0xc4c48980e50bf2 0x37c00f8317061e) (w 0xc4c11f88d0803f 0x17f2076c317061e 0x3942fc801f0a7a 0xc5c18783131226))) (q (q (w 0x10cc0ae8010803f 0x3960cd81b08023 0x195a06ac0d50751 0x14f40c284ed004e) (w 0x15dc32e4027897a 0x4120bbc2030267 0x1aac11984a90782 0x5dc12989cf01ca)) (q (w 0x277c48d867b028e 0x66c02f87f10112 0x4ca0bbc7370e92 0x180435280a70246) (w 0x1d2411c823b0302 0x246c33d81470e6e 0x92431d823f0d9e 0x12aa091c749086e)))) (q (q (q (w 0x55c3aa865d07ce 0x48c11586a50576 0x1b3c124863b086e 0x48e39b8749047e) (w 0x4ce06180d30c01 0x1b3c124863b0246 0x246c4034123847e 0x1d4c3a6808913be)) (q (w 0x17c3f88177050a 0x8fc36781230336 0x1d2421b82490c76 0x1140b440898eae) (w 0x1fcc49682e3069a 0x1e4410282070eaa 0x246c1de81cb09c2 0x4141428253086a))) (q (q (w 0x17c3f8869f075e 0x5f411c87490336 0x11606b875712f6 0x23cc3f0880511d1) (w 0x14ac3c8829908ce 0x19ec0a3848b08b2 0x1ff411582851236 0x180437d82550396)) (q (w 0x96c3ab874d008a 0x8e40b9817d0e96 0x35c4bd89290e02 0x1b3c38187490112) (w 0x10dc124863b047e 0x226067858a808b 0x273c0ff81210451 0x39405281c104a6))))))))) (q (q (q (q (q (q (q (q (w 0x25ec06186010fe2 0x296044823b046e 0x29402f86730c01 0xeec1d440a58d42) (w 0x1c9406182af0e6e 0x1d2c02f80730c02 0x39615481810306 0xeec3dc82af0e6d)) (q (w 0x1a2c3a941218876 0x212c392894b009a 0x180439b819b0fe2 0x41c06180d702ca) (w 0x39409081050f52 0x122c22c84690552 0x6043a5852b0e9a 0x1d5c05281730306))) (q (q (w 0x92431d823f0d9e 0x1802022c045086e 0x212026c05f00ce 0xba042c05300a2) (w 0x55c060402f83ca 0xf5c05a8688814b 0xaa40c880a1075e 0xeec3b2846909ee)) (q (w 0x22943bd891908b2 0x6043b8868d0e6a 0x1b7c08b818302fa 0x14a40b98437047e) (w 0x1d1c3ab80190f16 0x30637c85870c96 0x352072c31f0459 0x32c1d340d58582)))) (q (q (q (w 0x4860b18102822f 0x1b4c45c87150f55 0x48e36a82c5057a 0x104a0b9c0610d91) (w 0xe9a0bbc30d062a 0xdd4488417b8fae 0xdf4488418986fe 0x85c434419586e6)) (q (w 0x14c028857a8353 0x3cc1c081ac80a7 0x1b3c00086cc835f 0x1b120e2c3bb0383) (w 0x25dc36741cd82a6 0x1b441eb835b0dbe 0x73422141cf835e 0xffc0ca41cd8c5e))) (q (q (w 0x1414107895e832b 0x239430588650986 0x19440c486db0e42 0x1b4420483ff032a) (w 0x220c0c281d912ee 0x436686df0a7a 0x14a40e786d50d9e 0x1b5c36380e30dba)) (q (w 0x7320cac3d706b6 0xd6c21d838900fa 0x13f41888315032a 0x16b42e0808c839b) (w 0x238c08c87b7041a 0xd6c36b86c70a52 0x124426184c5078e 0x73436888dd0d96))))) (q (q (q (q (w 0x1b340ca84bd0da6 0x8627380208233 0x237408c87150d9d 0x12f436981cd0da2) (w 0x1b7a08cc6cd032a 0x123c08c835b11b6 0x182c25e85068233 0xd6c46e83830da6)) (q (w 0x25c20e6c48f032a 0x26544db83bb02ca 0xc4427e83150716 0x59636681cd0d9a) (w 0xafc36984590d71 0x19444db801b0552 0x594368838907de 0xc5436681950232))) (q (q (w 0x1b7200dc4fd0622 0x22a00dc01b01c6 0x8c0c9408b8846 0x152c02c87c08047) (w 0x14f43c88883049e 0x19443eb87f680b3 0x54c0a480588233 0xa420a4c529087e)) (q (w 0x7ec2a287eb04ce 0x16ec29e85690f82 0xfbc0a441538b96 0x59629481a68293) (w 0x862051c33b0145 0x3920c9c25303be 0x75c23180930b86 0x14c40cc4025804a)))) (q (q (q (w 0xec429289ae8127 0x7c2ff40e5876e 0x65621b8630803f 0x66630c81430cf9) (w 0x69e1c883df13d1 0xe206cc0cb01b1 0xc8c34a4039849e 0x1f02001c003030a)) (q (w 0x3620e7c79103f6 0x101413b40d981ae 0x75e1dc87c883a7 0xe20efc5331129) (w 0x12c413e4039895e 0x2f624880bc83cb 0x212013c497004d 0x23e40a9405780ae))) (q (q (w 0x3d607a86ca810b 0x1de20a9c2150c51 0x1a420f4c7330926 0x258c41d81831212) (w 0x3d424986d50422 0x85436e40f5890e 0x19bc0f7c6df015a 0x9cc03180b883e3)) (q (w 0x124c32040b993ce 0x8fc07a82490c6e 0x1a04245867e81eb 0x1de4245876e83eb) (w 0x7dc10a81da83ef 0x265407a89a103ea 0xa9a0edc001015a 0x20ec4b181831212)))))) (q (q (q (q (q (w 0x2424384801e83eb 0x20ec4b1818303ea 0x121c4d081db03e2 0x44ca80f5047e) (w 0x21bc05c862683b7 0xb3403f825b0c96 0x9244ca84870e02 0x76c32480f9136e)) (q (w 0x14b4056824901ea 0x18c405cc9950002 0x20f410d80f681eb 0x1bdc166816f02e2) (w 0x60c0008487015a 0x3d40b580b9132a 0x2e410f80b90002 0x1ebc21686f881eb))) (q (q (w 0x21c17a82d10f76 0x124c04f86e50f96 0x10ec0b786ef09fa 0x2e407a89950002) (w 0xe742db8022810f 0xae43d240238736 0xc1c1ef84b703be 0x1f0204fc52d071e)) (q (w 0x26ac01140b98416 0x27c23087a48047 0x14b400083df03be 0x3d6007801e813f) (w 0x3de39e84950d61 0x20a0b7c1bf1151 0x10a4212816501c2 0x2b439d40838a7a)))) (q (q (q (w 0x1b9c04386e881c3 0x13fc19f81e482e3 0x1f0421e887303f6 0x6439e41bf8f22) (w 0x1bba0edc74d015a 0xcf43e041df847e 0x51442741f1867e 0x1074487414586d2)) (q (w 0x7de1ff88dc83eb 0x44c3f880ab0d49 0x25d4343828502ae 0x24bc23d86690116) (w 0x21c3b183971092 0x192400084950d82 0x1bdc3c58779124a 0x1a603486f28117))) (q (q (w 0x1d412a816f0395 0x17e2055c0a70fda 0x2ac43d88170fe2 0x8f2055c08b0e8a) (w 0x2ac21b40438086 0x10dc37b41138dee 0x22ec09280cc82df 0x258c41280a70c46)) (q (w 0x44c0b780ef00da 0x24f2027c04f0e66 0x2ac4ca40a787fe 0x1d541dd80d70242) (w 0x111c03440ab8ec6 0x13c06b81050d1a 0x1d5405580d7020a 0x1de40f4821c809f))))) (q (q (q (q (w 0x1d541de87330f16 0x1d52027c04f0156 0x13c034c7450116 0x14ac24588f4809f) (w 0x132c0ea81648157 0x220c08e8058819b 0x10741ed8231087e 0x3be20e81ce80b3)) (q (w 0x38c36e84490f21 0x149416b84830322 0x94417841138926 0x17cc2fa85b300a6) (w 0x168447f405385be 0x240c00e80510af2 0x14c19f815f05e2 0xe4c36386d70226))) (q (q (w 0x120c23f81f9072a 0x76249852505ae 0x13c442e85b51255 0x148416b84930006) (w 0x1b52028c3950726 0x113c0e989110036 0x7041dc8087046a 0x44e1a981e080a7)) (q (w 0x110208ec5310b79 0xe42a7412586ba 0xe629e8529030a 0x7020afc1ef0d9d) (w 0x5be1cb86d5091e 0x24120e0c3970381 0x6ec1aa802f0506 0x214411280790132)))) (q (q (q (w 0xbe039815b070a 0x55436f81f50d9d 0x2684368802f0c16 0x125407186a70dba) (w 0x1b6c0e0848701e6 0x57c33786d502de 0x6a4305402f936e 0x73400d86cb0312)) (q (w 0x1b74204815908aa 0x2f200dc6cd01c6 0x20e04e8083050e 0x20c365888500a5) (w 0x1b3c363801b1166 0x1b5434b80e30dba 0x6b436d86dd0a7a 0x1a6200dc0e30ade))) (q (q (w 0x49c33740538e42 0x1b6c02986d10036 0x38c36e86cf0daa 0x7447880508037) (w 0x1b5c3cc878d0a4a 0x15447f401d8d8e 0x234178860b09ee 0x574228835b070e)) (q (w 0xf5c158862f038a 0x16ac3d185a50b7e 0x105421281090b96 0x3cc38a8003003a) (w 0x14a436386d70d96 0x1b7410a866f09fa 0x13cc01786cf01c6 0x5ca00ec6d509e2))))))) (q (q (q (q (q (q (w 0x1b341de81191032 0x142029c65102ae 0x1e644458823007a 0x14c36580f30e2a) (w 0x1b5410a866f0192 0x1b5c36382490c5e 0x1b3c20e894d0ca2 0xbc36680e30dba)) (q (w 0x1b74367841d0f82 0xeec0bd403d81c6 0x1b443288409136e 0x14601786cd007a) (w 0xe9409181d70039 0x1b3c158862f0776 0x14413487a307ae 0x6c01e86d10a52))) (q (q (w 0xbc36680e30dba 0x6bc00386ca803b 0x1e74228835b0702 0x5741d282a9003a) (w 0xf5c158862f0776 0x19bc02882690f46 0x6c01e86d1042a 0x38c36e85290d9e)) (q (w 0x10da003c02f0d9a 0x1c36f401b92a2 0x10f4191854a800f 0x1c362401d87d6) (w 0xbe07383b6800f 0x15f201ec1ed066d 0x640704051864a 0x64056874280a7)))) (q (q (q (w 0x35c20287d880ab 0x1543c34083877e 0x1974043865a811b 0x244c04381748133) (w 0x1d34043873c813b 0x3260278648817b 0x1640c2801d037d 0x14a4441826f04c2)) (q (w 0x1d2202cc3ef0a7a 0x14c3a540e1829a 0x39e1f586bc81c7 0x3ce0de85b90521) (w 0x1972084c0ad0e91 0x79208cc65b015a 0xfc05b41238686 0x2b43be808a807f))) (q (q (w 0x4260848738816f 0x53605680190cf1 0x3d600a801301e9 0x402058c0b10dcd) (w 0x12417341018582 0x7c40d387ea8093 0x740ec828f025a 0x1e440b6843f087a)) (q (w 0x1e5c1f3853d030a 0x1a096c4230a5a 0x106c09240db81b6 0x33e0678006824b) (w 0x55e3bf80190e7d 0x1a0acc17d000d 0x8e4003415b8476 0x35e06b800682bf))))) (q (q (q (q (w 0x1a063c0c7000d 0x32c00340c38186 0x34e06980068197 0x1a06ec0dd000d) (w 0x60c003416d8302 0x5ce0c3800682df 0x1a0bac22f031d 0x9ec003417b8466)) (q (w 0x6063d6800682fb 0x1a0c1c237000d 0x1d40034187913a 0x6263fc800680eb) (w 0x1a0c7c8a3000d 0x20dc00341a7927a 0x68e0d180068353 0x1a004c009000d))) (q (q (w 0x1c0400341ad8df6 0x6ee4948006835f 0x1a0dec98b000d 0x67400341bf9076) (w 0x7064968006833b 0x1a04dc09b000d 0x8bc09741c5859a 0x7360f98006825f)) (q (w 0x1a09dc13b000d 0x224003410b8216 0x45e08b80068113 0x1a050c0a1000d) (w 0xac00340d981b2 0x29e05380068057 0x1a027c04f000d 0x32400341d392f6)))) (q (q (q (w 0x4ce09980068193 0x482003c083000d 0xf5c3d140838776 0x7563c687228243) (w 0x22a0ebc2470dcd 0x114374408b815a 0x1dc0b98478815b 0x25c0d28331007a)) (q (w 0x34404a403d8122 0x24606b810480ef 0x101412b82e101e9 0x18403e82bf03ee) (w 0xef406a8333003e 0x41c04781b8812b 0x5dc196804b071a 0x129c040831d05fe))) (q (q (w 0x25403081870262 0xef406a8333003e 0x20615f807700fa 0xc0c17c8061054d) (w 0x25611f86e8811f 0x2543ee823f0f75 0x12409e81b70182 0x5a408340498256)) (q (w 0x1dc0c383970092 0xf441c2838107ae 0xdc4196801307a6 0x1f419980d5011e) (w 0x20425182ff0096 0x4c415f83bd00c2 0x12615f83bd030e 0xbfc2098073025d)))))) (q (q (q (q (q (w 0xe0402482a7062e 0x204251808f065a 0x61c03b807d01aa 0x12615f8333077a) (w 0x652025c24313a6 0x1240b780618bc2 0x128c15f84770096 0x16620e80588097)) (q (w 0x22c299838f0045 0x2606b80088047 0x124c07c810f0c6d 0x19040dd86390002) (w 0x21c34d863c80ef 0x8f203ec52d0116 0x3640cd81b30326 0x1294054807d0c72))) (q (q (w 0x8fc0e281af02de 0x172c2d289e080fb 0x1e4400183e30852 0x12a431b82d71106) (w 0x192c14281930366 0xdc0cd8627047a 0x1406c80db02f6 0x18fc32082470c86)) (q (w 0x431c80190c92 0x8fc030807d01f2 0x20612d86310c76 0xa144ef88870c51) (w 0x18e403a80190c92 0x23e318823f0002 0x72c31a82550359 0x23c11e87fd0336)))) (q (q (q (w 0x1dc04080750c96 0x1f407c80010c72 0x18c411f863b00c2 0x8f44ef815280ef) (w 0x56406c819b0c96 0x192403b818302be 0x3e400086390032 0x8fc030863b00fa)) (q (w 0x402240618c62 0x18c4030807f0c72 0x172c417802080ef 0x71c4d484250852) (w 0x192c273853d0a52 0x18ec00c86490c82 0x184323807f00ee 0x863188643000a))) (q (q (w 0x26a4485828912bd 0x20bc2738957113e 0x10a41a440778a7a 0x11a03ec1f109e2) (w 0x5bc023407f838a 0x23e061815a8103 0x11a04bc48f0001 0x344041405f80be)) (q (w 0x3560db80468107 0x3660a5813f0c0d 0x3d633d80870cf1 0x30c00b813f0ce9) (w 0x4fc07a401781a6 0x40a061c3bb0132 0x36404c40f5827a 0x35c00b810700b6))))) (q (q (q (q (w 0x5e09e80c301ea 0x30e30b80870c29 0x26c06b80990296 0x5c02d8043052a) (w 0x26e04380ac80b7 0x75401e8415017d 0x121439d8525112e 0x1f8c16b80fd0906)) (q (w 0x1cdc3f3873d01ee 0x22243f981910136 0x2640a580c300f2 0xb8c02d80ff01ae) (w 0x4f4006801101f6 0x21c0994011802e 0x25444ca403d8346 0xeec04c814b0186))) (q (q (w 0x5c008803d005a 0x21c34f85ec8023 0x4f44ca804d02a2 0x213401683bb0112) (w 0x277a00bc011019e 0x201ec04300ea 0x50c33c867b114e 0x5c0d7806d0186)) (q (w 0x33c08183bf0776 0x5e4ca813d0022 0x13604382150cf1 0x33c09e801701fd) (w 0x19540cc40118022 0x3fc014815a802f 0x1ab2014c13d01a6 0x33c07f803d109a)))) (q (q (q (w 0x52c00d861880b7 0x4f4014805b0cbe 0x194027401b8022 0x6c06b87390212) (w 0x19f43b2805b0cbe 0x6e0148011027a 0x1f5c05480b70cb9 0x10da02dc14f019e)) (q (w 0x16c0aa814f0636 0x1b421b40658036 0x184c0f3861680f3 0x3fc0aa80790c3a) (w 0x40c1de81c1009e 0x74c1cb80c1027a 0x1e600d805b00ca 0x5c01e884d0c21))) (q (q (w 0x3fc03280790e36 0x4f400d815500b6 0x1d2200dc0290022 0x1bc393875b00ba) (w 0x197c3b280cf01fe 0x4ac09f8147002e 0x4609e80110036 0x4400bc2490041)) (q (w 0x132402880aa8023 0x64300401b8a52 0x12a402340298bf2 0x1460458156807b) (w 0x22a02dc1f50115 0x98c09d4065921e 0x1e604f808a80df 0x1ec2044c52b0199)))))))) (q (q (q (q (q (q (w 0x12bc1bb40998962 0x2602480088137 0x1f204fc2430291 0x884023407d85b6) (w 0x2fe0ac80468157 0x11a061c4a5008d 0x86c02340cd894e 0x1b60368046819f)) (q (w 0x11a038c071008d 0x19c023407380e6 0x18e031804680cf 0x11a069c16d008d) (w 0x5fc02340d9832e 0x1ae035804681eb 0x11a07bc19b008d 0x6c402340f98366))) (q (q (w 0x4260dc804681f7 0x632023c1b5008d 0xc5c074410f8342 0x17e4014830f0626) (w 0x3a612385f68053 0x2402095c08108ed 0x18d2038c03d00e2 0x12437340ff81fe)) (q (w 0x17da097c6ed0dca 0x1b407f413181ee 0x2cc05a893f1006 0x17ac356811b01d2) (w 0xef41dd83d70826 0xc5c18983a90142 0x35c2fb8601061e 0xa42a382a501da)))) (q (q (q (w 0x5543ee406d81e2 0x1c430885fd0c02 0xa9c2fb82a5003e 0x286061812a80e3) (w 0x1ab4038819d0bd5 0x17a4014806d0bda 0x27400f82a50142 0xc4c18b830f00da)) (q (w 0xf9c04e86ac803f 0xa403685ed003e 0x3a41898317061e 0x11a00fc0df01da) (w 0x1bda014c0ab01ea 0x1cc0844047847e 0x1c603980d480db 0x27605580cf0395))) (q (q (w 0x28606c81ff0479 0x3600683bd0201 0x2ae039803d0601 0x2ce32480190c71) (w 0x8f205ac0190e45 0x8fc04840df81ee 0x15640af409180e6 0x1ed404840e9874e)) (q (w 0x74a048c7390e4e 0x1d6411f80f58102 0xbc404e813481ff 0x1394439803b049a) (w 0x13dc0d5811d13c2 0x3fc01dc2d70a7a 0x1ce413481650976 0x50418585a70ae2))))) (q (q (q (q (w 0x24416b800300fa 0x1c1c03b8761048e 0x1d8c00085290eba 0xec04d40ff81c2) (w 0xfe40c2880d0976 0xc18585a701fe 0x14f404882d70282 0x1d842b8807d0002)) (q (w 0x14a43ae870700ee 0x1bac12380e10ec6 0x2c07b80288077 0x4a405288ad0d5a) (w 0xf5c1fa865f0e26 0x105421680230cfa 0x14f403c80b900fa 0x122c24380e10ec6))) (q (q (w 0xe3c039848f0ec2 0x124c39380490e72 0x2e01d849503d6 0x1d6a011c08102b5) (w 0x9e4005c7650016 0x1f040e181668053 0x116443985670f56 0x5400f403b8a7a)) (q (w 0x3b2007c00f0026 0x60a009c05f00ce 0x1b9a00ac17d017e 0x2c3a44067823e) (w 0x1e60e881c88017 0x18f2048c14f0595 0x8fc0b8409b8016 0x2fe1318856814b)))) (q (q (q (w 0x3863c383e70e85 0x3b608481dd02e9 0x3ca009c0c50025 0x10940c58791039e) (w 0x4e009810681e7 0xb61dd815d005a 0x18e0358063003d 0x1de2035c1110879)) (q (w 0x1a643ae40ff83b6 0x1443a741018962 0x1c94045872280a3 0x2d605a87248223) (w 0x110208ac3eb0229 0x1bb2051c41b0146 0x12c0b586e10076 0x2e2025c6e50dea))) (q (q (w 0x22c05940b9871e 0x275401686708167 0x275400981028237 0x1a411f80b08027) (w 0x2dc01f87928207 0x27540788005025a 0x344082403f883a 0x1bdc20f891d0ca6)) (q (w 0xef4083813d0032 0x79c01840b793aa 0xf8c03e81388063 0xb5c21680031106) (w 0x1bc4372811b13b2 0x58c05f80f1000a 0x8fc4ea83bb0026 0x124c10a86768007)))))) (q (q (q (q (q (w 0x2c016800301d6 0x27544f281df0062 0x194c05b89d68007 0x1cc11f841d123a) (w 0x27541de8013027a 0x4c407680708027 0xf40068105018a 0x46c216889f0dea)) (q (w 0x77c0398049077a 0xc4f280130016 0x64023823f13aa 0xfc4244003812a) (w 0x19a006c7730e7a 0x8fc20e86e70172 0x364f28003001a 0xc00680a50015))) (q (q (w 0x124c10e400b93aa 0xc0058102801b 0x204a001c241012a 0x58406886e50f7e) (w 0x6ac0a088728017 0x13c00c80ac8027 0xb637b80170006 0x20415f80cd08ed)) (q (w 0x11405d40318006 0xb61cb802d0032 0x56a01fc00300b1 0x612022c0030196) (w 0x124c15b404787ee 0x4541ed85a70132 0x10fc09280ef0202 0x10ec20e8699003a)))) (q (q (q (w 0x3d2024c53d0a52 0x302027c0210006 0x74c09786ef03ce 0xc016839708ba) (w 0x91c020809b0042 0x10a027c04f015a 0x3dc07c80d50326 0x1bd40cf86f88087)) (q (w 0x30c37486e50dde 0xac00f80430062 0x114124802d00fe 0xc027824b0102) (w 0x7c021807e8057 0x11401584870216 0xc027824b0102 0xb6001815a8057))) (q (q (w 0x36a018c00302bd 0xc06540458006 0x16600180dc809f 0x1d2038c0030301) (w 0xc0c440758006 0x266001818e812b 0x6f2052c0030351 0xc0df40b78006)) (q (w 0x2fe00181c08173 0x45a062c0030399 0xc4cd40cb8006 0xe60018038819b) (w 0x322068c00303a5 0xc00340c98006 0x29e00180a6800f 0x68a063c003018d))))) (q (q (q (w 0xc06b40d58006 0x206001808081af 0x42069c00301a5 0xc0d340118006) (w 0x26001800881b7 0x1fa047c003011d 0xc011407f8006 0x5600180148047)) (q (w 0x10a001c00301d1 0x1d0c31c80d50186 0x8c03f80810056 0x2e4047801e81bb) (w 0x10c325808f8102 0x404d848700b6 0x2b403f8081010e 0x92400880dd0137))) (w 0x294063801e8173 0xac37340a58046 0x1ba206ec0b9018f 0x3a606e80b90116))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,7969952787935406276724),(2,548888),(3,1013427027905683609),(4,118761551634585),(5,64381092861248611570745408),(6,572013784035156041),(7,14631420108),(8,532513),(9,2576121065840441953229850540458028),(10,16979959848),(11,1245249),(12,16980287575),(13,563017030543646797),(14,4612235521360111845453),(15,9798992004),(16,1245208),(17,15369142312),(18,4132561611055247695909),(19,38388006967747942472499229),(20,123151745474625),(21,1876181),(22,1343636),(23,423386198426509337),(24,1540244),(25,125359158239381),(28,38388006873149258003234844),(29,172884213733463819398723349341585698930732),(30,132506789158952),(31,314474552821496187609552519197),(32,1843241),(33,1044939028405739560),(34,14295474325),(35,572025879401177117),(36,2576175538527085498323246424326176),(37,2375202247857366527802334380659034653639262252),(38,68009899484448712429330497),(39,14295408787),(40,1015915),(41,139103522553943),(42,139104327958615),(43,257522661627167865631523676169),(44,14295408773),(45,572010484829167648),(46,4685936913317500559391),(47,84121834545192),(48,16174481432),(49,110510717607976),(50,436900846740611104),(51,14227931200),(52,16913170556),(53,55829847693030856421724327859720822817),(54,8560194570494497988648),(55,689119468102099005),(56,120960776315033),(57,110511187370024),(58,1417364),(59,21104030021522241120941442157502808129),(60,508963937866719277),(61,3837377671030823395333),(62,572025879065714767),(63,15369469992),(64,15369281576),(65,123709353599129),(66,2576175533086661015109635825704990),(67,15100207189),(68,4686036001857030864941),(69,8322211925),(70,131949717749847),(71,125904350134312),(72,436899197473005597),(73,563009333828001883),(74,16980091054),(75,62129319895125),(76,14295613597),(77,1031371046596640792),(78,132503634845736),(79,38388006936217796808515609),(80,11879702568),(81,3837386691425358962720),(82,125904618569768),(83,123709756711065),(85,72845750562080487002808360),(86,86),(87,14227767321),(88,16980279360),(89,83571205922840),(90,139101643374664),(91,120960574849157),(92,125901598105640),(93,16979230784),(94,15101231206),(95,16979828889),(96,11073994836),(97,132506789388328),(98,140754468700334),(99,15368618048),(100,16912449560),(101,120960776315027),(102,722992045628808589561739673604),(103,132503030849576),(104,14295531673),(105,11074052136),(106,84122639843412),(107,14295441557),(108,11745419304),(109,123709823819929),(110,125901598261288),(111,12751790120),(112,9298239993615932465245),(113,16980410468),(114,88859885128365020432351272),(115,2576175538225075449395465035399212),(116,125902403797032),(121,2576175536713475407967469808484377),(125,792724804889280552),(126,56631627399206),(127,1015910),(132,1044931881714384936),(134,125352781996117),(135,1026915284114505769),(136,116561655332936),(137,5192920853160968408155732638793927),(140,139102449270812),(142,563017030409134125),(144,995365345026801724),(145,33854018585800178959499308),(147,4685981958110806810655),(152,752181410978594856),(155,16979394624),(160,572013783632502857),(162,508960090045538321),(166,139098824826910),(181,15301681216),(184,15101231168),(231,69827377741871),(235,14227767337),(241,1012666085185398941849200246788),(243,4686036001307006525513),(250,4686035998007800537120),(256,69826572509278),(331,66498779058369931111981092),(389,15053020595190753755202),(407,633901471333153050184327233708),(549,77681785940487368946647176),(616,13429788193594314162220),(630,4686022496006420889679),(672,563013732343971899),(674,69825297096763),(706,1842008532686258180),(718,3252517),(721,3252519),(725,14352044320389790793794),(727,14905541226988472623148),(743,14610298737421724516418),(749,3318097),(901,572017631654305817),(903,572004986935042073),(958,563003285574426644),(968,69827377741886),(971,69825297080351),(975,522468140149022740),(980,1013428674085724296),(991,977365237416656960),(992,69827377872990),(1013,262470492037476332793191841836),(1023,4280113056093489889316),(1058,85768416796697),(1070,572024228724351007),(1073,138553766846531),(1075,463918595274121235),(1081,314470321470415540720478142508),(1096,16913170549),(1099,1080980467325198420),(1111,1026937276695650388),(1136,572025879736918076),(1138,563013731270221853),(1146,4280131071041889673284),(1164,8412688192242478907524),(1170,16912449561),(1190,563003286044024861),(1200,53332622811168),(1202,72846340934460285912645768),(1251,11745411231),(1263,12819202207),(1264,88859885128368867581952006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716423 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x18c4422805b0df1 0x10c052808f01ba 0x1fc06186eb0dd2 0x1e7a021c0b90102) (w 0x10c3b0875301c2 0x151c01180a90056 0x10e06e80e90a66 0x10c05c802b02e1)) (q (w 0x17c05080fa8087 0x5c06c8081011e 0x1da02dc07f012a 0x1cfc3a3848f1122) (w 0x1d1439e87370dfe 0x16e015804300b6 0x16c00882490135 0x16c01580b080b7))) (q (q (w 0x1de02d80c680bf 0x1ba404b877d0eb5 0x16c02180230152 0x1dc015805f00d2) (w 0x8e02d802b02e2 0x12540334043848e 0x8c015805b8dde 0x18c08440238086)) (q (w 0x13c02c801e8057 0x164069802c803f 0x10e1de8070805b 0x1342007c113001d) (w 0x3343ff88f502f2 0x39416882fd0552 0xd6c2ce85a30bde 0xf403985cf0b56)))) (q (q (q (w 0x2d404889610882 0x122c22c800d0146 0x154028808b083a 0x464029852b0022) (w 0x3fc0118019017e 0x22c00280b30176 0x1b2006c0ad0192 0x364067804f807a)) (q (w 0x79c04c872900a3 0x1ac21f40538046 0x16bc07380130bb6 0x12c42788089003a) (w 0x11643c887c1050e 0x14a429e841d0916 0x18fc029873a8027 0x1db4330801103ea))) (q (q (w 0x10744a680050026 0x8c3b340138046 0x13c024872a80a7 0x4404c80d9019e) (w 0x10744a686630eee 0x1074032873c8093 0x4c01080490022 0x1efc0044011800a)) (q (w 0x79c00080670dca 0x1bbc01186ed0916 0x2b400680110c62 0x3606c89c68013) (w 0x22c05780191249 0xcba008c0ad0012 0x11404c8075019e 0x1f0401e865309ca))))) (q (q (q (q (w 0x10740f386e5013e 0x1bbc01186f10a8e 0x5ac0334013815a 0x2412486f50026) (w 0x8c00885470ae2 0x4600c80c88013 0x6437b4013815a 0x2b400982450093)) (q (w 0x2404581d70012 0xd405b4013815a 0xf5c0688075021e 0xfc3e081fb0072) (w 0x1bc431880d70f22 0x2420e8005048e 0x92c0118013015a 0x91c02d40138012))) (q (q (w 0x1dba004c0090026 0x3fa009c02301c6 0x2b4004841d0402 0x10741008052806b) (w 0xd8c005860c8073 0x1e432981450c62 0x1fac0138085023a 0x23840498545003a)) (q (w 0x1e443e081fb0962 0x14f420e849709da 0x12f42988005072e 0xd400480ad0072) (w 0x224292870e8017 0x151400e87eb010a 0x7ec25888e10126 0x125c27687910f82)))) (q (q (q (w 0x14f42a3841d10c6 0xe401184bd0a62 0xd400480ad0016 0x1cec04b80528017) (w 0x225c3e0401d8046 0x13f420e84970002 0x2b401a800b003a 0xa437540018012)) (q (w 0x1d2a000c0ad0002 0x92437640098046 0x36c13481208017 0x1bb431f80830cc2) (w 0x21c39d80130a52 0x2601180090002 0x22009c00d0131 0x352004c0230016))) (q (q (w 0x2544ef803101be 0x2e0068069002a 0xeec06b853d0005 0x409b81710192) (w 0x21c02486e68007 0x1e5c0e78122801b 0x2b4216870b005e 0x542928088802b)) (q (w 0x132402340158e1e 0x32c098802a803b 0x934472809d07ae 0x12a014c03d005a) (w 0x1b941dc802901e6 0x2b4004852b0002 0x22401d40298de2 0x54004402b88b2)))))) (q (q (q (q (q (w 0x3c0554015815a 0x5c0538007001f 0xee4020803d0702 0x112c021402f8046) (w 0xd61dc80d700e6 0x442a3802f00c2 0xeec48c40118082 0xb4008806101ae)) (q (w 0x2b412480230082 0xcc01840118002 0x3242b680c5012a 0x134056402d8046) (w 0xefc02080730f52 0x2594028802d0002 0x10401e83bf00e6 0xb603080110002))) (q (q (w 0x2c33c805d01fd 0x104056808b0222 0xdc06a402f8002 0x168c4ef89e100ea) (w 0x5040c885cf047a 0xb5c07e807d0036 0x4043853d0082 0x19e405e80ad0012)) (q (w 0x22bc39f872310ba 0x14f400080ad010e 0x184016802f0046 0x161248011000a) (w 0x29c0038035001d 0x8c1dc803d0702 0x182003c0010c62 0x1c37284990006)))) (q (q (q (w 0x3429885470082 0x2400080ad000a 0x3cc00d88728007 0x1f043c8828d0112) (w 0x2429e84590916 0x2b421686f10dc2 0x6c0148652800f 0x1c33880890026)) (q (w 0xba40b586ef08b2 0x14f400280010082 0x52007c0230012 0x7c14b4007800e) (w 0x161401283d7006e 0x9842a088e503c6 0xbbc178802b0616 0x1f40a0886700f6))) (q (q (w 0xe5c22c82d700ae 0x2b400e84990a62 0x4c32986ef0012 0x1b8437880070ce2) (w 0x3c37284990082 0xc00480050002 0x1400080ad001a 0xe002800102e2)) (q (w 0x1606d806f0241 0x1d0c004852b011a 0xc0568001010e 0xe00186f5002e) (w 0x10400581270299 0x21c06480b30032 0x92405680030002 0x3fc0568001001a))))) (q (q (q (w 0xc40228652800f 0x21c002873a8017 0x40038529015a 0x2382002c023002e) (w 0x2b4043800300de 0x1c00280170002 0x1bc4013800a800b 0x2443188e104b6)) (q (w 0x1400385470006 0x400281710046 0x8406080d08003 0x1d1a001c001072e) (w 0x8c0568003021a 0x437c82490002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h60 h64 h75 h81 h91 h96 h123 h188
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2716423 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1167 85),Z2358,Z3868⟩,⟨Z336,(R Z1547 u96 96),(R (R Z2616 u59 59) u179 179),(R Z3974 u115 115)⟩,⟨(R Z613 u75 75),Z1869,(R (R Z2880 u64 64) u184 184),Z4082⟩,⟨Z923,Z2054,Z3325,Z4159⟩⟩,⟨⟨(R u1 Z43 1),Z1221,Z2390,Z3914⟩,⟨(R u1 Z420 1),(R u37 (R u1 Z1677 1) 37),(R u60 Z2667 60),Z4009⟩,⟨Z684,(R u37 Z1907 37),(R u57 Z2924 57),(R Z4102 u127 127)⟩,⟨Z989,(R (R Z2143 u44 44) u170 170),Z3500,Z989⟩⟩,⟨⟨(R u65 Z115 65),(R u60 (R u28 Z1409 28) 60),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3933 u115 115)⟩,⟨Z486,Z1753,Z2766,Z4032⟩,⟨Z781,(R u37 Z1969 37),(R u57 Z3112 57),Z4119⟩,⟨(R u85 Z1062 85),(R (R Z2270 u107 107) u124 124),Z3635,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,Z1510,Z2553,Z3953⟩,⟨Z507,Z1798,Z2803,(R Z4065 u96 96)⟩,⟨Z814,Z2022,Z3225,Z4137⟩,⟨(R u85 Z1106 85),Z2336,Z3746,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1180,Z2368,Z3900⟩,⟨(R Z350 u69 69),Z1562,Z2648,(R Z3980 u127 127)⟩,⟨(R Z617 u92 92),(R u37 Z1879 37),Z2896,Z4086⟩,⟨Z929,Z2058,Z3352,(R Z4164 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1232 u96 96),Z2399,Z3919⟩,⟨Z459,Z1712,Z2692,(R Z4019 u96 96)⟩,⟨Z720,(R u37 Z1913 37),(R u60 (R u57 Z2947 57) 60),Z4106⟩,⟨Z1018,(R (R Z2167 u105 105) u122 122),Z3517,Z1018⟩⟩,⟨⟨(R u65 Z127 65),(R u60 (R u28 Z1413 28) 60),Z2476,Z3938⟩,⟨Z492,Z1760,Z2770,Z4037⟩,⟨Z790,(R u37 Z1974 37),Z3166,(R Z4124 u107 107)⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),Z3651,(R u85 Z1073 85)⟩⟩,⟨⟨Z182,Z1516,(R Z2565 u178 178),Z3959⟩,⟨Z521,Z1818,Z2812,(R (R Z4069 u96 96) u107 107)⟩,⟨(R Z827 u96 96),Z2031,(R (R (R Z3234 u59 59) u64 64) u191 191),Z4142⟩,⟨(R u85 Z1110 85),Z2342,Z3769,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1196,Z2374,Z3905⟩,⟨Z400,(R Z1574 u27 27),Z2653,Z3990⟩,⟨Z647,(R u101 Z1891 101),Z2907,(R Z4090 u115 115)⟩,⟨Z936,(R u57 Z2070 57),Z3424,Z936⟩⟩,⟨⟨(R u65 Z69 65),Z1294,Z2412,(R Z3925 u96 96)⟩,⟨Z470,Z1727,(R u37 (R u21 Z2716 21) 37),Z4023⟩,⟨Z736,(R u101 Z1935 101),(R u57 Z2951 57),Z4110⟩,⟨(R Z1036 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3525,(R Z1036 u92 92)⟩⟩,⟨⟨Z150,(R u21 Z1458 21),Z2483,Z3944⟩,⟨Z498,Z1765,Z2777,Z4041⟩,⟨Z794,(R u101 Z1995 101),(R (R Z3182 u64 64) u190 190),(R Z4128 u107 107)⟩,⟨(R u21 Z1078 21),(R u101 Z2304 101),Z3666,(R u21 Z1078 21)⟩⟩,⟨⟨Z186,Z1521,(R (R Z2588 u113 113) u122 122),(R Z3966 u96 96)⟩,⟨Z565,(R (R Z1843 u44 44) u164 164),Z2823,(R Z4073 u96 96)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2043,(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z4147 u127 127)⟩,⟨(R u21 Z1130 21),Z2346,Z3816,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨Z35,Z1214,Z2385,Z3909⟩,⟨Z405,(R (R Z1630 u64 64) u160 160),(R u60 Z2661 60),Z3999⟩,⟨(R Z669 u69 69),(R u101 Z1901 101),Z2911,Z4096⟩,⟨Z968,Z2135,Z3430,Z968⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2434 u107 107) u127 127),Z3929⟩,⟨Z477,Z1735,(R u101 (R u85 Z2742 85) 101),(R Z4027 u115 115)⟩,⟨(R Z773 u75 75),Z1958,(R u57 Z2955 57),Z4115⟩,⟨(R Z1040 u92 92),Z2260,Z3608,(R Z1040 u92 92)⟩⟩,⟨⟨Z162,(R (R Z1496 u89 89) u125 125),(R u57 Z2490 57),Z3949⟩,⟨Z502,Z1774,Z2793,Z4045⟩,⟨Z807,Z2009,(R (R Z3206 u122 122) u125 125),Z4133⟩,⟨(R u21 Z1085 21),Z2330,Z3690,(R u21 Z1085 21)⟩⟩,⟨⟨Z331,Z1543,(R (R Z2592 u113 113) u122 122),Z3970⟩,⟨Z602,Z1865,Z2842,(R (R Z4078 u96 96) u127 127)⟩,⟨Z902,Z2048,Z3319,(R Z4152 u115 115)⟩,⟨(R u21 Z1142 21),Z2351,Z3823,(R u21 Z1142 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1168 85),Z2361,Z3895⟩,⟨Z344,(R Z1550 u96 96),(R (R Z2618 u59 59) u179 179),Z3975⟩,⟨(R (R Z614 u75 75) u92 92),Z1870,(R (R Z2881 u64 64) u184 184),(R Z4083 u107 107)⟩,⟨Z924,Z2055,Z3326,(R Z4160 u127 127)⟩⟩,⟨⟨(R u1 Z44 1),Z1224,Z2392,Z3916⟩,⟨(R Z429 u137 137),(R u37 (R u1 Z1678 1) 37),Z2685,Z4013⟩,⟨Z700,(R u37 Z1908 37),(R u57 Z2925 57),Z4103⟩,⟨(R u28 Z997 28),Z2161,Z3501,(R u28 Z997 28)⟩⟩,⟨⟨(R u65 Z117 65),(R u60 (R u28 Z1410 28) 60),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3934⟩,⟨Z488,Z1754,Z2767,(R Z4033 u127 127)⟩,⟨Z785,(R u37 Z1970 37),(R u57 Z3117 57),Z4120⟩,⟨(R u85 Z1064 85),(R (R Z2272 u107 107) u124 124),Z3639,(R u85 Z1064 85)⟩⟩,⟨⟨Z177,Z1513,Z2560,(R Z3954 u115 115)⟩,⟨Z510,(R (R Z1812 u107 107) u115 115),Z2804,(R Z4066 u96 96)⟩,⟨Z816,Z2028,Z3226,Z4139⟩,⟨(R u85 Z1107 85),Z2339,Z3749,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1182,Z2369,Z3901⟩,⟨Z363,Z1563,(R u60 Z2649 60),Z3981⟩,⟨Z619,(R u37 (R Z1888 u5 5) 37),Z2899,Z4087⟩,⟨(R Z930 u81 81),Z2060,Z3357,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1254 57),Z2400,Z3920⟩,⟨Z463,Z1723,(R (R Z2695 u115 115) u124 124),Z4020⟩,⟨Z724,(R u101 Z1932 101),(R u60 (R u57 Z2948 57) 60),(R Z4107 u115 115)⟩,⟨Z1022,(R (R Z2168 u105 105) u122 122),Z3519,Z1022⟩⟩,⟨⟨(R u65 Z130 65),(R u60 (R u28 Z1414 28) 60),Z2477,(R Z3939 u127 127)⟩,⟨Z495,Z1761,Z2771,Z4038⟩,⟨Z791,(R Z1983 u167 167),(R (R Z3179 u64 64) u190 190),(R Z4125 u107 107)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z2284 37),Z3661,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z183,Z1518,(R Z2567 u178 178),(R Z3960 u127 127)⟩,⟨Z525,Z1819,Z2813,(R Z4070 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2033,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4143⟩,⟨(R u85 Z1111 85),Z2343,Z3773,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1197,Z2379,Z3906⟩,⟨Z402,(R u91 Z1591 91),(R u60 Z2655 60),Z3993⟩,⟨Z648,(R u101 Z1894 101),Z2908,Z4092⟩,⟨Z955,(R u57 Z2076 57),Z3425,Z955⟩⟩,⟨⟨(R u65 Z70 65),Z1331,Z2417,Z3926⟩,⟨Z472,Z1728,(R u37 (R u21 Z2719 21) 37),(R Z4024 u107 107)⟩,⟨(R Z748 u143 143),(R u101 Z1936 101),(R u57 Z2952 57),Z4112⟩,⟨(R Z1037 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3555,(R Z1037 u92 92)⟩⟩,⟨⟨Z156,(R u85 Z1475 85),Z2484,(R Z3946 u96 96)⟩,⟨Z499,Z1770,Z2778,Z4042⟩,⟨Z796,(R u101 Z1996 101),(R (R Z3184 u64 64) u190 190),(R Z4129 u107 107)⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3668,(R u21 Z1080 21)⟩⟩,⟨⟨Z187,Z1532,(R (R Z2589 u113 113) u122 122),Z3967⟩,⟨Z566,(R (R Z1844 u44 44) u164 164),Z2824,(R Z4074 u96 96)⟩,⟨Z883,Z2045,(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z4148 u115 115)⟩,⟨(R u21 Z1131 21),Z2347,Z3820,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1215,Z2387,Z3910⟩,⟨Z406,Z1659,(R u60 Z2662 60),Z4001⟩,⟨Z671,(R u101 (R Z1904 u69 69) 101),(R u57 Z2915 57),Z4099⟩,⟨(R u91 Z970 91),(R (R Z2138 u44 44) u170 170),Z3449,(R u91 Z970 91)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2435,(R Z3930 u107 107)⟩,⟨Z478,Z1737,Z2753,Z4028⟩,⟨(R Z775 u75 75),(R u37 Z1959 37),(R u57 Z2956 57),Z4116⟩,⟨(R Z1041 u92 92),Z2262,Z3611,(R Z1041 u92 92)⟩⟩,⟨⟨Z172,Z1500,Z2511,Z3950⟩,⟨Z504,Z1782,Z2794,Z4046⟩,⟨Z808,Z2011,(R (R Z3207 u122 122) u125 125),(R Z4134 u115 115)⟩,⟨(R Z1102 u150 150),Z2332,Z3694,(R Z1102 u150 150)⟩⟩,⟨⟨Z333,Z1544,Z2600,(R Z3971 u107 107)⟩,⟨Z604,Z1866,(R (R Z2858 u115 115) u127 127),Z4079⟩,⟨Z904,Z2049,Z3321,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u21 Z1144 21),Z2353,Z3825,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u85 Z1169 85),Z2366,Z3896⟩,⟨Z346,Z1553,(R (R Z2619 u59 59) u179 179),Z3977⟩,⟨(R (R Z615 u75 75) u92 92),(R u37 Z1873 37),(R (R Z2884 u64 64) u184 184),(R Z4084 u107 107)⟩,⟨Z925,Z2056,Z3327,(R Z4161 u127 127)⟩⟩,⟨⟨(R u1 Z45 1),Z1227,Z2394,(R Z3917 u127 127)⟩,⟨(R u65 Z437 65),(R u101 (R u65 Z1692 65) 101),Z2686,(R Z4015 u127 127)⟩,⟨Z707,(R u37 Z1910 37),(R u57 Z2926 57),(R Z4104 u107 107)⟩,⟨(R Z1012 u148 148),(R (R Z2164 u105 105) u122 122),Z3505,(R Z1012 u148 148)⟩⟩,⟨⟨(R u65 Z118 65),(R u28 Z1411 28),Z2465,Z3935⟩,⟨Z489,Z1755,Z2768,(R Z4035 u96 96)⟩,⟨Z786,(R u37 Z1971 37),(R u57 Z3118 57),Z4122⟩,⟨(R u85 Z1066 85),(R (R Z2273 u107 107) u124 124),Z3644,(R u85 Z1066 85)⟩⟩,⟨⟨Z178,Z1514,(R Z2562 u178 178),Z3956⟩,⟨Z516,(R (R Z1815 u107 107) u115 115),Z2806,(R Z4067 u96 96)⟩,⟨Z821,Z2029,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z4140 u127 127)⟩,⟨(R u85 Z1108 85),Z2340,Z3752,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1191,Z2371,(R Z3903 u96 96)⟩,⟨Z387,Z1569,Z2650,Z3983⟩,⟨(R Z643 u5 5),(R u101 Z1889 101),Z2900,Z4088⟩,⟨(R Z932 u81 81),Z2061,Z3412,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1256 u27 27),Z2401,Z3922⟩,⟨Z466,Z1724,Z2700,Z4021⟩,⟨Z727,(R u101 Z1933 101),(R u60 (R u57 Z2949 57) 60),Z4108⟩,⟨Z1027,(R Z2169 u122 122),Z3521,Z1027⟩⟩,⟨⟨(R Z139 u75 75),Z1447,Z2478,Z3940⟩,⟨Z496,Z1762,Z2774,Z4039⟩,⟨Z792,(R u101 Z1985 101),(R (R Z3180 u64 64) u190 190),(R (R Z4126 u107 107) u115 115)⟩,⟨Z1076,(R u37 Z2287 37),Z3663,Z1076⟩⟩,⟨⟨Z184,Z1519,Z2583,Z3963⟩,⟨Z530,(R (R Z1839 u44 44) u164 164),Z2814,(R Z4071 u96 96)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2034,Z3304,Z4144⟩,⟨(R u85 Z1112 85),Z2344,Z3774,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1201,Z2382,Z3907⟩,⟨Z403,(R u91 Z1596 91),(R u60 Z2656 60),Z3995⟩,⟨Z657,(R u101 Z1895 101),Z2909,Z4094⟩,⟨(R Z957 u27 27),(R u57 Z2080 57),Z3427,(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1335 u89 89) u92 92),(R (R Z2431 u107 107) u127 127),Z3927⟩,⟨Z474,Z1729,(R u37 (R u21 Z2720 21) 37),Z4025⟩,⟨(R Z771 u75 75),(R u101 Z1938 101),(R u57 Z2953 57),(R Z4113 u127 127)⟩,⟨Z1038,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3560,Z1038⟩⟩,⟨⟨Z160,(R u85 Z1481 85),Z2485,Z3947⟩,⟨Z500,Z1771,Z2790,(R Z4043 u115 115)⟩,⟨Z797,(R u101 Z1997 101),Z3200,(R Z4131 u107 107)⟩,⟨(R u21 Z1081 21),(R (R Z2325 u105 105) u125 125),Z3670,(R u21 Z1081 21)⟩⟩,⟨⟨Z190,Z1533,(R Z2590 u113 113),Z3968⟩,⟨Z567,Z1848,Z2829,(R Z4075 u96 96)⟩,⟨Z898,Z2046,Z3317,(R Z4149 u115 115)⟩,⟨(R u21 Z1133 21),Z2348,Z3821,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1218,Z2388,(R Z3911 u115 115)⟩,⟨(R u1 Z408 1),(R u37 (R u1 Z1666 1) 37),(R u60 Z2664 60),(R Z4003 u115 115)⟩,⟨Z674,Z1905,(R u57 Z2917 57),Z4100⟩,⟨(R u91 Z979 91),(R (R Z2140 u44 44) u170 170),Z3491,(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z102 1),(R (R u91 (R (R Z1388 u75 75) u89 89) 91) u92 92),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3931⟩,⟨Z479,Z1749,Z2764,Z4029⟩,⟨Z777,(R u37 Z1960 37),(R u57 Z3106 57),(R Z4117 u115 115)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2264,Z3613,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z173,Z1504,Z2541,(R Z3951 u107 107)⟩,⟨Z505,Z1785,Z2796,Z4048⟩,⟨Z810,Z2016,(R (R Z3209 u122 122) u125 125),Z4135⟩,⟨(R u85 Z1103 85),Z2333,Z3742,(R u85 Z1103 85)⟩⟩,⟨⟨Z334,Z1545,Z2606,Z3972⟩,⟨Z606,Z1867,Z2859,Z4080⟩,⟨Z920,Z2051,Z3322,Z4155⟩,⟨(R u85 Z1156 85),Z2354,Z3854,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),Z2367,Z3897⟩,⟨(R Z349 u69 69),Z1557,Z2647,Z3979⟩,⟨(R (R Z616 u75 75) u92 92),(R u37 Z1875 37),(R (R Z2885 u64 64) u184 184),Z4085⟩,⟨Z927,Z2057,Z3328,Z4163⟩⟩,⟨⟨(R u65 Z63 65),(R Z1230 u96 96),Z2395,Z3918⟩,⟨(R (R (R Z455 u75 75) u89 89) u105 105),(R u101 (R u65 Z1698 65) 101),Z2689,Z4017⟩,⟨Z719,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4105⟩,⟨Z1016,(R (R Z2166 u105 105) u122 122),Z3506,Z1016⟩⟩,⟨⟨(R u65 Z126 65),(R u60 (R u28 Z1412 28) 60),Z2472,Z3936⟩,⟨Z491,Z1758,Z2769,Z4036⟩,⟨Z787,(R u37 Z1972 37),Z3158,(R Z4123 u127 127)⟩,⟨(R u85 Z1068 85),Z2276,Z3645,(R u85 Z1068 85)⟩⟩,⟨⟨Z181,Z1515,(R Z2563 u178 178),Z3957⟩,⟨Z519,(R (R Z1817 u107 107) u115 115),Z2811,(R Z4068 u96 96)⟩,⟨(R Z824 u96 96),Z2030,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z4141 u115 115)⟩,⟨(R u85 Z1109 85),Z2341,Z3756,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1192,Z2372,Z3904⟩,⟨Z399,Z1573,(R u60 Z2652 60),(R Z3987 u96 96)⟩,⟨Z645,(R u101 Z1890 101),Z2906,(R Z4089 u115 115)⟩,⟨(R Z934 u81 81),(R u57 Z2067 57),Z3420,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2406,Z3923⟩,⟨Z469,Z1726,(R u37 (R u21 Z2710 21) 37),Z4022⟩,⟨Z730,(R u101 Z1934 101),(R u60 (R u57 Z2950 57) 60),Z4109⟩,⟨Z1028,Z2188,Z3524,Z1028⟩⟩,⟨⟨Z141,(R u21 Z1449 21),Z2482,Z3943⟩,⟨Z497,Z1763,Z2776,(R Z4040 u107 107)⟩,⟨Z793,(R u101 Z1986 101),(R (R Z3181 u64 64) u190 190),(R Z4127 u107 107)⟩,⟨(R u21 Z1077 21),(R Z2299 u173 173),Z3665,(R u21 Z1077 21)⟩⟩,⟨⟨Z185,Z1520,Z2586,Z3964⟩,⟨(R Z533 u27 27),(R (R Z1842 u44 44) u164 164),Z2815,(R (R Z4072 u96 96) u115 115)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2042,(R (R (R Z3312 u96 96) u124 124) u127 127),Z4146⟩,⟨Z1129,Z2345,Z3810,Z1129⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1202,Z2383,(R Z3908 u107 107)⟩,⟨Z404,(R (R Z1603 u96 96) u127 127),(R u60 Z2658 60),(R Z3997 u107 107)⟩,⟨(R Z668 u69 69),(R u101 Z1898 101),Z2910,Z4095⟩,⟨(R u91 Z967 91),Z2117,Z3428,(R u91 Z967 91)⟩⟩,⟨⟨Z88,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2433 u107 107) u127 127),Z3928⟩,⟨Z475,Z1732,(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨(R Z772 u75 75),(R u101 Z1941 101),(R u57 Z2954 57),(R Z4114 u107 107)⟩,⟨(R Z1039 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3598,(R Z1039 u92 92)⟩⟩,⟨⟨Z161,(R u85 Z1487 85),Z2487,Z3948⟩,⟨Z501,Z1773,Z2792,Z4044⟩,⟨Z804,(R u101 Z1998 101),(R (R Z3205 u122 122) u125 125),(R (R Z4132 u107 107) u127 127)⟩,⟨(R u21 Z1083 21),Z2329,Z3689,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,(R (R Z2591 u113 113) u122 122),Z3969⟩,⟨(R (R Z587 u44 44) u140 140),Z1859,Z2830,(R Z4077 u96 96)⟩,⟨Z901,Z2047,Z3318,(R Z4150 u115 115)⟩,⟨(R u21 Z1140 21),Z2349,Z3822,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1220,Z2389,Z3913⟩,⟨(R u1 Z414 1),(R u37 (R u1 Z1672 1) 37),(R u60 Z2665 60),Z4006⟩,⟨Z678,(R u37 Z1906 37),(R u57 Z2923 57),(R Z4101 u127 127)⟩,⟨(R (R Z985 u81 81) u115 115),(R (R Z2141 u44 44) u170 170),Z3496,(R (R Z985 u81 81) u115 115)⟩⟩,⟨⟨(R u1 Z103 1),(R u60 (R u28 Z1407 28) 60),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3932⟩,⟨Z480,Z1752,Z2765,Z4030⟩,⟨Z780,(R u37 Z1961 37),(R u57 Z3111 57),Z4118⟩,⟨(R u85 Z1060 85),Z2267,Z3632,(R u85 Z1060 85)⟩⟩,⟨⟨Z175,Z1507,Z2547,Z3952⟩,⟨Z506,Z1788,Z2797,(R Z4049 u127 127)⟩,⟨Z812,Z2017,(R Z3210 u122 122),Z4136⟩,⟨(R u85 Z1104 85),Z2335,Z3743,(R u85 Z1104 85)⟩⟩,⟨⟨Z335,Z1546,(R (R Z2615 u59 59) u179 179),Z3973⟩,⟨(R (R Z612 u75 75) u92 92),Z1868,Z2862,Z4081⟩,⟨Z922,Z2052,Z3323,Z4158⟩,⟨(R u85 Z1157 85),Z2356,Z3866,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
