import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742599 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 3277151) (lf 141838207991812) (lf 141838207991812)) (lf 12684992677) (lf 6241787981) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 1376296) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 14094467220) (lf 2056403)) (node (node (lf 51129237069845) (lf 136354743648356) (lf 51129237069845) (lf 51129237069845)) (lf 35738221977629) (lf 69825498701855) (lf 2089087)) (node (lf 125906229502117) (lf 9371810785588751483038) (lf 108203214755541699262988326) (lf 3522845))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 6376005711) (lf 69826438094895)) (node (node (lf 10403094675) (lf 117658213859356) (lf 10403094675) (lf 10403094675)) (lf 1499191) (lf 991319) (lf 8523800679)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 140202833862815) (lf 1153061709118423230)) (node (lf 10847144907794660253702) (lf 141300197744817) (lf 57731273498665) (lf 3260715))) (node (node (node (lf 10134610055) (lf 3424627) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 1712209) (lf 1974385)) (node (node (lf 12147990677) (lf 136350717116456) (lf 12147990677) (lf 12147990677)) (lf 106115288719541) (lf 68725987057755) (lf 8389615707)) (node (lf 35736342749201) (lf 69823350956091) (lf 141302345474209) (lf 141304224686305)) (node (lf 57727649128485) (lf 125358017388676) (lf 8121032745) (lf 3359035))) (node (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (lf 132503030800529) (lf 123709085556881) (lf 974965)) (node (node (lf 118209782145159) (lf 136352327729216) (lf 118209782145159) (lf 118209782145159)) (lf 12819341499) (lf 16980386013) (lf 14020088513050675347516)) (node (lf 1351717) (lf 140200686117051) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 385069) (lf 663623) (lf 62129722662989) (lf 3195211)))) (node (node (node (node (lf 9798992004) (lf 3473761) (lf 9798992004) (lf 9798992004)) (lf 15906349229) (lf 7315628109) (lf 1135039063399366860)) (node (node (lf 6493974569610265067656) (lf 1753174) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11363716796102272647188) (lf 6376054855) (lf 1728691)) (node (node (lf 51131384602653) (lf 136354877866086) (lf 51131384602653) (lf 51131384602653)) (lf 68723839311901) (lf 69825364418591) (lf 14093884496544365527102)) (node (lf 1026915284316102788) (lf 35738356162593) (lf 128108608413863) (lf 3309861))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 7449731087) (lf 132507192058063)) (node (node (lf 12013723795) (lf 138548935098396) (lf 12013723795) (lf 12013723795)) (lf 11437512780695877238806) (lf 8255152219) (lf 7986798647)) (node (lf 86441664369572614550798350) (lf 139101174472877) (lf 140202699579599) (lf 141304359002353)) (node (lf 127005338443943) (lf 106115557105825) (lf 8121032807) (lf 3375413))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 6510223437) (lf 13577312605488510992464)) (node (node (lf 30238650327059) (lf 117659958689846) (lf 30238650327059) (lf 30238650327059)) (lf 136902151184567) (lf 68725987057693) (lf 17114833147)) (node (lf 53330676293661) (lf 35738356146207) (lf 9445746397716005126304) (lf 141303956250817)) (node (lf 10920940892388331913224) (lf 6912794631) (lf 136905372803303) (lf 3277119))) (node (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1080978823360118928) (lf 1007735)) (node (node (lf 32437673631771) (lf 125358687682646) (lf 32437673631771) (lf 32437673631771)) (lf 16845889723) (lf 139103322218653) (lf 14020088509751603462204)) (node (lf 55528894308389) (lf 106115691307167) (lf 107598678076773038304034852) (lf 3383707)) (node (lf 1532079) (lf 860241) (lf 68726792429645) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3228003) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 15906513101) (lf 1957999)) (node (node (lf 7674638256168252850312) (lf 1966192) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 99517816152213) (lf 103367511432038389123694614) (lf 8121131061)) (node (node (lf 88521223397525) (lf 138555109113976) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 123710025195735) (lf 141304358985951)) (node (lf 30239724216359) (lf 1441187619047702560) (lf 1071984270166999206) (lf 3375401))) (node (node (node (lf 2617434119) (lf 3342703) (lf 2617434119) (lf 2617434119)) (lf 1450033) (lf 14027448463) (lf 132507191861423)) (node (node (lf 29139004465171) (lf 117658348077086) (lf 29139004465171) (lf 29139004465171)) (lf 105015777091735) (lf 16846135515) (lf 141303956185273)) (node (lf 8191075032088930599054) (lf 139100905971869) (lf 9371954918371161129118) (lf 141304358969569)) (node (lf 127005875364007) (lf 9445602264933595480224) (lf 7584161893) (lf 3506485))) (node (node (node (lf 2751537159) (lf 3506553) (lf 2751537159) (lf 2751537159)) (lf 132503030849681) (lf 7584096337) (lf 141303419363565)) (node (node (lf 47832446984199) (lf 131953610063926) (lf 47832446984199) (lf 47832446984199)) (lf 136901614280873) (lf 12839492374438441746460) (lf 17114816699)) (node (lf 106113677910161) (lf 69823216705591) (lf 6913040483) (lf 3162371)) (node (lf 101716168319113) (lf 127007486173319) (lf 132506789388457) (lf 3473729))) (node (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959873587) (lf 1761491) (lf 1007715)) (node (node (lf 102815008792731) (lf 138552827412566) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 139103053652125) (lf 139105067049149)) (node (lf 10773348923201055662084) (lf 140200551866551) (lf 1062977070778040484) (lf 3522835)) (node (lf 4094042157) (lf 745549) (lf 13429788193594314162220) (lf 3359063)))) (node (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 13758931085) (lf 69826572574799)) (node (node (lf 5570207763) (lf 86871887822876) (lf 5570207763) (lf 5570207763)) (lf 846777897163571348) (lf 122060220711062) (lf 8523817079)) (node (lf 6936696433977169445004) (lf 139101174472891) (lf 140202833862871) (lf 140204578693311)) (node (lf 56627600613383) (lf 141300197744829) (lf 1908841) (lf 3522857))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 16040845519) (lf 140203773255855)) (node (node (lf 10537312403) (lf 117659019165736) (lf 10537312403) (lf 10537312403)) (lf 855785096552530070) (lf 14698569883) (lf 16712007864)) (node (lf 1318945) (lf 9298023808194401632412) (lf 6510321697) (lf 141304358772929)) (node (lf 1035923583082487942) (lf 6778626117) (lf 7047258153) (lf 3424567))) (node (node (node (lf 92918464454789) (lf 3375485) (lf 92918464454789) (lf 92918464454789)) (lf 106114751766673) (lf 132506252353743) (lf 8892402629997261095088)) (node (node (lf 118209782145171) (lf 123158187999296) (lf 118209782145171) (lf 118209782145171)) (lf 1116998273120780456) (lf 16980353243) (lf 68727732019293)) (node (lf 123705863938193) (lf 69823216607263) (lf 1876069) (lf 3252619)) (node (lf 8560118009301034123428) (lf 126458200121478) (lf 1117020816129425576) (lf 3408201))) (node (node (node (lf 9961593105863934074886) (lf 126453501706256) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12148170899) (lf 14430134419) (lf 811059)) (node (node (lf 981886983952629915) (lf 138553498501216) (lf 981886983952629915) (lf 981886983952629915)) (lf 33539064504349) (lf 53332690034719) (lf 1153060609606910140)) (node (lf 99517145063557) (lf 140200551833759) (lf 1892455) (lf 3227927)) (node (lf 7315365933) (lf 1794253) (lf 132507057823917) (lf 3178845))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 7315529805) (lf 139104127590573)) (node (node (lf 82208726765350394861289480) (lf 1474612) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 11363464594523139899412) (lf 120960373522580) (lf 2056371)) (node (node (lf 51129237069837) (lf 138553766936676) (lf 51129237069837) (lf 51129237069837)) (lf 68723839311925) (lf 69825364451415) (lf 14093884496544902529118)) (node (lf 125905692565637) (lf 9371806279240076607646) (lf 108203214782563847118569510) (lf 3359007))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 7449747535) (lf 13503521126143398363182)) (node (node (lf 12013707411) (lf 125354795368476) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 991329) (lf 8523800663)) (node (lf 1302559) (lf 106115557138589) (lf 140202699612375) (lf 1153061708313116862)) (node (lf 10847144912193109417990) (lf 141300197744801) (lf 66528037642343) (lf 3309867))) (node (node (node (lf 11208351879) (lf 3539315) (lf 11208351879) (lf 11208351879)) (lf 62125695639569) (lf 6510223439) (lf 62129856946257)) (node (node (lf 12147925125) (lf 105565196386356) (lf 12147925125) (lf 12147925125)) (lf 101717107974313) (lf 68725718605853) (lf 8389615675)) (node (lf 53328528793617) (lf 35738356211759) (lf 1153045214564942032) (lf 141304224686273)) (node (lf 10920940892388331929636) (lf 1630279) (lf 132506789404901) (lf 3440955))) (node (node (node (lf 86321394720901) (lf 3506557) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 132505178579089) (lf 1007733)) (node (node (lf 819742003734659206) (lf 138551351017536) (lf 819742003734659206) (lf 819742003734659206)) (lf 12685107355) (lf 15101304989) (lf 14020088513050675216444)) (node (lf 29140078370853) (lf 106115691372719) (lf 107598678076773038304280612) (lf 3449251)) (node (lf 163831125229612) (lf 581641) (lf 62129722662957) (lf 3244363)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (lf 8707709976289488437388) (lf 100344827939109294114897932) (lf 1080994217999302828)) (node (node (lf 7674566190327676371080) (lf 1835104) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363716799950764670996) (lf 6376054807) (lf 137454121795762)) (node (node (lf 51131384569877) (lf 136355548954736) (lf 51131384569877) (lf 51131384569877)) (lf 33538661785629) (lf 69825364353055) (lf 14093884494345342271550)) (node (lf 1026919682362613892) (lf 35738221944865) (lf 127008828350631) (lf 3211559))) (node (node (node (lf 2617319431) (lf 3342701) (lf 2617319431) (lf 2617319431)) (lf 16040583343) (lf 14027448519) (lf 132507192058031)) (node (node (lf 12013756563) (lf 139648446742556) (lf 12013756563) (lf 12013756563)) (lf 11437512784544503480342) (lf 6376087635) (lf 7986667575)) (node (lf 86441664369572614550765582) (lf 139101174472861) (lf 122609976598687) (lf 141304359002337)) (node (lf 100616656707719) (lf 141300197728417) (lf 66527500754985) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 7583965261) (lf 13577312605488510992432)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 136901614297257) (lf 68725718491165) (lf 16980599003)) (node (lf 53330676293649) (lf 69823350956079) (lf 1153045214564843680) (lf 141303956119745)) (node (lf 101716168335525) (lf 56630687948871) (lf 132506789404841) (lf 3375425))) (node (node (node (lf 112711552868493) (lf 3408255) (lf 112711552868493) (lf 112711552868493)) (lf 3691421747) (lf 1728595) (lf 974947)) (node (node (lf 50029859676187) (lf 126458199326806) (lf 50029859676187) (lf 50029859676187)) (lf 12550824091) (lf 16980353229) (lf 141304224768237)) (node (lf 55528088969221) (lf 140200686117039) (lf 130307766132933) (lf 3522823)) (node (lf 12483674284) (lf 663561) (lf 68726792429613) (lf 3391821)))) (node (node (node (node (lf 9463472261) (lf 3375461) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 14027432077) (lf 69826572574823)) (node (node (lf 7674638256168252833928) (lf 2031736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103916265447573) (lf 122060220809414) (lf 8389566565)) (node (node (lf 88521223348365) (lf 139654620758136) (lf 88521223348365) (lf 88521223348365)) (lf 95507501207548606221221916) (lf 140202833862875) (lf 141304358756543)) (node (lf 56628003282983) (lf 1441187619047604256) (lf 1044962122311188646) (lf 3408169))) (node (node (node (lf 4764917767) (lf 3375473) (lf 4764917767) (lf 4764917767)) (lf 35737416622121) (lf 14966972615) (lf 140203773452495)) (node (node (lf 29139004465157) (lf 123155906297886) (lf 29139004465157) (lf 29139004465157)) (lf 101717107859607) (lf 14832853147) (lf 17181909224)) (node (lf 8191210140627843104918) (lf 139100905906333) (lf 9371950412022486253726) (lf 141304358969537)) (node (lf 127005338427527) (lf 9445602264933327044768) (lf 62129454227497) (lf 3522869))) (node (node (node (lf 2751537157) (lf 3539321) (lf 2751537157) (lf 2751537157)) (lf 106114751766697) (lf 6510223377) (lf 132507057856689)) (node (node (lf 10256777031044682629126) (lf 136351656640566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 136902151184553) (lf 15101305051) (lf 16846119099)) (node (lf 123705863954577) (lf 69823216705567) (lf 194620404039779) (lf 3187075)) (node (lf 128105521225897) (lf 127008023044231) (lf 136904835899561) (lf 3506497))) (node (node (node (lf 918828892453707908) (lf 3539327) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691405331) (lf 1794259) (lf 1007699)) (node (node (lf 120407194837147) (lf 125359358771296) (lf 120407194837147) (lf 120407194837147)) (lf 35738222026805) (lf 9298167940976811278492) (lf 141304224653533)) (node (lf 99517413531813) (lf 140200551866527) (lf 1044961022799544484) (lf 3178773)) (node (lf 7315267629) (lf 745551) (lf 13429788191944442740780) (lf 3473751)))) (node (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 7449468943) (lf 15906611405) (lf 69826572574767)) (node (node (lf 5570224147) (lf 98966515908636) (lf 5570224147) (lf 5570224147)) (lf 828761849185206420) (lf 999917328870719638) (lf 8121147495)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 123710025162911) (lf 140203773386943)) (node (lf 56628540203047) (lf 106115691389105) (lf 62129454243941) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (lf 62125695672361) (lf 14966972559) (lf 1080995317645164718)) (node (node (lf 12147925139) (lf 125355600674856) (lf 12147925139) (lf 12147925139)) (lf 828762948696850582) (lf 16846119067) (lf 140754200363192)) (node (lf 18144022470673) (lf 9298010295745849426076) (lf 12986944728738600452128) (lf 141304224751857)) (node (lf 1035927981531652230) (lf 15369609413) (lf 8121098345) (lf 3473719))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (lf 132504104607917) (lf 123709085573265) (lf 9445818464107209818288)) (node (node (lf 100615985488007) (lf 125357211287616) (lf 100615985488007) (lf 100615985488007)) (lf 1531963) (lf 14832853149) (lf 68727329366109)) (node (lf 123708011454621) (lf 96114251522628260181950494) (lf 59930162520101) (lf 3293443)) (node (lf 8560081976655523119240) (lf 5436399685) (lf 1117024664621449384) (lf 3424585))) (node (node (node (lf 87420906365063) (lf 131951059927056) (lf 87420906365063) (lf 87420906365063)) (lf 12550856883) (lf 14161584277) (lf 679987)) (node (node (lf 981886983952621714) (lf 139653010145376) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723570860085) (lf 69825498701911) (lf 1153060609606779068)) (node (lf 125906229469349) (lf 140200551768223) (lf 61029808136231) (lf 3162395)) (node (lf 11879686309) (lf 1794255) (lf 139104396091597) (lf 3293533))))) (node (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 6241755205) (lf 130307497500845)) (node (node (lf 97316511015049) (lf 1490998) (lf 97316511015049) (lf 97316511015049)) (lf 11363716799950764785700) (lf 14765555860) (lf 1859795)) (node (node (lf 51131384569883) (lf 139653278580836) (lf 51131384569883) (lf 51131384569883)) (lf 35738221912093) (lf 69825364451359) (lf 14093884496544902529086)) (node (lf 125906229436549) (lf 1581121) (lf 128108608643271) (lf 3522847))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 6375989319) (lf 13503584177088541343790)) (node (node (lf 14161191059) (lf 126454307012636) (lf 14161191059) (lf 14161191059)) (lf 11437512784544503578662) (lf 6376104027) (lf 8523800631)) (node (lf 86440483642843358226989070) (lf 139101174472885) (lf 122610245099679) (lf 1148555359906676926)) (node (lf 100617059377319) (lf 106115557171377) (lf 7584161895) (lf 3326251))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 62126769446929) (lf 7583965263) (lf 62129856946225)) (node (node (lf 810733704834072708) (lf 136351522422836) (lf 810733704834072708) (lf 810733704834072708)) (lf 136901614297269) (lf 68725987057741) (lf 8523833435)) (node (lf 53330676293663) (lf 35738356211743) (lf 1013431976714698912) (lf 141304224555201)) (node (lf 10920940888539839889416) (lf 6912860231) (lf 136904835916005) (lf 3522875))) (node (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (lf 8855301943827497320616) (lf 132506252353681) (lf 958563)) (node (node (lf 963857191810515078) (lf 139650862661696) (lf 963857191810515078) (lf 963857191810515078)) (lf 16845873339) (lf 139103322218701) (lf 14020088513050138345532)) (node (lf 55528357437477) (lf 106115691372703) (lf 107598678058756990325784612) (lf 3514795)) (node (lf 1433773) (lf 663621) (lf 68727060930637) (lf 3260747)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (lf 1433647) (lf 14027432133) (lf 1135039063399170220)) (node (node (lf 7674638247921714299016) (lf 1867876) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103916265447603) (lf 5839052823) (lf 8389599349)) (node (node (lf 85837127663781805736280084) (lf 138554572243056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 115457101795695841518534718)) (node (lf 1026919682631049348) (lf 11806208975238779502624) (lf 131407143297191) (lf 3227943))) (node (node (node (lf 1543626759) (lf 3211631) (lf 1543626759) (lf 1543626759)) (lf 16040452239) (lf 14966989007) (lf 140203907735759)) (node (node (lf 7748434236364146507923) (lf 100066161770526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 93696104730988573316399126) (lf 14967087323) (lf 2039929)) (node (lf 105014166282391) (lf 103915996946589) (lf 140202699579551) (lf 141304359002305)) (node (lf 127005875314855) (lf 9445602264933595545776) (lf 7047274537) (lf 3424565))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (lf 106114751783057) (lf 5436448785) (lf 13577312605488242360368)) (node (node (lf 30238650327047) (lf 125356540198966) (lf 30238650327047) (lf 30238650327047)) (lf 106115288703145) (lf 12839366271999406604316) (lf 16980598971)) (node (lf 88521357631633) (lf 69823350956063) (lf 1153045214430625952) (lf 141303419248833)) (node (lf 101716705222823) (lf 127008023109831) (lf 136904835915945) (lf 3408193))) (node (node (node (lf 112710479093893) (lf 3441023) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 6107586579) (lf 974931)) (node (node (lf 10404369013426366930962) (lf 131955757547606) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16845856923) (lf 14832738461) (lf 141304224768221)) (node (lf 55528894341157) (lf 140200686117023) (lf 128108474179749) (lf 3244303)) (node (lf 1417261) (lf 12101532530699875680264) (lf 68726792233005) (lf 3227987)))) (node (node (node (node (lf 10000343173) (lf 3391845) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 14832738501) (lf 62129856897103)) (node (node (lf 1543675923) (lf 2064508) (lf 1543675923) (lf 1543675923)) (lf 101716973625493) (lf 122060220809366) (lf 8389566517)) (node (node (lf 103914654638229) (lf 139654889193596) (lf 103914654638229) (lf 103914654638229)) (lf 106115557187765) (lf 123710025195679) (lf 140204578824415)) (node (lf 30239321546759) (lf 1441187618913386528) (lf 1071984270166769830) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (lf 62125695688745) (lf 16040714439) (lf 140203773452463)) (node (node (lf 1243008891726479364) (lf 138549069316126) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 105015642742935) (lf 16846151899) (lf 140754200363192)) (node (lf 8191210140627843104910) (lf 7084401006900703232156) (lf 1843297) (lf 141304358904033)) (node (lf 127005875298439) (lf 9445602263833815416992) (lf 8121032805) (lf 3359031))) (node (node (node (lf 2751602697) (lf 3187075) (lf 2751602697) (lf 2751602697)) (lf 97318390276241) (lf 7583965201) (lf 9445818464107210014928)) (node (node (lf 100615985488019) (lf 138550679928886) (lf 100615985488019) (lf 100615985488019)) (lf 864792845495992488) (lf 139103322218715) (lf 1144052860663316666)) (node (lf 123708011454623) (lf 69823216672815) (lf 15504023779) (lf 3195139)) (node (lf 128105521160329) (lf 117661570228358) (lf 136905372803241) (lf 3522881))) (node (node (node (lf 17043571204103) (lf 1179664) (lf 17043571204103) (lf 17043571204103)) (lf 12282405043) (lf 1728659) (lf 1007667)) (node (node (lf 120409073885339) (lf 126458870415456) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026781) (lf 1826911) (lf 141304224522429)) (node (lf 95119098552453) (lf 105015642808479) (lf 1062975421309026468) (lf 3293461)) (node (lf 4094009381) (lf 181425459019852) (lf 139104396091621) (lf 3490135)))) (node (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 8707854109071898083468) (lf 69826438291535)) (node (node (lf 82814444134824463330082835) (lf 100066027552796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 846776247694688404) (lf 794711) (lf 8121147479)) (node (lf 8117414157133615939732) (lf 139100906021045) (lf 140202833862863) (lf 1153061709118554334)) (node (lf 56628540137479) (lf 106115691389089) (lf 66527500755045) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3539313) (lf 11208302727) (lf 11208302727)) (lf 62126769446957) (lf 16040714383) (lf 1144046262788145326)) (node (node (lf 99516339626117) (lf 126455112319016) (lf 99516339626117) (lf 99516339626117)) (lf 855785096552431766) (lf 9224371956933029675162) (lf 2056315)) (node (lf 35736342749213) (lf 1564735) (lf 123710025212065) (lf 141304224751841)) (node (lf 1384489) (lf 13758931077) (lf 66528037642281) (lf 3506487))) (node (node (node (lf 92368171745412) (lf 3416479) (lf 92368171745412) (lf 92368171745412)) (lf 132503030833297) (lf 132505178595473) (lf 9445818464106941382832)) (node (node (lf 118208171532423) (lf 126456722931776) (lf 118208171532423) (lf 118208171532423)) (lf 4228358203) (lf 139103053766813) (lf 68726792364093)) (node (lf 123708011454609) (lf 106115691405495) (lf 59930430971941) (lf 3326211)) (node (lf 8560118009301034123400) (lf 581701) (lf 1941613) (lf 3490121))) (node (node (node (lf 96217938927759) (lf 1277980) (lf 96217938927759) (lf 96217938927759)) (lf 12282388627) (lf 14765670596) (lf 111830139851395718072385586)) (node (node (lf 1286173) (lf 126459138850916) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 69825498701903) (lf 1139548160517701820)) (node (lf 125905424130181) (lf 7084410014100092207262) (lf 108203214782563847118798918) (lf 3244315)) (node (lf 12685025453) (lf 14631420108) (lf 139104396091565) (lf 3342685))))) (node (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 7315497029) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 1572928) (lf 114910844559501) (lf 114910844559501)) (lf 11363716799950764785684) (lf 1761367) (lf 1859763)) (node (node (lf 51129505521685) (lf 131956831289446) (lf 51129505521685) (lf 51129505521685)) (lf 68723839311917) (lf 69825364418639) (lf 14093884496544902398014)) (node (lf 810742502202318980) (lf 35738356260913) (lf 131407277777095) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 7449862223) (lf 140203907735783)) (node (node (lf 10403111059) (lf 131951865233436) (lf 10403111059) (lf 10403111059)) (lf 11437512784544503578646) (lf 6241869907) (lf 7986798679)) (node (lf 86441664369572614550798358) (lf 106115557073053) (lf 140202699612319) (lf 141304359002361)) (node (lf 96218610196615) (lf 106115557171361) (lf 62129454243881) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 91882494649641645491191824) (lf 62128917192783) (lf 62129856913457)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 106115288719529) (lf 53332555702301) (lf 8523833403)) (node (lf 35736342732817) (lf 69823350956087) (lf 1153045214564941984) (lf 141303956250849)) (node (lf 10920940892388331929608) (lf 6912925767) (lf 128108608659625) (lf 3178813))) (node (node (node (lf 95118293082253) (lf 3359103) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 1080987069898670284) (lf 958515)) (node (node (lf 17044376608787) (lf 123159664394326) (lf 17044376608787) (lf 17044376608787)) (lf 12819325083) (lf 123709890863261) (lf 114852565098911132447113276)) (node (lf 29139809902597) (lf 140200686117047) (lf 107598678076771388835266596) (lf 3547567)) (node (lf 1532077) (lf 565257) (lf 68727060930605) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 14832771277) (lf 1135037413527748780)) (node (node (lf 7674638256168252850316) (lf 1884262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101716973740181) (lf 52232641470487) (lf 8121131109)) (node (node (lf 85837127663781805736230924) (lf 139654083887216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 105785658228184424664121374) (lf 141304358985967)) (node (lf 1368103) (lf 1441187619047702576) (lf 1071984270166999238) (lf 3309863))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (lf 8781505959783715618958) (lf 16040730831) (lf 140203907735727)) (node (node (lf 1220629) (lf 105563719991326) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 14832853203) (lf 1693419988264583272)) (node (lf 122606352326799) (lf 139100905971885) (lf 140202699514015) (lf 141304358969585)) (node (lf 100617059360903) (lf 9445602264933595545760) (lf 66528037642341) (lf 3473717))) (node (node (node (lf 1140924423) (lf 3473785) (lf 1140924423) (lf 1140924423)) (lf 132504104607919) (lf 62128917192781) (lf 13577312604388730732592)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 136902151184565) (lf 12839492374438441861148) (lf 17114816731)) (node (lf 123705863954589) (lf 34638576148511) (lf 1859683) (lf 9482770506746634698944)) (node (lf 101716168335497) (lf 118211393151111) (lf 136905372803301) (lf 3440961))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (lf 3557187603) (lf 1522266157846519826) (lf 974899)) (node (node (lf 87421711769747) (lf 136353804124246) (lf 87421711769747) (lf 87421711769747)) (lf 9224227824150620029082) (lf 16980353181) (lf 139105067180253)) (node (lf 55528894275589) (lf 105015911309471) (lf 1062977070778040516) (lf 3522833)) (node (lf 3288703013) (lf 647245) (lf 13429734148748914294828) (lf 3277139)))) (node (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 15906480325) (lf 62129856897071)) (node (node (lf 1812111379) (lf 2080894) (lf 1812111379) (lf 1812111379)) (lf 846777897163571364) (lf 118211594469526) (lf 7852564533)) (node (lf 121506840682637) (lf 106115557187741) (lf 123710025162959) (lf 140204578824383)) (node (lf 56628540153895) (lf 106115691421857) (lf 1071983720075411622) (lf 3457321))) (node (node (node (lf 79187223900077411688054791) (lf 3441009) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62126769446959) (lf 13893165199) (lf 131407143362735)) (node (node (lf 99516339626131) (lf 105564391079976) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530086) (lf 14967070875) (lf 17181909176)) (node (lf 8191210140627843072142) (lf 9298023808194401697964) (lf 53332690051105) (lf 141304358904001)) (node (lf 819750800968704134) (lf 1613893) (lf 66527500738601) (lf 3408183))) (node (node (node (lf 92918464454791) (lf 3219847) (lf 92918464454791) (lf 92918464454791)) (lf 132503030833321) (lf 62128917192721) (lf 9445818464107210014896)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (lf 1116998273120780468) (lf 123709890977949) (lf 2072701)) (node (lf 106113677893777) (lf 69823216672799) (lf 15436906723) (lf 3227907)) (node (lf 6789194545579406164104) (lf 126457663250566) (lf 1080992019110461608) (lf 3547567))) (node (node (node (lf 25840603766799) (lf 117657408552976) (lf 25840603766799) (lf 25840603766799)) (lf 12550840499) (lf 14698602707) (lf 811091)) (node (node (lf 837756402579759250) (lf 131956428636256) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 69825498701915) (lf 1153060609606910172)) (node (lf 125905692598437) (lf 140200551833775) (lf 1062977070777794724) (lf 3211543)) (node (lf 7315234853) (lf 1695949) (lf 132507057823949) (lf 3539287)))) (node (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 1695823) (lf 69826438291503)) (node (node (lf 10134659219) (lf 105563585773596) (lf 10134659219) (lf 10134659219)) (lf 846777897163456660) (lf 8120967255) (lf 8121147447)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 123710025097375) (lf 1153061709118554302)) (node (lf 10846928735012546469894) (lf 106115691323553) (lf 7047274597) (lf 3244331))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (lf 35737416572945) (lf 8781650092566125265038) (lf 1144045712428351662)) (node (node (lf 10537312389) (lf 131952670539816) (lf 10537312389) (lf 10537312389)) (lf 855784546461073558) (lf 1810525) (lf 8523849851)) (node (lf 53328528793629) (lf 35738356244535) (lf 141302345474257) (lf 141304224751809)) (node (lf 26940786663461) (lf 15369543813) (lf 7584161833) (lf 3522871))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (lf 132504104607913) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 118209782210711) (lf 131954281152576) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 15101305037) (lf 14020088513050675347548)) (node (lf 864779649745649808) (lf 106115691405471) (lf 59930162274341) (lf 3350935)) (node (lf 8560118009301034107016) (lf 4765294601) (lf 68727060930661) (lf 3162443))) (node (node (node (lf 113810124972175) (lf 1294366) (lf 113810124972175) (lf 113810124972175)) (lf 837769598330101906) (lf 14765670548) (lf 2056419)) (node (node (lf 18143888236565) (lf 131956697071716) (lf 18143888236565) (lf 18143888236565)) (lf 35738221977645) (lf 53332689936415) (lf 1153060608667254972)) (node (lf 99517413499013) (lf 9371810785588751548590) (lf 108203214782563847118798886) (lf 3490077)) (node (lf 15906250925) (lf 1679437) (lf 132507057627309) (lf 3211615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245e09e83450721 0x2f40bf832d053d 0x246e13a82b89233 0x247605e8179053d) (w 0xd5c48fc6bf0e0d 0x80c08c49218d4a 0xdac0f549238402 0x19cc383492586c2)) (q (w 0x217440a466d8cda 0x1c240ac8350ce7 0x14a424949278832 0x1fc643487f09253) (w 0x24ae2c086790551 0x2482496c8690f69 0x217442d492f8a02 0x24ce34385909263))) (q (q (w 0x1c7249ac6130e09 0x8c1e049378d02 0x1bdc23e847f0bea 0x3da49cc4730d96) (w 0x3ea050c1110142 0x44608d812105c6 0x24ee3838675054d 0x8c49ec0b90011)) (q (w 0x11fa49fc47d08fe 0x250e37b89418d02 0x33c4a2c26b054d 0x252636486f6928f) (w 0x21644a5c86910cd 0x253e4988834929b 0x25224a8c6490dbe 0xda40f549538e4e)))) (q (q (q (w 0x15442be435f86be 0x219c434884686d3 0x1b2439686fa92ab 0x1996332857c92af) (w 0x238a4acc85d0f99 0x23924adc7330e4e 0x256e4ad89150e7e 0x1bea4aec8570fc1)) (q (w 0x20fc33e495f8d92 0x1ce42a3483f8ed2 0x1aca4b0c1550a42 0x21343d649638e4e) (w 0x259e1bc82b892cb 0x22dc47085d311b5 0x22041638886916f 0x20344054969910a))) (q (q (w 0x1eaa4b5c7d31017 0x202c29d496d92b2 0x224a438c87112df 0x25c6440888705a6) (w 0x1c1a4b9c6c90df1 0x21a43e54975868e 0x25e649687ca92ef 0x7aa3bbc77701a5)) (q (w 0x1ed4152497b84a6 0x25fe135828892fb 0xa0e14586670505 0x14ea145c8691065) (w 0x17d437f498189ea 0x1d963b2877e9307 0x1f9a3bfc8150c9d 0x78c1fa87a31006))))) (q (q (q (q (w 0x261e0d582ba930b 0x2ec4c4c2790531 0x263605d80089317 0x1bea4c7c173053d) (w 0x1d7c3d24991864a 0x217442447a583c6 0x11c423f49938f56 0x265e1b68136932b)) (q (w 0x15924ccc27d0571 0xcc437d499b8cf2 0x267e36681ea933b 0x11fa3bcc8450ef1) (w 0x13b41fe49a189de 0x1eaa4d2c4db1347 0x17ec37f49a790ba 0x16bc44649a989e2))) (q (q (w 0xcc414c49ab9122 0x26be1b881ea935b 0xe4c4bbc97710cd 0x26ce4b683949363) (w 0x22324dac7270d69 0x1a2424b45678ace 0x26e62ee86fe936f 0x1f3c4ddc84d1095)) (q (w 0xe4c4dfc6af137b 0x270e434881c9383 0x1b1438349c59026 0x272634482ba938f) (w 0x78a4e5c4e50a85 0xa2c43347a38f46 0x26724e6c7050517 0x10541fe49cf89d2)))) (q (q (q (w 0x10cc4e9c4ad13a3 0x265a4eac54b0a9a 0x24d24cbc1550a42 0x26b24ebc6a112ee) (w 0x25e41c849ad84ea 0x25964b2885e93b3 0x217a49fc9a5127d 0x259437149db909a)) (q (w 0x26324eec28312cb 0x26cc141498d8186 0x1b8a4d9c1690482 0x12c427949df897e) (w 0x120423f893f077a 0x278e238849493c3 0x274e24089d308fd 0x7a425a87110da9))) (q (q (w 0x274c147868a93cb 0x25e4151428f93ca 0x21624f3c345122e 0x1b8c15189e9925a) (w 0x223435f83470d26 0x120439283bf112e 0x35c00480c313c2 0x132406389e710fe)) (q (w 0xa3c43e84950612 0xb5444a8471127e 0xa3e15083850a6a 0x21641c885390dc5) (w 0xa943da88690f96 0x279e35f83470d4a 0xa92147c1bd051d 0xd1c35286e313d2)))))) (q (q (q (q (q (w 0x1cbc44849e98d7e 0xe541a38241112e 0x1d843da87cd0556 0x1b8c42c885b0ed2) (w 0x21f40a483090992 0x279424a80c7112a 0x19d4238893f0d16 0xa3c13486670cde)) (q (w 0x63c15081b7044a 0x2212147c1bd0096 0x27ae44189e5858a 0x5a432c85f71119) (w 0x14ec14182310882 0x1f3440387ad072a 0x216c42f87610ec6 0x1b8c057874f07fa))) (q (q (w 0x274c38884b50d7a 0x1a2c0a484c909ea 0xacc157887d092a 0x221449f86950606) (w 0xe1429a8471112a 0xa3e025828f13d6 0x19d424a84f512e9 0x219c15582a5018e)) (q (w 0xe4c3e587690f6a 0x2232433c3470d4a 0xff423e89b30776 0x274c25a86ed015e) (w 0xacc15784950d16 0x219c4f588850602 0x11c449f887d0292 0x1cec44b88910482)))) (q (q (q (w 0x12c0c7828f0e4e 0x1bb61a382a4851f 0x1252147c28f0d71 0xa1c06380af13a6) (w 0x1d8c3da87ad0552 0x1b8c42c885f0ed2 0x1a9443e84c9061e 0x24fc34a86bf04d6)) (q (w 0x22544418885112e 0xb3c16487330e7e 0xa3c23886b9110e 0x22241e6804b031e) (w 0xa3e2c4858d0b16 0x1a941a389d90549 0x177c2b8888c8f6b 0x278400448678bba))) (q (q (w 0x2bc24a872501ae 0xa1c19e887f09ea 0x1eb41c889170a76 0x1d843b187cd100e) (w 0x219c374885b10be 0x224434a84c908a2 0x225c393872f112a 0x524180826b0f6a)) (q (w 0x72c43e88851106 0x220449f81ad05a2 0x25c4238818f0a6a 0xf3402586ad0d72) (w 0x16242c6858b1112 0x256442d428f851e 0x1aca3b1c3910b17 0x1e4a147c589051e))))) (q (q (q (q (w 0x1f3a3d6c7ab10ba 0x279a433c795109a 0x1a2a49fc3030d2a 0x259414249598da6) (w 0xa3e24e828e92cb 0x20b24e9c14510fd 0x188c4f0c3f512ba 0x27b60b081c293cf)) (q (w 0x1c723edc84d0fb5 0x21343dc49ef8d92 0x1c1c15287b990da 0x27ce02a887493e3) (w 0x43cf88450ead 0x15cc102860c93eb 0xcbc0f549f78ade 0x1e56426879493f3))) (q (q (w 0x1b8a18ec31d13f1 0x27da4fcc76110b6 0x9ac14249f7877e 0x27f6338856293f7) (w 0xa924ffc2750535 0x1a40454a0184d6 0x28163528a009407 0xc7e18f833303d5)) (q (w 0x4dc09882e706fd 0xdfe3af875c85cf 0x7aa3aec2790159 0xa6c14c836f0402) (w 0x223afc2751236 0xa64503c0bd016e 0x220c4f5887d04ea 0xa8417883030612)))) (q (q (q (w 0x1fd640687f49413 0x70a4c4c0b71311 0x2812505c5b302d2 0x27ac48d4a05868e) (w 0x1a2a506c8851106 0x1afc3714a0f8d96 0x23342ef88d09423 0x28563b186e29427)) (q (w 0xa1c50bc96d0721 0x10ac2ff83fc9433 0x195250dc65d0cae 0x251a32ac65d03fe) (w 0x7340db49478d56 0x1b440f541cd843a 0x287e2c586e0943b 0x28861818695072a))) (q (q (w 0x1f72511c5e70dc1 0x191437047dd901a 0x1d643ab8000901b 0x1d663b4897c8eaf) (w 0x1da6112821d0759 0x195c32e84110c1d 0x2896078813292fb 0x1b7a4acc47712b1)) (q (w 0x9d414b4407880e 0x1e663b38798944f 0x7aa514c7670f7d 0x1d9c3d94a2b8352) (w 0x27d64fa81e2945b 0x289a517c5dd0dbd 0xb144ff4a318302 0x1e7e3cf81e29467))))))) (q (q (q (q (q (q (w 0x158251ac6790549 0x16e447f4a378ce2 0x1f8e3f183f491ff 0x7aa51cc31503d5) (w 0x20e218dc32d0636 0x202640488399076 0x2436393872f1219 0x243448a873b121d)) (q (w 0x282e1208a0a921b 0x20f251dc6730f25 0x1d9e3ea864f0ece 0xa6251ec0210531) (w 0x1a943764a3f8402 0x2ae055827e8ddb 0x24a13fc2c5144d 0xb1448d4a4188ce))) (q (q (w 0x291630185709487 0x2523c6750e0d 0x1e5a3a8c7530ea2 0xd1415547539076) (w 0x1b2438f47978d56 0xaac33782a29493 0xaae10483348547 0x11fa525c26b0551)) (q (w 0x15ca526c0af097e 0x199c50a4a4f877e 0x199e35f87b5068e 0x4724ecc9d91401) (w 0x19c0474a5181de 0x295633a86e294a7 0x1eac42d8a57850e 0x21543bd47618ec2)))) (q (q (q (w 0x1eae1df84848ef7 0x216e23a827d0d15 0x296605c80ef0159 0x1a5443187b114ad) (w 0x295e43487908f63 0x1b7a50bca170509 0xbac3454a5b8bbe 0xc3437042ed85da)) (q (w 0x25743ff4a5d8bce 0xb8c19b495d87ea 0x297e11f8394866f 0xce251cc3211471) (w 0xa2c3254a618402 0x186c11a8a638e06 0xe4c4bc82a294cb 0x29a62c486b294cf))) (q (q (w 0x1212535c51b13c5 0x11c42404a6d876e 0x29c6398888a94df 0x225c398828f1115) (w 0x19ac2b04a6994d2 0x14241a6870694e7 0x29de33c856294eb 0x1ecc40b8a798512)) (q (w 0x219442f87d7109a 0x27364e6864a8f67 0xecc1d7824d1471 0x29f6309870294f7) (w 0x3ae07480eb1309 0x1c0c53fc28b0c99 0x2a0e426886c9503 0xe02542c74b0d6d))))) (q (q (q (q (w 0x164a543c1e503ce 0x392544c5c50aaa 0x482545c0050006 0x18d40f54a8d80ce) (w 0x2a464ed8816951f 0x145c2494a938dc2 0x9d451e827e952b 0x36423c8496947b)) (q (w 0x2a662388496952f 0x7aa54dc0d90011 0x1c8218bc317064e 0x12c15d43278a42) (w 0x10d431e4a9d8092 0x187430f8984953f 0x2a8e2aa85909543 0x2084325884d106d))) (q (q (w 0xd542818984906f 0x108420185e706a2 0x193432587050e06 0x21a4426883310da) (w 0x65c2c1881d1042 0x2a9630986a10d7e 0x15fa553c6770921 0x184c2ef8837906e)) (q (w 0x14244904aa98aa2 0xab433d84909557 0xab233dc7bb0fe6 0x21b43dd870d0cea) (w 0x2084411884d1076 0x2ab640a864a8e1b 0xc5a557c24f0765 0x2ac61d983b506c6)))) (q (q (q (w 0x19ea559c6710af9 0x19ee1ab80cf0a12 0x1f5c33c87bf0559 0x2aac38688730afe) (w 0xab61ab80cf0a12 0x2082386c84d102d 0x1afc54047bf9506 0xed412d835e902f)) (q (w 0x20ec4114a81875e 0x2a0e22c854a9047 0x152a55ac51b0a95 0x151a55bc4590a2e) (w 0x207255cc51109ae 0x177c370481d94ae 0x125c2c482ba94af 0x206641d88189577))) (q (q (w 0x298241dc5c50d71 0x298614d829905c2 0x28e41af821d0765 0x9641af4abd8642) (w 0x8ba55fc3af076a 0x2af41af824d00fa 0x8be55f83211472 0x212a55ec1b1056d)) (q (w 0x276e371884b93b6 0xbba560c35d03d5 0x138437f4ac381e2 0x5400b829e958b) (w 0x2b2601f8592958f 0x193a565c613102d 0x1c7a566c6df129e 0x2b462cb8acf8cfe)))))) (q (q (q (q (q (w 0x2569c6870535 0x17c075437f86fe 0x17e09d810d021e 0x1262566c6bf1599) (w 0xcf41d74ad58a32 0x6d415d4ad785e2 0xab630982ac95b3 0x4da56dc3c70b05)) (q (w 0xb841c04add80fa 0x26be1bb89ae95bf 0xa6a570c1e90671 0x8a415b4ae3830a) (w 0x246c11282ba95cb 0x1b340f58ae784ea 0x2bae2a8857e95d3 0x2b7e48d8ae715bd))) (q (q (w 0x125251fca3f0535 0xcf415e4aed8a32 0x184c3254aef831e 0x90411f887a95e3) (w 0x1f563eb87d495e7 0x48257ac4550c9d 0x15442c04af7803a 0x1af437e4af9878e)) (q (w 0x2b9c3af8ade95f7 0x2be257ec2750532 0x90c4484af98d4e 0x10c0444aff90ea) (w 0xd7c1d94b01807a 0x1aac156435f82aa 0x2c0e02382b6855b 0x21d2410c84d1041)))) (q (q (q (w 0x138423f4b0588aa 0x2c2627a8546960f 0x2c2e194831903d5 0xcee0f281e90675) (w 0x15c2586c5550b1d 0x1f5c3c24b0f83fe 0x2c462b586f68f0b 0x29d2589c6bf0e09)) (q (w 0x18bc50e4a758d7e 0x26c258ac7230e42 0xed24d8ca75069a 0x1c8258bc32104b6) (w 0x2c6650e81eb06e6 0x62258dc509123d 0x249a58ec01d0406 0xbac0554927803e))) (q (q (w 0xbae348897e8157 0x2a124bfc2c51479 0x167c57c4a3d859e 0x2c7e350893495f3) (w 0x25d2590c6990e0d 0x33c3cb49758d4a 0x29d63518a748f2f 0x2c6a33dc6a50cf5)) (q (w 0x1a5c3d94b1b8d46 0x2afe0a88abe8f67 0x27c2554c59b1551 0x1a8c4d849f18d4a) (w 0x8be0a8822e9363 0x2a923afcae70ebd 0x1d6c0004aa58b4e 0x63aa80008eb7))))) (q (q (q (q (w 0x27201bc76b006d 0x1e6c0f1409d8ee2 0x1dae3ce81e28eab 0xb7a0f1c7a103c5) (w 0x1f0c16f47718f82 0xb7e3e282de8f37 0xfd23cec7df07e9 0x1f941fa47a18fc2)) (q (w 0x1f0e3f383f48f83 0x102a1fac7e907e9 0x1fb4237440b8fd6 0x11be3f7846e8f8b) (w 0x19f22a9c8110aa5 0x210c33e47df9082 0x1e0e43487828cfb 0x102a3b8c8690ee1))) (q (q (w 0x21343ef440b90ba 0x1e063eb87808fbf 0xda3b7c7d70edd 0x1f5c04e40378fae) (w 0xb7e3eb82de813b 0x1e723aac8550ea9 0x215c000479d90aa 0x1dae42b876a8003)) (q (w 0x1e1a3d0c8570f41 0x21143c64787908a 0x1f1642287c48f1b 0x78a2a9c8450aa5) (w 0x20bc3e041e3905e 0x1dd640187748f83 0x1d6a3ebc8030ff5 0x200c3e1475b9006)))) (q (q (q (w 0x1f863508aa88f87 0x29e23f2c3f91271 0x17742ba47e782d2 0x120425f86850dd2) (w 0x26fc1ca47e9890a 0x1fb60b485688fd7 0x1fbe0b4899b0509 0x22a23fdc34d1381)) (q (w 0x27d2401c3010606 0x59c408c26f04da 0x622417c283050e 0x210614d8a3f002e) (w 0x1a5c4d386730fdd 0x1c3453b82848fdf 0x1b84432885f145a 0x1a540b485b30bbe))) (q (q (w 0xd1406782a69087 0x21363498a56908b 0xff242ac1ad0b25 0x1bea42bc5130a3a) (w 0x21a6305885d8412 0x11fc24284170d02 0x1b7a454c4e11286 0x24c4093884d020a)) (q (w 0x2aac439886b0f0a 0x177c35f850906ae 0x24e61ab8946820b 0x1b4451f83390531) (w 0x264c14343398d06 0xae24a3c26b0d5e 0x26f41c84993935e 0x26f61a6899b8d5e)))))))) (q (q (q (q (q (q (q (w 0x270612285df15e9 0x27bc390822b06f9 0x1134205437d8d92 0x17a426583b900c2) (w 0x11364df89168817 0x226a4dfc1790535 0x1bda44dc3030612 0x11642a1486990d2)) (q (w 0x21a253bc51d14af 0x41253cc47d082e 0x6b42c841058d26 0x2aa62e885550c4e) (w 0x19c43d788190ac5 0x1a5c2d98843050a 0x2b02555c5df02d2 0xed41d7824d04b2))) (q (q (w 0x2bd61b183b29583 0x2c8e5608b0b049a 0x120a592c4ef0df5 0x19d45554b27876e) (w 0x2c0415d48439086 0x2ca601082969557 0x1f4441c84510c9d 0x9042ef85b3072a)) (q (w 0xa7c58e81209657 0x158c33886de965b 0x2cbe34986731262 0x267a598c2050c15) (w 0x7fe37f86fb03fe 0x267e0c9819913e9 0x622599c6c90e41 0xa5c14c8021040a)))) (q (q (q (w 0x2cd637f86fb0d06 0x93612c824d03d5 0x154430981970afd 0x271e27b89c684b3) (w 0x125a59bc5e10c91 0x65c5754b398d02 0x2b0e13b8ac29677 0x2b259ec2410729)) (q (w 0x3bc13c847901ae 0x20a42f940ad816e 0x9cc15340b78f86 0x2cfe1b282b88be7) (w 0x2d0613a82c101be 0x2d0e2de85b31201 0x1bea5a2c2c1144d 0x7ec0c44b478d9a))) (q (q (w 0x1ce20c80729693 0x1c2a5a5c1970b01 0x9625a6c3570a02 0x30423f42598d4a) (w 0x1bea5a8c4ef169f 0x30c23f4b538836 0x2d5e33a82a496ab 0x15f25acc1950551)) (q (w 0x2225adc5510c26 0xae25aec07b00ce 0xd4c3834b5f8582 0x28a44a5893a96c3) (w 0x1582402c80f100a 0x1afc426480f8bbe 0xc4e3e383129277 0xec23e3c0af08fd))))) (q (q (q (q (w 0x7c1e04b63867a 0x30409084830832 0x2d9e2388b4e96cb 0x225b4c6c30dc5) (w 0x2a6a5b5c0d701ba 0x84c3824a9b81c2 0x9d416c4b6d8422 0x17c25b7c29f053a)) (q (w 0x2db22f8c79d104e 0x2dc6108820f16ae 0x91e12387550f4d 0x2cca3d3c72913dd) (w 0x37c4f14b7386f2 0x2dde3948b3296eb 0x2da25bcc6790b01 0xcc2c04b7b85ee))) (q (q (w 0x84c1078aea8067 0xce018803296fb 0x19725bfc33d0549 0x15442b04b818c4e) (w 0xb041928a269707 0x2e1e2388482970b 0x2e262f581f10dc1 0x20fa5c5c3410721)) (q (w 0x1b822adc6d90ab6 0x9d45af46d9946e 0x2e36012800896bf 0x12625c7c0df057d) (w 0x1c1a5c8c3c309ea 0x1b1c3824b9389fa 0x120420a84f2972b 0x2e6631689ee972f)))) (q (q (q (w 0x2e6e19785fd12e5 0x17ba4afc72912bd 0x188a5cec7c31052 0xbdc5c54b9f9062) (w 0x18ac0d885909717 0x2e8e3948b9a9743 0x1c1c38486a10c45 0xd6e3e4835a974b)) (q (w 0xe4c3e4c867038d 0x2e9e33f872490cf 0xe425d4ca9b0929 0x1b1c5d24bab8faa) (w 0x1e844c2882d0682 0x1c2c3348708974b 0x1c2e1c989770e13 0x25d25d6c7bf0e11))) (q (q (w 0x24b44a582a70cea 0x2cee3548b3a975f 0x2ec639b89251629 0x11f240ec81d038d) (w 0x2a442b04bb38d02 0x2ede1e18498976b 0x10541e04bb9818e 0x2ec5ddc47f0902)) (q (w 0x5340454bbd800a 0xfec03f845d09e6 0x1d8e3b18a10977f 0x1b3437c4bc1868e) (w 0x27bc1158b188df3 0x6225cdcb9b1666 0x25fe1628a2712fe 0x38a5e1c5c90d71)))))) (q (q (q (q (q (w 0x2f1624a84930092 0x290c56f8a8712fd 0x11fc4e8848092ff 0x2b7e514882493a3) (w 0x28525e3c37b1629 0xe4250ac4c90612 0x13dc3e14a1f943e 0x13dc3f14bc989fa)) (q (w 0x1d643c844f789fa 0x2f3635287049797 0x2f3e05784bf1329 0x1cbc5e8c5c90d65) (w 0x2f5639786b297a7 0x1aa40cb881d0b01 0x25ca40ec5a10aa2 0x16fc47f4bd78e4e))) (q (q (w 0x2f662ef864e91ff 0x28e2233c42b08cd 0x2afc1178a7b0456 0x93c0f5415182a2) (w 0x1a0c14d422f84b6 0x29ee1e9849684b7 0xc8c14f4abf81ba 0x2d2e3548b4a97b7)) (q (w 0x2f7614e8b1d0231 0xa9a5efc251011d 0x2eba5f0c7cb125a 0x202429d4baf8d4a) (w 0x14045d748098c9e 0x1a944024baf868a 0x2f8e36086de900b 0x164c2c78229036d)))) (q (q (q (w 0x2f9e3e5839297cb 0x1202533c19714cd 0x2ca414c4be98176 0x2fae115863a9653) (w 0xa8a5ebcb5317ad 0x2fbe24c8bed818e 0x275e35f89d70725 0x158c57581bf0c95)) (q (w 0x11e40044bf19072 0x2fd635f870297e7 0x2fde2fd84eb1291 0x2fe6060831b0531) (w 0x14045fdc34d0e15 0x2c74344829c97fb 0x300639f86b697ff 0x1a4c1dc85e90ac1))) (q (q (w 0x301620b83c09807 0x1aa41a1819b0549 0x244009808e980f 0x302e29184929813) (w 0x1c042c78a690b21 0x303e18186e0981b 0x161c608c43507ad 0x305626983fc9827)) (q (w 0x306623e8c1789be 0x254260dc0a701f5 0x298a60ec6130d7e 0x298e35086130d7e) (w 0x1ada60fc73d0d6d 0x33c0824c218e62 0x177c35f89cc820b 0x308e27a8b20939b))))) (q (q (q (q (w 0x1212612c7410ded 0x17d437b4c2789c2 0x30ae609871c9853 0x2b22616c2f113bd) (w 0x1ccc35b4ac9807a 0x177c5da86e8985f 0x15825dac6970606 0x27e44354c318bba)) (q (w 0xc3c48f89f98d7e 0x1cb45244c338992 0x30d639d86b68e5b 0x193a61bc72f0d75) (w 0x10cc1eb4c3988ae 0x11e461dc497092a 0x18541e2857c987b 0x31063098708987f))) (q (q (w 0x310e58b8925075d 0x622622c5a91179 0x15c2623c29b147e 0x1642624c5f90302) (w 0x15c2625c58f051e 0x173c35a4c4d8aaa 0x17142aa856e989f 0x1f410e808898a3)) (q (w 0x2b961158ae498a7 0x290a544c1b51511 0x6e2581c2751606 0x15546254c55808e) (w 0x316645e8c578b8a 0x203a53ec6a114f9 0x1922407c5510d26 0x184c53e828b8516)))) (q (q (q (w 0x3176238847c98b7 0x1c8c3908ae51439 0x8740dc4ae5935e 0x31863df870498bf) (w 0x28c2591c15d1645 0x2f45714a31865a 0x31960708a9898c7 0x38424c851b12fd)) (q (w 0x158a4bfc275153a 0x1a2a633c5510b36 0xc0c4214c698aaa 0x31b63a5854698d7) (w 0x8e23e802308fd 0xa7c14c82791719 0x9e606083230906 0x1c8a406c80d0e09))) (q (q (w 0x2fc23f4c6f8c5e 0x31ce232854898e3 0x189c38e4c758e82 0x1b6036811098ef) (w 0x18b463cc51d0e45 0x10c6218813698f7 0x1bfa63ec8490d5d 0xcac37d4c7f8656)) (q (w 0x320e29087229903 0x3216316852f0e45 0x273a643c4ef0df9 0x116c2a549cf8d92) (w 0x322e516881a9913 0x323624a8433092d 0x2652647c4eb1329 0x10542404c9189de))))))) (q (q (q (q (q (q (w 0x2e5c23f4c9388fe 0x32561e68928972f 0xe4264bc5290929 0x8fc1c94be197c2) (w 0x326e308857c9933 0x25d264ec4e30a8d 0x1cc43594c9f8d7e 0x328e3df857c9943)) (q (w 0x1aca652c7470d6d 0x1d2c3594ca78b8a 0x32ae3a386b29953 0x152a656c4df0909) (w 0x11c42494caf82a6 0x124c02484949963 0x3741e784989967 0x32d62388cb2879f))) (q (q (w 0x163c0d984390c79 0x37424d41b38b26 0x32e62fa8570996f 0x192265dc047092d) (w 0x61a65ec561102a 0x53c2a34cbf8c0a 0x309c2b586b29983 0x17ec1e04cc39286)) (q (w 0x2fac3904cc58bea 0x13ec64f4cc78e3a 0x9ac34a82869993 0x333618082869997) (w 0x12e625c84b308fd 0x32ca667c62d0e45 0x9ac1434cd18d02 0x335628c854299a7)))) (q (q (q (w 0x1be266bc47508fd 0x87c32d46f98bea 0x336e1a3838e99b3 0x337628986cf0979) (w 0x153266fccb30011 0x1a0437b4ce1881a 0x1034208847d19c7 0x339e16786b699cb)) (q (w 0x1512511c3071445 0xa9a674c4e7029e 0x32ba675c26b068e 0x11543264caf8a42) (w 0x8243064ced848a 0x33c623b8cb299df 0x3392679c5cd0d71 0x9043264ce5881e))) (q (q (w 0x2e6e3948b9a99eb 0xe42318c6310cad 0x18b432e4cf78292 0x33ee1eb849299f3) (w 0xe5267ec4770929 0x260a67fc2410faa 0x1c9c35b4d018e82 0x341639d86b49a07)) (q (w 0x11f2683c47115d9 0x6b415d4d0989c2 0x34361fc85309a17 0x1faa687c7130a61) (w 0x14745cc47eb8612 0x344616182989733 0x27fe161817b13fd 0x2fca561c3731585))))) (q (q (q (q (w 0x2fce24c849507a6 0x344e27380690235 0x26124bdc24912f5 0x61a68ac35106aa) (w 0x155442a4d17804a 0x30fe2d28c3e90ab 0x346623a80bb0eb9 0x346e2d485bb120d)) (q (w 0x7aa68ec9af1491 0x1bec37b820905c2 0x7400981d69a3f 0x348600a81d68027) (w 0x20441434d238042 0x302e23b8c0a9023 0x2152692c30d0dc5 0x2d640b848558b8e))) (q (q (w 0x1e7c3ad878701a2 0x10f431d4d278f46 0x1f2c1c74d29845a 0x244089808c9a57) (w 0x34b616286b68227 0x26fa697c2c50d71 0x3844c34d318186 0xc2409e899a930f)) (q (w 0xb0c13a8d309a67 0x34d609e83909a63 0xa6a551c1b11545 0x6045224d378d12) (w 0x1f063e0846e9a73 0x1c125d6cbad0afd 0x174c35c4d3b8f72 0x1afc27d87029a7b)))) (q (q (q (w 0x34fe34f86ae89f7 0x2c5c51c8925155d 0x1d243594aaf9886 0x35062de86ae9887) (w 0x1ae26a1c6271819 0xbc44dc4d458596 0x351e39e86b29373 0x29b26a4c6810905)) (q (w 0xb246004a6d815e 0x10b6216854c9a97 0x30ba6a6c34d0721 0x17246a14d4f8592) (w 0xedc05784809a87 0x354e2fe86fe9aa3 0x35562fd845f0cbd 0x2c1a6abc4650a95))) (q (q (w 0x168c3574d5988e2 0x35763df8a7c9ab7 0x29da581c2c51605 0x11c464b4a778e6a) (w 0x344e0ac8d12992f 0x2d323f2c4d90fc9 0x169c12c4b4d8d4a 0x2d6e2cd8b5a84b3)) (q (w 0x1fb2422c6ab1089 0x16c44e047ed8d2e 0xce636483389383 0x30f25c4c6931711) (w 0x1b245eb4c3d800e 0x251e34f894697af 0x2dc250ac1491429 0x5145fe4b718d4a)))))) (q (q (q (q (q (w 0x1cde39b8aae97fb 0x26f2557c7451645 0x1a7c22649bd8d32 0x1f9e34b87e6889b) (w 0x1b623fdc6990ff5 0x1b6c2ad46d98d26 0x1b6e1fb8bbe8ab7 0x2cea4bfca3d12fd)) (q (w 0x1a845ad4b238b42 0x2d6e23a8bbc9677 0x13ea5dec72717ad 0x1a444a344fb8d46) (w 0x2efe34a8c32928f 0x47a4bfc2c512fd 0x2e125ebc4150832 0x1a845d64c3382e6))) (q (q (w 0x5a434b8564975b 0x25044ce4d5f8aa2 0x31124cec4ef0182 0xcc4fa4c458b82) (w 0xa1410882dd012a 0x280415481c30512 0x9ac5148799145a 0xa12108c1970d52)) (q (w 0x28b410881c303e2 0x8460cb826b0f32 0x2df410c8bcb0385 0x2c8c0cb86a90b42) (w 0xcc04a875a9797 0xa242b282a90022 0x1e444d38673125a 0x154413586970f26)))) (q (q (q (w 0x65c2d081690d52 0x84400682888023 0x1592006c26b145a 0x36006881b07be) (w 0x1a5c3d18011038a 0x1aa40cb85a10b02 0x5a41358bcb0aa2 0x71434b800c8023)) (q (w 0x1aa40cb85a10b02 0x1cac4f7400d8aa2 0xf7e39a8c728423 0x1a2a5e5c2cb0d69) (w 0x105c37f4c738aae 0x2f2e2ea8bca9ac3 0x1a5c1448c8b0ac9 0x28d651a857e8acb))) (q (q (w 0x15b6012856d0781 0x358e34e86a71211 0x35962a883c70af9 0x359e2fe832f0dfd) (w 0x143e3d087ff0a1d 0x1aac57c8adf0551 0x32c13982a88fff 0x35ae4fe884c9ad3)) (q (w 0x24fa547ca8f0b2d 0x10b42a3493f84d6 0x83c10b864c885b 0x35be33987e69adb) (w 0x3442237c4ab08dd 0x25543574d1184ea 0x29fe53f870892ab 0x35c636285030e05))))) (q (q (q (q (w 0x2612098c1530261 0xe3a6b9c5030a0e 0xff26bac8650faa 0x35e62308d7788b6) (w 0x1aca5b9c72b16e5 0x19bc5234d7b8e76 0x35f62e98d44948f 0x35fe2e685d311f9)) (q (w 0x28626c0c4c70a75 0x1c1c3318a47028a 0x6826c1c34d0a02 0x224a6c2c75b0f1e) (w 0xb41bf4d878946 0x40405881270252 0x12b42984d898166 0x3b42298d809b17))) (q (q (w 0x1db43be87e300f2 0x351444240798eae 0x22ea3becd7f0edb 0x49a3bec77d18b2) (w 0x1dca04bc095012e 0x3b605a80ed0ef6 0x16040b681630ef9 0x11241f0802f01d6)) (q (w 0x86c308807907d2 0x3b4080853b0852 0x19c45d781270256 0x51404b89c3001e) (w 0x1b1c38489c70f06 0xbe1a685010e0e 0x36241fa84290251 0x1df203cc4c70202)))) (q (q (q (w 0x84c2f888670ac2 0xcc018862303c2 0x1e843ab882d019a 0x11241f283eb0fc6) (w 0x14ec211845107d2 0x18443b980b500f2 0x1c1c00786710cc6 0x25c384891f138e)) (q (w 0xce1a68501028a 0x14ec21184490f39 0xb409480ed0202 0x3c01780330ea2) (w 0x1e0c0a280971386 0x1c1c3638709138e 0x19cc405834d0a02 0xe443e587cd0fa6))) (q (q (w 0x361c6c1834d028a 0x198c5238145142e 0xb61a685010e0e 0x3512017c3c90b01) (w 0x173444740338b9a 0x171c2c840798d72 0x1db204bc555035a 0xb2c03c40ed8b9a)) (q (w 0x1a9444980ed119e 0x1e601686a10d32 0x315c44081691119 0x224c03c8a17111e) (w 0xb433086a10d32 0xd343848a470c22 0x21ca016c1450a02 0x5141a6802d1756))))))))) (q (q (q (q (q (q (q (q (w 0x184c2cd8bac805b 0x1d6c3c440798aa2 0x1e340cf410182e2 0x114432641278f3e) (w 0x13c426e83fc8253 0x67e26c83fc8257 0x187c1aa8d3b1401 0x36424a421b8336)) (q (w 0x10546b043e588f2 0x9ac0b4828887d3 0x221c1648971110a 0x1a0c37b44239126) (w 0x112658288908853 0x131e3ce87f90999 0xa14143800f0201 0x160621086488203))) (q (q (w 0x211c4a586190e06 0xcd22f8c84f1072 0x289a330c1e503d2 0x84c311476d8586) (w 0x1dee4d787248c47 0xd141538979122d 0x1e0e01f83d48efb 0x16423c6c0af05d5)) (q (w 0x5a40e447a18b86 0x20b61e98cb68fa7 0x24d248bc1971401 0x184c4e649358d7e) (w 0x247c2828aa092f3 0x276c35749cd8e0a 0x11c467d49db8d7e 0x160a5d5ccb5160b)))) (q (q (q (w 0x179c4c24bad976e 0xd440fc8010975f 0x1a841358917050a 0x1e444e1892d134e) (w 0x5a43c986730ac6 0xae25dbc5a10aa2 0x70a62ac2b718aa 0x12944c24c59976e)) (q (w 0x34ee0ae854c996f 0x9ac0e487ad0509 0x1b7a3d6c69702d2 0x345c2b74d458d7e) (w 0xefc2ba4d178ae2 0x35fe02381b69ac3 0x34226c0c13d0ff5 0x11c40114d8388e2))) (q (q (w 0x272424a4d8989c2 0x363e13a82b69b1b 0x36460fa81f90ac5 0xe3a6c9c4e316cd) (w 0x166c4bc496d92da 0x5a434b8c5892f3 0x267a62cc5a1032e 0x1bb26cac26d04de)) (q (w 0x28a4350819716f2 0x365e42389c310a6 0x1aba000c0010eed 0xde419347778d1e) (w 0x2de65bc82a4864f 0x20c265dc04b1975 0xf5a312c6250f4a 0x185c4c248318096))))) (q (q (q (q (w 0x24b41208d2a9b33 0x319c4e280109a57 0x210c18682fb02d2 0x1b82008c6950bbe) (w 0x25408049c58d7e 0x9ac48b8287054e 0x2814511884d033a 0x28a435f86950606)) (q (w 0x21ac4988873145a 0x2a82511c347126a 0x1c345f84d9b8982 0x216442f88611386) (w 0xe1c58f4bf18aa2 0x20cc437884d0c96 0x207c4e188231262 0xe1e35f86130bbe))) (q (q (w 0x17862f185e11309 0x36760b486970509 0x288a6cfcadf0b05 0x35d44264a238d42) (w 0x24d44bb838e9aeb 0x1141eb4da18d42 0x368e0108186808b 0x1c0a6d2c26d0509)) (q (w 0x209a27ec4fd0c3a 0x8e40e448278eaa 0x35452c4da782ca 0x1f8a52cc47504fa) (w 0x2e526d4c5030a0e 0x6543ab4dab8682 0x9041c741958f3e 0x1b0425286de9b5b)))) (q (q (q (w 0x1b0c17d86e09b5f 0x130422389849b63 0x36d6161891a9b67 0x29f20f8c1f11309) (w 0x255448f4db78d7e 0xe3a6dcc68d0d32 0x1e2a6ddc307047a 0x10043244dbd8ed6)) (q (w 0x212449885e50dbe 0x682200c84f1072 0xd043d14dbd9b7a 0x2acc58f4dbf8696) (w 0x1eae05f87aa963f 0x15fa6e0c4650cb5 0x184c53e8dc38ce2 0x1e7e19f879e9b8b))) (q (q (w 0x1d463a887730169 0x1dce10a82190afd 0xe3c50081bf0509 0x371e3ea8a29145a) (w 0x1e8a6e4c14b1931 0x2dca6e5c7c302ca 0x1cac5994b738a42 0x10c11381b89b9b)) (q (w 0x12a441f4dcf826e 0xde439a87228953 0x374e2f586e09ba3 0x2cd619287451669) (w 0x1c0e37e86bd0e05 0xa0a6eac6c30dc1 0x374a6ebc2ff02da 0x1cac4e74dd3860e)))))) (q (q (q (q (q (w 0x222c44b887d112a 0x6fc57549cf9106 0x375617b8dd4837f 0x7aa6ecc1b50b25) (w 0xae46edc35d06c6 0x58c17f82829bbb 0x2d863638b609bbf 0x36926f0c1f30391)) (q (w 0xc2c1414da585f6 0x189c3d04de382c6 0x65c2c147a18aaa 0x379e33f856e9bcb) (w 0x17ca6f4c5c30add 0x41c1c840cb8196 0x15546f4410b8216 0x37a6138883e8be7))) (q (q (w 0x37a26f5c2c11109 0x55443f4de98d86 0x9043274ded9116 0xc4e3aa83129bdf) (w 0x34544c2834f0a1d 0x143e0f18800869f 0x355a04ec0e70139 0x17e42b840e782ba)) (q (w 0x25ea3aac5d102ee 0x20061da83af06ba 0xc64585897b15e9 0xdec6374af59002) (w 0x158a6abc31d18df 0x9dc1be4df18aa2 0x37ce18186e886fb 0xe3a6fac6750509)))) (q (q (q (w 0x406142810103de 0x1c8a6facdf50dc5 0x355c4af4df78c22 0x177c2b4495f8e52) (w 0x26bc18d898e9aaf 0x50443a498f86ee 0x92c12b81ea9bf3 0x3c607881ea9bf7)) (q (w 0x1db26fec1551159 0xdbc0f54dff82f6 0x80437f436f86ea 0x380e18e86fa9c03) (w 0x272702ca0710f9 0x5b4142409d84de 0x185c3264e0785fe 0x342e13a8d0a9c13))) (q (q (w 0x232a705c5dd0ac5 0x17440c64dfd9bfa 0x1c120c6c1d703ba 0x2a7c04b4e0d8c36) (w 0x7dc1424e0f90aa 0x1c14311838e9c23 0x152622c85488c47 0x28961b78a2503d5)) (q (w 0x192a709cb6d071d 0x17d46f34e158c36 0xc5a6f3cc290ba2 0x9264008ab10492) (w 0x9d451f8ddd15f9 0x2ac63a38bca9003 0x29125e5c7bf0b05 0x253c4264e1782ee))))) (q (q (q (q (w 0x38661388d72929f 0x2b0a70dc62b0b21 0x1532561c1eb143a 0x2d7270ec74108ca) (w 0x1d046144b5d80ae 0x38863098ab29c3f 0x183251bca3714b5 0x20f2711c571082e)) (q (w 0x2db470a4e258faa 0x2d7612a8b5c9c2b 0xff25d7c5e5175d 0x135e26b8e2789ce) (w 0x1c12714ce250725 0x18e43924e2b842e 0x2c665e38b189c5b 0x386a124c15b0491))) (q (q (w 0x19fc36681eb1456 0x384e1a58e12978f 0x76a717c3c71675 0x402587c177161e) (w 0x2baa080c7d5145a 0x2a740044e3198c2 0x209e41385ee953b 0x1532719c375057d)) (q (w 0xb1c1244e3588be 0x1a9c35588ce8493 0x33062908cc09c6f 0x310271cc5d30d69) (w 0x115c3264e3b8f7e 0x1d9e3b3838e9c7b 0x38fe26a84e507f9 0x27d619f834313e9)))) (q (q (q (w 0x25a720c34d1881 0x386c0f54e438c66 0xdbc15f868704f6 0xe2e1c5864e9c8b) (w 0x7fa723c9c30019 0x10f417341ff843e 0x391a173c6370872 0x158c40d88130f32)) (q (w 0x2cca31bc55102d2 0x204e364871f0872 0x1f9a417cde3105d 0x30023f3c2831372) (w 0x16c44854b33859e 0x11c2c94de39202 0x1cb631a872c9c8f 0x2232724c6350b21))) (q (q (w 0x16f44484e4b8b6e 0x252c6e24e4d9102 0x18402f4e4f9386 0x2494396405f821e) (w 0x376a030cb0b0652 0x1be4117410f9866 0x7ac5158e488df3 0x28ae2fe81ea8e5b)) (q (w 0x34721b9c37303d5 0xcce18f83330c5e 0x291a619c5a11be1 0xd1c3da839112ee) (w 0x31362e18c4c92ef 0x319a524c63b1491 0x147c2a14aad955a 0x22c11082649be3))))))) (q (q (q (q (q (q (w 0x13c437b42218126 0x1ee462044f18c02 0x100c05b4e49922e 0x100e2088868816f) (w 0x2922208c1590121 0xb8419a48139026 0x100e20186f69493 0x38ca05bc0b719e9)) (q (w 0x38045224e518362 0x8042ba46038c06 0x205640a8dee8403 0xa12522c6151b31) (w 0x12dc07d4d9982c6 0xd1c4b682869c03 0x7c0394e5384d6 0x342e1618d0a80e7))) (q (q (w 0x357a5ccc72b1731 0x1a8c6b84d5f8b42 0x35563a08d549ae3 0x2fd26b4c6ab1ad1) (w 0x1a346a24e558d32 0x32e35580ca9a8b 0x334a675c6a519d5 0x14b45cd4cd38d22)) (q (w 0x349634a8d249737 0x35926a0c68d1a81 0x168c5784d658d4e 0x25e635089789caf) (w 0x24d21c3c59b070d 0x1aa448b49358d42 0x39663548de4922f 0x13f252ec69514b9)))) (q (q (q (w 0x1a5c70344fd8d42 0x355e3498d569c0f 0x272561c31b1585 0x1a54607409d8162) (w 0x37ce34a8df2981f 0x2bd252dc69314b5 0x1ca41994af5858e 0x86e352821a8667)) (q (w 0x263a1bec27506f9 0x18cc173498f8586 0x393e3508e4e85cf 0x3712211c6970845) (w 0x168431b4dc58d42 0x2ab62cd8aac8c6f 0x2fc2006c1690019 0x1a947244bf18b4e))) (q (q (w 0x349e3558d269c93 0x2d726b2c59f1ac9 0x1a5c5db4b5d829a 0x18de34b8636976f) (w 0x241a584c1391611 0x28aa483c5bf0b5a 0x28ae37d86ff0d9a 0xb2c442431f863e)) (q (w 0x270c3a9800c9cb7 0x397e34182be9cbb 0x2b761b78add1449 0x70a4b9cb5312e5) (w 0x3cc0994b538b4e 0x33ac2468b3a9cc3 0x21cc4368a291042 0x15f456f8cea9cc7))))) (q (q (q (q (w 0x398c62084890916 0xd1c2a886130b36 0x122e0a4887c8913 0xdee297837b1c59) (w 0x15542e286331819 0xf1c3098e589c5b 0x28a44118b789cc7 0x1eea3f9c7f70fe6)) (q (w 0x1cec5e847f79072 0x392e725888096f3 0x399626a85150a8d 0x1cb66fd8a1b0e59) (w 0x286e446859d111d 0x26b643e8e051359 0x2d1e18e8b4703d5 0x33aa733c22b1c1d))) (q (q (w 0x19cc3f34e69818e 0x20423f3c169134e 0x1a5c6eb828302de 0x35be4d38d6e9cd7) (w 0x1dac3c5802b0345 0x85617982ff042a 0x39b612089b30726 0x33941fe86cb0ded)) (q (w 0x37bc2a6842d0bba 0x72473683eb0272 0x1f343c988351416 0x222c39e84e10fce) (w 0x224412085b3093a 0x22044468b7902d2 0xfae2bc88931106 0x1364736c4eb07f9)))) (q (q (q (w 0x39c624e888a9cdf 0xfac44985c51a8e 0x2e423a89a087d7 0x39ce16486b69343) (w 0x255a63fc4ef18fd 0x352c443495780c2 0x12121f5c3eb110a 0xefc5278e758042)) (q (w 0xfae1f588929cef 0x2176364885d1291 0x4824a4cb2510f9 0x4da592c063017e) (w 0x39ee28f8e7980fe 0x7fe1d781ff0769 0xd6a1d7c4a107d5 0x87c0f5435b83c6))) (q (q (w 0x39f6225864887d7 0x39fe2aa817d149d 0x1e8a733ce67012d 0xf02740c2f90616) (w 0x9b41434e83881a 0x128401988929d0b 0x2942019c3af110a 0x128444943af8172)) (q (w 0x153467283fc94a3 0x21fc6f68e65085a 0x24e4732c4e10a6a 0x1f9c4ab87b7112e) (w 0x1734446888105aa 0x13846a38ca70b32 0x220c150873d183e 0xbc418089489273)))))) (q (q (q (q (q (w 0x294449c8e709293 0x56463a40338066 0x3a1e11f81c898eb 0x7fa744c3bb07f9) (w 0x58c69341ff82b6 0x1d140ff4d2782d2 0x329c45441ff8656 0x349a745cb790e7a)) (q (w 0xccc4d44d2784d6 0xd540c88a009d1b 0x29447458e709d1f 0xaaa019c033015e) (w 0xafc37d86f704f6 0x3445ac427b9cbe 0x1fbc0578b268557 0x29b41414b278fce))) (q (q (w 0x1e945cf4a6d8fde 0x2c4059875a96b3 0x3a461e08d08973f 0x36725cfcb9f1d01) (w 0x11cc23e496d92da 0x208c0064e8189b2 0x1f9a006c7bb0ea6 0xb341d64e93815e)) (q (w 0x5cc14b4e9584be 0x79c1c14e97859a 0xb4c71c438383ca 0x3a66067887e9c73) (w 0x320274dc60107f9 0x1b2c7444c8189de 0x1fb26f3cc291bce 0x17742418e9d876e)))) (q (q (q (w 0x382c6124e9f8d02 0x2c9c6ce86810cf2 0x2c9e0b4867309c2 0xbc45628e9f0df5) (w 0x13843f380af164e 0x117c1fe4b278ce6 0x153421687e51c17 0xa0a74fc4e1074e)) (q (w 0x368c2414c8b9916 0x144c63b4da38aea 0x1a5c4d38b269d43 0x3a8e0cb8af8964f) (w 0x28aa637c52f18dd 0x18c40f54a2b9616 0x19fc3668e171bf6 0x31e2318c5d10bea))) (q (q (w 0x17ec1fe436b86d6 0x3a426fdc7e51286 0x379a70bc4e10046 0x18e41b546318c62) (w 0x5ec341829686d7 0x379e19282cd1322 0x2b12748c09f0189 0x1a0c1928e970c16)) (q (w 0x1ffa434c4e110d2 0x399444180cf04d6 0x2c9c40f8ea29ccb 0x25c40cb8e651186) (w 0x2212732c6ad183e 0x221a752c8871ce6 0x2de44478e65059e 0x24e2732cea5183e))))) (q (q (q (q (w 0x22a40578887059e 0x1acc7528e650bae 0x1a0470b4939983e 0x2b1437d85fb1ccb) (w 0x153274fc4e11d3e 0x1bec2018ea5874e 0x339475283e89d4f 0x3a9c3408e1708fa)) (q (w 0x342274fc4e11d3e 0x1bec6028ea58d02 0xa4c0618ea7958a 0x19ee411867a9d53) (w 0xe1460f82a105a9 0x28b44a482829d57 0x30cc70b881b0d02 0x5a434b85dd0bf6))) (q (q (w 0xedc40c8d5e9293 0x1a04735847d0f5e 0x39ae5628c2505e2 0xa146d38d950389) (w 0x206c0468a2d13e6 0x6400f82f10876 0x1bec2a18c330016 0x11642ee8653180a)) (q (w 0x37ec4a18c270d02 0x1a5c27086b3160e 0x30ce593879302d2 0x2bce57989f30391) (w 0x2326d3c4591be1 0x150c0af80190876 0x369c3298c0500e6 0x250c6138459085a)))) (q (q (q (w 0x3aa2039c4e11bf6 0x359c039443b89c2 0x100c6728e6480e7 0x173c6a3440389c2) (w 0x250e2708cc28ca7 0x2c463658b111d01 0x2b1437d856b1d49 0x338c6844c2789c2)) (q (w 0x330e2708e891d36 0x22f2613cc271a8d 0x22f648388bf0b4a 0x152a5a3cd67168d) (w 0x31bc1b94ce38a3a 0x1547434373990a 0x359e060887c98df 0x19fc19483251a2d))) (q (q (w 0x260e2fa8c291306 0x1bea128c25103d5 0x8c45b14bb39766 0x369e0cb8e4e96c7) (w 0x35921adc21906b5 0x2ffc0904df18c22 0x41c1414bff96ca 0x5ac0e14dfb8212)) (q (w 0xc1411c839482d7 0x3a1e3098d709d03 0x3a5274dc0b1128d 0x43e192810f0e86) (w 0x223a74ac033111d 0x8046d14ea58b52 0x368e06d82be8403 0x387a69ac3011a69)))))))) (q (q (q (q (q (q (q (w 0x18c63a084e10c62 0x2cc637e8b310539 0x363a6d1c1b51b45 0x1d426c7c1ad0586) (w 0x6146b04ead812a 0x1cec3a188e09ac3 0xc040a48a169d5f 0x168440a8c669d63)) (q (w 0x6640c98e6a902b 0x207c0578af91292 0x16b449c8b271866 0x1d044498881111a) (w 0x224a49cc4e10942 0x128449c85d71a8e 0x27aa49cc88f1ce2 0x307c74f88c31d56))) (q (q (w 0x39c449c88c50e7a 0x1cc6a348c38942 0x307c673843b1152 0x1384461899d14a2) (w 0xbc457d40739ce2 0x1f0c6df838f0e0a 0x112c22285dd0bc6 0x21bc67a864b1ae2)) (q (w 0x270c41187d51066 0x9043098e2f104a 0x238445e890b1226 0x24044608d631212) (w 0x1cf43a287410e56 0x128473884e100e6 0x321c20b8b3080e7 0x2d4424286810d12)))) (q (q (q (w 0xcc627780c10662 0x307c745843b0065 0x1ce73880730e7a 0x294221dc3e90c15) (w 0xd44383407380e6 0xbcc142460b8d8e 0x36143c5816f0ed6 0x34470386970342)) (q (w 0x28b450080cb054e 0x2b8a068c26b1452 0x20c415e41a18186 0x1c1e42586ae8d8f) (w 0x363419e84f50e11 0x18a4586476b857a 0x212e1648a848f17 0x2cfa460c15b18d9))) (q (q (w 0x13fc29d48c38592 0x6560c8819489ff 0x1d5c3f184c30ea1 0x1c143228c0e918b) (w 0x1ea4516894b10ca 0x1a5413582871ca6 0x1512489c6a50d7e 0x4a2218c51f0862)) (q (w 0x14ac1eb49398b7e 0x192a4a4c495092e 0x38c24cec5df0b66 0x66e35283550336) (w 0x16442c7804b036d 0xd7c18a822e836f 0x11a218acb171502 0x150c1fc83fb0fca))))) (q (q (q (q (w 0xd7e26a854702a6 0x235a540c3011379 0xb8c0504a858942 0x1b2c2398b07097a) (w 0x151c36586fb09aa 0xafa050c35f09aa 0xca437f404b8096 0x2821afc5fd05c7)) (q (w 0x22243a284d58a22 0x1d1473988928bfb 0x17f62fe8afb8942 0x1be41338769056d) (w 0x1d140c08ddb075a 0x2abc5c28275064a 0x138459a46f98582 0x2b1237cc2c10df2))) (q (q (w 0x37741948d83180a 0x9f4002874501b2 0x2c1a194cafb1112 0x1da62388d89018a) (w 0xca427081ff1112 0x3a7a0ffc6f915f6 0x7fe0ff83298e8a 0x36245d485171985)) (q (w 0x1d142fe888908e2 0x7fe57d81ff0df3 0x222237ccafb0df1 0xfa44344aaf95f6) (w 0x43e3a28325021e 0xe5c434c3e907f9 0x3641f282b90a2e 0x92457a876904fa)))) (q (q (q (w 0x1be45578d83021e 0x7fc16385fd0e8a 0x1a2c2c28556821f 0x10d432d41ff8926) (w 0x47400d80708493 0x10ac1fe401b823e 0xe5e28b8c8880e3 0x38a2c2cb390ded)) (q (w 0x198c37445fd8006 0xf342c746e58dca 0x1c6c31e46e98c66 0x2abe28c8dcc8df3) (w 0x19cc41081bf0ac5 0x184c531886b10da 0x177c34985511b6e 0x79c0f48266837f))) (q (q (w 0x99e1868d9883d3 0x1a0435e8c230929 0x2bee2e58bc695eb 0x293a586c6891925) (w 0x36e2569c18515a6 0x1d1c5e84b1789ea 0xd1c35f8d74964f 0x1c3453986ae9663)) (q (w 0x31f2539c68f1376 0x1b6437086730cd2 0x29ce539885f0d1e 0x38ba59ac44f166d) (w 0xc040164b37870e 0x26ce18089b2967f 0xb25c2c5c50ae5 0x1b045d74bc78606)))))) (q (q (q (q (q (w 0x5d40eb46c38d86 0x291652286489847 0x39ca619c2411b41 0x13d45fa4c878e92) (w 0x35d6181838e9ac7 0x33a26c2c5f51899 0x25543824ce988c2 0x363634686bf0d32)) (q (w 0x14326ccc409098d 0x12fc372495d92ba 0x157e1db855f090a 0x26126e6c61d12b9) (w 0xf5c24d4425884a 0x1c8439186810c5a 0x38c621583d69c0f 0x4a20dfc5a1037d))) (q (q (w 0x2f246df41299c52 0x2e561a88b949c53 0x2f8a729c61317f9 0x39743d74be38982) (w 0x55455a4e5d8f52 0x125424980e31c62 0x3a2e1ab8e489cd7 0x192a74fc40f0a8d)) (q (w 0x166c30986bf129e 0x454753494f8bbe 0x22a420180c50a9a 0x10ec5d94ea789c2) (w 0x3aae26985468877 0x14445824eb38a22 0x17746a24b0587f6 0x29ce2ef8a729d6b)))) (q (q (q (w 0x336a75bc4f51241 0x1a3435f8347101a 0x10d41b38722901b 0x1ce428c83d71cd6) (w 0x2dd628d8b749cd7 0x363256ec0df15b9 0x3aee2d18eb98c26 0x3af6135830317c1)) (q (w 0x26122b0c3db0ac1 0x8a431e4c3f987e 0x369a75fc5930b1e 0x21cc6e24da78b4e) (w 0x3b063dd8a291046 0x124a761c0c70931 0x9d43454ec58a32 0xc4470a89849d8f))) (q (q (w 0x385626584c305fa 0x32ca764c5171965 0x5044d84ecb8a22 0x1b44396858e9d9b) (w 0x189c2e5867f0d9e 0xff2396c73518ee 0x15541e6868b0976 0x346423a82ec9d9f)) (q (w 0xb0c0d581d69da3 0x3b5639580a09da7 0x1e945d783110dc1 0x1d342328d3a9daf) (w 0x17c470a884c9a77 0x24c42ef86bf1a8a 0x20e4423894b1092 0x1cc46604e15909e))))) (q (q (q (q (w 0x1f3449886e49983 0x1b942c58b3c9db3 0x324c2b684809db7 0x24c452a8d9c8adb) (w 0x52c52f4a55934e 0x269c4988df494bf 0x8fc0a083949beb 0x22a64a188a89dbb)) (q (w 0xc4426184cb1309 0xf343c542fd85fa 0x1e2e0cb8a4a8623 0x313a525c0251ce9) (w 0x15ba627c2c90e92 0x3b7e2e78e758bee 0x33f25a9c24116a5 0xc0c50b4ee18a4a))) (q (q (w 0x16fc0944a178d2a 0x9046ba41298482 0x9401084809dc7 0x137c038402188e2) (w 0x1c62a3854b09a6 0x125c25684331d11 0x124a772c47117e6 0x1262773c58f0872)) (q (w 0x2f92774c4350872 0xf3454a4be59c8e 0x391e60b8a4a952b 0x4be046812f0125) (w 0x38d2775c5510ac9 0x29c08c4e3589be 0x12cc07d4eed813e 0x12ce23a8be881f7)))) (q (q (q (w 0xcde08d83370241 0x9ac0cb800d0551 0xc240a38394801b 0x3bae0b48eea97d3) (w 0x17542e68c3d1d4d 0xb5c16a873d0d66 0x73c02e4c3d9b12 0x1c040808d057e)) (q (w 0x19840af81fd150e 0x1b3408a83350ed2 0x1bdc37f842913aa 0x36246028b0709c2) (w 0x385c20c840d07ee 0x125428d84971b06 0x73e2388329187a 0x2e1219ac51119f9))) (q (q (w 0x149474447698aaa 0x136e26d847e93ab 0x11fa5c2c5cf1af5 0x1c1261ec4750176) (w 0x252c4628c9f084e 0x1f2c00780b10062 0x285c50c8be10996 0x9ac3da8bc10722)) (q (w 0x1a541a386a50d7e 0x50464c4bc18612 0x2e0639a8b809933 0x1c74158858715a9) (w 0x1c8a2c3c5190e42 0x2bb47628c130562 0x1cc42c3868119a2 0x13ca2c3cc210a32))))))) (q (q (q (q (q (q (w 0x32b2279c3f707f6 0x2b5c4bc4ad58776 0x253449a494f929e 0xecc178833d0dc2) (w 0x177c4a78231076a 0x327a1dac6bf0d26 0x1b244dc89b13f2 0x202036c3f909ce)) (q (w 0x3184591494f845a 0x3b645f449798d42 0x1d8e1a6876293f3 0x1afc490894d14b5) (w 0x12644968bec9243 0x20740e383c30f22 0x2fb61c38b3a95af 0x63c1e189b7057d))) (q (q (w 0x25e24dbc57f0afa 0x28a40cb86a516ae 0x38a4bccb23104a 0x35c0044b238a56) (w 0x2dae5b58bf296af 0x2eea5f9c0030189 0x90453f4c619d22 0x8c6028c7e995b)) (q (w 0x1cfc23884ef08fa 0x28a44108a349d8b 0x3a9c05c8e909db3 0x1cf46c481cf1152) (w 0x173c65041cf983e 0x395c0f78c669d4f 0xda272bc68f0bc6 0x217c4e1870d0ac2)))) (q (q (q (w 0x316a2b0c55110b2 0xf4c6324eef8bbe 0x2b3e5678c4a9de3 0xc4a0cac2710329) (w 0x1aca189c35106aa 0x21b2779c7490b9e 0x1a9438288731db2 0x230e06f88c29db3)) (q (w 0x2bc77ac3b714dd 0x4d607981349def 0x3be62df823b0c9d 0xbb434584bb0da9) (w 0x125425a868a9df7 0x1a2a051c09f0146 0x12042588ee50152 0x155423880a308fe))) (q (q (w 0x3a242fb85f28153 0x3b9600280a8896b 0x253a77ec7071a89 0x24dc494443d887a) (w 0xc4e1a38312929f 0x10be217842b129d 0x32c25e6c3471799 0x2eaa77fc40f08ce)) (q (w 0x2c7a780c3fb0a22 0x2c7e30989c31296 0x276e346869913b5 0x15f2781c9551881) (w 0xfdc6864f058786 0x18b429487a69a1b 0xc462e183108f4f 0x2b72783c72917ed))))) (q (q (q (q (w 0x1424490414d829a 0x12ac04c87c09243 0x9f406c82ba8957 0x98c3a68dc08f83) (w 0x2b761ab8db884c7 0x2240ec23f1039 0x370665a89e3013e 0x15a2784cd0d0781)) (q (w 0x1d3471a41f583ea 0x2fce0038bf28ad3 0x2bbe6208aef1b89 0x331a4e2c68d1389) (w 0xefc5c34cc78d9e 0x347c11589ee9b8b 0x265268fc6c90e42 0x3c2e23880231b82))) (q (q (w 0x1b622a2c1590a89 0x18f236cc6731262 0x1efc59d4f0d8456 0x10243e14f0f9c82) (w 0x1b8437185071b7e 0x21946b88bf50e0a 0x1a8c3d48a2d1296 0x7f41f54d718d7e)) (q (w 0xfae0eb81fd85c2 0x133a5f1c69317c5 0x1d721f8c4d107e2 0x133e13a82990566) (w 0x6c4551822b057d 0x1d7606c83d489a3 0x164c2c882bf086a 0x11d434582e9000e)))) (q (q (q (w 0x133a551c55504ea 0xbb41728aa30176 0x9d42aa84750d16 0x82405d829c899f) (w 0x6c40f581810ae2 0x2a8e26782750aaa 0x1c5c2b885f91e19 0xaec34581eb052a)) (q (w 0x27c05284d1057e 0x164c21a84cf04ea 0xa562aa8aa30b22 0x6042b882090539) (w 0x7ac3ae84d09e23 0x164421a82951e22 0x1c2678aa30b26 0xff214ac2750aaa))) (q (q (w 0x1a2c2398e891cea 0xf5402482bf05d2 0x31240f582750b1a 0x133e31485551742) (w 0x222c6ca4f0011 0x6d42c6c58d030a 0xa5426785930ebb 0x1d742c844cf8aaa)) (q (w 0x15ca3aec2950aaa 0x1a2c0c08f1108f6 0xafc54f8717135e 0x6d42c9804909a2) (w 0xa5413a85550b1a 0x133e3ae84cf0eba 0xa562aa82950b19 0xa54268c3d31bb1)))))) (q (q (q (q (q (w 0x1b5214ac555099e 0xba43028601135e 0x11dc50742e987f2 0x10462308410899f) (w 0x4c2013c0bd004d 0x22098c0f30a2a 0xafc024859381aa 0x9d40c2818106de)) (q (w 0xa542e28a508c0b 0x106c1fe47179112 0x37146b084b10ebb 0x13b430280f88963) (w 0xeec17484830aea 0x3b4415f8ecf0976 0x12c400480d91a32 0xf34238898d0d16))) (q (q (w 0x15542c4871707a6 0x2a5c07cc29504ea 0x1bbc20d8cee85d3 0x37140c28d61053a) (w 0x10e438a8f0c830b 0x6d424d8597057e 0x30c0c2448381c2 0x6141748008830b)) (q (w 0x1554238868b0906 0x3e414a85c304ea 0x616250888881f3 0x171407c82e99126) (w 0x1b4454740f9852a 0x1b541fd863c852b 0x12c627586fc8907 0x376c51c81811689)))) (q (q (q (w 0x16260708ad88aeb 0x9d451f899315f9 0x1bbe49889de8c0b 0x2fca38ace890add) (w 0x1a24586847d09da 0x1c5465f87688e2f 0x264e2e285551d12 0x21fa507c7311a59)) (q (w 0x10244f34a8f869a 0x109c25282130c8e 0xe3c3578a11181e 0x21244328b210e0a) (w 0x269c516894b0f9a 0x1afc34686990f52 0x12944f346478606 0x1c141098645084e))) (q (q (w 0x1f5434c838f1642 0x1024423894b10a6 0xc0c50886bf181e 0x191642489310d1a) (w 0x2fa254bc4df07f9 0x5741cb4aa3847e 0xb8e30382e2872f 0x1b84311840913c1)) (q (w 0x1afc34c868d13b6 0x1f5435f86e3094a 0x252c424893110a6 0x1a3434c86af108e) (w 0x181e6c68db9084e 0x1c921efc15907bd 0x188e35e86711936 0xc1c1c781f30dc1))))) (q (q (q (q (w 0x2bf609e89b093c3 0xc241c7858b1421 0x171c73f458b868e 0xdae39c836a961b) (w 0x3b5237cc22b0df1 0xc8474b4b458a26 0x326e0a98e7a9743 0x250a63ac4e918e9)) (q (w 0x1cf461349438e7a 0x2b4e0618ad2984f 0x182a65fc6951b61 0x11dc765460b8d4a) (w 0x22a639e88a888ef 0x10ba5cac6a51729 0xd8c2ba442f8a52 0x28ae3a18a2a8aeb))) (q (q (w 0x2c42155c6ab0555 0x1a541334b1189b2 0x1b6002806c84cf 0x253a68cc3cd1dcd) (w 0x19fc14a494f8a52 0x1fce35487f2852b 0xc524c1c7431305 0x1a546fa43158e9a)) (q (w 0x36c62d08eea9ac3 0x295258fc6a1163d 0x167c2b04a558d26 0x27e618489f88ac3) (w 0x2ffa244c6a70911 0x16bc70a4bff8182 0x203634c880c9b8b 0xf6202fc13b00bd)))) (q (q (q (w 0x1aac068413b9cd6 0x1cd43678ea081a3 0x2c564d78b1487b3 0x19fc50e821d0b21) (w 0x37d607983fc9bb3 0xc344e281f713f5 0x24c44298a2d0d1a 0x13346a24e159092)) (q (w 0x1afc3468baf1dae 0x1e763ce87f907ea 0x1fe64d5825f1c95 0x1b8a570c1e515c1) (w 0x10726a2c6c1094a 0x376c15b441d8bfe 0x1afc52d4e6b8582 0x33062718cc094b7))) (q (q (w 0x39d60b48e5d13f5 0x2b1273dc5191965 0x2e466b4e7f8e82 0x3a5e2e78caa99af) (w 0x2ad628d8e9f1569 0xf025efc46517bd 0xbc44d44e9f87d2 0x3aae28a8eaa9d43)) (q (w 0x152a765c42f0a95 0x2862767c547081e 0x16e43e94ed184d6 0x25e630989788fa7) (w 0x3b560cb86131db1 0xc9a76bcce71105 0x169c57843278e62 0x3b9e1df8a6e95e3)))))))))) (q (q (q (q (q (q (q (w 0x26fe13a82c3137d 0x211c51489c31255 0x8fc433492b90a6 0x1cbc3138ace9dd7) (w 0x3c4e0b3837e959f 0xaea78ac2f11335 0x25ec6114f1784ea 0x2712611c35d1bb6)) (q (w 0x24c433985eb1b22 0x2fa61228be89b23 0x3c6630b81930afd 0x177c225877f1805) (w 0xef61de84848eff 0x118429987310a99 0x942299c3f707f2 0x1ac4615425184ba))) (q (q (w 0x30ae00a8a6e8d63 0x33da78dc5cf17a9 0xcf46dc4f1d868e 0x3c8630889389e3f) (w 0x23a75ac4bf1d69 0x179c77c4f2380d2 0x365c5dc82a29df3 0x28a41a381970b56)) (q (w 0xf40dd45ab90a6 0x151627185449773 0x112c2f2838b0dc1 0x331e1fd8cc68717) (w 0x2a0a022c4370089 0x14742a444378a3a 0x365e1878cd28a93 0x320251cca391105)))) (q (q (q (w 0xc944414c819a92 0x101e2028406864b 0x11de23b8ec907f9 0x35262aa85c31891) (w 0x338626f8ce108f9 0x126a764c6cf0e41 0x16341e981b317ca 0x3742792c55508e2)) (q (w 0x1d044e54dd18c4e 0x32406687509397 0x2864793cbe1001e 0x3ca61a2826b142e) (w 0x2d406583430f3d 0x5c43c487870eea 0xb940f540b5801e 0x5c653d80088197))) (q (q (w 0xef2172ce2114f9 0xce4441434389be 0x65613981948673 0x1b7a1dec0bf1279) (w 0x5843c647758f66 0x1e260ad8c9c8f0f 0x12fc36e8e9d0909 0x1e7e2918cfc8f1b)) (q (w 0x220a3d9cd311105 0x1c1c4e242c18582 0x24f6187887c8e0f 0x3276348830f0e0d) (w 0x33f62a584ad0a99 0x3632698c1e50c1d 0x4ec2494e218c22 0x27140fb82829e57))))) (q (q (q (q (w 0x292c00441f7861a 0x12844744f2d987a 0x366e2628d9a9e5f 0x1da272dce5b1075) (w 0x388e2e285551c46 0x3cc6464849d1195 0x329c798874b05a9 0x20ec4f28e5b1076)) (q (w 0xf4c5f28a7a93cb 0x3a2425989929e63 0x346400480a907fa 0x171472d84711e62) (w 0x8452740a98aaa 0x27942e285550152 0x2dac3378d628153 0x13ec5168889050a))) (q (q (w 0x3584508886b10ca 0x2f1c43f83030d2a 0x22246b882828967 0x2e3423f84d1015e) (w 0x21f438a8a5908e6 0x21fc25984bf0992 0xc0c34a8897178e 0x940b080f91106)) (q (w 0x345c0f685550ae2 0x35f465386510ade 0x3e46a18629112a 0x17142aa8c4b0c22) (w 0xefc20d8c508967 0x17142aa8e7713ee 0x155442d800909f7 0x1554625870f0ca3)))) (q (q (q (w 0xe1429a8ca70e9e 0x2222259c5c50966 0x12cc2688993893a 0x345a259c5c50aaa) (w 0x39dc00449e58c1a 0x345c37586f310b6 0x11c468c863d03ca 0x3e46be86b309a2)) (q (w 0x2222375c5550b8a 0x1bce07c84b30066 0x312c37989630dd5 0x2a425985c50aaa) (w 0x12ce05484b316f2 0x2e3413e847918d1 0x1bae2e2855509a2 0x3982379c2b3092d))) (q (q (w 0x12cc44349f78a4e 0x2966164883a8967 0x61a259c0a90966 0x31443b482050042) (w 0xefc54d4b8d81f2 0x1d3a6a1cb8d1897 0xabc74484cf066a 0x2e3452c8ca71076)) (q (w 0xf3460685911a86 0xabe2aa85c50b1e 0x79459c870f153d 0x15542b88d170dd6) (w 0x1bae65380f90b8a 0x279475f81e5153d 0x105c445873d1942 0xabc6538ee90dd6)))))) (q (q (q (q (q (w 0x17142aa8b8d1a86 0xabe05484b301f2 0x2a7c2418a890ca1 0x2794241c1e503ce) (w 0x3e42e285550e7a 0xcc3a746eb994e 0x105c375470f91ce 0x1bac2418d168dd7)) (q (w 0x329c2aa870f0e7a 0x29c407c8a590b8a 0x13ec0c34483994e 0x1da407c8c51040a) (w 0xcc39e88e6840b 0x79c36a86508dd7 0xf541fb83fb13ca 0xf562e280f90aaa))) (q (q (w 0x21d457f8ecd10fd 0x6d41ea46519102 0x120c2c8858f181a 0x155465386eb040a) (w 0x3b22102c0f90b8a 0xabc10243d58a26 0x31a2102c0a90966 0x222a157c6d3095e)) (q (w 0x12cc1028483964e 0x22054c0a91afa 0x1e32102cb25075e 0x19cc5978d6f015e) (w 0xf344a743af82d2 0x11842a644af8c66 0x163e59f88828967 0x150456682210891)))) (q (q (q (w 0x2c7452584bf0a7e 0x28cc51f8841188e 0x9d416286930bbe 0x283c44b8a3d1a5a) (w 0x222457e887e8a83 0x25fc56c80db10fa 0x9d42a0898d0182 0xb1435c88970b32)) (q (w 0x221c4408241141e 0x221407680a9147a 0x1adc3a588868a83 0x1bae16488868dab) (w 0x31ac44046d58daa 0x22142a088830daa 0xc1c3d2454181da 0x2a42a0888c8e1f))) (q (q (w 0x351c2c381ce8a83 0x1cc444873d1a5a 0x22140548541112a 0x269c536454181da) (w 0x12fc52a458782d2 0x150444847698b0e 0x1e361bb8abc8a83 0x5c24a7c3631579)) (q (w 0x268401181719536 0x9f455d497f89de 0x22524f2ca9b02e2 0x1bac4448c6b0066) (w 0x220c44880a9111a 0x22e252ac885058a 0x22e60768a55093a 0xe4c50582150391))))) (q (q (q (q (w 0x5a43e68793167a 0x21f210ac2410b66 0x2bc0588a559922 0x2bc0598a5494b3) (w 0x22541808a5494db 0x1fbc52ac88d18d6 0x22e42bc82151dee 0x22342d982c51106)) (q (w 0x220444886eb0152 0x85605780ed110a 0x22545368a590ea1 0x2244054888d18d6) (w 0x220c45c80ed1102 0x1bac10a8149058a 0xac0e44215910a 0x29543f787931416))) (q (q (w 0x90444685b302d2 0x2a40578ef5042a 0x22e407688811122 0x221437582c51106) (w 0x122c4d9887c8057 0x856238897e8393 0x31ac44a802b0392 0x2a4440888d0dd6)) (q (w 0xb14441889101da 0x125a015c8b9110a 0x72615e8689051e 0x27223a8c0ed1101) (w 0x22e60b88009036a 0x8c15e84ad1a1d 0x125c64689e5051e 0x11c435b86b913c6)))) (q (q (q (w 0xac0918541110a 0x25fe4c68a32895b 0x21f46ab80bf1de9 0x14ec42f813f0e1a) (w 0x30bc44b850114b6 0x31ac5978887100e 0x11444bf888302d2 0x11c40108023097e)) (q (w 0x201e44685b30bbe 0x221c43e858f112d 0x300410a8d0312fe 0x2a6c40388950042) (w 0x221405484ad01c2 0x8563a8802b1122 0x2d043028ad91319 0x12b613a887f01be))) (q (q (w 0x11c40118c8d1cd9 0x1d444438c6b112a 0x2a444684ad1106 0x37c77088910056) (w 0x12b610a887f110a 0x37c46183650391 0x22e423c89e48393 0x37c0e486b9095a)) (q (w 0xac442821510fe 0x24c46b5402b9326 0x7262ef86930ce6 0x46210ac3dd0921) (w 0xac44543dd81f6 0x5402e402b8a82 0x560358463025e 0x1ae67e8e270a99))))))) (q (q (q (q (w 0x222a231c31b0241 0x120c01544ad9956 0x76e02c81da8907 0x1bca2a0cd310cb1) (w 0xa3e4428483051e 0x8a2c7cbd10055 0xf342ca46f3934a 0x1bac5e147518c52)) (q (w 0x52403c02b110a 0xff44e8887504ba 0x3b847228a5f13c6 0x1da443f87cd01be) (w 0xa3c4f58751178e 0x3bc435c84711412 0x2a444688810b72 0xac44284830b92))) (q (q (w 0x560768889100e 0xac2c7873b1129 0x56241849d002a 0x225a054cd2f1105) (w 0xac2c7872f002a 0xae120899c802b 0x1592076c2090c1d 0x2f6a147c26b02d2)) (q (w 0x17246214483859e 0x134c54a89d08acb 0x19cc4988a368b1f 0x2902307c5df0d26) (w 0x120c14f84f30756 0x2eea1d5c74b0e7e 0xc0c66544838de6 0x22e65e98890900f)))) (q (w 0xe2411b80d10169 0x284205aca29047a 0x1f5449883910a72 0xd1c664887310d6) (w 0x1a5400a88b9112e 0x25c416888830606 0x68c1bd0d5a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3172975101312455720964),(6,35667112162804547312754710),(8,37783101291044110716018729),(9,6789194545579405975685),(10,16711999542),(13,544755279439118145865691381904),(16,14429757573),(17,14765670533),(19,59244043621148172366184581),(21,111225787599531549271793705),(22,4685909879624235917343),(23,108203214755541699262726151),(25,139103724535895),(27,130868802688602808906743815),(34,15436669071),(37,7342659925882862485639),(47,5760432131980570209328342092644369),(48,1148557008704118973),(53,9445746390018483814557),(54,68009641239055924328562821),(56,1153045214564769952),(57,139103523110999),(60,38387564200851427920691238),(75,1071983720276615337),(78,130869245478019521155612691),(80,1153060607929073883),(81,8338914727846705537171),(84,136904768413748),(85,100067639189659),(86,968373436358566035),(90,39553148191220939580784585268396522950004354285589),(91,4103505915361204218941152709762555478475636777),(101,138001394286764),(104,616563961856258606071156580439),(115,9445818456959444590737),(117,23576857594774246954082331),(118,1135037413527748797),(120,783720903834050715),(124,127008962437301),(125,995397782834733202),(128,589388335341406211309560119138526701961222),(130,2576175538829464527169595507990557),(133,11806335077677747380245),(135,139103321989303),(136,544759509646406076895413289100),(137,62870636581021727692275848),(147,17531416839961858464342022),(148,34156213124694392430731296),(149,139103053660317),(151,67405289081771194986889352),(152,68010157743385838343037070),(154,67103463518288104782012558),(157,631418941572152479881505161350),(166,67103315912816914783772817),(168,9445602261634590695569),(181,89464348029139843910254597),(184,8523364151434700537988),(194,1753209),(198,4888516330822665503396764843049092),(202,2029371555881054167044),(205,314473646274736963223181254703),(207,139103053660364),(208,1031425481885761669),(217,628946084066479763374172848263),(219,71939646596776408078729384),(223,314474553264290111771061764137),(228,126035128889807458127020068),(230,833265998501306502),(231,628950013702623342921407717556),(237,70124191552762045392887941),(241,220455974060076),(244,1080966726785761424),(248,27203708975711765798461486),(250,881448370804924729786653712429),(251,940927521831035346569444827156),(254,12819341489),(255,75566460935595447331471538),(256,4787215711312213245700122248380584),(258,66497856775239681491214470),(264,1148557009174143198),(266,103367511432038389123686422),(269,4686022490505305563183),(272,4868293345967529398097962876371080),(279,132504104681649),(291,33852284393686771224117264),(292,77380144848943670346965168),(294,106115355779217),(296,132503634845841),(300,108203546837467422882455593),(301,1130504673687797908),(305,8892402629996791210129),(307,11363757328498919055401),(316,66498668580611457920770182),(317,42540427859498684541034913448173207702),(319,1121499673590669476),(321,1387141674136010772),(325,14130714927699797540944),(327,257522057164172480027539349524),(330,9408970008105223291046),(337,1396149973036613654),(341,11437373169107428777991),(342,2576175538829575279709225532833823),(343,8523427207879213932722),(352,106115288719412),(367,130870721258093759498174490),(369,9445872497405053116589),(370,7748766872050815147554488925798470),(371,591805161882311353947127013526),(372,2031830),(373,11363739315200122454036),(374,124258908332187),(382,4612104896077780860957),(392,1085494519158989007),(393,38385719337267581029810204),(394,72846082535910472374550687),(395,106115557081245),(397,103915996954781),(398,139100905971886),(399,9445872508950931685533),(402,139101174472756),(403,9408965514403012599967),(404,1139536065151377593),(408,1139542662422372509),(409,9408979020801432281245),(410,123709756727446),(411,5111711971772587458231506138464396),(412,77078282130749906077515828),(413,1135011022027219100),(417,123708816654469),(423,1947346557761733558664032065798188),(429,38085258778803848509489182),(431,9445872508950931841197),(436,108203214782563847118823494),(437,1148541613930717359),(439,105015642783903),(441,9445881516149313994911),(445,1148555357825917087),(446,633902378470167539337812926622),(447,224851335888900),(449,1144019320927789214),(451,108505778346419773397311553),(453,63145794036039534116643751904680615969),(459,9445746393866841890961),(469,192332978742170759100839949644840723672663334925205640),(471,1032479775680835256239520129065),(474,5192774759006483017719016221106277),(478,10537312390),(487,999917328669073543),(490,1153061707440677054),(492,1148550411634614491),(494,4482878044082744748514611005898892),(495,77077913344508114605678737),(498,122060220588179),(500,1153060606586691772),(501,57733181584613656612864136),(504,1567320846489067548),(506,224306412503116),(512,933444573054567718107344601165),(513,9445872508401713160401),(515,14020088513050675093573),(517,15385147562957692182545),(520,68009641311112967805321352),(526,72845898136035275568423052),(529,93094113946121203903537172),(530,28715308972093318854197292),(532,1153060608667254963),(534,1153045214430617760),(535,1153061706769506511),(536,68010194853064910488985750),(539,9445881516150522241184),(541,633901773527709959895014408364),(542,131402243891334),(548,16107307089),(550,299616552193046385068060434461),(561,66497598583873594096517260),(563,1080987069898653895),(567,1801492083522560018),(571,1013428127752880263),(577,1026936177587101844),(580,314470925933374893678213390389),(581,85768417058849),(596,1022574140041488767624826994738),(597,3505268729207736336405),(598,136905372794976),(599,1153061707843297487),(600,1139548160517578940),(601,9445746396615486472337),(602,8892371100950639263949),(604,14698111124),(611,3542193746400837730332),(615,1139534965237276850),(616,8560329705974398378119),(618,1153060607929049303),(619,123709890871453),(621,120410617389204),(632,9445872513899338244253),(633,1135030266232430748),(635,1783495277937418316),(637,9298280541413728624773),(638,14093884496543895789647),(639,106389051208812818512216095),(647,192968183365676),(665,5050877131732676331477609806545041),(672,5111763979158803083382923770331311),(674,1013431975908974737),(676,77380661380305079072579744),(681,218259904036963),(685,8376944686985294753913264056713253),(687,114853413662641073013882917),(688,943345977527278481473954160721),(690,136905372786881),(691,107602810183476545084489764),(692,1085491219013312672),(694,128107198849172),(698,1031430430359216309),(704,111225344864161882050388047),(706,77380587570808036982833302),(707,126038633730647414276530217),(708,8523364137141049639047),(709,314474553190408538990240464925),(710,8560320698772861632646),(711,8523409193480436203668),(713,824246153117745284),(725,7647018130938571280943393435738153),(752,34156176249234388490338350),(760,933445177517486532621052477519),(761,1085497268072390852),(766,819742003734659205),(769,77380587552798587014054061),(770,7084378487253365866644),(771,2576175541247722071355509870936124),(773,1720444882952609847),(775,126035128889807458127282244),(785,7261734054629726861080875672330310),(786,38085295888475773427105836),(792,1139543212245655721),(795,3984960646211910934569),(802,933445177628180501811991920693),(803,765085332285368784425711026229),(808,594261999571226061842854633537),(809,1139547611097506017),(810,9445818464106941382829),(816,864795044384989340),(818,108203214814092343112425542),(819,314474552304843223513463832608),(822,1720444882952806462),(825,3416421),(829,108505778175259344835493919),(830,130568490055422470280331314),(856,631424987086797864001653383302),(865,4612240023311276949550),(867,69520835582720337681768598),(874,136904298651712),(876,126035128867289459990233148),(877,5111763974927156791759565879345288),(882,1711436585126035516),(884,9408884439714182652111),(885,136901614297152),(886,11437553318590417354790),(887,15385579921719079895100),(889,115462546628741),(892,1080995317175402687),(897,7748506937589557275769059312255070),(899,314474553374993101358751350844),(900,1720444884026638398),(901,38387453479834795660148768),(902,3449189),(903,15089999637986056552494),(906,8707908163813708087502),(907,923345687831535751),(918,9408924972110761935017),(923,9408924951217289207968),(936,8892375605649576943782),(937,3481897),(938,1085493419445690537),(939,218254266122244),(940,15237542063728671211558),(941,222652312633348),(942,130306960736462),(943,6789226077373397647508),(944,126035128903311657187844116),(945,314474553190408538990575878175),(946,3514653),(947,279807093712908628154984661040),(948,126035128849273409461723177),(949,945851176566060885467527635054),(950,846777347407683748),(951,3547409),(952,124826092160020613624643610),(953,108203214755541699262930991),(954,20771662175345689966629207120894263316),(955,1693419988264484965),(956,3252503),(957,9408965508355497320620),(958,292173496529775496914805170198),(959,37783101295547713229266992),(960,3547421),(961,117661570228361),(962,3547423),(963,11363937525265336819765),(964,1153045214564720797),(965,93696104915636158239940630),(966,9408879910273146044591),(970,3449129),(971,11437373174605322436639),(972,3547433),(973,126941712344346214680379418),(974,517250301749860366105474200595580567633966),(975,140202431144086),(976,1148550411634647206),(977,222105241501740),(978,224854020571180),(979,1148557009375387855),(981,125908846616709),(982,257522055762161382530610438152),(984,15790975927630359339028),(985,100616656429108),(986,38385793119740276106379296),(988,3137847),(991,3137895),(992,968375087236694163),(993,222657145061452),(994,1787978535861379090),(995,14765670421),(996,11843278096073809510408),(1001,10920927384338698674184),(1002,3547457),(1003,3318109),(1005,3449161),(1006,3514697),(1007,127243944051482240049889330),(1008,38388006967746293204910118),(1009,217709342736460),(1010,140754468872411),(1011,8458398706495535807934369781587988),(1012,940903648091924295048869347388),(1013,2535600817613557656686691864543261),(1014,107598382910851808959569961),(1015,126034354072493372836585513),(1016,3383639),(1017,103669226418631032005124134),(1018,3514711),(1019,3023159),(1020,1026926829791813737),(1021,314473344264642967556124311583),(1023,31133566489222998084861974),(1024,9371774752393350267028),(1025,1134992872366907445),(1026,13023973324872827199510),(1027,11363757335096324431892),(1028,2292179711696774801765023678332960),(1029,3514721),(1030,63478344906699133715565043604680835127),(1031,107599010140684363347304516),(1032,6247269378149671555080554283057156),(1033,77380661434356521609183406),(1034,2353039321117269878901727427895332),(1035,2576175540341064627155384631164976),(1036,3481957),(1038,255046176052570540550318596104),(1040,3449191),(1041,3481959),(1043,33853944789819433645621292),(1046,8523395679382683246727),(1047,6247269378149671555078905619709958),(1048,126457663250599),(1051,2393604140929220610521119093817382),(1052,3481969),(1053,136904701681848),(1055,124826092412252981700476978),(1056,68915560935102388437680265),(1057,4612194980714644938793),(1058,11437373174605322534943),(1061,136904298733751),(1062,14020088513050473963580),(1066,1040457421293019305),(1067,140202833862860),(1069,137454121574547),(1070,1153061709319733421),(1075,257511175503540295367743766536),(1076,9445872496305608630460),(1080,14130642861308592652320),(1101,3651220004337564696208417439096887),(1108,1139547611030364308),(1115,8597047495454515265576),(1118,131956831748201),(1120,9187491980684071280797),(1122,309513120224685469469543284740),(1151,131956697014313),(1155,131956831232041),(1158,1157562001888608368),(1161,2576175538828136249009048058765332),(1163,11437445230550093045801),(1164,828761848849604741),(1165,855785096552554646),(1166,6936804533563372576901),(1167,14093884498194169839678),(1168,314474553079768621790184005663),(1169,6383316631413488566420),(1170,140200686117036),(1171,108313439240333),(1172,1148536116574019782),(1173,933442456770242035414397665302),(1174,3383607),(1175,14093884498192760234015),(1176,3416445),(1177,1071984270166614182),(1178,14093884498193834369086),(1179,1153061708313116883),(1180,13577312605487772336169),(1181,14020097521898996146236),(1182,85770296074293),(1183,38388006895667805359087654),(1184,16846127252),(1185,1139547610292166804),(1186,11437512784544503603222),(1187,4464580473187998277652),(1188,8486470663285670854790),(1189,3383679),(1190,3137917),(1191,8523265057949247488175),(1192,2535603292889062664220725840937040),(1193,1148557009912430812),(1194,1724945185656176744),(1195,1148557008704340161),(1196,1017933926738911410),(1197,1157562001888608320),(1198,29017724957496355706208286),(1199,77078356138423477673042079),(1200,1148541614803132575),(1201,140204713124072),(1202,309521886338902304169849667620),(1203,9408668240540568117398),(1204,101709120978984),(1205,2892097),(1206,250083535267882063511752671273),(1207,15827743316089871400992),(1208,101712879157288),(1209,9445881522749269713084),(1210,14093884496543291547703),(1211,38386863053417298511839264),(1212,38387564200851425773150249),(1213,106115355779241),(1214,633901471333153050184327233708),(1216,12987512183940916576288),(1217,76473450466229845700911272),(1218,3320765255823988736044),(1219,7932928714643804070023),(1220,846777897163399315),(1221,103366442524819),(1222,12147925126),(1223,77076068480927015890034836),(1224,9445872513898734166197),(1225,1753185),(1226,14765711508),(1227,9408852893621573304462),(1228,855785096552300691),(1229,299617157098853693286393544736),(1231,31131979875570177766735876),(1232,16979828883),(1233,121510666289309),(1234,14832746653),(1235,3416373),(1236,9445872508949925167261),(1237,131956697145449),(1238,9334881264245931032604),(1239,140200551833772),(1240,38388006850631808615448607),(1242,1148557009912398008),(1243,59487313999912299240833095701996822626),(1244,1153060607592603709),(1245,3449209),(1246,314473344264642967556929617951),(1247,824258248953725061),(1248,13577366650332836798481),(1249,3383655),(1250,14020097521899533074492),(1251,14093884494344469831742),(1253,9335137992517187403981),(1254,519972560685230351204675234091710829395999),(1255,567521729212481564),(1256,119860861976724),(1257,86867928686625),(1258,8449613206687204286623),(1259,314474553079777614144353992736),(1260,292173496603584993958035767328),(1261,4686036011203080978492),(1262,309521886338902304169849552916),(1263,14020520860264573075516),(1264,940931148534693700615275003949),(1265,14899929238),(1267,33854018585810625662386222),(1268,2576175539735826751410799137669158),(1269,136901613240372),(1270,10921215642752396894246),(1271,1153061709319880926),(1272,38387896201690914952200230),(1273,9664012297),(1274,19647369106213181461676036),(1275,77077101530108795473338518),(1276,37782916774043986040168465),(1277,11363716799950899028004),(1278,107598936367221066481573924),(1279,1031424932129874068),(1280,11437512784544503603238),(1281,62871706505693199774892168),(1282,11437553318590417379366),(1283,99516339626118),(1284,9187302781114833707069),(1286,1121500770886664244),(1287,1148554809278128309),(1288,14020097521899197399100),(1289,8855464076159572877366),(1290,37783433390982034291671069),(1291,37781330218939061262123040),(1292,287221736446443471758726266900),(1293,126459139006569),(1294,140204578291884),(1295,309521886338974364513270726688),(1296,37783433354935644281241632),(1297,38388006967746290789048373),(1298,549700692219197856098387468438),(1299,846777897297813668),(1300,3547447),(1301,1139543211641413806),(1302,3547445),(1303,14020592917858611003484),(1304,8449437548707872874653),(1305,1121496924677243028),(1306,7261870196599025378302320429162534),(1308,106115557081140),(1309,2924841),(1310,136904298733749),(1311,828761849185280148),(1313,1121500773102297238),(1314,61146779985817827149719797685241200684),(1315,1720444882952634419),(1316,7084410015749225414812),(1317,14765301893),(1318,14093623317),(1319,1044961022799282309),(1320,2031703),(1321,62870636653085369849487502),(1323,9445818456959444811983),(1325,14020097521898996146268),(1326,14020088513050473570349),(1328,623979815286658158755778363540),(1329,314474553079800153585719427120),(1330,2576168112700828905866535981408297),(1331,255035295425001063863829135382),(1332,1121523314164293758),(1333,123709487833238),(1335,14430011540),(1337,37783396483986938697121852),(1338,14093884498192089227295),(1339,1148550411231920335),(1340,633901773896658357116427010258),(1341,1040449725516660871),(1342,14093884496544566927454),(1343,314470926191642825358326612016),(1344,2576165636215955190222519139557405),(1345,9445818456959444705440),(1346,117660630065216),(1347,1144019871287582878),(1349,117658348609669),(1350,66497856833787026402869393),(1351,86869941952575),(1352,3121509),(1353,13171538285660035973180),(1354,1040455223410835663),(1355,123709890969806),(1356,14430027926),(1357,118209782145156),(1358,7342632904285098229892),(1360,38387490413869084560539692),(1361,11806479192864413949969),(1362,2576175538829538314154138227048489),(1363,103367511454560235886788630),(1364,9408924972111030050985),(1365,3732416506929978754610264835981447),(1366,287236245327382478658266857508),(1367,1148557008301646014),(1368,1121528813467394217),(1369,108203399286036679835312198),(1370,9445746393866707402911),(1371,9445818456958974943392),(1372,9445746396066401747101),(1375,1040449725516734599),(1376,77378373745326616365760657),(1377,9408654724793481027741),(1378,1153060608667295932),(1379,846777897163235461),(1380,1044962122310688903),(1381,2576175540341064600133237111128112),(1382,2576175539736601708340870654853168),(1383,77078208564476386293039201),(1384,77380661366797577248817318),(1385,1044961019980849285),(1386,125909182554260),(1387,302206466937805720125092042900195741319176),(1388,8523224525002509566087),(1389,108203214782563847118708774),(1390,38388007003775639509983263),(1391,2941239),(1392,1135012671898640540),(1393,8449437547608159715461),(1394,77380661294714143680905388),(1395,828762948898250902),(1396,76473819184913246393303190),(1397,108203214782563847118823462),(1398,1148541614467727510),(1399,63477898356985088577031112086896042078),(1400,111225861386506744732450857),(1401,89469365737213464821440548),(1402,115461677007078480159907902),(1403,66497856797758229383905413),(1404,1612345298226176038),(1405,9335183037310157815977),(1407,131951059410985),(1408,6494006103054195196039),(1409,1121500773102297223),(1410,1035951624051941510),(1411,139103322128532),(1412,1153045214429700129),(1413,139101174472878),(1414,127008962322565),(1415,70126147164342885991891080),(1416,1153060608466002139),(1417,14093884498194169970750),(1418,9445881516150320717996),(1419,8227819882754733834302),(1420,9445881516150320627871),(1421,14093884498192089202719),(1422,125355601207437),(1423,124826276857169123924820030),(1424,14093884496545103724606),(1425,67405547475812460155519110),(1426,8117414157133615865989),(1427,136905372786913),(1428,846777897163571333),(1429,309519165702428369790305640480),(1430,4624934140076169162931527503552660),(1432,314474553079768606944965091376),(1433,139104932602037),(1434,111225344864159682825822285),(1435,38388006967746293205229633),(1437,13208440776058035019846),(1438,11806425149670160670752),(1439,4685909879623765975069),(1441,1117018059497611305),(1442,140204712927451),(1443,9445872508950931742894),(1444,1026918033095172228),(1445,108202698242201285109932073),(1446,14093884489946423025695),(1447,120960373399709),(1448,139102315258013),(1449,89464680079549715785760804),(1450,120960373399685),(1451,968361341193601156),(1452,33854018585804027250196524),(1453,15302303891),(1454,6383334645262242160775),(1455,869299193969549462),(1456,14093884494344268242975),(1457,9445602263832203878449),(1458,68916889231285583149793437),(1459,120960708944029),(1460,14020088509750529458235),(1461,1040453574142976132),(1462,14093884496544902029359),(1463,74960485212607560323203220),(1464,14094708658021262041135),(1465,1148557008301383839),(1466,123709488029855),(1467,1148557009375445182),(1468,139104932995303),(1469,14020088509750529499195),(1470,108203214755541699464142895),(1471,11437841578103627202598),(1472,77077913376038260135559344),(1473,107598678076773038438522948),(1474,139104932995301),(1475,120960709066900),(1476,14020088513049668231213),(1477,11806488233050628382752),(1479,7932955736241568268447),(1480,118207567093831),(1481,115457101795695840645996606),(1482,1720444884026351671),(1483,9298167939327006572692),(1484,1148557009375469775),(1485,9408979020803177095327),(1486,33853944789827131569438764),(1487,2250741493063529701382),(1488,869294245831614633),(1489,1148557009375109293),(1490,63473212942076378570752009616767696940),(1491,1148548762098712766),(1492,999917328870596740),(1493,126458737123534),(1494,7261652348470038079608838326902822),(1495,37783101318059662709833774),(1496,1148550411030372524),(1497,1153060607593316540),(1498,2535581006341135292622127065735221),(1499,89767428043307229095829545),(1500,1035927981531652233),(1501,125358419640452),(1502,1148557009912176828),(1503,314474553264218049226603929629),(1504,38388006751547119590703133),(1506,8191322758107861598354),(1507,4686035998006323879967),(1508,1824027674583752780),(1509,115759001155155279460483110),(1510,14093884496544365289527),(1511,14429167637),(1513,140204444623079),(1514,140204444623080),(1515,7564052382712339865754),(1516,111225787599528250737033264),(1518,4624854909797813294788254985568404),(1519,72846082454832482526281868),(1520,292173496603584993957834391574),(1521,14020088505353087230043),(1522,70126220951332925597876375),(1523,1855518784765689888),(1524,11806479219254303629329),(1525,1080995317645164735),(1526,38388006967746293205090369),(1527,93699942342885263777652774),(1528,7727890247903576009709022910128169),(1529,98966516703367),(1530,14093884498194169970782),(1531,1153061709319905485),(1532,828761849185288349),(1533,38387453479834794720493599),(1534,4685968444011913281567),(1535,68916889132202542184530077),(1536,139104932602040),(1537,13134644787616005505101),(1538,130307430326404),(1539,11437445232199360462895),(1540,7674638256168252850309),(1541,140202431144134),(1543,14020088513050138124341),(1544,131407076188294),(1545,131407277514886),(1546,123709890871500),(1547,15101305038),(1548,123709152673988),(1549,981886983952621719),(1550,2576175539736601708340871393149008),(1551,139104932864184),(1552,140204444491960),(1553,477902588161269455430951698565),(1554,9335178533710866424028),(1555,1139547610292166844),(1556,9445872513900143747292),(1557,118210654445701),(1558,14020520895449146540148),(1559,140204444229816),(1560,107603142224867673034735684),(1561,314474553079777614144354091049),(1562,139104932995256),(1563,1148554810352271544),(1564,111225344855152483302244369),(1565,1035946125889290374),(1566,14765432979),(1567,59485346415513798543873614750517936172),(1568,14093884491596093440062),(1570,126455112474729),(1572,8892375604550803300525),(1573,1031442525389774999),(1574,1085497268072390820),(1575,1121528813735911607),(1577,52896666541324006669254792),(1578,69520245219352135872135336),(1579,1121527164602982497),(1580,38387195256937462955900969),(1581,314473646385435442613838397520),(1582,14765711556),(1583,1035925232349929606),(1584,8412661152499820060804),(1585,8449437547608159789189),(1586,118210789040263),(1587,107598678099293235598630948),(1588,1126026915805282482),(1589,4612194980714980483113),(1590,9187491980684071280800),(1591,10920940901734180749329),(1592,120960373203077),(1593,1126026365982359730),(1594,9335137992517186986129),(1595,9445881521099398504670),(1596,9445881514501254799550),(1597,9445881516150522241214),(1598,1873563973359403112),(1599,1153060608667033757),(1600,77380587498737247328641172),(1601,9445881514501254660255),(1602,9445881516149314142367),(1603,136905372475575),(1604,9445746397715132317841),(1605,1607818055877165076),(1606,118211594543254),(1607,139102650998932),(1608,139102650605716),(1609,14094540948),(1610,1148544913002610895),(1611,140202162643094),(1612,11806208975237504294929),(1613,8301967182756440096913),(1614,314474553374993096960435986461),(1615,14093884498192558989367),(1616,140204444549345),(1617,115759001155155279460712518),(1618,136905372737720),(1619,140754200355045),(1620,136904768757953),(1621,136905372795105),(1622,2576145827361938025335411807076393),(1623,9445881507353287975057),(1624,14899929286),(1625,122060220809351),(1626,14899929223),(1627,28715419661567709145317420),(1628,9335137996365948010660),(1629,118211594215559),(1630,2353039321721917269672125079879748),(1631,1711436585125765173),(1632,1148554809277931677),(1633,9445872502354197823694),(1634,1139543212782297220),(1635,9445881515601102094555),(1637,11363757332347545362452),(1638,93091568047714663261249556),(1639,9445881516150320914622),(1640,138003609215111),(1641,11363739317949035880468),(1642,9445881507354093740240),(1643,14765236371),(1644,77380144857966262831538351),(1645,11806488200064943972400),(1646,9408852908469007302810),(1647,999917328870293636),(1648,1153045213759512736),(1649,9445881507353288368288),(1650,140754468610253),(1651,140754200043701),(1652,8302034744997187920017),(1653,11437553318590417379350),(1654,13577312605488242237457),(1655,1135039063399170237),(1656,122060489285767),(1657,136904701313193),(1658,111225344864159681416273961),(1659,11806353092076257116189),(1660,77380661380308926557970608),(1661,8486502191235264528518),(1663,15975389310328519335968),(1664,9335137994716412084412),(1665,140204713124024),(1666,1139547611097530552),(1667,140202833797270),(1668,139103322128580),(1669,1040432131384615062),(1670,1144037465621373086),(1672,846777347407683732),(1673,8301958157414907936913),(1674,38386715538020300621275180),(1675,71335183677961894102401192),(1676,8560329705974398599375),(1677,131956831363177),(1678,9445881522748464226476),(1679,1153061709319749852),(1680,55617081717386495296446597),(1681,6789194545579406041221),(1682,14020088513049064284205),(1683,51509349549918677013035279974718914564),(1684,131957436235919),(1685,11474383756343523115049),(1686,140754199961781),(1689,2535600817613557656686692804059165),(1690,11806208975238309601309),(1691,950360688592978068),(1692,9335097462319832539309),(1693,1085491220019945617),(1694,136904567095465),(1695,1693419988130267191),(1696,13872514559911377379369),(1698,14020088509750731038780),(1699,139104932921569),(1700,1085494519158710445),(1701,139104932602039),(1702,11806488200064943783967),(1703,140204444229815),(1704,14093426709),(1705,9445872508950931800237),(1706,9335137996365679403184),(1707,107599010140684363212816420),(1708,139103322169492),(1709,13872496543863466238055),(1710,13245334269153927553118),(1711,13134545706772720951337),(1712,15385147558008749203492),(1714,1612349146651205719),(1715,12147925020),(1716,1396163716931960851),(1718,13577312602188096593959),(1720,6267579042081556650615579479605292),(1721,38386900045993434027507756),(1722,11806479192865823432752),(1723,1013429776953213073),(1724,123709689569425),(1725,139104932995304),(1726,136904567087273),(1727,819750800968704151),(1728,314473344264642967556124303389),(1729,139103322169540),(1730,1139543212379906212),(1731,2031713),(1732,139103322169477),(1733,9371954918371362455710),(1734,4686036011203483729982),(1735,1040435979809628329),(1736,8458079279276121550873565743300653),(1737,123709488013469),(1738,31131795439656287464644612),(1739,93091900341310668878880788),(1740,4021822604766240948252),(1741,314474553005990655443782287404),(1742,11363649245956354228265),(1743,93998336402091954315771942),(1744,314474553079777614144354091056),(1745,8523251546600273862791),(1746,11363757363134139375652),(1747,124826276857168573564903465),(1748,1783495277803135052),(1749,14093884494345342033979),(1750,11806425149670295044137),(1751,14020088509751603486811),(1752,31133566403653505653219348),(1753,2535581004225219883821356227608620),(1754,855784546662424726),(1755,14093884498193834369118),(1756,4686036011203080994878),(1757,11806479219254303899693),(1758,30829748429675369062522886),(1759,1819524072808636460),(1760,122060220309636),(1761,108203399286036679835312166),(1762,933445177628180510611306487837),(1763,71946858883413538964472055771764768809),(1764,11806353092076256960529),(1765,250091091644622525645348741157),(1766,2576140873485865556092630396928030),(1767,569519520464782982939780833430),(1768,77077913371531361771774111),(1769,114852565098911131977130029),(1770,14020088509751603241019),(1771,11363649248705133256724),(1772,77078282337941882249027756),(1773,106115691372716),(1774,7121271975400583823510),(1775,11363487112520941248532),(1776,89464532510089730620424200),(1777,1117024664285020265),(1778,886400735498763035595321565225),(1779,77380587539282838114705577),(1780,1022576255735541137062188507191),(1781,106115288703030),(1782,106113677393950),(1783,111225344855152482161532969),(1784,1612420065151197271),(1785,14020088505352482988085),(1786,927853684095951003),(1787,1153061707239112815),(1788,79169199546399),(1789,11363613213309903577117),(1790,7121262956101197283358),(1791,1031427681043259561),(1792,1004404982089474194),(1793,9445872513898734067886),(1794,99515802632220),(1795,5192928280801130306443336580513926),(1796,111225344837137533896097839),(1797,1085491219885859022),(1798,115457101795695841719599151),(1799,76775645023141753464930473),(1800,93091568245876895357747245),(1801,945882908765622199109221318703),(1802,113945944534689999508381741),(1803,1139536065151516876),(1804,314465485176778209904411656236),(1805,8892375605650314879142),(1806,9335137992517052792977),(1807,9335178533710396661980),(1808,8818115693113439486014),(1809,76171514195261264894460068),(1810,3023169),(1812,38386973868998526354579500),(1813,115457101795695838296924199),(1814,1148554809681158351),(1815,13208440776058035019863),(1816,126457864577158),(1817,6752310067929776644246),(1818,1153054010859167904),(1819,126456051982423),(1820,1153058409174016169),(1821,13245334264205454065726),(1822,111225344864159682556985361),(1823,139103322218702),(1824,115457101755155197461012511),(1825,9408879935013768323241),(1826,596757225156310956348273844374),(1827,123708883902597),(1828,314470925933343354736255344681),(1829,125355600846953),(1830,131952670613609),(1831,124826276857169123925016614),(1832,8523220018653901873302),(1833,38387564200849226951163935),(1834,14093884498194371297374),(1835,911231467998003576728762228781),(1836,108202919607636518030991401),(1838,11400551763843150684201),(1839,1130507972356915350),(1841,886403455692537632954362814505),(1842,1139548709736685772),(1843,76775645023141754001875113),(1844,11437661439067005837365),(1845,7121267470701444825254),(1847,16980353230),(1848,1835095),(1849,140754200043703),(1850,35062649252999981638787113),(1851,1044961022799741061),(1852,67103020796430335752716433),(1853,1148541614467727495),(1854,13577312605488510992461),(1855,1139543212715417788),(1856,11806208965891655467037),(1857,125358352932996),(1858,11363716799951167463444),(1859,14093884491596093415511),(1860,125908712800453),(1861,314470925933343350887830331423),(1862,77380661434357069687218333),(1863,93696437024583479422476329),(1864,810733704968315012),(1865,8458398706495536010598005502025769),(1866,139100301344855),(1867,136905372770529),(1868,86867257516055),(1869,36573843236356081890598931),(1870,107601666449312979251273769),(1871,9445872501802562715780),(1872,9445872508949924913213),(1873,13208332683068834242601),(1874,15436030057),(1875,1148554810352247009),(1876,633901773084934054530061344917),(1877,1153045214363123871),(1878,126113435359428612),(1879,1157564208629350464),(1880,287231407963689860433635999773),(1881,1153045214363574432),(1882,14020592970635504754809),(1883,14094316844858378477599),(1884,38388007003780587983790142),(1885,4686036011203685048382),(1886,309520675531379683284700364822),(1888,93998668456996079970009126),(1889,122060220710935),(1890,9335174022963003924637),(1891,1126024165750923445),(1893,77380661308245835431665824),(1895,1153045214564819104),(1896,287221736446443472858439221268),(1897,55315034761450421757214855),(1898,314473646385417427662821318697),(1899,140754200043572),(1900,314473646274736963220564008998),(1901,309519165960660268824102510624),(1902,11806208974137992667153),(1903,9187564042126802657476),(1904,120410952949910),(1905,96718677764131257546350633),(1906,1040457422702567571),(1907,125908510998661),(1908,131406069620886),(1909,257511175503508768520681955336),(1910,6936696433976968110220),(1911,2576175541549990419747866755711056),(1912,127008022913159),(1913,136905372770497),(1916,13577366650331427348521),(1917,9372081020809457844379),(1918,314474553374993101358751350876),(1919,8855446083757739270353),(1920,126458938482903),(1921,2576165636820861038088427181686846),(1922,108206203191135883687157858),(1923,140204713058509),(1924,76775202269755489448607876),(1925,14899970263),(1926,1144046262788145343),(1927,314470925933374897526839713823),(1928,70126147164347284642439316),(1929,15089675365617135403014),(1930,467977909209871162575600205856),(1931,828762948898177174),(1932,886400735609443500039457857577),(1933,140204444623077),(1934,96718751479049958212427805),(1935,7047228262037322530910),(1936,13577880060690088460329),(1937,62871706577752443885592718),(1938,42207857218949957509673973638808010898),(1939,160624078421806672051872830817179434975253),(1940,20771581045694277783865988557075374108),(1941,5172583969359515909114002351997062),(1942,120958427111558),(1943,125358687854692),(1944,574474002033395903085571014791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742599,get4 s2742599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2429289a319ad 0x2afc3a886f316d6 0x285443f818f10fa 0x1afc1a3802d127e) (w 0x22242388bd3112e 0x5434a830301a2 0x6f435689710b9a 0x34632082d11106)) (q (w 0x3460688b791129 0x32444d080bf0011 0x3c05880008713 0x25d2000ceb11432) (w 0x278c00084f50cc6 0x1f2c06380311296 0x122c67b87b517c2 0x21fc55f838910fa))) (q (q (w 0x2224238826b005a 0x600a83470d4a 0xa9c30887b91699 0x2afc063859510fe) (w 0xe2453d8cbb07a6 0xd1c000830110fa 0x11c44b188970d4a 0x220c13580331112)) (q (w 0x277c4ca43d3802a 0x19a43e680af1262 0x51479483911432 0x1656181869504d6) (w 0x16523dac52d16d5 0x1bcc3da887f068a 0x11c464a801510fa 0x2e5c063879e8b2b)))) (q (q (q (w 0x286433480af0efa 0x14d41358345142a 0x3f423883030d2a 0x8c40ed477d8292) (w 0x1f545f4839510ea 0x22342ef8df310ca 0x124c586802114d2 0x1df443f852d0f6a)) (q (w 0x1c042ca84c90292 0x222423886b30e9e 0x22541818535002a 0x34444882d307a6) (w 0x25c416888830b9a 0x34624e81bd0d5a 0x252c2c886111799 0x28444f48859031e))) (q (q (w 0x2d414241db8d7e 0x28b41c8838f0216 0x36a205ac26b0faa 0x1b8464f85530bca) (w 0x2194439867d1276 0x11ac34281db016a 0x1a9434a826b0af2 0xc0c1a389130d7e)) (q (w 0x20fc2478cea816b 0x219442c854f1452 0x138c50881db1136 0x9ac05a847f097e) (w 0x2bc35f86a50d2a 0x220c18183471226 0x42e6498c14816b 0x22242388a95132a))))) (q (q (q (q (w 0xd1c48980af016a 0x224444a88970606 0x2c9c359873d0e62 0xb4444180d11116) (w 0x6f400a86ad12e2 0x33aa05accf30b9a 0x13d406387090f72 0x3461a38493092e)) (q (w 0x222a0edc42713cd 0x2d8c32743d39952 0x153427a8441123e 0x21ac43e84e30f12) (w 0xbc41d7830f106a 0x11ae2ef86a51086 0x7a4247ce01023d 0x14641fe85330826))) (q (q (w 0x33043c4842d0a9a 0xec443e84e319ae 0x7a63a582f1061e 0x2224067866b0429) (w 0x258462e84f510fe 0x19dc37384bf18da 0x1fb42b183b70ce2 0x28b43f8881910ca)) (q (w 0x1a4c6ce87a90f5e 0x8560b4826b0bbe 0x7a42098361091d 0x10b42a6851307fa) (w 0x138c66b8cc10f12 0x854178830f10fa 0x220400a846b112e 0x1adc1678883016a)))) (q (q (q (w 0xc3c3d641e98e96 0x56c4f98aff10fa 0xb3c44181e902ba 0x1d2c440888d0d6e) (w 0x17242cc80b5002a 0x1724448888b0b8a 0xca460f41e987a6 0x225444583d30b8a)) (q (w 0x3aa416a41e983d2 0x13844548c1f194e 0x2c9c00a82a10e7a 0x2cf436c87cc842b) (w 0xf0423d8ce10272 0x30c2d985df076e 0x21fa1e9cc6b1106 0x19d4224884502a6))) (q (q (w 0x24c441c86e11bde 0x1f2c3e687d1125a 0x177c3498139167a 0x21fa209c8910b66) (w 0x14843b3846b868a 0x104c2a685470882 0x225c1e98c5d1112 0x30443e83091662)) (q (w 0x16cc2ef8241002a 0x22444468c6b1106 0xf4e05a8881164e 0x10b42a6840d07f9) (w 0x2bcc51d8d5688f7 0xa7443e816102b2 0x11ec20982f10612 0x22243448473076e)))))) (q (q (q (q (q (w 0xf4c4ca847f090a 0x31ac44185b3002a 0x22045938891111a 0x147464443d3816a) (w 0x3b6c44b88750272 0xff4184858b13f2 0x134c27184df10fa 0x90400a83d3097e)) (q (w 0x177c34980b51102 0xf4e5938891111a 0x5640a786511111 0x21f42718d9317fe) (w 0x225c59882f10612 0x90400a83d30e62 0x22444468c6b1106 0xf4e05a8881164e))) (q (q (w 0x7940c789ed1c45 0x1c1430881b70b22 0x1f2c3e7894b0f2a 0x1a942e285550542) (w 0x116c2a241b7802a 0x3c441e889270366 0x163425c86891d12 0x47423f8121090a)) (q (w 0x21f427180c119ae 0xe4c17883090272 0x1afc2df81b7071e 0x328416a8897068e) (w 0xf4c2aa85c51076 0x22441208215112a 0x221c00a82a1164e 0xa8a0d9c0b51102)))) (q (q (q (w 0x222a0cac2a7032a 0x31e20d9c1e90366 0x38944e041b78c66 0x9ac6e341e997d2) (w 0x8cc4b685ee842b 0x1f0c4f3882903c2 0x1c142528409084e 0x100c2a643d1993e)) (q (w 0xf4460743d389c2 0x85443288731422 0xc0c13586a50d7e 0x127446b43d18d2a) (w 0x104e24e81b28807 0x12fc2648d6708fd 0xeaa23dc88908e2 0x15b46498019003e))) (q (q (w 0x26340048a6f132a 0x252c497887f157e 0x2b3442c823115fe 0x1adc617889714b6) (w 0xb3c5ad847b0d72 0x16fc2288887002a 0x11c42ef86930ab2 0x6cc05a88811122)) (q (w 0x29ba1d5c4131112 0x217c057870d1d3a 0x1a4c35f8a5b0eea 0x47a247c1690bbe) (w 0x3804291820b0eba 0x370405c818b00ce 0x1bcc492836106da 0x1ccc64a83b10906))))) (q (q (q (q (w 0x104c4448471016a 0x81205cc88702ae 0x123c43f84bf157e 0x55c05c8897125e) (w 0x21ac327823115fe 0xc3c1d7887d106a 0xeac441884305e2 0x221c00a85df08e2)) (q (w 0x6cc22884131112 0x2d444088910b7e 0x4bc4f940b98ab2 0x1f641e183a507da) (w 0x1f9c2c283e90832 0xf042068c0500ba 0x8c0578e91076e 0x220423f8c5d1e16))) (q (q (w 0x339c2ac8ec508e2 0x4be4448c010e7e 0xf340c5c52b1961 0x4bc26c84eb07fa) (w 0x6cc2288887157e 0x11c405a88810b7e 0x3232097c4131112 0xff44028205818e)) (q (w 0x12fc26c84eb0a76 0x8c784436188e2 0xd5c1b08c5d1e16 0x14d400a87010a02) (w 0xd8643f84710366 0x255c5de8c95033d 0x4fc1b0889700c2 0x3b5c43e812f10fe)))) (q (q (q (w 0x104c44484711d8a 0x1cfc2ac81b308a2 0x224405c8887112a 0x221c39f86b280c3) (w 0x2e6030888d0b8a 0x7942388d190c79 0x1afc4a885dd1a2e 0x221c3598733112e)) (q (w 0x16fc22884131112 0x17142aa80b51102 0x1844468c570c22 0x1a540d98891097e) (w 0x2e605c88951106 0x221c05c82cf0d71 0x2e6030888d0b8a 0x346474480a30011))) (q (q (w 0x31744ca8e771e62 0x2d400a82a108e2 0x223405c85c50aaa 0x1594209888900c2) (w 0x264c0d94061910e 0x2e623984da8147 0x21f424583091655 0x1b642af81c8825f)) (q (w 0x225a1d2c9310bbe 0x12d41fe43ab97a6 0x85415589f48763 0x85613586ab1452) (w 0xcf41a38acf112d 0x172403081b3002a 0x1a4c4fe8c0e8827 0x123e41d888c8833))))))) (q (q (q (q (q (q (w 0x220c44082d518d6 0x5405a83850542 0x13ec3da44b580c2 0x5415085c51e4a) (w 0x12e605186d7016a 0x120441a83b70c1d 0x37bc23d80c108e2 0x177c2d9845109b7)) (q (w 0x122c05684b9111a 0x1840d980b51102 0x224425a80a3090e 0x136c09744b590fe) (w 0x16fc22884870bbe 0x20f41848cfe825f 0x18440568cf510fa 0x4bc4468c570972))) (q (q (w 0x114425a80a300c2 0x224443f85bf0366 0x3c8225cc0b51102 0x22343e88c571072) (w 0x220c1818c6b167a 0x220444882410972 0x1840d980b5096a 0x9044b6848e896b)) (q (w 0x2d4150888105aa 0xc0c00a826b070a 0x541a280611106 0x2202247c061096a) (w 0x123c0d98061025e 0x4a2097c0b50146 0x22044468c570c22 0x541a280b5025e)))) (q (q (q (w 0x6cc03084b5028a 0x16e40e3412f9122 0x1de413980d30052 0x64427b82a50546) (w 0x374c5ac85e90466 0x247c3828b930dbe 0x15e435286bf125e 0x22042098641002a)) (q (w 0x1f2c4a5892d016a 0x24c45bd87cf0f2a 0x11ec03086930f9a 0x6cc0518487025e) (w 0x7342a08d7e8053 0x1d4422e8c8d1976 0x324c05c83fd0c52 0x372443e88750182))) (q (q (w 0x225c35f8029142a 0x22045e986b908e2 0x1b5c00a80b50542 0x172405180610366) (w 0x1a4c2ac812f0826 0x15e41e888808053 0x104c01488830c82 0x5405a8061025e)) (q (w 0x34e5e9812e8053 0xa60698029112d 0x7ac13b89590761 0xc444418c490c56) (w 0x22341e8855518ae 0x5405a85791102 0x190405180610366 0xa409784130b92))))) (q (q (q (q (w 0x1ac2014c12f0756 0x28e605852319e2 0xff2069c07311d1 0x7ac5de8277055e) (w 0xb5469c831d1c06 0x1b2439389b50c6a 0x15542e28c571c5a 0x54150888d112a)) (q (w 0x1841c281b3016a 0x180438a412f8052 0x17142aa83f707f2 0x4a20e6c029112a) (w 0x10d45f282e70272 0x122c27a813484e7 0x16fc0948a7f0272 0x3c34116824108a2))) (q (q (w 0x21fc1a383fb0c7a 0x1cec448824117fa 0x2d403088971102 0x6cc62b8611002a) (w 0x4d60148895194e 0x73409a827307f9 0x22441208bfd10fe 0x315c3088ca70e76)) (q (w 0x223444a85550b8a 0xe140d982a11102 0x225c1a38029016a 0x4be0308015025e) (w 0x372a09ac7271a3d 0x19c43278563089e 0x25d430585e10cc6 0x252c3398839138e)))) (q (q (q (w 0x1f343e8861b0c32 0x9041c9870b0f96 0x32320e6c3470d4a 0xc1fe81ff1646) (w 0x26545dd84d90de2 0xa4c5ad828d191e 0xa8435986b705aa 0x11c40308385002a)) (q (w 0xa444a80731112 0x7fe05a812f0ab2 0x220c0e683310915 0x225c785800109ea) (w 0xbc40ff87270dea 0x222444085b9002a 0x2de444880610366 0x2d4097855900e6))) (q (q (w 0xe22000c029112a 0x734686848b157e 0x317401184f50782 0x1840d985351e16) (w 0x11c444085b9002a 0x1cc5bc88911112 0x225405a812f0ab2 0xd8200ac8970052)) (q (w 0xff424583cd0316 0x5426c84eb09de 0x11444448061112e 0x15640398b791122) (w 0xa444a80b5025e 0x28c1fe40158366 0x1b243938bbd095e 0x400a8d0312c6)))))) (q (q (q (q (q (w 0x2d444a80731112 0x609785590052 0x34da00ac0b907f9 0xa65aa80c31496) (w 0x11a2030c1590965 0x28e6fa811b00c6 0x23fc45f85b11175 0x2e6362895c816b)) (q (w 0x1afc42682fd14b5 0x62e229887a825f 0x2ad20d9c0c11105 0x219420c41cd82aa) (w 0xa143d78a2d1032 0x3af20ffc3030d2a 0x144c1fe422d868a 0x1860308547085a))) (q (q (w 0x1a541868e110dc1 0xa36168888284e7 0x36dc157c94d1275 0x2844083828685a3) (w 0xc2434a826b1782 0x15442cd8bb485cf 0x28639e80a085fb 0x1252198c4e319ad)) (q (w 0x28621b0c47901ae 0x32f21d5c26b068e 0x166c30986930aa2 0x234446788cd1426) (w 0x178c0b68aac8763 0x65c5a9423d847a 0xc8e191888287a3 0x220a209c52307f9)))) (q (q (q (w 0x3a2423e42cf859e 0x42898cc68833 0x11762768c5c88a7 0x3172234c59b101d) (w 0x123e737847b9d12 0x14a4494843513dd 0x196c35e8a2e895f 0x2ca444144b38e3a)) (q (w 0x12e62978e78896b 0x294c044803f1c61 0x220a26dc04500ce 0x117c4e544f79b26) (w 0x18bc66c871e89f7 0x14ce2968b188a5f 0x2eaa2a0c6950ec1 0x290c44145478a46))) (q (q (w 0xfee1fd85468a9f 0x37d22a3c72f1909 0x154e64d813319d2 0x2862060c0c108c5) (w 0xc0450a81490cea 0x17ec73f44638d2a 0x186c5b6864c8abf 0xd7e3a1835e8acb)) (q (w 0x296052809f15d9 0x220a196c32d1105 0x5cc441417f82fe 0xa5e14b888282e7) (w 0x220a14dc29b1105 0x246c441458b9232 0xa6614c88828b1b 0x220a162c2c51105))))) (q (q (q (q (w 0xa7444143218642 0xa7e14f8882853b 0x3122cac91d1105 0x2f444140c58502) (w 0x2ee05d8882817b 0x220a149c2931105 0xb3444140c38186 0x5e60bc8882859b)) (q (w 0x220a161c2c31105 0xa44441427584ea 0x9de13b88828523 0x220a0bdc17b1105) (w 0xa0416a41818302 0xb5e14082d685ab 0x220a0c3c281030d 0x289c441432f865e))) (q (q (w 0x9fe13f88828b8b 0x220a2e4c75f1105 0x28cc441431b8636 0x2ae14080aa8b9b) (w 0x220a2f0cac71105 0x298444145e3947e 0xc7618e88828c03 0x220a305cae71105)) (q (w 0xa0419d460f95c6 0x18a65a888828677 0x220a056c0ad1105 0x2d7c441462f9082) (w 0x19365d188828c7b 0x220a327cb9b1105 0x2d94441465196de 0x1b665ad88828cfb)))) (q (q (q (w 0x220a373c98d1105 0x544441470997f2 0x1c2e581888282a3 0x220a3aecb2d1105) (w 0x1cdc441475f97ba 0x1d865b388828e6f 0x220a3b3ca311105 0x2d5444147759322)) (q (w 0x1df663188828ef3 0x220a13cc2791105 0x3444441479f93fe 0x1db63b688828f5b) (w 0x220a330c2810cc1 0x2ba444147b59b6a 0x1f0e40088828f73 0x220a3eccdeb1105))) (q (q (w 0x257c441437d86fa 0x1fb670288828fcf 0x6323f8cd0b1105 0x2b0c441418d8502) (w 0x20164c488829003 0x220a407cdff1105 0x2ccc4414819931e 0x20ee6f388829053)) (q (w 0x220a13dc28104f5 0xa04524483d935a 0x21065d08882907f 0x3a52422cd8f1105) (w 0xa04100484d8502 0x21ee5a388828403 0x220a44dcad31105 0x34b44414315862a)))))))) (q (q (q (q (q (q (q (w 0xce14080329173 0x220a45dc2811d21 0xa0419b48bf987a 0x230e7638882866f) (w 0x220a468ca3d1105 0x262c44148ff9da6 0x24661408c609227 0x220a0e7c281039d)) (q (w 0x283c44140f981f2 0x15d62ba88829237 0x220a38bc2810e2d 0x9c44146058c0a) (w 0x24765038882804f 0x220a140c28117e5 0x39ac44141a18342 0x249e78b8882924b))) (q (q (w 0x220a12dc25b1105 0x26fc441494d9a6e 0x255e796888292a3 0x220a4afcd491105) (w 0x2d3c44140298052 0x306060888292c3 0xa0a116c0cf0459 0x10342bb488382c6)) (q (w 0x29fa4bfc5f70cbe 0x7c24c4c24508aa 0x192c6d782dd16da 0x212449887070be2) (w 0x2fd46c6884f1072 0x1abc20088471296 0x7c635f868d0d32 0x25741a983590f39)))) (q (q (q (w 0x2a0216ec5050a16 0x26ac53945f18d22 0x1f32325c88d1122 0x20023cecb3d0a82) (w 0x21124aec31b151a 0x89c048498b9032 0x263618d8159043a 0x337a4c7c6691b85)) (q (w 0x11c46c48b07013e 0x1c3a4c8cd070a32 0x65c333470f85ee 0x26762ef81f08ccf) (w 0x1afc4e649ad8c26 0x36e42618dcc9367 0x276a4dac9db1b1a 0x26d618489b50996))) (q (q (w 0x270c15286791695 0x26fe42988471452 0xe8e38e83a30e49 0x271e36785230e39) (w 0xc340e181f31389 0x33146c149c982c6 0x23524e5ce7f1b12 0x23e445a88f116ea)) (q (w 0x22bc5ba8a84916b 0x10b443448f1821e 0x554585874509aa 0x22b44638d8309c2) (w 0x2552434c8f11192 0x105c47b87030b76 0xff427a8a2b08fa 0x323477084951cde))))) (q (q (q (q (w 0x1a442388b0b0d32 0x22cc46580df0c7a 0x22d443488e711b2 0xd641aa82190942) (w 0x86619e820d0696 0x360c64683351d11 0x15ec5f7470388e2 0x1464765457b8786)) (q (w 0x14041ab807890d3 0x65c35489be80f3 0xcf46fb8e58915b 0x22d642388ad1386) (w 0x37821eec3dd0241 0xc045f048e782c6 0x2bc3ce48f184d6 0x23e61a389788f3b))) (q (q (w 0x1b8c60784090bdd 0x24fa2f7c3030d2a 0x5843f44955832e 0xabe157893492f3) (w 0x1eec76c8823131d 0xd1c5028613137f 0x65c1a38ed8939b 0x279623a8bba93bf)) (q (w 0x184c22b824314fd 0xc0c4ec49ef8b4e 0x27d63098cf493b3 0x26fe0cb89bf122d) (w 0x204218ac1550629 0x58c0b386791e32 0x38224fcc283050e 0x13242a049fd846a)))) (q (q (q (w 0x12402549ff861e 0x1c7e4d7871e8097 0x20ba503ca9b0c79 0x160c51681990326) (w 0x1504371881f10ca 0xc3c34a86130d7e 0x1b8c3218ab28b07 0x38d41fe46438dca)) (q (w 0x282e39a8c7a905f 0xcb4507c17f0539 0x28be3488ccc944f 0x123a438c8711c81) (w 0x219452e4a31895e 0x1a5435f8a2d1ae2 0x28de27189609467 0x23c61a280cf11e1))) (q (q (w 0x49a51dc6a11ab5 0x2f40904035806a 0x7bc4fd412780c6 0x28fe2228648947b) (w 0x1a842b28d6d131d 0x211c4a589c30c26 0xfd22b2c84f1072 0x263a520c5050a16)) (q (w 0x83e3508b6d041e 0x30fa4c7c0011e01 0xc44a24a438ee6 0x30c437e40319402) (w 0x7d237ec6bd0ce2 0x142fe41f583f2 0x292645d84988bfb 0xca421683a7184d)))))) (q (q (q (q (q (w 0x292e2708745183e 0x150c23f842b1491 0x145c6c484710f12 0x292c44984a11112) (w 0x3552524c74509c2 0x23b23fcc9ab0ff2 0x292e2508f2f0c62 0x135466187f907f9)) (q (w 0x16d42dd88811496 0x166452487450b82 0x242457d88808ff3 0x167c2dc86f71216) (w 0x240460282e30b62 0x1acc26a8cc307fa 0x1d142708d831b12 0xb8e52487f90b32))) (q (q (w 0x2d46f182d3183d 0x38e445e40b58ff2 0x2d605a87450002 0x23bc2d280331211) (w 0x1fe417180b51216 0x166471f8982816b 0x1f941fe46318c62 0x16643a2825f1aaa)) (q (w 0x34a3fcca49016a 0x18c43fc88810b72 0x2d652482e3016a 0x1a043658e890401) (w 0x17d46808e1f0cfe 0x292444484e100e6 0x224c4b88c1e81a7 0x34e06981bd070a)))) (q (q (q (w 0x355432d8c130b09 0xa0445d8ce50bf6 0x2c1c195824f07fa 0x11c44e58a2b09aa) (w 0x29243a28e3f1b12 0x18ac58540d381a6 0xea46aa865b0bb2 0x17ec37f845f0a9a)) (q (w 0xff2100c4e50e8a 0x93e3a28eb30ad2 0x16c32d82290319 0x8047418c0503d6) (w 0xe9c1d482811c2e 0x330c69d83190656 0x272c1278b0709aa 0x22246c18d8908e2))) (q (q (w 0x1ab427084a106be 0x34e524874501a6 0xff41f482f1128d 0x11c458384d5015e) (w 0x2d452487451b06 0x2eca05ac4a11112 0x6363a284e107d2 0x307c1d38cc307a5)) (q (w 0xfe40c688930e8a 0x63605a80d31492 0x2132100c0b51125 0x224443f88971d16) (w 0xe9c75584f51102 0x307c050845305a6 0xff436586fb0402 0x29243a28889031a))))) (q (q (q (q (w 0x224a050c4e101a6 0x13546618329183e 0x29243a280b50142 0x17ec6808e168143) (w 0x1dd43408325158a 0x2d63a280a109c2 0x2b1441d88410875 0x13843ba8683064a)) (q (w 0x2d605a87450142 0x12840398c271125 0x28419280b51112 0x22fc23b8008816b) (w 0x2d46c18d8907d2 0x1d1427087750d02 0x307a05ac0a1064a 0x3992069c893051a))) (q (q (w 0x13845d986fb07d2 0x63439e82e8831b 0xcf4409420185e2 0x122450c8661112e) (w 0x22440578139022a 0x1acc2ea88a907a6 0x9ac34b873d031a 0x224c426888d0066)) (q (w 0x222425080d3110e 0x2222019c0b50402 0x3792019c03300e6 0x184c4c44073878e) (w 0x1aac09e88f081a7 0x93e6ae8b3a8403 0x26bc31c86331025 0x38ac50042e39a3a)))) (q (q (q (w 0xd54352892d1296 0x11d42ab88c28633 0x1b9c004879f0672 0x9d442282b70356) (w 0x1ecc00443258f66 0xada194c98701b2 0x26aa195c2751032 0xada1afcd1b01f2)) (q (w 0xec0b9876d07d6 0x9d419282bb135e 0xca43f843258356 0x3e472583298586) (w 0xca21d3c2751d4a 0x3bc4373432984ea 0xea607c84711776 0x36241f4c4a31115))) (q (q (w 0x272c1f443a98752 0x2244250888907d7 0x3234625855687f3 0x136437883fd0d16) (w 0x11c4537847f1926 0xea413a86e707f2 0x38ca1d4c4a11112 0x67a1fcc0e1035e)) (q (w 0x11c423f8c93191a 0x128444483a901c2 0x2a7414983ea833f 0xc003827518ca) (w 0x222444883a9033e 0x2084332419f8942 0x3104423886d1476 0x13d419e8613163e))))))) (q (q (q (q (q (q (w 0x32cc1e1804b111e 0x1a643738c651de2 0x19041af847104ea 0xd7e6ac83e88097) (w 0x222444b819f0096 0x352c449404b8942 0x67e087888b0946 0x13d428489e31111)) (q (w 0xac44498e4b1b72 0x225c19e82c9058e 0x22541b2887f06ce 0x2c5c4f143a9833e) (w 0xd9c78f889687d7 0xb7a21dc19f112a 0x300c4c280eb04da 0x223c38285510c3e))) (q (q (w 0x217c54a894b0e1a 0x1b8c1fe886510b2 0xd0c24284bf09a6 0x1ecc6918019061e) (w 0xd7419e897b1846 0x376c0f6836510fe 0x1a641d486930d7e 0x67c44a8367112e)) (q (w 0x11d644685b508e2 0x12262a18eb50cb5 0xff41db84d308f9 0x110422f845907da) (w 0x8bc07389f30912 0x184449887dd1122 0x363442488511b8a 0x21f423a88810d5e)))) (q (q (q (w 0x141465887890786 0x2421d84f50a16 0xfac06c80e1056a 0xd7419e84710b6a) (w 0x2234349836510fe 0x22541b388970d32 0x2232073c185033e 0x39c1f443eb8b6a)) (q (w 0x224a073ce731126 0x26ac6dc443b893e 0x224c21d888b0e9a 0x224221dc897112a) (w 0x43a4888f1c5e 0x2c6c43688210876 0x223444a88970a12 0x177c2288c5a8877))) (q (q (w 0x222c44885990a02 0x1d2c3a486b9111e 0x224223ac6bf0002 0x128c445874d135a) (w 0x11d4449888f1436 0x225444683a901ce 0x225c1b2887f033e 0x1824105448986ce)) (q (w 0x5d469180130686 0x11c40d687c102e2 0xebc13c887c8027 0x1c1c4248dc5097e) (w 0x4c44086af1dfa 0x1d344488ef10bbe 0x1a4c2da84a31116 0x1a642388895111a))))) (q (q (q (q (w 0x222423a88930912 0x39c1cc83a10876 0x376c19e888d0752 0xd9443f8367112e) (w 0x361a009c19f112a 0x350444040e78002 0x278c6258c1882eb 0x14244448471152a)) (q (w 0x383c7268db909ea 0x9e60008893112e 0x220432b85c11c41 0x8bc2fc87550b86) (w 0x39c44582790e9a 0x225c00085551126 0x222422c8baa81cf 0x184427a85090cb6))) (q (q (w 0x17e42d48d8d1b72 0x223c44b874d045e 0x3ae2117c84b1126 0x224c11788911a36) (w 0x4c073888f1096 0xd9443f819f112a 0xcf41b1835d1bb6 0x224a117c367112e)) (q (w 0x36ca13cc3e91afa 0x1b7c65f8a65089e 0x1a8434a86bf18b6 0x2a6c54c43998b4e) (w 0x222c24e84db1112 0x1774105818302ae 0x21d412680670732 0x224413c888113de)))) (q (q (q (w 0x24c45df887d03da 0x222c280891f10d6 0x225c44786a1112a 0x55c6278d8682af) (w 0x14045df887d062e 0x223c350822f1116 0xcf4009857501ce 0x225c6ed835d06c6)) (q (w 0x22541b2887f06ce 0xac424a4013833e 0x36e414c847109ea 0x128475281b31112) (w 0xc24181887d04ea 0x1a3419e86e305e2 0x39e35f8013110e 0x366c44484f71115))) (q (q (w 0xc0c17b887d0942 0x26d20abc8870612 0x14dc263813d0942 0x55c4cd87070812) (w 0x278430e80e7094a 0x21243ea89311b1a 0x16a46dc86af10a6 0x221c346833d0af2)) (q (w 0x39e34c86bf0026 0xca432889ed1101 0x22240d98b6d042e 0x252c250887d16b2) (w 0xc2417b83070f32 0x214c423864505e2 0x36343578607084e 0x221c34686ad1b72)))))) (q (q (q (q (q (w 0x55e44786990d7e 0x60e25083a71111 0x351420485b51739 0x24c45908c0f1422) (w 0xe3c3e587cd1296 0x1a340f082130c42 0x22320cfc3030d7e 0x5842ee855d189a)) (q (w 0x219407f82de842f 0x28bc10b8c0f143e 0xc0c346826d1b4a 0x17bc2ae8dfa81ff) (w 0x24c41c88c0f1422 0x2c84439886b0faa 0x2d643d284271056 0x224435f868d01fe))) (q (q (w 0x3fe3238303111e 0x704440809707d5 0x303c43287d5071e 0x70618186bf042e) (w 0x35841c885390999 0x2c84439886b0faa 0xfbc1f984270ffa 0x7046d28b590f4a)) (q (w 0x224435f868d01fe 0x67c3088303111e 0x25c2b340ff8c8e 0x7cc42f88810e1a) (w 0x8be1c789e10472 0x35142048427098d 0x24c46b08b21181e 0x8bc3e587cd1296)))) (q (q (q (w 0x21f42718485076e 0x184418186bf0d1a 0x76c590422f9116 0x1d8c4a584c30996) (w 0x1a3469a813d0f96 0x8ba0edc3030d7e 0xa141418679015e 0x21fc5e381db0382)) (q (w 0x67c07f81ed06de 0xc0c447868d0c22 0x22440ab81830c8e 0x39c19e8013110e) (w 0x12dc170811c81ff 0x10e411583fd0702 0x119403485450cb2 0x5045438875066e))) (q (q (w 0x47609c88870246 0x21fc0cfcb750309 0x222c057887d023a 0x12fc29c82831bf6) (w 0x284411885dd042e 0x24c41c78391181e 0x1c14439886b0faa 0x60c181864701fe)) (q (w 0x39c44781570b32 0x1a3436b833d1122 0x1afc3808013110e 0x399c72640e78d32) (w 0x222a07fc9ab1a36 0x36bc27b8985098a 0x177c52d887d1baa 0x36ec444888d025e))))) (q (q (q (q (w 0x1f5449884a101f2 0x214c4248645111e 0x1abc21386130c36 0x190407f8db91b1a) (w 0xcf4380869901ce 0x39e00988870d1a 0x26ec2b1866b0d5d 0x3fe3e687cf0ce6)) (q (w 0x274c06084e31115 0x90407f83930272 0x19444408161163a 0x221c0d9831b0f5a) (w 0x287a07fc88d0d5a 0x4f408ec99b0cd2 0x472097c68d0612 0x3484242411d8d1a))) (q (q (w 0x58468382b11536 0x19bc34e81ff1112 0x21f44e9888b09c6 0x50443a8255025e) (w 0x21fc19e8303023a 0x26bc009888706f2 0x13320abc0e7112e 0x10140c1c7a50ffa)) (q (w 0x37cc6ea82370d82 0x1f544988d75181e 0x55c35788531092 0xedc0d6811d13a6) (w 0xc0c421864b1102 0x7b41bb868d01fe 0x4bc43e8641135e 0xde443f888d0bbe)))) (q (q (q (w 0x4c44380e7112e 0x2a6c4f1411d867a 0x390c58686f9025f 0xcf47718881012e) (w 0x3e432080e7112e 0x1b8a04bc013110e 0x19a41438157949a 0x24c44dd86af0cde)) (q (w 0x25c3e687cf134e 0x3e4181868d08e2 0x25e08e8013110e 0x21547218783161d) (w 0x3b8c44081ad0b8e 0x1a7435788530faa 0x3e42aa80971112 0x221c346833d023a))) (q (q (w 0x39c44b89af0026 0xcb419286e6812f 0x476407879f0586 0x1b0420289d30305) (w 0x303c6f9899b046e 0x1f5407f83031aea 0x177c6ea80fd10a6 0x1abc4248931111a)) (q (w 0x223423488870d1a 0x1a6c35788490ce6 0xc6c32840ff8d1a 0x4760c0811d0366) (w 0x1bcc0c0cc650011 0x222c26d89290662 0x91409c89d310ea 0xc0c6ba899b0462))))))))) (q (q (q (q (q (q (q (q (w 0xcf407f8471023a 0x7b41bb83790d5a 0x1f540738897135e 0x223c34d86af10a6) (w 0x4c443868d012e 0x21f207fc4a11112 0x223c34d80ff1a66 0x221c346833d012e)) (q (w 0x225c1bc887f0026 0x220204bc5bb01ce 0x3a941f58aa90b82 0x25c44880e7112e) (w 0x4763468d3281ff 0x60e28e84bf0965 0xe4040843d0a92 0x1cd40338a530126))) (q (q (w 0x8c4445887508ca 0xe3c09c89d30282 0x24c442987d51336 0x21f434686af1092) (w 0x4820e0c87f023a 0x1fb4040843d0306 0x1cd452980930072 0x21f4033846502b2)) (q (w 0x24c443a808187d2 0x47434686af1092 0x70418182f110fe 0x224407f888f0d36) (w 0xde41bb89af012e 0x221c19e80e7112e 0xb0c38441838026 0x76e13a887d06ee)))) (q (q (q (w 0x326443a82510305 0x70418181db1102 0x1abc42987d5023a 0x1a3419e888f0d36) (w 0xdc41bb8013110e 0x225c1bc887f135e 0x3fc04b889101ce 0x21d412880808307)) (q (w 0x1f5449888811932 0x214c42481db05e2 0xcf4357811d0382 0xddc00988870d1a) (w 0x26bc1bc887f06e2 0x2244073889701fe 0x1547754081812e 0x63c0d6888103b7))) (q (q (w 0x3bc437389d0842f 0xf6428c8937192a 0x189c251888b0e6a 0x225c040869d1112) (w 0x60c04b889101ce 0x25b43d0888c8103 0x85e0a0823f042e 0x1774446816903fd)) (q (w 0x11945c0865b0b86 0x220410b887504a2 0x222c39a85190e5a 0x19bc34e88890946) (w 0x189c04083030382 0x25c44880ff0306 0xddc1b889af10fe 0xcf4073889706f2))))) (q (q (q (q (w 0xba040c013110e 0x9bc0b389f9133e 0xa0c337867904da 0x1252017c5ad050e) (w 0x308428c82b1126e 0x3ba45f540978e62 0x461080970562 0x21d457f8e3c812f)) (q (w 0xd1c32240e79122 0x60e2dc876881ff 0x2a620e0c28b0e09 0x77c440403f807e) (w 0x5ee0bd888083bf 0x226444e8add1155 0x62e228818a83ff 0xbba10bcadf1695))) (q (q (w 0x1a0c14c422b84ee 0x9160cb82ac845f 0x912126cd3d1101 0x1efc72c42458b4e) (w 0x94630985a71b6e 0xba13cca790ded 0x55c665428b815e 0x55e34a89a71262)) (q (w 0x1f92156c67b15f1 0x86470642df9d5e 0x2974521893485c3 0x24c44e1894b197e) (w 0x131426088351066 0x177c2a88c1d0c92 0x1a8422886bf0d2a 0x3072177c5a50c26)))) (q (q (q (w 0x3ab218bc5e5098a 0x4475400f801e 0xadc0d2831a864b 0x314a194c2c304ea) (w 0x244008063002e 0x1fb406a85cd0bc6 0xb14385854f056e 0x22219bc37904ea)) (q (w 0x1f40d2821d0c5e 0x162c3be80631002 0x36c06a87ed0012 0xde413a8967056e) (w 0x79403d81b886bb 0xde4296814d026e 0xde413a82bf030a 0x37c0c243639126))) (q (q (w 0x224c1ae82c306c6 0x274c43a848b066e 0xcde09c81490296 0x37c4448cc114a1) (w 0x12d45708c5486bb 0x35e4657436384ea 0x1fa21ccceab0703 0x22441d2888d077e)) (q (w 0xe8649883990e6a 0x5c00e845b0441 0xe8439a8e4702fe 0x311435788490732) (w 0x1ecc48d88930d1a 0xc240a388750186 0x24353835d10fa 0x37c06d80d51112)))))) (q (q (q (q (q (w 0x22544478139070a 0x7619b888b16e6 0x743da8dcf057d 0x4e413a852106f2) (w 0x263200ec3371116 0x13432884111aee 0x9040e181c702c2 0x1c8c36787351122)) (q (w 0x63c44083850ef6 0xff42308f22828f 0x1e640a385130a3a 0x1a3462286af10a6) (w 0x79411482270d36 0x283462f81b91126 0x223c13a82a1057e 0x224c16282ba828f))) (q (q (w 0x51c1bb80810372 0x51e43e82750fda 0x9fc16281fb1555 0x20419680671126) (w 0x1c920fdc275135e 0xff442b811f0976 0x116c23084d70c76 0x19c580808b04ba)) (q (w 0xff208fc043007a 0x8a650584651406 0x9942088d770121 0x7ac11580f50452) (w 0x6bc18d811f143a 0x7ec15f803d0086 0x21f41c28275028e 0x24422d8014807b)))) (q (q (q (w 0x12ec3bd40158822 0x44442b81e50446 0x21c23080c10236 0x21e0d984e3000e) (w 0x1dec060c6cf07f9 0xf7c1328223087e 0x22c033806910ae 0x138c0d98015010e)) (q (w 0xe1402080490076 0x50443a803d10fa 0x21fc09e8701139e 0x4e419b888b003a) (w 0x19c77683dc802b 0x1dea043c1e7065a 0x11841fe86cf0a26 0x224045822308b6))) (q (q (w 0x3d4232826481eb 0x22044c0890116 0x3d6445808b8662 0x222c07a84f71515) (w 0x222c09c803d002a 0x21f419b8701139e 0x21fc0a08875027a 0x29c1154015803a)) (q (w 0x165411781eb0012 0x163419481a5010e 0x21f43f688190656 0x5cc47f403d8586) (w 0x15c15b89af04aa 0x54161803d0356 0x21fc09e814110ea 0x5609c8275003a))))) (q (q (q (q (w 0xe3c6ea835b0055 0x1f54498883902ca 0x214c424884f0392 0x5d42ef83090482) (w 0x224443e868d0d3a 0x22344d588951112 0x3e438082a11126 0x2dcc2908dd10246)) (q (w 0xde442288810002 0x37c174401d802a 0x1dea01ec0150002 0xa54044806910ae) (w 0x1240208047010e 0xac3088df90076 0x5d40d9884f1072 0x22444e7887f0d3a))) (q (q (w 0x394449888d1112 0x43808139070a 0xf429a801501f2 0x1072015c88101fa) (w 0x2f5c273806f08be 0x1c741968c1b10ae 0x2b4433f89af06e2 0x39402380490b2e)) (q (w 0xac31383d90e6a 0xae01e80150272 0xac161878d0e11 0xa7a015c01504ea) (w 0xddc4d7831b1246 0x2c7414f40698562 0x9d43c6831b1dda 0x1be04f898b01f2)))) (q (q (q (w 0x1c8c2c887350bb5 0x21fa044c001174e 0x14741fe8d131bf2 0xc6c31a80890a26) (w 0x1a403782b30ebe 0xac04f80a71316 0x5407c813904ea 0x4f443f402b807a)) (q (w 0xac037c87d00d3 0x14fc110402b807a 0xc6c39a875d0bc2 0x3e413a878d15ca) (w 0x1c92044c0631316 0x135c07d86330da2 0x27e03181270232 0x1b3c14a83cd07f9))) (q (q (w 0x27c18d86350e4a 0x20404380890566 0x273c3f6887500da 0xe140a088930012) (w 0x5400087010272 0x38406c85190a6a 0xf4015806f00d2 0x222a015c03d10fe)) (q (w 0x1b606f803d93a6 0x224c444849f1115 0xac03680150002 0x5240a288988057) (w 0x21e245888a80db 0x21c0158d070039 0x283c004401d80de 0x289418d891d01de))))))) (q (q (q (q (q (q (w 0x368c72885210266 0x22a044c27506f2 0x6c418d84e3164a 0x20443a82bf036a) (w 0x224c43f89cf0282 0x4e413a85350112 0x5401580010e02 0x2572044c01d01fa)) (q (w 0x52c43a84b91346 0x27dc07e888b0fda 0x368c728803d0272 0x74044803d06f2) (w 0x5600a802b04ea 0xf425084f71111 0x172406d8956803b 0x9d427181b30536))) (q (q (w 0x52c445402b803a 0x37c30587088113 0x614015803d04ea 0x2c045a4827e8057) (w 0xc6c3b3806716ba 0x182c1b780bd0fda 0x224c2a787c30576 0x3f400a813904ea)) (q (w 0x22443a803d0056 0x5c62982b68117 0xa6c031836f0636 0x1fb400485e30532) (w 0x36c06a80fd04ea 0xf404488750116 0x135c051408b8272 0x30245ef845b08c2)))) (q (q (q (w 0x2403e80bd00c6 0xadc06a80db043a 0x1c22031c27506ea 0x18e031807d84ea) (w 0xbc46198ca51121 0x1fb441e8299112a 0x444780fd04ea 0x32b204fc881069a)) (q (w 0x119444888bd0c26 0x220444788970882 0x28c10f80908147 0x1c2c03e88890a12) (w 0x27c07080410076 0x225c1a688930002 0xac045806310fe 0x2232020c139002a))) (q (q (w 0x14241e38f0f1afa 0x254203ec001111e 0x22240708a9b0fda 0x104558889100fa) (w 0x18c449887f112e 0xac07e80150272 0x270c57c40418116 0x8fc0c781c30f22)) (q (w 0x223444082b70b42 0x183c4a8836f02c2 0x1fb400485e30b9a 0x37c06d80d51112) (w 0x40a0888f10fe 0x3f413a889310ea 0x1f0a015c0410056 0xae01580150366))))) (q (q (q (q (w 0xac037819f010d 0x22441848c328083 0x225444b887d111e 0x1adc60f88810e8e) (w 0x10444982bb0356 0x2b640438015067a 0xac03780db04ea 0xac03780db0b1a)) (q (w 0x1f637387c280c7 0x1b9c60f860106c5 0x243d9800104ea 0x541c2807d01aa) (w 0x224c031808700de 0x224a015c02b0082 0xac1628087033e 0xc6c5078a248083))) (q (q (w 0x10c11387ed0012 0x2b407e851b026e 0x18e06f8275057e 0x10541058085004d) (w 0xff4090817f0836 0xcb403387ed0012 0x534021807f01e6 0x2b407e81370266)) (q (w 0x9e06f8275057e 0x14ac1fe84ed0ec1 0x22443a80270a4a 0x61409c808100c6) (w 0x10401582c51126 0x9c0258894804f 0xac16280151126 0x224c00e806e802b)))) (q (q (q (w 0x5601582c5002a 0xff200ec6c912e5 0x3352013c5230a52 0x13bc640402b8e6a) (w 0x11f427780c48083 0x1cc422940438902 0x18e29583ce8097 0x2eaa033c08910e9)) (q (w 0x1a94747407d8002 0x21634f894480ff 0x6fa044c6951b49 0x9d4492408b8d42) (w 0xc634f8030813f 0x66a051c5a713f9 0x1a3c6c840a78c3e 0x356354892a818b))) (q (q (w 0x3bf2072c5b10efd 0x1a6464e40ef8d32 0x3d634c870681e7 0x8f2030c15900c1) (w 0x4f42f840f98d2e 0x446109820e81f7 0x371208cc3c70559 0x19a4311411b8d32)) (q (w 0x48e35f8e12823f 0x8b2093c6a105c9 0x198c37e41338d56 0x52e34c8f02828f) (w 0x1da20a6c1671a4d 0x32c1174167875e 0x2202065c6830bc6 0x94c44041758baa)))))) (q (q (q (q (q (w 0x66e12b888082ff 0x22020b9c1731101 0x174c440419f84be 0x6c62e88880835f) (w 0x22020dac5c71101 0xb2c44041bf8b96 0x79e16988808393 0x22020fdc2c71101)) (q (w 0x984440420b859a 0x84e1258880841f 0x22020e9c1d31101 0x15c440405980b2) (w 0x5e60bc888080af 0x220210ec2c31101 0x69444041d583aa 0x69e0d38880834b))) (q (q (w 0x22020d4c1a91101 0x5dc44041ad835a 0x5f60be888082ef 0x22020e5c1cb1101) (w 0x6ac44041d183a2 0x87e14688808357 0x22020ecc1d91101 0x77444041d783ae)) (q (w 0x6e60de81b883bb 0x61a0c4c1bd0311 0x6f416c4187837a 0x88e0de85d68443) (w 0xb5202ec1bd00b9 0x1a844d941bd837a 0x8a62d38582844f 0x8ae18688e71389)))) (q (q (q (w 0x772116c17b0ae5 0x6c411641dd833e 0x11c428c8f2a845f 0x67c0fd83b2847b) (w 0x5d40f386b48497 0x87c35c42538e92 0x7443e0800884ab 0x17e46264017802e)) (q (w 0x7760fd81dc83a3 0x289a12bc6d30979 0x200212ec683017a 0x2f42c5825b06f6) (w 0x97e10583ac84b7 0x223a130c61d06d1 0x84c0f542658002 0x111c27f42138336))) (q (q (w 0xa363948e8c84ff 0xa561a386a5054d 0xff2156c1751955 0x1d1c7678ab7131e) (w 0x3b7c2d288ec8567 0x4475847d0d0a 0xb0e1dd84df11de 0x15bc2fb85bb11d9)) (q (w 0x16641dd847d0d0a 0x137c1dd8c5d0586 0x1d340d8865e8587 0xb1e22f85f7033e) (w 0x23a165c615147d 0x59a01cc0930072 0x100416e40938bbe 0x24c43098ebb1b6e))))) (q (q (q (q (w 0x1abc423894b1092 0x12620b3c6bf0d32 0x31c27a86711e0a 0xd5c042814b0e0a) (w 0x252c4e188531452 0x1a6434886af108e 0x38415e42cd8c26 0x323436342d38356)) (q (w 0x221216ac4711532 0x1da463e42d9821e 0xb762db868f0606 0x1ada172c3451da1) (w 0x30ba174c2bd0e26 0x2fc6e0431b83ce 0xcae10f824c8653 0x532196c2cf185d))) (q (q (w 0xedc4bc4337867e 0x1f6c3ca83ed18de 0x34ac3cb435b80aa 0x12121aec197068a) (w 0xf421b1c4ed0776 0xa946b48c07066e 0x1ea43d7892d0ea6 0xcde0cb826b0d52)) (q (w 0x1c921b7c4711461 0x2d2c308867916fe 0x1aa449689c31cb2 0x3ac0864375832e) (w 0x8c40eb437b827a 0x2bc1d288488733 0x6ea1d0c9470eee 0x5f452741bb9976)))) (q (q (q (w 0x281a1d2c1b50aaa 0xa041eb43a786ce 0x22ea1d4c3f71926 0xf0c12843af8046) (w 0x32d406e84f5092e 0x30c77343cd88e2 0x11fc6168298879f 0xf7611186b887a3)) (q (w 0xf7e00082c9190e 0x2eb21f6c3c31b3d 0x2bbc3b584f5031e 0xfbe30989c31296) (w 0x7140fc8055048d 0x39d462c8637176e 0x4da0e2c19702d2 0x245a09bc499008a))) (q (q (w 0x2e4458f41f9842e 0x3c52123c94b1882 0x1e440e343f38272 0x60654e81808803) (w 0x8606180210b99 0xf0c27a8e3b1675 0x2f9a202ca9913c6 0x37c2a783ef067a)) (q (w 0x166416280150d42 0x90453343ef8152 0x30d40de81748823 0x45c4ca441b9af6) (w 0x246048808d0226 0x14c418f842907f1 0xf0420a84170502 0x32d40218bbb191a)))))))) (q (q (q (q (q (q (w 0x11c4003800301c2 0x1cec3f28d7b0b9e 0x45e2388c3a8087 0x12602480d11195) (w 0xfa00cc0191855 0x8940dc403f8076 0x9f406c87c10572 0x169c72784008373)) (q (w 0x24d43098bca844b 0x184c51943f98b4a 0x105617d8e848803 0x17940448f1307e9) (w 0x102441343f5975e 0x109e0ba8d04883b 0x2c4a214c175186d 0x273221cc34b0c3e))) (q (q (w 0x109221dc5a7032e 0x1c141b48bf50ee6 0x1afc35085511542 0x17ac0b68562884b) (w 0x17ac549843f8d2a 0x922220c695061a 0x69404f42498856 0x14ba04fc3211472)) (q (w 0x7437b831d081e 0x197200ec6c90bf6 0xa5a207c62d085e 0x2ec4341832102e6) (w 0x1cdc31685290746 0x6a470d42978416 0x65c51a41a9837e 0x211c4e188531452)))) (q (q (q (w 0x10be28b8a568857 0x2c52223ce3f1a3d 0x15ec215444f9aa6 0x214c5148357115a) (w 0x92612484928857 0x180c012c025030d 0x17e40cd865e830f 0x39ec67d44538362)) (q (w 0x1dc43d4445b8a32 0xc3c136808901d2 0x1fbc6a882828113 0x5a4412881f145a) (w 0x2e0432a8dd888c3 0x5dc0eb44758c4e 0x32c1d1448980b6 0x10d4373807106d6))) (q (q (w 0x11c4658845b1cf6 0x10d422d40718a32 0x14642388cb10e46 0x127e085847e8197) (w 0xf541fe44a58dce 0x69c02d44b3836e 0x1ce039888e80b7 0x69e22f85ff0cb5)) (q (w 0x2ad47558ab707f9 0x3acc41744b782aa 0x147c1fe44b9956e 0x5dc0e844bb9d56) (w 0x223c006888c82ef 0x7460b985c4801b 0x75a263c1790535 0x249a02bc1ab00ae))))) (q (q (q (q (w 0x133610e81ab01c2 0x74610e832f03a1 0x1a046688c110925 0x12a2197c7210e46) (w 0x116467c44a7894e 0x6c40bd897f07fa 0x67406a44598e6a 0xcba06ac3c9019a)) (q (w 0x2252254c36d0a5a 0x1b7452242d985b2 0x113a262c4c1098a 0xccc1fe852309ba) (w 0xa3639487a7051a 0x75e15a81fd03ad 0x7f634d869f119d 0x1f8c17c8e9b0ead))) (q (q (w 0x1ba470542b5930a 0x146463b867f08ea 0x224217cc3d90e6a 0x271c1fe43338b76) (w 0x113e3d38729003a 0x111e28c872b088d 0x126434083c306e9 0x11d63c580c7092a)) (q (w 0x2f605e8af70539 0x1266767886907f9 0x1a6c00a82410fd5 0x221444a888710fa) (w 0x256226dc5bd111e 0xc8425a427784ee 0x1f6413a83a715ca 0xe9e39c8519110a)))) (q (q (q (w 0x2ddc3d3801d0825 0x9ac133401d8e52 0x282c06087208827 0x2da2060c5190e6a) (w 0xa3445144dd85f6 0xc0c4b2428d9206 0x334c17884b089cb 0x324c23e80af082e)) (q (w 0x9a425344b189d6 0x20c4023849a894f 0x1c9435e81568937 0xc0c4428085067a) (w 0x10d468380c708e2 0x10d410888951962 0x87426344e79962 0x1c2263ca9b04ea))) (q (q (w 0x28a427340718e72 0x1a4435788531092 0x124c65983d71a36 0x1222273c1fd08e2) (w 0x287448c839f073a 0xe5c3c480050376 0xdac197871d10d2 0x139c4438739047a)) (q (w 0x32cc1eb8435092a 0x128c44584710926 0x21243778022800b 0x1a6c39286af0d7a) (w 0x225444780810606 0x6ee443869108e2 0x141f28a9b047a 0x1254251888b0422)))))) (q (q (q (q (w 0x32cc1eb84351a36 0x2d5a002c4710926 0x1134325887f077e 0x221443e868d0612) (w 0x13dc44383b7112a 0x8f41058070847b 0x131c24083e90422 0xf5c21a80050dce)) (q (w 0x124c65984951a36 0x1e1c2b9400588e2 0x1c60da8e89170e 0x1b3c25e80ab18d1) (w 0x1c62aa847100e2 0xc0c03883a11119 0x22544488887182e 0x142388a95088e))) (q (q (w 0x1abc4298a2d07d2 0x1c634888850d3e 0x137c60c840d0a85 0xcf403887390966) (w 0x1abc4298a29010a 0x2a5434888850d3e 0x341c063800508e2 0x3b94004407187d2)) (q (w 0x26ac16183a507fa 0xfa473d8a9500e2 0x1c60028471090e 0x2a6c108cc170045) (w 0x11c41f48d07152a 0x1292038c071000a 0xfa42388e7b152a 0x2462002c00500e2)))) (q (q (w 0x84c20781b10bfa 0x4b438e84e30da2 0x116c065862d14ee 0x1cd425c8d0708e2) (w 0x8f60df82f880e3 0x246403280590119 0xd9c109845302be 0x1c41b889af06f2)) (w 0x1cd406584b91a0e 0x32c473d8e31008a 0x8f422d8a7709c6 0x5988e2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(2,9408920463562660323368),(6,69521646874593785257730070),(7,166648580919173126),(8,37783101291044110716018729),(9,12953575607),(10,100609676443681),(11,64986515060305552884154408),(12,14429528197),(13,544755279439118145865691381904),(14,9408979020803177168948),(16,1121514516997251124),(17,14765670533),(18,887303695665373225),(19,140202699579596),(20,120958628175924),(21,9408924968811891450064),(22,4685909879624235917343),(23,59489200080769155095847803053544906772),(24,11437526295343385714695),(25,1139536065151549495),(26,21460573363691889757585447),(27,130868802688602808906743815),(28,7674638256168252833927),(30,123155906043937),(31,14429528199),(32,9445872484210107981972),(33,5152358512251927300680421225848885),(34,15436669071),(36,304928728023304255460349488892380585664565),(37,1148554810285105371),(43,55617340003327623834951720),(44,77077913344508114269282344),(45,6457112606110146134056),(46,75325540171817),(47,5760432131980570209328342092644369),(48,9445881507354093265041),(49,118211392823431),(51,123154966519841),(52,86865780940829),(53,9445746390018483814557),(54,711654509541597217),(55,86871888109601),(57,886434585716887172540227051561),(60,314470925933374899175100301343),(62,136904097587406),(63,11437553313092724973609),(64,105015642398841),(66,11437526295343385714710),(67,123155771826209),(68,309521884346505321572083163165),(69,38388006967746293205286953),(72,64987437442540837125865608),(73,126035128889807458126962729),(75,77078208559968937301237943),(78,130869245478019521155612691),(79,869298644212678696),(80,1139534413735321653),(81,13577312601638340780073),(82,1148541614467227795),(83,38387896246749454301323311),(84,136904768413748),(85,100067571884085),(86,968361341596360756),(90,139103321989175),(91,4103505915361204218941152709762555478475636777),(92,314473947989642491072568983582),(93,10000425012),(94,66497856856305024539598900),(96,9408924968811555815614),(97,10000310324),(98,1032480380771010924905849700397),(101,9445881510103208353982),(104,532377692803725957057456037941),(105,314470925970277392873177989137),(106,13909313462566788521991),(114,4612194980717195272240),(115,111230030490280091118739497),(117,23576857594774246954082331),(118,1135037413527748797),(119,38388007003782237519675484),(120,783720903834050715),(121,38388007003777839204311069),(122,38388007003782237519675452),(124,34156213151735781605679149),(125,38387859353240412939870237),(127,933445177628180501811991863349),(128,589388335341406211309560119138526701961222),(130,2576175538829464527169595507990557),(133,1013431426287779988),(135,139103321989303),(136,115465624213968196416708655),(137,62870636581021727692275848),(139,126458266828934),(140,38387195256955055276081183),(141,113945944534690003401089053),(142,309521584181288422752305537053),(143,886442145340542829720847048774),(145,945882908765635709908103430191),(147,945894393560867997995703713862),(148,34156213124694392430731296),(149,139103053660317),(151,122060220588164),(152,68010157743385838343037070),(153,37782141889190203077427231),(154,1148557009912316124),(155,69521425950588288814538902),(157,631418941572152479881505161350),(163,881489780646695517812570234948),(165,314473344264683521396938883134),(166,6287762396230307252567783200038930),(168,9445602261633114185780),(171,126038264890353077132386357),(179,21104030033902548466414372910912946207),(181,89464348029139843910254597),(184,8523364151434700537988),(185,95118829191208),(186,136905372803112),(187,1085494519158644776),(188,90718635196456),(189,125905154768936),(190,125905155432488),(191,106114751766568),(192,7932928714643803881604),(193,15385147562956551528489),(194,1753209),(195,42540427889220429376047691204699529257),(196,1026915284114505769),(197,131951059804241),(198,1153060608130425020),(202,767558489956258389309608083460),(205,132503030833192),(207,132504104607784),(208,1031425481684066356),(210,100617059360808),(211,77380144857960215316136109),(212,1085494518957334568),(213,100616522227752),(214,127005875298344),(215,136904835899432),(216,132506789388328),(217,10537312308),(218,128108608659496),(219,9445881510652964102334),(220,69521167556555819269013545),(221,2843688056987709135037426554339809760778190901),(222,864792845494951977),(223,132506789404712),(224,2576168112700828914875934930763838),(226,1416255229736247451568342941686495123356368937),(228,136901614297128),(229,101716034101288),(230,9445746393866707673247),(231,628950013702623342921407717429),(232,1139511322648936488),(233,128105521225768),(234,128105520898088),(235,472950223541218124266982146088),(236,8560118009300832780328),(237,31434469665955660219809809),(238,72846340790326953545629736),(239,8560118009300698333224),(241,220455974060076),(243,136902151184424),(244,4612194980714980286481),(248,38388007003780588386484328),(250,107598678058756988312461357),(251,940927521831035346569444827156),(252,257522661627091298389806456873),(253,106115288719400),(254,126456051998839),(255,5152182697260149988047995743748124),(256,3210026233041367851037),(258,118211594543127),(261,106115287646248),(263,132503030603816),(264,123709152673925),(265,132503634845736),(266,589388335077734885857441026375862284599300),(267,93997819861729392307134505),(268,4686031507602916499503),(269,4686022490505305563183),(270,101717106917416),(271,136901613223976),(272,1116998273120780329),(273,1080992019110461481),(274,314470925933343347038734303240),(275,7748194943147648823081680679305247),(276,172884213976875017562918399795935517581332),(277,63144333707500738232306340074820542472),(278,8560320698773867495464),(279,8892362092100639424552),(286,9408924972110761877544),(290,314474553079777626238512078879),(291,1022603457747123634779745738814),(292,633898146602609602275906805936),(293,77380144655278989154451496),(294,136904567095336),(295,38387896287281850947977286),(296,314474553079777630087809523753),(297,136905372475432),(298,136904767340584),(299,8191345281055680061594),(300,108203546837467422882455593),(301,631411988735849494144059744308),(302,1130498624762978356),(303,77378373754336014173110312),(304,886403455877005073692398051398),(305,8892402629996791210129),(306,2039910),(307,11363757328498919055401),(313,114859316620756203868667949),(314,12282388532),(315,1017933926738911284),(316,77380587633869427754893522),(317,42540427859498684541034905750920675381),(319,106389641527147772424486943),(320,85771907293237),(321,1387141674136010772),(325,59489200162474104752176152275830800425),(326,631422266228859393751405854748),(327,257522057164172480027539349524),(328,98417364869172),(329,103916265185332),(330,11437553318590417354774),(331,77077913299463870181965864),(332,846777896961998900),(333,828760198978109492),(334,846774597487591476),(335,846777896022474804),(337,1396149973036613654),(341,11437373169107428777991),(342,136905372737576),(343,38388006967746293205024828),(345,9187564039927511048352),(346,1349336656931138979176610776752379323534589956),(352,106115288719412),(354,136901614297140),(355,8892362091551488745512),(357,13577312604388730921039),(358,4361032538129263103672664084357151),(359,136902151184436),(360,38388006967746293205286972),(361,7932955736791659372584),(362,8486470652292232568982),(363,1116998273120780341),(364,123708011151414),(366,37783396506503285150490665),(367,1139543211573706816),(368,7748194942846118547145597597253679),(369,77380661434356520065622188),(370,287221736372633977464543240212),(371,940927521831035315783253532701),(372,77078208483385201499881622),(373,11363739315200122454036),(374,124258908332187),(375,38388006967746293205311541),(382,309519165776233375327597371445),(392,1085494519158989007),(393,38385719337267581029810204),(394,8892344059559383654452),(395,2576175539736601690325922725101645),(396,15237582629110666403887),(397,140204444229672),(398,139100905914420),(399,9445872508950931685533),(400,106115557072948),(401,106115556941876),(402,136903559790678),(403,9408965514403012599967),(404,122060220375189),(405,136904566013992),(406,140204444229684),(407,9445881510103007027390),(408,15100780691),(409,16107118697),(410,123709756727446),(411,765081100233190251251412410409),(412,77078282130749906077515828),(413,1135011021691519029),(417,123708816654469),(423,1947346557761733558664032065798188),(429,38459999285580345206721436404014976518544878280721),(430,279805581928377254618731978783),(431,139102650531961),(432,122060220391571),(433,125907839983764),(436,108203214782563847118823494),(439,9445881522747860533463),(441,9445881516149313994911),(442,8377266591294229977744454587965481),(445,386576056526353756644992003909695610003476),(446,633902378470167539337678536756),(447,224851335888900),(448,9445881507353959063697),(449,1144019320927789214),(451,108505778346419773397311553),(452,139102650605702),(453,63145794036039534116643751904680615969),(460,6789149506832339181608),(465,9408965508355497402529),(466,127008962027560),(467,9408852905718482124852),(468,8486448142541439336501),(469,314471831225602389870454767636),(471,8117513234125992140853),(472,4868347826209959081576364662882358),(474,5192774759006483017719016221106277),(478,10537312390),(486,4361111770523534340076616561385513),(487,125908510875700),(488,7707835639821290030580068273520692),(489,9445872508401713160352),(490,1153061707440677054),(492,1148550411634614491),(494,9187559539077065146409),(495,1121521664494329897),(500,1835129),(501,15301812329),(502,94001324810663990884360230),(503,41376582540004405519032963642356564016),(504,1567320846489067548),(505,467989998578756787108546355262),(506,419248647526212509642303481267949611925510),(508,314474553264290111768981127206),(509,140203169374423),(512,6267579042081445938625939830702133),(513,117660629868608),(514,64985297399527713002004542),(515,14020088513050675093573),(517,15385147562957692182545),(519,77380661380308927027732656),(520,279805581116707001826910928918),(521,11363757329598632009769),(522,11363757363134139375636),(524,1031445275578351822),(525,9335174030108285911093),(526,33853944789828779494457388),(529,93094113946121203903537172),(530,520010942184180883266804128604303265316908),(531,1139547611097137192),(532,1148554810351878184),(533,62644372528648775822812339073657937951),(534,1153045214430617760),(535,9445818456959310553295),(536,68010194853064910488985750),(539,9445881516150522241184),(540,115457101809206639930646575),(541,38387564200831634094071849),(542,131402243891334),(543,107599010100150317097590829),(544,37783433336941040000999469),(548,16107307089),(551,9408979020804720877620),(556,631422266265797937140041416744),(557,9408875429215654789326),(558,118211258908829),(560,108508840411353817052258345),(561,37782510824075525559132180),(563,1080987069898653895),(564,13134644792563942072388),(565,86865781186615),(567,1801492083522560018),(570,562197982910791166424305245268174619189289),(571,1013428127752880263),(573,1031445275578392782),(577,1026936177587101844),(581,85768417058849),(583,1139536614437609678),(588,77380661308245835633057952),(589,69521425950599287017889927),(591,123709152673940),(594,1013425378704801844),(595,124828195341077384589451355),(596,9445881510102537085087),(597,3505268729207736336405),(598,136905372794976),(599,9445881522746920943823),(600,762647537982202780117746769973),(602,846777896961876020),(603,9445818456958974828703),(604,1153054010859249824),(605,9445746398264686805151),(610,500916415587225365402830603433848907186220),(614,968374534258720808),(615,1139534965237276850),(616,8560329705974398378119),(618,1153060607929049303),(619,123709890871453),(621,41875347296849817537852971886221623337),(622,14020088509750529450037),(626,309521886338902306918628737060),(632,9445872513899338244253),(633,1135030266232430748),(635,123709487816756),(637,1139543211977195725),(638,14093884496543895789647),(647,192968183365676),(665,9445881516149850865823),(672,15385147558008749203476),(675,9408961006404130816159),(679,1121500773102043188),(681,557140120071893146995522715793),(685,8376944686985294753913264056713253),(687,1139543211977056444),(688,943345977527278481473954160721),(690,113945944480637461352546351),(694,128107198849172),(704,111225344864161882050388047),(707,126038633730647414276530217),(708,8523364137141049639047),(711,8523409193480436203668),(713,824246153117745284),(725,7647018130938571280943393435738153),(738,846777897297674292),(761,1085497268072390852),(766,100066162565253),(770,7084378487251285475380),(771,2576175541247722071355509870936124),(773,828762948495392820),(786,38085295888475773427105836),(788,139102315061300),(795,3984960646211910934569),(798,869299193969295412),(801,4237628892841830226480252541472067797706653756),(802,933445177628180501811991920693),(806,1148557009375043636),(807,9408979020803176914996),(809,1139547611097506017),(819,2576175535806817837663254319800352),(822,1720444882952806462),(825,3416421),(830,68916889231285581740482612),(856,631424987086797864001653383302),(865,4612240023311276949550),(874,136904298651712),(876,15302025268),(877,5111763974927156791759565879345288),(882,1711436585126035516),(883,10000318516),(885,136901614297152),(886,11437553318590417354790),(897,1139536614907371670),(900,828760199649271860),(901,1121500773101920308),(902,3449189),(903,1842040971433844782),(906,8707908163813708087502),(907,923345687764066357),(911,9445881521099196784812),(936,8892375605649576943782),(937,3481897),(939,218254266122244),(940,15237542063728671211558),(941,222652312633348),(945,314474553190408538990575878175),(946,3514653),(951,3547409),(955,1693419988264484965),(956,120960373006388),(960,3547421),(962,3547423),(965,93696104915636158239940630),(971,11437373174605322436639),(972,3547433),(973,126941712344346214680379418),(974,3022388550109469136026666650640416),(977,222105241501740),(978,224854020571180),(979,1148557009375387855),(981,125908846616709),(984,15790975927630359339028),(988,76473819184913245789143092),(992,968375087236694163),(994,1787978535861379090),(995,14765670421),(996,11843278096073809510408),(1001,10920927384338698674184),(1002,3547457),(1003,3318109),(1004,106115287662644),(1007,127243944051482240049889330),(1008,38388006967746293204910118),(1009,217709342736460),(1011,77078356138423477672861748),(1015,126034354072493372836585513),(1017,103669226418631032005124134),(1018,3514711),(1019,3023159),(1021,314473344264642967556124311583),(1023,31133566489222998084861974),(1025,1134992872366907445),(1026,846777895552704564),(1027,11363757335096324431892),(1028,2292179711696774801765023678332960),(1029,3514721),(1030,63478344906699133715565043604680835127),(1032,6247269378149671555080554283057156),(1034,2353039321117269878901727427895332),(1035,2576175540341064627155384631164976),(1038,255046176052570540550318596104),(1040,3449191),(1041,3481959),(1043,33853944789819433645621292),(1044,139104932601908),(1046,8523395679382683246727),(1051,2393604140929220610521119093817382),(1052,3481969),(1055,7084410015748688412725),(1061,136904298733751),(1069,137454121574547),(1070,1153061709319733421),(1075,257511175503540295367743766536),(1076,9445881507353758130336),(1080,21103786600415720133422095515993243679),(1085,9445872508950931685428),(1089,11363464594522804396052),(1101,1044961019980455988),(1108,1139547611030364308),(1114,7647102322954005687761189808300073),(1115,8597047495454515265576),(1116,140754199961652),(1117,702644564997996597),(1119,14765154356),(1120,9187491980684071280797),(1122,309513120224685469469543284740),(1128,136904298733620),(1148,38387564200851425974476841),(1155,131956831232041),(1158,1157562001888608368),(1161,103366442246196),(1164,8412661139305344827445),(1165,1148554809278128180),(1167,14093884498194169839678),(1168,314474553079768621790184005663),(1174,3383607),(1175,14093884498192760234015),(1176,3416445),(1177,1071984270166614182),(1178,14093884498193834369086),(1179,1153061708313116883),(1180,13577312605487772336169),(1181,14020097521898996146236),(1182,85770296074293),(1183,38388006895667805359087654),(1184,16846127252),(1185,1139547610292166804),(1187,4464580473187998277652),(1188,8486470663285670854790),(1189,3383679),(1190,950360687451996212),(1191,8523265057949247488175),(1193,1148557009912430812),(1194,314474552710815711071929016361),(1197,1157562001888608320),(1199,1085494519158644788),(1200,120960373202996),(1201,140204713124072),(1204,101709120978984),(1205,2892097),(1207,15827743316089871400992),(1208,101712879157288),(1210,14093884496543291547703),(1211,38386863053417298511839264),(1214,633901471333153050184327233708),(1216,12987512183940916576288),(1218,3320765255823988736044),(1223,136904298946775),(1224,140204712927447),(1225,1753185),(1226,14765711508),(1227,9408852893621573304462),(1228,855785096552300691),(1229,299617157098853693286393544736),(1230,38388007003780588386451557),(1232,16979828883),(1234,14832746653),(1235,3416373),(1236,9445872508949925167261),(1237,131956697145449),(1239,140200551833772),(1240,38388006850631808615448607),(1242,172884214037699963453313920239611280605213),(1243,59487313999912299240833095701996822626),(1244,1153060607592603709),(1245,3449209),(1246,314473344264642967556929617951),(1247,314470019275912664308439752745),(1248,13577366650332836798481),(1249,3383655),(1250,14020097521899533074492),(1252,63144333707500738232306340074820542502),(1253,1139543211977138364),(1256,119860861976724),(1257,86867928686625),(1258,8449613206687204286623),(1259,314474553079777614144353992736),(1260,309520675531379683284700413984),(1261,4686036011203080978492),(1262,309521886338902304169849552916),(1263,314473646274736963220765335593),(1264,940931148534693700615275003949),(1265,14899929238),(1266,125354258882692),(1267,33854018585810625662386222),(1268,2576175539735826751410799137669158),(1269,136901613240372),(1272,38387896201690914952200230),(1273,9664012297),(1274,911162256478245238451875618857),(1277,11363716799950899028004),(1279,15385147560757058314260),(1281,62871706505693199774892168),(1282,11437553318590417379366),(1284,9187302781114833707069),(1285,1148550411231813822),(1288,14020097521899197399100),(1289,8855464076159572877366),(1290,37783433390982034291671069),(1291,37781330218939061262123040),(1292,287221736446443471758726266900),(1296,37783433354935644281241632),(1297,38388006967746290789048373),(1298,549700692219197856098387468438),(1300,3547447),(1301,1139543211641413806),(1302,3547445),(1303,93091752515155400356765716),(1307,123709152272436),(1308,106115557081140),(1310,93091568025197764837515309),(1312,1837538473331490847),(1315,1720444882952634419),(1320,2031703),(1325,14020097521898996146268),(1329,314474553079800153585719427120),(1333,123709487833238),(1335,14430011540),(1338,14093884498192089227295),(1339,1148550411231920335),(1342,14093884496544566927454),(1343,314470926191642825358326612016),(1345,9445818456959444705440),(1347,1144019871287582878),(1351,86869941952575),(1352,3121509),(1354,1040455223410835663),(1355,123709890969806),(1356,14430027926),(1357,118209782145156),(1360,38387490413869084560539692),(1361,11806479192864413949969),(1362,2576175538829538314154138227048489),(1363,103367511454560235886788630),(1367,1148557008301646014),(1371,9445818456958974943392),(1372,9445746396066401747101),(1376,77378373745326616365760657),(1380,1044962122310688903),(1381,2576175540341064600133237111128112),(1386,125909182554260),(1387,302206466937805720125092042900195741319176),(1389,108203214782563847118708774),(1390,38388007003775639509983263),(1397,108203214782563847118823462),(1400,111225861386506744732450857),(1402,115461677007078480159907902),(1404,1612345298226176038),(1407,131951059410985),(1410,1035951624051941510),(1412,1153045214429700129),(1416,1153060608466002139),(1417,14093884498194169970750),(1418,9445881516150320717996),(1423,124826276857169123924820030),(1434,111225344864159682825822285),(1435,38388006967746293205229633),(1438,11806425149670160670752),(1439,4685909879623765975069),(1441,1117018059497611305),(1442,140204712927451),(1445,108202698242201285109932073),(1451,968361341193601156),(1456,14093884494344268242975),(1461,1040453574142976132),(1462,14093884496544902029359),(1464,14094708658021262041135),(1466,123709488029855),(1470,108203214755541699464142895),(1473,107598678076773038438522948),(1474,139104932995301),(1476,14020088513049668231213),(1477,11806488233050628382752),(1479,7932955736241568268447),(1482,1720444884026351671),(1483,9298167939327006572692),(1484,1148557009375469775),(1487,2250741493063529701382),(1490,63473212942076378570752009616767696940),(1492,999917328870596740),(1495,37783101318059662709833774),(1500,1035927981531652233),(1501,125358419640452),(1506,8191322758107861598354),(1507,4686035998006323879967),(1508,1824027674583752780),(1510,14093884496544365289527),(1511,14429167637),(1514,140204444623080),(1516,111225787599528250737033264),(1521,14020088505353087230043),(1524,11806479219254303629329),(1526,38388006967746293205090369),(1528,7727890247903576009709022910128169),(1531,1153061709319905485),(1533,38387453479834794720493599),(1536,139104932602040),(1537,13134644787616005505101),(1538,130307430326404),(1543,14020088513050138124341),(1547,15101305038),(1550,2576175539736601708340871393149008),(1551,139104932864184),(1552,140204444491960),(1554,9335178533710866424028),(1555,1139547610292166844),(1556,9445872513900143747292),(1559,140204444229816),(1561,314474553079777614144354091049),(1562,139104932995256),(1564,111225344855152483302244369),(1568,14093884491596093440062),(1582,14765711556),(1586,118210789040263),(1587,107598678099293235598630948),(1589,4612194980714980483113),(1591,10920940901734180749329),(1592,120960373203077),(1593,1126026365982359730),(1594,9335137992517186986129),(1599,1153060608667033757),(1601,9445881514501254660255),(1603,136905372475575),(1605,1607818055877165076),(1606,118211594543254),(1608,139102650605716),(1609,14094540948),(1611,140202162643094),(1615,14093884498192558989367),(1617,115759001155155279460712518),(1618,136905372737720),(1620,136904768757953),(1621,136905372795105),(1623,9445881507353287975057),(1624,14899929286),(1625,122060220809351),(1626,14899929223),(1627,28715419661567709145317420),(1628,9335137996365948010660),(1629,118211594215559),(1631,1711436585125765173),(1632,1148554809277931677),(1633,9445872502354197823694),(1637,11363757332347545362452),(1639,9445881516150320914622),(1643,14765236371),(1645,11806488200064943972400),(1646,9408852908469007302810),(1649,9445881507353288368288),(1653,11437553318590417379350),(1654,13577312605488242237457),(1655,1135039063399170237),(1658,111225344864159681416273961),(1665,140204713124024),(1667,140202833797270),(1668,139103322128580),(1670,1144037465621373086),(1674,38386715538020300621275180),(1682,14020088513049064284205),(1684,131957436235919),(1695,1693419988130267191),(1696,13872514559911377379369),(1698,14020088509750731038780),(1699,139104932921569),(1701,139104932602039),(1702,11806488200064943783967),(1703,140204444229815),(1706,9335137996365679403184),(1707,107599010140684363212816420),(1708,139103322169492),(1710,13245334269153927553118),(1711,13134545706772720951337),(1714,1612349146651205719),(1716,1396163716931960851),(1721,38386900045993434027507756),(1724,123709689569425),(1725,139104932995304),(1728,314473344264642967556124303389),(1729,139103322169540),(1730,1139543212379906212),(1731,2031713),(1732,139103322169477),(1733,9371954918371362455710),(1734,4686036011203483729982),(1738,31131795439656287464644612),(1739,93091900341310668878880788),(1740,4021822604766240948252),(1742,11363649245956354228265),(1744,314474553079777614144354091056),(1747,124826276857168573564903465),(1749,14093884494345342033979),(1750,11806425149670295044137),(1751,14020088509751603486811),(1752,31133566403653505653219348),(1755,14093884498193834369118),(1756,4686036011203080994878),(1758,30829748429675369062522886),(1759,1819524072808636460),(1760,122060220309636),(1770,14020088509751603241019),(1771,11363649248705133256724),(1773,106115691372716),(1774,7121271975400583823510),(1775,11363487112520941248532),(1780,1022576255735541137062188507191),(1782,106113677393950),(1784,1612420065151197271),(1785,14020088505352482988085),(1790,7121262956101197283358),(1795,5192928280801130306443336580513926),(1802,113945944534689999508381741),(1803,1139536065151516876),(1804,314465485176778209904411656236),(1806,9335137992517052792977),(1812,38386973868998526354579500),(1816,126457864577158),(1818,1153054010859167904),(1819,126456051982423),(1823,139103322218702),(1826,596757225156310956348273844374),(1828,314470925933343354736255344681),(1833,38387564200849226951163935),(1834,14093884498194371297374),(1835,911231467998003576728762228781),(1836,108202919607636518030991401),(1838,11400551763843150684201),(1839,1130507972356915350),(1841,886403455692537632954362814505),(1844,11437661439067005837365),(1847,16980353230),(1848,1835095),(1849,140754200043703),(1850,35062649252999981638787113),(1853,1148541614467727495),(1854,13577312605488510992461),(1856,11806208965891655467037),(1857,125358352932996),(1859,14093884491596093415511),(1860,125908712800453),(1861,314470925933343350887830331423),(1865,8458398706495536010598005502025769),(1867,136905372770529),(1868,86867257516055),(1871,9445872501802562715780),(1872,9445872508949924913213),(1873,13208332683068834242601),(1875,1148554810352247009),(1877,1153045214363123871),(1883,14094316844858378477599),(1885,4686036011203685048382),(1886,309520675531379683284700364822),(1888,93998668456996079970009126),(1889,122060220710935),(1890,9335174022963003924637),(1898,314473646385417427662821318697),(1900,314473646274736963220564008998),(1901,309519165960660268824102510624),(1902,11806208974137992667153),(1904,120410952949910),(1907,125908510998661),(1911,2576175541549990419747866755711056),(1912,127008022913159),(1913,136905372770497),(1916,13577366650331427348521),(1917,9372081020809457844379),(1919,8855446083757739270353),(1923,140204713058509),(1925,14899970263),(1933,140204444623077),(1934,96718751479049958212427805),(1939,160624078421806672051872830817179434975253)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7541e0801f0119 0x29bc0af8459081e 0x1b4437382130672 0x138c02c8297025a) (w 0xfdc3168a770e3a 0x2c1406580451c62 0x32c425c823d08b6 0xfa439a8d071cf6)) (q (w 0x2252002c471000a 0x2214042833d155e 0x28a41f48d07018e 0x294071405990a6) (w 0x1961fe81cd1926 0x1a4444280591a7d 0x201c60b87c680b3 0x11c44478887152a))) (q (q (w 0x6dc032407187d2 0x1c439c80cb07aa 0x28b423a8085067a 0x1abc42988471452) (w 0x39ec02c88850d3e 0xfa468380c708e2 0x16634880050b82 0x884447833906e9)) (q (w 0x221442384f70d5a 0x1a3454a81fd0d5e 0xff41e18d59112a 0x1b9c23f84d31926) (w 0x1642388cb11cf6 0x19600283e90b82 0x19439c88b5111d 0x225434686af110a)))) (q (q (q (w 0x134c1fe8a9503fa 0x1b9c23f8c931ab2 0x39ec00285c100b2 0xfa465883c308e2) (w 0x1962e0800480b3 0x244478a950421 0x11c473d8d0701b2 0x4ec21a81ba80e3)) (q (w 0x32c4038857908b6 0x36400480651322 0xfa42388e7b1a0e 0x136c448406580b2) (w 0x324c060858f074e 0x19427b86e70ef2 0xa844c880050102 0x341c02c80d90012))) (q (q (w 0x1a341f484711cf6 0x161f48991112a 0x16002851907d1 0x16654d89990011) (w 0x114477c84c5005d 0x4fc4574065882a 0xb4a036c06d113e 0x37c43f407186ca)) (q (w 0x23622889f4810b 0x29630d82351271 0x1aca065c1c91125 0x4fe39d813b82ea) (w 0x72415e41b79126 0x105c4a988968377 0x7340138896839b 0x22120e6cf0b18ba))))) (q (q (q (q (w 0x101419e83470376 0xeec686888d01ba 0x223c38084711976 0x8c404841bb8002) (w 0x29fc022846710ea 0x22141a380d101a6 0xf040d786b90392 0x223c30984510376)) (q (w 0x13d423880010a6a 0x22440e680d1807e 0x3c2c62e80230712 0x12fc44981b708e2) (w 0x6ee2d2888e81a7 0x40db80d31122 0xa0408b40d39126 0x265401181b79176))) (q (q (w 0x224c0e6c00108e2 0x285a069c4bf01a6 0xb941a286a91e4e 0x75634a830304d6) (w 0xba20fec1b50ae1 0x2214108c1c91536 0x32ec0118f0b112e 0x8f62388995077a)) (q (w 0x1a5418182e510fd 0x21fa140c535007a 0x2bc140823d178e 0xeac1d8423d932a) (w 0x44c0c58067112e 0x3a0c02281d30392 0x3a2454c86b30d6e 0x14ac29280dd0e9e)))) (q (q (q (w 0xef401f823d0a5a 0x3c2c1c280010a6a 0x31741db84710046 0x1a541818995015e) (w 0x8440d581168227 0xb94455889d1536 0xe140368899005a 0xb44451418b8002)) (q (w 0x14ac29288ab1d12 0x2294453818b0a5a 0x8c62e80010226 0x2bc78584f508e2) (w 0x132434a8303132a 0x224c0698895097e 0x5d45ea88968227 0x21aa0c5c8930226))) (q (q (w 0x22140e9c97502ae 0x3c2c35c84f50392 0x1afc181817508e2 0x44c44984bf0316) (w 0x357a069c0d3112a 0x397a089c1691916 0x1c8470386810936 0x41bc80df0a8e)) (q (w 0x6641fa418b8e5e 0x9042288aca8333 0x2752108c6a11122 0xa0643f823d8a56) (w 0xeec0138897178e 0x2bc4478113111a 0x3c2c62e8995076e 0x224c14bc0010606)))))) (q (q (q (q (q (w 0x9a15ec0d3097e 0x1b2409a872709e2 0xb0e1328892826b 0x1b24393813504f1) (w 0xba644b813588e2 0x22346d88675049d 0x1ae40de8c650786 0xa0400083850446)) (q (w 0x90472983b709ea 0x31744ca83bd1122 0x12fc44a82e91e16 0xba625f81cc8503) (w 0xaf40698bcf0502 0x2452140c2c31126 0x26a434582bf0e32 0x44c6d882f104d2))) (q (q (w 0xbe4146890485f3 0x38465d85570782 0x2bc00485cf037a 0x335c35986b7076e) (w 0x3c2c62e89950046 0x1904000890d08e2 0x942b7428d81fa 0x96614867f1972)) (q (w 0xbe61c480430835 0x22521b3c1971409 0xa34380853505f2 0xaf444982c30502) (w 0x73425f838501a6 0x92069c893097e 0x9639d85cf0bea 0x272a0c5c52d0315)))) (q (q (q (w 0x23cc6ac84b9022a 0x2bc75081128503 0x265401183b70782 0x794012847118ba) (w 0x94140873b063e 0x4ec39d831f03ca 0x96000888f0e76 0x6f4247843318c9)) (q (w 0x1acc35b82231622 0x2fec45941e58002 0x8f41208613007a 0x13d439e88f311ee) (w 0x4d40f2873d11f6 0x3c2c62e8995077a 0x796000888f070a 0x156409a81cf1115))) (q (q (w 0x73c47941e583ca 0x6bc6a3888a8503 0x101454d8048851b 0x23dc30980f91b7e) (w 0xa340e7828111f6 0x265401183bd026a 0x794000888f08e2 0x1b5c1f887d7004a)) (q (w 0x9607e80d3097e 0x1264458e971119 0x16640ac8c6f10f1 0x32ac3a384b90ea6) (w 0x44c14188f50f5e 0xedc057804902d2 0xc0c0008c5d132a 0x232c35f81d28093))))) (q (q (q (q (w 0x13d465581c911f6 0x11c478586b917aa 0x12602481750606 0x223444882d1111d) (w 0x3a2444b84f50606 0x222c28b85110a32 0x22540008f0b18ba 0x94024c8950092)) (q (w 0x91a012c0d3097e 0x34e1a3892d1cd2 0x1e00080070371 0x298c40b8445175d) (w 0x30ca07cc6130d42 0x4d6448887f069a 0x12e2012c02505d1 0x35644e58741022a))) (q (q (w 0x9601288928373 0x20fa0e9c3bb08ed 0x10bc1fe41e5950e 0xa063a084fb09aa) (w 0xfea146c3af08fd 0x29dc22f83fd07b2 0x321c443402b8056 0x22346d88264857b)) (q (w 0x1acc0ba888504d6 0xaf44438ef30e92 0x31744ca83b7015e 0x3b1215ec025097e) (w 0x1cfc63f86b30ad6 0x12fc62e81cd110e 0x26e473a431f804a 0x7021b5c6970c6e)))) (q (q (q (w 0x22da0e0c6a10c26 0x208441c846900ca 0x21b44378a2d0ce6 0x166453e887310d6) (w 0x1acc27a83b7015e 0x1afc7858c5d132a 0x237c46e874f0d2a 0x9425f88d911c6)) (q (w 0x1e2a1b8c7010002 0x20e403243759d82 0x21b44378a2d1042 0x169c34a8db710e6) (w 0x444788951122 0x3c2c27a82bd063e 0x222c25f8995015e 0xbbe177888c80cb))) (q (q (w 0x444788951122 0x23cc35f824e872f 0xe5c47a889511ee 0x343406e8a990786) (w 0x1940f3824d0782 0x8c0e684f5077a 0x11c47858c5d132a 0xdc43808001097e)) (q (w 0x220a032c2bd063e 0x79c35b42bd861a 0xa3e2a8828e863f 0x1c8a1b8c2230d65) (w 0xc6c44b43979a52 0x1664147888c873f 0x39cc3598e89110a 0x148c29483b7015e))))))) (q (q (q (q (q (q (w 0x31744ca839f0e66 0x223c44388971e16 0x1940008025097e 0x43c46940659126) (w 0x145c23d428f816a 0xf14286439f8a22 0xe9e0ad84b88743 0x73a18fc74b063d)) (q (w 0x3c2a1d5cd47035e 0xba444943af897e 0xff42068c5c85d3 0x56c216854d1572) (w 0x12fc449874b05d2 0x96012888700ca 0x6a032c5011d15 0x14a4667401b81e2))) (q (q (w 0x5f400c81de81e3 0x10f4131417d8362 0x81c1048039011e 0x2b041d983651bb6) (w 0xe63a6846502ba 0x23e270839f0501 0x32347708e6f0831 0x1fdc052420788e2)) (q (w 0x12bc737407f80fe 0x1f2c78e40a584f2 0x3aa104c30101a6 0x43429d8e810886) (w 0x1d9440587cd0692 0xc043d889ff08c6 0x140443840eb8292 0x13d44b7410d828a)))) (q (q (q (w 0x14ec27c8bae828b 0x115c61c827f0146 0x50e2d381430486 0x32606680c90ead) (w 0x3360c98111038d 0x7342798d8b00f9 0x1c406f81168223 0x225c177889480e3)) (q (w 0x3004126888f1122 0x64e449800103ce 0x11f20e3c1af0d65 0x13bc19480bf01a2) (w 0x22440dd8c910712 0x34623888930002 0x39bc44280851919 0x34443e81cd0412))) (q (q (w 0x22440dd888f08e2 0x221c08688930002 0x224444b84510326 0x944498001111e) (w 0x22540e382ee81a3 0x224444b80d10e9e 0x224c0008193111e 0x11c405240d18a6a)) (q (w 0x1c9c0e380a58d92 0x3b9a0c9c0d11126 0x3b9c00441e7817e 0xd8465a83290413) (w 0x14d404389d30a5a 0x32c41e1811e8487 0xcf4432852d0dc6 0x286440f8a2d10fe))))) (q (q (q (q (w 0x223c2a0880705ca 0x9ac18186950002 0x2406b887e823f 0x3f46468cb503aa) (w 0x324c5cb8e89004e 0x47c0578ee70902 0x223c29a84710486 0x221408fc8950002)) (q (w 0x9412680cb12e2 0x223c2d280d107f6 0x22440c988930002 0x2141bd887c8197) (w 0x72402b8117077a 0x8c411b8875110a 0x2704165880702c2 0x2bc21f8c6717b2))) (q (q (w 0x28b43c0870d1072 0x219442f88610902 0xbf46f983b70772 0x11c418d88870606) (w 0x32c44685510bbe 0x11440c988950d2a 0x34444788910b4a 0x15e4498001004a)) (q (w 0xdba065c0630011 0x64e1fd80d18e4e 0x1e2a0eac7330951 0x14ac0638cb107da) (w 0x2c4443f848f040e 0x2214359819700ca 0x22443098d4b0e7e 0x98e000888f0d42)))) (q (q (q (w 0x221443f8085040d 0x98c443843b021a 0x81e4488001111e 0x241c1038193112d) (w 0xcf44db42078002 0x20cc04289c3048e 0x184c350808d021a 0x1cfc44b8887037a)) (q (w 0x1ae435989630aa2 0x241c1038223111a 0x22442288001111e 0x2f240638374811b) (w 0xd441e687a3022e 0x19403f89bf10fe 0xc5c3508613032e 0x114434a8001111e))) (q (q (w 0x3b9c05f811080cb 0xb2416a8a9b01be 0x368203fc0010026 0x90418182111c52) (w 0x194442807f110e 0x225c18b8c1d0bce 0x444789070a6a 0x225434a889108a2)) (q (w 0x13b41d44065811a 0x3a2403fc3fd18ba 0xfec2388a99192e 0xe6c04840bf8002) (w 0xcbc022805d09e6 0x32c465a807d1dfe 0x30bc39980011e16 0xeec22e88ba808b)))))) (q (q (q (q (q (w 0x21d402280271926 0x137443f85fd0286 0x24c441c880b0952 0x1edc3dd87bd0e66) (w 0x1aa408f878b110e 0x223c4838535110a 0x225434a889108e2 0x2fc063800107f6)) (q (w 0xf4181879c808b 0x2a6c06f88871dce 0x2fc02288911a9e 0x23444a853500ca) (w 0x443758884807b 0x88c44686b918d6 0x223c0468895007a 0x75201ec8910002))) (q (q (w 0xf402b40458002 0x222a01ec893004a 0x34405240578756 0x402b83fb0e4e) (w 0x1766bc854a80af 0x15e01e80571125 0x184c35085611839 0x24d2032c5df14b6)) (q (w 0x2dd44a5887f069a 0x288c508888510b2 0x225c18f88870606 0x1a54000888f1116) (w 0x3af2046c891112a 0x221409c833d0d52 0x7240638869065e 0x341c22d85190e62)))) (q (q (q (w 0x223c44588871842 0xc6c23888950002 0x9401e8057011a 0x72412640579126) (w 0x13841cf8dc0811b 0x2a5c1cf40919b12 0x28b401740a58a2e 0x277440f886502c6)) (q (w 0x1a5435f85410dc6 0x28a43c58884817f 0x1b8c77388651536 0x8a434a86bf015e) (w 0xf0c43e8895061e 0x32c427184e1018e 0x22440528f0b13c6 0x444786a11116))) (q (q (w 0x1a5c032889481a3 0x263c068888d039e 0x223c448888b112e 0x15c483803d004a) (w 0x222a068c8930002 0xe7424c403d807a 0xcbc35b8097037a 0x41fd85190e62)) (q (w 0x224c02b80d1007a 0x15e1b08008807b 0xf0c27a8ca31b6d 0x184c3508497092a) (w 0x5d44b886b8812f 0x77a068c893007a 0xff206fc1d91772 0xb7c275800d040a))))) (q (q (q (q (w 0x4446889506d6 0x224c238803d0e92 0x712006c6a901a2 0x39d435f82fb014e) (w 0x3434a888d112e 0x173c2cc864104ca 0x36068803d1126 0x173c06883df1109)) (q (w 0x1acc006803d1126 0x221c449803d0e92 0x1e9c78383fc801b 0x27442fe8c968223) (w 0x41fd84711776 0x221472e8422823f 0x47c057888f111a 0x30bc77980451a9e))) (q (q (w 0xf400680d10002 0xe74652400d9126 0x428c82b3065e 0xac464b40458e5e) (w 0x34639786b701e2 0x201a006c00d110d 0x28b40808ceb012a 0x6740ab88650f6e)) (q (w 0x1afc13583471422 0x221434a8303127e 0x1ae409f81c9112a 0x223c2e7855908e2) (w 0x225c74b888b0002 0x323411e807e812b 0x2144f18a991dc2 0x6f444a8bc710fe)))) (q (q (q (w 0x423886b91af6 0x3a5c44585cf070a 0x12aa03fc095112e 0x19b440884fd1806) (w 0x21ac516870d02de 0x217c27287df033a 0x24fc10d815710ca 0x2844220826b068e)) (q (w 0x225444283030d7e 0x11c435c813f0392 0x1a5c3508175090e 0x4447859f0aa2) (w 0x254156888a812b 0x25603f8897111a 0x3c60dc84e10399 0x12644984e30091))) (q (q (w 0x10c59f8085022d 0x417c841b10fa 0x225c0068385007a 0x2742021c5351126) (w 0x2140578ee1191a 0x2f1c44289dd10fe 0x225418189550d7e 0x225c000888f0086)) (q (w 0x223434b809502d2 0x9401e800d00fe 0x21fa021c89308e2 0x22544018b750ec6) (w 0x3c40248139037a 0x222c3a384b9194a 0x225c04a83850086 0x3403f888d0d2e)))))))) (q (q (q (q (q (q (q (w 0x10e0128893007a 0x3ac43e84ed052d 0x13d444580af07fe 0x1f422d89d107fa) (w 0x62c068889510fe 0xfec0ba81bd0222 0x42388bd50d6e 0x34021872f070a)) (q (w 0x3601e8893004a 0x960fc867113e1 0x93a01ec0ab1df5 0x10e35f83cb0a0e) (w 0x1b82024c55503f9 0x1fe35f8a111b32 0x9204ac1ad1c89 0x9ac1e385ad032e))) (q (q (w 0x2ae2df8e62804b 0x3374176885b01ed 0x2382068c4730d9e 0x1832075c911051e) (w 0x3c60ef857102fe 0x3de1428b9f0511 0x222c080c00d1325 0x39643318d5c8223)) (q (w 0x35a40a6848d01ee 0xd541a882a90556 0x369c7248ec10f52 0x169c309826b032e) (w 0x45e42588c881ef 0x4fe2848dfd0769 0x28644a80a105b1 0x110468a4143910e)))) (q (q (q (w 0x10c15785030996 0x223412780650aa2 0x1aec44b81af0d7e 0xc3c34a89711842) (w 0x9940068889078e 0x3aac02e40439126 0x21fc6f684f515fe 0x14d412280f7154a)) (q (w 0xdb41cb405d8d4e 0x31c74c89970a42 0x25041d1842c81ef 0x12441fe84bf09ea) (w 0x19c433b8ad50dc6 0x1cc5a580af0c22 0x24c441187f51996 0x1edc3dd87bd134e))) (q (q (w 0x225c02580f70f16 0x10c008888d00ba 0x1d2c18786950d4e 0x22241e380010376) (w 0x22144498265001a 0x1202008c1110286 0x444434043926e 0x44444988910daa)) (q (w 0x1760e48c1e8023 0x184c74380b715e1 0x217417140738482 0x22140e38032816f) (w 0x6f460f40f78e7a 0x224c44a80f7070a 0x288c44240f7801a 0xe0443a414384ca))))) (q (q (q (q (w 0x12c0e3888d03d2 0x80444b887f0e62 0x49a0a1c143110a 0x17944e1894b1ae6) (w 0x2cf451087cb0bce 0xd2c1a086bf0482 0xcfc4ec414d9866 0x303c2618107175e)) (q (w 0x19c430a86170dc6 0x20944328b4b1cb2 0xa1c05880b3042a 0x9ac0cb833704ce) (w 0xa2a0b7c6950602 0x1a5422a835b1df2 0x269c3e589c30f9e 0x1f4441c87cd1262))) (q (q (w 0x22120c5caa302ff 0x38dc13283c702de 0x3dc0a189070002 0x4408888930002) (w 0x225a07bc00d1112 0x20e46ef8073016e 0x1f343e8894b134e 0x10b409c8b3d0f96)) (q (w 0x2c442ac8cc3083e 0x22a435980af0446 0xb0c02e81bb09c2 0xc0400088950e7a) (w 0x176449800d1112 0x308444b8bed1119 0x1ce1e381c9011a 0x3444488930586)))) (q (q (q (w 0x132c6b980f8816f 0x2fe05f82bd0986 0x2bc467a84210331 0x20e40938adb1d0e) (w 0x216443089c31296 0x2fc05881071422 0x10040a683410696 0x1a5418086131866)) (q (w 0x2fe1e386a70482 0xba07cc3010315 0x1f2c4e18695057a 0x1b0a017c7cd134e) (w 0x1b8c76d86430146 0x107c28e8543097e 0xbc0578ad507fa 0x1f444e189311072))) (q (q (w 0x1a459e87cb0f9a 0x3e443a8d79195e 0x223444b87310096 0xf1c63586950602) (w 0x222444986a7017e 0x44838265001a 0x3dc02e80b71126 0x21f444880110222)) (q (w 0xbe73888888023 0x71c0c6811507a5 0x330a02ec8a90e7a 0x309c5888115085a) (w 0x351c111873d09d2 0x225400088a900ba 0x17600888930222 0x221a034c96b0a75)))))) (q (q (q (q (q (w 0x28e4498111063e 0x21fc43a81410265 0x225c3988cc100c2 0x444784e31446) (w 0x2dc0398884816f 0x340518889111e 0x17400888930002 0x45c46b40738222)) (q (w 0x63c38b82be8147 0x145411283fd1d12 0x13450140bf89ea 0x4c405f8d7907fa) (w 0x36c218807b0aa6 0x39f2026c14f09c6 0xd441a78baf1066 0x140c28389c30476))) (q (q (w 0x86c0558aa507f2 0x1a9c35f861304a2 0x221a03dc3c7032e 0x19dc24884f51182) (w 0x1ef441187f51696 0x21fc067878b0f76 0xf1c03d88971982 0x99435384e30a6a)) (q (w 0x2ae425888480f7 0x1ee03d80bf910e 0x2de0008907016e 0x140c283893100fd) (w 0x11246768817106a 0x4d419e804d10ea 0x1a5407e86131866 0x1a9c12083030a6a)))) (q (q (q (w 0x3b72026cc6b111a 0x18443f887502fe 0x13444b87311982 0x221444687ab0012) (w 0x31ac181833109c6 0x4483807b016e 0x1cc4448265078e 0x444449805d001a)) (q (w 0x135a008c8910022 0x5640308d7919c6 0x152c71a84ba809b 0xff202ec46502a6) (w 0x38d475584bb1506 0x1ee60f889480e7 0x279400440b79196 0x54c547839081b7))) (q (q (w 0x31bc43a8e1d0272 0x5a42c387cd0f26 0x16640c682f1111a 0x1d1c27086530d66) (w 0x221c44b88930022 0x28644588950142 0x9425f8b0913b1 0x9ac34a834713d2)) (q (w 0x21fa012c1970606 0x31bc53a887500ba 0x5a40c1879310d6 0x16b435985cf111a) (w 0x2224000888f112e 0x2ac4438303001a 0x17644980110e8e 0x3c1c5cc8b4507f9))))) (q (q (q (q (w 0x320c2308df081ef 0x222419383790d02 0x2f542cc8747001a 0x10a07cc0111126) (w 0x305c29e80af0c5a 0x1fbc2c38283076e 0x2f542cc8747134e 0x224c78d888d02d2)) (q (w 0x37b403940438022 0x2a9a07ec74910fe 0x14241ab81f90fe6 0x45606781970d4e) (w 0x1ffc44b8ea71119 0x65c07e80cf022a 0x16b444580ab04d6 0x221c129849d078e))) (q (q (w 0x99400688890022 0x194c01940ab9126 0x5d46558110819f 0x172088c8930022) (w 0x44405580a1004a 0x444786a7112e 0x40444587471112 0x960088893001a)) (q (w 0x1a0411881a70e3d 0xedc1f3847d0fa6 0x9439786b302ea 0x127444588930022) (w 0x365202ec00d1112 0x25046ce871f03da 0x206c05780b3145a 0x184402e8d5f0226)))) (q (q (q (w 0x207c1fe8af91aca 0x29dc2c380d10f26 0xc0c07c859f0aae 0x32940de80f7112a) (w 0x444780ab070a 0x1acc0ba8f1b111a 0x224c00880250e5e 0x34444849d1116)) (q (w 0x8cc312405d90fa 0x1f341c680891aca 0xcf40f686bd08c2 0x2c5438e89370086) (w 0x147421b8a0b0c5a 0x1bc02e8c17083e 0x167c380864110fa 0xc0c07c887f02d2))) (q (q (w 0x32940de80f7112a 0x444780ab070a 0x1acc0ba8f1b111a 0x224c00880250e5e) (w 0x34444849d1116 0x31bc03088748087 0x10c27185870f26 0x5d444a81690606)) (q (w 0x167c44586b301ee 0x2ac0068889093a 0x2234000888f0e5e 0x4444980251e36) (w 0x3102008c3e9001b 0xb84222844b0172 0x252c2dd85650432 0xe82012c69b108e))))))) (q (q (q (q (q (q (w 0xd1c5e68b1f0d8a 0x15fa021c6131296 0xada01ac57d006a 0x26840b8405d834a) (w 0x22030c4711b12 0x8ac0064089905a 0xb6405a88948143 0x11c46388b6a8157)) (q (w 0x1c0a05cc51b09c6 0x21f2068cd891536 0x35c187800903ce 0x11c409b815701ba) (w 0x3400288970d7e 0x21fc75b8cb281ef 0x21f423f80b9077a 0x3400288971b2e))) (q (q (w 0x28b42388a95182e 0x2ac423894b10a6 0x11c454a8c170f8e 0x1a6419986910d5e) (w 0x2e60068005112e 0x1c0c57a84b10781 0x22540638d091b12 0x221c07f8347052a)) (q (w 0x223c238826b0172 0x252c4298a2d1452 0xccc34886af108e 0x3400288970d32) (w 0x4c01180588173 0x2214238888712d2 0x1914030889480b3 0x16407d834d10fa)))) (q (q (q (w 0x22145ba8ef110fe 0xccc34886af0172 0x3400288970d32 0x11c44478a95182e) (w 0x3425088890022 0x177c07b888c80b3 0x2ac49a81f1067a 0x21fc443851b02aa)) (q (w 0x184c2bc82cd01a6 0x1abc423894b1092 0x1444b86990d22 0x2a6c12340d3801a) (w 0x22544438d89069a 0x2dd443f81670156 0x1abc42380d3110a 0x225c34c85350d22))) (q (q (w 0x34e0068889000a 0xccc00884a100b2 0x4ba02cc891001a 0x223460b839f0046) (w 0x22442388093152a 0x18407d887c8127 0x24c0558895110e 0x1a6443f86af1092)) (q (w 0x223c442889716ea 0x222406980b9000a 0xccc44880590942 0x4600686910022) (w 0x5c26886870b11 0x67c0fd81dd03b2 0x9ea00bc1ad037e 0x13846c4891903ca))))) (q (q (q (q (w 0x1d0406881b91396 0x1665ba84710022 0x309432f86cd0425 0x36240478c051d06) (w 0x22243a08d8309c2 0x17ac4e240618b32 0x1372047c00d061a 0x343488cbf1b32)) (q (w 0x2e63a683a68127 0x24a068c4e10501 0xbec5b08d450a16 0x21f2049c00d0d22) (w 0xfa405580b91b2e 0x1a443578853145a 0x221400288970d32 0x223c4448887002e))) (q (q (w 0xff2069c00d0022 0x7ac01e839f04ae 0x11c40bb8c17058e 0x15540d483e900c2) (w 0x1406983eb0622 0x22244438017001a 0x225201ec011111e 0x21fa030c1611b0a)) (q (w 0x19c0a0855f0036 0x83c1c988750272 0x8345b8812b0336 0x21f46de875103b2) (w 0xbc4179818f02c2 0xb5c51788950062 0xd1c4a38a0505d6 0x1ab4150826b01fe)))) (q (q (q (w 0xe14008888f037e 0x214c5168a290faa 0x1a4435788471296 0x3400288970d32) (w 0x9a404282be8037 0x204143834d01a7 0x225c34883030c8a 0x214c516800d000a)) (q (w 0x225402c83e881ef 0x6c44281ad01ee 0x1a6444786910d5e 0x341c28005112e) (w 0x3a2417682568037 0x16662e839f03d6 0xfa42388c1702ee 0xfac18885550352))) (q (q (w 0x2224008800d0036 0x223200dc03d111e 0x375c14181f700c2 0x214c4248a2d1262) (w 0x18617f800d0022 0x155460b81a900b1 0xfa41f584710622 0x6c0f680610d5e)) (q (w 0x223c0088691007a 0x222400288970d32 0x1364515401b801a 0x15542fa81a90e2a) (w 0xad201ec1bf0622 0x10246a2850b0062 0x3cc56e83570dc6 0x37b418c830f0166)))))) (q (q (q (q (q (w 0x2e425c86bf10fa 0x128c1f480ab0e9a 0x21244238a291262 0x1a6434886af10a6) (w 0x221400d8005112e 0x223c4448887002e 0x127a02cc00d0022 0xfac18883e908e2)) (q (w 0x44006805900c3 0x6c0578889111e 0x21f41db804080b3 0x5b44fd830b03ea) (w 0x22543a1803d111a 0x212470a8a2d0ce6 0x1a6434886af10a6 0x5c4428005112e))) (q (q (w 0x164030800d0022 0x22244478011110e 0x5e00d80af001a 0x6c057835f1111) (w 0x264237403d801a 0xa14308855b1caa 0x209c5c782691266 0x10240f1887f035a)) (q (w 0xcf41a68341110a 0x3fc607812313b6 0x225435f83030c8a 0x223c0df8641007a) (w 0x28b43ea801b0022 0x252c424893110a6 0x1a6434886af108e 0x5c4448005112e)))) (q (q (q (w 0x28f466d403d801a 0x10617f800d0d22 0x6fc43f80850129 0x13d463a889480b3) (w 0x21d41428a470c8a 0x21f4445814103de 0x3ec01689bd071e 0x1044428059069a)) (q (w 0x252c01e81ed05fe 0x214c42387d5145a 0x223c00886910d5e 0x222400288970d32) (w 0x2bc030800d002e 0x4400688890036 0x5e00684a1111e 0x3400dc0ab07d1))) (q (q (w 0xc4007402d910e 0x2b741bf8a40801f 0x21fc371840901aa 0x365c05980f30162) (w 0x1d3443e84b7061e 0x28b449883e90172 0x1a4435788531092 0x5c34d85a90022)) (q (w 0x225c01686bf110e 0xc60068889000a 0x130c5208aa11ca9 0x1a444e286e30bd2) (w 0xf618786bf001a 0x1c342368c030849 0x216442f809d1386 0x342d4803d10ca))))) (q (q (q (q (w 0x2a8401a40598aa2 0x274205882108da 0x164439886b10da 0x1544006869b0b52) (w 0x129c02f40598f4a 0x98460182b71542 0x270c386818f006a 0x216442f8781006e)) (q (w 0x1d41e4855110ca 0x20841304035809e 0x17a4261886d130a 0xd44e286e3007a) (w 0x1e9402c875b0792 0x1a6c2d486910f46 0xd618786bf001a 0x2df408183e30105))) (q (q (w 0x208409286e306d2 0x21b43c2876f1262 0x1dc589887310d6 0x16a4348861f06b2) (w 0xc3c35f800d0d36 0x3b428b8248806f 0xb6c0f5403d87fa 0x18fc05781a7006a)) (q (w 0xdc01e83f70686 0xcec005817d111a 0xeb443a80090272 0x31c06c887d0496) (w 0x2c143a6803910fe 0x1c416a84710172 0x25a400982d307d2 0xb436b8031110a)))) (q (q (q (w 0x15e40088887033e 0x22240028897002e 0x36240db400b801a 0xc61f48d590372) (w 0x5c2bc8011001a 0xde4448895006b 0xb9c403800f13f5 0x34348834719d6)) (q (w 0x14dc5c5400f8606 0x13f42608ba5130a 0x24c11340398d7e 0x2dd443f834d01f6) (w 0x276c20488471296 0x225c35f8c0f0606 0x1abc4248931000a 0x222c006869b0d22))) (q (q (w 0x3c4428039007b 0xc0c4ed8c0f0812 0x252c01b84390d7e 0x1f545148a2d1262) (w 0x1abc4298849108e 0x4432086910016 0x225c00b869b0b52 0x2e0068889000a)) (q (w 0x343488e150d5d 0x36413e8ddc806f 0x13e2a884408073 0x24027817d1119) (w 0x25a400982d30072 0xb435f8037110a 0x16a40088887033e 0x1444b80170d36))))))))) (q (q (q (q (q (q (q (q (w 0x2c0f6800d1112 0xb601a88888027 0x72c512823d0aed 0x2e3c15c887d034a) (w 0x21fc0428139020e 0x9a41a683950362 0x27842ee81f3111a 0x7dc04782730102)) (q (w 0x225435f89db01ea 0x24c40208885005a 0x214c42487d5145a 0x7b400982ff0d5e) (w 0x222400288970016 0x1a6c2d480110d22 0x34250800d002e 0x4e00d88868017))) (q (q (w 0x17d42f98e3f030d 0xc442aa85c31b0a 0x3a4c6ac40178e82 0x1d0400b888d09c2) (w 0x1a6435788490022 0x17043488005112e 0x5e1f4800d0016 0x3200dc00d112a)) (q (w 0xe7c4f1402d8946 0x11c405c8c17051a 0x24f40c140358022 0x1abc42480110172) (w 0x1a4400288970d32 0xde006800b0b82 0xd601b80351119 0x276c09183410839)))) (q (q (q (w 0xc0c3038c0f05ba 0x11c454a8035110e 0x6c35f802d1116 0x1f540088641111e) (w 0x252c424893110a6 0x225c34c86af108e 0x2c2e08691000a 0xc444a401b801a)) (q (w 0x6c2bc800d0022 0x3a43cd402d9112 0x334413826d06a6 0x3cc4f986e30812) (w 0x21f46f6815d061e 0x1d3405c80370972 0x1e644dd80110c82 0x270c424893110a6))) (q (q (w 0x1a6435788471296 0x6c00585c10d22 0x3400288970d7e 0x3c01e88848023) (w 0x128c1f48011110e 0x28b4514801b005a 0x1abc424893110a6 0x222400288970d32)) (q (w 0x3400585c10d22 0x3400b8888801f 0x63c0694011912a 0x70c142833d069a) (w 0x8e417f8885071e 0x1e6451487d506ce 0x1a643578853145a 0x1a444448005112e))))) (q (q (q (q (w 0x3c0b1800d0b82 0x4444780130016 0x187472a4011801a 0x21fc52088c50346) (w 0xdfc5c785ed0f1e 0x349437080810eb6 0x2214134826f031e 0x1afc186805100a6)) (q (w 0x28420982671392 0x3c0f08011057a 0x1e6451689311296 0x1abc4298849108e) (w 0x222400288970d32 0x3400585c10d22 0x243a005c00d0942 0x57a006c8ed000a))) (q (q (w 0x12e46aa851b041e 0x385c3a080d10372 0x3e23885991356 0x4620385e91705) (w 0x3a240f5800b04ed 0x257c18881a9045e 0x22009c00b0aaa 0x33bc07889131592)) (q (w 0x1241d2822d082e 0x82c0bd8555036a 0x74c37340178016 0x11c41f4835f1a12) (w 0x225400584a11112 0xefc11e80888037 0x2c195402d88e2 0xd600381808063)))) (q (q (q (w 0xde00d80311125 0xe61a386130251 0x221201ec0010325 0x394c01c887f07de) (w 0x904000888f0916 0x2446ac40398016 0xf444b80391116 0x221c3148b851122)) (q (w 0x2254238801b1126 0x224a01bc00b006e 0xdc414801b8036 0x309a01bc00b112a) (w 0x2c4a18c1f0526 0xdc44a801b005e 0x21f408e89b48037 0x222c44785a909ee))) (q (q (w 0x222400d80131126 0x252c406402f8016 0x211c18487d51262 0x1abc43e88531092) (w 0x222c448833309ee 0x221c1a38d87005e 0x2224449868d0d4a 0x16a017c00b0036)) (q (w 0x76406f81df02ba 0x67c3a684b91136 0x82c0bd80130362 0x1b9c10440138016) (w 0x146c09b80dd01ae 0x59c19e887f1bda 0xccc00b888f1d76 0x128c44580131122)))))) (q (q (q (q (q (w 0x2224449868d005e 0x2c150801b0dae 0x524333401394a2 0x184c4ef40178612) (w 0x16ac1848606805f 0x128c44584f710fa 0x17043578db909ea 0x6c34686a50c82)) (q (w 0xde0058889068e 0x1e8c27b8bc91115 0xc2417b838b10fa 0x20e44f08dad0726) (w 0x213c30d87d51262 0x36e46c688531092 0x22442e08d410482 0x1a9435f8889006e))) (q (q (w 0x2c1a3801b0d1a 0x4c44988870942 0xc4465984a4806f 0x2b7427a842b111e) (w 0xfa43a684b710fe 0x1a3435285c10d5e 0x2c44484710036 0x19e476182a88073)) (q (w 0x39642bf84f50786 0x28a40cb86131b4e 0x350442389c310a6 0xb4071403d8d4a) (w 0xe7c45f89e31966 0x222c54a8c1718ba 0x170401e888f0946 0x222423880391122)))) (q (q (q (w 0x128400582a10036 0x4e00980371126 0x16fc5f480550f91 0x140c2402d8482) (w 0x4e4498013112e 0x29201bc00b079d 0x2a6c01cc9e3066a 0x22241f48037110a)) (q (w 0x4e44984a10026 0x13d443f8cb500ad 0xf6352891f125e 0x19e454c83c31695) (w 0x208415182a5018e 0xf4439886d1452 0xd1c35281970b5a 0x435c89eb111e))) (q (q (w 0x2b4235403d8016 0x32d406380090822 0xd8c4d28027192e 0xc423881b312c2) (w 0x2c00980371122 0x13d40348b3c804f 0x21f46e083090992 0x10623886d7172e)) (q (w 0x2522024cef3110d 0xd5c43f83cd16ae 0x435f86131db2 0x9940cb85ad08e2) (w 0x2c1968886809f 0x144027889680a3 0x6c44280491122 0x1260098031006e))))) (q (q (q (q (w 0x3a5c2e7803d1115 0x4c01880370036 0x223c0178890807b 0x13e483802f910a) (w 0x400d86bf007a 0xf602480130062 0x102029cf1b112d 0x22441218451004e)) (q (w 0xfec442888f1116 0xdc000801b112e 0xf402980490062 0xd1420840278026) (w 0x223c448887f00de 0x32d40048361110a 0x13dc01c80a5018e 0xf40298027131e))) (q (q (w 0x222401b80310092 0x9e00580130002 0x258405680cb1349 0x4a01bc00b08e2) (w 0x2c12a40318062 0x5e26480168073 0x12b201ec00b146d 0x9c00985cf093a)) (q (w 0x4c000804e8083 0x10400d86bf0062 0x12602980128083 0x219a027c49d004d) (w 0x10b44f983450272 0x138c02683fd10fe 0x241c0d983631982 0x1cc444882410002)))) (q (q (q (w 0x13600580130096 0xd7443a838110fd 0x13443e8309005a 0x224444b87310096) (w 0x6c0cb804f1116 0x12401880270026 0x4c000888f0082 0x23444434027910a)) (q (w 0x13c00580131116 0x173c0544027804e 0xb60058013004e 0x68444480350119) (w 0x2c00982c504ea 0xd604680128063 0x1274018c031004d 0x1c2c2c9854e8083))) (q (q (w 0x275c4d8833d10fe 0x54000888f112e 0xc444882410016 0xb416282750342) (w 0x9c01a801b0026 0x246c445401b8016 0x4c01380410036 0x2fc445401b8016)) (q (w 0x9c15080410036 0x19d43ac40138026 0xc2450a83910f96 0x2c14d401b8292) (w 0xb60058298804f 0xb02018c00b059d 0x2c19040358016 0x126005829c8083))))))) (q (q (q (q (q (q (w 0x6ca025c00b053d 0x2c05d404d8016 0x14e0058292809f 0x9d202ac00b0185) (w 0x2c14840578016 0x16e00585c480b3 0x28e202fc00b13d5 0x2c18e40618016)) (q (w 0x1c6005860a80d3 0xce203ac00b0c51 0x2c31e40778016 0x226005864c8107) (w 0x19f2046c00b0c9d 0x2c36c408f8016 0x24e00587088123 0x1ee204ac00b0969))) (q (q (w 0x2c3ec40998016 0x286005837c813b 0x2012052c00b0fcd 0x2c43d40ad8016) (w 0x2c600584f6815f 0xc4a059c00b1171 0x2c46840b98016 0x2fe00589128177)) (q (w 0x1812061c00b1235 0x2c37340cb8016 0x346005894c819b 0x2582054c00b0151) (w 0x2c16240d38016 0x35e005815081ab 0xc8a014c00b0051 0x2c18a40df8016)))) (q (q (q (w 0x3a6005821e81c7 0x5e2076c00b0415 0x2c00a40f18016 0x3ce005821c802b) (w 0xcb207bc00b02e5 0x2c12f40f98016 0x3fe00581d081f7 0x96a080c00b07a1)) (q (w 0x2c26641038016 0x27e005809e820f 0x972010c00b0041 0x2c00e41118016) (w 0x44e005844e803b 0x76a005c00b0179 0x3240ca40bd8282 0x45606f802c8193))) (q (q (w 0x1e8a08bc0e9183d 0x221a091c23b046a 0x2422092c8930176 0x23ba093c8dd0176) (w 0x1a944694129864a 0x361c445412b8d32 0x2fc04a8008825f 0x15407880268263)) (q (w 0x13c06c80ca804f 0x3cc08380270012 0x29044ba404f80ae 0x12e078804a8197) (w 0x27c09840f18012 0x27e0768057020e 0x12e00480550095 0x452078c3bd01e1))))) (q (q (q (q (w 0x2fc0254115809a 0x2fe2c481308097 0xe609781750071 0xe43a780e90d6d) (w 0x223201cc12f0e02 0x37468641338026 0x3c2c06ec0cd0782 0x11c44ca802318ba)) (q (w 0x18c43f41358026 0x1bd4737810d0096 0x10142288135097e 0x4380888f1122) (w 0xd1c07486b7084e 0x221c0978889110a 0xe4444804f0266 0x13cc03e40399116))) (q (q (w 0x94c448404b9e16 0x11c40268bba80c7 0x3c4001807d8026 0xe407480df015a) (w 0x1afc77740ad825e 0x13d4009888d112a 0x166413284510096 0xe403180e90d72)) (q (w 0x25a056c0ad025e 0x8c62e8f0b01ba 0x4c3808471132a 0x15443498065097e) (w 0x23cc47a88950b3e 0xe40008063015a 0x3a46008013025e 0xe64448039025e)))) (q (q (q (w 0x223c43e80171109 0x400bc887112a 0x19c0ed887480c7 0x1b6c2d08347032e) (w 0x22344478891110a 0x4bc00085fd110e 0x7c64680130072 0x29bc24180210032)) (q (w 0x13403a80d300fa 0x66009812f08e2 0x60200fc0d500c5 0x5c010c0570042) (w 0x24401c8001003e 0x3a7a00bc013025e 0x11fc62e802300a6 0x32c200fc01308e2))) (q (q (w 0x2d2c1e183e11302 0x1eec3de88231016 0x39bc64680c70546 0x15442d0801f097e) (w 0x1cec1a381970916 0x17c443888d111e 0x4c23880011122 0x1ae461a8222803f)) (q (w 0x400c8017003e 0x5e009812f0072 0x1adc35c87490445 0x4bc00080170062) (w 0xa8a00bc0130072 0x124c06383c3042e 0x222a00cc197092a 0x1c0104017802e)))))) (q (q (q (q (q (w 0x223a00fc0d5000f 0x4c443888d11f2 0x18e00388848043 0x18a032c0010041) (w 0xe400b806500be 0x2f240914063825e 0x1cfc44a808b0fc2 0x2cd40738b9501ae)) (q (w 0x1e4419886f10fe 0x184c0cb89c31046 0x223413285a104b2 0x19600980310c82) (w 0x19401880071199 0x5c097803900c6 0xc460040678026 0x2fc41d786de80eb))) (q (q (w 0x1a4c0458a1309ea 0x1a8432088d50d7e 0x19c00380130c26 0x18c03a80650062) (w 0x19e0978039002e 0x1940338007119d 0x4bc00080630062 0x1e44580170072)) (q (w 0x3b543f0823b0171 0x24ec35f85a1032e 0x184c35085df17e2 0x1c44440178d26) (w 0x4c2003c88b093a 0x14c4e5403980c2 0x18e65280619ab2 0x266a032c0d51949)))) (q (q (q (w 0x3c1f940678272 0x1d0444489cb0972 0x19a007c013070a 0x3c25c82f10b6e) (w 0x22443a088891396 0x1a3c008400f8d1e 0x1c3c03f40118b3a 0x14d408e85051482)) (q (w 0x21244988db9000e 0x2222033c6990d5e 0x1e643e80758162 0x24c40088067136a) (w 0x3634424861d0ce6 0x14d42ce80a70d5e 0xd1c3478699000e 0xfac08e40678d7e))) (q (q (w 0x181a03ec01310fa 0x1d443e830907d6 0xd1c007889500ce 0x4c00381330d32) (w 0x221454d8070801f 0x2bc4448d8900c2 0x225427088910e82 0x21fc1a6807c80c3)) (q (w 0x1a6400380b116ea 0x184442888900cf 0x1c2007c007001e 0x18c0034061810a) (w 0x27cc11f8ad680c7 0x146c159815310ea 0x223c0cb8cab0b32 0x4ec05988850002))))) (q (q (q (q (w 0x2adc03540718e8e 0x62035c46502b2 0xc244bb847109ea 0x21d4035887d00de) (w 0x21fc0318895017a 0x15440cb834700e2 0x4ec4478599110a 0x1d1c0008cab0166)) (q (w 0x3c44488911126 0x1f12007c133000e 0x9c46f482a70136 0x4406284250fc6) (w 0x141428586bf0aa2 0x214c51483571b72 0x270c42489310ce6 0x1a3c35788471296))) (q (q (w 0xe0c07d40118d32 0x4444740198082 0x3634308897d037e 0x21fc1ab80ab0dae) (w 0x67c07680e30032 0x1c04003874d0542 0x6600983eb0026 0x6445b6816b0191)) (q (w 0x4cc4f387e303c2 0x2c443e404186ae 0x1c2f480ef0996 0x4402040638d1e) (w 0x2b746c6850b0a0a 0x1e6451486bf06ae 0x1abc423894b10a6 0x16dc03186990d1e)))) (q (q (q (w 0x221c05588910032 0x4cc0078889000e 0x446f684b88023 0x22443a688890a6a) (w 0x46003800f110e 0x24c423880cd0201 0x20c02386af1092 0x15c04082b70b6a)) (q (w 0x1afc0088885013a 0x1a6434788870156 0x3c4448133000e 0x3e003800f024a) (w 0x1f0404c81ad18e5 0x254004847901b2 0x15c079810701fe 0x13c46340118026))) (q (q (w 0x33408580228033 0x146c4168b6b152a 0x2c4003402388e2 0x225405a88868083) (w 0x12840074047800e 0xcc469404f9126 0x1be344808e80d7 0x2c02482030311)) (q (w 0x2e009804d0242 0x12600382ad009d 0x1bb464f84391c31 0x1afc3498c0313c2) (w 0x28a4339893110de 0x207c41188950faa 0x65c1a380cf104a 0x223c44285511d46)))))))) (q (q (q (q (w 0x1a8c24381330b72 0x1c0278001001e 0x3f444340718092 0x3c09985350232) (w 0x13c1328197000e 0x19403888850092 0x452007c007009e 0x4c06f84e300de)) (q (w 0x13e029818c8093 0x1a007c00f1121 0x4c019405380f2 0x51c1ff80ca8067) (w 0x36246c183b70782 0x1e94009800709c2 0xbd411b86731296 0x212442382f1060a))) (q (q (w 0x1a3c3bb89bd1b02 0xcc44688930b5e 0x4c09e800f000e 0x2254029812b110a) (w 0x10a032c87f00a7 0x395c0128dab0a1e 0x1c29a86130296 0x252c4248673068e)) (q (w 0x1abc4278839108e 0x9600785af0d1e 0x224c0128023111d 0x4ac0038033111a) (w 0x4c0328053112a 0xc1c65b4025910a 0x36e430d861905ee 0x3bc0f880f500c6)))) (q (q (w 0x224c34785df0b5e 0x22141a38889111a 0x96009800f004a 0xbc40348d4d00c1) (w 0x4600a80f30022 0x1fec0428a6b10fd 0x214c3ea80110482 0x1a3c2d786990d5e)) (w 0x1c444888d1126 0x4c0128015001e 0x222403388928023 0x460128011112a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,17114521721),(3,1835135),(5,8117414167029421940777),(6,1080933187922559062),(7,1040496),(8,136347965374529),(9,229),(11,314474553079777633935093473308),(12,968379477296332840),(13,2535593389368157882680892654403613),(14,1148557009375387838),(15,136903627563049),(16,8486367034861420994601),(17,127008694263967),(19,101167016222760),(20,14765457541),(21,1148550411231920343),(22,103366442500244),(23,594280738806797240189267222569),(24,16711688377),(26,12953526455),(27,118208171581572),(28,869295895099064454),(30,15101214877),(31,14429528199),(32,14429692031),(34,9408961006405338980545),(35,69827310387255),(36,1013416031379783837),(37,9298280532617031508124),(38,1286293),(39,9445872501804441739413),(40,17114800192),(42,1220741),(43,1499315),(44,12013838485),(45,103366442541220),(46,7010591510958326538280),(47,16711622710),(53,76473708702630279699153016),(54,864778000343506977),(57,1153054010858799263),(59,9408969986663806894228),(61,136904298659964),(67,123155771826209),(68,140204713058477),(69,38388006967746293205286953),(70,1148557009375387807),(72,1867923),(73,101167016558749),(79,118210453495848),(80,77380661434346623454306462),(81,9187491976277031125046),(82,9408979020803647176863),(83,38387896246749454301323311),(84,16712007863),(88,15101255837),(89,17181909175),(90,139103321989175),(91,9187307311102673289270),(93,16711950529),(95,8523364139340140044466),(96,9408924968811555815614),(97,140204444491959),(102,1220742),(104,116010826104980),(106,16711622839),(109,125354258776196),(114,4612194980717195272240),(116,16711622696),(117,1117016410968490048),(118,12953526312),(119,38388007003782237519675484),(121,12416639016),(122,38388007003782237519675452),(123,11611185192),(124,17114800321),(129,77076658781231627703132293),(130,2576175538829464527169595507990557),(135,139103321989303),(136,138000320405637),(137,1148557009375576279),(139,139104932864040),(141,113945944534690003401089053),(143,77078208505920241999790228),(146,15100477504),(147,1035951617407238208),(148,117655798071382),(151,2031840),(153,100),(159,23386178469684169463282470294964488780612375339062),(162,15828310771292187525152),(213,100616522227752),(224,314473646385435442613838282814),(235,472950223541218124266982146088),(248,38388007003780588386484328),(255,5152182697260149988047995743748124),(272,1116998273120780329),(273,1080992019110461481),(300,108203546837467422882455593),(306,2039910),(343,38388006967746293205024828),(360,38388006967746293205286972),(423,1947346557761733558664032065798188),(440,9445854494003337920553),(441,9445881516149313994911),(451,108505778346419773397311553),(460,6789149506832339181608),(474,5192774759006483017719016221106277),(494,9187559539077065146409),(500,1835129),(509,140203169374423),(513,117660629868608),(532,1148554810351878184),(564,13134644792563942072388),(604,1153054010859249824),(615,1139534965237276850),(665,9445881516149850865823),(694,128107198849172),(704,111225344864161882050388047),(708,8523364137141049639047),(766,100066162565253),(825,3416421),(856,631424987086797864001653383302),(874,136904298651712),(882,1711436585126035516),(971,11437373174605322436639),(979,1148557009375387855),(1008,38388006967746293204910118),(1028,2292179711696774801765023678332960),(1034,2353039321117269878901727427895332),(1038,255046176052570540550318596104),(1051,2393604140929220610521119093817382),(1069,137454121574547),(1108,1139547611030364308),(1168,314474553079768621790184005663),(1176,3416445),(1178,14093884498193834369086),(1181,14020097521898996146236),(1191,8523265057949247488175),(1197,1157562001888608320),(1201,140204713124072),(1218,3320765255823988736044),(1225,1753185),(1230,38388007003780588386451557),(1239,140200551833772),(1249,3383655),(1256,119860861976724),(1273,9664012297),(1284,9187302781114833707069),(1300,3547447),(1320,2031703),(1325,14020097521898996146268),(1352,3121509),(1397,108203214782563847118823462),(1435,38388006967746293205229633),(1441,1117018059497611305),(1476,14020088513049668231213),(1483,9298167939327006572692),(1492,999917328870596740),(1501,125358419640452),(1506,8191322758107861598354),(1514,140204444623080),(1516,111225787599528250737033264),(1521,14020088505353087230043),(1526,38388006967746293205090369),(1528,7727890247903576009709022910128169),(1531,1153061709319905485),(1551,139104932864184),(1552,140204444491960),(1620,136904768757953),(1624,14899929286),(1629,118211594215559),(1665,140204713124024),(1667,140202833797270),(1707,107599010140684363212816420),(1751,14020088509751603486811),(1760,122060220309636),(1770,14020088509751603241019),(1782,106113677393950),(1847,16980353230),(1853,1148541614467727495),(1873,13208332683068834242601),(1898,314473646385417427662821318697),(1923,140204713058509)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x21ac1ed867308d1 0x177c5f689350382 0x166c08b88950d7e 0x221444783470042) (w 0x40078385111a 0x5600980070022 0xcf40708a09055d 0x2bac0c782b70576)) (q (w 0x223c3508613070e 0x307c2cc8895111a 0x5402b80d50152 0x1c00880011112) (w 0x221a008c013001e 0x22540238885021e 0xe200ac011000e 0x4ca012c94f0b12))) (q (q (w 0x3c30985a3133a 0x2c44524033802a 0xe600780070236 0x8c5e284f503fd) (w 0x46c02084710122 0x1abc01c80070e02 0x3c34686990b5e 0x4c00a80330266)) (q (w 0x4409280068047 0x240405d88da8067 0x8c01940438026 0x132c2c0834e8047) (w 0x270c52d8b891066 0x5c5f887e11b5e 0x65c0458259014e 0x1c29a86131daa)))) (q (q (q (w 0x16cc2ef86930d7e 0x10444f4017801e 0x15c05f80388067 0x1abc08d8033006a) (w 0xbc434c81f10c26 0x4cc2d785df01ea 0x8c00a868d001e 0xa8400c40338022)) (q (w 0xf7200cc011013e 0x1904470800101aa 0x4c00c800f0022 0x11c40148ba88073) (w 0x2fc427a8a5b097e 0x1a4c35086130116 0x10c00780190bbe 0x8c01c80350022))) (q (q (w 0x660198007002a 0xd400c8025024d 0x8c02b80330072 0x12200cc011000e) (w 0xf2011c15b01da 0x56c011800b0d12 0x12fc178811b1142 0x16bc07780f50d5e)) (q (w 0x4446b80070d32 0x6447485df0d26 0x2e0098015001e 0x11540e083570145) (w 0x21dc2cd85df0d7e 0xed40aa88b102ba 0x3c47480150e96 0x2c47780310252))))) (q (q (q (q (w 0x64003801111ae 0x46250800b8026 0x3c08281091241 0x307c03540158016) (w 0x121c074806a8033 0x4c00380110016 0x2c24380070032 0x3a00cc0130022)) (q (w 0x2254099800b166e 0x4444940198032 0x8c00c82648047 0x355c548893a8033) (w 0xb40b0859905e2 0x1a2406883b70d72 0x138c026803d090a 0x17a012c007001e))) (q (q (w 0x8600780010042 0x307c44a86bf005d 0x190401180010042 0x642d98007070a) (w 0x13a00cc133001e 0x190411088a90e7a 0x860098007001e 0x1c44a811701d5)) (q (w 0x5416840298022 0x56005800f0a12 0x221c3a58ded0769 0x994012887d002a) (w 0x3c0038535111a 0x8c00980e90052 0x307a00ac8850032 0x225407580b50042)))) (q (q (q (w 0x5400c8011000e 0x236c00b88dc8043 0x5400c800b0d46 0x4c01180010042) (w 0x19041118ca8802f 0x5c0008015001e 0x5e00980070046 0x233c05b813f0115)) (q (w 0x233400080310e96 0x5400b88d3118e 0x3c00385350032 0x4600980110016) (w 0x8c06a807b000d 0x2cdc44640158022 0x4005800f111e 0x2e0098023002a))) (q (q (w 0x4401186d5000d 0x1444b40078016 0x224c002c0071112 0x284267400b94a2) (w 0x1e9c5fb871b07fa 0x3e089801d0e52 0x39bc1fe85270149 0x3c1c394808906e6)) (q (w 0x3e046800e8023 0x26004807710b5 0x3cc02b837700b9 0x260668008802b) (w 0x26bc07b81d700b5 0x6ac15d82b70076 0x15c01380930012 0x225a004c01501e6)))))) (q (q (q (q (q (w 0x3a46814015800e 0x40c4e840178016 0x47c2b68bbb172e 0x6623886b907f6) (w 0x7600980011112 0x544458017093a 0x3702010c00b01d2 0x1b944c98863028a)) (q (w 0x21f404384c90612 0x1144010804d00aa 0x5c44a85df1116 0x3a400a84291122) (w 0x3084009888d0016 0x5e00a800b01d2 0x6600980010031 0x155c1c280090029))) (q (q (w 0x4c00b800b0002 0x3a44ad86b6802f 0x8600380170016 0x13400580e90031) (w 0x236401086d70806 0x66003801711ca 0x16401f8cbb0731 0x1b434580cd1012)) (q (w 0x13d42968711172e 0x11c435b804b07f6 0x446e859b0aae 0x10a446f845111b6) (w 0x236400580e911ca 0x100c0098007002e 0x177c00c889f0992 0x237c46d80210dae)))) (q (q (q (w 0x2c07488e50852 0x4c003801711b2 0x239400085570012 0x4c00380170016) (w 0x3a400b88e51842 0x52004c0070016 0x26004800b01f2 0x222c449811f1325)) (q (w 0x6a00bc013009a 0x222400788950d26 0x223c0cb86a9093a 0x224c1a280010aae) (w 0x222c442887d10fe 0x241c28017111a 0x1ac4658400f8026 0x2f5429681110006))) (q (q (w 0x222400e8533006e 0x224c397804d0022 0x12a001c88b093a 0x222c44989930a5a) (w 0xfa400780110006 0x1cbc0594003802a 0x5400183e91126 0xfa402888928007)) (q (w 0x22001c003002a 0xc448400f803e 0x30409685fc8007 0x39ec26f80cd01b6) (w 0x11c4683802b0972 0x4600987351112 0x27cc40e40178942 0x21fc039815310ea))))) (q (q (q (q (w 0xf1c4128a290f2e 0x444781971d46 0x5c44688851126 0xc00a87350022) (w 0x2a008c0130012 0xc00880150186 0x1402288928023 0x1644380151112)) (q (w 0x128444980311841 0x4400a8887000a 0x1cc41b840058006 0x4600480130002) (w 0x4448584a10019 0x1c0018005121e 0x169c00088fc8007 0x4c0048b430b66))) (q (q (w 0x88c4b18014800b 0x190444a812f0002 0x3600480130006 0x185c6ea8be31309) (w 0x20dc0b289310c2a 0x1aa440a883501ca 0x1a4c5ec8551032e 0x2234442888f0bbe)) (q (w 0x242288241000a 0x3c4c940058026 0x4bc000888b000a 0x52000c003001a) (w 0x400186410022 0x14444b40018016 0x3800b0002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h44 h64 h76 h100 h106 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u36 := (R (R (R Z3928 u12 12) u76 76) u100 100)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2742599 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3754,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2796⟩,⟨⟨(R Z352 u69 69),(R (R Z3922 u12 12) u76 76),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨Z678,Z4145,Z678,Z678⟩,Z1512,Z2392,Z3211⟩,⟨Z927,Z1603,Z2618,Z3458⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u37 Z1960 37),Z2826⟩,⟨⟨(R u65 Z437 65),Z3951,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1341,(R u44 (R u36 Z2231 36) 44),(R u57 Z3010 57)⟩,⟨Z723,Z1537,Z2418,(R Z3260 u123 123)⟩,⟨(R Z959 u17 17),Z1641,Z2651,Z3522⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3837,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,Z2011,Z2859⟩,⟨⟨(R u106 Z504 106),Z4031,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1421,Z2332,(R u57 Z3111 57)⟩,⟨Z785,Z1557,Z2477,Z3304⟩,⟨Z1002,(R (R Z1761 u97 97) u100 100),(R u36 Z2667 36),Z3589⟩⟩,⟨⟨⟨Z262,Z3877,Z262,Z262⟩,Z1227,Z2052,(R u57 Z2914 57)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,(R u85 Z1475 85),(R u106 Z2367 106),(R Z3180 u64 64)⟩,⟨Z883,Z1583,Z2562,Z3331⟩,⟨(R u21 Z1044 21),(R u44 (R u36 Z1823 36) 44),Z2765,Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3761,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1111 85),(R u37 Z1913 37),(R Z2800 u117 117)⟩,⟨⟨Z400,(R (R Z3930 u12 12) u76 76),Z400,Z400⟩,(R Z1312 u28 28),(R u44 Z2175 44),(R u121 Z2944 121)⟩,⟨⟨Z687,Z4151,Z687,Z687⟩,Z1516,Z2401,(R Z3235 u64 64)⟩,⟨(R Z932 u81 81),Z1614,Z2630,Z3495⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),(R u37 Z1974 37),Z2838⟩,⟨⟨(R u65 Z446 65),Z3959,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1365 u28 28),(R u37 Z2284 37),(R u57 Z3014 57)⟩,⟨Z748,Z1541,Z2425,Z3292⟩,⟨Z969,Z1646,(R u36 Z2655 36),Z3563⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,(R u36 Z2022 36),(R Z2880 u64 64)⟩,⟨⟨Z524,Z4055,Z524,Z524⟩,Z1427,Z2345,(R u121 Z3132 121)⟩,⟨Z793,Z1561,Z2485,Z3308⟩,⟨(R Z1015 u28 28),(R u36 Z1775 36),Z2678,Z3610⟩⟩,⟨⟨⟨Z288,Z3881,Z288,Z288⟩,Z1235,(R Z2060 u100 100),(R u57 Z2919 57)⟩,⟨⟨Z621,Z4125,Z621,Z621⟩,(R u85 Z1488 85),Z2371,(R Z3184 u64 64)⟩,⟨Z898,Z1587,Z2567,Z3341⟩,⟨(R u85 Z1066 85),(R u44 (R u36 Z1835 36) 44),Z2770,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3769,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1131 21),(R u101 Z1934 101),Z2806⟩,⟨⟨Z404,(R (R Z3936 u12 12) u76 76),Z404,Z404⟩,Z1322,Z2196,(R u57 Z2950 57)⟩,⟨⟨Z698,Z4165,Z698,Z698⟩,Z1520,Z2409,Z3240⟩,⟨Z941,(R (R Z1629 u28 28) u64 64),(R Z2642 u123 123),Z3508⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3825,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1182,(R u101 Z1988 101),Z2842⟩,⟨⟨Z465,Z3971,Z465,Z465⟩,Z1373,(R u101 Z2310 101),Z3096⟩,⟨Z772,Z1545,Z2432,Z3296⟩,⟨Z980,Z1656,(R u36 Z2659 36),Z3569⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3863,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1218,(R u36 Z2028 36),Z2887⟩,⟨⟨Z532,Z4061,Z532,Z532⟩,Z1435,(R Z2355 u42 42),(R u121 Z3144 121)⟩,⟨Z811,Z1566,(R u57 Z2490 57),Z3317⟩,⟨Z1029,Z1810,Z2686,Z3617⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1248 57),(R u121 (R u106 Z2093 106) 121),(R u57 Z2923 57)⟩,⟨⟨Z647,Z4131,Z647,Z647⟩,Z1500,Z2375,Z3194⟩,⟨(R Z906 u17 17),Z1592,(R Z2589 u122 122),Z3410⟩,⟨(R u21 Z1078 21),(R u37 Z1875 37),(R Z2777 u53 53),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R u101 Z1938 101),Z2814⟩,⟨⟨(R u1 Z415 1),Z3940,(R u1 Z415 1),(R u1 Z415 1)⟩,(R Z1337 u122 122),(R (R Z2221 u108 108) u123 123),(R u57 Z3000 57)⟩,⟨Z718,Z1530,Z2414,Z3253⟩,⟨Z946,Z1636,Z2647,Z3515⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u101 Z1998 101),Z2852⟩,⟨⟨(R u106 Z492 106),Z4024,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1390 u123 123),(R u101 Z2320 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z777,Z1550,(R u44 Z2448 44),Z3300⟩,⟨(R Z985 u81 81),(R u36 Z1724 36),(R u36 Z2663 36),Z3575⟩⟩,⟨⟨⟨Z179,Z3873,Z179,Z179⟩,Z1222,Z2045,Z2908⟩,⟨⟨Z554,Z4070,Z554,Z554⟩,(R Z1445 u76 76),(R u106 Z2361 106),Z3166⟩,⟨Z818,Z1573,Z2541,Z3322⟩,⟨Z1037,(R (R Z1815 u97 97) u100 100),(R Z2697 u100 100),Z3653⟩⟩,⟨⟨⟨(R Z323 u5 5),Z3911,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨⟨(R Z668 u69 69),Z4139,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1506,Z2386,(R Z3206 u122 122)⟩,⟨Z923,Z1598,Z2594,Z3425⟩,⟨(R u21 Z1085 21),(R u101 Z1891 101),Z2792,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),Z2797⟩,⟨⟨Z374,(R (R Z3923 u12 12) u76 76),Z374,Z374⟩,(R Z1309 u28 28),(R (R u106 Z2168 106) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z680,Z4146,Z680,Z680⟩,Z1513,Z2394,(R Z3232 u64 64)⟩,⟨Z928,Z1605,Z2619,Z3460⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R Z2829 u53 53)⟩,⟨⟨(R u65 Z440 65),Z3953,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1362 u28 28),(R u44 (R u36 Z2240 36) 44),(R u57 Z3011 57)⟩,⟨Z724,Z1538,Z2420,(R Z3262 u123 123)⟩,⟨(R Z962 u17 17),Z1642,Z2652,Z3524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3841,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1201,(R u36 Z2016 36),Z2862⟩,⟨⟨(R u106 Z505 106),Z4035,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1422,Z2339,(R u57 Z3112 57)⟩,⟨Z786,Z1558,(R Z2482 u108 108),Z3305⟩,⟨(R Z1011 u28 28),Z1765,Z2674,Z3593⟩⟩,⟨⟨⟨Z284,Z3878,Z284,Z284⟩,Z1228,Z2053,(R u57 Z2915 57)⟩,⟨⟨(R Z559 u76 76),Z4077,(R Z559 u76 76),(R Z559 u76 76)⟩,(R u85 Z1481 85),(R u106 Z2368 106),(R Z3181 u64 64)⟩,⟨Z894,Z1584,Z2563,Z3333⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u44 (R u36 Z1827 36) 44),Z2766,Z3665⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,Z1128,Z1931,(R Z2802 u117 117)⟩,⟨⟨Z401,(R (R Z3931 u12 12) u76 76),Z401,Z401⟩,(R Z1314 u28 28),(R u44 Z2177 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z690,Z4162,Z690,Z690⟩,Z1517,Z2402,(R Z3236 u64 64)⟩,⟨(R Z933 u81 81),Z1620,Z2636,Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1170 85),(R u101 Z1985 101),Z2839⟩,⟨⟨(R u65 Z449 65),Z3960,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1366 u28 28),(R u37 Z2287 37),(R u57 Z3015 57)⟩,⟨Z749,Z1542,Z2426,Z3293⟩,⟨Z970,Z1648,Z2656,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,(R u36 Z2023 36),(R Z2881 u64 64)⟩,⟨⟨Z528,Z4056,Z528,Z528⟩,Z1429,Z2349,(R u121 Z3137 121)⟩,⟨Z797,Z1562,(R Z2486 u108 108),Z3309⟩,⟨Z1017,Z1782,Z2680,Z3614⟩⟩,⟨⟨⟨Z289,Z3882,Z289,Z289⟩,(R u57 Z1239 57),Z2064,(R u57 Z2920 57)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,(R u85 Z1490 85),(R u106 Z2372 106),Z3186⟩,⟨Z899,Z1588,Z2579,Z3349⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u44 (R u36 Z1836 36) 44),Z2771,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3775,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z1935 101),Z2811⟩,⟨⟨Z405,(R (R Z3937 u12 12) u76 76),Z405,Z405⟩,Z1326,(R (R Z2217 u108 108) u123 123),(R u57 Z2951 57)⟩,⟨⟨Z708,Z4166,Z708,Z708⟩,Z1521,Z2411,Z3247⟩,⟨Z943,(R (R Z1631 u28 28) u64 64),(R Z2644 u123 123),Z3509⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1187,(R u101 Z1995 101),Z2849⟩,⟨⟨Z476,Z3972,Z476,Z476⟩,Z1375,(R u101 Z2311 101),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z773,Z1546,Z2434,Z3297⟩,⟨Z981,Z1657,Z2660,Z3570⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3864,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1219,(R u36 Z2029 36),Z2898⟩,⟨⟨(R Z534 u12 12),Z4062,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1438,(R u106 Z2356 106),(R u121 Z3150 121)⟩,⟨Z812,Z1569,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3318⟩,⟨Z1033,Z1811,Z2688,Z3618⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3886,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1251 57),(R u121 (R u106 Z2096 106) 121),(R u57 Z2924 57)⟩,⟨⟨Z648,Z4133,Z648,Z648⟩,Z1501,Z2379,Z3198⟩,⟨Z920,Z1595,(R Z2591 u122 122),Z3412⟩,⟨(R u21 Z1080 21),(R u37 Z1879 37),(R Z2778 u53 53),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1145 21),(R u101 Z1939 101),Z2815⟩,⟨⟨(R u1 Z421 1),Z3944,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1338 u122 122),(R Z2222 u123 123),(R u57 Z3001 57)⟩,⟨Z719,Z1532,Z2415,Z3257⟩,⟨Z954,Z1637,Z2648,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1195,(R u101 Z1999 101),(R Z2855 u117 117)⟩,⟨⟨(R u106 Z495 106),Z4026,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1391 u123 123),(R u101 Z2322 101),(R (R Z3104 u108 108) u122 122)⟩,⟨Z779,Z1551,(R Z2459 u64 64),Z3301⟩,⟨(R Z988 u81 81),(R u106 Z1755 106),(R u36 Z2664 36),Z3577⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3874,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,Z1223,Z2046,Z2909⟩,⟨⟨Z555,Z4071,Z555,Z555⟩,Z1447,(R u106 Z2362 106),Z3175⟩,⟨Z819,Z1579,Z2548,Z3325⟩,⟨Z1038,(R u36 Z1819 36),(R Z2699 u100 100),Z3654⟩⟩,⟨⟨⟨Z331,Z3914,Z331,Z331⟩,(R u121 Z1274 121),(R u106 Z2152 106),(R u57 Z2928 57)⟩,⟨⟨(R Z670 u69 69),Z4140,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1507,Z2388,(R Z3207 u122 122)⟩,⟨Z924,Z1599,Z2613,Z3441⟩,⟨(R u85 Z1103 85),(R u101 Z1895 101),Z2793,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),(R u37 Z1910 37),Z2798⟩,⟨⟨Z385,(R (R Z3924 u12 12) u76 76),Z385,Z385⟩,(R Z1310 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z681,Z4147,Z681,Z681⟩,Z1514,Z2398,(R Z3233 u64 64)⟩,⟨Z929,Z1606,Z2623,Z3467⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z441 65),Z3954,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1363 u28 28),(R u37 Z2278 37),(R u57 Z3012 57)⟩,⟨Z745,Z1539,Z2421,(R Z3263 u123 123)⟩,⟨Z967,Z1643,(R u36 Z2653 36),Z3525⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1202,(R u36 Z2017 36),Z2863⟩,⟨⟨(R Z506 u76 76),Z4047,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1424,Z2343,(R u57 Z3117 57)⟩,⟨Z787,Z1559,(R Z2483 u108 108),Z3306⟩,⟨(R Z1013 u28 28),(R u36 Z1771 36),Z2675,Z3596⟩⟩,⟨⟨⟨Z285,Z3879,Z285,Z285⟩,Z1230,Z2057,(R u57 Z2916 57)⟩,⟨⟨(R Z560 u76 76),Z4078,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u85 Z1482 85),Z2369,(R Z3182 u64 64)⟩,⟨Z896,Z1585,Z2565,Z3337⟩,⟨(R u85 Z1060 85),(R u44 (R u36 Z1829 36) 44),Z2767,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1129,(R u101 Z1932 101),(R Z2803 u117 117)⟩,⟨⟨Z402,(R (R Z3932 u12 12) u76 76),Z402,Z402⟩,Z1315,(R u44 Z2179 44),(R u57 Z2947 57)⟩,⟨⟨Z694,Z4163,Z694,Z694⟩,Z1518,Z2404,Z3237⟩,⟨(R Z934 u81 81),(R Z1627 u28 28),Z2639,Z3501⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3820,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1171 85),(R u101 Z1986 101),Z2840⟩,⟨⟨Z455,Z3965,Z455,Z455⟩,Z1367,(R u101 Z2304 101),Z3052⟩,⟨Z756,Z1543,Z2427,Z3294⟩,⟨Z971,Z1654,(R u36 Z2657 36),Z3566⟩⟩,⟨⟨⟨Z141,Z3861,Z141,Z141⟩,Z1216,(R u36 Z2024 36),(R Z2884 u64 64)⟩,⟨⟨Z529,Z4057,Z529,Z529⟩,Z1431,(R Z2351 u42 42),(R u121 Z3138 121)⟩,⟨Z805,Z1563,(R Z2487 u108 108),Z3310⟩,⟨Z1020,Z1808,Z2682,Z3615⟩⟩,⟨⟨⟨Z291,Z3883,Z291,Z291⟩,(R u57 Z1242 57),(R u57 Z2083 57),(R u57 Z2921 57)⟩,⟨⟨(R Z643 u5 5),Z4129,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1493 85),(R u106 Z2373 106),Z3187⟩,⟨Z901,Z1589,Z2583,Z3385⟩,⟨Z1076,(R u36 Z1841 36),Z2773,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3776,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u101 Z1936 101),Z2812⟩,⟨⟨(R u1 Z408 1),(R (R Z3938 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1328,(R (R Z2219 u108 108) u123 123),(R u57 Z2953 57)⟩,⟨⟨Z709,Z4167,Z709,Z709⟩,Z1527,Z2412,Z3251⟩,⟨Z944,(R (R Z1632 u28 28) u64 64),(R Z2645 u123 123),Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1189,(R u101 Z1996 101),Z2850⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3979,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1384,(R u101 Z2316 101),(R (R Z3100 u122 122) u123 123)⟩,⟨Z774,Z1547,Z2435,Z3298⟩,⟨Z982,Z1658,(R u36 Z2661 36),Z3572⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3866,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1220,(R u36 Z2030 36),Z2906⟩,⟨⟨Z550,Z4063,Z550,Z550⟩,(R Z1441 u76 76),Z2358,(R Z3155 u117 117)⟩,⟨Z813,Z1571,(R u121 Z2516 121),Z3319⟩,⟨Z1035,(R (R Z1813 u97 97) u100 100),Z2691,Z3619⟩⟩,⟨⟨⟨Z305,(R (R Z3895 u12 12) u76 76),Z305,Z305⟩,(R u121 Z1265 121),(R u121 (R u106 Z2100 106) 121),(R u57 Z2925 57)⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,Z1503,Z2382,Z3200⟩,⟨Z921,Z1596,(R Z2592 u122 122),Z3418⟩,⟨(R u21 Z1081 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2790,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),Z1957,Z2823⟩,⟨⟨Z429,Z3945,Z429,Z429⟩,(R Z1339 u122 122),(R u44 (R u36 Z2228 36) 44),(R u57 Z3002 57)⟩,⟨Z720,Z1533,Z2416,(R Z3258 u123 123)⟩,⟨Z956,Z1638,Z2649,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1197,(R u101 Z2000 101),(R Z2856 u117 117)⟩,⟨⟨Z502,Z4027,Z502,Z502⟩,(R Z1392 u123 123),Z2325,Z3105⟩,⟨Z780,Z1553,Z2465,Z3302⟩,⟨Z989,(R u106 Z1756 106),Z2665,Z3578⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3875,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,Z1224,Z2047,Z2910⟩,⟨⟨Z556,Z4072,Z556,Z556⟩,(R u21 Z1449 21),Z2365,Z3178⟩,⟨Z823,Z1580,Z2554,Z3327⟩,⟨Z1040,(R u44 (R u36 Z1820 36) 44),Z2753,Z3658⟩⟩,⟨⟨⟨Z334,(R (R Z3918 u12 12) u76 76),Z334,Z334⟩,(R u121 Z1277 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z2929 57)⟩,⟨⟨Z671,Z4141,Z671,Z671⟩,Z1510,Z2390,(R Z3209 u122 122)⟩,⟨Z925,Z1600,Z2615,Z3445⟩,⟨(R u85 Z1104 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2794,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),(R u37 Z1911 37),Z2799⟩,⟨⟨Z395,(R (R Z3925 u12 12) u76 76),Z395,Z395⟩,(R Z1311 u28 28),Z2170,(R u121 Z2943 121)⟩,⟨⟨Z684,Z4150,Z684,Z684⟩,Z1515,Z2399,(R Z3234 u64 64)⟩,⟨(R Z930 u81 81),Z1608,Z2626,Z3491⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R u85 Z1167 85),(R u37 Z1972 37),Z2837⟩,⟨⟨(R u65 Z443 65),Z3957,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1364 u28 28),(R u37 Z2281 37),(R u57 Z3013 57)⟩,⟨Z747,Z1540,Z2424,Z3291⟩,⟨Z968,Z1644,Z2654,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1206,Z2019,Z2866⟩,⟨⟨Z512,Z4050,Z512,Z512⟩,Z1425,Z2344,(R u57 Z3118 57)⟩,⟨Z791,Z1560,(R Z2484 u108 108),Z3307⟩,⟨(R Z1014 u28 28),(R u36 Z1773 36),Z2677,Z3598⟩⟩,⟨⟨⟨Z287,Z3880,Z287,Z287⟩,Z1231,(R Z2058 u100 100),(R u57 Z2918 57)⟩,⟨⟨Z619,Z4124,Z619,Z619⟩,(R u85 Z1487 85),Z2370,Z3183⟩,⟨Z897,Z1586,Z2566,Z3339⟩,⟨(R u85 Z1062 85),(R u44 (R u36 Z1833 36) 44),Z2768,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1130 21),(R u101 Z1933 101),(R Z2804 u117 117)⟩,⟨⟨Z403,(R (R Z3933 u12 12) u76 76),Z403,Z403⟩,Z1317,Z2183,(R u57 Z2948 57)⟩,⟨⟨Z697,Z4164,Z697,Z697⟩,Z1519,Z2406,Z3239⟩,⟨Z936,(R (R Z1628 u28 28) u64 64),(R Z2641 u123 123),Z3505⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1180,(R u101 Z1987 101),Z2841⟩,⟨⟨Z459,Z3966,Z459,Z459⟩,Z1369,(R u101 Z2307 101),(R (R Z3074 u28 28) u64 64)⟩,⟨Z759,Z1544,Z2428,Z3295⟩,⟨Z979,Z1655,Z2658,Z3568⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3862,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1217,Z2025,(R Z2885 u64 64)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,Z1433,(R Z2352 u42 42),(R u121 Z3143 121)⟩,⟨Z807,Z1565,Z2488,Z3314⟩,⟨Z1023,Z1809,Z2684,Z3616⟩⟩,⟨⟨⟨Z293,Z3884,Z293,Z293⟩,(R u57 Z1245 57),(R (R Z2086 u33 33) u42 42),(R u57 Z2922 57)⟩,⟨⟨Z645,Z4130,Z645,Z645⟩,Z1496,(R u106 Z2374 106),Z3192⟩,⟨Z903,Z1591,(R Z2588 u122 122),Z3399⟩,⟨(R u21 Z1077 21),(R u37 Z1873 37),(R Z2776 u53 53),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),(R u101 Z1937 101),Z2813⟩,⟨⟨(R u1 Z411 1),(R (R Z3939 u12 12) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1336 u122 122),(R (R Z2220 u108 108) u123 123),(R u57 Z2955 57)⟩,⟨Z712,Z1529,Z2413,Z3252⟩,⟨Z945,Z1635,(R Z2646 u123 123),Z3512⟩⟩,⟨⟨⟨Z113,Z3828,Z113,Z113⟩,Z1191,(R u101 Z1997 101),Z2851⟩,⟨⟨Z491,Z4019,Z491,Z491⟩,(R Z1389 u123 123),(R u101 Z2317 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z775,Z1548,Z2439,Z3299⟩,⟨(R Z983 u81 81),Z1712,Z2662,Z3574⟩⟩,⟨⟨⟨Z173,Z3868,Z173,Z173⟩,Z1221,Z2031,Z2907⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,(R Z1443 u76 76),Z2359,Z3158⟩,⟨Z817,Z1572,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3321⟩,⟨Z1036,(R (R Z1814 u97 97) u100 100),(R Z2696 u100 100),Z3620⟩⟩,⟨⟨⟨Z308,Z3908,Z308,Z308⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨⟨(R Z665 u69 69),Z4137,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1504,Z2385,(R Z3205 u122 122)⟩,⟨Z922,Z1597,(R Z2593 u122 122),Z3424⟩,⟨(R u21 Z1083 21),(R u101 Z1889 101),Z2791,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),Z1958,Z2824⟩,⟨⟨(R u65 Z434 65),Z3946,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1340 u122 122),(R u44 Z2229 44),(R u57 Z3003 57)⟩,⟨Z721,Z1536,Z2417,(R Z3259 u123 123)⟩,⟨(R Z957 u17 17),Z1640,(R u36 Z2650 36),Z3521⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1199,Z2009,(R Z2858 u117 117)⟩,⟨⟨(R u106 Z503 106),Z4030,(R u106 Z503 106),(R u106 Z503 106)⟩,(R Z1393 u123 123),Z2329,(R u57 Z3106 57)⟩,⟨Z781,Z1554,Z2475,Z3303⟩,⟨Z990,(R u106 Z1758 106),(R u36 Z2666 36),Z3579⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,Z1226,Z2051,Z2911⟩,⟨⟨Z557,Z4075,Z557,Z557⟩,Z1470,(R u106 Z2366 106),(R Z3179 u64 64)⟩,⟨(R Z824 u76 76),Z1582,Z2560,Z3328⟩,⟨Z1041,(R u36 Z1822 36),Z2764,Z3661⟩⟩,⟨⟨⟨Z335,(R (R Z3919 u12 12) u76 76),Z335,Z335⟩,(R Z1282 u81 81),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z672,Z4144,Z672,Z672⟩,Z1511,Z2391,(R Z3210 u122 122)⟩,⟨Z926,Z1601,Z2616,Z3456⟩,⟨(R u85 Z1106 85),Z1905,Z2795,Z3752⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
