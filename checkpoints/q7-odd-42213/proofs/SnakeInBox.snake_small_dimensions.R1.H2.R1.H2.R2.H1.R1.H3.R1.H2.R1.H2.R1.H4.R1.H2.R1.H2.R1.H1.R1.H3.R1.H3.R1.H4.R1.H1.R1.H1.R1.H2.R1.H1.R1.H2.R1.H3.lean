import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2742596 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1597622) (lf 286739) (lf 286739)) (lf 7449468943) (lf 16980386013) (lf 1153061708313116862)) (node (node (lf 113810124955783) (lf 15033262176) (lf 113810124955783) (lf 113810124955783)) (lf 68723570860085) (lf 61029942616103) (lf 3506485)) (node (lf 120407060603027) (lf 1630279) (lf 110016382146554406048989228) (lf 3539321)) (node (lf 1859747) (lf 53331750395977) (lf 811091) (lf 11274616867))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 69825364418639) (lf 141303956250849)) (node (node (lf 14161191059) (lf 16108052592) (lf 14161191059) (lf 14161191059)) (lf 139100905971885) (lf 57731273498697) (lf 3244363)) (node (lf 8117288054694580748428) (lf 4899512329) (lf 1957999) (lf 85771570872336)) (node (lf 10846892702916925472774) (lf 1794259) (lf 8523817079) (lf 15033720928))) (node (node (node (lf 13355835527) (lf 15302418532) (lf 13355835527) (lf 13355835527)) (lf 11363464594523139899412) (lf 122609976598687) (lf 3383707)) (node (lf 10537312389) (lf 105015911309471) (lf 62129453998121) (lf 3514795)) (node (lf 8191210140077751713934) (lf 7315529805) (lf 131407143362735) (lf 92369446043676)) (node (lf 385069) (lf 118211594469526) (lf 17114833147) (lf 12215189544))) (node (node (node (lf 95118293082253) (lf 1925192) (lf 95118293082253) (lf 95118293082253)) (lf 1482921) (lf 6913040483) (lf 3309863)) (node (lf 118209782210711) (lf 12953559201) (lf 1117024664621449384) (lf 3211631)) (node (lf 123708011454623) (lf 7449862223) (lf 9445818464107210014896) (lf 10603487262)) (node (lf 90673421238059478307602444) (lf 14698569883) (lf 1153060609606910172) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 15302312036) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 139103322218653) (lf 141304359002337)) (node (node (lf 82209907429036952849072136) (lf 138553498501216) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35738221912093) (lf 128108608643271) (lf 3277119)) (node (lf 981886983818403986) (lf 56630687948871) (lf 132507057823949) (lf 3391869)) (node (lf 29139809902597) (lf 62128917192777) (lf 2056403) (lf 1490979))) (node (node (node (lf 1105927) (lf 15772155968) (lf 1105927) (lf 1105927)) (lf 132503030833321) (lf 123710025195735) (lf 9482770506747171700928)) (node (node (lf 1220629) (lf 16913358972) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 62129454243881) (lf 3359063)) (node (lf 52229017165851) (lf 12175328519692063703106) (lf 69826572574799) (lf 12214992912)) (node (lf 127005338427527) (lf 14698569875) (lf 8523800663) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 16107044931) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11363716799950764670996) (lf 9371950412022486253726) (lf 3244303)) (node (lf 10671546515) (lf 140200551833759) (lf 108807751488355205353373736) (lf 3539301)) (node (lf 35736342749201) (lf 14027432133) (lf 9372022478413690945710) (lf 10469531676)) (node (lf 1532077) (lf 8120967255) (lf 17114816699) (lf 11274879016))) (node (node (node (lf 918828891648401540) (lf 17046683720) (lf 918828891648401540) (lf 918828891648401540)) (lf 2039977) (lf 107598678076773038304280644) (lf 3457321)) (node (lf 1237141) (lf 680003) (lf 1007723) (lf 3342703)) (node (lf 123708011454621) (lf 16040730831) (lf 9445818463007429755056) (lf 12215107614)) (node (lf 12684992677) (lf 53332555816989) (lf 1153060608667254972) (lf 117659824472116)))) (node (node (node (node (lf 1597575) (lf 16107618416) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 139103053652125) (lf 141304358904033)) (node (node (lf 7674638256168252850316) (lf 136354743648356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570810925) (lf 131407143297191) (lf 3473729)) (node (lf 51129505521685) (lf 127008023044231) (lf 132507057627309) (lf 3539325)) (node (lf 88255274378863047984037892) (lf 123709085573265) (lf 1728691) (lf 1597475))) (node (node (node (lf 4764852231) (lf 139650862661696) (lf 4764852231) (lf 4764852231)) (lf 7084346957107568115856) (lf 140202833862871) (lf 3227907)) (node (node (lf 1220755) (lf 138554572243056) (lf 1220755) (lf 1220755)) (lf 69823350956079) (lf 66528037642341) (lf 3227993)) (node (lf 86441664369572614550798350) (lf 1695939) (lf 110620845065368920025317422) (lf 123154966773776)) (node (lf 1384489) (lf 120960373522580) (lf 17249018089) (lf 16107462768))) (node (node (node (lf 9740205138888510980100) (lf 16912449603) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 855784546461073558) (lf 141302345490593) (lf 3244315)) (node (lf 12282224791) (lf 9371810785588751483038) (lf 136905372803303) (lf 3539303)) (node (lf 53330676293649) (lf 15906480325) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 1532067) (lf 1794139) (lf 68726792364093) (lf 126455112319016))) (node (node (node (lf 43432789811215) (lf 14362173526) (lf 43432789811215) (lf 43432789811215)) (lf 12685107355) (lf 130307766132933) (lf 3260715)) (node (lf 87970997764232) (lf 1728707) (lf 2056427) (lf 3539313)) (node (lf 1335331) (lf 13893165199) (lf 958515) (lf 117658348077086)) (node (lf 15906349229) (lf 68725987057693) (lf 14093884496544902398014) (lf 12080472116)))) (node (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (lf 62125695672361) (lf 69825498701911) (lf 141304224751841)) (node (node (lf 1812111379) (lf 15772467302) (lf 1812111379) (lf 1812111379)) (lf 139100906021021) (lf 1071983720075411622) (lf 3178821)) (node (lf 85837127663781805736230924) (lf 1035945575395639430) (lf 139104127393965) (lf 3441023)) (node (lf 1368103) (lf 132506252353681) (lf 8121131061) (lf 1335368))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 12550856883) (lf 140202833862815) (lf 3350935)) (node (node (lf 1286293) (lf 139654889193596) (lf 1286293) (lf 1286293)) (lf 11732696719070832476190) (lf 66527500738601) (lf 3211615)) (node (lf 7010483411371519295630) (lf 1053962173398220994) (lf 140203907735727) (lf 139647641436176)) (node (lf 10920940888539839889416) (lf 5839052823) (lf 8389615707) (lf 16912769148))) (node (node (node (lf 1155085) (lf 15033172040) (lf 1155085) (lf 1155085)) (lf 1499305) (lf 1153045214564941984) (lf 3178789)) (node (lf 14429905047) (lf 1441187619047702560) (lf 136905372803241) (lf 3260781)) (node (lf 10805829777) (lf 8707854109071898083468) (lf 132507192107217) (lf 131951865233436)) (node (lf 7315267629) (lf 16846135515) (lf 14020088513050138345532) (lf 136350717116456))) (node (node (node (lf 96216999387271) (lf 138552827412566) (lf 96216999387271) (lf 96216999387271)) (lf 9224227824150620029082) (lf 1044961022799544484) (lf 3375413)) (node (lf 10404369013426366930962) (lf 15369609413) (lf 62129722662957) (lf 3408249)) (node (lf 811043) (lf 8781650092566125265038) (lf 974899) (lf 131951999451166)) (node (lf 4228259887) (lf 123709890977949) (lf 141304358887615) (lf 138550545711156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1491016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 15101304989) (lf 1148555359906676926)) (node (node (lf 113811198828687) (lf 15772418144) (lf 113811198828687) (lf 113811198828687)) (lf 35738221977645) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 102815008776339) (lf 56630687899719) (lf 110016824881924623630434348) (lf 3187075)) (node (lf 1351717) (lf 44535388905489) (lf 811059) (lf 11275624488))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 69825364418591) (lf 141303956250817)) (node (node (lf 12013723795) (lf 16643981419) (lf 12013723795) (lf 12013723795)) (lf 139100905906333) (lf 57731273498665) (lf 3293515)) (node (lf 8117414157133615939732) (lf 7047094345) (lf 69826572574823) (lf 86871082516496)) (node (lf 10847144907794593103878) (lf 1728659) (lf 8121147495) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 11363716799950764785700) (lf 140202699579551) (lf 3490055)) (node (lf 12147925125) (lf 140200551866551) (lf 66527500509225) (lf 3391845)) (node (lf 1318945) (lf 7315497029) (lf 140203773255855) (lf 98966515908636)) (node (lf 368675) (lf 122060220711062) (lf 16980599003) (lf 105564391079976))) (node (node (node (lf 112710479126669) (lf 16107044936) (lf 112710479126669) (lf 112710479126669)) (lf 2039989) (lf 15504023779) (lf 3375401)) (node (lf 118209782145159) (lf 1597507) (lf 893035) (lf 3244399)) (node (lf 10805813393) (lf 7449731087) (lf 8892402629997261095088) (lf 10940039198)) (node (lf 11879686309) (lf 16846119067) (lf 1153060609606910140) (lf 12080144436)))) (node (node (node (node (lf 1597573) (lf 15436529766) (lf 1597573) (lf 1597573)) (lf 12819226767) (lf 16980353229) (lf 141304359002305)) (node (node (lf 82209907429036952849055752) (lf 139653010145376) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 68723839311917) (lf 131407277777095) (lf 3375425)) (node (lf 981886983952621714) (lf 127008023109831) (lf 132507057823917) (lf 3416479)) (node (lf 55528894308389) (lf 53331750363153) (lf 2056371) (lf 1491107))) (node (node (node (lf 1543577607) (lf 131954281152576) (lf 1543577607) (lf 1543577607)) (lf 106114751766673) (lf 140202833862875) (lf 9482770506746634698944)) (node (node (lf 29139004465171) (lf 17046683755) (lf 29139004465171) (lf 29139004465171)) (lf 35738356244511) (lf 66527500755017) (lf 3424599)) (node (lf 52229017165847) (lf 1695949) (lf 69826572574767) (lf 9664225296)) (node (lf 127005875298439) (lf 14765670596) (lf 7986798679) (lf 1925155))) (node (node (node (lf 1122313) (lf 16107724912) (lf 1122313) (lf 1122313)) (lf 12685058213) (lf 1843297) (lf 3457297)) (node (lf 12282159251) (lf 140200551768223) (lf 132506789404901) (lf 3359079)) (node (lf 53330676293663) (lf 14832771277) (lf 1974385) (lf 13087506460)) (node (lf 1433763) (lf 8120885321) (lf 16846119099) (lf 117659019165736))) (node (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 1116998272919437480) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 1319063) (lf 811075) (lf 1941739) (lf 3375473)) (node (lf 12953329809) (lf 14027448463) (lf 974965) (lf 105563719991326)) (node (lf 11611185293) (lf 68725718605853) (lf 2089087) (lf 123157382692916)))) (node (node (node (node (lf 1335443) (lf 16644489336) (lf 1335443) (lf 1335443)) (lf 35737416622121) (lf 9298167940976811278492) (lf 141304358904001)) (node (node (lf 7674638256168252850312) (lf 138553766936676) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 68723570810909) (lf 1071984270166999238) (lf 3506497)) (node (lf 51129237020685) (lf 1035945575865442498) (lf 139104127590605) (lf 3359103)) (node (lf 125905692598437) (lf 132506252353741) (lf 137454121795762) (lf 1335363))) (node (node (node (lf 2617434119) (lf 589891) (lf 2617434119) (lf 2617434119)) (lf 1466419) (lf 123710025162911) (lf 3252619)) (node (node (lf 10537312403) (lf 139654083887216) (lf 10537312403) (lf 10537312403)) (lf 69823350956063) (lf 62129454227529) (lf 3277145)) (node (lf 86441664369572614550765582) (lf 1794255) (lf 140203907735783) (lf 125353990062096)) (node (lf 26940786663461) (lf 14765555860) (lf 17181909224) (lf 16643981347))) (node (node (node (lf 9731907719) (lf 17046683715) (lf 9731907719) (lf 9731907719)) (lf 12953510069) (lf 141302345474257) (lf 3391773)) (node (lf 14429708439) (lf 1581121) (lf 132506789404841) (lf 3178857)) (node (lf 10805829789) (lf 13758931085) (lf 13577312605488242360368) (lf 125354795368476)) (node (lf 1925307) (lf 6376104027) (lf 14020088513050675347548) (lf 11275165736))) (node (node (node (lf 25840603750407) (lf 15772336214) (lf 25840603750407) (lf 25840603750407)) (lf 12819325083) (lf 130307497435301) (lf 3309867)) (node (lf 1269787) (lf 1859779) (lf 1941613) (lf 3359091)) (node (lf 303139) (lf 16040845519) (lf 1007735) (lf 123155906297886)) (node (lf 15906218125) (lf 68725718491165) (lf 14093884496544365527102) (lf 15772057652)))) (node (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 62126769446957) (lf 69825498701855) (lf 141304224686305)) (node (node (lf 10134659219) (lf 131956831289446) (lf 10134659219) (lf 10134659219)) (lf 139101174472885) (lf 1908841) (lf 3424585)) (node (lf 88521223397525) (lf 5436416071) (lf 8855504637150434525356) (lf 3473791)) (node (lf 25841275035655) (lf 1080978823360118928) (lf 8389566565) (lf 14362001443))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 12282388627) (lf 140202699612375) (lf 3416479)) (node (lf 12147925125) (lf 140200686117051) (lf 57731139051561) (lf 3318163)) (node (lf 8191075032088930599054) (lf 1679437) (lf 132507191861423) (lf 86871887822876)) (node (lf 10920940892388331929608) (lf 103367511432038389123694614) (lf 8389615675) (lf 17046683683))) (node (node (node (lf 24740957921293) (lf 15301640264) (lf 24740957921293) (lf 24740957921293)) (lf 16711606441) (lf 9445746397716005126304) (lf 3195173)) (node (lf 100615985488019) (lf 11806208975238779502624) (lf 1080992019110461608) (lf 3309933)) (node (lf 12953329823) (lf 1695823) (lf 141303419363537) (lf 136349911810076)) (node (lf 4094009381) (lf 14832853147) (lf 114852565098911132447113276) (lf 138549740404776))) (node (node (node (lf 96217938927759) (lf 139652339056726) (lf 96217938927759) (lf 96217938927759)) (lf 1548349) (lf 1062975421309026468) (lf 3391797)) (node (lf 87421711769747) (lf 13758931077) (lf 68727060930637) (lf 3424633)) (node (lf 1351843) (lf 1712209) (lf 1007715) (lf 136350046027806)) (node (lf 7449485359) (lf 16980353243) (lf 1153061709118554334) (lf 139650057355316))))) (node (node (node (node (node (lf 1106053) (lf 14362787926) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 139103322218701) (lf 141304359002361)) (node (node (lf 927837190414786694) (lf 131956428636256) (lf 927837190414786694) (lf 927837190414786694)) (lf 35738221977629) (lf 108203214782563847118798886) (lf 3391803)) (node (lf 837756402579759250) (lf 47833655336967) (lf 110016824868412175078228012) (lf 3219847)) (node (lf 29140078370853) (lf 62128917192781) (lf 111830139851395718072385586) (lf 12080021539))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (lf 106114751783057) (lf 69825364353055) (lf 141303956119745)) (node (node (lf 14161240211) (lf 16644923512) (lf 14161240211) (lf 14161240211)) (lf 7084401006900703232156) (lf 66528037642343) (lf 3342667)) (node (lf 8117414157133615890572) (lf 5436416009) (lf 62129856897103) (lf 9663963152)) (node (lf 127005875314855) (lf 14698602707) (lf 8121147479) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 11363716799950764785684) (lf 140202699514015) (lf 3522823)) (node (lf 1237015) (lf 105015642808479) (lf 108807751488355205487820872) (lf 3424613)) (node (lf 35736342749213) (lf 7315628109) (lf 8855513644349823500462) (lf 12215091228)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 16980598971) (lf 11274838056))) (node (node (node (lf 112711552868493) (lf 16643981384) (lf 112711552868493) (lf 112711552868493)) (lf 1581225) (lf 1876069) (lf 3408169)) (node (lf 10805764245) (lf 565315) (lf 909419) (lf 3285391)) (node (lf 15100813469) (lf 14027448519) (lf 9445818464107209818288) (lf 92369580261406)) (node (lf 12685025453) (lf 9224371956933029675162) (lf 1153060609606779068) (lf 13087703092)))) (node (node (node (node (lf 1204359) (lf 1491051) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 14832738461) (lf 141304358969585)) (node (node (lf 6493974569610265067656) (lf 126459138850916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 68723839311901) (lf 128108608413863) (lf 3408193)) (node (lf 1286173) (lf 118211393151111) (lf 139104396091597) (lf 3441021)) (node (lf 55528088969221) (lf 62127843385361) (lf 1859795) (lf 12885426211))) (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 132503030833297) (lf 123710025195679) (lf 3162371)) (node (node (lf 29139004465157) (lf 17047576702) (lf 29139004465157) (lf 29139004465157)) (lf 69823350956091) (lf 66527500754985) (lf 3178841)) (node (lf 52229017165839) (lf 1679555) (lf 69826438291535) (lf 9664266256)) (node (lf 6715398561535624495238) (lf 14765670548) (lf 2039929) (lf 1925283))) (node (node (node (lf 40134925950983) (lf 16643981379) (lf 40134925950983) (lf 40134925950983)) (lf 846776247694688404) (lf 12986944728738600452128) (lf 3178773)) (node (lf 14429642899) (lf 7084410014100092207262) (lf 136904835916005) (lf 3408231)) (node (lf 35736342732817) (lf 15906513101) (lf 62129856946225) (lf 10469572636)) (node (lf 1532079) (lf 8120967241) (lf 9372081034554964132026) (lf 123156577386536))) (node (node (node (lf 17043571204103) (lf 125358687682646) (lf 17043571204103) (lf 17043571204103)) (lf 94905178124558541550665754) (lf 107598678058756990325784612) (lf 3162411)) (node (lf 1237129) (lf 1614019) (lf 1958123) (lf 3457393)) (node (lf 15100813457) (lf 14966972615) (lf 1007733) (lf 13087522846)) (node (lf 15906218149) (lf 68725987057741) (lf 14093884496544902529118) (lf 125356405981236)))) (node (node (node (node (lf 1597587) (lf 16912924796) (lf 1597587) (lf 1597587)) (lf 35737416605737) (lf 1826911) (lf 141304358772929)) (node (node (lf 7674638256168252833928) (lf 139653278580836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 139101174472891) (lf 1071984270166999206) (lf 3522881)) (node (lf 85837127663781805736280084) (lf 963883583311200390) (lf 139104127590573) (lf 3383707)) (node (lf 125905424130181) (lf 123709085556881) (lf 8389599349) (lf 1597603))) (node (node (node (lf 4764917767) (lf 1597512) (lf 4764917767) (lf 4764917767)) (lf 3959857203) (lf 140202833862863) (lf 3293443)) (node (node (lf 12147925139) (lf 138555109113976) (lf 12147925139) (lf 12147925139)) (lf 69823216705567) (lf 62129454227497) (lf 3293529)) (node (lf 105014166282391) (lf 1794243) (lf 132507192058063) (lf 15771762704)) (node (lf 26940786647049) (lf 1761367) (lf 2056315) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 17047249022) (lf 9731907717) (lf 9731907717)) (lf 1499317) (lf 1153045214564942032) (lf 3490077)) (node (lf 12282159239) (lf 11806208975238779502624) (lf 136905372803301) (lf 3260777)) (node (lf 88521357631633) (lf 15906611405) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 1053944579064430754) (lf 6241869907) (lf 14020088513050675347516) (lf 15771959336))) (node (node (node (lf 9961593105863934074886) (lf 131955757547606) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12550824091) (lf 1062977070778040516) (lf 3326251)) (node (lf 32437673631771) (lf 1613893) (lf 68727060930661) (lf 3252619)) (node (lf 319523) (lf 14966972559) (lf 974947) (lf 125354929586206)) (node (lf 1433647) (lf 15101305051) (lf 14093884494345342271550) (lf 131953475846196)))) (node (node (node (node (lf 13221568645) (lf 12885491776) (lf 13221568645) (lf 13221568645)) (lf 35737416572945) (lf 69825364451415) (lf 141304224686273)) (node (node (lf 10403094675) (lf 136354877866086) (lf 10403094675) (lf 10403094675)) (lf 139101174472877) (lf 62129454243941) (lf 3162443)) (node (lf 103914654638229) (lf 5436416069) (lf 9298240007368015970476) (lf 3506559)) (node (lf 56628003282983) (lf 12470404365078690807826) (lf 8389566517) (lf 14362632278))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 6863008549520194945170) (lf 122610245099679) (lf 3514795)) (node (lf 1220741) (lf 140200686117039) (lf 66528037642313) (lf 3408225)) (node (lf 8191210140627843104918) (lf 5436448837) (lf 140203773452495) (lf 10469269532)) (node (lf 10920940892388331913224) (lf 122060220809414) (lf 8523833435) (lf 17046986878))) (node (node (node (lf 42333143965709) (lf 15435874376) (lf 42333143965709) (lf 42333143965709)) (lf 2039991) (lf 1153045214564843680) (lf 3162407)) (node (lf 118209782145171) (lf 1441187619047604256) (lf 1117020816129425576) (lf 3342701)) (node (lf 15100813471) (lf 6376005711) (lf 141303419314353) (lf 138548935098396)) (node (lf 7315234853) (lf 16846151899) (lf 14020088509751603462204) (lf 139649252048936))) (node (node (node (lf 113810124972175) (lf 125359358771296) (lf 113810124972175) (lf 113810124972175)) (lf 35738222026805) (lf 1062977070777794724) (lf 3424565)) (node (lf 102815008792731) (lf 15369543813) (lf 68727060930605) (lf 3449251)) (node (lf 1368227) (lf 53331750412361) (lf 1007699) (lf 138549069316126)) (node (lf 7449468967) (lf 14832853149) (lf 1153061709118554302) (lf 12886392896))))) (node (node (node (node (node (lf 1204357) (lf 15033876576) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 123709890863261) (lf 141304359002353)) (node (node (lf 927837191354310790) (lf 136354475212896) (lf 927837191354310790) (lf 927837191354310790)) (lf 68723839311925) (lf 108203214755541699262988326) (lf 3522875)) (node (lf 981886983952629915) (lf 56629748359175) (lf 139104396091621) (lf 3375485)) (node (lf 55528357437477) (lf 53331750395921) (lf 2056419) (lf 12080930868))) (node (node (node (lf 13221798021) (lf 12885778496) (lf 13221798021) (lf 13221798021)) (lf 132503030849681) (lf 105784551419033653416149022) (lf 141303419248833)) (node (node (lf 7748434236364146507923) (lf 16912449643) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9298023808194401697964) (lf 62129454243913) (lf 3277139)) (node (lf 1302559) (lf 99135754491495030974873608) (lf 62129856897071) (lf 98965710602256)) (node (lf 127004935774343) (lf 14430134419) (lf 8523800679) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 11363716796102272647188) (lf 9371954918371161129118) (lf 3178761)) (node (lf 47830836371463) (lf 140200551833775) (lf 108807751488355205487591464) (lf 3457381)) (node (lf 53328528793629) (lf 7315496973) (lf 9372026984762365821102) (lf 105563585773596)) (node (lf 1433773) (lf 6510272585) (lf 17114816731) (lf 13087604776))) (node (node (node (lf 774704907479523460) (lf 16912449608) (lf 774704907479523460) (lf 774704907479523460)) (lf 2040001) (lf 59930162274341) (lf 3424553)) (node (lf 10134659209) (lf 581699) (lf 876643) (lf 3309935)) (node (lf 123705863938193) (lf 14966989007) (lf 9445818464106941382832) (lf 98966650126366)) (node (lf 15906250925) (lf 1810525) (lf 1139548160517701820) (lf 12080185396)))) (node (node (node (node (lf 1335431) (lf 1925302) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 16980353181) (lf 141304358969569)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33538661785629) (lf 127008828350631) (lf 3440961)) (node (lf 51129237069845) (lf 127007486173319) (lf 139104396091565) (lf 3506557)) (node (lf 55528894341157) (lf 132506252353743) (lf 1859763) (lf 12886237248))) (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 132504104607913) (lf 123710025162959) (lf 3187075)) (node (node (lf 1243008891726479364) (lf 136355548954736) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 35738356146207) (lf 57731273269289) (lf 3211609)) (node (lf 86441664369572614550798358) (lf 1794253) (lf 69826438291503) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 14094467220) (lf 1693419988264583272) (lf 16107044899))) (node (node (node (lf 40134926016521) (lf 16644595832) (lf 40134926016521) (lf 40134926016521)) (lf 12819292327) (lf 123710025113761) (lf 3162395)) (node (lf 10671546503) (lf 9371810785588751548590) (lf 128108608659625) (lf 3424615)) (node (lf 53330676293661) (lf 14832738501) (lf 13577312605488510992464) (lf 117658213859356)) (node (lf 1925295) (lf 189124053745736) (lf 2072701) (lf 125355600674856))) (node (node (node (lf 25840603766799) (lf 126458199326806) (lf 25840603766799) (lf 25840603766799)) (lf 12819341499) (lf 107598678076773038304034852) (lf 3244331)) (node (lf 1319061) (lf 1630403) (lf 1925347) (lf 3482023)) (node (lf 15101075617) (lf 16040714439) (lf 958563) (lf 10603790366)) (node (lf 12684992653) (lf 53332555702301) (lf 14093884496544902529086) (lf 126455917625396)))) (node (node (node (node (lf 873787397950718084) (lf 17047142526) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941055115281) (lf 69825498701915) (lf 141304224751857)) (node (node (lf 1543675923) (lf 15435915366) (lf 1543675923) (lf 1543675923)) (lf 139100906021045) (lf 1044962122311188646) (lf 3547567)) (node (lf 85837127663780156267462668) (lf 1035941177349128326) (lf 130307497500845) (lf 3408255)) (node (lf 6641602578041397330052) (lf 132505178579089) (lf 8121131109) (lf 589859))) (node (node (node (lf 79187223900077411688054791) (lf 14362001475) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3557187603) (lf 123710025097375) (lf 3326211)) (node (node (lf 10537312389) (lf 139654620758136) (lf 10537312389) (lf 10537312389)) (lf 69823216607263) (lf 66527500738633) (lf 3342681)) (node (lf 122608365609119) (lf 1925339) (lf 140203907735759) (lf 136349106503696)) (node (lf 10920940892388331929636) (lf 6376054855) (lf 8523849851) (lf 16912449571))) (node (node (node (lf 756683911430455428) (lf 14362001480) (lf 756683911430455428) (lf 756683911430455428)) (lf 1581239) (lf 1013431976714698912) (lf 3359007)) (node (lf 14429642887) (lf 1441187619047702576) (lf 132506789388457) (lf 3178861)) (node (lf 123705863954589) (lf 15906480269) (lf 141303419363565) (lf 15771861020)) (node (lf 1417261) (lf 14967087323) (lf 14020088513050675216444) (lf 131952670539816))) (node (node (node (lf 87420906365063) (lf 136353804124246) (lf 87420906365063) (lf 87420906365063)) (lf 16845856923) (lf 1062977070778040484) (lf 3391789)) (node (lf 50029859676187) (lf 11953832472922519257092) (lf 62129722662989) (lf 3375481)) (node (lf 417827) (lf 16040714383) (lf 974931) (lf 15771877406)) (node (lf 3288719399) (lf 139103322218715) (lf 141304358985967) (lf 136351522422836)))) (node (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 62126769446953) (lf 69825364451359) (lf 141304224555201)) (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 139101174472861) (lf 66527500755045) (lf 3195211)) (node (lf 6936696433977169445004) (lf 44535120437257) (lf 9298226494919463764140) (lf 3539327)) (node (lf 56627600613383) (lf 1761491) (lf 7852564533) (lf 15033172003))) (node (node (node (lf 11208351879) (lf 15301640259) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 140202699579599) (lf 3547567)) (node (lf 1482901) (lf 140200686117023) (lf 66528037642281) (lf 3490145)) (node (lf 8191210140627843072142) (lf 6241787981) (lf 140203773452463) (lf 10940022812)) (node (lf 11879653543) (lf 122060220809366) (lf 8523833403) (lf 98967321215016))) (node (node (node (lf 95117487743109) (lf 876616) (lf 95117487743109) (lf 95117487743109)) (lf 1581237) (lf 1153045214430625952) (lf 3227943)) (node (lf 100615985488007) (lf 1441187618913386528) (lf 1117024664621465768) (lf 3162479)) (node (lf 123705863954577) (lf 7449747535) (lf 9445818464107210014928) (lf 139648446742556)) (node (lf 7315365933) (lf 14967070875) (lf 141304224768221) (lf 12215287860))) (node (node (node (lf 96217938911367) (lf 126458870415456) (lf 96217938911367) (lf 96217938911367)) (lf 68723839311931) (lf 1892455) (lf 3473717)) (node (lf 120407194837147) (lf 1026932878448541828) (lf 68726792429613) (lf 3473785)) (node (lf 1466531) (lf 62128917192783) (lf 1007667) (lf 139648580960286)) (node (lf 7449600047) (lf 15101305037) (lf 1153061709118423230) (lf 1491011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x179c45dc40f0eb5 0x17c245ec27b050a 0x7ac08f48bf8b6e 0xaf40ea48c183d2) (w 0x15f42f842bb8576 0x185422f42bd8aee 0x15f638586c28aef 0xef2034c35300d1)) (q (w 0x1c5435446c3887e 0x230e38587088d53 0x148c2f746bd8d7a 0x231e2c485fa918b) (w 0xeb4283802505fd 0xe842e185e10756 0x46c04e81049193 0x494138810a8237))) (q (q (w 0x2cc00b48cb8242 0x23361d583ad004a 0x1784467c5890759 0x234e2e085e091a3) (w 0x1c4a46ac0d3077d 0x17c438388d78e2a 0x16dc2d484230bae 0x324067801691b3)) (q (w 0x8ec11c810891b7 0x237e30288d291bb 0x194a470c4610905 0x1c5437b46538e16) (w 0x182c2f248e38e26 0x2fc1d648e58b82 0x23a6385868c91cf 0x1b62475c7050d3d)))) (q (q (q (w 0x17042f246d98dca 0x1904379858491db 0x190630a84588b0b 0x19f2379c6050b65) (w 0x14cc2fe467d8dfa 0x1f0c12c87fc91df 0x95c13287c091e3 0x1afa478c8f104cb)) (q (w 0x23a433d46bf8d82 0x1c7435f844c91e7 0x23d621983be8e3b 0x23b247bc7150d15) (w 0x2fc3a148f98c12 0x23f60a9813a91f7 0x90612485710481 0x92636587150dd5))) (q (q (w 0x19522b8c5070bd1 0x2fc3fd463d8c7a 0x19cc35d86a28cab 0x5a47fc1c50652) (w 0xa6c2f24901816a 0x71431c86748537 0x240e1cf83ac8ceb 0x22da482c58308d9)) (q (w 0x110c46a49078b52 0x24260a980f091ab 0xeb247dc0b911f5 0x103419c490b881e) (w 0x9643ef490d87fa 0x9543e0490f8f7e 0x19ea487c90f04c2 0x213c00b49118e16))))) (q (q (q (q (w 0x964406484f8f6a 0x9a440947d38fa6 0xb0c0ea491384b2 0x1c4e47b87128587) (w 0x23cc16f48f785ba 0x1fac0b787e0922b 0x24662c883c0922f 0x1bea48dc4f30bd1)) (q (w 0x247e347891d8dfa 0x248e16e89218b5e 0x1d32492c16501e1 0x10cc1e14927850a) (w 0x24ae38a86ca9253 0x1152496c5bd0be1 0x19cc0e2492f880a 0x24c620088f88ce7))) (q (q (w 0x24ce0ae843908b9 0xce249ac3db08b1 0x5a49bc3d7069e 0x5a49cc0d7019a) (w 0x35c06687630eda 0x236c3b8476381a6 0x1d8e3b1879d1072 0x233233ec67d0e19)) (q (w 0x1bf4386476d921a 0x19f633e85d6919b 0x902061c0c31201 0x236e0c5821f122a) (w 0x5a480c3f10bad 0xb7a486c0bd0162 0x974402493b8286 0xbec1ec8412927b)))) (q (q (q (w 0x164c1d783ad0eda 0xefa3b6c939047a 0x3343b64939873e 0x24dc1d6476d81d2) (w 0xe7c1df890d075e 0x97413187de921b 0x24340e6876c926f 0x5f412e880f035a)) (q (w 0x8fc0d8844b073e 0x1db602382ef126e 0xeb411e85df0b25 0xe7c48680e9019a) (w 0x98c0d681cd039e 0x1db40d8817d04ba 0x24f4185804705de 0x9a43e0448f891e))) (q (q (w 0x123e24785df84ba 0xb643b6c8e90e11 0x123424785b291d3 0x19ec3858664891f) (w 0x199c37e868e921b 0x250612e8802927f 0x90a247c48f078e 0x23ac370467d8cfa)) (q (w 0x1aaa4a1c5310652 0x1bf434d46ab8dfa 0x25162e085fa8d37 0xc33786f50c61) (w 0x252615081d4928f 0x2522333c6fd0ccd 0x1c242eb4297852e 0x15ec23549498c76)))))) (q (q (q (q (q (w 0xa6415181d49297 0xa8e31c86368533 0x6da31bc2390b25 0x253625a86398316) (w 0x175a4a7c5c30b25 0x13d440849518b6e 0x23a42eb49539012 0x255e47982d892ab)) (q (w 0x79c2af4959848a 0x17240ea495b8ace 0xb7c3b685d492bb 0x17524afc2870b3a) (w 0x18c4001496189fa 0x3f409e46318c66 0x216c27a88628c67 0x19ae31f866a92c7))) (q (q (w 0x712341c63f0d05 0x19bc0e24947928e 0x25962bd84688cdf 0x1772350c6a10651) (w 0x1bbc37649678eda 0x6b42e286368ddb 0x256c10181bf03aa 0xf920dfc17d0ace)) (q (w 0x87c4a6463781fe 0x155431f86f0929b 0x145423b463f8d2a 0x25a62bf85f08de3) (w 0x18b6317862d0005 0x19a2317c68d05bd 0x13c44ae46698dde 0x25ae2e085fc92bb)))) (q (q (q (w 0x180a4b6c2fd08f1 0x12ec0dc496f8592 0xbbc18a49718316 0x25ce2bf85d6862b) (w 0x19ec3848975848a 0x1c0c327463b8c76 0x19ee11680908c9f 0x164a384c2fd0765)) (q (w 0x29a4bbc3a30476 0x91207dc0b301f6 0x1a044ba49798afe 0x23a340c59d0e1e) (w 0x1c54331497580aa 0x25ee07f81228cc7 0x164a4abc9570485 0x175213ac27704ea))) (q (q (w 0x1ae213bc4fd0522 0xa9a35cc32911d6 0x87416f48eb84e2 0x1d1e149874692fb) (w 0x205a246c48d0b65 0xbd41d9497f84ba 0x260e1b284569303 0x123c4c2c25d100d)) (q (w 0x1236246897f0c1e 0x11a24c3c39f075d 0xacc2f849898aea 0x160c235498b8846) (w 0x15824c7c247131b 0x17b24c8c567069a 0x3dc47f49938a46 0x1bf438c40f581ea))))) (q (q (q (q (w 0x265621783bc81ef 0x265e06e83a70781 0x213a4ccc39f0781 0xe84084499b81ba) (w 0x267e17c83aa933b 0x4924d0c36f0a8d 0x14bc47f49a383d6 0xbbc06149a58a5a)) (q (w 0x269e2bd84828187 0x1b3a362c6fd0d89 0xe3c22e40f781ee 0x26ae219845c9353) (w 0x26b61c7842f08b9 0x1752331c6630d95 0x1bbc36346cb89ea 0x26be00e83ae8d8f))) (q (q (w 0x1bea4d8c3e70765 0x23362eb86fb919a 0x17a207ec0fd04f1 0x12b442e42798802) (w 0xf424b44ad8986 0xe7c05f83ae9367 0x26de1a6845e936b 0xa4dcc35700d5)) (q (w 0x10c41e142a38546 0x79e0f3847a9377 0x23624dec07b027d 0xb1c16148d98566) (w 0xb6c38985f48587 0x118424242db8a46 0x270621883be937f 0xb6e21182b305b5)))) (q (q (q (w 0x1a524e1c5230aa1 0xe342aa46958d2e 0xc0c2308486938b 0x2842c949c78b56) (w 0x1b3e37e86ce8143 0x75237ec4010759 0x124a4e4c29d052a 0x16dc2f749cb88c6)) (q (w 0x241e2d28906939b 0x1d124c5c5b71315 0x25724e7c815051a 0x14e630085ff0a72) (w 0x23de4c582b311ed 0x274626184bf10c5 0x8f2034c02100d1 0x13c42e6423d82fe))) (q (q (w 0x152627685488b9b 0xc4a2a2c4ed0a89 0xbbc18b431385de 0xbfe17682fe862f) (w 0x6ba0d6c17d0359 0xbbc18c41af82fa 0x151e27685468633 0x147228dc4eb0a35)) (q (w 0x13ac28f451d89d6 0x65e0bd81968a3f 0x14124d0c4ed1341 0x138c281450589c6) (w 0x140627185008a07 0x68a0d0c1750341 0xba41ce41a382ea 0xbde17282f685d3))))))) (q (q (q (q (q (q (w 0x6421cec4e50a61 0x12844e3419182e6 0x271e2d388c48a63 0x262a4e9c5a10be1) (w 0xcd4464498b8b52 0xb6e2d582da9193 0x269247bc5a911ed 0x18d400149a589ca)) (q (w 0x18d632180368007 0x71201bc645006d 0x19c40e246438cda 0x78633b81e0838b) (w 0x9b2322c68504d9 0x1a74194426d8d0e 0x19c634f83288cdb 0xca233bc6a30651))) (q (q (w 0x1a9c17443298d4a 0x195e38a865685d3 0x19120f0c70b03c1 0x1bbc32546458e16) (w 0x18d636086348c97 0x9b201bc697006d 0x1c0c32e426d8d2e 0x1a1638186de8cbb)) (q (w 0x19b2321c7030c85 0x1c1432d466d8e06 0x19c638286708cb7 0x1ac232fc6f50cbd) (w 0x1b9436a46878dea 0x71637281c48d2f 0xa34ec6bb0d69 0x1aec33b40038d76)))) (q (q (q (w 0x1a7e42380168cef 0x5a198c331002d 0xbb400b42f185e2 0x1a8e3c8801685db) (w 0x5a171c2e3002d 0xbcc00b42ef85de 0xcb6196801685e7 0x5a19ac335002d)) (q (w 0x210400b46a58f8e 0x1ac641a80168d4f 0x5a35ac81b002d 0x212c00b46bb90aa) (w 0x1b5641c80168d83 0x5a36fc801002d 0x20f400b46e59086 0x1bd63f280168ddf))) (q (q (w 0xce200bc74b002d 0x1e5419c4015802a 0x2e00583388e07 0x1c0a008c0110671) (w 0x1eb434f43398f5a 0x1a8e0b886a28d3f 0xbca171c79305c5 0x1e0c35242f38302)) (q (w 0x1a9e3d286a68d4b 0x1ad2358c7990d61 0x1ef435d46b58f1e 0x1b063d886c08d77) (w 0x1b7a36ac79d0da9 0x1ea437246df8f16 0x1bbe3d086ee8dcb 0x5a37ac7870de9))))) (q (q (q (q (w 0xcbc46440178e7e 0x1c160c5898e8e07 0x1c2e008800b05e1 0x1c561d188c70a6e) (w 0x16342ee84f308f5 0x1cfe1d983af07ce 0x11ba3a5c92105bd 0x2414121446f8316)) (q (w 0x10d438547918316 0xe84275850d0e2a 0x10041d688d10746 0x1c5615989228e17) (w 0x1e4e14282870eb9 0x1e5626184b910b5 0x1eb611b8235128d 0x1f1e12082450312))) (q (q (w 0x167c488857d0f21 0x4400a884e8fcb 0xbb2400c8a50016 0x213a40dc0d50196) (w 0x90a41ac0d50196 0x1c3434186c5131a 0x12d427a85d50e22 0x1b2a41cc59d0316)) (q (w 0xe4c2af46cb8b36 0x10d4008483d8a12 0x7c42f248418856 0x1624423c51b1087) (w 0x23441d683b306a2 0x247c16c484b8802 0x2326142874a90ab 0xacc42ac8550b5d)))) (q (q (q (w 0x2c405e86a4920b 0x88427a89c4923f 0x248e15988169243 0x263e40484b11021) (w 0x271643484b71129 0x27563ba84b70edd 0x275e25884bd10b5 0x276640484b71005)) (q (w 0x276e143828d0e85 0x1152423c8470bc1 0x277e21a89dd871e 0x1fb24f0c3a305d9) (w 0x211a4f1c5970b32 0x1fb24f2c3ab06a2 0x12524f3c7e7096e 0x1b1c23541a5834a))) (q (q (w 0x20e4121857b0cfe 0x13d40c5859f096a 0x245648a824293d3 0x27a24f5c2f50761) (w 0xbda41cc8390afe 0x11a4336818d0d32 0xfb41c4837f08d6 0x17742aa857b0b72)) (q (w 0x15f446186ed0d96 0x12d416f868d0d22 0x63610f84f50b36 0x230c235857b0ba5) (w 0x251a1f6c59b0afa 0x17fa4a3c19d033e 0x8940ea49e98b82 0x105c49642258456)))))) (q (q (q (q (q (w 0xdfc1c28328882f 0x24b610f82de86ff 0x154627184e50aa1 0x6de0ba8173036d) (w 0x27b633b86db0a09 0x27be25f84b51121 0x6f24f8c43b1001 0x1dc17649f38096)) (q (w 0x4400a86b493eb 0x148c24149f78016 0x17c24fdc46113f3 0x11ac3d149fd856a) (w 0x229a4ffc17302f2 0x280627184e90baa 0xeb2501c5b70d95 0x16ec2eb4a058152))) (q (q (w 0x266e071899a940f 0x28260fc81fb0bdd 0x138c33686d70a05 0x282e30389448a07) (w 0x24e2506c2c913d1 0x139c2354a0f81c2 0x5d40b981b89423 0x284e13f8a0682eb)) (q (w 0x1bfa01ac035090d 0xcc01a46c78d8e 0xbde19e82f6806b 0x17b250ac5330acd) (w 0xec250bc4e909ca 0x19740d14a19873e 0x13cc2f0465d8dae 0x28462718a109437)))) (q (q (q (w 0x175250ec2ad05b1 0xaac16c496592ca 0x168c4df4a1f84fe 0x28860d58250937f) (w 0xf0a511c0e104a1 0x20a44fb4a25882a 0x28961808a2493ef 0x104a513c5bf0bdd)) (q (w 0x2512209c3af069e 0x181c4764a298a6e 0x19dc36d85009457 0x1ba6374839c8db7) (w 0x19ca13fc27f1439 0x1b5250ec213042a 0x21cc00a800b0022 0xae634482b8945b))) (q (q (w 0x1a2616e893f0375 0xb624cdc99b077d 0x6640dc4a2f8d2a 0x15cc2f941b984a2) (w 0xb7438985f38bea 0x28c62c483aa8beb 0x17c2519c40b1001 0xd3c17f4a3591ae)) (q (w 0x254251bc3ad075e 0x2c17f48e991d2 0xeb41d7834f1473 0xfc414689549477) (w 0x28f649f82d492ab 0x28fe05483e71205 0x110e43484430edd 0x1834520c4d10b65))))) (q (q (q (q (w 0x291630685b29487 0xf02523c36f0c05 0x259c16f4a498622 0xce24b3c28b09fa) (w 0xbcc177817f129e 0x124c10481ac9497 0x2d41d74a4d892e 0x293e1068544816b)) (q (w 0x17b2528c3a705e1 0x18c0924a538b6e 0x143420588d280c7 0x89c03d809094ab) (w 0x106c15985f480f7 0x295e1b485468123 0xbfa52cc2cd0c05 0xd244004a5b86a2))) (q (q (w 0x297e21d83bc94bb 0x17ac249848d0929 0x298614385d4891b 0x122c531c36f062d) (w 0x299620a89d28917 0xeca533c61b0bc1 0x141c2f04a698802 0x29b601e831694d7)) (q (w 0x26ca47ac0d311e9 0x6c4b649b38076 0x1af635e844c8037 0x1c5a537c0d9077d) (w 0xa4c45f85b71292 0x12440d7494987e2 0xc5a104c0470412 0xf041df849186da)))) (q (q (q (w 0x17ca539c3a714e3 0x12ac3e84a758a46 0x12f43eb4a778f92 0x124c247849494f3) (w 0x29ee2318476891f 0x29f62668463091d 0x2a062918a7f8fa2 0x2a024c9c5a71325)) (q (w 0xe7c1d54a818a42 0x2a1607189989507 0xeb241cc2871071 0x20ca543c3ab004a) (w 0x1b1c2344a89879a 0x2a2441d46c78b5e 0x2a3625c846c9517 0x2352547c5330bf5))) (q (q (w 0xdec22b48d5873e 0x260e21789829523 0x14dc549c4350c01 0x5400582e2952b) (w 0x2a661b5813e952f 0x62c5464a9b88ba 0xb962cc82eb05ca 0x15f4546c6f90b5d)) (q (w 0x65a172c83f05ca 0x14f424c483f83da 0x2a7e20785e6953b 0x14542e0829d0bc5) (w 0x2a8634186c8853b 0x2a8e1df836d0781 0x2a961e0836d088d 0x6f2553c40b1205)))))))) (q (q (q (q (q (q (q (w 0xd3c1d74aa98cca 0x104c1d64aab875a 0x2ab618586c28827 0x1162557c21d05b9) (w 0xe7c47a4ab18806 0x2ad626685b29567 0xeca55bc6210b65 0x100c4814ab987fe)) (q (w 0x2af61cf83bc9577 0x2afe1de8045077d 0x2afa186c30d0785 0xdcc2a34ac1873e) (w 0x2adc24b84930352 0x125c02189bb0786 0x141c23b49bb8622 0x2b1602183c09587))) (q (q (w 0x11da563c517032d 0x9a426d424b8496 0x29a423885b29593 0x13642d94acb91a2) (w 0x17ec52785fe959b 0x2b3e1428244949f 0xe7c485c0b91215 0x2b4e149824495a3)) (q (w 0xeb2544ca891099 0x18021edc3e107b6 0x16242f243e18a6e 0x2b5e2c48abe95ab) (w 0x116256cc9b70bd1 0xeb256dc61f02de 0x24d256ec0b90806 0xe7c473493587be)))) (q (q (q (w 0x2b8637b85ae95bf 0x2a5a571c3a30759 0xc32422c8450022 0x1472186c42f01ae) (w 0x187c14d4a9783e6 0x10a421788448537 0x10ac2e383e4908b 0xd9c1b4860095cb)) (q (w 0xeac2c485e095cf 0x1172574c349069a 0x5742244aeb82de 0x2586145896095db) (w 0x2bbe110838d0aa5 0xb8a578c3a5157d 0xd2c5744af38162 0x2bd610f855295d3))) (q (q (w 0x2bca57bc2870485 0x2e44814af3817a 0x14ee29d856095f3 0xb6226ec1b109b9) (w 0xc5c1de4561829e 0x2bf6154825095f7 0x2bfe12881990375 0x24e2580c3a5077d)) (q (w 0x20fc23a4b0381b2 0x15c241fc58d08f2 0x181c2f04b058c36 0x2a22583c5c10a0e) (w 0x1ffa544c7ff04ba 0xe7c4e04b0984ba 0x2132586c0d91617 0xeaa584cb090796))))) (q (q (q (q (w 0xefc4228b0f87fe 0x2c2441b80d9073e 0x2a2441d87ff1066 0x2c2620083aa9513) (w 0x1004588c60911a5 0x2c5610e88c89627 0x21142d082f905c9 0xb964e083bf10a6)) (q (w 0xf2c2618837074e 0x7407682e31066 0x166412c87c51512 0xb8e3ff82550fc6) (w 0x1cac3a485a11629 0x50c0b6816510a6 0xe7c57980f11382 0xf2c261883701b2))) (q (q (w 0x9643e282571032 0x1ffc12a87e30b32 0xb92171c83305c6 0xf2c2618837073e) (w 0x166417180d51066 0x95412c87e30f8a 0xb8e5458a890ffe 0x2132172c32f088d)) (q (w 0xb8e3ff82e304ba 0x28a2395c4310bf5 0xb9c4fc4749886a 0x197c0d142eb85d6) (w 0x197e0f581968347 0x4061d48101014d 0x29421d4c2c904a1 0x1f161e183bf0622)))) (q (q (q (w 0x7a43f1c027032d 0x7f40d0481988ea 0x422419c483090e 0x12f444d483784e6) (w 0xb0c4b548458956 0x294613781d49453 0x2a262f285e103e2 0x297a3d6c7ad0489)) (q (w 0x33c4844a5f874a 0x20de41b813a9517 0x24062db82931201 0x1512579c0d90785) (w 0x2bda58ac20f06ee 0x1e2257bc17302ee 0x167457b4b1784ba 0x2c66482878c95ef))) (q (q (w 0x215258dc3cb0f2d 0x1e5a58ec28d028a 0x1bfc2d74b1f879a 0x2c6c3d94b218cd2) (w 0x2c8e0a282d89637 0x210400a800b0d45 0x12fc10f81b6964b 0x2c9e2618796836f)) (q (w 0x1782594c40115bd 0x12dc3cb4b2b8802 0x1ebc25e8796965b 0x4400a86a2965f) (w 0x9543c44b318016 0x2c7e58f879e9667 0x2cd6279827b0bcd 0x1eac21e84411661)))))) (q (q (q (q (q (w 0x16dc20c85ec966f 0x2cee25587969673 0x2cf61cf840311cd 0x1e1259fc3cd0f3d) (w 0x2c6a57bcb3315ee 0x246a58dc78904ba 0x7cc28d491b84f6 0x18642d9451b86ae)) (q (w 0x260605489809683 0x2b562008ad50df9 0x2b6c5a1c36708bd 0xd443c6801102de) (w 0x1a8c39e8b09050a 0x2e405885890b86 0x2b5413c85e5017a 0x2ccc3c287ab04f6))) (q (q (w 0x1eac59246a38802 0x12c43d74b258856 0x144c28687a313fe 0x28a44f48373164a) (w 0x234c27981f10586 0x16643d5817111f2 0x5c62008b330f0a 0x2be207ec23901f9)) (q (w 0x2bdc3db423987ce 0x1e8e3d58b308963 0x2c6c3cd80d90f11 0x2c5c1e687b293ff) (w 0x1e240b887ba964b 0x1ecc2cc85af0b42 0x1e7c5998785162e 0x12f43648701164a)))) (q (q (q (w 0x90a0b8cb170f66 0x1ecc2cc81730d46 0x5dc5998785162e 0x1ecc0b88683167e) (w 0x5c63d78797162e 0x1a8e58b8b270f65 0x1cf2364c2570f11 0x90c1428b2795a2)) (q (w 0x2c6c3cd817302ee 0x1e1458b87b30b32 0xa142b04b319666 0x1e141cf890b0e7a) (w 0x158658d879b1666 0x1c943b083991355 0xb640a1814d028a 0x1e6c5998785050a))) (q (q (w 0x15843cf8b271636 0x1e6c59889110d1a 0x5c4364878d1636 0x143420585e08ac3) (w 0x170421f843b0f46 0x18ba392cb1b0f36 0x1cf44888211029e 0xd2c20882430ad2)) (q (w 0x5dc2f185e104f6 0x2c5c3d9859902e6 0x8462868b330f0a 0x80c2f481e50461) (w 0x6fc4c8834b072e 0x94412c80470412 0x161c2c4858b0782 0x2cdc3cf850d0422))))) (q (q (q (q (w 0xacc3b087890866 0x1e6c3d587250f76 0x158415481711636 0x1e6c49c86c90f1a) (w 0x2b620dfc9ff1636 0x2c0c3cd4209880a 0x1172108c7891636 0x1bf2208c16d0732)) (q (w 0x10c458f4561873e 0x2c6c3cd85a10f76 0x178e1088b170f66 0x2c62392cb250f2d) (w 0x17a40a1816f04f6 0x1014286839308be 0x10a43dd87a30ec2 0x1e7c218842f0866))) (q (q (w 0x5c410885e30e4a 0x1e6c3db81bf0936 0x2c5c3d985991636 0x16ba0b8cb330f0a) (w 0x1e142cc85a31676 0x2bdc48886f91666 0x6fe0b88b170f66 0xba436c8b2d0a01)) (q (w 0x17542c2834507aa 0x16842db89510b5e 0x70c0bc800102ee 0xa1c2a585991636) (w 0x1be433c8b330f0a 0x2bdc34187111222 0x60b88b170f66 0x14cc46389ff1381)))) (q (q (q (w 0x1e9c00087bb0862 0x1e7c58d879b037e 0xfd43d140018e4a 0xe4c3d1417987fe) (w 0x26b422c845f0852 0x26b40bc8b1b0f36 0x1c943cf8b1b0f36 0x1e34392879f02de)) (q (w 0x2cbc2d740018002 0x459987850b32 0x2702000cb170f66 0x16843c487bb01b2) (w 0x2c5c3d98b1b0f36 0x2bdc364878c82f3 0x5e400087010d06 0xe7c392879f02e2))) (q (q (w 0x1e32000cb1b0f36 0x3dc4c941718962 0x6fe12c878882f3 0x4304861502e1) (w 0x6fc351878082e3 0xefc22880f08387 0x5d40258b1b0f36 0x1a0c12380a90cd6)) (q (w 0x1e0400085af0e02 0x2c5c3d98599037e 0x5cc599878502ee 0x1e6c1cf81c313fe) (w 0x19a40db41739636 0x5c43d7878d0cfe 0x16843dd86110c2a 0x6fc3c0800102e6))))))) (q (q (q (q (q (q (w 0x1ecc58f8b170f66 0xd5c54b4001962e 0x5ce305829c82e3 0x26fa0bac61113bd) (w 0x169c1754177893e 0x6fe1fd8702836f 0x11ba0e1c49d13f5 0x12cc49042118b3e)) (q (w 0xba60068a72853b 0x1c2a175c59d1201 0x138c4f643578c22 0x11460a7895487ab) (w 0x2322048c14b0121 0x1684482446f8b32 0x12c62cf8704893b 0x25922c2c5a10e29))) (q (q (w 0x86c4b345e38b36 0x70e2d381c28437 0x2522334c5a91671 0x167c236467f8b3a) (w 0x29da351c4610316 0x146c09246c9895a 0x1b6630489448a37 0x11b2381c3510bd1)) (q (w 0x167c12387059542 0x1c5618184828e17 0x422392c4310821 0x42609f814102a6) (w 0x218a0a0c5a1102d 0x1cf64eb888f096e 0x180a3b0c5f70b25 0x252c365453f8a7e)))) (q (q (q (w 0x1e161e588588f03 0xf3442b478990d6 0x2d0c22c478d8792 0x1e6e20485e68f2f) (w 0x7de0fb81fd0aa5 0x29423cfc57d0961 0x484091820b03de 0xf0a091c13d11fa)) (q (w 0x16ba105c039007a 0x13e447f47a391c6 0x4236846b0686 0x16f420e85ec8687) (w 0x107421088fe88db 0xe4400545bd8002 0x182450647a7872a 0x1ebe30b85b28f57))) (q (q (w 0x269207ac00101e9 0x43e347b38002 0x1eee00089468f6f 0xa8a316c0010c59) (w 0x431842a38002 0xe00080028c63 0x19d2339c0010ce5 0x433746758002)) (q (w 0x190e00086428cdf 0x23fa0e2c0010389 0x450e47c78002 0x600087ac9193) (w 0x22ba3d6c57912d1 0x1132471c81104b6 0x52c4ac48fd87de 0x106c2f8856d0f5a))))) (q (q (q (q (w 0x96440148ff8566 0x4c401682a29203 0x2b408780ab025e 0x4bc0168130920b) (w 0x251e1eb84469243 0x24e41d683c106da 0x252e06c8949873e 0x215c06c894910ad)) (q (w 0xf3440183cd0896 0x17ac4a549558792 0xf1c432494b8896 0x21dc4a5881292cb) (w 0x49c2f5895512ca 0x20524a5c8ff0152 0xc339495584ba 0xc33081a092cf))) (q (q (w 0x25a604b80350343 0x4cc04c802f0341 0x6862408969025e 0x3e41e7838b11f9) (w 0x194435086b700ea 0x120631882a30c92 0xf3c26486970d65 0x21b417e89e08ca3)) (q (w 0x240c1d983ad0f3a 0x1944191844d07ce 0x12040148031090e 0x2a409781330132) (w 0x96440246b78b5a 0xfec55248fd8f96 0x23f4481839f1272 0x14bc0d086b7018a)))) (q (q (q (w 0x49c2f585230a5a 0x2a4272841b0896 0xe7c55289388343 0x1a741c083ce8d6f) (w 0xe7437086e70ce2 0x1adc06281330402 0xf9c1fd844d06be 0x112c09388fd1206)) (q (w 0x1a8234ec5ad09ca 0xe241c283cf0d0e 0x1f2c12d8804870b 0xe1422683e71206) (w 0x17ac0d0869d0a52 0x16b405484e50836 0x9a454087ce8343 0x96e20d82b30be6))) (q (q (w 0x1a761348a7f0f9d 0x1f2447186171599 0x52c0d083c704b6 0x16fc2bd84170be6) (w 0x16b4159841b0be2 0x25c04c812e8343 0x3e4327864c812f 0x6140d04099815e)) (q (w 0x16fc2728643031e 0x4cc10080190be2 0x106c15985f30296 0x63c0c2869c81f3) (w 0xc6c01780f5090e 0xf3c24083230702 0x8042d684e50a42 0xe1c03a402f86c6)))))) (q (q (q (q (q (w 0xc431886490d42 0x3e4356802f0776 0xd8c04c810f089a 0xaf409781330402) (w 0x1aa400c857b09ca 0x25540a580971256 0x16fc2f984170cae 0xacc20d88bf0be2)) (q (w 0x6142648832805f 0x1394337839d031e 0x13140dd40318dc6 0x1b4c32c80758322) (w 0x62c263846881f3 0x7ec0fe80f9025f 0x14401881c10a5e 0xdfc3508341070e))) (q (q (w 0x191c272835f05ee 0x4c2018c6d30d32 0x43c350805186c6 0x1984018844d07de) (w 0x31c31880030546 0x17cc27283c70772 0x16fc2bd856d082e 0x25c32680af0be2)) (q (w 0x64159841b0296 0x241402883288063 0x14627283ef021e 0x140c34484690d39) (w 0xcc1ce81c103f6 0x19c431886e1006a 0xe0418e83250d42 0x11341af83850646)))) (q (q (q (w 0x2bc01883cf00a2 0x1394290864d0d5a 0x642d6857b0ada 0x17cc45f84170be2) (w 0xacc20d814b012e 0x7ec09780748063 0xd2028c1c10a5e 0xe740c781850ca2)) (q (w 0x196c34b80510cde 0xf3c35786b30d0e 0x19b41a08381067a 0x43c226835f070a) (w 0xac01681310132 0x1a1431680c70066 0x15b4272802f0062 0x24ac00c85ad0af6))) (q (q (w 0x105c32b814b012e 0x106c2f885bf0be6 0x199c35f82e30566 0x1a3434786930afa) (w 0xacc0a582d90d16 0x52c4ab894b11fe 0x106c2f8856d0f5a 0xc1c24340198566)) (q (w 0xb605489028057 0x256406c80a91291 0xbe43b88130896 0x15ac2d485a104d2) (w 0x52c20d87ad0032 0xc62f581270566 0x2022019c25d1015 0x29f412e87c10316))))) (q (q (q (q (w 0xbc01889570066 0x15ac2d485a70b42 0x17cc3d685210032 0x106c15981270bd6) (w 0x15242b140198296 0xc6517871e805f 0x660a582b30032 0x5400580110ddd)) (q (w 0x3741df40359106 0xd3c3814051874e 0x25e0c5824680eb 0x2662d085a3113d) (w 0x49207cc16f08bd 0x2672093c1f303e2 0x17c04640a5814a 0xa92097c055044a))) (q (q (w 0x125a099c1c7039a 0x21820c7c1a70622 0x132c24a4191879a 0x69e0c581bc8343) (w 0x70624a80470925 0x73645283cb10c1 0x16ba0fec5b71189 0x6f2100c5b7119a)) (q (w 0x95c40742479642 0x2b041cf8afa84b7 0xaf627e87c68547 0xbde27884eb1655) (w 0x11d2183c5b70ba5 0x422191c4770fc6 0x42600680450082 0x69627784ed0349)))) (q (q (q (w 0x2c2219ec79b0ead 0xe7c543434f873e 0x10c4301435f8802 0x11aa1bfc4ed09e2) (w 0x21820edc1db03be 0x13c439541df8956 0x23cc16b438189da 0x8d411b87ba870b)) (q (w 0xe7612e880e870f 0x10543bb82b313a5 0xee61cf8b0311ea 0x8ec21982d104a1) (w 0x74c0e780dd00a2 0xf0453680f080a3 0x7361ce81cc879f 0x10c41bf8b030599))) (q (q (w 0x73e46a81d3039e 0xc5a1bfc0471589 0x149c3e34417808e 0x12062db85d488d3) (w 0x1c520d2c1a5101d 0x167c12142498492 0x24fc0de44878316 0x7f438982d6898b)) (q (w 0x10418b41fd8b4e 0x132611a8242898f 0x2322276c6430dad 0x36c07d40038006) (w 0x289a06dc3a30476 0x16dc4c940fb855a 0x16843d188be8a07 0xcfc2a745638b2a))))))))) (q (q (q (q (q (q (q (q (w 0x1be446184fb0ba6 0x19ca19fc6ff0dda 0x271a2b5c2b1055a 0x186c17b45d3934e) (w 0x95440742f79142 0x12c05080f08c8f 0x13c412881990376 0x28611d821f09de)) (q (w 0x1ddc39a82210b09 0x16640a1815d02da 0xe7445286470fe6 0x14412780a089df) (w 0x9643ea80d91052 0x2861af869e80a3 0x1ddc219810915e5 0xcdc0e982a90566))) (q (q (w 0x9ec142833c8213 0x144050810905ae 0x13c412c87d5043e 0x19ac34a85eb09d6) (w 0x1fcc2cc85af0e02 0xe7445285a10c8e 0x203c17b882909de 0x220c45481cd10e6)) (q (w 0x7341dc887280a3 0x16bc2db86f711ae 0x220c32387f30b32 0x20a41ce88a50b42) (w 0x1c22028c80f00a2 0x96c02840a18182 0xe0430a81ce80a3 0x14445681cd10e6)))) (q (q (q (w 0x130c43040519106 0x426028839d114a 0x1441ce81df1149 0x7340d28898839b) (w 0x14424d81090faa 0x42610e846e80a3 0x2ba0d2c57b0909 0x142057c62d0c9a)) (q (w 0x1461ce88a50322 0x6461b0835d0aa5 0x18020e6c4390f55 0x14cc21c82c90c22) (w 0x179c2da85ec839f 0x77e110855483a7 0x8860c582850481 0x93e184819d0f8d))) (q (q (w 0x20520d1c1a30cdd 0xa0c120425b84aa 0x16fc4fe4283830a 0xcde0ec81bc85ef) (w 0x12219ec52b0be5 0x14cc4e5404980ee 0xa04264435d8996 0x4fc1bb86028703)) (q (w 0x186c30e882086ef 0xee600f865e873b 0x2082264c7bb0909 0x902275c60b0c12) (w 0x682147c185051e 0x1fd20d0c4630a66 0x11d2277c7eb0c36 0x132c23a44f18b0e))))) (q (q (q (q (w 0x14415d45bf88c6 0x75602881d48577 0xb0a14cc0510531 0x1444e442c380a2) (w 0xa5e02882968c07 0x892005c0510015 0x144008422580a2 0x5602880148023)) (q (w 0x28ea316c0511081 0x14451c464780a2 0x19360288a888c93 0x1e9a327c0511451) (w 0x144091465180a2 0x146028812e8247 0x1552097c00b0de9 0x5436f4659843e))) (q (q (w 0x44372465b8016 0x4ba32fc00b002a 0x1a92097c0150022 0x11aa330c00b002a) (w 0x20dc09f466d88c2 0x90a040c0cf0102 0x4fa337c5d70afe 0xb2c29f4671962a)) (q (w 0x54c0ac87208597 0x1cec0b187228a7f 0x8a40ea453f8a7e 0xb040ea46858446) (w 0x4400b42c1858a 0x1982343c00b002a 0x4432d46618022 0x11ae279846a8cb7)))) (q (q (q (w 0x752344c52b0bdd 0xb5a319c2c10c66 0x141c27846979412 0x23b2278ca6b09ae) (w 0x64c37846998c0a 0xfe61fc88008327 0x1a761c883951001 0x200234fc39908bd)) (q (w 0x186c53546a5886e 0x1ab629189a68d53 0x1abe28384d708ed 0x1152064c0c90dbd) (w 0xcbc1a6845f15da 0x1ace42385e10656 0xfe215ec4fb0579 0x10d440043f9880e))) (q (q (w 0x101409746b78856 0xac434b46d387ee 0x1b8618181c28d2f 0x3221dbc3b71325) (w 0x13b428040c9819e 0x13b61c78800819f 0x14c2371c39308bd 0x35435846e58d9a)) (q (w 0x16ac40546e78196 0x1c0e07f81208de3 0x2002390c63f05ad 0x1262202c3f7080a) (w 0xa6447c4723862a 0xacc53a472b8812 0x5ec35787b08e6b 0x202426a88108d5f)))))) (q (q (q (q (q (w 0x5ce0b982ba8eaf 0xdcc4f447778bfe 0x1eda3d3c5c10bfa 0x1f5634187ab851e) (w 0x12c6120891b0961 0x22422d5c5ab0e29 0x12cc45747158976 0x10c24b44b39122)) (q (w 0x12e456187a48087 0x126c0bd81810f06 0x1fce4e887c88fc7 0x4fc09c842d11b9) (w 0x20a60c58890901f 0x12fc0d887e30f61 0x2c00886b08f63 0x10dc54d47e3802a))) (q (q (w 0x20de28781d49067 0x19b207ec0fd03a9 0x1c4c3d6466d8946 0x17b415687b28e27) (w 0x34407845ed8be2 0x21062658a7a8f67 0x25aa08fc1f3023d 0x26dc42345458a8a)) (q (w 0x1a3416b48618bc2 0xb0407e48738fca 0xb3a07ec5e70a2a 0x161c19142cf8392) (w 0xd041ea48838bc2 0xd361a688468683 0xa922a2c7a70a89 0xd342f0426f84de)))) (q (q (q (w 0x15441248896869b 0x11a2124c4e509ce 0x19c44b744698a4a 0x90a273c2c901a2) (w 0xe141204551830a 0x19c63898958870b 0x1c8a389c053109d 0x1fe041807f041e)) (q (w 0x1d22041c0d10191 0x128c35140c98c12 0x11b62d4846c841f 0x294a351c6110e49) (w 0x165418347238b42 0x1abe0c086ae860f 0x9da392c4a51385 0x167453042778b3a))) (q (q (w 0x14600480508e93 0xaf2040c00d0101 0x139423442bd89c6 0x1fe103807e88d3) (w 0x93a091c1530245 0x169c2f6424f85ce 0xd0e508834285cf 0x202028c16b00a1)) (q (w 0xa6407e40818666 0x1304257889a81fb 0x17a42e288368bdb 0x108c39a48378bca) (w 0x170c1fb86b2912f 0x162e2c582509133 0x18ca352c42d0d49 0xb62319c2c1137a))))) (q (q (q (q (w 0x15407846718ce2 0x133429e848c9143 0xe4422d448d88c6 0x229630b8a4088b7) (w 0x1f3a454c7950f91 0x22a63ca88a9096e 0x1fce4e88a790fe5 0x21023c1c7b10f05)) (q (w 0x12523d8c4631032 0x5f40c087bd0a66 0x218c252885c9033 0x24442be84b0915b) (w 0x24443cf44b18316 0x23162e185e08f3f 0x132c28387b11609 0x23261c884568f63))) (q (q (w 0xbf44b680230765 0x6d60da8240919b 0x210e2e0884311a5 0x10dc471c07d027d) (w 0x23fe46e813891db 0x241628982f908f5 0x28ca0e2c1c50571 0xd9424c42b987f6)) (q (w 0x102c343491b94ae 0x25b2343c40f07f6 0xbfa49fc463032a 0x8d412249498692) (w 0x25e2cf80969297 0x6f24abc59104a1 0x541764969843a 0xbe44b5c3390022)))) (q (q (q (w 0xbc41d8496f85fa 0x440058649002a 0x2ad4425499d8672 0x25ba4d2c8a50c32) (w 0x102c09749a78742 0x9c415249ab87f6 0x2be17180ae854b 0x117c279837b0cb1)) (q (w 0x1dc40746598bc2 0x25d41ba8456936f 0x8417e8651133a 0xeb41d083b305f6) (w 0x25d61b9845686eb 0x8400e87b31195 0x12642a082988f67 0x11c44b7879b0356))) (q (q (w 0x3c4d9803d09c2 0x1d340b280f10d62 0xe8c2c6858914d2 0x1d3214cc6fd0742) (w 0x29a414c801d124a 0x2c405e86ee8533 0x138603b808e88e3 0x2c2203cc0790119)) (q (w 0x5419c82f105da 0x6fc1c980110016 0x186c200845f0f2e 0x1e6e4c68486811b) (w 0x2a44f5498d8316 0x9024dec4b10fca 0x1ba24c0c7e51302 0xbfc58446e98cea))))))) (q (q (q (q (q (q (w 0x1acc574858905ff 0x2f407784cd08be 0x26945a084010c32 0x243412049a5914a) (w 0x26fe01487b6921b 0x9ec14288bb0bc9 0x143c0f285649177 0x1ff4142874483cb)) (q (w 0x270e1b381e48a1f 0xb360e381c90599 0x14c6298866312e1 0x29ac27885c312dd) (w 0x211c1a883b289e3 0x232331c5c111a6 0xbd4108484782de 0x162427983b1138f))) (q (q (w 0x160c2358a668763 0x10044de84870b12 0x1792235c18b0afa 0x11ac13d82790762) (w 0x15f420084b10152 0x1c0437c86830763 0x12c6550824088d7 0x14dc32789c31289)) (q (w 0x27262158a8e9387 0xec24ebc2f11611 0x21a21d8c59f1222 0x954409459f8796) (w 0x20de301883693bf 0x27861fd840b0069 0x64c342853b03a9 0x135c28385870b8a)))) (q (q (q (w 0x2344286899c8327 0x2954434453b837e 0x1a161e581bf0fc6 0x167a4cec3cb1039) (w 0xbfa2cfc40102ea 0x13c217fc401150e 0x11c41d641938326 0xd340b7857689e3)) (q (w 0x198a4f4c4010b82 0x275a4f5c401017e 0x25bc19c800b002a 0x100456d842b0c5a) (w 0xa92316cb130a26 0xe8457288e71216 0xeaa152c40111f2 0x2ba419c801105da))) (q (q (w 0x22642c480bd0162 0x5bc359884b08be 0x14c03c49ed8802 0x5bc3cb4079866a) (w 0x9ba4fec40113f7 0xda457388c711ce 0x10d43cb845502ca 0x6a4187849893ff)) (q (w 0x211445641a98a82 0x198c077845e8a83 0x211620085c1069a 0x22b620089fb13d9) (w 0x99c4f6c25d0ff9 0x3bc2e088609413 0x21864258401134a 0x14344d2c58905fd))))) (q (q (q (q (w 0x117a506c2790bca 0x17941a682e185c2 0x2ba417080749423 0x28442c482ff0756) (w 0xb52170c401108e 0x248c10e8a118d1a 0x1da439483b106ae 0x3bc3e0850f0f16)) (q (w 0x50c0ae816d02ca 0xd5e169808d04ba 0x269250ec25d1011 0x289e200834d15d2) (w 0x2b2a514c4d51681 0xce41784a2f8802 0x218c254885c9467 0x129c3e845ed8bda))) (q (q (w 0x28e62f687d70f92 0x47413781330a89 0x47620088f91086 0xb723c2c3c90f09) (w 0x13c4b442dd8426 0x9ec279879a9087 0x17040c585e511a6 0x19b40d981768f37)) (q (w 0xac416e41778b2e 0x89e11381d485bb 0x5da336c4c310b1 0x1be42be87250a46) (w 0x1bfc37686f71256 0x25a62da8a1a82ef 0x712518ca310bc9 0x25a439241c583fe)))) (q (q (q (w 0x1bb437b88d71326 0x137c44149698dfe 0x16b423f872509e6 0x26342c48a1a9107) (w 0xd0a4c6c57d137a 0x148c230819d08da 0x103c28d8a9e8687 0x149418488e08a37)) (q (w 0xa2410a82de8613 0x1fbc25587e68513 0x1f0c235882291c3 0xe740468847122e) (w 0x200a1cec9e30b5e 0xf2c3f3446b8796 0x141c07788d0922f 0x1004046839d137b))) (q (q (w 0x16941e486c90c36 0x286e23582550f0a 0x1cca51dc3cb0f91 0x1c9e30d87270762) (w 0x8743a5827b1419 0x16bc37c8a3b0e4e 0x186c20085a513c6 0x26f4046816d0286)) (q (w 0x1e1430d8401011a 0x11ac12a8a1b0d92 0x20744f488ac8e4f 0x1e1439383b50796) (w 0x18b64fe862c8e67 0x153c3f184f31189 0x1bfc1bd8ae90dda 0x5bc4fd85af08be)))))) (q (q (q (q (q (w 0x218c3f385230b32 0x1fcc2d283cb10d2 0x153e4ce862d0802 0x153c316c3cb10b9) (w 0x153e3c287270e66 0x1e142a7861f1339 0xa6c2c488e68a9f 0x26742a787850802)) (q (w 0x9f41a188688537 0x62c4c6879b0612 0x218c3f3885b129a 0x19ac20082e30796) (w 0x1be42be87010d06 0x16bc37b88d71256 0x1fcc51d85a513c6 0xc2614d87850e4e))) (q (q (w 0xc241a1c0bf1095 0x24ea184c7850e4e 0x170447c865904f6 0x75c1a0454f843e) (w 0x1c9457a846d0842 0x21a429189691106 0x1a5446b86ed0a9e 0x16bc38086f70dfe)) (q (w 0x218c3f3821f0b32 0x173c17183cb0f92 0x119420087f30b4a 0xc2414d87850e4e) (w 0x57416d876e8683 0x27fc3cb88690286 0xe8413d82a112de 0x2fc4738ad514d2)))) (q (q (q (w 0x218c10f82d30802 0xc241a083cb0f92 0xa8614d87850e4e 0x121423680fb049d) (w 0x235c27c84f70386 0x16bc37b81771256 0x21a42cb84610a46 0x1f24431885f10b6)) (q (w 0x1c9c3f985a50796 0x1e1415086090536 0x11d42c68b0882ef 0xb6e05e883e849f) (w 0x10dc216896f049d 0x13cc1bd815d08ae 0x225c3928af50ede 0x1bdc37f88d70dda))) (q (q (w 0x93e291821f0802 0x24ac46b83b70905 0xc262b7856d0a46 0x1c94279824b0bcd) (w 0x16242c683090dd6 0x16bc2cc87e711ce 0x87c20085a5049e 0xf2c3e4886310d2)) (q (w 0x1fcc150860902ee 0x1e142d6872709be 0x2e41d641778536 0x5de0bb862c8497) (w 0x27ac1a6811d08bd 0x10042e086090cc6 0x93e2bd8992823b 0x15da14dc0df04a1))))) (q (q (q (q (w 0x187c0b788ad144e 0xc264ce82a18802 0x1a121a0c2851645 0x216a1a6c61b0b3e) (w 0x6dc42443b78796 0x10040c986a8836f 0x29a20c9c54b0d5e 0x18244ff82a512de)) (q (w 0x2c4c28a840111f2 0x25bc19c89d689ef 0xa9405880bd0022 0x23e430484f713fe) (w 0x2c4c28a85130802 0x64e30d8192854b 0x5dc27bc3cb1201 0xd34304884482ef))) (q (q (w 0x13e613d849c869b 0xf241da839d0611 0x842184c5a50f0a 0x162417a87e5166a) (w 0x15f420086fd14d2 0x2e4110874c873b 0x216c3f3839d0152 0xac416b43c98f92)) (q (w 0xc241e583c88a9f 0x16bc38086f90d06 0xc263c289e30b4a 0xd363c285eb0699) (w 0x11aa184c4f70611 0xa6a184c30904aa 0x162428d429b8356 0x124c1b684548793)))) (q (q (q (w 0x14ec2c68535071e 0x146e30d84010dfa 0xacc1e589270ce1 0x26741a689c50846) (w 0x5744ea851b0152 0x211c046814302ca 0x1e140bb89e313ce 0x984184873d0936)) (q (w 0x1e62130c3091152 0x932184c7a5096e 0xa5a126c5e708e6 0x200a14bc2ed0352) (w 0x12c57f434d84ae 0x11ce37e80f10b22 0x2f414189bf0d61 0x34423980a90162))) (q (q (w 0xaa415882b30ede 0xb7c16b88030286 0x19ac34a885f05c6 0x1f24431881d043e) (w 0x1a0c1a682a510d2 0x1fcc2d285af0e02 0x10043d887e70b32 0xf2c130878502ee)) (q (w 0x9ac3738298854b 0xa143a680b90142 0x1f9c1a6881d054a 0x9840bb85ad0f62) (w 0xa661e587850802 0x25bc17e82970499 0x16441d183a114d2 0xa6447380bf0b12)))))))) (q (q (q (q (q (q (q (w 0x98423183cb0f32 0x13dc3c2840102ee 0x9364b2888682ef 0x932130c2670ff9) (w 0xf1c401429782ee 0xa5c12e88070533 0x1f0c2508356852f 0x186c0bb87d90f9e)) (q (w 0x282441642a5908e 0x13c554434d82ee 0x1cdc0c583b1043a 0x28721d8c61b1122) (w 0x12bc1a683b106ae 0x211c046816d054a 0x1122152c61b02ee 0x16240ae82ff0656))) (q (q (w 0x2264359845508be 0x2bd217fc401144e 0x1bac0de820f063e 0x1b34495866b0afa) (w 0x148c10f86e10da2 0x20b445b88af0316 0xbfc30c88910fb2 0x5dc1da82a1023a)) (q (w 0x47614b82a51472 0x5dc08e80331139 0x20741ab84da823b 0x186425182e11682) (w 0x219442e885b0f92 0x47614b8177023a 0x474152c9370fed 0x5dc4ef811d82ee)))) (q (q (q (w 0x121a08ec11d04c6 0x53c14282df11e6 0xb5c19084c485c3 0xc7e0c584bb10e6) (w 0x2182190c7e50c5d 0x4741da86191482 0x50c46d434d852e 0x1fdc054845f1176)) (q (w 0x212c513882d0b82 0x22bc15082ff0686 0x224414b8401076a 0xa860bb834d0fb2) (w 0x5b44ef83b10fed 0x12ec423808d105a 0xa840bb87d91122 0x5dc1a68865052e))) (q (q (w 0xbfe0cc8afc8543 0xd0e0bb834d13bd 0x13c41a83750e6d 0xe7433281bd1026) (w 0x62c43284bb0802 0x2f441a881286af 0x28821abc17706ae 0xaa43bd8737136e)) (q (w 0xe140a2814d1026 0x213c3ad828511b6 0x2a405880bd0172 0x27ca1c2c18b043e) (w 0xe141ce80f10cca 0x5dc43284bb06ae 0xc7a1abc18b043e 0x1d6c3bd82850566))))) (q (q (q (q (w 0x1fdc1ab816502ba 0x22bc45b821f0686 0x187c30d8609105a 0x219444887d90542) (w 0x5dc08e8297069a 0x217c1e68880823b 0xa5e1cf80d91382 0x203414b825d1145)) (q (w 0x16ba14bc8ab10e2 0x1bec2d742a18b32 0xd0e20a8b02863f 0xd363f88749104d) (w 0x24742d784c310bd 0xefc20a8a170e32 0x1fc42cc839f0b42 0x228c06c82550fa6))) (q (q (w 0x272a1abc80d04ba 0xd5c14b43858a6a 0x87c3e0429790e2 0x1d221abc14b05be) (w 0xfac057439d89e6 0x2be17186310d42 0xec621683f508ad 0xb6e1d982db0755)) (q (w 0x115a239c4371191 0x27d2250c4371532 0x4fc1d6839b013a 0x10b41d08457027a) (w 0xbf417c84a112de 0xc8c0e382ce813b 0x230c231874909e6 0xb5c0fe868d1016)))) (q (q (q (w 0x87c40b85b70552 0xb3e3e088391012 0x2760ae809d05b5 0xb6c04e82fd0105) (w 0x7c0b8847c813b 0x3b4041808f05fa 0x53439488ed00fa 0x196c388869505be)) (q (w 0xfd41ff845312a2 0x1e4c0ae809d07ce 0x87c2ce87450f16 0x205440888391012) (w 0x26ec36f40838f82 0x240c23180bd0162 0x23a4402880b07ce 0x51449188f703fa))) (q (q (w 0x202416780830ed2 0x205c408821f1072 0x201c2ce860f0c42 0x99c3e08745102a) (w 0x98c12e85b104d2 0x1322041c9370f26 0x118c40585ed08d2 0x60c0c480ab08ee)) (q (w 0x15ec2dc8243048a 0x13cc27d857f0ae6 0x230c2ee85d71426 0x1a2c346892b1222) (w 0x6341ab821b1012 0x6440b860d1022 0x1da40a783f10b3a 0x1f044068745102a)))))) (q (q (q (q (q (w 0x16c413482e30f26 0x276041893704ba 0xc5a076c0d904a1 0x6361df83c10882) (w 0xcbc19981bf0735 0xfdc22c815f08aa 0x86e142849c837f 0x46a131c177103d)) (q (w 0xe8437e83e504e2 0x170c2f283f70b86 0x6fe0df83f708b2 0x164a084c14d0211) (w 0x942138c17f0302 0x10a40df42cf808e 0xf961b7856486af 0xfde23b81eb0645))) (q (q (w 0xc5a229c5a110f5 0xd3a234c3650022 0x4400a833905da 0xe6a262c3950ca2) (w 0x10a4262808d15d2 0x100407c84590f2e 0x177207cc16f0c3e 0x124a262c5d90ada)) (q (w 0xbb2264c53d0616 0x68226dc0e301ba 0x2c3a023c35d008e 0xa442a844f792de) (w 0x16d453283be8a37 0x1644555453b8b12 0x8ec06e80a68aa3 0xbc41de4577874e)))) (q (q (q (w 0x26242d7457b85de 0x167e2cb891d0d8a 0x17542be85731519 0x167c38685970bc6) (w 0x19d436e85048b3f 0x177651a868a8bb3 0x11e2316c2850031 0xa1c00c462f899a)) (q (w 0x13c51e81bc8ca3 0x16e415e41bd843a 0x87c0fe45bb8b76 0x15fc1ce847c83fb) (w 0xa1c12082450306 0xcac1a4802e873b 0x10fc21d812e805f 0x19660bb87e88693))) (q (q (w 0x1bdc46b83430be5 0x148440c85a10b5e 0x3b415482f3092a 0x1262179c17f02fa) (w 0x9c2331c18102fa 0x1a162e0866b873e 0x4c354c25d0dbd 0x1abe3da800f0012)) (q (w 0x1b7a359c28705ad 0x24009859905e6 0x95436f42f3801e 0x26843c182f30f0e) (w 0x1b5424a84970396 0x4c0be818102ee 0x1b7a179c00f0012 0x243dc82f304b2))))) (q (q (q (q (w 0x1b54342800f0026 0x3c00487b902ee 0x3b436f42f38026 0x5fc00980ed8552) (w 0x125e0be800f0012 0xf641ee84550f41 0x17342ab8559079a 0x1b0413888410a66)) (q (w 0x7440bd8309097a 0x3c00486b10f52 0x17ba138c5cf0026 0x16542db85a10f46) (w 0x156658186de8613 0xf34360c7a10862 0xe7c13883090d76 0x5f424a8521092e))) (q (q (w 0x3c00486b10302 0x9c63d482f30026 0x9c4179c3cb0f39 0x4c00780090d62) (w 0x2417986b084e3 0x156224bc013001e 0x4c0048563082a 0x36429d4559801e)) (q (w 0x16bc37b88d70dbe 0x292c48286a70b2e 0x16842ac87b90cd6 0x241cf818102f6) (w 0x1b020bdc00f0026 0x2aac05c801708a2 0x4c2da85c70672 0x16541cf800f0012)))) (q (q (q (w 0x10c45818a588303 0x1ee40c083cd0f42 0x5ec35d88d50d0a 0x2435a81d10396) (w 0x5fc076800f0026 0x3c004801302fa 0x5ee35c842681db 0x125c331830b01d9)) (q (w 0x3c00486b10f52 0x3b6138849b0026 0x1d8c3de82b30611 0xe7c55e83c10862) (w 0x126c00483cd0f42 0x151a0bec3b50a42 0xf041b980e5011a 0xe7c55e86fd0d0a))) (q (q (w 0x1ee40e583cd0f42 0x9c424586b102fa 0x2400986b501da 0x4c35882f3001e) (w 0x1312072c00f0012 0x1ac2076c3b307ce 0x3c00480130796 0x12441e0417d8d5e)) (q (w 0x5fe1cf80d91606 0x3b617a846701d9 0x4c004817f0dbd 0x1b54072847f001e) (w 0x39600780090026 0x3920c0c52d02f5 0x1b7a072c6af02fa 0x3c004801304ae))))))) (q (q (q (q (q (q (w 0x10c422e400981ca 0x148c048400f8c2a 0x24620183b28027 0x10a4072c3f508b1) (w 0x72e2198a0e82fb 0xc220e8c0d31251 0xeba138c4a50a46 0xbbc17683c101d2)) (q (w 0xbce00482ed85e2 0x268a19cc0a91361 0x49c23d842783d2 0x78e0f181e688cf) (w 0x28b20f3c5230b55 0xcb419882f30796 0x1aa44278009066a 0x57404043358d62))) (q (q (w 0x5bc3204081886e 0x12460a488f68917 0x6fa24bc4c1115d 0x14a4391452d8c12) (w 0xcf433941918322 0x35436a45478ad6 0x1db449645598196 0x25cc24344c5898a)) (q (w 0x25f22d5c9111186 0x230c337415182a2 0x28bc42546419222 0xe1618583848cc7) (w 0x19ae26a850908e9 0x1aca337c43d1601 0x8c1d74673843e 0x262011c39f004e)))) (q (q (q (w 0xffc23440279492 0x1a1622c845d07ea 0x25ba353c3cd10d1 0x1f141e083d706da) (w 0xdcc1de46a9873e 0x10c52643738926 0x124e18589948087 0x1b8a357c4610e15)) (q (w 0xe8c05a46b187fe 0x1ace10f874a816b 0x48609088eb0249 0x1ad6146814d05bd) (w 0x2c02357c18b0d5d 0x188422a46b98852 0x118c31746bb871e 0x1b0621e896e8c5f))) (q (q (w 0xeb2366c0b90ebd 0x2e404846d187fa 0x1b760a48aae8123 0x1312370c6111429) (w 0xd2c09746e793b6 0x1f7a1b3c3d706ce 0xbe455c46fb84ba 0x3ac1b283c28e17)) (q (w 0x1c8e217879708aa 0x124234fc16d0d3d 0x33437a4491843a 0x2464128472581ae) (w 0x121424181990602 0x1c9e06c87de8907 0x26b436986e3025d 0xc44542473386ae))))) (q (q (q (q (w 0x130410c85548ec7 0x164c1f185cc8433 0x245c3f443e384ea 0x5260a485848b9b) (w 0x1fac2c2c3cd0fcd 0x1e6608688fa8f07 0x27c1df83dd0b25 0x28c2c9409f8136)) (q (w 0xeb41d783d90d52 0x27e231839f013e 0x28e4b785090b7d 0x1bd404f8385025e) (w 0x1efc3fa818f127e 0x238426184bd08c6 0x279c24d87870fce 0xebe003809e831f))) (q (q (w 0x1bd418887250781 0x164e1e687ea87b3 0xc5a2dfc4290f05 0x1aa61a48a5f15e2) (w 0xf12183c31f060d 0x11c18a43c581c2 0x2c0c3ef435d86ba 0x1f9c1e587e90f0f)) (q (w 0x231c361436786ce 0xd9e1b382a48f37 0xda61b483650f35 0xa8a3d2c0d31601) (w 0x174a3d4c3330852 0x174e291892b11ae 0x8062ca85a10401 0x1cca359c6b3121d)))) (q (q (q (w 0x1bec3fb865902ba 0xd2454747b18ff2 0x5ce0b987a68693 0x5ca3bbc60b0eed) (w 0xcac17241738c16 0x14dc21f8a0a85cb 0xe1626583848f4f 0x1fda270c05309c1)) (q (w 0x17a23dcc6fb0b0a 0x4bc0a1850d09f2 0xd5c39987670fc2 0x13bc3d880f90da6) (w 0x1f9c25b87b90fd6 0x1fdc4f186590fda 0x13e62a585cf0df6 0x1fec369c60714a9))) (q (q (w 0xd24354473389f2 0x1fdc32c8733025e 0x1fec30385c10df6 0x7bc035434989f2) (w 0x11741b3845880d7 0x13e605e89ae86cf 0x261a32cc2b30ac5 0x7639280e7003a)) (q (w 0x261c55583d712d5 0xf437a80b11206 0x24e427c83c11546 0x1e0a00ec01d073e) (w 0x39e393839f1382 0x278c1d585bf12dd 0xe7c2ca87f91356 0xe7c55143d78f0e)))))) (q (q (q (q (q (w 0xd221ebc72707ae 0xd222dfc40b133e 0x152c277840114d6 0x2e449243498fd6) (w 0x170c2c2834889df 0x4be1cf85bf025e 0xd2620a818f0cb1 0x1fea2dfc2570fc1)) (q (w 0x23ec48443498692 0xfc410046598e86 0xd243b38659051a 0x1fe42df818f003a) (w 0x1c9c1cf8aa3025e 0x39c3fd87df1606 0x276c0a2849c8693 0x23d427787670e86))) (q (q (w 0x1fe42df83490fd6 0xe7c3ef8aa3025e 0x1fec0c78727003a 0x1aca097c3d701ce) (w 0x13bc3a189db028a 0x16840c78727003a 0x1fec09787f507ae 0x106c2b1401d81ce)) (q (w 0x63c159801d0fd6 0xd9a00ec0e70ff6 0x16143f5843302ba 0xb4c314801d0ece) (w 0x173c09780e70b5a 0x742df87de803b 0x1f8407c8592803b 0xd2600e87f90fce)))) (q (q (q (w 0x235c2e98a250e69 0x1d9c3f782b315c2 0x1bf40588ab307b2 0xd242c287eb06be) (w 0x4bc3fa801d0ff2 0x39c3fd85a107ae 0xa940c78727073e 0x39e4a383ac803b)) (q (w 0x2b0449c809b05dd 0x189c358412f957a 0xa961fe8636831f 0x1202177c3fd0e05) (w 0x171c52743498b2a 0x1934106894486cf 0x240a106c5c10bfe 0x4be1cf8a87025e))) (q (q (w 0x8320b3c16708ad 0x230c2f143d78c0e 0x3dc0e143d98afa 0xd1433b40f78e6a) (w 0x17542eb84210ad6 0x1c442368a530bde 0x16a433c868311ae 0x15fc28d44218b6e)) (q (w 0x1c04341859d12c2 0x114a236c6f91186 0x5dc4334453920e 0xc541b68a468903) (w 0xe961d2894e862b 0x17d22b5c40b0bcd 0x25bc23a45858846 0x1f6424b88648b27))))) (q (q (q (q (w 0x145c2c944978fe6 0x16fe1e588668a2f 0x178e0d5830f1539 0x25bc2c98ac70c5d) (w 0x250a2f3c4cd08c6 0x7ec2a6836107a6 0x168416b89d30bde 0x1bdc46b87010d2a)) (q (w 0x1d241a285cf1402 0x165414389510b6e 0xcc20fdc6f91186 0x19821e9c0b1017a) (w 0x167a2a6c3f507fe 0x87435a459f850e 0x18be0ae83b08beb 0xa2c16b81d90ba9))) (q (q (w 0xfd41ff880083b3 0x114e2d684528517 0x93231bc40113c1 0x3642ac424d8f0a) (w 0x14b6215852c8ab3 0x142326c43d0f49 0x57c47640518392 0x19e630c8a2e8cb3)) (q (w 0x198a007c16f001d 0x10fc1b446638c32 0xa961d082a486d3 0x270a30ec61d106d) (w 0x138c2ec46078c0e 0x146e2ce851a8bb3 0x79a1b9c30b06e5 0x9c22941e7894e)))) (q (q (q (w 0x1aa621f879a804f 0x18ca272c4e50dd1 0xd44017415582aa 0x18ce2ce8640805f) (w 0x174a251c4a30d5d 0x37c4db45d38b4e 0x16ae2cd85aa81bf 0x1eca1e7caa3079d)) (q (w 0x12ac4054025804a 0x7a409244ab9006 0x4820f4c3b90242 0x482093c171024e) (w 0x138c1a6417180d2 0x18442e389c8869b 0x40611d81008773 0x125229cc2c30a71))) (q (q (w 0x80e2c3895d0406 0x24ca24ac00b0669 0x35c37746418c22 0x10c455f46af819a) (w 0xfd41ff87e28d67 0x9e630d82788d6b 0x2ada374c0b315c5 0x2b5c57d46ef89aa)) (q (w 0x94237ac5890656 0xacc2c2470381c6 0x39621680e48b0b 0x179a0d3c4bb034d) (w 0x1c962668463119a 0x2852393c2fd130d 0xfd447346138c26 0xe9c4e047338742)))))))))) (q (q (q (q (q (w 0x11843634743819a 0x173224fc597093e 0x674242401d803a 0xbec1d944858a4e) (w 0x89e116822685f7 0x2932116c4d51489 0x18433d4315862a 0x149e1f3820080c3)) (q (w 0x7637d801d0fed 0x86205bc0b71141 0x2a4323421989fa 0x7ce0f989b88b9b) (w 0xd9a0b3c40302cd 0xdc426343678666 0x131e21a89a886e3 0x7233dc42b037d))) (q (q (w 0x16c0f0425f84be 0x13fc0ed8187042e 0x10d4516405b8afa 0x171c2ff41878856) (w 0x78630d892e83b7 0x1b6a10bc3fd12f5 0x17bc1b087c70d12 0x5dc42b44ff917e)) (q (w 0x1b1e21f89f08bdf 0x20c440f8b0d1041 0x16842d283cd0ffa 0x1be437dc4bd0b5e) (w 0x1d9e40e882f0b2a 0xcd2356c6ad1325 0xe7c37e835f0162 0x208c27a82108f07)))) (q (q (q (w 0x1f0c1d9870b05ea 0x8461ff82590162 0x84419680bd05f5 0x20945248783105e) (w 0x1bdc49588d70d5a 0x239c00e85990df6 0x20c44fb85a107fe 0x1ae455184150602)) (q (w 0x36458183c11616 0x207c1cf84bd0f1e 0x8461e688210796 0x292217dc3ff05f5) (w 0x8443fe432d81ae 0x166400e42118afa 0x1be43b386fb1652 0xf2c410881f0422))) (q (q (w 0x2cc19a4211879a 0x5a455840b38182 0x17444e383b28183 0x10ec580416987ce) (w 0x7237dc4130ba3 0x37419a425384a6 0xc7c1a440dd81c6 0xc7e1aa851e81c7)) (q (w 0xd262cc829301c5 0x147e2d285a310dd 0x1f1a0eec1dd0481 0x21b23b3c2b5056e) (w 0xd54392478782ee 0xc8c28e832b065e 0x11dc0f8811e86ab 0x145c32d411f9182))))) (q (q (q (q (w 0x8f400683148a2f 0x72428b83a10ec2 0xd542fc85f708c6 0x9a455a862b091a) (w 0x99c2668463091e 0xbbc2c9400d900e 0xfc40a887450a7e 0x90431986950152)) (q (w 0x1da438f87170842 0x194433481d70306 0x205c1fb832308ee 0x3430685570a6a) (w 0x148413387fd050e 0x13342318807091e 0x1f0455a880d0ffe 0x742ce880504d2))) (q (q (w 0x7a423b400d902a 0x59420180b9024e 0x188431287fd0106 0x1334231800d0896) (w 0x24da006c269156a 0x2922006c00d047e 0x179a021c3110086 0x27c32d896f016a)) (q (w 0x10c1b9878b0dbe 0x118c2668269073e 0x27c011896c813f 0x34011c4cd08c6) (w 0x8c14c8804801b 0x2ad40068619100e 0x8e022813e801b 0xd5a006c25d0019)))) (q (w 0x15fc3a4409f8c32 0x7a621581da816b 0xfb43cf80a902d1 0x20520b4c18b0afa) (w 0x20443fe8839023a 0x3440482690f82 0x47b 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,419247152002633912475140212974032112369668),(1,2150098845719447346883892655210500),(4,163),(5,119860593524869),(6,16711999717),(7,1148541614467711169),(8,119860593524871),(9,38387564200849226951163935),(10,119860593524883),(11,702641815212294172),(12,4685909879624235917343),(13,1044961022799061125),(14,1474612),(17,67102725648525156399825031),(18,544759511011577729990475792517),(19,9371891827838632796279),(21,886400735277397600362601693191),(22,14765711381),(23,628946386297930151885222052014),(24,1724914395572043808),(25,16711991398),(26,1008926177124515936),(27,130868802688602808906743815),(33,574474002033395903085571014791),(35,1148550411634647175),(36,59847953106111429574983815),(40,869289845570257029),(45,69288544868722721246115820953237954577),(48,72845455256526777952116878),(49,66498484090639526938181777),(52,108313439240333),(53,918838238302544004),(58,1153060606586691772),(60,4442283510990026350577335271522436),(61,72845455265533977341075596),(63,8523413693229088104591),(64,1013423726283423879),(65,9482761497892474323009),(70,139104395993248),(72,15101100189),(75,11363649242107862130708),(76,139653412757623),(78,9482761497892609032257),(79,1139547610023682263),(80,125908846616709),(81,8892371100950639263949),(82,116010960257179),(87,2535563671855190644012429787316228),(89,10537312390),(90,14020088505350670950451),(91,720662262109577349),(96,1153045214564720797),(97,896315842521899142),(100,1148557009375469775),(103,277331515939669825596911108140),(109,100615985537171),(110,118209782145156),(111,4564012633351515192303627992703111),(113,314474553374993101358751350844),(114,1153045214363123871),(115,76775054691292153923223700),(118,114853413662641073013882917),(122,2150128559605231334346751075393563),(123,314470925933374897526839713823),(124,139103322169537),(125,14093884494345342033979),(126,5132068668962635871980456785469597),(128,8080498149338322731155),(132,299617156655956188533417549841),(141,837758051981418645),(142,139103523110999),(143,574473397570296917097165570196),(144,5111711971772587458231506138464396),(145,549711874340248885204465402004),(147,5111761502976050173715964948095124),(151,122060556394658),(153,864795044384989340),(160,139650191532151),(164,314473344264642967556124303377),(168,11806353092076122742801),(170,549700692145365843257385468049),(179,1013431975908974737),(180,1032479775680835256239520129065),(184,41875144485144063923347094947568451728),(185,9408979014205570556066),(186,1148550411231920335),(187,16979533911),(188,13245334269153927553118),(189,2150173131189928875084353894891550),(190,1153045214363574432),(191,126458267099270),(192,172881887584468717800025651669693069017118),(195,9408852910117939150934),(198,8486470663285670854790),(199,1085491219013312672),(200,7748791630851859145610763730280496),(201,1139543212245655721),(203,810742502202318980),(208,1148550411634647206),(209,32040297616812779986280454),(210,108203399286036679835312166),(211,89464237222577361335427080),(212,1040455772629491847),(214,819750800968704134),(215,1035923583082487942),(218,93089501958333012635713545),(219,13208949690512576405571),(220,6004063715210746853849494853025800),(222,2109551357672841624852033526038545),(223,1153060607929073883),(224,1071984270166999175),(225,13208440776058035019846),(226,38085258972461381533925406),(229,123709488029855),(230,1148557008301383839),(231,9408924972110761615519),(232,123709488152735),(233,7748506937589557275769059312255070),(234,102266259734690),(236,940931148534693700615275003949),(237,1153061707239350462),(238,11363685274753373151252),(239,111225344855152482161532945),(240,9335137992517187403981),(241,1031448572636569773),(242,77380587593335930254500013),(243,108203546837467422681391177),(244,1153061707440677054),(249,130302598029444),(251,13577312602188096593959),(253,7646782895130054670844387771531317),(254,314474553079777614144354091049),(256,4686036011203080978492),(257,631425288912419899384035377314),(260,9445872500153832145056),(261,122060220211335),(262,9445881522747390787746),(263,13134545706772720951337),(264,864757656492515392),(267,8080520668986331078804),(268,111225787599515054718165033),(269,2576165636215955190222519139557405),(272,93091014645392451370721300),(274,869296994543485073),(275,1085469776657268881),(278,140204444623077),(284,14429691997),(286,75264487748603125963612213),(288,1387141674136010772),(291,299617157098853683939135225864),(292,569488085552399661013181997104),(293,14765670557),(294,16644833367),(295,14093884491596093481054),(297,12953509940),(301,16912916604),(303,1581108),(304,16711598144),(305,1139528366354800704),(306,1581096),(310,130870721258093759498174490),(311,7084410015749225414812),(312,4686036011203685048382),(314,124258908332187),(315,14020088513050473570349),(316,1139543212715417788),(319,11806488233050628382752),(321,11363487112520941248532),(324,11806208965891655467037),(325,1117016417478754424),(327,11363433064927097757716),(331,876630),(333,8523251546600273862791),(334,111225787599526599590420497),(336,1693419988264484917),(337,126458737123534),(338,1126021967331451037),(348,1139547059999326328),(349,1148524020670759074),(350,309519165997544756919495245870),(352,860288145685758111),(353,1148522920622260386),(357,9408965504507206557855),(358,864796144030818462),(359,7342659925882862485639),(365,8560320695475333660840),(366,11806488200064071442464),(368,250093206785087918140614320157),(369,67),(370,1144037465621373086),(371,63473212966837899587181743815665393708),(372,126458266828947),(373,14020097521897922011165),(374,968362990125498500),(375,8080394567646874599564),(376,950348591616016516),(377,118207298977924),(379,14093884494344268242975),(381,123708816654469),(383,824256598410518567),(387,314474553374993101358751350876),(388,4686036011203483729982),(390,123709488226439),(393,126458200178887),(395,126457663250566),(396,126458200121478),(399,1135037413527888044),(400,2109620683221846651329439890481184),(404,15053020595190753755202),(406,127008023134343),(408,932334193106534532),(410,9798992004),(411,89464532510089730620424200),(412,13154099221),(414,14093884491595489198127),(415,933444573054567718107344601165),(416,11806208975238309601309),(417,14429904991),(420,314474553374993096960435986461),(422,14020390286112150470763),(423,139103322169540),(427,1153060607929049303),(430,9408924972111030304974),(431,139103322169477),(435,9445881515601102094555),(436,1153061706769506511),(440,15436669071),(442,8302025713058183258245),(443,631424986090556572836222460054),(447,118211594215559),(448,11363757363134139375652),(450,1085494519158989007),(451,2150190453584401461496005454520324),(462,63144577356414825140697486813760495636),(466,1139534965237276850),(468,9408663734191356371094),(471,8523427206779433664659),(472,1013430326641557663),(475,125352446558295),(476,1148550411634614491),(482,8191322758108935544991),(484,626470203840244957347201654932),(487,8486470663285737963668),(489,113810326331526),(490,307042076661112988414421516332),(491,9408979020803647176866),(492,126035128867289459990233148),(493,14698111124),(496,9445881516150320914622),(497,9372081020809457844379),(498,77380144848943670346965168),(508,9150598491985956544632),(514,9335169517714511872120),(520,1153054010859307153),(521,9298167939327006572692),(523,126457663250599),(531,8117346605888185802900),(545,1004420922859913246),(552,37783433390982034291671069),(553,139652339015799),(557,77379554490089513927573649),(563,567044850418962585529831628948),(564,1035947775090065607),(565,12214804567),(566,113945870693639722681868329),(567,299617156655956188533887336477),(568,123155302629472),(569,8302025738897511932049),(576,68177841807432),(577,59487313999912299240833095701996822626),(578,886400735609443500039457857577),(579,11363649245956354228265),(581,1148541614937571521),(584,38388006850631808145678353),(585,1040455223410835663),(586,981897982155833478),(587,136355549347945),(590,314473344264642967556929617951),(591,4464643549974282149956),(592,68010194853064910488985750),(593,31133566403653505653219348),(597,126456051998825),(598,126451958226985),(600,1607818055877165076),(601,9150666049822886010953),(610,309519165960660268824102510624),(611,9445881516150522241184),(612,9408884439714182652111),(621,7932987261437885997188),(622,1117020816129425449),(624,7674566198024459092103),(626,33854018585804027250196524),(627,631424986754742959874925396127),(629,1157565308946088000),(630,74962293160180313788874872),(631,123705595445384),(632,1008927276904005728),(635,8449622215535994978509),(636,14093983877),(639,285857938298936282707408083334315654616395251412582444),(640,13429734148748914294828),(641,14093884498193834369118),(642,13429788191944442740780),(647,864791194482745397),(653,11363757328498919055401),(655,126458199482487),(659,8154032906459895627836),(662,140204712927451),(664,255046176679795866753950859272),(668,77380661380303427321823394),(669,115461677007078480159907902),(672,131956831363177),(674,77380661434356521609183406),(675,8195039304452853096163089016373292),(676,1144045712428351662),(678,1013431426019033128),(679,11806488200064943915055),(680,13758783636),(684,100615448461398),(688,139103322169492),(689,4686036011203080994878),(693,1139548160517578940),(696,9445872508951536042172),(699,968374535534575763),(701,8191322731717166416004),(702,3416421),(706,38387453448309597328900127),(709,1130507972356915350),(719,309521583812353561069726736437),(725,126035128835757662777286697),(733,37783470270965980770877486),(734,2576128491667288936085707345477676),(735,138546787590231),(742,1026940575902449685),(744,140202431144086),(745,124826276857169123924820030),(748,37480722248663321169739820),(750,11843381719552337100862),(751,2039848),(753,9408879933364500881543),(758,131956831232041),(759,139102583201864),(761,1720444884026638398),(762,11806479192864413949969),(769,1139516821281816738),(771,77078356138415229255475362),(777,77077913376038258994585776),(782,9335137989766461898914),(790,4685909879623765975069),(791,123709756670111),(792,1787965337157812228),(794,129659876868988179732037639),(795,139103053660256),(796,89464348029142593159110694),(797,126035128903311657187844116),(798,3514653),(799,11843318661460032880688),(800,1148550411231821983),(801,1751958533056086060),(802,126035017979635242799349786),(803,1026940575902449812),(804,1026940575633998021),(805,3481873),(806,14698602655),(807,77380661434355418943291554),(808,4686035998006323879967),(809,3416349),(810,139647976980532),(811,3383583),(812,8301967182756440096913),(813,119860593524918),(814,1643869942170574854),(815,1035947774888738918),(816,981897982156013608),(817,1139547611030364308),(819,3449129),(821,9187564042126802657476),(822,1008872844031688745),(823,120410952949910),(824,2576153250165031468994611160285204),(825,96718677764131257546350633),(826,1842030525603495980),(827,14942340130748496445506),(828,1139547610292166804),(829,1153061709319774427),(830,309521886338902304169849667620),(831,314474553264218049226603929629),(832,15790975927630359339028),(833,3547445),(834,9445768917363543564448),(835,139103053660188),(836,115457101795695841719599151),(842,3547457),(843,945882908765622199109221318703),(844,1148557009912299708),(845,3449161),(846,9150598490336890331256),(847,1153054010859290769),(848,14610298737421724516418),(849,1148550411231879313),(850,9150598493085333971064),(851,139646433435745),(852,9445881514500583710918),(853,3449175),(854,7748766872050815147554488925798470),(855,1008924524165496928),(856,1153054010859167904),(857,1148541614467727495),(858,123709890871368),(859,9408956494009484279928),(860,123709756727446),(861,9187564039927511089359),(862,14056855885013754445856),(863,3514721),(864,8449613206687204286623),(865,1148536116574019782),(866,3449189),(867,9408956492909435781240),(868,126455112474729),(869,14020088513050473963580),(870,139647976980508),(871,3449191),(872,120410617389204),(873,140204713058509),(874,963850593599782998),(876,1148557009174143198),(877,2271899778577775274351287710793772),(878,11806208975237504294929),(880,77077913376038260135559344),(881,9445818456959310471328),(882,15348154995619142377510),(883,3651220003732659028513435479777312),(884,14765236371),(886,3481969),(887,136905372770529),(888,126456051982423),(889,140204713124072),(890,1130529965207118029),(893,631425590627289396237514752148),(894,139103322128532),(897,7932955736241568268423),(898,93393799678285097522987044),(900,125908846542981),(901,125909182554260),(905,9150242665829321703544),(906,9150611947252722769961),(910,14130642861308592652320),(912,279807093712908628154984661040),(913,1153045214430683343),(915,125908510998661),(917,9408979012004332454045),(921,15101288629),(922,115457101755155197461012511),(926,131956697145449),(927,940903648091924295048869347388),(929,140202833797267),(931,7084252354570109820981),(932,14020088513050138124341),(933,299617157098853693286259228704),(939,1121524412534620260),(945,127008022913159),(947,2576128490155799620174094440693791),(950,3121473),(955,77078356178959722744389794),(960,63145550647122476797166260155119534116),(961,139103322169478),(962,15033376855),(963,1139536064412590180),(964,123159664599136),(966,14362288225),(968,7221300425026880611667086758289449),(969,1134992872366907445),(970,125352446599209),(971,1153045214430617760),(972,10537312308),(977,1724945185656176744),(979,1148557009375387855),(980,126458938482903),(981,419247152002633912475140212972383449022470),(982,1720444882952634419),(983,139104932995304),(987,419247152002633912475140212974033521770502),(989,2150190453584585897409895756611588),(994,8523395679379461947524),(1002,589388335463103144206827516688267554750470),(1017,131952670613609),(1024,1117012568181407864),(1031,4564012633351515192303627992744078),(1037,887309742778802308),(1044,9150611947249232846885),(1049,77379554422519023688474774),(1050,1116993323036344440),(1052,4612194980714980483113),(1054,77380144857964065217847501),(1056,1085497268072390820),(1057,89464347903048400192700433),(1059,139104395993281),(1061,9445872508401713160340),(1063,1116972980930379896),(1066,299617157098853693286393544736),(1099,115457101755155196991250463),(1106,139104932995303),(1108,125355600846953),(1118,626473226892776309469433274421),(1119,14093884498194169839678),(1121,3416445),(1125,544759509646406076895413289100),(1127,16846127252),(1128,1153060608667254932),(1129,1153061709319864540),(1130,17114521759),(1131,3383679),(1132,314474553190408551085539557407),(1133,279804976653788186213557207060),(1134,981885336094474395),(1135,1148557009912430812),(1137,67103020796430335752716433),(1138,1148557007965921468),(1139,14765670581),(1140,314474553190408538990710325280),(1143,9445881521099398504638),(1144,524328),(1146,123709488251039),(1150,14362001448),(1151,4422035766125953499335997233741966),(1153,14765711508),(1155,139654620700759),(1157,16980263069),(1158,1337602078234935316),(1159,426024),(1160,3416373),(1161,1384568),(1162,287221736372624968617094840352),(1165,628946084029563747881694118054),(1167,92368977051688),(1168,86441664369572614550798343),(1169,1144014365272825887),(1173,3383655),(1174,11806425149670160670752),(1176,140204712927420),(1178,1153045214363123867),(1179,2039860),(1180,14899929238),(1182,16711860310),(1184,2039880),(1186,1153061709319880926),(1187,9371954918371362455710),(1188,125358352932996),(1189,11363716799951167463444),(1192,14020097521899197399100),(1193,1080989267109322861),(1194,16913473660),(1195,950363987262095510),(1196,287221736446443471758726266900),(1197,9445818464106941382829),(1199,37783433354935644281241632),(1201,1080989263283986504),(1203,262463237744553761983627837444),(1205,981897982156251268),(1206,1044961022799282309),(1207,125908712800453),(1208,89464237222577360865640456),(1210,8818557098109563429024),(1211,137454121574547),(1212,11363748355934951743508),(1215,17047691390),(1216,8458527442281703817503829112725540),(1217,8302025743298712887456),(1218,16711942240),(1219,14430011540),(1221,14093884498192089227295),(1223,1080989267109290089),(1224,9445818464106941358256),(1225,14093884496544566927454),(1227,118210789040275),(1228,14430027926),(1229,74961592138865116760277112),(1234,1139548709736685772),(1235,125908243038405),(1236,9445818456959444705440),(1238,9445818456958974943392),(1241,1044962122310688903),(1242,14430011573),(1254,14093884498194169970750),(1255,1135007172125007933),(1256,131949516365865),(1257,14093884496545103724606),(1260,125356540371049),(1262,9445818456959444811983),(1266,633901773896658357116427010258),(1270,16711680064),(1271,1117018059497611305),(1276,886403455877045606638934573126),(1278,1153060607928950977),(1280,1711506404651393084),(1281,14020097521898996146236),(1282,14765670421),(1283,14020088509750529458235),(1284,2039872),(1288,15347983837391013412896),(1292,120960709066900),(1294,16711975012),(1295,11806479192865621934111),(1297,7932955736241568268447),(1298,118207567093831),(1299,9445872508401713160401),(1300,1139547611097506017),(1301,1148557009375428796),(1302,981902380337037398),(1304,1153060607593316540),(1305,65894242622850078675615876),(1307,125358419640452),(1309,92367097618472),(1311,14429167637),(1313,140204444623079),(1314,140204444623080),(1316,1040449725516660871),(1319,77380661420845722727334094),(1325,130307430326404),(1326,9150566960191495512184),(1329,131407076188294),(1331,9335178533710866424028),(1332,139103322013844),(1333,9445872513900143747292),(1335,122060220809399),(1336,1035946125889290374),(1338,14093884491596093440062),(1345,14765711556),(1346,118210789040263),(1347,14765670533),(1349,716158662347915399),(1350,1873563973359403112),(1351,9445881521099398504670),(1352,1013431976714305617),(1353,9445881514501254799550),(1354,9445881516150522241214),(1361,118211594543254),(1363,139102650998932),(1365,14094540948),(1366,1148544913002610895),(1369,15101255839),(1371,136905372795105),(1373,123709487816852),(1374,14899929286),(1375,122060220809351),(1376,14899929223),(1380,1121528264248836324),(1383,93091568047714663261249556),(1384,16980304029),(1385,93091900318791571029073940),(1387,138003609215111),(1390,15101214877),(1391,14765711541),(1394,9408852908469007302810),(1396,140754468610253),(1397,1153045214564843713),(1399,111225344864159680946511889),(1401,122060220711095),(1402,111225344864159681416273961),(1404,14765711517),(1405,8486502191235264528518),(1406,824256599484973119),(1409,14899929271),(1411,1148557009375502556),(1413,140202833797270),(1416,1148557009039925468),(1417,140204713017569),(1422,2535600817613557656686692804059165),(1428,139103322169525),(1438,123709488013469),(1440,139104932921569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742596,get4 s2742596 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742596 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19345538aa30cb5 0x236c3b480a901a6 0x201c40b814f0c5a 0x1d141cf8b410de6) (w 0x20e440a8ad10a1e 0x3440487c10ffa 0xe942e6429984ce 0xb840a7823311b6)) (q (w 0x2a8c2448783100e 0xe7c10f83c11492 0x2054568850f0e8a 0x202440887fd1072) (w 0x14f418586a885c3 0x641fd8649102e 0x240c5538987100e 0x34c07487830ed2))) (q (q (w 0xa642d882e101ae 0x8f44028ad10a1e 0x99c3fe8839102a 0x20440068809126e) (w 0xbb2074c2690f82 0x8f61cf8a370162 0x260205ac0b50489 0x16aa134c18b1222)) (q (w 0x21e214cc26907ce 0x1e02170c81f1072 0x13d42cd857d1186 0x3a612e80e885db) (w 0x3a42688ab71309 0x8f218ac3c70623 0x29245518647017a 0x19443b480d30c9a)))) (q (q (q (w 0x290c31188170ffa 0xc54402839f0b66 0xc4407484d1001a 0x3640189370f16) (w 0x3a400688a51029 0x14c178400d84ba 0x8f607880b701d3 0xcd2188c4930c8d)) (q (w 0x14f4549431581ae 0xd5605c8a8a8647 0x117a1b9c0ef0cc5 0xdcc1d2c401144e) (w 0xc5618a87c486e7 0xc5618a80cd0f89 0xbb21e0c3a10da1 0x230c27a83d901da))) (q (q (w 0xbb60ac84e081db 0x83205fc0bf0039 0x2c51943d98c0a 0x5400884948017) (w 0x2e008800a802b 0xfb61fd840b0029 0x1ba21fbc5b712bd 0x3643e044218806)) (q (w 0x343428abc8913 0x342158366891b 0x123e4b78a8286cf 0xdbc4a2449587da) (w 0x1f22266c43f0d86 0x11141bb44d1879a 0x1b241c288a886ef 0x10c48f83ac888b))))) (q (q (q (q (w 0x22a424984630a9a 0x10e1cf849b0d92 0x72270c54d0759 0x10bc35d4517967a) (w 0x14d612e87c08a3b 0x18ea0f0c39303c1 0x10ec151453f8b3a 0x29bc3e042a38666)) (q (w 0x53c2bf89588a9b 0x11462ce828508a2 0xbea13cc50d04f1 0x18541b442fb817a) (w 0x6ac24c4557801e 0x2ee05d801c8b27 0x9aa12ac2550039 0x8fc0cb426b847e))) (q (q (w 0xa9e11f82a6832f 0x722e6c8e70039 0x2ca400e45e7936a 0x17e656f801c8bef) (w 0x4ca061c0c30039 0x8fc1374133847e 0xb6e11f82da84df 0x1b9a090c23f0241)) (q (w 0x8fc1a64623847e 0x5c611f8170869b 0x72093c23f024d 0x96c00e423f8e66) (w 0x96e25e8856803b 0x1896212841f0ecd 0x1bb437b88d70321 0x103400a41918dfe)))) (q (q (q (w 0x2e41e043fd87fa 0x18ce12b88048c57 0x187c10487970029 0x246c4ba84988413) (w 0x16340d481ab061e 0x86e2cc821a8353 0x1f6224cc28d0989 0x14fc34644c5925a)) (q (w 0xa2c247463b925a 0x179a324c32f0656 0x1924443867f12de 0x280c448832f0656) (w 0x179e45f87171186 0x15ea0d2c5730349 0xd7c37e809b157e 0x26e5858431073e))) (q (q (w 0xbae1f886bd05d5 0xc3e18785931025 0xf4c19883a30df9 0x2f4384430f861e) (w 0x244446180b48663 0x14fc37c40b58b3a 0xfac0c0457b8b5e 0x60610083090ac6)) (q (w 0xa340c083f30401 0x21e40e588148303 0x98a184c8890efa 0x164e12b876b0396) (w 0xd5c3cb807512d5 0xd7c0b086030c3e 0x1e2c3fe834f0802 0x5862c988050ed2)))))) (q (q (q (q (q (w 0x22140e984bd0f45 0x105430e83ab06a2 0x19bc1df8637006a 0xe7c30185a11546) (w 0x216407082530b32 0x20843b988070f42 0x386184816110d6 0x3840bb88670796)) (q (w 0x7d415882b703fe 0x2a8c35c896e81c3 0xcda0b0c39f069e 0xd2c24541d3830a) (w 0x117a0fac431001e 0x14020ffc9ad080a 0x16742eb8749068a 0x60c39f4253850e))) (q (q (w 0xc262918af4856f 0x207a19bc93d10ed 0x15fc2ea434b84ae 0x1d14149881486a3) (w 0x101612b8812877f 0x6242c184850001 0x61208245030a 0x61614983f10a7d)) (q (w 0x2e1d183a10015 0x18ea022c045059d 0x44c04542cf850e 0x12164b789488227) (w 0x122e4d686b10cc1 0x22a422280a30cc1 0x17dc00e44458d92 0x2c2a25ec5990b2a)))) (q (q (q (w 0x122a244c7dd0912 0x2c0c0b786270852 0x158c15987c10f86 0x50c10d87c28917) (w 0x14062fb808d01f2 0x1f6c24584150a99 0xe7c3a084890a02 0x122e1cf8adc8913)) (q (w 0x23d43b244898912 0x1382244c39f0912 0x1ab43e88763123e 0x16bc37b892b11ae) (w 0x26643ee83010b42 0x36420a8431085e 0x12f41cf87c11606 0x1ae2244c4890fae))) (q (q (w 0x1fcc021844501b2 0x57c22b40438912 0x12263088a94888b 0x1f2a25ec00b0759) (w 0x1f32021c0431476 0x18a021c04309a2 0x16645674063881a 0x138638e873489a3)) (q (w 0x123224ac4cd0929 0x10c43078b0b01d6 0x10c29a87d8891b 0x262c15980308087) (w 0x9f613e894a8063 0x11a219ec2b10679 0x16241de84550dea 0x33c1b080fa88d3))))) (q (q (q (q (w 0x109419440fb8db6 0x343d44329883e 0x107e21b845a86c3 0x197a212c61f13f9) (w 0x200222dc801001a 0x170c10445018852 0x10040b7861f0bca 0x1bf405880788413)) (q (w 0x1ac00a800b044a 0x117c1988ae90736 0xa5414f8603074a 0x240b784010412) (w 0x1ae30f8425108e 0x23203cc5130029 0x2341e4420982ba 0x59420480b9075a))) (q (q (w 0x179403a89a4844b 0x1d6a03ac4011462 0x9ec4168285044a 0xa14112874e852b) (w 0x186414a83cb04c6 0x832112c27b00ea 0x182458985130d6e 0x244c08e420d8802)) (q (w 0x100430d88d10a0e 0x93404680ef049a 0xa5612c881284c7 0x22c14183470bb1) (w 0x192c39082f7067a 0xe3402788d71222 0x1a3434882b30846 0x13143bd87370d16)))) (q (q (q (w 0x87c0a1815d02da 0x1974282429f8086 0x15540fb805d0a46 0xa0c0dd808b15de) (w 0x2444333864b0dda 0x1314346868f0d22 0xa140a6838d009e 0x17c202ec043043e)) (q (w 0xf542b682ad083a 0x14ac29487ab0bb2 0x87c14285550aa6 0x1a44376868b11ae) (w 0x7de34689110506 0x68c2b682ad0be1 0x105419e86ad0f56 0xc6c19284570376))) (q (q (w 0x24ac10f828506f6 0x1a3c333868b11ae 0x68e34689110506 0x7dc1a283470231) (w 0x194c37681a30aaa 0x2134262868d0d22 0xa7c021821f1146 0x4ea18dc24d050a)) (q (w 0xd1c352811701e6 0x15540fb833b068a 0x1a440d186530dda 0x934451884d0d1a) (w 0xb6a08bc21f050a 0xa6c1ef84df12de 0xaa44078139027e 0x20403b811705ae))))))) (q (q (q (q (q (q (w 0x1cdc18d81450ef6 0x22dc483829f00ba 0x125c10f8465041a 0xa414a8043023a) (w 0x20d43ad884f050a 0x2a405e80b90162 0x95413188af0b9e 0x95c41687b50802)) (q (w 0x3c202ec24d1026 0x1cdc068837501d2 0xacc0a1814d0ef6 0xe8c3da82d705be) (w 0x45e489804281d3 0x10040744139843e 0x3a637e8257105a 0xacc4b784a10ef5))) (q (q (w 0xb5c08e88350552 0x1d6c0b28259004a 0xecc12b882d01d2 0x1bf41d083a30802) (w 0x148c57740e9849a 0x8f40d48737113a 0x125c41a82f112de 0x59412c8025023a)) (q (w 0x20b43da8263115e 0x10041d9881304ae 0x17437e83a10746 0x22720d1c5eb049a) (w 0x161444b8521061e 0xbc4040877b028a 0x1ed408e833112de 0xe841d1858d0802)))) (q (q (q (w 0x1bb40d189130eb6 0xecc345869111ae 0x17409c86fd0802 0x22bc4098257105a) (w 0x1a208ec24d04c6 0x5940928835047a 0x22f43ad83310a2a 0x95413d8285044a)) (q (w 0x204c12b882d0f6a 0xe8c2c484010766 0xed4126805d0dfa 0x4e408e80e880d3) (w 0x204c12b882d00ba 0x1a60348263115e 0x22dc304820d1095 0x9343da805d00d2))) (q (q (w 0x4cc2f2405d84c6 0x70a034c5c10a8a 0x14f42a240e982f2 0x47632782c30a86) (w 0x496199832f0735 0x9b207dc0fb05cd 0x165458e4179846a 0x43dd802a8347)) (q (w 0x160c11a82370312 0x12bc12282410af2 0xf9c14985d68003 0x2c421083ad0eb6) (w 0x1cda015c59d0746 0x5bc0b6882d15de 0x70e12a88128353 0x154029884f0056))))) (q (q (q (q (w 0x2a456980be8057 0x7de27780f10eb6 0x2bbc106c4051059 0x6a40fb802b0e6e) (w 0x15bc2c083bb018a 0x1b3c37681e70b06 0x1c6c34188c30d56 0x140c38f87170e32)) (q (w 0x129c02e88b50b6e 0x227429189070606 0xa62015c877116e 0xe340ef40c58976) (w 0x12742cc85cc8353 0x77c104877083bf 0x162413d88570986 0x2c1c535857110f6))) (q (q (w 0x77e30d84010286 0x28ac36986071459 0x186c200879d0cf6 0x64c0ef804283cf) (w 0x24f443b806b103e 0x9544024193811a 0x21ec10d874e83bf 0x9543b8814302ca)) (q (w 0x12dc104808d03ce 0x64c402833710da 0x564471419390ae 0xf601e899883cf) (w 0x213a0fbc3cd1005 0x932112c0cd01ae 0x17443242378896 0x2541b5808684c7)))) (q (q (q (w 0x5ac0e3822b00a2 0x334174405180aa 0x27942f04087801a 0x3360548000812b) (w 0xcda0b5c3c7066d 0x8ae20a84191606 0x69a14ac4f708b5 0x201a14fc18b121a)) (q (w 0x142c2b242db83ee 0xba61e6874c85cf 0xc3e20583fb0021 0xc6e220843d0069) (w 0x242070c0e10d11 0x32c06a80171036 0x53c0a5873a802f 0x3560bb88048197))) (q (q (w 0xc9621d843f0029 0xd9a0c3c431030d 0xf2c02e432f8c1e 0xc6e219831a80bb) (w 0xd32019c00d0065 0x58c05b433d89d2 0xd362ce8380816f 0x11ca051c32b0145)) (q (w 0x57c20f432b82be 0xdae0068a4e86cf 0x127a1bac5c10eed 0x2418a43818b46) (w 0x33e27180ce862b 0x37a028c00500a1 0x168418340df82be 0xc1e2d0834882bf)))))) (q (q (q (q (q (w 0x86a071c5a101c5 0xa1c05a421b828a 0x76e15d81da816b 0x1a5a003c0070049) (w 0x58c11e40258b6e 0xaee2d386ac847b 0xe7202dc59b00b5 0x5a414c43498b3a)) (q (w 0xe7626c804282d3 0x10a114c2290085 0x135c021422f845e 0xeee2678042874b) (w 0x10a1e3c4d30085 0x96402142238446 0x10e0ca804284b3 0x6ba0cac1b10359))) (q (q (w 0x6c40cb41ad8362 0x6be0d88230832f 0x15a118c1b109bd 0x6c413540578362) (w 0x9ae27184fe8363 0x11d423c81ed032d 0x656102819483db 0x752001c04d0005)) (q (w 0x18e2102c2290446 0xe25d89710006 0x21d2111c42f0a01 0x16343358857094e) (w 0x21dc006886f0756 0x21d21e4c2f907fe 0x163423a850904b6 0xf2424d82f90756)))) (q (q (q (w 0x96e1ff82f91506 0xd640f5801f032d 0x38c43d43c988f6 0x14241e443df90f2) (w 0xfac15e44098726 0x10661e5874c857b 0xcd220ec2571039 0x2aac00a441f875e)) (q (w 0x5a627a8168884b 0x10f620a83010575 0x207222dc633103d 0x36440342118422) (w 0xa1c14c8a8c88e7 0x201a23ac4b90b2e 0xe7c23cc43f14de 0x2e41cf8aaa892f))) (q (q (w 0xeb224fc78510d6 0x2e41cf8aad07fa 0xd225bc78510d6 0xe7c25b82a308f2) (w 0x11e63c2886b093e 0x127e0068ac90b65 0x11e425bc985110d 0x210c17a82b688f3)) (q (w 0x13c34d8667064e 0x103417c83b2856f 0x49c2c68476898b 0x20c41044cf875a) (w 0x134e13386f30b66 0x222438182a90345 0xeac0f6840b0b1e 0xd4002839f12de))))) (q (q (q (q (w 0x2214346892c89af 0x222431b86d304d2 0x51426b887d08ea 0xdfc01a82571042) (w 0x201c06c817f1546 0x23543b9839f0ea2 0xa8c44385a3095e 0x11e4269824d10d6)) (q (w 0x133431b44d788fe 0x222441084eb11ca 0xe7c13d8293050a 0x201c06c86fa899b) (w 0xe7c26cc32d08e2 0x137c31b83ac89bf 0x21fc556832d08e2 0x21ac1cf84cd09ae))) (q (q (w 0x11e43a884d3049a 0x119426e424d90b2 0x16642bd44d38b5a 0x25bc1d583e709af) (w 0x2a405e86af1546 0x134c43e82a30826 0x93424d887f0b46 0x11e43a884cd073e)) (q (w 0xe7c23c84d91112 0xcb431b84f0899b 0x8c2269c39f155a 0x25bc26e44d98f4e) (w 0xeac54386af0ba2 0x133426984d90c6e 0x1e242d6824d073e 0x133605580ae849b)))) (q (q (q (w 0x12da24ac39f0929 0xa8c209424d849a 0x11cc2e844d3873e 0xd61cf8aad006a) (w 0xd426984970c6d 0x2fc1cf85f91556 0x93449b88870f12 0x25e405f403588f2)) (q (w 0x230c07686cb0152 0xd412c8806849b 0x118c021896c806b 0x2ec39340438776) (w 0xeee12b88208177 0x79e27c81e700ad 0xf0e1e18371027d 0x1d421ddc3bb100d))) (q (q (w 0xeb410d84738172 0x2a8c42c89470986 0x222c12a839f1606 0x9643b983bb006a) (w 0x1eac014847088f3 0x1664440883b08e3 0x125e1dd82850152 0x244437c866d0b5d)) (q (w 0x1684158849709a7 0x16641dd80351116 0x1684269449784b2 0x134e2cc80351116) (w 0x134c26883430f59 0x96401a888b092e 0x2aac23980a90776 0xe7c58182550636)))))))) (q (q (q (q (q (q (q (w 0x19b4150434388f2 0x222c2d0825904aa 0xd0c46b86f7006a 0xa86403878901b2) (w 0x235c53a8a250ba5 0xa8615084b68687 0x6321ddc39f14e1 0x636006839f007a)) (q (w 0xc6a01cc0390079 0xb4c0d8403d9556 0xe8c1f180a68637 0x14602f805087c7) (w 0x273202fc2811295 0xf92239c2b10a5e 0xda42b3436586ca 0x1e446943e58a6e))) (q (q (w 0x5cc1ba83ed0876 0x5ce21789dc80f3 0x15240f281af0ac9 0x159426e8204835f) (w 0x8a42b441e58abe 0x2bea114c3a50a16 0x8a21bac4310d66 0x2fc2c680670812)) (q (w 0x1c2c28483ab06b2 0xe4c17d869f12de 0x20f2033c6b102ca 0x256c10142298996) (w 0x142101c5330dc2 0xe6c0f481db057e 0x3c0fa8315002a 0x3e21880090aae)))) (q (q (q (w 0x2af4300836f06e9 0x52028c431073e 0x76e0fa85570546 0x14dc2b382e709b9) (w 0x131c00a41e9871e 0x26441c7801483eb 0xee41e3822f0c26 0x14442b2422f8a66)) (q (w 0x1ac400a42bf8726 0xe3c1fa801485cf 0x5bc57586b108b2 0x26b40be82e686b3) (w 0x39421b801482fb 0x102621a801485cf 0x162456b8a630779 0x229a23cc5ff0c02))) (q (q (w 0x78400a433d867a 0x12de2868014892f 0x2d21a4c0a90691 0x202a269c05f019e) (w 0xe4c00a44d98b46 0x161c10184c909bf 0xee43088431151e 0x1854117800e8993)) (q (w 0x11be0a2846e845f 0x3a0d6c2070359 0x144c588400f8c2a 0x135e2d184d6840f) (w 0x162c01fc03f0359 0x6b6068813f09ce 0x952236c46d04a9 0x97c3fe44e38ce6))))) (q (q (q (q (w 0x684023819489d3 0x3240df8496808f 0x281a0cac4310c22 0xa1c33e41a18502) (w 0x125e3518728837f 0x18441dc82290029 0xfec00a42298a66 0xfee36987a707ae)) (q (w 0xf4c19a87271011 0x1acc408824d0e86 0xa1c126c009073e 0xdbc36c88150b32) (w 0x8c18b436f957a 0x5fc401402386e2 0xf4e1cf8abf079a 0x1c0437c868306dd))) (q (q (w 0x20aa1b7c5990b5e 0x15041b744eb8422 0xe7c1de8abf062e 0x76c275436f89b2) (w 0x2c0c1e9803506de 0x167c40441db921e 0xbd440a87fd12a6 0x10c00a83f50766)) (q (w 0x1e0c18a82fb017a 0xe7c24986b3045e 0x52117c2db03b6 0x1cf412d8043083e) (w 0xb6c3598493045e 0x240ed839f076a 0xd20edc90f1606 0xf3440e422f83ee)))) (q (q (q (w 0x8be581822e84b7 0xe9418f82650599 0x172410283e506ca 0x14dc0ba81350bf6) (w 0xfec1cf837500a2 0x18440be8abd1616 0xf1c26440518012 0x2c0c02841358012)) (q (w 0x1460ed822f026a 0x1acc09ac7831029 0x3043fe41db873e 0x20441df82870c22) (w 0x1c9c4048169018a 0x1acc3a18335017a 0x8ba060c5cf073e 0x20e410841db83b6))) (q (q (w 0x541dc8811001e 0x1c9c26c88090926 0xcd42d782fb017a 0x1acc06087430df2) (w 0x76c2cc822f073e 0x932007c0510986 0x13a42fa828d092e 0x1a5434185170e8a)) (q (w 0x13642d786f90e02 0x158400e85950926 0xeb41fa8aab002a 0xe7c55e86b30186) (w 0x14411784c3001e 0x26a007c8030012 0x2c0c00740518012 0x182c03c8094801f)))))) (q (q (q (q (q (w 0xe7c2e086d30816 0x2f419a40798012 0x26e4b78a18812b 0x3c21883cd0069) (w 0xe7c05f8aaa8183 0x76e14c88228187 0x219a102c0b91555 0x964401421195a2)) (q (w 0xbd42cf422f8182 0xecc40e885b12c6 0x103406080b90136 0x3c21f843b002a) (w 0x21741f884d68137 0x2f419a832d0e9a 0x3041cf80a90162 0xa3612c82da849b))) (q (q (w 0x2a446d82f910b5 0xa1455588630756 0x219c3a686d30816 0x541cf8211103a) (w 0x304007843f0876 0x9361268aaa859b 0x541cf89d10136 0xa1c007843f0876)) (q (w 0x26e16680c1103a 0x15e42ba8705090d 0xbd418fc18b08ea 0x2e426283b310b6) (w 0x9341438599081a 0x10fc21d8015073e 0xd9614380c1001e 0xdbe25680a30f29)))) (q (q (q (w 0x5440e809b06ca 0x304007843f0876 0xa1c3a3409b859a 0x26e04d822e859b) (w 0x26c03c80c110cd 0x3c21f843b002a 0x1d34149824c80f3 0x10ec00a839f040a)) (q (w 0x1e4060800f087e 0x12fc1b7886280f3 0x10fc21d801500f2 0x1e611780c1001e) (w 0x110c0a382050e99 0x54060839f0bd6 0x1e4007843f0876 0x10fc21d80150186))) (q (q (w 0x3c2188035001e 0xd61c48308801f 0x1e657a81c50ce5 0x26e1198afd0f59) (w 0x241eb86d30d8d 0x30e12c88128183 0xcd20a3cb031025 0x7161cf80b1065a)) (q (w 0x237c1ec843b096d 0x9ba102c0090f4e 0x181419280690a32 0x3446f83d90d32) (w 0x1d6a034c2050012 0x2002102c39f0496 0x83a117c3850146 0x1d52119c18b0962))))) (q (q (q (q (w 0x2e43a9424b8172 0x9be22086c0849b 0x194413780b90e75 0x93417c83250d9a) (w 0xbd4054824b0466 0xa1c0978a831206 0xfc41028009001a 0x22ba102c11707ce)) (q (w 0x12ec2608891045e 0x2bd429283d48497 0x2444376828f0aaa 0xe24496868d0d22) (w 0x12bc0a78285043e 0x9bc5378812851f 0x30445b862d0ef6 0xe7c426828f115e))) (q (q (w 0xbd4119889110ca 0x22d4568875b050a 0x7141f783e9113a 0x2a1c3ad83ab0152) (w 0xf9c1cf8ad1075a 0xc2610288b5022e 0x15fc07440338066 0xa3c43340e98946)) (q (w 0xfbc1f4814f11b6 0x2144458875d0f26 0xa3c43443658472 0xfa4142814f11b6) (w 0x1d7c42988b307de 0xf441f7828e86eb 0x9bc4b7876f0e76 0x87c0748013143a)))) (q (q (q (w 0x2a0c17a812f082a 0x26641808aa305c6 0x240c058833501ae 0x241f3839f150e) (w 0x1de4137888e8027 0x1d64142862d0466 0x4bc54182f50026 0xf9c169806906ea)) (q (w 0x28fc11c83650012 0xcc1848205022e 0x1ebc12e87568027 0x2742d940e98a96) (w 0x4bc54184d504de 0x27600480e91126 0xbd4054850f0465 0xb4c12e8a831206))) (q (q (w 0x45c1f38239013a 0x4c0198309040a 0xce1b084de8027 0xdaa04ec2331129) (w 0x10c422a836908d2 0x52074c60f065e 0x1da208bc391072a 0x3a2102c1fd0566)) (q (w 0x89c15f40e9801a 0x6bc2e281d50a92 0xe4c13c8a670266 0x3428e80150a1a) (w 0x2404f861900d2 0x115435d803280d3 0xce307843101d2 0x27c541896f06e5))))))) (q (q (q (q (q (q (w 0x1a404fc6190e46 0x9743b4406985a6 0x19c20eac2b301d3 0x10cc0a181d5005a) (w 0xe4c22a845f082a 0x14743108361002a 0x25bc119888e805b 0x10bc21482f50152)) (q (w 0x240978a831206 0xa3e559876883ab 0x7540fe82b304ba 0x22320eac59d005a) (w 0x20e4217842912de 0x75444d812f1506 0x25543c9859d005a 0x24150800d00d2))) (q (q (w 0x2a44b7809c805b 0x240c217842905ea 0x227c142812f1506 0xcc006802d0ebe) (w 0x8e42ef80090542 0xeb2016c01307ce 0x3dc44840338166 0x1dec0b084150602)) (q (w 0x72c06e899b150a 0x14445b835f073e 0xe4c1114051915e 0x1a630d81ff08b2) (w 0x5202bc9b300ad 0x186c0f0835702e6 0x17142a481e4813b 0xd7c0338a67038a)))) (q (q (q (w 0x10a4217861b0ac2 0x88c2868069089e 0x9e40998009013a 0x17ac169809d0446) (w 0x2274028881280d3 0x1a41cf8783065a 0x221c11c83e700d3 0x2ba04ec013005a)) (q (w 0x4c449085f306c6 0x43c345865711ae 0x19c41a080ab015a 0x10cc3bd81450566) (w 0x228c0098887082a 0x22d41f9859d050a 0xb411c875b013a 0x284204ec02d028e))) (q (q (w 0x224425980ed0272 0x169c44e8295038a 0xbec0a282b30bce 0x10a421982230ef6) (w 0xe7c1428415085e 0x51a057c8af10ca 0x221c04e88b70862 0x123a009c013005a)) (q (w 0x832016c429085e 0x894551409d8026 0x3b6313817c81bb 0x274133801313d9) (w 0x1e9c15c80c08027 0x30620780c0813b 0x94207bc43f07c1 0xdc41e28591007e))))) (q (q (q (q (w 0x43e00482c2807f 0x1f12097c00905e1 0x2409141318012 0x4e600482c08247) (w 0x3f20b9c0090e55 0x240aa40fd8012 0x75600484da82ab 0x14e20f0c009075d)) (q (w 0x2411341e58012 0x88e004823c83ff 0x47200bc009002d 0x24101411d8012) (w 0x80e0f083348013 0x7163238a870389 0x104a01fc03f027d 0x2f439342258152))) (q (q (w 0x113420a8146844f 0x87c16f86930d7e 0xa140a780130186 0x21941c4820d0eb6) (w 0x22da0a3c887115e 0xc6c06142399616 0x14445a423d841a 0x8340bf8b03015e)) (q (w 0x8f43ad8147113a 0x364585814680a3 0x14445b4279847a 0x1e0c45a405184f2) (w 0x8e45818763015e 0x83411e80d900a2 0x712028c1470eb6 0x80a057c39f0572)))) (q (q (q (w 0xe7c196822f044e 0x3b60b780ec828f 0x6542008069116d 0x8cc448406980a2) (w 0xbd4061877b04de 0xeb41d5862d0152 0x14404e830f116e 0xe7c3ad820d050a)) (q (w 0x288c0ac88fe832b 0xe2c33782a90e6e 0x169c175877b0cfe 0x1d6c0a788650c5a) (w 0x2664020837f041a 0x2a8c0ca88b5082a 0x5fc58180d9073e 0x3d2020c89d1026))) (q (q (w 0x454226828906fa 0x18f435f868d055e 0xa14340818508a2 0x9641128115829e) (w 0xa8c363877b0676 0x22d402088b711aa 0x2c0c5518415032a 0x228c009839f02fe)) (q (w 0x834432875b109a 0x221c40980d9113a 0x19bc1b680ae8083 0x1dec58181471332) (w 0xa1402888b70032 0x104443875b041a 0x14404e881301b2 0x92c18e8790813b)))))) (q (q (q (q (q (w 0x51c337844d1122 0x1a0c36286bf0456 0x1c44386870f0ef6 0x14400989510032) (w 0x1d6c0a7828510ca 0x204c06c80c30082 0x22d42ce8887041a 0xbfc0014019813a)) (q (w 0x2b416c8a1f0aa2 0x1a3433280a90156 0x224419d85ab022a 0x51c3bd84150d8e) (w 0x213400988d51606 0xa1443280511146 0x30c020875b029e 0x27445a881301b2))) (q (q (w 0x6445b8887041a 0xacc2ce88e88007 0x1dec45b88b5028a 0x4c0e58b0b00d2) (w 0x834001875b050a 0x1382001c81301b2 0x93a00cc14b0836 0xaa401f8483082a)) (q (w 0x1bac49588d70686 0x34c06180351026 0x83400c877b02a6 0x4c45b85230b4e) (w 0xe2444e84a70006 0xfe4328887115e 0x224458184c50d8d 0x2e445a88391026)))) (q (q (q (w 0x834061800315a2 0x88a01fc8af007e 0xf3a020c3cf074e 0x19443bd815301a6) (w 0x2b4405c839f116a 0x14610688b70006 0x224410e82f50641 0x103426287370766)) (q (w 0x2c0c1e786c702c6 0xa1c0a5881301b2 0xe7c46a88b50ef6 0x83400180c10172) (w 0x227406184af00a2 0x122c443803f10ca 0x2a8c1fe403f8006 0xc1cf80d315f2))) (q (q (w 0x22dc55683fc80a3 0x22d419686510066 0x1443bd8ad1073e 0x221c01f8003041a) (w 0xcc24580028067 0x25443b686728007 0x1252019c2870566 0x72c3ba403f8c0a)) (q (w 0xb41ff801480a3 0x177c001402d885e 0x266421e893880d3 0x1bac069892b11ae) (w 0x202c00c80350ed2 0x9741c4800d102e 0x2614504800d0bda 0xd6200809e8033))))) (q (q (q (q (w 0x25542ce803301d1 0xce1cf803511ea 0x25fa01ac02d1605 0x1a400c8a090066) (w 0x204200cc0130006 0xc00c803384ba 0x181401f849e8033 0x2b0201fc00d0546)) (q (w 0x2a419a8aab064a 0xa1c31d8809044e 0x201c40a814b1072 0xe7c46a825d0ed2) (w 0x1234504803f010e 0xc00980190066 0x66001894100d2 0xfe3d386d30029))) (q (q (w 0x191a028c05110f9 0x23c0d740699546 0xeac2f483530266 0xc3c2868ae901de) (w 0x2e4133800d0c2e 0x16417640879556 0x1ca40a78119072e 0x1a3431e81510e8a)) (q (w 0x1e4c40a853f0d02 0x2a405c808704ba 0x2a8c1b880111556 0xe7c4cc83bb031a) (w 0x34c2ef8a09001a 0x18b43a240598c9a 0x242c12e88170ed2 0x194440a4087873e)))) (q (q (q (w 0x21c12e88170ed2 0x1a202cc0591412 0x18840be80eb01de 0x26141cf83610dde) (w 0x1d1202cc05900d3 0xcec05480b9022a 0x11e400a8647082a 0x1a3416c82a901ee)) (q (w 0x2024143814b0532 0xa5c40a88030ed2 0xfc24d839d1412 0xe7c46a825d148a) (w 0x8b430682e3076a 0x1a400680590546 0xe00980030032 0x11ec233801f0241))) (q (q (w 0x2cc19a812705fa 0x6635284448027 0x1c2c00985e31001 0xb7a009c40308c6) (w 0x7bc153401f8c7e 0xa9417782170b96 0x16611b8876807f 0x161c03f40698006)) (q (w 0x154097407f8596 0x1774271408780a6 0x2c404a408f8b6e 0x1c4a04ec077012b) (w 0x274049409f80aa 0x24e068815901e2 0x1e5c574869d0735 0x18a204ec40108be))))))))) (q (q (q (q (q (q (q (q (w 0x1e5c52e40af80ba 0x13b2059c0e508be 0x184432086b101ca 0x13b422b40c182ba) (w 0xbec01086a505de 0x2e4048840302ca 0x3a607f81228043 0x3ae001805d10ed)) (q (w 0x79c40040f790ca 0x3c409e83db014a 0x63c35b8358814b 0x200207fc61102de) (w 0x22d2074c6a501d2 0x1dec01880eb81d6 0xc43b814302ba 0x45645b8069110e))) (q (q (w 0xeac0d582a912ad 0xecc015808f012a 0x18a422c80b3082a 0x204c06180f7116a) (w 0x21dc4838069110e 0x20b40018285022a 0x219445788b7080a 0xaa434a84e28057)) (q (w 0x16744a888330e22 0xa2c20088b50c52 0x221c409802b07ce 0xa1408a80c300d2) (w 0x22bc45b8405105a 0x23c075402b90ca 0x219406182b30846 0x21dc48388b71026)))) (q (q (q (w 0x344015408f8006 0x1014416808f0ef6 0x2ca015c8af1026 0x5944328877015e) (w 0x204c12b80910806 0x2be0018069110e 0x1dea059c05d1169 0x95c416808f015e)) (q (w 0x22bc409802b0eb6 0xa6c09288dc8057 0xf6c34e407780ee 0x128403b8095010a) (w 0x57409e813f08ae 0x1724052407781a2 0xffc0408377012a 0x4fc03f80770516))) (q (q (w 0x34421c82c9035a 0xac061800302ba 0x1de4098069110e 0x16ec3d584cd0bad) (w 0xd1c58988b50b3a 0x1bc038818909e6 0x210c0d4808b00da 0x2134027838d0112)) (q (w 0x244410f84c11146 0x1a3c333868d1186 0x24b434886ed0c96 0x30c0348887028a) (w 0x14b404e406d850a 0x10ac08b406f8c12 0x2038c45908be 0x45c10c83a1140a))))) (q (q (q (q (w 0xd22000c59d06f6 0x115c35b870b05f2 0x213444e82310002 0x2444345892b1146) (w 0x1a44376868d1186 0x22441428145125a 0x5b403788b51072 0x1dc3bd806d0e6e)) (q (w 0x20b445788650eb6 0x1a4443802b04ae 0x412000c0c31026 0x171c572827512ee) (w 0x13cc05a407f8742 0x1c2c17c80a90792 0x1fc34e84570d6e 0x24b4346800108c6))) (q (q (w 0x20e44488285028a 0x1cdc0b6806f116a 0x1d6c03b877b00da 0x95c41688af10ca) (w 0x204c03488870056 0x1cc31a40018186 0xc14063819b009a 0x16e42dd86a10c62)) (q (w 0xd6c05580ad09f6 0xa2c16786230bae 0x22d42ce800107ce 0x1b439b816d00de) (w 0x24b434686931186 0xa1403b877b028a 0x21dc451884d0eb6 0x20b445788650186)))) (q (q (q (w 0x1a4443802b04ae 0x133a000c0031026 0x8c40b888cb03d6 0x1adc009822309ce) (w 0x10841d683c1002e 0x20e444880a1098a 0x2e403788cf116a 0x4340b284030122)) (q (w 0xac12b882d0002 0x204c0618069110e 0x12440594001915e 0x5b4416877b0e6e) (w 0xc43b816f02ba 0x4e03488870186 0x74c1f583f301f5 0xa64333847312a2))) (q (q (w 0x1a3434788d71186 0x5342fa83f70d16 0x16dc202882d043a 0x23445a859d0526) (w 0x1a444388a3109a 0x21dc48380010a96 0x227400984af0006 0x30c027875b116e)) (q (w 0x1b92015c73710ca 0x65c23e889104d2 0x1941a981990aba 0xbb4024809303e6) (w 0x21dc0588095013e 0x30c25788130006 0x6417d869f10ca 0x1a444380010732)))))) (q (q (q (q (q (w 0x29c08181fe8093 0x27c03d802f0746 0x3c42a8835309ba 0xc4c02483b30e16) (w 0x30c001832b0032 0x22d4149802b0732 0x22740098001011a 0x1a44438865116e)) (q (w 0x514018402f8eb6 0xde429089cc8063 0x1c1c18c82a911ae 0x20421b865900fa) (w 0xbc1f3828b12a2 0xa4c018877b01a2 0x241c04688b50b3a 0x22dc009800310ee))) (q (q (w 0x20b41cc88650eb6 0x204c000802b04ae 0x9aa009c069110e 0xd340eb80cf0562) (w 0xcc44208183032e 0x22441f383eb07e6 0x244446180c512a2 0x1a2c34684f311ae)) (q (w 0x8740a685f507ee 0x213439b8405105a 0x241c000854b0186 0x22d42db82930b3a) (w 0xc43b886500ba 0x37c14d402b916e 0x154402581b8805f 0xaa4017809501e2)))) (q (q (q (w 0x31433287170be2 0x1054448818b0976 0x241c00c84570146 0x1dec1d880d10b6e) (w 0x20b41cc82930062 0x22dc409800104ae 0x2194061805d116a 0xac0b6800310ee)) (q (w 0x1a4443875b0026 0x940bc84e48033 0x235c4e681d701e6 0xaa409c813b0d2a) (w 0x196403e87110e0e 0xa2c4a8835b086e 0x1dec068801907ce 0x5b412b882d0062))) (q (q (w 0x167414985b70056 0x4c23f805d116a 0xc43b88b7120e 0x204c4328069110e) (w 0x4e3ad80010a96 0x1a444380ff0001 0x69c13486648033 0x1adc21580668057)) (q (w 0x46c22c40498c22 0x20040058ae5075a 0x11540f283930392 0x30401588910092) (w 0x1d6c14286111026 0x30c10e8865009e 0x4c0ba8019105a 0x1260008069110e))))) (q (q (q (q (w 0x1360618865095e 0xe1c06780f50c89 0xc9c0dd8383033a 0x230c34d86670bb6) (w 0x1a3c0c5818905ea 0x16d426e81e30d1a 0x7a416a81bd0b0e 0xaa42fd895b03ae)) (q (w 0xe3c244853703ca 0xa2c3bd835b086a 0x152c451884d0182 0xa1440980010c22) (w 0x13c25788770606 0x534061821d10ca 0x1d6c0098019105a 0x100445a859d07ce))) (q (q (w 0x1a4443889d009a 0x1adc208404d8006 0x1cdc0b686110d62 0x1a4443804d00bb) (w 0x2242026c0010026 0x1240ba84bb0452 0x4c00088650186 0x1260348887009a)) (q (w 0x126c26588290379 0x122454782a90012 0x21940618435071e 0x1dec0a282850c22) (w 0x4409804d039e 0x644168069110e 0x122004c75b0026 0x1a444380090516)))) (q (q (q (w 0x1a4443801300ba 0xe3c22b40098002 0x34417c86a501d2 0x1244015877b1122) (w 0x24405c88b5050e 0xc43b808d0806 0x874432804f02ca 0x2412b882d0186)) (q (w 0x204c03488870002 0x227425788b70027 0xeb200cc8650186 0x1c00b84210446) (w 0x2440b2810d0666 0x27c277402b8172 0x1122024c0d101b6 0x2e401580490782))) (q (q (w 0xc004881302ce 0x403488870732 0x13600c87370093 0x1a9403e806102a9) (w 0xfe446c877b01a2 0x13402ec3e7080e 0x21dc00c87370732 0x23445a82870b3a)) (q (w 0x95c416800302ca 0x1a444380010012 0x121200cc8b71026 0x8422b803f071e) (w 0x204c12b80910172 0x40048165011a 0x12443bd8069110e 0x23445a88770e6e))))))) (q (q (q (q (q (q (w 0x95c416800302ca 0x221c06180010012 0x8640988b700d2 0x219400980a30e29) (w 0x1dec352842d0032 0x23445a88770922 0x95c416800302ca 0x30c40980010012)) (q (w 0x1cdc45b8069110e 0x4c20180208027 0x4e03488870012 0x4c1cc805d0092) (w 0xa1c2ce8877116e 0xc0b2808d116a 0x40048257105a 0x4e4098069110e))) (q (q (w 0x1ada00cc61108b1 0x430880190dc6 0x221c00481650026 0x221c004840300d2) (w 0xc0b5400180d2 0x4e12e80008013 0x2600080091281 0xffc17340198542)) (q (w 0x984000402188be 0x5143b4403f8026 0xf742f084f3003e 0xdec57482e7002a) (w 0x3bc22f84590f2e 0x186414284010cc6 0x25542ef85ed043e 0x202a00fc001001a)))) (q (q (q (w 0x16f415d4049801a 0x13f427d892b11ae 0x87c496895f0d16 0x7f415882ad0b6e) (w 0x45c010845c809b 0x1ca4041815d01ca 0x112c102804d029a 0x862e782e3050a)) (q (w 0xe3415b82190199 0x1a2c495868f0b3a 0x1bb434688c31222 0x102422e404d8d22) (w 0x5b4038811707fe 0x1342fa405d8c1e 0x2024197805d0e52 0x1241818021102e))) (q (q (w 0x92441c82e3050a 0x17b400686f1043e 0x4006801f0bbe 0xc19b803f0032) (w 0x401980131006 0x412e87448027 0x177c00040138026 0x864a08000803f)) (q (w 0x644aa80b90cc5 0x65a024c0130002 0x1e5c2d88477084e 0x16341e080a112de) (w 0x28740938403075a 0x100c05c81650122 0x7c50482d31072 0x6400080490b9e))))) (q (q (q (q (w 0xcc00040138026 0x26a400a40138026 0x6635880e505ce 0x122429b895b021d) (w 0x1264bf80008067 0x50c159818b0379 0x2343b487291012 0x124104869f04ba)) (q (w 0x16cc13d849b13da 0x99c2008a2900ea 0x4009862112aa 0x57400c40498542) (w 0x14b400a40198c42 0x259a026c6d30192 0x67c05580ad00b6 0xa7c33282af0556))) (q (q (w 0x87442181bd0a62 0x5b43a28729009e 0xa1c171814302ca 0x62c0018337101a) (w 0x34405880908c2 0x24d4572405b8002 0x131c00a800b07ea 0x16e3b4805b0d62)) (q (w 0x1260048049003d 0x12441f3869f0e51 0x6440b876911b2 0xcdc024859d050e) (w 0x188412e803f003e 0x4c00180090542 0xe00089410002 0x13424d805b12a9)))) (q (q (q (w 0x8b401f80190b66 0x97400482a10bbe 0x400980030c1a 0xf3415040018042) (w 0x17c19c81a08007 0x1c0434180010b32 0x207a004c6f91186 0x4a4136401380d6)) (q (w 0xa0411a82f7056a 0x168437b88d70e02 0x21e200cc5b70002 0x7e2b080138026) (w 0x9143d5857f01c1 0x912010c0010b32 0xfe000859906a2 0xd3c1af81d502c1))) (q (q (w 0x13600788168093 0x10a400a405b900a 0x22e4007887880bb 0x1dc4007877e80c3) (w 0x19e06a881480cb 0xfe14881dd007d 0x1a6000859904f9 0x11a035c3cb0001)) (q (w 0x132c1c783230066 0x21aa019c61106ba 0x3c43640478026 0x3c434406d912a) (w 0x3c3a7406f90ae 0x1a0c01f40718ebe 0xfe37c88c30e02 0x9dc0db86251325)))))) (q (q (q (q (q (w 0xcfc461892b11ae 0x9c42d786f90dee 0x16642a58523094a 0x1ce2db80010b42) (w 0x42cc803f09a5 0xfe38086830df2 0x1d628d857f04ed 0x36403bc6b90069)) (q (w 0x21e40c9804680f7 0x9644ec40478542 0x10a4016407d8002 0x1f41508043062a) (w 0xb612c880b11fa 0xb8c0fd8923051d 0x10e0008259001e 0x10c1cf832d0269))) (q (q (w 0x9640a085990b5e 0xb402d8001001e 0x1ff2016c00104b2 0x23c2021c81501f2) (w 0x202a016c8fd005a 0xb6150802d04b2 0x4016825908d5 0x964235800080fb)) (q (w 0x20e3c6800080ff 0x1f4000844b0519 0x1ac40fa407d88fe 0x216308815d01ca) (w 0x19d203fc07f11f9 0x1274194801903b2 0x16dc17185990566 0x1c0434a82870002)))) (q (q (q (w 0x1a9a00cc6f91186 0x1340004089801e 0x96c000404d80fe 0x2360fb80008117) (w 0x82418089f91021 0x86c2c1876903a2 0x2a43a2850f048a 0x1a0c40a856115a2)) (q (w 0x16bc37b892b0e02 0x1f400780990b32 0xed4016804d0002 0x23e04682a100fe) (w 0xd1415980190ac5 0x1d242cc82870bae 0x1be446180010b6e 0x13bc0c087448033))) (q (q (w 0xc5c011820b0552 0x34c0ae84331306 0xf9c00c876903a2 0x16dc23982870bae) (w 0x230c1718297011e 0x16bc37b88d70df2 0x1f400780990b32 0xed4016804d0002)) (q (w 0x1ff403f808d0542 0x403e84aa8047 0x2011c2650046 0x964011402d8436) (w 0x208410d87508047 0xa143d5404d8002 0xb8c2cc829705ba 0x1a0c34a80010046))))) (q (q (q (q (w 0x16b40d8407d8e02 0xba203fc0010046 0x32c1d680a900fa 0xed422389470c56) (w 0xa41cf8001001e 0x154409b804480fb 0xeec4cc8b03079e 0xe7c551866f002a)) (q (w 0x1a1c1d5404581b2 0x1344126879304de 0x1140548097048a 0xe404d807d06aa) (w 0x8c2cc83bb082e 0x266437b88d70d06 0x105406c839f1546 0xe600087011606))) (q (q (w 0x254073866f0849 0x16bc00780390ec6 0x2c0c00085990b42 0x1fc06c839f1546) (w 0xc2c00a40398116 0xbcc17289970202 0x3c402080530262 0x36405b8001001e)) (q (w 0x1b7439880b902c6 0x1fc3b982b3009a 0x16842d787010d2a 0x208400080230b32) (w 0xf458140418072 0x84c2a7403d873e 0xf403f40458046 0x11c201ec0410072)))) (q (q (q (w 0x2e43a88285008a 0xe4410803d0152 0x16bc38086950d06 0x8c17185990b42) (w 0xe61da82970002 0x400780891115 0x7e43ea40398072 0x16bc42a874b0e02)) (q (w 0xe7c04a80270052 0x3c01182e30b32 0xed414b80d90002 0x1eda013c2850152) (w 0x41718599008a 0xda01ec0230506 0x4b40958af30602 0xb5c4e981b3082a))) (q (q (w 0xe201bc2b3093a 0x235c01b40419576 0x1a5401e82410dee 0x9142bf83b5052e) (w 0x16842d787010d06 0xde00080230b32 0x1da201ec0b90081 0x11414b88150032)) (q (w 0x16bc38086950f26 0x10600085990b42 0x11401680190eb9 0x16bc38086950f26) (w 0x6600085990b42 0xf9c134807b00a1 0x10400c877d0402 0xf401c844b0f26)))))))) (q (q (q (q (q (q (w 0x16842d782970df2 0x41da80230b32 0xd452d856a8033 0x141868011069e) (w 0x14ec04a80d90d72 0x158406c86f711ae 0x16642d085af0566 0x6d401b40058002)) (q (w 0x2a4002827b05ae 0x1a0c34a82b30ac2 0x16642d085af0e02 0x1fc00c80010046) (w 0x42400040058072 0x1243ba40118046 0x1cec2b080a90442 0x1a0c00c807f000a))) (q (q (w 0x16642d085af0e02 0xf401c80010046 0x121c01a806c800b 0x4434685791222) (w 0x36435c80230bea 0xed40388285102e 0x25c200cc001001e 0x94414c81990cca)) (q (w 0xd4083827300da 0x15419a823b0aee 0x3c4037804b00a6 0x1ae400083b50046) (w 0x1ce4013816d01b2 0xa1440b81450032 0x3c1da806500e2 0x9c2b040198002)))) (q (q (q (w 0x51440b801900c2 0xed4002806500e2 0xf401c8001001e 0x140e5807e800b) (w 0xd40ed40058072 0x16842d786f9059a 0x8c2cc800f1062 0x1ae4002803d0002)) (q (w 0x7a00cc03901b2 0x644178039076a 0x209200fc0050ffa 0x1d8c17a8823041e) (w 0x1be42be834f006a 0x8c2cc85a10b5e 0x20bc01c80d90d72 0x3c41887fd0032))) (q (q (w 0x7c04a80050002 0xe7c52484ac800b 0x6606b80230002 0x200a00fc2110e99) (w 0x1401180010986 0x18b4328801e804f 0x7e00083b500de 0x1dbc00f807710b1)) (q (w 0x43ca84c301b2 0x7e01380050046 0x7c337836f0029 0x27442568795070a) (w 0x3640008023000a 0x14261881d004e 0xa002c0230002 0x400282d30086))))) (q (q (q (q (w 0x3b4403401f9006 0x1cc4088005011a 0x40078817003e 0x9e405880d0ed2) (w 0x189c15482711021 0x74421986850786 0x3c40b808d100e 0x56c069880b0002)) (q (w 0x9e00f8005004e 0xc5201ac0ed0009 0x254113870b00ba 0x5a419684931012) (w 0x5042d786f9073e 0x40118599001e 0xd4408801f004e 0x1200fc08d100e))) (q (q (w 0x25ba002c01f04ae 0x89c19a81ed03c2 0xe14231849b0032 0x1425689d10f2a) (w 0x1df2002c0230002 0x14000877102ee 0x7e00280828033 0x200c002806b1009)) (q (w 0xd605c84c4804f 0xf9c17c832b0979 0x17c0d080090152 0x1c0434180010b32) (w 0x21d2004c6f91186 0xa8201bc005008e 0xe600080050f1a 0x62c16280fd0f0d)))) (q (q (q (w 0x16840a482470032 0x1400080230b32 0xb1c0b9403d804e 0xec128803d10f6) (w 0x88c277872f0096 0x1c2c88559066a 0x108448583c1119e 0x9c0b280b90122)) (q (w 0x4c10f88790802 0x112c01b8023000a 0x269c37e403d8072 0xa4010404194d2) (w 0x1e1c02080a9012a 0xcac341826911ae 0x1c0437c86f70e5e 0xb42d780110032))) (q (q (w 0x8c17185990b42 0x21e420088710002 0x1d3c142844b006e 0x1401c8013007a) (w 0x24540c587868043 0x11bc0a282070af2 0x7c400c811d145a 0x7343048b130a5a)) (q (w 0xa14010887b1262 0x11c10f803d0e9e 0x112c0098401006e 0x401185990072) (w 0x4e0028879004e 0x724128843705a1 0x5c401d8457038e 0x88c2778175071e)))))) (q (q (w 0x15642c8800b0daa 0x1c2c17e83ad0842 0x2e4002825702ca 0xc7a00cc4030122) (w 0xa1c00080230b32 0x42c118811e8043 0x18a40e483a90bc6 0x13bc3cb81710076)) (q (w 0x163400586d50446 0x10841e085590b22 0x1c2c17e8019075a 0x100c17a802110da) (w 0x42d680b90122 0x59400985cf0046 0xe412b881f0e9e 0x5c005004e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,983093),(1,15033376841),(2,1761333),(3,66498963746530484617977989),(4,933476008926100650027223834677),(5,57180376440860),(6,2040039),(7,17114521721),(8,4353900011494385623057),(9,68176700948533),(10,14631420108),(11,1013410531606822940),(13,1044961022799061125),(14,16912449588),(15,794677),(17,434216),(18,945882908765635709908103430191),(19,1490997),(21,8302025738899055419537),(22,4685941404821157568541),(23,571996307237786004057555607687),(24,38388006850631809420746781),(25,77077913371533560996610089),(26,15369609373),(31,7646777939440113735230506683187220),(35,1085485166262747222),(43,70126220951303235763732521),(44,136353804124257),(45,100064014835798),(49,7564011834922329342097),(51,117659959001209),(52,1387144423317872660),(53,5839069237),(54,1026889992394014806),(58,114859316620751256066301993),(60,275399523937203129763014915681840313493018361899327518),(61,125909182636215),(64,1013423726283423879),(66,140203907621023),(67,116008275812489),(72,15101100189),(74,1220742),(93,125908510875700),(95,1220660),(103,33853944789819433645621292),(110,9150553449942435790968),(113,38388007003782237519675452),(114,1153045214363123871),(137,5517045693220848859899575601864712),(175,38388007003782237519675484),(187,16979533911),(189,2150173131189928875084353894891550),(195,1148541615004549206),(200,933445177628180507861923258416),(209,309521584181288422752305537053),(210,13208422760010325221414),(214,5172608729671458778632950497140777),(223,309521886338902306918628737060),(224,1071984270166999175),(225,16643981364),(239,14362001460),(246,70126147164355527891656745),(251,12214804577),(256,4686036011203080978492),(262,16643981376),(267,8080520668986331078804),(287,15101288500),(297,7708216907519667890909367100678188),(298,1499188),(303,1581108),(305,139104864895063),(319,11806488233050628382752),(324,11806208965891655467037),(332,126035128849273409461723177),(334,111225787599526599590420497),(336,1835104),(350,2535581007851997329148947311476765),(365,15033876601),(368,623986464415239727803475075113),(369,67),(387,38388007003777839204311069),(392,69823878811472223750733972),(405,1013430876330254481),(410,9798992004),(411,14362280022),(414,1711506409751666741),(421,117660025798720),(435,9445746396615620681873),(448,544994935452770372),(472,1013430326641557663),(475,125352446558295),(480,14698127508),(493,14698111124),(495,5152356025789320103266586926432316),(497,76776087722453484596002963),(502,16980353230),(520,1153054010859307153),(524,85770027851804),(526,12281512000),(528,15100780691),(553,139652339015799),(557,14362001472),(565,12214804567),(566,113948010570021857602674729),(567,299617156655956188533887328285),(570,37783396506503285150490665),(576,68177841807432),(581,15101255837),(584,38388006850631808145678353),(588,309519165960660268822827368477),(598,126451958226985),(606,120960105152660),(628,12214337588),(631,123705595445384),(651,123709487816756),(655,126458199482487),(659,8154032906459895627836),(675,8195039304452853096163089016373292),(684,100615448461398),(735,138546787590231),(742,14765670452),(759,139102583201864),(762,11806479192864413949969),(763,139103322169396),(764,14765711412),(791,123709756670111),(801,1751958533056086060),(805,3481873),(810,139647976980532),(812,8301967182756440096913),(825,96718677764131257546350633),(827,14942340130748496445506),(828,1139547610292166804),(833,3547445),(842,3547457),(847,1153054010859290769),(856,1153054010859167904),(858,123709890871368),(886,3481969),(901,125909182554260),(933,299617157098853693286259228704),(962,15033376855),(970,125352446599209),(972,10537312308),(1121,3416445),(1130,17114521759),(1131,3383679),(1132,314474553190408551085539557407),(1143,9445881521099398504638),(1159,426024),(1160,3416373),(1162,287221736372624968617094840352),(1173,3383655),(1174,11806425149670160670752),(1179,2039860),(1193,1080989267109322861),(1199,37783433354935644281241632),(1207,125908712800453),(1219,14430011540),(1221,14093884498192089227295),(1223,1080989267109290089),(1241,1044962122310688903),(1255,1135007172125007933),(1256,131949516365865),(1260,125356540371049),(1271,1117018059497611305),(1280,1711506404651393084),(1302,981902380337037398),(1352,1013431976714305617)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742596 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x422980330a3d 0x28b200cc0050046 0x18bc05480218e16 0xfcc3b8803f0656) (w 0x804016802507ce 0x1a5423280130526 0x16bc37b88d70e02 0x1cbc1cc80010b32)) (q (w 0xa8400580190022 0xa60028875003e 0x10440c3816d0d61 0x1cbc014887b0c22) (w 0xa8400580190022 0x660028875003e 0x17d41f3869f0e5d 0x114c34681bf0c22))) (q (q (w 0x11d414c85790ae6 0x21d400c886d0316 0xa4c00080230b32 0x7c15080130016) (w 0x44c2eb4019800a 0x2444461864b048a 0x1a3434885790ae6 0x440a6838d009e)) (q (w 0xa4c00085990bea 0x8c10f80130016 0x235c03485468053 0xfac0bd86770d06) (w 0x13f438086f70222 0x11bc100819109f6 0x21ec1ef85af0e96 0x4171859908a6)))) (q (q (q (w 0xa4c2e7800510e2 0x8c10f80130016 0x2543178020805b 0x6b403c802f06f6) (w 0xb2421c80090cb2 0x1dc434a86ed01a2 0x11bc38086ff08da 0x9c00085990b5e)) (q (w 0x152c005810d10e2 0xa4397816d043e 0x8c170886d10ae 0xa8400985cf05a6) (w 0x6401685eb000a 0xe8c0434037803e 0xf9c2ac83ad01e2 0x9142eb82fd0152))) (q (q (w 0x13cc48888c308f6 0x24544af868d0306 0xe6000859905be 0x4f404a83db0041) (w 0xb2421c8659005e 0xe40a2877101a2 0x15e42b9851f08c6 0x1cbc0b6802d006e)) (q (w 0x87c43688570052 0x7c150801905c2 0x14011800105a6 0xa4c08685cf004e) (w 0x141a580130016 0x18c00a400b804e 0x1e140054013842e 0x5dc2df40158002))))) (q (q (q (q (w 0x86000800b0033 0xaa014c3c112dd 0x1ac396402b8806 0x94415482d7043a) (w 0xac2c884ef0076 0x25bc1d68017066a 0x100c21083c105fa 0x1a5401380b90122)) (q (w 0x16642d285af0e02 0xa1c000800b0046 0x2c20c80150042 0x169423a83b70002) (w 0x8401180010016 0x5c20e8026802f 0x5e000800b0796 0x8600084810015))) (q (q (w 0x444144827f019d 0x80401283f3007e 0x235c3808695060e 0x2c2d285af0dee) (w 0xa4c00080230b32 0x14840d2885c805b 0x90c47785fd0366 0x1b5c129857f0b6a)) (q (w 0xaa415782150c86 0x1dbc0d1846f0556 0x1c043418611010a 0x230c19e86f71256) (w 0x2074016886902ee 0xa4c00a829904ae 0x16bc37c80170042 0x8c2cc800b0b4a)))) (q (q (q (w 0xb643180270002 0x940c882ad0579 0x235c17183070402 0x1a5433982930dee) (w 0x2c2d285af0e02 0x8c10f80010b32 0x1e435a8a90804b 0x216c39680090cb2)) (q (w 0x34401288690872 0xaa423781430ede 0x44339821f125a 0x1bfc3768695004e) (w 0x1a0c03a80150532 0xa4c500802d0e02 0x1be446180170042 0x5dc01185a50b5e))) (q (q (w 0x107400085990016 0x2c00083cb004e 0x130c00285ee8013 0x2e01180010012) (w 0x24261800510ad 0x12f2008c0230002 0xf9c01580b9006a 0xc446c872d0e9a)) (q (w 0xa1c00885990922 0x219c4018257103a 0x274401988690016 0x1400f82a1095a) (w 0x401180090986 0x1c19580568023 0x100c27783c10052 0x118c24d80b90122)))))) (q (q (q (q (q (w 0x57440180d1095a 0x2426180110ede 0x7c15080230002 0xcd411d83e2800f) (w 0x126c07889b30036 0x118c4e880330016 0x57440180d1095a 0x2426180110ede)) (q (w 0x7c15080230002 0x156c0724005800a 0x2040e0896f0762 0x1405e809503da) (w 0x443b7815d000e 0x126c4e884ad08c6 0x24261801f0542 0x243ca80230002))) (q (q (w 0x243c000c0230002 0x742fb82da800b 0x1e00082550002 0x374004c001126d) (w 0x17e405d83ed000e 0x1e000801d073e 0x4003825500cd 0x449b80588017)) (q (w 0xa8433c82628023 0x419b80bf0022 0x400e80070016 0x2e000825e800f) (w 0x4600082551005 0x16c2e689cf0a4d 0x5600085cf09d2 0x1c1cf851700f6)))) (q (q (q (w 0x1400880030986 0x40ef40038002 0x412a40038006 0x1c2358002800f) (w 0xe00480010386 0x17e200bc0010f31 0x432a401b8002 0x76000801c803f)) (q (w 0x8fa010c0010bed 0x405f40238002 0x600084e8804b 0x1c15081f71025) (w 0x19c40940278012 0x9401183108053 0x2022011c003073e 0x21d2012c003000e))) (q (q (w 0x84023402b8042 0xae225801d0056 0x122c402839f0029 0x12e40038015900a) (w 0x94013802b000a 0x240038812804b 0x262c0334025804a 0x92015c3b50ed2)) (q (w 0x1c409800708d6 0x8440240258012 0x52016c027003a 0xb4013881313b2) (w 0xb600480070006 0xd9c00940198032 0x55c401829d0e52 0x235c37680170056))))) (q (q (q (w 0x1bfc1f3827b139e 0x16bc0af80e30dee 0x9c404898f12a6 0x18a42ca802d0b52) (w 0x173c012854b05a6 0xc2f585ad0032 0x204c0038001000e 0x20c2000c0070012)) (q (w 0x2232005c0010016 0x27bc25a84a9001a 0x2242006c003000a 0xe000800300da) (w 0x4e00e80210051 0x8c17a8381113d 0x7c45b887b130e 0x52000c0010006))) (q (q (w 0x51424c400d801a 0x23543ad83e70ef6 0x3443b848b0036 0x4c00184f50002) (w 0x60028025004e 0x4400083cb1025 0x42000c009000e 0x2c007845b0796)) (w 0x48001041a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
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
  intro h27 h28 h44 h64 h76 h92 h100 h106 h122 h123
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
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
  have good : Claims4 f s2742596 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4052 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1145 21),(R u106 Z2367 106),(R Z3262 u123 123)⟩,⟨⟨Z344,Z4135,Z344,Z344⟩,Z1507,Z2601,Z3569⟩,⟨Z651,Z1765,Z2776,Z3864⟩,⟨(R u85 (R u65 Z875 65) 85),Z2022,(R u57 Z2926 57),Z3981⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,Z2399,Z3307⟩,⟨⟨(R u65 Z441 65),Z4155,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1544,Z2650,Z3665⟩,⟨Z719,(R u44 Z1833 44),Z2806,Z3896⟩,⟨(R Z957 u27 27),(R u121 (R u106 Z2096 106) 121),(R u57 Z3000 57),Z4000⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1309 u28 28),Z2426,Z3341⟩,⟨(R u106 Z503 106),Z1591,Z2666,Z3763⟩,⟨Z776,(R u37 Z1908 37),Z2851,Z3943⟩,⟨(R u21 Z1044 21),(R (R Z2220 u108 108) u123 123),(R u121 Z3132 121),(R Z4018 u27 27)⟩⟩,⟨⟨⟨Z287,(R Z4109 u100 100),Z287,Z287⟩,(R u92 (R u76 Z1434 76) 92),(R u57 Z2490 57),Z3505⟩,⟨Z557,(R u92 Z1644 92),(R Z2699 u100 100),Z3820⟩,⟨Z813,(R u37 Z1972 37),Z2907,Z3961⟩,⟨Z1102,(R u101 Z2320 101),(R Z3205 u122 122),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4057 u27 27),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),Z2371,Z3293⟩,⟨⟨Z378,Z4139,Z378,Z378⟩,Z1514,Z2623,Z3610⟩,⟨(R Z669 u69 69),Z1782,Z2791,Z3874⟩,⟨Z897,Z2028,(R u121 Z2940 121),(R Z3985 u27 27)⟩⟩,⟨⟨⟨Z88,Z4074,Z88,Z88⟩,Z1221,Z2409,Z3312⟩,⟨⟨Z459,Z4159,Z459,Z459⟩,Z1553,Z2654,Z3716⟩,⟨Z728,(R u37 (R Z1888 u5 5) 37),Z2814,(R Z3902 u27 27)⟩,⟨Z981,(R u121 Z2109 121),(R u57 Z3011 57),Z4004⟩⟩,⟨⟨⟨Z139,Z4095,Z139,Z139⟩,(R Z1314 u28 28),Z2434,Z3385⟩,⟨(R u76 Z539 76),Z1598,Z2673,Z3783⟩,⟨Z785,(R u101 Z1932 101),Z2858,Z3947⟩,⟨(R u85 Z1062 85),(R u44 Z2229 44),(R u121 Z3144 121),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4113 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u92 (R u76 Z1440 76) 92),Z2562,Z3512⟩,⟨(R u92 (R u76 Z594 76) 92),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2720 21) 37),Z3825⟩,⟨Z819,(R u101 Z1987 101),Z2911,(R Z3965 u27 27)⟩,⟨(R u85 Z1107 85),Z2333,(R Z3210 u122 122),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4061 u27 27),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,Z2375,Z3298⟩,⟨⟨Z403,Z4145,Z403,Z403⟩,Z1518,Z2639,Z3617⟩,⟨Z684,Z1811,Z2795,Z3879⟩,⟨Z906,Z2046,(R u121 Z2944 121),Z3990⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4078,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1229,Z2414,Z3321⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4163,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1562,Z2658,Z3727⟩,⟨Z748,(R u101 Z1894 101),Z2829,Z3909⟩,⟨Z989,(R (R u106 Z2168 106) u122 122),(R u92 Z3096 92),Z4010⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4099,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1393 u123 123),Z2471,Z3445⟩,⟨(R u76 Z544 76),Z1603,Z2678,Z3792⟩,⟨Z797,(R u101 Z1937 101),(R Z2881 u64 64),Z3952⟩,⟨(R u85 Z1069 85),Z2276,Z3178,Z4027⟩⟩,⟨⟨⟨Z309,Z4127,Z309,Z309⟩,(R u85 Z1481 85),Z2579,Z3522⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3832⟩,⟨Z830,(R u101 Z1997 101),(R u57 Z2918 57),Z3971⟩,⟨(R u85 Z1111 85),Z2345,(R Z3234 u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4065,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1195,Z2388,Z3302⟩,⟨⟨(R u1 Z411 1),Z4149,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1536,(R Z2646 u123 123),Z3632⟩,⟨Z697,(R Z1815 u100 100),Z2799,Z3883⟩,⟨Z936,Z2057,(R u57 Z2950 57),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u121 Z1274 121),Z2418,Z3328⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4167,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1579 u27 27),Z2662,Z3752⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),Z2841,Z3917⟩,⟨(R Z1013 u28 28),(R u44 Z2179 44),(R u57 Z3111 57),Z4014⟩⟩,⟨⟨⟨Z247,(R Z4105 u100 100),Z247,Z247⟩,(R u92 (R u76 Z1428 76) 92),(R Z2484 u108 108),Z3488⟩,⟨(R u76 Z548 76),(R (R Z1629 u28 28) u64 64),Z2691,Z3814⟩,⟨(R u76 Z808 76),Z1957,Z2888,Z3957⟩,⟨(R u21 Z1080 21),(R u101 Z2310 101),(R Z3182 u64 64),Z4031⟩⟩,⟨⟨⟨Z332,Z4131,Z332,Z332⟩,Z1496,(R Z2591 u122 122),Z3563⟩,⟨(R Z643 u5 5),(R u106 Z1755 106),Z2766,Z3859⟩,⟨(R u21 (R u1 Z849 1) 21),Z2009,(R u57 Z2922 57),Z3977⟩,⟨(R u21 Z1131 21),Z2359,Z3246,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4053 u27 27) u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u106 Z2368 106),(R Z3263 u123 123)⟩,⟨⟨Z346,Z4136,Z346,Z346⟩,Z1511,Z2615,Z3570⟩,⟨Z656,Z1773,Z2777,Z3866⟩,⟨Z883,Z2024,(R u57 Z2927 57),Z3982⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4071,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,Z2401,Z3308⟩,⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1546,Z2651,Z3668⟩,⟨Z720,(R u44 Z1835 44),Z2811,Z3897⟩,⟨(R Z962 u27 27),(R u121 (R u106 Z2100 106) 121),(R u57 Z3001 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1310 u28 28),Z2427,Z3347⟩,⟨(R u106 Z505 106),Z1592,Z2667,Z3776⟩,⟨Z777,(R u37 Z1911 37),Z2852,Z3944⟩,⟨(R u21 Z1045 21),(R (R Z2221 u108 108) u123 123),(R u121 Z3137 121),Z4019⟩⟩,⟨⟨⟨Z288,(R Z4110 u100 100),Z288,Z288⟩,(R u92 (R u76 Z1436 76) 92),(R u121 Z2516 121),Z3508⟩,⟨Z558,Z1659,(R u37 (R u21 Z2710 21) 37),Z3821⟩,⟨(R u76 Z814 76),(R u37 Z1974 37),Z2908,Z3962⟩,⟨(R u85 Z1103 85),(R u101 Z2322 101),(R Z3206 u122 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4058 u27 27),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1169 85),(R u106 Z2372 106),Z3294⟩,⟨⟨Z379,Z4140,Z379,Z379⟩,Z1515,Z2626,Z3614⟩,⟨(R Z670 u69 69),Z1808,Z2792,Z3875⟩,⟨Z898,Z2029,(R u121 Z2941 121),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4075,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1222,Z2411,Z3314⟩,⟨⟨Z465,Z4160,Z465,Z465⟩,Z1556,Z2655,Z3719⟩,⟨Z731,(R u101 Z1889 101),Z2815,Z3904⟩,⟨Z982,(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3013 57),Z4006⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,(R u92 Z1325 92),Z2435,Z3395⟩,⟨(R u76 Z541 76),Z1599,Z2674,Z3784⟩,⟨Z787,(R u101 Z1933 101),Z2859,Z3948⟩,⟨(R u85 Z1065 85),(R u44 Z2231 44),(R u121 Z3150 121),Z4024⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4124,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u92 Z1442 92),Z2563,Z3515⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2736 85) 101),Z3826⟩,⟨(R u76 Z820 76),(R u101 Z1988 101),(R u57 Z2914 57),Z3966⟩,⟨(R u85 Z1108 85),Z2339,Z3211,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4062 u27 27),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1187,Z2379,Z3299⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,Z1519,(R Z2641 u123 123),Z3618⟩,⟨Z689,(R Z1812 u100 100),Z2796,Z3880⟩,⟨Z922,Z2051,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4079 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1235,Z2415,Z3322⟩,⟨⟨(R u106 Z492 106),Z4164,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1563,Z2659,Z3729⟩,⟨Z749,(R u101 Z1895 101),Z2837,Z3910⟩,⟨Z990,(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4011⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4101,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u92 Z1421 92),Z2475,Z3452⟩,⟨(R u76 Z545 76),Z1606,Z2680,Z3793⟩,⟨(R u76 Z804 76),(R u101 Z1938 101),(R Z2884 u64 64),Z3953⟩,⟨(R u85 Z1073 85),(R u37 Z2278 37),(R Z3179 u64 64),Z4028⟩⟩,⟨⟨⟨Z317,Z4128,Z317,Z317⟩,(R u85 Z1487 85),Z2586,Z3524⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),Z2753,Z3833⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1998 101),(R u57 Z2919 57),Z3972⟩,⟨(R u85 Z1112 85),Z2349,(R Z3235 u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1197,Z2392,Z3304⟩,⟨⟨(R u65 Z434 65),Z4150,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1539,Z2647,Z3654⟩,⟨Z698,(R u44 Z1823 44),Z2802,Z3884⟩,⟨Z942,(R Z2060 u100 100),(R u57 Z2951 57),Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1277 121),Z2420,Z3331⟩,⟨(R u76 Z499 76),Z1583,Z2663,Z3756⟩,⟨Z772,Z1905,Z2842,Z3940⟩,⟨(R Z1014 u28 28),Z2196,(R u57 Z3112 57),Z4015⟩⟩,⟨⟨⟨Z261,(R Z4106 u100 100),Z261,Z261⟩,(R u92 Z1429 92),Z2485,Z3489⟩,⟨Z550,(R Z1630 u64 64),(R Z2696 u100 100),Z3816⟩,⟨(R u76 Z809 76),Z1958,Z2893,Z3958⟩,⟨(R u21 Z1081 21),(R u101 Z2311 101),Z3183,Z4032⟩⟩,⟨⟨⟨Z334,Z4132,Z334,Z334⟩,Z1500,(R Z2592 u122 122),Z3564⟩,⟨Z645,(R u106 Z1756 106),Z2767,Z3860⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,(R u57 Z2923 57),Z3978⟩,⟨(R u21 Z1133 21),(R u106 Z2361 106),(R Z3258 u123 123),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4055 u27 27),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),Z2369,Z3291⟩,⟨⟨(R Z349 u69 69),Z4137,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1512,Z2616,Z3591⟩,⟨(R Z665 u69 69),Z1774,Z2778,Z3868⟩,⟨Z894,Z2025,(R u57 Z2929 57),Z3983⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1216,Z2402,Z3309⟩,⟨⟨(R u65 Z450 65),Z4157,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1547,Z2652,Z3670⟩,⟨Z723,(R u44 Z1836 44),Z2812,Z3898⟩,⟨Z971,(R u121 Z2102 121),(R u57 Z3002 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1311 u28 28),Z2428,Z3349⟩,⟨Z512,Z1596,Z2668,Z3778⟩,⟨Z780,(R u37 Z1913 37),Z2855,(R Z3945 u27 27)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2222 u123 123),(R u121 Z3138 121),Z4020⟩⟩,⟨⟨⟨Z289,(R Z4111 u100 100),Z289,Z289⟩,(R u92 (R u76 Z1437 76) 92),Z2541,Z3509⟩,⟨(R u76 Z592 76),(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2716 21) 37),Z3823⟩,⟨(R u76 Z816 76),(R u101 Z1985 101),Z2909,Z3963⟩,⟨(R u85 Z1104 85),Z2325,(R Z3207 u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4059 u27 27),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u106 Z2373 106),Z3295⟩,⟨⟨Z400,Z4141,Z400,Z400⟩,Z1516,Z2630,Z3615⟩,⟨Z671,Z1809,Z2793,Z3876⟩,⟨Z899,Z2030,(R u121 Z2942 121),Z3987⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4076,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1224,Z2412,Z3317⟩,⟨⟨Z476,Z4161,Z476,Z476⟩,Z1557,Z2656,Z3725⟩,⟨Z733,(R u101 Z1890 101),Z2823,(R Z3906 u100 100)⟩,⟨Z983,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3052,Z4008⟩⟩,⟨⟨⟨Z151,Z4097,Z151,Z151⟩,(R Z1339 u122 122),(R Z2459 u64 64),Z3412⟩,⟨(R u76 Z542 76),Z1600,Z2675,Z3786⟩,⟨Z791,(R u101 Z1934 101),Z2863,(R Z3949 u100 100)⟩,⟨(R u85 Z1066 85),(R u44 Z2240 44),Z3155,Z4025⟩⟩,⟨⟨⟨Z305,Z4125,Z305,Z305⟩,Z1470,Z2565,Z3517⟩,⟨(R u92 (R u76 Z599 76) 92),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨(R u76 Z821 76),(R u101 Z1995 101),(R u57 Z2915 57),Z3968⟩,⟨(R u85 Z1109 85),Z2343,(R Z3232 u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4063 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1193,Z2382,Z3300⟩,⟨⟨Z405,Z4147,Z405,Z405⟩,Z1530,(R Z2642 u123 123),Z3619⟩,⟨Z694,(R Z1813 u100 100),Z2797,Z3881⟩,⟨Z925,Z2052,(R u57 Z2947 57),Z3992⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4080 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1242 57),Z2416,Z3325⟩,⟨⟨(R u106 Z495 106),Z4165,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1569,Z2660,Z3730⟩,⟨Z756,(R u101 Z1898 101),Z2838,Z3913⟩,⟨Z1001,Z2170,Z3105,Z4012⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4102,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u92 (R u76 Z1423 76) 92),(R Z2482 u108 108),Z3456⟩,⟨(R u76 Z546 76),(R Z1627 u28 28),Z2684,Z3797⟩,⟨Z805,(R u101 Z1939 101),(R Z2885 u64 64),Z3954⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z2281 37),(R Z3180 u64 64),Z4029⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4129,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1490 85),(R Z2588 u122 122),Z3525⟩,⟨Z621,Z1712,Z2764,Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1999 101),(R u57 Z2920 57),Z3973⟩,⟨Z1129,(R u106 Z2356 106),(R Z3236 u64 64),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z4067 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1199,Z2394,Z3305⟩,⟨⟨(R u65 Z437 65),Z4151,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1541,Z2648,Z3661⟩,⟨Z709,(R u44 Z1829 44),Z2803,Z3885⟩,⟨Z943,(R Z2086 u42 42),(R u57 Z2953 57),Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1282,Z2421,Z3337⟩,⟨(R u106 (R u76 Z500 76) 106),Z1588,Z2664,Z3759⟩,⟨Z773,(R u37 Z1906 37),Z2849,Z3941⟩,⟨(R Z1015 u28 28),(R (R Z2217 u108 108) u123 123),(R u57 Z3117 57),Z4016⟩⟩,⟨⟨⟨Z262,(R Z4107 u100 100),Z262,Z262⟩,(R u92 (R u76 Z1430 76) 92),(R Z2486 u108 108),Z3498⟩,⟨Z554,(R (R Z1631 u28 28) u64 64),(R Z2697 u100 100),Z3817⟩,⟨(R u76 Z810 76),(R u37 Z1960 37),Z2903,Z3959⟩,⟨(R u21 Z1083 21),(R u101 Z2316 101),(R Z3184 u64 64),Z4033⟩⟩,⟨⟨⟨Z335,Z4133,Z335,Z335⟩,Z1501,(R Z2593 u122 122),Z3566⟩,⟨Z647,(R u106 Z1758 106),Z2768,Z3861⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,(R u57 Z2924 57),Z3979⟩,⟨(R u21 Z1142 21),(R u106 Z2362 106),(R Z3259 u123 123),(R Z4050 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4056 u27 27),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2370,Z3292⟩,⟨⟨(R Z352 u69 69),Z4138,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1513,Z2618,Z3596⟩,⟨(R Z668 u69 69),Z1775,Z2790,Z3873⟩,⟨Z896,Z2026,(R u121 Z2939 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1218,Z2404,Z3310⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,Z1548,Z2653,Z3703⟩,⟨Z724,Z1841,Z2813,Z3901⟩,⟨Z972,(R u121 Z2106 121),(R u57 Z3010 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1312 u28 28),Z2432,Z3351⟩,⟨Z530,Z1597,Z2672,Z3780⟩,⟨Z781,(R u37 Z1915 37),Z2856,Z3946⟩,⟨(R u85 Z1060 85),(R u44 Z2228 44),(R u121 Z3143 121),Z4021⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4112 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u92 (R u76 Z1439 76) 92),Z2560,Z3510⟩,⟨(R u76 Z593 76),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2719 21) 37),Z3824⟩,⟨Z818,(R u101 Z1986 101),Z2910,Z3964⟩,⟨(R u85 Z1106 85),Z2329,(R Z3209 u122 122),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4060 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),(R u106 Z2374 106),Z3296⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,Z1517,Z2636,Z3616⟩,⟨Z678,Z1810,Z2794,Z3878⟩,⟨Z901,Z2045,(R u121 Z2943 121),Z3988⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4077,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1226,Z2413,Z3318⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4162,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1561,Z2657,Z3726⟩,⟨Z747,(R u101 Z1891 101),Z2824,Z3908⟩,⟨Z985,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3074 u28 28) u64 64),Z4009⟩⟩,⟨⟨⟨Z160,Z4098,Z160,Z160⟩,(R u92 Z1372 92),Z2470,Z3441⟩,⟨(R u76 Z543 76),Z1601,Z2677,Z3787⟩,⟨Z793,(R u101 Z1936 101),(R Z2880 u64 64),Z3951⟩,⟨(R u85 Z1068 85),(R u44 (R (R Z2247 u12 12) u42 42) 44),Z3158,Z4026⟩⟩,⟨⟨⟨Z308,Z4126,Z308,Z308⟩,(R u85 Z1475 85),Z2567,Z3521⟩,⟨(R u92 (R u76 Z603 76) 92),(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨(R u76 Z822 76),(R u101 Z1996 101),(R u57 Z2916 57),(R Z3969 u100 100)⟩,⟨(R u85 Z1110 85),Z2344,(R Z3233 u64 64),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4064 u27 27),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1194,Z2385,Z3301⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1533,(R Z2644 u123 123),Z3620⟩,⟨Z696,(R Z1814 u100 100),Z2798,Z3882⟩,⟨Z930,Z2053,(R u57 Z2948 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨Z113,Z4083,Z113,Z113⟩,(R u57 Z1245 57),Z2417,Z3327⟩,⟨⟨(R u76 Z496 76),Z4166,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1573,Z2661,Z3732⟩,⟨Z760,(R u101 Z1901 101),Z2840,Z3915⟩,⟨(R Z1011 u28 28),(R u44 Z2175 44),(R u57 Z3106 57),Z4013⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4104 u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,(R u92 (R u76 Z1426 76) 92),(R Z2483 u108 108),Z3460⟩,⟨(R u76 Z547 76),(R (R Z1628 u28 28) u64 64),Z2686,Z3810⟩,⟨Z807,(R u101 Z1941 101),Z2887,Z3956⟩,⟨Z1076,(R u101 Z2304 101),(R Z3181 u64 64),Z4030⟩⟩,⟨⟨⟨Z331,Z4130,Z331,Z331⟩,(R u85 Z1493 85),(R Z2589 u122 122),Z3528⟩,⟨Z622,(R Z1734 u42 42),Z2765,Z3858⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z2000 101),(R u57 Z2921 57),Z3976⟩,⟨(R u21 Z1130 21),Z2358,Z3239,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1200,Z2398,Z3306⟩,⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1542,Z2649,Z3663⟩,⟨Z718,Z1831,Z2804,Z3886⟩,⟨Z946,(R u121 (R u106 Z2093 106) 121),(R u57 Z2955 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4087,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2425,Z3339⟩,⟨(R u106 (R u76 Z501 76) 106),Z1589,Z2665,Z3762⟩,⟨Z775,(R u37 Z1907 37),Z2850,Z3942⟩,⟨(R u92 Z1020 92),(R (R Z2219 u108 108) u123 123),(R u57 Z3118 57),Z4017⟩⟩,⟨⟨⟨Z285,(R Z4108 u100 100),Z285,Z285⟩,(R u92 (R u76 Z1432 76) 92),(R Z2487 u108 108),Z3501⟩,⟨Z555,(R (R Z1632 u28 28) u64 64),(R Z2698 u100 100),Z3818⟩,⟨Z812,(R u37 Z1961 37),Z2906,Z3960⟩,⟨(R u21 Z1085 21),(R u101 Z2317 101),Z3187,(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z343,Z4134,Z343,Z343⟩,Z1504,Z2594,Z3568⟩,⟨Z648,(R Z1761 u100 100),Z2771,Z3862⟩,⟨(R u85 (R u65 Z873 65) 85),Z2019,(R u57 Z2925 57),Z3980⟩,⟨(R u21 Z1144 21),(R u106 Z2366 106),(R Z3260 u123 123),(R Z4051 u27 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
