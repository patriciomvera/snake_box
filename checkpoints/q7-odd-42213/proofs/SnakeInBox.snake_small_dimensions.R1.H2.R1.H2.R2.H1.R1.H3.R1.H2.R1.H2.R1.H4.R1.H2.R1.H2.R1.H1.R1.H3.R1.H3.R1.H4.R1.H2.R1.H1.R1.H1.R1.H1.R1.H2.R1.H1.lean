import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 105563317338136) (lf 141838207991812) (lf 141838207991812)) (lf 125906229502117) (lf 12027736550504854511622) (lf 62129856897071)) (node (node (lf 6198790635083801870468) (lf 138553766936676) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288702989) (lf 16040714439) (lf 16712122600)) (node (lf 17044108140563) (lf 93091568025198314593337380) (lf 2056411) (lf 3359007)) (node (lf 10477894764999764770828) (lf 106115557187741) (lf 9076870068535266394278) (lf 3391835))) (node (node (node (lf 11074117765) (lf 100066161770526) (lf 11074117765) (lf 11074117765)) (lf 10846928735012546469894) (lf 44535120453641) (lf 1085498367650955440)) (node (lf 96216999387271) (lf 1433647) (lf 132505178595473) (lf 16980484285)) (node (lf 100615582834835) (lf 93696104703966975552176150) (lf 53332690001951) (lf 3326251)) (node (lf 8191210140627843104918) (lf 11732417495893935570990) (lf 66528037642341) (lf 3375461))) (node (node (node (lf 13355786375) (lf 1474612) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 745549) (lf 2056439)) (node (lf 1812111379) (lf 26941189333009) (lf 14430134419) (lf 3260675)) (node (lf 7895918115861830975622) (lf 31339772715033) (lf 6510338129) (lf 3522871)) (node (lf 88521357598865) (lf 106115557105825) (lf 136904835915977) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957412) (lf 15906480325) (lf 7852564533)) (node (lf 29139004465157) (lf 132503030800529) (lf 1108007568553853078) (lf 3260687)) (node (lf 720660063086346376) (lf 12685107379) (lf 107598678076773038304034852) (lf 3408201)) (node (lf 1351717) (lf 15369576645) (lf 68726792429645) (lf 3187075)))) (node (node (node (node (lf 9798992004) (lf 131951596797976) (lf 9798992004) (lf 9798992004)) (lf 1026919682631073957) (lf 127008023060679) (lf 132507191861423)) (node (node (lf 24740957921293) (lf 136355548954736) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 1712209) (lf 2040040)) (node (lf 30238650343447) (lf 93091568025198314593222676) (lf 2072795) (lf 3211559)) (node (lf 10805813397) (lf 106115557138605) (lf 9076870067985174806694) (lf 3244383))) (node (node (node (lf 1105927) (lf 123155906297886) (lf 1105927) (lf 1105927)) (lf 96218610196615) (lf 99135754527527676485861384) (lf 958547)) (node (lf 113811198713999) (lf 7449485359) (lf 132505178579089) (lf 8389599297)) (node (lf 118208171548823) (lf 135801968320663) (lf 12913153249393756454942) (lf 3244337)) (node (lf 18144022470673) (lf 106115691372719) (lf 66527500738601) (lf 3539301))) (node (node (node (lf 7305658333200028598407) (lf 123157516910646) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826477860678582308) (lf 1794253) (lf 2056419)) (node (lf 12013707411) (lf 91882494649641645491191824) (lf 1761367) (lf 3350935)) (node (lf 13745439023113) (lf 35737953542169) (lf 15101206689) (lf 3277119)) (node (lf 123705863954577) (lf 869299194305052832) (lf 132506789388489) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 123159664394326) (lf 92919001325703) (lf 92919001325703)) (lf 1044931881915941000) (lf 5436465223) (lf 8121147447)) (node (lf 99516339626131) (lf 3959857203) (lf 53332287348761) (lf 3277077)) (node (lf 87971199090824) (lf 9224227824150620029082) (lf 130307497435301) (lf 3162443)) (node (lf 55528894308389) (lf 15369543813) (lf 139104396091621) (lf 3539325)))) (node (node (node (node (lf 2483200005) (lf 100066027552796) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 118211393151111) (lf 7584211025)) (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 15906250925) (lf 62128917192777) (lf 16980599003)) (node (lf 47832447000599) (lf 99517749035156) (lf 1843357) (lf 3408169)) (node (lf 34636696870935) (lf 139101174472877) (lf 57731273498697) (lf 3375457))) (node (node (node (lf 4764852231) (lf 1294366) (lf 4764852231) (lf 4764852231)) (lf 127004935774343) (lf 128106595147913) (lf 974931)) (node (lf 44533509398543) (lf 91277957943850287122137102) (lf 8855446076609906966672) (lf 8121098337)) (node (lf 100615985488019) (lf 1107986125593821334) (lf 123710025162959) (lf 3391797)) (node (lf 18143888220177) (lf 105015642808479) (lf 62129453998121) (lf 3457383))) (node (node (node (lf 40133852209159) (lf 109964048269376) (lf 40133852209159) (lf 40133852209159)) (lf 97318121824421) (lf 7315529805) (lf 1859763)) (node (lf 7748434236364146507923) (lf 132504104607919) (lf 103366625961301253300994070) (lf 3514795)) (node (lf 84628054144109948558278664) (lf 66524279119897) (lf 194620404039779) (lf 3195205)) (node (lf 123708011454621) (lf 55530505183301) (lf 128108474212521) (lf 3252619))) (node (node (node (lf 92918464454789) (lf 1753174) (lf 92918464454789) (lf 92918464454789)) (lf 163831125229612) (lf 6375989319) (lf 16712130791)) (node (lf 10537345173) (lf 12282405043) (lf 66526963769417) (lf 3473689)) (node (lf 50031738740763) (lf 68723570860061) (lf 1062975421309026468) (lf 3342667)) (node (lf 10773348923201055662084) (lf 56630151028807) (lf 139104396091565) (lf 100065222246416)))) (node (node (node (node (lf 10000343173) (lf 126454307012636) (lf 10000343173) (lf 10000343173)) (lf 56628540153895) (lf 1035945575865442438) (lf 1085498367919587536)) (node (lf 43432789811215) (lf 12684992653) (lf 123709085573321) (lf 2072701)) (node (lf 47832447049751) (lf 34638307581975) (lf 16980222109) (lf 3195179)) (node (lf 86441664369572614550798350) (lf 1564735) (lf 62129454243881) (lf 3490145))) (node (node (node (lf 79187223900077411688054791) (lf 125355600674856) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 819750800968704134) (lf 1044945627757707400) (lf 811091)) (node (lf 7674638256168252850316) (lf 16040452263) (lf 1761491) (lf 3187075)) (node (lf 118208171532423) (lf 31339772813337) (lf 122609976598687) (lf 3359031)) (node (lf 35736342700049) (lf 4362592317) (lf 128108608659657) (lf 3244397))) (node (node (node (lf 40134925950981) (lf 138551351017536) (lf 40134925950981) (lf 40134925950981)) (lf 128104984289445) (lf 1712333) (lf 8121131109)) (node (lf 29139004465171) (lf 106114751766673) (lf 1108007568553951430) (lf 3178765)) (node (lf 84628054252200188107194376) (lf 1531963) (lf 59930162274341) (lf 3211591)) (node (lf 123708011454609) (lf 1459221259950268420) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 110512261111941) (lf 138553498501216) (lf 110512261111941) (lf 110512261111941)) (lf 12483674284) (lf 14966989007) (lf 16577781943)) (node (lf 12147990677) (lf 12282388627) (lf 6376087635) (lf 3375389)) (node (lf 981871590655615122) (lf 68723570810925) (lf 108203214782563847118798886) (lf 3359063)) (node (lf 99517145063557) (lf 56630687948871) (lf 1135039063399170220) (lf 1179664))))) (node (node (node (node (node (lf 1106053) (lf 109961363914776) (lf 1106053) (lf 1106053)) (lf 125905692565637) (lf 118211393167559) (lf 1648379043718479918)) (node (node (lf 7379382255801213173892) (lf 1867876) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 16040845519) (lf 16712122600)) (node (lf 30238247673875) (lf 93091568025198314593337364) (lf 1794203) (lf 3522847)) (node (lf 10478020867438799962132) (lf 139101174472891) (lf 8781695141208057757862) (lf 3539291))) (node (node (node (lf 11074183301) (lf 105563719991326) (lf 11074183301) (lf 11074183301)) (lf 10847144907794660253702) (lf 99135754527527676485877828) (lf 1085497268139327664)) (node (lf 113809185431687) (lf 3288719399) (lf 123709085556937) (lf 139105000063164)) (node (lf 118207768879251) (lf 93696104730989123407757334) (lf 53332689936415) (lf 3440943)) (node (lf 8191210140627843072142) (lf 11732417495893935505438) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 22542605918217) (lf 745551) (lf 2023651)) (node (lf 5570207763) (lf 26941055115281) (lf 1728709) (lf 3285391)) (node (lf 7896026205551422750854) (lf 66524279136297) (lf 6510338081) (lf 3244349)) (node (lf 106113677910169) (lf 869299194305052832) (lf 136904835915945) (lf 3244399))) (node (node (node (lf 84122371432583) (lf 131954818023496) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 1941709) (lf 2023543)) (node (lf 10182836931262867980292) (lf 132504104607889) (lf 9076798001593970114710) (lf 3326223)) (node (lf 87971199107220) (lf 12819325083) (lf 125909316706469) (lf 3424585)) (node (lf 29140078370853) (lf 13490495621) (lf 68726792429613) (lf 3219847)))) (node (node (node (node (lf 1409359877) (lf 1245208) (lf 1409359877) (lf 1409359877)) (lf 1026915284316102788) (lf 118210990497927) (lf 131407076245678)) (node (node (lf 42333143965709) (lf 138554572243056) (lf 42333143965709) (lf 42333143965709)) (lf 11879686309) (lf 53331750412361) (lf 8389615707)) (node (lf 47830836387863) (lf 103915996881045) (lf 1794205) (lf 3227943)) (node (lf 12684861589) (lf 106115557138589) (lf 1908841) (lf 3277151))) (node (node (node (lf 1543577607) (lf 125354929586206) (lf 1543577607) (lf 1543577607)) (lf 127005338443943) (lf 110514274869385) (lf 958515)) (node (lf 113810124955783) (lf 4228243495) (lf 132506252353737) (lf 8389533793)) (node (lf 100615582834823) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3260721)) (node (lf 53328528793629) (lf 106115691372703) (lf 57731139051561) (lf 3359079))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 89464347826474012186542088) (lf 1794255) (lf 2056403)) (node (lf 10403111059) (lf 106114751783081) (lf 48934106488855) (lf 3416479)) (node (lf 31337759301641) (lf 66524816023605) (lf 123709957996704) (lf 3350935)) (node (lf 123708011454623) (lf 106115624206496) (lf 132506789388457) (lf 3482023))) (node (node (node (lf 110511187370119) (lf 125358687682646) (lf 110511187370119) (lf 110511187370119)) (lf 385069) (lf 6376005711) (lf 7986798679)) (node (lf 10537312403) (lf 3557187603) (lf 66526426882121) (lf 3277079)) (node (lf 32437673631771) (lf 1548349) (lf 1062977070778040516) (lf 3195211)) (node (lf 55528088969221) (lf 1026932878649892996) (lf 132507057823949) (lf 3383707)))) (node (node (node (node (lf 4630683653) (lf 105563585773596) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 127008023044231) (lf 7584210993)) (node (node (lf 918820095555379332) (lf 2064508) (lf 918820095555379332) (lf 918820095555379332)) (lf 12684992677) (lf 53331750363153) (lf 16980598971)) (node (lf 30238650327059) (lf 846776247694688404) (lf 2072781) (lf 3457321)) (node (lf 52228882882575) (lf 139101174472861) (lf 57731273498665) (lf 3408225))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 100617059360903) (lf 1044949476249747652) (lf 974899)) (node (lf 82209907356971112272592904) (lf 11879702695) (lf 6107619411) (lf 8120967233)) (node (lf 118208171532435) (lf 1107989974220062870) (lf 123710025162911) (lf 3473717)) (node (lf 35736342732825) (lf 864796144299262110) (lf 66527500509225) (lf 3539303))) (node (node (node (lf 40134925950983) (lf 125357211287616) (lf 40134925950983) (lf 40134925950983)) (lf 92919941079177) (lf 5436448781) (lf 1728691)) (node (lf 1220629) (lf 132503030849681) (lf 103367511432038939215151126) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 66524816023593) (lf 15504023779) (lf 3227973)) (node (lf 106113677861009) (lf 55530236715013) (lf 136905372803273) (lf 3375481))) (node (node (node (lf 110510650499205) (lf 126458870415456) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 7449731143) (lf 16712130775)) (node (lf 99516071190661) (lf 12550840499) (lf 66526963769369) (lf 3490073)) (node (lf 10404369013426366930962) (lf 35738221977629) (lf 1062977070777794724) (lf 3178833)) (node (lf 99517413531813) (lf 56630687899719) (lf 132507057627309) (lf 109960827043856)))) (node (node (node (node (lf 11074084997) (lf 138548935098396) (lf 11074084997) (lf 11074084997)) (lf 56627600613383) (lf 1646665) (lf 1085498367919587504)) (node (lf 9961593105863934074886) (lf 15906349229) (lf 132505178595529) (lf 14020088513050675347516)) (node (lf 47832446984199) (lf 93694038668630720082395158) (lf 1135030266031079580) (lf 3244331)) (node (lf 86441664369572614550765582) (lf 35738356211743) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 1035923583082487942) (lf 1044949476249747592) (lf 811059)) (node (lf 7674638256168252850312) (lf 12819226767) (lf 1794259) (lf 3195139)) (node (lf 118209782210711) (lf 66524279136309) (lf 1008928926708908190) (lf 3408183)) (node (lf 53328528744465) (lf 106115691421873) (lf 136905372803303) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 1572928) (lf 22541666230281) (lf 22541666230281)) (lf 128104447385737) (lf 15906513101) (lf 8121131061)) (node (lf 15944596496389) (lf 132504104607917) (lf 999917328870719638) (lf 3244301)) (node (lf 88520954929301) (lf 4228358203) (lf 107598678076773038304280644) (lf 3227975)) (node (lf 7084274890716363292816) (lf 13758963909) (lf 8855486620552901755048) (lf 3473785))) (node (node (node (lf 92919001391241) (lf 1835104) (lf 92919001391241) (lf 92919001391241)) (lf 1417261) (lf 16040730831) (lf 16577650871)) (node (lf 12147925125) (lf 1482805) (lf 6376087579) (lf 3391773)) (node (lf 981886983952629915) (lf 68723570810909) (lf 108203214755541699262988326) (lf 3473751)) (node (lf 125906229469349) (lf 56630687883271) (lf 1135037413527748780) (lf 86871619387416))))) (node (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 127007486189767) (lf 132507192058063)) (node (node (lf 7379454313395251101828) (lf 131956831289446) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234853) (lf 14966972559) (lf 2040054)) (node (lf 47830433718291) (lf 93091568007182266614972436) (lf 16846119067) (lf 3227941)) (node (lf 10478020867438799962124) (lf 103916399665309) (lf 9076843046387410583718) (lf 3162463))) (node (node (node (lf 13221798021) (lf 109961766567966) (lf 13221798021) (lf 13221798021)) (lf 10847144912193109417990) (lf 99135754527523827993837576) (lf 974965)) (node (lf 96217938927759) (lf 4228259887) (lf 132505178579145) (lf 8389599345)) (node (lf 87421443301511) (lf 100617327796375) (lf 52232909938719) (lf 3178801)) (node (lf 1318945) (lf 106115691405495) (lf 62129454227497) (lf 3457381))) (node (node (node (lf 13355901063) (lf 109963377180726) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 181425459019852) (lf 2023635)) (node (lf 82814444134824463330082835) (lf 62126769446953) (lf 1613973) (lf 3293443)) (node (lf 1253401) (lf 66524279136281) (lf 12986944728738332016672) (lf 3162431)) (node (lf 123705863954585) (lf 106115624304816) (lf 128108608430249) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 138551887888456) (lf 92918464454791) (lf 92918464454791)) (lf 1044928033423917192) (lf 15906480269) (lf 8121147495)) (node (lf 99516071190675) (lf 1466419) (lf 53332287348809) (lf 3522833)) (node (lf 84122707067016) (lf 12550824091) (lf 130307766132901) (lf 3457353)) (node (lf 55528357437477) (lf 125907571875973) (lf 13429734148748914294828) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (lf 1026919682362613892) (lf 127007083520135) (lf 1974385)) (node (node (lf 9887797121270329483268) (lf 1966192) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12685025453) (lf 53331750412305) (lf 8389615675)) (node (lf 30238247673863) (lf 103366241173668) (lf 1843405) (lf 3309863)) (node (lf 1302559) (lf 139101174472885) (lf 62129454243941) (lf 3318163))) (node (node (node (lf 2617319431) (lf 126454441230366) (lf 2617319431) (lf 2617319431)) (lf 100616656707719) (lf 128107132035271) (lf 1007735)) (node (lf 783713206245908614) (lf 7449468967) (lf 132505178546321) (lf 8389533761)) (node (lf 118207768879239) (lf 1107989974220161190) (lf 123710025195735) (lf 3326257)) (node (lf 18144022437905) (lf 106115691307167) (lf 66528037642313) (lf 3408231))) (node (node (node (lf 22541129293831) (lf 126456051843126) (lf 22541129293831) (lf 22541129293831)) (lf 89464347826477860678582280) (lf 14631420108) (lf 2056371)) (node (lf 12013723795) (lf 132503030849705) (lf 52232641372183) (lf 3449251)) (node (lf 31338296188949) (lf 31339638497305) (lf 1859683) (lf 3547567)) (node (lf 106113677893785) (lf 106115489988768) (lf 136904835899593) (lf 3391859))) (node (node (node (lf 110512261111943) (lf 126458199326806) (lf 110512261111943) (lf 110512261111943)) (lf 483373) (lf 7449747535) (lf 7986798647)) (node (lf 12147925139) (lf 3959873587) (lf 48934106505241) (lf 3375385)) (node (lf 50029859676187) (lf 33539064504349) (lf 1062977070778040484) (lf 3244363)) (node (lf 55528894341157) (lf 1630279) (lf 132507057823917) (lf 85771570872336)))) (node (node (node (node (lf 4630814725) (lf 123155772080156) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 963883583378350214) (lf 7584194609)) (node (lf 918828892453707908) (lf 11611185293) (lf 62127843385361) (lf 16846119099)) (node (lf 47832446984211) (lf 103366241058964) (lf 1679517) (lf 3522857)) (node (lf 86441664234464075638292494) (lf 139100905971885) (lf 66528037642343) (lf 3440993))) (node (node (node (lf 4764917767) (lf 109962437656616) (lf 4764917767) (lf 4764917767)) (lf 127005875364007) (lf 936859236700815496) (lf 1007715)) (node (lf 6493974569610265067656) (lf 12819243183) (lf 5839151123) (lf 7584096321)) (node (lf 118209782145171) (lf 35737953558581) (lf 123710025097375) (lf 3506485)) (node (lf 53328528777241) (lf 860289795624386718) (lf 132506789404901) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 126456722931776) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 7315497029) (lf 1126035161941164210)) (node (lf 15944596496403) (lf 106114751766697) (lf 103367511405016791359471638) (lf 3358983)) (node (lf 84628054252196339615170568) (lf 66524816023577) (lf 15436906723) (lf 3293509)) (node (lf 123705863905425) (lf 55530505150469) (lf 136905372803241) (lf 3408249))) (node (node (node (lf 92919001325701) (lf 131956428636256) (lf 92919001325701) (lf 92919001325701)) (lf 1532077) (lf 7449862223) (lf 16712130743)) (node (lf 10268876933) (lf 12148170899) (lf 66526426767385) (lf 3522841)) (node (lf 10404369013426501148690) (lf 68723839311925) (lf 1892455) (lf 3211601)) (node (lf 95119098552453) (lf 47833655336967) (lf 139104127590573) (lf 125353990062096)))) (node (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 44535120453701) (lf 8892402629997261095088)) (node (lf 9961593105864873598982) (lf 15906218125) (lf 132506252353743) (lf 16980599021)) (node (lf 84023517438318590189256710) (lf 93696104730989123407855654) (lf 1826911) (lf 3260715)) (node (lf 88521357615255) (lf 34638576148511) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 10134560903) (lf 1376296) (lf 10134560903) (lf 10134560903)) (lf 1035927981531652230) (lf 1044949476249731208) (lf 679987)) (node (lf 7674638256168252833928) (lf 16040583343) (lf 1728659) (lf 3227907)) (node (lf 118209782145159) (lf 35737953558569) (lf 1004422578034032798) (lf 3473719)) (node (lf 53330676293657) (lf 106115691421857) (lf 132506789404873) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 128104984289417) (lf 14027432077) (lf 8389566565)) (node (lf 29139004497941) (lf 106114751733905) (lf 1108007568553951382) (lf 3162383)) (node (lf 88520954929289) (lf 4228341787) (lf 107598678076773038304280612) (lf 3342663)) (node (lf 8264866511433774596240) (lf 125907840344261) (lf 1941613) (lf 3506553))) (node (node (node (lf 110512261177481) (lf 126459138850916) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 14027448463) (lf 2039929)) (node (lf 6641530511650192507012) (lf 31339638464533) (lf 12765696389844703002650) (lf 3473693)) (node (lf 981886983818403986) (lf 95509714830349899919687724) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 125905424130181) (lf 12027664488512367419398) (lf 1957999) (lf 92369177608216))))) (node (node (node (node (node (lf 1204359) (lf 126454038577176) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 113812943986823) (lf 132507192058031)) (node (node (lf 7379454317793297612932) (lf 1884262) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7315365933) (lf 8781650092566125265038) (lf 16712122600)) (node (lf 17044108140551) (lf 93091568025196665124454420) (lf 1843419) (lf 3162407)) (node (lf 10478020867438799912972) (lf 139100906021045) (lf 9076870068535266164902) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 117658348077086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 100617059377319) (lf 99135754527527676485877768) (lf 958563)) (node (lf 113810124972175) (lf 3288719375) (lf 123709085556881) (lf 8389599329)) (node (lf 100615985504407) (lf 105015642742935) (lf 52232641437727) (lf 3211569)) (node (lf 18144022470681) (lf 106115691405471) (lf 66527500738633) (lf 3506533))) (node (node (node (lf 13356032135) (lf 117659958689846) (lf 13356032135) (lf 13356032135)) (lf 26940786647049) (lf 1695949) (lf 2023603)) (node (lf 10134659219) (lf 62125695639569) (lf 14094467220) (lf 3326211)) (node (lf 18143619768341) (lf 35737953542185) (lf 15101321425) (lf 3244351)) (node (lf 106113677910161) (lf 106115624304800) (lf 136905372803301) (lf 3309935))) (node (node (node (lf 110510650499207) (lf 1638472) (lf 110510650499207) (lf 110510650499207)) (lf 1044931881915957384) (lf 1695823) (lf 8121147479)) (node (lf 10268876947) (lf 3691421747) (lf 66526963769431) (lf 3391763)) (node (lf 87971199107208) (lf 16845856923) (lf 128108474179749) (lf 3490121)) (node (lf 29139809902597) (lf 15369609413) (lf 13429788193594314162220) (lf 3416479)))) (node (node (node (node (lf 1409392645) (lf 92369446043676) (lf 1409392645) (lf 1409392645)) (lf 1026919682631049348) (lf 127008023109831) (lf 7584211053)) (node (node (lf 86321394720901) (lf 138555109113976) (lf 86321394720901) (lf 86321394720901)) (lf 11879686285) (lf 53331750395921) (lf 8255135803)) (node (lf 47830433718279) (lf 103366241173652) (lf 2072801) (lf 3375401)) (node (lf 52231030448159) (lf 106115557073053) (lf 66527500755045) (lf 3342687))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 127005875314855) (lf 114912455614601) (lf 974947)) (node (lf 1187857) (lf 7449600047) (lf 132506252353681) (lf 8389402689)) (node (lf 118209782161559) (lf 1107989974220161174) (lf 123710025195679) (lf 3375413)) (node (lf 53328528793625) (lf 105015911309471) (lf 66528037642281) (lf 3424615))) (node (node (node (lf 22541666164743) (lf 1490998) (lf 22541666164743) (lf 22541666164743)) (lf 89464347826477860678565896) (lf 5436448837) (lf 1859795)) (node (lf 14161207443) (lf 106114751783057) (lf 103367511432038939215151174) (lf 3482023)) (node (lf 84626873552489231146975240) (lf 66524279119913) (lf 6913040483) (lf 3178821)) (node (lf 106113677893777) (lf 1613893) (lf 136904835899561) (lf 3539315))) (node (node (node (lf 84122371432581) (lf 136353804124246) (lf 84122371432581) (lf 84122371432581)) (lf 483375) (lf 5436465167) (lf 7986667575)) (node (lf 99516339658901) (lf 3691405331) (lf 66526426882073) (lf 3408153)) (node (lf 32437673615379) (lf 68723570860085) (lf 1044961022799544484) (lf 3293515)) (node (lf 55528894275589) (lf 47834058006599) (lf 139104396091597) (lf 86871082516496)))) (node (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 30239321546759) (lf 1035941177416278150) (lf 132507057856689)) (node (lf 25840603766799) (lf 15906218149) (lf 101553901283135817486237712) (lf 138555311210682)) (node (lf 30238650327047) (lf 1499191) (lf 2072733) (lf 3162411)) (node (lf 86441664369572614550798358) (lf 9298010295745849426076) (lf 62129454243913) (lf 3473761))) (node (node (node (lf 4765048839) (lf 123156577386536) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 8560226109437932765320) (lf 1007667)) (node (lf 7674566190327676371080) (lf 12819226791) (lf 6107586579) (lf 3162371)) (node (lf 100615985488007) (lf 31339772813353) (lf 122610245099679) (lf 3522869)) (node (lf 53328528777233) (lf 1581121) (lf 136904835916005) (lf 3195245))) (node (node (node (lf 40133852209157) (lf 131954281152576) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 14027432133) (lf 8389599349)) (node (lf 29138736029715) (lf 132503030833321) (lf 103367511432038939215052822) (lf 3383707)) (node (lf 84628054252200188107210760) (lf 66524279021593) (lf 1876069) (lf 3342661)) (node (lf 123708011454617) (lf 1459208065542299652) (lf 132506789159081) (lf 3424633))) (node (node (node (lf 110511187370117) (lf 136354475212896) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 14027448519) (lf 16577781975)) (node (lf 12147957909) (lf 12550856883) (lf 1794139) (lf 3244315)) (node (lf 120409073901723) (lf 33538661785629) (lf 108203214782563847118798918) (lf 3244369)) (node (lf 125905692598437) (lf 56629748359175) (lf 1080994217999302828) (lf 138548129792016)))) (node (node (node (node (lf 10000375941) (lf 92369580261406) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 40136939708425) (lf 1085498367919390896)) (node (lf 87420906365063) (lf 8707709976289488437388) (lf 123709085573265) (lf 139105067180221)) (node (lf 87421443301523) (lf 93696104730989123407855638) (lf 53332690034719) (lf 3309867)) (node (lf 8191075032088930599054) (lf 34638307647519) (lf 57731273269289) (lf 3309923))) (node (node (node (lf 11208302727) (lf 125356405981236) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 647245) (lf 111830139851395718072385586)) (node (lf 1543675923) (lf 1450033) (lf 14698602707) (lf 3252619)) (node (lf 6715326495144419672198) (lf 35737953558553) (lf 1843297) (lf 3506487)) (node (lf 106113677910173) (lf 106115691323553) (lf 132506789404841) (lf 3162479))) (node (node (node (lf 40134926016521) (lf 125357748158536) (lf 40134926016521) (lf 40134926016521)) (lf 792726454291169416) (lf 1679557) (lf 8389566517)) (node (lf 29138736029701) (lf 132504104607913) (lf 1108003719927611542) (lf 3244303)) (node (lf 88520954912905) (lf 12819341499) (lf 107598678058756990325784612) (lf 3375433)) (node (lf 8265006124671624773776) (lf 112713432342661) (lf 68727060930661) (lf 3539321))) (node (node (node (lf 110512261243017) (lf 136354743648356) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 14966972615) (lf 113643491687329514818043960)) (node (lf 1237015) (lf 93089501971846011145191444) (lf 1827035) (lf 3522845)) (node (lf 1286173) (lf 106115557187765) (lf 9076870068535266394310) (lf 3359067)) (node (lf 99517413499013) (lf 12027736546106405347334) (lf 62129856897103) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22561f984e5099d 0xcae19586470665 0x1e8a199c2f1065d 0x18c426847a38fce) (w 0x1b5c3bc84d189ae 0x13a426bc1570dda 0x13a426848978a42 0x1fac3bc48998a42)) (q (w 0x15ec31d83209137 0x1b3c36887b10e7e 0x864268877b0efa 0x1b3e33783f30b3e) (w 0x1f92368c7eb0e71 0x19442c047e58fce 0x226c376489d8c8e 0x14d4297844c913f))) (q (q (w 0x18cc31e84d29143 0x464173831e9147 0x47c0928008914b 0x136c32284e0914f) (w 0x1386298840309b7 0x3ec454c3e3098d 0x22b606e83029157 0x59a44cc10b1131)) (q (w 0xeb413c48af838a 0x70c0b348b1874e 0x22d62a785769167 0x224a37dc7e70df5) (w 0x22de34286410d46 0x1a2443385d31119 0x22ee3f1876a9173 0x1a0245ec7eb0f21)))) (q (q (q (w 0x1dea2e0c6710b82 0x1cba3bdc7b10f96 0x176434448bf8da2 0x151445e87789183) (w 0x22f619d83048ef3 0xc123ccc79b0f31 0x137a365c6cb0e62 0x102c26d48c38812)) (q (w 0x1b0e36186e0918b 0xc3a370c5d30d11 0xb5413c48c78c8e 0x232e16f83cc9193) (w 0x22f2466c7390639 0x18ac17f48bd85ce 0x19cc43842ff8612 0x233e32686a28613))) (q (q (w 0x1dba468c0f71081 0x9c4222871f0f1a 0x234e33986848edf 0xc3a46ac6750d09) (w 0x236607688d785ea 0xf1246dc0ed0011 0x1b2439048dd85be 0x1f9c3ea472184e2)) (q (w 0x8b419548df8e62 0x157a471c3ab11c3 0x115c21d48e58c76 0xa2c13c44578872) (w 0x23a63f3873091cf 0xcaa475c79b0e69 0x126422648ed844e 0x1f5e3ec87d691df))))) (q (q (q (q (w 0x1e84478c7eb0f55 0x1914329833091e7 0x23ce479857a91eb 0xed238fc71f04e1) (w 0x99a47bc35f056e 0x182a47cc5c50462 0x118430c48fb8902 0x13fc22f844c88c3)) (q (w 0x5a247ec54b08fe 0x22077c1cd01de 0x134247fc12b0242 0xb7c133490189ce) (w 0x23fc42749038bae 0x7341c983cc920b 0x236e07d88da920f 0x1c42484c4b909b9))) (q (q (w 0x242e12487310fce 0x109a486c3e10add 0x1e5402f86cd0ec6 0x1d8e3e886bc8d9b) (w 0x17e2487c0010e36 0x24462b5856f052e 0x244e1c3839504f1 0x111400087630ed9)) (q (w 0x245617383008ec7 0xc7248bc2f10621 0x1b24363491985ce 0xebc14982788d8f) (w 0xbc41998311061e 0x1df63cd877c8d93 0x7a4124491b8e7e 0x247e17b8278923b)))) (q (q (q (w 0x1862490c3a5078d 0x2292491c6210522 0x248c2fd48a58cde 0x246c19049238c32) (w 0x225e08588969237 0x1bd23b3c79b0ecd 0xe3c45846f58da6 0x24960df83cd0796)) (q (w 0x1af635f86bd0001 0x1fe235fc6d71199 0xacc1e248cd80b6 0x116c2fd4927856e) (w 0x1092494c61b0c42 0x1224310492b8b56 0x24be02d8156925b 0xcba495c0611255))) (q (q (w 0xc32498c235123e 0x1b4c38a493385e2 0x1d0636987408e2b 0x1cda49ac22b04f1) (w 0x243c13846d38da6 0x1c6e38d82708e6f 0x1092487c63b0639 0x1db4222493780c2)) (q (w 0x24e61bf82788edb 0x1cc639887e70ddd 0x1e8c3b0493b82b2 0x24fe3d18710927b) (w 0xc3a043c01b010d 0x1f2c3b249418526 0xc4a4a1c6f10ecb 0x17d42b6494585ca)))))) (q (q (q (q (q (w 0x1ae435b8000928f 0x1ae63e587128d6f 0x246c26a47138de2 0x252608681569237) (w 0x225a4a5c1c70785 0xbdc1b44897835e 0xc8c319831a929b 0xc8e08588208637)) (q (w 0xc824a7c05702b1 0xfa42b7495185ce 0x255606f815892a7 0x16ae0f485ab0495) (w 0x1b5e36b87390641 0x1ce637988eb0605 0x250c0ab46258c4a 0x255e03085aa91d7))) (q (q (w 0x246a4acc7eb0e1d 0x34c0b1491b8cde 0xd9c1b2865492b7 0x111445d878686cb) (w 0x1fc0b443678a56 0x24e61c489389177 0x9224aec8bf0605 0x12e4263495f8e2a)) (q (w 0x258e31d855c92c3 0xd044274965860a 0x18e42bb496791aa 0xb3c49c496989aa) (w 0x1a224b5c3cb078e 0x1594186496d8b8e 0x1a1432086470d46 0xa2c18645658d12)))) (q (q (q (w 0x25be14886a30c9a 0x1dba4b8c8d5109d 0x22424b9c16b02da 0x141c477497586ae) (w 0x259c4ba48ef8a1a 0x19c42dd868292eb 0x25de33886848b77 0x50600280030281)) (q (w 0x137a4bcc53109b1 0x25ee33d81350982 0x224bec4b909bd 0x16c3f9497f826a) (w 0xe3c13c47f380c2 0x1f8c3a8438f8702 0x26062e686868ea3 0x9d4179820b0619))) (q (q (w 0x261646a88909307 0x546213894302a1 0x250e02280470661 0x8ea4c3c6390af5) (w 0xfc0b34989856e 0xcbc4a189889317 0x262609784df0662 0x3cc0b4801b0621)) (q (w 0x263e07b8162931b 0xf2c1e683a9071d 0x9e41c789209323 0x24864c882db05a2) (w 0xc424c9c60f0d35 0x5b427e499581ee 0x26663cd87a6932f 0x60c3bf87eb0df1))))) (q (q (q (q (w 0x5b6259816d132e 0x22c237cc675109d 0x265e1e383cd05b6 0x131a3d8c7cb0f61) (w 0xc3c149820b0ace 0x23444c6823f0622 0x266e323864503ae 0x1134450849d0a95)) (q (w 0x21024cec50d0a0e 0x1a2437c83371336 0x266e42d89751016 0x152a4cfc5330a95) (w 0x1eaa4d0c49d0a62 0xcdc42047ab92b2 0x25c4b94959909e 0x266e4cd86849347))) (q (q (w 0x58a3d2c7cb0f49 0x131a3e5c1670032 0x3d40b489a5803a 0x19c42db8686934f) (w 0xf3416c88b09353 0xb6c13c49ab878e 0xf1c1e683a50752 0x26be11a832c935b)) (q (w 0x224d8c3a504f1 0x6c18a49439286 0x25d440549b38032 0x262e021898a92eb) (w 0x26d62d9859d10c1 0x1a8a4dbc1d702c5 0x239c1e649b98bd2 0x239a4ddc9391266)))) (q (q (q (w 0x1042c248e7856a 0xc5417988e6937b 0x263a473c3cd061e 0xbc44c688ff03ae) (w 0x3dc26348ff83ae 0x26fe1da83c2931f 0x263a4e0c3cf0851 0x118c2fd49c38972)) (q (w 0x271e17a8310938b 0x27262e484ab0c41 0x25ca363c6c70001 0x6a40c181870112) (w 0xedc4cd88908113 0xf2c15e861e8307 0x19dc2c2497385a2 0x272e02f84289337))) (q (q (w 0x213a4e6c2d11271 0x60e47f81830686 0x23fe0b3803f0661 0xf341e583a91271) (w 0x223416387f8939f 0x274e2b3820a93a3 0xcb21d9c35f0765 0xadc19849d58572)) (q (w 0x15e24ebc2f10666 0x19e44d749d98a9e 0x60e0c1885a93b7 0xeca1a9c89106a6) (w 0xc421d9c33313ae 0xc0a149419282 0xcf442749dd800a 0xd4c34286750306))))))) (q (q (q (q (q (q (w 0xcf6159832a8307 0xfcc1a9c54f0af5 0x275c36483b293bf 0x277a1d9c2f1061e) (w 0xf8410546c98cd6 0x277e18884c713af 0x25d24ccc9990de5 0x22c41e541838306)) (q (w 0xcb24f0c1cb12eb 0x1f643d749e38086 0x60e0c188408f5f 0xe0c13c47d9869e) (w 0x9dc1cb49e58722 0x154c2bf427784e6 0xea419e83ca93cf 0x1f663ec8890867b))) (q (q (w 0x133a4d3c645134d 0x23543ec49e987e6 0x1c0e3a687028fb3 0x60c19b87d9109d) (w 0x1f6646a87fe8307 0x26b24f5c6671121 0xf324e7c9cf139a 0xf1a4f6c38905b6)) (q (w 0x224a473c38d11ce 0xbd40a149ef8d4a 0xa5410549f185e2 0x19d419940218042) (w 0x27ce3398680852b 0x22f24fac6750d05 0x4dc47148bd8cb6 0x23e603688f891c7)))) (q (q (q (w 0x2252364c5910d91 0xe544b748958cd6 0x24c633c8930872b 0x5b24b7c1c71355) (w 0x1b14000416d8a4a 0x1aee35d80008d8b 0xe2000c6c10001 0x1b9c06240398daa)) (q (w 0x1b0638b8270818b 0x9c236ac71904e1 0x1c8c15842718e3a 0x1b9e3b484448563) (w 0x111238bc76b0889 0x1dfc27e44458ee2 0x1c763c084fc8e33 0x154227ec78309f9))) (q (q (w 0x1f3431f45518f3e 0x18fe3e7863e8e47 0xe2380c7eb0e01 0x1fac38c40398fd6) (w 0x3163f380c48e33 0x1c8a38ec7e70e39 0x1e6c37947238fce 0x1bfe3a686fe8de7)) (q (w 0x1d12372c74d0dc9 0x1f8436e47458fc2 0x1c1e3f087068dbb 0x1efa3a6c7e10f09) (w 0x1f8436047698fc2 0x1b9e3f086e68d83 0x1aea3b5c7e30f6d 0x1f8c36a46bb8fc6))))) (q (q (q (q (w 0x1c5e3f187168dab 0x1c2a382c7d10e09 0x1f443a9470b8fa2 0x1d6e3e8875a8ea7) (w 0x2395c7c50e55 0x1f1413840018f8a 0x1d563c6875484e3 0x1b8a362c78d0d89)) (q (w 0x1d2c39646e38e96 0x1d2e498832a8e5b 0x25923b8c67b1311 0x7a42b0477f83d2) (w 0x7a447283008f03 0xbac17487368f07 0xbfc18181e70f0b 0x17241f0843c8f1b))) (q (q (w 0x1e8c3c1479b8956 0x10f23c1c66111d2 0x1e7e2e484ab07ca 0x8bc3dbc6790b09) (w 0x1f164ee81648f7f 0x271a3e6c8df0605 0xf3c26347cf83f6 0x1f8607a80088fa3)) (q (w 0x175c21d47e381ce 0xe6c42747e78956 0x24c60fc83108fd7 0x168644185a11119) (w 0x259643385a71105 0x22024c4c6a91125 0x20fa440c6570cb2 0x66a41fc6590cb6)))) (q (q (q (w 0x66c04c81971346 0xb3c16c89b08133 0xf2a4d1c3cd078e 0xb9418f49ab8752) (w 0xad415d80b49363 0x27de011830c938f 0x9e44c1c98305e6 0xf341e38395056a)) (q (w 0xa5c2fb48e791ce 0x191c351830d08c6 0x86c39b49f98c82 0xe3447349fb842a) (w 0xbcc4c1830e91cf 0xb6416782789307 0x93c02580bc85b3 0x27f611f81e10042))) (q (q (w 0x137a4ffc1030d79 0x8644ec4a018c96 0x55c18c824c9407 0xc4a502c7150dea) (w 0x51e06981471362 0xc7a4d8c10d0d8d 0x28260818a0785de 0xbc409d83ab065d)) (q (w 0x1ae43ed4a0b8cf6 0x16bc2d2887e941b 0x213c1d5883090ff 0x284631e831e941f) (w 0xf5a374c0010dd1 0x19642ad855d03d6 0x285601283ea9427 0x285e08180d502a5)))))) (q (q (q (q (q (w 0x10d250cc2190af5 0x3543624a1b880e 0x287e3588890943b 0x2f2510c2170641) (w 0x55a047c08f00e6 0x27fa511c04f020e 0x4f400449ff821a 0xc3c26e802301da)) (q (w 0x213c33d82f1061a 0x42418f4a258972 0x231609c88c4944f 0x285c0ab80db1361) (w 0x177c2ad49b182b2 0xe8c13887489453 0x153c11243a386b6 0x28b606984c69457))) (q (q (w 0x223a4bfc13d12fd 0x41c3b14a2f8d56 0x28ce06981589463 0x13c0ab80330495) (w 0x20ba51ac7150dea 0x1dac3934a379416 0xa0c22882c90bce 0x1b9c3da85e69473)) (q (w 0x28f614184511477 0xa8c51fc0550495 0x1cb43aa82c907ae 0x11542f387bd0f76) (w 0xf22520c2830ab2 0x1b043924a439162 0x4c2b04a458592 0x18ec120831c948f)))) (q (q (q (w 0x1f7c3a0855b0ac2 0x1362524c7d50f46 0x179a525c6770812 0x1b1c3ab4a4d8506) (w 0x29460098a4f87ae 0x2072529c2f1061d 0x1ef44d88a558a2e 0x91419049b18bce)) (q (w 0x295e37a874102ae 0x158452cc01302b1 0x43435d81eb00aa 0x7844a24a5b8206) (w 0x28c6518836694bb 0x297e15282a30635 0x1af2530c2a50639 0x92c080810703d6))) (q (q (w 0x1dcc24b806102ae 0x38a3b9c6e70eda 0x19dc48440e38dd2 0x28ac2af46e9910e) (w 0x282c4184a2b8496 0xd601a857a94c7 0x29964278a6310b5 0x299e15482a313b1)) (q (w 0xbb435d810d14ad 0x29a61648a450e4e 0x1574535c7a50fb5 0x1964332854f0cfe) (w 0x29be49c831494db 0x2764526824114d9 0x299c29586030882 0x196433f87d311e2))))) (q (q (q (q (w 0x11d42bb4a718cca 0x1d343b48a7108e2 0xb2439387250ed6 0x19fc3e988f114ce) (w 0x1d3632c86650a9e 0x1af40f583d50abd 0xd9e295878906ce 0xd9a3b4ca4d1491)) (q (w 0xc6c18e810d0c76 0xb2415282a31412 0x1d04295878b0e56 0xd9e3ea87a30fbe) (w 0x1dac52b8a4d14b5 0xb24522872705da 0x284a395c4410dea 0x1ef42008a4d084e))) (q (q (w 0x7ac36387570eba 0x184520475d848e 0x296e2ae855f0496 0xc74086863b0eba) (w 0xa941518a090636 0x1e8c3ef87150e82 0x19fc3ee87670faa 0x110439586590cd2)) (q (w 0x1e8c3ef874d06ce 0x1964334867f0faa 0x5642138a5086cf 0x1aec0f580550ac2) (w 0x295c526810d0206 0x291439382ed0ed6 0x1da2395c6f50592 0x109c3638a510f7a)))) (q (q (q (w 0x1bd412381eb02b2 0x1d0450487dd0ece 0x43431d8a5b0fbe 0xa94151831b063a) (w 0xd9c21f84710e56 0x1d0438a87a30ece 0x19fc3ef87d50fba 0xd9e32c8a650cd2)) (q (w 0x564395c06107ad 0x1d3636380e30eae 0x1d323aec05514b1 0x1d7422084fb030a) (w 0x61421f874c8ed3 0x1bdc3b481750a56 0x1d7436386bd0f1e 0x158431d8a570206))) (q (q (w 0x1bfc51a87a30aba 0x19fc3ef87d50dea 0x9f413f8a650cd2 0xd9c13682830502) (w 0x1b1a1b3c65905f6 0x7ac0ac8157017e 0x1d74395474d848e 0xa8c3a685610496)) (q (w 0x11143a9872d0592 0x29ba396ca3b0eda 0x1af439482c90542 0x5640ab80d3017e) (w 0x1da60f0824703d6 0x1e3e1c6838b1035 0x224c51ac38d14a5 0x28ee0a980d3109e)))))))) (q (q (q (q (q (q (q (w 0x1c1c02a83d51455 0xb2439387250d76 0xf5453386e887ab 0x1da451d80ff0202) (w 0x1e8c4788a230e5a 0x1f543e986f50e2a 0xf5632c867f0fbe 0x24226841109b1)) (q (w 0x12e407685130a12 0xe3451a830d0046 0x198c42782f11126 0xc34011820a8e0f) (w 0xbc4449838d146a 0x1c1c1ea827b109e 0x15721eac23f10b6 0x184123855f1482))) (q (q (w 0x295c3d181570c76 0x1f7c3ea86f50e2a 0xf5433481090cfe 0x13cc1b3851f0a46) (w 0x14742a085430cb2 0xd9e50f86b30d4e 0x2ca01ac0330069 0x1aec361800f013a)) (q (w 0x1ba21eac7870f16 0x1af43dc87c314e2 0x1f7c37283d50a3a 0xb0432c86690cfe) (w 0x27437187bc8e5b 0x3c2b080b30bce 0x110439681eb0026 0xb0416183d50a56)))) (q (q (q (w 0x1f543d187df0dca 0x27632c86690cfe 0x27423a8a030dd1 0x56407f810d0206) (w 0x1f4c37a88f102ae 0x2994334867f0fbe 0x27602d851d0cb2 0x3c071808b1461)) (q (w 0x5640c981010166 0x1bd43728a2302ae 0x216c383867f0fbe 0x16c28e865905f6) (w 0x1bd43ef400f813a 0x64e33f81570167 0x3c1eac6690212 0x16c04e851f0a46))) (q (q (w 0x287c2a1854106ce 0x1a9c359865909e6 0x276531884e801f 0x6d41b3ca551125) (w 0x18ec51c855c8a3f 0x55c52b8a5f048e 0xf5a291c6f50e82 0x114452646e3889e)) (q (w 0x1d5c37185610dcb 0x1c1e35e86c70f72 0x1cb60308055048e 0x19a433f87d50f46) (w 0x1a9c44947698cb2 0xa944a2831c8f17 0x7ac35e87290592 0x25160f0827d0482))))) (q (q (q (q (w 0x1fe441881c71485 0x1d74534827b1457 0x92c1518a390ac2 0x216c449838d128a) (w 0x43438a8741057e 0x1f543d185230206 0x56406986b30d4e 0x19a433f87df0dea)) (q (w 0x4343b4865909e6 0x1e8c28f85230206 0x19a433f87df0faa 0x13cc32c86b30d4e) (w 0x16f4204899a8ed3 0x25164468867110e 0x1c724cdc54f0ab5 0x1af4222871b06ba))) (q (q (w 0x7ac3a686350c72 0x26c42b08a490ab6 0x4340818a511126 0x1234247815702b2) (w 0x16c16182c10926 0x1e6428f85450ed2 0x1f543ee86f50f46 0x2994334867f0fbe)) (q (w 0x1a9c359865909e6 0x564080872c821b 0x92a28fca2302a6 0x29b4383822500c2) (w 0x1ca438482c904fa 0x28e432c86bd0d76 0x1c760f58a468e0f 0x18d422787190ee5)))) (q (q (q (w 0x914237855d0ac2 0x4040ab8195048e 0x288c38380c30182 0x196451c851f0e3a) (w 0x1adc3a68a3e8187 0xc4a122c7b50f7a 0xbc453788591226 0x78438cc84f0e0f)) (q (w 0x147c06981490496 0xa9415182a70336 0x1e642a280c30542 0x1bd438a87030f46) (w 0x1f7c3ea87d30fba 0x6bc32c84f30cfe 0x147e08086ba8187 0x91c0f5871d82ae))) (q (q (w 0x1dac52684550abe 0x1e8c14182c90e4e 0x1e7437a8a230f26 0x55c28f87268e5b) (w 0x9f412381eb0592 0x1e4c3d1872d0aba 0x147e3ce86f51446 0x91c0ac80d30e31)) (q (w 0x293422a855f03c2 0x1e4c3d1879d0dea 0x1cb651987068e33 0x1c642ae81e1048e) (w 0xa9c0cd8101048a 0x147c15082a50546 0x1e4c3d187030e2a 0x9163ce86f51446)))))) (q (q (q (q (q (w 0x66a28fca230e39 0x5bc24583a10136 0x26a062c0c50dc6 0x30437181950916) (w 0x6bc35d8101018a 0xe3449940c58ea2 0x1b9c0b884fc82df 0x1b9e1648725148a)) (q (w 0x1b9c234846f0071 0x1bd438080c5020e 0x1b7428f86ef0dda 0xb2439387250e8a) (w 0x91c12081eb089e 0x28e42ae855b04fa 0x288c3a64039835e 0x40408386bc818b))) (q (q (w 0x1bb4380819b08d3 0x1ee43de81eb018a 0x4043958156818b 0x1b9e511875d0d6e) (w 0x40408380550d79 0x1c0435c819b0496 0x157c37386ed0de2 0x1eec3dc8755018a)) (q (w 0x31622886e50f6a 0x204a373c16f1125 0x61c37388590a2e 0x1b6c3a1808d06fa) (w 0x41c38386bd01a6 0x1bec380819b0202 0x113c39686ef0dda 0x156c0f0824703d6)))) (q (q (q (w 0xa8c15380c50aba 0xa84137826b054a 0x9142a282fb0072 0x1c9c1644039835e) (w 0x7ac396851f0542 0x91e0f0827d048e 0x66c28fc46f0135 0x1ca4164826d0742)) (q (w 0xe8237dc7470dbe 0x1c943a482c904da 0x11bc04d86dd0d86 0x1af40608197032a) (w 0x55c0a980550df6 0x110424b409b9446 0x147c0cc40c18886 0x5240c380c102e6))) (q (q (w 0x9fc12583a100c2 0xb24112826d0502 0x1bdc39487770e1a 0x1af436287470dbe) (w 0x84419842818202 0xa0402a824b0593 0x213c178809b01fe 0x114c046409b9446)) (q (w 0xdf40608173030e 0x1b6c37b87430eee 0x1540a481010d7a 0x92c0cd819900c2) (w 0x9ac15282a3054e 0xbec123809b04de 0x1c0c37f8a23109e 0xe43d486f50e2a))))) (q (q (q (q (w 0x213c0d782450a8a 0x18b431786310cca 0x13cc06186630c66 0x1b9c42d40398cb2) (w 0x30e362870c8137 0x157c125875d044a 0x1994427809b03c2 0x55c33f81010c5e)) (q (w 0x1c543d187d71446 0x1e743c987950dea 0xbc419841738cb2 0x3140c884fc8333) (w 0x18c42ae80c5947a 0x1f6c33f862d0c5e 0x1c4435c87150f46 0x7840cc82110496))) (q (q (w 0x19640ab80ff0136 0xe8204dc84f0cf6 0x6541ae82710e92 0x1d3c37141918336) (w 0x41c06286b70ab6 0x9040f581910202 0x13f40b886c0818b 0x15743728a3d0f6a)) (q (w 0x18b43178631018a 0x1e8c38087dd0cfe 0x1bbc37686f30dea 0x124c058848d0136) (w 0x196427981730a8a 0xb04161805b035e 0x16c29140398072 0x1e8c3cc81570a8a)))) (q (q (q (w 0x1f7c3ea87dd0dea 0xe433481090cfe 0x1a9c007810d035e 0x19642798a1f0d66) (w 0xe62f888b0801f 0x26e42d8a35146d 0x2c6332854f0069 0x109a062c66506a5)) (q (w 0x94004410d80c2 0x5ce2f8820a82e3 0x92a0c8c04f1291 0x3c44141958022) (w 0x7ac02a824e801f 0x7ae33289d88333 0x932120c67b0665 0x93a122c6f10d72))) (q (q (w 0x784123c1590e26 0x284004426b81a6 0x28617982f504f2 0x24084809f105d) (w 0xc4c06980e902a6 0x2ec05e80910142 0x12b4171808f13fa 0x222c40d87f7039e)) (q (w 0x23e02d804b0f1e 0x224a048c6b310b5 0xb8c446409f871a 0x42419040a18ff2) (w 0x2954047886481d3 0x3fc374408f813a 0x179c509863b0642 0x1d3c334824903ca))))))) (q (q (q (q (q (q (w 0x5d40c2426f8f6a 0x179c13682870512 0x1bdc13782430ac2 0x285c35b86bd0f6a) (w 0x1bd43a0804f00aa 0x1e8c3ef86ff0e2a 0x1964334867f0faa 0x110c23a83d71406)) (q (w 0x1f4c478851d087e 0x1bd450b86b70e9e 0x1964334867f0fbe 0x9ba136c055009e) (w 0xa240c2426f818a 0x90c2b085e7050e 0x110427d83d704de 0x1ed413683fd0a56))) (q (q (w 0x1adc3ac87870e9e 0x23c40478a170d76 0x1bd438a86ff0f46 0x1f7c3ea87d30e82) (w 0x147404e86690cfe 0x27602780550cb2 0x1fbc1c682e30789 0x283c5058893111a)) (q (w 0xd740ba4185909e 0xc8418e81490302 0x179c50981498c76 0x15412481e5011a) (w 0x110c21f866900b6 0x157c2a68944811b 0x234108824302eb 0x1bfc3a0846d1406)))) (q (q (q (w 0x1f4c47887d50f46 0x1af437b87b50db2 0x285c35b874f0dc6 0x1f7c38a804f0dea) (w 0x15432c86690cfe 0x156c1218148811b 0x30422884530ac2 0x1bdc371808d092e)) (q (w 0x1adc35e87750e9e 0x15140478a170d76 0x1c5437f87a30f32 0x1f543ee87410dea) (w 0x614334867f0fbe 0x154027805b013a 0x26b2046c65909e6 0x2bc1c680f903ba))) (q (q (w 0x282c449888d0136 0x2512047c84f030a 0x224c1c683130ca2 0x34c0f082110432) (w 0x1c540ac824f049a 0x19a433f87df0dea 0x514048808d011e 0x1acc32c84f30a7e)) (q (w 0x120c226408d8d4e 0x1424512861f011f 0x224c44684ad0a26 0x26ec0c481dd10ce) (w 0x82c139828b052e 0x24cc52989830046 0x3a204dc84f013e 0x5d204ec24914ba))))) (q (q (q (q (w 0x27410882430432 0xe3425c84c7079e 0x1e8c33486591126 0x131c22f851a813b) (w 0x54c069809c813f 0x1d0437a871502ae 0x42433f87df0faa 0x634048809b0cd2)) (q (w 0x8fc29f8145011a 0x236353865909e6 0x221c284840f0899 0x1f44495409b89c6) (w 0x14742a2848b0802 0x194c35184630136 0xe3418986470c9a 0x86435d87591126))) (q (q (w 0x282407f80d303c2 0x5640cc824f049a 0x1d9c3cc819102ae 0x1d0437a8715140a) (w 0x19a433f87df0fba 0x18432c84f314ca 0x5bc1358a348137 0xf54427409d9126)) (q (w 0x184048809b013a 0x287c35986a7011a 0x3e32c800f09e6 0x3c0da86a706cd) (w 0xe4311400f9106 0x16a4441408d8792 0x1602007c00f0137 0xf1204ec607046a)))) (q (q (q (w 0x3c43840af8756 0x3b44a089de801f 0x137a060c8ab05ea 0x52633d840b027a) (w 0x280a007c00f1121 0xf4c21241758cda 0x157c49f824a8303 0x294a0c2c54f0432)) (q (w 0x11320c8c38b01f2 0x86412541998a26 0x9b6171894a84d7 0xb8c25681c70119) (w 0x280c239857a811b 0x864336854f0b26 0x9c625c8a4a84df 0xa062de84090875))) (q (q (w 0xa1e24d84a50899 0xa26263845f07d5 0x1a8a002c00501da 0x17c435142a78d26) (w 0xb0e13c89130583 0x1eca007c8d3001d 0x1afc387431d8e82 0xd4e3cb85448667)) (q (w 0x9e21aec6f3029d 0x137a1b3c2db05a2 0x1e8c2ad437d8826 0xf56201844c8743) (w 0x10f2200c66d1431 0x14e426c43df87be 0x115c258443f8806 0x7421944418876)))))) (q (q (q (q (q (w 0x3b426344438876 0x11b64fb830e88a7 0x2e2237c4c10011 0x26ba169c2d3014a) (w 0x3c43844738762 0x122e2628312801f 0x209a246c3090d01 0x5cc18644978212)) (q (w 0x190432386a308da 0xe344fc868482e7 0xf442f0855a89f7 0x1d543dd44fd8cba) (w 0x27fc10f83208a3f 0x87e38f871b0d8a 0xcb2291c7c10c05 0xe6c18d452b844e))) (q (q (w 0x19b410f45398212 0x2ec00b8094843f 0x12642a540178172 0x39c0b1454d8a6a) (w 0x1ade23f84188c63 0x5a235fc06b0011 0x26aa360c07701e6 0x26b41c189e506ce)) (q (w 0x1b66329898e8d87 0x1a6a36dc98d003a 0xfc4de46dd8bc2 0x1b8e2f586228dbf) (w 0x1a12372c6450d09 0x4bc26e46e7934e 0x8ce119832a8dd3 0x137a037c06f02d1)))) (q (q (q (w 0x105a37bc12f11ea 0x137c26e86fb88fe 0x59a380c6730982 0x1c1e03181c1024a) (w 0xfc62ff83f10aed 0x1c4e41a859b1075 0x274a0b9c17313f1 0xf40b44719804a)) (q (w 0xf8c4eb471d82c6 0x1c9e4a0820a8e4b 0x261c44a47298622 0x17b4100856c8e57) (w 0x1cb62a9856c8bdb 0x27523a1c5c70d05 0x278c14a4745857a 0x187a14ac2f10cea))) (q (q (w 0x10c11d47478912 0xe0416c89248e93 0x1d3630b83c48703 0x1d3e268877b0aed) (w 0x1d462a7865d1451 0x1df4213814b09a1 0x1dec2bd414b8ece 0xe061c0896e8ebb)) (q (w 0x25a23b4c9410e31 0x8ea3b9c89b11e2 0x188a3bac32b0566 0x4f44be47778956) (w 0x153c2c6855c8efb 0x1e3e255854a8f0f 0x1f4a3c9c11109a9 0xbd40b847978da2))))) (q (q (q (q (w 0x54a3dac315061e 0x10142bf47b981ba 0x19fc535855e8f7b 0xc3c3da86d88fb7) (w 0x1fde0e181628db3 0x204e0e681c302f1 0x81a40dc67709bd 0x1fc0b24827852e)) (q (w 0x216633b88c2905f 0x131a432c1fb0629 0x102421c489587c2 0x23d64af87a89187) (w 0x131a495c6d30f51 0x11fc26f493f8c8a 0x11fc29d494589ba 0xce418f494989be))) (q (q (w 0x131a4a5c2e70212 0xe641e5495f88be 0x261e2c5868892d3 0x13724c6c4b909b1) (w 0x136a4d7c4d9008a 0x17a42b649b18822 0x26f602e81569377 0x19fa4e9c06904cd)) (q (w 0x14cc46249d58b66 0x231617383028a67 0x3424ebc2df0c45 0x48c07282f50982) (w 0xd0c2d4867e81cb 0x278e25c885893bf 0x27de13082b70795 0x277a153c5e9054d)))) (q (q (q (w 0x4b44d849df8cd2 0x280e03b879e93fb 0x152a502c4bd1129 0x170c3434a0983ae) (w 0x17241f084329417 0x10d2509c4030936 0x4b426d806b08f2 0x13fc20b84d8942f)) (q (w 0x28664af851b0896 0x93250fc0ff0641 0x12fc26e4a238422 0x28a607a8164944b) (w 0x28c633d812f1211 0x15aa519c64f0ad5 0x28de327856f104e 0x281251cc4ab0879))) (q (q (w 0x1ac0b34a3b81ce 0xab43014a3d8256 0x29062e98686947f 0x1bda521c22f0661) (w 0x1bde33d803f0082 0x28d2224c4490a75 0x1fc0b34a4781ee 0x292e16f88f89493)) (q (w 0xc8252bc0730869 0x104c2374a599146 0x11be33b84db09ba 0x99a464c2cb1191) (w 0xcb252dc22b059a 0x10420c4a5d8cf2 0x298e219843d0902 0x16042c186770829))))))))) (q (q (q (q (q (q (q (q (w 0xa4c012820694cb 0x29ae2b68a698ad6 0x15dc2bd82ad0441 0xfc62cb83f094df) (w 0x11320bec36302f9 0x22121b1c4990946 0x19fa251c59b0b5a 0xc7a538c3510cb6)) (q (w 0x4443378a739146 0x1ee253ac89b0da2 0x1e1418147b9834e 0x5f60be819e8f0b) (w 0x67e32280e7098d 0x29de32483930d45 0x1c1408d8a2103e1 0x7c638f871b0d8a))) (q (q (w 0x1c160a980b30cfd 0xfcc364877b09a1 0x1841f988968ef7 0x14ae1d4852a912f) (w 0x24c253cc5df0ab9 0x1c64263493181f6 0x2ce05981588e33 0x59a53dc05b02b1)) (q (w 0x1ec42bc4a7d8dee 0x194c1884a7f8e7a 0x2a0e3cb83209503 0x2252542c5cf0d11) (w 0x2a263408a878c8a 0xf1a4a3c201128d 0x12e444a4a8b8386 0x2a3e31484d2951b)))) (q (q (q (w 0x1a0a548c1f304c1 0x75c1e54a938baa 0x1a1c3238994952b 0x75c07b88ba952f) (w 0x30625e80c09533 0x29962c1847714c9 0x105254dc1b102b1 0x2a763df85810902)) (q (w 0x15aa0fac1f504d1 0xcec33f445b88b6 0x1b2e3658710953f 0x5a249fc93f0d09) (w 0x11ec3054aa180ea 0x1cba551c61b0c46 0x163c0624aa58dae 0x7ae2c781ea818b))) (q (q (w 0x14e2058c58f0161 0x19e42394539867e 0x277e32c89de88e7 0x296a3bec67b0ef9) (w 0x19843c04a5b8b7e 0x29b62c78a6c8f03 0x1e4a380c0070e01 0xb2c4fb47938cde)) (q (w 0x1dce335877293ef 0x6123bfc6610efd 0x13b40a541858b26 0x29663378a588297) (w 0x161a0a3c14d028d 0x5d20a6c5830c86 0x12f400241758b26 0x16742d4887c800b))))) (q (q (q (q (w 0x161e0f9816e8b07 0x153c0f486610abd 0x287606d8a1c954f 0x1f32389c9b50e25) (w 0x1f3632d8a7106a2 0xd6c05f80350e6d 0x9241828301054a 0x1c5436989190642)) (q (w 0x86433682e70e82 0x92413f830086b7 0xb9c38a86d306b6 0xccc124427f8432) (w 0x19b42c98a67055e 0x1b12199c1750432 0xc840098035017e 0x1e8c36883050abe))) (q (q (w 0x1984388870f11d2 0x7a4336854f05ce 0xc12009c2190b26 0xb9c369827f0016) (w 0x107c22a83d6806b 0x1ea42af855d001a 0x1d54009824b006a 0x164c2bd86610e3e)) (q (w 0xccc2a7866d0432 0x18fa05fc1e905ce 0xf5a13fc68f096e 0xd6e22a876d0ea6) (w 0x2fc1ad827f149d 0x157420f84550506 0x198401a87a90abe 0x92c017824904de)))) (q (q (q (w 0x19b410c85930af6 0x7bc18240358a9e 0x86c027824a817f 0x263c3b48994809f) (w 0x3dc34286450c8e 0x1b4444d8a5884ff 0xf5e44f879286b7 0x13b425a810509a9)) (q (w 0x157a082c66b07e6 0x12de33083051256 0xaa4152890f0af1 0x942b383ea8553) (w 0x3dc4c7895f0acf 0x15de1f985768c7f 0x4440aa468f8a9e 0x1c464f7888c8e1f))) (q (q (w 0x1a4481863f13a5 0x1f1239bc20b0012 0x1cde0e187370036 0x1d4e18a80251385) (w 0x1d5609681230011 0x1da614583b50789 0x1a4105827304ea 0x235c00446f78dee)) (q (w 0x1d4c3aa81650dee 0x20f237bc3150386 0x9cc3b447538b52 0x24034820b0ed3) (w 0xc3c17a82f105e6 0x22323e2c3150386 0x232439b889f8d62 0x10c44887690416)))))) (q (q (q (q (q (w 0xbcc4f8868513ba 0xc54323865305e2 0x70c0eb887b0dee 0x1bde18782f502ca) (w 0x1bde37b89b30f89 0x1cde33583f309a9 0x19bc364831d0641 0x45417783208ed3)) (q (w 0x1be079806e85df 0x4444ef835b0fa5 0x2652079c34309de 0x5a2393c0f70e4e) (w 0x8ac50c47c583ae 0xf044ee825f1272 0xc0b481650386 0xe34178864700ea))) (q (q (w 0x3dc0fc83150716 0x235e49886531156 0x1486418852110e1 0x213a445c6b11115) (w 0x1a9c445490f8cd2 0x24c6114825e9117 0x1a1446086450c7d 0x18fe1e0826704be)) (q (w 0x131c1f586f71175 0x2194187865312be 0x18fc44846f781ee 0x3dc12a825b02d2) (w 0x2212dc8d70dee 0x5a231fc8d713a6 0x124d9c3c104ae 0x7ec133863f00fe)))) (q (q (q (w 0x110231fc0f71366 0x27c494844b0832 0x1409182b90456 0x27e0048279097a) (w 0x5a40b281d30086 0x96c4d9863f04a6 0xe341c480f703f6 0x235c37b838b06fe)) (q (w 0x2324498827884b7 0x110617a800900d2 0xe241bf825b0622 0x96e46b80f70dee) (w 0xc441c4837f0881 0x110646b80f7062a 0x235c1c6837f013d 0x95412881f303f6))) (q (q (w 0x10c0b481d301de 0x3dc220825302ca 0x1ed44e189f0813f 0x70c021809f061e) (w 0x3dc129816902ca 0x240c388409f8882 0x27c4af81fb07d6 0x194c263800900d2)) (q (w 0x110446b830f05ea 0x17dc351825b01ee 0x241f580691206 0x194c17a895f098e) (w 0x235c07b830f0c9a 0x27c22081f303f6 0x3be3c5887a813f 0x27e04f825b071a))))) (q (q (q (q (w 0x12128c7a30efd 0x136a12dc0ed0f9e 0x136a220c043008e 0x295a31fc03d0082) (w 0x122431146f787c6 0x1b1438682228eff 0x1c361a3883c8447 0x15ea3e7c4ff0a75)) (q (w 0x1af43e143f787ee 0xa5c145861c91af 0x1c6c38582208c3b 0x1c2e33888868443) (w 0x1ad643d86b51119 0x15e2498c34f13a9 0x1d0447883210c76 0x13724d9c7df0fa6))) (q (q (w 0x1306260867b026a 0x2a7a4dac1e90609 0x6c13049d38cd2 0x13ac26749d584ce) (w 0x6b40d8880c899f 0x2866332888693bb 0x4bc1974a4f8f9a 0x161252bc6530c8a)) (q (w 0x296633b82310826 0xcac1978227123d 0x19e45214a678cea 0xce4088831e9487) (w 0x162254fc2e70cde 0x10420a45898472 0x2aa60f4824e882b 0x1b6607b871d0db1)))) (q (q (q (w 0xffe3b6875b07fd 0x9323adc64708d9 0x5a23b6c67f141a 0x2462506c167018e) (w 0xe343514aab8432 0x2abe0d68156955b 0x3ca558c5cd0d11 0x1d2419740f38432)) (q (w 0x23d42ae4749865a 0x2ace13f868891eb 0x1f1255ac8ab0e4d 0x1bcc3dc4ab781ea) (w 0x2a6404f4ab98e6a 0xc8431e87929533 0x2aa602f8aa89577 0x20f255ec11509a5))) (q (q (w 0x39c0b24abf8306 0x170c3444ac18246 0x1c9e17887268b87 0x1d040888a110f25) (w 0x28463e9889b0fbe 0xc6a561c2f10659 0xbac4fd4ac5899a 0xfcc3954ac785d2)) (q (w 0x2b26097832a8e57 0x93a565c6470619 0x23c43954acd80c2 0x1c843e4472b9136) (w 0x11c20b47218c06 0x24743d589d8808f 0x30e0618a6e882f 0x108e2ad893d0845))))))) (q (q (q (q (q (q (w 0x59a2adc0f102c5 0x1984180406380c6 0x7a453c47c983d2 0x15ea49ec65f0a9e) (w 0xfec0624a6f93f6 0x184214421b8436 0x1c6c10b86bc87f7 0x29e61e884228e37)) (q (w 0x444017802d1575 0x2b3e1728a4e9577 0x187a568c3ab0795 0x17c2134ad3895e) (w 0x2b5e0f0825e95ab 0x8922adc1cd0ab5 0x896125824f0546 0xa8e0df81d11051))) (q (q (w 0x20a61988679110d 0x2b662de84ab0865 0x2b6e1d283a904f1 0x2c0ca432f865e) (w 0x8963848224832b 0x1c2640883931085 0x202c42d89b710f5 0x1a341b8869a936f)) (q (w 0x2b76350857086e3 0x213a152c2a50499 0x248256fc841146a 0x2074427888d039a) (w 0x2b7c44941cd9016 0x78c1bb82fe95bf 0x2b8e10c857c95c3 0x15aa572c6430ad5)))) (q (q (q (w 0x4545034ae78b6a 0x2b9e2a98ae6940f 0x1882568c2df15a1 0x175c51c4ae98bfa) (w 0x72c4064aeb80fe 0x8f2151c2a3102a 0x1d04452480d80d2 0x23241e54aed8fbe)) (q (w 0xf1c1d288c895df 0x23244d54af1879a 0x26ae578838313ca 0x68a579c54f0ab9) (w 0x2ae09280ab02fa 0x1dda0bec07f0fcd 0x4ac4704af58bae 0xb3416b827891c3))) (q (q (w 0x2bde08587b885af 0x1c1257cc1cb1041 0xd4457dc10b034e 0xebc13c4afd8cce) (w 0x183c3c343af8762 0x12ac2eb86208763 0xb541c883c495ff 0x1c8e34587229603)) (q (w 0x2c0e00482f91485 0x1efe52186510f7d 0x2bfa424caf91091 0x2be616f85d714c6) (w 0xf34582c2d51161 0x172c1074a8b9516 0x1efa583c25f04ce 0x83c13047bf8b7e))))) (q (q (q (q (w 0x126c3054b0993aa 0x2c36165838e9617 0xeca587caf11322 0xece1788941065e) (w 0x24e2587c1d1161d 0x99a295c2f10a56 0x181c2c04415882a 0x1d763ae87928b03)) (q (w 0x22ba3c9c6090c3d 0x1a22092c069024a 0x1a400448af8baa 0x12442ef84229623) (w 0xbcc0f982788847 0x15e2589c30f062a 0xf3258ac601043a 0x72c4f08b178526))) (q (q (w 0x2c6e3b284269633 0x22c258ec6af1125 0x17d635183c70bea 0x227424082d70829) (w 0x8bc52187bf05ee 0xebe1d78a6685af 0x2220ac6430add 0x1cc40a9411f823e)) (q (w 0x994159823c8f7f 0x844190489d84d2 0x299e2e786869487 0x2baa58fc2ab0745) (w 0x5f6255817d11fa 0x27d247ec4a50c45 0x1ab44464aeb8b9e 0x19ac337884c9643)))) (q (q (q (w 0xe0c4588aee9647 0x2a2e0e18a8b0722 0xb7c2f88adb0789 0x249458283c695df) (w 0x23c401a4b05837e 0x21142e6884a964b 0x1e8438a8b24964f 0x153c0f4855d0f52)) (q (w 0x14642fb4b2585ce 0x1a2430b82910b9a 0x20741c98907116e 0x24ba148c69910ce) (w 0x6ec53d45198376 0x241e1a6883c8bef 0x268c1e5838305b1 0x5ca497c3ab038e))) (q (q (w 0x249c3a449a3871a 0x2b843c64927865a 0x29ee36982fe8f1b 0x5322bbc66b0aed) (w 0x1cc40aa4b298c0a 0x1a8c01c83c49657 0x2cb630286208073 0xf961f282050add)) (q (w 0x188a597c4930a89 0xf74598c44d0936 0x2cce2b5869106ce 0xb5a59ac34f1079) (w 0x8bc133807f02ba 0x2cde17b8a5c85af 0x2cca59cc8c904cd 0x17a44dc82a70c92)))))) (q (q (q (q (q (w 0x1d4e3a988829667 0x16be41e85af1119 0x16a430d85e91105 0xd9c4f2883d0c0e) (w 0x26a59dc3830b16 0x162c433883d1666 0x70c093833c8137 0x61c0458088824f)) (q (w 0x22e011820c8113 0xc820c3c5c91665 0xcf6315862714fe 0x21222c3c58715b5) (w 0x219a313c1110216 0x1f7a424c883030e 0x89c5844a7b94f6 0x2c2639882fe94ff))) (q (q (w 0x2ca2599c2a706cd 0xcec4624b29880a 0x2cb624d8b2c967b 0x113259fc60704f1) (w 0x17c413c4b418c0a 0x1ef630287bc9687 0x2bca5a2c2b30c35 0xae45a24af38b26)) (q (w 0x190c53589b8968b 0x29ae2e385e90c82 0x29be17582e914dd 0x1924349809d04f1) (w 0x221c1738034968f 0x1cb25a4c1e9109e 0x19ac4f4472d8b6a 0x2d2e0f1830093d3)))) (q (q (q (w 0x2ca2029c0530499 0x164c5534b298b7a 0xbbe33782ee954f 0x281a4e9c65b13a5) (w 0x196c59e4a078cde 0x27633c809c967b 0x2fa3dec5bd0f79 0x19ac34740bf8cc2)) (q (w 0x24c632d89308d1f 0x133a555c66d1555 0x19b457144cf8cce 0x24f62c6893c95c7) (w 0x2c525a6c1d11241 0xcdc0094b158cda 0x1cae335872a8027 0x2aa508c66f1421))) (q (q (w 0x19b419e40ab800e 0x1d3e335874e867b 0x105a154c21d0551 0x19bc55d44178b26) (w 0x2bf606e8afc9577 0xd2592c5931649 0x6a404c403583d2 0x7c633781f08133)) (q (w 0x2aaa347c5910d1d 0x112c0554aab866e 0xaa633682a88157 0x2c9257ec4ef15f9) (w 0xcdc01a4b258cc2 0x1c3e030870e806b 0x18825a7c2970d45 0x5625a8c49b0c12))))) (q (q (q (q (w 0x17344414b5380ba 0x1ae401a4b5590ce 0x132c5714b5791e2 0x86439d87ad0642) (w 0x2d6e035843a96b3 0xda25aec31d0af5 0x1b5c376417782ee 0x2cb415982388daf)) (q (w 0x246a11cc5bd1652 0x444337875d0c76 0x1d761c389828567 0x160c41c858f1075) (w 0x20f42ce88868b07 0x2d7e3de844c9073 0x1cb25b0c6410d22 0x221a534c55314d2))) (q (q (w 0x225b1c8830b1e 0x163c4304137826e 0x166c43e45a78b4e 0x21822d3c5a710be) (w 0xc125b2c8630b2a 0x23a41284b678f7e 0x73e0e7899084a3 0xb8c4f286070c41)) (q (w 0x223425685bd011a 0x29c0d1408d8ff2 0x16e448640a78a6a 0x16c3f741a38aa6) (w 0x83a29ac10b103e 0x16e613089d5052e 0x9e23f7c5090331 0x19e454e42b5856a)))) (q (q (q (w 0x2c6c378481f845e 0xb7c57786228de3 0xdb41bb871e9323 0xbfc0f68784953b) (w 0x2fc1e988e49637 0x342af48e583de 0x26d633089b4801b 0x8925b4c3e70899)) (q (w 0x78c0f842258d76 0xc8a0f8c2e703d2 0x12d455e43238222 0x288608d8a20896b) (w 0xb5e2df82df05ad 0x1b1255ecadb0e95 0x2a7654e80d901c2 0x22425b5c2e70f91))) (q (q (w 0x2dbe4bb8b6d89ce 0xf2c1e682b713c9 0x27941de8232856f 0x1a841e087928467) (w 0x17c456d4b7193ca 0xcaa5b9c3c50c46 0x204c00381210476 0xefc34982f706d2)) (q (w 0x204e36182d106ce 0x1ae45ac86131239 0xb9c2cc873311d2 0x177459246138432) (w 0x2dd6460883c96b3 0xdac0708b59116d 0x2d5430987c9136a 0x1a2445c82e7066e)))))))) (q (q (q (q (q (q (q (w 0xa44591884f0e16 0x202c34c88d50d0a 0x2dd45b784e510b6 0x14fc35a84e916da) (w 0x17743d18af28523 0x2db437082908c27 0x82a148c4e510ce 0x194c16188ab04e6)) (q (w 0xc54187875d0c9a 0x1d7604f838d030e 0x2ad632286471569 0xf842e48a331129) (w 0x9fc4204a338bd2 0x2304433427f8d12 0x2dbe405827f16b3 0x2db2401c6e11005))) (q (q (w 0x13a4272829116de 0x2db607080be8523 0x198420b860f11e9 0x224220bc54f03d2) (w 0x1f5c4e94b6f913e 0x2c541bb83a28faf 0x1b444788303153e 0x54c37786ed11d2)) (q (w 0x37408882e70672 0x2dde2a7858d0cc2 0x54a5bcc21906b5 0x44417382190dae) (w 0xc841bb8b1e8daf 0x23a43688b3d153e 0xb9c0a986ef0dda 0x3741a886670222)))) (q (q (q (w 0x26d40708034963f 0x1cf447486b90f62 0x38619b82e70e76 0x167410c8a8314e1) (w 0x2cf2541c33b05ce 0x1d1c2a24b7b81a6 0x1fc48147478d42 0x226c547830296fb)) (q (w 0x54c37786ed11d2 0x44419c81b501ba 0x18a41814a8f85ce 0x23a444d84d31146) (w 0x204a5bfc6ef0dda 0x2dfc0a948138a12 0x2e060e186c296ff 0x29a62f485b514d1))) (q (q (w 0x11e423b80ab0b11 0x1a8c30f86410c92 0xf2445883ad0be2 0x16263028b810386) (w 0xd4408580dd16fd 0x1e542c587d69707 0x113430487470c36 0x148428485130d42)) (q (w 0x194c19647958992 0x97c0b884c70c8a 0x23b4090815d02b6 0x26ac56d822711c2) (w 0x2e0c4058795109e 0xe444f2881d0356 0x1324290836b0726 0x21220adc2df1062))))) (q (q (q (q (w 0x274a0b8c58f0b36 0x219a3cac33b15da 0x12242498b730bae 0x148c2bc47d785be) (w 0x5ac31c82210daa 0x24042698031012e 0xc60d5819b032e 0x219c2eb849b1321)) (q (w 0x3fc19882110e56 0x1c0c44d88f10062 0x1f5c2a2879d0f22 0x1904326844d08ce) (w 0x1a8c13d85090a26 0x1e544278aef15b6 0xe641e681d30ff2 0x6ac57e880b11ba))) (q (q (w 0x1324290865b0c1a 0x5c416f823f1062 0x2de2018c15b14aa 0x1824226415b8232) (w 0x5ae28485130e8e 0x279440e83670356 0x1f743cc83930706 0x2cd432d88390cfe)) (q (w 0x148441888870062 0xb240f541978992 0x212404c85fd01fe 0x1224249848f0c3e) (w 0x1a8c320864d0a8a 0xe6456d827b0be2 0x204c0e983c50ff2 0x6ac57e880b0d86)))) (q (q (q (w 0x20c426485210cb6 0x65c52a8839110e 0x23c43cc815b109e 0x1f7c3e987dd0e06) (w 0x20f459a88390cfe 0x196c14888870062 0xc641884c90a42 0x24d430d85e90b71)) (q (w 0x1e640b540998b7e 0x2cd459d867f0fba 0xd9c30381ab0132 0xe441c189e5103a) (w 0x196c17d82910726 0xc441884c90a42 0x15145a0892c8133 0x1e740cbc5090a26))) (q (q (w 0x6ac1a88af70dea 0x1cfc3cc81968337 0xb5c427833b114a 0x202c46e8399079a) (w 0xb7c26481ab0336 0x26a0cdca550b7e 0x18e4267409b8b66 0x7a43c0855d083a)) (q (w 0x16d42ee88671106 0x196c0cb861f0b7a 0x122428985091682 0x2ca20f5c2910a8a) (w 0x220c433891d0422 0xafc0508b330926 0x144c2a2844d03d6 0x7ae30682910a12)))))) (q (q (q (q (q (w 0x145c0f581ab1039 0x1c543d1889b0f32 0x1f7c3ea87d30fba 0x20f459a809b0cfe) (w 0x20c401880990336 0x196c14884c90a42 0x242c589d48063 0x23b407f81310e0a)) (q (w 0x2c7c42788e3044e 0x207445880dd036a 0xedc1c9839113ca 0x2661a8818d0cb6) (w 0x6d458f8a0f0789 0x202c04c8517103a 0x6341db8a8b05be 0x374087878c8133))) (q (q (w 0x1fe4250861e821f 0x5ac22681b70c12 0xa4428485130d42 0xd9c1c9881d13ca) (w 0x5ae3ee87990706 0x1fe443383f315a9 0x182430f84a10936 0x142428986a1089a)) (q (w 0x37408787048337 0x196c33f87df0da6 0x5ac2a0819a821f 0x20e433f87dd0ece) (w 0x2cd441e865b110e 0xd9c14880310132 0x213a0cdc9e50706 0x43c173880b1702)))) (q (q (q (w 0x7a436985430602 0x19fc44187df02d6 0xa840cd8b3b14d2 0xdac1c989e5103a) (w 0x2cd441e865b05f6 0x43e14880310132 0x17dc507826d0ff1 0x6341db80dd163e)) (q (w 0xf2415f891c82d7 0x2aac39583991092 0x70c5c0884f0432 0x202c0da816a8337) (w 0x1d0437a87150336 0x20e433f87df0fa6 0x2cd441e865b110e 0x202c05085888337))) (q (q (w 0x7ac22681b5036e 0x226c3cc85090a26 0x1f4c3ee87150f46 0x26c33f87df0faa) (w 0x20f432d860d0336 0x20741488099166a 0x66e018810f0a2e 0xf240628b331105)) (q (w 0x2aac1908399099a 0x2e0442782e70432 0x23c40b5880b0386 0x1f7c3e987410dea) (w 0x196c44388390cfe 0x219a0dbcb35107a 0x2ccc11c88831552 0x162405582bf0142))))) (q (q (q (q (w 0x202c22681c31702 0x1c540b585090a26 0x26c33f87df0dea 0x66c28e8543036e) (w 0x2cd40878517103a 0x196c0188099107a 0x2dbc30682911122 0x244448403193d6)) (q (w 0x1b5a018c0310123 0x20d204cc0dd036a 0x464268815b07e6 0x1cac397409b9136) (w 0x164417382190f92 0x277c0ad87d28157 0x1b3c424410f8686 0x43e08c8343021e))) (q (q (w 0x34c32c88651105 0x1bb43e981530cfe 0x202c1cc834514ea 0x43c41e809f11ba) (w 0x4641c6866702e2 0x202c0e983c8821f 0x2cbc0ab80a10ff2 0x113459488670842)) (q (w 0xe6428485130a8a 0x13444518211063e 0x1bd444d835b0f32 0x1f7c3e987dd0e82) (w 0xe34333834313be 0x1e440cb415b9082 0x202c1cc834514ea 0x27c16f85bf11ba)))) (q (q (q (w 0x2cfa0b5c38d0a7e 0x2ccc153861b128e 0x220c2f485530b6a 0x221c0b5883d02b6) (w 0xe3429f8119021e 0x210428b881d0356 0xd5c32c8704821f 0x80441e88830ea6)) (q (w 0x42c1e28adb0b0e 0x34c0ee880b05c6 0x2b7c0b789cf148e 0x20740d5810f109e) (w 0x14844188517071a 0x132434c884116de 0x199c01882910a7e 0x226c539410f8d62))) (q (q (w 0x19fc3ef87d30e82 0x43c048415b8cce 0xcf44d9867e821f 0x2104468875c82d7) (w 0x202c0888518832f 0x23c43648867032e 0x277c3ef87d30dea 0x20f43fc83430432)) (q (w 0xe3429f88dd04da 0x7cc186419b9082 0x1cac0cb8866836f 0x5c429f80f31016) (w 0x2b1410c8841071a 0x1f4c3a088f1018a 0xd0c10c89df0fbe 0xb0c32681b7107a))))))) (q (q (q (q (q (q (w 0xe6445883a7075a 0x3ce420838d0336 0x8040b8c48b0ae1 0x192432683c51162) (w 0x220c2f489b91666 0x3ce420838d01e6 0xe4458864d036d 0xe61c682df11ba)) (q (w 0x219a0cbc1c311cd 0x6d40ab808d00c2 0x65c40581110a32 0x155c4ef87df0dea) (w 0x2d02046c83d0686 0x2ccc30d85090a26 0x23444185e90b6a 0x20741c680f3110e))) (q (q (w 0x23642080390a2e 0x3ec1ca8b330415 0x213c56f816f015e 0x2dbc1c68039011a) (w 0xc414886991082 0x2244048810f0d62 0x23639787c88063 0x3ce4078a8f0ff9)) (q (w 0x43e40c8a8f100d 0x1fea0b7c3371079 0x18920cbc1190222 0x66e5bf81530c66) (w 0x7ae376889b1131 0x44440b835b0119 0xb9c0798a8f0432 0x1cbc04d8824811b)))) (q (q (q (w 0x5bc17387c90156 0x2ae3a686a28137 0x1c2c41e809b1105 0x1b3204dc4c90a42) (w 0x2dc43a387f10912 0xfcc1e5860903a6 0x21141b389e50356 0x1134384884d1066)) (q (w 0xdac1c1809b1042 0x162c32083b70156 0x1cea079c4c90a42 0x19840f486a30c26) (w 0x20f4441836b1556 0x26e320870b0136 0x1e7406986ff0111 0x12843a384c70fe2))) (q (q (w 0x25cc15082bd07d6 0xef41dd89e5134e 0x1134233836b0d42 0x6ac37085130a12) (w 0x191428b88d51022 0x2cbc3f842218d0a 0xf343d381d30f32 0x1a8c2ee861715e6)) (q (w 0x19840f481ab0442 0x21344088833108a 0xe6404d88211096 0x16ec264852101e6) (w 0x145c284868911aa 0x1b8434286410a26 0xe0c1b389748137 0x185c1e640f38722))))) (q (q (q (q (w 0x26c0e180f30d46 0x1a14344864114d6 0x43c046880a8137 0x1324290836b0726) (w 0x6544da408d82de 0x2bcc3d487150da6 0x19842c981e9164a 0x220c079c21905ce)) (q (w 0x1a8c2ee870b107a 0x198c320816f011a 0x3740cd408d8ce2 0x1ee2087c36b0e12) (w 0x17744088af31332 0x7a408786a30a2e 0x42c0d789070cc2 0x1ffc425884d1066))) (q (q (w 0x19d4338808d1042 0x132429083b70c82 0x19bc04c881c811b 0x1ee439889b4821f) (w 0x226c451419581ba 0x2bdc08586ed032a 0x148440e8831032b 0x290442f41af8992)) (q (w 0x202c0d7882b112e 0x886483880a835f 0x236046883d035e 0x20620d7c5bb100d) (w 0x6562dd882d032a 0x241c0ca85bb10f9 0x148441e808d035e 0x1a02046c5170992)))) (q (q (q (w 0x2340cac5c714d6 0x1efc4da408d8136 0x20640d7c0dd036a 0x44408785bb10fa) (w 0x5bc173883d1016 0x1b84422410f8a2e 0x1bcc3f981588473 0x213c17f8735125e)) (q (w 0x6d406e8a4106d6 0x2ac3268926854f 0xa9c42783ab0d06 0x1be440e81e90aea) (w 0xfcc37840ab907a 0x217c2c584930bee 0x290434187f50fe6 0x212c06e8675125e))) (q (q (w 0x20f43ec80ab102e 0x16ec44340ab821e 0x145c11080ab021f 0x21040ca809b011a) (w 0x1f22046c0310522 0x1d043698aab0772 0x293448e409b85ce 0x1f043e3876b0026)) (q (w 0x9bc19984550c06 0x1ea43d98aa702ea 0x864173885b0136 0x1a64079859303d2) (w 0x4e01888d5109e 0x5bc00981951105 0x16ec46a8887109e 0x23441e860d0062)))))) (q (q (q (q (q (w 0x1b243d585aa8027 0x2ae5848158811b 0x202a009c0131081 0x109a0bac84f0672) (w 0x22bc009419591d6 0x18a41eb40138062 0xf845728a408443 0x3cc30a8416854f)) (q (w 0x18e45ae42c98432 0x2b7216bc91b0642 0x269c1c88207098a 0x20c40e185f502c6) (w 0xfcc16b80ff0232 0xb9c164888316aa 0x213c4ac858b0432 0x190432186630e16))) (q (q (w 0x202c34288d50d12 0x216c44680310522 0x20f429f80130d6a 0xa4404c8a548603) (w 0x6bc52a43338cde 0x6be08882e71106 0xfb43688a430b09 0x6d438781950dda)) (q (w 0x444173866f01ba 0x154c2db8a5500c2 0x219c2d88491035e 0xccc443870b0b82) (w 0x4c44680310522 0x20f4180890712e2 0x6ac3bc41af8062 0xfcc08c881d09a2)))) (q (q (q (w 0x219c42785170922 0x2304290883111aa 0x170c44384c91516 0x54c0f58b768357) (w 0x295408880dd036a 0xb743fc41eb87e6 0x654025805d04ce 0x173c28b881d036a)) (q (w 0x7ac16b88830422 0x202c33582e70222 0xfcc24885970356 0x170c44388c110ce) (w 0x148426841eb90b6 0x1bb43fc889b125e 0x13240ca815300ba 0x283c58083ae8603))) (q (q (w 0x213c07f810b1062 0x207416e81ce8667 0xc0402e80dd0ff2 0x26ac0d28333032a) (w 0x6ac40581eb109e 0x219c1f984910b2e 0x216c2e188871182 0x1e9c56b8786839f)) (q (w 0x1dec0a5860f0422 0x24bc16e85210e9e 0x1324025805d0ff2 0x153c1f984910b2e) (w 0x1e8c1d887728297 0x5443b0875f05fa 0x220c330814b084e 0x26ac5758333034a))))) (q (w 0xfcc0e781750672 0x230443385970922 0x170c44381ab1016 0xc4148888d10b6) (w 0x21040d7853f0d6a 0x138026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(2,125357748822163),(6,881448370657337264746679836677),(7,68915449876284992429301785),(9,139100301303895),(11,515044718053547161499015979150),(16,125355601207437),(24,139104864706647),(26,7261835529744121302002566739337220),(28,9335137974922249576607),(35,1035941177416278183),(39,732891939128536606404528775175),(41,732891938021731965830582026247),(49,720660063086321799),(55,815239503753126021),(67,7379454324941129851014),(68,5760397464218787458530354980356113),(69,1026919682362613909),(70,2089338279360887753965761592606728),(71,131406606581964),(72,16644571233),(76,160630392964740320843905568956520660705305),(77,1072087207587529462419015770153),(78,8892375605650314944687),(79,1008912431551160473),(80,106114751266832),(83,68009715161141307633746065),(85,1785000614852978234564148115701768),(87,869298094457880735),(88,13208413748962577801223),(89,113944505377854945593819144),(95,93091014604860055328292869),(96,110513066672275),(97,487303957653347351237809649368680003321860),(98,13208413748962578186278),(112,93997782959210404992327709),(113,1918587496001439842308),(114,968373436022988947),(116,767558489734897463723427094553),(119,16913268857),(121,32644797613768524266119209),(130,12618036865012607426579),(134,812120101089506725772310945817),(135,16712081510),(143,716156463525970052),(146,1013402835562471559),(147,869295345141801113),(155,824246153117843588),(160,963857191877664901),(163,51511398377854841122684939789886758933),(164,968389382095954055),(166,1071984270166769830),(168,17281748995341499459303909360840900616),(173,20106926453280817346578104861594148886),(181,20106967032958327989299375140134764566),(182,302084875858032722286481743892),(183,92362802389045),(184,71335072983965762309210276),(185,9335165015761937146024),(186,100065759141941),(187,75565944255605904046964895),(190,8892344063956423540889),(192,812120101569158100485777981445),(193,15099961385),(194,2353014560199572512209739983388680),(195,9335137994714801250492),(200,106115154485405),(201,20106967047813607907177487843408920584),(202,17281748995341499459411999600389832712),(203,711652309847171095),(204,16980328654),(205,15620214017937585642841472216059789332),(207,135802840621203),(209,127008962584740),(219,846776247694762153),(230,869256304357769240),(248,421964591512936278575584771057992102723588),(250,8560081978854747472005),(269,108203325431501441642864647),(271,421967249968927848407219898209318868238340),(272,84931355762405548220669977),(273,30829305680793252013326340),(274,402911604467280789825864990475426308603908),(281,76471679385118692879810695),(284,1121528810580803638),(288,968378385771700374),(290,84930876002923001273434120),(291,17281748935912820717339926705188536328),(296,1032474637598514405937420509204),(301,109963310866579),(309,732891939128536614101445804040),(310,8892199942722308792465),(311,13208332683068297371689),(312,127008492937417),(315,1135011022027219100),(319,136900473200692),(320,8892371093253386739848),(323,132505782591689),(324,1026936177184374916),(328,139094731202647),(330,1121500773102297223),(337,869283245211238428),(338,732891937652797083806635180040),(339,9187564045975496204489),(340,886458763716739079472035536943),(344,126941269622481847775969294),(345,17282053251296826546188015769621938201),(346,105015844151468),(347,1139516820409344160),(352,1139548160852983981),(353,9335178533707510620334),(356,2393604139115647400121797945237545),(361,72845455265533977341075596),(363,160630559239934251580816217814850313961494),(364,106115355779217),(375,11437373169657520111635),(383,11363464596172608667668),(388,16712130646),(397,11437260579666835849238),(398,2941239),(401,819741999438700567),(405,104465886920854),(407,9076667379610442629270),(425,15643275875352507449376),(430,129659360333134167904780296),(433,123709689569481),(434,1108009767241474203),(435,132504104681649),(440,14020088509751603191837),(446,9076838533990616055943),(448,106113543676049),(455,106115557081245),(464,126034796825896133218549828),(465,2361467001749538963486),(473,1107986125795016852),(490,981902929958609095),(495,8560226111637156855941),(498,8560320698774204096645),(504,108203214796074095909396553),(507,886400735277397600362601693191),(509,812120101089506725772176728089),(511,30830929165428868883472390),(512,108202698242201285109932073),(522,1112516666678870180),(529,170160459558577920281647469926857583411268),(543,9076766473647598149791),(544,122060220457095),(545,1044949476249747589),(546,224306412503116),(548,1008928925903593630),(553,115461875736723),(555,1044947826982305928),(557,8560320698774741164228),(560,8892402627796627202245),(564,1787946096174227460),(566,103366241173637),(567,1040453574142902404),(569,1040432131183337631),(582,16712007766),(587,7895918079571503816727),(593,1080990362527146057),(602,103367511432038939214929939),(603,2109620692288900960889202582781972),(608,122060220588179),(616,12617996333166656798742),(619,1906764406486890619787100750528520),(621,122060220711062),(624,1013428127551529110),(637,9335174029560946106549),(638,107599010100150317097787465),(652,693275741697817789794676293649),(655,2990405),(656,117658348167263),(657,1765472634030112814),(661,9076667382909313130665),(665,1013428127148531847),(666,50780714243507894331039753),(668,11437274089914821238809),(678,1013423729102028959),(680,222108194734179),(685,106113409425558),(690,1139547610291863733),(691,1049450876786745509),(699,108202919607636519910301769),(704,74357830281905344559308966),(705,1035953269896061033),(707,9334921801040758481065),(720,131956697145449),(723,1035953272043544681),(727,131952670613609),(732,71637415128336662732808358),(733,16712081639),(736,16711999689),(737,16711999657),(758,8892375604550803300525),(782,8892402627796626940069),(787,58337386136381010359820311),(792,87971199107219),(799,122060220211335),(839,13208364209366677250121),(858,16107962433),(859,1035950524204638342),(860,3481897),(861,216055242866692),(862,218254266122244),(863,905307647540011140),(864,905323041642455173),(865,1139543209829392544),(866,222652312633348),(867,224851335888900),(868,13208332683068834390054),(869,89767022003242036384530452),(871,2089320948503085798942478038278166),(872,3383607),(873,3547445),(876,103366241026201),(877,815239503753060485),(878,114852565098911131977228348),(879,9076843046387410083975),(880,16712081609),(881,8892375604549595537584),(882,2040019),(883,136899936329861),(884,9076798001593969991833),(889,3514649),(890,3547417),(891,936859236700397701),(893,1035950523265114246),(896,9187514494832574906515),(898,20106967047813607907177487843408920596),(899,87421443252359),(901,16712130662),(902,92363339276341),(903,5679292592766211999118377204523028),(904,16913399929),(905,1035937876733272169),(906,3547433),(907,216060075294796),(908,8597128588839674486932),(909,143617668984422448746939432964),(910,87971199090823),(911,222105241501740),(912,4132570614954423861292),(913,1032479776049824179261985669170),(914,905331838540906661),(915,8412539555860442194052),(916,8412530547011919970436),(918,1085497268072390820),(920,2531609),(923,103366958002694580072947734),(924,84931318742799567664070676),(928,3547447),(929,136905708413157),(930,1108016912255041711),(932,74357424264358147099312296),(933,1040435979809554582),(936,107599010140684363347304516),(937,125355600846953),(938,118207768879236),(941,135802303979653),(945,3320765255821304053764),(946,3481929),(947,3514697),(948,2089338279360887753966861708214294),(950,20106967047813607907177496640575815688),(951,3320765255823988736044),(952,69521167673649411661299865),(953,1022571721747150195846537592854),(954,69520245214845237038596230),(955,8892393620598513279152),(958,118210789040263),(959,1085497268139065425),(961,1032473428561865710277509947433),(962,51177630745803016331848049084952788996),(965,16912425057),(967,1085491220154228896),(969,8892393607403165581487),(970,299612924825390811113144623135),(971,3088695),(973,1085493419378811016),(975,8892362091551219843205),(977,3416421),(978,3481957),(983,3449191),(984,3481959),(986,887312492832915590),(987,8560329705973257527462),(988,693273020434118519865450110998),(990,9076883578784056991945),(994,1013416029299310728),(996,93091014622876103306788905),(997,87971199107205),(998,2454463747326441678224943078383636),(999,123160269275294),(1000,14094073925),(1005,20106967047813608386982015733418360868),(1008,84122639941766),(1009,10268876934),(1010,3416445),(1011,8892344063958369771656),(1013,100059920719903),(1015,2072782),(1019,869282149525799060),(1025,1121528808567537688),(1030,69519950026403262925840521),(1037,1040449725517054102),(1039,574474002033391393988452622470),(1043,1067452079008948356),(1044,824256599484973158),(1047,905316444102901908),(1052,126455112474729),(1055,125356406153333),(1068,1040449725517078678),(1087,1117018059497611305),(1088,138553766912117),(1093,138554572218465),(1098,125908175888532),(1101,3383639),(1102,70126183859670450447646854),(1103,16107118689),(1104,123710025072799),(1106,93694961032856553415680031),(1107,87421443301508),(1108,115462211010693),(1109,115462211281029),(1110,762606125262424593148619759641),(1111,16712081577),(1112,106115691282591),(1113,869282149525799048),(1114,108203214782563847118823494),(1115,136905036890236),(1116,16711024712),(1117,905316444572688532),(1118,11363739315200122454036),(1119,2548021),(1120,16711753897),(1121,8560329699926145007752),(1122,93091568025198314727579668),(1123,135802303979668),(1124,106115355779241),(1125,1085473625686220960),(1126,79167588868105),(1127,139104060145843),(1128,10268876852),(1129,2040023),(1130,2039991),(1131,201761591705604),(1132,12617949331),(1133,12147925126),(1134,1085473625820594345),(1135,3088693),(1138,59156893081820205970799290523020591109),(1140,3416373),(1142,855784546259771542),(1143,15101206729),(1144,3383655),(1145,107900983300638041969311782),(1146,19275996696640531701629421660118761508),(1147,860291444891771038),(1148,1040442026653720711),(1149,131407076188334),(1150,8892393620597171101872),(1151,74355690216359376811376775),(1153,8892235973167320187016),(1154,84122774044726),(1155,92362802372633),(1156,135254830145686),(1157,93393356740225405496377380),(1158,1044961022799585444),(1159,12214804599),(1160,76171182117838041390874820),(1161,139100905971886),(1162,93091568025198314727579684),(1163,100617461989524),(1164,93696104730989123407880230),(1166,732891939054749636707565772838),(1167,100617327853740),(1168,1085473625350602909),(1169,76171219038349435975893196),(1170,106114684543133),(1171,609136019684333936175377432744),(1172,76171219038349435975631020),(1173,2924853),(1176,113643491687314119574593577),(1177,103366375415972),(1178,1040433780048076967),(1179,812120101089475198925517692953),(1180,106115557138606),(1181,93392766444406249623814152),(1182,107599010140683813456879657),(1183,16711712916),(1184,99517749108884),(1185,9076694401208206639236),(1186,1108003719927685270),(1188,609134207402535274288973594774),(1189,93696104730988573517668377),(1190,9224227824150620070042),(1191,693273021061321329719944314885),(1192,93696104703966975753502742),(1193,1044961022799282309),(1194,693273020434118520414937350149),(1195,732891031327367257607480066073),(1196,100067638190121),(1197,87971199107093),(1198,93998262389909286474366996),(1199,14094540948),(1200,14430011540),(1201,107598678076773038303895588),(1202,125357748330601),(1203,136893023199257),(1204,106114684551231),(1205,869299193835159697),(1206,16712081637),(1207,106115489849489),(1208,2039862),(1211,2040039),(1212,9076811512392852299974),(1213,118210789040275),(1214,135254360244374),(1215,118209782145156),(1216,136905708314825),(1217,1026924081684324520),(1218,1499256),(1219,2039913),(1220,16912425025),(1221,91819959591047),(1222,135254830145734),(1223,115461875736729),(1224,626470506219260305545947963561),(1225,114852565098911132782813244),(1226,99517749035161),(1227,1085473625686147231),(1229,107598678076773038438522948),(1230,132506251952287),(1231,1013428127618302111),(1232,1085491219684516000),(1233,9335165015762272690344),(1234,115458654150789),(1235,135800424702085),(1236,16711999717),(1237,1139516820879122592),(1238,1085473625686335648),(1239,1108007568553951367),(1240,999917328668999815),(1242,93091014604860055328464916),(1243,675621314409005080),(1244,1139548160853319868),(1245,9335137996365948010660),(1246,693273021061321329719944331281),(1247,477901681540687221003109269662),(1248,99139185693987379016704008),(1249,118210654806169),(1250,138554371768492),(1251,7047444454062500708488),(1252,8892402626148500578480),(1253,812120101089506725772176728081),(1254,1085473625753428145),(1255,1085473625350774944),(1256,131951059410985),(1257,13872496536165005320245),(1258,1044931881915957381),(1259,8892393620597372362921),(1260,108203214782563847118823462),(1261,1040435979809603759),(1262,711654505246302225),(1263,13872496534515737878569),(1264,1013416030843011231),(1265,127008023060630),(1266,139101174472878),(1267,9076870068535266418886),(1268,103366958029716727928602697),(1269,16643973207),(1270,1085473625216491680),(1271,16912425073),(1272,7896021713497137275014),(1273,16712007895),(1274,16712007863),(1275,8560158541147924627616),(1276,9335165022361691324597),(1277,31131979875570177766735876),(1278,999917328669024391),(1279,1787959290313760772),(1280,1130538760830238870),(1281,8892362091551219982469),(1282,125907571474579),(1283,11437373172956122243091),(1284,1013431975909269657),(1285,136905708331177),(1286,87971199082632),(1287,106115690315806),(1288,933433389199257004003780124697),(1289,1085493418707771593),(1290,1026932878649893029),(1291,64987400661665223802036359),(1292,15436030071),(1293,7674777890300112208007),(1294,1823973793681547270),(1295,93697322468299567371010086),(1296,767558490878600102642631122951),(1297,89466672332408328712167432),(1298,1108007568822427798),(1299,767558489956262898957153460249),(1300,84122706968709),(1301,7121289985950398791696),(1302,14094467093),(1303,1135043453593198689),(1304,122060220588185),(1305,1139543212245459092),(1306,1139516820879220884),(1307,70126147096801536703266948),(1308,8892375602350102446216),(1309,125907571515539),(1310,905324141154082951),(1311,1648379043718479911),(1312,136905708413129),(1314,33852284393686771224117264),(1315,1139516820879220889),(1316,905316444572688534),(1317,8892371085555798450311),(1319,4665253821764709466716842863304724),(1320,2804229396311583113222),(1321,103366375415956),(1322,2072604),(1323,968389931113570457),(1324,8560329705974398263431),(1325,1085494515534733448),(1326,1040435979809603750),(1327,11437233557518913232918),(1328,767558489734897463724165423142),(1329,72241878047169870420320452),(1330,589329584920792349826102902918),(1331,136905708314793),(1334,36573991003988746660413476),(1335,487303957653347351237809644871129435021316),(1336,113643491687322916674248729),(1339,1139540463332106397),(1340,19275996696640531701773554442796867654),(1341,13909115278344526790676),(1342,7932924198398115102855),(1343,574473093752453557095543177385),(1344,116010624778388),(1345,2454463747024210200803287043874838),(1346,16711983273),(1347,135805055606932),(1348,1121523865933652116),(1350,125908511432852),(1352,8560104498502420471974),(1353,136905708413097),(1354,1013416031782568089),(1355,1121523862712123545),(1356,905329640121639065),(1357,693273020434010430175254290440),(1358,2250741493063529701382),(1359,11437373172956055117849),(1360,761196308224704645),(1361,8892393620598848618670),(1362,93393873249063318258499606),(1363,13134545706772720951337),(1365,11437445230550093045801),(1366,1139548160517480629),(1367,693273020434019437374643249160),(1368,16711983305),(1369,136901345738905),(1370,9113718503640625643673),(1371,1013416029299212421),(1372,765073542712670575809599315990),(1373,6937351633872806237982882082660359),(1374,1040437629076996246),(1375,15100870713),(1376,118207768846472),(1377,1107989974220185766),(1379,31131795439656287464644612),(1380,968378385771577497),(1381,135802303979684),(1382,732891938021731965830582009881),(1383,4665397427947791726105901918265364),(1384,8892199938872743035039),(1385,8892402629996791070865),(1388,8892371098750475092164),(1389,106115691372716),(1392,93089354384378223936118804),(1393,108202919607636518030991401),(1395,1085497268072390852),(1396,1085495067505197167),(1399,76473450488728050480898217),(1400,869298094457823392),(1401,107598678076772488547999780),(1402,8892393616748611764393),(1403,693273021577830175329086578713),(1404,4888630234908097343743416488960169),(1405,164716274055689075976741786635465931300884),(1406,299616552193145460409961259033),(1407,8892402623947866505385),(1409,8523220013704421621892),(1410,869298093518217373),(1411,596741507091464576815783280772),(1413,8892407130296810021038),(1414,869298643810984093),(1415,1013416031312748701),(1416,761192459464155268),(1417,846776247426293908),(1418,108203030288100962167349295),(1419,869291496716935328),(1420,1013416030842953887),(1421,51177630847315308589780836995016212484),(1422,16912228417),(1424,16107151425),(1425,126456051982423),(1427,9187527987482803634230),(1429,93392766444402401131790344),(1430,8892375605649040023728),(1432,72846488539939172693647536),(1433,9335137994714264338609),(1434,92367097372725),(1435,1040435980078080166),(1436,8560158547195238596744),(1438,11363739317949035880468),(1440,1085498917339742412),(1441,1139543212782207150),(1442,1085497268139057319),(1443,626473529050466816413817823404),(1444,7261835568130504654474216311431172),(1445,762606125262424593148619890729),(1446,1085491218207924381),(1447,1139548157296091301),(1448,8892375592454497632431),(1449,693273021061321329719944314897),(1450,136904834842696),(1451,8621046651157975999391358970568708),(1452,16711491656),(1453,8560226109437932413063),(1455,74357830277398995616235721),(1456,76473819441644816452649161),(1457,126459139006569),(1458,8855473093254163800136),(1459,19275590929591706016011548908849381396),(1460,125908712800453),(1461,93091014622876103441031209),(1462,93091014604860055328366597),(1463,16644964449),(1466,16711753768),(1469,11363865452274042462261),(1470,8892235973167320187033),(1472,9335137974922383712409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6520a5cab31015 0xfcc03086cf0a82 0xb5a0d5c3410222 0x219a0d7c2b30c7a) (w 0x6ae0d581cf8dc2 0x220c43385e9054d 0x6ac2c585930b3e 0x20740da80310522)) (q (w 0x25c4018810f0a2e 0xc4009814b107a 0x1a142b289a28297 0x52c35a885b071a) (w 0x22bc01880130a7e 0x159427d414b8062 0x1ad442d41ab871a 0xc429f81ab03d7))) (q (q (w 0x21ea009c14b0026 0x4e00980318a1e 0x1e4a0a5c4830c3d 0x6ae1c189e506ce) (w 0x2bea148c2190d91 0x6c44de42a789de 0xbf606e8b3c8567 0x6ba0cdc10b0335)) (q (w 0xc0610c81af8222 0xcce10c83f3035d 0x4141f884b30ec5 0x128c5b2433d8e6e) (w 0xe0e06e881c86b7 0x2a7a1cac0c701f9 0x1ecc14843a792ba 0xd04180409b8136)))) (q (q (q (w 0x182c30f43018cd6 0x21442cb8854875b 0x18f439b43af90ae 0x13b433783328763) (w 0xee6398870e8667 0xb22199c59f0665 0x2792164c5a502de 0x75c0be43d785a2)) (q (w 0xfc657489d882fb 0x5a20bc5bd1659 0x5a14cc0b90532 0x8dc52e40178152) (w 0x17fc1fc88b48153 0x10760d283ca846f 0x1882210c1f715b5 0xab429144899682))) (q (q (w 0xab634786c90e2e 0x122e2e883e1086d 0x364aa81ef0019 0x123e1c6858711b9) (w 0x219a098c131026d 0x113209bc88d0b5a 0x186c284845908f6 0x17a416f847b93ae)) (q (w 0x221c2cd88668923 0x2ce41d28b368947 0x133e1f98936899b 0x13ee21e80410865) (w 0x213a291c8d11015 0x54a2a0c841091e 0x150e2778111068a 0x15161a880dd0e09))))) (q (q (q (q (w 0x59c2b2c0e71621 0x15c0c045858f96 0xfcc08280c28303 0x1dcc18c857c8187) (w 0x69c0ab431991e2 0xe944a6457d8216 0x28744a786c48b0f 0x54624a81508b13)) (q (w 0x166e11786791585 0x30e44d88f10185 0x19fa2d5c12f10b1 0x18144f340b38166) (w 0xf141b483668b5b 0x16c6109871a86d3 0x1746316868d1232 0x19fa2f2c4550bc9))) (q (q (w 0x196c1a5837314f6 0x265c4e689e08697 0x190c488437393da 0x17de08487048beb) (w 0x17f61a8833b0ffd 0x1362304c65b15f9 0x23b44f2460f8806 0x120430f4613877a)) (q (w 0x183e298860e8c2b 0x246230bc05b155d 0x11dc22646258f2e 0x19c63208a008c5b) (w 0x1a0e44786ab10ed 0x54a17ec37b05f9 0x2d2a005c1570016 0xbc2bd468d86f2)))) (q (q (q (w 0xb60588157005a 0x2c6323865309b1 0xf2c2bdc2f706cd 0x13e415646538e92) (w 0x226c47884fd0e6e 0x1bbc376846b0f46 0x13b426b8157032a 0xab61f985910a9e)) (q (w 0xe9a235c1cb15a1 0x6dc56d43a785ce 0x90612082f10a56 0x92226bc9391625) (w 0x1c540f28af30506 0x7963ea87a30fbe 0x137a141c5e90e59 0x19ec0978a310df6))) (q (q (w 0x257c1f544f98972 0x16762ce867e87d7 0x23a43d18963017d 0x1cca05fc1ef0cc2) (w 0x7be173872f16ae 0x2632347c1cb133d 0xd5c00746b58a62 0x1b3e2e689108d9b)) (q (w 0x19ac44d88f10679 0x4ac0eb88fe867b 0x1b5e29689ae8dab 0x131a22dc45b1221) (w 0x2a7c07146f181ea 0x1ebc15840e3940e 0x174c59042b18af2 0x159c26345d38d12)))))) (q (q (q (q (q (w 0x129c226456792be 0xfac4c744a7893e 0x7e434485d90dca 0x21044688ab303f6) (w 0x1764372828887d7 0x184453c46e58d12 0x1dcc3b38181067a 0x177c2ae87a10f4e)) (q (w 0x22344fc88930cba 0x17541f984ed0222 0x1a244338871109e 0x230446988d50d0a) (w 0xc2c0048029130e 0x221c2a786e501da 0x220c0fc81e10b86 0x1aac449418183f6))) (q (q (w 0x14433580c2867b 0x60442040c380ae 0x60644883eb1016 0x184644986ab1119) (w 0x1a1434486450e31 0x1b96448830b0526 0x16b237cc0131639 0x126c30e45ad881e)) (q (w 0x1fe237dc44d1682 0x2a8a37fc43d095a 0x1c0e139828b052e 0x223408783331171) (w 0x43c009833c821f 0x21c2087c83d1122 0x43c4b8433d91a6 0xfac0c0880b067a)))) (q (q (q (w 0x20f440589671122 0x43e44883eb0302 0xccc105855716a9 0x213c385875b0516) (w 0x235434283cd10e2 0x1c2641e818311a6 0x177c2a782c711e9 0x22e45aa87f90cba)) (q (w 0x1c2410c833303b2 0x213c449870b0b16 0x143c342868910e2 0x60c0f088d311aa) (w 0x153c47a42c7907a 0x2d54162865d0bbe 0x213c10c83331172 0x1a1446a88710e16))) (q (q (w 0x224c2c5818311a6 0x78442d883d0a1e 0xb1e4058689058e 0x1c2618483330e15) (w 0x1b9408782c710f5 0x224442083eb0302 0xdec1dc8306821f 0x197c288881d01ba)) (q (w 0x21c4276850f1126 0x78434085670972 0x241c38482e70836 0x197c3654181907a) (w 0x143c10c88930496 0x8c10685b7110e 0x1a040c0858b01a6 0xbec0f082e70e12))))) (q (q (q (q (w 0x25c441e8061120e 0x143c2e988928303 0xb1e405818110ce 0x20c4183c1cb0a99) (w 0xb9c336821901d2 0x1704368884f110e 0x216c17f872f11aa 0x224c06e82c706f6)) (q (w 0x1444287844d103a 0x604433850d0a0e 0x202c483883d03c2 0x2d54164888c8303) (w 0x21c418489f31482 0x19b410c83210222 0x1704427888705ce 0x106c483883d11aa))) (q (q (w 0x220c5aa8a88858f 0xc1406980df1692 0xb9c47486b90f62 0xb1c427873b0e7a) (w 0x78432f88d50b82 0x106c4058907107a 0x19b42748098858f 0x20c407080e88133)) (q (w 0x12e44f9843f16aa 0x86404c88710612 0x213c44382e70cda 0x23542e0881d089a) (w 0x224c28b85090a26 0x202c483883d058e 0x26620d818110f6 0x2232163c21912a1)))) (q (q (q (w 0x4c44986ab0b76 0x219c4838333110e 0x22a1dcc83d1016 0x22e34085670b8e) (w 0x3f41ca85b70e01 0x159c28b8023041a 0x223435586811126 0xee443884b90116)) (q (w 0x219c4c2884f0e12 0x241c41e82fb0132 0x22440c0887b1016 0x2661f08a368117) (w 0xa2c3818b410c35 0x1cc40ab4181852e 0xf321dcc111122a 0xa2c14988310386))) (q (q (w 0x3d416b82070232 0xb9c10c84e507e6 0x213c2c58b550ace 0x2ac432286630612) (w 0xbec34288d50d12 0x26a44438557107a 0x81c1458b1687d7 0x10fe0eb8685134e)) (q (w 0x8341f588d512b1 0xbec21f887b107a 0x3d4012893e87d7 0x22521f5c3eb087f) (w 0xb1448540998132 0xdd410c888d122a 0x213c2c585c70cbe 0x221c46a8689116e))))))) (q (q (q (q (q (q (w 0x81c4d482970526 0xbec0f0843f041a 0xfac42d870d107a 0x8641f982d6858b) (w 0xb1404542d78cde 0xa4c107408b9122 0x96434283cd134e 0x216c34481d70b9e)) (q (w 0x59c2b28162858b 0x6c0b443eb914e 0xfae0e283eb01ea 0x143c4498b210589) (w 0x26fa162c2fb115e 0x10fe13982750526 0x1a1444980130611 0x21ec44686ab0aaf))) (q (q (w 0x22bc448808b058a 0x2d9a162c08b1122 0x159c44180d30cc2 0xb9c32281e10b9e) (w 0x13b433a884f0222 0x1cda184c30910ce 0x23a444d83050c52 0x13b40a986ef0dda)) (q (w 0x1c0c2c6888c8acb 0x220c107854f096e 0xbec0f083cf07c2 0x21c408885648b6f) (w 0x1a042ec886711a6 0x16ee19c82e703c2 0x202c2dd8a0b110d 0x55c11083b88b77)))) (q (q (q (w 0x1fe2110c1110672 0x6ec42d881d0702 0x2c620dec1bd036a 0x6c442d87f905ba) (w 0x21ec288881d0366 0xa4c45841b3837a 0x71c4b782dd0796 0x1741108970837b)) (q (w 0x224c1bd81bd0ff2 0x21c41f984ed0026 0x2304469888710ce 0x6ce0d981e10b86) (w 0x4c44988af1641 0x216c0dec8d310e2 0x2c120d9c80b0366 0x6f442d8925161a))) (q (q (w 0x220d9c1b3103a 0x131a09cc1330272 0x12e40dec0250046 0xe0629b844c8443) (w 0xb1404581b31121 0x4c43841b3821e 0x170644888d30773 0x6942b3818b0799)) (q (w 0x5d434482590612 0x230434286450cea 0x22fc452418b9016 0x21c442787eb122a) (w 0xd241ba88d311aa 0x224c32f818b10b6 0x22c44881e10b82 0x62e41882c51016))))) (q (q (q (q (w 0x16ec385856516b1 0x213c0ba810b05ce 0x78446988d510e2 0x20c440581a701ba) (w 0xb140d9818b103a 0x22e448810f0116 0x224c0ee84ad1321 0x5fc1b5837b079a)) (q (w 0xcba087c5d705be 0x240c3818227123e 0x56407f804b13c6 0xbfc39a86f30f72) (w 0x5140f0867b021e 0x5d62eb883101ba 0xd4445e81091571 0x14840cd418b81ba))) (q (q (w 0x514087817510e2 0x43e29f883101ba 0x15141e2842112c9 0xc1417f863306d6) (w 0x196c3dc86ef11d2 0x62c42780dd06a2 0x954198417583c2 0x144c284864d0302)) (q (w 0x224c56d8aef0d46 0xb7c1b5837b078a 0x15741e885e68337 0x18cc31786a7096e) (w 0x7dc44189650cfe 0x219c32d81e104f6 0xcbc2518ace8367 0x1eec0d98adb0e96)))) (q (q (q (w 0x1e9437987d50b12 0xbfc399873511d2 0x41c438867b0336 0x5d407f810b0202) (w 0x62c427810f10ce 0x13cc44f860d05be 0x20c406e835103c2 0x41e33d832e8203)) (q (w 0x1ee457b80ff10e2 0xcb4117860a821f 0x12e433d860f15fe 0x13bc27a887110ce) (w 0x9dc1cb8361021e 0xd4417d8adb078a 0x43e16f850f02fe 0x2bd443384f516a5))) (q (q (w 0xa4c1e681d90ff2 0x20c416f810f052e 0xdec17f87350de6 0x40443d850f1126) (w 0x1c441a881e101ba 0x43e080887b0a1e 0xa0401285b7110d 0x1c442eb84ab1472)) (q (w 0x219c0a7804b0a1e 0x13bc27a86f310e2 0x22f4084818b0e6a 0x21ec087884f05ce) (w 0xd440f088310202 0xf409f410181ba 0x10d409c80c70cf6 0x11341b184e10c1e)))))) (q (q (q (q (q (w 0x12e4286850707aa 0x154c52c883c821f 0x219c2c584a30b66 0x198c1be8a1882eb) (w 0x14b4286844c82ff 0x7f400441b38a62 0x219c2d98175107a 0x224c50987ee82eb)) (q (w 0x19f43538b6f04ab 0x11343aa84e084b3 0x43e286810f0a0e 0x9ee42081fb1079) (w 0x21ea140c35106ae 0xf84011810f04b2 0xf3212cc08b151a 0x56412781a5057e))) (q (q (w 0x20c2127c6f50e2a 0x6940d383c71162 0x19fc3158a26858b 0x22c4427890f1062) (w 0x1b441e2839915b6 0x56412386ed057e 0x56612787df058a 0x216c04880311311)) (q (w 0x20740ba806102b2 0x3e4076830b107a 0x19f40f081fb0402 0x96443384f501a6) (w 0x293a018c08b0502 0xdec42784a305ce 0xe5444984c108de 0x1444287881d01fa)))) (q (q (q (w 0x202c27a80d30366 0x25120acc84110ce 0x145c320844d072a 0x224c4dc85090a26) (w 0x56443d86a716de 0x91e01184b90cfa 0x2dbc44985cb0921 0x56443d80910d4e)) (q (w 0x19f41238293040e 0x22c40580310046 0x22cc3e7403184b2 0x21ec278834b10b6) (w 0x1df40d984110082 0x56625c817f1462 0x152c283850d0c59 0x91e287898882ff))) (q (q (w 0x136c0bf81d710b6 0x274c278887b0366 0x213c45e88e90faa 0x5d4004881d02b2) (w 0x39c3aa88d101e2 0x78406980230062 0xc612c88670116 0x216a0acc2470115)) (q (w 0x136c31681591412 0x1d544af81b30a0e 0xc425c84c7004a 0x2dbc248889282b3) (w 0xd4a0bfc67d0d4e 0x272c31f87650a3a 0x5fc41e80850b66 0x219c3fc849309e2))))) (q (q (q (q (w 0x58c0d281d302ca 0x943aa83cf0ace 0xc404884b9098e 0x21ec045867d04b2) (w 0x11fc5b4415982b2 0x12e423784df09fe 0x16b45b4424f8cee 0x93c06686550a02)) (q (w 0x128c09b81750cee 0x4de2b180250972 0x19dc2bf848309b1 0x21ec30c889e82eb) (w 0x22c0d984790906 0x131c2b482590ace 0x81a162c4b90062 0x1c0c0bf8893155a))) (q (q (w 0x22c33e80910d4e 0x15a401282590ace 0xc1601884b9098e 0xc260fd80611079) (w 0x69c32b88410326 0x143c40e88930316 0xa0427a81e10a22 0x19041828b6e8693)) (q (w 0x19f40ba82c509b2 0x243c1a4887b0ac6 0x4e4418897f109e 0x159c09b80ff004a) (w 0xc40ac880b098e 0x22c25c825910ce 0xb16353887a82eb 0x25fc427890f0692)))) (q (q (q (w 0x219c2b3813701fe 0x4e4418808b04b2 0xc425c84c7004a 0x2dba182c1591016) (w 0x5d424084770c32 0xc14449850916d2 0x213c487834910f6 0x3fc09c897f1062)) (q (w 0x56440588670cfa 0x159c09b8569004a 0x96401884b9098e 0x11dc33841758116) (w 0x2da459986a30c46 0x224c1038509071a 0x1a9c5b7870302fe 0x93c2b4867d0122))) (q (q (w 0x22c12c8567004a 0xc425c84c702ea 0x1094184884082ff 0x1f74369876705fa) (w 0x195c427867f0fbe 0x2074449867b07da 0x1444287890909b6 0x28640bf887b0366)) (q (w 0x9409b8175049e 0x12e42638567079e 0x96443384f50062 0x22c0ac880b0502) (w 0x4de030826a8063 0x3c0acc1bd0419 0x5d641e84b90992 0x5d440581bd0ea9)))))))) (q (q (q (q (q (q (q (w 0x8c4b041758972 0x202c097884e82ff 0x25e2127c3570686 0x113212cc677081e) (w 0xc16286826b8a0e 0x12e40ba887b04b2 0x219a0bac83d049e 0x1314382810f09ea)) (q (w 0x231c307410f81a6 0x20740d3810f0512 0x1434283844d0a22 0x82c40588310526) (w 0x12e43aa8139041a 0x3fc3a988830cb2 0x5d450c883d049e 0x202a087c4b9037a))) (q (q (w 0x8843aa820d001e 0x1324127810f10f6 0x12c0b2400f907a 0x21641a18887030a) (w 0x1c9c14483cf109e 0x1b34291880b1386 0x13240f0820d05f6 0x20f444186590972)) (q (w 0x8840458031001e 0x2429889b0821f 0x143428380ed089a 0x12e40bf820d098e) (w 0x213c030818482eb 0x102c443867b10ce 0x5fe26d846f09ba 0x6f603084f50165)))) (q (q (q (w 0x3b400481b302fd 0x196425c81e10a46 0xf3c55f883d1106 0x5d4012820d05f6) (w 0x22c007810f10f6 0x1384226417f8062 0x257c14485070443 0x5d4012817f049f)) (q (w 0x22c007810f10f6 0x29c2007c0310972 0x12e4127410f89ea 0xd1433f4175804a) (w 0x213c417880b09e6 0x196420184df0cf6 0x21645b18a191106 0x191c068800882ff))) (q (q (w 0x140c26d84dd0816 0x5fc226824f89fe 0x153c2af87a30faa 0x21641ed888716c6) (w 0x220c32c84b903c2 0x5d443d8025079e 0x5d601284b90512 0x3ba0bfc0250511)) (q (w 0x2bd2184c5070a12 0x1f9c0c082570bf6 0x21ec28787110bae 0x1e8c3ea867f09e6) (w 0x221c5b1854f0abe 0x606441865903c2 0x120c21d82530299 0x60413885c508f2))))) (q (q (q (q (w 0xf6c18483d5089a 0x243c405834502fe 0x5d44bf8755109e 0x5d601283cf0972) (w 0x221c50c854f0fb5 0x5d20bfcb630cb2 0x22c018800f098a 0x5fe0bf888282eb)) (q (w 0x11320c0c54f096d 0x94e24d84a509fe 0x2d8c20482710866 0x9c62c589650b42) (w 0x2cc07f80d3049d 0x21ec27981bb0326 0x12ac252890f089a 0x12e4219897b0936))) (q (q (w 0x9cc47d861c8377 0x93c229820e849f 0x240dd8409085e 0x1f4036880b0ff2) (w 0x12e4025801b00fe 0x175c13888830cb2 0x1134284878a8377 0x100c252824f90f6)) (q (w 0x6ec21c843d1472 0xc400781750bae 0x2dbc43d41bb8116 0x6ec184c7110a1e) (w 0xc220ddc08b0cfa 0xf413343098cfa 0x16fc209823109be 0x28b405943498cee)))) (q (q (q (w 0x202c3fc84f500ba 0xd2e0d281d703b2 0xd2c1a9c9a10609 0x1aa4353885b10f6) (w 0x219c18486590972 0x220c0ba82710376 0x232a1a5c08b0062 0x213c45e88410616)) (q (w 0xdf606981e11356 0xe438281091061 0x34c42085230a82 0x19ec4bf819a8073) (w 0xe417f88bd109e 0x34c0f0837d034a 0x19fc3ef86d30046 0x5d413888830cb2))) (q (q (w 0x2440458031001e 0x21ec28b84f1103a 0xd2c449850f098e 0x219c18484b90cfa) (w 0xc604581750376 0x144c4bf89450899 0x12e428484c70046 0x2464c4885a8073)) (q (w 0x25fc581419b8072 0x66c16f834913aa 0x243c50c85bf045e 0x12e418480310cc6) (w 0xc6045800f02ea 0x202c0cdc9c31081 0x58a0ddc3450676 0xc1416242718b0a)))))) (q (q (q (q (q (w 0xe44a288930693 0x213c33d84b9025e 0x25fc12040398376 0xd4442d884103f2) (w 0x19ec01c880b06aa 0x5d401881bb109e 0x22007c08b001e 0xcb4018c8d9045a)) (q (w 0x188a01cc2f10a56 0x152400285fb0bae 0x1a9c4e7887b08be 0xb2c22986a5111a) (w 0x4c44980c709ae 0x2b6c01c864510e2 0x99c185856682eb 0x1c4416f890311ba))) (q (q (w 0x2b6c01c86450026 0x2401e81f903e6 0x2b6c01c832902ea 0x20f442081f303f2) (w 0x21c41ab828106a2 0x30c481886682eb 0x19fc0c987d30096 0xca40d3854f0e22)) (q (w 0xe4418888716c6 0x220c56d81310b36 0x8fc0fd81f303f2 0x4c44986570cce) (w 0x207407f831709de 0x35452840398322 0x30e0c9870500c2 0x178406181a5139d)))) (q (q (q (w 0x5fc57987110436 0x207407f81e1110e 0x1e8c01c883d0322 0x19fc3e988f10faa) (w 0x4c44986570cce 0x3c43884ef02ea 0x11b2061c8830116 0xbc423981311272)) (q (w 0xa9c06987288377 0x30c0dd88310282 0x4c44986570cce 0x64440e82f1028a) (w 0x3c43881750072 0x2a1c19640c38116 0x219c50280090086 0xa9c2be80d300c2))) (q (q (w 0x81456d81311062 0x1f7c37a80c30402 0x224c32b86670cfe 0x207417884ef0026) (w 0x5d401c883d0322 0x30e045800f10e2 0x2a449c88d90011 0x8142a98adb013a)) (q (w 0x1d4c2d788390402 0xbc401c80c30b16 0x22c007817510e2 0x154c40f883c8073) (w 0x281443384a30b66 0x2a62c58009018e 0x2232061c5530f6d 0x20e425185951206))))) (q (q (q (q (w 0xf402280c3110e 0x5da021c58b0086 0x9e422682f70d2a 0x219c04e87bd0bd6) (w 0x16cc2a9867915ce 0x20f42d7883915b6 0x940fe82030282 0x162c0a280430152)) (q (w 0x1a9c3bb887a804b 0x2d8c11782df0b72 0x943a989650b42 0x21c400988930b16) (w 0x10e0668008804b 0x11606e837b05fd 0x11440e85110589 0x27653887df0da6))) (q (q (w 0x224c33381e1004a 0x5d443884ef0026 0x144443d40259082 0x199c0f0809c8153) (w 0x21c427780131126 0x22c01c884102ea 0x1e6c433409d801e 0x11ac41e82090b66)) (q (w 0x224c353871110f6 0x4c00d8141013a 0x941498871028a 0x276045800f0072) (w 0x30e40e81a50201 0xb7c066cb0f0796 0x81c353871110f6 0xa4c56d809d0262)))) (q (q (q (w 0x224c01c8841004a 0x22c00788710026 0xb7c23580cc804b 0x276288881c8073) (w 0x24c43ef86d3008a 0x81c00d879b10ce 0x2b6c01c883d0412 0x21041a881e10526)) (q (w 0x6c36f80808073 0x1d4c3cd86790aa6 0x219c2c5883904da 0x24c45388831141e) (w 0x23a437987d515ee 0x199c0f080450e6a 0x13bc0a280131126 0x27441e8351062e))) (q (q (w 0x30c57840cd9082 0xe4066846b161e 0x199c353871110f6 0x210427780131126) (w 0x273c388403990e2 0x30e01c88710026 0x20e43a982011579 0x16c0e387f8819b)) (q (w 0x199c15380b31062 0x4060d2835709de 0x16c3fc81d90589 0xef419582110496) (w 0x1c5408080d314a6 0x30c066867f0fbe 0x199c0f0883d06ae 0x13bc00988930cae))))))) (q (q (q (q (q (q (w 0xe40c8881d10e2 0xcac49c80308187 0x7cc0fc8adb11da 0x22c01280390186) (w 0x23743884025801e 0x22c00788710026 0x3e4153881c8063 0xc7c172830f01a6)) (q (w 0x199c33f87df0e82 0x13bc00988930cae 0x2d8a01cc3450222 0xe44b285a11496) (w 0xc41cc88b11062 0x21c404588d90012 0x7ec012884f001e 0x1682018c1f903e6))) (q (q (w 0x1b7201cc58b1252 0x1b1c18f84450c6e 0x3543a087e5005e 0x2844293852501b6) (w 0xa9c0c987df0faa 0x69c01c867f02b6 0xe6445882bd1062 0x13bc44986570cce)) (q (w 0xdac44183450222 0x134423a8602805f 0x1154528841f0aee 0x221c0bf854f14da) (w 0x2aec35d8a5b0f82 0x64c00580d50096 0x220c08881e10e0a 0x1f7c37a87410542)))) (q (q (q (w 0x19fc3e988f11136 0x4c44986570cce 0x3c43884ef068a 0x1c4420e860d0116) (w 0xb2c1c5881d005e 0x7ec0f980311272 0x21c40098025109e 0x114a017c08b001e)) (q (w 0x242158039897a 0x24d452d8607029a 0x25942d08b6311f2 0xdfc165802f0b16) (w 0x7cc0fc80311272 0xd22017c08b03f6 0xb7c0098893165a 0x162c4b285a116c6))) (q (q (w 0x27840c588308063 0x1a9c43d8511103a 0x4c44981e105be 0xc438881f709de) (w 0x1342018c8410026 0x2aec01b8193031e 0xdbc1d1821f0446 0xaac06b80df06f2)) (q (w 0x2a7c19088bd122a 0x1f4c3a086d31136 0xb9c0188a710fbe 0x78411f802f1082) (w 0x4c44986570cce 0x21c408883b709de 0x944278345001e 0xdbc2d8402f8116))))) (q (q (q (q (w 0x245434680d701be 0x1d043698321117a 0xc617383450cae 0x1e6c573801b104d) (w 0x1c443a9887b07c2 0x24c453886a710ce 0x2a0c44380310fbe 0x224c33381e11082)) (q (w 0x20f408884ef0026 0x30e202826a8063 0xf842b58ad90bd6 0x1d4c43d88670aa6) (w 0x1c442c588390b66 0x195c333867f0d4e 0x33641e80131126 0x1a9c43d80c315b1))) (q (q (w 0x10da061c0131126 0x30a06ac40d00ce 0xf842b580c38bd6 0x1d4c2d788670aa6) (w 0x20f42c588390b66 0x36e1f0803881af 0x297c02a88d70c05 0xbbc124824b02d6)) (q (w 0x199c180821907f2 0x1561a2811109de 0x2b9a06ac4ad01a9 0xa402a88870186) (w 0x8141f080db0012 0x30e306887103c2 0x1fe428c8ad910f5 0x35620685bd01aa)))) (q (q (q (w 0x134c26a847107fd 0x18e42f084f701b7 0xf6c2af85610df6 0xa410580d5079e) (w 0x106c41e81e10006 0xa62de85751106 0x178427b8a2101b5 0x158437d863b0c72)) (q (w 0xf3c39283db0abe 0x16f42ba841b03c2 0x7fc01c800881ab 0x146451c887a81b7) (w 0x36c105801b0dfe 0x199c2de802901aa 0x44400988930cae 0x35c06188830f46))) (q (q (w 0x1c543ea87d31136 0x3343ef87410dea 0x21c401884ef068a 0x86c02a4029907a) (w 0x30c4418029110e 0x1c543a0883d03c2 0x3343e988f10fbe 0x35c27783450062)) (q (w 0x2072014c60d10e2 0xc615985190152 0x131a02ac867107a 0x11f4254844d0976) (w 0xa22054c0b5017a 0x1284254844d0976 0x6c043803b0172 0x12a450a403b8042)))))) (q (q (q (q (q (w 0x1fe401d80bd0152 0x860a2802100aa 0xf3c2b4877f07f5 0x4c077403b8b6a) (w 0x1222043c87100ab 0x1fe40438507095e 0xc457385eb0b6a 0x34c0d280210076)) (q (w 0x1c3c4438193057e 0x219c1998061159a 0x195c33381e10052 0x20f408880131126) (w 0x1d9c3ef87150dea 0x13bc1a280cd0fba 0xbc388887101ae 0x21c40098025109e))) (q (q (w 0x2b9a010c08b001e 0x16cc2d7886707c2 0x2b32012c23f1072 0x943a940298b66) (w 0x840484025907a 0x22c00788710026 0x34c17f85228043 0x1e6a017c02103c2)) (q (w 0xc651d8a030d7e 0x3c43880131311 0x8c550403b8116 0x2d648282708153) (w 0x58c38e80050285 0x21042918a9903f6 0x2a405a83170676 0x22c02a81d707d6)))) (q (q (q (w 0xec42d800f10e2 0x2292002c0211016 0x245439786d112d2 0x2104288881d06f6) (w 0x1c7412b814304b6 0x195c0f087c51176 0x20c443880131126 0x2a405a831707d6)) (q (w 0x2c1c388405583ae 0x2e416f87108173 0x2e60eb80a903ee 0x58a05ec28b087d) (w 0x83a02ac1d700aa 0x1a44c580f70172 0x2f402a80e70012 0xfac05480b5062e))) (q (q (w 0x3c438801303ae 0x202c01d885b0116 0x224c16280050042 0x22c00788710026) (w 0x22c0078086800b 0x129c167801680ab 0x14342838085089a 0x6c004820b1476)) (q (w 0x1c7414989390716 0x210429186d90f8a 0x216c02a81d7000a 0x5e010880b0076) (w 0x229c48283170769 0x219a043c1630786 0x223427580a98062 0x195c33386a50cfe))))) (q (q (q (q (w 0x21a05ac0131126 0x9cc13a828b0526 0x21e17d81d7040e 0x21e043801b0f89) (w 0x9401788df0169 0x81c40e829706f6 0x21c01180f1041a 0x15455f801705f6)) (q (w 0x202c01d885b000a 0x21c400988930042 0x29ba002c08b001e 0x219c414883907e6) (w 0x1b5451e898b0cf2 0xb9431d884f120a 0xc0c59e8ae103ce 0x1f4c36988f105fe))) (q (q (w 0x199c55f883d0fbe 0x16cc054400f83ae 0x20f4352888d016a 0x5e0098893157e) (w 0x1314010ca1b0899 0x219c03584ab0a0e 0x14343a9867f09d6 0x3c352888d002e)) (q (w 0x3c4004881d06f6 0x514069852301ce 0x224c32b8667157e 0x384190400f8026) (w 0x3fc48282e70432 0x248c2de8887136e 0x1e3c283844d0906 0x143427588670956)))) (q (q (q (w 0x223444187530cfe 0x51429f86a5002e 0x195c3338abf107a 0x75c1db80131126) (w 0x51448289b6802f 0x220c0188710804b 0x14fc01282e70f92 0x582012cabf107a)) (q (w 0xbe0258243143e 0x221c38885b5146d 0x109c1e783f3098e 0x16cc27580130852) (w 0x113c1ec4031907a 0x7c42d882a48077 0x114434d83710ba2 0x1c8a02ac1e706f6))) (q (q (w 0x154402a84450966 0xec21283f307de 0x1b1c3ab802f0062 0x79c06c88830d8a) (w 0x2cf434687c91442 0x195c33382e7122a 0x4c449837b05f6 0x20f42d984eb0fca)) (q (w 0xc64828162805f 0x1b4c3b3802f0139 0x1f543ee87410e2a 0x13ac2d989d30fbe) (w 0x3c0188abf107a 0x1b4c012402f83ae 0x20741bd80170fbe 0x224c01788670a22))))))))) (q (q (q (q (q (q (q (q (w 0x5e00783b70026 0x26540b1871d0085 0x75c00780171082 0x3e0098091000a) (w 0x143c0eb83530e21 0x3c438824710b6 0x5e0f48180801f 0xcf2012c52d1449)) (q (w 0x1bc2017c1cf09ca 0xbe4004803187c6 0x12e40a485ab0ee2 0x20bc56087e08087) (w 0x524097804300fe 0x126c1c040438972 0x3c45ad845703be 0x2924417840b0882))) (q (q (w 0x2b042eb87550012 0x230c44e405580fe 0xb8402a800307c6 0x1fc132826905be) (w 0x10d202ac0430bae 0x5c441408784a6 0x136c04383cf07c2 0x34c291840b05ce)) (q (w 0x213c56081650012 0x1d5442c88870086 0x612043c80b0972 0x20fc44181e90fa2) (w 0x39c0608a3b1082 0x21c025806b0012 0x1d5442c88871072 0x15441e83430062)))) (q (q (q (w 0x21c425c8043109e 0x13c4273880b10ce 0x14017889109e6 0x864479402f8a7e) (w 0x10e2c9854f154e 0x1f2402183d303dd 0x2292021c66d05ce 0x23f202ac39b066a)) (q (w 0x13b426740878be6 0x111c225851a8117 0x14341f086ce8153 0xaf413c40b58c86) (w 0x14dc1ea84de8173 0x4ec25c85131212 0x30e00180fc817b 0x188c310829b0171))) (q (q (w 0x15ec1e240b986be 0x265c168838e819b 0x1a5a06ac925037e 0x35e1b286550a0a) (w 0x2cca06dc4a50dc5 0x1af2070c2d113ca 0x1ba2028c05700a2 0x27940c341018cf6)) (q (w 0x71c05282988263 0x1dc35f40a5859e 0x52622384488277 0xcc20b0c4131035) (w 0x5d633d82f9026a 0x5de03684070915 0x26920bfc2e315a5 0x1c061418181ea))))) (q (q (q (q (w 0x30e09488b2800f 0x6161af828d0569 0xea0c7c9eb10e1 0xa142ac85e50a3e) (w 0x3b41894015802a 0x6464a980088077 0x6460c882050011 0x222c43a86a510f1)) (q (w 0x6fe34188888377 0x12ec263850b000d 0x77e06e8a9a838f 0x19940628a3f1169) (w 0x2c01b80e283df 0x44450885430636 0x2e3ef86f50e82 0x3ca01bc67d031d))) (q (q (w 0xe240db40e3866e 0x29e0e480a681e7 0xcca0c7c66f0969 0x12fc36b41b78682) (w 0x36e2e480da8393 0x16720fbc66b046d 0x197c34641fb8cca 0x22e2cf808a83ff)) (q (w 0xa205cc1850171 0x4ac53e402986ae 0x8261a087088403 0x2d1a01ac2e70069) (w 0x9cc53f420d8c82 0x86e1a0870e841f 0xb2210fc64916c1 0xce41d34223847e)))) (q (q (q (w 0x7962c981e4846f 0x4da021c3370085 0x164c00b41378b3e 0x5ae336816a802f) (w 0x6ba120c66111c9 0x196c2a241af8cd6 0x91e33683188487 0x222129c59f05ad)) (q (w 0xcdc0f840898352 0x36330800c83e3 0x2a42016c58f0059 0x166c1d28adb1192) (w 0x75c3c74265845e 0x9c6230892284db 0x221c41e8aa71105 0xce432f83028503))) (q (q (w 0x2b6c196428585ce 0x92653082488517 0xa3632f837b1159 0x1132149c459133d) (w 0x17a423d42a58a12 0x1c4c16f85a70b16 0x3c40542a786b6 0xaae1ae8734801f)) (q (w 0x23a44da80df0069 0x1cf43d886b90e76 0x1e40fa40358642 0x7d60fe826881bf) (w 0x196c48a8a9d1179 0x6c54041fd8676 0x133207bc0f70302 0x11942fd42b5845e)))))) (q (q (q (q (q (w 0x8542bc42bd853a 0x1d143a442158c02 0x65624a8194858b 0x2582164c07907bd) (w 0x6c48642d78032 0x108a171c64f146e 0x16cc08642ef8cba 0x40652b8100821b)) (q (w 0x8f20fac07903e9 0x6b40c9423d807e 0x117404a41ad80ba 0x9cc16789c70176) (w 0x3844c18366859f 0x922185c2df071a 0x84e10987410e2a 0x2102124c1ab0d45))) (q (q (w 0x18944e943199272 0xca62558af8863f 0x146a196c38d1081 0x17b2199c45906c6) (w 0x58219ac5530b6a 0x57436d4161825a 0xe3418583cc82bb 0xd610c80348687)) (q (w 0xd26146873103bd 0xd2e3118b0b0c35 0xb9c19c866d0069 0xd562038432806b) (w 0x2f21adc7b512c1 0x37c2fd40bd8cf6 0x175c3bb81f50592 0x12ac55f80df85be)))) (q (q (q (w 0x12ac28780de83eb 0xe5c1b0874881bf 0x334493427784ee 0xb141788276819b) (w 0xf043bb861f0b7a 0x110a162c4ab0a1e 0x1ad2164c5bd0812 0x121a1aec60b11f6)) (q (w 0x17cc13584030a62 0xea4056835d0c3e 0x3340ec83bf15b6 0x1a3c33d8003135a) (w 0x2b606f84ab0592 0xeec14d835d0c3d 0x19ec2558adb0752 0xb441e0865286bf))) (q (q (w 0xb14139835c86c3 0xf2c33d84ab0c3e 0x143c14d89c4858b 0xd7c1b082c486bb) (w 0x245a162cb4d0cf6 0x9dc102879f0032 0x334162829b06ba 0xb245a6867b0a1e)) (q (w 0x2b2102c0df0956 0x12ac164820506be 0x9443d680c4815b 0x160c443883d1106) (w 0x220c06e8250818b 0x816405881d107a 0x21a128c4030d69 0x101456c427785b6))))) (q (q (q (q (w 0xb261df8774858b 0x13bc33f82050fa9 0x2104438880b1102 0x17ec14b802701f6) (w 0x162c21885dd057a 0xb24310861f1392 0x9b42a581cb0282 0xc25586b70902)) (q (w 0x143c0fa8511006e 0xf8c13582c501be 0x55c4ee87ec81bf 0x1bd4418810b0afa) (w 0x12c277867f0fbe 0x14fc1db8141136e 0x22044388019006e 0x172403b83070a1e))) (q (q (w 0x110c37b84350b16 0xf8c0fa826b01be 0x37e255850f0a22 0x37a0a0c4ff0a95) (w 0x2b644680ad0a1a 0x37e277857d1061 0x20720fac9cf1081 0x19fc3ef86f501be)) (q (w 0x12c440866709de 0x10cc21a858b0b92 0x37e28884ab0a1e 0x1f543d1828103e9) (w 0x162c2eb85bd0cfe 0xf3c1f082711102 0x1534241847f01be 0x199c255850f0a96)))) (q (q (q (w 0x14d405940df89de 0x19fc3ef86f502a6 0x1ca2102c66709de 0x185c407426d85e2) (w 0x37415187ed0216 0x814069826d1082 0x172433f87df0dea 0x13bc333858b0bae)) (q (w 0xf4195410b834a 0x2b6c3cd8271807e 0x3044a0826d0012 0x18142c1426d85e2) (w 0x81404c82819246 0x143c136884101ba 0x101c040426d8956 0xa041f0879b0866))) (q (q (w 0x207413680d3040a 0x6940a284ab0a1e 0x72c0ec86570216 0x342102c53f0a22) (w 0x5ec1e282f9064e 0x9d414d80090b72 0x13142fd806d09ae 0x12041f084c30876)) (q (w 0x2bd45a8841714c6 0x42c10282df15fe 0x12ac287853f0cae 0x7640e5844d0a22) (w 0x113428780df1126 0x3c0be880a81a3 0x2234438850701a2 0xf84194400f815a))))))) (q (q (q (q (q (q (w 0xbc407982650bf6 0xb7c57a85d70a1e 0x21041a8880a81a3 0x3c55f817d01a2) (w 0x941ea400f911a 0x9633d813512f6 0x19ec09e81c90441 0x344012800881a3)) (q (w 0xeb2007c0ad001e 0x2b6c1d483670be6 0x3a056c447074a 0x2102007c8670a1a) (w 0x3c07740d18586 0x21c2de80ac81bf 0x19c0044087894a 0x250c2568435015b))) (q (q (w 0x5cc52388d903ba 0x61c0578189098a 0x28d41a1830b08da 0xbc406f848f071a) (w 0x219c007888d1082 0xf8c00f84c6815f 0x240ba8870803f 0x4f443840df8476)) (q (w 0x3cc484887081e7 0x187c305848301be 0xa7c00f8093095a 0x21c1d485bd02b2) (w 0x19041d2836715b6 0xea40988b310c96 0x1a441d28367010e 0x17c428b80130d46)))) (q (q (q (w 0x126c0a5401f95b6 0xbec00f40878a76 0x7e4468867015e 0x10bc3db8a7703b9) (w 0x12b415a822f00fe 0x175c4d589910696 0x2b6c1b385f1003e 0xe944468867001e)) (q (w 0xea44f283a90756 0x24e00c8008803f 0x7c46e867b0199 0x4c43440cd911a) (w 0x33606683b881bf 0x2f4065c0cb02f1 0xee428189e30a2e 0xb0413c40bd8b0e))) (q (q (w 0x9dc10f40bd817a 0x3342de80bd041a 0xf1205ec88d10ce 0x7c44680bd05a2) (w 0x11540278a50817b 0xbac06e855d1032 0x1f243c182ff0c76 0x1f7c369871503d2)) (q (w 0x2c6a027c7d50f46 0x6d406e802d001a 0x13c41d880f0a9e 0x1bd436987a311e2) (w 0x19fc3ef87d50fa6 0x3659a865b09e6 0x1424226849b0355 0x144c3d28af30bba))))) (q (q (q (q (w 0x7a406e82ff0e66 0x3441b8873102a 0x196c50c85831106 0x2794150839306d6) (w 0x10241dc400d966a 0x16f43038235029a 0x364f2800d005b 0x1dc0b280d30189)) (q (w 0x1a7c32a82f90012 0x137c1f68555166a 0x21a027c67b025e 0x844027807789fe) (w 0x295c097832b0466 0x49c36183b90202 0x279401682d11016 0x49c03b8100805b))) (q (q (w 0x177440583b905a2 0x219c007800d005a 0x223405e89e5003e 0x2d44152400d815e) (w 0x219c00685c901b6 0x223405e89e505a2 0x27541ca8a32801b 0x184c113820f16fa)) (q (w 0xb4400685d71356 0x219c05e839313ca 0x3644680af05f6 0x26d200fc3a913b5) (w 0xa6c2fd402d9276 0xee17a803a809f 0x86a039c0730159 0x47c0b1407789da)))) (q (q (q (w 0x46c1fa84d0810f 0x2be3568892815b 0x21a05ec35b1081 0x21e0e0870700de) (w 0x12c2062c111092d 0x10cc21c845900ce 0x2dc147809480cf 0x3e442040958176)) (q (w 0x54c3988284816f 0x2cac14640bb8672 0x69c05d40cd81ba 0x36e35688628177) (w 0x1a1a079c9f5109d 0xf842e684c70c8a 0x4061c5884081f3 0x1d42085c67304a1))) (q (q (w 0x4a43fb411b8b1a 0x49e33485f6823f 0x4a633481090359 0x4c61e583d7078d) (w 0x231209ac403142d 0xbd4420413d8cbe 0x5ce08c825282b3 0x5f61bd86d91081)) (q (w 0x21020c3c1f31081 0xc444204189861a 0x6b618788408357 0x21020e0c37f1081) (w 0xc4c42041c98712 0x7ce18a884083bb 0x210207ec2fb01f9 0x3ec42040ed81da)))))) (q (q (q (q (q (w 0x7e60fc884081f7 0x2102102c2f11081 0xe14420420d85e6 0x86e1c38840841f) (w 0x2102103c2fb040d 0x245c42042219266 0x8d64f688408467 0x210211dc98f1081)) (q (w 0x25ac42042519226 0x9b64fc884084cb 0x21020a3c1471081 0x304420427593e2) (w 0x9de45588408183 0x2102140c2951081 0x394420428f8f6a 0xa564ca884081cb))) (q (q (w 0x210214fc2fb146d 0x27c42042a1952e 0x1be0378840813f 0x210212dc25b1081) (w 0x2a6442042a391b6 0xad63608840854b 0x2102160cacb1081 0x231c42042c38766)) (q (w 0xb261f28840858b 0x21020b8c1711081 0xdcc42042db956a 0xbce366884085e3) (w 0x210217ac7291081 0x236442040398072 0x6460c8884085f3 0x1a0e3c2fb038d)))) (q (q (q (w 0xbec171400785f6 0x3de07b884085c7 0x210201dc03b1081 0xbec04c415d82ba) (w 0xbee19a88408133 0x1c7a043c0871081 0x1bac08e839d073e 0x77a000c0010d8a)) (q (w 0x2ac4435411d80ba 0xc1e495804483bf 0x83e106820f03b9 0x22520bdc50302f5) (w 0x10415181910c9e 0x64601c8433087a 0x1b12052c0a50631 0xad2029c5b100a6))) (q (q (w 0x1c4444842a383ae 0x12c15582fc856b 0x69441e87e7103a 0x202c1c180350a96) (w 0x17f442788831126 0xb7c57a42ab9122 0xc2c0ed854a8617 0x1f9c03e81ad009e)) (q (w 0x3fc09982ab0162 0xf5408584990a62 0x48c0638a8d0a22 0x94283844d09c2) (w 0xaac060850f0a1a 0x126429880ff0246 0x144401283d50216 0x113427080c7151a))))) (q (q (q (q (w 0x221c287850d0a0e 0x1434283844d04b2 0x113408582b50972 0x9628685070a1e) (w 0x131421a863f0125 0x113408582b4809f 0x1f628685070a1e 0x24e25c8259110d)) (q (w 0x220c41e803505e9 0x13c3f3880b109e 0x9409f8003007a 0x3fc03e8a130956) (w 0x191c201853109c2 0x24c25c860f0cf6 0x13c45480088127 0x14cc027c4030972))) (q (q (w 0x1f425580250126 0x27f402740938a62 0x12ac01285310126 0xc82012c30500fa) (w 0x1ba027c2e70676 0x191c0d5406f83aa 0x24e06981aa80fb 0xc82058c73902a5)) (q (w 0x982063c217022e 0x15aa085c269101a 0x45e1ee85eb0b92 0x131c0118297040d) (w 0x190c32284150ad6 0x10f2091c6810047 0x1a12099c5c9050e 0x1054343413f80fa)))) (q (q (q (w 0x19142b341ad8b9e 0xcf443741d5827e 0x111c24f809483b7 0x85e0e582f0812b) (w 0x9a12cc0f11129 0x9e1018571053a 0x17e4101c0050ae1 0x12e41dc864f004e)) (q (w 0x10d420387e30012 0x4ec21e85c9088e 0x2a2013c3e11476 0x118c101413b8026) (w 0x12ec013844d07c2 0x116428d40278c9e 0x12ec19980268407 0x3e414381be853b))) (q (q (w 0x9c1b1829d01e2 0xd8c0dd40f98976 0x12ec22c844d0936 0x1e12013c0f9004e) (w 0x78c0f3863b042a 0xee207cc2ff0606 0x82013c0270972 0xf84283850d06c6)) (q (w 0xc451d800900d6 0x13fc1014021804e 0x4d426d84350fde 0x4d6035812d0816) (w 0x4d443880130375 0xc451d80090042 0x6ee1f0802704b2 0x1fbc2fa89811121)))))))) (q (q (q (q (q (q (w 0x6ec1f0842d08ee 0x1fbc51741bf88b2 0x4ec101c88910ee 0x1ac0df84390b9a) (w 0x8409a81bb03b6 0x9640188a3b0012 0x80a09dc3e1004e 0x10f421a85cd080e)) (q (w 0x1ac01081bb0276 0xc41f08a3b0012 0x1afc21e4021804e 0x8ec460812280d7) (w 0xf8401085c9004e 0x116412741239122 0x1724035849b0956 0x48c0108a3b0062))) (q (q (w 0x2432010c3e1004e 0x1ae2e48027800a 0x190c0778a411121 0x126c226850900d6) (w 0xf8421984590956 0x140d1406b8b92 0x132400980a90832 0x952091c53f00d6)) (q (w 0x48e09188710d4e 0x21ea06fc50f01bd 0x1204310413b8246 0xa5c103844d04ae) (w 0x190c20a856b0036 0x141c25585c907c2 0x20200dc79b0a1a 0xb8c0ec88950032)))) (q (q (q (w 0xf8435b83290a96 0x1e6c25585c90042 0x68e2a98b5e8103 0x6c0d180810121) (w 0x141c286812301be 0x225200dc06b0276 0xf8403c801905c6 0x6c012887a8033)) (q (w 0x290200dc8910246 0xf8420d8b590046 0x146a00dc01b0b92 0x193c03681170f36) (w 0x71c44a8a330132 0xf8400d8003000e 0x5da003c5c90042 0x113414f80090936))) (q (q (w 0x6e2e483e1097a 0x8e226849b06a9 0x6c44a80eb0011 0x1c28a850b0046) (w 0x4ca00dc3e10b92 0x1c285801b0032 0x22003c5c907c2 0x661f080070072)) (q (w 0x6e01184a509f5 0x8e164864f04ed 0x8c1f0801b0031 0x2242003c5c9000e) (w 0x1c284850701de 0xc8c0628846800f 0x190c34080068033 0x1e2e480270b92))))) (q (q (q (q (w 0x53a011c4bb0899 0x9e0888219048a 0xe82035c36b02f9 0x14c38f406d8c5e) (w 0x206051809480a7 0xfda04ac39d1149 0xbac0f380f913f6 0xbfc319863b05d2)) (q (w 0x25f204cc59f0606 0x9dc00487550816 0xa9401082db0182 0x1f1443d40a38972) (w 0x12e446882890302 0x392051c8710146 0x2408081c102f6 0x234408f819b051e))) (q (q (w 0xb14196851a818b 0x10431f897d09fe 0x1c740b2855b03ae 0x66c22f88d1025a) (w 0x3141f480a281bf 0x28e438819b01be 0x7ca062c2691079 0x1a9c05140e58202)) (q (w 0x234406f80bc8147 0x21c40518893065a 0x2f618e84008147 0x21c446980a31121) (w 0x18e0e980628147 0x2206fc00503e5 0x22ec38e82a30182 0x127c14c40c183ae)))) (q (q (q (w 0x82c263895f16d2 0xaec0378507052a 0x33c18c82d904ca 0x28c264814304ea) (w 0x37c0e081c90202 0x21c0eb81630e3a 0x3dc38e808480df 0x30403781d70f8a)) (q (w 0x21612d814280df 0x724264825713c2 0x33e4fb8318810f 0x22c405184c90109) (w 0x21c067825d0796 0x28c38e816902c6 0x30403781d70392 0x8640b5406f81be))) (q (q (w 0x9fc3538890810b 0xcb4449887b013e 0x1be037808781be 0x4ac004815d0f89) (w 0x58c043806f0242 0x20f2037c08703ae 0x2344037408780d2 0x20f40b7825280df)) (q (w 0x177c071409f85ce 0x84c52280528147 0x16402f836f0e2a 0x23402187b3022a) (w 0xb9c1f982910ed2 0x7a410c85910cda 0x4f2021c0e30bc6 0x80427c405381a6)))))) (q (q (q (q (w 0x17e31c840080b3 0x5bc2e380431105 0x22bc344884f107a 0xedc45c888d11aa) (w 0x25dc443855700de 0xdec02981628087 0x156c418881d0386 0x86419080ff0232)) (q (w 0x155c03782e702de 0x1cf44bb88870cd6 0x42a029c83d0e66 0x15b42fc827305aa) (w 0x299c0d6864307ce 0x25c418b80530b9e 0x142ab869912ee 0xac2046c0430c1a))) (q (q (w 0x180410e839f012e 0x20415f87f90112 0x1134418825f08ce 0x141c28681251316) (w 0x1a4355887b03ae 0x3d440e800906f6 0x67c26380d301e2 0x1bf4335800500de)) (q (w 0x220c2c685570a9e 0x10c4bb8887011a 0x131414440818c8a 0x22632281d7134e) (w 0x22443d84e505dd 0x153c2ab8081079e 0x10c04688830b1a 0x25dc44383f30836)))) (q (q (w 0x2064b88b590d0a 0x14e040805312e1 0xe8c0e1895b0131 0x7fc07f81191062) (w 0x1d043698aab0642 0xb9c335865f076e 0x2b8c300821902de 0xfcc2cc87b112e2)) (w 0x24f4441802110ce 0x14c3d2806f0aae 0x25dc4438043107a 0x103))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1744443222983347055652775141621764),(2,165),(3,16175112393),(5,62642323690829945701165248857747193881),(6,9334921796638550655048),(7,8301904128510815764552),(9,2072663),(10,504463087085592613),(11,255046175978743030759926603796),(12,963870386418819095),(13,8892375598501811748999),(15,1040437629077045423),(16,15369576601),(17,14161658060),(18,15101255881),(19,141574580214264433019223854479122104483848),(20,89464975092337560468619289),(22,16783288437494988754339428668960571400),(23,16174030937),(24,115462211051653),(26,31133566345106709893292054),(27,14362288247),(28,13154541620),(29,103365100068916),(33,1121502420355907671),(34,93091900048575592447320089),(35,1035941177416278183),(39,93696215663654594907783190),(40,1787969185918369801),(41,1909663144156012631),(42,11437373174605322559519),(44,8486470657789723410585),(47,108202698242193038772723753),(49,869278850789548167),(51,594281344819589377503037784199),(53,720660061407911965),(54,126034907542391571719430212),(55,12953264180),(57,110510717673609),(59,84628017435285879810891796),(62,135800693096500),(64,15976001870253834575959),(66,2454443940286366640565195148435478),(67,84121834545192),(69,99135717629532080812924953),(71,131406606581964),(72,16913006713),(73,97867541151765),(74,93694961019345754533568543),(77,2089338279360887794499808446029865),(78,1843228),(79,415978986286761659343682576406),(80,106114751266832),(81,37783101291044110716018729),(82,515044718680813020649050218548),(83,8301967182756440096913),(84,138553499181212),(85,1785000614852978234564148115701768),(86,103366625961301252696891399),(87,16912359489),(88,19275590939496133135402816916963901460),(89,20106967047813607907177487843408904200),(90,76171514226791410088812745),(91,10537312308),(92,1085495067505320125),(93,20770972434753861260879126160298131476),(94,93997819861729392307134505),(95,1032474637598514405937420337157),(97,968380033428299912),(98,1044931881580167208),(99,767558489734897463723628421127),(101,981871590655615127),(102,2535519094830290084594336280002568),(104,9335178533707510562868),(106,132504104460445),(107,9298267022916855414939),(109,1080973870120894529),(112,1139543212245393585),(114,869284898573287476),(116,767558489734897463723427094553),(118,10000425012),(119,16913268857),(121,16712007734),(125,10000310324),(126,5756068780064155664437),(128,106115556941876),(130,12618036865012607426579),(131,7932969247040450429078),(134,812125239024240087946303447065),(135,113643491687322915667615769),(141,13134644792563942072388),(142,693273021061321341265084882961),(147,20106926453279002777112930517992546324),(148,20106926453279003404306745268128391185),(152,1139543209829449888),(154,67707778903702216601968775),(155,732891635790277066021579030553),(156,118208171532420),(158,93091900066591641499508756),(159,136900204724276),(160,123709756670112),(163,51511398335750975073989579105678598165),(164,123160269267102),(165,8892393615649570152624),(166,1071984270166769830),(168,153824911597242194916258282357250884509704),(172,12013690932),(173,20106926453280817346578104861594148886),(176,1040449725516685447),(182,302084875858032722286481743892),(183,92362802389045),(184,71335072983965762107768884),(185,2089306092919866334079714331009055),(186,118209782268051),(191,8892402629996791210129),(193,15099961385),(194,12819341489),(195,95119098552372),(196,103366039732276),(197,299608087904474107049022824473),(199,12617996333166656675859),(200,8560320688878599569460),(201,20106967047813607907177487843408920584),(202,153824911597242194917143757599635736240136),(203,711652309847171095),(204,16980328654),(207,135802840621203),(213,97867541938228),(215,2109625641027444592700574591664153),(217,15101321431),(219,3800421132487614603289),(222,20106967047813607353775170580394483732),(228,106115557072948),(230,869256304357769240),(231,16712081480),(234,9187591065921844838452),(237,14362280022),(238,846774597487591476),(239,1121513968449126486),(242,933441852270429725055884009510),(245,16107962560),(247,7424248316578778289887558092046406),(248,51509349549918677013035279974718914564),(249,103365100077108),(250,1085473625350602804),(251,108203030288100962368938063),(252,92919806599220),(253,113643491678315167663718441),(254,762607636235218156049880293382),(258,12282388532),(260,9187590977951182954521),(262,12550823988),(263,842263300809064500),(265,8782575543664582236356120462827556),(267,1085491218207727668),(269,139100906020916),(271,9335183037310158078153),(272,103366375276596),(273,35667481106718509660282921),(274,402911604467280789825864990475426308603908),(281,100616321007668),(282,1085473624679514164),(283,287228385538451353318900047892),(284,1121528810580803638),(286,1035927981531652233),(288,7221300421399992346251369870688261),(289,2454463747326441646688199405412374),(291,8376907544552654404374835960995895),(292,76473782548159416604680385),(296,139100905914420),(297,2089306092919866334079714331009046),(306,869299192425750580),(309,15101182156),(310,9335165022361691324468),(311,13208332683068297371689),(312,104465886683271),(315,115462210887732),(317,125905154768936),(320,1121500773101920308),(321,1139543212379906212),(322,93091900066591091609247764),(324,1026936177184374916),(325,9076667379610442629286),(326,93091900048575593386844185),(329,1013428127416975519),(336,1121523861571182644),(339,9335088439175444111465),(340,886458763716739079472035536943),(342,170159794741748499914795710968943677194248),(345,693273021061321328070676889617),(347,1139516820409344160),(350,138554371768461),(352,135802303840308),(353,1107986123714625588),(355,767558491468895913001538101270),(359,3914977999496187675971710406951044),(361,72845455265533977341075596),(363,118210654445701),(377,68913236266996147014672409),(380,12617670708),(381,1085494519158644788),(382,93091900341310668878880793),(384,257522661258232982507327135769),(387,107901241338854799837470745),(388,1966201),(396,106115557081140),(397,11437260579666835849238),(399,2454463747326441687233791936340006),(406,139101174472756),(407,9076667379610442629270),(414,2039894),(420,2535519094830290084594336279961608),(425,132506252402848),(435,132504104681649),(436,75566755925857045728084122),(449,85765463941141),(471,8855473093258928529472),(472,103366958002694579468787734),(476,2072790),(504,59487841446556514229839341388693282854),(512,108202698242201285109932073),(523,1085494517682479280),(557,76171182117838041390915780),(564,1787946096174227460),(582,16712007766),(593,126457259958377),(595,123709689569425),(608,122060220588179),(616,12617996333166656798742),(636,8486470657789723353222),(638,107599010100150317097787465),(657,9999646744),(668,11437274089914821238809),(683,2039932),(685,106113409425558),(702,693273021577830163234324422664),(704,74357830281905344559308966),(728,17531453724441157293981700),(736,2072696),(766,819738703185780789),(772,36573843357952170841579545),(776,16913399905),(778,8892393607403165769904),(787,58337386136381010359820311),(792,87971199107219),(860,3481897),(861,216055242866692),(865,1139543209829392544),(868,13208332683068834390054),(872,3383607),(873,3547445),(880,16712081609),(883,136899936329861),(889,3514649),(890,3547417),(892,6510272577),(898,20106967047813607907177487843408920596),(904,16913399929),(906,3547433),(912,4132570614954423861292),(923,103366958002694580072947734),(928,3547447),(929,136905708413157),(947,3514697),(950,20106967047813607907177496640575815688),(951,3320765255823988736044),(970,299612924825390811113144623135),(971,3088695),(977,3416421),(978,3481957),(984,3481959),(990,9076883578784056991945),(997,87971199107205),(998,2454463747326441678224943078383636),(999,123160269275294),(1010,3416445),(1015,2072782),(1019,869282149525799060),(1025,1121528808567537688),(1087,1117018059497611305),(1088,138553766912117),(1098,125908175888532),(1101,3383639),(1104,123710025072799),(1107,87421443301508),(1113,869282149525799048),(1119,2548021),(1124,106115355779241),(1126,79167588868105),(1127,139104060145843),(1128,10268876852),(1129,2040023),(1130,2039991),(1140,3416373),(1143,15101206729),(1144,3383655),(1147,860291444891771038),(1159,12214804599),(1162,93091568025198314727579684),(1166,732891939054749636707565772838),(1168,1085473625350602909),(1169,76171219038349435975893196),(1172,76171219038349435975631020),(1176,113643491687314119574593577),(1182,107599010140683813456879657),(1186,1108003719927685270),(1188,609134207402535274288973594774),(1189,93696104730988573517668377),(1195,732891031327367257607480066073),(1197,87971199107093),(1200,14430011540),(1202,125357748330601),(1204,106114684551231),(1206,16712081637),(1208,2039862),(1211,2040039),(1213,118210789040275),(1214,135254360244374),(1215,118209782145156),(1216,136905708314825),(1218,1499256),(1225,114852565098911132782813244),(1229,107598678076773038438522948),(1230,132506251952287),(1232,1085491219684516000),(1238,1085473625686335648),(1242,93091014604860055328464916),(1244,1139548160853319868),(1245,9335137996365948010660),(1248,99139185693987379016704008),(1256,131951059410985),(1257,13872496536165005320245),(1263,13872496534515737878569),(1264,1013416030843011231),(1266,139101174472878),(1268,103366958029716727928602697),(1271,16912425073),(1273,16712007895),(1278,999917328669024391),(1279,1787959290313760772),(1284,1013431975909269657),(1286,87971199082632),(1287,106115690315806),(1292,15436030071),(1297,89466672332408328712167432),(1299,767558489956262898957153460249),(1300,84122706968709),(1301,7121289985950398791696),(1304,122060220588185),(1314,33852284393686771224117264),(1322,2072604),(1326,1040435979809603750),(1330,589329584920792349826102902918),(1335,487303957653347351237809644871129435021316),(1336,113643491687322916674248729),(1346,16711983273),(1353,136905708413097),(1354,1013416031782568089),(1359,11437373172956055117849),(1362,93393873249063318258499606),(1365,11437445230550093045801),(1371,1013416029299212421),(1374,1040437629076996246),(1376,118207768846472),(1379,31131795439656287464644612),(1380,968378385771577497),(1389,106115691372716),(1392,93089354384378223936118804),(1393,108202919607636518030991401),(1418,108203030288100962167349295),(1420,1013416030842953887),(1424,16107151425),(1425,126456051982423),(1427,9187527987482803634230),(1438,11363739317949035880468),(1440,1085498917339742412),(1441,1139543212782207150),(1442,1085497268139057319),(1446,1085491218207924381),(1447,1139548157296091301),(1448,8892375592454497632431),(1452,16711491656),(1457,126459139006569),(1461,93091014622876103441031209),(1462,93091014604860055328366597),(1463,16644964449),(1466,16711753768),(1469,11363865452274042462261),(1472,9335137974922383712409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x934004806313a1 0x1f2c0b1804b01ce 0x14c35c860d1166 0x1bc0b780430b32) (w 0x25dc44389710432 0x229a031c1c3107a 0x18e0e180630dce 0x144440e837b1325)) (q (w 0x46404f84e510f6 0x2043f480631062 0x25c42008ae30c6a 0x220c010886707e6) (w 0x197c41e8599127a 0x25dc443806f0aae 0x14c3d887a50086 0x1dbc345816c80c7))) (q (q (w 0x23243fc83590352 0xdec034825f05ba 0x3c407a881d0012 0x7b40cf84c701a6) (w 0x2c542ae83cf0422 0x46c36481f709fa 0x1914441854f0bbe 0x155c32f8685150a)) (q (w 0x1ec43d2800500de 0x10c2cb806300a6 0x2d644188977110e 0x3d4453404380c6) (w 0x14e0e181691166 0x2445380e70fed 0x10c029806900ea 0x76a021c06312e2)))) (q (q (q (w 0x10e33e804311a6 0x19ec51889450f9d 0x6a029c12d109e 0x6e2eb8509098a) (w 0x4b40b381d700a5 0x14e0618ac10012 0x21ea031c0431121 0x4b40b3806983ae)) (q (w 0xe64017831e8103 0x19a412486a106d2 0x1241088b6f0676 0x11e415386410c8e) (w 0x146c4a28411090a 0x58402181490f9e 0x204037816703ae 0x156c06184ff02f2))) (q (q (w 0x14c0318ac1025a 0x27f43f780ee8093 0x59c0eb80630092 0x6c5b74049825a) (w 0x6e09681650086 0x20f400b83cf0269 0xb9c44388830036 0x8406981d70ab6)) (q (w 0x594034806f0676 0x75c077812d02ce 0x124448812d02ce 0x5e029804302c2) (w 0x32a00dcac10012 0xcbc56d8369033a 0x126361869d0be2 0x219c4a58797021d))))) (q (q (q (q (w 0x20f2029c90f109e 0x2a4c41e40638bae 0x20619b8b6a80d3 0x88a027c669009d) (w 0x1c05a40898cda 0x25e1a08136811b 0x43204cc2050515 0xd344ab409f89ea)) (q (w 0x306334831e816b 0x292061c2bb059d 0x163c0f740a58202 0xb61a6802c8197) (w 0x4a2067c345024d 0xd5c0de40df89ea 0x3ae0f381f081c7 0x9a005c4ef0015))) (q (q (w 0x175441e40278682 0x3d60c3883c81e3 0x20f207bc2cb1079 0xb7c41e40f985ba) (w 0x4362e7883c8217 0x20f2087c5cb1079 0xb8441e41158b7e 0x466166883c822f)) (q (w 0x20f203dc07b1079 0x1d441e407f80fe 0x1c6038883c80eb 0x20f2032c0651079) (w 0x89c41e411b83f2 0x48e114883c823f 0x20f2092c22b1079 0x8bc41e41278462)))) (q (q (q (w 0x1e603c883c8253 0x20f2096c22d1079 0x97c41e413384c2 0x4de133883c826b) (w 0x176a09dc2631079 0xbb45224143847e 0x1d0406f853901d2 0x3a627a867f0fbe)) (q (w 0x4da0a4c27b0add 0x84428414f8216 0x57c062402190a6 0x1f7c369891482bb) (w 0x526087814882bf 0x32a0b0c0f10d11 0x5d4004416587fa 0x14bc0d0416980ea))) (q (q (w 0x201c021885482d7 0xf9c2b9416d92ee 0x2dc072416f8bd6 0x5d603a8ab681cb) (w 0x28340b3812b0011 0x48609086308257 0x59e09582710011 0x4ae09580870011)) (q (w 0x5a0bbc0751451 0x145c0774017810e 0x2b1c019822482f3 0x26d4120815505d6) (w 0x1e8c36986f503d2 0x1c5405a80610faa 0xee444940338fbe 0xc842658400816b)))))) (q (q (q (q (q (w 0x86433586d111e2 0x153c17380810e5e 0x44401a417b8b26 0x644321845a806b) (w 0x5f61f085cd1302 0xe00184b9002d 0x1a2200bc0bd1555 0x2f634288d103aa)) (q (w 0x25f2023c47f008d 0x7416b41818082 0x60601e8180830f 0x14204dc3470135) (w 0x11dc30a4051820a 0x52e0a584e2820b 0xcc4096812909f1 0xf1456d85f1119e))) (q (q (w 0x66e097867b0216 0x2474125804d1489 0xdb40fe80d90b62 0x7a44da821306ee) (w 0x1b4c5b687150102 0x47c04c404d85ce 0x37a06cc1c90632 0x3d4062419d868a)) (q (w 0x67e091803f04f2 0x274a07ac0f50265 0x57e32d833b02be 0x1d415b815d0511) (w 0x31409984b900fe 0x45408580050506 0x25ec02384c082bb 0x21c03a81690012)))) (q (q (q (w 0x47c4f2819a808f 0x2b6c1de8b4e810f 0xcc456481350c9a 0x19ec20d8047010e) (w 0x42c00686c3025e 0x1fc018801a808f 0x3fc027401b8972 0x4d4004821102ee)) (q (w 0x27044b040319582 0x243fc80e70926 0xc4025807500f6 0x1f7c3ee87410ece) (w 0x6c251886713a6 0x11c42780050006 0x1bc017810b02ba 0x277c02687de8007))) (q (q (w 0x200dc34f0b52 0x44c063801103c6 0xdac4188b3d02be 0x51409883c50386) (w 0x213c173890f069e 0x1b4c163839900de 0x8643ef80c10e82 0x1c44384a303f6)) (q (w 0x6c44180e10506 0x196c0028517103a 0x1bc427890f069e 0xc009802f10b6) (w 0x1acc42d80ef0772 0x2522000c87b0d62 0x19ec25c8a310a12 0xee40008b81025e))))) (q (q (q (q (w 0x3bc43d86b310b6 0xb414188828003 0x196c07186331432 0x2952001c0610b66) (w 0x6d452a401181ba 0x243c00d8882805b 0x219c0068007109e 0x5e440e80dd0006)) (q (w 0xb4002802f0d62 0x216c07780011016 0x5c2001c87b0d66 0x26e42f486490c9a) (w 0x216c001832d05e6 0x202c07780130d66 0xe43d80050002 0x34409181810269))) (q (q (w 0x3ec326820d0012 0xec16081f30312 0x213a006c10b065a 0x4d41088325009e) (w 0x3fc0a986ed0da2 0x32407e8187128a 0x207406e83510972 0x90a018c6471016)) (q (w 0x54c4b286ef00da 0x258407f83cf07c6 0xd4432d84b9128a 0x2af450c403b81ba) (w 0xbc01d4047921e 0x2d8c067403b903a 0x4e43de884f1062 0xec4a2828912fe)))) (q (q (q (w 0xbc32386510062 0x37432d810b0972 0xc6226880b103a 0xee3318049121d) (w 0x1264b2841716c5 0x1f0c08e875902c9 0x40c4ff8a2b0d76 0x19ec443884f019e)) (q (w 0x3741a8865b0cee 0x188423c84e2809b 0x155408a8b41081e 0x2fc478804d0caa) (w 0x1f7c3ea87d30dea 0x90c33f802b01fe 0xc401d80490166 0x17bc284844d08ce))) (q (q (w 0x1a8c44185dd0be2 0x4c01786b11372 0x196c085802d0972 0x145c40e80dd06a2) (w 0xc00680011016 0x216c07783b9000a 0x213a009c87b0d66 0xb9417380ff020e)) (q (w 0xae06e87cd0486 0x18cc02380ff0161 0x2d8a018c3510cb6 0x162c5a281250bd2) (w 0xc4015858b0266 0x4c1b589e50722 0xbc28b881d01ba 0xc006810b005a))))))) (q (q (q (q (q (q (w 0x216c07783b9000a 0x21ec000880b0d66 0x2d8c289821e8027 0x19242c589bb12ca) (w 0x2d04207857e8057 0xfc2018c513089a 0x4ec3fc82110942 0x44059804b00ba)) (q (w 0x1f4c478810b10ce 0xee32d83510cfe 0x126c5a88b430c45 0x2864289844d0076) (w 0x26ec4418031110e 0x34085802d005e 0x1904000880b0006 0xac34986910c92))) (q (q (w 0x216c1dc80050026 0xc643d80ef0d66 0x32a01dc1050295 0x28ac20f84690f86) (w 0x17742f8869f1336 0x190423384a10076 0x1743fc80ff00ae 0x1f4c3d188f10332)) (q (w 0x19fc05987050faa 0x221c50c88670022 0x43c08a80631106 0x4c348802b0062) (w 0x42c006865b06a2 0x1425c802d0006 0x216c1dc802f0d62 0x440580ef0d66)))) (q (q (q (w 0x4942c0400190f6 0x44464003822a 0x143c000c87b0d62 0xf32008c091001b) (w 0x67c099401383ae 0xb600688928057 0x213c40582fd1039 0x19fc3ef86d3005a)) (q (w 0x17f450c84a30cb6 0x202c27a80010a22 0x219c0008a95005f 0xc600883090216) (w 0x2824286849d04d5 0x141c4d0844c8077 0x20c2023c1cb0526 0x12640584a300a6))) (q (q (w 0x11c4388a9f141d 0x1f7c3a08049031a 0x440584f514e2 0x286443383090022) (w 0x58a024c3990946 0x1f7c07f86d316f6 0x196c19d89d302b6 0x401d802e809b)) (q (w 0xbe43383090022 0x221c1f9805f13d1 0x274c3e9889b11e2 0x15e251886709d6) (w 0xc402b81b310e1 0xbc28e884f0002 0x4c1b5804c8063 0x21c427580570216))))) (q (q (q (q (w 0xe6402481d70366 0x4017851d0062 0x128c43383090022 0xbb4390402f909e) (w 0x20c406f87f88063 0x72c0ec802d0cae 0xc24000810b0796 0x1bc405834510ce)) (q (w 0x3a441840498022 0x25c02382a904fa 0x1c5447888710eda 0x1f4c0db82190e82) (w 0x195c33f88870fbe 0x18340008061005a 0x13d42518a190612 0x1bc405834510ce))) (q (q (w 0x11e4278011005e 0x69c172809302a5 0x20c440e8a270212 0x85c07287410dea) (w 0x195c33f80050fbe 0x11c0248399005a 0x1bc40584f5068a 0x44000884f005e)) (q (w 0x128c50c88670612 0x4840ba812a805f 0x256c181404783ae 0x27a4268863d01fe) (w 0x1f7c3e986d31136 0x21c427583f31262 0x11c02c851d0306 0x7340eb803b00d6)))) (q (q (q (w 0x183400880011016 0xc5c50c88670612 0xb4443865b005e 0x21c43048a0e8093) (w 0x1fe40ec83530796 0x42c5a6881d023a 0xc5c18480110002 0x1f7c37a8351005e)) (q (w 0x12427a84a314e2 0x1a6a026ca1910ce 0xa340228637002a 0x27c288881d06f6) (w 0xd4c43883f30116 0x196c184860d0002 0x1b4c1a8802d110e 0x1d9c3ea87e50fbe))) (q (q (w 0x13d42518a710fba 0x13450c88670092 0x7441c180e2802b 0x1240268015034a) (w 0x219c00880010cb6 0x4d200ac4a31432 0x38c004811f04e2 0xc6406980fb01da)) (q (w 0x6240d583bd0782 0x195c0fa81a5000a 0x1bc102880b005a 0x2864251802f002a) (w 0x5643383090022 0xbdc0258a2314b9 0x59c15f8367156e 0x75c09081830796)))))) (q (q (q (q (q (w 0x4cc47b8a94805f 0x4540858013008e 0x4e01d850d1142 0xe7c07581fd0139) (w 0x1e5404a80ad031e 0x1b4c3a085b30306 0x24c43e9889b0fbe 0x2d0430f404589d6)) (q (w 0x61414d85070a8e 0x213c01789ad15b6 0x24c43ef8715008a 0x13ac41880130b66) (w 0x147443880371142 0xec1a9850d000a 0x44000880b03ae 0x4e00a88670612))) (q (q (w 0x1b4409d8211009d 0xbf4066872f0096 0x274017c2e706a2 0xd4c00288710222) (w 0x4c43384f50002 0x42c00a8115005a 0xee42780110612 0x20743fc805d0691)) (q (w 0xb9c01d81d103b2 0x13d40088001109e 0xb4009835110ce 0x20c40d380aa8077) (w 0x78458c837b01ba 0x2d34099804b103a 0x42c01d8129029e 0xc240088001022a)))) (q (q (q (w 0xd4443384f5002a 0x25a201dc02d0026 0x20c406f80530142 0xa3440e81d101aa) (w 0x24c417387df0da6 0x44000890f109e 0x13d432d83090c1a 0x16cc016801306a2)) (q (w 0x42022c8670076 0x11e18480451242 0x8c22680d702d5 0x29c2da855302de) (w 0x1fe4172888301fe 0xcc0aa8a0f1062 0x182408e828d15c2 0x1b4c023881d01ba))) (q (q (w 0xdc49887df0dea 0x41a9800510e2 0x13d41848011001a 0x1842d9802d06a2) (w 0xc5c00988670076 0x8e00a80450cf2 0x3741a486330165 0x7440ec881d0ff2)) (q (w 0x16cc0308023034a 0x13d41a8802d0076 0x44000865b0026 0x154c494401390ce) (w 0xf3418c86070006 0xe0858115046a 0x29940a68041026d 0x2e43218607024a))))) (q (q (q (q (w 0xf2c1e680030632 0x20a001c10b022a 0x314099801d024e 0x4542a9827b0292) (w 0x4a407a8098803b 0x25940ce884f0cf2 0xc0ec87f9003a 0xb432b82171062)) (q (w 0x3400081150216 0x202c00a88670612 0xe008801300de 0x7600083530611) (w 0x1dc00281470015 0xf241cc801d10e2 0x1d04427881d0202 0x243c33f87df0dea))) (q (q (w 0xb432b830903ea 0x400181830b66 0x4c037880b09ea 0x28aa005c8670022) (w 0x16d417d816f014a 0x51a00ec7f91062 0x5fa011c3c90732 0xc6430382d3057a)) (q (w 0x1fe4257801d0046 0x1dc15981571062 0xd4c43881110afa 0x54006800b000a) (w 0x1bd43a0884f00c2 0x7d4487867f0fbe 0x16cc01686570612 0x13d400080030306)))) (q (q (q (w 0x44009806f1016 0x2dc107400b90ce 0xafc01481e106ce 0x243c33f87df0e2a) (w 0x16cc037880b09ea 0x195c00080030306 0x2c00981f510ce 0x7601680110612)) (q (w 0x6c407180d303b9 0x8340f0801d103a 0xd9c05080290632 0x1c5400582bf05a2) (w 0x7d4487867f0fbe 0x60c27a83090c1a 0x219c00185b30002 0x44009806f1016))) (q (q (w 0x882005c02d0cae 0x81400f8319000a 0x20c43fc80df109e 0x195c00581cb03b2) (w 0xc0c185b3005a 0x54009806f1016 0xe008800110ce 0x23a005c8ef0a95)) (q (w 0x1884286800b0282 0x12ac00880630216 0xc000800d0e22 0xdec0bd801a8027) (w 0x224c40e8883110e 0x113424189230b7a 0x144400388710282 0x4c012850d0016)))))))) (q (q (q (q (q (q (q (w 0x3c487884f0676 0x438889ef0956 0x106c00883b7001a 0x42c01740138006) (w 0x207400c871100c6 0x21c42778893000a 0x27bc007884f004a 0x75c40580030836)) (q (w 0x400981d10396 0x62c0f4800d0022 0x13bc418881d1106 0x213c012800710e2) (w 0x1c444f7880b001e 0x4c0e881cb03ae 0x106c008800d0002 0xc6417c40138006))) (q (q (w 0xfc15c80790012 0x18840028133018a 0x223425580630216 0x4400688930d4a) (w 0x5600080030026 0xc6c19082af0061 0x864042826f03ca 0x44444081830cce)) (q (w 0x23c43ef87410b52 0x1c44189df0fa6 0x27bc007884f0e22 0x202c277841b001a) (w 0x21c4008801300de 0x540008003004a 0x2284241853c8037 0x14342a581411246)))) (q (q (q (w 0x7644668192803b 0x221c2de801d034a 0x220c08885a90036 0x3c2778881109e) (w 0x27bc40584ab000e 0x199c00a81830e22 0x4c037802510e2 0x3400880030836)) (q (w 0x61409a40018002 0x1940044003864e 0x3e4698890801b 0x462cb85a310f9) (w 0x4e44380891105 0x56099823d0189 0x29ba00dc0dd0175 0x18ec0f381e311e2))) (q (q (w 0x4741a480ab0dda 0x3742cf80610362 0xdec00d401d86f6 0x226c1d883028037) (w 0x55437786ed11d2 0x8e19b817a803f 0xa62e0861110f5 0xb642d80431015)) (q (w 0xbe402804310a5 0x2242018c00f0169 0x3e43fc4033867a 0x47405881a50796) (w 0xce4173886709da 0x197c11b83990222 0x37414287350de6 0x17fc294403786f6))))) (q (q (q (q (w 0x6c26887890966 0x7c0288737048e 0xebc42a84ed07e6 0x8dc088833910a2) (w 0xa14397889b0cbe 0x25dc01b837b01ba 0x218200dc84f0a7e 0x1b4437982c700ee)) (q (w 0x444142872f0e6a 0xee28688a0806f 0x1fc428384a70a96 0x7c00e86270032) (w 0x210c276806107e6 0x60c01b8845109a 0x2c8c06e853f001e 0x197c44889770066))) (q (q (w 0x6c446401986f6 0xcc44880310032 0x6644888d50052 0x6400dc02d1121) (w 0x7659080308033 0x2dd444840198032 0x211c05181de803f 0x22444bb800f10da)) (q (w 0xfe0468980806f 0x1a644bb884d0026 0x4f40888aa48027 0x1a02020c2e70432) (w 0x106c593884b011a 0x7a4183893c808b 0x3740098041008a 0x2c8c0c1837b0d32)))) (q (q (q (w 0xfc017401392ee 0x5b434c87ff0146 0x840448842805f 0x4c0b6802f0086) (w 0x224400f80370836 0xa400c8985111a 0x4e40e801d0062 0x66173833702e5)) (q (w 0x219a00ec10d0d11 0x208a00fc887036e 0x94c00c81970086 0x1444014402185ce) (w 0x22440b080138026 0x36038800c8053 0x2172017c4e910f5 0xde449850f0dc2))) (q (q (w 0xfe4488977110d 0xcc01f81b7109d 0x1c44140418052 0xd4427404390ce) (w 0x4c02080330086 0x224446a803f0052 0xd63a188828067 0x1be400dc0330035)) (q (w 0x2002020c00f03b6 0x844ce81c50396 0x3c01981db02da 0x860c180131122) (w 0x4c448896d1009 0x7144ce40458066 0x640228831008f 0x76c010803f0136)))))) (q (q (q (q (q (w 0x22444b88013001e 0x66020887b0052 0x4a010c8bf00a9 0x200a01bc891006e) (w 0x11644880130066 0x20c2021c0430025 0xdd402180810042 0xdc02280470036)) (q (w 0x21ec0ed80130052 0x8600c800f0082 0x6401088d50471 0x202a00cc0131122) (w 0x18d434d40218066 0x177439d80170fca 0x171c2b680550736 0x220c00288310c86))) (q (q (w 0x8c1f9859f006a 0x76c0148019007e 0x11c00d83750cbe 0x10443d80210062) (w 0x213c4488013001e 0x10a009c89111aa 0x640ed803f0046 0xdd4009800f0052)) (q (w 0x2354427801b0062 0x45c099400f9122 0x2a009c2110ff2 0x3a005c1cb0076) (w 0x4448400f8002 0x2d400cc8d3002f 0x56407681aa8037 0x8e357801a8043)))) (q (q (q (w 0x2022010c00f0041 0x1ab444240298d5a 0x7600e80168063 0x21c2019c96d002d) (w 0x23bc0c840198032 0x3c00b83e10b9a 0x202c00282a0806b 0xde00780170b8e)) (q (w 0x3c01a80bd002d 0x6c011887b0052 0x1c00f4029806e 0x25dc00c801d0052) (w 0xfb40334007802e 0xc0405b80090152 0x193c2cc889504ee 0xe422d802f10ea))) (q (q (w 0xf842e68191006a 0x3c00b801b0d32 0x1c00d802301b6 0x7400c8029036e) (w 0x25dc00d80070062 0x5f2003c84f002e 0x3c00b801b0d32 0x8e01680168037)) (q (w 0xcc0db801b10cd 0x1c00e80190046 0x213c00b8977110e 0x6e46a8016800f) (w 0x3c0c44007800e 0xa600781aa803b 0x3b2016c00f0391 0x3c07d402f801e))))) (q (q (q (q (w 0xce00782048063 0xcb201ac00f0435 0x3c1104037801e 0xee00782328073) (w 0x94201fc00f0631 0x3c1324041801e 0x116007826c8087 0xa02023c00f04ed)) (q (w 0x3c1504049801e 0x13e00782c0809b 0x148a028c00f0585 0x3c09f4053801e) (w 0x15e007807c80ab 0x39202cc00f0235 0x3c015405f801e 0x3e00780d88057))) (q (q (w 0x22030c3b9015d 0xa2017c02f0062 0xba014c03100b2 0xba018c331025a) (w 0xc402840498092 0x65415640318066 0xfcc2c881b900ba 0x2401e800280a3)) (q (w 0xe0198021003a 0x152004c0050099 0x7600b800500a6 0x10401a81190055) (w 0x1a402b804f005e 0x224c28781eb01e2 0x5a015c017076e 0x1440094035839e)))) (q (q (q (w 0x16441f984ed035e 0x27cc4388111006a 0x5c4bb888701e2 0x74427833f1106) (w 0x2c8400380050056 0x2232009c0050056 0xc024402b8dc2 0x1401880290076)) (q (w 0x5c00986750066 0x48c017400390b6 0x42c02b80150266 0x5c4bb80f100d2) (w 0x11434240138006 0x5c00ac893006e 0x223435580070006 0xe2014c0050026))) (q (q (w 0x140148675001e 0x3e43d8003002e 0xa600b8b7510cd 0x235400280131119) (w 0x5443fc4013802e 0x20c4025800d034e 0x3dc09189e1026a 0x34c017803f005a)) (q (w 0x207402b804f0222 0x14443428021109e 0x141f984ed11aa 0x3c469888710e2) (w 0x4c008801d0006 0x1c00b89770052 0x401588908007 0x16c013400d90ce))))))) (q (q (q (q (w 0x22441048684801f 0x74006884f0002 0x7aa000c01b0006 0x3600083b70c1a) (w 0x16942cc897710f9 0x46003800310fe 0x34433802500c1 0x24405400d8002)) (q (w 0x1c00189770286 0x3420d80010c1a 0x50c2464009802e 0x1c001860d12ee) (w 0x5c006841b0002 0x50c00f80f28027 0x6e003800312ee 0x106c00b80090026))) (q (q (w 0x26000860d001a 0x183400a400d90b6 0x1aac00380170002 0x1e006887b0002) (w 0x444e8800f0ff1 0x23544278977110e 0x14342805701a6 0x340058831034e)) (q (w 0x183400c80170036 0x1c04e80230002 0x10a001c0030012 0xc0ec80730186) (w 0x19140278047007e 0x17c010801b0d0a 0x340028023000e 0x5c00480010c1a)))) (w 0x32 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h63 h64 h81 h92 h106 h108 h110 h122 h127
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3925,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z927,(R Z1791 u33 33),Z2813⟩,⟨⟨Z188,Z4146,Z188,Z188⟩,(R u21 Z1079 21),(R u101 Z1996 101),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z513,Z1310,(R u110 (R u101 Z2310 101) 110),Z3460⟩,⟨(R Z693 u46 46),Z1529,Z2642,Z3735⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3965,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z957 u17 17),Z1825,(R Z2910 u128 128)⟩,⟨Z332,Z1129,Z2047,(R u110 Z3204 110)⟩,⟨Z541,Z1365,Z2389,Z3525⟩,⟨Z773,(R Z1575 u63 63),Z2658,Z3775⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4049 u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,(R u37 Z1875 37),(R u121 Z2935 121)⟩,⟨(R u1 Z411 1),Z1188,(R u121 Z2106 121),Z3323⟩,⟨Z560,Z1402,(R u64 Z2443 64),Z3579⟩,⟨Z808,Z1646,Z2681,Z3820⟩⟩,⟨⟨⟨Z161,Z4107,Z161,Z161⟩,(R Z1037 u92 92),(R u101 Z1937 101),(R u57 Z2955 57)⟩,⟨Z476,Z1227,(R Z2221 u108 108),Z3386⟩,⟨(R Z613 u108 108),(R u85 Z1478 85),Z2567,Z3653⟩,⟨Z883,(R u106 Z1752 106),Z2770,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3936,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z931 u81 81),Z1799,Z2842⟩,⟨⟨Z261,Z4162,Z261,Z261⟩,(R u21 Z1086 21),Z2011,(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨Z518,Z1314,(R u110 (R u106 Z2361 106) 110),Z3500⟩,⟨(R u110 Z710 110),Z1537,Z2646,Z3753⟩⟩,⟨⟨⟨Z88,Z3972,Z88,Z88⟩,Z968,Z1844,(R u57 Z2917 57)⟩,⟨Z336,(R u21 Z1133 21),Z2053,(R u64 Z3277 64)⟩,⟨Z545,Z1387,(R Z2406 u63 63),Z3547⟩,⟨Z779,Z1584,Z2662,Z3783⟩⟩,⟨⟨⟨Z139,Z4056,Z139,Z139⟩,Z1011,(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨(R u65 Z440 65),Z1206,Z2170,Z3328⟩,⟨Z567,Z1406,(R u110 Z2476 110),Z3610⟩,⟨Z812,(R Z1656 u128 128),Z2685,Z3825⟩⟩,⟨⟨⟨Z175,Z4124,Z175,Z175⟩,(R Z1041 u92 92),(R u37 Z1959 37),(R u57 Z3003 57)⟩,⟨Z491,(R u57 Z1242 57),Z2230,Z3417⟩,⟨(R (R Z617 u92 92) u108 108),Z1496,Z2586,Z3661⟩,⟨Z898,(R u106 Z1758 106),Z2790,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3945,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,Z1809,(R u64 Z2867 64)⟩,⟨⟨Z287,(R (R Z4166 u63 63) u127 127),Z287,Z287⟩,(R u85 Z1106 85),Z2028,(R u121 Z3137 121)⟩,⟨Z522,(R (R Z1338 u92 92) u122 122),(R u110 (R u106 Z2368 106) 110),Z3509⟩,⟨Z736,Z1541,Z2650,Z3758⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z3980 u63 63) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,Z972,Z1854,(R u57 Z2921 57)⟩,⟨Z363,Z1154,Z2061,(R u64 Z3281 64)⟩,⟨Z550,(R Z1391 u92 92),Z2413,Z3564⟩,⟨Z788,Z1596,Z2666,Z3789⟩⟩,⟨⟨⟨Z150,Z4067,Z150,Z150⟩,Z1016,(R u37 Z1908 37),(R u121 Z2943 121)⟩,⟨Z455,Z1217,Z2192,Z3337⟩,⟨Z587,Z1410,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3633⟩,⟨Z819,Z1724,Z2689,Z3854⟩⟩,⟨⟨⟨Z179,(R (R Z4132 u63 63) u127 127),Z179,Z179⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),(R u121 Z3027 121)⟩,⟨(R u106 Z498 106),(R u121 Z1265 121),Z2240,Z3436⟩,⟨Z634,Z1510,(R Z2592 u122 122),Z3670⟩,⟨(R Z906 u17 17),Z1771,Z2794,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3954,(R u65 Z63 65),(R u65 Z63 65)⟩,Z945,(R Z1817 u97 97),(R Z2906 u128 128)⟩,⟨Z309,(R u85 Z1110 85),Z2042,Z3158⟩,⟨Z531,Z1358,(R u110 Z2375 110),Z3519⟩,⟨Z748,Z1553,Z2654,Z3762⟩⟩,⟨⟨⟨Z113,Z4026,Z113,Z113⟩,(R Z983 u81 81),(R Z1868 u108 108),(R u57 Z2926 57)⟩,⟨Z403,(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),Z3318⟩,⟨Z556,Z1397,Z2426,Z3572⟩,⟨Z794,(R u64 Z1610 64),Z2676,Z3813⟩⟩,⟨⟨⟨Z157,Z4077,Z157,Z157⟩,Z1028,(R u110 (R u101 Z1933 101) 110),(R u57 Z2948 57)⟩,⟨Z465,Z1222,(R Z2217 u108 108),Z3372⟩,⟨Z591,Z1447,Z2560,Z3644⟩,⟨Z823,(R (R Z1737 u33 33) u42 42),Z2693,Z3861⟩⟩,⟨⟨⟨Z183,Z4139,Z183,Z183⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),(R u121 Z3040 121)⟩,⟨(R u106 Z504 106),(R u121 Z1277 121),(R u37 Z2287 37),Z3451⟩,⟨(R Z666 u69 69),Z1518,Z2616,Z3716⟩,⟨Z923,Z1782,(R Z2803 u117 117),(R (R Z3917 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3928,(R u65 Z19 65),(R u65 Z19 65)⟩,Z928,Z1796,(R (R Z2830 u53 53) u63 63)⟩,⟨⟨Z189,(R (R Z4147 u63 63) u127 127),Z189,Z189⟩,(R u21 Z1080 21),(R u101 Z1998 101),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨Z515,Z1311,(R u110 (R u101 Z2311 101) 110),Z3467⟩,⟨(R Z694 u46 46),Z1530,Z2643,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z959 u17 17),Z1839,(R Z2911 u128 128)⟩,⟨Z333,(R u21 Z1130 21),Z2048,(R (R Z3206 u122 122) u128 128)⟩,⟨Z542,Z1366,Z2391,Z3539⟩,⟨Z775,(R Z1577 u63 63),Z2659,Z3776⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,Z992,(R u37 Z1879 37),(R u121 Z2936 121)⟩,⟨(R u1 Z415 1),Z1194,(R u110 (R u106 Z2148 106) 110),Z3324⟩,⟨Z564,Z1403,(R u64 Z2445 64),Z3601⟩,⟨Z809,(R Z1653 u92 92),Z2682,Z3821⟩⟩,⟨⟨⟨Z172,Z4110,Z172,Z172⟩,Z1038,(R u110 (R u101 Z1939 101) 110),Z2999⟩,⟨(R Z484 u42 42),Z1228,Z2222,Z3390⟩,⟨(R (R Z614 u92 92) u108 108),(R u85 Z1487 85),Z2577,Z3654⟩,⟨Z894,(R u106 Z1753 106),Z2771,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3939 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z932 u81 81),Z1800,(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z262,Z4163,Z262,Z262⟩,(R u85 Z1103 85),Z2016,(R u57 Z3111 57)⟩,⟨Z519,Z1331,(R u110 (R u106 Z2362 106) 110),Z3501⟩,⟨(R u110 Z716 110),Z1538,Z2647,Z3754⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3973,(R u1 Z90 1),(R u1 Z90 1)⟩,Z969,Z1848,(R u57 Z2918 57)⟩,⟨Z344,(R u21 Z1140 21),Z2054,(R u64 Z3278 64)⟩,⟨Z546,(R Z1388 u92 92),(R Z2408 u63 63),Z3548⟩,⟨Z781,Z1585,Z2663,Z3784⟩⟩,⟨⟨⟨Z141,Z4057,Z141,Z141⟩,Z1013,(R u101 Z1895 101),(R u121 Z2940 121)⟩,⟨(R u65 Z443 65),Z1213,Z2179,Z3331⟩,⟨Z573,Z1407,(R (R Z2486 u108 108) u128 128),Z3613⟩,⟨Z813,(R (R Z1657 u92 92) u128 128),Z2686,Z3830⟩⟩,⟨⟨⟨Z176,Z4125,Z176,Z176⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R u57 Z3013 57)⟩,⟨(R u106 Z492 106),(R u57 Z1245 57),Z2231,Z3427⟩,⟨Z621,Z1500,(R Z2588 u122 122),Z3663⟩,⟨Z899,(R Z1761 u97 97),Z2791,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3946,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1811,(R u64 Z2868 64)⟩,⟨⟨(R Z295 u69 69),(R (R Z4167 u63 63) u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1107 85),Z2029,(R u121 Z3138 121)⟩,⟨Z524,(R Z1339 u122 122),(R u110 (R u106 Z2372 106) 110),Z3512⟩,⟨Z742,Z1542,Z2651,Z3759⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,Z979,(R Z1865 u108 108),(R u57 Z2922 57)⟩,⟨Z375,(R u85 Z1156 85),(R u57 Z2076 57),(R u64 Z3283 64)⟩,⟨Z551,(R Z1392 u92 92),Z2415,Z3568⟩,⟨Z789,(R Z1603 u127 127),Z2667,Z3792⟩⟩,⟨⟨⟨Z151,Z4071,Z151,Z151⟩,Z1018,(R u37 Z1909 37),(R u121 Z2944 121)⟩,⟨Z459,Z1218,Z2193,Z3339⟩,⟨Z588,Z1412,(R u121 Z2516 121),Z3635⟩,⟨Z820,Z1728,Z2690,Z3858⟩⟩,⟨⟨⟨Z180,Z4134,Z180,Z180⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨Z499,(R u121 Z1268 121),Z2242,Z3437⟩,⟨(R Z643 u5 5),Z1512,(R Z2593 u122 122),Z3689⟩,⟨Z920,Z1773,Z2795,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3959,(R u65 Z64 65),(R u65 Z64 65)⟩,Z946,Z1818,(R Z2907 u128 128)⟩,⟨(R Z323 u5 5),(R u85 Z1111 85),Z2043,(R Z3183 u46 46)⟩,⟨Z532,Z1362,(R u110 Z2379 110),Z3521⟩,⟨Z749,Z1559,Z2655,Z3763⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z985 u81 81),(R Z1869 u108 108),(R u57 Z2927 57)⟩,⟨Z404,(R u85 Z1169 85),(R u121 (R u106 Z2096 106) 121),Z3319⟩,⟨Z557,Z1398,(R Z2432 u127 127),Z3574⟩,⟨Z795,Z1634,Z2678,Z3816⟩⟩,⟨⟨⟨Z158,(R (R Z4078 u63 63) u127 127),Z158,Z158⟩,Z1031,(R u101 Z1934 101),(R u57 Z2950 57)⟩,⟨Z470,Z1223,(R Z2218 u108 108),Z3375⟩,⟨Z592,(R u21 Z1449 21),Z2562,Z3645⟩,⟨Z824,(R u106 Z1749 106),Z2696,Z3862⟩⟩,⟨⟨⟨Z184,(R (R Z4140 u63 63) u127 127),Z184,Z184⟩,Z1076,(R u101 Z1987 101),(R u121 Z3041 121)⟩,⟨(R u106 Z505 106),Z1288,(R u37 Z2291 37),Z3452⟩,⟨(R Z668 u69 69),Z1519,Z2618,Z3721⟩,⟨Z924,Z1785,(R Z2804 u117 117),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1797,Z2838⟩,⟨⟨Z190,Z4150,Z190,Z190⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨Z516,Z1312,(R u101 Z2322 101),Z3491⟩,⟨(R Z695 u46 46),Z1532,Z2644,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3969,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z962 u17 17),Z1842,(R u57 Z2914 57)⟩,⟨Z334,(R u21 Z1131 21),Z2049,(R u64 Z3275 64)⟩,⟨Z543,Z1381,Z2395,Z3545⟩,⟨Z777,Z1580,Z2660,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z2937 121)⟩,⟨Z429,Z1200,(R u110 (R u106 Z2161 106) 110),Z3325⟩,⟨Z565,Z1404,(R Z2457 u46 46),Z3606⟩,⟨Z810,(R (R Z1654 u92 92) u128 128),Z2683,Z3823⟩⟩,⟨⟨⟨Z173,Z4112,Z173,Z173⟩,(R Z1039 u92 92),(R u101 Z1941 101),(R u57 Z3001 57)⟩,⟨Z488,Z1235,Z2228,Z3399⟩,⟨(R (R Z615 u92 92) u108 108),(R u85 Z1490 85),Z2580,Z3656⟩,⟨Z896,Z1754,(R Z2776 u53 53),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3940,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z933 u81 81),Z1801,Z2859⟩,⟨⟨(R Z270 u5 5),(R (R Z4164 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1104 85),Z2020,(R u57 Z3112 57)⟩,⟨Z520,(R (R Z1336 u92 92) u122 122),(R u110 (R u106 Z2366 106) 110),Z3505⟩,⟨Z724,Z1539,Z2648,Z3756⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,(R u1 Z91 1),(R u1 Z91 1)⟩,Z970,Z1850,(R u57 Z2919 57)⟩,⟨(R Z347 u69 69),(R u21 Z1142 21),Z2056,(R u64 Z3279 64)⟩,⟨Z547,(R Z1389 u92 92),Z2409,Z3551⟩,⟨Z782,Z1587,Z2664,Z3786⟩⟩,⟨⟨⟨Z147,Z4058,Z147,Z147⟩,Z1014,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2941 121)⟩,⟨(R u65 Z446 65),Z1215,Z2188,Z3333⟩,⟨Z577,Z1408,Z2488,Z3620⟩,⟨Z815,(R (R Z1658 u92 92) u128 128),Z2687,Z3835⟩⟩,⟨⟨⟨Z177,Z4126,Z177,Z177⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R u57 Z3014 57)⟩,⟨(R u106 Z495 106),(R u57 Z1248 57),Z2232,Z3432⟩,⟨Z622,Z1506,(R Z2589 u122 122),Z3665⟩,⟨Z901,Z1765,Z2792,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3952,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,(R Z1813 u97 97),(R u64 Z2874 64)⟩,⟨(R Z298 u69 69),(R u85 Z1108 85),Z2030,(R u121 Z3150 121)⟩,⟨Z528,(R (R Z1340 u92 92) u122 122),(R u110 (R u106 Z2373 106) 110),Z3515⟩,⟨Z746,Z1544,Z2652,Z3760⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,Z980,(R Z1866 u108 108),(R u57 Z2923 57)⟩,⟨Z400,(R u85 Z1157 85),(R u57 Z2080 57),(R u64 Z3284 64)⟩,⟨Z554,Z1395,Z2417,Z3569⟩,⟨Z790,(R Z1605 u127 127),Z2674,Z3810⟩⟩,⟨⟨⟨Z155,Z4072,Z155,Z155⟩,Z1019,(R u37 Z1911 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z460,Z1219,Z2194,Z3340⟩,⟨Z589,Z1413,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3639⟩,⟨Z821,Z1731,Z2691,Z3859⟩⟩,⟨⟨⟨Z181,Z4137,Z181,Z181⟩,(R u85 Z1062 85),(R u37 Z1972 37),(R u121 Z3029 121)⟩,⟨(R u106 Z500 106),(R u121 Z1271 121),Z2243,Z3439⟩,⟨(R Z644 u5 5),Z1513,Z2594,Z3690⟩,⟨Z921,Z1774,Z2797,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z3960 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,Z1819,Z2908⟩,⟨(R Z326 u5 5),(R u85 Z1112 85),Z2045,(R u110 Z3192 110)⟩,⟨Z534,Z1363,Z2382,Z3522⟩,⟨Z751,Z1565,Z2656,Z3764⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4033 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z988 u81 81),(R Z1870 u108 108),(R u57 Z2928 57)⟩,⟨Z405,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),Z3321⟩,⟨Z558,Z1399,(R Z2434 u127 127),Z3577⟩,⟨Z796,Z1635,Z2679,Z3817⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,Z1034,(R u101 Z1935 101),(R u57 Z2951 57)⟩,⟨Z471,Z1225,(R Z2219 u108 108),Z3382⟩,⟨Z596,(R u21 Z1461 21),Z2563,Z3651⟩,⟨Z825,Z1750,Z2753,Z3863⟩⟩,⟨⟨⟨Z186,Z4141,Z186,Z186⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z3052⟩,⟨Z506,Z1302,(R Z2299 u46 46),Z3455⟩,⟨(R Z669 u69 69),Z1522,Z2619,Z3722⟩,⟨Z925,(R Z1787 u33 33),Z2806,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3933,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),Z1798,Z2839⟩,⟨⟨Z191,(R (R Z4153 u63 63) u127 127),Z191,Z191⟩,(R u21 Z1085 21),Z2009,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨Z517,Z1313,(R u110 (R u106 Z2356 106) 110),Z3498⟩,⟨(R Z697 u46 46),Z1533,Z2645,Z3752⟩⟩,⟨⟨⟨Z87,Z3971,Z87,Z87⟩,Z967,Z1843,(R u57 Z2916 57)⟩,⟨Z335,(R u21 Z1132 21),Z2052,(R u64 Z3276 64)⟩,⟨Z544,Z1384,Z2400,Z3546⟩,⟨Z778,Z1582,Z2661,Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4055,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1001,(R u101 Z1889 101),(R u121 Z2938 121)⟩,⟨(R u65 Z434 65),Z1201,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3327⟩,⟨Z566,Z1405,(R u110 Z2463 110),Z3609⟩,⟨Z811,(R (R Z1655 u92 92) u128 128),Z2684,Z3824⟩⟩,⟨⟨⟨Z174,(R (R Z4113 u63 63) u127 127),Z174,Z174⟩,(R Z1040 u92 92),Z1958,(R u57 Z3002 57)⟩,⟨(R u106 Z489 106),(R u57 Z1239 57),Z2229,Z3403⟩,⟨(R (R Z616 u92 92) u108 108),(R u85 Z1493 85),Z2583,Z3658⟩,⟨Z897,(R u106 Z1755 106),(R Z2777 u53 53),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3943,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z934 u81 81),Z1808,(R u64 Z2861 64)⟩,⟨⟨Z284,Z4165,Z284,Z284⟩,(R u85 Z1105 85),Z2026,(R u57 Z3124 57)⟩,⟨Z521,(R (R Z1337 u92 92) u122 122),(R u110 (R u106 Z2367 106) 110),Z3508⟩,⟨Z734,Z1540,Z2649,Z3757⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,Z971,Z1851,(R u57 Z2920 57)⟩,⟨Z353,(R u21 Z1144 21),Z2057,(R u64 Z3280 64)⟩,⟨Z548,(R Z1390 u92 92),Z2412,Z3563⟩,⟨Z784,Z1591,Z2665,Z3787⟩⟩,⟨⟨⟨Z149,(R (R Z4064 u63 63) u127 127),Z149,Z149⟩,Z1015,(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R u65 Z447 65),Z1216,Z2191,Z3335⟩,⟨Z586,Z1409,(R u57 Z2490 57),Z3632⟩,⟨Z817,Z1712,Z2688,Z3841⟩⟩,⟨⟨⟨Z178,Z4130,Z178,Z178⟩,(R u21 Z1050 21),(R u37 Z1962 37),(R u57 Z3015 57)⟩,⟨Z497,(R u57 Z1251 57),Z2233,Z3433⟩,⟨Z630,Z1507,(R Z2591 u122 122),Z3668⟩,⟨Z903,Z1770,Z2793,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,Z944,(R Z1814 u97 97),Z2898⟩,⟨Z308,(R u85 Z1109 85),Z2034,(R (R Z3155 u117 117) u127 127)⟩,⟨Z529,Z1341,(R u110 (R u106 Z2374 106) 110),Z3517⟩,⟨Z747,Z1551,Z2653,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4025,(R u1 Z104 1),(R u1 Z104 1)⟩,Z982,Z1867,(R u57 Z2925 57)⟩,⟨Z401,(R u85 Z1166 85),(R u57 Z2083 57),Z3317⟩,⟨Z555,Z1396,Z2421,Z3570⟩,⟨Z792,Z1606,Z2675,Z3811⟩⟩,⟨⟨⟨Z156,Z4075,Z156,Z156⟩,Z1027,(R u101 Z1932 101),(R u57 Z2947 57)⟩,⟨Z462,Z1221,Z2195,Z3341⟩,⟨Z590,Z1414,Z2541,Z3641⟩,⟨Z822,(R (R Z1734 u33 33) u42 42),Z2692,Z3860⟩⟩,⟨⟨⟨Z182,Z4138,Z182,Z182⟩,(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨(R u106 Z501 106),(R u121 Z1274 121),Z2276,Z3445⟩,⟨Z660,Z1517,Z2615,Z3691⟩,⟨Z922,Z1775,(R Z2802 u117 117),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,Z1822,(R Z2909 u128 128)⟩,⟨Z331,Z1128,Z2046,Z3193⟩,⟨Z539,Z1364,Z2386,Z3524⟩,⟨Z772,Z1570,Z2657,Z3773⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4042,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,(R u37 Z1873 37),(R u57 Z2929 57)⟩,⟨(R u1 Z408 1),Z1182,(R u121 Z2102 121),Z3322⟩,⟨Z559,Z1400,Z2435,Z3578⟩,⟨Z806,Z1640,Z2680,Z3818⟩⟩,⟨⟨⟨Z160,Z4106,Z160,Z160⟩,(R Z1036 u92 92),(R u110 (R u101 Z1936 101) 110),(R u57 Z2953 57)⟩,⟨Z473,Z1226,(R Z2220 u108 108),Z3385⟩,⟨Z602,(R u85 Z1475 85),Z2565,Z3652⟩,⟨Z827,Z1751,Z2764,Z3864⟩⟩,⟨⟨⟨Z187,Z4145,Z187,Z187⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z3076⟩,⟨Z512,Z1309,(R u110 (R u101 Z2304 101) 110),Z3458⟩,⟨Z671,Z1527,Z2641,Z3733⟩,⟨Z926,(R Z1788 u33 33),Z2812,Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
