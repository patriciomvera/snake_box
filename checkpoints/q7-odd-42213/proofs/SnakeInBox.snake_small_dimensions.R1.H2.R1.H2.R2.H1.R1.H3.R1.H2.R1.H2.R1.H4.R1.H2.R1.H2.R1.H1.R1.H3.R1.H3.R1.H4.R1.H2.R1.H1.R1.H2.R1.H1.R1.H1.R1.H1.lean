import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2427168 : Store4 := (node (node (node (node (node (lf 57349) (lf 139101174472877) (lf 3252619) (lf 57349)) (node (lf 30238247673875) (lf 132505178595473) (lf 3162479) (lf 30238247673875)) (node (lf 1026915284316102788) (lf 108203214782563847118798886) (lf 100066832859176) (lf 1026915284316102788)) (node (lf 132504104607917) (lf 1007699) (lf 15301853284) (lf 132504104607917))) (node (node (lf 1105927) (lf 106115490054304) (lf 3211559) (lf 1105927)) (node (lf 1261025489527685128) (lf 12617996332616565440534) (lf 3539327) (lf 1261025489527685128)) (node (lf 1035923583082487942) (lf 66527500738601) (lf 12080627764) (lf 1035923583082487942)) (node (lf 11363716799950764785684) (lf 8121147495) (lf 11363716799950764785684) (lf 11363716799950764785684))) (node (node (lf 22541666230281) (lf 1630279) (lf 3506485) (lf 22541666230281)) (node (lf 1318945) (lf 16980353243) (lf 126454038577176) (lf 1318945)) (node (lf 1532079) (lf 909419) (lf 15033983072) (lf 1532079)) (node (lf 828762948696850582) (lf 8523833435) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1543675923) (lf 15906480325) (lf 3293515) (lf 1543675923)) (node (lf 123708011454609) (lf 1859683) (lf 92369580261406) (lf 123708011454609)) (node (lf 4228243471) (lf 132507192058063) (lf 123159664394326) (lf 4228243471)) (node (lf 106115288604825) (lf 8523817073) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1597573) (lf 139100905906333) (lf 3547567) (lf 1597573)) (node (lf 30238247673863) (lf 132505178546321) (lf 3539315) (lf 30238247673863)) (node (lf 30239321546759) (lf 131407143297191) (lf 117659019165736) (lf 30239321546759)) (node (lf 1466419) (lf 2056439) (lf 16643981419) (lf 1466419))) (node (node (lf 2617434119) (lf 581699) (lf 3457321) (lf 2617434119)) (node (lf 32437673631771) (lf 1843415) (lf 136349106503696) (lf 32437673631771)) (node (lf 10920940888539839889416) (lf 136905372803303) (lf 125356540198966) (lf 10920940888539839889416)) (node (lf 846777897163571364) (lf 8523800663) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 918828891648401540) (lf 127007486189767) (lf 3473719) (lf 918828891648401540)) (node (lf 18143888220177) (lf 16980353181) (lf 136349643374616) (lf 18143888220177)) (node (lf 7315365933) (lf 2056427) (lf 16644595832) (lf 7315365933)) (node (lf 1107986125593821334) (lf 2072701) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 29139004465171) (lf 5302181903) (lf 3318163) (lf 29139004465171)) (node (lf 1351717) (lf 1876069) (lf 13423067166) (lf 1351717)) (node (lf 16040452263) (lf 132507192107241) (lf 14362329174) (lf 16040452263)) (node (lf 4228358203) (lf 8523620417) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 1409359877) (lf 69823216672815) (lf 3457297) (lf 1409359877)) (node (lf 47832447049751) (lf 5839151123) (lf 3424633) (lf 47832447049751)) (node (lf 88859811084653856798556166) (lf 9076843046387410583718) (lf 11275165736) (lf 88859811084653856798556166)) (node (lf 3691405331) (lf 2056403) (lf 1925246) (lf 3691405331))) (node (node (lf 13355835527) (lf 1859779) (lf 3244331) (lf 13355835527)) (node (lf 33537051025429) (lf 2040033) (lf 92369177608216) (lf 33537051025429)) (node (lf 128105521160357) (lf 136905372803301) (lf 12214845494) (lf 128105521160357)) (node (lf 1499191) (lf 7986667575) (lf 1499191) (lf 1499191))) (node (node (lf 113809185431687) (lf 15638012101) (lf 3408193) (lf 113809185431687)) (node (lf 106113677910173) (lf 69825498701855) (lf 98966515908636) (lf 106113677910173)) (node (lf 15906218149) (lf 139104396091597) (lf 15034024032) (lf 15906218149)) (node (lf 106115288719513) (lf 139105000063164) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 10537312403) (lf 14027448463) (lf 3391845) (lf 10537312403)) (node (lf 55528894341157) (lf 107598678076773038304034852) (lf 126454441230366) (lf 55528894341157)) (node (lf 106114751783081) (lf 1085498367919390896) (lf 15772418144) (lf 106114751783081)) (node (lf 33538661785629) (lf 8121098337) (lf 33538661785629) (lf 33538661785629)))) (node (node (node (lf 11074084997) (lf 11806208975238779502624) (lf 3490073) (lf 11074084997)) (node (lf 7895918115861830975622) (lf 1810629) (lf 3187075) (lf 7895918115861830975622)) (node (lf 100616656707719) (lf 66527500755045) (lf 123157382692916) (lf 100616656707719)) (node (lf 837769598330101906) (lf 8121131061) (lf 16644030584) (lf 837769598330101906))) (node (node (lf 22541666164743) (lf 13490495621) (lf 3178801) (lf 22541666164743)) (node (lf 86441664369572614550798358) (lf 2039961) (lf 13087473688) (lf 86441664369572614550798358)) (node (lf 8560118009301034123400) (lf 136905372803273) (lf 136352327729216) (lf 8560118009301034123400)) (node (lf 11437512780695877238806) (lf 1117028512710705334) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 82209907356971112272592904) (lf 1794255) (lf 3342661) (lf 82209907356971112272592904)) (node (lf 106113677893785) (lf 1004422578034032798) (lf 125354795368476) (lf 106113677893785)) (node (lf 3288719399) (lf 69826438291535) (lf 16107765872) (lf 3288719399)) (node (lf 106115288703129) (lf 8523735103) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 12147990677) (lf 1712209) (lf 3359079) (lf 12147990677)) (node (lf 125905692598437) (lf 1062977070778040484) (lf 15033172003) (lf 125905692598437)) (node (lf 132504104607919) (lf 958547) (lf 15033417824) (lf 132504104607919)) (node (lf 139100906021045) (lf 3162371) (lf 139100906021045) (lf 139100906021045))))) (node (node (node (node (lf 9518817198302440767492) (lf 139101174472861) (lf 3293443) (lf 9518817198302440767492)) (node (lf 47830433718291) (lf 132505178579145) (lf 3211631) (lf 47830433718291)) (node (lf 1026919682631049348) (lf 108203214755541699262988326) (lf 105564391079976) (lf 1026919682631049348)) (node (lf 132503030833297) (lf 811059) (lf 15435915366) (lf 132503030833297))) (node (node (lf 2617319431) (lf 106115489988768) (lf 3309863) (lf 2617319431)) (node (lf 1261025489527668744) (lf 12618104422856248672278) (lf 3178881) (lf 1261025489527668744)) (node (lf 1384489) (lf 132506789404901) (lf 105565330604086) (lf 1384489)) (node (lf 11363716796102272647188) (lf 8121147479) (lf 11363716796102272647188) (lf 11363716796102272647188))) (node (node (lf 110512261177481) (lf 56630687948871) (lf 3522869) (lf 110512261177481)) (node (lf 18144022470681) (lf 16980386013) (lf 10201423896) (lf 18144022470681)) (node (lf 128655344124076) (lf 876643) (lf 15302418532) (lf 128655344124076)) (node (lf 1107986675685277862) (lf 8255135803) (lf 1107986675685277862) (lf 1107986675685277862))) (node (node (lf 12013707411) (lf 13758931085) (lf 3359063) (lf 12013707411)) (node (lf 8264866511433774596240) (lf 6913040483) (lf 98966650126366) (lf 8264866511433774596240)) (node (lf 7449600047) (lf 132507192058031) (lf 131955757547606) (lf 7449600047)) (node (lf 136902151184553) (lf 8523817057) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1597575) (lf 7084401006900703232156) (lf 3383707) (lf 1597575)) (node (lf 47830433718279) (lf 132506252353681) (lf 3252619) (lf 47830433718279)) (node (lf 56628540153895) (lf 9076870068535266394310) (lf 123156577386536) (lf 56628540153895)) (node (lf 3691421747) (lf 2023651) (lf 16644923512) (lf 3691421747))) (node (node (lf 4764917767) (lf 1614019) (lf 3522857) (lf 4764917767)) (node (lf 50029725442067) (lf 1761481) (lf 9664708624) (lf 50029725442067)) (node (lf 10920940892388331913224) (lf 132506789404873) (lf 126456051843126) (lf 10920940892388331913224)) (node (lf 846777897163571348) (lf 8523800631) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 918828892453707908) (lf 127008023109831) (lf 3506487) (lf 918828892453707908)) (node (lf 53328528777241) (lf 139103053652125) (lf 10201579544) (lf 53328528777241)) (node (lf 11879686309) (lf 1941613) (lf 1032259) (lf 11879686309)) (node (lf 106115288719541) (lf 139105067180253) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 29139004497941) (lf 14027448519) (lf 3514795) (lf 29139004497941)) (node (lf 29140078370853) (lf 107598678076773038304280644) (lf 117658348077086) (lf 29140078370853)) (node (lf 1071953480082833550) (lf 132507057856689) (lf 125359358771296) (lf 1071953480082833550)) (node (lf 12685107355) (lf 8389599329) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 4630585349) (lf 69823216672799) (lf 3375385) (lf 4630585349)) (node (lf 47832446984199) (lf 6107586579) (lf 3449251) (lf 47832446984199)) (node (lf 100617059377319) (lf 9076870068535266164902) (lf 136350717116456) (lf 100617059377319)) (node (lf 12282405043) (lf 2056371) (lf 136355548954736) (lf 12282405043))) (node (node (lf 11208417415) (lf 1613893) (lf 3260715) (lf 11208417415)) (node (lf 8117414157133615939732) (lf 1843353) (lf 98966247473176) (lf 8117414157133615939732)) (node (lf 6789194545579406164104) (lf 132506789388489) (lf 13423345728) (lf 6789194545579406164104)) (node (lf 11437260579116744491030) (lf 16712130791) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 96217938927759) (lf 13490495625) (lf 3440961) (lf 96217938927759)) (node (lf 106113677910169) (lf 69825364451415) (lf 100066027552796) (lf 106113677910169)) (node (lf 15906349229) (lf 139104396091565) (lf 15302459492) (lf 15906349229)) (node (lf 136902151184567) (lf 139104999932092) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10537345173) (lf 14966972615) (lf 3457381) (lf 10537345173)) (node (lf 55528894275589) (lf 128108474179749) (lf 136350046027806) (lf 55528894275589)) (node (lf 97318524493969) (lf 1085498367650955440) (lf 131956428636256) (lf 97318524493969)) (node (lf 106115557187765) (lf 8120967233) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 13221601413) (lf 106115557171377) (lf 3522841) (lf 13221601413)) (node (lf 1253401) (lf 1810581) (lf 3219847) (lf 1253401)) (node (lf 127005875314855) (lf 57731273498665) (lf 125356405981236) (lf 127005875314855)) (node (lf 1482805) (lf 7852564533) (lf 16912466044) (lf 1482805))) (node (node (lf 13745036271621) (lf 15369609413) (lf 3375413) (lf 13745036271621)) (node (lf 86441664369572614550765582) (lf 1117015867253129368) (lf 13423018008) (lf 86441664369572614550765582)) (node (lf 10994736881380318609442) (lf 136905372803241) (lf 12885934144) (lf 10994736881380318609442)) (node (lf 11437512784544503480342) (lf 2039929) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 7674638247921714299016) (lf 1925327) (lf 3342663) (lf 7674638247921714299016)) (node (lf 106113677893777) (lf 1843297) (lf 126454307012636) (lf 106113677893777)) (node (lf 4228259887) (lf 69826438291503) (lf 16644636792) (lf 4228259887)) (node (lf 136902151184565) (lf 115457101795695841518534718) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12147925125) (lf 53331750395921) (lf 3457383) (lf 12147925125)) (node (lf 125906229469349) (lf 1062975421309026468) (lf 16643981347) (lf 125906229469349)) (node (lf 106114751766697) (lf 958515) (lf 15301697636) (lf 106114751766697)) (node (lf 139100906021021) (lf 3187075) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1106053) (lf 139100905971885) (lf 3326211) (lf 1106053)) (node (lf 30238650343447) (lf 132506252353741) (lf 3285391) (lf 30238650343447)) (node (lf 1368103) (lf 128108608413863) (lf 13087604776) (lf 1368103)) (node (lf 132504104607913) (lf 679987) (lf 136354877866086) (lf 132504104607913))) (node (node (lf 4764803079) (lf 106115221553312) (lf 3375401) (lf 4764803079)) (node (lf 10805780631) (lf 12618104419007622332438) (lf 13422952464) (lf 10805780631)) (node (lf 10920688686960707141640) (lf 136904835916005) (lf 13423263798) (lf 10920688686960707141640)) (node (lf 11363716799950764670996) (lf 8121147447) (lf 11363716799950764670996) (lf 11363716799950764670996))) (node (node (lf 7379382255801213173892) (lf 56630687883271) (lf 3359031) (lf 7379382255801213173892)) (node (lf 53328528793629) (lf 139103322218653) (lf 15771828248) (lf 53328528793629)) (node (lf 4094042157) (lf 1941739) (lf 15436636262) (lf 4094042157)) (node (lf 1107986675685277846) (lf 16980599003) (lf 1107986675685277846) (lf 1107986675685277846))) (node (node (lf 1220629) (lf 1695823) (lf 3490135) (lf 1220629)) (node (lf 303139) (lf 15504023779) (lf 100066161770526) (lf 303139)) (node (lf 7449468943) (lf 132507191861423) (lf 136353804124246) (lf 7449468943)) (node (lf 136902151184537) (lf 8523817025) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1597587) (lf 69823350956063) (lf 3211535) (lf 1597587)) (node (lf 47832447000599) (lf 1728595) (lf 3375481) (lf 47832447000599)) (node (lf 56627600613383) (lf 9076870068535266394278) (lf 125355600674856) (lf 56627600613383)) (node (lf 3959857203) (lf 2023603) (lf 16913358972) (lf 3959857203))) (node (node (lf 4765048839) (lf 1630403) (lf 3162411) (lf 4765048839)) (node (lf 87421711769747) (lf 2040023) (lf 85772107743256) (lf 87421711769747)) (node (lf 101716705222823) (lf 132506789404841) (lf 131953610063926) (lf 101716705222823)) (node (lf 846776247694688404) (lf 7986798679) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 9961593105863934074886) (lf 7896134315035445444742) (lf 3522871) (lf 9961593105863934074886)) (node (lf 53328528744465) (lf 69825498701911) (lf 86871887822876) (lf 53328528744465)) (node (lf 15906250925) (lf 110016824881924623630434348) (lf 1597566) (lf 15906250925)) (node (lf 136901614297269) (lf 139104127525053) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 29138736029701) (lf 14966989007) (lf 3539297) (lf 29138736029701)) (node (lf 29139809902597) (lf 107598678076773038304280612) (lf 123155906297886) (lf 29139809902597)) (node (lf 1450033) (lf 1085498367919587536) (lf 126458870415456) (lf 1450033)) (node (lf 1548349) (lf 8389533793) (lf 1548349) (lf 1548349)))) (node (node (node (lf 2483200005) (lf 96114251527134608856825886) (lf 3408153) (lf 2483200005)) (node (lf 100615985488019) (lf 1794259) (lf 3473785) (lf 100615985488019)) (node (lf 96218610196615) (lf 9076870067985174806694) (lf 11275321384) (lf 96218610196615)) (node (lf 12550840499) (lf 1126035161941164210) (lf 16107159664) (lf 12550840499))) (node (node (lf 13356032135) (lf 1459208065340948484) (lf 3309867) (lf 13356032135)) (node (lf 8117414157133615890572) (lf 2040009) (lf 100065759117336) (lf 8117414157133615890572)) (node (lf 8560118009301034123428) (lf 132506789388457) (lf 123158187999296) (lf 8560118009301034123428)) (node (lf 11437512784544503578662) (lf 16712130743) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 113810124972175) (lf 12175328519692063703106) (lf 3227973) (lf 113810124972175)) (node (lf 106113677910161) (lf 69825364418591) (lf 13423050780) (lf 106113677910161)) (node (lf 15906218125) (lf 139104127590573) (lf 15436677222) (lf 15906218125)) (node (lf 136901614297257) (lf 139104060407996) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 12147957909) (lf 13893165199) (lf 3506533) (lf 12147957909)) (node (lf 88255274378863047984037892) (lf 130307497435301) (lf 10604232734) (lf 88255274378863047984037892)) (node (lf 132503030849705) (lf 1085497268139327664) (lf 136354475212896) (lf 132503030849705)) (node (lf 106115557187741) (lf 7584096321) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 11074183301) (lf 106115557105825) (lf 3490079) (lf 11074183301)) (node (lf 1261025489527685140) (lf 120960373522580) (lf 3416479) (lf 1261025489527685140)) (node (lf 127005875364007) (lf 62129454243881) (lf 131953475846196) (lf 127005875364007)) (node (lf 11363464594523139899412) (lf 2023543) (lf 11363464594523139899412) (lf 11363464594523139899412))) (node (node (lf 22541129293829) (lf 15369543813) (lf 3391797) (lf 22541129293829)) (node (lf 999887088878010510) (lf 104576584825608357357961242) (lf 123155503644696) (lf 999887088878010510)) (node (lf 1433773) (lf 132506789159081) (lf 1638467) (lf 1433773)) (node (lf 101717107957927) (lf 1693419988264583272) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 7674638256168252850312) (lf 1053962173398220994) (lf 3162443) (lf 7674638256168252850312)) (node (lf 123708011454621) (lf 12986944728738600452128) (lf 136349911810076) (lf 123708011454621)) (node (lf 7449485359) (lf 110620845065368920025317422) (lf 16913072252) (lf 7449485359)) (node (lf 101716973658265) (lf 8523849849) (lf 101716973658265) (lf 101716973658265))) (node (node (lf 6641530511650192507012) (lf 132505178595529) (lf 3178861) (lf 6641530511650192507012)) (node (lf 125906229502117) (lf 1062977070777794724) (lf 1032227) (lf 125906229502117)) (node (lf 132503030833321) (lf 974931) (lf 15772450916) (lf 132503030833321)) (node (lf 106115557138605) (lf 3195139) (lf 106115557138605) (lf 106115557138605))))) (node (node (node (node (lf 1204357) (lf 139100905971869) (lf 3350935) (lf 1204357)) (node (lf 47830836387863) (lf 132506252353737) (lf 3482023) (lf 47830836387863)) (node (lf 30239724216359) (lf 127008828350631) (lf 13423149096) (lf 30239724216359)) (node (lf 132504104607889) (lf 111830139851395718072385586) (lf 15436071014) (lf 132504104607889))) (node (node (lf 4764852231) (lf 565315) (lf 3408169) (lf 4764852231)) (node (lf 17044376608787) (lf 12618104422856248573974) (lf 123154966773776) (lf 17044376608787)) (node (lf 10920940892388331929636) (lf 128108608659657) (lf 123157516910646) (lf 10920940892388331929636)) (node (lf 101716973740181) (lf 8523800679) (lf 101716973740181) (lf 101716973740181))) (node (node (lf 15944059559941) (lf 12027736546106338197510) (lf 3408183) (lf 15944059559941)) (node (lf 53328528793625) (lf 16980353229) (lf 131951596797976) (lf 53328528793625)) (node (lf 7315267629) (lf 1925347) (lf 16643981379) (lf 7315267629)) (node (lf 1107986675685179542) (lf 16980598971) (lf 1107986675685179542) (lf 1107986675685179542))) (node (node (lf 29138736029715) (lf 7449731143) (lf 3440987) (lf 29138736029715)) (node (lf 319523) (lf 1053968771944571074) (lf 13087522846) (lf 319523)) (node (lf 11879702695) (lf 1974385) (lf 138552827412566) (lf 11879702695)) (node (lf 136901614182553) (lf 8523751521) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 106662426886276) (lf 69823216705591) (lf 3293455) (lf 106662426886276)) (node (lf 47832446984211) (lf 6107619411) (lf 3408249) (lf 47832446984211)) (node (lf 56628540137479) (lf 8781695141208057757862) (lf 126455112319016) (lf 56628540137479)) (node (lf 3557187603) (lf 2056419) (lf 1032299) (lf 3557187603))) (node (node (lf 10134560903) (lf 1728707) (lf 3195179) (lf 10134560903)) (node (lf 33537319477275) (lf 1843401) (lf 86871619387416) (lf 33537319477275)) (node (lf 101716705222821) (lf 128108608430249) (lf 136351656640566) (lf 101716705222821)) (node (lf 846777897163456660) (lf 7986798647) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 9961593105864873598982) (lf 14027399365) (lf 3277119) (lf 9961593105864873598982)) (node (lf 53330676293657) (lf 53332690001951) (lf 92369446043676) (lf 53330676293657)) (node (lf 12684992677) (lf 139104396091621) (lf 14362935382) (lf 12684992677)) (node (lf 106115288719529) (lf 139105000063196) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 29139004465157) (lf 16040730831) (lf 3375461) (lf 29139004465157)) (node (lf 55528894308389) (lf 107598678058756990325784612) (lf 125354929586206) (lf 55528894308389)) (node (lf 91882494649641645491191824) (lf 1085498367919587504) (lf 15033262176) (lf 91882494649641645491191824)) (node (lf 33539064504349) (lf 8389402689) (lf 33539064504349) (lf 33539064504349)))) (node (node (node (lf 4630683653) (lf 1581121) (lf 3473689) (lf 4630683653)) (node (lf 100615985488007) (lf 1810643) (lf 3539321) (lf 100615985488007)) (node (lf 127005338443943) (lf 1908841) (lf 13423247412) (lf 127005338443943)) (node (lf 12550856883) (lf 8121131109) (lf 138555109113976) (lf 12550856883))) (node (node (lf 1122313) (lf 125907840344261) (lf 3326251) (lf 1122313)) (node (lf 1302559) (lf 1646745) (lf 105563317338136) (lf 1302559)) (node (lf 8560081976655523119240) (lf 136904835899561) (lf 131954281152576) (lf 8560081976655523119240)) (node (lf 11437512784544503578646) (lf 16577781943) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 113811198828687) (lf 1794253) (lf 3293509) (lf 113811198828687)) (node (lf 123708011454623) (lf 123710025097375) (lf 123155772080156) (lf 123708011454623)) (node (lf 1433647) (lf 8855504637150434525356) (lf 1925320) (lf 1433647)) (node (lf 106115288703145) (lf 8523735135) (lf 106115288703145) (lf 106115288703145))) (node (node (lf 10537312389) (lf 14966972559) (lf 3539301) (lf 10537312389)) (node (lf 99517413531813) (lf 1062977070778040516) (lf 1638435) (lf 99517413531813)) (node (lf 106114751783057) (lf 974965) (lf 138553498501216) (lf 106114751783057)) (node (lf 139101174472891) (lf 14167666970339222224960) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 13221798021) (lf 106115490054320) (lf 3178789) (lf 13221798021)) (node (lf 1261021641035644936) (lf 1761367) (lf 3383707) (lf 1261021641035644936)) (node (lf 819750800968704134) (lf 66527500754985) (lf 136351522422836) (lf 819750800968704134)) (node (lf 11363716799950764785700) (lf 8523817079) (lf 11363716799950764785700) (lf 11363716799950764785700))) (node (node (lf 22541666164741) (lf 8412634141899923931268) (lf 3424565) (lf 22541666164741)) (node (lf 999886538786652302) (lf 1810525) (lf 125354526933016) (lf 999886538786652302)) (node (lf 1532077) (lf 893035) (lf 15033172035) (lf 1532077)) (node (lf 101717107859607) (lf 136905708339384) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 7674638256168252833928) (lf 7315497029) (lf 3244363) (lf 7674638256168252833928)) (node (lf 123708011454617) (lf 1013431976714698912) (lf 10470015004) (lf 123708011454617)) (node (lf 4228243495) (lf 110621361578709332567638062) (lf 1638526) (lf 4228243495)) (node (lf 136901614280873) (lf 8523849825) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 1237015) (lf 132506252353743) (lf 3342701) (lf 1237015)) (node (lf 810742502202318980) (lf 1892455) (lf 98967321215016) (lf 810742502202318980)) (node (lf 106114751766673) (lf 974899) (lf 136354743648356) (lf 106114751766673)) (node (lf 139101174472885) (lf 3227907) (lf 139101174472885) (lf 139101174472885))))))
set_option maxRecDepth 65536 in
private def p2427168 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7060e0838d038d 0xa820e3c49d08e1 0x118c150c2a706fa 0xa9e05084130816) (w 0xa82024c2630091 0x127c231437d859e 0x11c624f844488c7 0x41c0da459d8826)) (q (w 0x10c407a813b0422 0xffc1fd8401083e 0x3d61d5800307f2 0x974025805100b5) (w 0xa8c231841280a3 0xdfc1c282a280b7 0x2440c581b6870b 0xdf6043837c883f))) (q (q (w 0x79e29c81e70a05 0x140a2cfc389079d 0x145a0eec1dd03b2 0x168628f8503856a) (w 0x14e42d1c2b50a65 0x169e15b855a8b4b 0xad425d45a98572 0x16b62d484c90b57)) (q (w 0x79a228c49d08a1 0x78428941e583ca 0x13b20f2c1e703ca 0x15420f3c0df01a6) (w 0x10fa2d7c2b3056e 0x11c421d443f8926 0x864228843c8b63 0x78c2644451833a)))) (q (q (q (w 0x7960f284b1096e 0x77425881d7096d 0x16ce18c856a83bb 0xdec229843f0349) (w 0x50a10cc4510432 0x11140da417b82f6 0x11460c581a2887f 0x6760d2837b0339)) (q (w 0x11820d2c34f07a9 0x4ec12a843508d2 0x114e0c2821e86f7 0x10da230c1ff07a5) (w 0x123a21bc13b080e 0x7022dac43d093a 0xe0c17741198232 0x16e610383d28b6f))) (q (q (w 0x50a2ddc3a90b31 0x127421e45bd878e 0x15262a4800e8b7f 0xb2e165835107a9) (w 0x7022e0c46b0881 0xd2c1ea45c38226 0x124624984908b8b 0x4ea23cc49f08f1)) (q (w 0x139c0074435886a 0x92c124854e8927 0x4960b681248497 0x131a24fc3e90995) (w 0x59c1b984cb07ce 0x12dc09181d3023e 0x7961dd849f03ca 0xc218848b07fd))))) (q (q (q (q (w 0x7e41028142893f 0x9ac0f283be896f 0x8b415a82ad049a 0xc2418280350766) (w 0x6d60c581b483cb 0x7ee0fd82090285 0xe52104c4070809 0x11ac2324405832e)) (q (w 0x50a232c44b080f 0x5341b644c7832e 0x119415044e786e6 0x107e1d8841e8b8f) (w 0x47a2e4c2b50499 0x15a22e5c167025a 0x11940dc45cd87be 0xb34046818b0542))) (q (q (w 0x1654296851d0752 0x93413583730a3b 0x47c0b383ed056a 0x90411681d303b6) (w 0x14ea296c035020a 0xc2429683df07de 0x16521f7c5cd060a 0x934135837307be)) (q (w 0x4b41f6822d056a 0xc14184803507de 0xfbe204841a87db 0xefc0f282ad07d9) (w 0xa1f6c3050766 0x10fa1ffc40107fe 0x59c10f44018816 0x10fe13c83728837)))) (q (q (q (w 0x712296c0410141 0x6a2263c11d098e 0x102421545cd8326 0x1136204844c8857) (w 0x110a2e7c1170285 0x127c09d44098812 0x10c6218813a8887 0x50a22fc45f04a9)) (q (w 0xf1c20241f383e6 0x59c0968143023e 0x1052202c37309ce 0xbe221ec43d093a) (w 0x2140dd435586aa 0xfe400143ab8756 0x84c1d543f987f6 0xfee24384288757))) (q (q (w 0x2240504429882e 0x6ec1bf81b2893b 0xf9c1b985368367 0x6ee15a824d04d6) (w 0xd4116853b055a 0xab411685c8893f 0x92e01a824b09cf 0xfd42e4c3e90b29)) (q (w 0xad4126826b06e6 0x59c24f824b053e 0xc141848035045a 0x7ac0a9820a8497) (w 0xa5c1e983cf03f6 0xdcc2e441eb872a 0x8b415a824d04d6 0xc241828035053e)))))) (q (q (q (q (q (w 0x6ec29d420b87ea 0xd414f822d0416 0x168a0ddc309060a 0x1ac10c420b87ea) (w 0x154c26a820d01de 0x7ec2d0855f09d2 0x7ac1e980bf03da 0x10141a78391052e)) (q (w 0x6f40df855906da 0x2fe067816d023e 0x9cc05f83e90a29 0x93412d827504d6) (w 0xad401a829f045a 0x7340f283070776 0xefc01a824b023e 0x6ec1d98309060a))) (q (q (w 0x2fe1dd85a50416 0xdcc15a826b0499 0x90428e40cf845a 0x14ea0b6c29f019e) (w 0x4b40b683e707ea 0x41405f811b03be 0xefc0f28309006a 0x158a05fc3050766)) (q (w 0xab42a740cf819e 0x2fe05f82b5025b 0x157a067c16d019d 0xab415a80cf07ce) (w 0x2fc0ed81d30b96 0xd408283b3077e 0x2fe0f28309060a 0x33e20584450371)))) (q (q (q (w 0x682056c0ad0165 0x2ce1bb84190b82 0x14520b6c0650539 0x15720ddc509059a) (w 0x139c05f824907da 0x7f40f94035806a 0xd615c8034817f 0xbb20dec041094d)) (q (w 0x7960d181cd8706 0xf441c9814b0351 0x14c02e414b829a 0x7ce157855a83d7) (w 0x7f61d98329077d 0x26600380050131 0x6a2105c0410949 0x83609f81950202))) (q (q (w 0x11ea10cc46b08e9 0x121c239424b890e 0x14e029816a84b7 0xf42139c2c307a9) (w 0x8240014275869e 0x2fe0bc80be8413 0xc0a14bc2e30601 0x86420c430185c6)) (q (w 0xc1606b82248433 0xc1e10081f70285 0x882184c3a30b75 0x88205fc225017e) (w 0x244295437783fe 0x6c02443ed89e2 0x8c611882e68093 0x8fa116c22d0499))))) (q (q (q (q (w 0xd141ab423f8456 0xb9e19f834c849b 0x91a073c0e70221 0xd041af41118452) (w 0x8d61138234848f 0x11421a6c34106b9 0x25c08c43578732 0x52e102814a8233)) (q (w 0x1421aec3b7098d 0x39407a40518016 0x3d6201800281cb 0x4ea001c3fd0005) (w 0x10bc09d435f885a 0x4ee219813a87eb 0xaf212ac45d04a9 0x12241c342bd88ce))) (q (q (w 0xff62438410870f 0x1072201c46b0831 0x1264240440588d6 0xd7e24c835e8817) (w 0xa12ac49904a9 0x126c1fa40038936 0x1046245845487eb 0x103a09dc4850275)) (q (w 0x11a422b440f88d2 0x3d623480f48833 0x3a117c22f001d 0x1414007422b8456) (w 0x10b62a1800e883b 0x3a217c54d001d 0x12e400744338a8a 0x3e2a0800e888b)))) (q (q (q (w 0x972006c00d04b9 0x2c12e40098012 0x4660e781188017 0x14212ec35d0381) (w 0x3bc0f24051800a 0xd7607782f083cb 0x114607785b7033d 0x110a22ac3210aa5)) (q (w 0x684076818f031a 0x71c228418f833a 0x1522228c39b0b7e 0x162c004800b001a) (w 0x1176109841e88af 0x146a233c5b50341 0x892234c3970732 0x11ae110830702ee))) (q (q (w 0x6a2239c2330539 0x8340ca8475803a 0xf4c0a685bc841b 0x544080414d87aa) (w 0xe4c0d481ab003a 0x6aa0d4c3d507a6 0x50a106c195041a 0xffa0bfc17f02ee)) (q (w 0x42c14b40818102 0x12061e383d288f7 0x1662025c2630095 0x4240dc426387ce) (w 0x24005842e890b 0x22404044878b22 0x85409d844e8103 0x11f4173408983d2))))))) (q (q (q (q (q (q (w 0x10e209dc33f04aa 0xb9a0b7c16f06be 0x82422c4215828e 0x89c00b8255846a) (w 0x64c0e581aa844f 0x10e606a822286bf 0xa5a015c02b0605 0x12520acc15d02b2)) (q (w 0xb8c1de82ed04b6 0xd7a0aec3970742 0xa4015425b83fe 0xae1f784968053) (w 0xd7e1f183eb0b35 0xfae0e581ff0b99 0xf4a227c1cb043d 0x7fc0d6c1ad0726))) (q (q (w 0x85421b847e88b3 0xe841804215867e 0x10de00f822a8603 0x4a223fc0390939) (w 0x2c2164015802a 0xa5a216c009001a 0xf8c29d42978742 0x28c214812a8913)) (q (w 0x12940c382228257 0xfcc24444298ab2 0x3a607482f087e7 0xbc619f834305d5) (w 0xc3219fc187043d 0x1321a1c363023a 0xfa42cc404d881a 0xebc23d440d8a72)))) (q (q (q (w 0x122e16384568913 0x10e224ac3c508ad 0x99c1814439830e 0xebc171831b08f6) (w 0x16741d542678216 0x5a40a143ab8142 0xe3c1e383110616 0xc461ea83d306a6)) (q (w 0x115a1d5c0850755 0x165a141c27d0506 0xf1c1e8447b87be 0x12dc1a983d08933) (w 0x2c21b449b8286 0x1276004823e886f 0x121a200c4010849 0x50a243c591001a))) (q (q (w 0x8c224fc18102f2 0x11d40d54231868e 0x11d6130823e868f 0x3d4040810f0371) (w 0x2061d784350862 0xf3a17ac2f50539 0x127c11244a5869e 0x40225cc22103ee)) (q (w 0xc32179c01f05e6 0xbe201ac30b006a 0xcc41df44c785ca 0xc9417282f689cf) (w 0xce0198120864b 0x139a090c36b043d 0x11aa282c34f0b3e 0x1ac04e446b81c2))))) (q (q (q (q (w 0x14fc1f1854a8a13 0xc2e124830a8a3b 0xf4a29cc20307a9 0x75c0d7453b8406) (w 0x123c1de40fb81f6 0x8041e84541838e 0x15160ed81aa8a87 0xdda2a6c4050895)) (q (w 0x6da2b1c0d303b2 0x68205cc0b90a9a 0xabc29e454d8316 0x167619083bc8b2f) (w 0x167224cc34f0931 0xad429e459d874a 0x151c2cb851c8a7b 0xd941b7451d8a7a))) (q (q (w 0x165e03a825a8a7b 0x5ea2cfc3850371 0x7c07f417b82e2 0x53e17b814f0b43) (w 0xf3c1c785a585f2 0x11122dac34f034a 0x1314004800b001a 0x13161cc83bc888b)) (q (w 0xec42dbc385036d 0x16ee2318471011a 0x18e03181a70331 0xa920d3c0c30a11) (w 0x113423181b9005a 0xa960498497091a 0x16f604e802b0779 0x13f22e0c2b509ed)))) (q (q (q (w 0x10405144fd87c6 0x172e16183ce8b93 0x13da2e6c24d07a1 0x3f41aa44f7855e) (w 0x17461bc82a281fb 0x13ec27b84fd09f1 0xcec1df44f78b82 0xe961d283bc89f3)) (q (w 0x88a27dc0dd0441 0x7b42e244fd8182 0xc9614c83248b83 0x7aa2e2c3910539) (w 0xa141ba417382e6 0x80c16545d386a2 0xc0618c83008597 0xd214bc319052d))) (q (q (w 0xe5c2ce40358766 0xd761cd835c8b3b 0x2fa0aec31902b9 0xec415240bf8396) (w 0x7961cd81e4854b 0xc4a2cfc3b10b3d 0x1222187c30f0716 0xcc42da43138636)) (q (w 0x3bc1cd82ee8913 0xe4417a45b585c6 0xb241e983d5035a 0x10da17ac079040e) (w 0xdcc1b28437801a 0x8fc098812f049e 0x7c1308101049a 0x54414e81ab0286)))))) (q (q (q (q (q (w 0xe441c983c7078a 0x16e40d683d50692 0x7e1648079040e 0x16d203cc20b0975) (w 0x4be1d083190a82 0x4c61cc84670989 0x7a403080290885 0x49c0d1819f02b6)) (q (w 0x10ac20481b50372 0x42c1d7818b089a 0x5140cf415b89ee 0x10ac204815b024e) (w 0x49a0a2c10b0316 0xc6c0ac81630802 0x56e189810b075e 0x5c014806101e9))) (q (q (w 0x11c40d182ef0372 0x109c21285bf038e 0xb8c28e818b0736 0x42c18d80ef075e) (w 0x440d1401789ee 0x14740c58409028a 0x4c12f82348053 0xa423b82ef05da)) (q (w 0x10d420c80170252 0xb8c085831b0736 0xd04077818b02b6 0xe1a00bc4f70626) (w 0x8d20a2c3c30526 0x56e12f845f0822 0x5c0ad814504a9 0xbbc176825f028e)))) (q (q (q (w 0x14741cd802908ee 0x49c189834104ce 0xc6c1818129004a 0x13dc17183af0216) (w 0xa607981a2804b 0x5161da81d5077d 0x56e1a9818306e9 0x58e23884630b3d)) (q (w 0x142a0a2c33b0289 0x60e293856d0626 0xf520eac57d0859 0x89a0f4c353040a) (w 0x13dc05180a100c2 0x816190851480c3 0x6e2103c3f10b29 0x1232047c08f0322))) (q (q (w 0x646046859d02c6 0x15a2113c3df0abd 0x13d211ac2d1059e 0x8d611a84eb059a) (w 0x702126c3dd0af1 0x71c0f241c1839e 0x84c04881b284ab 0x44622d811084c3)) (q (w 0xfe20c7c4f7031d 0x13dc001426789ee 0x82627b82088007 0x3d2149c4f707fd) (w 0x13dc21a40f589ee 0xbbe27b843085a3 0xdea181c4f707e9 0x13dc0b7434189ee))))) (q (q (q (q (w 0x85627b821482df 0x202044c4f70111 0x108c073408189ee 0x97c173437b81ea) (w 0xe6c17185b505da 0xecc2c342e781de 0x24005800e870f 0x68a1d7c571001a)) (q (w 0x6409a43c381de 0xe842c340198272 0x2d21cfc131073e 0x6da0a9c15502a6) (w 0x5560c583b1011a 0x6ca0dbc10b0369 0x642042c10b010a 0xf8c2c841918216))) (q (q (w 0xf742e5858c8367 0xd141a481b30ae2 0x83c0a480168367 0xe9c0c581b7033e) (w 0x109423c84710b7e 0x3bc21381c705da 0x71200bc31b05c6 0x155a019c1c30066)) (q (w 0x100c0d34149856a 0x49e00b8126836f 0x4420e2c08d0541 0x168417b41118412) (w 0x1fc2de420985f2 0x3bc1cd8126868b 0x67a093c31b0216 0x3fa1a4c0ef0736)))) (q (q (q (w 0xb340e2401d803a 0x4341228300838b 0x5240d9858a821b 0xe140d141498b22) (w 0x9160e782248367 0x39e07383030841 0x4da162c2c50a71 0x22c04f41378206)) (q (w 0x7fc0d443018072 0x6b41a580e88743 0x4400a40e987aa 0x76406f83768023) (w 0x96c25a8527002b 0x6b61b1831481bf 0x3bc0c580eb01c9 0x134c101852281cb))) (q (q (w 0x13e0b0804e862b 0x166c290825b0a61 0x96e1e2848682c3 0x3ae07581f10339) (w 0x50a1bbc38f05ed 0x52402841438292 0x9760a4825c80a3 0x2fa0fdc14903f5)) (q (w 0x52418340bf8292 0xe9e0a484b6860f 0x532004c1490011 0x5240bf414d8292) (w 0x2e0a4800a82ff 0xc42006c1490019 0x52424d43118292 0xfc60a4849c87bf)))))))) (q (q (q (q (q (q (q (w 0x12e21fac149093d 0x52423543f98292 0x5ee0a4817a87ff 0x173a200c149086d) (w 0x76425a41498292 0x35c25744118396 0x146220cc1e7097a 0x10ca06fc57701be)) (q (w 0x1086004800d0016 0x5ea152c18b0549 0x3420e442383ee 0x5ec112441d8012) (w 0x109e11081f7084b 0xbb2216c1ff08a5 0x7d4212443185c6 0x5f40a141f58442))) (q (q (w 0x21c0d3417582ea 0x109606b84e482fb 0x10ce04380c30b79 0x108c12244358746) (w 0xa1c19e8372848b 0x1076005841c850f 0x149a211c34b05d9 0x9141104425884a)) (q (w 0xcd4081424581ae 0xb7a099c1330272 0xd3c1bb413984fe 0x4d21bbc4a5066a) (w 0x88a21bc0190206 0x2542a4444387ea 0x3740fa4097812e 0x3e607c835483eb)))) (q (q (q (w 0x4e2186c3630619 0xd4422b413985ae 0xdc216bc3d5078a 0x3dc0a1435586ca) (w 0x3de0d581af032a 0xefa0cac28903d5 0x2720d5c4610712 0x57c04441af887a)) (q (w 0x7d60e781f483d7 0xeb61d683b10a55 0x109a02ac05500b9 0x5c40a640d381a6) (w 0x114e0e7845282e3 0x39222dc4790049 0x10ac22d40e581da 0x3bc176847708de))) (q (q (w 0x14b2076c18b05c6 0x3342e442e3819a 0x8940fb817e819b 0xca0bfc0d50442) (w 0x63a019c1c30836 0x17040f2418f81d6 0xd8418741e5833a 0x39607281a28837)) (q (w 0x40a021c04302e5 0xd841b941738402 0x115c14183f50347 0x16842a183c5078e) (w 0xd3c17b82f9046e 0xdd2193c32705ca 0xfd411b840104fa 0x8de17c82f7078a))))) (q (q (q (q (w 0xbe628583210ad5 0x9d424c838f046d 0x8142c04237869e 0xdbc1a78580840b) (w 0xc1c28a83630642 0x10060fb831707ea 0x116e28d832109fd 0x145411b83210b01)) (q (w 0x15fa22fc3170abe 0xc7418d8593046e 0x324095431d862e 0xccc11b412b8082) (w 0x9160e78244846f 0x15cc2a882370ad5 0xbe017804488cf 0x157a022c1710445))) (q (q (w 0x87a0b8c581046e 0xd8c143446b839e 0x73c089843688df 0x126e1b18306886f) (w 0x106a24ec49907e9 0x9f40d1441b8492 0x115c12483108347 0x9261c483c50796)) (q (w 0xd41e5c3630285 0xd61a9838f078e 0x121a24fc24907a5 0xd4c0a144b786c2) (w 0xf1c1a183d50973 0x156a1a1c3d3071e 0xc2a275c3290656 0xd44243430b86c2)))) (q (q (q (w 0x10c618d843089ef 0xe241c585a504e9 0xc3a28dc331069e 0xc8c2634523820a) (w 0x14b620a80cc898f 0x8261e7838f0411 0x12a232c4650545 0xcac20d404b8036)) (q (w 0x23e1d8808e8837 0x10b21d2c3990749 0x76c0d5442d83ae 0x15061cc854c8357) (w 0x852185c32b0615 0xe5c0974215828e 0xa61cd8028825f 0x34a088c2290221))) (q (q (w 0x73c21340d383c2 0xd619480348453 0x10d2173c31b05cd 0xc6c076442780d6) (w 0x96077802481db 0x5a00fc2f5003d 0xe6c07640178736 0xf541e384b881db)) (q (w 0x7ee0fd82f587a6 0x10d613e836506e5 0x104a25cc019012d 0x59c08f40cf819e) (w 0x47e195841b0346 0x8320b3c1d107f1 0x119413041f983f2 0x8361d882d50122)))))) (q (q (q (q (q (w 0x3da021c2890085 0xc7c2c340f7874e 0xc2c243431f8a2a 0xc32232c389078a) (w 0x53c26345438712 0xc642c3414f85ca 0x16cc2b644c78b02 0xe9c24081428a93)) (q (w 0x154c18c8554874f 0x15361c783d28903 0x7922abc2b10aa1 0x79607785bf038e) (w 0x20c02dc05b0139 0x16fc12a40838522 0xd3c192848884ab 0xd3c0a781a4864b))) (q (q (w 0x5fc276414f8646 0x15c606480c3094e 0xaea2bec2c90a71 0x118c0d94327864e) (w 0x6ce20a84130b7e 0x5322c5c1f30ae9 0xd0a0a6c22302ee 0x88a0bbc3b70656)) (q (w 0xd0e10181fb02f2 0x28a2c6c2af0abd 0x54408141bd837a 0x122a081c1350032) (w 0xd41e941518582 0x6419782ba806b 0x70c04b819702f6 0x46c1db81cf0382)))) (q (q (q (w 0xa3c1e082bc812f 0x7c4168411b85a6 0xa441bd419783de 0x2b603880ac8387) (w 0x58c15182110385 0x14741d884630b76 0xe6c1e141c3811a 0xde414880e4857b)) (q (w 0x1474166820f0546 0x62c1d881b90212 0x118c0aa859901cb 0x105420985bf08e2) (w 0x1542084c589011a 0x3411542d1856a 0x8ae11e823b0016 0xfc4006822f0539))) (q (q (w 0x122117c00b0012 0x80c05a8153029a 0x37416283d30b8a 0x112024c2c90406) (w 0xb0c15784d50406 0xaec11c800e808b 0x80c164829d015a 0x30402284d709da)) (q (w 0xb414680a1038a 0xdec01082a50046 0xfbc28e829f0246 0x6e422e848d08c6) (w 0x8440c5808d0752 0x8624b844d02aa 0x58c0e1802d0389 0x8e166808d08c6))))) (q (q (q (q (w 0xc12016c20309f5 0x14e2022c1f707ea 0xd61648203006a 0xf3c14e83530095) (w 0x9dc16c83c5052a 0x61c16f805f00ba 0xdc03c828b01c2 0x41c0da404b8586)) (q (w 0x24c242405d8422 0x3bc0e6834880bf 0x12941e7856b0696 0x114403284728127) (w 0x3bc17640ad83ca 0x3761a5834f0ad6 0x3861e983c70885 0x65c034806f01e9))) (q (q (w 0x2c42df82bc80d3 0x62c20f80b9088e 0x10d40a840b18122 0x8dc100820881eb) (w 0xfd418380f5069e 0x3d6199823703ee 0xc1c1e6821d06a9 0x54e1318592820f)) (q (w 0x54e0a983e3040d 0x58a044c1f10111 0x33c04e41c38216 0x33e046818b0216) (w 0x5540dc81f103d5 0x104c2df84710a82 0x2340c5809d082a 0x920e2c06b0746)))) (q (q (q (w 0xfec12582bd00de 0x62c22384490b7e 0x27421e8540804b 0x576077815c839b) (w 0x87a0f5c0f50afd 0x682103c18503c2 0x104c2df84630ba2 0x32c035809d082a)) (q (w 0x2f210ec18b011a 0xd9402b837104da 0x16205ec151079a 0xec023827b009e) (w 0x65c0408341081e 0x8440878243051e 0x58c1fe82a10546 0x105c23884630b76))) (q (q (w 0x7bc041809d0826 0x12a410e806b03e2 0x30406880d509ba 0x62c16685890a8e) (w 0x1324111808d016e 0x68201dc0d3030a 0x118c151838506f2 0x11e20a84130b7e)) (q (w 0x13e043806b034e 0x544083827d0ab5 0x156c15e81ea80b3 0x104c2df8463070a) (w 0x144c03581a7082a 0x43e26480870336 0xfe405e81bf02d5 0x54402c805706ca))))))) (q (q (q (q (q (q (w 0x1660fb83f5060e 0x652023c0470139 0x33405184a9006e 0x15fc18d81e5082a) (w 0x2f6289819b01ea 0xc6c0f2852d0951 0x3d405e857f01aa 0x1ac06580590ab6)) (q (w 0x80c26e819b0992 0x144c18381f707ea 0x6340ac821480b3 0x3bc12a82bd0256) (w 0x156c07a831d0afe 0x11e423682dd04f6 0x105420983ef0b7e 0xd9c0cd83c9019a))) (q (q (w 0x32c03582bf0a26 0x14b205ec2c909ba 0x874297412b83ca 0xa7c06980970992) (w 0x100c066415985b6 0x67402984410952 0x15fc29780ef023a 0x1324193821d00d6)) (q (w 0xd8c0cd82db053e 0x6ca029c1590a26 0x15fc0be839b01de 0x1324193808700d6) (w 0x476289819b053e 0xc181806f01d5 0xf6c0b2834d0906 0xa8c13480270702)))) (q (q (q (w 0x101c25080bb0542 0x29c05485bf080a 0x2e4223844b089a 0x62c1098091083e) (w 0x410880e6804f 0x104c01185bb02c6 0x32c0f881ef013a 0xb342c4815900d6)) (q (w 0x14bc046812305fe 0x132414f82db012e 0x344070400181a6 0x42404e406f8592) (w 0x4940d14097811a 0x5dc0e48151020a 0xe142ad84eb00fe 0x118c1fd82bd0312))) (q (q (w 0x105420984170b7e 0x10e42548041019a 0x3bc04b852f076e 0xc9c03580cb0afe) (w 0x66c16d829f0992 0x25e289806f09ba 0x21c053c06b008d 0x2e618c81708153)) (q (w 0x109c073c2070995 0x2e605c84f50732 0x40a075c0910385 0x5240f0836f069e) (w 0x12dc21f4109865a 0xafc16082c705ba 0xf4c1c483108247 0x11b41be82410246))))) (q (q (q (q (w 0x5f420983ef08c6 0xcb40c280e7018a 0x153408b854281cf 0x137c16481fb07a6) (w 0x62073c32d01ce 0x2542de842f062e 0x46408985c300fe 0x32c0e28531039e)) (q (w 0x80c18384df00d6 0x2dc2c78399042e 0x714235853080ff 0x1fc03784df0196) (w 0x85c06981850996 0x63a03fc0b70b1e 0x1ac2de806b0116 0xe641de84970812))) (q (q (w 0x33421c84aa8117 0xfcc206409580d6 0x5540db844a816f 0x32c06740cd8122) (w 0xadc2af40cf80d6 0x80c06d814c8233 0xb8c26f84ab0592 0x464265808702fa)) (q (w 0xc7c1de849707de 0x36e27a83990a2a 0x7ec1e9843504b5 0x48e16482030596) (w 0x137c05c81ed0151 0xaec063833d0246 0x36c0c281190996 0xb6c14f823509ea)))) (q (q (q (w 0x22a05cc5870612 0xc1c26f81570196 0x152c2c781ed0406 0x1bc04a84de8117) (w 0xfbc08c84cb0116 0x145418f83bd092e 0x54c18480b900fe 0x46205cc3e30732)) (q (w 0x100404540db87c6 0x5e4091408b8a2a 0x109c26f82c903f6 0xaec195808b08be) (w 0xb6c14f80db0996 0x2e41cc81530612 0x132a06dc3e309ea 0xd8c06281090152))) (q (q (w 0x8040fb830709be 0x61407381ed0406 0xa7c11a84f501b6 0xf8c0a983090336) (w 0xac04a40a98172 0x1bc22f84df077a 0x145408c84cb0116 0xf8c05c80a900fe)) (q (w 0xae0a983090732 0xfbc128816d0139 0x10c422b8477086a 0xe6c0778391078a) (w 0x15fc1e9834b02f2 0x80c165853903f6 0x31c26e80f50592 0x132408782bb010e)))))) (q (q (q (q (q (w 0xb6c14f85130b52 0x107a03fc2cd0336 0x22e10980910b8e 0x7b410180a709b9) (w 0x13cc26480c7010e 0xf4c21a8494812b 0x137416482cb03f6 0x114c2978213019a)) (q (w 0x132415d833d012a 0xa7c03f81850b52 0x1fe27982cd05b6 0x59c0e880a504b9) (w 0x42428980270a5e 0x13741fa8363018a 0x80c10081f7060e 0x16242a383670336))) (q (q (w 0x9a054c585059a 0x11d2013c2cd018a 0x69414e80b50036 0xb2429c807301b2) (w 0xa8c146802709ba 0x24420f844b080e 0x16242a383670426 0x60412e401b859a)) (q (w 0x59c0e880a5043e 0xadc2c2801b0a5e 0x6e279807f0152 0x2a400d82070a25) (w 0xc242cc807f09e6 0xb2c24f85388037 0x1ce19582c90406 0xf541e983510491)))) (q (q (q (w 0x61404a81a302a2 0xcac03984dd023a 0x1fc2c2801b0576 0xc2416d829f09e6) (w 0x70200dc599059a 0x44c19e81cf0972 0x8742c2852f00b2 0xc1c26e83f500a6)) (q (w 0x13240f6820303ee 0x12a405e812a80a7 0x25c2c2831b0872 0x137403582cd0a26) (w 0x14ba02cc4c900de 0x42c2803b08a6 0x8dc26e857f00b2 0x16a415d805300de))) (q (q (w 0xac2cc82cd0036 0xb6c14f830902a6 0x93c1b94001816e 0x1674075848c8037) (w 0x6140eb821e8057 0xae01581708077 0x15341d383890359 0x14e0ff846103d2)) (q (w 0x7fc015803b0a29 0x121c20d855e8057 0x90402982c1058e 0x118c0b182a1020a) (w 0x166290859d091a 0x12641b780fd0795 0xd3c1728323093a 0x10b428a80590b02))))) (q (q (q (q (w 0x7fc048802b0b0e 0xcfc071402b8a42 0x72c05f859700b3 0x7c0ff802b0a62) (w 0x14840a9823509ea 0xf8c00082db053e 0x113423185b68057 0xe8c1de8497091a)) (q (w 0xae01580b680e7 0xadc265808d05c5 0x167424b83ef0abe 0xec21c85150956) (w 0x7fc0b8852103fe 0x1274080407f8a42 0x113c03d80958296 0x14c40b081cb07d6))) (q (q (w 0x54c0ff842d00fe 0xf8c00083c90a42 0x6a015c0b70056 0x6e14e82bb067a) (w 0x2ec1ad83590099 0x101425083db0006 0xa4401f80390082 0xeac225844d0702)) (q (w 0x84c0858085041a 0x16405f4003810e 0xc01cc52f0396 0x7fc279801f0a8e) (w 0xe9a01fc4c90a26 0xdcc0ad815106c6 0x156c27582890346 0x104c17184a9030e)))) (q (q (q (w 0x21c16782130b76 0x132401f85850072 0xb3c16d85130b4e 0x7c26e84f3018a) (w 0xb5c230403983fe 0xe201fc1ff02a2 0x2dc2cc81ff0076 0xac28f830902a6)) (q (w 0x61c02a40398002 0x284254803701aa 0x156c209828305c6 0x964046810b02c6) (w 0x113c1a380948077 0x10b40e583eb0326 0xafc029404d83fe 0x58c236810505ba))) (q (q (w 0x1e4050841307de 0x9e413e828104d6 0x13ac1b94053811a 0x904291816280ab) (w 0xf44153841306d6 0x12a41e3804105c6 0x14c02a818707ea 0x23401d858506c2)) (q (w 0x1324065804d0a5e 0xfc16685130ac6 0x2dc2cc842d03fe 0x7c26e803902a6) (w 0x6000802b0a3e 0x11d2015c43b0691 0x18c0cc829d000e 0x133c10e84b08073))))))))) (q (q (q (q (q (q (q (q (w 0x133410e84ae8077 0x136c10e84c0807f 0x135410e84ba80a7 0x21c06380a680ab) (w 0x15427284b509a6 0xdfc0594055875a 0xaa023c047013a 0x42c04684d902c6)) (q (w 0xae0c5803b043a 0x136c2c180270a1d 0x1661ce838709e2 0x982031c12107a1) (w 0x12b425f8079804a 0xfc015810b0996 0x7b410180530076 0x332015c29f046a))) (q (q (w 0x4415e40538426 0x10c423b842b0812 0xe6c18d80ef01da 0x154c008c10b0316) (w 0xd2c02c82b50a0e 0xac1e983d10592 0xecc1ce838906ce 0x1ac02340598a3a)) (q (w 0x69a023c1ed062a 0xd2c26984310432 0x11c1e983d10592 0x21c063839b01de) (w 0x12d4294852b0a02 0xed41d9805909ca 0xa7c11a82170712 0x90424d830e808f)))) (q (q (q (w 0x118c0b182a1020a 0x15ec01340598122 0xd242c0807b89b2 0xbfc19480590876) (w 0x80c015803b007e 0xa7c11a836703da 0xae28e818b0762 0x138426780530961)) (q (w 0x1e4256403f8a2a 0x16608584cb095e 0x1334001c0c70005 0xa7c11a80cf09be) (w 0x12fa03cc51d0762 0x12b202cc07900b2 0x130c26584af004e 0xaf2013c51d0762))) (q (q (w 0x1e603581a7087a 0x13a4046818b09aa 0x160403d84ee80ff 0x16415a802700fe) (w 0x9e28e83b1007e 0x7ec28383390869 0xc25f403f883a 0x8d4008858109de)) (q (w 0xe28e83b1053e 0x11fc033806d0221 0x9942dd8413013a 0x10840458213018e) (w 0x161c27884c107da 0xf141fa803f0006 0x14e41e9834b078e 0x9c16480350596))))) (q (q (q (q (w 0x8d41b381b10056 0xad42834003853e 0x1e42318384804f 0xae0be80870826) (w 0xae01582b509a9 0x8d401582b509d1 0xad42a9402b853e 0x9c2d5802b007f)) (q (w 0x14940e980328057 0x80c1e98393056a 0xc01582c9006a 0xe3c13a4003808e) (w 0xa6402a82f703da 0xb2415a81d3064a 0xd3c198851b09ce 0xa7c11a80030912))) (q (q (w 0x20401140038572 0x58c2dd802902be 0x105420985bf08e2 0x7bc0468083013a) (w 0xec03580cb03e2 0x1444267850d0962 0xec414f85150376 0xa4a011c51d0316)) (q (w 0x83c177816f007a 0x23c02f805d028e 0x9400881b50252 0x42c00b81270636) (w 0x3bc28e818b0762 0x5e1dd85ac8023 0x1ac06581af0579 0x16ea012c2b509aa)))) (q (q (q (w 0x16fc238846301ca 0x32c04e84150826 0x15ec26c82cd00d6 0x5c04680250b02) (w 0xd0a011c18b0046 0x8c012c2c901a2 0xa615a85248047 0x82c051402b876a)) (q (w 0x74c220817f0806 0xad40f68029033a 0xca014c0cb00d6 0x74c1df80630726) (w 0x3bc17f80290a4a 0xac15a84d5056a 0x8c00b803f004e 0x74c0fe8554804f))) (q (q (w 0x8c01382b50a4a 0x9bc0044023804a 0x86c07f837506de 0xbf41c782750402) (w 0xb04163829905ee 0xd3c198851b09ce 0x8c00140258912 0x428180250572)) (q (w 0x8e1f485328007 0x9600082b50abd 0x4011c2b50046 0x5cc1e840038006) (w 0x6608181350032 0x1352013c2c90a75 0x2340b184130a12 0x157c16680170a4a)))))) (q (q (q (q (q (w 0xe2401382b5028a 0x894060810509f2 0x61400c818503c6 0x78c27c83890676) (w 0x141414c82f6802f 0xe2c00b8019869e 0x145c0f1833b09f2 0x40018023056a)) (q (w 0xddc1e2822a8007 0xad42ac4017894a 0x401283e70047 0xfd410f40038006) (w 0x7fc0ed81f90053 0x139c1c580188057 0x168c0ed802b0662 0x941f483e70046))) (q (q (w 0x151200cc0030002 0x8e0ff81ab0536 0x8c2af83e90b45 0xad419d84f9071a) (w 0x400c800303be 0xf1c0bd821e8047 0xae0ff81df08c2 0x3ec19b829b0355)) (q (w 0x4f41c985cc806b 0xb1c14d80f70a8a 0xd40ff81df0056 0xfa41f3853703fe) (w 0xc00c8023004a 0x5742b640018002 0x14642ba850b0ad6 0x1ac02484de8007)))) (q (q (q (w 0x132c24781e500ca 0x11a416182b3077a 0x14542bc8581040a 0x6618485990a42) (w 0x8e26f842709e9 0xfbc2048301031d 0x132c262806b092e 0xc1c18f82b302ae)) (q (w 0xb0c139814f03da 0x163c2bc84df0732 0x1664290854b0a2a 0x641a7857d0612) (w 0xe4404940198002 0x71c24b8409015a 0x8cc1ae4025891e 0xae1c8834b053a))) (q (q (w 0x940f683d307aa 0x123c0e381e500ca 0xea40008025877a 0x74425e40358732) (w 0x6740c5806b0a4e 0x18425e403b833e 0x99c0e880af0026 0x11f4293811b0156)) (q (w 0x434008825f0276 0x15b4001812f05ce 0x12442b7853f042e 0x11e424781c707de) (w 0x102401d81f1091a 0xea417c83bd092e 0xe64285856b01de 0x1a2008c5190aea))))) (q (q (q (q (w 0x62c02e835700be 0x3741b640138752 0xc2c13e832b05c2 0x149c0e883b70576) (w 0xec00883610026 0x123c2268409038e 0xa7c1e483bd092e 0x15bc29f83a906ce)) (q (w 0x3bc2ba839905f2 0x99428585190ad6 0xb0416384d7075e 0xbe401a82bf0592) (w 0x14642ba850b0ad6 0x141a008c0190002 0x108c1e74013855e 0x2b41a483910706))) (q (q (w 0xd607781c70586 0x7b4139802b07a5 0xb0c0f28065006a 0x10242a9802b838e) (w 0x11541de8497091e 0xabc2ad82af08d2 0x641d480110026 0xd615785168027)) (q (w 0x1172008c0110026 0x892009c19f0b62 0x4a01dc1f707ea 0xea401240138316) (w 0x417c856b0a16 0xf613e8550804b 0x4a01dc03b020e 0xea429382130162)))) (q (q (q (w 0xc2a009c2d501de 0x37400182e1076e 0x146417c850b0696 0xca001c57508d2) (w 0xe241c783930616 0x4c2a8800307a2 0x11a411080c103ce 0x1464285856b0aea)) (q (w 0xea41de848f038e 0xe2ba846905f2 0x125c0bf83ef0379 0x1ac21383bd09da) (w 0x8840608003097a 0xb1c26b83af0076 0x11a401282c90582 0x14642ba850b05f2))) (q (q (w 0x4400c83a90002 0x4e16a804e8007 0x7dc1fa830509c2 0xa2012c3a903da) (w 0x94014c3d3078e 0xb0c258802d099e 0x102401540258566 0xc841de8497091e)) (q (w 0x13c26c402b8752 0xac25f84ef05aa 0xacc1d483f5060a 0xa40fb820303da) (w 0x942c582c308d2 0x194157804a804b 0x21c06185bd0142 0xfbc268829f09c6))))))) (q (q (q (q (q (q (w 0xacc25983bd092e 0x11411040298752 0x11a4016802901ae 0x9428f84ff08b6) (w 0x6400080110006 0x82419985508007 0xdc2008c201069e 0xb1c1d78365007a)) (q (w 0xc1c008c0110582 0xd9c233834f0436 0xfd4008401985d2 0x461a781f7060e) (w 0x64008849d043d 0xbec00e829c8023 0xc1c1fa83548033 0x64115827f03ee))) (q (q (w 0x8041c78391078a 0x441618273079e 0xe0008003069e 0x4629a83e50af1) (w 0x6600180010aea 0xabc2c683e50a65 0xabc012c55b003b 0x642001c0030032)) (q (w 0x142c2b6818307ae 0xc2c15d40198a4e 0xef424684790032 0x7641a883af097a) (w 0xf541c483c50396 0xa7c23081a90a9a 0x15ac1cb82f90746 0x15e41f2853503fe)))) (q (q (q (w 0xa600180010aea 0x244015c21300e5 0x37c276802d85aa 0xf2404d80750ac6) (w 0x15ac1cb82f90336 0x72c1a381008067 0xee0ff819307d6 0x3242768439094d)) (q (w 0x61c028403d8186 0x1544253827d023e 0xf405080370082 0xec2938019011a) (w 0x7fc00f84d70a16 0x11e424b83ef075e 0xcc25e83bd091a 0x15ac1cb83e50a6a))) (q (q (w 0xde1d1800105f2 0x13400c830b0aa1 0x4fc1ef8389071e 0x123423c8037027a) (w 0xebc01984bd077a 0xe8c01482c1058e 0x14d42b5839705f2 0x15d4001857907ca)) (q (w 0x7fc23340198002 0x6400882e906ce 0x6600180010aea 0xc4c2c384650abd) (w 0xef4123848d08f2 0x128c13281570816 0x14c424383a7072e 0x14542c0820507ee))))) (q (q (q (q (w 0x85c1b380010792 0x7fc2a681e90076 0xaa014c461078a 0x35c09c402b85aa) (w 0xc5c01584e10067 0xe5c13f836506e6 0x14041d383f5011a 0x7a40ee850d083a)) (q (w 0xf141e383a1042e 0x106409c402b88c2 0x11140168037895e 0xf1400a83a10822) (w 0xac190839708c2 0xec0ff827306a2 0x38201fc2c303d2 0x24006849301ae))) (q (q (w 0xbcc14e400b8016 0x116230839108b2 0x27c06080410851 0x3a2020c08d013a) (w 0x11841c881ff08e6 0xd9c1578040808f 0x1061de849707de 0x134c219842501c1)) (q (w 0x71c02380650082 0xc8401f83bd091e 0xac184801f072e 0xec0ff827306a2) (w 0x16a01fc2c303d2 0x13ba023c2d50186 0x1041bc80470066 0xdcc18b804500ca)))) (q (q (q (w 0xfd4046827f06ca 0x12fc29481d5074e 0xa4015803f09b2 0xec00a801f0002) (w 0xf141e3830903d2 0x9cc1a882c308c2 0x162c00c800303fe 0xabc29940158002)) (q (w 0x642c6801907ca 0x5600c81f3002a 0x540d281ff0039 0x156c00c82c30006) (w 0xbd2001c019055e 0x8e409b4015860e 0xaec129825102d2 0x6609e829d0036))) (q (q (w 0x149a009c3a30025 0x44c2a4839f0316 0x13b402b816b022e 0x1ac1d783650026) (w 0xf3c26b81ed06a2 0xe4414a802707a6 0x61414f85790032 0x16bc25e8519002a)) (q (w 0x10c25340138aea 0x73406080c90aa2 0xc5c21a85508033 0xd441e285bd075e) (w 0x7b41ea83d3007a 0x23402984ed0032 0x540c283970746 0x170c18b83448033)))))) (q (q (q (q (q (w 0x149c0e784370ae2 0x6142b583970032 0x14642bc8015027a 0xc342a440198746) (w 0x149c0168115062e 0x114c2768389001e 0x9c03b80710a9a 0x6426b820300de)) (q (w 0x12f400980650af2 0x15d42b583970b5e 0x41a007c42d002a 0x44c103816b04e2) (w 0x4e1b281850452 0x1524009802d0a4d 0x5041b281090af2 0x6142b58397027a))) (q (q (w 0x13b416382c1075e 0x68c2a8401381a6 0x81a00cc3170a92 0x552009c013060e) (w 0x15b4293829707b2 0x5ac08281170226 0x15e40c2836500ae 0x23427e85bc8037)) (q (w 0x11ac293401d8746 0x11e400d8307003a 0x125c24684ed089a 0x12f403584c5084e) (w 0xe5c1d185190026 0x6416484d70ad6 0x61416382c1075e 0xc007842d0002)))) (q (q (q (w 0x15d400880010aea 0xb1c1d7400f8002 0x50a009c0170582 0xf1c07c81750a7a) (w 0x6619a834f071e 0x440c2853d060d 0xcd4009801904ea 0x42ba800f069e)) (q (w 0x1ac098400f8006 0x9c1e984df03da 0x109c044839e8023 0x174c26f832d00d6) (w 0x441e284870596 0xef424b844d02aa 0xe8c0c282170586 0x62c15984cb0b1e))) (q (q (w 0x131c237855e8023 0x9140fa80228027 0x540ab80110a62 0x4615984cb0586) (w 0x118413983c509ed 0x4c008852103fe 0x540c28581072e 0xa1c2af40118586)) (q (w 0x540c2801106ca 0x45c18740118586 0x8b41ca83b9065a 0x1c00282e10332) (w 0xa74119823f05d6 0xd2c0f681a100ca 0xf1414a83cf07a6 0x160a082c304ae))))) (q (q (q (q (w 0x34005820300f9 0xacc161822f0012 0xd441428370800f 0x6141438005000e) (w 0x40c1578038800b 0xa541e7839506d2 0x1a004c2c3078a 0x2040104007855e)) (q (w 0x554033806b041e 0xa7411982f10976 0x67c03280f301e2 0xcf40f683910342) (w 0xd442e98273079e 0x8c41dc8009000e 0x71c002836302d2 0x125c247844d0812))) (q (q (w 0xa7c016818b074a 0x55c0a082b3030a 0x147423482c3002a 0x1ac2a040058362) (w 0xd0c07084d903da 0x12fc277840901ae 0xb41d28005092e 0x11a416182b3006a)) (q (w 0x1e1578524800b 0xcf404c802f0265 0xffc21b81130b86 0x4f40c281cf048a) (w 0x2400280068013 0xa7c15982c3002a 0x8b4018816a800b 0x12041b18117061e)))) (q (q (q (w 0xa7c1578317030a 0x441618015000a 0xc2168003001e 0x5ac02b84e8800b) (w 0x23422681b9020a 0xe940c58037092e 0xacc0008035005a 0xdcc18b82870746)) (q (w 0x541b2818504fe 0x11a400485250586 0xd941438011053e 0xacc0c282c3002a) (w 0x3c0018005085a 0x3a002c00f03e6 0x3c1578005004a 0x129400c8016800b))) (q (q (w 0xc00782c3000a 0x15cc1f085788007 0x1600180010aea 0x1562003c3e10b19) (w 0x140018007055e 0xc0f980048007 0xc00082d08007 0x153a000c0030562)) (q (w 0xe1548001055e 0x159a002c00108f5 0xf8c1ee85610006 0xad411340078ad2) (w 0x1574000812c8013 0xad42ab82b50012 0x15741ee855e8013 0x1542001c2af0006)))))))) (q (w 0xe001855f07c6 0x15da000c001000d 0x4157835f049a 0x142cc40018556) (w 0xabc2ba40058aca 0x60008002800f 0x1415682ab0ab5 0x4004855b000e))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2427168 : (runProg 5 (evenMask 217) (s2427168,get4 s2427168 0) p2427168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h64 h81 h95 h106 h108 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2427168 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1541,Z3322,(R u1 Z3 1)⟩,⟨Z515,Z2047,Z3818,Z515⟩,⟨(R Z932 u81 81),Z2616,Z4018,(R Z932 u81 81)⟩,⟨Z1223,(R u57 Z2924 57),(R Z4147 u127 127),Z1223⟩⟩,⟨⟨Z88,(R (R Z1655 u95 95) u128 128),Z3500,Z88⟩,⟨(R (R Z590 u28 28) u44 44),(R Z2192 u44 44),Z3886,(R (R Z590 u28 28) u44 44)⟩,⟨(R Z985 u81 81),Z2662,(R Z4049 u127 127),(R Z985 u81 81)⟩,⟨(R Z1311 u28 28),(R u57 Z3001 57),(R Z1311 u28 28),(R Z1311 u28 28)⟩⟩,⟨⟨Z158,Z1765,Z3569,Z158⟩,⟨Z777,(R u106 Z2361 106),Z3933,Z777⟩,⟨(R u85 Z1066 85),(R u37 (R u21 Z2716 21) 37),Z4086,(R u85 Z1066 85)⟩,⟨(R Z1388 u95 95),(R u57 Z3117 57),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1937 101),Z3668,(R u1 Z408 1)⟩,⟨Z823,Z2488,Z3963,Z823⟩,⟨(R u21 Z1143 21),Z2838,Z4124,(R u21 Z1143 21)⟩,⟨Z1437,(R u64 Z3269 64),Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1546,Z3339,(R u65 Z23 65)⟩,⟨Z520,Z2056,Z3841,Z520⟩,⟨Z944,Z2639,Z4024,Z944⟩,⟨Z1235,(R u121 Z2935 121),Z4156,Z1235⟩⟩,⟨⟨(R u1 Z102 1),(R u37 (R u1 Z1672 1) 37),Z3512,(R u1 Z102 1)⟩,⟨Z621,(R u108 (R u106 Z2250 106) 108),Z3915,Z621⟩,⟨(R Z1013 u28 28),Z2678,Z4057,(R Z1013 u28 28)⟩,⟨(R Z1336 u122 122),(R u57 Z3011 57),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨(R Z296 u69 69),Z1797,Z3577,(R Z296 u69 69)⟩,⟨Z788,(R u106 Z2374 106),Z3937,Z788⟩,⟨(R u21 Z1085 21),(R u101 (R u85 Z2746 85) 101),Z4098,(R u21 Z1085 21)⟩,⟨(R Z1393 u95 95),Z3158,(R Z1393 u95 95),(R Z1393 u95 95)⟩⟩,⟨⟨Z465,(R u37 Z1971 37),Z3756,Z465⟩,⟨Z883,Z2541,(R Z3969 u36 36),Z883⟩,⟨(R u85 Z1168 85),Z2886,(R Z4132 u127 127),(R u85 Z1168 85)⟩,⟨(R u21 Z1449 21),(R u64 Z3274 64),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1571,Z3395,(R u1 Z37 1)⟩,⟨Z531,(R u57 Z2080 57),Z3860,Z531⟩,⟨Z959,Z2644,Z4028,Z959⟩,⟨(R u57 Z1251 57),(R u121 Z2940 121),(R Z4161 u127 127),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z127 65),(R u101 (R u65 Z1704 65) 101),Z3521,(R u65 Z127 65)⟩,⟨Z677,(R u108 (R u106 Z2261 106) 108),Z3922,Z677⟩,⟨Z1030,Z2684,(R Z4064 u127 127),Z1030⟩,⟨Z1341,(R u57 Z3015 57),Z1341,Z1341⟩⟩,⟨⟨Z333,(R u108 Z1858 108),Z3615,Z333⟩,⟨Z806,Z2392,Z3944,Z806⟩,⟨(R u85 Z1109 85),Z2793,(R Z4105 u36 36),(R u85 Z1109 85)⟩,⟨Z1426,(R (R Z3206 u122 122) u128 128),Z1426,Z1426⟩⟩,⟨⟨(R u106 Z492 106),(R u101 Z1988 101),Z3776,(R u106 Z492 106)⟩,⟨Z901,Z2567,Z3974,Z901⟩,⟨Z1213,(R Z2909 u128 128),Z4136,Z1213⟩,⟨Z1517,(R u64 Z3281 64),Z1517,Z1517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1627 u28 28),Z3437,(R u65 Z64 65)⟩,⟨Z560,(R u108 (R u106 Z2154 106) 108),Z3866,Z560⟩,⟨Z970,Z2649,Z4041,Z970⟩,⟨(R Z1282 u81 81),(R u57 Z2950 57),(R Z4166 u127 127),(R Z1282 u81 81)⟩⟩,⟨⟨Z149,(R u106 Z1753 106),Z3545,Z149⟩,⟨Z747,(R u108 (R u106 Z2265 106) 108),Z3927,Z747⟩,⟨Z1040,Z2690,Z4076,Z1040⟩,⟨(R Z1365 u28 28),(R Z3050 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨Z375,(R u101 Z1895 101),Z3641,Z375⟩,⟨Z815,(R Z2434 u127 127),Z3953,Z815⟩,⟨(R u21 Z1130 21),Z2823,(R Z4110 u36 36),(R u21 Z1130 21)⟩,⟨Z1432,(R u64 Z3220 64),Z1432,Z1432⟩⟩,⟨⟨(R u106 Z504 106),Z2011,Z3784,(R u106 Z504 106)⟩,⟨Z922,(R Z2589 u122 122),Z3999,Z922⟩,⟨Z1217,(R u57 Z2917 57),(R Z4140 u127 127),Z1217⟩,⟨Z1533,Z3317,Z1533,Z1533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1542,Z3325,(R (R u1 Z18 1) u5 5)⟩,⟨Z516,Z2049,Z3820,Z516⟩,⟨(R Z934 u81 81),Z2618,Z4019,(R Z934 u81 81)⟩,⟨Z1224,(R u57 Z2927 57),Z4148,Z1224⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1656 u95 95) u128 128),Z3505,(R u1 Z91 1)⟩,⟨(R (R Z591 u28 28) u44 44),(R Z2193 u44 44),Z3887,(R (R Z591 u28 28) u44 44)⟩,⟨Z989,Z2674,Z4050,Z989⟩,⟨(R Z1312 u28 28),(R u57 Z3002 57),(R Z1312 u28 28),(R Z1312 u28 28)⟩⟩,⟨⟨Z186,Z1782,Z3570,Z186⟩,⟨Z778,(R u106 Z2367 106),Z3934,Z778⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 (R u21 Z2719 21) 37),Z4088,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩,⟨(R Z1389 u95 95),(R u57 Z3124 57),(R Z1389 u95 95),(R Z1389 u95 95)⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1938 101),Z3716,(R u65 Z440 65)⟩,⟨Z825,(R u57 Z2490 57),Z3964,Z825⟩,⟨(R u21 Z1144 21),Z2839,Z4129,(R u21 Z1144 21)⟩,⟨Z1438,(R u64 Z3270 64),Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1547,Z3341,(R u65 Z27 65)⟩,⟨Z521,Z2057,Z3854,Z521⟩,⟨Z945,Z2641,Z4025,Z945⟩,⟨(R u57 Z1239 57),(R u121 Z2936 121),Z4157,(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z103 1),(R u101 (R u65 Z1692 65) 101),Z3515,(R u1 Z103 1)⟩,⟨Z625,(R u108 (R u106 Z2251 106) 108),(R Z3917 u127 127),Z625⟩,⟨(R Z1015 u28 28),Z2679,Z4058,(R Z1015 u28 28)⟩,⟨(R Z1337 u122 122),(R u57 Z3012 57),(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R Z298 u69 69),Z1808,Z3578,(R Z298 u69 69)⟩,⟨Z790,Z2375,(R Z3939 u127 127),Z790⟩,⟨(R u85 Z1103 85),Z2753,(R Z4101 u127 127),(R u85 Z1103 85)⟩,⟨Z1421,Z3192,Z1421,Z1421⟩⟩,⟨⟨Z471,(R u101 Z1985 101),Z3763,Z471⟩,⟨Z894,Z2562,Z3971,Z894⟩,⟨(R Z1180 u95 95),Z2898,Z4133,(R Z1180 u95 95)⟩,⟨(R u85 Z1481 85),(R u64 Z3276 64),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1572,Z3432,(R u1 Z39 1)⟩,⟨Z532,(R u57 Z2083 57),Z3861,Z532⟩,⟨Z967,Z2645,Z4031,Z967⟩,⟨(R u121 Z1265 121),(R u121 Z2941 121),Z4162,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z128 65),Z1712,Z3522,(R u65 Z128 65)⟩,⟨Z720,(R u108 (R u106 Z2262 106) 108),Z3923,Z720⟩,⟨Z1036,Z2685,(R Z4067 u36 36),Z1036⟩,⟨(R Z1362 u28 28),(R u121 Z3027 121),(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨Z334,(R u108 Z1859 108),Z3616,Z334⟩,⟨Z809,Z2394,Z3945,Z809⟩,⟨(R u85 Z1111 85),Z2794,(R Z4106 u36 36),(R u85 Z1111 85)⟩,⟨Z1427,(R (R Z3207 u122 122) u128 128),Z1427,Z1427⟩⟩,⟨⟨(R u106 Z498 106),(R u101 Z1995 101),Z3780,(R u106 Z498 106)⟩,⟨Z903,Z2583,Z3978,Z903⟩,⟨Z1214,(R Z2910 u128 128),Z4137,Z1214⟩,⟨Z1527,(R u64 Z3283 64),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1643,Z3439,(R u65 Z68 65)⟩,⟨Z565,(R u108 (R u106 Z2156 106) 108),Z3868,Z565⟩,⟨Z971,Z2651,Z4042,Z971⟩,⟨Z1288,(R u57 Z2955 57),(R Z4167 u127 127),Z1288⟩⟩,⟨⟨Z152,(R u106 Z1755 106),Z3563,Z152⟩,⟨Z749,(R u108 Z2274 108),(R Z3928 u36 36),Z749⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2691,(R Z4078 u127 127),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1366 u28 28),Z3052,(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨Z402,(R u101 Z1896 101),Z3651,Z402⟩,⟨Z817,Z2435,Z3954,Z817⟩,⟨(R u21 Z1131 21),Z2824,(R Z4111 u36 36),(R u21 Z1131 21)⟩,⟨Z1433,Z3237,Z1433,Z1433⟩⟩,⟨⟨(R u106 Z505 106),Z2026,Z3789,(R u106 Z505 106)⟩,⟨Z924,(R Z2592 u122 122),Z4011,Z924⟩,⟨Z1219,(R u57 Z2918 57),Z4142,Z1219⟩,⟨Z1536,Z3318,Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1544,Z3327,(R u65 Z19 65)⟩,⟨Z518,Z2051,Z3823,Z518⟩,⟨Z936,Z2630,Z4021,Z936⟩,⟨Z1226,(R u57 Z2928 57),Z4151,Z1226⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1657 u95 95) u128 128),Z3508,(R u1 Z92 1)⟩,⟨(R u108 Z598 108),(R Z2194 u44 44),(R Z3906 u36 36),(R u108 Z598 108)⟩,⟨(R Z1010 u28 28),Z2675,(R Z4053 u36 36),(R Z1010 u28 28)⟩,⟨(R Z1314 u28 28),(R u57 Z3003 57),(R Z1314 u28 28),(R Z1314 u28 28)⟩⟩,⟨⟨Z189,Z1785,Z3572,Z189⟩,⟨Z781,Z2371,Z3935,Z781⟩,⟨(R u21 Z1078 21),(R u101 (R u85 Z2736 85) 101),Z4090,(R u21 Z1078 21)⟩,⟨(R Z1390 u95 95),(R u121 Z3137 121),(R Z1390 u95 95),(R Z1390 u95 95)⟩⟩,⟨⟨Z459,Z1958,Z3722,Z459⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2516 121),Z3965,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1145 21),Z2842,Z4130,(R u21 Z1145 21)⟩,⟨Z1439,(R u64 Z3271 64),Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1563,Z3384,(R u65 Z32 65)⟩,⟨Z522,Z2064,Z3858,Z522⟩,⟨Z946,Z2642,Z4026,Z946⟩,⟨(R u57 Z1242 57),(R u121 Z2938 121),Z4159,(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u101 (R u65 Z1698 65) 101),Z3517,(R u1 Z104 1)⟩,⟨Z645,(R u108 (R u106 Z2252 106) 108),Z3918,Z645⟩,⟨Z1020,Z2680,Z4061,Z1020⟩,⟨(R Z1339 u122 122),(R u57 Z3013 57),(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R Z323 u5 5),Z1813,Z3579,(R Z323 u5 5)⟩,⟨Z795,Z2388,Z3940,Z795⟩,⟨(R u85 Z1106 85),Z2777,(R Z4102 u127 127),(R u85 Z1106 85)⟩,⟨Z1424,Z3204,Z1424,Z1424⟩⟩,⟨⟨Z473,(R u101 Z1986 101),Z3764,Z473⟩,⟨Z897,Z2563,Z3972,Z897⟩,⟨Z1182,(R Z2906 u128 128),Z4134,Z1182⟩,⟨Z1500,(R u64 Z3278 64),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1577,Z3433,(R u1 Z43 1)⟩,⟨Z550,(R u121 (R u106 Z2096 106) 121),Z3862,Z550⟩,⟨Z968,Z2646,(R Z4033 u127 127),Z968⟩,⟨(R u121 Z1268 121),(R (R u121 Z2945 121) u122 122),(R Z4164 u127 127),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1734 u36 36) u42 42),Z3524,(R u65 Z130 65)⟩,⟨Z723,(R u108 (R u106 Z2263 106) 108),Z3924,Z723⟩,⟨Z1037,Z2686,Z4070,Z1037⟩,⟨(R Z1363 u28 28),(R u121 Z3029 121),(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨Z335,(R u37 (R Z1888 u5 5) 37),Z3635,Z335⟩,⟨Z811,Z2401,(R Z3949 u36 36),Z811⟩,⟨(R u85 Z1112 85),Z2797,(R Z4107 u36 36),(R u85 Z1112 85)⟩,⟨Z1429,(R (R Z3210 u122 122) u128 128),Z1429,Z1429⟩⟩,⟨⟨(R u106 Z501 106),(R u101 Z1997 101),Z3782,(R u106 Z501 106)⟩,⟨Z906,Z2586,(R Z3980 u127 127),Z906⟩,⟨Z1215,(R Z2911 u128 128),Z4138,Z1215⟩,⟨Z1529,(R u64 Z3284 64),Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1646,Z3465,(R u65 Z69 65)⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u106 Z2168 106) u122 122),Z3875,(R (R Z588 u28 28) u44 44)⟩,⟨Z980,Z2654,Z4046,Z980⟩,⟨(R Z1309 u28 28),Z2999,(R Z1309 u28 28),(R Z1309 u28 28)⟩⟩,⟨⟨Z153,(R u106 Z1758 106),Z3564,Z153⟩,⟨(R Z775 u95 95),Z2299,Z3931,(R Z775 u95 95)⟩,⟨(R u85 Z1060 85),Z2692,(R Z4079 u36 36),(R u85 Z1060 85)⟩,⟨Z1369,(R (R Z3076 u28 28) u44 44),Z1369,Z1369⟩⟩,⟨⟨Z404,(R u101 (R Z1904 u69 69) 101),Z3661,Z404⟩,⟨Z819,(R Z2457 u44 44),Z3958,Z819⟩,⟨(R u21 Z1133 21),Z2829,(R Z4112 u36 36),(R u21 Z1133 21)⟩,⟨Z1434,(R u64 Z3265 64),Z1434,Z1434⟩⟩,⟨⟨Z506,Z2043,Z3810,Z506⟩,⟨Z927,(R Z2593 u122 122),(R Z4015 u127 127),Z927⟩,⟨Z1221,(R u57 Z2921 57),Z4143,Z1221⟩,⟨Z1537,Z3319,Z1537,Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1545,Z3328,(R u65 Z21 65)⟩,⟨Z519,Z2054,Z3830,Z519⟩,⟨Z941,Z2636,(R Z4022 u36 36),Z941⟩,⟨Z1228,(R u57 Z2929 57),(R Z4153 u127 127),Z1228⟩⟩,⟨⟨(R u1 Z101 1),(R u37 (R u1 Z1666 1) 37),Z3509,(R u1 Z101 1)⟩,⟨Z619,(R Z2195 u44 44),Z3909,Z619⟩,⟨(R Z1011 u28 28),Z2676,Z4056,(R Z1011 u28 28)⟩,⟨Z1317,(R u57 Z3010 57),Z1317,Z1317⟩⟩,⟨⟨Z258,(R Z1788 u36 36),Z3574,Z258⟩,⟨Z784,(R u106 Z2372 106),Z3936,Z784⟩,⟨(R u21 Z1080 21),(R u101 (R u85 Z2745 85) 101),Z4097,(R u21 Z1080 21)⟩,⟨(R Z1392 u95 95),(R u121 Z3138 121),(R Z1392 u95 95),(R Z1392 u95 95)⟩⟩,⟨⟨Z462,(R u37 Z1970 37),Z3737,Z462⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2537 u81 81),Z3968,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1156 85),Z2859,Z4131,(R u85 Z1156 85)⟩,⟨Z1440,(R u64 Z3272 64),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1566,Z3388,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z528,(R u57 Z2076 57),Z3859,Z528⟩,⟨Z956,Z2643,Z4027,Z956⟩,⟨(R u57 Z1245 57),(R u121 Z2939 121),(R Z4160 u127 127),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z116 65),(R u101 (R u65 Z1703 65) 101),Z3519,(R u65 Z116 65)⟩,⟨Z674,(R u108 (R u106 Z2260 106) 108),Z3919,Z674⟩,⟨Z1026,Z2683,Z4062,Z1026⟩,⟨(R Z1340 u122 122),(R u57 Z3014 57),(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨(R Z326 u5 5),(R u108 Z1855 108),Z3610,(R Z326 u5 5)⟩,⟨Z796,Z2389,Z3943,Z796⟩,⟨(R u85 Z1107 85),Z2790,(R Z4104 u36 36),(R u85 Z1107 85)⟩,⟨Z1425,(R (R Z3205 u122 122) u128 128),Z1425,Z1425⟩⟩,⟨⟨Z476,(R u101 Z1987 101),Z3775,Z476⟩,⟨Z898,Z2565,Z3973,Z898⟩,⟨Z1206,(R Z2907 u128 128),Z4135,Z1206⟩,⟨Z1506,(R u64 Z3280 64),Z1506,Z1506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1606,Z3436,(R u1 Z44 1)⟩,⟨Z555,(R u108 (R u106 Z2144 106) 108),Z3864,Z555⟩,⟨Z969,Z2647,(R Z4038 u36 36),Z969⟩,⟨(R u121 Z1274 121),(R u57 Z2948 57),Z4165,(R u121 Z1274 121)⟩⟩,⟨⟨Z141,Z1750,Z3525,Z141⟩,⟨Z724,(R u108 (R u106 Z2264 106) 108),Z3925,Z724⟩,⟨Z1038,Z2688,Z4075,Z1038⟩,⟨(R Z1364 u28 28),(R u121 Z3040 121),(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨Z346,(R u101 Z1891 101),Z3639,Z346⟩,⟨Z813,Z2417,Z3952,Z813⟩,⟨Z1129,Z2802,(R Z4109 u36 36),Z1129⟩,⟨Z1431,(R u64 Z3219 64),Z1431,Z1431⟩⟩,⟨⟨(R u106 Z503 106),(R u101 Z1999 101),Z3783,(R u106 Z503 106)⟩,⟨Z920,(R Z2588 u122 122),(R Z3993 u36 36),Z920⟩,⟨Z1216,(R u57 Z2914 57),Z4139,Z1216⟩,⟨Z1530,(R u64 Z3288 64),Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1654 u95 95) u128 128),Z3488,(R u65 Z71 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z2170,Z3881,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z983 u81 81),Z2656,Z4047,(R Z983 u81 81)⟩,⟨(R Z1310 u28 28),(R u57 Z3000 57),(R Z1310 u28 28),(R Z1310 u28 28)⟩⟩,⟨⟨Z155,Z1761,Z3566,Z155⟩,⟨(R Z776 u95 95),Z2329,Z3932,(R Z776 u95 95)⟩,⟨(R u85 Z1062 85),(R u37 (R u21 Z2710 21) 37),Z4085,(R u85 Z1062 85)⟩,⟨Z1375,(R (R Z3100 u122 122) u128 128),Z1375,Z1375⟩⟩,⟨⟨Z405,(R u37 Z1911 37),Z3665,Z405⟩,⟨Z822,(R Z2485 u128 128),(R Z3960 u127 127),Z822⟩,⟨(R u21 Z1140 21),Z2830,(R (R Z4113 u36 36) u127 127),(R u21 Z1140 21)⟩,⟨Z1435,(R u64 Z3267 64),Z1435,Z1435⟩⟩,⟨⟨Z512,Z2045,Z3817,Z512⟩,⟨(R Z930 u81 81),Z2594,Z4017,(R Z930 u81 81)⟩,⟨Z1222,(R u57 Z2922 57),Z4145,Z1222⟩,⟨Z1539,Z3321,Z1539,Z1539⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2427168 ok2427168)
