import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2748497 : Store4 := (node (node (node (node (node (lf 286725) (lf 56628540137479) (lf 16040730831) (lf 3211583)) (node (lf 918828891648401540) (lf 35737416622121) (lf 68725987057693) (lf 3187075)) (node (lf 47832446984211) (lf 139101174472877) (lf 1612345848116068390) (lf 105563719991326)) (node (lf 1318945) (lf 113263121064130) (lf 16040845503) (lf 109964048269376))) (node (node (lf 10000343173) (lf 792726454291169416) (lf 14027448521) (lf 3457353)) (node (lf 6493974569610265067656) (lf 11879686289) (lf 8265136760400524181660) (lf 105562780467216)) (node (lf 119307817394327) (lf 12953575611) (lf 15638012073) (lf 13422362659)) (node (lf 53328528744465) (lf 114912455598217) (lf 3350935) (lf 1597560))) (node (node (lf 13355786375) (lf 4094042157) (lf 696339) (lf 3539287)) (node (lf 29138736029701) (lf 12148048020) (lf 1008928926708908190) (lf 13087473688)) (node (lf 120407060603027) (lf 869299194305052832) (lf 139104127590605) (lf 123156577386536)) (node (lf 123705863905425) (lf 1925325) (lf 3490079) (lf 15772319828))) (node (node (lf 40134926082057) (lf 4228243495) (lf 123709622493385) (lf 3309933)) (node (lf 117108257235077) (lf 35738221977629) (lf 1876069) (lf 105563585773596)) (node (lf 121508719730837) (lf 117111478853765) (lf 130857723297968) (lf 15772057652)) (node (lf 88253503491431971867082756) (lf 15906513101) (lf 3326251) (lf 15301656676)))) (node (node (node (lf 1204357) (lf 11275657350) (lf 13893165199) (lf 3440961)) (node (lf 9961593105863934074886) (lf 11215841098488869093392) (lf 123709890977949) (lf 3441021)) (node (lf 87421443301523) (lf 139100905906333) (lf 57731273498697) (lf 10603905054)) (node (lf 18144022437905) (lf 44535120453701) (lf 8389402689) (lf 125357211287616))) (node (node (lf 11074183301) (lf 1044931881915957384) (lf 123709085556937) (lf 3195211)) (node (lf 1543675923) (lf 12953460881) (lf 53332690034775) (lf 123154966773776)) (node (lf 720660063086346376) (lf 12819325087) (lf 1941739) (lf 15301640227)) (node (lf 123705863954589) (lf 119311039013001) (lf 3383707) (lf 123158724870216))) (node (node (lf 13356032135) (lf 12685025453) (lf 1744981) (lf 3440993)) (node (lf 46732801187861) (lf 170427993604118) (lf 6510338081) (lf 123155503644696)) (node (lf 981871590655615122) (lf 1630403) (lf 1648378493627121710) (lf 15771959336)) (node (lf 8264866511433774596240) (lf 1794243) (lf 3211559) (lf 15301640278))) (node (node (lf 110511187370119) (lf 11879702695) (lf 123159866671256) (lf 3285391)) (node (lf 117110136348821) (lf 33538661785629) (lf 13134568226422339960868) (lf 10469687324)) (node (lf 8117414157133615939724) (lf 125908377182341) (lf 129757943038128) (lf 1597494)) (node (lf 99517145063557) (lf 14832738445) (lf 3391797) (lf 138553766936676)))) (node (node (node (lf 1597587) (lf 10920940888539839889416) (lf 8781650092566125265038) (lf 3227973)) (node (lf 96217938927759) (lf 106114751783057) (lf 139103322218709) (lf 3309953)) (node (lf 86871553228934) (lf 1564735) (lf 57731273269289) (lf 15771877406)) (node (lf 53330676293663) (lf 12101424440460528091144) (lf 3162371) (lf 138551351017536))) (node (node (lf 2617319431) (lf 1433773) (lf 14027432081) (lf 3539277)) (node (lf 84672462880915) (lf 169328817643556) (lf 52232641437727) (lf 138548129792016)) (node (lf 972865490711117960) (lf 4362575905) (lf 68726792429613) (lf 16912449571)) (node (lf 123705863954577) (lf 8560226109437932765320) (lf 3277077) (lf 15772221512))) (node (node (lf 40133315338247) (lf 15906218149) (lf 121510330671253) (lf 3375461)) (node (lf 99516071190675) (lf 1414164371881811994) (lf 123710025113761) (lf 15771828248)) (node (lf 85837127663781805736280084) (lf 55530236715013) (lf 16040960209) (lf 105565196386356)) (node (lf 1351717) (lf 5436448837) (lf 3424553) (lf 983126))) (node (node (lf 92919001391241) (lf 12819226791) (lf 778331) (lf 3252619)) (node (lf 1237015) (lf 106115557187741) (lf 129757943210180) (lf 10469859356)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 8389369917) (lf 15033172022)) (node (lf 810742502202318980) (lf 5436465223) (lf 3522869) (lf 16912449638)))) (node (node (node (lf 4630585349) (lf 92919941079177) (lf 53331750363153) (lf 3342663)) (node (lf 927837190414786694) (lf 97318390276241) (lf 139103322218653) (lf 9663963152)) (node (lf 1261025489527685140) (lf 34638576148511) (lf 66527500509225) (lf 12080021539)) (node (lf 35736342732817) (lf 128106595147973) (lf 3252619) (lf 15033983072))) (node (node (lf 4764917767) (lf 1925295) (lf 15101206673) (lf 3359063)) (node (lf 29139004465171) (lf 1387141674136010772) (lf 123710025097375) (lf 92369177608216)) (node (lf 50029859676187) (lf 106115557105825) (lf 15906676909) (lf 13087604776)) (node (lf 106113677893777) (lf 1486246157188972620) (lf 3490073) (lf 123159530176596))) (node (node (lf 40133852209157) (lf 1433647) (lf 120960574849172) (lf 3359079)) (node (lf 117110136283283) (lf 1548349) (lf 1013431976714764448) (lf 10469269532)) (node (lf 103914386186381) (lf 11953940565911115702276) (lf 15906709713) (lf 12080300084)) (node (lf 55528894308389) (lf 7315628109) (lf 3195179) (lf 15033262176))) (node (node (lf 7379382255801213173892) (lf 16040583343) (lf 122060556427418) (lf 3449251)) (node (lf 30238247673863) (lf 106115557138605) (lf 129757741613220) (lf 10603487262)) (node (lf 105014166282383) (lf 56630687948871) (lf 16980476092) (lf 1925174)) (node (lf 30239724216359) (lf 5302181903) (lf 3506487) (lf 16913358972))))) (node (node (node (node (lf 286739) (lf 88858040197222780681601030) (lf 14027448463) (lf 3277119)) (node (lf 918828892453707908) (lf 35737416605737) (lf 68725718556701) (lf 3219847)) (node (lf 30238650327047) (lf 139101174472861) (lf 13208364209916567142438) (lf 13087522846)) (node (lf 18144022470681) (lf 109964519030918) (lf 15973728446) (lf 116561118134336))) (node (node (lf 11074084997) (lf 1044931881915957412) (lf 15101206735) (lf 3490121)) (node (lf 7674638247921714299016) (lf 106114751733905) (lf 9298167940976811278492) (lf 13087408144)) (node (lf 88520954912905) (lf 106115691307167) (lf 128108407095464) (lf 14227767331)) (node (lf 53330676293657) (lf 128107668906181) (lf 3482023) (lf 16913031292))) (node (node (lf 13355835527) (lf 7315267629) (lf 745559) (lf 3318163)) (node (lf 46730922074117) (lf 103366241058964) (lf 1843297) (lf 109961363914776)) (node (lf 120409073885339) (lf 106115624206496) (lf 139104127590573) (lf 125355600674856)) (node (lf 123708011454617) (lf 1695939) (lf 3178789) (lf 14228062292))) (node (node (lf 79791760605864921497911300) (lf 7449468967) (lf 123709622493337) (lf 3162479)) (node (lf 117110136316053) (lf 68723839311925) (lf 1603340847951945796) (lf 13087506460)) (node (lf 6936696433977169445004) (lf 125907571875973) (lf 1071986469257216176) (lf 12080578612)) (node (lf 88255274378863047984037892) (lf 14832738501) (lf 3211569) (lf 15301697636)))) (node (node (node (lf 1597573) (lf 11678310534) (lf 16040845519) (lf 3522881)) (node (lf 87420906365063) (lf 106114751783081) (lf 139103053766869) (lf 3383707)) (node (lf 87421443301511) (lf 7084401006900703232156) (lf 57731273498665) (lf 123155906297886)) (node (lf 35736342749209) (lf 40136939708425) (lf 8120967233) (lf 12885737536))) (node (node (lf 13221666949) (lf 1044931881915941000) (lf 14027432137) (lf 3244363)) (node (lf 1812111379) (lf 7084346957107568115856) (lf 53332690001999) (lf 9664512016)) (node (lf 972865490711134356) (lf 12819226783) (lf 1958123) (lf 835619)) (node (lf 106113677910169) (lf 128107668906121) (lf 3457287) (lf 125357748158536))) (node (node (lf 7305658333200028598407) (lf 15906250925) (lf 1531274456545656852) (lf 3490145)) (node (lf 46732801122309) (lf 1396149973036613654) (lf 12986944728738600452128) (lf 125354526933016)) (node (lf 981886983952629915) (lf 1613893) (lf 1958095) (lf 11275272232)) (node (lf 8265006124671624773776) (lf 1925339) (lf 3309863) (lf 835670))) (node (node (lf 110512261111943) (lf 12819243183) (lf 119311240331416) (lf 3309935)) (node (lf 117110136283269) (lf 68723570810925) (lf 130307766132933) (lf 123155772080156)) (node (lf 8117414157133615890572) (lf 7822338331541218279556) (lf 25233924200) (lf 13422362678)) (node (lf 125906229469349) (lf 15906480269) (lf 3424565) (lf 876646)))) (node (node (node (lf 106662426886276) (lf 10920940892388331929608) (lf 1712209) (lf 3260741)) (node (lf 113810124972175) (lf 12953460911) (lf 123709890928797) (lf 3342721)) (node (lf 1253401) (lf 35738356244535) (lf 66527500738633) (lf 10604183582)) (node (lf 18143888220177) (lf 12101532526851584983048) (lf 3187075) (lf 13423370312))) (node (node (lf 4764803079) (lf 1532077) (lf 15101206729) (lf 3178833)) (node (lf 1220629) (lf 169328817643540) (lf 15101321435) (lf 85772107743256)) (node (lf 1269787) (lf 11806208975238779502624) (lf 13429788191944845393964) (lf 98967321215016)) (node (lf 123708011454623) (lf 8560262138234951729288) (lf 3375385) (lf 13422755912))) (node (node (lf 22541666164743) (lf 12684992653) (lf 120960776315076) (lf 3391845)) (node (lf 117108257235091) (lf 12819341499) (lf 123709890896033) (lf 10201530392)) (node (lf 85837127663781805736230924) (lf 55531042086981) (lf 16040960177) (lf 13087703092)) (node (lf 29140078370853) (lf 5436448781) (lf 3457321) (lf 16912449622))) (node (node (lf 110512261177481) (lf 11745419407) (lf 14967087323) (lf 3375481)) (node (lf 30238247673875) (lf 139101174472891) (lf 129757943210148) (lf 15771861020)) (node (lf 86441664369572614550765582) (lf 56630151028807) (lf 1711436585126035516) (lf 15301640246)) (node (lf 1026915284316102788) (lf 6376005711) (lf 3359031) (lf 983147)))) (node (node (node (lf 2483200005) (lf 128104447402149) (lf 12396576851988690042896) (lf 3375433)) (node (lf 927837191354310790) (lf 11879686313) (lf 139103053717709) (lf 92368640737296)) (node (lf 1261021641035644936) (lf 34638307647519) (lf 15638241481) (lf 442403)) (node (lf 53328528777233) (lf 114912455614601) (lf 3260675) (lf 15302418532))) (node (node (lf 4765048839) (lf 128655344124076) (lf 8265082710607389065360) (lf 3408215)) (node (lf 15944596496389) (lf 103366241058964) (lf 15101321375) (lf 98966247473176)) (node (lf 87421711769747) (lf 869299194305052832) (lf 16980484301) (lf 109962437656616)) (node (lf 123705863938193) (lf 1695949) (lf 3522841) (lf 125358553464916))) (node (node (lf 22541666230281) (lf 3288719399) (lf 990910679573102740) (lf 3457383)) (node (lf 99516339658901) (lf 33539064504349) (lf 1013431976714698912) (lf 92369446043676)) (node (lf 103914654638229) (lf 117111747322053) (lf 15906709681) (lf 123157382692916)) (node (lf 55528088969221) (lf 100344827939109294114897932) (lf 3244331) (lf 15772418144))) (node (node (lf 7379454313395251101828) (lf 16040452239) (lf 1810525) (lf 3473785)) (node (lf 47830433718279) (lf 106115557138589) (lf 57731273252903) (lf 92369580261406)) (node (lf 7010483411371519295630) (lf 56630687883271) (lf 16980345020) (lf 983094)) (node (lf 30239321546759) (lf 7449862223) (lf 3522871) (lf 16912449656))))) (node (node (node (node (lf 1161947396767268868) (lf 88859811084653856798556166) (lf 14966972615) (lf 3375425)) (node (lf 17043571204103) (lf 35737416605713) (lf 123709890978005) (lf 3391869)) (node (lf 47832447049751) (lf 139100905971885) (lf 1908841) (lf 109961766567966)) (node (lf 35736342749213) (lf 113263053914246) (lf 8389599329) (lf 12885606464))) (node (node (lf 13221568645) (lf 8560081976655523119240) (lf 123709085573265) (lf 3539273)) (node (lf 7674638256168252850312) (lf 12953460905) (lf 9298154428528259072156) (lf 109960827043856)) (node (lf 119307817394325) (lf 12953575599) (lf 893035) (lf 704547)) (node (lf 88521357631641) (lf 119310502109321) (lf 3514795) (lf 116561655005256))) (node (node (lf 11208417415) (lf 7315234853) (lf 712723) (lf 3375457)) (node (lf 46732801155093) (lf 170428463505446) (lf 6510338141) (lf 116558433779736)) (node (lf 120409073901723) (lf 106115489988768) (lf 9298226494919463764140) (lf 11275124776)) (node (lf 123708011454609) (lf 1794255) (lf 3227941) (lf 138552693194836))) (node (node (lf 92918464454791) (lf 7449600047) (lf 119311307448473) (lf 3211631)) (node (lf 99516339626117) (lf 35738221912093) (lf 1603340847951945764) (lf 109961632350236)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 130857723101360) (lf 138550545711156)) (node (lf 99517413531813) (lf 15906480325) (lf 3309873) (lf 15772450916)))) (node (node (node (lf 1204359) (lf 1384489) (lf 14966972559) (lf 3547567)) (node (lf 96216999387271) (lf 97318524493969) (lf 121510733455517) (lf 3178881)) (node (lf 86871620378770) (lf 9298023808194401632412) (lf 66527500755017) (lf 125354929586206)) (node (lf 53328528793625) (lf 44535120437257) (lf 211114555015232) (lf 15772155968))) (node (node (lf 13221798021) (lf 483373) (lf 15101206733) (lf 3293515)) (node (lf 10134659219) (lf 1482805) (lf 53332690001951) (lf 15771762704)) (node (lf 972861642219094152) (lf 864796144299262110) (lf 1941613) (lf 1925155)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 3178761) (lf 13422608456))) (node (node (lf 1122313) (lf 12684992677) (lf 121510599237829) (lf 3514795)) (node (lf 83418980732527781374738436) (lf 1531963) (lf 123710025212065) (lf 10201382936)) (node (lf 981886983952621714) (lf 55530505183301) (lf 1958063) (lf 138549740404776)) (node (lf 303139) (lf 1053962173398220994) (lf 3375401) (lf 876630))) (node (node (lf 92918464454789) (lf 11879702671) (lf 123159866572952) (lf 3342703)) (node (lf 6641530511650192507012) (lf 68723570810909) (lf 130307766132901) (lf 125354795368476)) (node (lf 1302559) (lf 8412634141899923931268) (lf 2072701) (lf 14227767350)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 3473717) (lf 1925222)))) (node (node (node (lf 1409359877) (lf 10920940892388331913224) (lf 53331750412361) (lf 3293509)) (node (lf 113811198697607) (lf 11879702673) (lf 139103322218701) (lf 85771570872336)) (node (lf 10330320810210796666888) (lf 35738356211759) (lf 66527500738601) (lf 138549069316126)) (node (lf 35736342732825) (lf 12101532530700077023240) (lf 3195139) (lf 14228676692))) (node (node (lf 4764852231) (lf 1925293) (lf 123709085524113) (lf 3244369)) (node (lf 15944596496403) (lf 169328347742228) (lf 123710025195679) (lf 86871619387416)) (node (lf 17044376608787) (lf 106115691421857) (lf 16980484325) (lf 11274731560)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 3408153) (lf 138551887888456))) (node (node (lf 40133852209159) (lf 15906349229) (lf 120960776315028) (lf 3457381)) (node (lf 99516339626131) (lf 12685107355) (lf 1013431976714764496) (lf 138548666662936)) (node (lf 103914654638235) (lf 55531042021381) (lf 16040927441) (lf 109963242962996)) (node (lf 55528357437477) (lf 6241755205) (lf 3506473) (lf 125359358771296))) (node (node (lf 110512261243017) (lf 16040452263) (lf 14832853147) (lf 3408249)) (node (lf 30238650343447) (lf 139100906021045) (lf 1062977070777794724) (lf 10469965852)) (node (lf 105014166282395) (lf 56630687899719) (lf 139104127525053) (lf 835638)) (node (lf 1026919682631049348) (lf 7449747535) (lf 3408183) (lf 1925240)))) (node (node (node (lf 4630683653) (lf 97318121808009) (lf 12396644407632502292496) (lf 3408201)) (node (lf 9346855575561) (lf 106114751766673) (lf 121510330736797) (lf 98965710602256)) (node (lf 1261025489527685128) (lf 11732417495893935505438) (lf 15638241449) (lf 12885426211)) (node (lf 53330676293661) (lf 128106595147913) (lf 3293443) (lf 1597542))) (node (node (lf 79187223900077411688054791) (lf 1417261) (lf 712789) (lf 3473751)) (node (lf 29139004497941) (lf 12617949348) (lf 14967070879) (lf 10200989720)) (node (lf 102815008792731) (lf 106115624304816) (lf 16980484269) (lf 116559507521576)) (node (lf 123708011454621) (lf 1679555) (lf 3490077) (lf 14227914836))) (node (node (lf 40133852274697) (lf 4228259887) (lf 6376054807) (lf 3539303)) (node (lf 117108525703317) (lf 68723570860085) (lf 1013431976446263456) (lf 98966515908636)) (node (lf 121506840682645) (lf 125907840344261) (lf 15906513073) (lf 125356405981236)) (node (lf 55528894341157) (lf 14027432133) (lf 3260715) (lf 15033368672))) (node (node (lf 95118293082253) (lf 8781505959783715618958) (lf 68725987057741) (lf 3506553)) (node (lf 47832447000599) (lf 139101174472885) (lf 1612349146718330950) (lf 98966650126366)) (node (lf 8191210140627843104918) (lf 12027736546106405347334) (lf 139104060407996) (lf 16912449590)) (node (lf 56628540153895) (lf 14027448519) (lf 3522875) (lf 56628540153895))))) (node (node (node (node (lf 1106053) (lf 96218610196615) (lf 16040714439) (lf 3408193)) (node (lf 25840603766799) (lf 35737416572945) (lf 139103322218715) (lf 3416479)) (node (lf 47832446984199) (lf 139100905971869) (lf 66527500755045) (lf 116558836432926)) (node (lf 53328528793629) (lf 1646665) (lf 8389599297) (lf 123158187999296))) (node (node (lf 11074117765) (lf 1044928033423917192) (lf 14027448465) (lf 3162443)) (node (lf 7674638256168252833928) (lf 11879653521) (lf 1826911) (lf 9664380944)) (node (lf 119307817394313) (lf 12953575583) (lf 909419) (lf 15033172003)) (node (lf 106113677910173) (lf 128107668971721) (lf 3547567) (lf 13422477384))) (node (node (lf 13355901063) (lf 11879686309) (lf 745491) (lf 3408225)) (node (lf 29139004465157) (lf 170428463505430) (lf 6510338129) (lf 10201251864)) (node (lf 837756402579759250) (lf 1614019) (lf 1957999) (lf 11275165736)) (node (lf 7084274890716363292816) (lf 1925327) (lf 3309861) (lf 15033172054))) (node (node (lf 92919001325703) (lf 7449468943) (lf 123709622395033) (lf 3244399)) (node (lf 117108525670533) (lf 68723839311901) (lf 1603338648727093284) (lf 116558702215196)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 130857454665904) (lf 12885426230)) (node (lf 125905692598437) (lf 15906611405) (lf 3375413) (lf 15301804132)))) (node (node (node (lf 1597575) (lf 10920940892388331929636) (lf 16040714383) (lf 3178821)) (node (lf 113809185431687) (lf 11879702697) (lf 123709890928845) (lf 3211649)) (node (lf 86871620378758) (lf 9298010295745849426076) (lf 66527500754985) (lf 10604036126)) (node (lf 53328528793617) (lf 12101532530700077023300) (lf 211114554818624) (lf 12885884992))) (node (node (lf 1543577607) (lf 10994736881380318609442) (lf 123709085556881) (lf 3342667)) (node (lf 10403094675) (lf 33538661720085) (lf 52232909938719) (lf 9664659472)) (node (lf 972865490711134344) (lf 1581121) (lf 68726792429645) (lf 983075)) (node (lf 106113677910161) (lf 7969930299079227113608) (lf 3293455) (lf 13422649416))) (node (node (lf 13745036271623) (lf 11611185293) (lf 121510599237781) (lf 3539297)) (node (lf 83418980840616371454885892) (lf 4228358203) (lf 123710025179297) (lf 10201423896)) (node (lf 1286173) (lf 55531042054213) (lf 16040714415) (lf 12080037940)) (node (lf 319523) (lf 1679437) (lf 3408169) (lf 1925206))) (node (node (lf 92919001325701) (lf 16040468655) (lf 1794139) (lf 3482023)) (node (lf 7822230220957683957892) (lf 106115557187765) (lf 128108474179749) (lf 10469818396)) (node (lf 86440483642843358226989070) (lf 8412670172895966150788) (lf 8389500989) (lf 704566)) (node (lf 125906229436549) (lf 1695823) (lf 3506485) (lf 983142)))) (node (node (node (lf 2483101701) (lf 97318121824421) (lf 53331750395921) (lf 3342661)) (node (lf 927828394321764486) (lf 106114751766697) (lf 123709890863261) (lf 86871082516496)) (node (lf 10330320810210796666888) (lf 35738356211743) (lf 57731139051561) (lf 11274616867)) (node (lf 53328528777241) (lf 12101532530700077006856) (lf 3227907) (lf 1597526))) (node (node (lf 2617434119) (lf 1532079) (lf 14027399313) (lf 3391829)) (node (lf 29138736029715) (lf 1387141674136010772) (lf 15101321423) (lf 10200834072)) (node (lf 32437673631771) (lf 106115691323553) (lf 15906676941) (lf 105564391079976)) (node (lf 123705863938201) (lf 8560262142083443753096) (lf 3473689) (lf 14227783764))) (node (node (lf 22541666164741) (lf 15906218125) (lf 118761551593620) (lf 3539301)) (node (lf 117108525670547) (lf 104466222637210) (lf 8302034753247350751392) (lf 86871887822876)) (node (lf 103914386186389) (lf 11953868503918762827780) (lf 16040730801) (lf 116560312827956)) (node (lf 29139809902597) (lf 7315497029) (lf 3522857) (lf 15033221216))) (node (node (lf 6198790635083801870468) (lf 12819226767) (lf 14967070875) (lf 3424633)) (node (lf 47830836387863) (lf 139100906021021) (lf 127558718357668) (lf 138548935098396)) (node (lf 105014166282391) (lf 47833655336967) (lf 16980476124) (lf 876598)) (node (lf 1368103) (lf 7449731143) (lf 3473719) (lf 16912449643)))) (node (node (node (lf 4630814725) (lf 128104447385737) (lf 123709085573321) (lf 3424585)) (node (lf 26939175854089) (lf 12953460909) (lf 139103053717661) (lf 9664118800)) (node (lf 1261025489527668744) (lf 106115691405471) (lf 128108474212521) (lf 1597475)) (node (lf 35736342700049) (lf 119311039013061) (lf 3326211) (lf 1597547))) (node (node (lf 11208302727) (lf 3288703013) (lf 745557) (lf 3490135)) (node (lf 46731190542357) (lf 12617949332) (lf 14966972575) (lf 105563317338136)) (node (lf 120407194837147) (lf 106115624304800) (lf 15906480301) (lf 11274993704)) (node (lf 106113677861009) (lf 1794253) (lf 3522845) (lf 14227955796))) (node (node (lf 40134926016521) (lf 7449485359) (lf 1540282755446259734) (lf 3178861)) (node (lf 99516071190661) (lf 35738221977645) (lf 1013430876934635680) (lf 10469425180)) (node (lf 103914386137229) (lf 125908377215173) (lf 130857723298000) (lf 12080431156)) (node (lf 55528894275589) (lf 14832771277) (lf 3309867) (lf 138553498501216))) (node (node (lf 112710479126669) (lf 1450033) (lf 53332555702301) (lf 3539321)) (node (lf 30238650327059) (lf 106115557073053) (lf 1612349146718330918) (lf 10603642910)) (node (lf 8191210140627843072142) (lf 113812943986823) (lf 1958079) (lf 13087801408)) (node (lf 56628540203047) (lf 14966989007) (lf 3162431) (lf 56628540203047))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaea3fec49f0de9 0x8ea072c0e503d2 0x194a3ffc321064a 0x18e422f46538d0e) (w 0x200608e85b30b52 0x12b422f4803895a 0x201e06282b2900b 0x140231cc68b0c71)) (q (w 0x117c31e85a30cb6 0x168e1ba851103fa 0x16cc404c68b0be5 0x314405c119058e) (w 0x1a163438684901b 0x28a407c0fd0231 0x23e1e68083011e 0x115429a802b06d9))) (q (q (w 0xb1a408c57708a6 0xd8422b4813820a 0x2f4159481581d6 0x201240cc2e1102f) (w 0x14d43ae480581ee 0x14d43dd481b8eca 0x6b4097481d8f8a 0xc7c191823a903f)) (q (w 0xc8e0d5812e863f 0x1b4c3d984650f85 0x1d5423287569043 0x209607184549047) (w 0x1f7438981b30f1d 0x20a63438606904f 0x18a2415c54d04f9 0x10cc26a482d8d06)))) (q (q (q (w 0x20c6193817a905f 0x20ce39e84630e81 0x15ea41ac2fd0af5 0x11943dc4837860a) (w 0x118c3d248398f52 0x17aa41cc83908ce 0x119c3d345eb8cf2 0x20242f3483b8f8e)) (q (w 0x18de3438636907b 0x20fe3c084650f05 0x192a420c51f09e1 0x20a42f4464b8c9a) (w 0x6ac41848298666 0x210e1ad84529063 0x21163b584650ed9 0x1812423c5070fa9))) (q (q (w 0xa5c11d48499012 0x21361ad845a9097 0xb12427c2a50689 0x10cc26f48518be6) (w 0x1d8c07187c290a7 0x16962d285bc90ab 0x16f63e280e30ec9 0xee42ef86430c59)) (q (w 0x153411d4857845e 0x216617983010a56 0xafa42dc5790ac2 0xa9419e485d81b2) (w 0x21860f282ba90bf 0x14d4431c54d0ac1 0x6ac193834290cb 0x21a616c857a90cf))))) (q (q (q (q (w 0x178611785a10bc1 0x21ae2f486870ce9 0x1152436c3070af5 0xf741da486f893e) (w 0x1a1c2f448718766 0x1e863d0801290e7 0x1d4243ac49f10d9 0x1e1243bc75b0386)) (q (w 0x1e1a43cc7c70386 0x19da43dc1b7036a 0x124426c46778cf2 0x1a2c32c487d835a) (w 0x1a2e29a855e8cb3 0x4a20bdc0af02f5 0x177c117487f8356 0x2206248857a8bbf))) (q (q (w 0x220e0d684bb09b9 0x157a436c49910d9 0xf8c1e6488587ca 0x137426f840508e6) (w 0x5060a08478910f 0x4c2444c2a50685 0x4a06dc1b501b6 0xa9411447038e06)) (q (w 0x17ac344488b8a42 0x1a2624e884c8bd7 0x17462e886790c11 0xeda446c35f09ed) (w 0x1992447c35b0856 0x187a416c3b9105a 0x19e6324861f8cf2 0x176c448c6710b2d)))) (q (q (q (w 0xc1411d4893800a 0x2244315489585ea 0x8ea448c3b9000a 0x139a17bc2f70612) (w 0x16842cf430983b2 0x1686326863e8b3f 0xb641a0463f8bf2 0x159c125855e912f)) (q (w 0x226e31f845e9133 0x22762af88990a89 0x3f422f863f0591 0x200e07b88028c7f) (w 0x1754311c64d0c45 0x16ee2d385ba8bab 0xd141a182ff063d 0x2fc36e489f834e))) (q (q (w 0x16642cb80049143 0x16662d488508b2f 0x15842b383e10a89 0x228e02d811c90a3) (w 0x17ea2ebc5a70bad 0x4f40b445fb8b4e 0x169e2d385f0914b 0x8ba2f8c893045d)) (q (w 0x1841c945db8bb6 0x229e0c0811e9127 0x8ea315c62b0771 0x4fc23c48a985de) (w 0x16d2456c4bd1157 0x7c22f4c5e90d0e 0x194c30e4687849a 0x22be12682be8c3b)))))) (q (q (q (q (q (w 0x16dc310c66f0c41 0x228606288a09163 0x12459c6370b69 0x174a2c8c5930b22) (w 0x16c35345938cde 0x200e0c688028ba7 0xb2a45ac0b30231 0x3dc37f48b7862e)) (q (w 0x22ee2f482b49173 0xe4622c834b0721 0xb2245ec36909ed 0x4722d4c5a90be6) (w 0xbe445445f39162 0x22c6126830c9153 0x83a45fc83d0565 0xf842b048c18bae))) (q (q (w 0xa4445448c38ace 0xd0a462c343067e 0x2cc08b48c78526 0x232e04880a49193) (w 0x23361a282470575 0x233e17e87f91151 0xbc617882ff0475 0xaf2468c29f0689)) (q (w 0xd12469c23303e6 0x10cc1db48d5837a 0x234617c88d091af 0xc7a46cc42909bd) (w 0x236e19f8345053e 0x137232dc66f0cb5 0x19bc32a48dd8846 0xafc16988b08cab)))) (q (q (q (w 0x18e433948b18582 0x4f40b348df88be 0x146428787ac91c3 0x239629a857891c7) (w 0xaea473c5790ff1 0x38c22b48e98166 0x231e3ff88c691d7 0x159a476c3e109bd)) (q (w 0x20a477c51b0866 0x167c002408387d6 0x23c60fe87ee8b3f 0xa4c1a182790ac9) (w 0x23ce02f839684f3 0xb0247ac311067d 0x22bc16048f783de 0x240038110915f))) (q (q (w 0x182e306860a8223 0x43247cc3750a01 0xd0a086c10f001a 0x23ee0d9810f863e) (w 0x8ea47ec49108a9 0xc3a47fc30105e6 0x23fa480c231046e 0x9422b49038526)) (q (w 0x1c54082877c920b 0x1c3c0828774920f 0xe161a483849213 0xdba1c0c3490701) (w 0xd1c1b5436f868e 0xdb61a3836c86d7 0x15121c1c3490705 0x149429945458a52))))) (q (q (q (q (w 0x80e0e782028a67 0x782102c1cf0409 0x149c2a441e1839a 0x78e0e681e28a93) (w 0x22da485c50911f1 0xd1c443490d820a 0x20461e48810910f 0x1ffa047c00f011d)) (q (w 0x1674002490f8ef2 0x16562ca80048b3b 0xf2002c59b0009 0x1764117403d8b56) (w 0x8be2ee822e8b37 0xee2168c5fd05a1 0x18a41dc45ab8c4e 0x177631683b88bb3))) (q (q (w 0xf6a1dcc62f0771 0x19bc01e43db8c62 0x16e632685b8807b 0x16fa2e0c64d0b81) (w 0x183416845bf8c1a 0x17f634085fe85a3 0x16aa2ffc6810cc5 0x1a0c2ca45ab8d02)) (q (w 0x166e341859a8b2b 0x17122ecc6830bb1 0x19c430845c58ce2 0x184633486128c1b) (w 0x8ba002c6690009 0x190c2d7422f8cd2 0x184e32186148b5f 0x17722cec6430b39)))) (q (q (q (w 0xf0c00945dd8c86 0xd1e1a380128787 0x4a30ac71f0025 0xd2400946278f3e) (w 0xef61de80128693 0x4a1e4c3c90025 0x1e6c00946298e72 0x18be3c980128c5b)) (q (w 0x4a318c7950025 0x1e8c00946438efe 0x198e3cb80128c9b 0x4a334c7690025) (w 0x1b04009466f8f3a 0x1a063cc80128ce3 0x4a341c7530025 0x1b8c00946a38d46))) (q (q (w 0x4600883cc8027 0xf32005c00b0799 0xefc408400f801e 0x23e003808e879b) (w 0xcca360c1d90569 0xc5c40986e39092 0x1ce60ec82b08e3f 0x1d4e17082e30ded)) (q (w 0x10cc28d835f076d 0x22bc01181f28ed3 0x21cc39c477f8582 0x3c00887a08f27) (w 0x204a3cac7f50016 0x17ec1634797862e 0x1e6e0f582c08f33 0x1e7629b842d0abd))))))) (q (q (q (q (q (q (w 0x1e7e25984b7001d 0xaca3d1c2550af5 0xd2c22b481190d6 0x10cc29083b49093) (w 0x1d541ba875e90d7 0x12c425785dc9223 0x12c60f482c0895f 0x177625b842309a9)) (q (w 0x244e3aa85130eb9 0x1c7a48ac34b09c5 0x22fc409471f85c2 0xc941a14917862e) (w 0x246e01482bc9233 0x183c1ab48d391a6 0x110421f8890923b 0x247e05f844a9123))) (q (q (w 0x22ce08f88b30895 0x8ea469c8d3057d 0x165a14ec29d0522 0x2ec08f40f381e6) (w 0x248e0fe84fe9243 0x249634f81b90dbd 0xb1a493c3270dfd 0x3d440549299012)) (q (w 0x1600285b09017 0x24ae1f2802d06d9 0xeba496c1fd0a01 0x3a422a43af86fe) (w 0xf9c2458794925f 0x1672498c5790af6 0x443214933816a 0xb2249ac00b001e)))) (q (q (q (w 0xc9c1a0493783f6 0x3ce07c80f29273 0x180a07cc0f5058d 0x8be167831d045e) (w 0x15e2301c3110681 0x14f43ff493b8a7a 0x24fe0d38938927b 0x14942d5865f0a65)) (q (w 0x16ae2d586328cbf 0x842319c1d10585 0x24e24a0c1cf039a 0x140674943835e) (w 0xe601c8500800b 0x33e12f825b09fd 0x139412dc6550cf5 0xd4c448425f8ad6))) (q (q (w 0x233c15d43538896 0x25161fd84fc8577 0x19fa01bc0370071 0x15ac08e80398b76) (w 0x25261e88356928f 0x15e449ec5291279 0x253617e85789297 0xf561ea83d909d1)) (q (w 0x13921ecc0610729 0xb41a344e98a4a 0x253e29e81f28a4b 0x18b24a8c01b0421) (w 0x254e0058011001e 0x19f24aac5b90231 0xa4c11d49578c46 0x24d63c6893492b3))))) (q (q (q (q (w 0x256e2c585850f21 0xb224aec67b0ad5 0x18cc107495f81ea 0x115c1f184a28c67) (w 0x19ee32d867a92c3 0xc1449d49638ad6 0x259648a8458860b 0xa0614082830bbd)) (q (w 0x1f2a141c58b0f09 0x14542c185471246 0x2c007866292cf 0xcf24b4c7cf0022) (w 0x1f3c18287ff04fe 0x259a4b5c7d305fa 0x1ffc28a876f12c6 0x18ca4b3c7cf060a))) (q (q (w 0x16ec2eb81190166 0x1dbc33f81fd01ea 0x12fc384856b0f96 0x25ac4b3847312d2) (w 0xbf441a857907ce 0x1f2428a85850fa6 0xaa449f42838506 0x1e1438486a705f6)) (q (w 0x68c0c681a10dd2 0x1e3a141c283032e 0xa0c3e846338b12 0x248c1fb85008507) (w 0x1e524b3c1fd0a16 0xdb24b5c4210856 0x25b622a845707c6 0x24ea4b7c00901b2)))) (q (q (q (w 0x14924b8c23b112a 0x2c1b64525801e 0x115422b83e312e7 0x19762fd865c92eb) (w 0xcca2ccc5990b99 0x25622e8c2130ba2 0xc143ff4959853e 0x25e64ac833c92ef)) (q (w 0xd12323c6470995 0xf44271497b8552 0x21c41b783b292fb 0x25fe06c845690e3) (w 0x227248dc91b057d 0x126c2bb49818a96 0x3d438449838a76 0x25e64698978930b))) (q (q (w 0x15e448d894f0579 0x25161b989449237 0xd344a7c52f09c5 0x262618b82c6930f) (w 0xf941b6498b81ea 0x3d418b8172931b 0x26460268224931f 0x264e18a81ff0589)) (q (w 0x3cc4cac2010591 0x265e2ef85db0b3a 0xfd61fa83f109f9 0x7824ccc6650a91) (w 0x3d445b499b848a 0xd54061844a916f 0xd562a384fe8187 0xe124cec41f09b9)))))) (q (q (q (q (q (w 0xbe4466499f880a 0x14d42bb48cd8ffe 0x268e29b85689343 0xcfa4d2c10b025d) (w 0x1d124d3c8d10ffe 0x7ca4d4c73b0a1a 0x26b616089ab915e 0x26be29c81ed09e5)) (q (w 0x247a4d8c4130ac9 0xdd422f491f869e 0xc0c24f857a9367 0x916122865e936b) (w 0xbc232fc34b08a5 0xc9c19f858304de 0xcf24dbc89f034e 0xd7c22949b98526))) (q (q (w 0x13f24dec4611377 0x186c1ca49bf8cb2 0x270e21985689383 0x1372225c34f0895) (w 0x73c16249c58866 0x27264048672938f 0x255615989550bdd 0x11524e5c0bd032a)) (q (w 0x13624e6c4530056 0x2f408c49cf8386 0x274e2a6858293a3 0x5fe2c1827b02fd) (w 0x15aa4eac4631049 0xd8422d49d78ce6 0x96c27140e781ce 0x10e426d425b8ad6)))) (q (q (q (w 0x276e25b858293b3 0x70c09549dd8a96 0x278606482b293bf 0x15aa4f1c9570ad5) (w 0x279e32989e58cea 0x115a4f4c3030af5 0x12ec2c149eb86be 0x152c25f858293db)) (q (w 0x150c180857893df 0x27ce24c857a93e3 0x115a4fac5a70cad 0x11524fbc45507c6) (w 0x152c2c1496192c2 0x27ee0de84da93f3 0x13724fec48f08b5 0x17042fc49ff8362))) (q (q (w 0x3d44c5831702e2 0x280e21684de9403 0x8a2502c05d0239 0xb841594a0780ce) (w 0x282e06e886e9413 0x15aa506c2ed0565 0x23b42be4a0f8a32 0x155e2ab83408afb)) (q (w 0x15a2476c4bb09b5 0xbf44274a11854a 0x285628a856a9427 0x136250bc7ff0685) (w 0x12cc23c4a198966 0xffc20085829437 0x287e0e184dc943b 0xac24ffc4bb13fd))))) (q (q (q (q (w 0x1fc0534a2185c6 0x2392512c4311447 0x10842b34307860e 0x15a42008560944f) (w 0x28a610685228803 0x1592515c54b0acd 0x34c4f54a2d943a 0x28c629c84f4945f)) (q (w 0x114a519c2630a91 0x12442bb4a358922 0x28e607182c0946f 0x28ee012802b0259) (w 0x28f60f580d10581 0x28fe29c829b1385 0x26061dd84231301 0x14d447289030ac1))) (q (q (w 0x2c00886309207 0xaf2520c7c1001e 0xa2c4254a4383d6 0x101c02083849097) (w 0xdba522c3ad076e 0x7c2015c02b08a2 0x9a41134a47805a 0x98c1014a498456)) (q (w 0x19c2525c4fd0a02 0x1b44005800f0022 0x293e06c80b0949b 0x294620f8429001d) (w 0x2024529c0fd058d 0x954169823a94ab 0x274252bc57b0aee 0x119409849d18306)))) (q (q (q (w 0x123c4214a5980ea 0x41c49b81e29087 0x177c2ed859d0b8a 0xdf61f8837c8b8b) (w 0x15aa510c1cd1441 0x200a52dc1190072 0x23e252ec06106ea 0x3ac2584a5f839e)) (q (w 0x29862c287268963 0x1c72531c5870e5d 0x164c4ae4a658b16 0x34406f861492bb) (w 0xe601c811e81a3 0x160a06fc4651029 0x14343954a67894e 0x275e40489d694d3))) (q (q (w 0x3c4082881f0df1 0x29ae4e482c8903f 0x29be0e78a6d8ad6 0x258e395896314bd) (w 0x297e28285210e42 0x207c2eb804d1281 0x1c5c2b58a6f0cfe 0x1c942828a5f14e3)) (q (w 0x1c9252fc72f0e36 0x29c6397871b14e2 0x19c0d680d10255 0x3c4082881f0df2) (w 0x29bc38d481f8e36 0x1c94538881f0e5e 0x29c6283872a903f 0x13ca539c81f0e5e)))))))) (q (q (q (q (q (q (q (w 0x29cc39481eb0a6a 0x143c3954a5f94be 0x207c52f8a738e2e 0x12ec43e481f8e5e) (w 0x1cbc534896290fb 0x207c39284670e42 0xb2407e8724903f 0x203c3924963839e)) (q (w 0x21b436c8195017e 0x1adc4b185f90b72 0x23f252fc71b103e 0x137c0c081190166) (w 0x1c9407e84330922 0x258c2fc85b908c2 0x29d638d881f0d6e 0x1c8252fca5f0e46))) (q (q (w 0x15ac52f8a7794d2 0x1adc4b188090ce6 0x23d24b1c71b103e 0x17ec37c89c70366) (w 0x15ac537867f01ea 0xbf440f86b70e36 0x1c8247ac9630e3a 0x297e47a8a6914ea)) (q (w 0x29d64b188350e39 0x258c38e82fd11c9 0xc4440586f894f3 0x213c19e81810366) (w 0x1ca428a8717054a 0x126436c80bf14f2 0x23d452f872314ea 0x1c6c4b1871d05fa)))) (q (q (q (w 0xb22405c81f0d6e 0x202c397481f81fa 0x23d60d5833e9017 0x25e24b1c0fd14dd) (w 0xbf419e88e5054a 0x299439689770e5a 0x202e397880b0e4e 0x299a4bcc00706d9)) (q (w 0x70c1a14a5f8a8e 0x207e0e7881e94cb 0x1cc21aac3550b05 0x1e6a531c80b14c6) (w 0x258c38d40d181a2 0x10f43914a678e5e 0xbbc5214a7581c6 0x29ee0c9811e94f3))) (q (q (w 0x5ea068c06701a1 0x8408f86150302 0x1be42dd804d0166 0x29bc2b580f50cfe) (w 0x8430a80ad0e36 0x14b42b9417b8e5e 0x16d41a5868509ea 0x1a640c9811f1166)) (q (w 0x5ec286872100e6 0xaf436c82d90906 0x185406c872301aa 0x9cc3cd80b30042) (w 0x34410586b704e2 0x8ac111804d007e 0x7ac53c884b0a3a 0x202c398872f0e5a))))) (q (q (q (q (w 0x3463958a630e3a 0x143c06aca670e49 0x34438b872f0e56 0x29d443f86f882f7) (w 0x298c38e871b020a 0x2504026872501e2 0x29bc2b5867f0bae 0x34438b850f0e36)) (q (w 0x1ada068c72f0e56 0x352068c0d102f6 0x1cbc39587290a0e 0x231c45440d181a2) (w 0x70c06ac9a711a2 0x1cc439685850e4e 0x34435b872f1016 0x1522068ca630e3a))) (q (q (w 0xbb436c417b905a 0x73405980dd056e 0xd5a139c0d10e32 0x427384e50a5e) (w 0x142c39542b7839a 0x185452c87168c2b 0x3342d88611056e 0x1c7436c81b5056a)) (q (w 0xc00082e305da 0x194c0688719039a 0x1c8c43982730226 0x27ac39482b10e42) (w 0x1c640e6872108ca 0x1c8c439827301a2 0x146442787168003 0x118c530400394de)))) (q (q (q (w 0x1cbc00180f10256 0x1b6438d871d036a 0x288415882d905da 0x1c8c0e682730002) (w 0x6068871910e6 0xe0688a210e31 0x1cba066c35f08b1 0x29a4397427392c6)) (q (w 0x124c0de84de856f 0x1614393843308c2 0x9cc15b87210e5e 0x1c6c15a80bd0db2) (w 0x435b80030e3a 0x1c8c0688719039a 0x152c513400190e6 0x9ce21988828007))) (q (q (w 0x2914283835f0e51 0x29ca15bc5050e56 0x1c7415b8567054a 0x10cc28287230b0e) (w 0x118453b85850e4e 0x1c8c2c2872714ee 0x1cbc00086750ad6 0x9ce23382728003)) (q (w 0x1c6a000c43d0001 0x214a15bc809103e 0x169c15845b188ce 0x127c36c46118cfe) (w 0xb6405e86158af6 0x279234cc2b1056a 0x1c5e15886d990e6 0x1852390c6d90e5d)))))) (q (q (q (q (q (w 0xb6447a871d05c2 0x1c8c0e687210562 0x1c640008731087a 0x1be44e3831101a2) (w 0x18560e782c9020a 0x162c393846310f9 0x10f439180010e62 0xb2408286f90e5e)) (q (w 0x153447f4721839e 0x1cae396890311ca 0x1c8438e86150a0a 0x23d230ac0010e62) (w 0x7342d382b105b2 0x15aa396c0d10e32 0x1ca4396867f14e2 0x1cbc390871d0c2a))) (q (q (w 0x41437c89c70622 0x73e35b81cf0592 0x1ca230ac46311f9 0x1c74282872b14e2) (w 0x1854393858b0ad6 0x21cc33982b50166 0x7340e785f51012 0x4398843d0e46)) (q (w 0x1adc06887190e5e 0x1ade1ff84de839f 0x1c6a37cc1c3139e 0x118426f41cf839e) (w 0xadc2f3471b8866 0x7340e78699039e 0x4398843d0e46 0x2122000c0d10e32)))) (q (q (q (w 0x12542be40d18166 0x70421c84dc839b 0x60008724839f 0xaa15bc5a90bcd) (w 0x1194517402b87c6 0x15f6230876887c7 0x13fa34cc5070a01 0xaa44a147198a0e)) (q (w 0xf3624583cc8e3b 0x97a38fc1850e3d 0x62c4c7425f8a0e 0x1c8e1e389808e43) (w 0x248a392c18b1401 0x14543f047278a16 0x2ec49947298a1e 0x44292472b8002))) (q (q (w 0x1cb647189a88a4b 0x17c2397c8110ad5 0x97416780a9006e 0xb2410782b50562) (w 0x17ec2eb85a7058a 0xac212ec00103fa 0x169c12e820f0482 0x83a120c1fd0bae)) (q (w 0x142c06782650b32 0x167212ec72703fa 0xb2400e80370152 0x194c40482b509ce) (w 0x7642e785cd10e6 0x166600081fd0a16 0x169c12080150569 0x167422083568483))))) (q (q (q (q (w 0x139400c838b07ae 0xcc120865709ce 0x177c30985990422 0x9740fe850b0a02) (w 0x4393852703b2 0x183444883568883 0xd5e00083d70c56 0x111c2c8843f1239)) (q (w 0x13941c583d706ae 0x259c120865709ce 0x84401987270a4e 0x40fe850b0a02) (w 0xd5e0ef82b48067 0xe2e15a89f509cd 0x136426d843308d5 0xb4277836c887f))) (q (q (w 0x111e07188eb13ee 0x46a277c37509f9 0x1f944a9459981fa 0x10cc23084d48b9b) (w 0x17c632e82c88b9f 0x40416446139216 0x3f45358a148e63 0x38c4d58a388ed3)) (q (w 0x118c0e181309017 0x20b62518458903f 0x21261de83c9068e 0x352429c36d08b1) (w 0x1fe406a487d8fea 0xbf443e858510ff 0x38c3cd487d8242 0x20b61b6882c9167)))) (q (q (q (w 0x119407183c10796 0x12a463c2fb05fa 0x12e13d854f0702 0x13041df847310a5) (w 0x9f404a85830703 0x119442482070096 0x212c45482fb05fa 0x22cc17784b1118e)) (q (w 0x21f409483350356 0x11d4429409581c6 0x52e527814b077e 0x38c09481ab012a) (w 0xbec17784650962 0x212204ac8b310fa 0x43c0a5484981c6 0x25409380671092))) (q (q (w 0x21f445988c71096 0xbe417e82ef05f6 0x25623284b101c6 0x21f6294858511cd) (w 0x2560718095057d 0x20b61dd83c51059 0xe02459c0e3057d 0x12c2c14381905a)) (q (w 0x52c34082070702 0xbec23284b101c6 0x1f6c17782fd1152 0x4844598335012a) (w 0x81c110404b824e 0x12c51e81eb0d02 0x212c45484b1024e 0x2543ed88b305de))))))) (q (q (q (q (q (q (w 0xbbc42582f9142e 0x12e04a87db1166 0xbbc42582f9021d 0x1f6c459804b0356) (w 0x281c424404b812a 0x25617d82fd0962 0x43e19c821d0261 0x8a404a807512dd)) (q (w 0x38c025810f03d6 0x8ec13a8850812b 0xbf417789610796 0x86c10b81e503d6) (w 0x38c51c821901b6 0x36e07182bf0096 0x25410f888b088d 0x12c51c80db1166))) (q (q (w 0x1a5c0cd86d68097 0x61c0c78694812b 0x443514095812a 0x36e356800f0016) (w 0x136a087c6b709b1 0x136a0a5c42d092e 0x25ba0c7c41f096e 0xb2a10bc0d90f36)) (q (w 0x62c08e4219820a 0x42c8421b81ee 0xe060008594843f 0x167a223c0011121) (w 0x42cb45918002 0x165e000859c8b2b 0x17822cec0010bbd 0x42ed459f8002)))) (q (q (q (w 0x166e000859a8bb7 0x215a1a9c00106a5 0x414045df8002 0x1600080048503) (w 0x3ca117c001045d 0x44cb40f38002 0x600085c48bc3 0x80a2e2c4730981)) (q (w 0x2a401b85970b96 0x80e2ca86668153 0x1ade3e481d90e7d 0x20b63da84190d61) (w 0x158a1ebc3d70a65 0x16b2299c251048e 0x171a031c063043e 0x1a020f1c1e30b2e))) (q (q (w 0x1f6c008800b001e 0x14ec215855e8ac7 0xee62c883b88b5b 0x1ae2424c2f111a9) (w 0x2524265485790be 0x129c266860f0d92 0xdec2c1821f06a6 0x259c280890b0a8e)) (q (w 0x196432587310e4e 0x19cc33e85fb0c6e 0x2cc2b5867f0cea 0x11ec36782c30d8e) (w 0x183e0fe81810a16 0x1574362844f0759 0x1b0c1a083530ab6 0x242c307837106f6))))) (q (q (q (q (w 0xac27189670a02 0x18dc32986590166 0x76c33a86730586 0x7f412f856b03a2) (w 0x142c36986bd0d8e 0x1b444bb88570d9a 0x14b441a847b0d9e 0x239436582fd0af2)) (q (w 0x6e41a0402b85fa 0x1af440986b48c1f 0x15a2367c311064e 0x8c11148578a6a) (w 0x2f437348918452 0xacc00d81e2918f 0x8dc18541e38562 0x12a431548d18462))) (q (q (w 0xb844f044a98956 0x384232845a91ab 0xa943a448e786c2 0x19fc2d382b491eb) (w 0x14ac219855e9207 0x14a42bc491d8a52 0xe5c2ea82149247 0x24ce2c287f88bab)) (q (w 0xf1c1e085850ac5 0x204a4a0c7f50796 0x275c162494393ae 0x2854460867e92a7) (w 0x38c21e87c09183 0x143c0fe895292c3 0x4bc056813092c7 0x4be41e82b4815b)))) (q (q (q (w 0x23d24b7c1fd0589 0x3d416548f58a1e 0x2cc52d42cb83fa 0x14a41af84f09303) (w 0x1ec402f85d4931f 0xf1c15480db04fe 0x13c41a583c10796 0x157c20984f303a2)) (q (w 0x24ca2eac52b0a52 0x158c29484a10aee 0x24ce1e583c1078e 0x158c49982fb10f9) (w 0x291c2ea891d131e 0x14a411a84f109e6 0xf041e583c70e92 0x62408e42358fea))) (q (q (w 0x84c0fe87788bab 0x17c2b5867f0bae 0x9fc11a851b0f62 0xf1c15480db0e92) (w 0x1fd447a83c10796 0x258416042358fca 0x23040e881d90ec2 0x7f43b486d104fe)) (q (w 0x1d2428587cf0ef2 0x1da211ac2350fea 0x7f410943c183fa 0x37e06f880a8ed3) (w 0x2742405c0e1103d 0x1bca43ec5ef0b72 0x248a379c72f017a 0x8e611c87f9119e)))))) (q (q (q (q (q (w 0x8d2460c375071d 0x71426f4235854a 0x23d607e85a8919f 0x1fb248ec2830ec1) (w 0x291c2784235846a 0x34c1a4493389e6 0x25862c587da81a7 0x136a4c7c5870ff1)) (q (w 0x162c3fa49978926 0x19fc2fd8a52934f 0x26ae1a783089353 0x23e24e3c37b0a01) (w 0x27963e7877903fa 0x27d611a89a70f19 0x12ec3bc83170e21 0x280629583110b06))) (q (q (w 0xb1250bc1050b45 0x263a510c67f0bf6 0x14a421e87c1146e 0x1f3c11a878d0f83) (w 0x8d63fa89f50fb6 0x23e210ac0610429 0x167c33648f98cb2 0x1f3a4fac549131f)) (q (w 0x14ac2b04a2786ea 0x172a517c2350a52 0xe3a2e5ca4b0b2e 0xac230ec4e30c3a) (w 0x1bca41ec1d9107a 0x248c3fa82d90606 0x8e611c87610ff2 0xdd402e89e30729)))) (q (q (q (w 0x250421c87cf0d5a 0x148411c87b10826 0x158428287f50fda 0x8d4294852b0aca) (w 0x17451383948473 0x1ec420986f38d5a 0x76407e891c8ec3 0x16c0d08211023a)) (q (w 0x146c21b87e50d5a 0x27943d847e58a0a 0x16ec2eb86590fca 0x15942b5867f0ce6) (w 0x14ac11a85610a0a 0x1d240fe87f50a52 0x8e63f687790472 0x10cc21c89e30ec1))) (q (q (w 0x14143f682390fb6 0x14a429585610aca 0x294a11cc7f5046a 0x2dc2f047618622) (w 0x1b4411c878c8fcb 0x139c4cd84e28473 0x10762d5841c923b 0x67c3ed84390d59)) (q (w 0x161c11c45ab8346 0x182c19949418fea 0x15ac491867f05b2 0x10e435682871402) (w 0x1d244a087f90fea 0x8e42d585610a0a 0x8d4294852b0aca 0x1fd411c89610da2))))) (q (q (q (q (w 0x104c21c86f28b57 0x15ac33e862312c2 0x141429087b10fda 0x8e42d585610aca) (w 0x1fd411a85290a56 0x1841cb42398da2 0x176c0fd85948a53 0x16ae188858283f7)) (q (w 0xc607e80310591 0x816102859b0b91 0x1e343fa87c10fb5 0xc9c40987108b37) (w 0x1d443545c98622 0xd0c4eb85c88d5b 0x8d42cd81c30ef2 0x1f3c3ed82390fea))) (q (q (w 0x1b462828a2e8b37 0x14842b0459b8b36 0x1c4608385948de7 0x160a3a4c9a70b35) (w 0xf1c29588670982 0x130c11c82350796 0x1d243c685c90b36 0x1de42b5867f0bf6)) (q (w 0x8044e342358fea 0x98413284fe8473 0x7641208210878f 0x8d611a87ce8483) (w 0x8d21e5c1f50449 0x3dc52d42358da2 0x12ec4ec452b8316 0x22c1c2459b8362)))) (q (q (q (w 0x22e1d880a50812 0x102612f81d10579 0x172624484971269 0xd12368c51b10ad) (w 0x6f4385474985fa 0xdd43c54779834e 0x1ec62c2874c8f1b 0xeb23e0c5850ec9)) (q (w 0x12cc52647cf8866 0x1d944d0875c8fb7 0x1aec01586d48fdb 0x1fd600a89508057) (w 0xeb23a4c1c30e91 0x6dc2d847f98a36 0x1b7c181876690af 0x25062ba84f89247))) (q (q (w 0x32e06581d70569 0x25463c889a10f11 0x14d44b0c51b09e1 0x269e23389c49337) (w 0x140a4e2c49910ad 0x404163450383fa 0x7c00c8210938f 0x7c24f1c7310b22)) (q (w 0x8d43ff45438a86 0x8ee11a823a8fff 0x221a047c235011d 0x8d418f4887846a) (w 0x227e11a889e863f 0xbda428c23510a1 0x8d445442f7846a 0xbc611a82f09153))))))))) (q (q (q (q (q (q (q (q (w 0x236a44ec2351139 0x8d447d48db846a 0x23fe11a88fe91f7 0x231244ac2351129) (w 0x8d400548c5846a 0xa7611a829c8017 0x42007c235001d 0x8d43cf4011846a)) (q (w 0x25c611a89708f3f 0x25ca4bac23512e9 0x8d44664973846a 0x256611a8958919b) (w 0x25da06ac23501a9 0x8d44db4977846a 0x279611a8a56936f 0x2942425c2351095))) (q (q (w 0x8d42924a01846a 0x8d611a88488a4b 0x83a424c1090c99 0x1a0a107c1d104fe) (w 0x4433446838016 0x276434f4a278016 0x28e6008864c945f 0x10a420f8a010016)) (q (w 0x44007866e9403 0x161436a4a3d8016 0x292e17c87fe948f 0xcfa528c343068a) (w 0xa2c14b88a90ffe 0x148446b429794a2 0x3c3414a5180ea 0x79c5184a578022)))) (q (q (q (w 0x212c19d4a318a3a 0xbcc4254a59863e 0x29860d58867109e 0x25de17e897710bd) (w 0x18a600580110c51 0xbcc3ff884b0685 0x70c531c84f0602 0x29a619589d294cf)) (q (w 0x29be15f8a6b912a 0x28e6005800f1471 0xcac538c3290475 0x1ab623386ac94e7) (w 0x28ce27e8a330d31 0x2942537ca6f0e15 0xcac0bf4a5188ce 0x29d62a3858282ff))) (q (q (w 0x15ea53bc2f70af5 0x161c3c34a6b94d6 0x29fe4ec86a494fb 0x8ea540c0910141) (w 0x2742541c28f0536 0x6cc37f4a8581ee 0x3dc0c18a5a950f 0x70c0db86e09513)) (q (w 0x2a3613f83329517 0xeca547c02b0d7d 0x16143be4a918a42 0x2a5602483849527) (w 0x15e42b4826f1129 0x9be29d842b0b5a 0x2a5e25e84bf1269 0x2254541854d0ac9))))) (q (q (q (q (w 0x15dc2bc83df05ea 0x3c0094a998a76 0x15ea54dc00b0022 0x12fc2b14a9d912a) (w 0x29bc54c8a9f897a 0x14842b34a6f8e16 0x12ec5354aa18866 0x2a960ee82b09547)) (q (w 0x5fc53b42df85be 0x1bec36d84bb0932 0x3c3144aa78e9a 0x289e0078a268c53) (w 0x59c09ec13d14b1 0xfa4151808082cf 0xc7c0b381630676 0x2a1c3b84081827a))) (q (q (w 0x147c425822a827b 0x8820b1c1eb14f2 0x15820b3c20700ce 0x108c26d42a38a3a) (w 0x42408587a0863f 0x39443080808677 0x1484524408185f6 0xfa62a7856481cb)) (q (w 0x218644a8575051e 0x1aba524c4bd0f29 0xfc3d04a598342 0x14d428e84f2950f) (w 0x294454c836e89e7 0x9a444a8a429553 0x1d428f82270456 0x19c326422783d6)))) (q (q (q (w 0x1654254406780de 0x12a61ba861c84d3 0x6cc47d824d0689 0x23ee0dd89d88a3f) (w 0x28ea521c1eb09e5 0xa3c47741118222 0xd7427a4a3b8a9a 0x12dc3ca4aab8a6e)) (q (w 0x12fc5244aad8966 0x2abe1948a829493 0x2142558c0b3057d 0xbc417f8ab38a9a) (w 0x1a7402e8394956b 0x1a7626d89d90826 0xe12424c10b1091 0xff61d983b707fa))) (q (q (w 0x8ba55bc19f0d5d 0x221c528422f84c2 0x1e5255cc4330d5a 0x16243fd4abb8846) (w 0x2afe07e877a957b 0x1e52560c42b0ad1 0x62c08c4ac38966 0x1341b883b0958b)) (q (w 0x62c18b880c958f 0x213e178884e901b 0x2b260da82f10689 0xd0a427c1b5109d) (w 0x6d442783250516 0xdec1bc83b8909f 0x24e04980a49597 0xa3614c828d0475)))))) (q (q (q (q (q (w 0xa663698a610f1d 0x1fbc27e89930a91 0x1c4c082877a89fb 0x16b62d68a489327) (w 0x22a44bc311112d 0x3dc562408b80e6 0x12f425f8a26958b 0x175c32c8032959b)) (q (w 0x76427286570ca2 0x2b464f887fe959f 0x46a451c1a11145 0x6cc37d4ad38bd2) (w 0x4a6034812895ab 0x150e278854309ed 0xd8e1b181ef09ed 0x2b5e3a085150fa9))) (q (q (w 0xbcc47f895910c5 0x1414394853511ca 0x1d7428a873290c7 0x2b6e431874495b3) (w 0x1c4a56ec8e50e19 0x10cc3684adf81ee 0x2b8647287728da3 0x18ba571c8e50fa9)) (q (w 0x2b96008800b001e 0x4f607e80f70279 0xae2301c1810c05 0x141c3af4ae78bd2) (w 0x2196432877295d3 0xaca575c50f0f15 0x14f45384aed8b4e 0x2bbe14a856694e3)))) (q (q (q (w 0x2bc629e82490ac1 0x1392465c2951195 0x195632a8af38a16 0x1352546ca8d0ac9) (w 0x2b9220fc41f0972 0x47257ac4bd097e 0xb4c185405380a6 0x2be60e982b095ef)) (q (w 0x2aaa0a6c4770299 0x142c18444778a36 0x1da628787688613 0x2ae228bc5171355) (w 0x3d440649ab88ce 0x2aae05e8a88901b 0xca55cc50b159d 0x1424277403383b2))) (q (q (w 0x2060d3808089df 0x166255ac3031569 0x12f45264acf80c2 0x7dc47c4afb897e) (w 0x10842a7856695fb 0x195632a85ec95ff 0x160a371c6e31219 0x2abe2a58003155e)) (q (w 0x16ca580c65d0a01 0x4445284b038b52 0x4fc0be4aa99552 0x267625b899c827f) (w 0x234a113c2271551 0x11cc2c14aa985ea 0x9bc2b084a104d6 0xc1c4d085350a36))))) (q (q (q (q (w 0x9be47288950a9a 0xc1e4f2826b0acd 0x12cc3cf80110d05 0x2aba341c4b70943) (w 0x16b42c14b059492 0xafa2d6c54d0656 0xdd43f74b07912a 0x1d0c28387449613)) (q (w 0x143c3eb4b0b8e52 0x2ba43ae4b0d8e82 0x211e42387d68ebb 0x1b324d5c1ad1355) (w 0x1eb2574c6cb0a0e 0x1f82587c5130a0e 0x1eae58787ab0a1a 0x89e23389ab044d))) (q (q (w 0x18a24d5c05b0d5d 0x15da588c48b0936 0x125452047a38f46 0x9440fa4b13890e) (w 0x1e52448c2231122 0x8ea58ac48b0936 0x126c54d4b1784d6 0x12643734b198916)) (q (w 0x12d421f4b1b8922 0xba42ce443f9482 0x10d41db4b1d85b6 0x2c861798958963f) (w 0x41c164803b08bd 0x2c8e24f8a768077 0xd1a10ac1d90429 0xda41b2800f0022)))) (q (q (q (w 0x25ce4b98458964b 0x14a1c9c3d10725 0x127c455405381f6 0x60e980009157) (w 0x67c50241d383b2 0x22e607e88b8940b 0x2c9e1dd83bf0981 0x1baa046c08d0141)) (q (w 0x2cc06e82b305c2 0x41e08389369653 0x2c00883471469 0x43c1e6842d001e) (w 0x118c24885b109be 0x28d6059845a926f 0x2c7405c80c70b2d 0x2cae41e8812963b))) (q (q (w 0xb6417087fd0af5 0x2cb658a84548ffb 0x1814199827f0006 0x204c48b88090166) (w 0x2cbe3bd8521062e 0x14ec16a8a4902f9 0x15ec4f2833b0476 0x5f647387a30aee)) (q (w 0xcee24d8b051629 0x5f629085ad02fa 0x5f60be8b2f0e25 0x239c3d181f50455) (w 0x14840018b151342 0x29242c145ad80ea 0x2cbe29d8553160b 0xca4597833b0aed))))))) (q (q (q (q (q (q (w 0xa3c5418b230396 0x5f429085ad054e 0x5f63fe832f055a 0x14b40ec86550e71) (w 0x72e4d085770fce 0x1b4c3a582a50b59 0x9742a4433b8f1e 0x268457f8b1484bb)) (q (w 0x2394179895911fe 0xce41f445ad8a36 0xeba32ac8ff0aea 0x27ac07087a100d2) (w 0xebe1f1835f143a 0xd7c1d78b1508a5 0x7cc16143af95a2 0x2cc60638356965f))) (q (q (w 0x14b42bc82d90561 0x19fc2d381d904be 0x114a599c50f0ad6 0x15042bb4b358916) (w 0xd2c23d84528a83 0x1884322838f0996 0x150259bc63d0c72 0x150625f8a49162a)) (q (w 0x46259cc1fd0b51 0x2cee07e81fd1606 0x294c16482e9045d 0x16cc43988090566) (w 0x2f407e81190b6a 0x1f9c2848b36845f 0x1914265847b1342 0x1abc22f84190c72)))) (q (q (q (w 0x298c3d981bf06ea 0x44c197820d0676 0x1bd43898187095a 0x974393433b936a) (w 0x117c3f3837903b2 0x1ecc32d85a1075e 0xb242d185f70bf2 0x41419d874b03fa)) (q (w 0x1c4c25687ef055a 0x1b04063803284bb 0x17dc43985930cb6 0x164c4f1433b8bea) (w 0x31c1ab838b0bda 0xcec08387310702 0xe2e0fe81d90a16 0x26842a089f91629))) (q (q (w 0xc9c3a5838b0fce 0x44c3bd825d0532 0x26d437a832f0fde 0x167c17482b284bb) (w 0x21cc52a831b0632 0x2f454285b50b66 0xc7416782b28533 0x294c16482610532)) (q (w 0x16d42d988731012 0x65c3bd80fd0232 0x17fc12e86d3017a 0x1a3c34686930bfa) (w 0xcbc4da858d0dea 0x1bd212ec7f30ada 0x2b1454280b310de 0xebe18b8a550b66))))) (q (q (q (q (w 0x2c122a0c0fd1395 0x15dc2a6832b0a76 0x150437a849f14ee 0xebe3fe83af0e26) (w 0x2a142da88731031 0x1e3c1d7877a8bdb 0x27ac01987e6875f 0x5f4059801b0e96)) (q (w 0xdd43d982b30562 0x164c32d85a108be 0x17d42fb85f910e6 0x12b40c881050f2e) (w 0xe3a2fec7fd0986 0x169c30f82b301a2 0x104c265864f0c92 0x14f42b085650a0a))) (q (q (w 0x2794541823b08f6 0x152c2c1832b0652 0xf343d9879506ea 0x29243fe84c302fa) (w 0x3464c185fd0e26 0x152c58a84790f29 0xb1a0bec9830b06 0x4cc0be831108ba)) (q (w 0x17bc40485a502a2 0x16963fe82b30bce 0x1cc62c1854b1659 0x196411c820309f9) (w 0x189430d85fb1033 0x1ecc1a58375071e 0x15844b584570a0a 0x2c5429e854b0aca)))) (q (q (q (w 0x2794541823b0916 0x31c398832b0652 0x13142d280b30172 0x292406884c70956) (w 0xebc36985fd0e26 0x1e3c0ce89830fde 0x109c35740d184ba 0xccc12482870aca)) (q (w 0x202429e86050af2 0xcac194896f0476 0x2c542a585830622 0x674068874b0396) (w 0x17f43898a490ffa 0x1e3c3f783af0da6 0x1bd2068c98304ba 0xebc36980d11416))) (q (q (w 0x2b72068c77b04ba 0xb2416c84fb100a 0x21cc40486390566 0x296c2da85b30a0e) (w 0x22e405e81970232 0x97c1578a5a8397 0x15e4376852d0a0e 0xaca12ec2d911ca)) (q (w 0x100458c43af8bd2 0x10064d085350a3a 0xf1c18c81dd0bc1 0x169c32c8a550562) (w 0x15ac33f86730bf6 0x2dc20086ed0a0e 0x63412e89550182 0x26d40e586f10dae)))))) (q (q (q (q (q (w 0x812255c2a51172 0xba416d803b0636 0x202431c8a550b52 0x2a1405e85b312aa) (w 0x1c3c37784ad030e 0x1b6a01dc8b90fd6 0x26d401d81cb0956 0x15ac4e4895e840b)) (q (w 0x72c28781fd0dae 0x1c3c55586ee8397 0x26d410281cb10c6 0x132c1c486c28397) (w 0x192c29084e308be 0x19f42b386530c72 0x152c50e86750ce6 0x14f4526856b0ffe))) (q (q (w 0x122c57486cb0a5a 0x15ec472857908f6 0x15aa102c2a51306 0x16a433a845f09f6) (w 0xe262f388730c72 0x122c2ba8a2d1499 0x153415980b308aa 0xb6418088ff0ffe)) (q (w 0xe244c182a5040a 0x7f453642058d9a 0x1ae4262c50f0957 0x12b40c38105040a) (w 0x72c36686b30d6a 0x141c3f14205936a 0x8bc16c87eb11ca 0x2f40cb8a5b12aa)))) (q (q (q (w 0xfbc2a4422f81fa 0xf343728a9b09de 0x165c112866b0a42 0x30405b804d03a2) (w 0x97452d811d0562 0x8e42d385bb1306 0x294c3398659078e 0x19fc2fd82c903ee)) (q (w 0x100437685070ad6 0x97607e89b5054a 0x1a5447f80911055 0x9740c081a10682) (w 0x19fc2fd82c903ee 0x100437685070ad6 0x3f419389b5054a 0x8bc37784c50db6))) (q (q (w 0x2460b689b501fa 0x23fc526848b0af5 0x160a12ec54d0a96 0xc9c048825d15f6) (w 0x25a048c983040a 0x7442c1840d02ce 0x23fc158854d04fa 0x7dc188833d05b2)) (q (w 0x19cc2fd85a91026 0x6fc15281050cfe 0x24f419e416794c6 0xe8421d42058af2) (w 0x159c22b822b143a 0xac42a680b303a2 0xb6447f83350566 0x59c2b58505040a))))) (q (q (q (q (w 0x260c1528a63037e 0x1d0c4be85de84bb 0x132c1bc84430e8e 0x192c22f81fd03fe) (w 0x19f432986390b52 0x14b42b586750ce6 0x23942bc847b1616 0xb6417482db0af6)) (q (w 0x7744f587428743 0xdd43a3859d0e76 0x7f40ff83190b2e 0x16a4409823908be) (w 0x19cc2fd86390cb2 0x1006082856b0cfe 0x100439689eb1615 0xac405980b9018e))) (q (q (w 0xe2412e83a10566 0x130c2568187020a 0x15d4379836c8743 0x115c22a84f30222) (w 0xacc15880b303a2 0x14d4386411185b2 0x15ac28285070ac2 0x153408888730cea)) (q (w 0x260c152820511fe 0x2394220870c8223 0xb6e16c82e905b6 0x27ac174c8f90e09) (w 0x1ce4159870d0166 0x19cc2d3865905b6 0x143c0fe856b0cfe 0x4461d081110df6)))) (q (q (q (w 0x14142068a07012d 0x7dc2b5858304fa 0xcd42d486750a9a 0x179c43981bf11fe) (w 0xa9412e8a63040a 0x239436087e0812f 0x9763f582d9163a 0xacc15880c70001)) (q (w 0x7e418c825d0e72 0x16a44098107088a 0x19fc33985fb0b4e 0x25c3a28adb0ad6) (w 0x4443f589090e1e 0x131436d40018986 0x1bbc36b8105012e 0x64da84c30002))) (q (q (w 0x12f42bd88590b05 0x260c3148b11012f 0x1732083c32713de 0x260c2bd88e50916) (w 0x2bd44f585cc8223 0xacc0bf80b3097a 0x2ccc08882d911fe 0x169c19389ef1306)) (q (w 0x19fc2fd82c901e2 0x23e40fe850f0ad6 0x143c0fe856b0ce6 0x28f4245809682ff) (w 0x260c530810702fe 0x419389ef0356 0x2cc43740018122 0x2465558a5b0dc2)))))))) (q (q (q (q (q (q (q (w 0x27ac16c80b312a9 0x14343c4878111ca 0x4140c680910a0e 0x139c23f82448123) (w 0x104c3c484cb09c6 0xed40c3834b06be 0x1d429086e10766 0xdd422187811416)) (q (w 0x192c22f837106f2 0x19cc33e86530c72 0x12b42b6856b0cea 0x2cc1594097820a) (w 0x23944f582d902ff 0x141c28687890f02 0x19cc59c8736848b 0x1afc122856b012e))) (q (q (w 0x12b408283890122 0x15ec0a2830a8123 0x24d424584790f46 0x2a5c5348b2313de) (w 0x23043c040979306 0x15941a584130842 0xacc05984570492 0x19fc33e85a70c46)) (q (w 0x2bc416c85050ad6 0x24d429e854b0af2 0x2794194848b0476 0x1c0454b8a69012e) (w 0xab4000878b0122 0x2f436f40019306 0x24616c82b30d7a 0x812122caab0dbd)))) (q (q (q (w 0x169c048825d854a 0x23fa16dc56b0cfe 0x14142838ae110ca 0x24216dc2db054a) (w 0x1af2048c67f0b4e 0x1cd21b6c9b5048a 0x26d416d836d0a1e 0x26c426542db8dfe)) (q (w 0x24521b6c47b0aea 0x15dc22987730a5a 0x194c325836d1342 0xde62b586750cfa) (w 0x122c2ba8a2d0981 0x48c07243a18b06 0x273422a898d03ea 0xe844d0857708a6))) (q (q (w 0xcd418088ff0a9a 0x3961528a63040a 0x23fc4ac854d06f1 0x76412f412385e6) (w 0x23942bc87730a5a 0x39439a850f0246 0x1bfc36f84ad030e 0x26d415684c305b6)) (q (w 0x29a2091c0010eea 0x289a1bcc8ff159a 0x260c1bc857b0916 0x4091832713de) (w 0x3442c580010ece 0x34603a888a8003 0xcec3d985ad0fcd 0x1d2c0fe85a30592))))) (q (q (q (q (w 0xebe1d789d08247 0x141413e8afd0f65 0x158420184210c8a 0x15d42a7865506da) (w 0xbcc4ac88ff162a 0x3dc05e89548803 0x131e0828b3888ff 0x1164284834b0c39)) (q (w 0x1abc3f3852d0832 0x6fc09289a10aee 0x8141ba83350802 0xa64369882114c6) (w 0x1fcc21e84ad030e 0x1fbc3bd89b50dea 0x23fc4984401854a 0xc9c52489ef14d2))) (q (q (w 0x100409144f39306 0x13cc38984ad020a 0x16343bd87ef0d26 0x1bd419780010ada) (w 0x65c59d4123936a 0x4141c44401817a 0x72c15986cd0d6a 0x72c16d87748397)) (q (w 0x129c1cf84590166 0x15342c183a10ace 0xb6426188ff0ffe 0xa9429082db8602) (w 0x24221c4c4c308da 0x169c2d4816705d2 0xba62b5867f0ce6 0x1a7c42284190951)))) (q (q (q (w 0x7dc17487750ee6 0xd2c4c6802d0442 0x268422c852d0f56 0x10f42a683a10aee) (w 0x1ffc47f84650986 0x4940df82f31096 0xe241808a63024e 0x2cc0e5412584ba)) (q (w 0x129c2b584590122 0x160c1d085050746 0x1ffc4ac854d05b6 0xb6418082f311fe) (w 0x722048c9b50986 0x1ffc102833f0552 0x26d404885790a7a 0xd0a048c4c308da))) (q (q (w 0x159c50e843b037e 0x15341d089a10a46 0xbcc47f87ff12b2 0x260c23284c30602) (w 0x131c1ba873a824f 0x72e31c810508be 0xb6e35584190f59 0xba634b84190e09)) (q (w 0x72c34f84191089 0x129c26582db05d2 0xaa42a980950b06 0x11ec29e87ff040a) (w 0x10f4093857b0af2 0x19f43258673136a 0x244232872d0ad6 0x7f447c4091824a)))))) (q (q (q (q (q (w 0x12f457a8a3d012b 0x27bc47f837914d2 0x2bcc51e4125864e 0x444245852d03b2) (w 0x194c092857b0af2 0x1cb42b586750ce6 0x41c19389ef1306 0x2a6c2008a4c824b)) (q (w 0xde453484bd147a 0x49e19389ef11fe 0x4442458b331479 0x49423281270af6) (w 0x27bc4c189b5020e 0x8bc5264125864e 0x29a425e8a9b024f 0x5b419788ff06f2))) (q (q (w 0x289a16dc32713de 0x15ec2458b19024e 0x26d41978a6105b6 0xc9c4f7898302da) (w 0x40918091024a 0x48e46f856a8123 0x3f42624125820a 0xacc00d80a8824f)) (q (w 0x23e422f81050562 0x19cc2d386390cb2 0x1d9a00dc3750cfe 0x1e2c38084ad0396) (w 0x2bac2b5867308ca 0x3343c440a98e6e 0x1b840598739093e 0x3dc0c6847f0232)))) (q (q (q (w 0x169c05486bf08da 0x2bac2b5867f0b76 0xb6438084c30e6e 0x72e09287668153) (w 0x1c043c583750a1a 0x159c1cf845885b7 0x29dc147854d05d3 0x255437080b3093e)) (q (w 0x148407b818d08fe 0xb6c41f87810d7e 0x12b421e82d90152 0x1e3409240a98e02) (w 0x141c01d42db8a26 0x20fc35f8aab15d6 0x1e24370876705b6 0x2a42bd88e5093e))) (q (q (w 0xee21e8701095a 0x192c163845d0995 0x19fc33e819b0bf6 0x104c213856b0d42) (w 0x92441f85650a1a 0x24d42bc86bf0a96 0x11ec245853d045e 0x2c8c4f2823b0dc2)) (q (w 0x29a418883290f16 0x5b454b80970ece 0x10f42c589830076 0xee0488001055a) (w 0x25e082889b0f2d 0x1e3c3f783750ef6 0x27c14440a98e26 0x86c16f85e30e42))))) (q (q (q (q (w 0x179c1c085c10666 0xdec2fc86050b66 0x25c4098ab914aa 0x9643f3852d062e) (w 0x29dc4d085770ef6 0x2dc06086f5093e 0x208407b89550bda 0x1ff421e87ef0152)) (q (w 0x12b40c887130f1e 0x5f204bc78f0e26 0x1e8c4f2823b05aa 0x8e41a88202813f) (w 0x187c1c784fd138e 0x191432485fb0cb2 0x2062054c3750c9e 0xd34134417d9012))) (q (q (w 0x186c1ca838f00a2 0x169405c80c702fa 0x1f9c35780a906da 0x13e42828413084e) (w 0x9241268af10aca 0x27bc18883290476 0x11342ba83ef0a96 0x1fcc04f847b162a)) (q (w 0x1dec2a0882106ea 0x2c8c37a819d0ffa 0x29243f7843d14d2 0x29c44f740a99306) (w 0x29a405489310af2 0x1e3c4c180971492 0x600080910076 0xee08283750245)))) (q (q (q (w 0xba2048c39f0acd 0x296c39980b30a42 0x208c3aa86bb0782 0x1fb4082875d0076) (w 0x15341d0874f1342 0x256411d84ad030e 0x1bf436e875f0ffe 0x15b417e830105e6)) (q (w 0x25e4da84c3087a 0xaec37e8a170e65 0xb5c0a4800903e6 0x1ffc152829312b2) (w 0x14f4472856d040a 0xafc3af40a98af2 0xafc41140a98152 0x9f404782088247))) (q (q (w 0x2bfc20685210756 0x160c0e484c1086e 0x5f6149854d0682 0x47415285211321) (w 0x19fc16185bb0e66 0xf0412f856b03a2 0x25dc59741918a0e 0x6420cec5790a7a)) (q (w 0x67437e881b031a 0x524004800d0416 0x22e40be823b05ae 0x1ffc091846d151e) (w 0x14b4472843d0ada 0x130c05485790a7a 0x8ec0a482d68323 0x1eb40ce817d0012))))))) (q (q (q (q (q (q (w 0x2a40c881230ebe 0x14f447287ff087a 0x97a054c4c30af2 0x1dd43b982c303a2) (w 0x2c0ce41238e9e 0x12b42c186fd0a96 0x1ffc09180a9094e 0x122c227852d0a7a)) (q (w 0x25c2bd857911ca 0x96a04bc983136a 0x1d7429680a98696 0x26843f6857708a6) (w 0x8ec3ff854d0742 0xbf418082f312b2 0x131c33941238ada 0x9743994149942a))) (q (q (w 0x15b437e881b0292 0x5f626181230af2 0x5f40c8c9771235 0x5f6261812311ca) (w 0x23940be81910ebd 0x1d3a0bec4c30246 0x48c0be88e50322 0x162c00084c3012e)) (q (w 0x1afc4c08458812f 0x48e3c0883f073e 0x209422a89810d7d 0x1e0429085670246) (w 0x41421e83a10076 0x1cdc14785070a9a 0x48e44a87010292 0x5262b587990cfd)))) (q (q (q (w 0x5220bec3510701 0x130c28381230622 0x21d43708187095a 0x48e3a88701020a) (w 0x1cdc28d85a30f01 0xe8450e828f0abe 0x14d42a68701020a 0x6464c1848b126a)) (q (w 0x146c31c89b30f01 0x9ac1b685610c8a 0x1e244a885350322 0x12b4261856d0246) (w 0x41443a86e1030e 0x1d4444a854d0e02 0x14b420441238f16 0x1d4447287890af2))) (q (q (w 0x25c3b381230f16 0x29a204bc58b0002 0xbcc52b823b097a 0xc9c4f782fd0602) (w 0x252425384ca8247 0x278c2a386170b06 0x138c11c87271216 0x175c32986590c96)) (q (w 0x19cc33e81db0bf6 0x285412f867f0cea 0x41c334850703fa 0x44005819b12ee) (w 0x36c0078a3d14ae 0x11ec2458b190a5a 0x15ec2bc871d0222 0x10f44c189ef0246))))) (q (q (q (q (w 0x228a06dc327136a 0x79415e410781fa 0x25c00080da8223 0x48e19489ee81b7) (w 0x29a42458971126a 0x1d444c18a9714d6 0x42c5809701b6 0xbf4472891a812f)) (q (w 0x16bc14040db92ee 0x4dc1fc80350112 0xa1c0b8817308be 0x17e419985c10b42) (w 0x7f4263890d0c0a 0x1fbc01ac317020a 0x1fcc16c889504b2 0x21d437a8187095a))) (q (q (w 0x1c4c3bd878f0e96 0x1524172898e8113 0x5cc09b8267006a 0x196c2e0872702e2) (w 0x7f448685f70bf2 0x1f9c3f78317020a 0x22449888e507de 0x61c25687f30e96)) (q (w 0x1dec43a86f50e26 0x263201ac78f0ec6 0x2094258845908ca 0x1484048408981c6) (w 0x24622c845508da 0x16cc56281738166 0x15da0c8c6d314aa 0x2263b18a430112)))) (q (q (q (w 0x108431c89b30f65 0x2c541b688610c8a 0x21d437a8187095a 0x1eca0cdc2f51506) (w 0x6420cec6af00ba 0xc5c082819b0112 0x153417a8a830ef6 0x130c389878f006a)) (q (w 0xd63f78763112a 0x2b12044c8b30ec5 0x1b4c52a85b31562 0x1d8c3bd83170112) (w 0x1c4c06d878f006a 0xd604b80010ec6 0x8ea044c041011d 0x29ac5348b150246))) (q (q (w 0x23e4c183051492 0xd400080970ec6 0xd64c684588003 0x25e29e82490ac9) (w 0x1ad2055c0ab0e49 0xcb20c8c10501fa 0x27920cdc2310466 0x1fd436041db8656)) (q (w 0x2bcc32b85d70b4e 0x7f428581d91572 0x80e2d3873883e7 0xe52104cae7023d) (w 0x2c04164422f8be6 0x99e1f2845a84b3 0x1f5c375838b0ee1 0x1a3c3ad87410faa)))))) (q (q (q (q (q (w 0x133c2c142698d26 0x1ffc4ac854d0686 0x15ec29e82f311fe 0x26d41348a370922) (w 0xa0600880ec84fb 0x27342c181c30966 0x1ffc4ac854d0686 0x26d44c188fd11fe)) (q (w 0xbcc51b853d0bba 0x26d413484910af6 0x195413c426984fa 0x158c11d8ad1143a) (w 0x15e451b848b05e6 0x14d44c189f11342 0x9f60e1893684f3 0x15b42c7827904d1))) (q (q (w 0x1e4a134c32f0002 0xa0213cc49110d2 0x9e433a42818016 0xaee28a82798ad6) (w 0xbcc47f895907d1 0x1dc40f987d685b7 0xb6438b42e58a5a 0xba6000875b03b2)) (q (w 0x2b5c17482e50af1 0x43ad87410faa 0x1c2c13f871e85cb 0x152c50e89ef0aca) (w 0xba4188895285d3 0x1f5c586877103fa 0x127c24586eb0ac6 0x260c17285351342)))) (q (q (q (w 0x1d6c3ee87410f0e 0x250a172c2690002 0x2a9c39a82e9862e 0x53c4558155021a) (w 0xb541e6830b08c6 0x1cdc2598a1b0b9e 0x1b2a086c4910ada 0x1f841e68463024e)) (q (w 0x9e425985cf0ee6 0x14f45858491021a 0x173415d8628821b 0x160c291830684f3) (w 0x177425b854b08c2 0x9e415dc4230922 0x9a451b853b021a 0xc5c4d4410d85ca))) (q (q (w 0x15ac35d874f0dfa 0xf341858463115a 0x12cc50d85cf05aa 0x260c3d182bb14ae) (w 0x9a40868ad90ea2 0x1dea086c2e50922 0x28dc29687ef03e6 0x4343f387630e96)) (q (w 0xb94248857b05ca 0x43617284911342 0x1162134c2fd1235 0x1aa2054c0e30152) (w 0xe7c02d83a315de 0x115422c811d08da 0x296c33f80b30b76 0x1b240ca80fd0ad6))))) (w 0x1f7443a86eb0152 0x15dc296854d0ee2 0x279912a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,139102515896407),(1,127557242003632),(2,25389360799403214108672004),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(13,513163091370041355009454434155201957265439),(21,869278299288141848),(24,11437373169105750794247),(25,886454532439467932373360123908),(26,71637267518373419589730436),(27,1612345848115683335),(28,1697874653382606856),(29,299612925378824672266926088223),(30,128450951049373550557331463),(37,8265100717857529208985),(41,10330568516987066195975),(49,21762140573662811898560516),(51,9297920205609078169724),(64,7121258456903845126292),(65,1067447680156934276),(68,4422080338314966267830386014953607),(69,4706034071859284608588584395726993),(70,53199193144125146398785671),(71,1139527815861100664),(72,589327166663266186006965190804),(73,62871780364728738858016904),(74,124825428261896389149515817),(75,1139541561568633005),(79,76472749435903051035951224),(84,544757999263872271912715223141),(85,28412155085388391460806675),(86,972865490711109768),(97,12544240884268098854917),(101,1387155418031398917),(102,1031445275242733716),(103,1612345848115896367),(104,905329639316308121),(105,7859209275848755560580),(106,12953493664),(109,16980123829),(111,8412674674845252124825),(114,5132004292151325909080880557834393),(115,8117540287063193264261),(121,1787959290313760772),(124,1396149973036556313),(131,84628386433217748785111057),(134,1139527815794065495),(135,1013430876934627488),(136,103366241132713),(145,13893066911),(146,36573843389496062548303903),(147,4464575984431777783833),(148,7416311777694326096007),(151,170977615183892),(158,7121168344774290382871),(159,67103463518288104782012566),(160,999920078253432979),(164,544992733677674518),(165,1013431975707672733),(166,1004404982089474194),(177,8449514115399096279176),(179,513196989726540447825858217567643178016799),(185,589327166663266186006965190677),(189,4095654615407280095278),(190,14499595745634877063174),(191,169334790389813),(199,1013430876330598560),(200,711652309847171095),(205,105565935476894),(206,900799098364567561),(229,475405548928975521623812079647),(230,9335065929974206136480),(231,1013431976445812881),(233,421967749017621098016838501415330152333316),(237,139102986428575),(240,10773132750418941878276),(241,762601289559132618884565319686),(249,3984960646211910934569),(253,2150079035656061487387155575750660),(257,1950114168015593513),(258,139101174464688),(260,18135842811238431282331656),(263,10921269719486788083750),(266,732891939054826197901231071257),(267,7969952816526467080339),(268,11437373172956054994975),(269,10330568530181138620424),(271,213856219611140),(275,76472860080332098667618457),(279,257515709381291294091886379016),(282,1013416030843027613),(284,13208337187767973240839),(285,12483674284),(288,589428548463732511108972005697780283940902),(290,386273866100396598490600562713),(300,3837386676579804168214),(301,544994935519879236),(302,139101174464681),(303,544994935452770340),(307,8744747601617900642452),(308,1139536063003795624),(311,9335083948771231998133),(313,123708548309145),(316,2821349197172975493594338436382261075430088745),(318,1139534415078629529),(320,65894058146388948857061525),(321,8412530502476195242009),(326,102266461036689),(331,106115020169376),(332,1012666991879642048484719435801),(334,106115355779217),(337,1071986469055627433),(347,169878237790230),(349,9335079445721427599528),(357,93695551328666361425813529),(360,1950092727538901018),(365,9335115465172194959549),(367,1387164214929825837),(372,4464580488032076357663),(376,106115557081245),(379,139100905914525),(386,16980025517),(388,13134545706772720951337),(399,1013431976714690720),(401,7969862721992052097160),(413,93997782959210404992327709),(419,108311694327940),(420,109411205955716),(425,6896281739058667973788143892611076),(426,13208868660353900011558),(427,1387164214124249093),(433,1044961021121699973),(437,954875284611965060),(439,1026937276964839556),(446,12027736547755672788998),(448,216055242866692),(449,13423403142),(450,13826056326),(456,812155164550267817068918784008),(457,99135754496000829826842632),(471,18135842788718783878053908),(476,32039854985043494433767428),(478,112709740839044),(480,36573806527533111514046489),(481,113809252466820),(483,1612345848116011055),(484,120406322233476),(485,4706083583113257583045430704406660),(486,1139531116745236680),(490,13134550210374026240036),(491,1639378441399214124),(492,99135754491495030974652441),(493,130567973429475023482552332),(497,1031441426146336915),(500,1062963875161702575),(506,1612345848116158543),(510,8560262138234817020038),(516,6936790989775047549029),(526,32040076400018327283007504),(527,8302025743848468717727),(543,4564086918519580829665097334063188),(544,886396201694690895436865437737),(547,3911092592480805240836),(549,12544240884268099248148),(571,125907840344228),(592,8302039249149591191604),(597,4464580496827498176534),(599,14942340133497879494687),(610,544992183451983894),(611,15237474523478155927583),(628,1603340298196131876),(631,13208364209366677250121),(641,108202919607636518030991401),(651,13134536690777708732457),(655,1013416030842953887),(658,981897982156251301),(660,99135754491495030840434713),(661,36573843357958767911313428),(665,1071984268623061157),(673,76473118411307575420452996),(674,1135037413527748780),(676,201218077605934),(683,8818485025670910410912),(689,1008926177124515936),(702,1031448024021803144),(712,224851335888900),(713,3481897),(714,218254266122244),(715,222652312633348),(716,10330568524683177787400),(717,123709823377553),(718,1819512527466643500),(719,1842030525603495980),(720,3514711),(721,31133308234815862091358230),(723,3547445),(724,227052842434582),(725,15973728319),(728,1013430875927609497),(732,3514649),(733,3547417),(734,9297848145814540156980),(735,3547421),(736,3514655),(738,1008928926910234782),(740,8302030241949530955840),(741,7261360160767892013333686882713604),(742,1026940575633997924),(743,1013431976714739913),(744,2109531549725444853037173026586632),(745,648565628093014025),(746,10330316306611169271816),(747,3547433),(748,1769972933713313868),(749,1783483730447679532),(750,123709823844559),(752,51509735027116656698609248628595900420),(756,2531609),(757,3121461),(760,197366028484630),(765,3547447),(767,3187055),(769,869298093987192865),(773,3547457),(774,3252549),(775,7121298999746992775313),(776,207261968801828),(777,31133566489232894025056278),(778,1139534415078301844),(784,3481929),(785,3514697),(787,80273342496875),(788,981897982156013608),(789,1783483732595425356),(790,1026900988382969956),(791,900800198816596040),(792,954843394345042004),(793,105561505857633),(795,3416405),(796,3383639),(799,3468379737511575207961),(801,864771401797632064),(803,15348127970173423058976),(805,3514721),(806,1134987379439861884),(809,3416421),(812,3383655),(813,3481959),(814,2941239),(815,120960776314949),(817,80273342496854),(820,80273342496822),(823,80273342496870),(824,684627416702812184),(827,3449209),(828,2892105),(829,3088743),(832,1008886589873487968),(833,1013432525396541492),(834,3416445),(835,851279296895164548),(836,7969952819276588228756),(837,1139541563179573456),(844,13208413748962578186278),(846,446487854440892394858394615137693715562521),(849,657604719426961424),(854,1013420430365892761),(859,1026913079789002789),(864,1387164214124421140),(871,11437850625441566220312),(872,1139536614907257008),(876,20737630312),(881,1764730586463366487359115437015071),(892,8302025743848468652185),(897,711649014467035166),(904,14647106637931078631428),(907,544992733543440420),(908,13208413752811003355174),(909,1013430876733251744),(910,106115489849489),(911,26296534901074886576562205),(913,1135034664748851407),(915,13208364209366676987945),(916,125352446599209),(917,1823973793681547270),(918,109962438058089),(919,544992733543440404),(924,1387164214594281513),(932,9335065917328211706009),(937,1134992872366907445),(942,1026919679208005684),(944,1396220893684228121),(948,89464975227449398050234376),(956,869283249305419806),(959,1026920232118288521),(969,1878056573977665577),(970,119860593524856),(971,1396163717603188767),(973,125906229469332),(974,1071984270032773325),(975,123710025072775),(976,80273342496888),(977,16980345005),(981,125357748330601),(984,1134999473195065384),(992,1135006070264832052),(999,8560302678878136615108),(1005,8302039249149590962200),(1010,421967749342139651675265228200134635069444),(1020,8449581677641186459844),(1023,12953575596),(1024,28412966809682178847457288),(1025,3579060201952221798408),(1026,12618009843414641926169),(1027,1387155418501259289),(1028,3383607),(1029,8301994206003068993669),(1030,3136239256746529644569),(1031,10330568524683647590420),(1032,207261968801812),(1033,1396163717401862175),(1034,972894630990749829),(1035,1387141674135953433),(1038,1067469668241670228),(1039,8301994206003069091976),(1040,977347095474798616),(1042,990910679572979865),(1043,725145517147291678),(1044,11400380605617169367072),(1046,9298059812248247607377),(1047,1013431976714764489),(1048,7121159369465303056526),(1049,8006643616846426308648),(1050,139102986444981),(1051,139102986346669),(1052,977365238222061640),(1053,977365238222078024),(1054,1400675013476393001),(1056,1062975419631304873),(1057,1013428677710029001),(1059,1026943868463816800),(1060,9297875169613139968124),(1061,106115355779241),(1062,8117540287063462060180),(1063,106114214764697),(1064,9298230997419579277484),(1065,68916889244805179399897220),(1066,689132664657707060),(1067,1013430875927584921),(1069,1139540463667650736),(1070,117110606307475),(1071,106115624304809),(1075,106114684543129),(1077,8302007721203017785480),(1078,139103321890973),(1080,574473094970082794893887996036),(1081,3416373),(1082,139102516584605),(1083,6641553030194527731764),(1084,725163659089330240),(1085,725165861937872960),(1086,11400326545377130127382),(1087,1135013221117460604),(1088,139103322153148),(1089,1013428677374107801),(1090,1071984268623323333),(1091,8302007725051375820960),(1092,106115624149152),(1094,1044961021927170212),(1095,8560262144832491298952),(1096,71637415128336662732808358),(1097,99135754459968184181399577),(1098,139100905971886),(1099,869291495843684413),(1100,130857454665901),(1102,9298230997419579539660),(1103,106114684543133),(1104,810733700538114069),(1105,10330613552982870114321),(1106,66497856896837421320347788),(1107,1261096408027660296),(1108,106115557138606),(1110,120960977199261),(1111,12148121748),(1112,9298023809293577584788),(1113,117110606307481),(1114,1261089811427696662),(1115,11437274089914821238809),(1116,86867257270295),(1117,154484940767252),(1118,1044961021926867077),(1119,170978085085204),(1121,130857454641328),(1122,869299193835159697),(1123,7822122094977765023765),(1124,10330847735215691055112),(1125,7674633752569565028488),(1126,869299743590973588),(1127,8302025743848535761041),(1128,864795044384989340),(1129,1026924081684324520),(1130,1387155418836803613),(1131,8560302678878136598664),(1132,8302025743848334500000),(1133,106115489857695),(1134,1013431976446255264),(1136,66497856896837421320347796),(1137,109959283810345),(1138,16980418748),(1139,990909029500002437),(1140,103366241058837),(1141,972894630655205529),(1142,1013430876397371551),(1143,1071982620496699568),(1144,65974388989991),(1145,99135754491495030840434705),(1146,1860034478551121945),(1147,125906229297285),(1148,15237479035876024066086),(1149,1013431976714281105),(1150,1139534415280119956),(1151,139101174472878),(1152,1135011022027219100),(1153,207261498900500),(1154,972894627433619589),(1155,1134993975838171159),(1157,13208332683068834390054),(1158,11437373174605322436639),(1159,106115691282486),(1160,900818887359651892),(1161,8412616116501197168692),(1163,26296534923593984560586772),(1164,106114684674208),(1165,1139536062668251304),(1166,881501563393400291938766487556),(1167,102762421323924269040902169),(1168,10330320812410021150725),(1169,1139514613868970012),(1170,869283242392649744),(1171,106115690315806),(1172,227053312335894),(1173,1067478469435760805),(1174,13208337187766832390185),(1175,990910679572979869),(1177,8707908163810620702888),(1178,981897982156210240),(1179,1139534415078359193),(1180,869298093987987615),(1181,16980082861),(1183,869298093987979421),(1184,9335083947120890716324),(1185,4464580488031875031071),(1186,13208337187768510308425),(1187,4464580457792821968904),(1188,11953868506667541897220),(1189,139101174489276),(1190,139104060186805),(1191,13134644787616005333060),(1193,544992733677674534),(1194,2213847997219260776468),(1195,3088713),(1196,12953534641),(1197,138551350992993),(1198,19932323944),(1199,1396146123605008409),(1200,129757741654212),(1201,544992183921860649),(1202,107602515472442520490541157),(1203,13208332683068297371689),(1204,119860593524822),(1206,8412688192242478907524),(1207,1396172513494884393),(1208,139100704645294),(1209,564567156877952006079993413780),(1210,68916815471344631649206420),(1211,139101174407337),(1212,1026932878649892999),(1213,106115489857681),(1215,972894630655205523),(1217,16980287693),(1218,711616023815725079),(1219,13134644787616005333065),(1220,1396151622303997974),(1221,1396151622303997977),(1222,1067478469435760772),(1225,86869472370711),(1226,1396172513024851975),(1227,8302034749398522790045),(1228,215511728767022),(1229,139103590490308),(1230,1013428677307343008),(1231,14966907014),(1232,16980418780),(1233,1044961021591658672),(1234,7969714103204348756103),(1235,1013431975439237273),(1236,1697904892435685401),(1237,648584319790686217),(1238,1026920232118288516),(1239,127558718234797),(1241,12618036868861838041110),(1242,139102516682909),(1243,122058743996573),(1244,106115624304815),(1245,1031445275444158665),(1246,1031448024491663561),(1247,1860047126223708230),(1248,15200585535083281694728),(1249,1062977070509400240),(1250,1139534414273028249),(1252,3088695),(1255,8302034753247350628505),(1257,14899724463),(1258,1013430876733087897),(1259,20871848040),(1260,1013431976714305681),(1261,130856984895678),(1262,15101190334),(1263,8302007716801951219860),(1264,1387155418501259293),(1266,139102986428590),(1267,23958855784),(1268,139102986444957),(1269,1031443076219478164),(1270,130856984756383),(1271,13893091487),(1272,139103590424749),(1273,139103321948317),(1274,4095654608808867905580),(1275,118761551667348),(1277,8302034753246813757597),(1278,8302007727800557535380),(1279,1013428677374107793),(1280,9298172442926567202940),(1281,1013430876934611104),(1282,10330505479785952755729),(1284,1387144422915022868),(1286,1387177408263856148),(1287,206716306792489),(1288,1062977069368484009),(1289,1139516820744904864),(1290,206716307021865),(1292,1013430877136027808),(1293,123709823869082),(1294,14027448510),(1295,8302034751047790502041),(1296,207262103035942),(1297,62871706577752443885592712),(1298,7563957791726800871560),(1299,119860593524790),(1300,128108407095337),(1301,127557309161648),(1303,8302034753243591393296),(1304,125907236135081),(1305,906280312082334367367880622150),(1306,990910679573102613),(1307,139104060448981),(1308,1135026966690889852),(1309,1031448023216283817),(1310,119860593524838),(1311,8560320698224448217257),(1312,981901280825409620),(1314,8818588621107931717828),(1315,1134990677102043160),(1317,106115691421877),(1318,981897982155882520),(1319,959366236768223379),(1320,1013420430231675033),(1321,1396163717401862169),(1323,981897982156111924),(1324,648584323548848153),(1325,4464580457792821968916),(1326,31133418915280303409061913),(1327,12751593567),(1328,1139516819939516569),(1329,139101174309024),(1330,1013416031782568089),(1331,1139534413736255641),(1332,14899601567),(1333,1139532766280851615),(1334,544992733207773206),(1335,76472823047214768398794782),(1337,12819202207),(1338,14899724399),(1339,139102986289309),(1340,1031430430090764457),(1341,10330307299411780313096),(1342,1008911878036856928),(1343,68010268698593498040434704),(1344,53199193144132843315757192),(1345,12483698857),(1346,10330568523584068886553),(1347,752181411314696312),(1348,36573843357940076079423508),(1349,1013398437112578076),(1350,792353564936710433623025090592),(1352,7969898772232433639560),(1353,138546586066998),(1354,13826056359),(1356,139101979713705),(1357,981897982155915292),(1358,139102986346670),(1359,1008928925768999008),(1360,1071980419862626473),(1361,1139534415548293279),(1362,1387164214594281517),(1364,1139536062601142440),(1365,36573843357952170841579545),(1366,123710025072760),(1367,8560289163131451941023),(1369,9298203973619302129836),(1370,8560316177031829520541),(1371,648584321401364505),(1373,1013429776953213048),(1374,138546518958145),(1375,65976536342551),(1376,1062977069167222960),(1377,1013432525530955896),(1378,10330568530181138620436),(1379,8560226109437797523465),(1380,869291496783978649),(1381,262474421489161483201370275844),(1383,84628017435285879810891796),(1384,139103590424767),(1385,1391626030229389320),(1386,8301904120267162320926),(1387,8412724196295184293984),(1391,711634717660880919),(1393,1139533863644332128),(1394,981897982156275784),(1396,1026904286045216792),(1398,238048294379540),(1401,13134568225872583925796),(1403,7084410015749225414812),(1404,1387141674136084521),(1407,1044948926493753519),(1409,154485075001366),(1411,139100369043604),(1412,65976536735815),(1413,125355600846953),(1414,1008898683628757088),(1415,109959283810405),(1417,9335065932723455115348),(1419,105015844151468),(1421,1139534415614607388),(1423,70125999545369695016329352),(1424,139101174472881),(1425,139102516527261),(1426,1031444175731146949),(1427,123160269267102),(1428,762638771904694776634959994933),(1429,250090184359889945071926452255),(1432,1387164214124322821),(1434,1139531116745236676)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2748497,get4 s2748497 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2748497 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c172c1fd1215 0xbce2b586730cb2 0x1c2c0fe83170dc5 0x1aa44f787d70332) (w 0x159413f829504d6 0x158c17987a90842 0x1dc413c848b0aea 0x1bac16c88950a9a)) (q (w 0x246c3ee898310ea 0x2b5c3a082690f0e 0x47213cc7dd0faa 0x9e408642958326) (w 0xbf457142798002 0x12fc53442f389c2 0x159421386a88603 0x1814199827f050e))) (q (q (w 0x61418b890d1012 0x1dc40fe83010e16 0x22542b1854d0fae 0x26842bc848b05b2) (w 0x14d417987871306 0x43a086eb04f2 0x20d213cc10d10ea 0xbce13c810d0922)) (q (w 0xc1e40482cb0fdd 0xd2195c0e30c29 0x173c0a3800901b2 0x293401ac4b31436) (w 0x260c51b8aa30576 0x124443a832b1552 0x18a2196c279021a 0x28dc55182bb006a)))) (q (q (q (w 0xd624888751306 0x118422c892b0581 0xd3651b849111fa 0x17340ca851514b5) (w 0x51c50d89351536 0x124443a8aa30576 0xd3405980d91306 0x2a8c45c43519552)) (q (w 0x15ec17a803506a2 0x43413c832d0922 0x51c50d403585e6 0xaec1a6879501b2) (w 0x8dc43a8983011e 0x9e401a8491153a 0x12444d04035821a 0xea01ac279006a))) (q (q (w 0x1dc42c18839094e 0x1ffc07287d7108e 0x2984385843d0a9a 0x23fc2bd403b8462) (w 0x242072c03b011f 0x43604782a50a9a 0xe8c13a83610795 0x1164048846d074a)) (q (w 0x432048c23108aa 0x1cba072c7dd01ca 0x15ec423810d85b2 0x1f743ad80e50166) (w 0x23fc12e40e5906a 0xc9c4f7403b8076 0x1b24555870b04bb 0x127c375875b0076))))) (q (q (q (q (w 0x126c2458563108e 0xd407289770002 0x259201dc0010fba 0x19d42d386531652) (w 0x15dc296856b0cfe 0x1e1c3ea875b108e 0x15dc29680a881cb 0x2a63ea80e5108e)) (q (w 0x14842a484ef0f51 0x14f41c085610cca 0x8ec3eb820103fe 0xc4419482c51506) (w 0x2e4385830113de 0xfbc1598797018e 0x169c2fd82e10a96 0x15ac33986590cfe))) (q (q (w 0x31e3c3875b0ee2 0x38c53782e90ee1 0x1bac2b18847018e 0x1f54054849f0916) (w 0x242054c9830f0e 0x2f43758a77051e 0x1f74364872f0166 0x211c3ad857b05b2)) (q (w 0x5cc52d40918fba 0x6543b880fd108e 0x2a74375828f0a9a 0x1e1c364809110ea) (w 0x3f44aa40918fba 0x2f4072c771018f 0x1e1c0ca875b05c2 0xc044c5870a82e7)))) (q (q (q (w 0x19fc05985fb160e 0x3f40ca856b14b6 0x158c0b988470ee2 0x24424f848b0dd6) (w 0x1e1c4c180a90d92 0x43ee80350076 0x122c24d85628077 0xb4c54140919342)) (q (w 0x152c2af8561143a 0x14d428e809111ca 0xee01a80010076 0x289c38186270531) (w 0x295c00580111536 0x12cc25d879f149a 0x26d42a683250b06 0x23c13e898312ee))) (q (q (w 0xc944ed40918922 0x1a4c04880a98a9e 0xcbc000856d0b1e 0xec01a8491011e) (w 0x15dc29d89728003 0x1eac2b54091879a 0x2cc15988730cea 0x118c44082d90122)) (q (w 0x29a435a40918922 0xb542fd823b0f2e 0x15ac2598a1b0cfe 0x15ec3d18513149a) (w 0x1afc36586c31306 0x34a048c4910122 0x239c1ad88fd0f3e 0x1184069c6ad14a2)))))) (q (q (q (q (q (w 0x1f6a0b9c4910b9e 0x2442e781731306 0xb5450d40918922 0x15ec3d18a570616) (w 0x1aec49b81b71306 0x289a048c0910922 0x5ce23183cd1306 0x118c0b980d30b9d)) (q (w 0x24624880910d7a 0x19fc2c185fb0ec1 0x1eac11d856b0a9a 0x34e2598a1b05aa) (w 0x2b9405985130e5d 0xb6406989730b9a 0xc2c0aa869c81a7 0x19f416a86231222))) (q (q (w 0x295c2b584b31436 0x1e8c06989130eaa 0x34e24889830af6 0x2dc06080310b2d) (w 0x2cc4aa8a568063 0x15ec47e84b305b2 0x173c0c084911306 0x3f406984610e36)) (q (w 0x17410d40d38922 0x248c3b58a2f0b76 0x53c0aa867f0dfe 0x8ec185856b14d2) (w 0x12cc50d82d50f56 0x289c24887a30af6 0xa020b9c0911306 0x15ec47e84b302b6)))) (q (q (q (w 0x255213ac4911306 0x9d42e7427981ee 0x34c0b984610e36 0x24624880910226) (w 0x51c00480d910a5 0x14ac33840d39436 0x38c28980b30e06 0x2c4b9800f0022)) (q (w 0x34c49a85cd15ca 0x8dc43a89831546 0x2a820b9c491153a 0x2a7414781730a9a) (w 0x1162048c0910922 0x10440ad838312f2 0xc7c4f2827715ee 0x152c3d184b70b06))) (q (q (w 0x108c1dd84910af6 0xc4c018859c82e7 0xb7c52d811d062a 0x16ec2fd80fd14a6) (w 0xc62b5867f0b4e 0x9dc20880890705 0x2a8c2c1831f038e 0x108c1e283bb096e)) (q (w 0xa3c41b8a9d0a9e 0x22643a832b153a 0x71a11bc49102e6 0xa3c153857b05ee) (w 0x102c2028aa10d5a 0x118438d85cf083e 0x244248823704eb 0x22442ac84da8123))))) (q (q (q (q (w 0x8de16a830b02aa 0x9c411b887501a5 0xa3c2a68a690b06 0x12cc50d809f05aa) (w 0x28dc2bd87a30f2a 0xec04884911306 0x2b0a04fc001006a 0x27c2e785770a76)) (q (w 0xec00080910922 0x40b98091806a 0xd424880890076 0x9d401d80910002) (w 0x124401a80010122 0xec24889a10076 0xd607e82588003 0x1be201dc1fd06ea))) (q (q (w 0xc4453a408988c6 0x24633989a9137e 0x27e230842909a9 0x2b3a069c8bf14a5) (w 0xa1c38f41739176 0xb9433d8a14846f 0x10f439e87bd0eda 0x12b400d42758002)) (q (w 0x2984102870705b2 0x25dc3ab82a5041a 0x6e000843d0f7a 0x244102c4a708bd) (w 0x98c00d86c501fa 0x18e432c84ef1216 0x9d4289856b0ce6 0x162c3c187bd06ea)))) (q (q (q (w 0x10f43b68001087a 0x1eec3dc87c30002 0x6e21e80010f4a 0x9d621184b909b9) (w 0x10f439e82e50f79 0x15ac33986590002 0x1eec3d2876d0a26 0x9de000843d0f86)) (q (w 0xfd4222817d071d 0x242c11c82630a92 0x188c3de837509de 0x17fc339867d0cb2) (w 0x163c347868d0ad6 0x10f4000856d065e 0x14f42b2417d8a26 0x2c4c541823b0846))) (q (q (w 0x29a42c181db0652 0x1e5c38341db8976 0x10f4277854703b6 0x17ec32c87bd0002) (w 0x1e0c2b5867f0ce6 0x130c000843d02fa 0x421e876d0a26 0x1eec3d287c304ee)) (q (w 0x6e00d843d0002 0x5f60fe88f90ce5 0x1ef43b681db941e 0x10f400087a50a32) (w 0xee288803a84ef 0x439e82770f85 0x147442d4277887a 0x162c3c1881d054a))))))) (q (q (q (q (q (q (w 0x9f63e184e10ada 0x6c21e80010f72 0x2a447f427784ee 0x14d44d085791626) (w 0x421e801b04ee 0x9ac4b88af68503 0x160c2b2809705a6 0x2c4c21184b70a96)) (q (w 0x20744d085790932 0x10f4000856d0502 0x6e13b801b09c2 0x19cc04886390409) (w 0x7f4120409181fa 0x9a43ab40978bae 0x19fc3398659012e 0x1eec28a87bf142a))) (q (q (w 0x421e87bd0e7a 0x1f0c21e80010eda 0x24ca102c43d0002 0x20744f8851b04de) (w 0x6c10284e10ada 0x1f0a120c001087a 0x904134c7830b16 0x906000843d0f72)) (q (w 0x1d5c53081670e0d 0x10f4120876d12ee 0x59e33f85a70002 0xb6418188c70e5d) (w 0x2a44016887084df 0x60408e804d044a 0xc440fb826f0682 0x24452982c906e2)))) (q (q (q (w 0x59c362846901fa 0x15ac33f85fb0b76 0x1d5c3b687bd0a0e 0x1f0c4bb8521054a) (w 0x43dd82410036 0x10f43dc827d087a 0x1ee413482410002 0x1b42016c001087a)) (q (w 0x8140b3c8e51642 0x2caa102c02d0036 0x1b9c38382e1062e 0xe1c41c89c51106) (w 0x1e0c219873d0986 0x6c000843d040a 0x80c33f4241805a 0x1b140188a150662))) (q (q (w 0x8143c187bf0482 0x421e873d0a2a 0x7f44eb890c8407 0x48c4b842418a2a) (w 0x12ec5518a691626 0x1d5c3de82410e0e 0x1e0c016873d0406 0x10f400087bb040a)) (q (w 0x1db421e80010f86 0x2c4a091c001087a 0x10cc28d855f0a96 0x13842b6881d1342) (w 0x421e81230407 0x23a091c02d0036 0x2a84001854d1626 0x2a047c521054a))))) (q (q (q (q (w 0xdbc26a85dd0966 0x130c1c38a511072 0x10fc38342058866 0xc40c0818b031e) (w 0x1eec3df82050d8a 0x81638f87068063 0xc4120c53b0aed 0xb4091808f0f06)) (q (w 0xc6000843d0036 0xc557827f0409 0xc45898b1b096e 0x48c04787830a42) (w 0x421e801b005a 0xc6000843d0eda 0x1341d8834b1239 0xdec10f811d0b86))) (q (q (w 0x2d42dd865306e2 0x19fc33a80910176 0x3f40ca856b14b6 0x1b9c3b682270d8a) (w 0x141c018875710da 0x148404787830f7a 0x834016801b0866 0x421e87bb0246)) (q (w 0x80c000843d0f86 0x10f4000801b005a 0x76427480968003 0xb60cb880e8037) (w 0xc61af846508a5 0x2482047c46513d5 0x404388405780ae 0x149c27787ea8177)))) (q (q (q (w 0x176413189988203 0x40608084ef1216 0xe541c7801906b1 0x48e1ba80908033) (w 0x117a040c0e90101 0x80e31c85a909f6 0x8163c585070f11 0x87e3af850d0ea9)) (q (w 0x1cda113c3751125 0x1041d6426995aa 0x2444048426f876e 0x9f605e8a5a84ef) (w 0xa06210842b0015 0x3ee07d837b08bd 0x19641ba84450b95 0xa6607588f6851f))) (q (q (w 0x7ea01cc0390ad5 0x15f43da41fb83f2 0xaee3ef87c50fd2 0x3040fd80f30591) (w 0x17ac2b940f3816e 0xbb406484830566 0xb7e25d89b683f7 0x1f42172c487105d)) (q (w 0xf343db42e9887a 0x121c26a84330002 0xbde07a8a5a85e7 0x14b44d0825b0f91) (w 0x1f24289834f0aee 0x10f424389a10f4e 0x17401c42e585ca 0xb9617282e88603)))))) (q (q (q (q (q (w 0xbca185c0010f6d 0x2341e442e585ca 0x1cfc1b486a7051a 0x14a43e4804d00ba) (w 0x194c31184e3072e 0x14342b586750cfa 0x1164209834b0f96 0x55c0ac852d09b6)) (q (w 0x11e459182d502aa 0x1e9c363857b0aee 0x504185800108c2 0x2632046c2e5090e) (w 0x1f220a0c4591342 0x1cbc28981559342 0x2f42bd87a705b2 0x1ba4363875908c2))) (q (q (w 0x23417284870f6e 0x121c53541578002 0x2406c814082b3 0x118423c8159028e) (w 0x15dc17a80010f6e 0xb9424381570af6 0x118c1854009811a 0xe2004c2e50012)) (q (w 0x842046c05b0326 0xd3c271414192ba 0x56648f87c882af 0x1f22108c05b0ba9) (w 0xa3639f87d10a2a 0xbce4b4843d1481 0x22b217ac42d14ad 0xbb440b430b891a)))) (q (q (q (w 0x47400a81188627 0x8041bd8034802b 0x47c01783528403 0x292017c0c30232) (w 0x123c22940a5838a 0x47e1758af88187 0xc3218ac1ef1179 0x11c4080432985aa)) (q (w 0xfcc3298659130e 0x47411785b50b66 0x8be1ba85091002 0x1d62195c8a9057d) (w 0xf1c162432d8002 0x190a198c5fb03fa 0xdcc1c7434d8b0e 0x143c2b5435187ea))) (q (q (w 0xd6624788d886a7 0x116a1abc87306ad 0x121426c43698926 0xda6231836886db) (w 0xc321b7c0010ff5 0x8c61698231064a 0x1b0a186c439119d 0x38422b4373941e)) (q (w 0x20ec1a787b686f3 0xe021bdc4c308c6 0x1541474383816e 0x7f4164428f80b2) (w 0x29c20180a08713 0xac42f4811c8143 0xa041db438b81fa 0x7f41ba82588503))))) (q (q (q (q (w 0xad407a887c872f 0x123c501439f817a 0xe8e24284588743 0x25621d2c46109ad) (w 0xcec16443ab91a6 0xa9411143cb83fa 0xde61b08378879b 0xda21f9c48d08a9)) (q (w 0x124c1d2436981ba 0xfe62498454874b 0x15a2200c53f1581 0x128a201c5370a3a) (w 0x27f21e2c3bb078a 0x9ec04d440586ca 0x9ee00380ec8137 0x1bf217ac42305e9))) (q (q (w 0x103618883270596 0x107e265867911e5 0x8d619089590469 0xd02213c32112b1) (w 0x287426e442985e2 0x6d448c8ac8887f 0x236c14982f0889b 0x1d6a227c89f034e)) (q (w 0x10ac4d1445d8b0a 0x11b647f88e488d3 0x103c04d44718526 0x16402a85948137) (w 0x117424282f4881f 0x10f43ab832d0eca 0x265217ac7630eb2 0xaa43074037806e)))) (q (q (q (w 0x11fe19687c088bb 0x120e26e82f509b1 0x29a070c0e11209 0x295a254c1bf0552) (w 0x3413d44b1891e 0xa7417888a484f7 0x121425842918522 0xe0e0608382853b)) (q (w 0x9261698249162d 0x1d6436380bd0dd1 0xe3445384da8963 0x2c94278438d8826) (w 0xba617487c2897f 0x1306242848f0c51 0x29ea274c5890fb9 0x14c2ca44f3817a))) (q (q (w 0x123c3ca405780ae 0x124458944fb890a 0x148e25d8a9e89fb 0x442172c4b305c9) (w 0x123c04f411185f2 0x149e2308842813f 0x89a234c51b08d1 0x6e414842278a22)) (q (w 0xe5e28883968523 0x25a00dc50b0035 0x18414740978a16 0x1ed428687f0851f) (w 0x1fc428387e88a53 0x1dac28687748a77 0x153e0e189a68a83 0x70c2a784730b61)))))))) (q (q (q (q (q (q (q (w 0xf360f583cc8a9f 0x29322d2c48913f5 0x221444e45ad8006 0xdac012822a8b5f) (w 0x28c40f38569085a 0x1cb43d5829b0a72 0x108c20840258a0a 0x1b9428686ee86d7)) (q (w 0x1ed428c874c8b87 0x173611f84e48b97 0x177e3c1843d0f09 0x1096212842f15c9) (w 0x1bda2f1c0d708a9 0x69409f45e98002 0x143c3f8413f897a 0x17ae21e87d2834b))) (q (q (w 0x17ce23185ed8f8a 0x13621b6c4b506d9 0x30401944b58926 0x164c2fa88730d82) (w 0x17f616485f70cb6 0x39a307c88711ad 0x196428040e78926 0x143c0fe83530ce6)) (q (w 0x118405989ea8a03 0x18563e9843d0f8a 0x1f1230ec4851379 0xb1a30fc43d0afa) (w 0x267c2d988090b56 0xe740208599148a 0x1874500861f009a 0x118407e835f0c2a)))) (q (q (q (w 0xe763e9843d0f8a 0xe7429d80910ad5 0xe763e987fb06e2 0x60452d80b308a9) (w 0x3f424284b309ae 0x14ec21e87c508c2 0x1d3226bc4330ff6 0x251c026886b0782)) (q (w 0x118407e84dd0302 0x14ec3f4843d0f8a 0x28e22ccc4330ff6 0xeb41ad85af0816) (w 0x16641e0874d0a42 0x11843f4843309ae 0x102e3fd843d0f8a 0xd7c30e8a010ff1))) (q (q (w 0x1f14230839d0816 0x1ac21cec7d3087a 0x134039811d0342 0x1d941c182b48817) (w 0x540cb86f70102 0x1c5418e86010702 0x3f4222831d865e 0x1fa21c0c4ad03fe)) (q (w 0x132c23d83d5019a 0x2cc0318acb082e 0x1ed452d8947002a 0xc742218375031a) (w 0x1fdc1c0844508be 0x80407e843d0f8a 0x19fc2d381ff0e9a 0x19cc31c86750ca6))))) (q (q (q (q (w 0xc762b5867d0c96 0x139a1c0c51d0799 0x7ac3f484e507ae 0x1cac02686610442) (w 0x1bdc0cb802d128e 0x1c5415887650102 0xb3c2d386531096 0x19d4166822d0632)) (q (w 0x7dc2b5831d0cfe 0x80407e843d0f8a 0x23d433940818e9a 0x29b2166c56b045b) (w 0x3f40a480fd0102 0x4c42f585bc8103 0x26243be42cf8be6 0x1c54078867f0bf6))) (q (q (w 0x17b2167c2cf035a 0x17cc03a8067042e 0x17cc0d68130842f 0x6960d2874c863b) (w 0x15aa1c1c95b0fbd 0x1f7c10b853b059e 0xab43c8879b0b16 0x85c40f42cf8ff6)) (q (w 0x10f43e282cf0096 0x21744578328842f 0x17cc1c140b18162 0x1fec0588067025a) (w 0x19e21e87c5042e 0x12c058c5f313bd 0x10f43e2821700ce 0x241c2d187f08097)))) (q (q (q (w 0x12b403487b50efa 0xf8c03d40678e2a 0x1dfc14c80670c9a 0x1f7c3a6843d0f8a) (w 0x6ac0df812d0162 0x7f43be40678256 0xdd41ca861b11f2 0x1ac4416805f0fe2)) (q (w 0x2c43ef874d037e 0x19c23285cb0f6a 0x21fc025843d0f8a 0x27ac06f40678ff6) (w 0x48421e87c50096 0x11ec20f407b80ce 0x20b447588250696 0x1fec03d87b50b96))) (q (q (w 0x1f7c3588715095a 0x70c09081bf0356 0x1d3421e87c50302 0x19e43f80670096) (w 0x275203dc0e11091 0x12c4d640b1890a 0x116c3e9836707f2 0x118c071848f080a)) (q (w 0x3864ea87de81bf 0x1512090c26b0555 0x4842b2856709d6 0x73c2c1819b08ae) (w 0x108c23184b70a96 0x2c406f8a3901c6 0x4aa090c7df02da 0x38c0d6831d00f6)))))) (q (q (q (q (q (w 0x10fa03dc7df08c6 0x12dc09081c3119a 0x37c51c846301c6 0x1ec38a87df0162) (w 0x1ec02587d280f7 0x38c3ef80e10926 0x21fa025c7fb0b16 0x12c3c88067036a)) (q (w 0x12e2f687d301c6 0x19e12b83eb0a89 0x176420783930729 0x1ee2a486650cce) (w 0x37e1d086830905 0x2272070c5870ec5 0x14641ec4121880e 0xcb40708764842f))) (q (q (w 0x37e23180de81c3 0x3dc22280151595 0x117a135c18d100a 0x1bf4488829981ee) (w 0xb3e25384bb0eb2 0xc763ad847f0ec5 0xc72041c2570105 0x10f43ac40df81be)) (q (w 0x37e06f82578eae 0x88c115803f0415 0xca614d851d03ce 0x9da070c0e10ea1) (w 0x1d7c3a78763043e 0x87c4de875c84ef 0x128210fc31d0ec6 0x11842e785270bba)))) (q (q (q (w 0xc7410f856b04ee 0x1034399421f8ec6 0x19fc13b85fb1542 0xa7c44c85050ad6) (w 0x152c25b85830ffe 0x1d7c10f82f5053a 0x1d8c18e80e10eb2 0x100a10fc2570e9e)) (q (w 0x21dc06f4257885a 0xc7426180e1065e 0x251a06fc21f0d76 0xe92070c05d0312) (w 0xeaa10fc4bb0352 0xbf43a48a1308e2 0x9744b442778386 0x10b44b4429d891e))) (q (q (w 0x2372044c4df0112 0x123c4b482f5896e 0x14b40f940898112 0xc764d085770f92) (w 0xbca16dc2db0af1 0x25a2196c2e5133a 0x137c08783e105ca 0xd9e2488a3708c2)) (q (w 0xc4419380f90e11 0xb6440382ce8707 0x12540e684d9106a 0xb942d3863905e6) (w 0x15ac235867f0ce6 0x43406f41cd8892 0x26d441a857b0962 0x1b1c0e687b709fa))))) (q (q (q (q (w 0x1ba45688158821b 0x11ec24c8a1d0c6e 0x15ac26c84dd0cea 0x23fc44087b708d6) (w 0x1b1c08684b70152 0xc44162410d8f4e 0x25a405488ff067e 0x1cfc0fe8487092a)) (q (w 0x27820acc76f14ce 0x5520e6c6e905b2 0x17ec329851702b2 0x1edc1a9867f0cea) (w 0x9dc49b873f01be 0x1f2c3d3810d14ce 0x1c9c1988548821b 0x19fc339865912ce))) (q (q (w 0x1f24531873f06a6 0x1f2c3b7810d02ce 0x1e9c51d846c821b 0x143c28687c90e7e) (w 0x17fc3e5810d0a0e 0x130c197858f0d1a 0x152c4b4410d8ada 0x121c24a855f02ab)) (q (w 0x1e9c4d085350866 0x1414283850d0f92 0x121c24a815482b3 0x10cc4d0851b0d16) (w 0x2fc0ca802e82cf 0x25a423383ef0d8e 0x126424a86e9065a 0x1edc3e6847b090e)))) (q (q (q (w 0x904179402f86ce 0xbc0c784db0966 0x16ec31b81670f92 0x10cc2b5867f0cea) (w 0x25a2017c15906ce 0x12dc18f41678482 0x55c2968576831f 0x63c0b384b30012)) (q (w 0x19d4329802f0f4e 0x260ac87c90ad6 0x160c2b282490af1 0x12dc2a584230a5a) (w 0x12543db896902ae 0x194c0048491090e 0x5643e4856b0cea 0x1592004c02f0f4e))) (q (q (w 0x152c21185830492 0x121c24a8969096e 0xbe4d0853511ca 0x1e1401780090f95) (w 0x35406f4009821a 0xf1c18c87e4821b 0x77416c80f90566 0xa9406f83410ede)) (q (w 0x3e628387cd052e 0x259c132831913e9 0x7543b787270596 0x7c36380f90e7e) (w 0x194c32c84e306f6 0x19d433985fb0b4e 0x1ffc2b5825f0cfe 0x141c3e6852d0a7e))))))) (q (q (q (q (q (q (w 0x6c08640f98f92 0x19cc32986590ede 0x1cfc1a9867f0cea 0x161c3c287cb0f92) (w 0x22220b3c0090fa6 0x59c15285650b02 0x12ec38487cb01f2 0x1e1421684db09be)) (q (w 0x3e600487d30b0e 0x160c1a085551569 0x59e18983830dd2 0xd443db81df088d) (w 0x1b1c1bd846309ce 0x188c4c3803702ce 0x17ec2d386530cb2 0x19fc33a86730cfa))) (q (q (w 0xa5c15280df0ad6 0x1e143b784d90f9a 0x141c00487d30b0e 0x10cc3d387c90f96) (w 0x63c4b484b309b6 0x33c0bd416781f2 0x84c4c3872712ce 0x19cc2eb86530cb2)) (q (w 0x7f402f867f0cea 0x1e9c0b3873f06a6 0x1dbc35384330a0e 0x12cc4ec84db0f96) (w 0x3e40c7896908de 0x1f2400487d30f9a 0xd4c4ab88f2819f 0xbb440840f98e7e)))) (q (q (q (w 0xa5c06f856b0192 0x1f2c374834f01f2 0x144c24284890f6e 0x10e43d389690d4e) (w 0x104c219842307be 0x137423186c681f3 0x25a437484b70626 0x59e24784850926)) (q (w 0x213c26e8aa108d5 0x25a425284b70a96 0x324506417b854a 0x125c244817a83bf) (w 0x59c3db81df0dd2 0x141c2b5867f0b4e 0x3e414b87cb01be 0x8d42c141678fa6))) (q (q (w 0x25a425b854b0152 0x15aa054c4970912 0x2a437480c91206 0x1b1c1cf876e8153) (w 0x1c2425b84dd08c6 0x124c14e89690dd2 0x2a43db848f090a 0x59c14680f90d6e)) (q (w 0x161c3c287c9019e 0x1e1408680090fa6 0x2a600487d30b0e 0x152c00184270b05) (w 0x83c23440cf896e 0xe0c1aa40f988ee 0x7f407c89690966 0x175c32c851b019e))))) (q (q (q (q (w 0x143c33f86730bf6 0x1ba20b3c7cb06a6 0x14b41a081fb05e2 0x28fc06f89c30ffe) (w 0x1cfc14b82a51476 0xd020b3c51b02ce 0x19fc16c85fb0706 0x1434062856b0e5e)) (q (w 0xa5c15287cb01be 0xc9c165870882f7 0x1da413f83430622 0x19fc2fd85d70f96) (w 0x1cfc28c80610ad6 0x59e0b387a702f6 0x12ec09f814b12d1 0x32c2ca413f84ba))) (q (q (w 0xc6c07f81030bb6 0x1ba409f87090632 0xb240ef811f01e2 0x19fc2fd85a712de) (w 0x37c3e6835303fa 0x59c36387cb01aa 0xc444b187ca8197 0xca43ff40cb8196)) (q (w 0x32c39f8889064a 0xb7c38440cb8ede 0x1dbc189895f0dd2 0x174c3b440d58d8e) (w 0x273a081c27f0552 0x59e242813f8966 0x32c3db84630112 0x1f4c2c387850152)))) (q (q (q (w 0x22a406f40898012 0x40c06a834102f7 0x7f42fd85d70b4e 0x1cfc1a9876f0cfe) (w 0x1cba06ac7cb0d8e 0x187425887a70a1a 0xd044b482d905e2 0xa5c15280df04ae)) (q (w 0x1edc2a6854b01aa 0x352065c7cb0196 0x14dc28e85650526 0x12dc4b4842d0f3a) (w 0x32e06585830966 0x1f2c16589c906a5 0x1a9a06ac76f0e7e 0x1e9c21c850d01c2))) (q (q (w 0x147451f87cb0ad2 0x256429c80f501aa 0xc843ff876f0e12 0x1b1c0658311064e) (w 0x161c3c280a90112 0x24ea004c0090fa6 0x22619287ff11fe 0x11cc50e8b250f6d)) (q (w 0x160c2b280c91282 0xacc2a686e903a2 0xb6447f83030562 0x14d423889a111ca) (w 0x194c32c801b0f92 0x19fc33a86730b4e 0x143c06d80df0ad6 0x1cfc3b780a98f96)))))) (q (q (q (q (q (w 0x1e143e98a630112 0x243e3858b0b0a 0x1164059872e8013 0x141c4f384e30696) (w 0x15ec29687cb05b2 0x26843e480df0aee 0x7342bd40cb906a 0x35641a80df13d2)) (q (w 0x352081c85f0e7d 0x1edc2b5867f0b4e 0x35428387ca81ab 0x32e4d087c90196) (w 0x1ba43d380c90895 0x1b1c0fb884f01a2 0x17ec188838312a6 0x15ac33a86370cfe))) (q (q (w 0x217c42781cc81ab 0x201c16c8578839b 0x1cfc06a81cd0d8e 0x169c32986590036) (w 0x15ac33f86750ce6 0x1edc23d894d01be 0x6e06587cb0a0e 0x15d43ff80a90205)) (q (w 0x6e065801b0a7a 0x23fc39f854d0545 0x11c456888e50152 0x6e00d87c90a6a) (w 0x287416d857510bd 0x6c24d848b12d2 0x36c06f40a98196 0x1f24054873f03e6)))) (q (q (q (w 0x287416d852d0a6a 0x126c24589690f96 0x252a00dc0cb0036 0x1dbc004801b066a) (w 0x4440f6828c8037 0x21cc18980df057a 0x3d452d81190b6a 0x1c243b787ff066a)) (q (w 0x1f1c0de86e90366 0xcbc2c288790d8e 0x240c0801b0fa6 0x2cc19584b08153) (w 0xcbc43c83250152 0x1f4c2c287c7037a 0x552054c0090036 0x173c04f8583090a))) (q (q (w 0x116c1ad89688197 0x32c25984cd096e 0x143407040cb88c2 0x1edc06580d58f4e) (w 0x6f437480b3017e 0x3d405481c50d4e 0x1b1c3e381b30e12 0x6c3e9858510f2)) (q (w 0x352054c009065e 0x29e406f40bf81ea 0x28ec189823b0197 0x1cfc3e48873147e) (w 0x141428785070b6a 0x1ba40c08a5b0232 0x2fc05480f5037a 0x6cc38481c50d4e))))) (q (q (q (q (w 0x161443c86c70f8e 0x6c3e98009065e 0x90200dc7cb0ede 0x1f1c2c387d3092a) (w 0x2a600d87850b16 0x356259848708f1 0x121c2c185530aed 0x36e4ee89690966)) (q (w 0x40e17088290565 0xbc3e4840901bd 0x9242bc852d0f96 0x161c3e980a901b6) (w 0x6c3c2858b0f8e 0x44406481028223 0x22043db89f30dd2 0x2a406d83110492))) (q (q (w 0x1f1c004818104fe 0x1e142c387d30b16 0xbc48d40a98036 0x121c24a89688193) (w 0xc145398aa313ba 0x182433b856a81b7 0x324081c2d90666 0x243e581590302)) (q (w 0x1f1c06d8709062e 0x1e142c387d30b16 0x40c44040c98036 0x243e581590302) (w 0x161c3e9858b0f8e 0x55a081c01b0f0a 0xccc3d386070ca6 0x153416c852d1542)))) (q (q (q (w 0x1f2454e857b0aee 0xd3c12d4111805e 0x15943d3852d02ab 0x134c4b4854b1542) (w 0x1edc0888157890e 0x6040648a990206 0x1f2c0ac802f0f92 0x1c2418b80a90012)) (q (w 0x1f4c2c587c701b6 0x32600d87850b0e 0x56401781570f91 0x161c3e980090f96) (w 0x6c3c2858b0f8e 0x5543d341038152 0x15dc2a6852d1542 0xbc3e48103153a))) (q (q (w 0x162c3e387cb02b2 0x161c3e98a990152 0x165a081c01b0f0a 0x171c163803701fe) (w 0x138c11f801f03c2 0x17ec329865909ca 0x15ac33f86750ce6 0x40c3db8a370a5a)) (q (w 0x56401787c9041a 0x36c38483170f96 0x161c3e9858b0f8e 0x37c064801b0f0a) (w 0x1b1c4eb88b6803f 0xa1c0fe86a70382 0x564064801f0e7e 0x36c38480090f96))))))))) (q (q (q (q (q (q (q (q (w 0x1f4c2c587c701be 0x1dbc00d87850b0e 0x56436c88d4803f 0x1f1c2c387d30f96) (w 0x7c00d87850b16 0x1b1c4068708805f 0xbc37481b70352 0x6c3c2858b0f8e)) (q (w 0x25a2017c01f0012 0x8ec4ee82d501aa 0x22044c187a313ca 0x1dbc01787b70922) (w 0x161c3e9858b0f8e 0x1a9a01bc01b0f0a 0x2a843638709017e 0x1cfc0db81a90376))) (q (q (w 0x1244440831d11a2 0x15343b7802f0f6e 0x2a400f82ad006e 0x162c3e987c70f96) (w 0x2400d87850b0e 0x7e17e80de8013 0xbe00085850f89 0xe0433981f711e9)) (q (w 0x42b5804b0daa 0x193406c879a806f 0xc541e6822b007e 0x29e442580370a0a) (w 0xaf201bc00103d6 0x744110828b1152 0x19fc2dd80810816 0xe7429d87df0ad6)))) (q (q (q (w 0x1b5410680fd006e 0x1fc43be80010096 0xdc3be403f8002 0x110c03d40378002) (w 0x188c22f844507f6 0x19cc33e8639137e 0x3f401a856b03fe 0x1ed429483750efa)) (q (w 0x1b543fb87f1007e 0x15aa01fc0010096 0x1b540fb822d0a76 0xdc01f80010096) (w 0xb3201bc0010efa 0x1f4c3f8803f83fa 0x69402586d50e9a 0x16c4a3407b8efa))) (q (q (w 0x2a603d87fa8103 0x2fe17882911501 0x17f2064c0691349 0x105c26540d583fa) (w 0x267c02088d681b7 0x452020c433110e 0x9c410540ff8312 0x44600086d48207)) (q (w 0x213208ac1bd0969 0x119c0718155891e 0x5661bf83ac82af 0x73611d87ff05ad) (w 0x231a0efc3e70a89 0x10020f0c0df1142 0x10f436341fb853e 0x10f4373420f8d8a))))) (q (q (q (q (w 0x11840aa42138dd2 0x1f2c21e87bc82ab 0x29615480a4845b 0x238211ac1b311d9) (w 0x69c149895905e2 0x17b401b807a8483 0x12c36a40378fa6 0x92600087c680f7)) (q (w 0x95e15980b703c5 0x37a12dc42f09bd 0x10cc30742718506 0xa0e12a854484ef) (w 0x1362145c2e30565 0xa363708a8b0b92 0xa464bd8a4b1189 0x261214bc1d10561))) (q (q (w 0x6ec12d429d81fa 0x75c22281d284b7 0x7e42ed80f302e6 0x3ce07e88090592) (w 0x5ce05e8ad30625 0x1b9c38382ed075d 0x3ca0e9c2ad03c2 0x124c2f140f3823e)) (q (w 0x75e24b825a823f 0x37a0f0c36107f9 0xa4406f41f985f6 0xe8413a862884b7) (w 0xcbc37d826906da 0xa46000873e84eb 0x288a151c74b0f62 0x46a162c1b90552)))) (q (q (q (w 0x1302165c0590182 0x137426f82cd896e 0xdd40488734859f 0x1ae4396856b0e8a) (w 0xa8c3a588330e7e 0x137216bc4490e76 0x10e40e2830d059a 0x18a2166c2a30e82)) (q (w 0xb3c21184c11432 0x3d407042db8742 0x9d439a872d05bf 0x70c35c82cd0d36) (w 0xa8c3a082d705b6 0x1cfa13ac74b0e76 0xb5e39e82cd887a 0xb6c16b427584ea))) (q (q (w 0x1d0413a81c308ce 0x118416742db8546 0x37a167c43305ae 0xc444a142d791d2) (w 0x33e06789dd0a0a 0x2cc54489bd1615 0x173c259862902aa 0x1cf439f80cf0982)) (q (w 0x9a40de86db059a 0x1cd416d86b9059e 0xcbc151874104ea 0x3a406f40cf8e96) (w 0x161c067873681d3 0x33c148874c819f 0x79406f40cf8e96 0x9a615e80de83cb)))))) (q (q (q (q (q (w 0x37a13ac2c101bd 0xbbc06f4291857e 0xaf617c80de8547 0x37a071c0e301bd) (w 0xab407642bf8586 0x3be15680ee81db 0x37a06cc0d901bd 0x7a406f40eb81d6)) (q (w 0xb06156830e83d3 0x37a0f5c1eb01bd 0x7bc06f41ed83da 0x7c615681f083df) (w 0x37a0fac2ad03e9 0x23ac06f42c3904a 0xb3e45880de859b 0x37a16dc2ad1201))) (q (q (w 0x293c06f42e5902a 0x58e0b180de85df 0x37a17cc2ad0a85 0x22cc06f42fb86c6) (w 0xc0e18a80de85fb 0x37a182c2ad0d0d 0x217406f430f92fe 0xc764d780de862b)) (q (w 0x37a13dc2ad04f5 0x12c06f40b18162 0x1ee03d80de8097 0x37a01bc03701bd) (w 0x2a406f415782ae 0x37e49780de8153 0x13ca156c0090fa1 0xf7427a431f80ba)))) (q (q (q (w 0xfe2190c5370ad2 0x455e432988c6 0xcb60d4814a8657 0x432121c2430b99) (w 0x121449a4331837e 0x7f45104335891e 0xc4453a8502867f 0xcfe339833f0cb2)) (q (w 0xd3e1ae853712c1 0xca140c51b0501 0x763608309003a 0xce131826512a5) (w 0x23a132c7ff0b05 0x124c3ef408f81ba 0xd22184c2e30ea6 0xd561db83ad00d2))) (q (q (w 0x11941bc83e30f41 0x41415b82b286bb 0x1c4c3bd82b783fa 0x18ca1b0c6f505da) (w 0x2cc3a583610646 0x1fec3e887ef0fba 0xc8c06886328647 0x11c02487dd0ff6)) (q (w 0x1a400783b30916 0x27ac04782cd06ba 0x1084219803107be 0x11941bc851b06aa) (w 0xaea191c35f07c6 0x1384068895b14fa 0x122c2198449070e 0xd5421083df001e))))) (q (q (q (q (w 0x12401883e306f2 0x1194034851b0766 0x1df2068c32306be 0x1fc40d28353067e) (w 0x6961b880cf0b0a 0x20c43b882b70e15 0x1bac17685870f0e 0x1f1c3a082bb0fae)) (q (w 0x11c02180d1034a 0xecc23984750916 0xe1c2708069001e 0x27ac059808f0892) (w 0x1084219803107be 0xf8c1bc851b06aa 0xd7c23282cd0646 0x128c03a82f8808f))) (q (q (w 0x11c1a483c90766 0x146c1aa83df0866 0xb34047803106f2 0xc61af83e308ca) (w 0x11e2518535097d 0x822034c26512b5 0x1aa436482ed0326 0x74403487df0dd6)) (q (w 0xbb41c5877a80d3 0x1f7437a87d1032e 0x74403486d30ff6 0xc4420888d0aa2) (w 0x10dc219804d0a36 0x8403b835f1462 0x11cc24589eb0166 0x10cc21b8421008e)))) (q (q (q (w 0xd7c1d983ad07be 0xe12034c51b0062 0x1a40008077878a 0x922047c0090986) (w 0x1dc03440d18922 0x159a03bc08f01a2 0x7c4008821d080e 0x27ac011825101da)) (q (w 0xc41af84f709e2 0x123c30e84330a36 0x8e03480770afa 0x2a82010c02113d5) (w 0x101c29981f1043a 0xe141cd8021078a 0x1a428d835f07fa 0x13dc01187d10002))) (q (q (w 0x27aa011c51b06be 0x114c018802304f6 0x10840ac402386be 0x256c3d04069801e) (w 0xeb4278855d068a 0x5840ae83490d02 0x127c24989eb01ae 0x26ec24e848d00d2)) (q (w 0x1de1af851b0046 0x123403b80210501 0x861af80231376 0x8e01080e913d5) (w 0xeb42298433008d 0x146c1a483bd0786 0x8c1af8021061e 0x1a4215826e808f))))))) (q (q (q (q (q (q (w 0xbec1af804700d3 0x1b22023c51b0042 0xa743b74077948e 0x9943c7408f9172) (w 0x3463fd87dd0b12 0x232054c5850151 0x1bac3548741161a 0x34403b80a9011b)) (q (w 0x13c418e81eb0aa2 0x11cc1378437111a 0xf244f584530166 0xbec023861d166a) (w 0xd7c010830f0046 0x1df2010c51b0062 0x161436a87f1024e 0x8e0188009019e))) (q (q (w 0x8c023c0010011 0x160c2a884f08047 0x2a63ff885e80ef 0x332068c2030b65) (w 0x11cc25e81c902b6 0x1ffc05480770686 0x146c018895b054a 0x28c421b802108c2)) (q (w 0x108451c835f0046 0x8e02385850856 0x2f4066848d0dd5 0x2a601886c90166) (w 0x296c2d982030ee1 0x1c2c0c480f70232 0x2a403b84a70a46 0x1e1c3eb81630ffe)))) (q (q (q (w 0x146c1af8a310b0e 0x158c01886c90752 0x1f7c3e384370d52 0x10ac21080230492) (w 0x1c2a03bc02108c2 0x23401c830b0312 0x2c34354874100b6 0x1bac07e82948073)) (q (w 0x2cc066848d0ee2 0xd4c33f85bb0072 0x16c3e385630fae 0x1b2421b86a90e82) (w 0x118421584210046 0x8e03b80310042 0x1e1c11d80e50195 0x1aa4045870a8073))) (q (q (w 0xe40c081930306 0x1f1c01886c905da 0x159c2a6823b0196 0xd7c518851b054a) (w 0xe601084610f0e 0x203c25380d105ed 0xd043b884790302 0xbc40a1870b011e)) (q (w 0xe4375848d0616 0x153411d80cb0152 0xa943ff85670fae 0x8c28d85870f0e) (w 0x1f7c3e380310d92 0x28c401084610492 0xa94001403986be 0x1f7c28d85870f0e))))) (q (q (q (q (w 0x1de01084610492 0x1e1a045c2a508d1 0x158c29b85871422 0x8c28d803900ee) (w 0x8423082490fbe 0x14e40f684f48073 0x1404563814080ef 0x1dc43eb8b0d03fa)) (q (w 0x1d0401184f703a2 0x146c01084610072 0x49c3f8403986be 0x406785850daa) (w 0x266a046c0390062 0x23400440a986be 0x255416c81cc811b 0x11d437b8197017a))) (q (q (w 0x132410140cb891a 0x16e433a81190ad6 0xad42f385ef10e6 0x153406580cd0166) (w 0xc2b387f11472 0x3f42c2895b054a 0xd7c51880390046 0x7ac0e880090002)) (q (w 0xd3c046851b111a 0xc40048001148e 0x2a454940238072 0x32e2a9833c811b) (w 0x8e011808d0071 0x118401186330fb9 0x36413a40398042 0x34628d888c811b)))) (q (q (q (w 0x84230802309d1 0x3663ff863281af 0x160c278817b0195 0x129c256871314d2) (w 0xd7c28d807701b2 0x8c23087dd0fa2 0x20c05140cb8042 0x15a400183850086)) (q (w 0x1abc02682a90762 0x1f4407e8107023a 0x16cc47888f48087 0x53c0cb80430107) (w 0x228a021c7d10a36 0x3f422e86af0106 0x10c37a81f90107 0x20840f780d70f1e))) (q (q (w 0x3440f5874b01b2 0xd7c28d80770ef6 0x8c23087dd0fa2 0x10e1c384490042) (w 0x104c26580cb0c65 0x228c2dd864f0342 0x1d2c02184370d5e 0x1dec07e80d103d6)) (q (w 0x208423087dd0fa2 0x8422483870046 0x33407486f48087 0x1f74021847b0902) (w 0xdbc01084610046 0x1f42021c0230fa2 0x18cc3fd40778002 0xbc41498afe8197)))))) (q (q (q (q (q (w 0x1dea06bc48d0f2a 0x65c06cc0bd018e 0xd3c06580d70dea 0x11241c388210a36) (w 0x2a43e884610fba 0xb6402180210046 0xd7c29c84f08197 0x2f406340d78a36)) (q (w 0x1dec072c19705da 0x5063fd848d0dea 0x1d2c15489ab0411 0xbb405e808b08d2) (w 0x1f7437a84a3032e 0x20c3bd408b8ff6 0x1e5400182a50e96 0x1ffc0a0808b093a))) (q (q (w 0xe1c410851b01ae 0x1f4423087dd0892 0x8401180a90086 0x18cc06881d10196) (w 0x11843ee80a90ff6 0x334041c0210046 0x1f4401c836e8117 0x57c05f40398046)) (q (w 0x1341a086af0e26 0x6840c683110dea 0x34c016811b0302 0xae42f785b9018e) (w 0x462016c0fd0166 0x20242dc8a530c06 0xad416c85e70bde 0x2cc3bd80fd005a)))) (q (q (q (w 0x11241c38821019a 0x7443e884610fba 0x10c01080230106 0x25ba010c039054a) (w 0xb6188877b025e 0xb412383050679 0x33405981f10fde 0xe404180210e96)) (q (w 0x86011804303a2 0x20c01080290199 0x1372010c51b111a 0x110c1354029955a) (w 0x5ec2ab84da805b 0x1ecc4d987d08073 0x20e00082ac8087 0x204a054c3750a05))) (q (q (w 0x183400c40bf8632 0x1b0a00cc62b083a 0x8e574850d0046 0x32e3b6843d0edd) (w 0x1f42066c0c512a9 0x8ac067401b8036 0x34e286866e81a3 0x33a06bc1c30219)) (q (w 0xa94067412f90be 0x50e0f580ce8283 0x1ee2094c10b0251 0xffc21d4159887a) (w 0x1f0c2c287b882b7 0x57e21e801a82bb 0x287421d808b02b9 0x153442888c30ace))))) (q (q (q (q (w 0xaf40bd87ff0662 0x35c148801f0096 0xa44151895902be 0xe9c161815c8117) (w 0x2c9c50e85c50876 0x1514276827482bb 0x274c593815d0aca 0x5ec3ff83310a9a)) (q (w 0xa4400f804b057a 0x219c045815f01ae 0x22e14882a312b2 0x1ee20aec0210fcd) (w 0x6c0af8855005e 0x6e06b808b01c6 0x25a017c5850d01 0x374194408b8cb2))) (q (q (w 0x35e29c8564812f 0x1f5a0afc3750fad 0x19cc32c815f125a 0x16a20afc519141e) (w 0x1ffc1a04161820a 0x39e23080e682c7 0x23ea08fc461023d 0x10d4212414d829a)) (q (w 0x1c4c0c586d2834b 0x1bd40ca86d2839b 0x5ac057814c832b 0x124c17f807d02d2) (w 0x38436f869f124a 0x1dac0b680f71556 0x15043b7890f0466 0x32c23186bd08c2)))) (q (q (q (w 0x118c09f40af8ef6 0x4326413f890a 0x1484067414d8cc6 0xae00d802a82d3) (w 0xd62052c4390149 0x10c416241eb88c2 0x7be19289b883db 0x28ca04ac5110129)) (q (w 0xa6c06742098a0e 0x7960f280ce843b 0x33a115c51d019d 0x1c40674247854e) (w 0x1ce03980ce80e3 0x33a03ac075019d 0x1b4067406f80de 0x19603280ce80db))) (q (q (w 0x33a035c06b019d 0x81c06741e983d2 0x79e0f380ce840f 0x33a111c223019d) (w 0x8a406742218442 0x33e11280ce8453 0xaaa0f8c20d03e1 0x16140a6420d841a)) (q (w 0x9962c3814c844b 0x1e82135c14309ed 0x9440f8427b8b0e 0xd32140c4f709e2) (w 0x8c36242958036 0x1d40b483b28047 0xa7611584f68537 0x1a02151c1410899)))))))) (q (q (q (q (q (q (w 0xb4c16042a5844a 0xda40e183450686 0x161c3218141005e 0x15b41a3829d03ce) (w 0x119414d429d829a 0x5340a0834c8537 0xc444a18668854f 0xaac19387028557)) (q (w 0x190c0e183430cc6 0x89434082a704ca 0xd2414d862f0a26 0xa761a3829d0c5a) (w 0x146431680210c5d 0xbb40bf42a78a2a 0xda4231801308ae 0x19fc2d382250d02))) (q (q (w 0xa9c0a683470ad6 0x5fe0a68295053a 0xbca112c22b04d5 0x9ae1de83c90786) (w 0x114a0bfc7a102fe 0xeba14ac3470926 0x198c25d870301ee 0xbb40bf8671017a)) (q (w 0xa5614a8013029a 0x143426e81a50d45 0x31c39781810326 0x12143d0866f0cd2) (w 0x4c22d80bd05da 0x53414a811501da 0x198c0bf8671068e 0x3b413d864281db)))) (q (q (q (w 0x294c33440ed829a 0x198c0bf86710622 0x9fc10a8140834b 0x144c15982d90682) (w 0x169c2eb817f0ce2 0x13e210ac5fb034a 0xa7c14081f10ab6 0x156411a427b8282)) (q (w 0xae40e884f709f2 0x18b413d834105b2 0x17ec2d381a5042a 0x99432181b3068e) (w 0x3b4230862f0f42 0x34e069856a834b 0x18bc3d081a50cfe 0x18ba0d2c0ed08c2))) (q (q (w 0x8ac2a240d381a6 0x26c03e85670aca 0x50421c80a5014e 0x13403086a303da) (w 0x46c00981810312 0x19fc2dd8a850232 0x69438180f701a6 0x5342b682650c86)) (q (w 0x1e84230862f0cc6 0x2960bf867101da 0x294059834708b1 0x19fc2d38312814b) (w 0x294249801301a6 0x19c407684610f42 0x4e152814d02fe 0x198a052c26b0f42))))) (q (q (q (q (w 0x141c33740a7887a 0x251408040d38f42 0x18e407e845f0886 0x402076c65906ea) (w 0xe541fa86590886 0x261c076828f034b 0x196433a865306ea 0x19cc337867d0c46)) (q (w 0x5fc33880d30ad6 0x3b63d08663029a 0xbc10ac4610f9d 0x29c318834706e2) (w 0x534076862f02d2 0x15ac33780910f42 0x198c0bf867101a6 0x852017c6690f42))) (q (q (w 0x19ba069c723070a 0x18b401787a10782 0x5fc33886630cd2 0x19a401d866e805f) (w 0xbc01082250c5e 0x29433180a70c62 0xbe1a3817f0ce2 0x1fa42b5867b0e31)) (q (w 0x46c00b82b4814f 0x87406840178182 0x1c23281e081db 0x1d40b483b4829b) (w 0x1f441ba829882ff 0xd9427a41e18f66 0x8ac2b442158a6e 0x89621685370282)))) (q (q (q (w 0x2002132c03b0ef5 0x9ae25384bb15be 0x1fbc23182650da5 0x99623087b30fa2) (w 0xeec29b822b097d 0x7c2132c265077e 0x13e41f6824f004e 0x1dd44d9876a804f)) (q (w 0x14dc01341f18ede 0x1bc4054027885a 0x12142478a4c849f 0x1a241f9856284f7) (w 0x21ec098428181ba 0x42c084802e852b 0x1d42c382948213 0x42e12487df01ba))) (q (q (w 0x4142b7883d0591 0x1c2c3b881f303fa 0x161c3c387d704ba 0x1f1c01887d50216) (w 0x42e14082490fbe 0x1ea20f9c0210f51 0x743ea803102be 0x175c21e87b90ee2)) (q (w 0x19d4329867f0b4e 0x6c1a986730cb2 0x117a00ec7dd0fae 0xb1c18889bf14be) (w 0x19cc31c867f0bf6 0x1f5c1ba87dd0ad6 0xa060a0886682bf 0x1f74423803102b1)))))) (q (q (q (q (w 0xbb40e88610852b 0x5a437580d10ad6 0x1ee441c810b0282 0x1ea403a8295087a) (w 0x6c3ee82490fbe 0x4140af410b803a 0x74140870b0ee2 0x1f743eb810b0a1a)) (q (w 0x1f7412487df14fa 0x14c40ee84e4803b 0x139415785728217 0x7ca0afc6530d0a) (w 0x7ce3eb88470a1a 0x5660f981590f8d 0x7ce2c382490fbd 0x5a41758297019d))) (q (q (w 0x1ea405b804d0bc2 0x38417b89470632 0xd0435481810ef2 0x5040fb826108ba) (w 0x131416480170622 0x16ec2fd87d9058e 0x19fc2d383130dd6 0xb5c17b40e18ad6)) (q (w 0x1ffc0c0870b03ca 0x50419e810d064e 0x384255801b0d92 0x1b243eb877101fa) (w 0x2acc0bd40e1803a 0x2ad43758313057a 0x1f541e0814102d2 0x169c1ba87a90042)))) (q (q (w 0x1f5c2b5867f0122 0x74364843d0f72 0x1f1c3b887df01c2 0x1e1a070c1590492) (w 0x19ca070c0e103e6 0x17aa045c67f0116 0x56607080470b0a 0x152415680bb0ccd)) (q (w 0xb2434c803307ee 0x2cc411481f7014e 0x19cc2fd85a70cb2 0x5a4035856b0cfe) (w 0xce3f485070282 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072663),(1,127557242003632),(2,25389360799403214108672004),(4,991318),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,7858970574622003503157),(10,1261025489527685125),(11,11364455386439483572229),(12,3657466509564589096996329255478437743019212816),(13,12953264180),(14,123155570753623),(15,139101174472756),(16,15369674953),(17,5608355191693888880664),(18,8301989706253074374761),(19,69219305198675320667283497),(20,8302007725051711062136),(21,106111194005528),(22,6937277362911205783907758458003481),(23,9798992004),(24,125908377215129),(25,2810204265934258645142986951132340098041184285),(26,31435871731111196889497625),(27,1135013217291935796),(28,4848053035393928077750642427559988),(29,3800421132487614603289),(30,128450951049373550557331463),(31,36573843430028458187890713),(32,70125999576903139081117856),(33,12618473732320418054166),(35,2072697),(37,138548733771828),(41,10330568516987066195975),(43,983009019209883096316450643986),(49,21762140573662811898560516),(50,79723788034088),(51,138554371768461),(52,8560271153680745005191),(53,110510113611816),(54,79723788017704),(55,84121834528808),(56,84122371432488),(57,110510650499112),(58,110511187370024),(59,2072696),(61,138546787024920),(64,36573843150775042707734545),(65,253),(68,16980123839),(69,113945169672348716788785193),(70,117108995416116),(71,10603405335),(72,113945095885364726375833625),(73,62871780364728738858016904),(74,15237474523479364001833),(75,123709353599129),(77,131402243891334),(79,1013431976244912329),(80,7637744768020833730696),(82,80273342496821),(84,886398317425758365056938467369),(85,28412155085388391460806675),(86,972865490711109768),(87,68010084109550616089894943),(88,1013430326977044532),(95,1396163717200535583),(97,1013428677710028996),(99,26296350433634148407255060),(100,7969898751339229552775),(101,1736758),(102,3136216737647471829014),(103,8560081975006121230376),(104,1044931881580167208),(105,623991905910098031680484311174),(106,31133566345106709893292054),(107,1071982619355644077),(108,36270984592152817551253529),(109,106389051217826614702506001),(111,990910679572783156),(112,15033376864),(113,117108257234996),(114,37782510923150869070585881),(115,1013427027636887685),(116,117108525670452),(117,117107988668468),(118,1044930232312725544),(119,7822122130718134927413),(121,562197647966791730944219014152751562432537),(124,89468960183616749412098086),(125,12618036868861837647879),(127,84625951183758698876117000),(128,886396201694835028218805321801),(129,12819161222),(131,84628386433217748785111057),(132,87421443301508),(133,13134644787616005136429),(134,12953321524),(135,1013430876934627488),(136,83571205922840),(138,8302034751048126046365),(143,1013427027636887699),(144,76170886951906917381406919),(145,113945095885364726577160217),(146,36573843389496062548303903),(147,4464575984431777783833),(148,7416311780993062305927),(151,106115624304680),(158,7121168344774290382871),(159,1013430326977372313),(160,12953460776),(161,125905154768936),(164,544992733677674518),(165,1013431975707672733),(166,8560248627433049227397),(170,1013427027905683604),(171,8301994212603360124980),(172,15033376853),(173,8265145762651439693968),(174,117111478222948),(175,1032479775680835256241600503829),(176,1860034478551121951),(177,869298093988085920),(179,8302021240249243934873),(180,15638011944),(185,4611924725152235044872),(189,106115557081140),(190,113945095885364726577160233),(191,7969930299079226761256),(199,123709823770784),(200,711652309847171095),(202,702645112807104545),(205,105565935476894),(206,900799098364567561),(210,562205959759089589286293044229650571116552),(229,475405548928975521623812079647),(230,711652312061845537),(231,1013431976445812881),(233,524934334982823161543476322326),(235,1013428677172764817),(237,36573843430028459395964969),(239,1135037413527888044),(240,103370536815168864699801625),(241,762601289559132618884565319686),(242,95118829191208),(243,125905692565544),(244,90718635196456),(245,1013427027905683616),(246,923344037020311688),(247,12953551023),(248,1540341030032162838),(250,1026915284114505781),(252,106115556941876),(253,1044947826982265005),(256,3837386685925652897799),(257,124825465155388385798840342),(258,1026926276277772352),(259,96218475716648),(260,110629920908487532063866950),(262,7084346957107567919145),(263,14228324376),(264,10330361345906179227665),(265,14228357148),(266,1044961021927202980),(267,99136381680793537099407385),(268,11437373172956054994975),(269,10330568530181138620424),(270,11879686184),(271,8301994214252627615901),(272,792724804889280552),(273,1044931881714614312),(274,1031448023484866600),(275,99135717629532080812924953),(276,1044931881714384936),(277,15638241320),(278,1736806),(279,2535556246633138598848614415646728),(280,1135012122142826652),(282,1013430876397641887),(283,215421213909605466986906886161),(284,13208337187767973240839),(285,12483674284),(288,8117436684477735870612),(289,1603338648726937645),(290,386273866100396598490600562713),(291,11879456808),(295,8301994206003068969000),(299,762601289559132618884565377030),(300,3837386676579804168214),(301,106113610686516),(302,13893116063),(303,544994935452770340),(306,8449622214986440482936),(307,8744747601617900642452),(308,12617809972),(309,557140419720475068624024051720),(311,8560262142083443753095),(312,8412152194057900466201),(313,123708548309145),(314,11007066164),(315,70125999545369695217778824),(316,26296350424615404213313556),(317,8302030245798761136152),(318,36573843204818238504640534),(320,106113543643176),(321,1135037413527748797),(325,1387177409069359124),(326,557140121031331022552951160860),(327,1022569908321455219912766332937),(328,12617678900),(332,12617996332615759814681),(333,7859218307790176198696),(337,106113409425448),(342,86),(350,106115557072948),(351,103365100077108),(357,10330505473188882989061),(358,972894630654976052),(359,9298023809291899797556),(360,1950092727538901018),(365,1135011021691519029),(367,36573843294902875569987601),(370,972894630990356532),(372,1736824),(375,959351393092788276),(376,106115557081245),(377,119860996194508),(378,123709555335328),(382,117110606078004),(384,36573843294890230783574033),(385,1044961021926613044),(387,124826018373041568799252505),(388,76170481055921719178928181),(389,120410818732189),(390,1013430876934512785),(393,1387177408263856153),(394,117110606028852),(398,127558718169140),(399,10330505473189151449105),(400,1044961021390094500),(405,65977207939137),(406,1013431975707664541),(410,8302030245798761463872),(413,93997782959210404992327709),(415,113949449321478517550407721),(424,108210962388052655999623236),(425,206716307038249),(427,1878056573507633157),(436,1013427027301343385),(437,8781663611061588770958),(438,8302021240249243664543),(439,8322482263),(441,13872852346926061133848),(446,12027736547755672788998),(450,13826056326),(452,1396172513025007638),(454,5679631829143646060664992987029524),(456,812155164550267817068918784008),(459,3800421132487614603286),(464,1013428677710028960),(465,1013430326977396884),(466,68010268667072701447536797),(471,18135842788718783878053908),(476,32039854985043494433767428),(480,36573806527533111514046489),(485,31133566345106709893324822),(493,130567973429475023482552332),(500,1062963875161702575),(506,1612345848116158543),(514,8449622214436684669076),(532,7121298993149788815517),(544,886396201694690895436865437737),(550,106114684526745),(551,12953313437),(596,7674714813513627435144),(599,14942340133497879494687),(611,15237474523478155927583),(631,13208364209366677250121),(637,1013431426489106552),(655,1013416030842953887),(658,981897982156251301),(659,123709353992393),(660,1135017065582633065),(661,36573843357958767911313428),(669,1135032458745421929),(672,109959283810358),(674,1135037413527748780),(679,1013430326172065945),(712,224851335888900),(713,3481897),(717,123709823377553),(718,1819512527466643500),(719,1842030525603495980),(720,3514711),(722,8302034752697057943709),(723,3547445),(726,70125741236909466212040728),(727,9298230997419579539653),(728,1013430875927609497),(732,3514649),(733,3547417),(735,3547421),(736,3514655),(737,900805695502098460),(743,1013431976714739913),(744,2109531549725444853037173026586632),(746,10330316306611169271816),(749,1783483730447679532),(750,123709823844559),(751,14228652096),(752,51509735027116656698609248628595900420),(756,85770229178396),(757,16912449621),(758,16913170556),(760,197366028484630),(765,3547447),(773,3547457),(777,31133566489232894025056278),(784,3481929),(785,3514697),(793,105561505857633),(796,3383639),(799,3468379737511575207961),(803,15348127970173423058976),(805,3514721),(809,3416421),(812,3383655),(813,3481959),(814,2941239),(815,120960776314949),(871,11437850625441566220312),(907,544992733543440420),(910,106115489849489),(911,26296534901074886576562205),(913,1135034664748851407),(916,125352446599209),(917,1823973793681547270),(924,1387164214594281513),(937,1134992872366907445),(969,1878056573977665577),(970,119860593524856),(971,1396163717603188767),(975,123710025072775),(981,125357748330601),(1023,12953575596),(1024,28412966809682178847457288),(1025,3579060201952221798408),(1026,12618009843414641926169),(1028,3383607),(1043,725145517147291678),(1046,9298059812248247607377),(1048,7121159369465303056526),(1052,977365238222061640),(1064,9298230997419579277484),(1067,1013430875927584921),(1075,106114684543129),(1081,3416373),(1089,1013428677374107801),(1095,8560262144832491298952),(1099,869291495843684413),(1114,1261089811427696662),(1116,86867257270295),(1121,130857454641328),(1124,10330847735215691055112),(1125,7674633752569565028488),(1133,106115489857695),(1134,1013431976446255264),(1137,109959283810345),(1143,1071982620496699568),(1149,1013431976714281105),(1150,1139534415280119956),(1157,13208332683068834390054),(1163,26296534923593984560586772),(1171,106115690315806),(1172,227053312335894),(1178,981897982156210240),(1180,869298093987987615),(1183,869298093987979421),(1185,4464580488031875031071),(1187,4464580457792821968904),(1188,11953868506667541897220),(1191,13134644787616005333060),(1194,2213847997219260776468),(1196,12953534641),(1197,138551350992993),(1199,1396146123605008409),(1206,8412688192242478907524),(1210,68916815471344631649206420),(1213,106115489857681),(1219,13134644787616005333065),(1225,86869472370711),(1227,8302034749398522790045),(1235,1013431975439237273),(1242,139102516682909),(1247,1860047126223708230),(1248,15200585535083281694728),(1257,14899724463),(1260,1013431976714305681),(1262,15101190334),(1270,130856984756383),(1275,118761551667348),(1279,1013428677374107793),(1282,10330505479785952755729),(1284,1387144422915022868),(1290,206716307021865),(1293,123709823869082),(1295,8302034751047790502041),(1298,7563957791726800871560),(1299,119860593524790),(1300,128108407095337),(1301,127557309161648),(1306,990910679573102613),(1308,1135026966690889852),(1310,119860593524838),(1314,8818588621107931717828),(1318,981897982155882520),(1321,1396163717401862169),(1324,648584323548848153),(1325,4464580457792821968916),(1326,31133418915280303409061913),(1330,1013416031782568089),(1332,14899601567),(1334,544992733207773206),(1343,68010268698593498040434704),(1347,752181411314696312),(1348,36573843357940076079423508),(1350,792353564936710433623025090592),(1354,13826056359),(1362,1387164214594281517),(1365,36573843357952170841579545),(1366,123710025072760),(1370,8560316177031829520541),(1371,648584321401364505),(1373,1013429776953213048),(1374,138546518958145),(1375,65976536342551),(1378,10330568530181138620436),(1381,262474421489161483201370275844),(1394,981897982156275784),(1398,238048294379540),(1401,13134568225872583925796),(1409,154485075001366),(1412,65976536735815),(1415,109959283810405),(1423,70125999545369695016329352),(1426,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2748497 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x8a438a81f712bd 0x2ad42fd86d5127e 0x15ac37b867f089a 0x5a40a085070066) (w 0xdc3be87e900d6 0x1df2019c0210fe2 0xab41ba84ad024a 0x1f1401987b50a1a)) (q (w 0x2f418086b0814f 0x1b5437b8181035e 0x219c22780370686 0x14340538715064e) (w 0x1f1401987b50282 0x16143f8858512b6 0x22c1e0807a8067 0x22e3be87f7142a))) (q (q (w 0x843da81db0ef9 0xab4053c08b0fd2 0xcc28785850f8a 0x22e04582ac8067) (w 0x16140ac80330fe1 0x29a019c0e1008e 0xab43e287f10a1e 0x17ac0708585008e)) (q (w 0x29e07080470b0a 0x2ee2b581230011 0x1fc43be85850f6a 0x4962c2850502d2) (w 0x56629d80210a51 0x56a0edc0fd0011 0x274c01085671186 0xbc455a81b90a9a)))) (q (q (q (w 0x6044aa80bd0dee 0x56e19e834305b2 0x47402681030451 0x1c542fc818d0b72) (w 0x56c1888327058e 0x15aa081c77d0282 0x76c081415b8246 0x17ac3e281250efa)) (q (w 0x11c4ad8033014e 0x161401b80e10b0a 0xde070804712b6 0x250a081c2db03dd) (w 0x243be871502b2 0xc442c2814110ce 0xdc36a833d12b6 0x16144ad80a70282))) (q (q (w 0x22092c04701c2 0x19f4311839506ea 0x134038882d0ad6 0x76e2c287b50fe2) (w 0x5a40ed820b0441 0x50422681030a0a 0x5640ed41ef92b6 0x16140f780d100ea)) (q (w 0x1c5a0f7c95b0282 0x8a20f9c1d10a0a 0xb640f981db0416 0x504226810302b2) (w 0xdc01586d503de 0x256c0928033014e 0x76e0708585008e 0x8403a814d03e9))))) (q (q (q (q (w 0x7bc12681f303b6 0x1b54019812505b2 0x161401b802b014e 0x17b402380e112b6) (w 0xae0708585008e 0x8ac29c821d0ad1 0x17b42c385de8067 0x197c1c74037808e)) (q (w 0x1df2053c4d50826 0x220c18887151286 0x123c51c842313ba 0xac23180a7090a) (w 0x19f431187f106ea 0x11c2c380090ad6 0x2c9406140e1806e 0x38425b84b31472))) (q (q (w 0x161c01b802b08c6 0x4dc16840c3808e 0x19b438a82850b3e 0x66410488830666) (w 0x28e42f483ef0846 0x121424784930612 0x160c3588311014e 0xac23184c3039e)) (q (w 0x182c1ba87f7006e 0x98c33e86230cfe 0x1fa427785471216 0x15ac33986590186) (w 0x1ed4004804b0a52 0x38602385870fe2 0x17a41a58a351411 0xe8408081b706a2)))) (q (q (q (w 0x28e422183cf091e 0x1fa407084b70966 0x169c32c86230186 0x15ac33f86730cfa) (w 0x1fc43da85290096 0x118c00480470b0e 0x2bb2025c0370056 0x29c22a86250166)) (q (w 0x24d405882ed0056 0x177426a828d085a 0x1e443c0802b08c6 0x250c3b340a7808e) (w 0x1e2c18887810a1a 0x108c4ee88830e02 0xac23180a7066a 0x14340048375006e))) (q (q (w 0x29e02587810f16 0x143400483750395 0x1c0425387810f16 0x12c01580a70976) (w 0x161c05d87f08097 0x161c023877d008e 0x161c3da85290222 0x29e004804b008e)) (q (w 0x2ee286815b0ecd 0xa3c31189870349 0x19cc33e86530cb2 0x30e28683750cea) (w 0x1e043c580bb0d7d 0x12e004804b014e 0x5a43f4808b0fe1 0x173c2428a390e46)))))) (q (q (q (q (q (w 0xdc010809f0b0e 0x22e01580470096 0x215c3a989170ef9 0x2cc29586d500f6) (w 0x1c5451c848f02aa 0x22c25d84b70966 0xac004858702b2 0x22e02380370096)) (q (w 0x1c043b381fd0431 0x2774188878b04e6 0x8419a872302d2 0x1afc1e08766814f) (w 0xd4c33f85fb014e 0x5a43c587890012 0x22c2e783350e46 0x11c02580370042))) (q (q (w 0x9b410640a78056 0x118403480d28177 0x15bc3c940698042 0x7641a9825f0cea) (w 0x843c4878b0f22 0x24d41ad806902d2 0x29c25984b70116 0xac023804b006e)) (q (w 0x1afc54486e080d3 0x2cc034815701d2 0x12cc380893502aa 0x81405384bb096e) (w 0x2402580210116 0x96a01bc02b006e 0x3c052404b838a 0x52a034c00b0022)))) (q (q (q (w 0x244362408b837a 0x32c21e83750ad6 0x5045328009045a 0x8b2048c02b006e) (w 0x22048c0910a1a 0x24604887a5087a 0x32c21e89430e0d 0x1ffc19380250012)) (q (w 0xdc01580910622 0x1b3418986ee804b 0x12ec38340918fe2 0xdd41cb833f020a) (w 0x32c21e856b0f4a 0x944718009045a 0x35c51440258056 0x29e211854b0ace))) (q (q (w 0xe8409f82f500d1 0x34e231801b0386 0x12cc2c18547137d 0xdd43b9822500d2) (w 0x1af43b587750186 0x15ac33989dd0efa 0xdc01280d30012 0x26fa06bc02b008e)) (q (w 0x10a2070c6c306ea 0xc4c3728111837a 0x11c07081230f6a 0x169c33980370282) (w 0x160c2a389d30cfe 0xac4ee80690966 0x384088809081c3 0x11c03484b313a6))))) (q (q (q (q (w 0xac4ee80370282 0x1b92070c67f0b4e 0xdd43da86c30626 0x160c0458547137e) (w 0x22e01b80470056 0x1ebc36180171595 0x111422f83750886 0x169c2dd808b094e)) (q (w 0x15ac33986390cfe 0x6f41a14017879e 0x8d40c880170122 0x35c070848f085a) (w 0x5042b5867f0b4e 0xdc01280d30012 0x29fa00bc02b008e 0x2f44aa81810326))) (q (q (w 0xbb4011850d01fa 0x6044ec86aa8117 0x2f40b9895500ba 0x22c3d686cd01fa) (w 0x274c08885c305da 0x89403484850966 0x5c0ac87ab0a82 0x240a0844913ba)) (q (w 0x11c01b802501a6 0x45436f40178056 0x7c40578aab094e 0x1b3c52988b9124e) (w 0x19fc33985fb0c72 0x24012802b0ad6 0x22e01b83270622 0x5bc25780870b39)))) (q (q (q (w 0x15c40c483db02e2 0x1c1435282dd0ade 0x8c28682570f5e 0x1aac02e85d4810f) (w 0x2be3d686cd0e1e 0x5bc027809d010d 0x1c143528189023a 0x4cc05780230a1a)) (q (w 0x16e42e084851436 0x17ec034834b10e6 0x10e427a85f50bf2 0x14e416384130846) (w 0x64411281e70066 0x15040ac87ab161e 0xc9c11e808b0a0a 0x112400b83110ffe))) (q (q (w 0x11c01b802501a6 0x116a00bc0090056 0x19041f285bb1192 0x133c0f88a270aca) (w 0x129c25984cd09a2 0x5ec02e854d13a6 0x1af43b5869f1172 0x7140d9818113ba)) (q (w 0x15941f284528047 0x12cc26884cf149a 0x9ec0bd854d13a6 0x27dc572404f93ba) (w 0x48c4e984b3099e 0x2cc2dd80af02f6 0x27742b58a5b0cfe 0x6cc0c881c50302))))))) (q (q (q (q (q (q (w 0x1e2043c02b006e 0x5ec11180d1040e 0x14143d581430606 0x714011804f010e) (w 0x34c0a0833d0686 0x5c004802b004a 0x7941344023806e 0x5c01187ff057a)) (q (w 0x59c0344017806e 0x8e23181c30742 0x169400c831f0dbd 0x1ddc261846f0966) (w 0x1a4247802680f3 0xf4420983f500f2 0x89c3b983950696 0x1dd4061806106ea))) (q (q (w 0x11c3be86bd0ed6 0x196433f85bb0892 0x15ac33e86230ce6 0x2401b80250046) (w 0x9e015801711c6 0x1e636680a90d85 0x3cc18583190e1d 0x1fc43f587ad0122)) (q (w 0x151c03c812714a6 0x17ec02384b30b06 0x19cc32c867f0b4e 0xdc4ee80230ad6) (w 0x3ca03cc02b11c6 0x1eb4366870f017e 0x6441c487f10fd6 0x1a4247842d046a)))) (q (q (q (w 0x17ec2d3802700f2 0x8c2b5867f0ce6 0x9401b804713ba 0x5c471802b0012) (w 0xa7c0538022804f 0xac01387ff0116 0x5c4718025006e 0xe8c059838c8047)) (q (w 0x9e1a584850966 0x22e410884430031 0x289c24782350dfe 0xf4420983f5004e) (w 0x19643118227042e 0x19cc33e80c30b76 0x1dd41a983750cfe 0x1ddc3be86bd0ed6))) (q (q (w 0x9422480470986 0x6c00b88e30056 0x6600480370046 0x1b34361817d06e5) (w 0x60401c402791c6 0x12cc4a389d30b06 0x1eb451e8061090a 0xac4ee88e3007e)) (q (w 0xdc00d802701fa 0x1bbc0fc83408073 0x1aac0c081830552 0x1c3c03082df128e) (w 0x10b411a803f0f5a 0x9c07e8039091e 0xac01289dd0032 0x8c00d801711c6))))) (q (q (q (q (w 0x136a012c009006e 0x522013c4850966 0xa7c05380190322 0x9418887ff064e) (w 0x5c47180230036 0x5e01b802b0012 0x44007800b005d 0x287a007c4230017)) (q (w 0x1214005401188c6 0x441d084d90846 0x2a00cc4630386 0xb22011c36d0972) (w 0x13440480cf03ee 0x9618981730bce 0x5a4233804102fd 0x10f43628433134e))) (q (q (w 0xe601580170012 0x4c3cf84330021 0xdc03a824f015a 0x5c01581eb08c2) (w 0x50401385ac8023 0x7ac008843302d2 0x5c01580370072 0x164c07c87ba8023)) (q (w 0xb2410985f70676 0x7f42878105092e 0x12dc116870705e6 0x16c44d382730a9e) (w 0x10f401b80cb0d8a 0xac00880170012 0x137425b800a8023 0x11840f58433004e)))) (q (q (q (w 0x5c01580110027 0x7ec2d282f28023 0xbc408881630b02 0x159c2a68003006e) (w 0xe600b802b0866 0x84c0e9851f0049 0x50406580fd0072 0xdc02387c502d2)) (q (w 0xac0048011087a 0x49c0654025802e 0x4c0128039845a 0x5c01580090022) (w 0x23c21e81d28023 0x11c00485ed041e 0x440e181b3037a 0x173a012c02b006e))) (q (q (w 0xd6c00584850966 0x5040018567148a 0x94230843302d2 0xfe00b80370056) (w 0xe60048039041d 0x10635e82450dfd 0x1acc36683cb0d95 0x49c13e86ee80d3)) (q (w 0x1ca4020819100d2 0xfc01280090042 0x6cc0de8181002e 0xac01b80110386) (w 0x5ec2bf833c8023 0x5a40a085670a9a 0x4400b802b0866 0x6c01c8025806e)))))) (q (q (q (q (q (w 0x20201cc0370022 0x130c35e869f027a 0x9400480110036 0xdc01581c50302) (w 0x240c88a6c807f 0xdc0d980110036 0xe4009803f03fa 0x106012802b002e)) (q (w 0x7f42a385f109fd 0xa0c128826880d3 0x842e7809f03be 0x1ffc027833c80f3) (w 0x12dc259800b0a7e 0x6c023856500f2 0x4c21980370022 0x11e01580170072))) (q (q (w 0x12cc293852508a5 0x27742c1826904f6 0x6c02383370672 0x4c0088461006e) (w 0x1a400b802b0072 0x1ca401f81910d9a 0x6c0048021004a 0xe400981b30022)) (q (w 0x11e0158037002e 0x251c02d80410d55 0x1ca401f8191008e 0x9400480110036) (w 0xdc0e281b30302 0xe401580130042 0x9440684009802e 0x743e340118496)))) (q (q (q (w 0x2c2118a2a802f 0x7611581430642 0x722012c1e501d9 0x23bc0058437097a) (w 0x274c42888c30ace 0x4340bd82310a9a 0x7e400f801b0006 0xc6c2ed402b857a)) (q (w 0x29201bc2c70632 0x19403681650276 0x91c512849d00fe 0x5a403a888e8073) (w 0x10611587e6807f 0x6a40c7832d0015 0x1340f6819c808f 0x1274246800a809f))) (q (q (w 0x16e02d80fe80cb 0x2a034c44f0de9 0x1cc58f406d891e 0x1fe05e83ae80f3) (w 0x1f42040c2650809 0x225c159408786de 0x16d42d988731252 0x6740b9408b8236)) (q (w 0x1f7427d859a811f 0xbb404780c7032e 0x23e36987d1017a 0x1f74400803914b1) (w 0x22c4f684a70166 0xbc4027854d14d2 0x69c185893f0f2a 0xec0a0808f0dea))))) (q (q (q (q (w 0x1ecc3e883750da6 0x1fec3bd832704ba 0xe63c787ef0106 0x1b4c3bd80e500d1) (w 0x1a63e880010ff6 0x1f4455f803905d1 0x10f43e140398da6 0x1f44048c013011f)) (q (w 0x1f744138090813b 0x5b43c787d100d2 0x10541dc40398072 0x132c09c813507a6) (w 0xbb4240815102a6 0x15402c80010ff6 0x3dc3f980bd022e 0x1c4c25686d3031a))) (q (q (w 0x33a02ac7d10072 0xac40e881dd0082 0x26d42f087fb05d6 0x7dc0ff804d016e) (w 0x18fc40181190596 0x63407b87f3017e 0xe438984ad0da6 0x1e3c0a087d106ea)) (q (w 0x1f0c02a86f50ef6 0x16fc322843d14ba 0x18e42fd85bb0b4e 0x1b4c3f781e10c82) (w 0x1f4401c8713095a 0x3041ab40418f66 0x11140ff810b0bc2 0x20240b08203017e)))) (q (q (q (w 0x3dc2da85b30ca6 0x105c3234055895a 0x11f4297806302be 0x1964101802d0472) (w 0x5408e84ad0c72 0x3dc02a8119016e 0x36c0314059831a 0x12b401680fb08fa)) (q (w 0x63407b8015023a 0x17841758aa4805b 0x17ec05f8a530636 0x179c322802d0c82) (w 0x46400a80b700b2 0x843f3808700aa 0x3dc3f9843d0f86 0xe438986d3031a))) (q (q (w 0x1f443f78041070e 0x3543bd402d8ef6 0x10f43e180210fce 0x1c4c36980f70fde) (w 0xb402087d10072 0x106176807e805b 0x16dc05986210721 0x104c0ce811d0116)) (q (w 0xdd4249899711f6 0x10437a81bd0f66 0xe438987d101ee 0x1e3c36980830ff6) (w 0x9aa02ac02d0fba 0x23a02ccaad009e 0x1ecc1ba805900aa 0x1f4407b80410dea)))))))) (q (q (q (q (q (q (q (w 0x20c3fd80390e26 0x1b4c3c7802d0fba 0x42c05f85e080ab 0x17ec32980c1016e) (w 0x18ec0ff808b0a12 0x18fc02787e70c82 0x129c556826503c2 0x1fcc2498997061a)) (q (w 0x1bd40de87b306ea 0x1fec3e880f70082 0x1abc21c878f0106 0x1c4c36980550312) (w 0x13e01687dd0072 0x13c23581d70051 0x1540c486af0872 0x3dc02086f5037a))) (q (q (w 0x1fec36980390e26 0x1e3c01687dd0106 0x5043f7877b0fa2 0xec3f740298f1e) (w 0x1b4c3e8877b0077 0x272014c0290f66 0xb43ee878f037a 0x1c4c07b80410dea)) (q (w 0x1fec36987d10072 0x2af2014c0290106 0xe6014802d80ee 0xa4016c02d0fb9) (w 0x1bd40ca80d88083 0x21c17186d30fa2 0xc2c023404f8052 0x3343e180478926)))) (q (q (q (w 0x1b4c3e8877b01fa 0xa404382e30082 0x16602784a700ab 0x27fc031c99708d5) (w 0x1abc034c4390352 0xa43698059033e 0x16602784a70082 0x16cc40487970ef5)) (q (w 0x1f4401486d30436 0x18e03184dc80ef 0x1dc0ce84390376 0x1b4c02780590e26) (w 0x15202cc4a70082 0x1b4c25d8069156e 0x15602780410052 0x73407b8b091001))) (q (q (w 0x1ecc3e880550e26 0x15602c80290da6 0x6ec5128aad00c5 0x18421c8247009e) (w 0x10402a804d033a 0x173a020c6d30f66 0x5a403c40558926 0x1f4410f808e80b3)) (q (w 0x73413c40618866 0x1b4c3e880610e26 0x21c171804f0082 0xa601c87dd0052) (w 0x1f740aa8aad00a9 0x2cc06287c30072 0x1b4c020804f0052 0xe60fe82588053))))) (q (q (q (q (w 0x1ffa020c2810051 0x25ec254834304a6 0x104c20c86af037e 0x10c31c86450996) (w 0x13e3d981410fde 0x191431c80430fdd 0x1c435784190996 0xa42408187009e)) (q (w 0x10438984ad0f66 0xa8c37a40438fa2 0x11e2021c0290086 0x51c096829b08a2) (w 0x82c00680450092 0x9342b0833d0b02 0x5340fa82330022 0x1194010803f0f2a))) (q (q (w 0xc03a80d10452 0xa8c08181690282 0x10c433808f0052 0x1e3c01487d10282) (w 0x1dea001c0870ada 0x1fbc1ba85110072 0x1f0a008c7b30fa2 0x1ce421e803982ba)) (q (w 0x10e3e884c70bce 0xe2421e833b0071 0x113c37a877b0fa2 0x1dea01cc0110fde) (w 0xe438987ef0086 0xe3c780030022 0x1f444c980410f1d 0x2544e040398006)))) (q (q (q (w 0x106402f83750a22 0xaa4020c6af0fde 0xa4082871310ce 0x1e3c3bd87d10f66) (w 0x3ba01cc0390006 0x1c064812908ca 0xb544188099001a 0x236c15489590526)) (q (w 0x6ac433825d089e 0xc07880391326 0xe3c780290fa2 0x42003c71d0081) (w 0x1dec0038713020a 0x21c17686f50546 0x1e3c01487d10f66 0xe22003c00305b2))) (q (q (w 0x902006c4410cba 0x4649c825d00ca 0x1c4c082800d0fdd 0x8406e87e70022) (w 0x6d43bd82a30fa2 0xbac37a808f0052 0x1c04382ed05ba 0x1f443c7800305b2)) (q (w 0x23a001c7d10656 0x1f7401487d101a6 0x2ab2003c78f0006 0x3626c84df07ba) (w 0x220c1d0836d1575 0x1f7401cc1ad08c6 0xf2020c0290006 0x214028803d83ee)))))) (q (q (q (q (q (w 0x8ac0f180cf06ee 0x21401e404389c2 0x8ac0f1822306ee 0x1c4357896d09c2) (w 0x118c3d9804d00de 0x41401480030fba 0x2e405985f704fe 0xac411f81d10516)) (q (w 0x1fec3cb85f510e6 0x1c4c38f82e10002 0x1f443bd80070082 0x1f9c30987ee807b) (w 0x1abc110804303ee 0xc3ee80290382 0xac40e885f7020a 0x1f443cb85f510e6))) (q (q (w 0x13ea021c77b000e 0x2ab426e84d90846 0x8fc01e80430742 0x21cc14582b10172) (w 0x42fa827f0ff6 0x10438987970e3e 0x1dec00387d105c2 0xc3ee84630f66)) (q (w 0x341b4403d8052 0x3637a81b70926 0x1f740148463007a 0xf63e8808f0006) (w 0x10cc0bf81ad04ed 0xf4233816900ea 0x10600187dd0052 0x16bc06784071529)))) (q (q (q (w 0xac4000827f03a2 0x17d443982e10e3e 0x2ab41d240018f2e 0xfc00086f5036e) (w 0x10cc1db817f0042 0xf4233816900ea 0x1c4c00187dd0052 0x1f443bd80070082)) (q (w 0x1aba000c7d1011e 0x6b40e08713046e 0xc3ee80290fa2 0x2ab400c40078002) (w 0x6623181c30742 0xa1c55681cf0d5d 0x1f44003871f0742 0xe438984630002))) (q (q (w 0xc3ee80190f1e 0xa4231800d0052 0x23c3bd80030fba 0x237400540018fa2) (w 0xe1d0836d0046 0x1e1d6826f0709 0x3a000c0090001 0x12ec023400d885a)) (q (w 0x1c8c242806c801f 0x660b480210b9e 0x6b400140238976 0x9c005400388c6) (w 0x192013c2f50742 0x1f4150816b0142 0x70421c80268053 0x24043403d88c6))))) (q (q (q (q (w 0x10600486d2807f 0x10e0a180e304e9 0x43a022c0090f1d 0x11e23181b70926) (w 0x5a021c0010085 0x14442e840498b12 0xb9c02f828703fa 0x1bd435781810fde)) (q (w 0x2ab402381cf05ea 0x118c05880810f2a 0x38c01f83170092 0x6c3c780310f66) (w 0x6c31940318002 0xe400b803f0002 0x10c00480310e26 0x162401f40178082))) (q (q (w 0xb6004802c8063 0x88a01cc0010119 0x50418180d1150e 0x40a180390456) (w 0x2401680398f1e 0x51418e823a805b 0x29a427d87951436 0xc5c3898aad13ba)) (q (w 0xafa021c0010622 0x286c16a8181116a 0x7411d84fb13b2 0x159c2a6854b155a) (w 0x1abc12384390066 0x1ecc49485b3140a 0x5c01082ad01fa 0x8ac0a182150086)))) (q (q (q (w 0xe40008009005a 0xec156401d8012 0x1ecc00e8017005b 0x12a00bc0090042) (w 0x5c3bd401d8002 0x124c06f40178012 0x5c17440218002 0x1c7438940178012)) (q (w 0xce0d0818d0d5e 0x1f0a016c02d0f65 0x414840398012 0x10e00082be8077) (w 0x3aa023c00101d1 0x400f40498002 0x12e000817a803f 0xb3a027c0010599))) (q (q (w 0x417240518002 0x16000800480ab 0x43202fc00104e1 0x417740618002) (w 0x19600082fc80c7 0x1ea034c0010629 0x40ab406d8002 0x1d600080b080e3)) (q (w 0x7e203bc00101c5 0x400d40798002 0x1ee00081e88037 0x92015c0010055) (w 0x243ee40018002 0x1f621e82ac804b 0x11403fc01b0081 0x7e00f812e8103))))))) (q (q (q (q (q (q (w 0xbc024807b0085 0x1e4023803a8093 0x12603480488077 0xba034c2430511) (w 0x484005407b86fe 0x22e00487e6810b 0x4ac098806f0211 0x1be0d6846300ee)) (q (w 0x12c19c828307d1 0x2140bf408d802e 0x5a4219807500e2 0x1b4a042c01708c2) (w 0x1a047c78f0036 0x5c045400786b6 0x1b6041806c8117 0x28a010c4610041))) (q (q (w 0x16bc2b4809b00ce 0x71c0398059048e 0x16600b843302d2 0xa0c12a81df04cd) (w 0x152c4ba4067802e 0x2140124073802e 0x1b4c01f856d0062 0x162401240858012)) (q (w 0x25621e80388123 0x252042c2ad010a 0xab40188025012e 0x2a32018c0090da6) (w 0x24a4302800d00e6 0x19c0828317030a 0x1d403780650e26 0x1dec2b6807708c6)))) (q (q (q (w 0x162401282e70da6 0x2404280310dea 0xab404a803f055a 0x5543cf8018804b) (w 0x39c08f8047005e 0x2ab41ad826e805f 0x640b4801300b2 0x15b4017832f0866)) (q (w 0x44c2c487dd08c2 0x162401187dc805f 0x9401f856d005e 0x8e15680950012) (w 0x1447d84a70155 0x1a2002c14f0926 0xb9c39583330bca 0x46435780050dea))) (q (q (w 0x16cc3288015140a 0x162449487dd0c0a 0x80401f818b062e 0x7fc07e843d0072) (w 0xab40128375006a 0x22c01187b30a12 0x8ba002c0090ef6 0x1f72017c19f00ba)) (q (w 0x44c0d18195001e 0x13ec0268092801f 0x91c2cd822f0362 0x3c19587dd0872) (w 0x14389802f0d5e 0x8c3d9843d0072 0x243bd802501fa 0x16045803f055a))))) (q (q (q (q (w 0x1600280090fdd 0xcf403580010ffd 0x5040b4802b0092 0x14004878f0f66) (w 0x22400f40018072 0xe1c0ce822e801f 0x7e00b87e701fa 0x261c26584150201)) (q (w 0x194c221865b0c8a 0x201431d863d0c72 0x7c0d78713095a 0x6043f3850906ea) (w 0x1fec3f780170902 0x1f4401d86f5001e 0x23c3c7877b00c2 0xe400080050012))) (q (q (w 0x2ab425b80068003 0x118400c81690866 0x1e002878f001e 0x1ecc0ce822f0fa1) (w 0x209c3f780f5000e 0x18400e80870302 0x23c3c7877b0fba 0xe400280090fce)) (q (w 0x1f4421e80170002 0x161c480018012 0x1e03680910089 0x1e402381a70021) (w 0x1e03f8006801f 0xe642b280bb0821 0x1c8c0cd804f0a8a 0xf413989dd0a96)))) (q (q (q (w 0x2c25b84330036 0x5c000807500e2 0x243d9807711fa 0x10400384c31072) (w 0x232c025400b8072 0x17a008c71d035e 0xcac00cc001002e 0xa40b1401b8016)) (q (w 0x1abc02681b90552 0x11c07e8107023a 0x7600080790066 0x742d984c70fdd) (w 0x3e000800f0e26 0x1fbc57984c70ca1 0x43f3853103aa 0x142c4a7401d802e))) (q (q (w 0xdf44a483f10836 0x168432582990996 0xdc2fa85f90ca6 0x3f43f984ad003a) (w 0x43f386350016 0x443894017802e 0x18642c68481002e 0x15c2c886910c2e)) (q (w 0x2d4395804d086e 0x5408c811d0d5e 0x65c07e810700a6 0x2c3c7800f0dea) (w 0x143f7400f8002 0x6c00785b31012 0x1dec005801901fa 0x1600487dd0012)))))) (q (q (q (q (w 0x14007c0090f65 0x18c02a807a800b 0x5dc0bc817506d6 0x173c27d89dd0a96) (w 0x4600984610976 0x173c27d805113b9 0x16ca00ac155155a 0x540598ac5060e)) (q (w 0x20c0088713062e 0x8415680090ef6 0x419780050016 0x159412880428023) (w 0x152c04687ff066e 0x2ab42e784fb13ba 0x56009843302aa 0x540598b0300b5))) (q (q (w 0x7143f786af03fa 0x21c3c780fd0ada 0x4c004877b104e 0x130c0058011055a) (w 0xe40078001000a 0x4016877a800b 0x1c005c009070e 0x24a43024007800a)) (q (w 0xc5c37a82e70666 0x6040db8287020a 0x1dec3fd86af0e26 0xc47e800d004e) (w 0x1dc03a8463007a 0xab400486d30002 0x604080070072 0x1f4000800b0009)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h41 h44 h58 h64 h81 h92 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have good : Claims4 f s2748497 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z956,(R u101 Z1987 101),Z3608⟩,⟨(R Z296 u69 69),Z1187,Z2345,Z3866⟩,⟨Z528,Z1541,(R (R Z2618 u49 49) u59 59),Z3966⟩,⟨Z777,(R (R Z1812 u107 107) u115 115),(R u127 Z3257 127),Z4067⟩⟩,⟨⟨(R u65 Z63 65),(R Z1036 u92 92),(R u120 Z2043 120),Z3656⟩,⟨Z400,(R u120 Z1224 120),Z2377,Z3903⟩,⟨Z598,(R u127 Z1583 127),(R u120 Z2692 120),Z3993⟩,⟨Z795,Z1857,Z3328,(R Z4098 u124 124)⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1078 21),(R u57 (R u41 Z2074 41) 57),Z3724⟩,⟨Z473,(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2430 u107 107),Z3927⟩,⟨Z651,(R Z1656 u128 128),Z2796,Z4025⟩,⟨Z821,(R u101 Z1892 101),Z3465,Z4119⟩⟩,⟨⟨Z161,(R u21 Z1140 21),Z2260,Z3816⟩,⟨Z500,Z1512,Z2541,Z3946⟩,⟨Z716,Z1753,(R (R u120 Z2907 120) u128 128),Z4045⟩,⟨Z904,(R u101 Z1934 101),Z3525,(R Z4141 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z986 u81 81) u91 91) u115 115),(R u101 Z1997 101),Z3616⟩,⟨(R Z323 u5 5),(R Z1205 u56 56),Z2359,Z3876⟩,⟨Z539,Z1546,Z2650,(R Z3971 u107 107)⟩,⟨Z782,Z1819,(R u64 Z3280 64),Z4071⟩⟩,⟨⟨(R u65 Z69 65),(R Z1040 u92 92),Z2048,Z3663⟩,⟨(R u1 Z408 1),(R u120 Z1228 120),Z2383,Z3909⟩,⟨(R Z612 u92 92),(R u127 Z1595 127),(R u101 (R u85 Z2736 85) 101),Z4001⟩,⟨Z807,Z1862,Z3341,Z4105⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1104 85),Z2117,Z3760⟩,⟨Z478,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u64 Z2445 64),Z3931⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1698 65) 101),(R (R Z2830 u56 56) u63 63),Z4029⟩,⟨Z825,(R u101 Z1898 101),Z3500,(R Z4125 u107 107)⟩⟩,⟨⟨Z176,(R u85 Z1156 85),(R (R Z2272 u107 107) u124 124),Z3823⟩,⟨Z504,Z1517,(R Z2567 u58 58),(R Z3951 u107 107)⟩,⟨Z721,Z1758,(R (R u120 Z2911 120) u128 128),(R Z4052 u91 91)⟩,⟨Z923,(R u101 Z1940 101),Z3564,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1013 u28 28),Z2009,Z3635⟩,⟨Z334,Z1216,Z2367,Z3891⟩,⟨(R (R Z564 u91 91) u107 107),Z1553,Z2657,Z3976⟩,⟨Z787,(R Z1840 u44 44),Z3317,Z4077⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1060 85),(R u120 Z2053 120),Z3679⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2400,Z3916⟩,⟨(R Z617 u92 92),(R u64 Z1622 64),Z2771,Z4013⟩,⟨Z812,Z1867,Z3417,Z4109⟩⟩,⟨⟨Z148,(R u85 Z1109 85),Z2161,Z3775⟩,⟨Z488,(R (R Z1470 u25 25) u61 61),Z2470,Z3935⟩,⟨Z694,Z1728,(R u120 Z2888 120),Z4035⟩,⟨Z883,(R u37 Z1906 37),Z3510,(R (R Z4130 u107 107) u124 124)⟩⟩,⟨⟨Z184,(R u85 Z1166 85),(R u41 (R u37 Z2287 37) 41),Z3854⟩,⟨Z512,Z1529,(R (R Z2588 u113 113) u122 122),Z3955⟩,⟨Z747,Z1765,(R u64 Z3174 64),(R Z4056 u91 91)⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),Z3570,(R Z4152 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1018,Z2029,Z3651⟩,⟨(R Z349 u69 69),Z1220,Z2371,Z3898⟩,⟨(R (R Z588 u28 28) u44 44),Z1565,Z2667,Z3983⟩,⟨Z791,Z1847,Z3322,Z4086⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1068 85),(R u120 Z2057 120),Z3716⟩,⟨Z465,(R (R Z1314 u28 28) u58 58),Z2417,Z3922⟩,⟨Z622,Z1646,(R u120 Z2792 120),Z4021⟩,⟨Z817,(R u37 (R (R Z1888 u5 5) u33 33) 37),Z3437,Z4115⟩⟩,⟨⟨Z156,Z1129,(R (R Z2168 u105 105) u122 122),Z3784⟩,⟨Z495,Z1500,(R Z2484 u128 128),Z3941⟩,⟨Z705,(R Z1737 u33 33),(R u120 Z2897 120),(R Z4040 u107 107)⟩,⟨Z898,(R u37 Z1913 37),Z3519,Z4135⟩⟩,⟨⟨Z189,(R u85 Z1170 85),(R (R Z2325 u105 105) u125 125),Z3861⟩,⟨Z520,Z1537,(R (R Z2592 u113 113) u122 122),Z3961⟩,⟨Z758,Z1782,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4060 u91 91)⟩,⟨Z941,(R u37 Z1971 37),Z3578,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z957,(R u101 Z1988 101),Z3610⟩,⟨(R Z298 u69 69),Z1193,Z2348,Z3868⟩,⟨Z529,Z1542,(R Z2619 u59 59),Z3968⟩,⟨Z778,(R (R Z1815 u107 107) u115 115),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4068⟩⟩,⟨⟨(R u65 Z64 65),(R Z1037 u92 92),(R u120 Z2045 120),Z3658⟩,⟨Z402,Z1225,Z2379,Z3905⟩,⟨Z602,Z1587,(R (R Z2697 u115 115) u124 124),Z3995⟩,⟨Z796,Z1858,Z3335,Z4100⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1080 21),(R u57 (R u41 Z2076 41) 57),Z3756⟩,⟨Z474,(R (R Z1339 u89 89) u122 122),Z2435,Z3928⟩,⟨Z654,(R (R Z1657 u92 92) u128 128),Z2797,Z4026⟩,⟨Z822,(R u101 Z1894 101),Z3488,(R Z4121 u124 124)⟩⟩,⟨⟨Z164,(R u21 Z1142 21),Z2262,Z3818⟩,⟨Z501,Z1513,(R (R Z2562 u49 49) u58 58),Z3948⟩,⟨Z718,Z1754,(R u120 Z2908 120),(R Z4047 u124 124)⟩,⟨Z906,(R u101 Z1936 101),Z3546,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z988 u81 81) u91 91) u115 115),(R u101 Z1998 101),Z3619⟩,⟨Z331,Z1213,Z2361,Z3881⟩,⟨Z543,Z1547,Z2651,Z3972⟩,⟨Z783,Z1822,(R u64 Z3283 64),(R Z4072 u115 115)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1041 u92 92),(R u120 Z2049 120),Z3665⟩,⟨(R u1 Z411 1),Z1229,Z2387,(R Z3911 u115 115)⟩,⟨(R Z614 u92 92),(R u127 Z1599 127),(R u101 (R u85 Z2742 85) 101),(R Z4003 u115 115)⟩,⟨Z809,Z1864,Z3345,Z4106⟩⟩,⟨⟨Z139,(R u85 Z1106 85),(R (R Z2143 u44 44) u58 58),Z3762⟩,⟨Z479,(R (R Z1366 u28 28) u59 59),(R Z2457 u44 44),Z3932⟩,⟨(R Z668 u69 69),Z1712,(R u127 (R u120 Z2840 120) 127),(R Z4031 u124 124)⟩,⟨Z827,(R u101 Z1901 101),Z3505,(R (R Z4126 u107 107) u115 115)⟩⟩,⟨⟨Z177,(R u85 Z1157 85),(R (R Z2273 u107 107) u124 124),Z3824⟩,⟨Z505,Z1518,Z2579,Z3952⟩,⟨Z723,Z1760,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R Z4053 u91 91)⟩,⟨Z924,(R u101 Z1941 101),Z3566,(R Z4148 u115 115)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1014 u28 28),Z2011,Z3637⟩,⟨Z335,(R u120 Z1217 120),Z2368,Z3892⟩,⟨Z565,Z1554,Z2661,(R Z3978 u124 124)⟩,⟨Z788,(R Z1842 u44 44),Z3318,Z4080⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1062 85),(R u120 Z2054 120),Z3689⟩,⟨Z459,(R (R (R Z1311 u25 25) u28 28) u58 58),(R u127 Z2411 127),Z3918⟩,⟨Z618,(R Z1627 u28 28),(R Z2777 u56 56),Z4017⟩,⟨Z813,Z1868,Z3432,(R Z4111 u124 124)⟩⟩,⟨⟨Z149,(R u85 Z1110 85),(R (R Z2164 u105 105) u122 122),Z3776⟩,⟨Z489,(R u85 Z1475 85),Z2476,(R Z3937 u124 124)⟩,⟨Z697,Z1729,(R u120 Z2889 120),Z4037⟩,⟨Z894,(R u37 Z1909 37),Z3512,(R Z4131 u107 107)⟩⟩,⟨⟨Z186,(R u85 Z1167 85),(R u101 Z2304 101),Z3858⟩,⟨Z515,Z1530,(R (R Z2589 u113 113) u122 122),Z3956⟩,⟨Z749,Z1771,(R (R Z3183 u58 58) u61 61),(R Z4057 u91 91)⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),Z3572,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,(R Z2034 u56 56),Z3652⟩,⟨(R Z352 u69 69),(R u120 Z1221 120),Z2372,Z3900⟩,⟨(R (R Z589 u28 28) u44 44),Z1570,(R u120 Z2685 120),(R Z3985 u91 91)⟩,⟨Z792,Z1851,Z3323,Z4088⟩⟩,⟨⟨(R u1 Z104 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2059,Z3718⟩,⟨Z470,(R (R Z1335 u89 89) u92 92),(R u127 Z2418 127),Z3923⟩,⟨Z645,(R Z1653 u92 92),(R u120 Z2793 120),Z4022⟩,⟨Z818,(R u101 Z1889 101),Z3439,Z4116⟩⟩,⟨⟨Z158,(R u21 Z1130 21),(R Z2169 u122 122),Z3789⟩,⟨Z497,Z1506,(R Z2485 u128 128),Z3943⟩,⟨Z709,Z1749,(R u120 Z2898 120),Z4041⟩,⟨Z899,Z1931,Z3521,Z4136⟩⟩,⟨⟨Z190,(R u85 Z1171 85),Z2329,Z3862⟩,⟨Z521,Z1538,Z2604,Z3963⟩,⟨Z771,Z1785,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R Z4062 u91 91) u124 124)⟩,⟨Z944,(R u37 Z1972 37),Z3579,(R Z4165 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z959,(R u101 Z1995 101),Z3614⟩,⟨Z305,Z1196,Z2356,Z3874⟩,⟨Z531,Z1544,Z2647,Z3969⟩,⟨Z780,(R (R Z1817 u107 107) u115 115),(R u64 Z3276 64),(R Z4069 u107 107)⟩⟩,⟨⟨(R u65 Z65 65),Z1038,Z2046,Z3660⟩,⟨Z404,(R u120 Z1226 120),Z2380,Z3906⟩,⟨Z604,(R u127 Z1588 127),(R u37 (R u21 Z2710 21) 37),(R Z3997 u107 107)⟩,⟨Z804,Z1859,Z3337,Z4103⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R u57 (R u41 Z2080 41) 57),Z3758⟩,⟨Z475,(R (R (R Z1363 u25 25) u28 28) u59 59),(R u64 Z2438 64),Z3929⟩,⟨Z660,(R (R Z1658 u92 92) u128 128),Z2804,(R Z4027 u115 115)⟩,⟨Z823,(R u101 Z1895 101),Z3491,Z4122⟩⟩,⟨⟨Z173,(R u21 Z1144 21),Z2264,Z3820⟩,⟨Z502,Z1514,(R (R Z2563 u49 49) u58 58),Z3949⟩,⟨Z719,Z1755,(R (R u120 Z2909 120) u128 128),Z4048⟩,⟨Z920,(R u101 Z1937 101),Z3550,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R u101 Z1999 101),Z3620⟩,⟨Z332,Z1214,Z2362,Z3887⟩,⟨(R (R Z561 u91 91) u107 107),Z1550,Z2655,Z3973⟩,⟨Z784,Z1831,(R u64 (R (R Z3286 u56 56) u63 63) 64),Z4074⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1046 21),(R u120 Z2051 120),Z3668⟩,⟨(R u65 Z434 65),Z1288,Z2389,Z3913⟩,⟨(R Z615 u92 92),(R Z1600 u91 91),Z2753,Z4006⟩,⟨Z810,Z1865,Z3351,(R Z4107 u115 115)⟩⟩,⟨⟨Z141,(R u85 Z1107 85),Z2154,Z3763⟩,⟨Z481,Z1447,Z2465,(R Z3933 u115 115)⟩,⟨(R Z670 u69 69),Z1724,(R u127 (R u120 Z2841 120) 127),Z4032⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),Z3508,(R Z4127 u107 107)⟩⟩,⟨⟨Z179,(R u85 Z1158 85),(R (R Z2274 u107 107) u124 124),Z3825⟩,⟨Z506,Z1519,Z2580,Z3953⟩,⟨Z724,Z1761,Z3158,(R Z4054 u91 91)⟩,⟨Z927,Z1957,Z3568,(R Z4149 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1015 u28 28),Z2016,Z3639⟩,⟨Z345,(R u120 Z1218 120),Z2369,Z3896⟩,⟨(R Z586 u28 28),Z1558,Z2662,Z3979⟩,⟨Z789,(R Z1843 u44 44),Z3319,Z4082⟩⟩,⟨⟨(R u1 Z101 1),(R u85 Z1064 85),Z2055,Z3691⟩,⟨Z460,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2412,Z3919⟩,⟨Z619,Z1635,(R u120 Z2790 120),(R Z4018 u91 91)⟩,⟨Z815,Z1869,Z3433,Z4112⟩⟩,⟨⟨Z150,(R u85 Z1111 85),(R (R Z2166 u105 105) u122 122),Z3780⟩,⟨Z491,(R u85 Z1481 85),(R Z2482 u128 128),Z3938⟩,⟨Z700,Z1732,(R u120 Z2891 120),Z4038⟩,⟨Z896,(R u37 Z1910 37),Z3514,Z4133⟩⟩,⟨⟨Z187,(R u85 Z1168 85),(R u101 Z2311 101),Z3859⟩,⟨Z518,Z1533,(R Z2590 u113 113),(R Z3958 u124 124)⟩,⟨Z753,Z1773,Z3204,(R (R Z4058 u91 91) u115 115)⟩,⟨(R Z934 u81 81),(R u37 Z1961 37),Z3574,(R Z4157 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1027,(R Z2035 u56 56),Z3653⟩,⟨Z354,Z1222,Z2373,Z3901⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1577 u63 63),(R u120 Z2686 120),Z3987⟩,⟨Z793,Z1854,Z3325,(R Z4090 u115 115)⟩⟩,⟨⟨Z113,Z1076,(R u57 (R u41 Z2067 41) 57),Z3721⟩,⟨Z471,(R (R (R Z1336 u89 89) u92 92) u122 122),(R u127 Z2424 127),(R Z3924 u91 91)⟩,⟨Z647,(R (R Z1654 u92 92) u128 128),(R u120 Z2794 120),Z4023⟩,⟨Z819,(R u101 Z1890 101),Z3456,(R Z4117 u115 115)⟩⟩,⟨⟨Z159,(R u21 Z1131 21),(R u41 Z2183 41),Z3792⟩,⟨Z498,Z1507,(R Z2486 u128 128),Z3944⟩,⟨Z710,Z1750,(R u120 Z2901 120),Z4042⟩,⟨Z901,(R u101 Z1932 101),Z3522,(R Z4138 u124 124)⟩⟩,⟨⟨Z287,Z1180,Z2343,Z3863⟩,⟨Z522,Z1539,(R (R Z2615 u49 49) u59 59),Z3964⟩,⟨Z773,(R Z1788 u33 33),(R (R Z3210 u122 122) u128 128),(R Z4063 u91 91)⟩,⟨Z945,(R u101 Z1985 101),Z3596,Z945⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z968,(R u101 Z1996 101),Z3615⟩,⟨Z308,Z1199,Z2358,Z3875⟩,⟨Z532,Z1545,Z2649,Z3970⟩,⟨Z781,Z1818,(R u64 Z3277 64),Z4070⟩⟩,⟨⟨(R u65 Z67 65),(R Z1039 u92 92),(R u120 Z2047 120),Z3661⟩,⟨Z405,(R u120 Z1227 120),Z2382,(R Z3908 u107 107)⟩,⟨Z609,(R u127 Z1589 127),(R u37 (R u21 Z2716 21) 37),Z3999⟩,⟨Z806,Z1861,Z3339,(R Z4104 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),(R u57 (R u41 Z2083 41) 57),Z3759⟩,⟨Z476,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u64 Z2443 64),(R Z3930 u107 107)⟩,⟨(R Z665 u69 69),(R u101 (R u65 Z1692 65) 101),Z2806,Z4028⟩,⟨Z824,(R u101 Z1896 101),Z3495,(R Z4124 u107 107)⟩⟩,⟨⟨Z175,(R u21 Z1145 21),Z2267,Z3821⟩,⟨Z503,Z1516,(R (R Z2565 u49 49) u58 58),Z3950⟩,⟨Z720,Z1756,(R (R u120 Z2910 120) u128 128),(R Z4050 u91 91)⟩,⟨Z922,(R u101 Z1939 101),Z3563,(R Z4145 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1011 u28 28),(R u101 Z2000 101),Z3632⟩,⟨Z333,(R u120 Z1215 120),Z2366,Z3888⟩,⟨(R (R Z563 u91 91) u107 107),Z1551,Z2656,(R Z3974 u115 115)⟩,⟨Z786,(R Z1839 u44 44),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z4076 u124 124)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 (R Z1059 u5 5) 21),Z2052,Z3670⟩,⟨(R u65 Z437 65),Z1305,Z2395,(R Z3915 u124 124)⟩,⟨(R Z616 u92 92),Z1606,Z2770,(R Z4011 u124 124)⟩,⟨Z811,Z1866,Z3388,Z4108⟩⟩,⟨⟨Z146,(R u85 Z1108 85),Z2156,Z3764⟩,⟨Z484,(R u21 Z1449 21),Z2468,Z3934⟩,⟨Z671,Z1726,(R u120 Z2842 120),(R Z4034 u91 91)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,Z3509,(R Z4128 u107 107)⟩⟩,⟨⟨Z181,(R u85 Z1159 85),Z2276,Z3830⟩,⟨Z510,Z1527,Z2583,(R Z3954 u115 115)⟩,⟨Z745,Z1763,(R u64 Z3173 64),(R (R Z4055 u91 91) u107 107)⟩,⟨Z929,Z1958,Z3569,(R (R Z4151 u115 115) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1016,Z2026,Z3641⟩,⟨(R Z348 u69 69),Z1219,Z2370,Z3897⟩,⟨(R Z587 u44 44),Z1559,Z2663,Z3981⟩,⟨Z790,(R Z1844 u44 44),Z3321,(R Z4084 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1066 85),(R u120 Z2056 120),Z3708⟩,⟨Z462,(R (R Z1313 u25 25) u58 58),(R u127 Z2416 127),Z3920⟩,⟨Z621,Z1640,(R u120 Z2791 120),Z4019⟩,⟨Z816,Z1870,Z3436,(R Z4114 u107 107)⟩⟩,⟨⟨Z155,(R u85 Z1112 85),(R (R Z2167 u105 105) u122 122),Z3783⟩,⟨Z492,(R (R Z1496 u89 89) u125 125),Z2483,Z3940⟩,⟨Z703,(R Z1734 u33 33),(R u120 Z2895 120),Z4039⟩,⟨Z897,(R u37 Z1911 37),Z3515,(R Z4134 u115 115)⟩⟩,⟨⟨Z188,(R u85 Z1169 85),(R u101 Z2317 101),Z3860⟩,⟨Z519,Z1536,(R (R Z2591 u113 113) u122 122),Z3959⟩,⟨Z756,Z1774,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4059 u91 91)⟩,⟨Z936,(R u37 Z1970 37),Z3577,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1031,Z2042,Z3654⟩,⟨Z359,(R u120 Z1223 120),Z2374,(R Z3902 u91 91)⟩,⟨(R (R Z591 u28 28) u44 44),Z1582,Z2689,Z3990⟩,⟨Z794,Z1855,Z3327,Z4093⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1077 21),(R u57 (R u41 Z2070 41) 57),Z3722⟩,⟨Z472,(R (R (R Z1337 u89 89) u92 92) u122 122),(R u127 Z2428 127),Z3925⟩,⟨Z648,(R (R Z1655 u92 92) u128 128),(R u120 Z2795 120),(R Z4024 u107 107)⟩,⟨Z820,(R u101 Z1891 101),Z3458,Z4118⟩⟩,⟨⟨Z160,(R u21 Z1133 21),(R (R Z2195 u44 44) u59 59),Z3810⟩,⟨Z499,Z1511,(R Z2487 u128 128),(R Z3945 u91 91)⟩,⟨Z714,Z1752,(R (R u120 Z2906 120) u128 128),(R Z4043 u115 115)⟩,⟨Z903,(R u101 Z1933 101),Z3524,Z4139⟩⟩,⟨⟨Z288,Z1182,Z2344,Z3864⟩,⟨Z524,Z1540,(R (R Z2616 u49 49) u59 59),(R Z3965 u91 91)⟩,⟨Z775,Z1798,(R u127 (R u123 Z3255 123) 127),Z4066⟩,⟨Z954,(R u101 Z1986 101),Z3606,Z954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
