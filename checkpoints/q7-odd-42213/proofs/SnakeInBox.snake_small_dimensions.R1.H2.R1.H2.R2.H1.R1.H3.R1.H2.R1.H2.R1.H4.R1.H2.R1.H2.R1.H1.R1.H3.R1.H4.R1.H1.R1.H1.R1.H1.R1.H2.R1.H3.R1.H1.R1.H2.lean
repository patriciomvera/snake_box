import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2697948 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275075624) (lf 57349) (lf 57349)) (lf 30239724216359) (lf 972891882211803272) (lf 3187075)) (node (node (lf 92919001325703) (lf 117661166649416) (lf 92919001325703) (lf 92919001325703)) (lf 8707709976289488437388) (lf 14698569875) (lf 3522869)) (node (lf 83417800140907063963435012) (lf 9076653868811560468630) (lf 69825498701915) (lf 3211631)) (node (lf 981886983952629915) (lf 46734412161093) (lf 1941739) (lf 116558702215196))) (node (node (node (lf 872488965) (lf 126455917625396) (lf 872488965) (lf 872488965)) (lf 100617059360903) (lf 1053962173398220994) (lf 3326223)) (node (node (lf 112709673787525) (lf 14362083414) (lf 112709673787525) (lf 112709673787525)) (lf 16040583343) (lf 1540282755446259734) (lf 3342661)) (node (lf 47832447049751) (lf 16845856923) (lf 122610177917086) (lf 3359103)) (node (lf 1302559) (lf 7822338331541218279556) (lf 13503516619794991923246) (lf 116558836432926))) (node (node (node (lf 4764803079) (lf 12214796342) (lf 4764803079) (lf 4764803079)) (lf 10920940892388331929608) (lf 5436465167) (lf 3326235)) (node (node (lf 1187857) (lf 15301804132) (lf 1187857) (lf 1187857)) (lf 11879653521) (lf 119311307448473) (lf 3391821)) (node (lf 118209782145171) (lf 1564735) (lf 129757741613220) (lf 117657408552976)) (node (lf 88521357598865) (lf 113812943986823) (lf 2056403) (lf 1335360))) (node (node (node (lf 1122313) (lf 14228676692) (lf 1122313) (lf 1122313)) (lf 1925293) (lf 53331750395977) (lf 3457321)) (node (lf 12013756563) (lf 103366241173668) (lf 53332555817045) (lf 3342685)) (node (lf 828750302635278472) (lf 105015642808479) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 55528088969221) (lf 57729796874249) (lf 2056411) (lf 15436374118)))) (node (node (node (node (lf 9518817198302440767492) (lf 15771959336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613383) (lf 647235) (lf 3260675)) (node (node (lf 92918464454789) (lf 13422649416) (lf 92918464454789) (lf 92918464454789)) (lf 3288719375) (lf 1531274456545656852) (lf 3522871)) (node (lf 17044108140563) (lf 101716973658265) (lf 53332690001951) (lf 3342703)) (node (lf 51131384569883) (lf 55530236715013) (lf 1639370194860933164) (lf 126454307012636))) (node (node (node (lf 2483200005) (lf 12080627764) (lf 2483200005) (lf 2483200005)) (lf 6715398561535624495238) (lf 5436448781) (lf 3277077)) (node (node (lf 112710479093893) (lf 15772336214) (lf 112710479093893) (lf 112710479093893)) (lf 35737416622121) (lf 135804250415303) (lf 3342663)) (node (lf 84023517546408279781031942) (lf 35738222026781) (lf 1585320401457348688) (lf 3539327)) (node (lf 10551960982613777367054) (lf 47834058006599) (lf 16040714415) (lf 126454441230366))) (node (node (node (lf 4765048839) (lf 13422362688) (lf 4765048839) (lf 4765048839)) (lf 101716705222821) (lf 7449862223) (lf 3522845)) (node (node (lf 6493974569610265067656) (lf 15436021862) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 1794139) (lf 3424597)) (node (lf 118209782145159) (lf 35738356211759) (lf 57731273252903) (lf 9664708624)) (node (lf 88521156264080) (lf 127008023109831) (lf 1728691) (lf 1597603))) (node (node (node (lf 13745036271621) (lf 1597536) (lf 13745036271621) (lf 13745036271621)) (lf 1053944579064430754) (lf 14027448521) (lf 3195179)) (node (lf 29138736029715) (lf 1396149973036613654) (lf 53332555702301) (lf 3408225)) (node (lf 7969822190145161576584) (lf 175926223028284) (lf 66527500755017) (lf 126454038577176)) (node (lf 125905692598437) (lf 12101532530700077023240) (lf 2056381) (lf 983075)))) (node (node (node (node (lf 1597573) (lf 12080119860) (lf 1597573) (lf 1597573)) (lf 88859811084653856798556166) (lf 1695949) (lf 3350935)) (node (node (lf 110512261111941) (lf 117661971955796) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 118761551708356) (lf 3408193)) (node (lf 30238650343447) (lf 4228358203) (lf 69825364451415) (lf 3424633)) (node (lf 10478164980977407000588) (lf 112713432342661) (lf 1941709) (lf 10940039198))) (node (node (node (lf 13221568645) (lf 109963377180726) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 14832738501) (lf 3293463)) (node (node (lf 9961593105863934074886) (lf 15435874400) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416572945) (lf 8191327264458147414166) (lf 3490121)) (node (lf 87421443301511) (lf 11658617006051033448476) (lf 8634112179769926238370) (lf 10939924496)) (node (lf 7010483411371519295630) (lf 56629748359175) (lf 1958065) (lf 10604232734))) (node (node (node (lf 13355786375) (lf 15301640256) (lf 13355786375) (lf 13355786375)) (lf 828759099802173604) (lf 16040714439) (lf 3178789)) (node (node (lf 7674638256168252850312) (lf 1032299) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 16846135515) (lf 3473751)) (node (lf 153933305790484) (lf 69823350956079) (lf 1612345848116068390) (lf 10939990040)) (node (lf 1351843) (lf 8486466157489772093634) (lf 991285) (lf 14228414548))) (node (node (node (lf 22541666230281) (lf 876611) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 114912724066449) (lf 3326251)) (node (lf 15944596496389) (lf 1396149973036613654) (lf 14832853149) (lf 3539297)) (node (lf 87421711769747) (lf 1597507) (lf 66527500738601) (lf 10201579544)) (node (lf 99517413499013) (lf 110514274869385) (lf 15906611389) (lf 98967321215016)))) (node (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1794255) (lf 3547567)) (node (node (lf 110512261243017) (lf 14227955796) (lf 110512261243017) (lf 110512261243017)) (lf 12819226791) (lf 52232641372183) (lf 3547567)) (node (lf 47832447000599) (lf 16845873339) (lf 105785658223678075989245982) (lf 3539321)) (node (lf 990895282853224602) (lf 125908377247941) (lf 1957999) (lf 10603724830))) (node (node (node (lf 882795696314450053) (lf 125356540198966) (lf 882795696314450053) (lf 882795696314450053)) (lf 57727649128457) (lf 1695823) (lf 3473689)) (node (node (lf 113810124972175) (lf 1032288) (lf 113810124972175) (lf 113810124972175)) (lf 11879702673) (lf 9076798001593970114710) (lf 3244363)) (node (lf 118207768879239) (lf 12685058221) (lf 129757741859012) (lf 9664200720)) (node (lf 8191210140627843072142) (lf 98531217785703672605851654) (lf 2023651) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 983104) (lf 11208417415) (lf 11208417415)) (lf 828759099802157192) (lf 16040714383) (lf 3309863)) (node (lf 1812111379) (lf 103916265447589) (lf 14698569883) (lf 3178845)) (node (lf 119307817394327) (lf 69823216672815) (lf 1108016365720846502) (lf 10201071640)) (node (lf 1351717) (lf 1646665) (lf 16577781975) (lf 1335392))) (node (node (node (lf 79791760605864921497911300) (lf 1597560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 14698586323) (lf 3326257)) (node (lf 46730922074117) (lf 9076653869361651925158) (lf 14832738461) (lf 3539303)) (node (lf 102815008776339) (lf 1630403) (lf 13282196222757368004648) (lf 100066027552796)) (node (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 210015244632126) (lf 13087604776))))) (node (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 56628003282983) (lf 647245) (lf 3195139)) (node (node (lf 110511187370119) (lf 13422559304) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 8043744303020015894674) (lf 3359031)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 53332690034719) (lf 3244399)) (node (lf 981886983818403986) (lf 55530505183301) (lf 1958123) (lf 117658213859356))) (node (node (node (lf 1409359877) (lf 12080472116) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1679437) (lf 3522833)) (node (node (lf 95118293082253) (lf 125358687682646) (lf 95118293082253) (lf 95118293082253)) (lf 16040452239) (lf 1540282755446259734) (lf 3162439)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 53332690051153) (lf 3383707)) (node (lf 10551960965571011592206) (lf 8412634141899923931268) (lf 13503584176538449985582) (lf 117658348077086))) (node (node (node (lf 1543626759) (lf 12214845494) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331913224) (lf 6375989319) (lf 3375389)) (node (node (lf 44533509398537) (lf 15301853284) (lf 44533509398537) (lf 44533509398537)) (lf 797232803100295312) (lf 119311374647448) (lf 3178833)) (node (lf 100615985488007) (lf 35738356244535) (lf 1892455) (lf 9664462864)) (node (lf 88521223381137) (lf 127008023060679) (lf 2056371) (lf 548899))) (node (node (node (lf 22541666164743) (lf 14362001475) (lf 22541666164743) (lf 22541666164743)) (lf 1532079) (lf 53331750395921) (lf 3506473)) (node (lf 14161240211) (lf 103366442524836) (lf 53332555816989) (lf 3211615)) (node (lf 972865490711134344) (lf 105015844192430) (lf 66527500755045) (lf 117657945423896)) (node (lf 88255274414894044026257412) (lf 12101532530700077023300) (lf 2056379) (lf 1925155)))) (node (node (node (node (lf 1106053) (lf 11275272232) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 745551) (lf 3293443)) (node (node (lf 110510650499205) (lf 15772221512) (lf 110510650499205) (lf 110510650499205)) (lf 7449485359) (lf 121510599237829) (lf 3277117)) (node (lf 30238247673875) (lf 101717040857256) (lf 69825498701903) (lf 3482023)) (node (lf 33537050976269) (lf 97926681115943859833552900) (lf 1941733) (lf 15771861020))) (node (node (node (lf 4630683653) (lf 12214337590) (lf 4630683653) (lf 4630683653)) (lf 8486322024707362447522) (lf 6241755205) (lf 3211543)) (node (node (lf 918828892453732493) (lf 14362280022) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622097) (lf 119311441649815) (lf 3375433)) (node (lf 87421443301523) (lf 35738221977645) (lf 193520556818512) (lf 85771570872336)) (node (lf 88521357615255) (lf 56630151028807) (lf 131407143362735) (lf 10604077086))) (node (node (node (lf 9597689991) (lf 14227767360) (lf 9597689991) (lf 9597689991)) (lf 97318121808009) (lf 14027448519) (lf 3359007)) (node (node (lf 7674566190327676371080) (lf 15436071014) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550856883) (lf 6241869851) (lf 3539285)) (node (lf 7895918115861830975622) (lf 35738356211743) (lf 61029808136231) (lf 85772107743256)) (node (lf 1335331) (lf 118211393151111) (lf 1126035161941164210) (lf 13422362659))) (node (node (node (lf 22541666164741) (lf 15301640259) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 114912858284177) (lf 3244331)) (node (lf 46730922074131) (lf 170428463505446) (lf 12839352759550854397980) (lf 3440993)) (node (lf 972878685320454280) (lf 1441187619047702576) (lf 66527500754985) (lf 10201423896)) (node (lf 99517145063557) (lf 12101532530700077006856) (lf 1941725) (lf 1335416)))) (node (node (node (node (lf 1204359) (lf 12080144436) (lf 1204359) (lf 1204359)) (lf 88859811120685952352403462) (lf 1794253) (lf 3416479)) (node (node (lf 92919001391241) (lf 14227865684) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 120960574963908) (lf 3440961)) (node (lf 47830836387863) (lf 4094124059) (lf 52232909938719) (lf 3449251)) (node (lf 10478164998020038606868) (lf 125908377215173) (lf 1941677) (lf 92369580261406))) (node (node (node (lf 11074117765) (lf 116560447045686) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 15906480325) (lf 3375385)) (node (node (lf 87420906365063) (lf 876640) (lf 87420906365063) (lf 87420906365063)) (lf 11215841098488869093392) (lf 9076798002144061571222) (lf 3539273)) (node (lf 100615985504407) (lf 12685107381) (lf 1876069) (lf 92368640737296)) (node (lf 8191075032088930599054) (lf 56630687948871) (lf 1941681) (lf 11274616867))) (node (node (node (lf 10134610055) (lf 15435874368) (lf 10134610055) (lf 10134610055)) (lf 792726454291169416) (lf 13893165199) (lf 3326245)) (node (node (lf 7674638256168252833928) (lf 1925246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 14832853147) (lf 3490135)) (node (lf 1261021641035644936) (lf 69823350956063) (lf 13208364209916567142438) (lf 92369177608216)) (node (lf 1368227) (lf 7896134315035445444742) (lf 827477) (lf 14362001443))) (node (node (node (lf 40133852274697) (lf 1925187) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 14027432081) (lf 3178801)) (node (lf 29139004497941) (lf 105015777091751) (lf 14832804045) (lf 3359079)) (node (lf 102815008792731) (lf 565315) (lf 57731139051561) (lf 86871887822876)) (node (lf 125906229502117) (lf 119310502125705) (lf 137454792966332) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 117659824472116) (lf 1597587) (lf 1597587)) (lf 100616656707719) (lf 1925327) (lf 3383707)) (node (node (lf 7379454317793297612932) (lf 15772319828) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11745419407) (lf 188022797295686) (lf 3178821)) (node (lf 47830836371475) (lf 12819325083) (lf 122610245099679) (lf 3187075)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 69826438291535) (lf 10603749406))) (node (node (node (lf 1105927) (lf 126456051843126) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 5436465223) (lf 3490073)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 97318390276241) (lf 119311441764553) (lf 3260747)) (node (lf 118209782161559) (lf 12685058205) (lf 129757741858980) (lf 9664225296)) (node (lf 8191210140077751713934) (lf 98531217821735768159698950) (lf 2023635) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 1032256) (lf 13355901063) (lf 13355901063)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 3326247)) (node (lf 1812127763) (lf 846777897163571364) (lf 16846119067) (lf 3195229)) (node (lf 119309428007063) (lf 69823216672799) (lf 1071983720075411622) (lf 10201096216)) (node (lf 29140078370853) (lf 57729796874311) (lf 16577781943) (lf 15301640227))) (node (node (node (lf 84122371432583) (lf 1032259) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 14295916691) (lf 3375413)) (node (lf 46732801155093) (lf 9076653869361651925142) (lf 995415378645057692) (lf 3178857)) (node (lf 120407194820755) (lf 1728707) (lf 1925227) (lf 10469507100)) (node (lf 8412526037914533249156) (lf 936859236700815496) (lf 210015244501054) (lf 109962437656616))))) (node (node (node (node (node (lf 548871) (lf 126455112319016) (lf 548871) (lf 548871)) (lf 30239321546759) (lf 630851) (lf 3227907)) (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 1744981) (lf 3424567)) (node (lf 83418980840616371454885892) (lf 101717107974297) (lf 53332690001999) (lf 3285391)) (node (lf 1286173) (lf 55531042054213) (lf 1925347) (lf 10469769244))) (node (node (node (lf 4630585349) (lf 15772057652) (lf 4630585349) (lf 4630585349)) (lf 127005338427527) (lf 5436448837) (lf 3178773)) (node (node (lf 112710479126669) (lf 126458199326806) (lf 112710479126669) (lf 112710479126669)) (lf 8781505959783715618958) (lf 135804653084887) (lf 3227975)) (node (lf 84022336846697872777953286) (lf 1548349) (lf 1585320401457348688) (lf 3441023)) (node (lf 10551960982613777399830) (lf 8412670172895966150788) (lf 16040911055) (lf 10603986974))) (node (node (node (lf 2617434119) (lf 548928) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 7449731143) (lf 3391773)) (node (node (lf 10035389073414974177288) (lf 15435915366) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12282405043) (lf 119311374549144) (lf 3375445)) (node (lf 118208171532423) (lf 35738356244511) (lf 61029942616135) (lf 125353990062096)) (node (lf 88521290514584) (lf 118210990497927) (lf 1859795) (lf 1597475))) (node (node (node (lf 40133852209159) (lf 14362894422) (lf 40133852209159) (lf 40133852209159)) (lf 1925295) (lf 53331750363153) (lf 3522857)) (node (lf 945853788618670227) (lf 1499191) (lf 53332555767885) (lf 3318163)) (node (lf 972878685320454294) (lf 105015844126878) (lf 57731273498697) (lf 10201333784)) (node (lf 99517413531813) (lf 12101424440460528091144) (lf 16846119099) (lf 1335403)))) (node (node (node (node (lf 1204357) (lf 11275321384) (lf 1204357) (lf 1204357)) (lf 56628540137479) (lf 745539) (lf 3318163)) (node (node (lf 92919001325701) (lf 13422755912) (lf 92919001325701) (lf 92919001325701)) (lf 4228243495) (lf 990910679573217476) (lf 3350935)) (node (lf 47830433718291) (lf 101717040758936) (lf 53332689936415) (lf 3252619)) (node (lf 51131384569877) (lf 117111747322053) (lf 15906676941) (lf 10469965852))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 8486285992611741450374) (lf 100344827939109294114897932) (lf 3227927)) (node (node (lf 918828892453707908) (lf 14362329174) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 135804250415255) (lf 3424585)) (node (lf 100615582834835) (lf 35738221977629) (lf 193520556802128) (lf 86871082516496)) (node (lf 105014166282395) (lf 56630687899719) (lf 1076488969238724782) (lf 15771877406))) (node (node (node (lf 10134560903) (lf 14362001472) (lf 10134560903) (lf 10134560903)) (lf 101716168319113) (lf 14966989007) (lf 3490079)) (node (node (lf 7674638247921714299016) (lf 983147) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282388627) (lf 1558297154291458074) (lf 3359063)) (node (lf 1253401) (lf 69823350956087) (lf 1612349146718330950) (lf 86871619387416)) (node (lf 303139) (lf 127007486173319) (lf 991333) (lf 13423108168))) (node (node (node (lf 40133852209157) (lf 15302418532) (lf 40133852209157) (lf 40133852209157)) (lf 3288703013) (lf 14027448465) (lf 3260715)) (node (lf 29139004465171) (lf 170428463505430) (lf 14832853205) (lf 3490145)) (node (lf 1269787) (lf 175926223028272) (lf 57731273269289) (lf 15771828248)) (node (lf 125906229469349) (lf 114912455614661) (lf 1941693) (lf 1032227)))) (node (node (node (node (lf 1335431) (lf 13087703092) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1925325) (lf 3449251)) (node (node (lf 110511187435657) (lf 125358553464916) (lf 110511187435657) (lf 110511187435657)) (lf 11879702695) (lf 120960776315076) (lf 3506497)) (node (lf 30238247673863) (lf 12819341499) (lf 69825364418639) (lf 3473785)) (node (lf 103914386186381) (lf 117111478853765) (lf 15906676941) (lf 98966650126366))) (node (node (node (lf 13221601413) (lf 117659958689846) (lf 13221601413) (lf 13221601413)) (lf 57727649128487) (lf 13758931085) (lf 3408153)) (node (node (lf 113809185431687) (lf 1925216) (lf 113809185431687) (lf 113809185431687)) (lf 97318524493969) (lf 9076770979996205891734) (lf 3162443)) (node (lf 118208171548823) (lf 12685107357) (lf 125909316706469) (lf 98965710602256)) (node (lf 8191210140627843104918) (lf 56630687883271) (lf 130857723101360) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 876608) (lf 11208351879) (lf 11208351879)) (lf 828755251310133384) (lf 16040845519) (lf 3211559)) (node (node (lf 1204243) (lf 1032312) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 14967070931) (lf 3539287)) (node (lf 153933305790472) (lf 69823216705591) (lf 131407143297191) (lf 98966247473176)) (node (lf 1466531) (lf 8486430125394151096454) (lf 827445) (lf 14362632278))) (node (node (node (lf 40134926016521) (lf 1597547) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 14027399313) (lf 3211569)) (node (lf 46731190542357) (lf 101717107859607) (lf 121510330736797) (lf 3424615)) (node (lf 120407194837147) (lf 581699) (lf 66527500509225) (lf 92369446043676)) (node (lf 125906229436549) (lf 119310502109321) (lf 69826438225983) (lf 11274813480)))) (node (node (node (node (lf 873787397950718084) (lf 12080382004) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875314855) (lf 1794243) (lf 3211529)) (node (node (lf 1155085) (lf 14228062292) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 188022797295638) (lf 3227973)) (node (lf 47832446984211) (lf 16845889723) (lf 122609976598687) (lf 3219847)) (node (lf 990895282651873420) (lf 125907840311429) (lf 69826438291503) (lf 13087522846))) (node (node (node (lf 1543577607) (lf 12214689846) (lf 1543577607) (lf 1543577607)) (lf 10920940892388331929636) (lf 6376005711) (lf 3522841)) (node (node (lf 96217938911367) (lf 15301697636) (lf 96217938911367) (lf 96217938911367)) (lf 11879686313) (lf 119311441764505) (lf 3293515)) (node (lf 100615985488019) (lf 12684992669) (lf 125909249589412) (lf 13087408144)) (node (lf 88521357631641) (lf 118211393167559) (lf 2023603) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 13422362691) (lf 13356032135) (lf 13356032135)) (lf 1433773) (lf 1712209) (lf 3375401)) (node (lf 12013723795) (lf 103366442524850) (lf 9224371956933029675162) (lf 3277149)) (node (lf 119309428072601) (lf 69823216607263) (lf 1108012517094375590) (lf 13087473688)) (node (lf 55528357437477) (lf 44535120453641) (lf 16577650871) (lf 15302156388))) (node (node (node (lf 92918464454791) (lf 1597566) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 14698602707) (lf 3391797)) (node (lf 29139004465157) (lf 9076626847213796245654) (lf 1826911) (lf 3342697)) (node (lf 120409073901723) (lf 1859779) (lf 893035) (lf 10469531676)) (node (lf 8412526040113556504708) (lf 972888033719779464) (lf 1720444884026638398) (lf 116559507521576))))) (node (node (node (node (node (lf 548883) (lf 11275165736) (lf 548883) (lf 548883)) (lf 56628540153895) (lf 745549) (lf 3252619)) (node (node (lf 84122371432581) (lf 126457259802696) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 51132995510293) (lf 3506487)) (node (lf 1237015) (lf 101717107875993) (lf 69825498701911) (lf 3309935)) (node (lf 33537051025429) (lf 46734143692805) (lf 2056427) (lf 125354795368476))) (node (node (node (lf 1409392645) (lf 12080578612) (lf 1409392645) (lf 1409392645)) (lf 127005875298439) (lf 6241787981) (lf 3227925)) (node (node (lf 95118293049477) (lf 14362173526) (lf 95118293049477) (lf 95118293049477)) (lf 1450033) (lf 122610110881943) (lf 3293511)) (node (lf 84023517438318590189256710) (lf 35738222026805) (lf 193520556818524) (lf 3506559)) (node (lf 10551960982613777399822) (lf 1630279) (lf 16040911023) (lf 125354929586206))) (node (node (node (lf 4764917767) (lf 1597504) (lf 4764917767) (lf 4764917767)) (lf 97318121824393) (lf 5302181903) (lf 3440925)) (node (node (lf 10035389090457605734408) (lf 15772467302) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12550840499) (lf 119311240331416) (lf 3391829)) (node (lf 118209782210711) (lf 69823350956091) (lf 61029942616103) (lf 9664659472)) (node (lf 88521290514576) (lf 127007083520135) (lf 1859763) (lf 1335363))) (node (node (node (lf 40134925950983) (lf 786499) (lf 40134925950983) (lf 40134925950983)) (lf 1925307) (lf 12396576851988690042896) (lf 3162411)) (node (lf 15944596496403) (lf 34638307581975) (lf 53332555767837) (lf 3375457)) (node (lf 972878684850667656) (lf 1441187619047702576) (lf 57731273498665) (lf 125354526933016)) (node (lf 95119098552453) (lf 12101532526851584983048) (lf 2056413) (lf 1925283)))) (node (node (node (node (lf 1335429) (lf 100067638165556) (lf 1335429) (lf 1335429)) (lf 88858040197222780681601030) (lf 12175328519692063703106) (lf 3326211)) (node (node (lf 110511187370117) (lf 13422805064) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 120960776315090) (lf 3375425)) (node (lf 17044108140551) (lf 101716906541208) (lf 69825498701855) (lf 3375481)) (node (lf 10478020865789331144716) (lf 125907840344261) (lf 15906676909) (lf 10470015004))) (node (node (node (lf 11074084997) (lf 13087719478) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 14027432133) (lf 3277079)) (node (node (lf 1171471) (lf 15301640288) (lf 1171471) (lf 1171471)) (lf 35737416605713) (lf 9076798002144061571270) (lf 3457353)) (node (lf 118207768879251) (lf 35738221912093) (lf 15504023779) (lf 9663963152)) (node (lf 122608365592731) (lf 47833655336967) (lf 1958125) (lf 10604183582))) (node (node (node (lf 11208302727) (lf 786496) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 14966972615) (lf 3522847)) (node (node (lf 7674638256168252850316) (lf 1925240) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550824083) (lf 14967087323) (lf 3424599)) (node (lf 13745439023113) (lf 35738356146207) (lf 1612349146718330918) (lf 10200834072)) (node (lf 319523) (lf 127008023044231) (lf 991317) (lf 14227767331))) (node (node (node (lf 40134925950981) (lf 15435874371) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 14027432137) (lf 3309867)) (node (lf 46731190509587) (lf 170427993604118) (lf 121510733455517) (lf 3514795)) (node (lf 10404369013426501148690) (lf 175926223011888) (lf 66527500738633) (lf 10201530392)) (node (lf 125905424130181) (lf 119310502125765) (lf 1810621) (lf 1335422)))) (node (node (node (node (lf 1597575) (lf 109963242962996) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 1695939) (lf 3514795)) (node (node (lf 110512261177481) (lf 126458065109076) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 1761367) (lf 3522881)) (node (lf 47830433718279) (lf 12685107355) (lf 69825364418591) (lf 3506553)) (node (lf 990879889489084556) (lf 125907571875973) (lf 15906676909) (lf 100066161770526))) (node (node (node (lf 13221798021) (lf 12214599734) (lf 13221798021) (lf 13221798021)) (lf 57727112241161) (lf 8707854109071898083468) (lf 3424537)) (node (node (lf 96217938927759) (lf 983136) (lf 96217938927759) (lf 96217938927759)) (lf 11879702697) (lf 9076798002144061472918) (lf 3195211)) (node (lf 100615582834823) (lf 103915996946589) (lf 130307497435301) (lf 100065222246416)) (node (lf 8191210140627843104910) (lf 98530627489893313900199942) (lf 2056439) (lf 12080021539))) (node (node (node (lf 13355835527) (lf 1925184) (lf 13355835527) (lf 13355835527)) (lf 828759099802173576) (lf 14966972559) (lf 3227943)) (node (lf 1543675923) (lf 103915996995749) (lf 14967070875) (lf 3359067)) (node (lf 153933305774088) (lf 69823216705567) (lf 1108016365720846534) (lf 100065759117336)) (node (lf 1859747) (lf 8486466157489704943750) (lf 696373) (lf 786467))) (node (node (node (lf 40134926082057) (lf 983107) (lf 40134926082057) (lf 40134926082057)) (lf 12684992677) (lf 14430150867) (lf 3244337)) (node (lf 29138736029701) (lf 7010591510958326464662) (lf 14832803997) (lf 3457383)) (node (lf 102814874558611) (lf 1614019) (lf 13282196222757368004680) (lf 98966515908636)) (node (lf 6641602578041397330052) (lf 972891882211819716) (lf 210015244632158) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 125356405981236) (lf 1089541) (lf 1089541)) (lf 127004935774343) (lf 1925339) (lf 3211535)) (node (node (lf 86321394720901) (lf 14228111444) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 188022327394326) (lf 3293509)) (node (lf 47830836371463) (lf 12550824091) (lf 122610177982670) (lf 3416479)) (node (lf 990895282853224588) (lf 125908377182341) (lf 69826438094895) (lf 109961766567966))) (node (node (node (lf 2617319431) (lf 15772074038) (lf 2617319431) (lf 2617319431)) (lf 10920940888539839889416) (lf 7449747535) (lf 3244315)) (node (node (lf 113811198828687) (lf 15772450916) (lf 113811198828687) (lf 113811198828687)) (lf 11879686289) (lf 119311441666201) (lf 3342667)) (node (lf 118208171532435) (lf 851282596235411612) (lf 1062975421309026468) (lf 116557896908816)) (node (lf 88521357631633) (lf 127007486189767) (lf 2056419) (lf 524323))) (node (node (node (lf 7305658333200028598407) (lf 14227767363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 53331750412361) (lf 3424553)) (node (lf 14161207443) (lf 101167217918116) (lf 1810525) (lf 3293533)) (node (lf 119309428007049) (lf 105015911309471) (lf 1108016365720617126) (lf 109961363914776)) (node (lf 55528894308389) (lf 57729259986953) (lf 25233924200) (lf 15435874339))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 14430134419) (lf 3424565)) (node (lf 46731190509573) (lf 9076653869361651826838) (lf 53332690034775) (lf 3178861)) (node (lf 981871590655615122) (lf 1613893) (lf 909419) (lf 109961632350236)) (node (lf 1368103) (lf 972891882211819656) (lf 3162371) (lf 117659019165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x126a46bc34b06d1 0x13dc3c648d9875a 0x236e192832d0be6 0xbde17b85bd05fd) (w 0x18dc17fc7130dd5 0xbea46fc52711bb 0xd6c2fd48e1858a 0x186c36684a091c7)) (q (w 0x1424472c1550c66 0x23a628484a091cf 0x1aac475c7230d99 0x23be391868291db) (w 0x54417688f18c66 0x238a47ac0fb11e7 0x1ac00448e38a1e 0x171c2ac48f780c6))) (q (q (w 0x4640a848f98b7a 0x2b405a80cc91f7 0x23ac31940b58842 0x55447fc49d11fb) (w 0x185439285fa9203 0x170424749038d9e 0x241e09082ec920b 0x72484c7230e41)) (q (w 0x1272485c12b0262 0x48428b890d9206 0x12c42dd84b6921f 0x12de1ca84908963) (w 0x207a474c11311d1 0x162c44a49118b16 0x245618487f49227 0x245e44684c11139)))) (q (q (q (w 0x7b42a049198ede 0x1c7c322491b8726 0x205c26088188c8b 0x247e38e86b6923b) (w 0x1c84490c7230dcd 0x202a492c52b1247 0x1c4c33f49278612 0x17e42a385de8cff)) (q (w 0x24ae1e2805e9253 0x24b637b870b0da1 0x14e2497c71f0d8d 0x24ce1c989318b16) (w 0x24d642484c11095 0x126c490c9210d99 0x1bb637786ec926f 0x24ee29589398d2a))) (q (q (w 0xf0c25a493d86d6 0x250630b8726927f 0x12324a1c9150eb1 0x22fc1344945871a) (w 0x251e0e881e503da 0x17ea4a4c3c50961 0x1c8c347494b869a 0x253e2b188ae929b)) (q (w 0x1a3a092c62b0249 0x2546175862b91de 0xbaa4a9c1bd0365 0x183431849558d06) (w 0x18c648a88108c1b 0x103c33786e50d79 0x86c17e491584b6 0x256616482dc92af))))) (q (q (q (q (w 0x12224adc3c50039 0x64432386150d92 0x1844338461589ce 0x11dc247467184b6) (w 0x18b6386862c8d93 0x203a4aec4f7091d 0x1fca4afc7f1060e 0x257e4af8309060a)) (q (w 0x19f24b0c27304d1 0x21e400e49638e3e 0x5c400e48798fd6 0x259e166801c92cb) (w 0xbda4b4c33b05b9 0x2534390496b842a 0xb842e484928e43 0x256a4b6c1ed0726))) (q (q (w 0x6f43d2495b86f2 0x7440e9825492df 0x1c46389871092e3 0x1c8c37949738d26) (w 0x16ec2e482fc8de7 0x19be337825a92eb 0x16b24bbc21f04ad 0x259c17e497988a2)) (q (w 0x259e10e85db078e 0x25ee30d86cd0939 0x1e7400e497d8dce 0x4e4097879d8f22) (w 0x242c3d1497f826a 0x242e4bf87d510ca 0x1ef44c0c5dd05f9 0x25a24c1c1d303aa)))) (q (q (q (w 0x4b400e4969858a 0x261643e8843026e 0x58a4c3c62b06d1 0xe7c2484989812a) (w 0xba631582e89317 0xda24c6c34d05d5 0x261c175498f8d1e 0x1c4c3494987869a)) (q (w 0x135c28f49918cbe 0x172c2f3848e9327 0x26561c9853c8bcf 0x10024cbc5e50b95) (w 0x266e1c6899988de 0x1a1c30b86d30935 0x185e1a6850705d6 0x1c944cec7130d9d))) (q (q (w 0x26861a9836c933f 0x1bac356c7130d59 0x14ac4d2c3e91347 0x1c943898684934f) (w 0x17ec4d4c2eb0d0b 0x26b619c82689357 0x197a4d7c5ef0925 0xccc4d649b18e26)) (q (w 0x26ce16282de935b 0x13724dac5070935 0x14e24dbc17509e2 0xd341b649b98b2a) (w 0xb3c2f185ca9377 0xcd419e8268937b 0x26fe49185fa866b 0xd4c4e0c50f0a56)))))) (q (q (q (q (q (w 0x6cc18d83629387 0x1844307431b8372 0x184616480e48c1f 0xb741af827704d1) (w 0x271616288e105be 0x17944e3c2cb0b95 0x1c9c37685249393 0x1b4a4e5c8e30a1e)) (q (w 0x273634386d38dde 0x26aa4e7c2cb04d1 0x17842e549d1869a 0x275649c836893a7) (w 0x24dc29349d78a4e 0x27664908526926f 0x239a4e6c9cd05dd 0x1bbc35848e78226))) (q (q (w 0x18f630c863c8d63 0x276e30386050011 0x55a4aac61b12a9 0x5cc0da48df91be) (w 0x277e038815493bb 0x1c224cbc47d132d 0x11742da49e18ce2 0x88c4e782fa93c7)) (q (w 0xb1416d49cf83a6 0xbfe17f865e93cb 0x1a2232fc6190cc9 0x1a2617586658c32) (w 0x14b230cc6190d01 0x19ac12d46819346 0x1ae635c840e8cd7 0x14ea4f3c17509b9)))) (q (q (q (w 0x1c7c31a49e98b16 0x9dc16e467d8cfa 0x4441ad88f493d7 0x1abe38586ae91eb) (w 0x26324f6c0a30501 0x67a4f7c61b0d06 0x1b1c24449f1813e 0x1a4c1b646138c26)) (q (w 0x1dc03987328d8f 0x27d646e852c93e7 0x165c29d49f782ae 0x27ee08882f093f3) (w 0x18d24fec8f102a9 0x17fc00449ff925e 0xd6c4fd45ff8c02 0x27364e6849e8c03))) (q (q (w 0x18e4330c70b0cc1 0x28060ab823b13f7 0x552501c4e70a4d 0x23dc0048a05822a) (w 0x18da302c6070c0a 0x18de34986078e26 0x23de28389d91369 0xa4c2d0834713c1)) (q (w 0x55a4ecc5f70bf6 0x253436649e180da 0x1c6c328494d86de 0x28261cf853c940f) (w 0x55a505c07702a9 0x15cc11f4a0d81ee 0x1a0c1774a0f83be 0x5c40cc461b8c36))))) (q (q (q (q (w 0x66404f89648d07 0x14aa4b2c48b033e 0x284e2508a119242 0x125250ac2bf019d) (w 0xa9c2da4a17873e 0x283e03b8a0e9433 0x1ffc50dc5071019 0x11ec16685ca943b)) (q (w 0x28860b880e4943f 0x1972511c47b059a 0x24c0684a258e46 0x243e1ad890e944f) (w 0x12ca514c1750331 0xc7c2e54a2b88ee 0x1b3c4da43218642 0x1b8a367c7250e26))) (q (q (w 0x146628c840f123e 0xdba371c107093d 0xb04513491f8562 0xba6174836c944f) (w 0x28b629e84330a75 0x17ea517c4770921 0x55a518c51706a6 0x2dc0684a3393f6)) (q (w 0x28de3898724946b 0x250631d89410bf5 0x97451cc25f06c9 0x78c50386669477) (w 0x11fc25a4a0784b6 0x21e251ec5dd0282 0x28943664a3f8282 0x166c2ce89148d9b)))) (q (q (q (w 0x290647683e6944b 0x1bd2521c52f0ab1 0x1c2c37b4a37946e 0x1c2e09d89828def) (w 0x260e2cc83a70ac1 0xbf2522c3410bf5 0xa92523c1ff020e 0x88c17c4a49816e)) (q (w 0x29361d385509497 0x1272527c1730645 0x5cc0cc4a51933e 0x15d42b5888694a7) (w 0x258614b896094ab 0xb6a52bc0510ab9 0x171c16f4a598b8e 0x183e307800894b7))) (q (q (w 0x297629785d90ab9 0x6e252fc07507d5 0x2cc0684a61816e 0x299618a836494c7) (w 0xbf2533c1f505bd 0x29a616288e10532 0x29ae2db85e304d2 0x2382536c5db1495)) (q (w 0x29a45324a6f8bb6 0x27ac16f4a6591c2 0x29c618c85ca93d7 0x6e234bc6990d2d) (w 0x29ce1b082f70536 0x154253ac033033d 0x29445184a77875a 0x27145324a518a2e))))))) (q (q (q (q (q (q (w 0x271616282dd14d2 0x116a532c2b10e8d 0xe4c0fc4a798172 0x1bd253dc2df0922) (w 0xb9438546f58e26 0x16341c785388e17 0x29f629785568e27 0x7e2327c6990c9d)) (q (w 0x29fe0e8803304f2 0x16b2115c1d30455 0xde41eb45ad8b06 0xf461bc83d087af) (w 0x14c21eac37907a9 0xde41e9453186fa 0x120e1bd848287a7 0xe821d2c3770749))) (q (q (w 0xddc1d143a186ee 0x8a60e982288747 0x8b2117c1d3045d 0x7440fc422d83a6) (w 0x7de0e881f683f3 0x7f20fdc1d103f5 0x160c4bc41fd83a2 0x2a0625e8a2e92f3)) (q (w 0x16224b0c1d112c1 0x73c10745898afa 0x84e0e78212841f 0xe2a108c1cf0421) (w 0xdd41db438b86e6 0xeee1ba83ba876f 0x168a1dcc3750771 0x15fc2d045a38afe)))) (q (q (q (w 0x78e0e681e28b43 0x26124bbc08512ed 0x159453b49858fde 0x273e2ed89ce9507) (w 0x28924b3c37912cd 0xddc4b24a258afe 0x2d600b80b492cb 0x22305c60b0011)) (q (w 0x182400446038c06 0x1826333825a8013 0x96a333c66904b5 0x1ad4207425b8cda) (w 0x19b635b840e8cd3 0x103a35ac6bb081d 0x1afc20746b78d7a 0x10b6360842c881f))) (q (q (w 0x192a266c6d70999 0x1c8c266464b8e46 0x10b638f842c899b 0x193231dc6ef0c75) (w 0x1a64324464d8dde 0x188e34c86228c93 0x182234cc71b0d45 0x1c6c33446098e36)) (q (w 0x1a8e38e86da8cd3 0x199a301c71d0c05 0x1c7433646678e3a 0x189e38686268cdb) (w 0x1a7232bc70d0cad 0x1c34352469d8e1a 0x2638280088d4b 0x1ad212dc70504b5))))) (q (q (q (q (w 0x1b9434f46b58e0a 0x1a9e37286a68d3f 0x182a35dc6e50dbd 0x1b9435b460b8dca) (w 0x188634686208d6f 0x1902329c68d0ca5 0x1a3432d46418d1a 0x19e634686788cb7)) (q (w 0x7220bc4170039 0xddc00e437b86f6 0x1a363e2801c86ef 0x7235ec8750039) (w 0xde400e437186e2 0xdf61be801c86f3 0x7220ec41d0039 0x21b400e46bf8ff2))) (q (q (w 0x1b5e430801c8d83 0x7236dc8470039 0x219400e46df90fa 0x1bbe417801c8dcb) (w 0x72382c75d0039 0x205400e470d90d2 0x7639e801c8e37 0x108200dc01b0841)) (q (w 0x44210471d8f92 0x5e00b84208023 0x14c2210c7e70e39 0x72c346453183ae) (w 0x1a363f286bc8397 0xdf21b8c7c706e1 0x1ed435f437d83ae 0x1afe3ee86c08d7b)))) (q (q (q (w 0x1b6a360c7d10dad 0x1fbc36f46d78f82 0x1b7e3ea86e48db7 0x1c12372c7bd0ddd) (w 0x1f6438646ef8ea2 0x1c363dc871a8e0b 0xbda00ec7310039 0x6fc4b2471b939e)) (q (w 0x2d600580b48e3b 0x1c7e2ba85711109 0xb7c4f5802f03f1 0x5c00d88788e47) (w 0xdda398c8cf0022 0x21e239ec137025a 0x241a3a8c137025a 0x176c2ae475d8696))) (q (q (w 0xbb23e4c21d0f8b 0x7f23e8c7290cca 0x87c4bb825504e6 0x7b416482de83fb) (w 0x1fe64b983688fcf 0x20562e785cd1129 0x20be1a9834b1085 0x211e16281eb05bd)) (q (w 0x2186447856f1185 0x219641c856f1061 0x1254247847b06ed 0x21b62e8881e90d3) (w 0x15bc40f48758b9a 0x4443d7487d902e 0xdfc249490785da 0x273e4c8823c92cb)))))) (q (q (q (q (q (w 0xdba542c4bb0921 0xa7c0644a87864a 0x29fc0cf4a89852e 0x27fe4ff84889517) (w 0x139c07a8a8d82ae 0x1a0634083ea951f 0x276a548c4fd0971 0x14042fd4a938216)) (q (w 0x2a5e0788156952b 0x8f254cc5030a4d 0x26da54dc1cf039a 0x26de2f0851b08fa) (w 0x11fc54ec13f01c9 0x2a860b882c9153f 0x4a609480090c5d 0x4543074aa3808a))) (q (q (w 0x55407c80eb154b 0x3ac0a84aa782ae 0x18c3074aa98216 0x2aa45538aab80d6) (w 0x2aa64918526954f 0x2ab62708501152a 0x183c557c10b05d9 0x90c12081e1040a)) (q (w 0x1c52102caaf1556 0x14042934aab8cc2 0x2a62559c4e11563 0x4240a84a9989c2) (w 0x7641704ab581d6 0xcc412d868a956f 0x26c455b824284b7 0x67c53f82e08663)))) (q (q (q (w 0x24314468b89ee 0x2ac62718ab08c53 0x2a8a55cc4350159 0x55412080e701e2) (w 0x2a8e32f863d02ae 0x2aee39c81bf0ef5 0x54255ec0370745 0x17f255fc10b01ce)) (q (w 0x103a560c35b0a1e 0x10c43984ac3840a 0x25162798944958b 0x2b1e28e851b0e61) (w 0x1b5a564c0e70c15 0x2b2e00880170036 0x2b3603b838507d5 0x234c00880170db5))) (q (q (w 0x27c04580d2959f 0x298e03f8a628117 0x2b4605980a30191 0x5521abc3570bf5) (w 0x2a4a569c063021e 0x4441764a93822a 0x25260a2894895ab 0x2afc0aa80f11549)) (q (w 0x143c3d74aa582ae 0x1ca432781a4957f 0x2b6648485fa95af 0x124c21a80350745) (w 0x12ec2474adb833e 0x2b7e28e84b095bb 0x22e0458a6310f1 0x21e2531cabf11a9))))) (q (q (q (q (w 0x28fa55fc13f028a 0xa2c2fc4a3f8292 0xa2c2fe4ae1850e 0xb141864ae3850e) (w 0x8fa572c2e305c2 0x18f40318155008a 0x18243394ae78cbe 0x119c33486c295d3)) (q (w 0x17641e184ae95d7 0x11dc25d84b295db 0x29261b08a4895df 0x19940aa823305dd) (w 0xac0ab42338c7a 0x160c14e89ac95e3 0xd0c3374af383a6 0x19e633c840e95eb))) (q (q (w 0xa1e143828505e1 0x2b92314c6290209 0x11c2a84af783b2 0xa2c142854e95f3) (w 0x1ac07c815695f7 0x110c224854c95fb 0x2bc60358af08893 0x1c6257cc04515f1)) (q (w 0x276c33b4aff8c7a 0x2c0603b823e8cef 0x119a581c45f0d71 0x13aa203c40b080e) (w 0x276c36e80eb01ce 0x2b72233c6b90d6a 0x15fc2fb4b0588ee 0x2c261a385fa960f)))) (q (q (q (w 0x16d257fcaff0bbd 0xf0c2ab4b0b88ea 0x2c3e23b8492961b 0xd141b48313034d) (w 0x2c4656989db0cd6 0x1dc1f44b138252 0x14ac21f85f6962b 0x35c3144b178a16)) (q (w 0x2c44220852a9633 0x183c094840f0a1a 0x2c4601b83768883 0xfaa58dc07702ad) (w 0x2a5448a4b1d88ca 0x2c241a9842308be 0xe8c03b83eb0a1e 0xdfc44287a71186))) (q (q (w 0x2c3c25d81bf006e 0xcec4ae868b05c2 0x21ac3ed88bd0462 0x3c4220468b88ee) (w 0x221403b815701ae 0x21ac3ed88bd160a 0x1dc56e88848883 0x19a256ec47702aa)) (q (w 0x78c1f4865108be 0x18c0238ae7110a 0x2b742208b050002 0x1a2c3c384e309d2) (w 0x193c48486b10dda 0x1c3c38b86970c7a 0xab42ef87450e32 0x22f416882b10552)))))))) (q (q (q (q (q (q (q (w 0x20e416284df10d6 0x12ec56d444190a2 0x11dc19d895d037e 0x182c57a83688d17) (w 0x1dc0ab80f1031a 0x1a2c3c38b05110a 0x44408581150f4e 0x1c6434b863d15ba)) (q (w 0xaa415685df0e8a 0x21ac3ed88bd0562 0x1106220885109be 0x281255bcab715cd) (w 0x110440a4a0580c6 0x2bc41c544418b9a 0xe9c03b846107ce 0x11dc57784b9110a))) (q (q (w 0x12ec25b4add912a 0x55435f8077110a 0x11dc08381490282 0x78c573860e95eb) (w 0x5540ab8af101ae 0x1a8403b83e70ca6 0x12e456e8885074e 0xb442ee8af515de)) (q (w 0x11dc31e886b0fb6 0xa411f4653912a 0x22ec0ab820715cf 0x2b7430585d900d6) (w 0x21ac3ed81070216 0x19bc3508233140a 0x197c3ed88bd0ce2 0x13dc34546a18c7a)))) (q (q (q (w 0x4443c387a715bb 0xd0c1b482330652 0x225432988390d42 0xac43a282ad0552) (w 0x1c5c35887190d2e 0x14b427e85cf0bbe 0x177c38b86ed0a4e 0x6c00b86be8467)) (q (w 0x8cc42846538022 0x2c3a119c5cd0882 0x1ac121444186fe 0x12ec49f46a183c2) (w 0x11458c4aef88ee 0x2a6c120815502ae 0x198438a85de95e3 0x177c555824295eb))) (q (q (w 0x55c4fd82429557 0x2c7e358871693f7 0x2b92590caf70485 0x7445884a8b9516) (w 0xdbc4b985de9623 0x2c8e0a3830092e7 0x8c40a6865f1641 0x2b2e42b8aca9643)) (q (w 0x116a592c50b0bf5 0x2e423685a50792 0x6c1bc4b278a3a 0x8f41388a069653) (w 0x2c84180806b03fe 0x1e9c2ee82c5028e 0xd341a983511072 0xdb41a083111186))))) (q (q (q (q (w 0xc9438c86970cbe 0xb4442889730bbe 0x17343ed88bd0466 0x281e38485a08467) (w 0x2052595c5e3149d 0x2cb6119871f160a 0x149c597c8dd02a9 0x12bc25a84fd020e)) (q (w 0x1d12598c4770976 0x18403883ff08ea 0x137c40a84bb1662 0x22ec1e185d9165a) (w 0x8cc38f85710ad6 0x183c558840e8467 0x19ba596c0d71632 0x2b92598c2a9055a))) (q (q (w 0x88c2ac4b338676 0x5c36f4b358b4e 0x2cde454801b0022 0x8cc59cc5cd1145) (w 0x14ac4d183ea8467 0x2b6656c868e9347 0x902045c1bf0115 0x2bc259dc36d1322)) (q (w 0xe1431e865f1546 0x14b434086f10712 0x2aa44a54aa380ee 0x2cf6491894a95e3) (w 0x2cfe2ee8a3f0965 0x12dc16489eb14f5 0x12c40a28a6294f7 0xc3453d8879078a)))) (q (q (q (w 0x12dc3f584fd167e 0x52425a4a6388ee 0x2b1253dc5dd078a 0x123c24884d7077a) (w 0x21e40a080e5147a 0x12dc1628b3f14f6 0x1a5c1b44a3d88ee 0x1acc1a3832914f7)) (q (w 0xe9c27483e9122a 0x11dc34584b90f1a 0x137c43b88cd0fd2 0x2b162e9889c8d17) (w 0xaa415687470d16 0x23042b988590562 0x2c82345c88d00ee 0x12e2543c697150e))) (q (q (w 0x2b341d3889d08ee 0x1a2c54386b307d2 0x1dc46085730a46 0x142c42c84fd111a) (w 0x1a2e28787af0a02 0x15424d2c9a50a59 0x2324078860f0412 0x13cc27687310792)) (q (w 0xf9c06b837f161e 0x181c356815502ae 0xda434786930de6 0xd1c56e878d0652) (w 0x2694230840f122a 0x1fa423b84b9074e 0x23042b98877119a 0x1d1c15682a900ee)))))) (q (q (q (q (q (w 0xcbc3374b218562 0xdb41b7834706a2 0x9040228b2c967f 0x181c4d8815502ae) (w 0xe243c68b3f0d26 0x1d1c35b83e715ba 0x119423086b30de2 0x12e45518a87074e)) (q (w 0x2b1424284771642 0x143c3d781470d16 0x13f446a850b0a02 0x21dc46687e905a2) (w 0x1dc460857310b2 0x22ac42085dd111a 0x2b641b4468b8466 0x13ac590c3291547))) (q (q (w 0x19a448a86d9068e 0xc040ff823e965b 0x7e43598a3b0cbe 0xdfc0ec803707ce) (w 0x2b7419d8b0f05c2 0x117c59684e30f1a 0x12e41d389a7084e 0x21dc46687e90462)) (q (w 0xb142ee88c10ae6 0xab415484df11aa 0x121442c82b10e8e 0xc4c12d4b4188ee) (w 0x1a4c0d283690312 0x18cc30383530c96 0x41c0a381550f5e 0x268a0c4c8cd0fd2)))) (q (q (q (w 0x104455e464b8882 0xcec587852105c2 0x1324271878d15ba 0x192c213845f165a) (w 0x23343f484851682 0xb14460857310ee 0x624158874709be 0x1dc46a82a9055a)) (q (w 0x2b141688859111a 0x11423341899182 0x5540ab86a10482 0x2cfc34986071362) (w 0x19a435b86d909d6 0x1b1a350c0770ae6 0xcec3d7833106a6 0x1a84271878d15ba))) (q (q (w 0x21dc46687e9090a 0x2b1403b88c10ae6 0x109c232845f0e8e 0x62454386f10a56) (w 0x223403b88c10ae6 0x62642c88d5058a 0x2c4c30f84470161 0x26941c480470c06)) (q (w 0x193c34b85730d02 0x18f40aa815701ae 0xcc603b85270de2 0x1332223cb091229) (w 0xb8453f819d02da 0x23224d2c33b09ee 0x11c4d682230aa2 0xc0409481ff156e))))) (q (q (q (q (w 0x1fa43f5834106a6 0x17742b98877119e 0x41c42082c51156 0x18f40aa815701ae) (w 0x61c2664ab780ee 0x1a5c0788ab706d2 0x1dc31e81570de6 0x1e344d28ac4830f)) (q (w 0x117c2308447030e 0xac415482ad0662 0x1bc43738a871212 0x1a2c46a81890a4e) (w 0x1fa41188841058a 0x21644558877119a 0x223403b88c10ae6 0x1a4c1b441878466))) (q (q (w 0x62655283290c0e 0xcc6274840f122a 0x1e3419d81bf1515 0xaa415687470662) (w 0x1fa4118814d0562 0x1dc42c8877119a 0x10ac350433189be 0x2a1c3598acd07d6)) (q (w 0x23343f485230662 0x1dc460857310ee 0x14042858859069a 0x1812198c50f0f5e) (w 0x199431e86b9155e 0x1a0437883890706 0xe0e03b85730a5a 0x6243c68add1589)))) (q (q (q (w 0xaa41568747122a 0x1dc46087e90562 0x62643b88cd081e 0x1a4c47789b10409) (w 0x103c0c4836d0d1e 0x1ebc198838308c2 0x1fa428585010a1e 0x23042b98877119a)) (q (w 0x22720c4c859069a 0x8164d1864b070a 0x2cb4394863d154d 0xab41548447081e) (w 0x2b7433289068663 0x2a5444e878d0e52 0x1d1c19884e109c6 0x21dc46687e90562))) (q (q (w 0x2b0a198c8d5069a 0x1a4c54a88ef1362 0x2a1c1b687290d1e 0x814213845f0662) (w 0x21dc46687e909be 0xd3403b88c10ae6 0x81646a818910b2 0x2bc2198c9091295)) (q (w 0x61c46a8189040a 0x8cc42c88ab111a 0x62631b8156830f 0x17f2102c4bb1479) (w 0x1c842fe43839212 0x13c4398438586da 0x178c2f9438989f2 0x21041028ac4899b))))))) (q (q (q (q (q (q (w 0x61c11988ab1182 0x2b1425d8a62840b 0x123a302c231029a 0x18de25d847709be) (w 0x8143028ac515e2 0x22ac46a88c1030e 0x12c20c3c23310b2 0xbb2102cabf158e)) (q (w 0x1abc1f5423391de 0x81c11f46058c72 0x1a8638385a08d17 0x2bb2357c9fd05e1) (w 0x2c2390c4bb08ee 0x18020d4c1a90c42 0x1806088815511e2 0x1886234846f0e61))) (q (q (w 0x123a478c68511c5 0x10c41d14907899e 0x344d2c48f0922 0x28f655485fa93fb) (w 0xdb2531c5a70abd 0x25040aa41898312 0x2ad457e89da9283 0xdfc1f34a8795a6)) (q (w 0x2a9e00b8b10954b 0x10c4554c0110745 0xbb255bc48f0922 0x143c2fd4abd869a) (w 0x2b1633286f89587 0x2b3628585010d6d 0x2b4e28585010d71 0x2b3a4aac9550cb9)))) (q (q (q (w 0x8fa567c8d30036 0xe0c373495592aa 0x2b7639485fc8707 0x149a576c9390a4d) (w 0x74416d4afd89be 0xe9c25c4b1383aa 0x23742954b2d820e 0xf3c25a48dd82ae)) (q (w 0xef41e28b28967f 0x2d06119868e9653 0x8ca5a1c477096d 0xa741144233869a) (w 0x1b1a5a2c55d0aae 0x161429846c78c0e 0xffc01883f68a63 0x8cc347836c968f))) (q (q (w 0x2b641b64b49869a 0x2d2e17f824095b3 0xdea5a6c2071675 0x248c2fb4b4f88fe) (w 0x2940cf4b518a4e 0xae405b80ce96a7 0x292e1b08a4a96ab 0xe125abc0b30191)) (q (w 0xb825acc50f06a6 0x2c725adca7f0b92 0x110c2954b1d80e6 0xdb2221c45f07c6) (w 0x195c1084afb95f6 0x4441a582ec96bb 0x1126224852a96bf 0xbaa574cae90565))))) (q (q (q (q (w 0xbba5b0c3490416 0x19ac3058a93041a 0x10ec2a64b638cde 0x11262248b65887e) (w 0xdd41b983e310b9 0x34401680ce96cf 0x2dae157836e96d3 0x1c5a286c50d0a55)) (q (w 0xe4c0fc4b6d8dda 0x2dc6232852a96df 0x33c068802d0159 0x14a62318528805b) (w 0xf525b9c08f02d5 0x13c52b4b7580a2 0xbf4027816694af 0x25f64be852696ef))) (q (q (w 0xf525bcc08306f5 0x2df62598b7b889e 0x2dfe3fd85691009 0x2dba5c0c4df12f9) (w 0x296c29e4b6f872a 0xb7c4f581f89707 0x2e1e2cb85f2970b 0x1fc25c4c4790925)) (q (w 0x7cc29d4b8b8ba2 0x17645214b8d8b1e 0x2e46284852a971f 0x5825c9c52f0a75) (w 0x14bc29c4b95810e 0x2dc14a80c8972f 0x11dc25a4b998452 0x2e761d684a09737)))) (q (q (q (w 0x183a5cfc1ff05ed 0x103c24e810d022e 0x2e8e496854c9743 0x11dc2464ba58942) (w 0x28de51b85f8974f 0x172a5d4c119093d 0xd3443d4bab8a5e 0x139c4ff8150975b)) (q (w 0xb2458849ff81ea 0x124c5d7c2e305ba 0x3d427384889763 0x141c1a689029767) (w 0x2ede1ba8ba8976b 0x21da5dcc5071405 0x173c42f4bbb8ba2 0x2efe2e88812977b))) (q (q (w 0x1d6a5e0c3950929 0x12ec26088631752 0x21ac1c9885c9787 0xc945d68368978b) (w 0xdd45e14bc78be6 0x2f262e6886a9787 0x169c5c74bcb8b16 0x24a44d6886b10de)) (q (w 0x218c40985cd03fe 0xd344da85d105d6 0x23bc47589090e22 0x2f1c347869310f6) (w 0x21cc3e383750be6 0x136c5c7cbcb1253 0x123c42f4bcd89a6 0x2f344334bcf8b9e)))))) (q (q (q (q (q (w 0x2f364228877105a 0x173417081f510d5 0x155a5e8c5d11026 0x7b41714bd3877e) (w 0xcec0c14bd58612 0x141c4814bd7862e 0x21ec5ecc375136a 0x2f6e4168845175a)) (q (w 0x21ac5eec1ed04a1 0x204c2e681ff0612 0xa9c33285d105d6 0x2f7e1a5869706da) (w 0x1bb42e784eb0a4d 0xbac11a85df0e2e 0x187c35186670652 0x2f7c3fb82b10162))) (q (q (w 0xdb40d3826f0512 0x1a5c332864f06d2 0x1443887c30812 0xd2c0b6840d080a) (w 0x1ca42fd887a8513 0x21ea144c34b0512 0x219c3cd82890a1e 0x18b43354289908a)) (q (w 0x2d841378329024e 0x19941b4836d05da 0x15a42ef87190d2e 0x147425883c910de) (w 0x1df41b8885d0036 0x2574218839f0726 0x11dc25e8a81179e 0x17342e7886b10be)))) (q (q (q (w 0x1443887c310e6 0x4d40d0814d000e 0x12f45de400590c6 0xa245d68004800f) (w 0x20b44338bdb108a 0x2c7c1f34005979a 0x6c00883708513 0x10260f6886a880b)) (q (w 0xf9a206c4650d01 0x18b61b983750aea 0x2d12351c5d90969 0x21ac2ec83c30a5e) (w 0x15ac2b8885d10de 0x59a5a2c7f70aea 0x176449f4bcf8132 0x2f7e58f85de927f))) (q (q (w 0x18b603b85750c5a 0x124211bc2370bbd 0x13dc2f94be18726 0xc340f68bc897c7) (w 0xda419282dd05c2 0xe4c2a04be5908a 0x15a44374be790ba 0x14ec1c9852f10ba)) (q (w 0x2d140f6858b0a82 0x1c445d485df10c6 0x2f94347869311d6 0x173c435885f175a) (w 0x143ad83750b9a 0x2efc0708845105a 0x2f961cf8bc881c3 0x17445e88bd71025))))) (q (q (q (q (w 0xb840f5830c97a3 0x170c5e84bd785ba 0xdc43be84f7171e 0xc5c5eb8bbe971f) (w 0x2f340c28183063e 0x2e3c00280e106e2 0x38443385cf10be 0x165e6882d108a)) (q (w 0x12d2070c8fd02a1 0x127a18fc4b3089e 0x7044c448fd81c2 0x38607084a29313) (w 0x128e0e0809302c1 0x2e3e348892f1765 0x1242002c00510ed 0x95a5d9c48f0862))) (q (q (w 0x169c2da4bcd8582 0x2d065a0836897a3 0x2b525ebc2b106d9 0x16c2594ad586b6) (w 0xf2c2584be9895e 0xdb25f6c14517d7 0x19343434bef8696 0x4445af834b034a)) (q (w 0x2fc60a284b88c9b 0x12d25f9c3a10a79 0x1cc0aa4bf580b2 0xd3410389aa97ef) (w 0x2fee1c9853897f3 0xb725fec2070c2d 0x124424a85c90bde 0x11dc5424bff8982)))) (q (q (q (w 0x21ac42f8a858726 0xbb2600c5cd0b9e 0x300e4168665175a 0x15a4129821f10dd) (w 0x30043fb885d03da 0xdb403082a70472 0x23bc31d868f02aa 0x173443582ed0d0e)) (q (w 0x17442ef8813175a 0x218c0028c030e32 0x21dc3ad882d17b6 0x11dc25d89448473) (w 0x8e611c8844975b 0x12e2600c5cf10ed 0x16dc00b8c038796 0x162c58789290732))) (q (q (w 0x13dc0ba85cd10d6 0x11dc08388730efa 0x178c26d8182980b 0x122c2dc853889b7) (w 0x5c1e584b10972 0x162c49484d309e6 0x136c23b810710e6 0x300442f8c05030a)) (q (w 0x8e442281110f36 0x21dc5ed88630eb6 0x2f240028013105a 0xe6458744db90ee) (w 0x2ef427985cd10d6 0x136c26b851d002e 0x1d6c11c81110f36 0x20b443b800510e6))))))))) (q (q (q (q (q (q (q (q (w 0x2b7a11ccbdb10c6 0x134c0bf80170796 0x12f44ae848f1766 0x21cc2e7885f08ee) (w 0x5fe43181390026 0x136e23b84bd12b9 0x2f6c11c817f10ed 0x8dc4e64005800a)) (q (w 0x2edc47288eb0e1e 0x12320bfc3750232 0x5fc43184770976 0x219a0bfc52709be) (w 0x87c52e4005800a 0x15a44378237879e 0x24a61c984948473 0x4bc164847f01c9))) (q (q (w 0x301623d848e939b 0x101643980170809 0x2f825f5c13917d5 0xd341b34c0788f6) (w 0x302e37985509813 0x24fa56ec66515b9 0x24942fe4c0d88fe 0x303e04c8722924b)) (q (w 0x34a608c50711b1 0x2d0a609c473014a 0x150260ac82d1786 0x17344358c17873e) (w 0x18b43fb81eb1796 0x217c4758c1510ba 0x2ba260ac8771802 0x305a3e1c8710f86)))) (q (q (q (w 0x2d1443581eb1796 0x305438785df0b9a 0x21c6600885f10ee 0x17345a2840905c1) (w 0x1c3c46b85df064a 0x102643b882d0d1e 0x1e6c20488ef16bd 0x21c41b882c9153a)) (q (w 0x11dc422882d000a 0x24fa204cc0110be 0x21c642e886f1786 0xe4c4a484fd02fd) (w 0x20b4316885d1786 0x219c43b8c0110be 0x2f1c2f782e082ff 0x7b429d85bf0b8e))) (q (q (w 0x1e6c2c5817f0fee 0x1bb42e68b5f10d6 0x20b438c87170d2e 0x23bc204884510ee) (w 0x8e45f3417f91d6 0x15ac438423983da 0x51411c87f70c5a 0x2d7c435879b0b16)) (q (w 0x23ac0bf85df0b9a 0x21dc422882d11de 0x1024600885f08ee 0x21c61c98b9682ff) (w 0x18b42b5885d10de 0x21ac2c582390fee 0x5fc38785df0b9a 0x300442f88770812))))) (q (q (q (q (w 0x2edc5da887a82ff 0x2114416817f10c6 0x5fe43b8bbf10ce 0xef4234839307ed) (w 0x5fc540875a8473 0x26ac10387f68813 0x14ec437835b03da 0x14742dc85d90f36)) (q (w 0x4e425884b509fa 0x174440989cd082e 0x21dc002882d0f8e 0x21ec2c5817f0eb6) (w 0x204c1968972905b 0x273415388450ad2 0xf241b885b510de 0x20b41e584510896))) (q (q (w 0x8e442e8409073e 0x1df443b80050b16 0x5fc3ad84bd09ee 0x13cc276840508ee) (w 0x21ea002c8771792 0x173443b4409936a 0x1c3c47584088efb 0x219c204c3750bbe)) (q (w 0x7b45df482d90ee 0x1fdc437852f0a76 0x162c41685750ad2 0x20b643b877d10d6) (w 0xe4c29c85c517c1 0x2a762c584c11293 0x21dc416885d1792 0x14431817f0eb6)))) (q (q (q (w 0x20c22683f8800b 0xdc21fcc1390962 0x149a416c081011a 0x145de4ae98a12) (w 0x1304494400590ee 0x2d1611485589253 0x1b225afcbdb10cd 0xe4c5d346c9897a)) (q (w 0x173c364885e974f 0x140bf875b10ee 0x12ca002cb5f10c6 0xc145df417f88fa) (w 0xbdc165896096bf 0xc1c12a825705fa 0x15d443787f7043a 0x2ede00288730ad2))) (q (q (w 0xf9a5dfc5c50a71 0xdce1b9837517be 0x87441682cd05f9 0x15a42ba886f0fee) (w 0x2eec409482d800a 0x21ba5ddc005060a 0x87412a4bc38bb6 0x2f6e0418168978f)) (q (w 0x124424a85f1177d 0x217c40982c505ba 0x2eec00285cf0ba2 0x4dc5bb4bbb90ee) (w 0x204c1628a6696ef 0x4b41b880050ba2 0x21dc0ad8005026e 0x163c2a0415b9776)))))) (q (q (q (q (q (w 0x2f64003886286e3 0x1e43b887b1776 0x219a416c82d176d 0x21cc38d8341000e) (w 0x14f413d800502b6 0x145af852f0a72 0x1774180400790ee 0x218c2b4840882b7)) (q (w 0x173c42f84bd10ce 0x21742608bbc8813 0x1c4378bbb0812 0x1df4435400790ee) (w 0x8743fb4007800e 0x142b1857110de 0x1df610e82fc8813 0x14825afc03102cd))) (q (q (w 0x177451544138826 0x15a45e1882c9457 0x1774431482d800a 0xc1443d89c5136a) (w 0x23ac43385d11026 0x1f1c1ba85df0e1e 0x2ede43b800510e6 0x1fdc2e389670ab9)) (q (w 0x158c2b882fd10de 0xe4c1ca886b0812 0x1f1c43b882d10ba 0x10265db8007000a) (w 0x21bc41685631789 0x1420485db10ee 0x2f12204cbb7000e 0x21dc3fb85710aea)))) (q (q (q (w 0x145db8409060e 0x2f9439e4409800e 0x1c3e380050812 0x23ac371400790ee) (w 0x1b8e2d7853a8813 0xb7a416c4df0be5 0x303c0b34bb783da 0x1c600885e9777)) (q (w 0x2efe2c5891a800f 0x15a42b5885d0fee 0x21ec28388669787 0x177c38788eb0936) (w 0x173c435885f1786 0x204c43183750b9a 0x14bc4994bc38ba2 0x18b4499885c978b))) (q (q (w 0x26b25ecc0070eb6 0xc0c0f689e51496 0x217c2978bd90fee 0x1f1c2e685cf10d6) (w 0x174440982c510e6 0x145e1886f0bb6 0x2f6618182dc9787 0x1b4c3938a3110f5)) (q (w 0x2f0c3cd8113093e 0x1c3ad837510c6 0x10142f28a1e9787 0x7a41cc8b1104d2) (w 0x21cc3e3853b0a72 0x27242024bdf800a 0x2f7c2c7858d04d2 0x15641e483cf0b4e))))) (q (q (q (q (w 0x21cc3e3852f14ba 0x1410e84770bba 0x1d6c31687f71792 0x2f2c2da4405800e) (w 0x2d9c160859908ba 0x1bcc358873b0a9a 0xdcc387871700e6 0x101443785690bbe)) (q (w 0x12ec42e862d0fee 0x2f0c003875b06ea 0xc0c0f689b286e7 0x21141b98bbc880b) (w 0x1c316875a86e7 0x4400d86c08c5b 0x2d3a39dc89b002e 0x176425884b3079e))) (q (q (w 0x7b416382da8f8f 0x86415b82569393 0x2d9e2ed82f8969f 0x15642ad85d907a5) (w 0x2bbe2ec8aee977b 0x7da4e3c5db138d 0x14e413b8bc3806e 0x2f2e19d877a9793)) (q (w 0x2f7e12c829504a9 0x15342a8828f041d 0x2f9629787c8841f 0x1332235c46b14f1) (w 0x9a253cc269066a 0xd841af89ad170e 0x23bc08c82ec970f 0x300618a826897cf)))) (q (q (q (w 0x5ae04c84c102d5 0x2240f382bb04a5 0x305621d83b8981f 0x28c260bc5070939) (w 0x1c9c5184c199212 0x24b42504c1b8da6 0x72a496c3ad1506 0xb1409b812d14ce)) (q (w 0x9d613a824e8397 0x307603b83ad11cd 0x62603882b10311 0x29da60fc50f0a4d) (w 0x73c5804a77839e 0x5244ab4b01839a 0x2d0e25d8b4292af 0x153a610c5cd0fb5))) (q (q (w 0xc0c4234c238b32 0x30962028c20908f 0x1fa2613c11314a1 0x72c6104c25984a) (w 0x1fe63fc85de8397 0x542521c2231485 0xf0c52e4c2995fe 0x2bd657a8b009857)) (q (w 0x2c062e6858b0fb5 0x30b639784750b6a 0x24ce2e789330f9d 0xe3c23f89d30035) (w 0x162c29d85391622 0x1f6c2978932985f 0x15ac3ef85711267 0x1ecc2ba8c318f96))))))) (q (q (q (q (q (q (w 0xb72619c7e9184a 0xd043df8369064a 0x1c6434b82c511c2 0xc1461987e90bbe) (w 0x1efc1588c2c986b 0x29dc2a787cb0b32 0x17742ed87d30fbe 0xa9c38786f3186a)) (q (w 0x177c38c865f1536 0x1ecc61981cf0fd2 0x1fa418281cb184a 0x1f5c28385f68397) (w 0x1fb42cc870f1212 0x1c439784750b6a 0xa9c0e681cf047e 0x177c38c865f1536))) (q (q (w 0x30cc3a78af50f96 0x30943d981cb0fd2 0x1fa23ebc7e91602 0x89c6174a779602) (w 0xf0c29785a514ba 0x153c3ef4c2d8bba 0x11d42da8599185a 0xb1415387e3039e)) (q (w 0x1f4c53b8c211866 0x1c43e5872f0fae 0x8fc0e5874f15ea 0x1c3c32f86f31536) (w 0x7340e785df0e32 0x30cc61287b30fd2 0x73603881568397 0x7b4397c58b1725)))) (q (q (q (w 0x15a43ed87df0e9f 0x172416f47d38ade 0x1f4c2ba87b28faf 0x1f8e2ef8c310fa7) (w 0x1f2c3ed891b0f9d 0x158c2e78b010f66 0x1ece2ef87e30fa6 0x1f4c2e689330f95)) (q (w 0x14bc58647cb8bbe 0x1ecc3e587de8f9f 0x2634477870f0fd2 0x1fb40e587bb039e) (w 0x1a142fc41cb8f7e 0xe9c54841cf869a 0x1ece2de82de8d0b 0x298a3ddc4650a59))) (q (q (w 0x41c25c47bf8432 0x156422883d28f97 0x1f6e1c984928fa7 0x124a3efc7d30f91) (w 0xad451a47e38b82 0xda248dc0930fdb 0x109c275493386a6 0x29de283852694c7)) (q (w 0x293a521c5db1485 0x17443f44a918596 0x12720e5c1cb0f6e 0x1ede28382f7020e) (w 0x8fa3f4c12f1819 0xdc1d04a9b80c2 0x24fe25f893e95eb 0x278a580c06107d5))))) (q (q (q (q (w 0x1c3ad4b0d8b32 0x1d6e25d8ba6800f 0x1fa25d3c4c1180d 0x158c2a847e9897e) (w 0x30362b18af8980f 0x255a525c5db1495 0x12ec11c49578bba 0x2ede1848bb68473)) (q (w 0x157a0fec00b03f9 0x2eda2adc55b0b72 0x11ec4fe455f8592 0x7f604281fc93fb) (w 0x2ede2b585711175 0x308627084e5081d 0x2b260e580f11591 0x2dfa553c01b154d))) (q (q (w 0x18c11f4b7f94aa 0x81c1774c258412 0x30be2188af4985b 0x30c61d6810d093d) (w 0x19da619c8ff02a1 0x19de0e582b30f86 0x153a3e1c31105d5 0xeb42a64c358516)) (q (w 0x194e45f8652986f 0x1b6a61cc10d0939 0x230a61dc139025e 0xeb424f4c3d8b9a) (w 0x6ec0de8182987f 0x4741774c418372 0x17fc31281009887 0x9b40f141018396)))) (q (q (q (w 0x3116097816483c7 0x22b2623c1071259 0x1ec2624c50f0a12 0x312662487a30a0e) (w 0xa8c2d483d100bd 0xf4649084a08547 0x1272490c5cd115d 0x22da625c1210a2e)) (q (w 0xb145ec4c4d9242 0xa7c13e8c0097b3 0x6d44a981970332 0xbac022812684fb) (w 0x1f9c4fe4c0185da 0x313e28885f68fcf 0x144e08985130939 0x124a354c6a90771))) (q (q (w 0x44c0aa4c518b8a 0x14ac213852698a7 0x27660e589d898ab 0x17fa512c1cb1449) (w 0x72c00445ff8396 0x180e0e586028013 0x276a307c1cb0c1d 0x72c30549db8396)) (q (w 0x19be0e5866e8c17 0x19aa338c1cb0ce1 0x72c304466b8396 0x199e0e586668c13) (w 0x111a094c1cb0251 0x72c48a44478396 0x2cc60e58b30922b 0x2a1a12dc1cb04b5)))))) (q (q (q (q (q (w 0x72c2334a878396 0x18a60e5862888cf 0x2a4a58cc1cb1631 0x72c5b14a938396) (w 0x72e0e58ba096c7 0x2e863b784bd1155 0x315e040821b04ad 0x842561c3531585)) (q (w 0x20ea62cc60b0cb2 0x1b7262dc8390ac6 0x1b7653186b58d6a 0x10e0d28043034d) (w 0x6920d3c60b0cdd 0x1c0a62ec0d701b2 0x11141d785a113b6 0x2452381c8d9136a))) (q (q (w 0x127262fcaeb055e 0x8742ac411f823e 0xa9c4f14c618a5e 0x16d422c80cc93c7) (w 0x1ca213cc59304f2 0x29ee1a98ac314f6 0x2b0e13d82730b69 0x6c00880170e09)) (q (w 0x183c2074c63916a 0xdbc1a18b3098cb 0xc145344c6786d2 0x28ae09d8a2a98d3) (w 0x31ae28a83a90935 0x30ca092c6030249 0xc0c4f24c6d8226 0x87c1e7855c98df)))) (q (q (q (w 0x35c0804c718bb2 0x141427f86b88203 0x31d614585a098e7 0x235a533c30514cd) (w 0x18ae1a582ed0c56 0x12523bec5db0ef9 0x14ea63bc3950982 0x160420a853915ea)) (q (w 0x176c6304af58b0a 0x31e62e788ce98c3 0x31ee2c2858117f5 0x155a63ec05107a5) (w 0x160c63fc55900ba 0x173c44d4c818b0a 0x2fc61e78bf09907 0x2092642c6890e31))) (q (q (w 0x81c1754c878ba2 0x81c1ad82f09913 0x4d409d87ad107e 0x81c1204c8b820e) (w 0x11dc2ee85ca991b 0x323e16285850b0e 0x281a354c60f0d51 0x2f8c3c54a078ce2)) (q (w 0x31ec2e686528f17 0x106c20a85cf1136 0x2f0c29c4415883e 0x160413086538a76) (w 0x324e45f8c918b0a 0x126a64ac11d0939 0x15c6204c97874e 0x17ca64cc01300b6))))) (q (q (q (q (w 0x4bc0b344fb89f6 0x16c02b831a9937 0x1db425e8c82993b 0x1c6432f824100ee) (w 0xf0c44585750bbe 0x173429c88be993f 0x160420d83d307de 0xa9c64f8ca18b0a)) (q (w 0x32040ff88cf1012 0x32062c185850ab2 0x1eb40908c1b0941 0x16c02b84c51882) (w 0x32842838013078e 0x20fc1b188a90a3e 0x32042ed85d911a6 0x107c20d8267074e))) (q (q (w 0x22d442b8265119e 0x31060908b489837 0x32060dd81bf0305 0x15462087ad0372) (w 0x22a428f801300b2 0x234c41f83630452 0x155c2ad85db0bb2 0x107c20d82670b06)) (q (w 0x98416182a70b0a 0x327202cc85704ca 0x4c02d80571902 0x9941338363083e) (w 0x2d2608c8b489903 0x32762838bb50941 0x1db464e81071311 0x1eb46408bbd1692)))) (q (q (q (w 0x185c620851f03fe 0x107c20d8583092e 0xb0c45a82a70b0a 0x306c1d3885704c2) (w 0x99441f88d300b2 0x17641e78b448c2f 0x9942c186171152 0x324a30bc0590b0a)) (q (w 0x5a4182882503be 0x4ec4d087ad0382 0x8f403080770eda 0x1c6434b865f0482) (w 0xf0c44585750bbe 0xb0c4678809054e 0x306c42b826504c2 0x15640ff88d300b2))) (q (q (w 0x160c2c286170bb6 0x161c416893682d3 0x253424d42618b02 0x215c1538261064a) (w 0x2b62130c507074e 0x98445442c386a6 0x16445a88d302d2 0x5a60e1816280b3)) (q (w 0x98616283051709 0x14ea30bc9ef0d1d 0x99c13288bf128e 0x173441285850b02) (w 0x233c02c85858ba2 0x1c3c4758ba880b3 0xc1c09982f6905b 0xc94196878a928f)))))))) (q (q (q (q (q (q (q (w 0x222a2c3c5810b0e 0x22fa3c5c8bf18f6 0xcac338494d95ea 0x23ac46c4af5864e) (w 0x2e162c288ce968b 0x22fa60dc9db15a5 0x31064128c910baa 0x263263dc0771675)) (q (w 0x1c643328c81840e 0x324e2ce866a9923 0x4a264fc415119d 0x55c10480d70052) (w 0x3234120824302aa 0x3102646c56b00ee 0xb146434c41858a 0x2532643c34102b6))) (q (q (w 0xc1441285870baa 0x321c1b38c4105fa 0x32343b68c8b0bba 0x197c34b89a1092e) (w 0x199443982a70c7a 0x327c44585df0e32 0x233c5c288090ad6 0x161e02c88c710ae)) (q (w 0x19942c38c81107d 0x20242b585df0e32 0x233c5c28059118e 0x3044454458790ae) (w 0x177c38788eb0b0e 0x15ac45a8c9f1116 0x202402c88c7119e 0xb6a2c3c8d3170a)))) (q (q (q (w 0x1dc12142db8b7a 0x12d45ba8162929b 0x2094647889a96eb 0x32a412c5d10b9e) (w 0x32442ef4c11813e 0x13c123822c9883 0x2fd602e8bf4848f 0x7fc2ef8c0b0e1d)) (q (w 0x222c1d685690b0e 0x20fa605c059118e 0x215c2c381ff131a 0x177c41287190cca) (w 0x164463888b0ad2 0x105460588a911a6 0x161e02e83d480b3 0xdba02cc059119d))) (q (q (w 0x1f442fe42d385a6 0x20962838119069a 0x196241fc8eb187d 0x26aa42bc20f0c16) (w 0x20942838c9d0a96 0xdba463c119069a 0x28143054aed95da 0x2d361a68b4c9817)) (q (w 0x54202bc05707a9 0x166c2fb4c818216 0xac58c4c878a16 0x77415682429917) (w 0xb3409e8a20991b 0xed46034a2188f6 0x105444542098412 0x10ac2964415919e))))) (q (q (q (q (w 0x306a445c46107d6 0xfac29580470056 0x222c2da845d162a 0x1bb40aa815701ae) (w 0x1c6438b863d0d62 0x105403b85750bbe 0x15ec2c188d3116a 0x1db402c88730b02)) (q (w 0x19d2015c809119e 0xacc03680650c06 0xae5c2802a882b 0xfaa2bdc3470bf1) (w 0x45c307467580ee 0x16c1e9476d821a 0x2e16272852c90e7 0x306e08c803f05dd))) (q (q (w 0xda2647c6670ca9 0x323c1084c9d8682 0xd441a3866e991f 0x328622e852a993f) (w 0x16042c185b5116a 0x1c5c376850700b2 0x16646788b50bbe 0x234a2c0c72302c1)) (q (w 0x10fc48a405980b2 0x1c8e09189da8b07 0x328e14682930a9d 0x2660080090c5d) (w 0x1b22317c4bf179d 0x320c45a802b15fa 0x233c2ef87170dda 0x22fa5e7c0591152)))) (q (q (q (w 0x32641ea85cd17c2 0x106c133826506c6 0x13f45158477083e 0xac02c88a9097a) (w 0x234c28787ad119e 0x12cc2ec88b5179e 0x11dc01584bd0962 0x22a427e8c791136)) (q (w 0x234a132cbcf00b2 0x2f3c45a87ad0a1e 0x22a40158265026a 0x15d43c5402b80b2) (w 0x233c63c889b0ae2 0x1614404402b8056 0x327a015c8cf0056 0x48c3074059865e))) (q (q (w 0x183c1da849e84cb 0x11142fb42678eda 0xa14109441b8936 0x90a109c23f0486) (w 0xab4335441f80e2 0x8fc0f182408b0b 0x9c6138824283c7 0xb52178c54b05e1)) (q (w 0x1a9c350478b865a 0xc144b446a18772 0x20262e383008f5b 0x226e3c787ad1085) (w 0x1572454c02b14d5 0x291417d48b5844e 0x8c57348bf8b6e 0x8c0148242919f)))))) (q (q (q (q (q (w 0x226e44d877091a7 0x76e0ed832b05a9 0x17ea522c0b300bd 0x162c2a043118622) (w 0xd141a7866a94d7 0xd3e1948368868b 0x2b9e1d7806707cd 0xda25e7c11d05d9)) (q (w 0x24445cb4c01831a 0x9a263cc81f1042 0xac05a42698056 0x1c6e015871a816b) (w 0x258219ac02b0669 0xac4d649618056 0x271601589c4935b 0x5a008c02b0021))) (q (q (w 0xac00d40178056 0x2ade0158ab68037 0x2ca2554c02b1551 0xac5c34b298056) (w 0x29e60158a78970f 0x2a9a13ec02b04f9 0x2e7c11f402b8056 0x2e7e008870c954f)) (q (w 0xb72641c14305ed 0x20dc64cc2c5060a 0x329e1a4866e994b 0x88c15c85a71491) (w 0x32a62c985f29493 0x2e7a5c1c1ed1705 0x27e25cfc01b002e 0x74416f4cab83d2)))) (q (q (q (w 0x7a41b84cad83aa 0x4400d86bc86e3 0x32c657c820e995f 0x19ba659c5a30aa5) (w 0x1afa65ac3270656 0x1b9265bc143027a 0x1b9265cc019001e 0x5cc0b88269014e)) (q (w 0x29e65c819f0332 0x1caa4b7c96f0f09 0x1cb2395c1bd0382 0x1cae39587730386) (w 0x9a2396c0b70191 0x29a65cc2b7057a 0x9a2053c7bd066a 0x6640518cbb82e6))) (q (q (w 0x31ba65ec335033e 0xd7c1344cbf83da 0x1eb43f84cc186c2 0x17a661c7f30eea) (w 0x9f2662c217017a 0x157c00e427d82e2 0x204049808d0e8a 0x331e166877c803b)) (q (w 0x1f22657c017195d 0x1df2664c77d0b8e 0x294c1344ccb858a 0xa341084a53866a) (w 0x103a146cc43179e 0x2acc62a876d0876 0xdd428380f90a56 0x50c09e86d6999b))))) (q (q (q (q (w 0x26b410a836105ee 0x333e3e0884717b2 0x9f2641c21b1905 0x204127427d8256) (w 0x176c634424f842e 0x4f40a1870499a3 0x3ac07c860e99a7 0x9f600c827c99ab)) (q (w 0x33024a3ccc1128d 0x952637cc6f03ca 0x26b46374cd7843e 0x336614985a098df) (w 0x29e10c821f014d 0x87e66089dd04d1 0x27761d68a410935 0xf8a4b3c9671991))) (q (q (w 0x4f443c4a41884e 0x1f4c2ae4cdb8286 0x1e3407a876e8fa7 0x1274666849a99bb) (w 0x1d32666c6d30dda 0x240a66fc77301ea 0xb6a670c49d0682 0x95a13ac1e504ea)) (q (w 0x101446042db98fa 0x25e04b8bcc98fb 0x95a5e6c5a70ab1 0x1272671c2b7042e) (w 0x2b42672c507176a 0xcec1714ad180fa 0xa5e14b81b899cf 0xe824fcc9f904d1)))) (q (q (q (w 0x4845284ce98862 0x272452c89f894a3 0x95412c8295135a 0x27e60f680991393) (w 0x1e9a372c12b0dc9 0x1562675c6bf0256 0x2722676c5f90b32 0x1efa4e4c1ed12e2)) (q (w 0x9a21f9cb4f07e6 0xb7417182c703ca 0xaee15d8ad099df 0x25f2568c11919c9) (w 0x33ce08c8cf18a0e 0x55267ac5d31181 0x339446a46c78d8e 0x18140aa4cf78232))) (q (q (w 0x166c5d1849a8c0b 0x18ca1d9c3b30a2a 0x2041be4515907e 0x157c4e489e9011a) (w 0x2e8e67a883f83da 0x33e62c6838f0a81 0x27a25d1c3091745 0x32e416d4cfb83da)) (q (w 0x332416588f908a2 0x156a16dc21d0efa 0xe5c2a0477d8b32 0x4c43724cc983de) (w 0x28de51b854e8dcb 0xd12117c295045d 0xd84180434593b6 0x1841d383fa99fb))))))) (q (q (q (q (q (q (w 0x65e0ba819699ff 0x22323bec3a70ef9 0xe9c22e83dd07fe 0x55c4da852b00c2) (w 0x24bc31e88eb0dd2 0x125c26186cb0d8a 0xf8a362c485029a 0xd0c65346cb88ba)) (q (w 0x329e192819e8687 0x9a2680c51718d9 0x171c1658d03979a 0x34162ed8cc10602) (w 0x1b5a683c46507d1 0x2af2684c12b0262 0x7444f44d0b8cca 0x343e15382429a1b))) (q (q (w 0xc6a17fc2ff0485 0x34462d5845508b2 0x156a52fc46514bd 0x293c1344d138b4a) (w 0x34562eb8826949f 0x14f2476c8ed0935 0x1f7268bc39703ea 0x75c3da857113d2)) (q (w 0x2644b84d1983a2 0x44c3d747cd8f9a 0xc041118a4e92e3 0x19f416a4a4f8bb6) (w 0x346e2e788588cfb 0x16d2689c3bf1a25 0x16945674d1d856e 0x293e6608a4e9a3f)))) (q (q (q (w 0x29e251ac2b91469 0x2cd2690c5af0b4e 0x176c2f98a790b7e 0x2f4e2d28bd29a47) (w 0x582692ca9104d1 0x9cc29d4a9b9536 0x13c42f942738ca6 0xa542da4d278bc2)) (q (w 0x1df60ff877c9a53 0x156a695c3ad17f9 0xe9c4c6859903fe 0x23ac48489b50bfa) (w 0x34be59a82689a5b 0x6e2698c5bf0bc6 0x330438d4d339982 0x27ee03889fa8e37))) (q (q (w 0x10e469ac2831229 0x165c6608d249a6f 0x1adc64f4d258be6 0x1b36366823a9a73) (w 0x237269dc06302a9 0x88c67e48dd80ee 0x11c4052843699fb 0x16562ca838f09f2)) (q (w 0x120a67ec5db19f9 0x271c19180e309b2 0x1ec43c40e38596 0x136601a8ab88647) (w 0x1f3a123c295048d 0x12f451547cf8bb2 0x28ae1628a66938f 0x1b92533c3031995))))) (q (q (q (q (w 0x12f464d46e58266 0x315e1838c569573 0x2cd264dc1d71a19 0x1c0924b358bb6) (w 0x4060038100824b 0x27e2354c3750d51 0xc2441f49f98612 0x332e5898cee907f)) (q (w 0xa8a677ccad1389 0x82c61a42a38b4e 0x9e615f82788417 0xa3245fc5c3117d) (w 0x87405340038006 0xa3658389d8814f 0x338a4ecc33b12b1 0x123c21983a307ea))) (q (q (w 0x7e458982c704d2 0x14dc5d8800b04f6 0x170c2f985c90926 0xcec17184f705ba) (w 0x2c4e2b28c3684f7 0x333a15dc1bf0575 0xa741514bb18606 0x9e623682788547)) (q (w 0xfda61ac3351a49 0x18ca1fbc37f074e 0x74c4d6461b8c36 0x34364d685f2986f) (w 0x16fc2f18cab04d1 0x151447b4c35986a 0x1cc0ab4d2596a2 0x16dc2e183009a7b)))) (q (q (q (w 0xb6c22888729a7f 0x9a216dcc6117ca 0x26b46988cc101c6 0x14bc2ed8cfd171a) (w 0xfdc47b4873858a 0xa7469443f78912 0x2e3466082691a7e 0x137c2f985bf0bc6)) (q (w 0xcec693862107ee 0x31862c58d150fd6 0x11d431e81cd0e8d 0x139c5dc83f70de2) (w 0x23043628c610f1a 0x1ebc28388410ba6 0x21cc46443f79a02 0x174c46c88c10d8b))) (q (q (w 0x1dc0ab863311d6 0x121424b83f7111a 0x141c4208d150fd6 0x30cc0838d010f5e) (w 0x121424b876f0986 0xfde46a88b70a0e 0xd0447085b91261 0x242424485fb06fe)) (q (w 0x1b9c4608107125e 0x2ee42e9897d0dd2 0xc143d6878d09ce 0x130e46a85071a2a) (w 0x202c68a85d318f9 0x210445b84c307ee 0x130e04183fe87ef 0x127446c81070d89)))))) (q (q (q (q (q (w 0x1b163f58485092e 0x87e6608a61043d 0x235408c8ce5116d 0x29861fb8d1b0ede) (w 0x344c3a385950e61 0x81c34b88c917ae 0x252c4d5872903fe 0x202c1a6833b1a4e)) (q (w 0x29843f58d1513f2 0x174c460858b07ee 0x27e668d88d50a0e 0x27e43c68b3d1771) (w 0xfdc46a8d1b0a0e 0xe2469049f9916e 0x14bc2ad8b8d1a22 0x1cac1d388c90f1a))) (q (q (w 0x2f5c24d88d91772 0x1a5c4ce86ed1016 0x1c9439381ff107e 0x252c4d588c10e52) (w 0x33943d781070ba6 0xb9468a87eb121e 0x27e444683f7069a 0x22dc2838a611a36)) (q (w 0x2b142a843f791aa 0x1b1a4fcc20705d6 0xc4412d46c780e2 0xdb41b482a9055a) (w 0x7fc598823a94c3 0x53c08b83010c16 0x6fc3a34ac5820e 0x137c31e819f13be)))) (q (q (q (w 0x2cf624e897d0daa 0x19ac46485671919 0x45c56289db0bb6 0x230453f8b3d029e) (w 0x7644058877119a 0x137c2a488f698c3 0x16dc59885f30476 0x53c08b8ac50c16)) (q (w 0x14ac2cd8aea8477 0x18f437385f713be 0x1b5447584e109ca 0x1386283849d12fa) (w 0x8ec3058b310485 0x2324270814f022e 0x121424b83d910e6 0x198c07580f90fd6))) (q (q (w 0xd4c3d783470682 0x29841a68841058a 0x3d466686950e4e 0x162c07d88270a0e) (w 0x233443b83f71a36 0x1db422f8c208477 0x1b9c0aa852b0a4e 0x1b1436a88eb0c7a)) (q (w 0x336c11d888d00ee 0x1ebc1628c6103ea 0xd4c1a383511082 0x7645308341069a) (w 0x198c393833b15ca 0x3ac66688270d2a 0x337407c80fb01ea 0x21dc46683f70ede))))) (q (q (q (q (w 0x3d668d85071016 0xd4c1ab8b3106d5 0x242402381250c16 0x1b9c47b897d0d2e) (w 0x2ee427383250de2 0x1e3416e80ff01de 0xb9418287ad058a 0x141c43b88cd07ee)) (q (w 0x1b32077c14d1a36 0x16d40ff89b5054e 0x10e46888d130772 0x1c4c37d87310d32) (w 0x14cc2a1852f0aee 0x49631083d90b16 0x2ff42a289a90bf9 0x41c09288c9040e))) (q (q (w 0x141c1a6890d0246 0x210448787af037a 0x4962c58d271a36 0x1cc468981ff1355) (w 0xd34283852f0e26 0x8ee2c58d271a36 0x8ec464820712a9 0x4040148023024a)) (q (w 0x5341fb81850676 0xd34486812305a2 0x346c07788410a0e 0xca4598836c8053) (w 0x1bc44eb8697024b 0x3fc5dc84e70c16 0x10d40cf40ff8a0e 0x14bc29c83a109f2)))) (q (q (q (w 0xa44468d2b1192 0x6f419d84850b16 0x7c48787af0f1a 0x21dc06b80ff0202) (w 0x48c168814d119a 0x21041a6890d07ee 0x33d468d80ef0a0e 0x22dc46a80f51a2a)) (q (w 0x1841fd40299016 0x21c0b140ef82aa 0xb14099858081eb 0xa5c18d40ff860a) (w 0x167456e8b608203 0x25a4420423b869a 0xfdc3b78cdd15a2 0x32e410a8256852f))) (q (q (w 0xdae5ec8333135a 0x21021dcc9ad1995 0x249c181876f19ee 0x22dc68d80290462) (w 0xa5a1fbc5d7104e 0x22dc0148d1b1746 0x23541fb85d7104e 0xa5e38f87fa8053)) (q (w 0xfde3c985710f4d 0x2edc40185631009 0x20042b588b0886b 0xa62e7802889c3) (w 0x1c7c14b856f1005 0x20342b588ca852f 0x15bc2ba880289cb 0x32143be85fc8a8b)))))))))) (q (q (q (q (w 0x24244758507136a 0x10bc1d045778e1e 0xd342bb43ed87da 0x16e42e382fa885f) (w 0x14bc5e48b928b03 0x5f60be84dc8cc7 0x1a6646185631195 0x1b1640f85631041)) (q (w 0x17f2366c94f1161 0x171c2cc83010682 0xe9c083855d0ab6 0x23ac48489b5093a) (w 0xb6a37dc5070bb6 0x1df6183873d12ce 0x1b6a439c28f18b1 0x211c4c249278286))) (q (q (w 0x158c3b4494f85ca 0x2d3c1dc49558ece 0x158c3f049678132 0x158c44347e18fba) (w 0x15a445d49698ade 0x1f324b4c969110a 0x15024bec7dd0ade 0x261665f81ed0bda)) (q (w 0x23024d4c38d0e61 0x2b764138ac58baa 0xf7c1f08a111369 0xf6c29543df8a0e) (w 0x18f447586f1136a 0x141c1ef81570c66 0x2d86484828c9423 0x3825d1c10d1865)))) (q (q (q (w 0x126a5dbc1170082 0x12725dcc6a7182a 0x1c325dccbb9022e 0x34e25e4c143027a) (w 0x23742fe8c5508be 0x18cc4848507189e 0x1dc0ab863d0de2 0xa45e2889c982b)) (q (w 0x305458688dc9867 0x162c13988d50a0e 0x76c43b88cd0a5e 0x1dc0ab863512c6) (w 0x2b7445b8c33111a 0x13b42798cae83b7 0x209c0ed880a91bb 0x11ec4ae41db8ede))) (q (q (w 0x76e0ed885895bb 0x55a45fc507117d 0x1dc2ba8aff95fe 0x30562e8880e961b) (w 0x205a619c5d11021 0x21d463c88190726 0xa4630c5cd0ba2 0x31f60ed8b0d0a86)) (w 0x2e2a665c3dd1369 0x32a263ec1db18fa 0x654c71b066a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,93702598165064096694992915),(2,1491011),(3,548888),(4,51509329287318229683830175380585627652),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,6678482547141717557264),(20,712789),(21,981897982156251301),(22,515044718053547161499015979150),(33,10551960982613777399815),(43,1035941177416278159),(44,122106193731489567728967709),(69,515043811359123902082040602744),(75,905324691513983121),(83,571994795305676177631205367862),(90,4422080338314117699579800034803847),(112,3468379737509561810964),(113,5071174397523272421231499501068471),(119,84632482123891095309066262),(122,7969714099905612619909),(127,68915524041608742923657369),(128,67102098400679855119319182),(143,1540282755445940231),(146,1000352269719158944143627329565),(148,212945636025492529259076435972),(173,7932955736241568268438),(180,7969700589106730508424),(181,7859218300091782922393),(190,75566055071195379099197599),(191,9076798003793396162710),(195,8412530502476195242009),(196,2398355975300804935697),(203,8117553768722198667404),(211,262463237744553761983627837444),(212,67962582286406772106685809587392741382),(229,56826646987983072070380302455355416580),(230,1261030437329993745),(231,1400689310483095607),(237,69822107667299678613594132),(241,6004316231099598000573751083728900),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,69823878703367138647023751),(258,65289927277984856847450232),(260,108203325431501441642864647),(261,13208337187765825708079),(263,886453928013460628651850924038),(264,10847144907794660253702),(265,6004321182859828938078344638955526),(271,4503148070054836992469201363058833),(276,819750800968704134),(277,1035927981531660455),(278,1035923583082487942),(279,1035927981732978822),(281,1860056469454905366),(283,1040457422433755271),(284,1031442526463713481),(285,4685936917165254303791),(291,126455716831369),(295,55617081744409742328144007),(301,32038784983802034472189980),(304,8412539555860442194052),(306,123615875086332472095555588),(307,1012738319093439244299231444996),(308,102266259734690),(312,89464347848995859083894792),(313,8707894651362471190696),(314,74657958578269128305721480),(316,932340241695645832),(317,117110337872029),(318,67103500276667713489936531),(323,1396146124343336982),(324,13909313446075121041416),(326,115457101705610652683870252),(331,1026930677478531177),(337,72241213829253783685759111),(349,6383334645262242160775),(353,572008834085027871),(361,11806208970290171781141),(365,571997517049125909164161573026),(372,2398355982998929981462),(376,93695846661227923003334678),(379,855785096552431766),(383,13023869716791220797448),(392,1720444882952626235),(397,67102098387169056237207694),(399,9076770979996205965462),(400,1108009767241474203),(401,5645361291824506896504),(408,1860056471401144375),(410,103915527094429),(417,14905446628856175190060),(418,2150098845719631791801134055735300),(423,1441187619047694365),(427,1720444882952609823),(437,6789226077374068834440),(440,125907236135081),(441,14563614787),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,1589840494832894014),(450,4685968442362645954608),(452,121509860581496),(453,11953940565911115702276),(464,954875284611965060),(465,1026932878649892996),(466,1026937276964839556),(473,572014334193623119),(475,12027664488512367419398),(476,828761848916811938),(477,12027736550504854511622),(488,1589822351347335190),(489,963883583378350214),(490,1035941177416278150),(491,1035945575865442438),(495,4685945926015253028873),(502,954878033323925636),(505,74357461279453380464730281),(507,8412471989218493407262),(508,534855084371945943980223701127),(514,125906363785385),(515,1513259508011958288),(516,227059285286982),(518,31435650392701960651415560),(519,15053020595190753755202),(521,122609372602526),(522,12130544221903226470881691335905116169),(523,932334193106534532),(525,14094852773211955454031),(526,986377388634980484),(527,89464347790445215033270289),(528,119860593524899),(534,126034501605920164077404172),(535,113949781466451338357907511),(538,1035953269896061033),(544,120960709206085),(545,106397573658627413702680644),(547,519972560299795235629690440237428496515116),(548,13209454081026391023695),(563,17614157431096058850378155918396276740),(565,71939277553794800009076881),(577,981902380739747986),(593,6789163014883583901841),(600,999917878962077846),(603,972894631594893445),(609,7969930299079226761351),(614,129757137567931),(620,108313439338637),(621,118211795460249),(624,1035920281392980064),(626,1035920281728655465),(637,75566571571018395018559644),(646,1585320400517718047),(649,1540281106178498585),(650,1265568125979009046),(652,2555846082063747991168796903096350),(660,12986944728738600427537),(664,15436906723),(674,1026913082138239049),(685,130857387475110),(687,1031423831812808851),(699,113949781466451338357882935),(701,1720444884026400827),(704,1022421581367271574),(705,2251609936497483573855380341899308),(706,119687567144357779625852969),(707,1035941177416278183),(708,200118431940652),(714,1031437028099858577),(720,1648378493358686254),(721,1648386740299874350),(726,131407076245678),(755,9076816016542436835506),(767,1751936540138848260),(768,4685720713594532995080),(769,1769950938648330244),(770,31435023117832309941911560),(771,3449113),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,945855437886111891),(777,1878051627853185044),(778,29319587378408007435190284),(779,1445725303736819750),(780,3547445),(781,154485075001366),(784,119860794826872),(785,3547409),(787,3252501),(788,207993875794555023565875363844),(789,292766964819157014),(790,66525352976425),(791,7933005276386621071510),(792,833250047998459944),(795,118211795820637),(797,3514649),(798,3547417),(800,3350811),(802,3416349),(804,3547421),(805,4462662491399397460933783316930568),(806,3468280650071825137689),(807,3547423),(809,8707894651362471149736),(811,3252519),(813,3350823),(815,3547433),(816,3481897),(817,8707903660211597377704),(818,3547447),(819,1769972931565568044),(820,14352044320389790793794),(821,1783483730447679532),(822,14499618272979467206722),(823,1819512527466643500),(824,1842030525603495980),(826,99135754491495030840434713),(827,1176501089039917271056484411686916),(828,11252991316006586122306),(830,1265544484197007380),(831,3449141),(832,31435650392705809278074888),(833,8117414157133750182035),(834,9076766473643772076103),(836,238048428613670),(837,89464348038150891455676424),(838,80273342496875),(843,3547457),(844,1035953267077488745),(846,3252549),(847,3318085),(848,33551454981417354465230854),(849,8523368657784919343254),(850,3252551),(851,3318087),(852,30830486416546749686530052),(854,3449161),(855,2287643984011888607240),(856,3514697),(858,12876304794493026664514),(859,14942340130748496445506),(860,14610298737421724516418),(861,3318109),(862,756685010740740136),(863,1026900988382969956),(864,954843394345042004),(866,8486529193585601749044),(867,19647332181198187853430801),(868,120960709206169),(869,12102005421855090458692),(870,1035953266741813344),(871,1724948482781536326),(873,3514711),(875,80273342496832),(877,80273342496894),(878,2150165702038314504837535380291612),(879,963850593599782998),(881,131407009300644),(882,716156463525953590),(886,3514721),(887,684627416702812184),(889,3383655),(890,3449191),(891,3481959),(893,124830114095222515898785879),(897,465527381693864558343302414946887023083524),(898,80273342496864),(901,968375087236669593),(902,810728206269186100),(904,3449209),(905,125909249663177),(909,69822255308817260636004502),(910,4401810305995681375456423547379846),(911,1026930674324283433),(912,1040453574143418569),(913,119989097627488584571437060),(917,725163654659670032),(918,53199193144132843315757192),(919,15504023716),(920,119860593524856),(925,981901280825409620),(926,7268841412844082880644),(935,127008962420905),(936,824242854582845560),(941,1031445275377049801),(942,1396163717603188767),(950,15089828501747556081668),(958,4685803659666328762897072670318724),(965,11363487112520337170452),(974,711649014467035166),(982,100617461932185),(985,135802035544228),(987,846808417636857872041712033879),(989,1585320401322975249),(991,1108012515215138985),(993,1396149423549374502),(994,1040455772025577638),(995,69823657410009289765077124),(996,1040455772025577641),(997,9076798001593970114583),(998,828755251108716616),(999,1071983720276877513),(1000,210560637919254),(1001,74357461319992925010313350),(1003,116010826244260),(1005,1031445275242807497),(1007,4990044759108665685488665401540742),(1008,1035953269560516713),(1009,138003474981060),(1011,65289853472986468395065491),(1012,1040449724912705683),(1014,62870599741582824055120008),(1020,544992733879058492),(1028,9076820505846399418518),(1034,15302557817),(1042,38387453493357689371549721),(1046,1697904892972556313),(1047,100059920719903),(1055,125906229469337),(1059,100617462030469),(1067,59485062437010571816014483202435497988),(1072,1026930674659958889),(1074,8412616117600708796470),(1076,8117540287060575830148),(1078,125356406153316),(1080,1062976521022120137),(1081,274853518764904977228000968708),(1082,15302295673),(1084,80273342496888),(1086,8412616116501197168692),(1093,106397573658627413568462856),(1101,815220805410717720),(1108,75866884406895354982973590),(1114,9076838540037124972679),(1119,945862056898437408332463218775),(1123,38387195238940657437827097),(1127,10920940888539839766533),(1129,10920940892388331790341),(1131,1441187618913443871),(1132,1540287703718486089),(1133,75566571548449810017656885),(1134,995412629463040040),(1135,3579091739243838603272),(1136,9076653869361651949718),(1137,1720444883153903647),(1138,3468379737509561810952),(1139,3579060201952221798408),(1140,12618009843414641926169),(1141,3383639),(1142,180875971715142),(1143,3383607),(1144,1400689309610598431),(1145,279253415144636436),(1146,4685855830930679390233),(1147,572010485164728390),(1148,130857387319462),(1149,1261055728110739476),(1150,391851652166107156),(1151,154487692648470),(1152,423386195406536712),(1153,188574767759422),(1154,138003475005653),(1155,1004423127924121810),(1156,3383679),(1157,689133764974657566),(1158,572008835561537558),(1159,69824827285535),(1160,130304208306228),(1161,130306355789908),(1162,262470492037476332793191841836),(1163,977365239832674376),(1164,977347095474798616),(1165,62870599741582824055185553),(1166,8006697660041149349940),(1167,1441187618913329169),(1168,15301812320),(1169,3137889),(1170,4685968444013859700798),(1171,6752224486341374673022),(1172,1031445275242733721),(1173,64987179143083960426365063),(1174,31133566520765789206003734),(1175,3416405),(1176,15369781444),(1177,1441221704109490207),(1178,977365237416656960),(1179,436900847076171846),(1180,2892097),(1181,176478126587984),(1182,29319919473864323361112112),(1183,8523364151435908554902),(1184,4685896367173737299976),(1185,833265441161150488),(1186,972894631594926281),(1187,55314702688530248192221337),(1188,1062975420638077129),(1189,1720444882952658999),(1190,89464347903039054343864345),(1191,6752323575429251391614),(1192,176475777458214),(1193,67101249760377172994998414),(1194,8486529178192438960152),(1195,7932928714643804070023),(1196,103366442524819),(1197,7933005284632488460420),(1198,118761551708317),(1199,833250047327371304),(1200,105015844151461),(1201,3416373),(1202,120960574963781),(1203,69822882502624314660241561),(1204,1035953272043544681),(1205,7010591510958125162646),(1206,69219120699707186621096105),(1207,725163659088871452),(1208,711634717660880919),(1209,544992733879042096),(1210,950360688727212182),(1211,8523301086745796616327),(1212,131407076188334),(1213,227055460081686),(1214,68915560881050945565171817),(1215,968358042658701342),(1216,7932928714643804045462),(1217,9076838540034976899143),(1218,1031432079089770665),(1219,571992890830938150),(1220,7969898750789071061137),(1221,1031443076219551877),(1222,1396185707835744294),(1223,226503757905980),(1224,2629929),(1225,122609909481627),(1226,1031448573777617060),(1227,9076816018191838306482),(1228,972890232944361608),(1229,972894631259349128),(1230,3449175),(1231,3137879),(1232,1441221704109391903),(1233,31435650401713008532815880),(1234,8412688192243150422148),(1235,31435650401713008532832264),(1236,8043739796121182576760),(1237,572008833883758630),(1238,103915996954786),(1239,117112082825405),(1240,3449129),(1241,101167352160420),(1242,1540300898059345990),(1243,120410952949917),(1244,125909249663172),(1245,1441221704109449264),(1246,1108009767241474195),(1247,194072325898302),(1248,572010484359217183),(1249,572010484359241759),(1250,9076626847213997539478),(1251,999917329071923353),(1252,1031425481885687944),(1253,4685909894468985085983),(1254,968373436022988947),(1255,11843278096073809510436),(1256,572008834085085222),(1257,1108009767845642418),(1258,194068164886588),(1259,3579091739246523301948),(1260,101167217746067),(1261,1787965337157812228),(1262,31435871762645741338132488),(1263,1261030437330010129),(1264,1261048029516038149),(1265,130857722060849),(1266,846777897297813668),(1267,75566055071195379098968221),(1268,15369781412),(1269,101167217918125),(1270,71333560125763489279221905),(1271,1860056469454905382),(1272,8117414157133615865989),(1273,756683907134595081),(1274,154487894016080),(1275,3579082725447514095624),(1276,3837386676580274069545),(1277,31433842382078812268691473),(1278,1026939476592099475),(1279,3579051193653321211926),(1280,14508622639546173006970888),(1281,1585320401457291293),(1282,1261038134985170951),(1283,33551602663459632861003820),(1284,1031448573777313925),(1285,1261048030589820950),(1286,1261037034399662085),(1287,89464237222577360865640473),(1288,38387269025916952812658708),(1289,3579091736498750930966),(1290,7674624745369370738828),(1291,1031445275444158597),(1292,130857723101233),(1293,756658070088245288),(1294,963862685744357416),(1295,9224480046622218576019),(1296,959367336615452819),(1297,7859137221553789517971),(1298,314470321470415540720478142508),(1299,7674606730971398152334),(1300,8117553784115428581533),(1301,1031424932129742981),(1302,125909249663140),(1303,118761685950660),(1304,1720444882482896927),(1305,163279154610184),(1306,7674633752569565028488),(1307,4685968447862754230310),(1308,105015038812318),(1309,12819210398),(1310,572010485298987070),(1311,968374535333118072),(1312,99135754550044025355288644),(1313,1071983720276615343),(1314,59847953106111429574983815),(1315,9076626847213795205143),(1316,1040432130981879953),(1317,8523224525002509770911),(1318,1612398074985766950),(1319,41543060570417834259477853543242899606),(1320,572004985794387999),(1321,66497340320450462621098141),(1322,1035937873579024425),(1323,1108012517093875847),(1324,1022420481855627428),(1325,124806919266468),(1326,1040457422433992870),(1327,99135754568056224505733137),(1328,63477127484271711446679481667830489116),(1329,12839352759550854438940),(1330,648584321401495593),(1331,1040432131384615062),(1332,9076626847213997645974),(1333,15369535652),(1334,8523251547150365376687),(1335,8523251547150365401238),(1336,9076816013242291151026),(1337,67102172214685994126139542),(1338,8117414159882596360325),(1339,1585336894333091927),(1340,8707854090377985540253),(1341,572010483352567839),(1342,1108016365720871110),(1343,125355601207437),(1344,118211795779737),(1345,13208332683068834390054),(1346,125908511531209),(1347,119996218156275477900419097),(1348,7047444454062500708488),(1349,564567155771003225575670390936),(1350,3394583752915957219336),(1351,3579051193653321211912),(1352,75564874335441879613825181),(1353,14647012062339038109700),(1354,1720444883154198590),(1355,1261023840260128773),(1356,1585320401255964703),(1357,6004048852978029629298392831410212),(1358,125908377215129),(1359,968371787091099795),(1360,968373436358566035),(1361,572008834085142588),(1362,12101951378659562012680),(1363,6004063715513162776193889242218504),(1364,8412697195593711812805),(1365,4464580466589988847624),(1366,572010485097603134),(1367,1396149973036507155),(1368,1585336894333083677),(1369,1585336894333083733),(1370,1261054626988498963),(1371,68916815471344631917691080),(1372,7933059319581075726472),(1373,725166955476254736),(1374,1396185707835744278),(1375,968361341193584760),(1376,14093884489946423025695),(1377,130855843766437),(1378,15301804085),(1379,1004420928095117432),(1380,14942159953224739758086),(1381,119860593524800),(1382,122408425186410819356295234),(1383,119860593524862),(1384,4685909891719199383577),(1385,119688342092277903713206338),(1386,1396185707164459033),(1387,14130629332913430413334),(1388,572008834085142576),(1389,564567156693471051244406833309),(1390,118761551274131),(1391,7969961827575153287318),(1392,210015244132399),(1393,1720444882952527919),(1394,846776247023599768),(1395,99135754523020228232028167),(1396,1585320401323089951),(1397,262470492148165809933201719312),(1398,3579091739246523285552),(1399,1040449725718405270),(1400,4685909895569302102071),(1401,131404324577447),(1402,15089914069593136472110),(1403,846776247023501349),(1404,1612345848115683335),(1405,108210667240147475707183151),(1406,193528878342238),(1407,544992731194359816),(1408,12101681162682389569604),(1409,980480551227314684194674253890),(1410,120960709206217),(1411,210015244607582),(1412,1720444882952659003),(1413,1071986467176579217),(1414,544975689837912084),(1415,120960709206212),(1416,108312969494662),(1417,13208364209366677250121),(1418,99135754491495030974652441),(1419,1720568580225638479),(1420,207993875794555024665588318212),(1421,1261048030589820948),(1422,99135754568056224505602065),(1423,3088713),(1424,4685896368825488072733),(1425,74356870862035935812698271),(1426,1720444883154100286),(1427,1040449725315408017),(1428,65894390187793823386845316),(1429,7010609527555859144861),(1430,9076798001593969074199),(1431,194065480204296),(1432,14905446628855839596585),(1433,815243902537932952),(1434,127008761110703),(1435,981902380337037398),(1436,125358687854678),(1437,31434469665959508711882760),(1438,255918761515646916983097511166074348052502),(1439,74357461274957479163379847),(1440,292768064666525718),(1441,118211795820677),(1442,1860043277261791305),(1443,972891882211819653),(1444,4685864843627626627097),(1445,13023869716791220813832),(1446,314468205850118613582657953800),(1447,1040432680737775752),(1448,572017632325910620),(1449,8117490733720645378193),(1450,7674633752569565028492),(1451,53198639737299335484866695),(1452,4685968444011913281567),(1453,8412665660499171803277),(1454,14647174186978827886598),(1455,7969880750134456926341),(1456,124826276807624028787843116),(1457,421967749342159459622661945971799740268548),(1458,1612345848116158543),(1459,8523251547150365376678),(1460,7674638256168252850309),(1461,1441187618913361937),(1462,3088737),(1463,7859218307238809895077),(1464,1585320401457192977),(1465,7969898764533436194949),(1466,40878426359450087458638502489129951382),(1467,74356907728502485467472007),(1468,63778253305456582278062212),(1469,1035950523265114246),(1470,4990042280206309504225034221305990),(1471,1035937876733272169),(1472,995348850271772694),(1473,1031432079156879529),(1474,1585320400853270605),(1475,619039238763290755548306489503),(1476,120960977641668),(1477,98967321780264),(1478,125909249466541),(1479,11843246591219194896409),(1480,1585320400987488287),(1481,129757876101284),(1482,6789122479188201316485),(1483,129757876101316),(1484,3691814546196360548097185681571974),(1485,9076770979996407218326),(1486,12618036868861838041110),(1487,981897982156111924),(1488,977398225181523992),(1489,423386195406520339),(1490,33249297426092078395867158),(1491,1031441426146336915),(1492,1540278906014588953),(1493,9224480049372071608498),(1494,118211795853513),(1495,887312493034512518),(1496,824258248953815104),(1497,118761551708365),(1498,12655038445049581412407),(1499,3468379712770214535175),(1500,1002834798742294250698641571865),(1501,564565947324812474809859645590),(1502,71939609680759268614389894),(1503,1031441426146566313),(1504,990910679573143685),(1505,887308094182588581),(1506,127008962683081),(1507,8523224525001905701000),(1508,6752319066331931508788),(1509,103915996053532),(1510,1108012517094187174),(1511,1396163717401862163),(1512,1062976519612530863),(1513,1108012517094449353),(1514,1031427680908943513),(1515,1441187619047546897),(1516,103366375415977),(1517,65289410679057909309161607),(1518,8449437547608025669798),(1519,828758550046343304),(1520,1031443076219551945),(1521,1126029663510429853),(1522,1040457421293019305),(1523,1860034479021023257),(1524,9076798002144061571207),(1525,8191327264457945718919),(1526,8191327264457945768071),(1527,1441187618577842207),(1528,74357461301979076927676551),(1529,69219342056134121580953732),(1530,9076770979996205637767),(1531,1261048029516054545),(1532,4685936917165254303785),(1533,1062975421309165769),(1534,314467903397401868480129982505),(1535,7859218306689859494041),(1536,11806335077677747380245),(1537,74357129229057803783684231),(1538,120960776315027),(1539,13208413748962578186278),(1540,11806488200064943972400),(1541,1002816059063748984961352482820),(1542,13208413748962577801223),(1543,779215655408902277),(1544,62870046285209169761992837),(1545,7563957791726800871560),(1546,100067638714422),(1547,1540300898059345942),(1548,1860056470931382303),(1549,11437373169105750794247),(1550,31133418915280303409061913),(1551,1585336894333091871),(1552,123314344747336099095494722),(1553,1612420065218322470),(1554,89464348038143194538647559),(1555,572004985794191385),(1556,544992731194376212),(1557,1040457422434017446),(1558,1396172513025007638),(1559,995412079304810661),(1560,12618036865012607426579),(1561,12080586816),(1562,567043035665075020740871577757),(1563,103915996954791),(1564,1540282755445891091),(1565,968358042658701438),(1566,15301853305),(1567,1540287703248609302),(1568,38387859353261304466300969),(1569,1396163716931960851),(1570,7969961814928219381907),(1571,45640750174646680762785830),(1572,117658348167263),(1573,1540300897387995167),(1574,1867872),(1575,1720444884026613847),(1576,124809335447748),(1577,1261055726500126728),(1578,193520556818509),(1579,824255500174696583),(1580,252559716987521837668862312452),(1581,8486529194685113376822),(1582,10551960982613777358867),(1583,144294679032498808326202026140991415001134),(1584,810714460225962056),(1585,119860593524832),(1586,262470492037476332790507159556),(1587,122113314174702019414515753),(1588,9076622342514455814294),(1589,1540300897388191817),(1590,423386195809214484),(1591,57732960210176722196512927),(1592,1040455773166313607),(1593,119687567288493311217205314),(1594,1648378493358686257),(1595,990909029500002437),(1596,882804489857040436),(1597,257513593465923043311625748505),(1598,69822107667299676398493716),(1599,1108016365720846471),(1600,1261038133911388179),(1601,7010591510957722427527),(1602,207262103035942),(1603,1720444883556900943),(1604,1396172513494884393),(1605,207994783005536658841307095046),(1606,89464348029149190027550728),(1607,262474118076930293647676858374),(1608,13909417045358889328681),(1609,119688342114800850189107244),(1610,1540282755446136851),(1611,188029843783767),(1612,103366375415961),(1613,1876131),(1614,175934678769724),(1615,14905541226988472623148),(1616,193528073035870),(1617,1612345848116011055),(1618,846776246016409654),(1619,990879889488969789),(1620,41543060649646299189673542730430783638),(1621,125909249401001),(1622,12349513891),(1623,981897982156013608),(1624,886453928013460628651850924055),(1625,7424248318089640411983319604248614),(1626,14905446628856040955950),(1627,8412539543764673265764),(1628,102266461036706),(1629,6420241645857945133211),(1630,66497340275413366768640145),(1631,1031427681043259561),(1632,860288145685758111),(1633,6198795089199700967452),(1634,59848285192545700758487175),(1635,8523224525001905586323),(1636,1062975419631083653),(1637,103367843486942514710650889),(1639,6789226077374068809792),(1640,8523220020303169265814),(1641,824246153117728864),(1642,15089819494548301324294),(1643,8523224517304988532871),(1644,1648378493358686271),(1645,824246153117728888),(1646,702645112807268373),(1647,5829873772402676318229),(1648,860257354125074454),(1649,828758550046113927),(1650,4685909891719199383574),(1651,101167217803421),(1652,995412079304810628),(1653,68914417101837637952241694),(1654,115461492611737121161470014),(1655,1107986675685302422),(1656,572010485164728342),(1657,4685909894469454848025),(1658,15301804117),(1660,125907840344228),(1661,125909249466537),(1662,8523220018653901873302),(1663,936859236565573641),(1665,74357461319977529968476322),(1666,69822218365786218780942486),(1667,99135754568056224639754248),(1668,716156463525953600),(1669,1950128462002315286),(1670,9224435007325262430370),(1671,10921269685947455537160),(1673,127007486189734),(1675,1031448572972146821),(1676,92369916469353),(1677,696384),(1678,1071986467646333097),(1679,1076487319165960318),(1681,584377522126196404366232273053),(1682,38387269052944049544855639),(1683,129757070459037),(1685,314467903397401870129397424169),(1686,68627683401340099080200651112307998775),(1687,74357461319977530706722978),(1688,9261373537516403392674),(1689,549700692145365843807275499662),(1690,433311053604868139712348897324),(1691,512560070679870683213390626860),(1692,2576128490155799620174094575067180),(1693,1261030437330010119),(1694,1261048029516038161),(1695,1130507972356915350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2697948,get4 s2697948 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2697948 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7560ea81d305f9 0x318245fc8bf1951 0x1d52666c5df0aea 0x76c63e8cf78ba2) (w 0x2e2e6668b8a83b7 0x7562ed81d50e35 0x34263ec0b90371 0x340605c81b9089a)) (q (w 0x2352688c5d11039 0x34143d74d15982e 0x1fac10e81070226 0x2f9465583a711fa) (w 0x76c2ea88c10a5e 0x117c0e548fd904e 0x23f647e884097cb 0x1f7e10e85db0fbd))) (q (q (w 0x13dc3c28a770f1d 0x28446304d2189be 0x1c3a694c0290bbe 0x20744148d290df6) (w 0x34a610e85430ba2 0x350629781ef1411 0x76e0ed8d2911f9 0x34a61be83790f91)) (q (w 0x350e194832f0cdd 0x76e47e81db1829 0x76e0ed876f19ee 0x2f9c47ec63302a1) (w 0x4642e88811069a 0x30562e8882897cf 0x25ea5f3c1db17ce 0x9b41b74d458232)))) (q (q (q (w 0x76a6a3c32b05aa 0x2af446a48fb91f6 0x46447d863311de 0x351247dc1db17ce) (w 0x235447e8d458a0e 0x2f9c08c88fb109e 0x23ac60b41db83b6 0x17443b748fb8c66)) (q (w 0x76e0ed88fd8eaa 0x48c17780490941 0x16dc2df8cec8093 0x1f241f7849285df) (w 0x22da3e4c5bf0b82 0xac41214be78ba2 0x5c00d837699db 0x35261cf83990842))) (q (q (w 0x1ebc08988ff18a5 0x6c1bd849291ff 0x108400b80111552 0x1bee10e86fa9553) (w 0x34a26a5c5d11139 0xdd424d4d4d827a 0x1941d788e49a9f 0x35462d785f2875f)) (q (w 0x2f342ac8d53866a 0x156a6aac5c10b8a 0x1f241f787bf1aa6 0x3554249895d098a) (w 0x17443f5878d09ee 0x1f2624b85db043a 0x355439b81bf014d 0x20c44ae8b710b76))))) (q (q (q (q (w 0x29e27b87bd098a 0x1f243dec5d11081 0x1f260148d4b01e6 0x313c54a83510e05) (w 0x22fa381c45f0396 0xd459e48bf820e 0x32a419a810719b6 0x172447f87eb1496)) (q (w 0x125424780770b82 0x13dc24b84c5111a 0x2cf64758d1491ff 0x1b0c36c840714c5) (w 0x149c29580630bfe 0x18cc373815513be 0x21dc2838029167a 0x2f4c4d48492880f))) (q (q (w 0x32a469385bf0b82 0x75412e8593067a 0x25c427b87eb0bb6 0x23fc1ec8407020e) (w 0x3cc2e8878d1016 0x1ef428380e901ee 0x141c38144078f92 0xc3c2038d4a8d87)) (q (w 0x76c0148be70f92 0x31c31186f0880f 0x1b662e48cfc818f 0xeba381c1171a75) (w 0x117c23383af822e 0x29dc62a8ab118c2 0x141c01486e70a56 0x9ac64f47bd81e2)))) (q (q (q (w 0x45c60081d51592 0x1bb424e8a77020e 0x2e2c38c87170d2e 0x1ef447586fb061e) (w 0x208c0ed85430052 0x309c3ca880f1026 0x204440e8507104e 0xf6426241d5880e)) (q (w 0x8746aa8c6112ba 0x176c2a18029092e 0x22fc60b41db89ee 0x29841a087b70446) (w 0x1c3c34b88eb1212 0xc3c3f88b8b0e32 0x7543bb84f703b6 0x309c3ca881d0a0e))) (q (q (w 0x208c40c85431022 0x209c40780290f72 0x1b9c65041d5880e 0x178423c89e683b7) (w 0x46460b440789ee 0x1a1c36988b70f6f 0x4642e88859157a 0x1b4c3db881c8f7b)) (q (w 0xd3408c82ed0d0e 0x1f26119870e8da7 0x7543de86d31021 0xb4e169824283ab) (w 0x1bb444586c30a55 0x1b4e2838b070d62 0xdbc1b483471661 0x22fe19287f88f7b)))))) (q (q (q (q (q (w 0x124a47fc96507cd 0x174446a4965871a 0x197c169497183aa 0x13cc5cf42d38d2e) (w 0x25c40ea88289353 0x25c627689a883ab 0x40a4d4c5110939 0x40e00385ff0c4a)) (q (w 0x40a08fc11f13b5 0x6fc65e41038046 0x14ac5588b028c4b 0x75447e49df98aa) (w 0x141c4778d2c91fb 0x260c24d4a61869a 0xc1c0968cc69307 0x4cc51887a494c7))) (q (q (w 0x158422c805e9607 0x260c2fe4459879a 0xb0e28b82c29307 0x252228bc0b30195) (w 0x11e424649498b16 0x3cc6364b3d89da 0x32865a286e697cf 0x55c654cb450c65)) (q (w 0x34562c58662998f 0x34040d889930371 0x173441c4993816e 0x34b62e687dc9a03) (w 0x1e9a69dc5cd1175 0x17344284d4b8b9a 0x1d76477875c9aa7 0x35563a380731119)))) (q (q (q (w 0x311a6abc0d90c99 0x311e17c82fb03fe 0x3cc33ec67d02ad 0x11b43a14d59865a) (w 0x35762e688029ab7 0x1bcc2508a471505 0x318a523c3ad11d6 0x1d9a541c4ed09e6)) (q (w 0x13044a24c638b9a 0x8941e68560928b 0x77c6ac43cd8b56 0x1086210837a8ac3) (w 0x1fea6acc8151139 0xae40164d5f91b2 0xa3c5ae4d6184ba 0x17f464289df11b2))) (q (q (w 0x1dd4119834d0246 0x125c403880d143a 0x1bb4387890911d6 0x350c6334b5d8e2e) (w 0x358e274852c98cf 0xaa41b64d6588c2 0xd2663383491acf 0x1db207fc1c101fd)) (q (w 0x1d46764c6781e2 0x3fc16f874303b2 0x33b61628801060a 0x25ca1a7c347069d) (w 0x11ec5bc4d699a86 0x183a6b5c48f02c6 0x2edc2078aeb00d2 0x2ac407981571746))))) (q (q (q (q (w 0x2ede283852b18aa 0x35ae2608c771ad5 0xdda6b6c0b90059 0x35ac24a81310256) (w 0x7326b5cc770982 0x4844864c6798ce 0x6f46b5490d86b6 0x130e26084c29ad7)) (q (w 0x2f5c4b98ca31a85 0x1a5c35b8aeb0562 0x35be38786f30e32 0x152c14784450d41) (w 0x48c2fe82eb136a 0x11162838c17069a 0x2bac48a832f16d5 0x11125b5cb170d43))) (q (q (w 0x35c647788eb1212 0x1c3c2ef82351355 0x141c1a68ad91ae2 0x31545588b6a9ae7) (w 0x1c5c34b86ed0a56 0x141c4848b090e32 0x35d61ca849296d7 0x2dfa6b3c3511acd)) (q (w 0x14e41d383930aae 0x166438885df11ee 0x141c2938b510dd6 0x2d4615c826891ef) (w 0x343a5e5cbcb1021 0x15d43fc4d0f80c2 0x2ac458b86b69aef 0x1c5c48486ed18aa)))) (q (q (q (w 0x177c1568c9f0e1e 0x35e628389730ff2 0x27125f0c4c117c1 0xdb26bdc3050266) (w 0x72a02cc97300b2 0xdb20e5cccb152e 0x2dac1a88d7d95c6 0x31542958b170396)) (q (w 0x125c4068a1d1562 0x18f434b88070fee 0x1c3c48488eb0e32 0x63a6bfc7170dda) (w 0x18f407881570042 0x35fc3a940218c92 0x127408d811e9aff 0x2b6c5ad819e8237))) (q (q (w 0x1ad635a84ea823f 0x103c60b8c6715d5 0x31542958b170396 0x32f25adc5071562) (w 0x2aec429895d0db2 0x2dc446c84c50e72 0x13dc3e0849707b2 0x46441581070ef6)) (q (w 0x58236cc759093a 0x32541324abb80f6 0x12430742659a9e 0x32546a787190cca) (w 0x2a5a024c70f11d6 0x1ac5064a9780d6 0x319e4848b16982f 0x360638b86ed0e1e))))))) (q (q (q (q (q (q (w 0x126a6c1c50710b5 0x35ac40b4d858876 0x35ae3ca87770f72 0x35ea6c3cb0711a1) (w 0x2dc6b04d898bb6 0x363615c8bd09b17 0x2a2a20fc2b1083d 0x111a545c4f70676)) (q (w 0x24243768d671562 0x1c5c6c0832f0d2e 0x177c6bc87190e1e 0xe545ff4d798a0e) (w 0x174440f8261060a 0x151438f8d731072 0x22f46a98d5d1af2 0x1c7e2e688c310d6))) (q (q (w 0x252c41c87ad10d9 0x1e1c46185071aa6 0x1c3c48485cd0e3e 0x20e26c7c5df10db) (w 0x21b46b98ccd0f5a 0x1e1c6c785450ad6 0x354c6ae80290e3e 0x2d6a38fc5cd1186)) (q (w 0x1a4c47589090c0e 0xd1c1a886a10d1e 0x14ac57582b115b2 0x1c22350c5071562) (w 0x17dc24e85a10eda 0x23ac4848d67152e 0x1bc437386970c7a 0x35e42b585070d42)))) (q (q (q (w 0x2c5c21d86ce8d43 0x106a367c5070a56 0x1b3c37388eb1212 0x1514350441b8a0e) (w 0xa32367c41b1af2 0x1b0c46c88d3055a 0x1c6432f841b161a 0x1c5c376852b1212)) (q (w 0x23ac283849d021a 0x1d12361c5df0e1e 0x2b940df81d9083e 0x174440f833b1516) (w 0x1e9c2ef87190cbe 0x1d9c3678787184e 0x22f443588c30e3e 0x107e2e68d5d1aa6))) (q (q (w 0x9a411381f10d7d 0x5cc0b8830119fa 0x29fc0ce81ad0356 0x20e457285db058a) (w 0x23f46b9833b1516 0x13dc20f84350a8a 0x309c3d386cf0f0e 0x354c6ae871f0ece)) (q (w 0x230c43587dd117a 0xab41b7419d8b9a 0x15ac14681ab865e 0x1a5c48487110bbe) (w 0x315437886e70dd6 0xe8a0d6c4030a0e 0x34c452741f1813e 0x9ac08385db058a))))) (q (q (q (q (w 0xa3424e88390f4e 0x15ac19d8d731462 0x177c40f84350a8a 0x23ac48487110ba2) (w 0x1e1c62a86e70dd6 0x141c0ce8403035a 0x1f746a98d5d1186 0x16642da419d8b9a)) (q (w 0x162c29782730bee 0x107e2838b4484e7 0xb9c24e443590b6 0x15dc024806f047e) (w 0x1c3c47587190cbe 0x26b22a2c5070bbe 0x15144158c99166a 0x214c2978b9303b2))) (q (q (w 0x30cc4948849086a 0x1c3c3fa8ab1081e 0x1f04422819d0b16 0x149c26f8d8110aa) (w 0x1c5c376885b0a0e 0x24d44a444358bbe 0xae453c45459092 0x214c5c985b51586)) (q (w 0x151423288d90e72 0x1dec36e8c4f0b32 0x24244758029086a 0x21140ce858b0e1e) (w 0x137c6c088550f82 0x141c295845d0a4e 0x177c38b86ed10b6 0xfec0ec8d0e886b)))) (q (q (q (w 0x21241c98a6b0b6a 0x16643cc83a70db2 0x1b7462785130936 0x117421a875916b6) (w 0x141c6c085270a56 0x162c422885b10aa 0x18f43fa819d0052 0x242447587190cbe)) (q (w 0x177c38b86ed0e1e 0x151666c85f6886b 0x39c03182670d51 0x1db424f815102aa) (w 0x18f454b870f11d6 0x127e20782678e32 0x1bb421a8d8318a9 0x214a21ac5df0e2e))) (q (q (w 0x15d42c5884910e2 0x6743fa84350ad6 0x130427b8494886b 0x1aa6447878f0726) (w 0x162c367cc510a71 0x80c2d146d98726 0xb0c63a85fc8e3f 0x23ac4068d5f06a6)) (q (w 0x7645c942c39212 0x1bc4658213108b 0x41618d79168a 0x1ae432c87070236) (w 0x117c6c3858b0d6e 0x1d745748b9109c6 0x23ac38c865f0a12 0x534003870f1212)))))) (q (q (q (q (q (w 0x177c38b86ed1aca 0x21ae65884a08587 0x23644028d8904e5 0x2d7440687930fe6) (w 0x1c3c48488eb0f6a 0x347a436c14d000e 0x198c56185f30bc2 0x14e46bd8bc30732)) (q (w 0x232c29785db1726 0x2d143f788430f62 0x1adc4368d790692 0x117422f8d870b16) (w 0x674293852b09c6 0x242438c8697086a 0x6140a680070e1e 0x177c38b86ed1aca))) (q (q (w 0xa0c0ff8cb290db 0xb745c389ad05ee 0x35ec16283050b6e 0x1fbc1d685d11052) (w 0x3052438c1330e0e 0x21c446585db1af6 0x1fbc35b83491086 0x13fc50e8c4911a2)) (q (w 0x125c43685070a0a 0x1c6434b8435033a 0x534003870f0de6 0x177c38b86ed1aca) (w 0xd0409287f890db 0xd2442181330372 0x1d2435b80b90382 0x287462488d1159e)))) (q (q (q (w 0x117c27e850709fe 0x13cc296852708ca 0xb0c43684df09da 0x10d40ce84971aca) (w 0x1c5c37687190d2e 0x4960a680070bbe 0xb0e27f84e30a4d 0x1bb462a8d79111d)) (q (w 0x21b644485df0e2e 0x1fec4368507111d 0x10d40a68007024a 0x149c26f8928824b) (w 0x492438c7170dda 0x330a092c19d153a 0x20144a5827305a2 0x28c6914273901a))) (q (q (w 0x232c68a81c3033e 0x226c3c787ef0e92 0x24243ae8a311086 0x189244dc58b029a) (w 0x1ec43a488cb1b1a 0x234e2c5878f0fde 0xa34156827112e5 0xf74139889b11a6)) (q (w 0x119422f849b11b2 0x23ac38c865f033a 0x137c3878909024a 0x14ac22e84350a4e) (w 0x9c62ef87170dda 0x1eb4146c5d1102d 0x1aa43bf8d711062 0x177c387819d04e2))))) (q (q (q (q (w 0x1b6a138c435024a 0x2dc5b480d100f6 0x11943a486250572 0x226e0de87ef08ba) (w 0x1d241d6846d11a5 0x10ac567807507c6 0x14b435a84231116 0x101c27b827d1136)) (q (w 0x223c3c788d1037a 0x13fc2848a1d1892 0x9c427e85070a0a 0x1ac40ce8029092e) (w 0x1c2ef87170dda 0x1aa2138c125029a 0x9c41ec88710a0e 0x4962ef819d024a))) (q (q (w 0x1dc454b8be510d9 0x18f46c38d7f1af2 0x14ac16189090e32 0x353c38b86ed18aa) (w 0x9c62ef870f11d6 0x14bc46584491add 0x35fc6c385391af2 0x9c41ec83930b16)) (q (w 0x6742958c551a9e 0x1c3c48486f311d6 0x1c5c37682c3024a 0x552138c4350bbe) (w 0x1dc54b840f0eda 0x21ec3b888d11aca 0x1c6431e8d7f111e 0x141c38b86ed0586)))) (q (q (q (w 0x141424f427d8a0a 0xe9c24c80ee893f 0x153438f855081df 0x1174133870901de) (w 0x232c24f84e90a5a 0x1dc446885390a5e 0x18f42c58d7f10f6 0xb0c38786f30e32)) (q (w 0x141428387170dda 0xe4c2ef827d07b2 0x4940ce827104fa 0x156a077c4350bbe) (w 0x1af44028267844e 0x13143fd8a1711b2 0x91c1804271892e 0xfec2dc85c70a5e))) (q (q (w 0x9c41c985390b6a 0x166408383a71446 0x313c24e849b0682 0x1b743c987f3152a) (w 0x203420d8c270f6e 0x201c3a987750b16 0x242421a819d0052 0x117426f88eb1a9e)) (q (w 0xa46c286b4848f 0x1c5c3768c550a56 0x24246c388eb1a9e 0x1bba138c5df0e1e) (w 0x1da42cc875704ce 0x313c4a58add142e 0x1d7c3b8874b11b2 0xdda133c90911d6)))))))) (q (q (q (q (q (q (q (w 0x2b7450b8d49079a 0x1254312852f0bb6 0x1fbc3c787b11086 0x236436187491196) (w 0x353c62a852b08ca 0x1c5c376852709be 0x127408c89091b0e 0x9f62ef870f11d6)) (q (w 0xcec4ae85c117c5 0x1dfc2e88817079b 0x1314133851304fa 0x13242c584df092e) (w 0x149c138849b074e 0x1c3c47587170dda 0xe4c36742678bbe 0x137c2c5826704e3))) (q (q (w 0x177c38b86ed0a4e 0x3bc092819d048e 0x10d4293870f18aa 0x177c38b86ed0a56) (w 0x1252133ca1b048f 0x1dc0aa8499154a 0x18f424b84c5111e 0x177c38b86b10e32)) (q (w 0x13dc13885070ee2 0x99c283858b0f1e 0x67409280ef048e 0x49615c899281df) (w 0xb7439e8cd11359 0x1fc44af87f3058a 0x91e3c985d114a2 0x261c03d81ff1779)))) (q (q (q (w 0x169c23687f30192 0x2d5452580b70572 0x136416c82d7135a 0x2e4c19282770cc6) (w 0x7042c5852f0a72 0x3584561826884cf 0x352405c846d0b4a 0x99c2f985e30bc2)) (q (w 0x14e41cc8b930382 0x1c6a133c58b0a5e 0x29843f986e512be 0x1c442e88b8b171a) (w 0x14bc01486e70dd6 0x1194133873284fb 0x9f4293852b09be 0x14bc29c839f048e))) (q (q (w 0x34641ec856916fe 0x20340ce858b01de 0x2a743fd4247886a 0x33ba123c19d048e) (w 0xe7c39e85db060a 0x35cc29c88171062 0x2dfc447852f0ba2 0x2a740ce42678aea)) (q (w 0x162c68c843504ce 0x91e0778247033a 0x61452885d11985 0x126c4cf827284cf) (w 0x9f4295845d07b6 0x20343fd82670f26 0x150c0c28d19086a 0x2dfc2978539073e))))) (q (q (q (q (w 0x162c12384f71252 0x2d82133c19d01de 0x3334329870f04d6 0x106c6b988310f5a) (w 0x150c2c584350052 0x13dc4948b7f0a5e 0x3bc13385750d52 0x91e0ce8247030a)) (q (w 0x99e27184e908cd 0x4643f985db11ee 0x3c42978901022e 0xf6450883df16fe) (w 0x9ce20d88070fee 0x20143ed84df1a49 0xe4c29c85c50a5e 0x1dd440682730ff6))) (q (q (w 0x162c12380ef0ea6 0x106c3504273833a 0x222444781ad835a 0x9f642e875f0efe) (w 0x1da43c488c50359 0x14e429784e510de 0x15d42b5827d0726 0x91c077843504e6)) (q (w 0x23f20d6c19d0b16 0x125c5bf84c5079a 0x162c0d684f704e2 0x6b612380ef033a) (w 0x15d42978bfb111d 0x141c2c58a1d09ca 0x125c0ce80ef035a 0x20e437d88ba81df)))) (q (q (q (w 0x6b61ae85fc833b 0x91e04c8c9707fd 0x1dec39c891b1979 0x1cac4a587c10f32) (w 0x3424251427189be 0x8c43cc86310e72 0x17f41478d4284e7 0x9cc1a687f9190a)) (q (w 0x103c35b8049003e 0x11941388ab10ba2 0x2c1c0a6800701de 0x3604486870f1212) (w 0x14ac22e8c550a4e 0x1262ef87170dda 0x35c44248935048d 0xa4295845d0092))) (q (q (w 0x1c5c37688eb01de 0x1262ef870f187a 0xee41928c9d12d5 0x1fbc4148bd9129e) (w 0x1744118895f1086 0x1c6434b80ef1aa6 0x350a123c0490bbe 0x17340ce427195c6)) (q (w 0x91c2ef870f168a 0xdaa0cec04901de 0x212441588110132 0x9ce118895f0f82) (w 0x268454a8ae318bd 0x9f6583835706a6 0xffc41083a710d5 0x247440780990df6)))))) (q (q (q (q (q (w 0x1bcc4758231102e 0xa0c62f8d6886bb 0x195c1ae8cad0772 0x1c55886b90d6e) (w 0x31546c08b07029a 0x1c5c376852b08ba 0x9cc584823112be 0x1240ce80290ba2)) (q (w 0x177c387890901de 0x41c4b5435d848e 0xee424e83410ef2 0x35ac54a8cad04f6) (w 0x9cc13e835d0d6a 0x315426f85d112be 0xa46c0852b0a4e 0x53400380ef0462))) (q (q (w 0x1bb447587190d2e 0x2c1c0ce80490e2e 0x177c3878909048e 0x1d74486885a8093) (w 0x3bc41f8c32833b 0x2e42d642478092 0x7040498a270fda 0x20a4160842f0b6a)) (q (w 0x20fc2e887950e6a 0x67412385df0b16 0x3bc295845d08ca 0x177c38b86ed0e1e) (w 0xb6c410419d8092 0x1744118895f101e 0x1c3c475849711b2 0x326c41f83d90bbe)))) (q (q (q (w 0x6760ce804901de 0xe4c26080990801 0x91c222888e84e7 0x3bc295845d04e6) (w 0x242447587190cca 0x177c38b86ed0e1e 0xa32123c19d0092 0x11741398831080a)) (q (w 0x1c5c376852b048e 0x3bc2ef8049033a 0x67608e87228093 0xabc5a780930e91) (w 0xda458983431196 0x1c046a185a312e6 0xa0c6b2866d0d6e 0xc2413d83b90f1e))) (q (q (w 0x234441488c30fde 0x141c0a6800701de 0x1a5c02484ff0a0a 0x1bb438786f30e32) (w 0x17446a985df0e2e 0x9f65b685de848f 0x91c2e8883f1051 0x91e024850701de)) (q (w 0xa3602485071879 0x210c2e884051051 0x141c0778247051a 0x13cc56542478092) (w 0xb6e2e28712851b 0x4c436d81eb17bd 0xc241dc81670256 0x130404c85d11052))))) (q (q (q (q (w 0x125c624888f0fde 0x91c024850701de 0x3dc074860e8093 0x14ac1ee84a0848f) (w 0x119a1aecd6518e6 0x3154250843b09c6 0x358a1e6c52b0a4e 0x1e41e68c7308c6)) (q (w 0x276c301861d06ba 0x1d6203cc02301ce 0x360c24e435d8092 0x4642ef870f11d6) (w 0x10bc3b4435d86ba 0x32142fe849b0a96 0x23ac3b88507069a 0xd742ef870f1212))) (q (q (w 0x25b461e43cd8092 0xf7e4758c31111e 0x156c33684231a3d 0xf7c46580030caa) (w 0x310c5d481ff074e 0x174441486290676 0x13f428284ff080e 0x1e424e8d210f1e)) (q (w 0x23443d88c1b0046 0x4640a887b702aa 0x23ac3ae86ed079a 0x1c3c38b86650c7a) (w 0x141ae85df0e32 0x3bc118802905ca 0x1e627489368007 0xe4c03089dd0ebd)))) (q (q (q (w 0x7b453589c906fe 0x1d5418185cd0ece 0xc3ab80ef0ba2 0x41c670435d8092) (w 0x1da4533821d16ce 0xb14077830306ba 0x1d543b880030eae 0x1dc21aec0490ba2)) (q (w 0xd76024835d0a0e 0x20821e6c30304f5 0x2b8c02c43df8ba2 0x1a5c1618b6b0d6e) (w 0x23ac6a789090e32 0x1c5c3768c550e1e 0x30d202cc41b0bbe 0x1ee440f89111a3a))) (q (q (w 0x1b7462785990b9a 0x14ac22e80590eee 0x106c407852709be 0x309c3ca80291212) (w 0x1c5c3768c55168a 0x177c38788eb1a9e 0x3bc6c385d11052 0x177c38789090006)) (q (w 0x1b4a200c35d1866 0x332c0ab8a0d01d2 0x353c48487190c7a 0x1bb4295870f11d6) (w 0x1682203c5df0e2e 0x1b7454a8c4f06a2 0x101c5dc8bb70e0e 0x231441088cb0836))))))) (q (q (q (q (q (q (w 0x14ac2938c550802 0x23ac48486ed1a9e 0x1c6438787170c7a 0xd740148c330bbe) (w 0x3052200c04911fa 0x20aa200c4010a0e 0x333c3cc44078006 0x1c3a217c3030226)) (q (w 0x214221ac5df12f6 0x32e410a85cd17ba 0x1f041818333135a 0x111465f8d52888b) (w 0x101e20380ef0802 0x1de419d896d1a01 0x210c5a280591062 0x1bb429384df0006))) (q (q (w 0x1c3c4848d870e2e 0x3bc20084070bbe 0x25ac61b82f6888b 0xc0c19287f90682) (w 0x41c222849997b2 0x10040778407086a 0x31245d88842880f 0x127609e8926888b)) (q (w 0x312442188470932 0x125c2038507088a 0x101e200800301de 0x106c16181cb00b1) (w 0x1c3c47587190c7a 0x1c5c3768c550a56 0x2ee438340598bbe 0x29c14985a107b2)))) (q (q (q (w 0x1de436e8a95189e 0x3bc014849700b2 0x101c41d883d0092 0x23ac61387970836) (w 0x149c295870f1212 0x177c38b86ed18aa 0xd7400188431056 0x12428388428093)) (q (w 0x338442d40038006 0x10bc429821d16ce 0x3bc181840706ba 0x232a024c401058a) (w 0x41c533878900b2 0x1c3c4848d87086a 0x101c1ae80490bbe 0x3bc2008003079a))) (q (q (w 0x232c24e8a668093 0x211c02485071892 0x100407784970006 0x10243874003880e) (w 0x1443785df14ce 0x1004203800306ea 0x76c139400381de 0x20a440b85071ae2)) (q (w 0x3bc2e8880f0d8a 0xc2b485431866 0xf6c4da404999ee 0x1b9c392852b133a) (w 0x141c6308a611296 0x174440788291042 0x12461980030052 0x203c46388288093))))) (q (q (q (q (w 0xf7c0248c330ba2 0x126024814d03aa 0x166428883f0eb1 0x1d7c053c39314d5) (w 0x33aa0e5c83f03da 0x230c0f58507121a 0xee40b38bdf19c6 0x25a418484c10132)) (q (w 0x72c3b387dd1072 0x15a42b1854301de 0xe4c42441cb8006 0x3bc42881ed14d6) (w 0xc2b4856303ab 0x158c67288c283b7 0x231c44742938232 0xa4c0f68a6b0726))) (q (q (w 0x76c001856901de 0x20c20e5c0490396 0x15a40e58c5b177e 0x12400180ef0a86) (w 0x76e3e689668397 0x15bc42988490eb2 0x3bc11880591286 0x1660e580490006)) (q (w 0x14ac2e683e103a9 0x351431986e702aa 0x216c08c80030a0e 0x16602480591056) (w 0x75618483d903b5 0x76e3b4883f1a75 0x14ac12b84650039 0x26ac18486e703fe)))) (q (q (q (w 0x17343b3888514c2 0x141c1a68ad9054e 0x754631401d90c2 0x1d3c00180ef003a) (w 0x72c02480ef03b6 0x754432401d80b2 0x743ab883b107e 0x72c024800301de)) (q (w 0x46467288ca803b 0x17343a788c283b7 0x76e07781db15a2 0x20ec2e6874f1071) (w 0x72c02c801d03b6 0x214200ec04901de 0x2122024c8530ac6 0x1e1a02cc8510ade))) (q (q (w 0xb6c4a241cb8ade 0xff422583d7002e 0x130404c8273167a 0x12400141db8726) (w 0x214c2b488488093 0xe4c4c28c3284e7 0xc077804904e6 0x2cf41464049803a)) (q (w 0x7f436b8b1118ee 0x2640ea8d13178e 0xc1c53180590982 0xfd46284059843a) (w 0x52c23d8a1f091e 0x8742ed897704ae 0x34320eaca670606 0x34c40ea82b70b66)))))) (q (q (q (q (q (w 0x87416282f91476 0x35320eac5db0606 0x149c26f81d50286 0x1bec2b786e71092) (w 0x299c42d88510a0e 0x16447e88470f82 0x740248003092e 0x1df447e405981de)) (q (w 0x35043a78c9b0a72 0x1640eac58b0a5e 0x7407784970092 0x2641b588748093) (w 0x25a400e80ef060e 0x29ca02cc0030fc2 0x3941dc896b035e 0x6be1628303027a))) (q (q (w 0x320c04282751981 0x25c0e481af0d7e 0x16ec1e688470606 0xc0c10a83b8835f) (w 0x6bc65b82fc84eb 0x211c18187a704ea 0x1a6461385cd058a 0x1f8402c895510ea)) (q (w 0x7400180ef12d2 0x15a444740598092 0x15a440b41af9196 0x15a43af42759042) (w 0x174413a428d8ed2 0x91418042938006 0xb6e2e385b90b02 0x309c3ca8cc11792)))) (q (q (q (w 0x14e460a85d10eaa 0x76c664837114d6 0x7424b82930726 0x16464d858b0092) (w 0x854128404981de 0x32fc19989ad1972 0x326c024830303da 0x12600e80ef00b2)) (q (w 0x71a02cc5d110f9 0x79c0b584f7128e 0x25c6948bc718ee 0x25f402c81fd0132) (w 0xc47e830714c6 0x3bc00e8049043a 0x25f409b8d2880b3 0x16c412b409794c6))) (q (q (w 0x34a402d804d0ab6 0x5ae10e830314ce 0x5ac00a81d70fbd 0x211c18184c50fce) (w 0x1efc1f8849083b7 0x11ec1b583b907e6 0x211c18185db02d6 0x299c04b81db1a5a)) (q (w 0x125c02c8303108e 0x3bc00e80490006 0x3bc24b804903aa 0x310445c4003803a) (w 0x1260018920803b 0x138441b801d109d 0x7600188b11002 0x16d202cc0031a21))))) (q (q (q (q (w 0xa5414e837f0d96 0x17bc4d682f70926 0xb742c585bb1982 0x2c0c6768d7b13d6) (w 0xb1445c87d9060a 0x1c3c48487190cbe 0x213c2ef87170d62 0x2a5c63240978006)) (q (w 0x236461f8511022e 0xdfc24a8d2118d6 0x30c458a83e7084a 0x25c3b284c500ee) (w 0x306435886ed0f4a 0x1c3c38b863d11d6 0x220c2ef83ad0e32 0x20044598867092e))) (q (q (w 0x164001884f1172 0x2ffc4f58b6e812f 0x3be162830505be 0x5ae00186d91241) (w 0x2b24305810d02a1 0xdbc1a38b3103ab 0x1c6431e86970ff2 0x6fc54541db8bbe)) (q (w 0x22bc0ec80a683fb 0x197c0018209184a 0x177c38786f30e32 0x8263058d42814f) (w 0x359c0ed81d51a85 0x29c0b58d21152e 0x1c5c34b863d0dda 0x3bc3b285df0e32)))) (q (q (q (w 0x213c45c8059012e 0x22cc458880109c2 0x7600e800310ce 0x213a04bcac91a85) (w 0xbc42fc40a78006 0x199408c834d105a 0x3be38789090e32 0x211c669896b0771)) (q (w 0x31ba0b5c7d90606 0x5ae3ec816b06c2 0x7561d68c3110ad 0x17443b2883f1039) (w 0x76e001801d0092 0x3bc3d2816b106d 0x174440e88b9184e 0x3be00180a70bbe))) (q (q (w 0xe4c53581ed1a21 0xc07785691106 0x7600e804903b6 0x19643018ac913c1) (w 0xc45840ef8caa 0x2f444d6401d803a 0x2784305416b8bda 0x10cc2f941db9592)) (q (w 0xa4e2e686be84a3 0x2dc22e8b010191 0x2e62064c9ad02d6 0xb74134822502be) (w 0x170c2f182ef091e 0x70406485f30b82 0x1f6415382b10e86 0x822064c8b91002))))))))) (q (q (q (q (q (q (q (q (w 0xd9c0b5c20100de 0x2b9c064823d0486 0x2f3c0ec837f09b2 0x2e3429d85390f4a) (w 0x22e42c58c4b069a 0x219c00e80490a5e 0x199434b80591166 0x242447587190cbe)) (q (w 0x177c38b86b10e1e 0x61400188010aea 0xc44180a705ca 0x29a409b837a8193) (w 0x17a44d685cb143e 0x28ac2ed82c5060a 0x1f642978837194a 0x1a0c11287048403))) (q (q (w 0x25bc52981f505de 0x2e3429d8be30f4a 0x22e42c58c4b069a 0x12410087d90a5e) (w 0xc3c2833b003a 0x1c3c48488eb0192 0x20042ba80a70bbe 0x12444180590402)) (q (w 0x90a064c003003a 0x15d4604823d02d6 0xac46ad85b482d7 0xdfc573816b054e) (w 0xd3429c81d9179e 0x14bc45c85a51726 0x199434b88b310ce 0x1c5c35887190cbe)))) (q (q (q (w 0x17ac3c285750bbe 0x80406484f71506 0x29c02c801d0092 0x29e00188831002) (w 0xc3b2811902a9 0x84c4d68af68193 0x41c08b80ef19fa 0x150c586815501ce)) (q (w 0x177c38c865f0c7a 0x3be16280770aea 0x2ccc5f185370929 0x3bc3c284f70676) (w 0x176c16285e70b82 0x314c3d280c9106e 0x29c3b284c500ee 0x74024852f092e))) (q (q (w 0x18f402c87d910ce 0x20042ba85df0e32 0x162001c0031106 0x7402480030e9e) (w 0x7d41cf853e8007 0x745e2800280b3 0x7656280038092 0x1b9c47586f303a9)) (q (w 0x269c295806500da 0x18243394049875a 0xed447240a78566 0x24da031c11700c6) (w 0x3c43b6840f09c6 0xc41340c9998e 0xd044c740ef803a 0x124c2dd8c47148e))))) (q (q (q (q (w 0xb7401b83250bde 0x2304130830505be 0x1e3208bc2c50006 0x11943a381fd0192) (w 0x23944d3845f08c2 0x1dbc60e80770f5e 0x141c5fe8841022e 0x230440588d50ace)) (q (w 0x3bc45b8877119a 0x3260018859075a 0x2322077c45f088d 0x2452064c0030192) (w 0x3244464117868e 0xbfc29540c98006 0x25ec4c7416b80ea 0x1ebc192810706a6))) (q (q (w 0xc146bd82dd138a 0x75616288d50fd6 0x18920fec8fb02a9 0x11940b542019492) (w 0x44c0fe416b8562 0x6fc3b787af00ee 0x57424a42098386 0x268c0ec837f15ca)) (q (w 0x1d1c232807502d6 0x9ec19d811f0412 0x202c460857309ee 0x47e2838003111a) (w 0x57637383a916c1 0x5ac29589a703ba 0x141c2b9846500ea 0x14ac0ae89a682d7)))) (q (q (q (w 0x1b9a0aec5070ae6 0x350c1b4420996c2 0x3fc42042259ace 0x25ec08d82650f5e) (w 0x327c112868f11d6 0x277c55886b7081e 0x57422f84610412 0x1d1c28381e103ba)) (q (w 0x2334460880b02d6 0xaa407740ff90ee 0x32346b2852b1562 0x24244d886ed0486) (w 0x15cc34786930d2a 0x1adc64f822481df 0x117c23082091562 0x46e0d5850702ba))) (q (q (w 0x233443b80ff01de 0x3fe283880b1182 0xd4c4208d890f5d 0x57646a87eb069a) (w 0x32520b5c5db03a9 0x141c112860b176a 0x1bb40ce89de83ab 0x754347869512f6)) (q (w 0x19c0ae816b1082 0x21dc2a180ff00de 0x2354283880b119a 0x24240f086d280df) (w 0x1a3c34a80ef11d6 0x46c03b85070ae6 0x1dbc03b81fd021a 0x150c08f878d00de)))))) (q (q (q (q (q (w 0x223446688770192 0xc46a880b1182 0x1194544874680df 0x7403788268193) (w 0x7600188b710b2 0x1be406834d0fe5 0x16ec0188a5710d1 0x17ea018c48f0b8a)) (q (w 0x174441140ef86aa 0x46e047816681ff 0x4ec2ee88e101fd 0x201c3178888823f) (w 0x15fc2a7856b0ad2 0xb1407f415d8276 0x5740ff816b85fa 0x5aa0aec13b0bba))) (q (q (w 0x2f4c008416b8bba 0x14bc389847d0d1a 0x222445e893f0fd2 0x4ec2ee85750ae2) (w 0x87411388070bbe 0x1bd40ae88c502d6 0xd042fc87250e22 0x47e09d857f023e)) (q (w 0x20f408f830501fd 0x169453e411f919a 0x5040a4868c82bb 0x1eac0a382fa82d7) (w 0x361c2fc850f0682 0x23120cec5dd0afe 0x15d42b488070e9e 0x5ac59484b483ab)))) (q (q (q (w 0x2d0c5d684bb09da 0x11dc2ee87e50eb6 0x8fc42288c482d7 0xc041d381ff0a9a) (w 0x201c0a380770972 0xd04181858b0f56 0x17e40ce84fd0a1e 0x197c37989091b0e)) (q (w 0x7542ef87190e1e 0x22f423b816b1112 0x23342e785cd1132 0xb1445385dd0afe) (w 0x47c07f876b1166 0x233441e88a711a2 0x11bc2d68ac281ff 0x9a208fc25d0822))) (q (q (w 0x174114416b857e 0x21320cec5590aae 0xfa20eec84b0006 0x18f43588155165a) (w 0xd8a0f0c7190e2e 0x235c42141fd8542 0xc02104c85b0f62 0xa440d405d80ba)) (q (w 0x5c1ea42259032 0x135429042618896 0x1222132c4b1096a 0x18f407c8157004a) (w 0x96374892f0de2 0xbc60a4814106ed 0x8e0aa802302a1 0x32e217cc34d1681))))) (q (q (q (q (w 0x177417e82cb0e16 0x154217fc13b060e 0x30340aa803f0082 0x10614282ea807f) (w 0xcce41a80291065 0x29ea1aec5cf03b9 0x11944d34363865a 0xdae28888d886cf)) (q (w 0xdc6079851502a1 0xdd601480031125 0xed60e981d70ab9 0x20a43aa86010f29) (w 0xc11243b9901e 0x175435f42259036 0x74c00a87d2879b 0x10ac52043d783ae))) (q (q (w 0xf7e137844687b7 0x14ea1f8c34d0bf1 0x12d21f9c1d703a2 0x177409d89c716f6) (w 0xf8a1fec4bd08ee 0x2652200cb650756 0xf52203c1d703a2 0x174c35f44098896)) (q (w 0x75c0e88a2c8837 0x10be5668c9e83af 0x87a1aac3550bf1 0x3e43054435828e) (w 0x322c0ab444581d6 0x11c41fd448982aa 0x16fc21882508933 0x4bc4c5837c84a3)))) (q (q (q (w 0x16e425e84b317d2 0x4dc36f449d8b8a 0x23436f449f825a 0x3a430144a18102) (w 0x13566518afa8947 0x31b203fc07f0a2d 0x17a416e44e181f6 0xf240ae44e58b86)) (q (w 0x5fe28d817e82bb 0x1446282845f1425 0x194106861b02a9 0x4fc0a286da8a27) (w 0x14bc638880c8a2b 0x148644781af0aea 0x148440681ef0db5 0x56a0f7c88f0aea))) (q (q (w 0x287c10e8269063a 0x17640a08b35059a 0x14fe0f68c148a43 0x16062ba8571901a) (w 0x8e456745a1911e 0xe4c3ad8b3d09e6 0x227c2ef85a10976 0x2a1444f45a391aa)) (q (w 0xdb410589148ba7 0xd2c194832f0a06 0x232c0d787b10f1e 0x7040e188430412) (w 0x13f43a489c70f8e 0x149c21e846508c2 0x1a5c37986ed0a5a 0x168c38c870f0e2e))))))) (q (q (q (q (q (q (w 0x21ec46887ef02c6 0xdc61d848f09be 0x223c23b84bd0922 0x235444f85d310b6) (w 0x133c01542099172 0xe9c2da84b108aa 0xfac1f382a708ba 0x1c5c32f86b10486)) (q (w 0x76440685a30e32 0x14dc1bf8bb3091e 0x12f424880371876 0x227c2e9888f08ee) (w 0x1d2221ec20900c2 0xdfc21e8093081a 0x12f4248848f09be 0x227c2e9888f08ee))) (q (q (w 0x82610480611172 0x12d4267844f1a91 0x6bc2ec840d8f8e 0x123c01b8c3b0412) (w 0x23543f784bd0922 0x8262e9889f08ee 0x10362ec84770819 0x172c268815d1a91)) (q (w 0x7bc2ec840d01ba 0xdc23b87ef035e 0x3a441441ef8a6a 0x203435c81ed13b6) (w 0x1dc03284610a06 0x554011852d0a4e 0x1c6438b863d0dda 0x21ec46885a31852)))) (q (q (q (w 0x123c0f784df111e 0x1ec408388d50ba6 0x11dc24880370a2a 0x10e41048771113e) (w 0x123c2768d491172 0x10f644f84770922 0x16d403b82c11019 0x12c41d3845107ce)) (q (w 0x14b4293845d09fa 0x1d2426f84ed1a92 0x12c2267c37f163a 0x133a281c45108aa) (w 0x168c38b86b10dda 0x14dc1048771111e 0x10f446a85d303de 0x227c23b8491091e))) (q (q (w 0x1dc34541ef9172 0x1b406a89da887b 0x35463244cf80ca 0x1b422f84610992) (w 0xf8c01586db00ca 0xe9c1e483cf07ce 0x21ec46885d90972 0x16d2015c03706fe)) (q (w 0x1bcc15382e71846 0x1c3c3fc897302aa 0x210c42d85a3064a 0x12e42db85dd0be6) (w 0xfac1f3845d074e 0x232c245853706fe 0x7bc45c83990056 0x174c44782090ee2))))) (q (q (q (q (w 0x18ec46a889f08ee 0xac03b85708057 0x174c44782090ee2 0x1c5c2d1402b91aa) (w 0x3052015c02b05cf 0x179e2f485cb05ae 0x11342da8ac316a1 0x178c2f08d4908aa)) (q (w 0x11dc3f785e70be6 0x122c29b853511aa 0xac0f784a5113e 0x174c4478b1d0e92) (w 0xdfc45c82090ee2 0x3962e180e48057 0x1c5c35885810055 0x23542e9888f0b46))) (q (q (w 0x19402281548057 0x16d4150897883df 0x14b427e845d0972 0x168c38b86ed0a4e) (w 0x81c153884302b6 0x76411f894d03fe 0x1dc2e384df08ee 0x2e5c465853f101a)) (q (w 0x16842c585390b72 0x235445c802b161e 0x1dc42e9888f113e 0x1c542d1402b8412) (w 0xb9a015c02b0cc2 0x41c03b81550c76 0x1dc42e9888f0056 0xae46a85710412)))) (q (q (q (w 0x82627a84ef0021 0xae46a802b1879 0x22b2173c5751299 0x235444f802b0006) (w 0x1296212838a8057 0x12d229bc51b1a91 0xef4008453f825e 0x4bc38645719652)) (q (w 0x2bf424745818272 0x168e2398b548b43 0x174e23289f51a79 0x17ea2f3c1070c09) (w 0x5d45cf45e98fa2 0x103406e85ca8c03 0x11dc247849109a2 0x57206ec52f0bb2))) (q (q (w 0x16345cb415d8bb2 0x2e7c268cd49081b 0x350438680dd02ba 0x15d429787f118e2) (w 0x180e3dc881704ea 0x180c3ad823912e1 0xf84492423990ea 0x1664287835b0772)) (q (w 0x1e5440781ff1052 0x4fc0a08a5d0aae 0xee629785d90956 0x180e1ad81111281) (w 0xb342908a390601 0x180c407821d166a 0x180e2ec87b90342 0x146c0bd80e509b9)))))) (q (q (q (q (q (w 0x39623b848b1a92 0x574301879518f2 0x14bc6388d410e1a 0x204226ec4bd0eaa) (w 0x14ac37389091296 0x15a42b784dd07c2 0x32ac290880f0772 0x1fc46388d410e1a)) (q (w 0x9d429788170aea 0x12f43dc84bb10fa 0x3943ca850f0472 0x5742b4856f18f2) (w 0x31c46a0870d0772 0x14bc40b85750fe2 0x12f425d887d04ea 0x8e640e88290472))) (q (q (w 0x3921dcc00d01b9 0x238c3ca40e5827e 0x14cc40e8c7901ca 0x2424414815d0a86) (w 0x148440785df0e1e 0x32ac6388d410e1a 0xf8611c87b90a5e 0xf8406e8d4918f1)) (q (w 0x1c340ae85430a66 0x1ee42978c711a82 0x3746a4849087c3 0x194a06ec477097a) (w 0xf8429785331222 0x1486571891489bb 0x110c445824306ae 0x197c48486b10dda)))) (q (q (q (w 0x1c6438787170a1e 0x3942ef881d0f2a 0x205c26483b900ee 0xdfc1c98d4903b2) (w 0x9ac2c785391726 0x1ee4411881309ba 0x1fc40ae852f0472 0x14cc63c40e587c2)) (q (w 0x2b8433544dd8a86 0x203c1aa86a504da 0x16641dd8241047e 0x155c21d81ff044e) (w 0x1dc1f3867514ba 0x1c3440b803b079e 0x13741bf839f0726 0x1c5c32f89090d62))) (q (q (w 0x208c2ef87190e1e 0x14bc2ec8543092e 0xf843f8882901ca 0x2cfc20e40e58472) (w 0xe7c6a4858101ba 0x12f42ec84770f72 0x57407287551502 0xeee299891081bb)) (q (w 0x271c4078c411021 0x1fc406e88210472 0x11dc25e89071052 0x81c40743e19a92) (w 0x12e44ed85dd119e 0x11dc4098b0d01ae 0x8e42ef87190cbe 0x152c2fb441d820e))))) (q (q (q (q (w 0x276c2a5c8cf09bb 0x107458680d709fa 0xe9c1d886b902aa 0x19d41f3843b08c2) (w 0x18f432f89090d62 0x177c38c870f0e2e 0x8e44118813103a 0x13241bf80dd1042)) (q (w 0xf843aa80771a92 0x20a41c988170fe2 0xbc4616880e87c3 0x14ea20ec7b9020e) (w 0x203c21e81d91222 0x11dc25c85b90bba 0x37441085330472 0x9b457181a68877))) (q (q (w 0x137411f8241119e 0xd5c586815501ae 0x10ec27e851d0f2a 0xf9c1d383b1083a) (w 0x18f432f89090d62 0x1c6438787170cca 0x12f43aa80770bbe 0x208411c88231026)) (q (w 0x205c1cf837f01ba 0xf8441487f10726 0x1c5c37685a0834f 0x11dc27e881d0bbe) (w 0x1074258426d8472 0x199435883e7074e 0x8e42ef87190e2e 0x9b420ec07706fe)))) (q (q (q (w 0x205c1cf80dd1042 0x9b60d387f10726 0x2b0c22682610961 0x140c2dc853b0ca6) (w 0x1d542c083bb063e 0xf8420c81a704da 0xe641cf80dd08ee 0x92455c41a78726)) (q (w 0x244429d85b50496 0x140c5f5844b0e1a 0x12c424e81a70a66 0x9261cf8581097a) (w 0x25c42f088bf0be5 0xbfc62b424b8472 0x11dc2ee83fd17ea 0xd34125426d897a))) (q (q (w 0x9b44078d491052 0x204406e8393034e 0x2b620d3c5331222 0x16d4408824b854e) (w 0x203c3ca835b1222 0x177427e851d089a 0x69c18f85030492 0x11dc25e85811052)) (q (w 0x28620d3c39f0a66 0x1e541a98ad91222 0x147422a844d1052 0x177425c424989fa) (w 0xfc4407426d828e 0x17dc287879504da 0x11b42da859908a2 0x20a458e87350582)))))))) (q (q (q (q (q (w 0x1c3c38b89090d62 0xdfc23b881d0bbe 0xe4c40b87550492 0x92611c8533034e) (w 0xbfe036806513b5 0x12ba1ddc27d0a59 0x28ba1f0c477097a 0x9c0ab443b873e)) (q (w 0x17f2013c069018a 0x2e7a062c50f06a6 0x1c32226c51b0a3a 0x4d44c444af827e) (w 0x15be287852a89bb 0x104a047c08f16f1 0x2a421b44138822 0x15142fd40a98722))) (q (q (w 0x10d60df84348723 0x1496285845f0a49 0x1fc22a2c3cf0d45 0x9d443e8575046e) (w 0x924408423787b2 0x276c4ef42499222 0xd5c54a852084eb 0x1fe4387826f1212)) (q (w 0x143c1a98ad90bbe 0x168622f85219022 0x8dc301c8131046 0x8de2b7850f18aa) (w 0x186e287835b1479 0x11dc248839f10e9 0x16064138581097a 0x11dc25e8971091d)))) (q (q (q (w 0x14e40d388748c3b 0xc7c2dc88750b16 0x12f42c0861d08ee 0x16062ec84b2834f) (w 0x28f20d3c1a7104d 0x18be1a6861d8a1e 0x209c11c827d0a4d 0x18c640e84df09fa)) (q (w 0x2a7a257c145095d 0x18c4247417982f2 0x9243f8463188ee 0x25c44108817083a) (w 0x21d406e8393073e 0x209c0d387550b9a 0x124423b848f0c62 0xe6443a40dd88ee))) (q (q (w 0x107627789e68493 0x2a4c35c4631973e 0x331465d81b28ca7 0x6fc0a280b30576) (w 0x1a2e1a687f88cc7 0x2c3c38e83251022 0x37441382390f72 0x1a3623b826d101e)) (q (w 0xeea331c7b90cc6 0x15bc3ca866309be 0x18458e87350dda 0x1fc41f183a707d6) (w 0x177c38b86b10cea 0x1d544138239103a 0x37425d8817034e 0x359422186528cc7))))) (q (q (q (w 0x198c3bb8ab11852 0x1b41d3826d101e 0x208c40983eb07c6 0x1ac425d881708ee) (w 0x1c5c376856f0f2a 0x69c3aa82390bbe 0x194e06e881d104e 0x8e41dd84df161d)) (q (w 0x194c1bf881d104e 0x1c340f380388ca7 0x51c51182bb0146 0x65a0f3c7b9086a) (w 0x5cc0fe419789de 0x12a40d981b908b6 0x2e40df85dd095a 0x27c03080ca8577))) (q (w 0x6fc08384af02a6 0x5ae5aa816a82a7 0xf2c386809f16d2 0x6cc25c817102e6) (w 0x1ee405c82bb02a6 0x18f40d3875508ee 0x209c11c85df0e32 0x254c1bf01ba))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14295179351),(2,1491011),(3,548888),(4,51509329287318229683830175380585627652),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1026937826451980375),(16,15975150599754777567237),(17,153933305790469),(18,1589821251701121029),(19,84634842762101855451463685),(20,712789),(21,11073994836),(22,515044718053547161499015979150),(24,69823583623031897764151433),(31,886449697400285797700587429895),(32,1396149973036703791),(33,10551960982613777399815),(36,141574580417182622171313540291119479586841),(43,1035941177416278159),(44,8707894651364685815941),(46,74356280566225577106915463),(49,3800452665380647936007),(55,819747495520755752),(60,3579091736498549604381),(63,62871558931741709610090631),(69,515043811359123902082040602744),(71,7785431311701242953865),(75,2150098845719558013830939430526982),(83,32038674262801896899411984),(84,71334740861516989435453573),(90,4422080338314117699579800034803847),(98,14093884489946423107615),(99,13023761630398553096200),(100,3874373561673417419551471882084425),(110,972895731307675700),(112,3468379737509561810964),(113,5071174397523272421231499501068471),(114,571997517086077941903551528985),(119,1720444882952609847),(122,7969714099905612619909),(127,7181353014),(128,67102098400679855119319182),(129,25388475337673277540737030),(139,21103644591356310488466182758950354988),(141,7969898764532966408325),(143,1035940627727360165),(146,529895767247655541702587981960),(148,212945636025492529259076435972),(169,3122397005193418364742437459249067892117020692),(173,7932955736241568268438),(174,127008962699471),(180,7969700589106730508424),(181,515039277924207347819076526220),(188,968376736168534163),(190,75566055071195379099197599),(191,9076784491345179041942),(195,8412530502476195242009),(196,2398355975300804935697),(203,8080633258977015341196),(206,74357719596934550942761128),(211,968391029953863732),(212,67962582286406772106685809587392741382),(213,1441187617906696221),(214,14093884489946221633567),(215,1035937873914699881),(229,8412417925680925843484),(230,1261030437329993745),(231,1400689310483095607),(234,8449424003819163689033),(235,15369609379),(237,1002816059322052934992117514246),(238,117655865032768),(240,62644859323837023775130256417501683720),(241,6004316231099598000573751083728900),(243,2475675395267122368985206349940810590958190644),(247,1261048030455603207),(248,68916298890444174362026125),(251,810742502202318980),(252,1026915284316102788),(253,1026919682362613892),(254,131404458836150),(256,69823583474385069964238993),(258,65289927277984856847450232),(260,995412629462950021),(261,13208337187765825708079),(263,886453928013460628651850924038),(264,10847144907794660253702),(265,6004321182859828938078344638955526),(271,4503148070054836992469201363058833),(274,117659824758836),(276,819750800968704134),(277,1035927981531660455),(278,1035923583082487942),(279,1035927981732978822),(281,1860056469454905366),(283,58490392978300303592075535618043969567),(284,7933059317379904643124),(285,4685936917165254303791),(291,15089733919008555704326),(292,959379433793683577),(293,797206959341707326),(295,55617081744409742328144007),(296,124808328683708),(301,32038784983802034472189980),(304,8486484173537817460935),(306,74356907868126719641895062),(307,17614238568162113323670618696392425476),(308,102266259734690),(310,8191322758108935544991),(312,8195039304452594787686918367092765),(313,1035937873579024448),(314,479138676269290048863062506744817391812612),(316,932340241695645832),(317,117110337872029),(318,23690420328),(323,1396146124343336982),(324,13909313446075121041416),(326,8486403077402872586264),(329,1026900988382969977),(331,1026930677478531177),(337,72241213829253783685759111),(349,5010304883071564054464886731939985),(353,1585320401255981085),(361,1072087508490764745174706987016),(365,8375677594009993519254),(371,89464975092337560468619289),(372,2398355982998929981462),(375,14094443002825301549118),(376,7932987261437885997188),(379,855785096552431766),(380,571992890830938134),(383,14647043593583743614985),(392,1720444882952626235),(397,67102098387169056237207694),(399,9076770979996205965462),(400,1108009767241474203),(401,5645361291824506896504),(408,1860056471401144375),(409,117661972742198),(410,103915527094429),(417,14905446628856175190060),(418,2150098845719631791801134055735300),(420,122113314174702019078856733),(423,1441221704109482013),(426,1720444884026351671),(427,1720444882952609823),(430,14362288192),(433,4685909879623765975069),(435,31435650401709160040374280),(437,12618144960200965808201),(440,31133049917337438513209366),(441,14563614787),(442,8120959063),(443,887298196832829572),(444,896305396087570564),(445,950348591616016516),(446,124804368744580),(449,1589840494832894014),(450,4685968442362645954608),(452,121509860581496),(453,11953940565911115702276),(456,14094960859603549274190),(464,954875284611965060),(465,1026932878649892996),(466,1026937276964839556),(471,423386198627786759),(473,572014334193623119),(474,135255433986211),(475,12027664488512367419398),(476,571997517233665424539738456211),(477,544992736026787920),(486,1026900988382969909),(488,1589822351347335190),(489,963883583378350214),(490,1035941177416278150),(491,1108012516289085603),(493,12101532537847171063878),(495,4259615213975922570278424086425014244458504238),(496,9076798001594171441305),(502,954878033323925636),(504,1720444884026400823),(505,15839568035),(507,8412471989218493407262),(508,534855084371945943980223701127),(510,69521167687169556727668870),(512,108210962388052655999623236),(514,125906363785385),(515,125908377215139),(516,1035942826683719814),(518,127008962617540),(519,15053020595190753755202),(521,14966956190),(522,12130544221903226470881691335905116169),(523,932334193106534532),(525,1026900988382969941),(526,75566055066688480936714397),(527,15237582618668124790857),(528,65894242622850078675615876),(534,126034501605920164077404172),(535,2576128492272046993798201755557932),(538,549710363957796167558068674705),(541,1031443076353794181),(542,732891939128613175295111102489),(544,120960709206085),(545,106397573658627413702680644),(546,14942245541958624911366),(547,519972560299795235629690440237428496515116),(548,13209454081026391023695),(550,8228216242956611608628),(556,609136323133350497794323972231),(563,17614157431096058850378155918396276740),(565,71939277553794800009076881),(577,981902380739747986),(580,5679282683805473255364071801290758),(588,7564070402610823307400),(590,8449631224934608576665),(591,7896030706402270937174),(592,7895967656007152246870),(593,118779396986059571631013892),(594,11953940565911451246596),(596,302206469148848366372262168791535141158932),(600,999917878962077846),(603,972894631594893445),(609,7859249834636969451655),(614,129757137567931),(615,14647376863807211249673),(616,8523427206229543993549),(618,13209309965838314905647),(620,108313439338637),(621,118211795460249),(622,7969961824274001109137),(624,3468379745757778141209),(626,16845832373),(637,75566571571018395018559644),(641,1076479072627450006),(646,1585320400517718047),(648,3579060206902843064342),(649,3800358072195213344775),(650,968361341193584766),(651,62870046294216368882516103),(652,2555846082063747991168796903096350),(656,245024408131942815998943016857066084401183),(658,12987079838376689000521),(660,12986944728738600427537),(664,15436906723),(667,69219231389185426411004063),(671,74356907868128918665109651),(674,8523368657784918950023),(677,63476640706440619675851502282241908741),(685,130857387475110),(687,1031423831812808851),(688,30527775260712291088408584),(695,1585336894332993567),(696,8043748802220925706402),(699,113949781466451338357882935),(701,1720444884026400827),(704,8523395679932775022742),(705,2251609936497483573855380341899308),(706,119687567144357779625852969),(707,1035941177416278183),(708,200118431940652),(714,1031437028099858577),(720,2007239951416875548663341304773553654902194207),(721,7563953288127307718796),(726,131407076245678),(745,3579082721599223398417),(755,45640786973547689859555336),(756,572008833883758614),(767,1751936540138848260),(768,62267206792470830632886324),(769,29910206070793196059884690697162752031),(770,31435023117832309941911560),(771,3449113),(772,1751958533056086060),(773,1823994134176776196),(774,3318039),(775,1842008532686258180),(776,945855437886111891),(777,1878051627853185044),(778,29319587378408007435190284),(779,1445725303736819750),(780,3547445),(781,572010485164466207),(782,572010485164523551),(784,119860794826872),(785,3547409),(786,8117351107838478622865),(787,3252501),(788,207993875794555023565875363844),(789,292766964819157014),(790,66525352976425),(791,4685909894467978453023),(792,41542878090636564641157243721282199604),(795,118211795820637),(797,3514649),(798,3547417),(800,3350811),(802,3416349),(804,3547421),(805,4462662491399397460933783316930568),(806,3468280650071825137689),(807,3547423),(809,549710365064636821530904789012),(811,3252519),(813,3350823),(815,3547433),(816,3481897),(818,3547447),(819,1769972931565568044),(820,14352044320389790793794),(821,1783483730447679532),(822,14499618272979467206722),(823,1819512527466643500),(824,1842030525603495980),(826,99135754491495030840434713),(827,1176501089039917271056484411686916),(828,11252991316006586122306),(830,2213847999418284015624),(831,3449141),(832,31435650392705809278074888),(833,8117414157133750182035),(834,9076766473643772076103),(836,238048428613670),(837,4686017987456105152567),(838,2475682201247112624802167473673631070384283700),(843,3547457),(846,3252549),(847,3318085),(851,3318087),(854,3449161),(855,2287643984011888607240),(856,3514697),(858,262471399174598936929398964252),(859,14942340130748496445506),(860,14610298737421724516418),(861,3318109),(862,756685010740740136),(864,954843394345042004),(867,19647332181198187853430801),(868,120960709206169),(870,1035953266741813344),(875,80273342496832),(876,125908847075529),(878,2150165702038314504837535380291612),(879,963850593599782998),(881,131407009300644),(886,3514721),(887,684627416702812184),(889,3383655),(890,3449191),(891,3481959),(897,1261055727171215367),(898,80273342496864),(902,810728206269186100),(905,125909249663177),(912,1040453574143418569),(917,725163654659670032),(918,53199193144132843315757192),(919,15504023716),(920,119860593524856),(925,981901280825409620),(936,824242854582845560),(965,11363487112520337170452),(974,711649014467035166),(982,100617461932185),(985,135802035544228),(989,1585320401322975249),(990,122113314269300151913250857),(993,1396149423549374502),(994,1040455772025577638),(995,69823657410009289765077124),(996,1697926882869567510),(997,9076798001593970114583),(999,1071983720276877513),(1003,116010826244260),(1005,1031445275242807497),(1009,138003474981060),(1012,1040449724912705683),(1020,544992733879058492),(1028,9076820505846399418518),(1034,15302557817),(1042,38387453493357689371549721),(1047,100059920719903),(1059,100617462030469),(1081,274853518764904977228000968708),(1082,15302295673),(1084,80273342496888),(1093,106397573658627413568462856),(1108,75866884406895354982973590),(1114,9076838540037124972679),(1123,38387195238940657437827097),(1127,10920940888539839766533),(1131,1441187618913443871),(1133,75566571548449810017656885),(1134,995412629463040040),(1135,3579091739243838603272),(1136,9076653869361651949718),(1138,3468379737509561810952),(1139,3579060201952221798408),(1140,12618009843414641926169),(1141,3383639),(1142,180875971715142),(1143,3383607),(1144,1400689309610598431),(1145,279253415144636436),(1146,4685855830930679390233),(1148,130857387319462),(1150,127005673848919),(1151,812155164550547053439955288072),(1153,188574767759422),(1154,138003475005653),(1156,3383679),(1157,689133764974657566),(1159,69824827285535),(1161,130306355789908),(1162,262470492037476332793191841836),(1163,977365239832674376),(1164,977347095474798616),(1167,1441187618913329169),(1169,3137889),(1170,4685968444013859700798),(1173,64987179143083960426365063),(1174,31133566520765789206003734),(1176,15369781444),(1177,1441221704109490207),(1179,436900847076171846),(1180,2892097),(1181,176478126587984),(1182,29319919473864323361112112),(1188,125908578640073),(1189,1720444882952658999),(1192,176475777458214),(1193,67101249760377172994998414),(1195,7932928714643804070023),(1196,103366442524819),(1197,7933005284632488460420),(1198,118761551708317),(1200,105015844151461),(1201,3416373),(1202,990909030104408265),(1204,1035953272043544681),(1208,995412629463138356),(1209,544992733879042096),(1210,950360688727212182),(1212,131407076188334),(1213,227055460081686),(1215,968358042658701342),(1216,7932928714643804045462),(1217,63477573991950504935607605853692813374),(1219,571992890830938150),(1222,1396185707835744294),(1223,226503757905980),(1224,2629929),(1225,4340906125595579059362017093755016),(1226,1031448573777617060),(1227,9076816018191838306482),(1228,972890232944361608),(1229,972894631259349128),(1231,3137879),(1232,1441221704109391903),(1233,31435650401713008532815880),(1234,8412688192243150422148),(1235,31435650401713008532832264),(1236,1540300897656692758),(1237,572008833883758630),(1238,103915996954786),(1239,117112082825405),(1240,3449129),(1241,101167352160420),(1242,1540300898059345990),(1243,120410952949917),(1244,125909249663172),(1245,1441221704109449264),(1246,1108009767241474195),(1247,194072325898302),(1248,572010484359217183),(1249,572010484359241759),(1251,999917329071923353),(1253,4685909894468985085983),(1254,968373436022988947),(1255,11843278096073809510436),(1256,572008834085085222),(1257,1108009767845642418),(1258,194068164886588),(1259,3579091739246523301948),(1260,101167217746067),(1261,1787965337157812228),(1263,8032705751221024315005589015511069),(1265,130857722060849),(1266,846777897297813668),(1268,15369781412),(1269,101167217918125),(1270,71333560125763489279221905),(1271,1860056469454905382),(1272,8117414157133615865989),(1273,756683907134595081),(1275,3579082725447514095624),(1276,3837386676580274069545),(1277,31433842382078812268691473),(1278,1026939476592099475),(1279,3579051193653321211926),(1280,14508622639546173006970888),(1281,1585320401457291293),(1282,1261038134985170951),(1283,33551602663459632861003820),(1284,1031448573777313925),(1285,1261048030589820950),(1287,89464237222577360865640473),(1290,7674624745369370738828),(1291,1031445275444158597),(1292,130857723101233),(1296,959367336615452819),(1298,314470321470415540720478142508),(1300,8117553784115428581533),(1301,1031424932129742981),(1303,118761685950660),(1304,1720444882482896927),(1305,163279154610184),(1306,7674633752569565028488),(1307,4685968447862754230310),(1309,12819210398),(1310,572010485298987070),(1311,968374535333118072),(1313,1071983720276615343),(1314,59847953106111429574983815),(1317,8523224525002509770911),(1318,1612398074985766950),(1322,1035937873579024425),(1323,1108012517093875847),(1324,1022420481855627428),(1325,124806919266468),(1326,1040457422433992870),(1327,99135754568056224505733137),(1330,648584321401495593),(1331,1040432131384615062),(1332,9076626847213997645974),(1333,15369535652),(1334,8523251547150365376687),(1335,8523251547150365401238),(1336,9076816013242291151026),(1338,8117414159882596360325),(1339,1585336894333091927),(1340,8707854090377985540253),(1341,572010483352567839),(1344,118211795779737),(1346,125908511531209),(1347,119996218156275477900419097),(1350,3394583752915957219336),(1351,3579051193653321211912),(1352,75564874335441879613825181),(1353,14647012062339038109700),(1354,1720444883154198590),(1355,1261030437598470149),(1356,1585320401255964703),(1357,6004048852978029629298392831410212),(1358,125908377215129),(1360,968373436358566035),(1361,572008834085142588),(1362,12101951378659562012680),(1363,6004063715513162776193889242218504),(1364,68916889267328125742186696),(1365,4464580466589988847624),(1366,572010485097603134),(1367,1396149973036507155),(1368,1585336894333083677),(1369,1585336894333083733),(1370,1261054626988498963),(1371,68916815471344631917691080),(1373,6789122479188201316487),(1374,1396185707835744278),(1375,968361341193584760),(1376,14093884489946423025695),(1377,130855843766437),(1378,15301804085),(1379,1004420928095117432),(1380,14942159953224739758086),(1382,122408425186410819356295234),(1384,4685909891719199383577),(1385,119688342092277903713206338),(1386,1396185707164459033),(1387,14130629332913430413334),(1388,572008834085142576),(1389,564567156693471051244406833309),(1390,118761551274131),(1391,7969961827575153287318),(1392,210015244132399),(1393,1720444882952527919),(1394,846776247023599768),(1396,1585320401323089951),(1397,262470492148165809933201719312),(1398,3579091739246523285552),(1399,1040449725718405270),(1400,4685909895569302102071),(1401,131404324577447),(1402,15089914069593136472110),(1404,1612345848115683335),(1407,544992731194359816),(1410,120960709206217),(1412,1720444882952659003),(1413,1071986467176579217),(1414,544975689837912084),(1415,120960709206212),(1416,108312969494662),(1419,1720568580225638479),(1420,207993875794555024665588318212),(1421,1261048030589820948),(1422,99135754568056224505602065),(1423,3088713),(1424,4685896368825488072733),(1425,74356870862035935812698271),(1426,1720444883154100286),(1427,1040449725315408017),(1429,7010609527555859144861),(1431,194065480204296),(1432,14905446628855839596585),(1434,127008761110703),(1435,981902380337037398),(1436,125358687854678),(1437,31434469665959508711882760),(1438,120411020501188),(1440,292768064666525718),(1441,118211795820677),(1442,1860043277261791305),(1443,972891882211819653),(1444,4685864843627626627097),(1445,13023869716791220813832),(1446,314468205850118613582657953800),(1448,837766849014022289),(1449,8117490733720645378193),(1450,7674633752569565028492),(1451,53198639737299335484866695),(1452,4685968444011913281567),(1455,7969880750134456926341),(1457,421967749342159459622661945971799740268548),(1459,8523251547150365376678),(1460,7674638256168252850309),(1464,1585320401457192977),(1465,7969898764533436194949),(1466,40878426359450087458638502489129951382),(1467,74356907728502485467472007),(1470,4990042280206309504225034221305990),(1471,1035937876733272169),(1472,995348850271772694),(1473,1031432079156879529),(1474,1585320400853270605),(1476,120960977641668),(1478,125909249466541),(1479,11843246591219194896409),(1480,1585320400987488287),(1481,129757876101284),(1482,6789122479188201316485),(1483,129757876101316),(1485,9076770979996407218326),(1486,12618036868861838041110),(1487,981897982156111924),(1488,977398225181523992),(1489,423386195406520339),(1490,33249297426092078395867158),(1491,1031441426146336915),(1493,9224480049372071608498),(1494,118211795853513),(1495,887312493034512518),(1497,118761551708365),(1501,564565947324812474809859645590),(1504,990910679573143685),(1509,103908144218140),(1510,1108012517094187174),(1513,1108012517094449353),(1514,1031427680908943513),(1515,1441187619047546897),(1517,65289410679057909309161607),(1520,1031441426750709913),(1521,1126029663510429853),(1523,3468379728164115685401),(1525,8191327264457945718919),(1526,8191327264457945768071),(1527,1441187618577842207),(1528,74357461301979076927676551),(1529,69219342056134121580953732),(1531,1261048029516054545),(1532,4685936917165254303785),(1536,11806335077677747380245),(1537,74357129229057803783684231),(1538,120960776315027),(1539,13208413748962578186278),(1541,1002816059063748984961352482820),(1543,779215655408902277),(1544,62870046285209169761992837),(1545,7563957791726800871560),(1547,1261037035473543173),(1548,1860056470931382303),(1551,1585336894333091871),(1552,123314344747336099095494722),(1554,89464348038143194538647559),(1556,544992731194376212),(1557,1040457422434017446),(1559,995412079304810661),(1564,1540282755445891091),(1565,968358042658701438),(1568,38387859353261304466300969),(1570,7969961814928219381907),(1571,40877614983828106289944744062851145801),(1572,117658348167263),(1574,1867872),(1576,124809335447748),(1578,193520556818509),(1580,252559716987521837668862312452),(1582,10551960982613777358867),(1585,125354527105048),(1587,1860180168674123855),(1588,9076622342514455814294),(1592,1040455773166313607),(1594,1648378493358686257),(1595,990909029500002437),(1597,257513593465923043311625748505),(1598,67103020796430335752716433),(1599,1108016365720846471),(1600,1261038133911388179),(1603,1720444883556900943),(1604,1396172513494884393),(1607,262474118076930293647676858374),(1608,13909417045358889328681),(1609,119688342114800850189107244),(1613,1876131),(1615,14905541226988472623148),(1616,1589827299619561545),(1619,990879889488969789),(1620,1265568126448885833),(1623,981897982156013608),(1626,14905446628856040955950),(1631,1031427681043259561),(1632,860288145685758111),(1640,8523220020303169265814),(1642,15089819494548301324294),(1643,8523224517304988532871),(1645,824246153117728888),(1646,702645112807268373),(1647,5829873772402676318229),(1650,4685909891719199383574),(1651,101167217803421),(1652,995412079304810628),(1655,1107986675685302422),(1656,572010485164728342),(1657,4685909894469454848025),(1658,15301804117),(1660,125907840344228),(1661,125909249466537),(1663,936859236565573641),(1664,125356540370998),(1665,74357461319977529968476322),(1666,69822218365786218780942486),(1667,99135754568056224639754248),(1669,1950128462002315286),(1673,127007486189734),(1675,1031448572972146821),(1677,696384),(1683,129757070459037),(1685,314467903397401870129397424169),(1687,74357461319977530706722978),(1688,9261373537516403392674),(1689,549700692145365843807275499662),(1690,433311053604868139712348897324),(1691,512560070679870683213390626860),(1692,2576128490155799620174094575067180),(1694,1261048029516038161),(1695,1130507972356915350),(1697,14905446628856040898589),(1699,11807303351597028188180),(1700,1031444175731146949),(1701,125354929758238),(1704,137454994292924),(1706,900799098364567561),(1707,28412155085388391460806675),(1708,15302557780),(1710,125355600846888),(1714,1585320400316342301),(1715,1441221704109383721),(1718,4219253766397522424581977686638737),(1722,990909030104375429),(1723,4464440864348798681129),(1726,115464222261413094382616623),(1733,62871669679760696973426833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2697948 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54e0df81530365 0x2dc13480a3032d 0x5d420e85e502a6 0x1ee40df84a9173e) (w 0x18f40d3875508ee 0x209c11c85df0e32 0x194c232873508ba 0x37425d8817103a)) (q (w 0x8746078d0482a7 0x2e438683d5083b 0x35f2254c7b90166 0x148c1978d43193e) (w 0x33404e8191031e 0x203c13688110952 0x276c54980d501b6 0xf4030806d0582))) (q (q (w 0x1ae435b87f1020e 0x2ac45868c2902ae 0x208c40981530eee 0x1a5c0d3875508ee) (w 0x242438c86490c7a 0x177c38b86ed0e1e 0x118422e88270472 0x194c232873508be)) (q (w 0x37425d8817103a 0x54c290879482a7 0x204c329846108be 0x8e425d88171046) (w 0x54e06e8827103a 0x143c2b78c550b41 0x1c5c37688231026 0x1f242ef418f8bbe)))) (q (q (q (w 0x9b440788110323 0x41c255818f0f2a 0x207425d881708ee 0x12a606e88270472) (w 0x6e40da80b90c01 0x28c65387f8836b 0x79c21a88110916 0x6d41a08aaf101e)) (q (w 0x282c3f886650f72 0x204c314877700c2 0x8c0aa8065090a 0x12ec40b8bf70e6a) (w 0x177c38c863d0952 0x1d5406e88270472 0x30420f3c153034e 0x68c386845d015e))) (q (q (w 0x1e5428782370ade 0x1c5c376864f03ce 0x36406a877700c2 0x19424288130c52) (w 0x2fdc39a802302aa 0x1c6431e84bb102e 0x209c11c881d0bbe 0x54c0d3875501ba)) (q (w 0x143c1a98c5c81b3 0x3640df87951022 0x121440987770c52 0x55403280230c9e) (w 0x1c6431e8bf70e6a 0x8e440e81530bbe 0x37425d8817104e 0x277a06cc1a70eaa))))) (q (q (q (q (w 0x35944ed81e795a6 0x55403280d901ce 0x1d5441188130046 0x18f425d8817034e) (w 0x177c38b86ed0e32 0x209c11c881d02a6 0x25c458740d981ba 0x129460388210792)) (q (w 0xfa41f3826d06fe 0x2a4c0f78047101e 0x2b4c3ca869d13b6 0x121441188130a1e) (w 0x1bcc38c863d08ee 0x53c44580d70e1e 0x1bb40d3875501b2 0x54c2ef87170d62))) (q (q (w 0x205c4138239103a 0x2c3a256c0dd0976 0x137c4ed8047154a 0x208c409852713be) (w 0x207411c84bb102e 0x3c425680dd104e 0x1d5406c814f01ae 0x1c5c35886ed034e)) (q (w 0x209c11c81530bbe 0xfa40238488895b 0x1ae2257c465163a 0x6d422f8341152a) (w 0x1e541f48627037e 0x40878047020a 0x35c0a788231026 0xaec31841058eee)))) (q (q (q (w 0x177440781110f2a 0x11741d384b90b6e 0x41424483eb07ce 0x12b43bb84af0e6a) (w 0x12a406c814f1116 0x18f448486b10dda 0x177c38c870f0e2e 0x11dc242881302a6)) (q (w 0x12ec40b81a70eaa 0x374413881d0472 0x209c1248b0e81b3 0x41606c877709ea) (w 0x11c1f385cd0715 0x1a744ed806502aa 0x41407380f103ce 0x1c5c31e86b10dda))) (q (q (w 0x208c40985df0e32 0x205c0d38755090a 0x209c40e82390976 0x41606c842301ba) (w 0x8e40d38aff0ea9 0x2b4c17f8153904e 0x69c3aa88231026 0x37440e84bb102e)) (q (w 0x9f20dac0d90846 0x79a124c8270472 0x1c5c08486ed05fe 0x204c3ca85df1852) (w 0x8e425d88171046 0x54c06c8423104e 0x69c3aa80dd103a 0x9244ef42bb820a)))))) (q (q (q (q (q (w 0x208c40981b505fe 0x20740a984bb102e 0x4140d3875501ba 0x204c12481e6836b) (w 0x108c25d88171046 0xe2e06e881d01b2 0x209c11c820f1041 0x107438643eb874e)) (q (w 0x203c13683eb079e 0x1c3c083810b0de6 0xe2c32b85df1852 0x19415d81b501aa) (w 0x1ee458687f102a6 0x205c0d3875508ee 0x37441382390976 0x39443a4105820a))) (q (q (w 0x39641381a70eaa 0x205c3ca827d046d 0x209c40e82390976 0x11cc28b415381ba) (w 0xf540288153037e 0x104406e84bb01ca 0x3640828777014a 0x11cc0b580ce81cb)) (q (w 0x51405981b302e6 0x1a340df80a50f72 0x364082877709ea 0x63c3ca40d981ca) (w 0x207411c84bb102e 0x36606c80dd104e 0x137c35884411639 0x11942ef83bb0e2e)))) (q (q (q (w 0x69c3aa80d90e6a 0x207411c84bb102e 0x180a06cc0dd104e 0x13f4124856f18aa) (w 0x2074413823901b2 0x39606e84bb102e 0x2a542fe828f07bd 0xd3434589ef06da)) (q (w 0x208c409880f1022 0x242438c869709fa 0x108c41385df0e1e 0x1b7435b8270820b) (w 0x242454a8ad90ff2 0x1b720a9c5df0e1e 0x14e20b5c6b71a86 0x21d46a4854105b6))) (q (q (w 0xdbc59887f10b22 0x1c6434b86b702d6 0x2c24082851d0a36 0xd042ef870f1212) (w 0x108c22f815306a2 0x129c0728795089a 0x36427e84bb102e 0x374413881d0472)) (q (w 0x20444098823090a 0x54e5aa8624820b 0x2ac43bb81bf014a 0x1cd408284df0f72) (w 0x113427e824916e2 0x117406c80e50f2a 0x37425d8817103a 0x92427e881d0a4e))))) (q (q (q (q (w 0x13f4124852b01b2 0x2c3a06cc81d01b2 0x117c28640dd873e 0x4161a68bd681cb) (w 0x128a0b5cba1091d 0x11c403f418f81ee 0x69e2ba85de80ff 0x6ce30486ff0b11)) (q (w 0x2861cd80a1086d 0xab4084810f0689 0x1a5c31e836f02aa 0x15d40d387f90e32) (w 0x42408789da836b 0x176c1e388b4846f 0xb7417a86108473 0xa841804249858a))) (q (q (w 0x9c62ed82231486 0x9f600d871307a5 0x4c29787c508a2 0xb7215dc48108fe) (w 0xb6e162831505e6 0x10cc1d08bd30035 0x29bc16c853d0a76 0x3429785db01c6)) (q (w 0x37c23f847b0b82 0xaec2ac400d8902 0x14bc2ed800d05b6 0x11440a0827c801b) (w 0x4c3e285590602 0x342e5831d0bca 0x9242ed852f058a 0x342e583210632)))) (q (q (q (w 0x36162852f0bb6 0x14bc1118b8d04d1 0xb82009c00d0032 0x37e0f9853b04fe) (w 0x6400680131a06 0x36162852f0bb6 0xb84134848314e1 0x14ec1e9858f0832)) (q (w 0x4e00581f51a2e 0x34c46a88ce90a71 0x16c13889ad0b16 0x8e411387c50ab2) (w 0x14bc5c682c50bb6 0x1b0401486de81c7 0x1f12071c00d01c6 0x88c52185ab07a6))) (q (q (w 0x7d468b82e1135a 0xb1429780e30016 0x89c009837881c7 0x15642ab8a4303a6) (w 0x34162852f0bb6 0xb1429780de8027 0x8e62d7853881bf 0x4c07181d10dc5)) (q (w 0x101c1eb40138a5e 0x35244dc801681c7 0xc0418e85cb08f2 0xb142aa83d300b6) (w 0x14bc59a8b8d04d2 0x16942ed801301c6 0x14f450483768493 0x9c4588823884e3))))))) (q (q (q (q (q (q (w 0x14bc124855d044e 0x176c00980e3001a 0xde40fa82708493 0x14bc2ac8557044e) (w 0x176c00980e3001a 0x9241c9823881c7 0x4e297801301c6 0xde429c85af0aad)) (q (w 0x3413881f51622 0x69a071c5db0a5e 0x8e603b85750512 0x74c1f985af0ab1) (w 0x38e2ed852f01c6 0x74e2ed83cf1169 0xddc1ce85a50021 0x37c13489971262))) (q (q (w 0x15742ab83b50446 0x74c00682c50bb6 0x34ba124c52f0026 0x14f41ce8011132e) (w 0x176c06f837903ea 0x14bc0e9800d058a 0x3600982490792 0x3c0e881d717e5)) (q (w 0x38c12483c3001a 0x36297801303a6 0xb82009c47d13a5 0x1d8a06fc1f30672) (w 0x14e2071c7610052 0x173c41341d19a92 0x227401488aa83a7 0xbdc162830e83af)))) (q (q (q (w 0xb2c4b042498602 0x46e260811a84e3 0x9f654b870313b5 0x162c5cb8c2f0e5d) (w 0xa260988aba84ff 0x127a0dbc173036d 0xb3c0bc42bb8276 0xb3e0e189f082f3)) (q (w 0x2c8a16dc47f0a7d 0x15f40d942f38bba 0xbd62bf8a068367 0x87a180c5b71a61) (w 0xea4288421f837e 0xc562b6843c861f 0x1b1a18cc2b113f5 0x109c36e431d8562))) (q (q (w 0x1061ac80408643 0x144a1a2c31f16e9 0x1dc0da4359822a 0xfe2b1803e836b) (w 0xde641885691075 0x6721c5c38f0819 0x6762da8559052a 0xe763bf85690f11)) (q (w 0xe86418800d102d 0x228c1dac0291129 0xf5e08a8cd4878f 0x2e121efc15702aa) (w 0x335464043eb88c2 0xf7c03680650c1e 0xfce2e7884a87bf 0x67203fc0a500fd))))) (q (q (q (q (w 0x155c0fa81ed07da 0x2e5c5c9852f0bb2 0xa40018896833b 0x103619a8be287db) (w 0xf9a20ec0030ff9 0x13721f4c3e9094a 0x1bc46334427897e 0x1262219c6330c7a)) (q (w 0xac459d443d871e 0x11c61a587f8889b 0xa22240c69717ad 0x12fc5ed44838382) (w 0xb144c044898272 0x2b240858c288933 0x2a5c34b83490c16 0x127e2ef87190c7a))) (q (q (w 0x19cc57f80690565 0x350c304860b1592 0x1a5c33289bb0082 0xca419781150216) (w 0x177c34581910e32 0x140c88115093e 0x13dc587406985ca 0x127e62485268323)) (q (w 0x2d42251c07711bd 0xd4c30e44a5857e 0x5a604a8168894f 0x319a254c4810de1) (w 0x12b634786950dda 0xf4628483d115d1 0x103a257c34d06d1 0xea44d343df87be)))) (q (q (q (w 0x13fc49b44dd88be 0x1adc383839089ff 0x14460518a148a1b 0x3352112c225104d) (w 0xbfc0ab8155021e 0x144e55a840f0d72 0x144a28bc45f0a55 0x39654c83eb01ca)) (q (w 0x74c40c80d90449 0x74e29183e281b3 0x896142828b0aa5 0x144e23083810ce9) (w 0x15a06cc0d91051 0x173c448405788a6 0x14ac13785828a43 0x2b8c54a835718aa))) (q (q (w 0x24243768933018a 0x1c6438787170d2e 0x36229fc35315b2 0x81c51b45558ba2) (w 0x222c0f34559869a 0x177c38b86b10dda 0x158e2978b8c8abb 0x3c431e8a931415)) (q (w 0x15740d38b0d0e32 0xc1da455d80ee 0x13be2778a28876b 0x10da2b7c28f05e9) (w 0x21da21bc4730b22 0x27c066437386e6 0x151609c85448afb 0x160e162830505bd)))))) (q (q (q (q (q (w 0x2b4a1dbc6a7076d 0x23c456a45899526 0x16ae5d78a2e8b43 0x224a2d7c51d04d9) (w 0x15c425c45cb8b9e 0x180e62a86b48c03 0x2282304c3ed1149 0x32d43de460f86ea)) (q (w 0x30e413e461d9ace 0x297c16986b28c4f 0x147425c42d380ea 0x24ec4d046318792) (w 0x61c06c46498a1e 0x13c427c873a830f 0x16941e4855a89e3 0x194e01488ac8b4b))) (q (q (w 0xdea32bc2c905c1 0x198e0b180f500f6 0x362339c90907e1 0x4d456f45ab8b56) (w 0x2eac16b85f28d1b 0x1a662f084ed08f2 0x108234ec1050e7d 0x4440aa44218022)) (q (w 0x1a8e3e586ae8d43 0x542210c0170841 0x4540ed46a59802 0xe0c29346a79a86) (w 0x1aa62cf89248707 0x1afe394866515a9 0x1b0e09f81450dad 0x2da2362c4f71781)))) (q (q (q (w 0x27cc68346c7894a 0x146c0be46cb8e66 0x1afc560417d88fa 0x1afe2e787fc88fb) (w 0x1072367c41d0ffd 0xb7406c46d38b9e 0x2ecc4b284c485bb 0x1b6e35f880a8daf)) (q (w 0x103a36ec3bd0d19 0x4fc25843d787ae 0xfe61de83f8827f 0x1b8e5bf815d052d) (w 0x1556186827b0aa9 0x10d435e825f0d8d 0x1b1e3da8a21037e 0xda41b682251a85))) (q (q (w 0xfa42678182844b 0x5b40108c0704c6 0x6ec6a181ff045a 0x8941a083510492) (w 0x19a435b86b90d36 0x1fdc3fa8d651562 0x10e420c814d100e 0x1c3c37987190d2e)) (q (w 0x177c38b86ed0d62 0x1b2c3638775100a 0xf241e5844b08a6 0x17740a3826d074e) (w 0x14742ef87170d62 0x26a0b6c477090a 0x1af20c1c0d116d2 0x14fa0ddc9f10d06))))) (q (q (q (q (w 0x11041f143cb8a1e 0xf2c406453f8a46 0x1fd42ef88070fee 0x60c05b83348d8f) (w 0xf643da852b08ba 0x60e1538793037e 0x60a372c47301a5 0x6ec19289730a7e)) (q (w 0x5343638793037e 0xe9c26f86cb0dda 0x1fd42ef87170d62 0x20320c1c3cf1016) (w 0x148c33687010722 0x2c3c1bf83e30886 0x24242a188070fee 0xf6c26f86ed0e1e))) (q (q (w 0x177c38b86b1074e 0x60c3ba84e31016 0x126a0c1c80b0d7e 0x1ff424a837f03a6) (w 0x60c3ff84c50b9e 0x23ac1ec814d09be 0x177c38b86b10e1e 0x2aa20c1c3a71016)) (q (w 0x2c3c06e839b032e 0x65e0df8209013e 0xdfc58884cf07cd 0x23744068b0f15a6) (w 0x201c3fb832515ca 0x118429386b1074e 0x173c3fe83cf0792 0x1c5c37681830a5a)))) (q (q (q (w 0x60e0a6880b0bbe 0x1734401800d00dd 0x174406c81830ff2 0x173c36787f51016) (w 0x17d411241839016 0x6ee6b286b70a32 0x1894186825d043d 0x13dc4ae827b0956)) (q (w 0x1ffc23b81bb0eea 0x112406c87fd083a 0x1fdc2e885cf0a9a 0x1a5c1d387b5100e) (w 0x1bb438786f30e32 0x1e4c3fa85df0e2e 0x534406850109fa 0x1ac43658183100a))) (q (q (w 0x1b1c1d385df0e2e 0x9240b685868377 0xd0403781070bba 0x119c1128c29101a) (w 0x280c27187fd0d6e 0xe9c0a688070fee 0x1a5c0c1880507b2 0x1e4c38786f30e32)) (q (w 0x315436987ff0d8e 0x6ec295845f0a4e 0x1fd42ef87170dda 0x6da0e9c06500da) (w 0xdb46578341089e 0x32c15384a5014a 0x1dd40df89b701a2 0x15c3da806103a6)))))))) (q (q (q (q (q (q (q (w 0x1c6434b83d90306 0x1e4c1d386b10d96 0x117436987ff0d8e 0x1c5c37681bb0a56) (w 0x1ff2065c7f50bbe 0x55c1bf8487161e 0x149c26f80cb07ce 0xe9c36987ff0376)) (q (w 0x1bb435887190c7a 0x2e5a065c5df0e2e 0x2ada0c1c58b1a92 0x141428b41b788ee) (w 0x3d60e080f48377 0x3620e9c51d195d 0x2d144c742098592 0xb260018898843f))) (q (q (w 0x2bba1edc0f31a8d 0xcdc06c441d8272 0x7960f280d8866f 0x36216fc2df01b1) (w 0xb8406c446791c2 0xb8e17180d885c3 0x362184c30901b1 0xc0c06c41eb83d6)) (q (w 0xc1618280d88607 0xcfa162c2c501b1 0xb5c06c433f85a2 0xb1e16380d885af) (w 0x3620f6c1ed01b1 0x7d406c41f383e6 0xc2e168830a83eb 0x7ea0fbc2d103ed)))) (q (q (q (w 0xb6406c41fb85a2 0xcee19d80d885b3 0x36219cc33901b1 0x27ac06c448793ca) (w 0x133e4d680d88957 0x36228cca6901b1 0x296c06c453f94b2 0x17d655080d88b0f)) (q (w 0x362336c84701b1 0x2bcc06c46bf95ca 0x1b2e5ea80d88d8f 0x362367c9cd01b1) (w 0x184406c46fb9776 0x101620280d88c23 0x36237fc9b301b1 0x31a406c455f8abe))) (q (q (w 0x1c2e51580d88e03 0x362386c8a901b1 0x33bc06c47118f5a 0x1c6e53380d88e2b) (w 0x36238eccd101b1 0x256406c471f9706 0x1cd665f80d88e47 0x36239dc7b301b1)) (q (w 0x9ec06c473d99ce 0x1d0e4ec80d884f7 0x3623a4cd1701b1 0x16406c474f99f6) (w 0x7560ea80d880b3 0x362168c2d111f9 0x3406c44e589ca 0x37e06f80d8801b))))) (q (q (q (q (w 0x3620cec19d01b1 0x1f5c06c44998932 0x160e2c180d88eab 0x36232bc65701b1) (w 0x1a6406c45638ac6 0x50c09e86de81b3 0xc01487a0827b 0x60626981808287)) (q (w 0x119a34ccb1b1119 0x10cc69c4467860a 0xcbc0c681cd0312 0x189a0e6c4e909c6) (w 0x1a3c34988eb0c0e 0xda40d58c9e8c4f 0x141c35b86b90c4e 0x2e8a3adc4e909c6))) (q (q (w 0x19ac38189db1592 0x359c54b8347193e 0x12b421983690356 0x111a381c5070eb6) (w 0x1bc4558844798aa 0x18cc31e84331212 0x2e8a219cd670356 0x10cc46a475b81ce)) (q (w 0x21dc466862704fa 0x28c43d744338eb6 0x24b2313c90919b6 0x177a3aec1210a12) (w 0x315435c476d8ad2 0x1df61a8884e8eef 0x58a3cac00d030d 0x1eb604184bf0272)))) (q (q (q (w 0x4123d9c1ed0a81 0x6ac08b47b792a2 0xb7208bc3691ace 0x23bc64447b98676) (w 0xd2c6bb88808f7b 0x160c3aa883517c2 0x22b23dfc8ab109a 0x15d445587f906a6)) (q (w 0xac403a8aaa8f83 0x120c44087410aea 0x7d42e486df17c2 0xb8c16e872303b2) (w 0x22023e2c8ab109a 0x26c412185751292 0x1d0448f82b10d26 0x5940b381c100c2))) (q (q (w 0x1f1419288ab109a 0x6e42d4851e8f93 0xd0413480b7054a 0xc5c0bd82a703fe) (w 0x1844121823f06d2 0x58436f806108f6 0x247c3a081c10512 0x69c38c86970cbe)) (q (w 0x1f2426088810aea 0x76413b81f51216 0xc94455884d0faa 0x22aa0bdc7a30f8a) (w 0x1d04158827792e6 0x15d43d186df0906 0x124a144c8ab1102 0xa241cf80590be2)))))) (q (q (q (q (q (w 0x1d5416f8be10412 0x1f14192817b0b0e 0x1c7a0bdc7a3109a 0x93c2674289873e) (w 0x22942b48277054e 0x220414486df19ae 0x161c19284a1132a 0x1ffc0f686cb0abe)) (q (w 0x213445587d502f6 0x22942b487f882f7 0x265436f888119ae 0xc9414484a10696) (w 0x1b2c2af88350b0e 0x22ac426840503da 0x1efc0bd424f82f6 0x213213bc24f0ffe))) (q (q (w 0x1ffc0bd88ab0f82 0x18ac41a4289849e 0xd2e0b3810716ee 0x23c1a581f50dbd) (w 0x13045d38be10b76 0x9dc16b82891102 0x5ec42687d5064a 0x22841e588ac811f)) (q (w 0x17245f08881034e 0x93c3ff808f05ba 0x218c453884d02f6 0x23e45585211156) (w 0x15720bdcb391155 0x13b43ed424f8aea 0xc29c8b370b8a 0x252425d83930b16)))) (q (q (q (w 0x1eca13bc46908de 0x11e421042898ba2 0x12ec30742d788f6 0x16c02e434b9292) (w 0x163c0f9854080b7 0xe4c2c5828880bb 0x8fc67f85508513 0x1c64387865f0de6)) (q (w 0x22942b582070bbe 0x76414480030ffe 0xe4c2c58b970a82 0xa2613b89490976) (w 0xa2425d80031069 0x166450c42899292 0x9240ff854f047a 0x1bcc3d1813d1982))) (q (q (w 0x1c6438783cb0cbe 0x1ffc2dc856b0bbe 0x7640fa802b114e 0xc0ee86090a72) (w 0x10141b9858b14d6 0x101c2428289001a 0xd2c13b84bb153a 0xe4c2e8805d1292)) (q (w 0x4f60e6870280bb 0x19ac1a3831106d1 0x21640d584331ace 0x1bc437386971212) (w 0x1e3446a85070a4e 0x202c3ed84df09ee 0x162c29c87b30b8a 0x12141ec89190726))))) (q (q (q (q (w 0x17445588b7119a 0x21620e6c9490976 0x1bc430c80f30f16 0x1e3446a85070a4e) (w 0xe4c53584f703b2 0x22dc24283d91232 0x252425d805d1156 0x73636c84df039a)) (q (w 0xa5c37184d1195d 0x7cc170424996fe 0xa265b18c8e84ef 0xd5a0e9c51b03a5) (w 0x13d45a943118a1e 0x177c58f8b1c8697 0x1b4c12487fe86af 0x13dc06e8d5c8493))) (q (q (w 0x29e21b9c6d30ffe 0x33c5aa8591057e 0x74c29580a508ba 0x2cc065826d09fa) (w 0x26dc0df86bd0492 0xf2c37687931442 0x1fdc3da88070e2e 0x203427b87fb08ee)) (q (w 0x1ffc26d875306e6 0xa5a1b9c8010da6 0x17442ef8805001a 0x1fec1b983938eda) (w 0x1ffc26d855486e7 0x9240f044058da6 0x1e4c5b889b709fa 0x201c38b83cb0dda)))) (q (q (q (w 0x177440684770fee 0x1ffc26d875313e6 0xdcc39984650da6 0xe4c40087fb080a) (w 0xdce3fa87fb080a 0x9b417f84fd13bd 0x18f4376879302aa 0x1c6438b83cb0fe6)) (q (w 0x201c2ef80690196 0x36439743938fee 0x9242c585d901b3 0x1ffc2e8829716fe) (w 0x11c47f42498da6 0x39c1c9814f0252 0x237438b86b101e2 0x1dd403487f302da))) (q (q (w 0x1b4c3ff847706e6 0x9242ef83cb0f26 0x1fec403880d0fea 0x9a214bc7f71002) (w 0x17cc64f85e304d6 0x88440284cf044a 0x1adc35e8a45044e 0x35422f83dd0142)) (q (w 0x4a429584730b22 0x27cc03284fd03a6 0x51c614806100da 0xa5c0ab8d6504da) (w 0x1e4c0b68ab111ba 0x1a5c31e86f30dda 0x1c3c38b83cb0fe6 0x177c03480cb0e32))))))) (q (q (q (q (q (q (w 0x1fd42e8880d0492 0x11dc3fb87b5100e 0x20043fd86d30ffe 0x2012050c3730eea) (w 0x17641d3806f044a 0xc7c34686b7138e 0x10c446e844303a6 0x11dc54086c906fe)) (q (w 0x1bcc38c8697097a 0x2ac46b286b10e1e 0x1c5c37683730eea 0x177c1e58793026a) (w 0x1fdc40087fb100e 0x1b4c3ff80a10ea6 0x1be12487f5101a 0x202c03781cd1ab9))) (q (q (w 0x340ce406f8db6 0x1ec09c81608143 0x1784389860080f7 0xbb2065c5bf0b82) (w 0x12ba0b6c2eb008a 0x175c44e419d971e 0x8962e787a083a7 0x9264468b9d1155)) (q (w 0x104401680bb04d1 0xa5e0018814805b 0x1a3a1b9c5e10be5 0x138c27f43318662) (w 0x24c04a801c8727 0x15cc638806e803b 0x4441ad88f287bb 0x305c305861c86b7)))) (q (q (q (w 0x22403e8878880b 0x173c3b0408980de 0x125c00180e2880f 0x8841b0815a81c7) (w 0x101c3b744318292 0x110e03a844c880f 0x113608581150bfd 0x1d02237c5cf1065)) (q (w 0x261a250c73f0052 0x11c09444f5864a 0x1dc5198314808f 0x1b454981e6862b) (w 0x1bb40ab81511aca 0x2b5c2fd44ff8c76 0x148629088aa8a3f 0x1ba2a7c1c118f9))) (q (q (w 0x7b4037425984b2 0x15462e482dc83db 0x1dfa2aac20905bd 0x311443c41cb8396) (w 0x1c02244c4bf0912 0x4e443c455d8276 0x154425a412f825e 0x154609c816700a2)) (q (w 0x1ba2afc46d0e61 0x2a7441840818102 0x95403745f19072 0x13cc276801684ab) (w 0xd1c15686708bf7 0x359c57a836906de 0x183e631876e8bff 0x12ac0ec8cc1154d))))) (q (q (q (q (w 0xa0230cc2c50dfe 0x343d442bf857e 0xfde037856b07ee 0x2c343cf805d0449) (w 0x1e840e6879e80bb 0xcec31e8cdf1416 0x7d42ef82e10e32 0x1e940a1814d030e)) (q (w 0x41c0a481410f3a 0x1bc0a187a3058a 0x89230ec7af07ee 0x13f4300422589ee) (w 0x282c29384230f3e 0x2acc0948c21081e 0x1eac07c80eb19aa 0x3ae3d187910f36))) (q (q (w 0xa9c2da85a914f1 0x1e7c33a82e708ba 0x6440e6837f1a92 0x170464380eb0f42) (w 0x76461282250be6 0xcec69386bf0f62 0x18f42c5806f0f22 0x1c3c48487190cbe)) (q (w 0x177c38b86ed0d62 0x5340a187a30f4a 0x2be409440eb8f5e 0x1e840e6879f1416) (w 0x1dcc66f8a9701ce 0x1c3c31e86f301d6 0x37c2ef87a90e32 0x18743d281870f2a)))) (q (q (q (w 0x1e6c0a682c505ca 0x1bc0a187a30bba 0x61a075c7af07ee 0x3ac3d2814300ba) (w 0x9a202ec7af00de 0x1cd40f28531137a 0x146438d84cf090e 0x19b43ce814108fe)) (q (w 0x177402e830312ae 0x1e443d781430f46 0x1d3c149405d858a 0x2c3407881b481d7) (w 0x50e316885c81f3 0xcca0daca870cd5 0x13c2112c8350006 0x106c360433389ee))) (q (q (w 0xddc14987ea87ef 0xa4e1be8b1113d2 0x1b7c1bbc00310f1 0x61a20dc2931502) (w 0x3ac03744f19262 0x1bbc43c837d09e2 0xddc14987050836 0xa4c1be893081d7)) (q (w 0xb22075c0eb079a 0x6c21042c98052 0xf3625f86dc86ef 0x2fb20bec5e502f9) (w 0x70c5ca441b8a3a 0x1fe0df807e8843 0xfe2268c41109a1 0x12fc0b443f9897e)))))) (q (q (q (q (q (w 0x137628284dc82d3 0x198a278c56b0ab1 0x326c06545058386 0xb4e15882d28197) (w 0x1ba15ec2bd00dd 0xb0403741e583ca 0xade15b806e8583 0x1ba15ac2b500dd)) (q (w 0x26403740938126 0x236046806e8133 0x1ba03ec07d00dd 0x7ac0374085810a) (w 0xc1e183806e83d7 0x1ba181c30300dd 0x85c0374215842a 0x86610c806e842f))) (q (q (w 0x1ba10ec21d00dd 0x24403741e983d2 0x916122806e8123 0x1ba126c24d00dd) (w 0xc24037421b8436 0x95e12b806e8613 0x8aa037c25300dd 0x8c4114422b8462)) (q (w 0x8b6118822c8453 0x7da0fcc23103f1 0x8c40fd41f78462 0x94e118830c83f7) (w 0xc2a04dc2310135 0x3ac1fb42318462 0x3ae149837d1262 0xb72149c1ed0a79)))) (q (q (q (w 0x29a185c2c5060a 0x7a4037430d95c2 0xb04372437d857a 0x12e41f784b287ef) (w 0x14ec1c785b9158e 0x15041cb8abf0a82 0x14c62cd854c87df 0x9a229ec2bd04b1)) (q (w 0xffa2acc2bd056e 0xe6c24945e58132 0x10441c4889d08ee 0x16341cc85408737) (w 0x34c02580ce8b1b 0x9a40bb80ea8097 0x260a067c223044e 0xbdc17e83410b8e))) (q (q (w 0x176c10e897b020e 0x21fa0bbc90911d6 0x4ac07542238006 0x7ac2c1412b8262) (w 0x59404981c68263 0x2df45cd422782ce 0xe3e1c789988c03 0xb8a30ec39f1501)) (q (w 0x11dc300462b83d6 0x18b618287148c03 0x27f410481ed05bd 0x73444142098612) (w 0x96411782548cc7 0xbf41388256845f 0x4b4075427185ee 0x7b437f4137826e))))) (q (q (q (q (w 0xdd61ba88b68cdb 0xd0e156834305d5 0x952338c07d16ad 0x15a4331425584e2) (w 0x2f32138c8b10d9a 0x162c05046638432 0x15060f685408143 0x6c00b801101d5)) (q (w 0x7a42c78b928023 0x165c0f4853a802f 0x20404680ea8037 0x121a166c2cd0a77) (w 0x4b438a458f83ca 0x86c0a48498825b 0xce42c741498606 0xdd445044998606))) (q (q (w 0x1af657a840e8b1f 0x4235fc309011d 0x79429e46c18172 0x3c00a80ea83cb) (w 0xadc12c400f8032 0xadc10c8256802b 0x96614d822c8033 0xb8214dc1c316a5)) (q (w 0xcdc13b453d94ea 0xcde163899684ef 0xcec0f9859713d9 0x53c32881e28b2f) (w 0x9620a7c8cf089a 0x4ec233405580aa 0x182c2228c8083c7 0x16aa12cc2e5000a)))) (q (q (q (w 0x12f436485ef0aa2 0x5160a28c02888b 0x350a20ac0730829 0x13b4008420b8416) (w 0x3ac0528670889b 0x1ba233c1970022 0x6fc233455183da 0xfde05283f688cf)) (q (w 0x2c3a328c5cd0f0d 0x70c60946719a92 0x11dc25e8bb28d97 0x1b4e04c899a8d9b) (w 0x6fc60986c101a1 0x1b0423680108d83 0x3fa36cc2c11826 0x4236dc57f07e2))) (q (q (w 0x6c428e81950b46 0xcf41b080b7086a 0x26dc0df8147066a 0x147469940b7801e) (w 0x51c23680b90a22 0x103a0cac00f037e 0x6c628084610bfe 0x6b651281ad1229)) (q (w 0x1a5430386ed01c9 0x6fc36c40e58d26 0x1a2221ac061067b 0x17f41c28729050a) (w 0x14461a6850b0b3e 0x34f40ab84350e8d 0x117c2cd8924886b 0x170c2f9459f8a16))))))))) (q (q (q (q (q (q (q (q (w 0x1bc437c84488b47 0x29e42df801a8893 0xcd4460858b0be6 0x3dc33b401b801e) (w 0x10d419583270b87 0x1ebc1b4836d16e2 0x42c34b863d0dda 0x17a439487270c9a)) (q (w 0x140454a84cb0476 0x22341ac834d0992 0xcac6ab84148477 0x29ec1ad86491346) (w 0x16dc46d43598a1e 0x41c34b84b906d2 0x355458e86050d66 0x16d423682610e8e))) (q (q (w 0x26dc56387310b52 0xa0c15b83590f5e 0x1754460858b0036 0x1ad419084230856) (w 0x614464859f0476 0x223423b8877119a 0x23541a684db0ede 0x8ee26f85d7113a)) (q (w 0x1b842958af513a9 0x13ac285845f0a22 0x170a1adc34d0d6a 0x2dc41958327050a) (w 0x1ebc1b4836d086a 0x45434b863d0dda 0x1ca4393864d0216 0x2a5426585e91356)))) (q (q (q (w 0xd3444684c90a02 0x35542f384b88217 0x2b1c3988b270792 0x14462ec888d136e) (w 0x11f4324828b06b1 0x10ac23085110f5e 0x8ec085835b0846 0x11dc43b88cd030a)) (q (w 0x136c3b7888d11aa 0x14c211dc5d7113a 0x9ac68243598756 0xda43d78c9f028e) (w 0xeae00788cd14f6 0xcac57a8c9f0d51 0xeae464821d0756 0x1b9c34b86f306b2))) (q (q (w 0x1b8435d852b0de2 0x1ad4275850b08be 0x29a1acc877119a 0xdb45b8832b064e) (w 0x1c9c34b86ed06d2 0x14c62808a950e52 0x2884160819508cd 0x3554232864a88cf)) (q (w 0x13522e1c88d0e8e 0x1ca439286970dea 0x13564668a950a62 0x178c2d383651a7d) (w 0xe6c46d85b5147e 0x1694398859108e6 0x29ec26a88c9043a 0xb0423387af06a6))))) (q (q (q (q (w 0x235426485010b86 0x227426d876f111a 0x3042ce80a689ab 0x170c492832b064e) (w 0x23342878a7b0c92 0x3ac06e8ac4814f 0x28845638731028a 0x22742ee8477136e)) (q (w 0x1ebc1a980a68183 0x235426d876f0182 0xa2c17a40a7913a 0x249419583270183) (w 0x143c1a98a7b0c92 0x232428885e78f5e 0x108c2158461014e 0x210426a83590806))) (q (q (w 0x11dc0c2888d0476 0x227446a84db0ede 0x2b12053c4df0bae 0x2424643423b839a) (w 0x117c285852b0dce 0x14ac37886970756 0x142c22f86e10d76 0xd6c35a84eb1082)) (q (w 0xf921acc877119a 0xda42a486930d5a 0x2afa1adc34d130e 0x12e44f48539006e) (w 0xd6c46d85b70b7e 0x16d423682611aaa 0x6c2c582b70b52 0x11dc46485651182)))) (q (q (q (w 0x223446a84db0ede 0x26dc3988ac70476 0x35540ff86a284c3 0x2c9c1e485a50bb2) (w 0x26dc563873104c2 0x11dc1a689c10f5e 0x136c3b7823b11aa 0x16a422585b484c3)) (q (w 0x51c56387310972 0xadc4e187af136e 0x1594460801b0b16 0xd6e2ee88d508ee) (w 0x169439889b70bcd 0x21041ad88c9043a 0x108c215846104c2 0x29c44688d50806))) (q (q (w 0x137c2eb889d0476 0x744208835a84c3 0xbcc3a385c708ca 0xd041a987af08ce) (w 0x162c14182150a62 0x23342b288c10036 0x132411d888d11aa 0xc0451d8d3e86b7)) (q (w 0x23540d08a7b11b6 0x16fc20643ab801e 0x3414075825d07ba 0x23041d587af1442) (w 0x16441cd84d1147e 0x232410e85a50e62 0x1324085884106b6 0x2234053826106b2)))))) (q (q (q (q (q (w 0x61426f88d50476 0x175c44e84db0ede 0x13fc34a40a7801e 0x724699410b895e) (w 0x98600782c1057a 0x2b1415ec58b0b69 0x9b41ea840908a2 0x1e341b187af1082)) (q (w 0x5f419f85f286b3 0x162c338837d0bc2 0x51410d8051158a 0x177402b826106b2) (w 0x42c420826d028e 0x21dc196888d01e6 0xd8c3d78477119a 0x2b120bec78d11aa))) (q (q (w 0x5f410e8d05002e 0x2b1c1cc8ac4802f 0xbcc12282fa82fb 0x7440f485c71982) (w 0x16442ea88c10b1a 0x1774563851b0a3a 0x51c00b800f028e 0x3cc446810b1082)) (q (w 0x125c5d084bb097a 0x1ebc1968877119a 0x3c3c688d506c6 0x139c44e8477091e) (w 0x5e05384df0f1a 0x29e1968331095d 0x330413482cb05f5 0x134439841e9801e)))) (q (q (q (w 0x374460424582ba 0xec0f780eb141e 0x282c0ab80e90252 0x125c4d88607182e) (w 0x14da130c07710ee 0x2cc432442cb8a3a 0x1ad4275845f0d76 0x249406086488663)) (q (w 0xcfe1a9840308c2 0xd4c5ac856f18f5 0x193c021821286b3 0x10e32a87290cbe) (w 0x30433380c508fa 0x15cc0ef83590552 0x223403b88cd1182 0x29ec193832b06a6))) (q (q (w 0x132c464824511aa 0xcfc198840b0992 0x233453d832b064e 0x13f446a848510ee) (w 0x54a109c017111a 0x170c0df80a508e6 0x223412288c10ae6 0x23020a9c00f136e)) (q (w 0x2b1a1adc573048a 0x1e3410987af02a6 0x137c00b84fd1192 0x77c02142138476) (w 0x230433380c508fa 0xd6412282a90182 0x102c26484cb06b6 0xcac193833f0662))))) (q (q (q (q (w 0x23542878a7b06a6 0x1dc2428877119a 0x23241098721111a 0x54c0084043802e) (w 0x26dc1ad85c3164e 0x1442062c721111a 0x142c35a84230856 0x235406285010a46)) (q (w 0x10c3d789b706b6 0x23241098721111a 0x21dc466801709be 0x10e3c68477090a) (w 0xcc4190842b1345 0x1a5c31e8404818b 0x1ca4087810902a7 0x3142658a950a3e))) (q (q (w 0x29ec1a983270b3e 0xafa062c56d00ee 0xb2c19a8a7903f6 0x1644239843716aa) (w 0x2b1c0df8197014a 0x170c06287af0a3a 0x233426f84fd11aa 0x15b43c6848510ee)) (q (w 0x3c0218017111a 0x31628780c4832f 0x1b0422d80510135 0xae405f846d0b52) (w 0x26dc312867101ba 0x170c028cac5001e 0x15b43c6814d09be 0x65c46a80c50f5e)))) (q (q (q (w 0x21dc2428043111a 0x1d1a05fc017119a 0x18f40ab82d300a2 0x1ad421586750d66) (w 0x2fc28085230a16 0x65c46a80c50f5e 0x137c44680770ada 0x53443b88cd002e)) (q (w 0x8ec021878d090a 0x76439788c08087 0x223403b867d0ac2 0x14658280f3065a) (w 0x1a5446a8449022d 0x15b40ab863b0c7a 0x21dc466888d00ee 0x3cc02888c90476))) (q (q (w 0x10c27484e3065a 0x3aa00bc01709be 0x1fc054819b02e2 0x6fc3988591014a) (w 0x42021c475136e 0x1462c5838b1a4e 0x5aa00bc01703a5 0x137c24b889d08ee)) (q (w 0x8aa00bc5d7002e 0x5c45b407f852a 0x2a604983f6802f 0x1cb200bc01710b1) (w 0x2a4c0aa40bf856a 0x35541b340c585fe 0x2fc206ec88d0e8e 0x135c398416b8bb2))))))) (q (q (q (q (q (q (w 0x2a3a0b8c31f0966 0x27da0cbc38700da 0x22343a38d5508ca 0x233408588d48337) (w 0x3cc42c832d10ee 0x10ba0efc76f0f1a 0xf6c1b485271aca 0x18f44b186950de2)) (q (w 0x7ee19686350c76 0xda41b783470619 0x242433f869107b6 0x64c32186470c8a) (w 0xf4036812901b6 0xd8c0fd815102ae 0x235407985d3065a 0x21dc4668017092e))) (q (q (w 0x1dbc3c681df10b2 0x1af201ec88d116e 0x14b4292828508c2 0x263454a83691376) (w 0x23bc48486950de2 0xd34319863b0c7a 0x1bb4230852c80db 0x275c549869515a6)) (q (w 0x4a61a68b4106d2 0x14042308d350c49 0x149c29685250e8e 0x3c43b88cd0f76) (w 0x2b8408a82888327 0x24244dd8abd131a 0x1bc437386970cca 0x4a419583270326)))) (q (q (q (w 0x26dc21a80f701d2 0x18bc3d7806d09ee 0x235443b88cd002e 0x10d20efc8b710b2) (w 0x23d403687af136e 0x3ec43b88cd002e 0x21640ef889d11aa 0x119a0efc88d116e)) (q (w 0x42420a4213936e 0xdb40a881570516 0xe0c37886970c7a 0xd4c2878c1f0656) (w 0x84c3d7410994f6 0x21dc00b819b0212 0x11c1f24285911a 0x1bac31e86ad17ee))) (q (q (w 0x35543dd84650de2 0x125c0d082130e8e 0x84e420888d10ee 0x1054335823702a9) (w 0x1a5c31e89a10516 0xcac19383830de2 0x29ec1a9850f183e 0x13dc2208212846f)) (q (w 0x3dc07482370f5e 0x21dc4668017050a 0x210444688b710b2 0x10da109c8d503be) (w 0x1840528a8d06fe 0x65436c83890e62 0x1ebc0a3817f037e 0x3ec0cd88d50212))))) (q (q (q (q (w 0x5c109889d098e 0x223445b885910ee 0xf40ef88410bba 0x8ec0e9403d8ede) (w 0x216201ec03d01f7 0x1dc0ab88d503f6 0x21dc4668017111a 0x1dbc07988b7007a)) (q (w 0x2352084c78d0476 0x1bc4296845f0362 0x55c31d863d0d2a 0x5c44680770946) (w 0x2c120cdc877119a 0x8ec0cd41df89ee 0xf445b876f10b2 0x7ee5978c1e8337))) (q (q (w 0xc9c34a86ed0325 0x4a450284050656 0x223443b88cd00da 0x14b429281b080db) (w 0x98434986eb0a4e 0x235403688411442 0x21dc466801709ee 0x54a036c1a1111a)) (q (w 0x307c0fd86f1021e 0x1dc03687af11aa 0x21dc4668017111a 0x3dc074885903be) (w 0x22dc3b781090336 0x5fc0084017807a 0x1b62ee8195007b 0x654021c3890085)))) (q (q (q (w 0x5c0e940b7816e 0x172402a815a802f 0x9a202ac05704da 0x3c19a4057801e) (w 0x3de00784ce81d3 0x105a084c00f06f5 0x3c2b84129801e 0x64e00787c682b7)) (q (w 0x1c320cac00f14f1 0x3c660419b801e 0x77e00783008363 0x802109c00f0c49) (w 0x3c0184201801e 0x8de00782f08063 0x1292130c00f0771 0x3c2824269801e))) (q (q (w 0xa26007895a850b 0x1862016c00f0059 0x3c2ac42b5801e 0x3e00780ce857f) (w 0x6e2067c26101d5 0x134c2f941b980aa 0x2e840db42618bc2 0x33a0dbc497029a)) (q (w 0x2e842a282450876 0x33e23b8497029a 0x13f40ec849d13d1 0x1a444b180a705aa) (w 0x22122c32d095e 0x2302004c0ed01fa 0x23bc00485d5048a 0x12bc4c3868f041a)))))) (q (q (q (q (q (w 0x125c46a8363069a 0xcb400b814d10ee 0x22dc42c81d30f1a 0x5f43d740099192) (w 0x17ec46a848d06c6 0x2e8423b878d10b2 0xc7c24b8017029a 0x11dc24b814d1742)) (q (w 0xff44e385dd0276 0x22dc0048841002e 0x5fc0db400983a6 0x4d425e80cf0b4a) (w 0x261c3d7889d03fe 0x5c46a8a7b0bae 0x22dc004832d0bb2 0x6da076c8590f1a))) (q (q (w 0x33c5cd817f089e 0x1ebc44e84bd138e 0xcb446a8a7b0bae 0x176445b878d10b2) (w 0x3b4420813b0012 0x260e9823b002e 0x33e1a2847f0509 0x74c00484db002d)) (q (w 0x5e2c58d268013 0x12fc23483bd0bc9 0x5e00b88c081db 0x1bb454a85290359) (w 0x1a3c34a859b1212 0x143c1588bd716b2 0x51c0dc40fd86a6 0x80c570824082fb)))) (q (q (q (w 0x4a409c831e82ff 0x6b6014889c8253 0x55c17f8ca113bd 0x43407985071952) (w 0x233443b88d506e2 0x24455876f111a 0x27a42dc880881e7 0xa9417b82a3049a)) (q (w 0x3ac1b08215017a 0x14cc50b801b19b6 0x6e0eb84f715ba 0x34c60981f11679) (w 0x6fc22e80890d82 0x23042b280dd0092 0x22341d688770036 0x21040eb8add1156))) (q (q (w 0x178c1af8a908037 0x6c15b82bf01d2 0x22ac46385071082 0xcf46aa401b91aa) (w 0x131400d404980c2 0x3cc3c688590012 0x6e464876f116e 0x68c0d282910161)) (q (w 0xf4462a86b50996 0x14244668877061e 0x63c32786e70c3e 0x38436a88eb00e6) (w 0x23a447383af09c2 0x1ebc089850917ce 0x21dc46483ad0036 0x22dc004888d1156))))) (q (q (q (q (w 0x2445582d10ede 0x103c12384a28037 0x1b52044c4610642 0x434044836b02a6) (w 0x141c1d788e5134e 0x15b426e83ad0052 0x232407988d500ee 0x22ac466887705a2)) (q (w 0x1dbc004888d10b2 0x6e07d801b116e 0x24c167875102c1 0x2c629d81608113) (w 0x269a05ec9930425 0x29a069c3ad0ada 0x27545b840a78a0e 0xb5408183e481c3))) (q (q (w 0xeb45a2867b0d56 0x15e447683e281d3 0x2744108865b0dfa 0x3a4464855b074e) (w 0xe8c299806f03b2 0x117423c849306fe 0xcf40fe8299013e 0x98c14180bf146a)) (q (w 0x84c0548093017a 0x53407087470582 0xa41a682e50a0e 0x3394091811d020e) (w 0x1e340de81d709ee 0x243c3d7888d014e 0x235442c80091156 0xaac647406f8036)))) (q (q (q (w 0x19945a2836d131a 0x2dc437886e70d2e 0x13bc29d833d0e8e 0xc9419583270d06) (w 0x48c1a6850700de 0x6f40eb84f719ca 0x233444680a70f1a 0x24455890f0f5e)) (q (w 0x1be00d88d510b2 0x7412e81f70e5d 0x58427b82130842 0x12a45b8409f837a) (w 0x8c4464809f0e8e 0x29c3c6806f1a56 0x339448781070f5e 0x22ac283801b111a))) (q (q (w 0x235442c834d05ca 0x75c11d800903ae 0x141c10f406f8012 0xbf41668254813f) (w 0x29e18385db043a 0x1d1c0e0809302c1 0x141c5a286e716e2 0x29c464888d11aa)) (q (w 0x21641b187af0266 0xc1c00488ab11aa 0x24e00d806f1082 0x4cc0de8a210161) (w 0x70c04440a7860e 0x1b9c27b8b710e8e 0x1ebc53d8c19064a 0x2164014889d014e)))))))) (q (q (q (q (q (q (w 0x22ac44688d50a0e 0x1bc42083070012 0x226049878d0036 0x24e03a846501a5) (w 0x24455841f1119 0x6ec20740a791aa 0x1b9c2ff8d651562 0x24e448f40a98d1e)) (q (w 0x6ec28640b196e2 0x24242838d651562 0xea44da40bd8152 0x17fc38485070722) (w 0x1bc434b88eb1212 0x233405480a7017a 0x2164446808910ee 0x29e00488ab11aa))) (q (q (w 0x492043c0870645 0x13dc10940a986c2 0x288404380a9017b 0x1cac0998029113a) (w 0x29ec05887af0e8e 0x210446a85070036 0x24455888d00de 0x29c3c688590112)) (q (w 0x2dc415880c68153 0x1d1c04e807508ca 0x2760de8201033e 0x2c623282b10c91) (w 0x11ec16b84590211 0x741d1849318a2 0x28c0fb800f0e5e 0xb3c0cc819f0ea2)))) (q (q (q (w 0x2c43a381c30696 0x141c2ed809d0f5e 0x2234037884111aa 0x13dc45583250112) (w 0x2442c80a903ae 0x3e00d80a70f1a 0x21c13483611325 0x1a0c0cc8173017a)) (q (w 0x75c27b8133037a 0xdac4cf8a94813b 0x1b9c24f8b910642 0x1ebc1a98c190b3e) (w 0x23240498747013a 0x2a41928029001e 0x223404480a70f1a 0x216400d88cd10ee))) (q (q (w 0x2445588d50a0e 0x2607d806f1082 0x22da007c46d1ad9 0x180c29340098012) (w 0x24404280ea8037 0x223c0e688c280df 0x24623980108113 0x2763af81cd0ecd)) (q (w 0x13fa004c5d10011 0x323a051c2e5000a 0x2a4c31f40a782da 0x2dc427e81e08153) (w 0x23441f88854817b 0x2f205fc57f01fe 0x11c1f340bd88ca 0xe9c52e404782aa))))) (q (q (q (q (w 0xdfc11f823903fe 0x162c3978b9703b2 0x1c6432f80770aea 0x1cc05e40c7834e) (w 0xfa205ec7170dda 0x182c17f83b1007e 0x15a4337866b0d3e 0x1c3c37987190c7a)) (q (w 0xfe3b687170d62 0x2ac456685170d6d 0x5740c140d39aca 0x3a6279844c81c3) (w 0x182445d8a85112d 0x18dc29340f3910e 0x40e0d882f281f7 0x6d2028c15d00a1))) (q (q (w 0xb2407f41099ace 0x47616488a6821b 0x48e2ce877d0bf1 0x3aa092c2231101) (w 0x56c28e841b027e 0x124427680e9072a 0x4ce23b84bb160a 0x4fe25e84770b01)) (q (w 0xf20a9c653113d 0xf625f8135079a 0x212a0b6c54707e1 0xd920b9c8330d3a) (w 0xbf417d85e30442 0xe920c1c5a30be6 0x104c22a83f90f9e 0x4e420e819304ca)))) (q (q (q (w 0xf0c2ec84bf0016 0x4ce5d68132831f 0x1e9a0c9c3c90d19 0x232a0ccc79f153a) (w 0x27a20cfc8c31726 0x7b418481a38b0e 0x31043c441a58012 0x26aa0daca550ef2)) (q (w 0xe9c34681990a1e 0x3cc1a6820713f2 0x3a425e84850be2 0x350c08b40f38d92) (w 0x1b6c558811781a6 0x1a5c48486ed1ace 0x1c64387871708c2 0x6d407985df0776))) (q (q (w 0x136c24b814d000e 0x1b24074843909be 0x17bc17040f394aa 0xac61d831f0b7a) (w 0x11dc25e848501e6 0x66600486c901d2 0x70405c8d8b0635 0x25fc3cc846d0596)) (q (w 0x1bb452f8c1f0e72 0x216c2ef87170d62 0x69452a81991092 0x1b3454e853301c2) (w 0x13b426f84db0c3a 0x2a041bf86c901d2 0x82439d81288333 0x12f454e81ed0612)))))) (q (q (q (q (w 0x4a6004861d08ee 0x20dc45c8c411161 0x3840cc8a55109e 0x3a409484ed153a) (w 0xb6c07541998d92 0x6d62ec85450792 0x4ee2ee813b0c59 0x2fba0ccc0090332)) (q (w 0x11b42da82a7139e 0xb8407e81d90e8e 0x261c192832f0652 0x22342b68207119a) (w 0x19c09340fd8012 0x16d415382e9169a 0x15b41038d430c1a 0x15c1418987069a))) (q (q (w 0x102443c80d502f2 0x3f43d782050836 0x81c4668497000e 0x37c42c88c9111a) (w 0x210418f85030b7a 0x162c3c688d5025e 0x136c3668a9d029a 0x3a40da812909be)) (q (w 0x12f423b861d0d92 0xc7c2ee88b70012 0x18740748199025e 0x19e25e84770d92) (w 0x3a07ec5751881 0x90c27b80e9054e 0x7040b180610062 0x13f414c854e801f)))) (q (q (q (w 0xbbc4a581d100ae 0x122c2f985e10bc6 0xb641cc890b001e 0x1cbc5cb805903b2) (w 0x3f4304852f0ac6 0xf2c08287a30e82 0x4740a68007069a 0x1a5c2c5858f044a)) (q (w 0x1c3c48487190cbe 0x77404783050bbe 0x2a7424281250aea 0x2403380030d7e) (w 0x3e0338003115a 0xc6004833b17c5 0x16dc2d38c7f1621 0xcec0ca81bd0d06))) (q (w 0x166004803109ee 0x1bc417a86971acd 0x149c21c832f0652 0x137c07489d70706) (w 0x11f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14295179351),(2,1491011),(3,548888),(4,53),(6,127008962437172),(7,125908376821881),(8,14631420108),(9,1108009767845683378),(10,828758549710569512),(11,986391683024224356),(12,1040432680737505320),(13,7139670653093636008758477136085020),(14,8412674648454556885079),(16,15975150599754777567237),(17,153933305790469),(18,1589821251701121029),(19,84634842762101855451463685),(20,712789),(21,11073994836),(22,515045625116864774940935815313),(24,137454792908957),(30,9076766470348660269209),(31,1349339381350191526868113181999568251806433284),(32,1396185707164606511),(33,532376483988861553392017875064),(35,29963905811183059431264723578822685079682607546372),(36,539802309286178277869270278153),(37,7674638256168252833927),(40,8523427204579471098013),(42,38219808106123012211099813100884451369),(43,12483674284),(44,39216911671886742112208478249126437017),(45,9076694405056833142919),(46,824245596717301785),(49,3800452665380647936007),(51,125908511531161),(52,314473343895708086082403016729),(54,534855084261184393301579710609),(55,110510717607976),(60,3579091736498549604381),(61,7932928701997742432391),(62,79723788034088),(63,1035927981732978729),(64,84121834545192),(66,110510113611816),(67,689131017068421240),(68,117106444894280),(69,515043811359123902082040602744),(70,84121834528808),(71,36724243851271479960746458076015829021),(72,119860794867857),(73,31133418946813199529615377),(75,2150098845719558013830939430526982),(76,110511187370024),(77,7379382251952721133609),(78,959350290225102872),(79,314467903397401870129397481532),(80,8781690636508180676660),(81,8701468188776658315394179276152852),(83,51509735024641985656579100647662878759),(84,10441154413533260341252),(88,38386973769913285627600913),(90,4422080338314117699579800034803847),(91,64987179219650102900695160),(94,7647077552063519062148332715712529),(95,25636462678),(96,4095636594410358448172),(98,983009018693486864887382687748),(99,69823915659871039051341849),(100,3874373561673417419551471882084425),(101,75869172010348620700786838),(103,40878426359450087089496431792110092433),(105,1002837821979234539649605582877),(108,74357645809959907855343668),(110,495219541471345241994100785177),(111,125906028175412),(112,1040457422635458773),(113,83571004596248),(114,794789545334485120562950823961),(116,14832804046),(117,9798992004),(118,968387732828266536),(119,1720444882952609847),(121,2564878376061325988705721952162270212514127913),(122,7969709596305985249413),(123,12685000756),(124,20106723552424035064771149813984239641),(125,12987476218922887028830),(126,38387859348741212164513833),(127,7181353014),(128,67102098400679855119319182),(129,7932924208294994952351),(130,11806488200064608313361),(132,3568500369119495732698076815473187578810982425),(133,172881056634355380324332343279085395582996),(134,8121049142),(139,263426902535312881537689075282192319652310701941530653),(141,7859218300090709098629),(142,14362288235),(143,1035940627727360165),(145,1720444883556892719),(146,963880279540924488),(149,87421443301508),(150,9076626847212118368308),(151,968358042658701432),(152,824242853374230568),(153,118211795820703),(155,100615582834820),(157,118209782161460),(158,172881056634404904272801227465333502320657),(159,8523395679382884524182),(161,109959283499049),(162,74357129229057803783757959),(164,968374534258720808),(167,402911604426740729721984663035303086448661),(169,14363033726),(173,981902929958609095),(174,127008962699471),(180,7933005261542140330129),(181,8523395679382683246727),(182,115457101719126398495809575),(184,609131789255712105003247386744),(185,96721887808391892368523305),(187,1022608294705032899583736995880),(189,15302574166),(190,4665503919204469264050270221099049),(191,945875655210623438293335089160),(192,995397782834741403),(193,4990057136694710507120042957783175),(195,8412152194057900466201),(196,2398355975300804935697),(199,8523364146485220548743),(200,118211795779741),(201,8523368657784717697177),(202,1062970470016843933),(203,3579051196402100281349),(205,9261094287950488977460),(206,2576106205723566224386490624090137),(207,1062939680469467236),(209,125906430754868),(210,15369183272),(211,206716306792489),(212,67962582286406772106685809587392741382),(213,1441187617906696221),(214,14228062295),(215,1035937873914699881),(216,105015642783903),(217,490947338857463852),(229,8412616103307057635356),(230,15369674953),(231,1400689310483095607),(234,8449153780144805584948),(235,14363033720),(237,1002816059322052934992117514246),(238,117655865032768),(239,138004212932780),(241,9076766462650870865972),(242,828757448319205416),(243,8032705751221024314995693410861085),(244,74355727132373220223869078),(245,90718635196456),(246,125905154768936),(247,1261048030455603207),(249,125905692565556),(250,125905155432500),(252,1026915284114505769),(253,38386973855462985776152584),(261,67133275152251083079786674996017242141),(263,886453928013460628651850924038),(264,10847144907794660253702),(265,990887586204721297),(266,100617059360808),(267,96218475716648),(268,127005338427432),(269,100616522227752),(271,31133308234815862762618940),(274,117659958976566),(275,65288783372663613849518120),(276,819750800901324841),(277,1035927981531652137),(278,1035923583015108649),(279,69520023849405603923410984),(281,1860056469454905366),(283,968382234062151812),(284,4464440867097980248089),(292,103371053684300245210218518),(293,797206959341707326),(295,21103948867120188807617410311779491865),(296,124808328683708),(297,101717040627753),(299,828759099600601128),(300,122414069795498687861932036),(301,32038784983802034472189980),(304,129757070459035),(307,17614238568162113323670618696392425476),(308,12483698833),(310,8191322758108935544991),(312,1035945020404605024),(313,1035937873579024448),(314,479138676269290048863062506744817391812612),(315,1031422182813835316),(316,932340241695645832),(317,117110337675316),(318,983009019209995691254937231378),(319,1040457422836760776),(323,1396146124343336982),(324,968384434159108228),(326,8486403077402872586264),(329,1031448572635545640),(331,15301812311),(333,8117490733720444018833),(346,6004048859929574453011395838812168),(347,11879702568),(349,824242854582845526),(350,130857253339312),(352,11879456808),(353,1585320401255981085),(354,12282388532),(355,12550823988),(357,8449613206687674048671),(363,117112150016204),(364,103916265316404),(366,103366442500148),(367,101167016476724),(368,103366039732276),(369,103366442385460),(371,89464975092337560468619289),(378,4095636594410358423596),(379,855785096552431766),(380,571992890830938134),(383,14647043593583743614985),(385,101717106917416),(386,101717107744820),(388,101715093651496),(389,103366375186484),(392,1720444883153936415),(394,31132533327431984753090580),(396,31434469571377318393446417),(397,67102098387169056237207694),(398,2398355975300804952081),(409,121509860581460),(411,9076816018191838306356),(412,12684992564),(413,12684861492),(417,1000349247404609903721594560550),(420,122113314174702019078856733),(423,1441221704109482013),(426,1720444884026351671),(427,36573843402999164714557457),(430,14362288192),(441,129757137821884),(442,786519),(443,119860929085644),(444,8486403093895547002934),(449,4685968444013859799102),(450,4685968442362645954608),(453,127008962617545),(455,1031443075682607240),(457,436899197473046557),(462,8486403079601895841820),(464,8523427196324475748404),(465,1026932878649892996),(471,423386198627786759),(473,572014334193623119),(474,125352446558295),(475,14942250052158476574726),(483,125358688600164),(485,113945944449108413187104799),(489,963883583378350214),(491,17614096571487847502513097820594167829),(494,69823804979414295523401801),(495,46525130010744942251767835077227503641),(496,9076798001594171441305),(500,6653432566578965862610439078215684),(501,1585320400853246025),(502,126451958202455),(503,584376917478918245401419309176),(504,1720444884026400823),(505,14228070464),(512,108210962388052655999623236),(515,14228324376),(516,1035942826683719814),(519,15053020595190753755202),(522,1480779323962796200058800211902473),(531,968384431474811025),(534,126034501605920164077404172),(536,7932924208295196221575),(537,8052413747579061154962553893527577),(542,8449532134196792926344),(545,31434764827383183528214545),(546,9076766475295321694260),(547,4259921471595618310082185879825943910806831148),(548,1945612220541706319),(565,71939277553794800009076881),(567,116560447348790),(568,4464580475937112907807),(576,1950094376940412945),(577,828749752879423623),(579,846777897297674292),(580,64987179224154252015337592),(588,100616924201000),(592,117661972430864),(593,29319919527911915526496276),(595,572010485164548127),(597,101167016550452),(598,176480139878479),(599,1441221704109490231),(600,999917878962077846),(603,972894631594893445),(609,7859249834636969451655),(614,129757137567931),(620,108313439338637),(621,118211795460249),(626,16845832244),(632,38387859380282902230523945),(634,851250152923914278),(637,75566571571018395018559644),(639,71282427402458384919758670520064876564),(649,812120101421570639296444309529),(650,968361341193584766),(652,9076626847213594787892),(655,4685896367174139985942),(656,14363033686),(658,12987079838376689000521),(670,66497856856305024539598900),(671,1022420481855488052),(672,1062975419294580776),(677,63476640706440619675851502282241908741),(680,8449401510561984184360),(682,101166076813364),(685,130857387475110),(686,9076766458802043297844),(687,981899631423266936),(689,127008962355252),(699,113949781466451338357882935),(701,1720444884026400827),(702,62870636581019528467644549),(705,100616321048628),(706,119687567144357779625852969),(708,21103644608692608973194863281422131204),(711,1753184),(714,1031437028099858577),(715,8449401514411684929588),(719,4685936918815461417022),(720,572010482681241625),(721,129757137567923),(725,65289927318511757613383732),(726,131407076245678),(727,7933045821429597528223),(737,36558131129572879953751353747248496665),(741,14228070496),(754,7969930299079226761256),(762,968361341596360756),(768,609136020532996767301737037958),(770,31435023117832309941911560),(771,3449113),(772,126458199482470),(775,15302066200),(776,945840594210676788),(777,1878051627853185044),(778,29319587378408007435190284),(779,1445725303736819750),(781,572010485164466207),(784,119860794826872),(785,3547409),(787,1022593786377482731589559050305),(788,207993875794555023565875363844),(789,846777893941313576),(791,4685909894467978453023),(792,74357461270451130555687062),(797,3514649),(798,3547417),(800,3350811),(807,3547423),(808,125354795540508),(811,103365100068916),(815,3547433),(816,3481897),(817,1108012517094187048),(818,3547447),(820,14352044320389790793794),(821,1783483730447679532),(822,1031425482018947112),(825,1860056472474886199),(826,99135754491495030840434713),(828,11252991316006586122306),(832,31435650392705809278074888),(834,9076766473643772076103),(837,4686017987456105152567),(843,3547457),(844,10331077467176272338964),(848,1261038134314082312),(850,792366253381403565750231441430),(851,3122248619648405979245350634697130091508588562),(854,3449161),(855,2287643984011888607240),(856,3514697),(858,262471399174598936929398964252),(859,14942340130748496445506),(860,14610298737421724516418),(865,968361341193584704),(866,972894630990553221),(867,131404324462644),(868,120960709206169),(869,7563957790077264994440),(870,118211795853465),(871,968358592548855860),(873,7969952819276588195880),(875,8117531279864542896280),(877,1720444883825246273),(886,3514721),(889,3383655),(891,3481959),(893,564565947324812473158914457652),(897,172881056634404904272801227475779668123673),(901,1031424930250530868),(904,100615851286580),(906,1107986675685048372),(910,8523220017003157962804),(913,103366442246196),(919,15504023716),(920,119860593524856),(926,101166076895284),(929,101165607051316),(932,1031448572971753524),(936,824242854582845560),(941,423386195674996755),(942,255046177048793809618980880415),(950,206716307038281),(955,980554900497293909560847351874),(982,968384431541919879),(987,38385793128747474757140497),(988,101167016419380),(989,1585320401322975249),(990,1860043275114045481),(993,1396149423549374502),(999,1071983720276877513),(1009,138003474981060),(1012,1040449724912705683),(1020,544992733879058492),(1034,15302557817),(1042,38387453493357689371549721),(1047,100059920719903),(1081,274853518764904977228000968708),(1123,38387195238940657437827097),(1131,1441187618913443871),(1138,3468379737509561810952),(1143,3383607),(1148,130857387319462),(1153,188574767759422),(1154,138003475005653),(1156,3383679),(1159,69824827285535),(1161,130306355789908),(1163,977365239832674376),(1167,1441187618913329169),(1169,3137889),(1170,4685968444013859700798),(1173,64987179143083960426365063),(1182,29319919473864323361112112),(1189,1720444882952658999),(1193,67101249760377172994998414),(1198,118761551708317),(1204,1035953272043544681),(1210,950360688727212182),(1212,131407076188334),(1219,571992890830938150),(1224,2629929),(1232,1441221704109391903),(1234,8412688192243150422148),(1236,1540300897656692758),(1237,572008833883758630),(1239,117112082825405),(1240,3449129),(1243,120410952949917),(1245,1441221704109449264),(1247,194072325898302),(1249,572010484359241759),(1253,4685909894468985085983),(1259,3579091739246523301948),(1261,1787965337157812228),(1263,8032705751221024315005589015511069),(1265,130857722060849),(1268,15369781412),(1276,3837386676580274069545),(1278,1026939476592099475),(1279,3579051193653321211926),(1280,14508622639546173006970888),(1282,1261038134985170951),(1285,1261048030589820950),(1306,7674633752569565028488),(1310,572010485298987070),(1311,968374535333118072),(1317,8523224525002509770911),(1318,1612398074985766950),(1322,1035937873579024425),(1323,1108012517093875847),(1330,648584321401495593),(1333,15369535652),(1334,8523251547150365376687),(1339,1585336894333091927),(1341,572010483352567839),(1344,118211795779737),(1347,119996218156275477900419097),(1351,3579051193653321211912),(1353,14647012062339038109700),(1354,1720444883154198590),(1355,1261030437598470149),(1357,6004048852978029629298392831410212),(1358,125908377215129),(1361,572008834085142588),(1366,572010485097603134),(1367,1396149973036507155),(1368,1585336894333083677),(1369,1585336894333083733),(1374,1396185707835744278),(1377,130855843766437),(1379,1004420928095117432),(1382,122408425186410819356295234),(1384,4685909891719199383577),(1385,119688342092277903713206338),(1388,572008834085142576),(1389,564567156693471051244406833309),(1392,210015244132399),(1397,262470492148165809933201719312),(1398,3579091739246523285552),(1400,4685909895569302102071),(1413,1071986467176579217),(1414,544975689837912084),(1415,120960709206212),(1416,108312969494662),(1419,1720568580225638479),(1420,207993875794555024665588318212),(1422,99135754568056224505602065),(1424,4685896368825488072733),(1426,1720444883154100286),(1429,7010609527555859144861),(1432,14905446628855839596585),(1437,31434469665959508711882760),(1441,118211795820677),(1442,1860043277261791305),(1443,972891882211819653),(1444,4685864843627626627097),(1445,13023869716791220813832),(1446,314468205850118613582657953800),(1450,7674633752569565028492),(1452,4685968444011913281567),(1455,7969880750134456926341),(1459,8523251547150365376678),(1464,1585320401457192977),(1465,7969898764533436194949),(1472,995348850271772694),(1476,120960977641668),(1483,129757876101316),(1488,977398225181523992),(1490,33249297426092078395867158),(1509,103908144218140),(1513,1108012517094449353),(1525,8191327264457945718919),(1532,4685936917165254303785),(1536,11806335077677747380245),(1538,120960776315027),(1541,1002816059063748984961352482820),(1551,1585336894333091871),(1552,123314344747336099095494722),(1554,89464348038143194538647559),(1557,1040457422434017446),(1571,40877614983828106289944744062851145801),(1574,1867872),(1576,124809335447748),(1578,193520556818509),(1580,252559716987521837668862312452),(1585,125354527105048),(1587,1860180168674123855),(1594,1648378493358686257),(1595,990909029500002437),(1603,1720444883556900943),(1608,13909417045358889328681),(1609,119688342114800850189107244),(1615,14905541226988472623148),(1642,15089819494548301324294),(1645,824246153117728888),(1646,702645112807268373),(1656,572010485164728342),(1657,4685909894469454848025),(1658,15301804117),(1660,125907840344228),(1664,125356540370998),(1669,1950128462002315286),(1673,127007486189734),(1677,696384),(1683,129757070459037),(1685,314467903397401870129397424169),(1691,512560070679870683213390626860),(1695,1130507972356915350),(1697,14905446628856040898589),(1700,1031444175731146949),(1701,125354929758238),(1707,28412155085388391460806675),(1708,15302557780),(1714,1585320400316342301),(1715,1441221704109383721),(1722,990909030104375429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2697948 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3428383251545 0xcbc1948d36824f 0x1cc402b84e909c6 0x17842f18a3d1546) (w 0x1e3404781270be6 0x1cbc5cb839900b2 0x23243d7852f0ac6 0x162c283814d000e)) (q (w 0x34ac466890f069a 0x240d28a9d111a 0x197403082b480b3 0x1ebc0e08b4502c2) (w 0x1d44182809f06a6 0x24c3a3856d0e16 0x24283800d1192 0x164420830b064a))) (q (q (w 0x240d28a9d111a 0x21642c788ab11aa 0xcda007c067001e 0x352402cc0570012) (w 0x158c0ae86630526 0x19e00485d90a5e 0x1041768aaf0d4d 0x1a5c332863d1376)) (q (w 0xd342ef87f90e32 0x27e181866c811f 0x82c1b64127844a 0x4a61a680d3095e) (w 0x1a5c37986ed0eb2 0x1c6438787170e96 0x1da42df85df0062 0x19c4f48765051a)))) (q (q (q (w 0x1dac00381ed0b16 0x1d8c0e6875f0ee2 0x58600780090006 0x3c0b0809f0ead) (w 0x2417041618012 0x24240b682ea82c7 0x5b6257868f11de 0xd340348163064a)) (q (w 0x171c018877f1092 0x19c4f488870b7e 0x223c0b081ed0b16 0x5e600481cd1112) (w 0xbac32c81ef0421 0x23bc30386ed01a6 0xe74138856903aa 0x1fe434786930d2a))) (q (q (w 0xb94002834d06d2 0xbfc1f441998012 0x19a435c83a70d36 0x359407880e70972) (w 0xb2c36184011562 0x1bcc35886ed0146 0x168438787170f32 0x9cc429884f0bbe)) (q (w 0x14cc0cc8bcb10aa 0x140e68477090a 0xdfc2dc806705ca 0xa0c1928031073e) (w 0x16fc2e3816301ee 0x7b42c5854113d2 0x166415e41998012 0xe9c1f1854d08ba))))) (q (q (q (q (w 0x145437986b10972 0x1ec438787170596 0x67c0d784710eda 0x3dc15b819910b6) (w 0xdfc1cf8163064a 0x27a42a085b90b8e 0x7b4299858b00ce 0x5e400481cd08ee)) (q (w 0x8dc28c417982c2 0x15420ccc0090606 0x2415b821700fa 0x5bc010804680fb) (w 0x103c35c864105fe 0x1fe41a38d651562 0x1ac438c863d0796 0x35441587170dda))) (q (q (w 0x1ac4200807d01d6 0x1c3c38b87370de6 0x20dc1bc876d017a 0x20c441d88430ef2) (w 0xc9407b8199000a 0xdfc1cf803102c6 0x15042dc85bf0b8e 0xc2c5806713d2)) (q (w 0x240e6847703da 0x11e004809e8043 0x5840bc810d0041 0x12140e681248043) (w 0x4a4456407d8042 0x1a5c37986ed06ba 0x1e0c38c870f0e2e 0x17144ae85690eda)))) (q (q (q (w 0x27a445084c50c12 0x4740f6800f0e5e 0xf64001802110c6 0xb8203ec00900fa) (w 0x2419d895d0b92 0x8403e8126817b 0x14cc04e40218012 0x38204ec00f00fb)) (q (w 0x242c585d901b2 0x94c13d877e81ab 0x2444482e500d2 0x22406a8a551092) (w 0x3c04e8533039a 0x3340e440898042 0x8b42fa829509b2 0x16c20480eb0136))) (q (q (w 0xb2c136817d00aa 0x51c2ee8477073e 0x2416281030362 0x3a452685ae80b7) (w 0x40c0ff805b161e 0x1bcc162847701be 0x2452a85df0e1e 0xf2c06cc05d013b)) (q (w 0x223c42e810d1092 0x177c41888871106 0x1f40e683a114aa 0x240108089001e) (w 0x1da407e875880fb 0x1d32044c77101aa 0xf643ac83cb013a 0x177c3b8876b000e)))))) (q (q (q (q (q (w 0x1d5c00687690aea 0x8403e80090112 0x2260078765001e 0x9ec0a782070f11) (w 0x94c5868a0b049e 0xf640a180030db6 0x242438c865f0c7a 0xb942ba85df0e1e)) (q (w 0x93c3bd40e18012 0xb94129885504f6 0x50c29980e10012 0x53c50540e187b2) (w 0x18f41ec8143161a 0x15d42ef87190cbe 0x232c10381278012 0x362070c53301c2))) (q (q (w 0x22406383d9001e 0x366004802100fa 0x6ac6a18c9f0ff1 0x1bb41ec814301a6) (w 0x1c6434b8d670e2e 0x1de2094c5750bbe 0x586004825304f6 0x37c3c4805b0321)) (q (w 0x584162805d01b2 0xf640a183cb0252 0x38408685750bbe 0x8403e8089018e) (w 0x18a202ec009001e 0x58600481850a96 0x5843bd8a9704e9 0x43c587837f0472)))) (q (q (q (w 0x2c3450584df01ae 0x50c242850f183e 0x1c6432f863d07b2 0x1c5c376870f1212) (w 0x1e620b0c5750bbe 0x20ac4298161013a 0x17406380e107b2 0x3c06380e1021a)) (q (w 0x17603e80210112 0xc9419d80f90f1d 0x216c16280d905c2 0x17401588431196) (w 0x121406380e1021a 0x2241ec8143001e 0xae004802100fa 0x23c129827b0f09))) (q (q (w 0xb941ec81430aea 0xb9a02ec84f0012 0x16a40ec867513c6 0x654170837f1a92) (w 0x13dc19d81911a4e 0x2406f858b0aea 0x6ac1a7803e811f 0x35c0478785152e)) (q (w 0x1dc2428b0d02aa 0x18f434b83d90286 0x1c5c35887190cbe 0x22c445c85750bbe) (w 0x213c00482c5018e 0x22c4091805d106e 0x2fc00780c71172 0x177c38789090056))))) (q (q (q (q (w 0x8403e85750112 0x2414018402b8006 0x4a43c1803f89ee 0x47401081dd0006) (w 0x131424281250b16 0x22b4007802b039a 0xac45080030056 0x3c3b740218006)) (q (w 0x31435c402b8042 0x181c3768a951aca 0x1a5407380f11212 0xda4085868f0d26) (w 0xc40b1878d064a 0x23242df85c70b3e 0xd342c5806713d2 0x140f688cd10b2))) (q (q (w 0x240e6888d008e 0xac023884111aa 0x17601088b70042 0x76418a8097130d) (w 0x15b45a682a905c6 0xd3410386af022a 0x53a033c00900ee 0xc9408584af1322)) (q (w 0x1abc13d878d00ce 0xb94103834d04a6 0x21dc466800f0a66 0x2354015885900ee) (w 0x223406a88c90ada 0x2402e8021039a 0x117413485b480cf 0x1ebc28789c30b86)))) (q (q (q (w 0x1cc402d81950b52 0x349c13b83990bc6 0x13dc19d81910062 0x162c0158859001e) (w 0x354464856d11aa 0xb1402e81cd111a 0x2401080671082 0x9a422e802c80fb)) (q (w 0x178c1cc89c30e62 0x162c2f98b0f0bc2 0x43c04b402d91aa 0x275c0fd84a30b3a) (w 0x1d1c01684df0706 0x71428783530162 0x21dc466800f0f5e 0xac42c805d00ee))) (q (q (w 0x232446a81cd111a 0x37c03e878d01aa 0x840338841058a 0xae4066402d8012) (w 0x102404d822d0392 0x16bc0a2817d00aa 0x13cc0748ac7015a 0x16c08181b10926)) (q (w 0x37c0fa8a3f005a 0x17423b800f05c2 0xb142ee80d5039a 0x1f401080671082) (w 0x359408b402d8012 0x1bc4224817f1562 0x18f448486610d2a 0x15b431986390c76))))))) (q (q (q (q (q (q (w 0x275c2cf826680ab 0x2262878353021e 0x2243d7805b135d 0x282c06f802d064a) (w 0x1e3402a8a9702ae 0x19c42082c500fa 0x3c06a88d51192 0x1dc43b88cd08ee)) (q (w 0x2234015885900ba 0x22dc0048021039a 0x1764318402b8042 0x231c04f8840805b) (w 0x1cbc464405b8012 0x22dc00481ed00b6 0xac455800f0ede 0x8442c88d50042))) (q (q (w 0x10cc1c986b880b7 0x1762838877119a 0x76c04b8c9f1545 0x18f40d58d6702ae) (w 0x1d6c4ef86f10d2e 0x233428383af0866 0x1e3446a807710ee 0x734446858b007e)) (q (w 0x3c3b781cd098a 0x8442c802b1156 0x3e01088b700b6 0x5d451a86cb0abd) (w 0x7044a9831b0202 0xae2cc86728043 0x1ea202dc0090275 0x101a033c4df094e)))) (q (q (q (w 0x1f6004800f0612 0x22600481ed0345 0x236075808d045d 0x3aa044c07d0111) (w 0x1fa43a4803d031e 0x2429785d90716 0x21fc07e8896811f 0x4d43d04097913e)) (q (w 0x26ac27e850f0962 0x15ac10389f9074e 0x173c44f8897069a 0x11bc04784bf001e) (w 0xac387409b801e 0x21fc04b81a70142 0xae004800f113e 0x15a04bc0d30691))) (q (q (w 0x169c16c809d899a 0x9fc050872f0ac6 0x27e004858b001e 0x26c23785cf0055) (w 0x1b3c144402b801e 0xe5c0978171096a 0x33e453585b90b8a 0x26e00484bf13d2)) (q (w 0x2b63a386170209 0x26c0fa812f02d2 0x98430840bf8012 0xffc144815b08fe) (w 0x162c04a8475071e 0x4bc0568009097e 0x81c04d81f505b2 0x2446a808f1192))))) (q (q (q (q (w 0xb842e389e8815b 0x25a06ac33b018f 0x184a06bc6970dda 0x25c35b86e90702) (w 0xd3455684e70692 0x31e00480c681b3 0x342070c20709ea 0x16dc23680cf02be)) (q (w 0x17cc00882b90176 0x2ee0e1829b032a 0x2ec067c4df094d 0x2c644680b10e8e) (w 0x2cc27c8ac70041 0x17d407580bb010e 0x14cc00b80b10f5e 0x4bc16c81f30b16))) (q (q (w 0x110c3a380e103ea 0x27c46482070ada 0x210446a834d111a 0x118421640218012) (w 0x6cc374818b0702 0x359c06c83290d6e 0x12bc1a481ab012e 0x21e1a68aad09ce)) (q (w 0x1bb411e80d30685 0x1a4c34a88ef1362 0x1e342cf80870d1e 0x15b407081d90042) (w 0x27c44688c9040e 0x210446a834d015a 0x14cc015889d119a 0x860448005001e)))) (q (q (q (w 0x1d41588b4b0f75 0x169c07b809c80eb 0x81c05f88d4812f 0xa2204ec08f1192) (w 0x11d419283ff0e46 0x6840e38987012a 0x1d1a04ac009097e 0x2543d781c10f6e)) (q (w 0x23242448207013a 0x235404781f5069a 0x1ea047c0090136 0x15b403a87470386) (w 0x137c13f88c9040e 0x1d0c0fa85a301d6 0x223439e833b0f72 0x1ee004858b001e))) (q (q (w 0x1a4c0e089b11535 0x21c3d78747025e 0x129c03a81d903ea 0x81c2b680e10b3e) (w 0xd3444688cd0a66 0x3c44e84e711aa 0x1d6004807b0f1a 0x9fc0508563012d)) (q (w 0x23c2c580751192 0x3c010802b1082 0x14840048089000a 0x860078407001e) (w 0x84015c00f07e5 0x3da010c02110b2 0x23429f8081002a 0x7b42aa872f13d2)))))) (q (q (q (q (q (w 0xfb200ac07d0012 0xd342ef8c910aee 0x26ac11a8ad880eb 0x11bc1a6850700ea) (w 0x125c00a8153001e 0x840718021001e 0x8400781ac802b 0x21640158015802a)) (q (w 0x5b43454015802a 0xb8444f834d064a 0x1cbc4f488970b8e 0x173c00481ed001e) (w 0x227a010c00f08de 0x1d623785cf15a2 0x1ee19d84e50be5 0xdcc008407d8012))) (q (q (w 0x30ac3e7838b0d8e 0x21fc2b5889702ba 0x1f43c0824f00d2 0x227c29989131132) (w 0x5ca03ec009001e 0xe9c43f869708d6 0x27e409385990e32 0x15ac10384f10bbe)) (q (w 0x1e84299815d112e 0x137c51e84fd0b42 0x84129889100fa 0x227c1a6800500ea) (w 0x21e00a814d001e 0xe2c2d380590021 0x14bc2ec85630f9e 0x1a443f856b112e)))) (q (q (q (w 0x21c1998781049e 0x224444f889900fa 0x1d40108253000a 0x2400a814d001e) (w 0x81c58b8c748043 0x26ec598834306aa 0x8202cc7070db6 0x86007846f0b9e)) (q (w 0xaa03ac00f1095 0x2acc1ef40218042 0x240f680d48057 0x137c2c5807a80fb) (w 0xf5c0c4407b8012 0x116a043c463063a 0x22c0ad80b90b62 0x21c3a385950086))) (q (q (w 0x149c29684fd0a16 0x23541a68aad119a 0x349c310800f113a 0x10e004833b0b16) (w 0x26ec50282590685 0x9434b86650c7a 0x232410380430de2 0xcec466889d00a2)) (q (w 0x3c46a862f0f5e 0x1a5402c40438012 0x18cc31d88ef1212 0x14941f5802b159a) (w 0x144c569402b8a4e 0x2cc44ed823501de 0x2abc50282590686 0x18f448486ad1376))))) (q (q (q (q (w 0x1bac01286970cca 0x223401586f10dce 0x1d0c46a834d0086 0x94c03d80291156) (w 0x1f4466800f113a 0x540a680051082 0x8442c80090042 0x27a42e283ee8057)) (q (w 0x22ac0f680438b16 0x2a2028c00919e6 0xc4c06d816f00d6 0x185454789ff033a) (w 0x142c5758429084a 0x139c31785270a5a 0x1661a68189155a 0x18f41a48aaf1815))) (q (q (w 0x1bc401286970cca 0x23341ec805100b2 0x139c31787af069a 0x2af2012c00f113a) (w 0x26ec570866b1526 0x1a1c393832f0652 0x65c27f810b0d2a 0x22744668025111a)) (q (w 0x210442c88d5001e 0xac66e878d000a 0x3c44e8015029a 0x2416f40158042) (w 0x9600482dc8043 0xb1a015c0090589 0x240f940518012 0x1ae00481f480b3)))) (q (q (q (w 0xcea03dc00905b1 0x2419c407d8012 0x2260048486810f 0x3da045c0090955) (w 0x242fa408d8012 0x256004825a811f 0x2c6204bc0090c51 0x240c3409b8012)) (q (w 0x27e00486ce813b 0x1c2a050c0090df5 0x240cd40a98012 0x2c60048710815b) (w 0x1c8a059c0090e39 0x2438a40b98012 0x2fe00480de8177 0x160a006c0090019))) (q (q (w 0x242d540d58012 0x36e004865681b3 0xc1206fc00904f5 0x2418440e18012) (w 0x3de00481ea81cf 0x157207cc0090605 0x2418540fd8012 0x42e004862a8203)) (q (w 0x1262086c0090259 0x240f241178012 0x48e0048148823b 0x165a092c0090261) (w 0x2429e41278012 0x4be0048444825b 0x592004c00903c5 0x172a098cb730256)))))))) (q (q (q (q (q (q (q (w 0x5445b8015001e 0x60a023c047002b 0x1640f487a1019e 0x3f4075808d0112) (w 0x2a407082bb021a 0x227c00a85dd092e 0x2cc2054c00f1126 0x15ec2a98c87076e)) (q (w 0x21fc23a85b50b32 0xa9c15880770e7e 0x40c0ff823d047e 0xac0ec8059184a) (w 0x15ac172849701fe 0x340078897008e 0x2c2c43f410d802a 0xa5414e873f0252))) (q (q (w 0x23448f87810206 0x31c192807d010e 0x1bcc48487a1021a 0x1c3c1e586970cbe) (w 0x2a43b085df0e32 0x125c07f802b1126 0x15ac44f885f05ca 0x340078897008e)) (q (w 0x3c2998913002a 0x173c043c00f113a 0x6c425387ae8153 0x234273808900b2) (w 0x2c400480fd0f1a 0x5404385dd01c2 0x16a40ca4009916e 0x49c1c1801109be)))) (q (q (q (w 0x16d43a385990b2a 0x162c02382a70562 0x5c310850f06a6 0x1dda00bc53300fa) (w 0x166c30386ed150e 0x26845ac86930d2a 0x2261a98aad0a1e 0x5c3c684e7094d)) (q (w 0x125c07f80470112 0x232443b808705ca 0x2d200bc015001a 0x13c21e8419017e) (w 0xa7411689790b5a 0x1d1c23a80b70b6a 0x3401582a70562 0x13e2c58047002a))) (q (q (w 0x3ac2188b2b00ad 0x13ea05bc02b011e 0x14d456380130196 0x162c00783fb087a) (w 0xac17d807b016e 0x1ac0d881470bba 0x11d400a804300b2 0xae414e85b48027)) (q (w 0x11d400983c5045a 0x3403080710e8e 0x164081858b008e 0x280400a802b0086) (w 0xbec03d80b719ba 0x40c0d881ff009e 0x10c0ec805900d6 0xac00b87af028e))))) (q (q (q (q (w 0x22dc00a85dd008e 0x4e04380090ede 0x18f40878cd50d31 0x129c394851f1842) (w 0xda428783110626 0xd4c43b888d01ca 0x42402a8094802f 0x359c1b482ad002e)) (q (w 0xd4c07280890b3e 0x5e446807710ee 0x13e40528b550329 0x1b40df812708e6) (w 0x10e00a81470b16 0x33743c680550d31 0x1dbc446807710ee 0xac40218746809f))) (q (q (w 0x40a021c047054e 0xac59d81ff017e 0x2324446856d00ee 0x1560238015001a) (w 0x2fc0b1806b016d 0x1f402180550682 0x131c00b87af009e 0x11c015800f0026)) (q (w 0x2324172849701fe 0x1dbc45b8015001a 0x2605480870012 0x2600480a911a9) (w 0x4e066846d0121 0x5e004800f0a41 0x141c63382c3088d 0x359c0d588931212)))) (q (q (q (w 0x1c3c38b86970dda 0x2c43c085df0e32 0x11c2b58899002e 0x54007800d112e) (w 0x3c44e8761113e 0x10e00b8029000e 0x9a412180710941 0x27a42da81d9054e)) (q (w 0x17dc2df85e30b32 0x13e023800f0be6 0xc9403e87030f01 0x14ac26f845d009e) (w 0x217c44c850714ee 0x1c3c48487190cbe 0x242ef87170dda 0x3400788970ad6))) (q (q (w 0x244c4498047002a 0x3c44e889f0a66 0x5c0148043002e 0x346a006c0750013) (w 0x2d2004c00d0012 0x71c115807f04ba 0x363d680831256 0x97c18b81f901b5)) (q (w 0x24364809f0302 0x2fac22b800c801f 0x11a400780eb0272 0x58a006c6cd1686) (w 0x2c30085bd0bde 0x344d28a81006e 0x11dc36484ed01d2 0x1734420400b8012)))))) (q (q (q (q (q (w 0x2422e89cb1072 0xa042d48056801f 0x92c2f785eb0b6a 0x3c2f7816300a2) (w 0x3e26f882f0a1e 0x3c3d385cd0f5d 0x344d28037006a 0x2a0407384ed01d2)) (q (w 0x242a184770d92 0x26942f7810a801b 0x1b24074847701da 0x17bc06c400f8012) (w 0x1b24007800b0272 0x21442e688588017 0x12f40068009001f 0x5603386c8801b))) (q (q (w 0x1e5a00bc0cf0d91 0xf8427e801715e2 0x137c00a85d90792 0x1e6200ac6c901d2) (w 0x3400a882b0c36 0x183c26d86c909be 0x1764097400d8012 0x11dc25e895d0016)) (q (w 0x2e004800d0c1e 0x5ea006cbd30021 0x2462680090016 0x562e6889c8017) (w 0x2e004800b1ab1 0x352c00485a11a01 0x19404b40178012 0x3ec0c68d57111a)))) (q (q (q (w 0x18bc350802302a2 0x8cc347863311ae 0xd34088850f137e 0x1400b88410f5e) (w 0x20ac2d08798802f 0x20d42d087a28047 0x20cc2d087a0806b 0x2c0118035002e)) (q (w 0x3ca005c009189a 0x4cc07481930b9a 0x318c36484bd01ce 0x16f405040178012) (w 0x4d45af89a5007a 0x11dc54086cd097a 0x5c63180238012 0x5e00488150012))) (q (q (w 0x1d1c21380f51349 0x23243de868f020a 0x8c56380e7027e 0x11dc5d086cd026a) (w 0x210444e876f069a 0x5ea00bc009002e 0xe5401c40238012 0x70409580ab01ee)) (q (w 0x4c40b3811d037a 0xd626080990da6 0x2400780170045 0x22141ab8744802f) (w 0x58a011c5cd0012 0x23e40b580399622 0x13f42cc802312d2 0x1f0c077835503fe))))) (q (q (q (q (w 0x2b8436d826f012a 0x199448489bb06d2 0x11dc38c870f0d2e 0x241bf8133069a) (w 0xf3c52b805e8047 0x4407580af04a2 0x3164016801f004e 0xbac083811503fe)) (q (w 0x18f43118d0b155e 0xaac2ec834d0cca 0x5ac2e38038804f 0xe9c27e85990aae) (w 0x1ca41f28b7107e2 0xdfc23b86b30de2 0x26ea01cc5d908ca 0x1cc01c8697004e))) (q (q (w 0x1d144b4876d08ca 0x8c2e685df110a 0x26dc0c88adb037e 0x61404784f700fa) (w 0x240998477013a 0x1b6c03486508047 0x242ef870f1212 0x10405382ea804f)) (q (w 0x2c94060403d869a 0xf433281cf0e52 0x26ec1b4826f0652 0x242e688bd069a) (w 0x3c40228872807b 0x2abc17582ed07e2 0x1a5447789090146 0x22f4442803d0d1e)))) (q (q (q (w 0x25a40e585430b9a 0xd340998023004e 0x146808009013a 0x7c04d40238012) (w 0x18f421181570746 0x181435986b5022a 0x2c74280850b0d02 0x6fc3a385c308ca)) (q (w 0x64456d804906fe 0x11dc0c284f7136e 0x9e004888d119a 0x76c0aa80011525) (w 0x2b846a184150cd6 0x9bc332863d155e 0xd341b483291376 0x34c5708d428003))) (q (q (w 0x26ec00086f1007b 0xa1a020c34d06d2 0x30046a185270b12 0x28c0698d6501e2) (w 0x1c9c33280438dda 0x9c3c680410e52 0x26ec099888d119a 0x1061a68369064a)) (q (w 0x44075825107b9 0x45462c802d003e 0x342c55787c3020e 0xaac04a80390cca) (w 0x2b6c02481bf0e8e 0x23c27b89b70322 0x9bc4668477030a 0x23042b288c9064a))))))) (q (q (q (q (q (q (w 0x241a68133111a 0x40218726805b 0xd341b489bb0cca 0x1bc4394803c8003) (w 0x104016878d0002 0x223446689bb06d2 0x9a000c34d0266 0x3140f3402780fa)) (q (w 0x1bb40518d6501e2 0x2dc434283e4805b 0x1d1c08385d908ca 0x15940df81551192) (w 0x9c56d804906fe 0x13dc03e89b70322 0x1bb4557802d0f1a 0x1a5447786ad0c0e))) (q (q (w 0x2234000868f0d26 0x2334460834d0266 0x1423b80231082 0x240058017013a) (w 0x240bd80091ab2 0x2e27b8ada8003 0x60048001001d 0x2e004807d0015)) (q (w 0x600480011899 0x3e004805b18c5 0x941928a7b1a95 0xac007809d01f2) (w 0x3e405d40178012 0x51c2ee800f013a 0x82007c0170012 0x28fc05d401781ee)))) (q (q (q (w 0x1dbc04e80f9002e 0xac2ee800f00b6 0x92007c0090002 0x6c417b8215011a) (w 0x8607c802b022e 0x3e004800f02f5 0x5c07581410175 0x177401580f90246)) (q (w 0x240078c4c8047 0x8c04e8758801f 0x3c427884d00b6 0x89a000c0090002) (w 0x173c000400f81ce 0xdb406181548047 0x26fc34786330a56 0x3ba013c34d0466))) (q (q (w 0x33d2016c52b1246 0x600480010046 0x8e05c810b01d5 0x230201cc03703f1) (w 0x1dba01ec009076a 0x3aa020c0e701c6 0x123c60282d70782 0x13043698c770bca)) (q (w 0x103c32781a88087 0x1b545d2828f041a 0x15943ae859f08ca 0x10c4468249075a) (w 0x138c27489c308ba 0x14283849709be 0xd343c688cd05ca 0x43d7812110b2))))) (q (q (q (q (w 0xf43d7812119e2 0x4001804101be 0x11604680228087 0x740e08483146a) (w 0x14ac5b8845d0e8e 0xd44468b450dce 0x10428380030086 0xc3b780090002)) (q (w 0x401e8029002a 0x231c1ae8858806b 0xd60008497006a 0x23402b80510049) (w 0xf4a00cc019023a 0xabc2ad82f50872 0x24f414182190b4e 0xc94046802d124a))) (q (q (w 0x1d1c011888d08ca 0x6400e80810132 0xc42c88c9069a 0x10401a8507092e) (w 0x356200cc0090002 0x643b7401d8012 0x4014801d0006 0x125c56881dc8033)) (q (w 0x10fc33c401d8052 0x14ac1598c551352 0x9bc14589bf1206 0x20941a682f9004e) (w 0x141c46688591692 0x7408c82e5000a 0xa5a002c0010032 0x87c48b40198012)))) (q (q (q (w 0x1ebc00788c906a6 0xc9404680210166 0x2c40928101026e 0x6442c876f1082) (w 0x1400085070052 0x2142d98256801f 0x9604680230be6 0x16d404285ed0045)) (q (w 0x9415b82a104ae 0x374160804a8047 0xeb42b280eb09b2 0x131444689fd091a) (w 0x53417b89750046 0x75c00b80df1182 0x45c056802b092e 0x112011c00901f2))) (q (q (w 0x9e07c82150436 0x33c422e84df0045 0x1ebc0e281131386 0x21640a685070042) (w 0x75c01380f901be 0x92010c001092e 0x124a011c0570bc6 0x1bc23d8c0507ea)) (q (w 0x8e01182b704ae 0x196437b803b041d 0x159406986d10296 0x223412489fd075a) (w 0x149c26f8023098a 0x41c3138cdb0dce 0x21dc0a685070042 0x45c42c88c1119a)))))) (q (q (q (q (q (w 0x37c3c6802b002e 0x125c0eb802701f2 0x5e00488410002 0x14c02682c101a1) (w 0x27f45b8814b0e8e 0x117401184c5111a 0x33c40e2852b09be 0xbf40d886e7020e)) (q (w 0x23242ed8b6702ee 0x3e406f8027002e 0x21040eb81170056 0x1428384970032) (w 0x24000800f029a 0x58c12e81f8800b 0x3e26185ef0452 0x3a468983bf08d2))) (q (q (w 0x16ec2de848f096e 0x164c0fc40178012 0x1b1401f80bd0033 0xe3400640218012) (w 0x123c24a85c508f2 0x171c5a3800e801b 0x344c1df8bd308d2 0x2400b800d01d2)) (q (w 0xb942608bf91192 0x12542c98038801b 0x2427b803f017a 0x58c0968018801f) (w 0x2c2e085c90062 0x6f4004807d09ee 0x1ca406b87268017 0x2234005878d1296)))) (q (q (q (w 0x141c48787af001a 0x2e0008003119a 0x31dc006c1071701 0x340b340178236) (w 0xa7c623400d892a 0x124c5c485bb0026 0x17bc15c80e10056 0x23446080930e8e)) (q (w 0x24001888d0202 0x56406489c28027 0x292c0598a6d0f5e 0x223400680131192) (w 0xdc019802f002e 0x354045808d03f2 0x210401580e10202 0xc42c876f0016))) (q (q (w 0x40028507000e 0x1a943c640078012 0x33cc1a6868f0c66 0x94c42c823301be) (w 0x534172801d0232 0x6c13e86b88017 0xe12006cc550052 0xfd42cc827914ca)) (q (w 0x4431087e31586 0x164c08f8d270062 0x4e01084f700fa 0x15f436a84810e8d) (w 0x441d384530936 0x18842c885b307f6 0xbc3f18b890062 0x141c00981f9006e))))) (q (q (q (q (w 0x4e00484f70006 0x247c0ff8991047d 0xc43a38d3f00e2 0x9ac2c98213012a) (w 0x23340fc8cdb04ba 0x58c0ec84f7030a 0x5e004802b00fa 0xc641d3809b11c9)) (q (w 0x18843a383fb00e2 0x4b40178b89037e 0x1ebc00b801f006e 0xd041a98351068e) (w 0x150c43b80290026 0x18c00188c10ace 0x76427b81850a0e 0x24015807d02c6))) (q (q (w 0x2bb41a385848027 0x234381828313ae 0x1d1a00bc507064a 0x441fa813d04f2) (w 0x17843f18905147a 0x5c2c9811f0be6 0x21dc46685070866 0x1e402e40198006)) (q (w 0x18841d983fb074e 0x7e401b802f1712 0x159c2a185070032 0x6600480031182) (w 0xab4197870315d9 0xca4649401b8a0e 0x6426f89d70706 0x233400d85070866)))) (q (q (q (w 0x19aa00cc00310ee 0x6400ec351068e 0x10cc00b81630036 0x21dc28380130f1a) (w 0x4e0158003119a 0x2e242c88bd306ed 0xdc6ba803118a2 0x13dc2ed81f903be)) (q (w 0x24015807d02c6 0x2f4c36b8010802f 0x349c01885bf0b82 0x1f427b80170b26) (w 0x2a5400640118bb6 0x12b448486070dda 0x359c34786930d2a 0x141c3ad8b210cd6))) (q (q (w 0x10cc00d801d0036 0x3646688770a0e 0x125c00980111191 0xc006878d029a) (w 0x131400740118002 0x2104006878d0022 0x40a684970006 0x340018858801b)) (q (w 0x1400080070016 0xc00a83c68007 0x2400084970052 0xc1ba80008007) (w 0x400488c28003 0x446a40038b9a 0x6 0x0))))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h44 h58 h74 h116 h120 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u126 (R u120 Z3292 120) 126) 128)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2697948 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4025 u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,Z941,(R Z1870 u116 116),Z3318⟩,⟨⟨Z175,Z4104,Z175,Z175⟩,Z1128,(R u121 Z2109 121),Z3570⟩,⟨Z480,Z1393,Z2385,Z3820⟩,⟨(R Z668 u69 69),Z1723,(R u101 (R u85 Z2736 85) 101),Z3950⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4043,(R u1 Z36 1),(R u1 Z36 1)⟩,Z979,(R u101 (R Z1904 u69 69) 101),Z3390⟩,⟨⟨Z286,(R Z4124 u112 112),Z286,Z286⟩,(R u85 Z1170 85),(R (R Z2195 u44 44) u59 59),Z3641⟩,⟨Z531,(R u85 Z1493 85),(R (R Z2432 u112 112) u127 127),Z3880⟩,⟨Z724,Z1760,(R Z2829 u56 56),Z3970⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4062 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1014 u28 28),(R u37 Z1962 37),Z3449⟩,⟨⟨Z353,(R Z4145 u124 124),Z353,Z353⟩,(R u120 Z1227 120),Z2264,Z3672⟩,⟨Z554,Z1553,(R (R Z2593 u116 116) u122 122),Z3908⟩,⟨Z808,Z1798,(R u121 Z2940 121),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,(R u85 Z1064 85),Z2022,Z3512⟩,⟨(R u65 Z449 65),(R (R Z1339 u74 74) u122 122),Z2330,Z3749⟩,⟨(R Z612 u74 74),Z1596,Z2646,Z3929⟩,⟨Z899,Z1837,(R u126 (R u121 Z3137 121) 126),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4029,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z946,(R u37 Z1878 37),Z3323⟩,⟨⟨Z179,Z4108,Z179,Z179⟩,(R u21 Z1132 21),(R (R Z2139 u41 41) u44 44),Z3579⟩,⟨Z513,Z1434,Z2389,Z3825⟩,⟨Z681,Z1728,(R (R Z2775 u56 56) u62 62),Z3954⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4049 u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z983,(R u37 Z1909 37),Z3417⟩,⟨⟨Z291,Z4128,Z291,Z291⟩,Z1187,Z2204,Z3651⟩,⟨Z538,Z1503,(R (R Z2459 u16 16) u64 64),Z3886⟩,⟨(R Z749 u16 16),Z1770,(R u120 Z2842 120),Z3974⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4067 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1026,(R u37 Z1972 37),Z3458⟩,⟨⟨Z400,(R Z4151 u124 124),Z400,Z400⟩,(R u121 Z1271 121),Z2276,Z3710⟩,⟨Z558,Z1558,Z2604,(R Z3917 u127 127)⟩,⟨(R (R Z829 u96 96) u112 112),Z1808,(R u121 Z2944 121),Z3992⟩⟩,⟨⟨⟨Z152,(R Z4086 u112 112),Z152,Z152⟩,(R u85 (R Z1075 u69 69) 85),(R u120 Z2043 120),Z3519⟩,⟨Z462,(R (R Z1362 u25 25) u28 28),Z2344,Z3759⟩,⟨Z616,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2655,Z3933⟩,⟨Z922,(R Z1843 u44 44),(R u128 (R u126 Z3188 126) 128),(R Z4011 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4035 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,Z959,(R u101 Z1889 101),Z3328⟩,⟨⟨Z183,Z4114,Z183,Z183⟩,(R u21 Z1143 21),(R (R Z2167 u74 74) u122 122),Z3615⟩,⟨Z518,(R u21 Z1449 21),Z2394,Z3860⟩,⟨(R Z693 u16 16),Z1751,(R u126 (R u120 Z2793 120) 126),Z3962⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4053,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u101 Z1936 101),Z3428⟩,⟨⟨(R Z323 u5 5),(R Z4134 u112 112),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1199,Z2218,Z3658⟩,⟨Z543,(R Z1525 u62 62),Z2537,Z3899⟩,⟨Z771,Z1775,(R u128 (R u120 Z2894 120) 128),(R Z3980 u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4071 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1037 u116 116),(R u101 Z1996 101),Z3488⟩,⟨⟨Z404,(R Z4160 u127 127),Z404,Z404⟩,Z1288,(R u101 Z2310 101),Z3721⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1562,(R (R Z2618 u49 49) u59 59),Z3921⟩,⟨(R u85 (R u65 Z862 65) 85),Z1812,(R u58 (R u57 Z2950 57) 58),Z3996⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u21 Z1081 21),Z2050,Z3525⟩,⟨Z470,(R (R Z1366 u28 28) u59 59),(R u126 Z2365 126),Z3764⟩,⟨Z645,Z1659,Z2662,(R Z3939 u127 127)⟩,⟨Z926,Z1848,(R u126 Z3204 126),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u101 Z1895 101),Z3339⟩,⟨⟨Z187,Z4118,Z187,Z187⟩,(R u85 Z1166 85),Z2188,Z3620⟩,⟨Z522,(R u85 Z1482 85),Z2408,Z3864⟩,⟨(R Z720 u74 74),Z1755,Z2806,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4057,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1008,Z1958,Z3436⟩,⟨⟨Z335,(R (R Z4140 u112 112) u127 127),Z335,Z335⟩,(R u120 Z1218 120),Z2222,Z3665⟩,⟨Z547,(R u126 Z1544 126),(R (R Z2588 u116 116) u122 122),(R Z3903 u96 96)⟩,⟨Z775,Z1788,(R u121 Z2936 121),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4076 u96 96) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1041 u116 116),(R u101 Z2000 101),Z3505⟩,⟨(R u1 Z411 1),Z1325,(R u101 Z2320 101),Z3742⟩,⟨Z598,Z1571,(R Z2642 u116 116),(R Z3925 u96 96)⟩,⟨Z883,Z1818,(R u121 Z3039 121),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4098 u124 124),Z164,Z164⟩,(R u85 Z1108 85),(R u121 Z2096 121),Z3551⟩,⟨Z474,Z1389,(R u126 Z2375 126),Z3792⟩,⟨Z656,(R u101 (R u65 Z1698 65) 101),(R Z2669 u56 56),Z3945⟩,⟨Z932,Z1866,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,Z943,(R u37 Z1873 37),Z3319⟩,⟨⟨Z176,(R Z4105 u112 112),Z176,Z176⟩,Z1129,Z2112,Z3572⟩,⟨Z481,Z1422,Z2386,Z3821⟩,⟨(R Z669 u69 69),Z1724,(R u101 (R u85 Z2742 85) 101),Z3951⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4044,(R u1 Z37 1),(R u1 Z37 1)⟩,Z980,Z1905,Z3399⟩,⟨⟨Z287,Z4125,Z287,Z287⟩,(R u85 Z1171 85),(R (R Z2196 u41 41) u59 59),Z3642⟩,⟨Z532,Z1496,Z2437,Z3881⟩,⟨(R Z746 u16 16),Z1761,(R Z2830 u56 56),Z3971⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4064 u127 127),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1015 u28 28),(R u37 Z1969 37),Z3451⟩,⟨⟨Z372,(R Z4147 u127 127),Z372,Z372⟩,(R Z1229 u96 96),(R (R Z2272 u112 112) u124 124),Z3689⟩,⟨Z555,Z1554,Z2594,(R Z3909 u112 112)⟩,⟨Z814,Z1799,(R u121 Z2941 121),Z3989⟩⟩,⟨⟨⟨Z149,Z4083,Z149,Z149⟩,(R u85 Z1066 85),Z2026,Z3514⟩,⟨(R u65 Z450 65),(R (R Z1340 u74 74) u122 122),Z2333,Z3752⟩,⟨(R Z613 u74 74),(R (R Z1601 u96 96) u127 127),Z2649,Z3930⟩,⟨Z908,(R Z1839 u44 44),(R u126 (R u121 Z3138 121) 126),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4031 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,Z954,(R u37 Z1879 37),Z3325⟩,⟨⟨Z180,Z4109,Z180,Z180⟩,(R u21 Z1133 21),Z2154,Z3602⟩,⟨Z515,(R (R Z1442 u96 96) u124 124),Z2390,Z3830⟩,⟨Z688,Z1737,(R u126 (R u120 Z2790 120) 126),Z3956⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4050 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,Z984,(R u37 Z1910 37),Z3424⟩,⟨⟨(R Z297 u69 69),(R Z4130 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1190,Z2205,Z3652⟩,⟨Z539,Z1511,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3896⟩,⟨Z751,Z1771,Z2851,Z3975⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4068 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R u101 Z1985 101),Z3460⟩,⟨⟨Z401,(R Z4153 u127 127),Z401,Z401⟩,(R u121 Z1274 121),(R u37 Z2285 37),Z3715⟩,⟨Z560,Z1559,Z2613,Z3918⟩,⟨Z830,Z1809,(R (R u121 Z2945 121) u122 122),Z3993⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,Z1076,Z2044,Z3521⟩,⟨Z463,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2354 u62 62),Z3760⟩,⟨(R Z617 u74 74),(R (R Z1630 u16 16) u64 64),Z2656,Z3934⟩,⟨Z923,(R Z1844 u44 44),(R u128 (R u126 Z3198 126) 128),(R Z4012 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4036,(R u65 Z25 65),(R u65 Z25 65)⟩,Z962,(R u101 Z1891 101),Z3331⟩,⟨⟨Z184,(R Z4115 u112 112),Z184,Z184⟩,(R u21 Z1144 21),(R (R Z2168 u74 74) u122 122),Z3616⟩,⟨Z519,(R u21 Z1455 21),Z2395,Z3861⟩,⟨(R Z694 u16 16),Z1752,(R u126 (R u120 Z2794 120) 126),Z3963⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4054,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u101 Z1937 101),Z3432⟩,⟨⟨Z331,(R Z4135 u112 112),Z331,Z331⟩,(R Z1205 u56 56),Z2219,Z3660⟩,⟨Z544,(R u126 Z1533 126),Z2541,Z3900⟩,⟨Z772,Z1782,(R u128 (R u120 Z2900 120) 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4072 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1038 u116 116),(R u101 Z1997 101),Z3496⟩,⟨⟨Z405,(R Z4161 u127 127),Z405,Z405⟩,Z1305,(R u101 Z2311 101),Z3722⟩,⟨(R (R Z589 u28 28) u44 44),Z1563,(R Z2619 u59 59),Z3922⟩,⟨(R u85 (R u65 Z868 65) 85),Z1813,(R u58 (R u57 Z2954 57) 58),Z3997⟩⟩,⟨⟨⟨Z159,Z4092,Z159,Z159⟩,(R u85 Z1103 85),(R u120 Z2053 120),Z3545⟩,⟨Z471,Z1372,(R u126 Z2372 126),Z3784⟩,⟨Z647,(R u37 (R u1 Z1666 1) 37),Z2663,Z3940⟩,⟨Z927,Z1853,(R u126 (R Z3209 u122 122) 126),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4040,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1896 101),Z3341⟩,⟨⟨Z191,Z4119,Z191,Z191⟩,(R u85 Z1167 85),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3632⟩,⟨Z525,(R u85 Z1487 85),Z2421,Z3866⟩,⟨Z721,Z1756,Z2823,Z3967⟩⟩,⟨⟨⟨Z88,Z4058,Z88,Z88⟩,(R Z1010 u28 28),(R u37 Z1959 37),Z3437⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,Z1220,Z2251,Z3666⟩,⟨Z548,(R u126 Z1545 126),(R (R Z2589 u116 116) u122 122),Z3904⟩,⟨Z776,Z1791,(R u121 Z2937 121),Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4078 u96 96) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,Z3506⟩,⟨(R u1 Z417 1),(R Z1336 u122 122),(R u101 Z2322 101),Z3743⟩,⟨Z601,Z1572,(R Z2643 u116 116),Z3926⟩,⟨Z894,Z1824,(R u121 Z3040 121),Z4001⟩⟩,⟨⟨⟨Z172,(R Z4101 u127 127),Z172,Z172⟩,(R u85 Z1109 85),(R u121 Z2100 121),Z3563⟩,⟨Z475,Z1390,(R Z2377 u112 112),Z3793⟩,⟨Z657,(R u101 (R u65 Z1703 65) 101),Z2700,(R Z3946 u96 96)⟩,⟨Z933,(R Z1867 u116 116),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4027,(R u1 Z11 1),(R u1 Z11 1)⟩,Z944,(R u37 Z1874 37),Z3321⟩,⟨⟨Z177,Z4106,Z177,Z177⟩,(R u21 Z1130 21),Z2117,Z3575⟩,⟨Z484,Z1423,Z2387,Z3823⟩,⟨Z671,Z1726,(R u101 (R u85 Z2745 85) 101),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4045,(R u1 Z39 1),(R u1 Z39 1)⟩,Z981,(R u37 Z1906 37),Z3412⟩,⟨⟨Z288,Z4126,Z288,Z288⟩,Z1180,Z2202,Z3645⟩,⟨Z533,Z1500,(R (R Z2456 u44 44) u64 64),Z3883⟩,⟨(R Z747 u16 16),Z1763,(R u120 Z2838 120),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4065 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,(R u37 Z1970 37),Z3452⟩,⟨⟨(R Z375 u16 16),Z4148,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u121 Z1265 121),(R (R Z2274 u112 112) u124 124),Z3707⟩,⟨Z556,Z1556,Z2600,Z3910⟩,⟨(R (R Z826 u96 96) u112 112),Z1800,(R u121 Z2942 121),Z3990⟩⟩,⟨⟨⟨Z150,Z4084,Z150,Z150⟩,(R u85 Z1068 85),Z2029,Z3515⟩,⟨(R Z455 u74 74),Z1341,Z2340,Z3756⟩,⟨(R Z614 u74 74),(R (R Z1603 u96 96) u127 127),Z2650,(R Z3931 u112 112)⟩,⟨Z920,(R Z1840 u44 44),(R u121 Z3150 121),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4033 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u37 Z1882 37),Z3326⟩,⟨⟨Z181,(R Z4111 u124 124),Z181,Z181⟩,(R u21 Z1140 21),(R Z2164 u122 122),Z3613⟩,⟨Z516,(R (R Z1445 u96 96) u124 124),Z2391,Z3854⟩,⟨Z690,Z1749,(R u120 Z2791 120),(R Z3958 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,Z985,Z1931,Z3425⟩,⟨⟨(R Z298 u69 69),(R Z4132 u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,Z2206,Z3654⟩,⟨Z541,Z1512,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3897⟩,⟨Z753,Z1773,(R Z2858 u127 127),Z3976⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4069 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1029,(R u101 Z1986 101),Z3465⟩,⟨⟨Z402,(R Z4156 u124 124),Z402,Z402⟩,(R u121 Z1277 121),(R (R Z2299 u41 41) u61 61),Z3716⟩,⟨Z565,Z1560,(R (R Z2615 u49 49) u59 59),Z3919⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,(R u58 (R u57 Z2948 57) 58),Z3994⟩⟩,⟨⟨⟨Z156,Z4088,Z156,Z156⟩,(R u21 Z1077 21),(R u120 Z2047 120),Z3522⟩,⟨Z465,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u126 Z2361 126),Z3762⟩,⟨Z618,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2657,Z3935⟩,⟨Z924,Z1845,(R u128 (R u126 Z3199 126) 128),(R Z4015 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4037,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u101 Z1892 101),Z3333⟩,⟨⟨Z185,Z4116,Z185,Z185⟩,(R u85 Z1156 85),(R (R Z2169 u74 74) u122 122),Z3618⟩,⟨Z520,(R u85 Z1475 85),Z2399,Z3862⟩,⟨Z705,Z1753,(R u126 Z2796 126),Z3964⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,Z996,(R u101 Z1938 101),Z3433⟩,⟨⟨Z333,(R Z4136 u112 112),Z333,Z333⟩,Z1214,Z2220,Z3661⟩,⟨Z545,(R u126 Z1536 126),Z2577,Z3901⟩,⟨Z773,Z1785,(R u120 (R Z2908 u116 116) 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4073 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1039 u116 116),(R u101 Z1998 101),Z3500⟩,⟨⟨Z406,(R (R Z4166 u124 124) u127 127),Z406,Z406⟩,(R (R Z1309 u25 25) u28 28),(R u101 Z2313 101),Z3724⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1566,Z2639,Z3923⟩,⟨(R u85 (R u65 Z873 65) 85),Z1814,(R u58 (R u57 Z2955 57) 58),Z3998⟩⟩,⟨⟨⟨Z160,Z4093,Z160,Z160⟩,(R u85 Z1104 85),(R u120 Z2056 120),Z3546⟩,⟨Z472,Z1375,Z2373,Z3787⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),Z2667,Z3943⟩,⟨Z929,Z1859,Z3231,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4041 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z971,(R u101 Z1898 101),Z3352⟩,⟨⟨Z247,(R Z4121 u124 124),Z247,Z247⟩,(R u85 Z1168 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3635⟩,⟨Z528,(R u85 Z1488 85),Z2426,Z3868⟩,⟨(R Z722 u74 74),Z1757,Z2824,Z3968⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4059,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1011 u28 28),(R u37 Z1960 37),Z3439⟩,⟨⟨Z343,Z4142,Z343,Z343⟩,(R u120 Z1221 120),Z2253,Z3668⟩,⟨Z550,(R u126 Z1546 126),(R (R Z2591 u116 116) u122 122),Z3905⟩,⟨Z804,Z1796,(R u121 Z2938 121),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1060 85),Z2011,Z3508⟩,⟨(R u65 Z446 65),(R (R Z1337 u74 74) u122 122),Z2325,Z3746⟩,⟨Z610,Z1573,(R Z2644 u116 116),Z3927⟩,⟨Z896,Z1825,(R u121 Z3041 121),Z4002⟩⟩,⟨⟨⟨Z173,(R Z4102 u127 127),Z173,Z173⟩,(R u85 Z1110 85),(R u121 Z2102 121),Z3564⟩,⟨Z476,Z1391,Z2382,Z3800⟩,⟨Z660,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3947⟩,⟨Z934,(R Z1868 u116 116),(R (R Z3236 u59 59) u64 64),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4028,(R u1 Z16 1),(R u1 Z16 1)⟩,Z945,(R u37 Z1875 37),Z3322⟩,⟨⟨Z178,Z4107,Z178,Z178⟩,(R u21 Z1131 21),Z2135,Z3578⟩,⟨Z512,Z1428,Z2388,Z3824⟩,⟨Z677,Z1727,(R u101 (R u85 Z2746 85) 101),Z3953⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4047 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,Z982,(R u37 Z1907 37),Z3415⟩,⟨⟨Z290,Z4127,Z290,Z290⟩,Z1182,Z2203,Z3649⟩,⟨Z534,Z1501,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3885⟩,⟨(R Z748 u16 16),Z1765,(R u120 Z2839 120),Z3973⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4066 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1021,(R u37 Z1971 37),Z3454⟩,⟨⟨(R Z379 u16 16),Z4149,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1268 121),(R (R Z2275 u112 112) u124 124),Z3708⟩,⟨Z557,Z1557,Z2601,(R Z3915 u124 124)⟩,⟨(R (R Z827 u96 96) u112 112),Z1801,(R u121 Z2943 121),Z3991⟩⟩,⟨⟨⟨Z151,(R Z4085 u112 112),Z151,Z151⟩,(R u85 Z1073 85),(R Z2034 u56 56),Z3517⟩,⟨Z460,Z1358,Z2342,Z3758⟩,⟨(R Z615 u74 74),(R (R Z1628 u28 28) u64 64),Z2651,Z3932⟩,⟨Z921,(R Z1842 u44 44),(R u128 (R u126 Z3187 126) 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4034,(R u65 Z22 65),(R u65 Z22 65)⟩,Z957,(R u37 (R Z1888 u5 5) 37),Z3327⟩,⟨⟨Z182,(R Z4113 u127 127),Z182,Z182⟩,(R u21 Z1142 21),(R (R Z2166 u74 74) u122 122),Z3614⟩,⟨Z517,(R (R Z1446 u96 96) u124 124),Z2392,Z3858⟩,⟨(R Z692 u16 16),Z1750,(R u120 Z2792 120),(R Z3960 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4052,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u101 Z1932 101),Z3427⟩,⟨⟨Z300,(R Z4133 u112 112),Z300,Z300⟩,Z1196,Z2217,Z3656⟩,⟨Z542,Z1514,(R u121 Z2516 121),Z3898⟩,⟨Z766,Z1774,(R u128 (R u120 Z2887 120) 128),(R Z3978 u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4070 u96 96) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u101 Z1995 101),Z3467⟩,⟨⟨Z403,(R Z4157 u124 124),Z403,Z403⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3719⟩,⟨Z567,Z1561,(R (R Z2616 u49 49) u59 59),Z3920⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R u58 (R u57 Z2949 57) 58),Z3995⟩⟩,⟨⟨⟨Z157,Z4089,Z157,Z157⟩,(R u21 Z1078 21),(R u120 Z2049 120),Z3524⟩,⟨Z466,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2362,Z3763⟩,⟨(R Z644 u5 5),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2661,(R Z3937 u124 124)⟩,⟨Z925,Z1846,(R u128 (R u126 Z3200 126) 128),(R Z4016 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,(R u101 Z1894 101),Z3337⟩,⟨⟨Z186,Z4117,Z186,Z186⟩,(R u85 Z1157 85),Z2170,Z3619⟩,⟨Z521,(R u85 Z1481 85),Z2401,Z3863⟩,⟨(R Z719 u74 74),Z1754,(R u126 Z2797 126),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4056 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,Z999,Z1957,Z3434⟩,⟨⟨Z334,(R (R Z4138 u112 112) u124 124),Z334,Z334⟩,(R u120 Z1215 120),Z2221,Z3663⟩,⟨Z546,Z1543,Z2586,Z3902⟩,⟨Z774,Z1787,(R u121 Z2935 121),Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4074 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1040 u116 116),(R u101 Z1999 101),Z3501⟩,⟨(R u1 Z408 1),Z1319,(R u101 Z2317 101),Z3733⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1569,(R Z2641 u116 116),Z3924⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u58 (R u57 Z2956 57) 58),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4097 u124 124),Z161,Z161⟩,(R u85 Z1107 85),(R u121 Z2093 121),Z3547⟩,⟨Z473,Z1388,(R u126 Z2374 126),Z3789⟩,⟨Z650,(R u101 (R u65 Z1692 65) 101),(R Z2668 u56 56),Z3944⟩,⟨Z930,(R Z1865 u116 116),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4020⟩⟩⟩,⟨⟨⟨⟨Z35,Z4042,Z35,Z35⟩,Z972,(R u101 Z1901 101),Z3384⟩,⟨⟨Z284,(R Z4123 u127 127),Z284,Z284⟩,(R u85 Z1169 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3639⟩,⟨Z530,(R u85 Z1490 85),(R (R Z2429 u112 112) u127 127),Z3875⟩,⟨(R Z723 u74 74),Z1758,Z2826,Z3969⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4060,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1013 u28 28),(R u37 Z1961 37),Z3445⟩,⟨⟨Z346,Z4143,Z346,Z346⟩,(R u120 Z1224 120),Z2258,Z3670⟩,⟨Z551,(R Z1547 u96 96),(R Z2592 u122 122),Z3907⟩,⟨Z805,Z1797,(R u121 Z2939 121),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z139,Z4081,Z139,Z139⟩,(R u85 Z1062 85),Z2016,Z3510⟩,⟨(R u65 Z447 65),(R (R Z1338 u74 74) u122 122),Z2329,Z3747⟩,⟨Z611,Z1591,(R Z2645 u116 116),Z3928⟩,⟨Z898,Z1828,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4003⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,(R u85 Z1111 85),(R u121 Z2106 121),Z3566⟩,⟨Z477,Z1392,Z2383,Z3810⟩,⟨(R Z666 u69 69),Z1712,(R u37 (R u21 Z2716 21) 37),Z3949⟩,⟨Z936,(R Z1869 u116 116),Z3317,Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
