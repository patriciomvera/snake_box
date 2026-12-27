import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2732223 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3326221) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12953329809) (lf 16644571200) (lf 12953329809) (lf 12953329809)) (lf 106115691405471) (lf 140202833862863)) (node (node (lf 110512261111941) (lf 3424585) (lf 110512261111941) (lf 110512261111941)) (lf 97318121824421) (lf 1630279) (lf 57731273498697)) (node (node (lf 1220755) (lf 3416479) (lf 1220755) (lf 1220755)) (lf 35737416622097) (lf 15906611405) (lf 16040960177)) (node (node (lf 1286173) (lf 13422362659) (lf 1286173) (lf 1286173)) (lf 1531963) (lf 5839052823) (lf 8255135803))) (node (node (node (lf 4630814725) (lf 3490079) (lf 4630814725) (lf 4630814725)) (node (lf 29139809902597) (lf 2031811) (lf 29139809902597) (lf 29139809902597)) (lf 9371810785588751548590) (lf 1843297)) (node (node (lf 918828892453732493) (lf 3539287) (lf 918828892453732493) (lf 918828892453732493)) (lf 1532077) (lf 8486430125394151096454) (lf 16712016101)) (node (node (lf 30238650327047) (lf 92368640737296) (lf 30238650327047) (lf 30238650327047)) (lf 12953460909) (lf 13893165199) (lf 1007699)) (node (node (lf 6936696433977169445004) (lf 100066832859176) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860061) (lf 14832853203) (lf 139105067180221))) (node (node (node (lf 4764852231) (lf 3326251) (lf 4764852231) (lf 4764852231)) (node (lf 8412526040113556504708) (lf 126458199326806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691323553) (lf 6913040483)) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 128107132035269) (lf 1958123)) (node (node (lf 118209782145171) (lf 117658213859356) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 15101206735) (lf 1126035161941164210)) (node (node (lf 122608365592727) (lf 13087703092) (lf 122608365592727) (lf 122608365592727)) (lf 139100906021021) (lf 139103322218715) (lf 140204578824415))) (node (node (node (lf 22541129293831) (lf 3391803) (lf 22541129293831) (lf 22541129293831)) (node (lf 100617059360903) (lf 138553766936676) (lf 100617059360903) (lf 100617059360903)) (lf 1859779) (lf 1062977070777794724)) (node (node (lf 5570224147) (lf 3244399) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 17044376608787) (lf 117658348077086) (lf 17044376608787) (lf 17044376608787)) (lf 1499191) (lf 1761491) (lf 17114783959)) (node (node (lf 53330676293661) (lf 125356540198966) (lf 53330676293661) (lf 53330676293661)) (lf 35738356244535) (lf 1826911) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773776) (lf 13423370312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117047) (lf 122610245099679)) (node (node (lf 7379454313395251101828) (lf 3195211) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 128104984289445) (lf 98530627489893313900199942) (lf 1621353597059760200)) (node (node (lf 12147990677) (lf 3359103) (lf 12147990677) (lf 12147990677)) (lf 35737416572945) (lf 5436465223) (lf 1071986469257216176)) (node (node (lf 51129505521685) (lf 15033172003) (lf 51129505521685) (lf 51129505521685)) (lf 12685107379) (lf 1108007568553951430) (lf 17114816731))) (node (node (node (lf 13221568645) (lf 3309861) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275589) (lf 17047249022) (lf 55528894275589) (lf 55528894275589)) (lf 35738356260913) (lf 8657838113)) (node (node (lf 25840603766799) (lf 3277145) (lf 25840603766799) (lf 25840603766799)) (lf 1925295) (lf 4899528773) (lf 136904835899561)) (node (node (lf 10256777031044682629126) (lf 125353990062096) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953460881) (lf 8781650092566125265038) (lf 679987)) (node (node (lf 1302559) (lf 109962437656616) (lf 1302559) (lf 1302559)) (lf 35738221912093) (lf 16846151899) (lf 139104999932092))) (node (node (node (lf 9597689991) (lf 3391797) (lf 9597689991) (lf 9597689991)) (node (lf 30239321546759) (lf 138552827412566) (lf 30239321546759) (lf 30239321546759)) (lf 106115624304800) (lf 107598678076773038304280644)) (node (node (lf 44531361882121) (lf 3408231) (lf 44531361882121) (lf 44531361882121)) (lf 12684992677) (lf 1044945627757707400) (lf 68726792429645)) (node (node (lf 118209782145159) (lf 10469859356) (lf 118209782145159) (lf 118209782145159)) (lf 11363464594523139899412) (lf 14027432137) (lf 2023543)) (node (node (lf 8191210140627843104910) (lf 125356405981236) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 106115557073053) (lf 139103053766813) (lf 1148555360443678910))) (node (node (node (lf 40134925950981) (lf 3375425) (lf 40134925950981) (lf 40134925950981)) (node (lf 6715398561535624495238) (lf 16644882534) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953832472922519257092) (lf 108203214782563847118798886)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 5436448837) (lf 13503516619794991923246)) (node (node (lf 10404369013426501148690) (lf 16644292638) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11437512784544503578646) (lf 14430134419) (lf 16577650871)) (node (node (lf 106113677910173) (lf 16644489270) (lf 106113677910173) (lf 106113677910173)) (lf 35738356211743) (lf 69825498701911) (lf 3260675)))) (node (node (node (node (lf 1335443) (lf 3293467) (lf 1335443) (lf 1335443)) (node (lf 811043) (lf 15033983072) (lf 811043) (lf 811043)) (lf 105015911309471) (lf 140202699579551)) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1044931881915957412) (lf 127008023060679) (lf 136904835916005)) (node (node (lf 1482901) (lf 3473791) (lf 1482901) (lf 1482901)) (lf 11879702697) (lf 7449862223) (lf 974965)) (node (node (lf 88521223397525) (lf 15436374118) (lf 88521223397525) (lf 88521223397525)) (lf 16845856923) (lf 1108007568553853078) (lf 2072701))) (node (node (node (lf 13221666949) (lf 3408169) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 126457259802696) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238779502624) (lf 123710025113761)) (node (node (lf 87420906365063) (lf 3318163) (lf 87420906365063) (lf 87420906365063)) (lf 1417261) (lf 5436416069) (lf 15638012073)) (node (node (lf 10671546503) (lf 10940022812) (lf 10671546503) (lf 10671546503)) (lf 3959857203) (lf 53331750395977) (lf 2023635)) (node (node (lf 86441664369572614550798350) (lf 126455112319016) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 68723570810925) (lf 1810525) (lf 70927023825007))) (node (node (node (lf 10134610055) (lf 3522869) (lf 10134610055) (lf 10134610055)) (node (lf 56628540137479) (lf 15033262176) (lf 56628540137479) (lf 56628540137479)) (lf 1597507) (lf 130307766132933)) (node (node (lf 7674566190327676371080) (lf 3539303) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906349229) (lf 745551) (lf 16980484325)) (node (node (lf 10805747849) (lf 10940039198) (lf 10805747849) (lf 10805747849)) (lf 93091568025196665124454420) (lf 15101206729) (lf 7986798679)) (node (node (lf 18144022470673) (lf 138550545711156) (lf 18144022470673) (lf 18144022470673)) (lf 139100905971885) (lf 139103322218701) (lf 9408965512754617893054))) (node (node (node (lf 11342520455) (lf 3522881) (lf 11342520455) (lf 11342520455)) (node (lf 8486322024707295297670) (lf 2031851) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 15369576645) (lf 131407143297191)) (node (node (lf 14161240211) (lf 3506547) (lf 14161240211) (lf 14161240211)) (lf 11745419407) (lf 7315497029) (lf 16040911023)) (node (node (lf 120407060603027) (lf 11275624488) (lf 120407060603027) (lf 120407060603027)) (lf 105015642742935) (lf 14765670548) (lf 16712122600)) (node (node (lf 15100813471) (lf 13087801408) (lf 15100813471) (lf 15100813471)) (lf 69823350956063) (lf 69825364418591) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 1859747) (lf 15436636262) (lf 1859747) (lf 1859747)) (lf 140200551833775) (lf 9371954918371161194654)) (node (node (lf 112711552868493) (lf 3408215) (lf 112711552868493) (lf 112711552868493)) (lf 1044931881915941000) (lf 118211393151111) (lf 15638257833)) (node (node (lf 12147925125) (lf 3211649) (lf 12147925125) (lf 12147925125)) (lf 106114751766697) (lf 14966989007) (lf 1007735)) (node (node (lf 121506572230805) (lf 16912769148) (lf 121506572230805) (lf 121506572230805)) (lf 35738222026781) (lf 1794139) (lf 114852675792889672121417788))) (node (node (node (lf 1543577607) (lf 3162411) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436549) (lf 138551887888456) (lf 125906229436549) (lf 125906229436549)) (lf 11806492703664705503264) (lf 1013431976714698912)) (node (node (lf 113811198713999) (lf 3514795) (lf 113811198713999) (lf 113811198713999)) (lf 4094009381) (lf 99135754491495030974873608) (lf 909419)) (node (node (lf 14429642887) (lf 105563585773596) (lf 14429642887) (lf 14429642887)) (lf 12282405043) (lf 12396576851988690042896) (lf 2056371)) (node (node (lf 88521357582479) (lf 138549740404776) (lf 88521357582479) (lf 88521357582479)) (lf 106115557187741) (lf 53332555702301) (lf 115457138711704186634616894))) (node (node (node (lf 13355901063) (lf 3473719) (lf 13355901063) (lf 13355901063)) (node (lf 127005338443943) (lf 139653010145376) (lf 127005338443943) (lf 127005338443943)) (lf 811075) (lf 1062977070778040516)) (node (node (lf 7674638256168252833928) (lf 3195245) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 1794253) (lf 16980484269)) (node (node (lf 10067542152) (lf 105563719991326) (lf 10067542152) (lf 10067542152)) (lf 103366241173652) (lf 8265082710607389065360) (lf 16712130791)) (node (node (lf 53328528793617) (lf 13087719478) (lf 53328528793617) (lf 53328528793617)) (lf 9298023808194401697964) (lf 14832738461) (lf 70926889394241))) (node (node (node (lf 92918464454789) (lf 3293509) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940892388331929636) (lf 16913465468) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 13758931077) (lf 9076843046387410583718)) (node (node (lf 29139004465157) (lf 3187075) (lf 29139004465157) (lf 29139004465157)) (lf 16040452239) (lf 15906513101) (lf 140203773452495)) (node (node (lf 981871590655615122) (lf 12885426211) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107989974220161174) (lf 1761367) (lf 8389615707)) (node (node (lf 12953329821) (lf 125357211287616) (lf 12953329821) (lf 12953329821)) (lf 69823216672815) (lf 123710025195679) (lf 3547567))))) (node (node (node (node (node (lf 1106053) (lf 3244303) (lf 1106053) (lf 1106053)) (node (lf 15100813457) (lf 138551351017536) (lf 15100813457) (lf 15100813457)) (lf 140200686117051) (lf 123710025097375)) (node (node (lf 11342585993) (lf 3490121) (lf 11342585993) (lf 11342585993)) (lf 92919941079177) (lf 56630687899719) (lf 57731273498665)) (node (node (lf 10537312403) (lf 3441021) (lf 10537312403) (lf 10537312403)) (lf 35737416605737) (lf 15906480269) (lf 15906709713)) (node (node (lf 33537051025429) (lf 13423108168) (lf 33537051025429) (lf 33537051025429)) (lf 4228358203) (lf 103367511432038389123694614) (lf 17114833147))) (node (node (node (lf 9463472261) (lf 3522847) (lf 9463472261) (lf 9463472261)) (node (lf 55528894308389) (lf 16912449603) (lf 55528894308389) (lf 55528894308389)) (lf 9371810785588751483038) (lf 8657838175)) (node (node (lf 918828892453707908) (lf 3178841) (lf 918828892453707908) (lf 918828892453707908)) (lf 1925293) (lf 8486466154191170060422) (lf 15638241481)) (node (node (lf 47830836371463) (lf 100065222246416) (lf 47830836371463) (lf 47830836371463)) (lf 11879686289) (lf 16040845519) (lf 1007667)) (node (node (lf 8117288054694580748428) (lf 105564391079976) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977645) (lf 16846135515) (lf 139104127525053))) (node (node (node (lf 2617434119) (lf 3391789) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 14362173526) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 15504023779)) (node (node (lf 927837191354318991) (lf 3457381) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685025453) (lf 128106595131529) (lf 1925347)) (node (node (lf 100615985488007) (lf 123155772080156) (lf 100615985488007) (lf 100615985488007)) (lf 12550824083) (lf 123709085573265) (lf 8389566565)) (node (node (lf 7010483411371519295630) (lf 109963242962996) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 106115557138605) (lf 123709890977949) (lf 140204578693311))) (node (node (node (lf 40133315338247) (lf 3522875) (lf 40133315338247) (lf 40133315338247)) (node (lf 127005875364007) (lf 139653278580836) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 1892455)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 1925339) (lf 1957999)) (node (node (lf 32437673631771) (lf 123155906297886) (lf 32437673631771) (lf 32437673631771)) (lf 34638307581975) (lf 1794259) (lf 17114783927)) (node (node (lf 53330676293649) (lf 126456051843126) (lf 53330676293649) (lf 53330676293649)) (lf 35738356244511) (lf 53332690034775) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 14362001475) (lf 303139) (lf 303139)) (lf 106115691307167) (lf 140202699612319)) (node (node (lf 15944059559941) (lf 3244363) (lf 15944059559941) (lf 15944059559941)) (lf 128104447385737) (lf 118211393167559) (lf 1621353597059530792)) (node (node (lf 1286293) (lf 3383707) (lf 1286293) (lf 1286293)) (lf 11215908654132681343016) (lf 7449747535) (lf 130857723101360)) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 999917328870719638) (lf 17114816699))) (node (node (node (lf 11074117765) (lf 3227943) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 117661166649416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 70922862583869) (lf 106390194929471084095471648)) (node (node (lf 43432789811215) (lf 3293529) (lf 43432789811215) (lf 43432789811215)) (lf 1532067) (lf 40136939708425) (lf 128108474212521)) (node (node (lf 10671546515) (lf 15771762704) (lf 10671546515) (lf 10671546515)) (lf 7084346957107568115856) (lf 1712209) (lf 111830139851395718072385586)) (node (node (lf 34636696870935) (lf 117659019165736) (lf 34636696870935) (lf 34636696870935)) (lf 68723839311917) (lf 14967070875) (lf 1139548160517701820))) (node (node (node (lf 10134560903) (lf 3424565) (lf 10134560903) (lf 10134560903)) (node (lf 56628540153895) (lf 139652339056726) (lf 56628540153895) (lf 56628540153895)) (lf 869299194305052832) (lf 107598678076773038304280612)) (node (node (lf 82209907429036952849055752) (lf 3424615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11611185293) (lf 1044949476249747592) (lf 68726792429613)) (node (node (lf 7896026205551422750854) (lf 16644276252) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363716799950764785700) (lf 15101206733) (lf 8523800679)) (node (node (lf 8191210140627843072142) (lf 126455917625396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139101174472877) (lf 15101305037) (lf 1148555360443547838))) (node (node (node (lf 40134926016521) (lf 3408193) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707362447522) (lf 138553901154406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 13758963909) (lf 108203214755541699262988326)) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (lf 11879702671) (lf 6241787981) (lf 13503584176538449985582)) (node (node (lf 87421711769747) (lf 138549069316126) (lf 87421711769747) (lf 87421711769747)) (lf 11437512780695877238806) (lf 14698569875) (lf 16712122600)) (node (node (lf 123705863954589) (lf 138550679928886) (lf 123705863954589) (lf 123705863954589)) (lf 69823350956087) (lf 53332690001951) (lf 3293443)))) (node (node (node (node (lf 1597587) (lf 3375389) (lf 1597587) (lf 1597587)) (node (lf 1351843) (lf 15301640259) (lf 1351843) (lf 1351843)) (lf 140200551866551) (lf 140202699514015)) (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 118210990497927) (lf 128108608659657)) (node (node (lf 99516339626117) (lf 3506559) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783057) (lf 7449731087) (lf 1007733)) (node (node (lf 103914654638235) (lf 1925283) (lf 103914654638235) (lf 103914654638235)) (lf 9224227824150620029082) (lf 6510272585) (lf 114852675792889672658419804))) (node (node (node (lf 13221798021) (lf 3424553) (lf 13221798021) (lf 13221798021)) (node (lf 99517145063557) (lf 13422649416) (lf 99517145063557) (lf 99517145063557)) (lf 11806492703664705601584) (lf 123709958095056)) (node (node (lf 113809185431687) (lf 3375457) (lf 113809185431687) (lf 113809185431687)) (lf 3288703013) (lf 4899512329) (lf 136904835670185)) (node (node (lf 12282224791) (lf 92369446043676) (lf 12282224791) (lf 12282224791)) (lf 3557187603) (lf 44535388905489) (lf 2023603)) (node (node (lf 86441664369572614550765582) (lf 11275165736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 68723570810909) (lf 68725987057755) (lf 70927023726655))) (node (node (node (lf 11208351879) (lf 3359031) (lf 11208351879) (lf 11208351879)) (node (lf 88858040197222780681601030) (lf 15772418144) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 565315) (lf 130307766132901)) (node (node (lf 7674638247921714299016) (lf 3178857) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906218125) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 87970997764232) (lf 92369580261406) (lf 87970997764232) (lf 87970997764232)) (lf 11363716799950764670996) (lf 123709085524113) (lf 7986798647)) (node (node (lf 35736342749213) (lf 139650057355316) (lf 35736342749213) (lf 35736342749213)) (lf 139100905971869) (lf 123709890863261) (lf 70927023841377))) (node (node (node (lf 13490004103) (lf 3547567) (lf 13490004103) (lf 13490004103)) (node (lf 1384489) (lf 16912449643) (lf 1384489) (lf 1384489)) (lf 13490495621) (lf 9076870068535266394310)) (node (node (lf 7748434236364146507923) (lf 3539315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 7315628109) (lf 17114718415)) (node (node (lf 102815008776339) (lf 12080930868) (lf 102815008776339) (lf 102815008776339)) (lf 135802505322647) (lf 14094467220) (lf 2040040)) (node (node (lf 123705863954577) (lf 109964048269376) (lf 123705863954577) (lf 123705863954577)) (lf 34638576148511) (lf 69825364353055) (lf 3416479)))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1925187) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 9371954918371161129118)) (node (node (lf 95118293049477) (lf 3424599) (lf 95118293049477) (lf 95118293049477)) (lf 385069) (lf 127007486173319) (lf 136904835915977)) (node (node (lf 1237015) (lf 3342721) (lf 1237015) (lf 1237015)) (lf 97318390276241) (lf 16040730831) (lf 974931)) (node (node (lf 121508719730843) (lf 17046683683) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311931) (lf 6376104027) (lf 114852565098911132447113276))) (node (node (node (lf 4764803079) (lf 3195179) (lf 4764803079) (lf 4764803079)) (node (lf 6641602578041397330052) (lf 139651399532616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806492703664571285536) (lf 123709957996704)) (node (node (lf 113810124955783) (lf 3539297) (lf 113810124955783) (lf 113810124955783)) (lf 7315234853) (lf 114912455614661) (lf 876643)) (node (node (lf 14429905047) (lf 10469531676) (lf 14429905047) (lf 14429905047)) (lf 12550840499) (lf 123709085573321) (lf 1859795)) (node (node (lf 105014166282391) (lf 139649252048936) (lf 105014166282391) (lf 105014166282391)) (lf 139101174472891) (lf 68725987057693) (lf 115457138711704186097745982))) (node (node (node (lf 13356032135) (lf 3506487) (lf 13356032135) (lf 13356032135)) (node (lf 100616656707719) (lf 126459138850916) (lf 100616656707719) (lf 100616656707719)) (lf 1614019) (lf 1062977070778040484)) (node (node (lf 1204243) (lf 3309933) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 1695939) (lf 15906480301)) (node (node (lf 10738647176) (lf 10603749406) (lf 10738647176) (lf 10738647176)) (lf 99517749035156) (lf 1728595) (lf 16712130775)) (node (node (lf 53330676293663) (lf 109963377180726) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808194401632412) (lf 16980353181) (lf 1729453183866994752))) (node (node (node (lf 110510650499205) (lf 3342661) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940888539839889416) (lf 17047683198) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 125907840311429) (lf 9076870068535266164902)) (node (node (lf 1243008891726479364) (lf 3219847) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 8781505959783715618958) (lf 14832738501) (lf 140203773452463)) (node (node (lf 981886983952629915) (lf 12886237248) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107986125593821334) (lf 5839151127) (lf 8389615675)) (node (node (lf 15100813469) (lf 126456722931776) (lf 15100813469) (lf 15100813469)) (lf 69823216672799) (lf 123710025162959) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3522833) (lf 1204357) (lf 1204357)) (node (lf 15101075617) (lf 139650862661696) (lf 15101075617) (lf 15101075617)) (lf 106115691372719) (lf 140202833862815)) (node (node (lf 13490069641) (lf 3539273) (lf 13490069641) (lf 13490069641)) (lf 128104447402149) (lf 47833655336967) (lf 57731273269289)) (node (node (lf 12147925139) (lf 3506557) (lf 12147925139) (lf 12147925139)) (lf 26941055115281) (lf 8707854109071898083468) (lf 130857723298000)) (node (node (lf 51129237069845) (lf 14362001443) (lf 51129237069845) (lf 51129237069845)) (lf 94905178124558541550665754) (lf 122609976631447) (lf 16980599003))) (node (node (node (lf 10000343173) (lf 3178789) (lf 10000343173) (lf 10000343173)) (node (lf 55528088969221) (lf 16913031292) (lf 55528088969221) (lf 55528088969221)) (lf 9371806279240076607646) (lf 8657838173)) (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (lf 1433763) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 47832447049751) (lf 117657408552976) (lf 47832447049751) (lf 47832447049751)) (lf 12953460905) (lf 14966972559) (lf 811091)) (node (node (lf 8117414157133615939732) (lf 11274838056) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 14832853147) (lf 139105000063196))) (node (node (node (lf 4764917767) (lf 3178801) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 15772336214) (lf 30239724216359) (lf 30239724216359)) (lf 869299194305052832) (lf 8634112179769926238370)) (node (node (lf 927837191354310790) (lf 3539301) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686285) (lf 1044949476249747652) (lf 2056427)) (node (node (lf 118208171532423) (lf 125354795368476) (lf 118208171532423) (lf 118208171532423)) (lf 6863008549520194945170) (lf 14027448465) (lf 8389566517)) (node (node (lf 8191075032088930599054) (lf 117659824472116) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557138589) (lf 16980353243) (lf 140203773386943))) (node (node (node (lf 40134925950983) (lf 3195197) (lf 40134925950983) (lf 40134925950983)) (node (lf 127005338427527) (lf 15435915366) (lf 127005338427527) (lf 127005338427527)) (lf 55530505183301) (lf 61029942616103)) (node (node (lf 10403094675) (lf 3309935) (lf 10403094675) (lf 10403094675)) (lf 7449468943) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 50029859676187) (lf 125354929586206) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 1728659) (lf 16577781975)) (node (node (lf 10805829789) (lf 12214689846) (lf 10805829789) (lf 10805829789)) (lf 69823350956091) (lf 69825498701915) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 14362894422) (lf 319523) (lf 319523)) (lf 140200686117039) (lf 140202699579599)) (node (node (lf 24740957921293) (lf 3293515) (lf 24740957921293) (lf 24740957921293)) (lf 128104984289417) (lf 127007486189767) (lf 1621353596925313064)) (node (node (lf 12147925125) (lf 3408255) (lf 12147925125) (lf 12147925125)) (lf 11215908654132681342992) (lf 6375989319) (lf 130857454665904)) (node (node (lf 85837127663781805736280076) (lf 15302156388) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325083) (lf 1108007568553951382) (lf 16846119099))) (node (node (node (lf 13221601413) (lf 3309863) (lf 13221601413) (lf 13221601413)) (node (lf 99517413531813) (lf 123158724870216) (lf 99517413531813) (lf 99517413531813)) (lf 70922862583857) (lf 123710025212113)) (node (node (lf 43432789794823) (lf 3342681) (lf 43432789794823) (lf 43432789794823)) (lf 1925307) (lf 5436416071) (lf 16712016073)) (node (node (lf 12282159251) (lf 16644177936) (lf 12282159251) (lf 12282159251)) (lf 1466419) (lf 53331750412361) (lf 2056439)) (node (node (lf 86441664234464075638292494) (lf 123156577386536) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 68723839311901) (lf 14698569883) (lf 139104060407996))) (node (node (node (lf 11208302727) (lf 3473717) (lf 11208302727) (lf 11208302727)) (node (lf 56627600613383) (lf 125359358771296) (lf 56627600613383) (lf 56627600613383)) (lf 106115624206496) (lf 107598678058756990325784612)) (node (node (lf 97317584773257) (lf 3457383) (lf 97317584773257) (lf 97317584773257)) (lf 15906218149) (lf 1044949476249731208) (lf 13429720636300764741676)) (node (node (lf 10805764245) (lf 138548935098396) (lf 10805764245) (lf 10805764245)) (lf 11363716799950764785684) (lf 123709085556881) (lf 8523800663)) (node (node (lf 8191210140077751713934) (lf 15772057652) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139101174472861) (lf 16980386013) (lf 1148555359906676926))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125907840344261) (lf 108203214782563847118569510)) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (lf 16040468655) (lf 7315529805) (lf 17114718439)) (node (node (lf 102815008792731) (lf 139648580960286) (lf 102815008792731) (lf 102815008792731)) (lf 11437512784544503480342) (lf 14832672917) (lf 16712122600)) (node (node (lf 10805829777) (lf 139650191573046) (lf 10805829777) (lf 10805829777)) (lf 35738356146207) (lf 69825498701903) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3391773) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368227) (lf 15302418532) (lf 1368227) (lf 1368227)) (lf 140200551866527) (lf 9371954918371161194702)) (node (node (lf 95118293082253) (lf 3342673) (lf 95118293082253) (lf 95118293082253)) (lf 1044928033423917192) (lf 127007083520135) (lf 16712016103)) (node (node (lf 10537312389) (lf 3539327) (lf 10537312389) (lf 10537312389)) (lf 12953460911) (lf 100949364644900102929432590) (lf 958547)) (node (node (lf 121506840682651) (lf 2031651) (lf 121506840682651) (lf 121506840682651)) (lf 1548349) (lf 23086153800) (lf 114852675792889672658419772))) (node (node (node (lf 7231862348606289805445) (lf 3457321) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229469349) (lf 15772221512) (lf 125906229469349) (lf 125906229469349)) (lf 11806492703664705601568) (lf 1013431976714698912)) (node (node (lf 96217938927759) (lf 3408225) (lf 96217938927759) (lf 96217938927759)) (lf 4094042157) (lf 7047094345) (lf 9150634525732254580904)) (node (node (lf 14429708439) (lf 98966515908636) (lf 14429708439) (lf 14429708439)) (lf 3959873587) (lf 53331750395921) (lf 2056419)) (node (node (lf 88521357615255) (lf 15771959336) (lf 88521357615255) (lf 88521357615255)) (lf 95509714830349899919622172) (lf 68725718605853) (lf 115457138711704186634747998))) (node (node (node (lf 13355835527) (lf 3408183) (lf 13355835527) (lf 13355835527)) (node (lf 100617059377319) (lf 16644833376) (lf 100617059377319) (lf 100617059377319)) (lf 581699) (lf 128108474179749)) (node (node (lf 7674638256168252850316) (lf 3260777) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8707709976289488437388) (lf 1695949) (lf 15906676909)) (node (node (lf 87970997764232) (lf 98966650126366) (lf 87970997764232) (lf 87970997764232)) (lf 103915996995749) (lf 14027399313) (lf 7986667575)) (node (node (lf 53328528793629) (lf 105565330604086) (lf 53328528793629) (lf 53328528793629)) (lf 139100905906333) (lf 139103322218653) (lf 70927023841345))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 110512261111943) (lf 110512261111943)) (node (lf 26940786663461) (lf 17046683755) (lf 26940786663461) (lf 26940786663461)) (lf 125907571875973) (lf 9076870068535266394278)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 12819226767) (lf 14027432133) (lf 17114718383)) (node (node (lf 120407194820755) (lf 12214255651) (lf 120407194820755) (lf 120407194820755)) (lf 855784546461073558) (lf 120960373522580) (lf 2056315)) (node (node (lf 123708011454623) (lf 117660629778496) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705591) (lf 123710025195735) (lf 3449251)))) (node (node (node (node (lf 2483200005) (lf 3359007) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 1925315) (lf 29140078370853) (lf 29140078370853)) (lf 140200551768223) (lf 9371954918370892693662)) (node (node (lf 774704907479523460) (lf 3473751) (lf 774704907479523460) (lf 774704907479523460)) (lf 10994736881380318609442) (lf 127008023044231) (lf 136904835915945)) (node (node (lf 30238650327059) (lf 85771570872336) (lf 30238650327059) (lf 30238650327059)) (lf 11879686313) (lf 14966972615) (lf 974899)) (node (node (lf 103914654638229) (lf 17046986878) (lf 103914654638229) (lf 103914654638229)) (lf 33539064504349) (lf 104576584825608357357961242) (lf 114852675792886373586534460))) (node (node (node (lf 1543626759) (lf 3244331) (lf 1543626759) (lf 1543626759)) (node (lf 8412490009117514285188) (lf 123159664394326) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 123709823778976)) (node (node (lf 783713206245908614) (lf 3375461) (lf 783713206245908614) (lf 783713206245908614)) (lf 7315365933) (lf 128106595147973) (lf 1007723)) (node (node (lf 100615985488019) (lf 13087506460) (lf 100615985488019) (lf 100615985488019)) (lf 12148170899) (lf 14027448521) (lf 1859763)) (node (node (lf 122608365609119) (lf 100067638165556) (lf 122608365609119) (lf 122608365609119)) (lf 103916399665309) (lf 68725718491165) (lf 115457138711701987074490430))) (node (node (node (lf 7305658333200028598407) (lf 3522871) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127005875314855) (lf 15772450916) (lf 127005875314855) (lf 127005875314855)) (lf 1630403) (lf 1044961022799544484)) (node (node (lf 1543675923) (lf 3162479) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 1794255) (lf 139104127590605)) (node (node (lf 10738630792) (lf 13087522846) (lf 10738630792) (lf 10738630792)) (lf 846776247694688404) (lf 6107619411) (lf 16712130743)) (node (node (lf 35736342732817) (lf 117659958689846) (lf 35736342732817) (lf 35736342732817)) (lf 9298010295745849426076) (lf 139103053652125) (lf 1729453183732547648))) (node (node (node (lf 11342520453) (lf 3342663) (lf 11342520453) (lf 11342520453)) (node (lf 10920940892388331929608) (lf 139654889193596) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 15369543813) (lf 9076870067985174806694)) (node (node (lf 10537312403) (lf 3375485) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 15906480325) (lf 140203773255855)) (node (node (lf 981886983818403986) (lf 1335363) (lf 981886983818403986) (lf 981886983818403986)) (lf 1107989974220062870) (lf 6376054855) (lf 8523833435)) (node (node (lf 123705863938193) (lf 12885778496) (lf 123705863938193) (lf 123705863938193)) (lf 69823216607263) (lf 140202833862871) (lf 3457287))))) (node (node (node (node (node (lf 1335429) (lf 3178773) (lf 1335429) (lf 1335429)) (node (lf 123708011454609) (lf 13422362691) (lf 123708011454609) (lf 123708011454609)) (lf 106115691372703) (lf 140202699612375)) (node (node (lf 13490266249) (lf 3162443) (lf 13490266249) (lf 13490266249)) (lf 97318121808009) (lf 56630687883271) (lf 57731139051561)) (node (node (lf 10537312389) (lf 3539325) (lf 10537312389) (lf 10537312389)) (lf 35737416605713) (lf 1695823) (lf 130857723297968)) (node (node (lf 51131384569883) (lf 14362632278) (lf 51131384569883) (lf 51131384569883)) (lf 12819341499) (lf 135804653068487) (lf 16980598971))) (node (node (node (lf 11074084997) (lf 3195173) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 17046683715) (lf 55528894341157) (lf 55528894341157)) (lf 1581121) (lf 6510321697)) (node (node (lf 17043571204103) (lf 3227993) (lf 17043571204103) (lf 17043571204103)) (lf 1532079) (lf 1646665) (lf 136904835899593)) (node (node (lf 47832446984199) (lf 123154966773776) (lf 47832446984199) (lf 47832446984199)) (lf 11879653521) (lf 16040714383) (lf 811059)) (node (node (lf 8117414157133615890572) (lf 13087604776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311925) (lf 14967070931) (lf 139105000063164))) (node (node (node (lf 79187223900077411688054791) (lf 3375413) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 56628003282983) (lf 16644751446) (lf 56628003282983) (lf 56628003282983)) (lf 106115624304816) (lf 1876069)) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 936859236700815496) (lf 1941613)) (node (node (lf 118209782210711) (lf 126454307012636) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 123709085556937) (lf 7852564533)) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472885) (lf 14832853149) (lf 1148555360443678942))) (node (node (node (lf 22541129293829) (lf 3350935) (lf 22541129293829) (lf 22541129293829)) (node (lf 127005875298439) (lf 15772467302) (lf 127005875298439) (lf 127005875298439)) (lf 55530236715013) (lf 108203214782563847118798918)) (node (node (lf 12013707411) (lf 3342703) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 1679437) (lf 69826438291503)) (node (node (lf 10404369013426366930962) (lf 126454441230366) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437512784544503578662) (lf 14698602707) (lf 16577781943)) (node (node (lf 88521357631633) (lf 15772074038) (lf 88521357631633) (lf 88521357631633)) (lf 35738356211759) (lf 53332690001999) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 3244315) (lf 1597575) (lf 1597575)) (node (lf 417827) (lf 15033172035) (lf 417827) (lf 417827)) (lf 140200686117023) (lf 122609976598687)) (node (node (lf 42333143965709) (lf 3342667) (lf 42333143965709) (lf 42333143965709)) (lf 792726454291169416) (lf 113812943986823) (lf 15638257893)) (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (lf 106114751783081) (lf 7449731143) (lf 129757943038128)) (node (node (lf 85837127663781805736230924) (lf 15435874339) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12550824091) (lf 1108003719927611542) (lf 9372081034554964132026))) (node (node (node (lf 11074183301) (lf 3375401) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 125357748158536) (lf 95119098552453) (lf 95119098552453)) (lf 70922862567473) (lf 123710025212065)) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1053944579064430754) (lf 4899528713) (lf 16712016041)) (node (node (lf 14429642899) (lf 86871887822876) (lf 14429642899) (lf 14429642899)) (lf 3691421747) (lf 53331750412305) (lf 2023651)) (node (node (lf 86441664369572614550798358) (lf 125355600674856) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33538661785629) (lf 9224371956933029675162) (lf 2089087))) (node (node (node (lf 13355786375) (lf 3506485) (lf 13355786375) (lf 13355786375)) (node (lf 56628540203047) (lf 126458870415456) (lf 56628540203047) (lf 56628540203047)) (lf 106115489988768) (lf 107598678076773038304034852)) (node (node (lf 6493974569610265067656) (lf 3506535) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992653) (lf 745549) (lf 13429788191944845393964)) (node (node (lf 10805764233) (lf 139648446742556) (lf 10805764233) (lf 10805764233)) (lf 11363716796102272647188) (lf 14027432081) (lf 8523800631)) (node (node (lf 1318945) (lf 16644472884) (lf 1318945) (lf 1318945)) (lf 103915996946589) (lf 15101304989) (lf 1148553160883421374))) (node (node (node (lf 9731907719) (lf 3506497) (lf 9731907719) (lf 9731907719)) (node (lf 8486322021408760414342) (lf 2031723) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (lf 12819226791) (lf 5436448781) (lf 16040911055)) (node (node (lf 120407194837147) (lf 11274616867) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730988573316399126) (lf 14765670596) (lf 2040054)) (node (node (lf 12953329823) (lf 12885450816) (lf 12953329823) (lf 12953329823)) (lf 69823350956079) (lf 69825498701855) (lf 3326211)))) (node (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 1466531) (lf 15435874371) (lf 1466531) (lf 1466531)) (lf 105015642808479) (lf 8265145767599913156766)) (node (node (lf 112710479126669) (lf 3359063) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915957384) (lf 127008023109831) (lf 15638257865)) (node (node (lf 12147990677) (lf 3178881) (lf 12147990677) (lf 12147990677)) (lf 11879702673) (lf 14027448519) (lf 958515)) (node (node (lf 103914386186389) (lf 2031779) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026805) (lf 23086235720) (lf 114852675792889672658288700))) (node (node (node (lf 1105927) (lf 3522857) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 16644636744) (lf 125906229502117) (lf 125906229502117)) (lf 96718788228421268288176160) (lf 123709958095008)) (node (node (lf 113810124972175) (lf 3490145) (lf 113810124972175) (lf 113810124972175)) (lf 7315267629) (lf 5436416009) (lf 893035)) (node (node (lf 12282159239) (lf 100066027552796) (lf 12282159239) (lf 12282159239)) (lf 3691405331) (lf 53331750363153) (lf 2056403)) (node (node (lf 105014166282395) (lf 16644374568) (lf 105014166282395) (lf 105014166282395)) (lf 106115557187765) (lf 68725987057741) (lf 115457138711704186634747966))) (node (node (node (lf 11208417415) (lf 3424567) (lf 11208417415) (lf 11208417415)) (node (lf 96218610196615) (lf 138553498501216) (lf 96218610196615) (lf 96218610196615)) (lf 680003) (lf 130307497435301)) (node (node (lf 7674638256168252850312) (lf 3178861) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1433647) (lf 1679555) (lf 16980484301)) (node (node (lf 10738647188) (lf 100066161770526) (lf 10738647188) (lf 10738647188)) (lf 103366241173668) (lf 15101206673) (lf 17114800375)) (node (node (lf 35736342749201) (lf 12214362166) (lf 35736342749201) (lf 35736342749201)) (lf 7084401006900703232156) (lf 16980353229) (lf 70927023611969))) (node (node (node (lf 9731907717) (lf 3227973) (lf 9731907717) (lf 9731907717)) (node (lf 10920688686960707141640) (lf 17047576702) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15369609413) (lf 8781695141208057757862)) (node (node (lf 29139004465171) (lf 3449251) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 14832771277) (lf 16040714415)) (node (node (lf 837756402579759250) (lf 12215148598) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220161190) (lf 14765555860) (lf 8523849851)) (node (node (lf 10805813393) (lf 123158187999296) (lf 10805813393) (lf 10805813393)) (lf 69823216705567) (lf 140202833862875) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3408159) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 2031683) (lf 55528357437477) (lf 55528357437477)) (lf 7084410014100092207262) (lf 9371950412022486253726)) (node (node (lf 918820095555379332) (lf 3490135) (lf 918820095555379332) (lf 918820095555379332)) (lf 1433773) (lf 7896134315035445444742) (lf 128108608430249)) (node (node (lf 47832446984211) (lf 86871082516496) (lf 47832446984211) (lf 47832446984211)) (lf 106114751766673) (lf 16040714439) (lf 1007715)) (node (node (lf 121508719763613) (lf 98967321215016) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860085) (lf 14967087323) (lf 139105067180253))) (node (node (node (lf 2617368583) (lf 3309867) (lf 2617368583) (lf 2617368583)) (node (lf 8412526037914533249156) (lf 125358687682646) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421857) (lf 1859683)) (node (node (lf 927828394321764486) (lf 3391845) (lf 927828394321764486) (lf 927828394321764486)) (lf 90673421238059478307602444) (lf 110514274869385) (lf 1941739)) (node (node (lf 118208171532435) (lf 109961632350236) (lf 118208171532435) (lf 118208171532435)) (lf 12550856883) (lf 114912858284177) (lf 1728691)) (node (node (lf 122606218043535) (lf 12080144436) (lf 122606218043535) (lf 122606218043535)) (lf 139100906021045) (lf 15101305051) (lf 115457101795695841518534718))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 127004935774343) (lf 16644866148) (lf 127004935774343) (lf 127004935774343)) (lf 1728707) (lf 1062975421309026468)) (node (node (lf 1812111379) (lf 3211631) (lf 1812111379) (lf 1812111379)) (lf 4228243495) (lf 1925327) (lf 139104127590573)) (node (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (lf 103366241058964) (lf 6107586579) (lf 17114783975)) (node (node (lf 53328528777233) (lf 123157516910646) (lf 53328528777233) (lf 53328528777233)) (lf 1564735) (lf 9298167940976811278492) (lf 3162371))) (node (node (node (lf 13490004101) (lf 3375433) (lf 13490004101) (lf 13490004101)) (lf 10920940892388331913224) (lf 8412634141899923931268) (lf 1908841)) (node (node (lf 12147925139) (lf 3391869) (lf 12147925139) (lf 12147925139)) (lf 35737416622121) (lf 13758931085) (lf 9372022478413690945710)) (node (node (lf 981886983952621714) (lf 1597603) (lf 981886983952621714) (lf 981886983952621714)) (lf 9076653868811560468630) (lf 6376054807) (lf 8523833403)) (node (node (lf 123708011454621) (lf 15772155968) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405495) (lf 123710025162911) (lf 3178761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x29fe0e983e90869 0xdf2540c5db1295 0xde21bac3750e66 0x8cc1af437d8672) (w 0x1ddc3dc4a838226 0x2a1e3a783fb150b 0x100e201840d055d 0x1c6e38d87210f71)) (q (w 0xd6245fc901117d 0x18342c44a89878a 0x242c44b4a8b8ec2 0x2a364858852912f) (w 0x2a3e2f787d3150d 0x22d4548c90111fd 0xfe412283669527 0x209441e822b053a))) (q (q (w 0x1f7c3f287e10fce 0x19d254ac74f0002 0x34a54bc7330e7a 0x2ce27280a30166) (w 0x2a6639887370f8d 0x15c4368803108fd 0x158c3c287a50ade 0x64407281769537)) (q (w 0x69c1c5817e8323 0x1c8c1b44a9d8346 0x243c42d8a9f8f72 0x226c44f87f50fee) (w 0x24b418489b68feb 0x15c244dc06f00e2 0x2a8e3d28aa18e6e 0x2a96092832f06d1)))) (q (q (q (w 0x1632553c7830f49 0x2aae09a8aa98ec2 0x23f4556c90b1211 0x17c43cb87b9155f) (w 0x1642558c7770e9a 0x122c2c5c58b0e62 0x11cc2b94ab38bf6 0x1cdc55bc119156b)) (q (w 0xd0419f817c9573 0x2af639687a49577 0xaba55fc1f102b5 0x56a200c4010816) (w 0x1904333440b83de 0x205648088149583 0x15c2561c7830f51 0x24044354ac58222))) (q (q (w 0x1d5c3568a3a958f 0x2222564c76f0ee6 0x7bc4b14acb91f6 0x18ca566c15b040a) (w 0x103c0e14acf8aa2 0x242448588b295a3 0x1fec475872a95a7 0x2b563ac877091d7)) (q (w 0x23dc425469b8d36 0x2b3656689f69097 0x2b3410281f112b1 0x124c02e4acd82b6) (w 0x2334474889c95af 0x2b6e546884695b3 0xde256ec6b30ee5 0x132256fc7630836))))) (q (q (q (q (w 0x1aac32c4ae188e2 0x22de45c88b695c7 0x10c4572cac71091 0x22d43154ae78692) (w 0x2bae248858e95d3 0x2b42576c5ff0b19 0x11ac2b74ad183de 0x2bc63c187a695df)) (q (w 0x1d8430884930b21 0x2bce1f587b88b23 0x21a257ac90b10d1 0x212c1a94af7951a) (w 0x2b9c218871710da 0x2be6356877295cf 0xd6257dc1111269 0xc641574afd8e66))) (q (q (w 0x2c06235857695ff 0x712581c325089d 0x214c1b34b0583ca 0x2c262a8863c960f) (w 0xd22585c32f0691 0x292a1a4c3530e2e 0x267a1a9c7570eb6 0x4444e74b0d8222)) (q (w 0x2c4636887ac961f 0x20623f6c7ed1015 0x4444e847f78fee 0x206608889d29017) (w 0x134c41f88b11119 0x1d6c3b74b13853a 0x2c5e3ae876e962b 0x2c66082833d06b1)))) (q (q (q (w 0x111a58dc6b30ee1 0x124c00a4b1d864a 0x2c861ef8378963f 0x2c8e0f7840f0899) (w 0x210614e87f11081 0xde2592c5610ae1 0x16c14a4b278ec6 0x2cae12d83749653)) (q (w 0x1ea2596c7270c99 0x1d3453d4b2f87a6 0x2aae3088aaa9663 0x2b4e3158ad3150d) (w 0x2bea599c1e502a9 0x176c2b84afb8216 0x2cde0f28952966b 0x2ce626484f50995))) (q (q (w 0x212259dc2c1055d 0x288400a4b3d9202 0x1b5c3d64a21932e 0xf4c1ac45dd8bba) (w 0x2d0620982ae967f 0x10e457acaf51211 0x2c7e22e8b1e9687 0x2d1651e820513e9)) (q (w 0x2d1e0fd81e512c5 0x2d2610982150529 0x5525a5c6c70f59 0xb1c1574b4d83f6) (w 0x2d462ff858a969f 0x22f45a9c90b118d 0x2d5e3be87b896ab 0x2d66398873f06f5)))))) (q (q (q (q (q (w 0x16ba5adcb550cd5 0x3940e14b5d8f0a 0x2d863588b4896bf 0xa725b1c5d10c65) (w 0x1d5c3b7483f907e 0x7c4302863a96cb 0x2da62d2863696cf 0x13925b5c4fd0e09)) (q (w 0x18f428e859f09f6 0x5c42d74b6d8c76 0x8b414c4b6f8ad6 0xc743874b718632) (w 0xc3c14b4b738db2 0xcec0a582af00ae 0x2dc65b88b4901d6 0x25464a8895d0029))) (q (q (w 0xdea4aec5bb031d 0x85c4bb8b758ed2 0xce459f4b77842a 0x1ac41928296967f) (w 0x7e41e6844e96f3 0x2df657b843496f7 0x240a5bfc84b1205 0x2dfc3cb4b8191ee)) (q (w 0x1e5a5c1c34916ff 0x168c3a04b858b76 0x2e262ec8b00970f 0x56a5c5c08502a9) (w 0x16c43cb4b8d810a 0x2e4623e8572971f 0x1e5a5c9ca8d11f9 0x21a447e84350c4e)))) (q (q (q (w 0x1d3c1b388531216 0xd9a5cac77707d6 0xfac3a787971726 0xfac1b34b938eee) (w 0xfac5be8366972f 0x2b1c47f4b998e9e 0x2b525cdc435158f 0x24044184ad58cde)) (q (w 0x41c0ae4b9d9092 0x20cc47b886c973f 0x160c3fc88a09743 0x11c432e4ba390ba) (w 0x11ac2a484cc974b 0x16ec5bf834a974f 0x237a5bfc7450766 0x2b2e37484d31596))) (q (q (w 0x1f1a440c8f71101 0x23dc42b4ba98f06 0x1ee41b38857921e 0x20f447a87e49757) (w 0xf441574bad8002 0x20ce47b8832975f 0x1e5a5d7c3bf175d 0xd2a5d8c7f311fe)) (q (w 0xcbc1b34bb3865e 0xaba5dbc74f176b 0x10821e0c3c107aa 0x10860e581c5071a) (w 0x3ca3f7c7f10fdd 0xb2415747f1867a 0xdf41ad83590822 0xcfc3a04bb98672))))) (q (q (q (q (w 0x227e45c889e9777 0xaba5dec22304f1 0xfac5db4bbf867e 0x17bc1fd8baa976f) (w 0x2f063bb87d30e9e 0x1e5a5e1c3ff0891 0x2e6c3cb4bc591fa 0x2f265728434978f)) (q (w 0x1b6c2724bcb869a 0x117438687070a2e 0x1c341638704979b 0x2a963aa8aa4979f) (w 0x2f463828bcf0dc1 0x1e525e9c78b055d 0xe9c3a2843b158e 0x220e45c888297ab))) (q (q (w 0x113c22683c90801 0x1f940004bd783d2 0x1fec58347e58fce 0xbbc17384468fcf) (w 0x1c3427c86e0960f 0x5b40e34bd98e0e 0x98c5df837897b7 0xce41ab4bbf842a)) (q (w 0x20de3fc883697bb 0x214242ec7f910b9 0x2eb414e47f98ff2 0x20f641e829c90a3) (w 0x134a5d6c72706cd 0xedc157488b9116 0xf3c1de82ae97bf 0x2f860b785ae879f)))) (q (q (q (w 0x196a5f1c7890c16 0xb241ac4be58da2 0x2e5e3a78b9697cf 0x196a5f4c0ef0689) (w 0x1c8c3dc46df8dbe 0x1f843ef800097d7 0x1f8647488348fbf 0xdb241ac6c517a5)) (q (w 0x1f225e9c75507d2 0x1c741b24bed8f06 0xcbc1b5436586da 0x3d42d8857086db) (w 0xfac38b8bc697df 0x9ea5f8c7771732 0xdaa5f9c2230d0e 0x2ed23fdc7fb10a6))) (q (q (w 0x5ac0d24bf596fa 0x2fe6391879697ef 0x212447f8bfb869a 0x23e440647f38fe6) (w 0x212619180d4901b 0x26ea47fc47d0aed 0x3ca5fec9ab0bd2 0x30060818bff82d6)) (q (w 0x1d14482884f17f5 0x300e03b80d097f7 0x214c602c90b105d 0x301e0b781a490a7) (w 0x2ed2604c32f1781 0x2f241a54c0b87d2 0x30362b0858c9793 0xe461c8838f0e81))))))) (q (q (q (q (q (q (w 0xf62607c0931805 0x30460d182c30716 0x572609c2f10181 0xc2421d4c15810e) (w 0x30661d98938982f 0xf6a5efc3c317bd 0x2b6c1a64c1b8592 0x307e57b8364983b)) (q (w 0x118c2bb4c218872 0x309628b86349847 0x15ca613c83704f1 0x242c45e4c298ac2) (w 0x17c41f887b89857 0x30be0998378985b 0x30c61a787270c95 0x30ce38684f90e0d))) (q (q (w 0x1dc261ac2f10189 0xc4c5ef4c378d5a 0x15ba61cc44d0892 0x30ee2e6876f0e62) (w 0x1ccc3d3865306ad 0x30f63b9876f0e5a 0xd5a61fc6a10ed9 0xb1c3d387390582)) (q (w 0x310e18a844c9883 0x2c4a622c0b501ad 0x2422623c16302ca 0x23dc48749099856) (w 0x1db634a876c9857 0xa842114c498eb2 0x190c33c4c4b853e 0x2302626c7590d22)))) (q (q (q (w 0x313e3ca8b819702 0x1622628c5fb0b11 0x163a629c5670bea 0x5045104c558ad2) (w 0x113c160835e98af 0xee41e482ae98b3 0x317619082ae98b7 0xd5a62fc321089d)) (q (w 0x3186150833b047a 0x318e02c805b06f5 0x319637286e71625 0x1332633c7250cd5) (w 0xbbc1364c698aa2 0x31ae39f8b5906f2 0xd6a636c7250b05 0x31be086815d004e))) (q (q (w 0x160a543c5f1150d 0x216444e836f0e52 0x1efc391836e98e3 0x23dc474890f10b2) (w 0x316a639c8cb119a 0x31d6226844f080a 0xc541578c5b1785 0x2f7a5e1cc750642)) (q (w 0xf0c62f4c75862a 0x4942f88c7098bf 0x151c31e4c7187f6 0x31ce639866898ef) (w 0x28d2460c8f71181 0x1b1c3d34a358d5a 0x30ae61588ca98f3 0x100263dc6a113c1))))) (q (q (q (q (w 0x31f6224844f0642 0x18ea466c8e91199 0x4ec5bb4c7f8a82 0x15042fd863a96ef) (w 0x231e60288c69903 0x311a602c07f173d 0x2a44284c838152 0x6cc0b18161014e)) (q (w 0x230a642c1d1035e 0x940ab48c391d2 0x1a443b84c8782b6 0xe1c60d4c898eb2) (w 0x113260dc35b06b2 0x101462e4c8b85ce 0x3176224844f07fe 0xaba646c26306ed))) (q (q (w 0x5b41c94c8f87fe 0x94013835e9923 0x32560b681a49927 0x2cea64bc6d10f4d) (w 0xd7c19d8b3b85d2 0x15ca64cc44f06b2 0x100c6214c9b8222 0x327e37687c6993b)) (q (w 0x326a650c73d06b5 0xbb43e44ca38ac2 0x1fbe3f7800085db 0x62c0c7808d188d) (w 0x92c5344ca583a2 0x32a63af8674994f 0x197a655c5f50b15 0x99c1bd4cad858e)))) (q (q (q (w 0x11342028bde995f 0x2d40e54cb1889e 0x32d61c384229967 0x32de3ea83f11561) (w 0xf6a5a0c4191681 0x8e41ad4cb9854e 0xdf4177837a9977 0x19043344cbd8672)) (q (w 0x32363b38c8c997f 0x32d61be8cbd1969 0x2aa25f3cbe706b5 0xc0a54cc18bfa) (w 0x227c2c14cc3800a 0x21c2663c913198b 0x245421b887190e6 0x332e5a0837c9993))) (q (q (w 0x69a666c55701b1 0x19043354ccf8056 0x2ee465a4cd18906 0x2ee619c8359197a) (w 0x334265ac7631995 0x1f543cb4ccb8ea2 0x20d43e44cd18eee 0x15cc238823c99a7)) (q (w 0x1a5c2654cd586b6 0x10042264cd78aa2 0x23dc4654cd983ea 0x23de1b08b769197) (w 0x310a5bbc5cd0ae1 0xf2c1dd82af080a 0x33762f0863699b7 0x337e1e583bb055d)))))) (q (q (q (q (q (w 0x338614f82a707b9 0x15ca671c6430ce5 0x43c0ae8ce58052 0x33246164ce78e62) (w 0x33a63a683f10eee 0x55a411c8731045 0x1ddc3db4ceb8266 0x335e24a8cd699db)) (q (w 0x20d2616c7771859 0x33be3e787cb0dea 0x33c651c83ad127d 0x2d0e61683f11685) (w 0x33ce19c813315bd 0x31d66588c7518b9 0x20d415784150f95 0x1ce435f87a69963))) (q (q (w 0xf1c22483591932 0x1f3439687ce9933 0xce419e814a8f9b 0xac165823c8f9f) (w 0x30d60298c3499eb 0x33d2029c0531825 0x8541374c138426 0x9ae10a826a84df)) (q (w 0x1e3a1a2c2170689 0x1b0437f478f8d8a 0x129622e84a48dff 0x1912250c45d0941) (w 0x117424f464588c2 0x11fe22d847e893f 0x9c2134c21504d1 0x8541364271842a)))) (q (q (q (w 0x128e22e84a284db 0x8f2370c6bf0dc1 0x84c11d423d8426 0x8fe109823e8477) (w 0x1daa120c2130481 0xe3c5f44cf58eb6 0x2cee1098b3a97d3 0x1b3a544c1091511)) (q (w 0x1adc36646cf8d6e 0x94e10682528d9b 0x1baa244c4550911 0x114c23446eb8d72) (w 0x1ba635c86e888d3 0x1642115c20b0455 0x1d746174591828a 0x303e0fb8c0e985f))) (q (q (w 0x2bca665c6811995 0x4945e94af38e9e 0x30b63a68c2c97a7 0x31c2620c3d11881) (w 0x1d3c3fa4c718e9e 0x2db622d8b6c8feb 0x2f325dfc767177d 0xaac6304bcd8546)) (q (w 0x31ae3988c6a98c3 0x2eaa54dc4e11535 0x1f545f84bab8e9e 0x2d0e3a68b4297e3) (w 0x2e4a632c6b918c9 0x1d4c6394b938faa 0x2ce00780b298e7 0x254ac20b1529))))) (q (q (q (q (w 0x1f8c00047eb8fd6 0x63f480008fc7 0xa72023c7fd008d 0x20ec14e47e99072) (w 0xafe42182be853b 0xe123fec85f0709 0x218c1c2483990c2 0x20ee44384d2870b)) (q (w 0x134a421c88909a5 0x223c269485f911a 0x1456448851489a7 0x1caa2cec8af0b39) (w 0x23cc395486191da 0x221e478872a90c7 0x2072395c8ef0e55 0x242c3fe481d9216))) (q (q (w 0xafe48082be8ffb 0x218241cc9011071 0x23a402348619202 0x14564748514808f) (w 0x1672410c8b91041 0x21cc40d459d9172 0x201643988049037 0x23721c2c8730709)) (q (w 0x23e43f4487391f2 0x20ee47c883a8fd3 0x2192413c8fb104d 0x23ec46c486591f6) (w 0x1f8e47d87e29113 0x210a14ec8fb0539 0x23d4415484391f6 0x21de47a88769057)))) (q (q (q (w 0x2352446c8f5114d 0x238c000488f91c6 0x204645888108003 0x22aa43cc8b110f1) (w 0x22c43f548919162 0x217e458885e8fd7 0x52400c8671001 0x136c00a4867943a)) (q (w 0x117e22f801489b7 0x5222dc45b0029 0x117400a445188a2 0x1186230801488bb) (w 0x5226bc4d70029 0x269c00a44e189c2 0x22ae50a8014914f 0x52457ca090029))) (q (q (w 0x289400a48b193e2 0x235651480149173 0x5246cca0d0029 0x286400a48dd93b2) (w 0x23a6508801491c7 0x52476c9c10029 0x4c2724015927a 0x23be4bf84e48027)) (q (w 0x1392004c00909c9 0x264c477400f801e 0x219e4c9886689cb 0x2fa2322c2190c89) (w 0x25f422848ef842e 0x118610c846088a3 0x22aa453c971114d 0x260c45748ab931a)))))))) (q (q (q (q (q (q (q (w 0x22c64bd88b0915f 0x235245cc9991171 0x261c46c48d5933a 0x23764bb88dc91b3) (w 0x23a2471c99111c5 0x25cc47648e99316 0x56498801491db 0xdd2478c7d51859)) (q (w 0x136454d48f3977e 0x23e63ea8b4291eb 0x2dc2059c0030165 0x88c61848fb8672) (w 0x3c004845e9203 0x159454c86f31217 0x2a9457b84309263 0x88c327493d87d2))) (q (q (w 0x88c596834a8c9f 0x24c4300890a92ef 0x15942b186bf0dae 0x242e2e685711546) (w 0x117a498c07319ad 0x15c42bb856508e6 0xe9c4a6497b8b9a 0xcc4428497f874a)) (q (w 0xd3411089938666 0x11c426649a78692 0x9c11e49c18d46 0x25da4ecc35b17ce) (w 0x27c63a38b3d117e 0x2400780131441 0x4b422d4a0994e2 0x4b45104a0d826e)))) (q (q (q (w 0x4941b44a11826e 0x1b541ed4a1587d2 0xd7c1ad865b0676 0x286635282351942) (w 0x2876369854b0e09 0x28962fb8601001d 0x2a92514c2d10f51 0xf6c1ac4a9b87f6)) (q (w 0x2cb639c878b17ce 0x229a5a1cb41164d 0x132a5b8c101021e 0x1c1a5dfc5510d62) (w 0x27b25f4c6990dda 0x1322616c3f107d2 0x4b409b8a0d08ba 0x335e119835a9863))) (q (q (w 0x24d61d383ad1269 0x180467bc5410c65 0x33ee2b2845a99f3 0x276a67ec577158a) (w 0x6ca4afc95f07d2 0x6cc05581af1906 0x24f61d2893c9907 0x30761978c1d1549)) (q (w 0x4b44534cff87d2 0x176c3d64d01826e 0x3416206844c9a07 0x1124189831f191d) (w 0x118c2ba4c8f889e 0x34265d082789a0f 0xcec685c02f06ad 0xba41578c6198c2))))) (q (q (q (q (w 0x326422784491882 0xd7c60981a69883 0x91c12688509827 0x343e3c187ca9a1b) (w 0xd62620c3c71881 0xaba630c33b18c2 0x2d5a189c31f0626 0x1cdc2c7431f8bca)) (q (w 0x34461258cbe96af 0x9e2648c33b1921 0x3ca105c20d0416 0xda2689c569027e) (w 0x181c5044d15866e 0x34663c387a89a2f 0x114268dc24b0cd5 0x123c2634d1d8232))) (q (q (w 0x348608b85709a3f 0x14043d44d238bb6 0x349e2458a8a9a4b 0x1ea428085c51411) (w 0x2bba694c78315e2 0x4642b84d2b8bae 0x183c3048a089a5b 0x1da40a3858d1a5f)) (q (w 0xdaa698c5611a56 0x3c46a4d338492 0x36269aca770012 0x112a69bc09300f6) (w 0x208c0d74d39881e 0x21745568a9e9a77 0x29ca459c8bb1166 0x29ce35b86bd0f2a)))) (q (q (q (w 0x13fe27f802d08fd 0x162a69ec6bd0f25 0x1dec3cb4d3f8c1e 0x13321d0c3a11a83) (w 0x17645044d4388e6 0x4fc0a28a209a8b 0x315e0a48c569a8f 0x352616d82dd0f6d)) (q (w 0x1adc41d88d70d9d 0xc343f488449a97 0x11a43f7887a861b 0x114e229801f10f7) (w 0x192a6a6c33906b1 0x1c9c33546bb8d76 0x354616d83669a9f 0x1e7269ec6b71a79))) (q (q (w 0xe6c6a04d53856a 0x116022866a9a83 0xb6616e82d9197d 0x1126a6c3c71a99) (w 0x13a423440458086 0x355e376870c9aab 0x14e26acc6410c91 0x1ed2267c4d1099e)) (q (w 0x19ca268c6bd0d72 0x1af637686970922 0x116a35dc6b70d75 0xf8c21a4d5b8066) (w 0x1b6411e4d5d8736 0x358600e827a9abf 0x1f426a9c2b71aa5 0x1da41be4d638dda)))))) (q (q (q (q (q (w 0x359e1ef87b89acb 0xdfa6adc2131ab5 0x200444a4d69828e 0x24627780910a72) (w 0x177a277c77f0f6d 0x2ea229cc57309f6 0x1b6457848018de6 0x3526b5c3d1112b)) (q (w 0x11726b6c0b70a8a 0xc842254d6f8026 0x35c620781e919de 0x35ce42f88db0d99) (w 0x20fa6bac8e70dd1 0x19d26bbc2ff0606 0x9f26bcc6f104c6 0x16326bdc4391742))) (q (q (w 0x335262bc76918ae 0x2adc19e810517ce 0x124c0a4858e99ab 0x11ac2634d7d8ed2) (w 0x181c0258a090a92 0x1d8469385890b1e 0x10d26bfc4930ac2 0x90c13d4d8190e2)) (q (w 0x21b421a4d8386fe 0x1ef438c87ba9b0b 0x1ef621c8af50f77 0x162a6c3c8210365) (w 0x2bca6a3cd471a5e 0x2a3455683690e46 0x329e33e8ca69b13 0x33ba6c5c7531a21)))) (q (q (q (w 0x231c13e4d8d8806 0xc542018cd29b1f 0x2ab43dc4cd38642 0x1e4c5c086489b23) (w 0x1e4e3a186c909d2 0x1a0c688850f0cd5 0x143e12587530c82 0x6e606c81b901a5)) (q (w 0xaba5c0c4910995 0x1e1c33c867305e6 0x1eb43d486d90e6a 0x2e0634b8b809a23) (w 0x364e29e85491411 0x15c42b984fb08fd 0x365e00281051b2b 0x15142ef81e701a1))) (q (q (w 0x33426ccc4dd016e 0x1e1c3d34b9b9736 0x2ebc36c87a69b37 0x1f0c3a04d9d855e) (w 0x367e0078d5a8f87 0x13ec6d0c00908fd 0x23426d1c5710ae6 0xeb45e34da590ba)) (q (w 0x217a5e3c7d90b76 0x20ba2f2c5ed0bca 0x2e842184da78fce 0x34d26d4c27d1743) (w 0x1eea69aca770026 0x2ab45424dab922a 0x92c6c7866a9b5b 0x363e34186410ea6))))) (q (q (q (q (w 0x36be1908315055d 0x36c610b821306ad 0x35ba6d9c73906b5 0x346a6b7c48b0926) (w 0x2a341b44db58ea6 0x1d3c6c44db790d2 0x36e6082845c9b13 0x36ee1f485ef1b11)) (q (w 0x2ada459c74f1165 0x11bc2664dbd8ac2 0x122c30785889b7f 0x36261f58d889b83) (w 0x1312322c6c30c89 0x3082361c4cb0052 0x92c6bd4dc38496 0x342e68583589b8b))) (q (q (w 0xd92692cd2515e1 0xe5463c4dc78236 0x37262b4845e98f3 0x2f426e5c7770f69) (w 0x1bd43e44dcd8de6 0x1b5c2eb8aa69b9f 0x1bd420e87c89ba3 0x45c1e783589ba7)) (q (w 0x17bc1f887bc9bab 0x375e3ab876a8f7b 0x1e9c6858d5f06ad 0x19221abc72d0e66) (w 0x357e3a184650d92 0xd9a6ecc4fd08fd 0x376e3a983e7049e 0x199a6eec25106d5)))) (q (q (q (w 0x3526efc50b0a12 0x16226f0c0d70046 0x1a5c3394de38c0e 0x1d8435e4de58dda) (w 0x19cc56a86748d7b 0x379e1d3879495ab 0x28a6f4c4710479 0x8e06a80d70046)) (q (w 0x3626f5c5350c55 0xbd40604ded8146 0x5726f7c1c7038a 0x31626f8c07f021a) (w 0x2fb262cc4030786 0x4c44534df38ec6 0x1b4411e4df58256 0x15da6fbc7a7059a))) (q (q (w 0x1b443d24df98b9a 0x336e66d8c5c9bf7 0x32ba381c7030f49 0x4ec0ab4caf8ece) (w 0x1d7c3768cd29bfb 0x37fe1ca8b8e99a7 0x2bb2700c04f0941 0x1fe41a84aed826a)) (q (w 0x381629b89209c07 0x562549ca930c55 0x1632703c37b009a 0x1c045784e098276) (w 0x2fb437a8cdf088e 0x383613083749c17 0x2a143bb8bb11219 0x1eb25d8c5bb0766))))))) (q (q (q (q (q (q (w 0x1dc0ae4e0f8db2 0x340603b8d009c23 0x384e09d8b590b1d 0x128270ac07308bd) (w 0x163c2c68e178a3a 0x386e3ad85691c33 0x4ac0988077114d 0x387e098815a9c3b)) (q (w 0x1dca710c06f03da 0x100c2244e238d42 0x195411e4e2598be 0x12c0ae4e278066) (w 0x11cc6f44e2982ae 0xd6c5f3823c9bd3 0x38b604a80d89c57 0x38be36a82370cb5))) (q (q (w 0x2a12718c6430cb5 0x15842c74e338e9a 0x38de02b826c9c6b 0x30fa71cc24306e9) (w 0x176c5614e3b8eae 0x190c56a4e3d879a 0x26c4348c7590d22 0x1b4455e8c3e95ab)) (q (w 0x39062b0856e9c7f 0x15ba721c315088d 0x17343d64e4588e2 0x39260a48e349c8f) (w 0x354e1d58d530875 0xd9a725c5510c75 0x15c2726c20d041e 0x2e6a727c56f0062)))) (q (q (q (w 0x81431b4b9b8faa 0xd6419e8d5a9ca3 0x1fd42c14e5386be 0x395607284508feb) (w 0x16942d68e4f0ae2 0x285c68d89a49caf 0x115433f86950d5e 0x281a72cc8cd08b2)) (q (w 0x17c46634e5b8b26 0x115c22a812511e2 0x18dc5074cc78eaa 0x397e37a87cc9cbb) (w 0x15da72ac10f1ca9 0x23d2730c11508e6 0x358a731c6330aa2 0x12343394d638ebe))) (q (q (w 0x327e3af8c9e9ccb 0x368269dcd3b1141 0x15845554e6788fa 0xe9c4758bc49cd3) (w 0x2f1622c8457065e 0x5e2612c5fb1849 0x18d2735c1fb03e2 0x34ec2c14e6d8a82)) (q (w 0x1f3269dc45708aa 0x39c63798e6f8c02 0x39ce009800908a1 0x324c0ae4e758a82) (w 0x39de39f8c9a9927 0x55a73cc3591ca6 0x39f60bd8e7b83de 0x39fe0fc81ef02f1))))) (q (q (q (q (w 0x8ea740c7650b1d 0xf343d64e83859a 0x3a1e04381589d0b 0x346a575c76515d5) (w 0x1ea268dc45908aa 0x152c73a4e89879a 0x34760728d1c9ceb 0x1142745c23506bd)) (q (w 0xd7c1ac8239067a 0x3a3e23885729d1b 0x3a4637986130f99 0x1e9a3d5c5db0f55) (w 0x4542284e938796 0x184c0044e9581ca 0xa9c1c58cb11a4a 0x25f40be81790542))) (q (q (w 0x34963c187571436 0x37e430184f91ccd 0x3a5431b863d12f6 0xe2c0bf817d03d6) (w 0x393c39b87a90f4a 0x114450d897d0b9a 0x4942f58d3a92f7 0x282c2398e5a9ccf)) (q (w 0x43c2ed8b250aee 0xda408d81589d2f 0xe9421a8869151a 0x356c1ae89bf065e) (w 0x3a66228810f0052 0x115c22a811b0fe9 0x1a9c3b547f58e9e 0x1fc3fa81589d37)))) (q (q (q (w 0x282c2f48593140e 0x1f5c74c85730ac2 0xe2c513874f07d6 0x24ec0be8d2503c2) (w 0x25ec507810f1d2e 0x309c46247f588a2 0x309e3c18dd292f7 0x287c72b87f513ad)) (q (w 0x65464947f593de 0x304a649c11307a6 0x324c0f28e8d1506 0x5fc0be83d30226) (w 0x395c3fa88ef071e 0xb42ba47f588a2 0x5fc0f48e95034e 0x11443d487370f0e))) (q (q (w 0x1fd472b85db079a 0x2a0e3fc88c491df 0x1122609c7310ae5 0x5f41c5838d1cfe) (w 0x1fd672b87f511de 0x15cc06684c30111 0x11243b98159163a 0x14742c748ef888e)) (q (w 0xe344774c938b1a 0x3a407880e5000a 0x113c1748b4e91df 0x2d3e50d897d0892) (w 0x2d3c0fc81ef02f5 0x34963ad858c969f 0x2d3a746c5cd141d 0x4a477c7a711de)))))) (q (q (q (q (q (w 0x3a40788a1b1926 0x175c3d44b4f8eb6 0x2e2a5a7cb4f1d2f 0x21c14a4b8b83da) (w 0x86c11189a50d66 0x2cf45da834b0486 0x10d4434886b151a 0x3a6619783a50e8e)) (q (w 0x256c3ab86130f95 0xf7c1f583e9144e 0x375e3568dd69d3b 0x26fc74c87d7144e) (w 0x11c40f08a1306b2 0x281c2ed85731276 0x3c407287550b26 0x1ea47468e9d01de))) (q (q (w 0x284e3aa8e6681df 0x282c74b80ef0025 0x286c47789ef169e 0x23be2ab863c81df) (w 0x2d3e2c7851d0c35 0x1dba733c359137d 0x175c5924e8d8e5a 0x3a340774e978026)) (q (w 0xe2c1e68e7c81df 0x281c2618772879b 0x7c450785730b26 0x3c4072815702b2) (w 0x17ac72e4e7d81d2 0x216c44f85830bc2 0x66c4df832f142a 0x5ec09283d30326)))) (q (q (q (w 0x11543aa8e7d12b6 0x64e4f7838b08ae 0x3a5a72ec83104fd 0x1d6c2c6858f0a3a) (w 0x286c1e681931416 0x3bc07480f101ca 0x287c72b89d70fea 0x64e27d857281df)) (q (w 0xf362b085391649 0x15c20c9c1930ae1 0x6d40ae45398a72 0x1fc72d41b582b2) (w 0x117c0bc81b50feb 0xf3429c8a0b01e2 0x6d6507897d1caa 0x7944ad83e91425))) (q (q (w 0x57c3fa815d039e 0x158450584511d2a 0x396439543cd93ae 0x26fc3bb832f0e8a) (w 0x2d943b88a89144e 0x1cfc398845908ae 0x1cae2b08a0b0eaa 0x275c39583cd13dd)) (q (w 0xf3650f80ef1446 0x15cc0ca802902b9 0x114474a83cd0ae2 0x1cae68d89a4879b) (w 0x395c07783cd0369 0x125c54543cd941e 0x284e3068d248feb 0x15c40ca80e902ad))))) (q (q (q (q (w 0x6d474a83cd01e2 0x346a074c0ef1cae 0x10d2078c7530d0a 0x1abc39541b59b6e) (w 0xc2421c43cd8cfe 0x346e50d8e748e57 0x5ec150838d19dd 0x346c31d8b6703f6)) (q (w 0x1f545794d2592fa 0x346c3194db78eee 0x1d3c3a28bc50b62 0x34925e2c7d50eee) (w 0x395c50f80e90eae 0x7ec0cd86369a4b 0xd645f3838b07b6 0x26fc68e876f0e66))) (q (q (w 0x109c6928a27178a 0x287c0778a2301d2 0x285a5e2c9d71cae 0x232c6248773079a) (w 0x1ddc3ea8af3121e 0x287c0778a230e9e 0x3be5e285e113ae 0x287c0778b65144d)) (q (w 0x15cc673847e81df 0x1a8431e8e550b96 0x1dbc3988d1b15f2 0x3bc4f78773040a) (w 0x3a60748a1f1cae 0x115c1978745110d 0x3be3bb874f08b2 0x16321e6c5cb0aed)))) (q (q (q (w 0x191222cc58900b2 0x42c0be83910d42 0x127424c800f0326 0x158422c858f0b56) (w 0x3a40058a1b0272 0x12642c543918eb6 0x10e20a2c1450933 0x1162443c3e903b6)) (q (w 0x216a5e2c75b0ac2 0xe4467a4d1d9042 0x349602b858e8723 0x27ba72ac54b0c79) (w 0x73c0ff8d3b07d2 0x1e9269dc1250eaa 0x30ec396847f09fa 0x1daa61dc5cd0ede))) (q (q (w 0x2a8c6fc87310ca2 0x1b4436b847e9caf 0x39662e68aa31bf2 0x5f261dc4a71875) (w 0x30ec588838b032e 0x2c2e688f51cb2 0x65e50784a70006 0x16ac28c854b001d)) (q (w 0x72a61dc6370c7a 0xe340058e6b0262 0x5e40be86030176 0x16942e585cf001e) (w 0x3966507800b1436 0x39d650d81f11875 0x331c513875719dd 0x5dc4f782a1071a))))))))) (q (q (q (q (q (q (q (q (w 0x39ac0fd82050b56 0x5e2663c95b12fa 0x57c2f085ab1a76 0x331c61d4d3b92b6) (w 0x65c5118e591cea 0x282c507800b1436 0x30ec69d8ace832f 0x281c507800b1436)) (q (w 0x399a61dca0b032e 0x160c513889f01de 0x14ec31d85e1144a 0x174c0ca8a23001e) (w 0xe3c1c585d50332 0x30ec2d2817f02f2 0x2c22b8a1b08aa 0x65c5038a0f0eaa))) (q (q (w 0x3be505895b024a 0x5e6468885d172d 0x7c42658b6d0999 0x3a450d855100e6) (w 0x283c0cb8a0701de 0x1ab44eb80e90722 0x3a41c88197140e 0x2be472d40e993ae)) (q (w 0x3a607483911416 0xd32077c5e91b6d 0xa5a0cac32f0e8a 0x1584695419780e2) (w 0xe3e0858b348333 0x1cdc3d443918ac2 0x16b42d28570944b 0x30ee24a84c88b5b)))) (q (q (q (w 0x331e396873708b1 0x34760d78d1d06d1 0x24ec53f8af71429 0x24ee0f881fb12b6) (w 0x287a5b4c5ab16d1 0xc9438740e981d2 0x346e0078d1a9a77 0x15da72cc5611589)) (q (w 0x117a72dc11108e2 0x15a40794e678aca 0x39ae09780ff067a 0x15c273ac5fd0c65) (w 0x15845754e7d8aca 0x39ce0078e729d2b 0xc4414882ef0899 0x366e3688d9a9d2f))) (q (q (w 0x346e2a08a1b1a35 0x4942c14e9989ee 0x32043018a0b12b6 0x3a762f0845708aa) (w 0x18ea50dca1b1ce5 0x39ce74c8a1b1d3a 0x2efa74cc2e90e15 0xfac5cd4bbf810e)) (q (w 0x126609c84989d3b 0x286a74fc5651d1d 0x16ba750c5f50bf6 0x1f32751c5f70f12) (w 0x1e92752c5190a36 0x13e42b78ea78e6e 0x124433d4ea989ea 0x81431d4eab8eca))))) (q (q (q (q (w 0x3abe2e586329d5b 0x187a758c6af0ee5 0x135431e8b1503e2 0x3abc2e58b6509b2) (w 0x3c450b4eaf943e 0x3ace3568695140e 0x39ca75ac3eb06d1 0x7c431d863d0bf2)) (q (w 0x282c5138c7112b6 0x233444f8b1516ca 0x2694078824b119e 0x1dcc57c86af140e) (w 0x11546248a170ea6 0x3c67578a1f13ae 0x18da739c56708b1 0xcbc1d387d51276))) (q (q (w 0x3a8c4f789bf144e 0x16fc2b18e51158a 0x275c7398a0b0eaa 0x404228493b81d2) (w 0x16fc2b18e4f0ae2 0x11460788d1b1276 0x1cb439885bf0b5d 0x3c468d845101d2)) (q (w 0x24ee2e08d1a88a3 0x24ec68d87850e05 0x114451180f10ed6 0x16bc68d4703943e) (w 0x1cb4398893b01d2 0x3c42288a230e06 0x1d64759876a81d3 0x23341b2824b142e)))) (q (q (q (w 0x160c450889d10ba 0x289c4ad812507f6 0x286c3aa85f70bf2 0x178475085191416) (w 0x275c22b845501d2 0x1daa074c0f1143e 0x1a743b844518d5e 0x3a475889a488ab)) (q (w 0x3a6078854b143e 0x2baa078c85d1b55 0x46c1b444578ad2 0x24ee3568cf48e07) (w 0x282a4adc08713b1 0x3a45078b150b26 0x2c92074caf9140e 0x25c06c49bf8216))) (q (q (w 0x14f438640978a9e 0x1c3c28d870693af 0x281e23884c493df 0x1ad250bc6f70e0d) (w 0x78421a4a1b84e6 0x289e0878b909447 0x167c68dc4a10b11 0x36ae0c985df09ba)) (q (w 0x287a750c5611a4d 0xf7c1bf40e981d2 0x3ace2b3858c9d5f 0x303275bc10f02b1) (w 0x196275cc7690276 0x1bb454c4ebb8e76 0x197474186589d7b 0x3a7a741c73b0cbb)))))) (q (q (q (q (q (w 0x4dc7034e9f8202 0x3afe3b4837e9c0f 0xdd2760c7831bf5 0x2c5c0744ec38812) (w 0x3b1e2b08cc09d8b 0x2a9a764c5cd0add 0x4441ad4ecb8b9a 0x3b167628a1e9d9b)) (q (w 0x3b3e014803102b1 0x1da4026804f1c25 0x3b4e26c861a9da3 0x114276ac75d0ee1) (w 0x1d7474d4ed78eba 0x3b6618484309d37 0x3b6e11a80ff06b5 0x20024adc95b02b1))) (q (q (w 0x5c407948018c02 0xe9c21a41718ad6 0x1ee03d84c69dbb 0x373626a85411b99) (w 0xf3c648c4151921 0xc8c18b82af106a 0x163424e8dc89dbf 0x2bfa6e4c7650b16)) (q (w 0xc4414b4aff861e 0x1d9c1bb4ee184b2 0x147c02784a49dc7 0x19ca772c4c5099a) (w 0x1d9c5dd4ee78ebe 0x1bb43af867a9dd3 0x3bb6019823a9dd7 0x196c777c6590592)))) (q (q (q (w 0x19ac17082529de3 0x76c48f4ef38cce 0x1c441b44ef583c6 0x4143f847178e2e) (w 0xe340be4ef78aca 0x14ec2a3800e82fb 0x37ce5a08df29df3 0xb4477dc387055d)) (q (w 0x2fa77ec7a90f4a 0x14c1ba80510266 0x14e4c9834c80a3 0x264e3b085671bc5) (w 0x712599c1311665 0x4042b9417d82fa 0xecc5c24de38e62 0x4ec2c54b858eee))) (q (q (w 0x3c062e58aee9dff 0xec41a582bb0f39 0x303215dca91167a 0x120c3354f038eb6) (w 0x846108820d0ea2 0x163a782c4631935 0x2c5c4ca4f078276 0x335e08c8cd69e13)) (q (w 0xd6c5f38e270ae5 0x3c2e0e984349c4f 0x35a786c5611d1d 0x56a787c5570406) (w 0x44464c4f119da2 0x1b5c5784c99840a 0x3c562e68e589e27 0x260278bc73f06b5))))) (q (q (q (q (w 0x1a54356898f0422 0x1dcc33f8859119a 0x2e5c5b2899a9e33 0x1122106c20f041a) (w 0x1d7c5f6420f83de 0x11fa78dc6ed1337 0x1db44c74f1d8006 0x3c244ba87490ea6)) (q (w 0x3c7e42b87b68edb 0xbf4790c2050899 0x20dc726820b07be 0x8444b788d110ba) (w 0x263c3b9867f0d5e 0x25d457c8c491302 0x2c544c2876d1e12 0x3c2410689748417))) (q (q (w 0x261478c820b12f2 0x164c4c0420b962a 0x261410589890d5a 0x1ccc766420b962a) (w 0x17a43da420d8ee2 0x82c3b942118eee 0x15842e78ac48417 0x8140888c148edb)) (q (w 0x25d62b28cd492df 0x2f7a4bcc6ed17b1 0x26067128c5f193a 0x275a105c20b1329) (w 0xe545a549858de6 0x263e07a8c229313 0x337a4cacc130edd 0x28945bb49d78dea)))) (q (q (q (w 0x146431e4b4b8b9a 0x308e2d889be9827 0x1bfa22bc12f08ad 0x3276383870f0a36) (w 0x80c66ac5570c75 0x39362b08b769c4b 0x113a784c10f0a71 0x211a78cc2fd072a)) (q (w 0x158450947fb8ff6 0x3aa627b8ea89427 0x3b82724c7691c91 0x171447a4ee18d32) (w 0x28563aa8a1491eb 0x24f2327c7470c9d 0x1e0c596493d83a6 0x25d60088974965b))) (q (q (w 0x386a709c7691c25 0x137c6e64e1b8016 0x2e163a28b8489bf 0x33f2108c7d30421) (w 0x7845e34cfd8222 0x13ae2758792978f 0x36ea3c9c7d519d1 0x76c3de4ce98fae)) (q (w 0x24063a389008f7b 0x2ec26ccc4d51b31 0x1f5c5ca4bb18fa6 0x186426e861c972b) (w 0x19dc397867a8c33 0x19de19e8eda8c3b 0x365a33dc6831b15 0x1f4c5c24d8b8aca))))))) (q (q (q (q (q (q (w 0x8463a68210970b 0x2ec23dec7d70f79 0x38c62a4bb18e8a 0x88c3a3864c98ab) (w 0x4c6cf4d978c82 0x45c5508b2e9b3f 0x1144284b2f8bb6 0xd2c16d838301ba)) (q (w 0x2ed41b58279069e 0xcbc42e88370ff2 0xe0e105824b0ea6 0xe0c13c82b50695) (w 0x92c19788370ff2 0xb8c6d382788707 0x92c3a9868305b2 0x3743f542d98cf6))) (q (q (w 0x19341b5801f008a 0x2cf445f8a8d069e 0xcbc3a38831105e 0x1d4c320836101d2) (w 0x82c12586830446 0xe0c00c834e90a3 0xd84074832f0ff2 0x369e27884688707)) (q (w 0x1934325801b0956 0x214413d8383118a 0x19ac3a3883f10f2 0x19043a9824b0d06) (w 0x1ae4111832f05b2 0x218a428c20b0cf6 0x11a22afc7810abe 0x11a6278888b10ee)))) (q (q (q (w 0x2144234855f10f5 0x192c25584f1056e 0x1d1c1c188c50c9a 0x1ae4287836101d2) (w 0x9ec01d82790cf6 0x1d4c12586830cd6 0xd3a01dc20b0c82 0xc8c38743838452)) (q (w 0x19143a044698db2 0x1cc43998e268957 0x1abc2afc1110ede 0x2a0c32647818ee6) (w 0x19a2431c747069e 0x195423f4877975a 0x326c0c9887b8066 0x1c422f4bad8222))) (q (q (w 0x84c39f802713b2 0x37363a88a689b77 0x1eb2713c4830ccd 0x389276dc6d907a2) (w 0x7fc31e4f238bfa 0xa52792c5510b9e 0x1322793c07104b6 0x36941b54f298d2e)) (q (w 0x36e2795c7551996 0xdaa6dcc5710232 0x3842796c11f066e 0x4447154e11821a) (w 0x3cc6102815c9e5f 0xa3c5ef82591b55 0x7bc22184e31986 0x57472781590a72))))) (q (q (q (q (w 0x1ccc03e8003000e 0xd7c1e283c70672 0x1cfc55b81110466 0x177c2ba4dab99ae) (w 0x3cce26b84e108b6 0x3cd62f785eb1495 0x3cd44b085e912d9 0x4446dd8f329e6b)) (q (w 0x1d545234dbb8426 0x95c1474f3793d2 0x3cee33b8d8a9e73 0x4447148c1511d2) (w 0x362c56e8a549e7b 0x1cc45d646778cee 0xa5c147876f15ba 0x2c6c5d64f3f8886))) (q (q (w 0xd7c399873f11f6 0x15c52a8f3f06b2 0x23a403881590272 0x294c79e81ef0cee) (w 0x2de233bcdab0222 0x116c043815900ae 0xcf40c9857308fe 0x3a2c1ac8db10e7e)) (q (w 0x164c52348fb8222 0x1ac45d68a370ac2 0xa14145815d1e7e 0x36ac33b88fb0222) (w 0xa5c0cb8dba850b 0x8d41e283c71b56 0x110c143815c832f 0x65c0438d8a8cef)))) (q (q (q (w 0x44433b8235052e 0xabc1798bd8832f 0x19dc0cb877314e2 0x4441098235050a) (w 0x23ec1db83c70786 0x3ce415741979b56 0x3ccc271807115fe 0x85c39f833d0a72)) (q (w 0xedc1e2819706b6 0x44447d83c3078e 0x77c49741979b56 0x76448e4285923e) (w 0x2e520ecc28503aa 0xa1619783a70e8a 0x3bea271cc130c6d 0x68c0d282f5059e))) (q (q (w 0x4a233bc1c7160a 0x23ee1b483670086 0x2c6e025804f0b15 0x2e563b2849118a5) (w 0x2eb61fd812506c9 0x2203dc47300f5 0x32122a6c54d0a86 0x82c6234c138416)) (q (w 0x314e1058ca4988f 0x269a632c20b18c9 0x82c68649a78416 0x1f7e10587de990b) (w 0x1f8a000c20b0001 0x82c3f747e38416 0x1f9610587e48fdf 0x20fa3f5c20b0fd5)))))) (q (q (q (q (q (w 0x82c641483f8416 0x210610588409907 0x1fa241ec20b1079 0x82c14e47e98416) (w 0x2c4e1058b12853b 0xc32652c20b1aed 0x82c229430d8416 0x14e105805288a7)) (q (w 0x2faa105c59f0c2d 0x3b5c4f5471d8e3a 0x1b64019824097d7 0x1c2414c84cd0da2) (w 0x40422d4d0d8d62 0x158c2b8856f1c9e 0xa5c6c9825b0b8a 0x21c5b086b11a1a))) (q (q (w 0x1c412d829696c3 0x40423f8a210d4a 0x17142b8856f1c9e 0x163428e861b09b2) (w 0x158409d87690b1e 0x2d8451b8593148e 0x1ebc53c89e90c42 0xbf454286e30352)) (q (w 0x1f5c2f783f10f76 0x1a743548a5a96c3 0x34363ac89e28d3b 0x18aa6bbced50ee2) (w 0x11943244dab8b72 0x13cc3154dbb9626 0x2c4c23285310c92 0x297c37286e7044e)))) (q (q (q (w 0x1ac43528a69146e 0x21bc45f88b70d32 0x1ae43eb843710d6 0xe4410444378cfe) (w 0x164c523813b02b6 0x31e06386210352 0x3a2e07e81071441 0x3bee0ac815b0412)) (q (w 0x1322799ca470276 0x30c42c1848108e6 0x30c63108efb0236 0x1c4c38e81db1795) (w 0xfc43eb85ef0f72 0x28dc6188f329df7 0x2d24193892d018e 0x18840d48f270532))) (q (q (w 0x2d8421b40c78bde 0xd1c2138361018e 0x1c4c18f87bb0e36 0x86c3dc877f0e3e) (w 0x76c21a8869112e 0x17bc5428a791d8a 0x10da063c3f10fae 0x90c14a828f05fa)) (q (w 0x1eec06389e9176e 0x1dfc38f8713063e 0x2a3410d85ef0f72 0x76c1f8843510d2) (w 0x291a063cec50fae 0x18ac2c985b1164a 0x21c4968a370a6e 0x3d42f780c70106))))) (q (q (q (q (w 0x3bec21a886f116e 0x31e3eb81db07e2 0x6bc0d8803d0fdd 0x10de07c818501ee) (w 0x2d260d7803d0361 0x1c4c063884b0695 0xfc42f7871d0f72 0x1f5c0ed8d850fae)) (q (w 0x167c30d40c787e2 0x163c5b0c51d1097 0x16345b085709863 0x15842c787690ac2) (w 0x1ebc3b4813b16c3 0x1a8c5d24d858c42 0x28dc747873b174b 0x48454a4f278b26))) (q (q (w 0x36144f48d8901ba 0x87452f8f27148e 0x6a476289b70446 0x1dfc3dd86b90e3a) (w 0xfc43eb85ef0f72 0x86c4348a8d01ea 0x21ac59e834b003a 0x1c740ed80c7086a)) (q (w 0x1f5c2f787b90e26 0x2922063cefb07e2 0x3b544f58a1519ea 0x17bc1f8871d0d42) (w 0x1fac41f4d858fae 0x37409082e11e4f 0x17bc3eb8d89176e 0x26e45f58a8d0d72)))) (q (q (q (w 0x361453082270446 0x1f5c2f783f10f76 0x94a5f5ca8d003a 0x1146c2c7eb105a) (w 0xfc6c24f3381ba 0x3ccc0d781b301be 0x14dc6d546658cca 0x22b405781670b2a)) (q (w 0x1fbc401880f1116 0x223c454480f8fca 0x33ea6c2c5950d1a 0x15c44c38a3f08fa) (w 0x18ac2d88b250aee 0x1043358d85096a 0x6cc06f880f006e 0x27726d5c0f5035e))) (q (q (w 0x2d3a76bc9ab1dae 0x2c942b08f030b8a 0x36ac08d8ed70eb6 0x1ebc37286e70cca) (w 0x1ae42f786210352 0x2d3c781466581ea 0x16525a7c5610eb6 0x239442188910a62)) (q (w 0x6cc17286e911be 0x18ac2858b4f0236 0x3b5c59285b10b8a 0x199435c86210352) (w 0x199607a85ef0f5e 0x26ba34ec69d1aed 0x26a234ec69d15aa 0x3ac44d789a11d36)))))))) (q (q (q (q (q (q (q (w 0x1eec0ed86650b26 0x1ee43bf871f063e 0x19961f887d70bde 0x37606e80df035d) (w 0x3ec0b3880d100d 0x89c10e866481bf 0x1ee43bf86b90fd2 0x76c0d982e5003a)) (q (w 0x1f5c2f783f10f76 0x89c10e869c82cf 0x12b401f8c470cd6 0x165440784b50a62) (w 0x144c17286b90dc6 0x222c29a80ae807f 0x160c02087e51006 0x18ac0b388a3007e))) (q (q (w 0xb9428980df030a 0x1c6c67481af0366 0x225c00e871f0d72 0x2fac0ed80dd16a6) (w 0x1dfc3dd831f103a 0x1f5c2f78a850f72 0x1a34779403f87e2 0x20f43748227043a)) (q (w 0x9f2020c8e10d72 0x2094057c22b0d12 0x1a2c324416791a6 0xb840b382e58446) (w 0x10414d86e705ba 0x222c276853500da 0x1ffc35c850b1aaa 0x6c2020c8d310ea)))) (q (q (q (w 0x61444581678a26 0x20b4020862b0b72 0x160409187e50fd6 0x1ae438e8a150b26) (w 0x1c7c389831f0f76 0x3ec3eb87b90efe 0x17bc0ed80dd100e 0x134a020c01d07e2)) (q (w 0x16e40c2843702ce 0x192434e41678d72 0xa6c16e8d4b1af6 0x48402280430dd2) (w 0x222c42187e511be 0x12d429884b1096e 0x16540b3862b0a16 0x201c45180fb0082))) (q (q (w 0x1c7c38986b90dc6 0x2a1418f87b9003a 0x76c06e87d70f76 0x2ba020c3f10bde) (w 0xa6c37382dd05ca 0x8746c28044815f 0x2bc41e86e9044e 0x22a44468827111e)) (q (w 0x14c42748595114a 0x18ac285883b09da 0xf40d880df030a 0x1f7c09180430072) (w 0x1ae401f804110e6 0x2d4c00e871f0e26 0x207454681db01ba 0x1ee43bf87bb063e))))) (q (q (q (q (w 0x3b141f887d70bde 0x21bc45f8833116e 0x10d4434886b10da 0x3bec1f887d703b6) (w 0x1c740ed8bc9018e 0x1f5c2f787b90e26 0x2a5c1bd403987e2 0x4ec07a8b60807b)) (q (w 0x291c4f486211796 0x1d343a78451007f 0x1c7401c87490e22 0xfc43eb81db0bde) (w 0x2e42020c7af0352 0x386c76888e318d6 0x4ec47b8e9b02b2 0x278c520822314b6))) (q (q (w 0x88c4d540459362 0x4ec76740af947e 0x15cc0c9869b08fe 0x2782063c6910ac2) (w 0x2bc06389a10446 0x2f2407a80450d22 0x1d3c01f80411796 0x1d24388874d0e96)) (q (w 0x1eec38e86e30072 0x1f5c1f881a90f5e 0x245201cc1db0bde 0xfc401c803f9b02) (w 0x1b3a01cc1db0fae 0x19046cb864b09e2 0x1c22020c2230e8e 0x1ffa022c2cd0582)))) (q (q (q (w 0x1fac41440c78fbe 0x20ac12940dd8456 0x1d5c5d440df907a 0x1b5c2a4870482cf) (w 0xdac39386688457 0x3c7c5da425396a6 0xb9612786e707f2 0x2fb21a7c223069d)) (q (w 0x13dc263443793ae 0x64c7278025096b 0x1ce43d244b788d6 0xb4c16881a689a7) (w 0x1cc409d837889d3 0x7406e45318e7e 0xf5a06ec34b069a 0x32ea332c29f054e))) (q (q (w 0xb4c0504689821a 0xda457b8a7e85a7 0x43c2bb468b87d2 0x3124538468d88e6) (w 0x1a7634786748d23 0x39e2367c22304fd 0x19ca374c1111c52 0x1ba2388c67500b6)) (q (w 0xdea21ec43d0882 0x4040ab47ff8276 0x56c071815c9007 0x2ed4429827c901b) (w 0x17c14689b50496 0x203e3a9867f05fa 0x219c0988b650849 0xd84407815b101a)))))) (q (q (q (q (q (w 0x11041ef82ad0552 0x10f44e6869114ce 0x279a156ca710ee6 0xab653882ad162e) (w 0x321c1b9876f14e1 0x5721b9c441055a 0x203e4078825821e 0x203c413c77314e1)) (q (w 0xf7c156837313ce 0x27343488a670882 0x92c5da42ad887a 0x10f67118a7086e7) (w 0x1d6c5e285611a35 0x10f621e8a5c901f 0x1f22414c6a70ee5 0x1b041568a710eae))) (q (q (w 0x4bc0ab42ad8d8a 0xaf442846c58202 0xcbc1b9834b07ea 0x2d4c5468b3d0e96) (w 0x20c445f864b105e 0x20ae34186410446 0x20b61bb8e3706f1 0x1dca41dc97b0c95)) (q (w 0x38dc1bb455f8abe 0x3cba421c33906fa 0x157c5384853956e 0x21d60878f3090cf) (w 0x9e2447cb1714e1 0x279c12588a59056 0x27343a38223111e 0x10f434182fd10ce)))) (q (q (q (w 0xab61568a77136a 0xab221ec96f032d 0x81c31e42ad864a 0x9fc5ce834a90cf) (w 0x223e3a38223065e 0x35d2454c75f0f91 0x3bb432c48d39082 0x1a4453348e18cb6)) (q (w 0x4040ac42ad855a 0x4ec0ad48e5825e 0xc4072845c92df 0x25ee19c8f2e81cb) (w 0x275e556871d06cd 0x2b562e685611c9d 0x192a5a7c133157d 0x210215cc2b9057a))) (q (q (w 0x10ca15ec3970746 0x1d1c4524b6195ca 0x2296341824b0446 0x2e4619883331909) (w 0x122624487ef10f9 0xd9a036c0c700d9 0x2d9453840c79a9e 0x80c6e3815a86cf)) (q (w 0x332c02f88d110ba 0x279c12583eb1b1e 0x29dc4ff82fd162e 0x297419589b506ce) (w 0xa8c51a84830d42 0x299c41382a9055a 0x164c52942a38d22 0xa8e4138a350546))))) (q (q (q (q (w 0xa8e1518b151489 0xa8a154c13b06e9 0x552151c8270d5e 0x29c2156c58f1c02) (w 0x16c72442a38546 0x34921b3c26d04d6 0x2104473469180b6 0x239e02d84a090fb)) (q (w 0x28d22d9c5b318c9 0x1d6c52288270b26 0x3c144e649ff8ede 0x20dc4418bf30972) (w 0x19ac03588d1119e 0x14ac2ab824b1256 0x1abc3858483136a 0xa8c35f86c1146a))) (q (q (w 0x294c32088270cfe 0x299c4f38a4513fe 0x1d243ac875d0eb6 0x2eaa151c76f0e62) (w 0x111441f83df0bca 0x2972222c395073e 0xa8e41382a30d42 0x15bc2b9810b0bbd)) (q (w 0x1afe08581568bcb 0xd2a360c06f02b5 0x1d1c1a5482795b6 0xfac6e248838446) (w 0x26d657a84329257 0x209a4e6c0550941 0x8ea413c2230e8e 0xcc41a549e7805e)))) (q (q (q (w 0x235e3f488d693ff 0x300251ac7eb1949 0x4f62b28341027a 0x1f92277c3e509dd) (w 0x20e2522c83d0492 0xf9441f4a538662 0xa42bb4a5d87de 0x29de08a88fe94cf)) (q (w 0x1c2a599c06f1665 0x1c7c3344beb8aae 0x321609387e49803 0x9d621982751769) (w 0xb7e16f82e30cd1 0x647d80011011 0x1afa334c6a50481 0xd045ff480983f2))) (q (q (w 0x32960f1872a91f7 0x1f32151c2a314e1 0x29c637686050836 0xd2265dc6cb0f29) (w 0x33ba674c223074a 0xd22692cd710792 0x32ea6a7c3a3044e 0x15442624cbb8756)) (q (w 0xcd441f4d558d2e 0x35d603988b89ae3 0xde259fc109167d 0x359c1bc4d778812) (w 0xaba6b3c72d0eea 0xdec1ff8405042a 0x35826c0c2a306f2 0x1a5c7754d618032))))))) (q (q (q (q (q (q (w 0x36ae15b827e9b0b 0x2a526e2c4070891 0x2a56111832f043a 0xd8c1da82b504f1) (w 0x190c773436387d6 0x35da1dac68f0dda 0x7ec5844d778ec6 0x38de3b1837e9b8f)) (q (w 0x20f24ffc39f13fd 0x10c273cc3e307da 0xc5c17d4ed78306 0x3bce2ea8dc69dd7) (w 0xdda77dc1f1125d 0xd22782c217042a 0x22a278fc21d075e 0x1bb434e4f2f8dda))) (q (q (w 0x19b234ec75f0c86 0x4dc45c466d8496 0x3ce639a86589e67 0x345279ec68f0cb1) (w 0x6c13d4d15823e 0x1fbe79687ef0042 0xa8c1028c590891 0x3cf63218f3c98b3)) (q (w 0xaba201c2a30805 0xa8c05942af8546 0x2db61518b6c8167 0x23ca200c2a30801) (w 0xa8c5eb48f38546 0x2f661518bd897af 0xf3a1e0c2a30781 0xa8c5ef43cf8546)))) (q (q (q (w 0x316e1518c5a97bf 0x31f25e8c2a317a1 0xa8c63a4c7d8546 0x2cee1518b3a98eb) (w 0x31725a0c2a31681 0xa8c66c4c5d8546 0x337e1518cde99b3 0x32c25d7c2a3175d)) (q (w 0xa8c5dc4cb18546 0x32d61518cb49773 0x2d0a61cc2a31871 0xa8c0044b438546) (w 0x31061518c408013 0xc4a647c2a3191d 0xa8c00743138546 0x4e1518012801f))) (q (q (w 0x3672688c2a31a21 0xa8c6d14d9d8546 0x36361518d8c9b47 0x37526d0c2a31b41) (w 0xa8c7054dd58546 0x36be1518dae9c17 0x334a4c0c2a31301 0xa8c66d4cd38546)) (q (w 0x2f0e1518bc299b7 0x3bf26b7c2a31add 0xa8c6f94efd8546 0x2bfe1518afe9be7) (w 0x3be276fc2a31dbd 0xa8c2a64ef98546 0x19de15186768a9b 0x25e26cfc2a31b3d))))) (q (q (q (q (w 0xa8c21b49798546 0x10de09588b88547 0x3cfe10d82fd04f1 0x20fa7a0c00911d9) (w 0x36c46204f4387ce 0x3c4714c41878e 0x33527a2c0090026 0x3c7a04cd5840e)) (q (w 0x3a5c5ef4f418026 0x1ce43e54f47846a 0x1d8c099841b15be 0x2400988a695bf) (w 0x2bfe57f844c9e93 0x397a658cdd31961 0x3d2e5d78dd3883a 0x35ac658873306b2))) (q (q (w 0x19043254cb18f06 0x3d3e20e82ae9e9b 0x4c405d817d0395 0x3d461d3879c82fb) (w 0x10ca7a9c7230695 0x3d561a580dd0566 0x1e5a7abc3ad1265 0x1bd45d74f539ea6)) (q (w 0x85c109835a9eb3 0x3d76320864c9eb7 0x2d1e5a38efb1285 0x2b0a59bcb371265) (w 0x4dc5954efb9e96 0xc4418e82ae9657 0x105c20882ae9e97 0x105e28f87c68823)))) (q (q (q (w 0x12927afc4a50a3a 0x52338c05b0ce2 0x3d860048013001e 0x27aa7b1c16b0ced) (w 0x89c1a54f339e66 0x3c7a44f658746 0x3d9e1ff82ae9e93 0x3b8a7b4c6c70c95)) (q (w 0x4ac7b14f6b84ba 0x113c18c84009ec7 0x10147b3420f841e 0x95c038828e9ecf) (w 0xa3c33482969edb 0x3d8e0088f628cd3 0x3dbe2fc86031e81 0x2f6e2088bdb055d))) (q (q (w 0x3ce26a4cd490865 0x3ce66fd86a50da2 0x2f0a225cdaf0895 0x7c40ab41ff83fe) (w 0x2b646654f718266 0x3dce57c89c295b3 0x131a20cc4191df9 0x32d27bac54708de)) (q (w 0x36045dc4f779422 0x306a7bcc33917ce 0x1b7a7bdc359175e 0x4c451042318462) (w 0x170c50446df8256 0xabc41a8c909efb 0x17dc2e98a089923 0x95c14b4f7f8c02)))))) (q (q (q (q (q (w 0x180c5044f818622 0x3e1637b870a9f07 0x196a7c3c60b1411 0x2ca27c4c6d10d4a) (w 0x2ca60438bbf0d62 0x160a7c5c8970b05 0x4ac46e4f8d8902 0x3e463ab84509f1f)) (q (w 0x3e4e03e80711171 0x42608483cf06bd 0x114222ac75908a9 0x3e5611a835b0e66) (w 0xd7c19d822d055d 0x3e661e78f9786b2 0x3df27cdc2c9089d 0x11b43304f7d8ba6))) (q (q (w 0x180450446618da6 0x184c7c34f9d8bee 0x3e7e20a8f4a9f0f 0x10da6a4c3ef1a91) (w 0x145c25244378262 0x18727d0c4c9099a 0x1fe47aa4fa38dc6 0x4c47c74fa590e2)) (q (w 0x9746658a689f1f 0x14842634fa78486 0x235e46b86cc9f53 0x28227d5c9850949) (w 0x2abc0774fad8a82 0x152c5044faf99a2 0x18f431b84e30bf2 0x3ece1978a149f63)))) (q (q (q (w 0x3ed63a8875513c5 0x30ba0d1c16f0345 0xbdc5ec4fb78836 0x7e462d844e9f73) (w 0x84c10a82909f77 0x3e8e2408fa29f7b 0x3efe2e085d11411 0xaba75ac32f1d69)) (q (w 0x3f0e3d68fc18db2 0x3f164b4812513d1 0x1bb47e3c22b1f0d 0x3d0a7e4c783193e) (w 0x100457f4f4387c2 0x7bc10783cb0776 0x1b647b38446841f 0xf043d44aff864a))) (q (q (w 0x3e261098f889f97 0x2a527e6cb530075 0xd8c1a54a958442 0x1fe41b983f5152a) (w 0xd8e197885d106e 0x2a5634a86a114b5 0x231445e88371f99 0xcbc32082230c96)) (q (w 0x1f242918d0e9f9b 0xf1c1ab4fcf8f06 0xddc583882c86af 0x3c7e78f89a69fa3) (w 0x2402705c4091c15 0x389a480c3491312 0x1bbc30e4e278ea2 0x3f5636c84029fa7))))) (q (q (q (q (w 0x2bc27ebc1f512a5 0x1c327eccf1b1faa 0x364c6d78fdb8dde 0x265c3c287871412) (w 0x196c2368eed1d26 0x1a4c32186d10cb2 0x3bb62cf8a089d27 0x25a26e2c1ef1b89)) (q (w 0x3f543834fdd824a 0x3f5666986ed1e36 0x28827efc68714bd 0x14f43874fe180e6) (w 0x1e146d7846d1b3e 0x366c39a865b0cb2 0x266a6cfc6d1192e 0x4b4479499b8df6))) (q (q (w 0x1dd45d54fe39ece 0x63c0478c529fcb 0x3f5634b8fd4831f 0x72c0e185f91575) (w 0xf2c201899a9fcf 0x88c52f499b99be 0x367e3518d9e9fd3 0x22ba225c4010895)) (q (w 0x3fae0098009001e 0x3f4a6cdcd9b1b5d 0x14f47ed4fd3891a 0x28242468d109fb7) (w 0x1cb44cb87850f3e 0x1e1c6bc8fc28f3f 0xaba688c7a90e6a 0x1a5c51b4fc3882a)))) (q (q (q (w 0xb0c38346958d2a 0xc5c6224fed8db2 0xf63b3803c988b 0x39927f0c07f1fc1) (w 0x1bd46f94e658dde 0x3d327f7c3c107aa 0x3fc64618f4d8d06 0x1c727f9c6f70e09)) (q (w 0x2e6421a8af595ea 0x3bb43e54ff587d6 0x1b5c6f98b410de6 0x265c57887a90db2) (w 0x325a776c7630f06 0x1b44396872f1de2 0xf946324ef18d42 0x3d3a7fbc7b90f6a))) (q (q (w 0x2ab45794f4f882a 0x3fee09981549ff3 0x2a92718c68f1c61 0x242435d4ffd951a) (w 0x4cc0ad44d189a2 0x182c3098fea9213 0x1e9439a88e09fff 0x400e0fd863ca003)) (q (w 0xd2a802c38707ad 0x2bd45e55007843a 0x4026032827c95eb 0xcbc1f58b610699) (w 0x40360378a20a017 0x1a22169c50305a5 0x4cc7c745038672 0x198635186608d13)))))))))) (q (q (q (q (q (q (w 0x365a7c7c6971fa5 0x1d547964d978d06 0x34563aa8d149e5b 0x3e2275ac74f1d69) (w 0x1d9c6bc4f898432 0x399634b8e649af3 0xdca1c1c7470705 0x3b1403643738ea6)) (q (w 0x19b63a9866c80db 0x32427b2c7471ec9 0x1d146f343cf879e 0x379e3a28f509923) (w 0x3f8a7a8cf5b1f31 0x36c47cb4f998022 0xaee3a282ba9b63 0x5f2172c74f05c9))) (q (q (w 0x3d6c5dc417d8016 0x19de0f286769773 0x359a020c6830081 0x103c6924d678e72) (w 0x3dee7ad8f7a9a4b 0xea7cbc6831f99 0x744641403b8446 0x3f363a58ff69907)) (q (w 0x19447278af908fd 0x1cc42b784fd0ee6 0x1dbc39685cd0f4a 0x20ae3a3882a8ca3) (w 0x3d8a0bec4dd02f9 0x1d1c7cb4f6381fa 0x33760e78cdc9f2f 0x3f4e2fc85c10c65)))) (q (q (q (w 0x3f02617c339185d 0x3f063d487ad0f0e 0x1bdc3864fe38782 0x3fc44264ff78a7a) (w 0x28ec3538a629fe3 0x1b1c7728704a01f 0xdca808cf4d08c6 0x1f8401d4adb95b6)) (q (w 0x1604336501396a6 0x92c42a88c906d6 0x40562c0866a8cdb 0x1d4442a88c906ca) (w 0x406642b8aa4a02f 0x1f327c1c5f91f05 0x3e7e37989851f3e 0x132a7f1cdd31fc5))) (q (q (w 0x32cc5ed501b80e6 0x14ec0044bdb8822 0x3d646f9453b8a8e 0x151e6b589971dda) (w 0x9a2659c6971f91 0x1a5c7c78fdb05ce 0x5742b684c69eb3 0x2bd657a84349f93)) (q (w 0x275a80ec3a51295 0xefc63049d7951a 0x140c5f38f76a03f 0x552281c9970672) (w 0x3e0c63f4f7780ee 0x7c47d885d11f7e 0x21a476b81ae8ba3 0x74c42d8a8d1042))))) (q (q (q (q (w 0x31061028c409daf 0x7ae0f58f830c71 0x227442e88cd018d 0x3c46ed40c79142) (w 0x3e7a078c3eb0dce 0x3f1c3e6489d9f0e 0x36c220ec6f5083a 0x3fb43d348a1975e)) (q (w 0x3c6c3768b410db2 0x1cf41bc4db18f06 0x3bbc7184f9f8e5e 0xa045f44eef8c86) (w 0xa063688e310d3a 0x2fa65d78d19055d 0x8644ce86ed1951 0x1cd43d44ca9842a))) (q (q (w 0x2cf445f89009a33 0x15945ff49018446 0xd24114805297ff 0x2c42029c7471a9e) (w 0x353e34786d11dde 0x3bbe2e285d71e91 0x3f1e08185651669 0x3a127f6c4091f9d)) (q (w 0xbc2bb4e858bb6 0x399436b84e4a043 0x34643b386971a22 0x34463d487850f5a) (w 0x28a63c18a29154d 0x346610b821506f5 0x408e0498115034d 0x409630180b70395)))) (q (q (q (w 0x35a55dcabb0385 0x11dc32f50278a32 0x175c50446dd8dba 0xba415750298b8a) (w 0x1e146958a08a057 0x2bfc387502d8e6e 0x175c7b0502f864a 0x20fa7b0c5db0b8a)) (q (w 0x20fa818c3990752 0x11fa819c39d075e 0x40c5fb503589ea 0x40de0818a2097ef) (w 0x36ba1a7c747069d 0x266c7ec50398776 0x3f2e2ed8fca9337 0x9fa7ecc73b0ae1))) (q (q (w 0x4c22d503b8612 0x11f423b84e5001e 0x4c22f8574a07b 0x139400780091b42) (w 0x135426c86169b43 0x1f7c40380faa07f 0x9145da40fb9d8a 0x2c47f343f987f2)) (q (w 0x300c29286348fbf 0xb423e854d1b42 0x15c42b1857708f2 0xa47fd8a9c8a9b) (w 0x149c02e4807805a 0x23a224dc49b0cfa 0x34ca601c101021e 0x116c7644d33824e)))))) (q (q (q (q (q (w 0x2400984e508be 0x138c47a854b001e 0x36862e68b090c7a 0x24044f880f51a0d) (w 0x27c44c783489a0f 0x3f9e7b388f2931f 0x1eb43c386d90895 0x3e43f5444b8f52)) (q (w 0x11fc7644ffb81ee 0x2e765ce83489d93 0x55c02f80f504fe 0xdc4d3504182b6) (w 0x3fee7fd9032934f 0x220a5b0cb611105 0x3e645105043865e 0x12345e782670d86))) (q (q (w 0x40a46c986ef1f1e 0xd3a688cd110b8a 0x347442a8183167a 0x4941978aa51f33) (w 0x40a48168efca08b 0x21c2238fdb1dc2 0xfec82289b7064a 0x367c52f8d1113d2)) (q (w 0x252c4cb874d072a 0x28040f7896903f2 0x98c02882faa08f 0x110c66f8fdb0de2) (w 0x8044cb8d11087e 0x209e4138aa484c7 0xd1c1398e9314be 0x1ea2688c9e9065e)))) (q (q (q (w 0x3b84814902d19be 0x26dc19280871fb6 0x3442824ca01132e 0x25a4688c9e907f6) (w 0x28040f7904704c6 0x176c0d24263a092 0x34744a5815f0216 0x1d341fd8125208a)) (q (w 0x6961ca89e9065e 0x364c246901b1eb1 0x25a27acc5c52052 0x336c1ca81a50896) (w 0x99430e41a5932e 0x15bc08084bb08b6 0x1c3450485630ae2 0x36bc3788ff70456))) (q (q (w 0x25a422583bb19be 0x3d6434681a51a22 0x3a4c52f826319b6 0x280434a904904e6) (w 0x1f5c6248997146e 0xd1c31186290b26 0x297c1ca88828457 0x9cc7ac8ec10f52)) (q (w 0x36c44f4832f0f06 0x40a477e4263932e 0xbf4149898504b2 0x1e0c1a584310436) (w 0x27a41978f1b07be 0x265c7ea8a011b62 0x9961408a5f0e8e 0xe541d28a810f51))))) (q (q (q (q (w 0x26dc04382650503 0x2a3459e886904c6 0x494197836910aa 0x25a45008f3713d2) (w 0x32cc7ea83df1b62 0x265c2bc8f1b0d2a 0x164c53d8783146e 0x8ae624822b0c52)) (q (w 0x15c8148e7d1441 0x86c17e8293130a 0x5541a584311986 0x2a3407a8b3d10d2) (w 0xfa45528cff10aa 0x21c35885790352 0x71a131c9e9065e 0xabc36b838b1f0e))) (q (q (w 0x2a9c3d48efd0dbe 0x1e0c4cb868d1452 0x175c44e9028838f 0x265c20e81c704cb) (w 0x120457041c78d62 0x1d1c44f858314be 0x2a94131885b0e2a 0x71c4b483e9024a)) (q (w 0x71e4f480870d62 0x1a3451482410531 0x1ac44c290291d82 0x3e1c3e64263810e) (w 0x2a9a225c6d70e02 0x82420a844b04ca 0xc9c1888f4b1f96 0x1ac43c1899704c6)))) (w 0x4cb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(17,515044718053547161499015979150),(28,4685909879624235917343),(29,7261835529744121302002566739337220),(30,8781695141205171814550),(31,14130782456952109105184),(32,901327947572958998693593579561),(34,1071984268623061157),(35,128450951049373550557331463),(40,927845989125062799),(41,51177428023221085793878941840464576518),(54,2656412220204165152772),(61,936859236700397701),(72,24483625863555102978187268),(75,7563957791726800871560),(87,8412679160296561352741),(89,4422080338314117699579800034803847),(99,849262534098836176721727119398),(110,419247151880939454853230208444748456411142),(111,262460819745340580137078677510),(114,7342691439533838475398),(116,1491011),(119,115457101809195093984813111),(120,316951037252282768137432481839),(125,126112335646474244),(132,815247201072857245),(158,100615985537171),(162,999917328669073543),(179,1148557009912447198),(184,8080475631340185878675),(188,13245334237813953413158),(190,8191286701821508419719),(199,3166850113202627106908418604445470220431294481),(200,837758051981418645),(201,14094540948),(202,11363757332347545362452),(203,123158255804585),(204,139102650998985),(209,66499000473372251483439244),(210,23112760232180073952689479672686571953756347637792),(218,2596440602764017399259205999001622),(220,62870636590030026458628232),(227,190836766530129001787233919107241448507610828978429984),(236,711654512695975969),(245,74961702841846459052318877),(255,1013416031312691357),(261,8265145769249180598430),(262,136904768397476),(263,1139516819939541151),(264,14093884498193632993367),(277,9335092903735965966389),(280,9335097462319832473769),(285,810742502202318980),(286,1026915284316102788),(287,1026919682362613892),(288,1026919682631049348),(297,8377402724799867251619418779992086),(305,77078356169937127508148393),(306,5172640921552720223306769044414625),(308,819750800968704134),(309,1035927981531660455),(310,1035923583082487942),(311,1035927981128999046),(312,1035927981531652230),(314,435612939840078501487211919295455374417957),(320,9335178537547680161845),(322,38388006895667805359087654),(334,1769972931565568044),(337,77078356160925530878091426),(340,118210252169382),(342,4990042279903893563866238705385620),(343,102266259734690),(348,107598678058756990325727277),(349,126035239624308495621701677),(350,15089914069593136472110),(351,126034501461787381667758092),(361,130302598054029),(364,886396201694677381888801579044),(367,108203214755541699262930991),(370,38690312250158638896160815),(374,9408965512751396298927),(390,32038895664264827462058000),(393,869296994543485073),(399,115457138711701986202050622),(418,837769598330101906),(420,1387141674136010772),(423,11363649242107862130708),(425,136905774579798),(427,9335165015762272690344),(433,178141737621808144947936958131935692049208634618337031781869568006),(434,1396149973036613654),(435,1035946123473518759),(438,11437512780696078565398),(441,11437445230550093045801),(442,104465886920854),(446,1107989974220185750),(449,11363649242107861958661),(450,130870721258093759498174490),(455,16980263069),(456,16980304029),(464,114852675792886372512522269),(474,140203236565190),(480,1139514621251829917),(486,123708817047700),(487,77075699505508196780597405),(508,93696437024583479422476329),(512,869299742987010207),(513,1148524020670759074),(517,106113543618696),(520,860288145685758111),(523,9408965512753544028359),(524,77078356178954772861608098),(526,77078356169954171347656863),(528,5152281742740121736583994464714894),(539,1134994527406293116),(542,110513872085161),(546,650481123581006272168173078259703033505863161477195159031033125765158),(552,16712122537),(553,2804229396311583113222),(554,16711999657),(555,127008023060627),(556,1108007568553951367),(557,887298196832829572),(558,896305396087570564),(559,950348591616016516),(560,124804368744580),(564,1139538263033618577),(575,1026932878649892996),(580,212949263467218831024366600196),(588,122060220784775),(589,609136323133350497794323972231),(591,963883583378350214),(592,1035941177416278150),(593,1035945575462789254),(594,1035945575865442438),(597,9224480048822248685746),(602,8154384229017440518280),(603,945868635180155013),(615,1513259508011958288),(616,2596462901704984106054075324022820),(617,139104060407987),(619,923326993851793540),(621,932334193106534532),(623,9408974512256620175567),(624,986377388634980484),(625,123709823770784),(626,119860593524899),(628,8744747577974843482260),(629,316950433490394291414177030221),(631,115457138711701987074252859),(639,125357748953229),(641,9408956496205822992532),(647,13208332683068297371689),(650,128452427041132916653998094),(664,118211661512887),(668,9298167939327006572692),(669,1013429776953188485),(675,1148557009844887733),(678,68010194821523219617554565),(687,16711590056),(709,122060220711062),(712,1148536115969646727),(718,129661795582611912733114394),(726,14698111124),(729,21104030009139818081447655068085469228),(744,139104865755295),(750,139101979771037),(754,9298167939327006965956),(780,1144037465621446814),(782,1071984270166769830),(802,15436906723),(807,107598382910851808959569961),(808,16980582625),(814,70126147164355531113824388),(816,125907840344228),(818,864795044384989340),(820,54408155911284314405404804),(822,8437774582217663672195160685821993),(824,1076477972511776935),(827,549711874340248885204465402004),(829,13208364209366676987945),(836,87421308928054),(837,2596440602763943589762162969780246),(838,14765596805),(840,1108003719927357575),(842,15638257736),(845,16711999689),(846,140203236565158),(861,13134604256868827963428),(862,1148544913740849353),(863,10738704534),(864,87970997739655),(865,1044949476249747589),(866,14429716627),(870,1639370194458083372),(871,89464348029142593159110664),(878,1139536614974398628),(879,136350113390724),(880,1135037413527748780),(884,12617949344),(885,1648386740299874350),(895,1144045712428351662),(897,11437661434119002185778),(904,9076870068535266394247),(907,1396180210076278806),(909,14093889002891698135102),(910,14093889002891697963059),(917,96718788228421267012976657),(950,123709488013469),(960,2039989),(967,1144052860663316666),(969,314474552120375782775898505247),(975,5132071150585739495916721929789628),(981,1139548160517439645),(989,14093889002892771967038),(990,4685968444011913281567),(993,77078097816453000413569202),(998,140203706269886),(999,7896021713497137275014),(1007,37388391492415612455351320516559511687),(1008,3481897),(1009,1769950938648330244),(1010,1787965337157812228),(1011,15237542063728671211558),(1012,1751958533056086060),(1013,1823994134176776196),(1014,3318039),(1015,4560924392418323822031692019704357676793511942),(1016,7748447747163028619411),(1017,1032480683002443303965184925716),(1018,1148544913002610895),(1019,3514653),(1020,3547445),(1021,11400619292548458135574),(1022,124826092160020613624643610),(1023,1108003718115508390),(1024,1148557009711014095),(1025,10738647187),(1026,3547409),(1027,4462669914206844764081977826623621),(1028,12953297046),(1029,138548465336372),(1030,10738622600),(1031,9187514498681872695496),(1032,3318043),(1034,3416349),(1036,139647976980532),(1037,3547421),(1038,3383583),(1040,3514655),(1041,3547423),(1042,10738532485),(1043,2048738790276218430029222100934687),(1044,16711983305),(1045,89767428043307229095829545),(1046,74357424264358147099312296),(1049,3449129),(1050,1148555905367113890),(1051,3547433),(1052,126035017979635242799349786),(1053,2353026940507877404979661744947236),(1054,1783483730447679532),(1055,1819512527466643500),(1056,1842030525603495980),(1057,74357424264358147300638888),(1060,7674624745369370738828),(1061,9371954918371362455710),(1064,886396201694690895436865437737),(1065,8412661164046370095272),(1067,3137847),(1070,3547447),(1071,14942340130748496445506),(1072,126035018231867610875183154),(1073,257522057164172478927826354196),(1074,3219773),(1075,1013430876397641873),(1080,3547457),(1081,3187055),(1082,123708011249797),(1083,7261870196599025378302320429162534),(1084,3318085),(1085,1049450876786745509),(1086,1652879341253935148),(1088,3449161),(1089,11363649245956354228265),(1091,96718788372538105295929375),(1092,3219821),(1093,14610298737421724516418),(1094,3252569),(1095,257522055762161382530610438152),(1096,3318105),(1098,140204712624301),(1099,3383639),(1101,1116968033194614833),(1103,3514711),(1104,9334867748498441519252),(1106,38387195256937462955900969),(1107,756685010740740136),(1108,1148555359906750654),(1109,1026900988382969956),(1111,900800198816596040),(1112,864771401797632064),(1113,106692426519482728196792342),(1115,3514721),(1116,1134987379439861884),(1119,3416421),(1120,3449189),(1121,3481957),(1123,2941225),(1125,3449191),(1126,3481959),(1129,33551602663459632861003820),(1130,1143994578694602878),(1131,32947139744644019507281964),(1132,963850593599782998),(1134,819735405523927094),(1136,71335183677961894102401192),(1137,1035908187637710950),(1138,14429610120),(1139,1035941177416278183),(1140,1008886589873487968),(1141,124826092412252981700476978),(1142,810728206269186100),(1143,123709823385745),(1144,14093884498192089227295),(1145,1040435979809554582),(1146,16980336840),(1147,14429905059),(1148,38388006850631808615448607),(1149,63475357754257671850197139),(1151,125908846542981),(1152,1032518465439133596883513319444),(1156,100616052662408),(1157,1148557008301211796),(1173,21270224056100978138143382098443239432),(1176,127008694149255),(1178,810733703222796349),(1181,16711868617),(1182,26296534901074886576562205),(1192,711649014467035166),(1197,8412620620654405927060),(1198,703187724824897537175839735820),(1199,7379517371482253041727),(1207,118209782218888),(1210,110513066672275),(1211,7221300425026880611667086758289449),(1212,77078319204407881946759340),(1213,1026921332502495364),(1215,1134992872366907445),(1216,1148524019999588512),(1218,1148545462221480112),(1220,139102985756733),(1223,8458527442281703817503829112725540),(1225,140202431144134),(1226,16711712916),(1229,1148557008704118946),(1235,419250309122047034703644909542538930888724),(1242,14130782456952109105200),(1247,14765711517),(1248,125908041670792),(1254,1035941177416278159),(1259,1022577162761956246359730741286),(1260,8412530547011919970441),(1267,810742502202318997),(1271,129757943029936),(1272,126034354072493372836585513),(1279,11363757363134139375652),(1283,1044961021591625926),(1284,136354073264332),(1286,887309742778802308),(1288,136351724003460),(1289,1148554808607236246),(1290,11437373174605322534943),(1291,1062977069301235887),(1292,76170776109298042581254292),(1293,9150634525732254580777),(1294,1071984270032773325),(1296,136349240836228),(1297,96718788372538105765789725),(1298,139102986592444),(1299,15369650309),(1300,140204712886445),(1306,2150098845719447346883892655210500),(1314,17613609726801645310645872814238875652),(1321,126035017979635242799374362),(1326,14905541226988472623148),(1331,120956212289669),(1336,1148544913673478303),(1337,14020660473501886275644),(1339,125908846616709),(1343,96718788228420168440864797),(1345,2924853),(1346,115457138711705835902058558),(1347,115457138711705833821364255),(1348,106115020243101),(1349,1148536116574019782),(1350,3383607),(1351,14093884498192760234015),(1352,3416445),(1353,115154907121677145612091424),(1354,136904834859108),(1355,1071984270166614182),(1356,140203706269907),(1357,11437553330685045284895),(1358,544759509646406076895413289100),(1359,7748648030109607269857580502409238),(1360,16846127252),(1361,139104060407956),(1362,11437373172956055117855),(1363,140204713017564),(1364,1148539965200285846),(1365,140202162667679),(1366,3383679),(1367,3137917),(1368,2596462903820604222816333502840863),(1369,1013428127551529110),(1370,115462211010693),(1371,115462211281029),(1372,138002199650437),(1373,4422035766125953499335997233741966),(1374,139104798736604),(1375,123705729663112),(1376,108203214782563847118823494),(1377,140204712886460),(1378,14765670581),(1379,3121473),(1380,16711139400),(1381,274854729019115366590001463342),(1382,675614717339238430),(1383,123709958095049),(1384,9408708759741464232078),(1385,21270224108092647469477738754936668191),(1386,139103322169477),(1387,64987179143083960426365063),(1388,12654930360857547841574),(1389,11400551742402673942569),(1390,16711753897),(1391,140202632208543),(1393,8707894651363880632489),(1394,2629941),(1395,160950945671151468505186172948),(1396,125733008043305150890770464),(1397,1040449725517078678),(1398,1108009217821393055),(1399,120960373596361),(1400,140204713017532),(1401,115457138711704185023766583),(1402,21270224085808818997929907575645798420),(1403,2629943),(1404,2040009),(1405,9999646748),(1406,135802303979668),(1407,76473302716614328085455010),(1408,120960038019220),(1409,106115489931424),(1410,8191070527389791600782),(1411,106115489980583),(1412,123709823721632),(1413,11363464595622852853780),(1414,92368976379944),(1415,16644218932),(1416,139103590645948),(1417,262470492037476332793191841836),(1418,2040023),(1419,2039991),(1420,12617949331),(1421,122060220211335),(1422,106115624304809),(1423,7933005284632488460420),(1424,1107986125593690175),(1425,140200685994143),(1426,14765711508),(1427,1148522370866495638),(1428,1013420428419694727),(1429,104465886945415),(1430,9408969986663605567636),(1431,16980025501),(1432,139654620700759),(1433,716158662347989127),(1434,139102315061396),(1435,756693250768879644),(1436,1044947826982305928),(1437,105015844151461),(1438,3416373),(1439,139100503318685),(1440,1148522920622260386),(1441,9408663734191759048854),(1442,963858837386477632),(1443,88517128732700),(1444,86441664369572614550798343),(1445,139103321948308),(1446,1013396237888684168),(1447,123707340349576),(1448,1013428126947205270),(1449,3383655),(1450,2941285),(1451,1130538760830238870),(1452,116010759012502),(1453,107900983300638041969311782),(1454,9335052421375286984858),(1455,57429880105953286979477646),(1456,2596398512802681696328759917281321),(1457,1139534415682732237),(1458,2089209),(1459,140202833739935),(1460,123709756276891),(1461,1071984268623323333),(1462,1013424278723928224),(1463,9224371956933029240979),(1464,92368977051688),(1465,1139538263033618601),(1466,968374537145335958),(1467,139103322128532),(1468,905329639316308104),(1469,139101174366365),(1470,11474451310337933672480),(1471,316950433490362739825284775965),(1472,1040449725382860936),(1473,2596457951153752716569418014162964),(1474,14020097521897922011165),(1475,9076816019291618558130),(1476,112713432014996),(1477,905310946343420049),(1478,110511657238673),(1479,114856106900799831187292220),(1480,2150190453584401461496005454520324),(1481,2576175539735826751410799137669158),(1482,1040455223679312073),(1483,11437553318590417354790),(1484,316951035850177090650282180640),(1485,314474553190408538990710325280),(1486,1337602078234935316),(1487,87971467427973),(1488,10957658747848140128288),(1489,93998336330025013019721750),(1490,125909249630372),(1491,127557107785864),(1492,1148557009711120606),(1493,316951037953259041289128001574),(1494,11437553330685045162015),(1495,1139514621721690274),(1496,314474553264218049226603929629),(1497,11363716799950899028004),(1498,11437512784544503603238),(1499,11437553318590417379366),(1500,76775866208404963610247316),(1501,9224480046622017282231),(1502,89464348029142593159110694),(1503,123708548628649),(1504,38388006895662307465281567),(1505,869295344269394077),(1506,136904097587335),(1507,37783433390982034291671069),(1508,2596435651003860257737006890909728),(1509,2596435651003860257737006890876948),(1510,8781695134059420057773),(1511,130857454665901),(1512,9298230997419579539660),(1513,11437373174605322436639),(1514,316950433490412286018457042976),(1515,869291495978688669),(1516,9298230997419579277484),(1517,4503148070054836992469201363058833),(1518,103366375415972),(1519,869298644079460514),(1520,75566055071195379098968221),(1521,9408830389920510238877),(1522,1139538264443338916),(1523,99517749108884),(1524,9335043392732535292066),(1525,1071986468787191953),(1526,1148557009711120574),(1527,14093623317),(1528,314474552304843223513463832608),(1529,89464237222577360865640456),(1530,2596440602764017399259206200377376),(1531,8117414157133750182035),(1532,114852675792886372512530483),(1533,129359785628248726321930260),(1534,9371909852130196578344),(1535,6567757048903082606739),(1536,108203399286036679835312166),(1537,123155302629472),(1538,110511657296005),(1539,66499000599473590939918484),(1540,38388006895662307666608159),(1541,93696104744499372399837215),(1542,135254830145686),(1543,936835043887792261),(1544,41875144472763756836151099224833032332),(1545,389300641935207681905832873525591345864708),(1546,110512261300372),(1547,96718788228420167501348881),(1548,7084252354570109820981),(1549,76169411045732989051043988),(1550,287228385538451353318900097044),(1551,1445689568937689110),(1552,316932297389270077608584019990),(1553,14429691997),(1554,8302025743298712887456),(1555,1148557009710604447),(1556,14430011540),(1557,3137895),(1558,1144014365272825887),(1559,1121500773102297247),(1560,5152341173534926836467689682354326),(1561,130857454641328),(1562,113260906135695),(1563,16712122569),(1564,7121298995897762578577),(1565,8560329692229227577479),(1566,1139547610291863733),(1567,16712122597),(1568,9335079445720085209256),(1569,106115624198304),(1570,7674633752569565028488),(1571,2150128559605231334346751075393563),(1572,2040039),(1573,1144019871287582878),(1574,1121523316177813670),(1575,107901352330105554903859260),(1576,9076811512392852299974),(1577,3166850113202627131669033295454382120826470417),(1578,1108003719121903763),(1579,9150584977888808198276),(1580,77077322904563873509294228),(1581,869298643609600157),(1582,869298094457766048),(1583,106115020202144),(1584,1026924081684324520),(1585,1107994922022486151),(1586,314470321470415540720478142508),(1587,108203214755541698256355366),(1588,1044958822098567304),(1589,69521019978091384634785926),(1590,103367511454560235886788630),(1591,99517749002373),(1592,128150822743997068924469279),(1593,21103725755664602793293956060455157782),(1594,869295345544478880),(1595,1013430876196380832),(1596,139104999022653),(1597,1121524412534521910),(1598,869298093048463519),(1599,123709957988512),(1600,123709488226464),(1601,389300641935232441916208542080267184160785),(1602,119989097627488584571437060),(1603,10738647173),(1604,16711999717),(1605,869299193432563872),(1606,1040435979809603759),(1607,7121289989798019465361),(1608,114852675792889672121196597),(1609,1108003719927685270),(1610,66497856896837421320347796),(1611,139105000005820),(1612,1139534413736353954),(1613,14094467253),(1614,9372008966515296960686),(1615,140204511650014),(1616,124806717800596),(1617,14430011573),(1618,96718788372538105765634065),(1619,5030646720144367759429910676185127),(1620,127558852305022),(1621,1013430327111630998),(1622,8449626707038779580580),(1623,1040432131183132807),(1624,77078356052832540872138900),(1626,9408663735841026490518),(1627,314474553190408551085539557407),(1628,9298023808193663434908),(1629,940873120095352198417305051181),(1630,1107986125795221654),(1631,108203214782563847118823462),(1632,1148541614467727510),(1633,963870386419851397),(1634,129661648008656573673553942),(1635,138003609215111),(1636,115759369887351677789798432),(1637,13208332683068834390054),(1638,8301827554674377588872),(1639,66497856797758229383905413),(1640,114852638899398225093468220),(1641,1148544911525945506),(1642,123709957873809),(1643,99517749076101),(1644,8301904124665948029087),(1645,1139516820879065248),(1646,123709822853153),(1647,1139516821281816738),(1648,1135011022027219100),(1649,9076870068535266418886),(1650,115458654150789),(1651,16577200261),(1652,93091014645392451370721300),(1653,100616052662420),(1654,115457138711705835902189630),(1655,9408947485158747242658),(1656,9298059818841827450941),(1657,140200014946463),(1658,16712007895),(1659,123709958095055),(1660,140202833838287),(1661,950367834143244420),(1662,990891434696556676),(1663,287228385649131817761157406740),(1664,6752265018737953939496),(1665,139104060145821),(1666,1148524019664150688),(1667,8458391268881293148950555974344745),(1668,11843278096073809510436),(1669,103366241173637),(1670,1121532109115932726),(1671,1148557009710989502),(1673,7932901679850289528979),(1674,1396163717401862163),(1675,9408956492909435797708),(1676,135252212474006),(1677,609136020754357694537387278470),(1678,2393557084698662332589892580884502),(1679,7674777890300112208007),(1680,120960373399709),(1681,139102315258013),(1682,77078097798422106008182941),(1683,1148536116574019785),(1684,1148557009845076156),(1685,139102315454665),(1686,120960373399685),(1687,1117015317564457119),(1688,9335169512215611367583),(1689,93696104843578564000686087),(1690,1144034165945630846),(1691,62871559003799854209179781),(1692,9408708775685859311775),(1693,1062977069368484009),(1694,14020102025498824892508),(1695,968387732626989206),(1696,114852675792886372512571451),(1697,1044949476249239685),(1698,1117014218254172317),(1699,9150553446643297149060),(1700,7748672788910392995490671335276591),(1701,37480722203628425615786028),(1702,1139516820879220884),(1703,9335092958719802507432),(1704,93696104699460627078701094),(1705,7708107969703015840630590578991136),(1706,1040455222471213252),(1707,1148545463832150192),(1708,107598678076773038438522948),(1709,108312969494662),(1710,96718788498638895130607647),(1711,107599010100150317097787465),(1712,10920940888539839766533),(1713,1148555359436914878),(1714,968378385771700374),(1715,945862056861395289302713155678),(1716,74356870862035935812698271),(1717,140204712566957),(1718,7637744768021773295756),(1719,65894390187793823386845316),(1720,14905446623357811671084),(1721,269902968788186869195566759980),(1722,9298064316948259307644),(1723,1148524020133937302),(1724,1044962122311065775),(1725,2596405940442917354560615908376584),(1726,968389382095954055),(1727,1148554258851373191),(1728,9076667379610442629270),(1729,49186425787276915460773513362661474312),(1730,1148544912062988454),(1731,129660762420795607546511374),(1732,124826313813702166018711574),(1733,125357748822163),(1734,9408947485158948569250),(1735,31133566412661804285370376),(1736,124826313813717562738589758),(1737,136354073288905),(1738,1026936177184374916),(1739,13134545706772720951337),(1740,623989487800123290906336002184),(1741,9335083931727190958242),(1742,9335178503470605254818),(1743,9335083936125573103778),(1744,16980385952),(1745,8412697197792869286036),(1746,2941239),(1747,1459226207484157956),(1748,2109531549725444853037173026586632),(1749,89464532510089730620424200),(1750,124826313813719212006031422),(1751,106115355779234),(1753,138000857333908),(1754,108202698242201285109932073),(1755,14093884498192558989367),(1756,8117513257767505510534),(1757,266401423530833523479219857332663364526229284976967724),(1758,118210990350469),(1759,8560226111637156855941),(1760,9076766473647598149791),(1761,2596403464562838815329111993745430),(1762,106115490046111),(1763,123709823721629),(1764,8523395679379461947524),(1765,115457138711705835902189662),(1766,136354877857879),(1767,1148555360443285679),(1768,17114833101),(1769,140202632143007),(1770,815249400767201437),(1771,17114800329),(1772,1067478469435760772),(1773,11437445232199360462895),(1774,93696104915636158038458375),(1775,108203214755541699263078479),(1776,7674638256168252850309),(1777,16577495187),(1778,9408947490108965724358),(1779,114852675792881974466060341),(1780,905331838540906661),(1781,871548476862227120909902413841),(1782,4219246330294658346999938901147780),(1783,549707643026093256057979797638),(1784,110513066606725),(1785,9408979019151762096290),(1786,756692158707171368),(1787,9335178504569244393604),(1788,139103322013844),(1789,139105000005852),(1790,118209782218900),(1791,114856107175521057925709940),(1792,1035941177416278153),(1793,130870499888153826834022420),(1794,6198754580444501057576),(1795,1107986125593673863),(1796,1108007568553951415),(1797,9408979023550479786146),(1798,855784546259615879),(1799,139102986404013),(1800,99516540919941),(1801,118210789040294),(1802,7785431311700773118084),(1803,1035950523265114246),(1804,74357424376962982666748038),(1805,9187514494832574906515),(1806,6198822164130021056552),(1807,87971601645703),(1808,10671497351),(1809,2040037),(1810,15101313169),(1811,108202919607636519910301769),(1812,10738630791),(1813,8412530547011919970436),(1814,62870636653085369849487496),(1815,1044961022799421613),(1816,129757876101284),(1817,115457138711705834291388478),(1818,135254360244374),(1819,9408695262138332397718),(1820,104465886789671),(1821,17114800357),(1822,140204712665245),(1823,139104932896988),(1824,14765711556),(1825,106115624304815),(1826,125908847050953),(1827,139104060448956),(1828,118210789040263),(1829,123709957939360),(1830,139103322169492),(1831,14765670533),(1832,123709958095041),(1833,887312492832915590),(1834,123709823754400),(1835,76473745600622027148517524),(1836,14765711541),(1837,125908846977205),(1838,15348159470078624301064),(1839,140202632265903),(1840,120959769223301),(1841,1139534415682830555),(1842,1108012517094449353),(1843,116009349464196),(1844,17114521759),(1845,118209647952019),(1846,1013431976714690720),(1847,1148548761964372158),(1848,140202833731774),(1849,1108007568822427783),(1850,1148541614803312848),(1851,13154820275),(1852,14610298723676822274079),(1853,106113543618708),(1854,14765162643),(1855,981890832444645522),(1856,1040449725517054102),(1857,70126147096801536703266948),(1858,139104060186781),(1859,110512261218452),(1860,1139548159443738781),(1861,136349979156614),(1862,2056441),(1863,125908175888532),(1864,140201625632927),(1866,127008023060630),(1867,8560158541147924627616),(1868,1071986467646464175),(1869,136904567234743),(1870,314474553190408538990576066592),(1871,15369576595),(1872,140202162643145),(1873,9408852908469007302810),(1874,140201759989950),(1875,139104060408019),(1876,16980254925),(1877,8781695141207319584934),(1878,123709957996737),(1879,9076622340864584368191),(1880,2039977),(1881,1108007568822427798),(1882,11437553318590417379350),(1883,10067443845),(1884,14899929271),(1885,1062977070777917636),(1886,140203236507859),(1887,7932955736241568268438),(1888,140204712960220),(1889,1148524020133838998),(1890,67),(1891,140202833797270),(1892,76472970819348285426827396),(1893,140204713017569),(1894,12148162724),(1895,13221675141),(1896,118209782030471),(1897,9371954918370355814558),(1898,16712007863),(1899,6308062139110387334531966749032469),(1900,96716463925156081215733777),(1901,139102986346669),(1902,96718788498638895332106272),(1903,77075699519013497903227025),(1904,127005338443912),(1905,1040435979809603750),(1906,72241878047169870420320452),(1907,9408911461862038323398),(1908,9224412492627606724791),(1909,8781505959233355653262),(1910,1148557009844928695),(1911,1139532215585407016),(1912,9335174033409303806120),(1913,139103322054813),(1914,711647912471830561),(1915,99516138307731),(1916,1013429776953188487),(1917,77078356052853982623973535),(1918,9335178522162974015650),(1919,122060220711095),(1920,123709152665801),(1921,136904097587350),(1922,135252682399907),(1923,1108003719927611575),(1924,9298167939327006572677),(1925,96718788228421268288036893),(1926,125908511432852),(1927,1013406682913554568),(1928,968374535937245319),(1929,140204712763580),(1930,139103322169525),(1931,116010624778388),(1932,106113609998385),(1933,140204712976574),(1934,1026932878649892999),(1935,419247152002633912475140212972383449022470),(1936,123708011692208),(1937,140202833797265),(1938,123708548587677),(1939,262463237744553761983627837444),(1940,1040442028130336904),(1941,255046176679795867854066466838),(1942,1396163716931960851),(1943,140204511649982),(1944,123708011348104),(1945,9297839136966555172918),(1946,1144031963700273247),(1947,136353804632183),(1948,1139536614571671721),(1949,109963310866579),(1950,129757876101316),(1951,10921269719486788083750),(1952,981897982156111924),(1953,14905446628856175190060),(1954,1035947774888738918),(1955,574473396352883877372050555040),(1956,981897982156013608),(1957,102266461036706),(1958,107598678076772488547999780),(1959,1148522919883980959),(1960,815247201408360596),(1961,7708078259142072991503992664530980),(1962,239480563594219354340567087726833666352938218430808070),(1963,6198808639032118452264),(1964,626472621839548229332468416680),(1965,12148039828),(1966,107598678058758090038738980),(1967,77078245480481431196590214),(1968,139103053660188),(1969,8191345248616664244371),(1970,11363649248705133297709),(1971,869299743725289634),(1972,107603142224867673034735652),(1973,1040435979809603753),(1974,792729753027379335),(1975,8302039248048468779060),(1976,123707340349588),(1977,136901277843508),(1978,8301958181607116439685),(1979,720658413684662405),(1980,76775866167871466177216660),(1981,58035486812987758201766036),(1982,1117016417478754461),(1983,9408956494009484419229),(1984,1044931332159897735),(1985,1117016417612955807),(1986,1062963875161702575),(1987,1148554259388268703),(1988,139103590228131),(1989,124825944730198056974729238),(1990,103370499912668569754288150),(1991,127007486189734),(1992,17114800297),(1993,1135000024628928636),(1994,1121522213444722836),(1995,32644797613767974375989252),(1996,232728608416365237878943967476881662255422138998824982),(1997,869291496716935328),(1998,1148554259522642124),(1999,124807321936022),(2000,70126184003803232857030790),(2001,1044962118283944007),(2002,39553315465867901123831022353452373601292562612230),(2003,886440028281417914967325859913),(2004,7674777890300112265352),(2005,631419546219547743431612039302),(2006,1117016417277452492),(2007,2576175539736011340463570250334263),(2008,1117016417411268767),(2009,11437373174605322559519),(2010,126456051982423),(2011,1148554806459515039),(2012,76170886951897569451958444),(2013,869291496784019613),(2014,127555161366691),(2015,1139547060267884750),(2016,1139531664621682850),(2017,9408699760789754757279),(2018,1116992773749923863),(2019,16979828883),(2020,8154397739816322334856),(2022,519972726879294638992658886025393591558188),(2023,1148557009710866622),(2024,609136019684333936175377432744),(2025,1139534415481405599),(2027,8301904120267162320926),(2028,15235514516),(2029,1044962121036144816),(2030,1116979574845399063),(2031,1117018058960478249),(2032,136352931922057),(2033,77078356052853981348880541),(2034,621484590033384933308701753382),(2035,8523265057398753345686),(2036,1117018055470555173),(2037,981897982156275784),(2038,9408979023551419392183),(2039,9408978992213727133853),(2040,93393799696300595745202212),(2041,1062977069368598703),(2042,316951036920110767672687640608),(2043,1044948926493753519),(2044,124826313813717561127739447),(2045,262463237855265752723526688774),(2046,15237402452140222750751),(2047,9408843892472384053320),(2048,626468995062080377694524375208),(2049,123709823778973),(2050,7084410015749225414812),(2051,93091568025196665124528169),(2052,89464347903039054343880711),(2053,2596462901098639416655118619508756),(2054,1116972981668618372),(2055,9372067513853228646472),(2056,3969848465594599379602773812884663590067707940),(2057,8621046651157975999391358970568708),(2058,886400735277397600363541217303),(2059,1029997548557217048855180664870),(2060,14130597807717649653791),(2061,1044949476249747591),(2062,1116978473857425461),(2063,1139536062601142440),(2064,120959433744517),(2065,8117414157133615865989),(2066,68009715161141307633746065),(2067,67405252188283597323616392),(2068,139104865722574),(2069,860289795288826018),(2070,1139548711078707401),(2071,626467785250654900348721111202),(2072,14905446628856040898589),(2073,14905446626656480772125),(2074,1026935627428962436),(2075,1116979029250982020),(2076,1139516821281841314),(2077,89464347867006408698503176),(2078,125908712800453),(2079,1008928926440464542),(2080,396186151126750249011279896612),(2081,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2732223,get4 s2732223 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2732223 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56c60a810f1421 0x9940e34415810e 0x1e0c1408427068e 0x88c7f88882838f) (w 0x2a9c52f86c70e8e 0x88c41d444b9d82 0x297c3a386830c82 0x1c1417e86c70da2)) (q (w 0x9e225dc6f3130a 0x2cf43f09017085a 0x19041118883109a 0x12ec33f86a314be) (w 0x112c2e290291b26 0xcbc0e389b70496 0x71e3c1828113d2 0x37ca132c2650829))) (q (q (w 0x364c379870b0586 0x265c2e290290f46 0xcb441644159dda 0x26dc20a844b1dfa) (w 0x3bb47f7866504ca 0x1e0c14081c70ec6 0x188421387d714f6 0x265c1a386230c52)) (q (w 0x37345348593146e 0xc9413141c78456 0x1baa131ca01136e 0x2cf45a9866d05b2) (w 0x297c1118883108e 0x141c25d867f0d46 0x112c2e290291b26 0x27a4125832f14f6)))) (q (q (q (w 0x1045aa885084cb 0xebc1ce8d9f14be 0x1e444f48265072a 0x29ec71e894b132e) (w 0x1043b18e0a8083 0x245c444887304c6 0x1e4453d87db1232 0x1065008997068e)) (q (w 0x113422782ef19bd 0x15c402b8e6684c7 0x3fdc814426582b2 0x15c13282710503) (w 0x9964cb81591986 0x111c21282a10481 0x28841ca82571b3e 0x3d4080810f031e))) (q (q (w 0x6cc05480ab04ca 0x215442d88151042 0xcbc1fd812506de 0x29bc1a3857913d2) (w 0x25a414c87af1b9a 0x2dec4a58243041e 0xa5c1318201125a 0x265c19280870d62)) (q (w 0x1e9c3c28d92841f 0x95466f8aff205e 0xc940438297041e 0x265c76289b70d62) (w 0xf2c800420f9402 0x405a131c6d11b3e 0x220c59e866d0f66 0x92c19786830c82))))) (q (q (q (q (w 0x337c140826285b3 0x265c6cf83bb1b5e 0x19c7cb42638d46 0x1eb410086c7125a) (w 0x88c341827b034a 0x6961ca882b0496 0xfe46998ffb069d 0x2144468885d0ff2)) (q (w 0x6942ed894b073a 0xcbc45282d9056a 0x15c20d2ca6f13d2 0x288463582818202) (w 0x383215aca11132e 0x360220accdf087e 0x1ea436c872d0e72 0x284415a84150f5a))) (q (q (w 0xad64cb8cdb0d1a 0x337c3d184431f09 0x4b41368374885b 0xcfc1c98e7f0016) (w 0xc546d784410f0e 0x1604641439399b6 0x365c7a6866709e2 0x243c41188bf1196)) (q (w 0x1b8c3df8915121a 0x1b643d3870b0eea 0x111c1ef8f670562 0x40a46c9842d0726) (w 0x24b44b482b50b8a 0x7e410081ef1296 0x190411181a519b6 0x98c52f87470d06)))) (q (q (q (w 0x2804020820f04e6 0x188c3148625038e 0x265c53783471d8a 0x37345348593146e) (w 0x1d8c7f640418456 0xf7c42e8372834b 0xe54428844711a2 0xb641d7839d05fa)) (q (w 0x2be402041c7914a 0x28bc0e3893e841f 0x1cc477889a9071e 0xd1c3b78eb11592) (w 0x71e58b89db0ea2 0x71c4f987d71591 0x8ac020820f1462 0xa7c11e40418b26))) (q (q (w 0x1ce439f8d9d156e 0x367c1af8359203e 0xa5a0e3c197078e 0x10741888ee104ca) (w 0x26dc45086b1010e 0x83e4e78547132e 0x8ae398873310a5 0x11c43518ebb1d1d)) (q (w 0x20540c742638da2 0xfa45e98ed7202e 0x24b43098969024a 0xbf417583170a52) (w 0x130425e85070e16 0x2b1464d90290f46 0x27a4597894b14de 0x2ebc37a82d70a8e)))))) (q (q (q (q (q (w 0x34c4964265932e 0x10c405184c30612 0x1e8c434868d0aee 0xba45e9870b151a) (w 0x40fc292896907be 0x309c5f68d930c2e 0x99439885631532 0x2cbc2bc8baf0dea)) (q (w 0x265c0e38a011ad6 0x1a0c2a389e90496 0x9961318a5f0c82 0x1ccc55b823d06b9) (w 0xc0c43e42b58e62 0xb7416cc6eb02c6 0x21a433d81af0862 0x216c54688cd1042))) (q (q (w 0x25a40928bd310b2 0x2fb45d483df0c26 0x34a428386f3056a 0x2cbc4a58a6f04ca) (w 0x71c50082731ad6 0x92c1318a5f132e 0x99653d854713d2 0x121c0b08c1300d9)) (q (w 0x9f433581af044a 0x1f84466882104f2 0x4945e9885910b6 0x1bcc5d4861312d2) (w 0x10bc1d48d29056a 0x29bc76283950856 0x35ac597894b146e 0x92c13985791e6e)))) (q (q (q (w 0x1904341854713d2 0xb64218406d94be 0x21a433d850f035e 0x216c54688cd1042) (w 0x4941f48bd310b2 0x29bc16b841d12d2 0x8f20d7c24b14f6 0xd74195851d00f6)) (q (w 0x364c37989851752 0x171481482b50676 0x6bc5f48baf1b3a 0x252c762806d04ca) (w 0x265c0e38a01165e 0x151c4f48d6b0f06 0x98c52f827314f6 0x1cec33a406d946e))) (q (q (w 0x3d645f4857105de 0x1d7c78d86ed0d2a 0x83c139806d14d2 0x1f5c53d85471ad6) (w 0x28dc58781c71402 0x18842bc8997139e 0x188c31485930c4a 0x1e044e1406d8082)) (q (w 0x164c020806d15f2 0x1b607c83828083 0x6be1a4833308a5 0x17140e3c5630add) (w 0xd3c07c803a841f 0x216459e87e1119a 0x1fba131c32f10aa 0xe0c431884d0fc2))))) (q (q (q (q (w 0x34cc79687e301f2 0x88c341864104c6 0x2822132c24b065e 0x1cc437990290b5e) (w 0x37443c18d0f0f9a 0xb660438b78856b 0xdda16ec1ef19b5 0x2802199c7310e7e)) (q (w 0xad21c1ca7b0fae 0x28a477e82af0716 0x109215ac9970f06 0xa8a1c9c29f0542) (w 0x1c2a151c3cb0806 0x24da1cec6d90586 0xe7220ec9d5074a 0xa8420f442d8a32))) (q (q (w 0x37642b7442f853e 0xdca225c7a51c9e 0x35841a7445384c6 0x3d3446288370ff2) (w 0x1d1c34182231f2e 0x1f92243c24b065e 0xfd441e830d00ce 0x3cb469983f9056e)) (q (w 0x98c2438bb504f6 0x92c41588a50d06 0xd84074832f0eaa 0x1d7468644bb8446) (w 0x1a84778876a8983 0x121c63c88828a1f 0x10ac4414547865e 0xcbc42e87f906e6)))) (q (q (q (w 0x332c4638bf28857 0x18962ed8e888c47 0x112e39687310895 0x37ec79c87852079) (w 0x199e27e85768c53 0xf1c3b78c3d06ad 0x19b61028da086af 0x1b1c2ba84630c9d)) (q (w 0x10452a46f18e6e 0x1c9c7b487a48e03 0x173468388830e6e 0x1ea238ac223117e) (w 0x1c541ca8e470de2 0x22fc2e6890101ea 0x1c5633687008de3 0x39920c1c183069d))) (q (q (w 0x2a0c1a447b38ece 0x1b1c07a864f0fb7 0x83c3d28b7708c6 0x88c2e687850ac6) (w 0x1f8e291870a8c9f 0x1fbe32f89e70ae9 0xeec66f8daf1f09 0x37cc2168ba88777)) (q (w 0x327a216c6f30ec6 0x173467c482d8bee 0x121c7f789e89077 0x327c15a8a690cca) (w 0x20ec3638a090bee 0x17343c18dd11d96 0x297c4e789b7132e 0x15c0718460856b))))))) (q (q (q (q (q (q (w 0xe244798ee31dd2 0x33fc1eb900513d2 0x3f4c07a819d12d2 0x15445848b771c9e) (w 0x1a1c3418a3714d2 0x1c042e685630c9e 0x1c5450089b7072a 0x1b643d089cf0e8e)) (q (w 0x1d1c59e86f08713 0x24b41f88ed88c9f 0x174410181cf12d2 0x193c43586f19b42) (w 0x20ee4e789b7072a 0x33419548539402 0x12347ed84cb05ce 0x28dc5348b091f1e))) (q (q (w 0x214c33f86870d06 0x1b641c48a090a82 0x1c042e687150dae 0x20ec52f40cd936e) (w 0xe2615a8a7b1402 0x28dc5348e652059 0x1cd41c486870d06 0x29ec06687a50e5a)) (q (w 0x1c544db8a5f056a 0x1bc2066c7010b9a 0x26dc435838f203a 0x29a43cf8a36856b) (w 0x193c7a6867f0d0e 0x1d1c11182b5117e 0x273c52f8a0114f6 0x1b1c36b8737136e)))) (q (q (q (w 0x3345618e470f52 0x33638085cd0e2a 0xdca15ac2031b41 0x75c4f4843115ee) (w 0x25a4496837707e2 0xbf4173831705d2 0x1bdc2a0870b03d6 0x1fbc157903d08ee)) (q (w 0x26dc4cb839507ae 0x18ca0f5ca01139e 0x28242a0839d0a46 0x29a40f582c90dba) (w 0x1cdc3c3878514f6 0x353c269872d0e6a 0x1b447608dfb1622 0x1c5438085cd019a))) (q (q (w 0x7ae1258cca819b 0x374a1c4c11106b1 0x310438043d78c26 0xcc76644d3819a) (w 0x90c653461392f6 0x27a236ec12506ca 0x18cc28e86dd0c26 0x21a42a086f7151a)) (q (w 0x29ec1f886f11412 0x1cec2b183950dae 0x37e44b487310e7e 0x2b145a58aa31216) (w 0x2fa44db81110ba2 0x184e2e68edb132e 0x1a1c11284670c99 0x134c3098a008c9b))))) (q (q (q (q (w 0x2b12269c0cd0e02 0x17342698dfb0e6e 0x3f02066c0cd0e02 0x103c74844d399be) (w 0x1b7629e84ca881f 0x8c47a58a17055d 0x1a9436887350f0e 0x3fac6e88a3a8463)) (q (w 0x152c31946f191ea 0x404594845c8f3f 0x187c12085630ae2 0x1fbe0f88bbf0d1a) (w 0x6742518f1d0ae9 0x3bf417a90050a52 0x1cc43af87cd1cda 0x20043798a290c02))) (q (q (w 0x13542e687831586 0x335c23f419d8a82 0x2b140888df90e7e 0x14745df45758b9a) (w 0x393c76447cd959e 0x23d4504483b8b9a 0x1e7c50448539ba2 0x17342e888f50c3e)) (q (w 0x1746380857910a6 0x158c2fb8ac50fdd 0x2dcc3d286d71412 0x2c243588acf205a) (w 0x17342bc85d10aa2 0x17460668701132e 0x3e9c08d8cc5119d 0x1e7e4f4837706f2)))) (q (q (q (w 0xbf4534893d0906 0x3ad23f7c70d0ce6 0x120c3cf81251746 0x40143f7869914d2) (w 0x1cec3d287a90db2 0x1cc439b873f0ab6 0x36840fd883b1296 0x28dc5008a5f0b9a)) (q (w 0x148c28e8969139e 0x150426a85e10c06 0x265c0ce8a7b1662 0x15042e686330af2) (w 0x33438087150ba2 0x174426a80cd0aea 0x3342e887cd0e02 0x18a20cec7010b9a))) (q (q (w 0x3e24118cdfb0462 0x33438085cd033a 0x1d5c1518ac2819b 0x49c08f8362833b) (w 0x92c25d88d11e56 0x1d1c3a6832f03d6 0xd8c6248a4e86c7 0xd5c4e38b1713be)) (q (w 0x29445078791135a 0x21947588427149a 0x3343c887dd1232 0x67452c84270082) (w 0x104516898b019a 0xd5e2258450833b 0x293c21588d103d5 0x3342af8c49138e)))))) (q (q (q (q (q (w 0x29341b1c041135a 0x6741ab804113ee 0x6760208a2d019a 0x674215cb1713bd) (w 0x293a0cec041019a 0x31244d689c704ca 0x24645078eb10abe 0x10ac52687551236)) (q (w 0x10406687910fba 0x334758836284cb 0x293406682650856 0x67402085db1286) (w 0x143a020c041145a 0x3ac406680410abe 0x1060668af9019a 0x10433f87730199))) (q (q (w 0x67633f87728083 0x1dba132cb1713a9 0x20ea1b1c5cd0896 0x391c3d486d70e6e) (w 0x26a424389c28857 0x143e184893c88a3 0x10606686510081 0x2dda066c5cd1c7d)) (q (w 0x117a2bac5cd1cae 0x1fe42a345d189ca 0x18ea314c1eb11a2 0x209a380c5410c06) (w 0x151a38ac3e9065e 0xf5c7e1479f95b6 0x80466d43d79d22 0xa7c18b80228f9b)))) (q (q (q (w 0x10e617f84388fbb 0x38523f7c06b2075 0x1a342b881550aca 0x4c4095845a904f) (w 0x209e34688270aee 0x3f6a41dc10b0bb6 0xfbc21c48538d2e 0x35416780228873)) (q (w 0x21ce18b82ae90cb 0x133243ec085098d 0x39dc1c44889810a 0x22861ef8fce913b) (w 0x231e08881331ef1 0x88c44181af13e1 0x2d605a87dc835f 0x1f761d483030875))) (q (q (w 0x562479c3fd0f75 0x3212480c577141a 0x79441d4917823e 0xa062b282809077) (w 0x246627c84f50cb1 0x246e4f98e85127d 0x2400784610cb1 0x3aa428d8013207a)) (q (w 0xc9469d870711ea 0x3f5c4d1497b8da2 0x285e0878e8293cf 0x1312540c56317c5) (w 0xdfa541c4cd009e 0xe947854adb8286 0x1fac48b8ddc95c3 0x2bfe1f08f43107a))))) (q (q (q (q (w 0x2c462f881251b11 0x2ca629e85490011 0x8c67c485cd0461 0x28da56dc26715b5) (w 0x2de652a8b738b26 0x7845e44ba38ee6 0x11445174bbf874a 0xfac3cf44519462)) (q (w 0x28bc4d489c31476 0x164c4ed4be39462 0x164c4d64be993be 0x29347468628984f) (w 0x1ad46138593149e 0x1b1c48d4c3d9746 0x26a451d84510976 0x30f45188a2f1466))) (q (q (w 0x11465d186b516ca 0x11444e385931385 0x114458b8be888a3 0x2932228cba30d6a) (w 0x1e0c2c98a4f0c52 0x18a62c989c68977 0x1e7a25dcc270976 0x26a44e186f11142)) (q (w 0x1d5c25d8a31145e 0x2e8c35a87af0f06 0x7ac6d28bb68977 0x293c5268a590496) (w 0x11443148c270b26 0x17a47f246298976 0x2f8c125832f07d6 0x28b44d489c31476)))) (q (q (q (w 0x10425d86291462 0x1ad458b8be908a2 0x164c4d444519746 0x18a62c98a4e8977) (w 0x280235ac651136d 0x1ac72e436386c6 0x24b4111864f0612 0xd8c328864f94be)) (q (w 0x368410186b50d0a 0x29a235ac4510cda 0x1ad622886b50ca2 0x114435a8651146d) (w 0x1ad432889ce8d6b 0x157c5bc445188a2 0x19b41b146b588a2 0x157c35a84510c26))) (q (q (w 0x31245bc436388a2 0x78c48e445186c6 0x2b9444146b583c2 0x1bc60f083a50876) (w 0x2682450cb1110d1 0xd8a48dc9bb07d6 0x193c4e743639892 0x368450082030c26)) (q (w 0x26dc52f86870cda 0xd8e1b18a3708a2 0x1ee2228c2431d5d 0x2baa1fac77f07ea) (w 0x2f3415746138276 0x1e243c58d790ce6 0x1bb466988a90e6a 0x264c594464f8812)))))))) (q (q (q (q (q (q (q (w 0x28ce47383749387 0x1622572c07f1d6d 0x1bbc6714ba38ac2 0x2f8e0a38c0c979b) (w 0x1aea5f4c6c308b5 0x1a0c1118ac116aa 0x291235dc6b90e8e 0x16d407d4a45848a)) (q (w 0x2d5676287e51116 0x309e2fc85bf0c69 0x285e2bb8a170add 0x3c3c1c68323055d) (w 0x311481280b7038a 0x36ba1c6c2030a82 0x317c63e8cd9076e 0x31061778c8a987b))) (q (q (w 0xdfa2e0c5c11cc5 0xf2c7074c5f80b6 0x32162fa85c098d7 0x3552645c51f0e15) (w 0x247a2845b1ade 0x3c1a653c00f0026 0x1cec33e4cb38ed2 0x1282662c7650b12)) (q (w 0x2d5a66cc517001e 0x1f4c53c4b578e5a 0x1c4c3ce4ce38082 0x169c30d47998f32) (w 0x2a02683c58b0b1e 0x125c7734a818b8e 0x2bdc38b4d0d8df2 0xfac3ea8b9b086a)))) (q (q (q (w 0x34466a0883c8e2f 0x34a62aa832301b1 0x15dc2b985a10bbd 0x34ce1e584008b43) (w 0x34ee1da805b0d39 0x64a6a7c3b1200d 0x5040794d558e7e 0xd626b0c5690682)) (q (w 0xd1c1ca83ad15f6 0x36066c888689af3 0xe26c8c3a50071 0x2e8413f4d9d874e) (w 0x2f0a13fc30900d6 0xcfc6d74ba183f2 0x85410c86789b63 0x19e64c387650922))) (q (q (w 0x115c262869117d1 0x19725f4c4910eca 0xc947de465d8d42 0x37ce6d281ea9bbb) (w 0x3ac44b84e0b86e6 0x108a706c3eb1c16 0x1d747828d190d12 0x34003801111ba)) (q (w 0x260a152c2ab054a 0x108e70682ab95f2 0x1a2610982171d99 0x22c44ce84230549) (w 0x1a244768b15130e 0x2d940088007001a 0x264462489968847 0x127a211c9970846))))) (q (q (q (q (w 0x313433a86ef0d36 0x1a8410a800d0eb2 0x9447aa49838432 0x1fe45db8d1506e6) (w 0x1e54483887110ba 0xfac3bb87d5065e 0x30fc3ab899d054a 0x1d141d3898311c6)) (q (w 0x196c36386d11332 0x84c211898d0d42 0x261c458897d0432 0x265c34488ed162a) (w 0xa960088007001a 0x163a211c6970cf1 0x1da409d8eb91c2e 0x64c23f46798ac2))) (q (q (w 0x25f63c18c9691db 0x2e92286c50d1625 0x12824c1c2190426 0x172c63b498d8a2e) (w 0x218c07a815c974b 0x2fcc111805f0966 0x22ac12586411056 0x22bc35786a1114e)) (q (w 0x1dcc102867f15f2 0xcbc00680070022 0x2c5446c44b3854a 0x3400380110b26) (w 0x2674259898b0556 0x2372155c99716ca 0x3400384b3962e 0x441558a210022)))) (q (q (q (w 0x25ca155c00d000e 0x85c10982ab1d9a 0xaae3448972842f 0xcbc42390131099) (w 0x25ce415827a8d13 0x18da4cec5cf0aed 0x31de2fa8c4d8b7e 0x2d422c4c75b0b11)) (q (w 0xe9c0da4b51826a 0x2cec2274c97865e 0x17f42c44d198892 0x38362f38b128b13) (w 0x5f2656c2c11959 0x23e20bec60303e2 0x10453c48f983ae 0xa7c20683da9c1f))) (q (q (w 0x155c4334e17870e 0x395e087857290cf 0x11640978a2708c1 0x289e39d872f0b1a) (w 0x397603b806f11b1 0x398e038807d11b1 0x399e4358a910f31 0x21ee0c9887b0ae5)) (q (w 0x2a447a94e7786be 0x2a445fc88829cff 0x78c60b4bf9967a 0x39fe59e8e7e982f) (w 0x3a0e18481d70875 0x1cfc3b886ad1ced 0x28ea742c38915fa 0x326a744c6ad0b26)))))) (q (q (q (q (q (w 0x1e044e948ed91da 0x3a3624b8bcc8f03 0xa7c16082cd1939 0x1e063c08a7a993b) (w 0x40821b6c24b06d9 0x1a8464e4e938066 0xd4c2c9900e9d53 0x3abe323876f0ee6)) (q (w 0x339c11d82c11f35 0x8fa160c2050ede 0xd1c1608a591d5e 0x43c01989948583) (w 0x322475442c18582 0x26561a3823b047e 0x2f22644c6091d65 0x29f25e4c745074e))) (q (q (w 0x1daa754c0410fb2 0x158452587311d12 0x2654019810f0ae6 0x265674989949d13) (w 0x3abe7448a590b9a 0x172c2df87011a69 0x28544b681f1132a 0xe9c5d98847151a)) (q (w 0xcbc7578a7d0e8a 0x29641608a050436 0x2c5c4f649959d12 0xdcc6248a6c9a6b) (w 0x25b44238c2d151a 0xe9c2b08aed1766 0x29f452583530e8a 0x34d41b08eaf132a)))) (q (q (q (w 0xb045028e8914b2 0xb0653d821b1376 0xb061608eb114f5 0x15ca4cac9071bcd) (w 0xbe2b08033005e 0x25ea160c2c10f01 0x147481e47818d4a 0x15846e4858f0b3e)) (q (w 0x148c2c5497b8eca 0x171c0044d358a3e 0x125c6284dc98bb2 0x172c72a4c518eca) (w 0x5fe2d2817e9bcf 0x36ba744c1e51ec5 0x77421d4c6198c2 0x17d47594eaf875a))) (q (q (w 0x3b26304903c9d77 0x2b242c98b151495 0x395e2398e569d97 0x253a765cecb14f5) (w 0x171c2b84ed78216 0x365c1258b5a9db3 0x1a225adc6830c82 0xcbc4418b5b08ce)) (q (w 0x42c2b844678ea6 0x3b6e3508cf496b7 0x18d24cec10b1339 0x4142b84ee18b9e) (w 0x14443db4ee78aca 0x10c5568b551b6e 0x16f4434801d01ee 0x10d45e48bcb036a))))) (q (q (q (q (w 0x1ddc1978b991d3a 0x1d143ea83eb0e9e 0x194453e4ee9875a 0x160a776cb6514b2) (w 0x31c406388cd18ce 0x1d344dc824b0d0a 0x319e24181250be2 0x29aa638c3f11d62)) (q (w 0x194451c8c711892 0x3c1658b89ea98e3 0x2be43288eed18e2 0x8140f88a0312d6) (w 0x2982638c6210ca2 0x29ac12586231c46 0x26e451c876f0eb2 0x202c45c8f9300e6))) (q (q (w 0x55c643805f0202 0x31c63288c7102b6 0x28e4131882914c1 0x1d3c4dc8c6706d2) (w 0x3ac4633c3fb065e 0x29ac08d813112d6 0x1dbc524875918e2 0x202c3108eed162a)) (q (w 0x253408781011172 0x2922783c6510216 0x298453589b91c16 0x31247588b151472) (w 0xfac3288af91c46 0x33ea785c6211dda 0x38a40ae85710052 0x33ee0fd85cf133a)))) (q (q (q (w 0x3c163288f0b1e09 0x326c66b8add08fd 0x1dbc39887330326 0x3c1440589d11f2a) (w 0x157c4e8480b8ca2 0x202e328880b1e0a 0xd6c4b58c6713a1 0x365443d812b0d52)) (q (w 0x46c4a684c308b6 0x29ac67d8f311c52 0x1d647838c710ae6 0x27ac67387310e66) (w 0x1dcc102876f1492 0x202c5018b15162e 0x18843288eed1332 0x1d6607a8ce88987))) (q (q (w 0x1c3a395c1d70e55 0x163a405c6d30d4a 0x13742ef494d825e 0x1a9c503496b89aa) (w 0x35bc245800893a3 0x16ec57d8570940f 0x11dc1e64add8b62 0x15042df8f40879b)) (q (w 0x379c7b7863b0c6e 0x2abc6684afb83e2 0x162a49ac9351b6e 0x41c0aa4aaf8a2e) (w 0x31617c80c498cf 0x3aba638c60118fd 0xfc45cd4cd79cce 0x3bb639181b49adf))))))) (q (q (q (q (q (q (w 0x92c5d68df31ee5 0x23be10188ee9be7 0x274a47cc30911f1 0x2c5c5b289bd1be6) (w 0x31244e58b15138a 0x3ac44cf8e231392 0x1b724aacafb12aa 0x22cc31546dd891a)) (q (w 0x14fc7d48c0e9167 0x129425a453f80fe 0x26f617b82ae933f 0x27124e4c5931ee5) (w 0x21da4e2c9c9162a 0x26f243bc85d1196 0xe1c387870d05a2 0x27263b48be2937b))) (q (q (w 0x34924e5c3351489 0x36c422349d38c22 0x7e46828fba95f7 0x245443b890e97c7) (w 0x273a43bc74f0f6e 0xc5462d49c5938a 0x16c43cd4d0598fa 0x271c4aa89ce9a4b)) (q (w 0x337c6cd4955938a 0x332454249c5862a 0x16342d48740938f 0x1d02073c0e301ce) (w 0x168c4bd89cf81d6 0x158407385710ae6 0x3a32073c6430eca 0x1b4c79e45a38eca)))) (q (q (q (w 0x14073497ba07a 0x264c73984a081cf 0x31629380c49993 0x127a293c7691c11) (w 0x2e8a1dac3b51a76 0x17bc569449f8eca 0x337e54c8a8a95a7 0x3aca28dc51b0a2e)) (q (w 0x2e8a6cdc75b026a 0x37ce28b8db18eb6 0x382626e85f5101d 0x3852739ca070b15) (w 0x13547694e1580fe 0x18343b08ba89d1b 0x1a3c2d14ed38de6 0x3c163b08d8c8b47))) (q (q (w 0xdea24ec49d1d01 0x3a063b483410282 0x33925f5c32917d5 0x43c5334ce5821e) (w 0x2d360858b4c94cf 0x1172783c6ad0999 0x36c45e28f0301c6 0x5ce0b98d129e17)) (q (w 0x2f8278ec2e1107d 0x3942d74be18b8e 0x171c0d140e58ade 0x274e3b089d28347) (w 0x1f2c77e82f71751 0x3c2c5924ba98f06 0x18d279cc5611c9e 0xfac6524f3d83fa))))) (q (q (q (q (w 0x35c0fb80a2994b 0x4d42054f4181a6 0xe1c161902a9e97 0xfb41f187e89ea7) (w 0x15ae2b58b869eab 0x11ee11c847b0cbd 0xf4611b83d106b9 0x2f7256dc76715b5)) (q (w 0x2e1e7b38bdf046e 0x2ee25eec137195d 0x2ee619c8be71686 0x32be49381d712c5) (w 0x3d66080810f09b5 0x3d8e2df85cb1e91 0x3aba59dc33f1675 0x33cc4634f698612))) (q (q (w 0x117422d8f28918f 0xb6c2768b129e53 0x350421d84350f3a 0x136430a479d9aa6) (w 0x1a8c32d461589aa 0x86610c82130da2 0x1e52250c4a10b1d 0x35061d58433056e)) (q (w 0xb8e71982e31b95 0x354e2df85cb1411 0xeb42198ac719a1 0x722563c7d507d6) (w 0x1f5c754416d82da 0x27262ff89c88393 0x366a754c5f70b81 0xd0c0b94d9b8c12)))) (q (q (q (w 0xd0e0f9902482e7 0xfd25e6c68f1799 0x15a44a643f58e9e 0x146e306851a929b) (w 0x2f826b4c7691ad1 0x10145c34be18ac6 0x193e3b1864e970f 0x26f26a7c7451a9d)) (q (w 0x4dc78849bd9ea6 0x337e3068cde9e23 0x234a6f9c5191be5 0xcbc01d48d38d72) (w 0x3dbe7ad8f788077 0x2f6a063c753018d 0x3420a41e783ce 0x13962728ca6882b))) (q (q (w 0x23b25edc21517d1 0x1d1473f48ed8222 0x2b4e3e98ad297d3 0x15325dccf5b1771) (w 0x50c3ef454d8d1a 0xe36301838c8287 0x271a3efc74317f1 0xeb466b49c78faa)) (q (w 0xab664982ac97f3 0x63a018c031100d 0x2cf40d7418f83a2 0x201e3a88afe835f) (w 0x20b23cecd3d0f39 0xd040b8482d8f12 0x1d8c5a08cee82e3 0x2dae5b58bd095ff)))))) (q (q (q (q (q (w 0x1cd441a82e70ce9 0x150429448358ebe 0x1f4c2dd8ab0994f 0x32e614f8cb899af) (w 0x117422f8cb311b9 0x1de42cd87969967 0x34f67b3837699df 0x23a26a8cd5104f1)) (q (w 0x218a73fc12f0272 0x9ec344801b0032 0xcbc125882b1766 0x116200cc2230c82) (w 0x39f27adc7610bfa 0x17ec67b41038206 0x31362fc8c4c9cfb 0x2f2a28dc51b0c75))) (q (q (w 0x1a1c3674f73865e 0x319e03f8c668d9f 0x30a25b6cb6d18d1 0x170c2d74f7988fa) (w 0x3cec7c94f8582de 0x21c413a4f89810e 0x254694427590ba 0x201e6ed88069a53)) (q (w 0x35ea6bac07f1ae9 0x182c3e54f938612 0x4b47994f958f12 0x155419387089e67) (w 0x25ac21b86ff0412 0x2b144ad8c150dc2 0x8b411988ed0326 0x83465c87310e66)))) (q (q (q (w 0x3e4450c8e850ee2 0x115426181970d5e 0xaba476ca7908ab 0x2c645f3838b1972) (w 0x28662b2833d0fe2 0x23b47c8c55f14f1 0x3e5e34b84a491db 0x3e6e672873f18dd)) (q (w 0x22e2799cf3313d5 0x3e9e4ba8df11c52 0x29e4261859314ad 0x1bc45c4fa99472) (w 0x4bc45c4fbb80ee 0x16fc5624fbd8272 0x130c53c4fc18ac6 0x3ea45244fc394ae))) (q (q (w 0x5747d38f9b1f7a 0x5727d3c11102ae 0x3e267d381111f12 0x14e27d3c3df1445) (w 0x15943f8817502d6 0x1fc659484c682eb 0x56474389751ae9 0x67c50c4d758222)) (q (w 0x39da50ccee71632 0x396467a8561033e 0x3eec10485931492 0x26642138a791432) (w 0x28e47c48fc30c42 0x286608881591aea 0x4447c481f911d9 0x3a1c50c8a029d0f))))) (q (q (q (q (w 0x3a4c0cf88ec9433 0x3ccc19c8d0b1d9a 0x3e2450c811113d6 0x167c624880e91db) (w 0x394c0cf896b0a72 0x158409c8fbd08e6 0x18840888e591946 0x342e7c48a191f86)) (q (w 0x3a147c0819f19f9 0x1ace0888f510d66 0x1acc742c5931471 0x342c5248cc308aa) (w 0x23b41b08f9114f2 0x4444cc8a19029e 0x168222acf891f86 0x11cc34d896b133e))) (q (q (w 0x3f0c3108e850d1a 0x292421b814f0262 0x11540f28111026a 0x3a1221bca791f12) (w 0x10de7e184371aea 0x44467280271e2d 0x14e46cd8a788d37 0x79421b8a490ac2)) (q (w 0x18840888f8908aa 0xce45ba44379f86 0x1ace1fd8a9e88ab 0x23b609785691981) (w 0x10ea4cccdaf089d 0xc0c1d586cb1cce 0x2a7e2a88b669433 0xb8a5bac10b02b9)))) (q (q (q (w 0x8045c64cc18bd2 0xe6c19a81b4971b 0x11e623c8576866b 0x2f42191c32310e5) (w 0x57c07948738a3e 0x342e35684ca97a3 0x3bc48a88711949 0xfac51140ef8fb2)) (q (w 0x212604a88489aeb 0x399e24b85fb1dfd 0x2872083c1071eed 0x173c79e4e879dca) (w 0x148629089cc9dcb 0xc941e389c518c1 0x65c2af8a46939b 0x65a630c9871932))) (q (q (w 0x2c0e5818c99840a 0xf0c1928f4717b1 0x3cc46c58e629dcf 0x3b9c3528111032e) (w 0x113462082f705b2 0x261c5818bdf1932 0x33f217bc32518c2 0x1ddc5bf4b039f36)) (q (w 0x217441b8d509883 0xeec3d34c99848a 0x1e9e4c089548777 0x25524c0c5f71ca1) (w 0x31844aa4bdf97be 0xc1404682be98c3 0x22fc36582b9043e 0xc161e38954857f))))))))) (q (q (q (q (q (q (q (q (w 0x3ea1e3c7311771 0x6d400e811d0242 0xcbc5e48bcb01f7 0x171c6034d5187d2) (w 0x1edc2888d72980f 0x9d45d94e51950a 0x30ac6da42758ff2 0x345e3068d169857)) (q (w 0x127223cc5cb08f1 0x2cb44aa4e638272 0x3b9e0a78f9a965b 0x3b324e5c3371395) (w 0x34145eb4eff8672 0x2ed4131893e97af 0x111c22783df03f2 0x1d1c17e8019072a))) (q (q (w 0x26a41258753114a 0x3cce2af89549a0b 0x19fc6248a311a0a 0x1dcc3508a2f0d5e) (w 0x2b2658b89db1592 0xbf415b86c90889 0x92c243801905ca 0x1ddc19788a50d06)) (q (w 0x1cc70f42e58e8a 0x2b2657c8ac8888b 0x3e1208ac1151569 0x2dbc58f4d058bf2) (w 0x3aca5b7c7890c0e 0x2c0270fc7610c0e 0x3cf60888b018b96 0x30a27a3c48f0989)))) (q (q (q (w 0x387c29c4f519ca6 0x2bee57d8fd09eef 0x2e8a280c5010dc1 0x3dd27c0c48b0bf6) (w 0xc03f8c691f2e 0xdd2237c46f09aa 0x2b3a7bac04d0096 0x4b44014acf8bea)) (q (w 0x36bc62d8c949f0b 0x14e262dc1e9062a 0x9426d4c95829a 0x3e467658a589f13) (w 0x295a2d9c5b70b65 0x1f545ea44c38986 0x1be424b8cde8b6f 0x1eb62ea87ac97ab))) (q (q (w 0x337e0ab8d0102b9 0x263e1118b3d131d 0x34064c785b10fbd 0x160a646c4051919) (w 0x5fc0d04f9b8952 0x2db62a88b6c82ff 0x393a6a4c7d51a91 0x125c30e4fa99b92)) (q (w 0x39946e44fbb8dde 0x3ef608a8e610e76 0xd727e1c2d10dc1 0x218a082c33d020a) (w 0x117a431c32f0446 0x3f2e0aa810700de 0x368a7e8cf170ae1 0x3ea46ca4fd398a2))))) (q (q (q (q (w 0x3f561d381949f53 0x245a19ac3e10669 0x2f240da8bcb003a 0xcbc3aa836101d2) (w 0x2c927ebc3a70e8a 0x21ac07a8a91171e 0x354421a8bcb0e32 0xe9c3a2832f03b6)) (q (w 0x49c00e87ea971f 0xd2c1a68f651e86 0x1fe45da836b1e5a 0xcbc1b080e910ba) (w 0xfa40da434b8eaa 0x46c0da4d51824a 0xda44e583649ecb 0x39ba4e5c36101d2))) (q (q (w 0x2d8436646f98df2 0x2b2c46d829b05fe 0x166c279851110be 0x36ea14dcdb70f6e) (w 0xa6c64842b98572 0x241c48a8cd114e6 0x1d3c3bb87d504ea 0xe9c197836101d2)) (q (w 0x3d444aa429b8e8a 0x1b3609a8d3e8b37 0x3d3a46dc5631db1 0xfac14d4a73979e) (w 0x34fe08589328537 0x24cc3fc85bb1329 0x1f6407a810b069a 0x1e4414d4995874e)))) (q (q (q (w 0x14ee29d86c28537 0x37a22e8c0090ba1 0x26e2022c105008a 0x3a4c78b4dbb9eae) (w 0x268a08ccd2d0232 0xeb44a04d2d9b76 0xb140514dbb93ea 0x272a051c0d701a2)) (q (w 0x3c2e842c5951a 0x1f543e989f68ba3 0x3b6656489f29cdf 0x325a0f4c1e917ad) (w 0x6241a64bd787d2 0x1d141978ee919a2 0x1ddc2db4189875a 0x71e2df81c68b6f))) (q (q (w 0x16327a8c5cf0205 0x325a2b4c569027e 0x2f2a7abc3eb0faa 0x1dc27edc32f07d6) (w 0x11c435385730e62 0x7343ec8fa69fcb 0x21ac2cf85a5135a 0x254c59e800f1ec6)) (q (w 0x13dc28b805900aa 0x13342648cff069a 0x1d141978a171266 0x4440858073074e) (w 0x3f9407a8b71161a 0x1a9c74d84711342 0x18ac3bc8e0c8d4f 0xe843cb86c90d96)))))) (q (q (q (q (q (w 0x1f644ca81e10b76 0x42c49989b3134a 0x1fe4483884f116e 0x3d41d38743069a) (w 0x26b40e38ef8932b 0x1cc266852b132a 0x211c5468ddb16e2 0x3d41d38743069a)) (q (w 0x26841978c491362 0x11cc7d049959daa 0x3a6e2ed8e609c1b 0x1e142e280e50ae1) (w 0xf161e2895481cb 0x1cbc4708c9d0cb5 0x23866248c3f0d42 0x2b2458a85931355))) (q (q (w 0x1c047a44ef9935a 0x254c4f38c4d1bce 0x3d460e4701884e 0x339c4aa8d950766) (w 0x138c2e789330abe 0xfec3b78731094e 0x26ac5b289bb1592 0x1c0458b89a1162a)) (q (w 0x26e471189af0e86 0x15ba2afcef90ca2 0x18f47278701a06a 0x2b24253855f1ec6) (w 0x3be4711876f0e62 0x3e022afcef9040a 0x21745da49e78eb6 0x1ba637489549df3)))) (q (q (q (w 0x3e0639b87890a71 0x2e2273dc1351cf5 0x37243464fa18216 0x3e9e39b85729b93) (w 0x1b327f2c55f136d 0x1a5c7554feb8916 0x113481c84489d57 0x408c5fb88a69fdb)) (q (w 0x285e2388a1697ef 0x64c25b8c55114d 0x12c25a44b78ac2 0x38d423584b70ade) (w 0x158469387611e92 0x74c77444b59326 0x31567f289a2896f 0x2c343a283a71fb5))) (q (q (w 0x34fa7f7c7d501ea 0x25527f7cfef03a6 0x3fbc62a476d8eda 0x26ac09c8ec698ab) (w 0x2dc43a283a719fe 0x268c4dd80f5161a 0x255262acc551fca 0x34b41d38117822e)) (q (w 0x6527f7c9a30f22 0x10d44358b0d167a 0x26b43ec81db1fde 0x3f944d183e918aa) (w 0x2d944dd4c5581ea 0x1044dc87d51fcb 0x3fc62af89a31356 0x3fc23fec1630ff9))))) (q (q (q (q (w 0x152c5b14ff1962a 0x3fc67f889b696c7 0x3a6637a8e990f91 0x26827fbcddb1079) (w 0x315662a8ffb962e 0x203c0c9861112a6 0x13546248561186e 0x11dc4d7480f8eb6)) (q (w 0x16c42d98e411976 0x241c48a8cd10f6a 0x31244d8874b134a 0x178457a83e50eee) (w 0x3f6c4d081471e06 0x1d141d38d9d12a6 0x3fc42b0819301ea 0x12aa3dac55f1346))) (q (q (w 0x239c15386610f1e 0x86c1968ebf06ce 0x1ed43fc8349069a 0x3c0c2f08af507be) (w 0x3f6c4d081471c6a 0x136426a8c491fe2 0x254c3a283a70eb6 0x26e440789bb1b3a)) (q (w 0x64c07a855f1346 0x78469f41478ac2 0x268c2b08193028e 0x4446d141478abe) (w 0x1a8426c84d50ac2 0x51c4aa8cf50d5a 0xd9e3a287f2828f 0x159470a84f71e0d)))) (q (q (q (w 0x11ac4b881930aee 0x12ac35689948957 0x268c35389af08d6 0x26ac2c989a90abe) (w 0x51e0a389b91e66 0x3344255cdd71375 0xb6c02987f9120e 0xd9c43584350876)) (q (w 0x24cc4d785bb03c2 0x42c3a286a7006e 0x2c344d48fef16e2 0x3fc44d989a50b26) (w 0x3d42af89a31372 0x26ec6ce895285b7 0x324c7a486070c12 0x15845b884590272))) (q (q (w 0x3fac7a444d9961a 0x1d6c26c46099b36 0x268c0a382db1356 0x21a216dc9b90abe) (w 0x3f2c15644d99b5a 0x248409a86091c36 0x7840f189531266 0x31244b881cf03b6)) (q (w 0x18263ad855f1346 0x19867488f951e91 0x1e2470f89cf114d 0x12d43228f490926) (w 0x15847868d2708e6 0x13743038cc8896b 0xfa45c78f328f1f 0x4d409d89531342))))))) (q (q (q (q (q (q (w 0x3d2429c8a130302 0x26e47f884b50f1e 0x18842af89a31892 0x30a42b0875b028e) (w 0x39dc3b844b585b6 0x3d5c38b8955072a 0x3c0c293811b1342 0x15843ad855f1346)) (q (w 0x26c43a58b250b62 0x381456947179892 0x254c45389a1181e 0x149409781390276) (w 0x14e46498df30c1e 0x26e438b859f1e92 0x51c304875b0c42 0xb6c59285b10ac2))) (q (q (w 0x1c5e4d484b51376 0x1ed62cf860f1e91 0x229c50380eb0ad5 0x25c47818bc51b62) (w 0xe5402240eb8eb6 0x12c5cd8955114e 0x148c26583f11b3a 0x281c4a98c931be6)) (q (w 0x3ac2cf87b51e92 0x26bc32287430d5a 0x26ec38b8f0d08e6 0x30a459285b1096a) (w 0x25c43ad86090ac2 0x157c4d18c491372 0x1862022c2db028e 0x3ae6eb86211bea)))) (q (q (q (w 0x4542398e15098d 0x14744b880eb000a 0x1ab436140eb8a32 0x12d60398d0a822b) (w 0x2552304c5190a3a 0xe9c7d7433d867a 0x4f40ba89a112aa 0x229c6eb89bb0c32)) (q (w 0x1d0c07581150c12 0x268c4dc89d1135e 0x1144d582db0abe 0x147431085df0b62) (w 0x51c2cf8f490a32 0x3ae02289ab0976 0x73c7148b0302b9 0x38aa08ac95512e2))) (q (q (w 0x1cc439f87710caa 0x3f4408c8ac50aee 0x3854685417592aa 0x159428c851d12e2) (w 0x158c7a484bb0ae2 0xb6c0a380eb0ae2 0x30da075c0451356 0x268c25d86a70456)) (q (w 0x12aa304c9550abe 0x268c4a986091b3a 0x26aa255c4bb0abe 0x12d225dc0450976) (w 0x229c7a4848f0a7a 0x12ec73088db0206 0x24cc2d882db028e 0x33a081c9b90b76))))) (q (q (q (q (w 0x229c533802d1822 0x3a242bb8bf7068e 0x12ac59981cf022a 0x26e402289ab01d6) (w 0x78c49081e11266 0x45616d855f1346 0xb0c5828e1d019d 0x3662067c0950336)) (q (w 0x6840b588a700ee 0x2ccc3108095019e 0x2dc08a81e11266 0xb6c4dc80eb0956) (w 0x268c0f18921039e 0x25602289ab0abe 0x5b415786fd1dd5 0x3ebc4dd80951e9e))) (q (q (w 0x40c4b883a70e8a 0x2ccc13789a1016e 0x1144d580eb0956 0x337c0f089331372) (w 0x78c49081cf05b6 0x256624855f1346 0x25540ab8e111be9 0x1144d584ab012a)) (q (w 0x24840e789b905b6 0x2562af89a303c6 0x254067c8db1e91 0x157c4d181e11266) (w 0x3a4204ac2db028e 0x1bcc29e86ad14e6 0x55c34d8df481d7 0x26a208ac95502ba)))) (q (q (q (w 0x3a742c989bb01d6 0x268408a83a70e8a 0x268c4b88b3719d6 0x6040d489ab0abe) (w 0x26ac2558147019e 0x40c4dc82db008a 0x30bc48d40cf812a 0x3ae2af89a307be)) (q (w 0x2ff407584d91445 0x157c4d18ff11376 0x31244d889ab0ea2 0x26ac255895516ca) (w 0x3f5c5468ff681d7 0xac443487230ef6 0x3d3c5118bc71342 0x1d5c33083df0836))) (q (q (w 0x26c47f889711366 0x1d142af89a31892 0x5b63568ed4822b 0x24d44d085931352) (w 0x1d1408a89bb17fa 0x157c4d180eb068e 0x34b449989ab0956 0x1140818095019e)) (q (w 0x1162af89b9028e 0x2f1c0f087231795 0x391a04ac745074a 0x43c23c40cf8dae) (w 0x40e09c8e9481d7 0xd1208ac22d12a9 0x2a244aa4147868e 0x8b61ad89548343)))))) (q (q (q (q (q (w 0x2552161c37d12a9 0xedc4aa42db86b2 0xd661e18954868b 0x2552088c11112a9) (w 0xd7c4aa435b86ba 0x44e089895486bb 0x255207fc0ff12a9 0x8cc4aa410d821a)) (q (w 0xce619c89548467 0x25521afc34707b9 0xcec4aa435586aa 0xdf61de89548677) (w 0x25521dbc3bf12a9 0x8dc4aa4235846a 0x8e611c8954846f 0x8ea1decab912a9))) (q (q (w 0xd1c11f423b868e 0x9061a38240847f 0x25521dfc34707b1 0x2b144aa43c387a6) (w 0xf66679895487a7 0x25521eecc9b12a9 0x2f9c4aa44799946 0x12d660d89548957)) (q (w 0x255225dcbaf12a9 0x31bc4aa44d9996a 0x186661c89548c13 0x338232acca112a9) (w 0x348c4aa4661868e 0x1bf667e89548d4f 0x255238bc7cf12a9 0x35944aa47b593b2)))) (q (q (q (w 0x1fce6a689548f9f 0x2552407cd6b12a9 0x25d44aa48a79b16 0x248655b895491cf) (w 0x255249acdd512a9 0x396c4aa49759be2 0x26a67298954932b 0x25524e7ce6b12a9)) (q (w 0x3b344aa49d19e2a 0x256e4ad895493b3 0x2552509cef712a9 0x39644aa4a739b7a) (w 0x2ade76f89549513 0x255255ccdb912a9 0x65c4aa420d841a 0x2b167088954832f))) (q (q (w 0x2552581cb2f12a9 0x10f44aa4b059e76 0x210e4218954887b 0x1992586ccbd12a9) (w 0x2cfc4aa4665868e 0x2cce62c8954965f 0x255259bcf6f12a9 0x32c44aa4b3f9df6)) (q (w 0x19a61a3866896e3 0x25521e7c3cf12a9 0x31d44aa4b8f9ef6 0x2bf657e8954975f) (w 0x2552084c10912a9 0xd1c77845038a06 0xe261c48954978b 0x25525f3c3472009))))) (q (q (q (q (w 0x22744aa422b8456 0x2fde6bc8954913b 0x1972607cc3d12a9 0x2c644aa465d868e) (w 0x2e1e5c389549633 0x25525dccbb912a9 0x11ec4aa48c7918e 0x3046717895488f7)) (q (w 0x25521e8c3d112a9 0x11544aa4c1b9f82 0x10de21b895488ab 0x2552617cdb312a9) (w 0x1a6c4aa4c399e2e 0x30f677f89548d37 0x255217bc2f712a9 0x4144aa43c7878e))) (q (q (w 0x31667738954820b 0x25524e6c9cd12a9 0x4644aa4c6f9e7a 0x255669089548233) (w 0x285a470c34711c1 0x4945eb4347868e 0x15447e48b08942f 0x38ec51f4bd7840a)) (q (w 0x112e225876a98eb 0x3aba64dcb17148d 0xdf41ad4ca190d6 0x16940bd437d8676) (w 0x32c65a98db49947 0xf6c70b844305f5 0x1c6460042fb854e 0x291480487ea8887)))) (q (q (q (w 0x167c27b8a089803 0x16ec5498b84996b 0x398481b4a938fa6 0x2fc61258bf09977) (w 0x29a247fc10f11fd 0x2e542fa89911e72 0x279c6288a68997b 0x32f427249e78ac2)) (q (w 0x13962b08aef13ce 0x3a577c5611e01 0x4e42498ab31956 0x40410b856f08b6) (w 0x2bbc27285610d1a 0x2aca272c5610ae2 0x172c2df8013025e 0x2c6c7c44ab389ca))) (q (q (w 0x136a577c56d098e 0x122c2b08aef156a 0x17ec4f38499042e 0x354c2a88ab309ca) (w 0x30fa272c4e51276 0x1784712493b978a 0xb4c23d80a093cf 0x19540fc820106b2)) (q (w 0x1fc23a835d006a 0x1e9a169c23912ea 0x181c3e344758402 0x193223dc7610f12) (w 0x2ace42686891186 0x8b255ac2031589 0x17f428d4aef8e66 0xf240bf81a68a37)))))))) (q (q (q (q (q (q (q (w 0x6ac5da417f8542 0x924090836a8793 0xcbc1e4836a8493 0x87610e8daa8793) (w 0x31466408fbf0c79 0x11b436986a30cb1 0x1cc09c81549957 0xcbc1d281b4997b)) (q (w 0xa1612582849993 0x26ac1428ed513b9 0x24240808e5c99bf 0x305c49281ed02ae) (w 0x1a8451f8d0110d6 0x277433f83a70266 0x1f546ce8961050a 0x242652389ab19be))) (q (q (w 0x24245208c49148d 0x3fb46998c7c9213 0x3386577876e99bf 0xe9c4a087ad1491) (w 0x365a3d6c395074a 0x230c00dc27b0036 0x410c42686890fc2 0x92c24386c70f5a)) (q (w 0x2c5c4ee47ad8d06 0x26ac05787ad19e7 0x3ac451f8c491482 0x3ac479940af948e) (w 0x3cca057ca47015e 0x3c6445242f785ee 0x3ac43a389ab0032 0x28fc6248a4105ee)))) (q (q (q (w 0x19fc64d89dd168a 0x188405789f50ee6 0xd4c3b740af948e 0x388c52380af05ef) (w 0x5e422140af948e 0x5e61f588770e46 0x216443b88cd0885 0x29fc57b8c0a8887)) (q (w 0x92c1f588768f5b 0x2d167588a4695ef 0x302e670873110f5 0x238267ec5651b29) (w 0xdcc1318a3f0da2 0x26ac6248a4118c2 0x2504470ca47168a 0x275c4344c6183f2))) (q (q (w 0x31844fa87d7194a 0x1d2c3d780af147a 0x29045a289ab0496 0x3cca4ebca471892) (w 0x7dc4fa89411b22 0xfec4eb89250402 0x28f42f78b45148e 0x31865238cf3015e)) (q (w 0x33ce5238dd71455 0x342e1a9876f148d 0x31865238a4918c2 0x2fd2690cb65148d) (w 0x14dc5644bf5874e 0x250449285bb0c56 0x73c52381f90402 0x22dc3e981a91e6a))))) (q (q (q (q (w 0x326c4ee8a8f1226 0x28f46908a4b18c2 0x7dc6dd4913815e 0x27d46528ff5124a) (w 0x2a3c48a88711226 0x1f4c64d89dd0496 0x31846908a4b1e6a 0x291c6248a410352)) (q (w 0x2d144d580af147a 0x30dc5154913839e 0x21bc45b862b0a6e 0x92c7fa8eaf06a6) (w 0x73c5238c491482 0x26ac0f689250612 0x27d43ec8dbb168a 0x7944a085bb03de))) (q (q (w 0x2bc51e891312c2 0xcb43788c7498c3 0x249418483d91f6e 0x1f645a289ab03da) (w 0x7944a081ef13ea 0x2bc51e891312c2 0x31d65238c6113ba 0x24244e383df0585)) (q (w 0x4cc63a8a4b0e96 0x290463089dd0eba 0x2bc51e8a471892 0x7b44928309039e) (w 0x36ec4fa8b451356 0x244c4b081e503de 0x261c48488c68587 0x28f40f789f5168a)))) (q (q (q (w 0x2584523875d015e 0x2b7c52549c79226 0x17844898961138e 0x2fc417b42c38586) (w 0x36ec0e78c491482 0xb0c4ee8a470b76 0x2d144d581e51282 0x244c4b081ef13ea)) (q (w 0x342a161c0af147a 0x2bc51e8a470fae 0x244c4b081ef13ea 0x24ac3ae89dc85ef) (w 0x73c5b28a4b0ede 0xbdc0f789f50612 0x291c6248a410d0a 0x25840f6892500d6))) (q (q (w 0x271e5a289ab1226 0x36d256fc19d148d 0x19c39383370912 0x2b7c6bd8b9700c2) (w 0x21a42f68a8d16a6 0x92c1f58ca513ae 0x29045058c9b13ba 0x73c0578a3d1892)) (q (w 0x26ac0f689250612 0x25840f789f5168a 0x2d9452582f71226 0x291c1618a49138e) (w 0x1d1c55985468587 0x33cc71d8a3f0c82 0x31245208a4b0f06 0x27745a289ab148e)))))) (q (q (q (q (q (w 0x7c01d42f79936 0xee197834f1b2e 0x233401d893b147d 0x216459e88bf0fc2) (w 0x92c17b8bb710aa 0x31245208c9b13ba 0xbde5a289ab148e 0x2d4c5da83e110a1)) (q (w 0x410c3658847151a 0x27743a9824b090e 0x31245208a3f1936 0x29241d389ab148e) (w 0x30fa19bcb4505ee 0xbdc524890906a6 0x2d1419b80af147a 0x2d1479942f7948e))) (q (q (w 0xd4e52382f7066f 0x28fa19bc337148d 0x1dcc4ee86a105ca 0x282c52187d3162e) (w 0x2bc51e8c491482 0xcdc1618b451356 0xd4c4fa8b651496 0xf7c7f642e5948e)) (q (w 0x2d94161898711c2 0xb945248b1713ba 0xb96523835313ea 0xcde125844306e5) (w 0x6841e2833b1331 0x20bc54683728343 0x1ac224827d07be 0xca46d789250772)))) (q (q (q (w 0x92c342898705fa 0x29246048a4a8773 0x6841dc8b7b17c6 0x7a44ee89610496) (w 0x29044c38ac91742 0x26ac0578a3d1892 0xd4c4fa82c3168a 0x6861728941148e)) (q (w 0x5720f4c33d17fd 0x2c7457d42c3822e 0x7d60fa8c0e85cb 0x27aa1a9c10b1d1d) (w 0x27021dcc9370766 0x110e74f89831c2a 0x17421a3c6a3068d 0x110c224c4f70a7a))) (q (q (w 0xd9a244ce9f0ac6 0xd1a2a3c3b30b76 0x145c2e843478912 0x1aac57184c909f2) (w 0x38542b1873b08e2 0xd1c2218e9f1306 0xd1c2248994868f 0xd1e74f85630886)) (q (w 0x2ba2221c6931875 0x25a42a381d50bd6 0x112652a894b14f2 0x1334262807308b9) (w 0x1324043865c8913 0x260c22e8a2108c2 0x395c23883dd1d3e 0x652262c6a3068e))))) (q (q (q (q (w 0xcbc12581250ff6 0x2a4c53d8ec313d2 0x77c4b482090bd6 0x252c1d98a55125a) (w 0x13e63ec809483bf 0x102c0e68a0107be 0x3d44db815b03be 0x37344a58a6914aa)) (q (w 0x7320efca790342 0x1f6404a844907be 0x29e40ef82d91402 0x6844148a551296) (w 0x124c02c805b00aa 0x13242cf85a50b8a 0x1314039800f0886 0x3a3c07a835307ba))) (q (q (w 0x391427b852b0b62 0x122429e85550aa2 0x3a7c1a38e570d46 0x3d1a04ac98308e2) (w 0x2a0a0e6c00f0a7a 0x17420e6c1cd0a92 0x317a0efc5650ac6 0x98469e405980b2)) (q (w 0x12ea1a3c3391086 0x1e0c20c43539fe6 0x110e81e90348833 0x35b2224c1f30c69) (w 0x20fa238cab70126 0x26da1fac7eb07ea 0x4e46494489962a 0x16967f289b6898b)))) (q (q (q (w 0x18da0bac11102e9 0x7c431d45d183e2 0x17462e88f630a82 0x17b61f481251991) (w 0x5d40fd89331ff6 0x157c4d18ff1039e 0x26c424489ab0ea2 0x17444a989b71892)) (q (w 0xfc401f41758c6e 0x74c2d2803f91e2 0x173c4dc89331a5a 0x17444a981750b9a) (w 0x26dc2af89a31fe2 0x3bba0bac4891356 0x1d5c0b38ba90de6 0x5d44d6804512e2))) (q (q (w 0x1a841b14167936e 0x174661b876b0b4b 0x26dc02289ab0eba 0x1a4e0ba89ad0912) (w 0x2ab407c822707e9 0x1d1c4348fdb177e 0x288c08f812701e2 0xe94664832f135e)) (q (w 0x246c2e88f33178a 0x26ec5fe86931342 0x3fc44d981e102ce 0x1d442af89a3134a) (w 0x31244d884891356 0x26dc0ba89ad008a 0x30dc398838e81e3 0x176c71f836302cf))))))) (q (q (q (q (w 0x26b402280f11266 0x26dc24489ab02ea 0x5d63ab8ba881e3 0x3bbc28c85230e09) (w 0x3c435086d11c7e 0x2be41b143f5936e 0x26dc24489ab07ea 0x21842bd8eb487eb)) (q (w 0x38cc48a890d10ba 0x3fc44dd891b0eee 0x178424489ab0ea2 0x26c4320874301e2) (w 0x26dc2af89a31892 0x268419783f51372 0x26dc58b8f3316ca 0x34547d24693935e))) (q (q (w 0x2eac48a825110ba 0x1d141d3832f1b6e 0x2c5c79989a11236 0x26947f889bb0eee) (w 0x157c4d18c491362 0x178424489ab136e 0x191c1fa89b901e2 0x31542bb44898d26)) (q (w 0x17dc4a98f63207a 0x1a4c24486050c02 0x1144d689b901e2 0x13ba022c9b707ea) (w 0x3c66b988d70a22 0x337a1facc491c11 0x2ec02e448983de 0x177474c83c08177)))) (q (q (q (w 0x3d121e0c5490dae 0x2822277ca091892 0x300441f45118bea 0x28222afc36101d2) (w 0x17762e68dd119f2 0x10aa302c1f11b41 0x129c1ca842b8b9a 0x129c1ab8a468d27)) (q (w 0x18144b443578b9a 0x13fc54e46ab8ca2 0x73c6fc8f5111b6 0x1a2c0da80f51296) (w 0x104197874719fe 0x6a452f85cd0eaa 0x3a9a27fc12507d2 0x4641e98df91bb2))) (q (q (w 0x129c35584ff0222 0xd5c32885cd0d26 0xd5e33686511402 0xd5c2538363015d) (w 0x129c15a8b78815f 0x2a8c2f68b0e856b 0x173402080af0da2 0x18144b4866d1402)) (q (w 0x36840fd894b039e 0x15e447a85dd1662 0xf1a1abc4a716f2 0xf4c7498577141a) (w 0x27fcc3d0222 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421969742839352174943318742096617521856516),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,2576153253188748146221171624812585),(13,59156649663194098976360092661241380869),(17,515044718053547161499015979150),(23,14429757573),(24,544759511011577729990475792517),(28,4685909879624235917343),(29,7261984144513478249273217291558953),(30,8781695141205171814550),(31,316951038063907982183596556319),(32,16979599447),(34,1376296),(35,128450951049373550557331463),(40,927845989125062799),(41,51177428023221085793878941840464576518),(44,9076694405056833142919),(54,11363649242107862032389),(61,936859236700397701),(72,24483625863555102978187268),(74,1876169),(75,7563957791726800871560),(81,515044717463179285298995593348),(87,9335079445721493610551),(89,4422080338314117699579800034803847),(90,62871669679760696973426833),(93,62569216823395208158838919),(98,131402243891334),(99,103669226418631032005124134),(102,139104932896993),(103,139103322087612),(110,419247151880939454853230208444748456411142),(111,262460819745340580137078677510),(114,76472749431397802812129414),(115,8523427206779433664659),(116,1491011),(117,15101173893),(119,314474552489409746191140593681),(120,285858029665083915074058001847105062935877063497072684),(125,1427408316784381687730337842280312315817721877),(127,10000425012),(129,127008023060615),(130,103365100068916),(131,720662262109577349),(132,783716505988866100),(134,10000310324),(136,1220660),(137,86321663090740),(138,95119098552372),(139,10537312308),(140,14765039668),(158,100615985537171),(161,4564012633351515192303627992703111),(162,999917328669073543),(163,837769598262722613),(179,139104932667549),(182,16711753911),(184,8080498149338322731155),(185,968376734893375635),(186,9408979025201693687970),(188,316951037510582242057031966758),(190,1013423726283423879),(191,477897147109524877472645136524),(193,762601591827481013987880181787),(196,7708078258839841491549495354630173),(199,386578382959305066761281567924922548912145),(200,837758051981418645),(201,14094540948),(202,11363757332347545362452),(203,123158255706164),(204,139102650998985),(206,2039913),(208,1753174),(209,8080394567646874599564),(210,1148557007093506231),(215,8458022326779099100543935393898502),(218,2596440602764017399259205999001622),(220,62870636590030026458628232),(227,15101288644),(228,1143985230362370113),(230,1044954973807870087),(236,711654512695975969),(239,14161658060),(243,549700692145365843257385468049),(244,5866771763054439981108),(245,108202661339699891323461673),(250,1013416029903380532),(255,1013416031312691357),(261,8265145769249180598430),(262,136904768258100),(263,16980336836),(264,14093884498193632993367),(267,1335399),(268,139103590490275),(270,89464532510094128935411720),(277,1112514465776336948),(278,97867541938228),(280,139103590686889),(281,92919806599220),(282,125905424130100),(283,125905692565556),(284,125905155432500),(285,774711505958502453),(286,1026915284316102788),(287,1026913085091250229),(288,1026915284114505781),(292,93696104699460626541699079),(297,8377402724799867251619418779992086),(305,93997782959210404992327709),(306,136902083084342),(308,819750800968704134),(309,1035927981531660455),(310,1035923583082487942),(311,1035927981128999046),(312,1035927981531652230),(314,71947061712476749553207377256276992041),(319,2109551357672841624852033526038545),(320,1802387),(322,314474552710815711071929016361),(333,38388006918185803495940137),(334,1769972931565568044),(337,9408979023550479835298),(338,1573027),(340,118210252169382),(341,1335348),(342,609136020496080754006671147156),(343,102266259734690),(346,1139547054898077769),(348,266401423530833523479219857332663364526229285178392622),(349,126035239624308495621701677),(350,15089914069593136472110),(351,69288544868722721246115820953237954577),(352,17047003262),(353,87971467427892),(354,8376927352196233098610075601387524),(361,8449514115396881391668),(364,110513871986854),(365,103366039601204),(366,1139516820879065247),(367,108203214755541699262930991),(369,945824880326294207709663911983),(370,74357424277872794943283362),(374,9408965512751396298927),(379,117653516066869),(381,42374254122180900571708623038769758350),(386,139101174472756),(390,32038895664264827462058000),(393,869296994543485073),(399,115457138711701986202050622),(401,102266460979345),(409,116011228913830),(410,316950433342644675346402902038),(411,2596462899286689726929556604362793),(412,12282388532),(413,12550823988),(414,12013690932),(417,8301967182756440096913),(418,106115557187636),(419,40878426302497288868861098451729965108),(420,1387141674136010772),(421,71946818293846412130159858474379812902),(423,11363649242107862130708),(425,626468995061985794956127911988),(426,103915862663220),(427,1139547051005648951),(428,106115557072948),(429,846774597487591476),(430,103365100077108),(431,9298010295745312423989),(433,1139536063473451095),(434,1396149973036613654),(435,126035239624308496091488276),(438,93696104915636158239940630),(441,11437445230550093045801),(442,104465886920854),(446,842263300809064500),(449,1144050657679908961),(450,130870721258093759498174490),(452,12617924660),(454,68009715035039967707537544),(455,16980263069),(456,16980304029),(457,1144019320927789214),(462,1139541561568633005),(464,114852675792886372512522269),(474,9408879935014238273736),(475,139100906020916),(476,9297978754047796494389),(477,76473782525626025237815458),(478,138002199257140),(479,9298023808194401632309),(480,631425893818114600570394525853),(481,139100905775156),(482,106115556941876),(483,7785390790849267400756),(484,93696104699462275607814171),(486,125909182554260),(487,77075441242078467832651828),(488,9335083923479846879284),(489,14765670452),(491,1148531715977003167),(492,140200014766132),(494,14094467124),(506,1121520016971981000),(508,93696437024583479422476329),(512,869299742987010207),(513,1148524020670759074),(517,106113543618696),(519,140201625657503),(520,860288145685758111),(522,76471679385118692879810695),(523,9408965512753544028359),(524,9408979009256694407330),(526,7084369465202650300469),(528,5152281742740121736583994464714894),(529,127007083225174),(533,1139536065151434940),(534,9408979002109734609058),(535,864796144030818462),(539,16912449588),(540,96718788507646093580116000),(542,110513871986740),(545,8043721781722605985924),(546,110511657312391),(548,8302034753246813479057),(549,9335174025162899816648),(552,9076622340863509913639),(553,31133566376633007601950749),(554,968374536339898420),(555,127008023060627),(556,1108007568553951367),(557,887298196832829572),(558,896305396087570564),(559,950348591616016516),(560,124804368744580),(563,255046176163273525740431646761),(564,1139538263033618577),(567,1013427577661497477),(568,5172527005074839474195088094044212),(570,1148524018724380724),(572,14430011444),(573,140203706245335),(575,1026932878649892996),(579,3984960646211910934569),(580,139101174251679),(588,122060220784775),(589,609136323133350497794323972231),(590,1040449725516660871),(591,127008492937414),(592,609136020496080757307890385030),(593,1035945575462789254),(594,1035945575865442438),(597,97868145918004),(601,1121476580557750326),(602,76169411045731338307141684),(603,314474552821352054828417933341),(605,1139514621251829812),(608,136905774383158),(609,138555176222816),(610,1108003719927685255),(615,1513259508011958288),(616,2596462901704984106054075324022820),(617,1139531664957227170),(619,923326993851793540),(620,9408663730892552978484),(621,932334193106534532),(623,9408974512256620175567),(624,986377388634980484),(625,123709823770784),(626,15101255881),(628,8744747577974843482260),(629,316950433490394291414177030221),(631,119860593524838),(636,37782510824075525559132180),(639,990897483420024884),(640,1135037413527888044),(641,9408956496205822722100),(646,2150170653798176453410861072367660),(647,215421213909605466986906886161),(648,9150598493086072553676),(650,128452427041132916653998094),(653,1148541614467702944),(656,126457260597391),(659,122060220809399),(664,118211661512887),(668,9298167939327006572692),(669,8560302679977648242821),(671,7637857377803532640389),(675,126035239624311244400599060),(678,8302025713058183258245),(687,3300654586387551407578436753094382396029157380),(692,1108007568553533587),(693,9076816019291618295955),(698,1139547610292166804),(708,9408960997608574828742),(709,122060220711062),(712,1148536115969646727),(717,968377283910877236),(718,129661795582611912733114394),(720,9298167931629485654164),(721,127008962699471),(722,9335174025710776156247),(726,14698111124),(729,2576175538225075449395465035399212),(731,38388006945207401125904416),(736,139103322226907),(744,1139547611432550487),(750,1148557009845231834),(754,9298167939327006965956),(758,2596440609413220065085009860747293),(770,16980385951),(772,97867273379892),(777,1040449725517078711),(778,1144037465621446861),(780,7121298985452267774004),(782,1071984270166769830),(785,255046176679795866753950859272),(786,139104999710877),(788,1035951066443341897),(802,15436906723),(806,107598678045244540498288645),(807,9408884439711967797410),(808,16980582625),(810,124805576818740),(814,75264081897717704300724277),(816,1135011021691519029),(818,864795044049289269),(819,130306893521044),(820,53199082504204645391433781),(822,16980385985),(824,1076477972511776935),(827,549711874340248885204465402004),(828,1035946125218472070),(829,13208364209366676987945),(836,93393320049403090404974596),(837,2596440602763943589762162969780246),(838,14765596805),(840,1108003719927357575),(842,15638257736),(845,9195003956),(846,140203236565158),(851,139102315061300),(857,7748648030109607269857580032450582),(858,702640713217089569),(861,35667259745789626152296489),(862,1148544913740849353),(863,10738704534),(864,87970997739655),(865,1044949476249747589),(866,14429716627),(870,118211393142943),(871,89464237222577361335427080),(878,1044962121036144776),(879,136350113390724),(880,1135037413527748780),(884,12617777204),(885,1648386740299874350),(888,2596398522474198902183388778930205),(892,1148544913673674942),(894,990880987457028148),(895,1144045712428351662),(896,8412706204992325353604),(897,11437661434119002185778),(904,9076870068535266394247),(906,250090184470570409514183761951),(907,7896012694752540540980),(909,14093889002891698135102),(910,14093889002891697963059),(917,96718788228421267012968465),(940,93092785694959711948185629),(950,123709487816756),(960,1139536613229469865),(967,9408947489558740263112),(969,314474552120375782775898505247),(972,14020102025498287898684),(974,34714232180086052610982115290339210779670706880544),(975,626473221542612510257459929129),(979,1148524018724503604),(981,1139548160517439645),(982,2596440602763943589763812707000349),(985,1040455772629704887),(986,8412517030714137452596),(989,14093889002892771967038),(990,4685968444011913281567),(993,77078097816453000413569202),(998,1139516820879065233),(999,968378385771446324),(1005,1607818055877165076),(1006,96718788228411921164140573),(1007,1032480683002375749970774368297),(1008,3481897),(1009,1062972121566273712),(1010,1787965337157812228),(1011,15237542063728671211558),(1012,1751958533056086060),(1013,1823994134176776196),(1014,3318039),(1015,89464347903048400192700433),(1016,8043685748527271575685),(1017,1139516820878950452),(1018,1148544913002610895),(1019,3514653),(1020,3547445),(1022,1022575346974888866813080494109),(1023,1108003718115508390),(1024,1148557009711014095),(1025,10738647187),(1026,3547409),(1027,3456759802611396243640586916833859183545827332),(1028,12953297046),(1029,1031438677635891369),(1030,10738622600),(1031,140204712501300),(1032,3318043),(1034,3416349),(1036,139647976980532),(1037,3547421),(1038,3383583),(1040,3514655),(1041,3547423),(1042,10738532485),(1043,8117472705028484751508),(1045,89767428043307229095829545),(1046,140203236532443),(1049,3449129),(1050,631425288912419899384035377314),(1051,3547433),(1052,126035017979635242799349786),(1053,1139521217516265629),(1054,1783483730447679532),(1055,1819512527466643500),(1056,1842030525603495980),(1060,7674624745370176069774),(1061,9371954918371362455710),(1064,886396201694690895436865437737),(1065,127007486189744),(1067,3137847),(1070,3547447),(1071,14942340130748496445506),(1073,257522057164172480027539349524),(1074,515044718533180521813973803150),(1075,123709823656081),(1080,3547457),(1081,76170886951906917381406919),(1082,123708011249797),(1083,2596462902913688551228468728619046),(1084,3318085),(1085,1049454175321366676),(1086,936859236700815505),(1088,3449161),(1089,11363649245956354228265),(1091,96718788372538105295929375),(1092,1044949476249731217),(1093,14610298737421724516418),(1094,3252569),(1095,257522055762161382530610438152),(1096,3318105),(1098,140204712624301),(1099,3383639),(1101,1116968033194614833),(1102,13154877492),(1103,3514711),(1104,97021019962561846709772319),(1106,38387195256937462955900969),(1107,125357748543540),(1108,1148555359906750654),(1109,1026900988382969956),(1111,900800198816596040),(1112,864771401797632064),(1113,21270224038767098501290703002733379606),(1115,3514721),(1116,1134987379439861884),(1119,3416421),(1120,3449189),(1121,3481957),(1123,1107986124520022068),(1125,3449191),(1126,3481959),(1129,4095636594410358423596),(1130,1143994578694602878),(1131,32947139744644019507281964),(1132,963850593599782998),(1133,14698127508),(1134,819735405523927094),(1137,1035908187637710950),(1138,14429610120),(1139,110512194084916),(1140,1008886589873487968),(1141,124826092412252981700476978),(1142,140202833797267),(1143,15101296785),(1144,14093884498192089227295),(1145,115457138711697587953852447),(1146,16980336840),(1147,14429905059),(1148,38388006850631808145678353),(1149,63475357754257671850197139),(1151,15369732229),(1152,8117391640234386587780),(1157,1148557008301211796),(1163,14647106643980540108804),(1164,1044961022799651021),(1168,115462210887732),(1173,21270224056100978138143382098443239432),(1176,127008694149255),(1178,801736402056486964),(1182,26296534901074886576562205),(1190,135254360244371),(1192,711649014467035166),(1194,120960373202996),(1197,8412620619003259420724),(1198,703187724824897537175839735820),(1199,7379517371482253041727),(1205,1135030266232430748),(1207,118209782218888),(1209,21103604058730494755186195042805252104),(1210,110511657099316),(1211,7221300425026880611667086758289449),(1212,77078319204407881946759340),(1213,1040457422635385037),(1214,140204712960188),(1215,1134992872366907445),(1216,1148541614803345601),(1218,1148545462221480112),(1220,139102985756733),(1222,1035942826683719814),(1223,126038633730647414276530217),(1225,140202431144134),(1229,1148557008704118946),(1230,15101100189),(1231,4665501443022380666878840074731654),(1235,419250309122047034703644909542538930888724),(1236,887312490618208308),(1242,14130782456952109105200),(1246,1044949475578585250),(1247,14765711517),(1249,9408807866424211587205),(1250,1139536612759576738),(1252,123709488029855),(1253,6287839163020111044943508718927876),(1254,1139516820476411956),(1255,118207835955252),(1256,139103322169396),(1257,9408807857625500999837),(1260,11946721332),(1267,15100682335),(1271,129757943029936),(1272,126034354072493372836585513),(1279,11363757363134139375652),(1283,8043748802220925706402),(1284,136354073264332),(1286,887309742778802308),(1288,136351724003460),(1289,84672462872628),(1290,11437373174605322534943),(1291,2596457949943756864198574967357471),(1292,316950432715576977328081018912),(1293,9150634525732254580777),(1294,1071984270032773325),(1296,136349240836228),(1297,96718788372538105765789725),(1298,139102986592444),(1299,125909316911319),(1300,140204712886445),(1305,69520835587228885514117270),(1306,2150098845719447346883892655210500),(1314,2150098843603716459575852614696964),(1321,126035017979635242799374362),(1326,14905541226988472623148),(1331,14765072517),(1336,1148544913673478303),(1337,118210989957172),(1339,125908846616709),(1343,96718788228420168440864797),(1344,140202430685341),(1346,115457138711705835902058558),(1347,115457138711705833821364255),(1348,14765711412),(1349,1148536116574019782),(1350,3383607),(1351,14093884498192760234015),(1352,3416445),(1353,314474552489441279634735104029),(1354,136904834859108),(1355,1071984270166614182),(1356,140203706269907),(1357,11437553330685045284895),(1359,140202833682591),(1360,16846127252),(1361,139104060407956),(1362,11437373172956055117855),(1363,140204713017564),(1364,1148539965200285846),(1365,140202162667679),(1366,3383679),(1367,999917328803684502),(1368,2596462903820604222816333502840863),(1370,123704789999668),(1371,77075551877505264414498868),(1372,8117513257766230212660),(1373,4422035766125953499335997233741966),(1374,139104798736604),(1375,123705729663112),(1376,108203214782563847118823494),(1377,140204712886460),(1378,87970662096948),(1379,314474553190408538990240464925),(1380,16711688264),(1381,274854729019115366590001463342),(1382,675614717339238430),(1383,1013430877136019657),(1384,9408708759741464232078),(1385,314474552489432272435614580767),(1386,139103322169477),(1387,64987179143083960426365063),(1388,12654930360857547841574),(1389,8523251546600273862791),(1390,945824647734861876),(1392,96718788228421267818274845),(1394,13490110597),(1395,160950945671151468505186172948),(1397,1040449725517078678),(1398,1108009217821393055),(1399,135800693096500),(1400,140204713017532),(1401,115457138711704185023766583),(1402,21270224085808818997929907575645798420),(1403,2596462902913688551228468929945641),(1404,2040009),(1406,135802303709236),(1407,1148539963052490914),(1408,123708817088660),(1409,16979828788),(1410,109962505379892),(1411,106115489980583),(1412,123709823721632),(1413,11363464595622852853780),(1414,1107986125392363572),(1415,16644218932),(1416,124826313813698317728014367),(1417,262470492037476332793191841836),(1418,2040023),(1419,2039991),(1420,12617670708),(1421,122060220211335),(1422,106115624304809),(1423,7933005284632488460420),(1424,1107986125593690175),(1425,140200685994143),(1426,14765711508),(1427,1148522370866495638),(1428,119860794826885),(1429,104465886945415),(1430,9408969986661927780404),(1431,139100503121972),(1432,139654620700759),(1433,77077322904563872234111028),(1434,139102315061396),(1435,9372053975568166846516),(1436,1044947826982305928),(1437,860288146155643045),(1438,3416373),(1439,77078356052853981348880436),(1440,1148522920622260386),(1441,9408663734191759048854),(1443,88517128732700),(1444,86441664369572614550798343),(1445,139103321948308),(1446,123705595445384),(1447,123707340349576),(1448,123709488152735),(1449,3383655),(1450,2535563671855190644012429787316228),(1451,138003139313814),(1452,116010759012502),(1453,14765670557),(1454,9335052421375286984858),(1455,57429880105953286979477646),(1456,2596398512802681696328759917281321),(1457,139103322226893),(1458,2089209),(1459,140202833739935),(1460,123709756276891),(1461,9298230997419579539653),(1462,8560302670631664877704),(1463,5172559208745083154613084496306308),(1464,77078356052822095310258228),(1465,136352864411735),(1466,10738704520),(1467,139103322128532),(1468,136354475868247),(1470,11474451310337933672480),(1471,316950433490362739825284775965),(1472,1040449725382860936),(1473,2596457951153752716569418014162964),(1474,14020097521897922011165),(1475,8449478085502699847732),(1476,112713432014996),(1477,905310946343420049),(1478,110513871831185),(1479,58035486799474759088373812),(1480,2150190453584401461496005454520324),(1481,2576175539735826751410799137669158),(1482,1040455223679312073),(1483,11437553318590417354790),(1484,316951035850177090650282180640),(1485,314474553190408538990710325280),(1486,1337602078234935316),(1487,87971467427973),(1489,135254830145734),(1490,123708817088672),(1491,127557107785864),(1492,9408979023552426246306),(1493,316951037953259041289128001574),(1494,11437553330685045162015),(1495,869295344269393972),(1496,314474553264218049226603929629),(1497,11363716799950899028004),(1499,11437553318590417379366),(1500,9076662876008936013876),(1501,9224480046622017282231),(1502,89464348029142593159110694),(1503,2596435660675377504125681800609821),(1504,38388006895662307465281567),(1505,869295344269394077),(1507,37783433390982034291671069),(1508,316950431387276289435437924384),(1509,2596435651003860257737006890876948),(1510,1108012517295775942),(1511,130857454665901),(1512,7748434234164989026331),(1513,11437373174605322436639),(1514,140203236450511),(1515,1013420430366089352),(1516,9298230997419579277484),(1517,70126220901799928511668391),(1518,127005875388551),(1519,869298643609600052),(1520,1126021967331451037),(1521,1148524019664044189),(1522,1139538264443338916),(1523,7084410015748688412725),(1524,126035239624308496091488292),(1525,1071986468787331217),(1526,1148557009711120574),(1527,14093623317),(1528,2576175535806817837663254319800352),(1529,89464237222577360865640456),(1530,2596457949942945193948532865024032),(1531,801709457511260212),(1532,316950432973831394360215969809),(1533,129359785628248726321930260),(1537,123155302629472),(1538,110511657296005),(1539,8080520668986331078804),(1541,9187591065921844838452),(1542,135254830145686),(1544,1044961022799355956),(1545,389300641935207681905832873525591345864708),(1546,110512261300372),(1547,96718788372538105631416337),(1548,7084252354570109820981),(1549,15101288500),(1550,287228385538451353318900097044),(1551,1445689568937689110),(1552,316932297389270077608584019990),(1553,14429691997),(1554,8302025743298712887456),(1555,1013430326641557663),(1556,14430011540),(1557,115758484614792717451845673),(1558,1144014365272825887),(1559,137999716352052),(1560,5152341173534926836467689682354326),(1561,130857454641328),(1562,113260906135695),(1563,16712122569),(1564,116009483796532),(1566,12282265652),(1567,16712122597),(1568,316951038063953011582129438749),(1569,106115624198304),(1570,7674633752569565028488),(1571,2150128559605231334346751075393563),(1572,2040039),(1573,1144019871287582878),(1574,123709756276895),(1575,107901352330105554903859260),(1576,9335169517714109235360),(1577,3166850113202627131669033295454382120826470417),(1579,9150584977888808198276),(1580,83022322901044),(1581,66498041319243261653786772),(1582,869298094457766048),(1585,1107994922022486151),(1586,314470321470415540720478142508),(1587,905311496569012357),(1588,1044958822098567304),(1589,139102986444973),(1590,103367511454560235886788630),(1591,123708817088564),(1592,140202833731744),(1593,21103725755664602793293956060455157782),(1595,123709756727456),(1596,139104999022653),(1597,1121524412534521910),(1598,869298093048463519),(1599,123709957988512),(1600,123709488226464),(1601,389300641935232441916208542080267184160785),(1602,139103322202327),(1603,10738647173),(1604,1108005919286091926),(1605,1062963875161890992),(1606,1040437629077045423),(1607,7121289989798019465361),(1608,114852675792889672121196597),(1609,1108003719927685270),(1610,76170591758966838179102871),(1611,2596457949942945193948532864974870),(1612,1072091741169988442425332670500),(1614,1144041864137384101),(1615,140204511650014),(1616,125733008169389994585333777),(1617,995397782834741403),(1618,792320315454780923692930375697),(1619,8781663611061588770958),(1620,127558852305022),(1621,125909249663177),(1622,1031448572636569773),(1623,8264852992934283845665),(1624,124825428261902436262141993),(1625,7932829615108083712054),(1626,1117015317967151310),(1627,314474553190408551085539557407),(1628,1135012671898640540),(1629,9150575962989415014534),(1630,968384431541878919),(1631,108203214782563847118823462),(1632,945824880326294207709865238575),(1633,963870386419851397),(1634,8781690632659889864870),(1635,138003609215111),(1636,2596440602764017376740107142537238),(1637,13208332683068834390054),(1638,8301827554674377588872),(1639,66497856797758229383905413),(1640,114852638899398225093468220),(1641,1148544911525945506),(1642,123709957873809),(1643,2576175539736011317931827882352669),(1644,8486484173537817460935),(1645,1139516820879065248),(1646,123709822853153),(1648,136900204724276),(1649,1116963634611494999),(1650,14093983877),(1651,16577200261),(1652,93091014645392451370721300),(1653,100616052662420),(1654,115457138711705835902189630),(1655,114852675792886372714111036),(1656,9298059818841827450941),(1658,16712007895),(1659,123709958095055),(1660,140202833838287),(1661,123705931047060),(1662,1026930676136566916),(1663,287228385649131817761157406740),(1664,1032480683002389265717458804777),(1665,139104060145821),(1666,9224385467181551575197),(1667,628947897159989211547749826710),(1668,11843278096073809510436),(1670,9408884439714182652111),(1671,1148557009710989502),(1672,65804493423953156612541914218265690156),(1673,7932901679850289528979),(1675,1148554259388358860),(1676,869298094659117216),(1677,609136020754357694537387278470),(1678,2393557084698662332589892580884502),(1679,7674777890300112208007),(1682,114856106887287382635020348),(1683,1148536116574019785),(1684,7416370328338242347144),(1685,139102315454665),(1687,1117015317564457119),(1688,9335169512215611367583),(1690,131406069620886),(1691,62871559003799854209179781),(1692,9408708775685859311775),(1693,140203236565127),(1696,7708107969703015867665382482886701),(1697,1044949476249239685),(1698,1117014218254172317),(1699,9150553446643297149060),(1700,7748672788608087753610719203393583),(1701,37480722203628425615786028),(1703,11363757328498919055401),(1704,2596440609413220087604108717195295),(1705,136354543149262),(1706,13758783636),(1707,1148545463832150192),(1708,107598678076773038438522948),(1709,108312969494662),(1710,96718788498638895130607647),(1711,107599010100150317097787465),(1712,968374535534575763),(1713,1148555359436914878),(1715,945862056861395289302713155678),(1716,7932955736241568268447),(1719,314474553190408538990575878175),(1720,14905446623357811671084),(1721,269902968788186869195566759980),(1722,792320315454780923693266034717),(1723,1148524020133937302),(1726,968389382095954055),(1727,1148554258851373191),(1728,97021019962581091720347710),(1729,49186425787276915460773513362661474312),(1730,1148544912062988454),(1731,129660762420795607546511374),(1732,124826313813702166018711574),(1734,9408947485158948569250),(1735,31133566412661804285370376),(1736,4685909879623765975069),(1737,136354073288905),(1738,1026936177184374916),(1739,13134545706772720951337),(1742,4686035998006323879967),(1743,9335083936125573103778),(1744,16980385952),(1745,8412697197792869286036),(1746,2941239),(1747,1459226207484157956),(1748,2109531549725444853037173026586632),(1751,106115355779234),(1754,108202698242201285109932073),(1755,14093884498192558989367),(1759,8560226111637156855941),(1760,9076766473647598149791),(1761,2596403464562838815329111993745430),(1762,106115490046111),(1763,123709823721629),(1764,113263187828869),(1765,115457138711705835902189662),(1766,136354877857879),(1767,1148555360443285679),(1768,17114833101),(1769,140202632143007),(1772,1067478469435760772),(1773,11437445232199360462895),(1774,127556302217379),(1775,108203214755541699263078479),(1776,7674638256168252850309),(1777,16577495187),(1778,9408947490108965724358),(1779,15101173920),(1780,905331838540906661),(1781,871548476862227120909902413841),(1782,4219246330294658346999938901147780),(1783,549707643026093256057979797638),(1787,9335178504569244393604),(1788,139103322013844),(1789,139105000005852),(1790,118209782218900),(1791,114856107175521057925709940),(1792,1035941177416278153),(1793,130870499888153826834022420),(1795,1107986125593673863),(1797,255046176679795871702692831273),(1798,70126184003803228830482565),(1799,136348099903575),(1801,118210789040294),(1802,950370033166598281),(1804,74357424376962982666748038),(1805,9187514494832574906515),(1807,140202431144086),(1808,10671497351),(1809,2040037),(1810,15101313169),(1811,108202919607636519910301769),(1812,10738630791),(1814,62870636653085369849487496),(1816,129757876101284),(1817,115457138711705834291388478),(1818,135254360244374),(1819,9408695262138332397718),(1820,104465886789671),(1821,17114800357),(1822,140204712665245),(1824,14765711556),(1825,106115624304815),(1828,118210789040263),(1829,123709957939360),(1830,139103322169492),(1831,14765670533),(1832,285858029665093445140570692476059773077381537992261676),(1834,123709823754400),(1835,14094508165),(1839,140202632265903),(1841,127008023134343),(1842,1108012517094449353),(1843,1040455223410811063),(1844,17114521759),(1846,1013431976714690720),(1847,1008911878305341565),(1848,140202833731774),(1849,67103426737414140121596054),(1850,1148541614803312848),(1852,14610298723676822274079),(1853,118210453299348),(1854,123709823836367),(1855,1008924524165496928),(1856,118209782268051),(1857,96718788228420167501340689),(1858,1135017065582436439),(1859,4706088549684563984937588671193284),(1861,136349979156614),(1862,1144037465621373086),(1864,140201625632927),(1865,14765301893),(1867,8560158541147924627616),(1868,9408965512754483560623),(1869,139101711081605),(1870,314474553190408538990576066592),(1872,140202162643145),(1873,9408852908469007302810),(1874,140201759989950),(1876,140204712927451),(1877,1071983719337238694),(1878,123709957996737),(1880,2039977),(1881,1108007568822427798),(1883,10067443845),(1884,14899929271),(1885,1108009218089869462),(1886,140203236507859),(1888,140204712960220),(1889,1148524020133838998),(1890,67),(1891,140202833797270),(1892,8449613206687204286623),(1893,17046683745),(1895,13221675141),(1896,118209782030471),(1897,140204712845519),(1898,16712007863),(1899,139647976980508),(1900,136902620020800),(1901,16711983319),(1902,96718788498638895332106272),(1904,1013431975908999325),(1905,1040435979809603750),(1906,1013431975908974737),(1908,314474552821352054828417941533),(1910,2596452998182788052430182181765142),(1913,139103322054813),(1914,711647912471830561),(1916,15975411826677053300774),(1918,9335178522162974015650),(1920,123709152665801),(1922,9408839394919600980130),(1924,9298167939327006572677),(1925,9187478466033005797508),(1927,1013406682913554568),(1928,118209782218887),(1929,140204712763580),(1933,140204712976574),(1934,14905469169393964777511),(1935,419247152002633912475140212972383449022470),(1936,123708011692208),(1937,140202833797265),(1938,123708548587677),(1939,262463237744553761983627837444),(1940,69822882403525879189782660),(1941,255046176679795867854066466838),(1942,1396163716931960851),(1943,140204511649982),(1944,123708011348104),(1945,16711483444),(1946,1144031963700273247),(1947,136353804632183),(1948,1121518367771648162),(1951,10921269719486788083750),(1952,515044718053547153251739172996),(1953,14905446628856175190060),(1954,1035947774888738918),(1957,118210453299336),(1958,107598678076772488547999780),(1960,15100780691),(1961,105016045478050),(1962,14352044306644888551455),(1964,113810326331526),(1965,1148541614467727495),(1966,107598678058758090038738980),(1967,77078245480481431196590214),(1968,139103053660188),(1970,3062960798467169325983717952733216),(1971,869299743725289634),(1972,96718788498638893922623505),(1973,1040435979809603753),(1974,792729753027379335),(1976,123707340349588),(1977,2596435651003860257738106603831316),(1978,104465886683271),(1979,631425590627289396237514752148),(1980,125908510998661),(1982,1117016417478754461),(1983,9408956494009484419229),(1984,9408974522701711638676),(1985,1117016417612955807),(1986,12282232979),(1987,1148554259388268703),(1989,124825944730198056974729238),(1990,103370499912668569754288150),(1991,127007486189734),(1992,17047486590),(1993,2596405940442917323033768846565384),(1995,8597146621932096512134),(1996,232728608416365237878943967476881662255422138998824982),(1997,846786653651258483701507989526),(1998,1148554259522642124),(1999,124807321936022),(2000,13758963869),(2001,1044962118283944007),(2003,16845930644),(2004,8412661166796424061076),(2005,631419546219547743431612039302),(2006,1117016417277452492),(2007,2576175539736011340463570250334263),(2008,1117016417411268767),(2009,11437373174605322559519),(2010,126456051982423),(2012,76170886951897569451958444),(2013,1044962121573064870),(2014,1108012515416318085),(2015,1139547060267884750),(2017,1135037413527748797),(2018,1116992773749923863),(2019,16979828883),(2021,522459663977790119690865098897),(2022,519972726879294638992658886025393591558188),(2023,1148557009710866622),(2025,571997215223580456966013124756),(2026,11363757335096324431892),(2028,15235514516),(2029,2596462901098639416655118619377684),(2030,1116979574845399063),(2031,1117018058960478249),(2032,136352931922057),(2033,77078356052853981348880541),(2035,8523265057398753345686),(2036,1117018055470555173),(2037,118211393167519),(2042,316951036920110767672687640608),(2044,124826313813717561127739447),(2046,15237402452140222750751),(2047,9408843892472384053320),(2049,123709823778973),(2053,2596462901098639416655118619508756),(2054,1116972981668618372),(2056,3969848465594599379602773812884663590067707940),(2058,886400735277397600363541217303),(2059,1029997548557217048855180664870),(2060,14130597807717649653791),(2061,1044949476249747591),(2067,67405252188283597323616392),(2068,139104865722574),(2070,1139548711078707401),(2072,14905446628856040898589),(2073,14905446626656480772125),(2074,1026935627428962436),(2078,125908712800453),(2079,1008928926440464542),(2080,396186151126750249011279896612),(2081,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2732223 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x90c2418ad90b05 0x5641998a690236 0x297c1b180291ed6 0x376439f855b1dfa) (w 0x2ddc33287a10da2 0x7ec5a58aa30aee 0x29ec2f88b311b42 0x18144b488f50bba)) (q (w 0x19b41ab89e909fe 0x265c2538b790b9a 0x21a45568d668667 0x1141b18e831bf6) (w 0x1a4e2f885cd0082 0x8c46258be70855 0x53451086931656 0xe94199810f0202))) (q (q (w 0x2cc41ab89e909fe 0x7ec2ee894b14f6 0x28044b4892d11ea 0x19b430282b51b42) (w 0x129c5bc85cd132e 0x1d540e985ec8463 0x21a43898ff8856b 0x44419c895a8667)) (q (w 0x20c042836286af 0x17760788fcc86c7 0x30a22f6c5190fc5 0xcc41c24025804a) (w 0xe165f787968663 0x32da349c06b1f25 0x1a1c68046ab8b62 0x196c397876a8f43)))) (q (q (q (w 0x20a63eb8d748ff7 0x17ce2f980ab0361 0x116c73f84931c69 0x8ac473892109ca) (w 0x11e4155843d012a 0x1dbc52a443d8ac2 0x33940198f3115de 0x11e42b081111b2a)) (q (w 0x273a21ec1a1087a 0x116c1e283451946 0x11e454482ab1352 0x177a421c1111cf6) (w 0x38d42cf8afd060a 0x2024102804f1636 0x44409c8e2902b2 0x13ee544847909f6))) (q (q (w 0x13ec421847d0879 0x11221ec1a108f2 0xc1416d42998532 0x218661787c88b3f) (w 0x126c33e82f90185 0xc9402240c380ba 0x126e11a804485f3 0x8b233ec2171321)) (q (w 0x3ca2470c0ff067a 0x10243e744238846 0x2e1c3e749098276 0x44427d859a8f9f) (w 0x246e21b83051227 0x246a492cda51b69 0x29ec21e81a10fa6 0x1f3e09d87ce9267))))) (q (q (q (q (w 0x28da49dc9130341 0x24b45698537012a 0x73c0f7820112d2 0x13ee27d88429283) (w 0x2b4c29b8ac51259 0x16ec73d896903aa 0xb4c51b4843821a 0x250427d810d1086)) (q (w 0xf1421b894b0b76 0x1f3c4f4893b060a 0x265c21e81a114be 0x4ec58642d394f6) (w 0x25a454789e90ed2 0x1e5c47e8aad1cf6 0xf145ef894b0b76 0x1ddc0868997072a))) (q (q (w 0x10f40d087431226 0x210e6d2836e8f9f 0x1f3e0d087cf1235 0x265c51b8b1f0b1d) (w 0x28822c7ca210272 0x288248dc12f0272 0x1f3c27d493b8162 0x68453d893305a6)) (q (w 0x3c12169c1a1162a 0x13ee58a899706b2 0x148402782fb02b5 0x1cdc5ab8691163e) (w 0x246c26b86f50f92 0x100c1828bdf0ec2 0x2c5468b899706b2 0xf14308817b139e)))) (q (q (q (w 0x1f3e27d8607068a 0x9c03f8c390941 0x1286086800302b2 0x373a3d3c14f0f4d) (w 0x1f0417d4933985e 0xd5413786450e82 0x2fc49982330472 0x16143d3815d0402)) (q (w 0x1f3c001810d0942 0x1d8427d86110c1a 0xf141828bdf1212 0x2c544cb83590806) (w 0x18847c088a8817f 0xc141e283590806 0x265c5ef80bf0df6 0x22a211cc10d162a))) (q (q (w 0x246c26b849d0e6e 0x345c0bd89cf0472 0xd141e286110c0e 0x2fc37d83590806) (w 0x3c1458a899717be 0x10f458a899706b2 0x1b0205fc1a105a6 0x2fc489417b8402)) (q (w 0x151450440bf8342 0x9be45f8f5c8473 0x311455b8e2d079d 0xbee1878f6c85a7) (w 0xb6a1aac1ef0dd1 0xbb422343cf8e72 0x19ea176c403055e 0x1bb4534824b1086)))))) (q (q (q (q (q (w 0x82c1e9443d8dc6 0x10f43e3870b0a32 0x4541ef8a5f008a 0xbb42238237059a) (w 0x3cdc4f48daf024a 0x2fc2bc835512d2 0x84c59983cf15fa 0xcec39f832d06ba)) (q (w 0x8de5b283890672 0x2bf43b78b79017d 0x10f619c838885db 0x252c49685351905) (w 0x208c56e82b115a6 0x37a40e781f90402 0x227437489150e7e 0xfec09281970712))) (q (q (w 0x25a44f487d3150e 0x3b1479a8ecb14de 0x2be421e80bf0af2 0x2be41aa835d14aa) (w 0x37da24ec23705da 0x109458382d91242 0x167c223873f0676 0x127421b89cd0fe6)) (q (w 0x84c1e782ed06aa 0xe2211bc23706ba 0x8dc1028d190676 0x239c0a5423786ba) (w 0x7d216cc0bf0af2 0x38a40ab82d90556 0x21920fac205182a 0x15cc0c9903d0a86)))) (q (q (q (w 0x2ad460d89d9047a 0x2f7c189861905ea 0x52c38b801101da 0xd641e280bf0af2) (w 0x55c7148237068a 0x7042264011840a 0x55c0088cd50652 0x38a40444011840a)) (q (w 0x441028f310d36 0x3ee4226401183ea 0x8d4145828717be 0x3b61ac83050426) (w 0x7066ee8e9717bd 0x2fc2bc8b050295 0x8d41558400846b 0x3b40e0828d089a))) (q (q (w 0xd64714815d02ae 0x8dc0fa8011040a 0x3a9404a85588023 0x1bd45ec8c330e1a) (w 0xd645ef840308ea 0x3b60088237060a 0x70610b8ca91321 0xd140e08daf01d9)) (q (w 0xf4a076c7af046e 0x3a9410586170b4e 0x194c57788608383 0x40fc0e0870b0dc2) (w 0x2f7c20186f51cbe 0xc141ac80bf0af2 0x2c8c0768011046e 0xaac11b83451b5e))))) (q (q (q (q (w 0x15c46f48c3881db 0x100462141c18aee 0xd640f782ab17be 0x25452f41f5846e) (w 0x335c5bc8743042f 0x27a44a58a7b07f6 0xe5405f896914aa 0x8dc1828437078a)) (q (w 0x3b60fa80ed0022 0x4407681971e65 0x267a076cb170023 0x16843da834712d6) (w 0x25411581c11bd2 0xc1405f8579146e 0x3d9c61e8197078a 0xaac5ef8c8d06b2))) (q (q (w 0x3b40088339046e 0x3b452a80bf0b26 0x8141558bae817f 0x460888011017e) (w 0x11205fc1ef0889 0x1abc022407180e2 0x65e758804481db 0x7063fb83c90315)) (q (w 0x3a120fac5ef1525 0x2c540d084c315f2 0x68475885a48457 0x2be41158773162a) (w 0x3264186855e8457 0x1a4035839f106e 0x188c23388d1023e 0xcbc24181eb1e56)))) (q (q (q (w 0x88c12586810ea6 0x652034c4870d96 0x1d1459e8a91070a 0x278404a89da846b) (w 0x17a475c81a0846f 0x2a3454d42878bc2 0xd3c0be884712ce 0x378c07a8f4511c6)) (q (w 0x11fc6ca899d038e 0x129c1028de719ce 0x68475880451592 0x1a843b78731162a) (w 0x278c1978773152a 0x18a40088c49162e 0x2b246248b150342 0x42c6738d948517))) (q (q (w 0x1a843b7873103f2 0x164c0d0428d8ee6 0xb665648b150557 0xbb649b84671289) (w 0xbd646e84671155 0xc1649184671251 0x379c626817d001d 0x277c2338a4c8627)) (q (w 0x88c5ce86ce868b 0x25941fd8c1c868f 0x2fac182434f98f6 0x357c12386c718a6) (w 0x230c3fb8ccb1e9a 0x211c426884f16a6 0x88c35d89570692 0x148c1a786410032))))))) (q (q (q (q (q (q (w 0x3c28385410c76 0x3d417a85b10626 0x36540e38de30ade 0x8146f38ce708fe) (w 0x1d1476282ed068a 0xb643a580110456 0x114253828d162e 0x19fc3b787311d62)) (q (w 0x68424187730d42 0x71e564828b162a 0xee44a2894900d1 0x68435081c70766) (w 0xa3458a8773008a 0x442138b171d62 0x2b24253822b0f22 0x42c67d41c78516))) (q (q (w 0x1a840348a628517 0x3ac43b989ed008a 0x442138ac9162e 0x71c5368a750456) (w 0x1e62034cb651892 0x6820e3c3b30b76 0x29ec034c069162a 0x1a4476189e88457)) (q (w 0x32cc09c80690ec2 0x1b54385428d8cfa 0x101477e8a7885b3 0x295429b83751526) (w 0x252c2c789e9125a 0x178430d884b0b52 0x4422c86911926 0x5ec146822b00d2)))) (q (q (q (w 0x56c0e782051012 0x239433e8cb30272 0x15b40e6422b9e96 0x73626986b10b8a) (w 0x4414f824105f5 0x1da44f441cd839a 0x32ca115c0690456 0x8aa146c8dd11ee)) (q (w 0x8ae472828d1cc6 0xb240a387c31639 0xc94334828f0542 0x191452f8467008a) (w 0x28dc53483610022 0xc94405414780d2 0x213c54681c0851b 0x1141258195108e))) (q (q (w 0x40f42b78cb5051a 0x29ec70f8d17028e 0x441d985bb1526 0x56407a81cf11ca) (w 0x3d2c4b488091296 0x8ac7318a690ea6 0x81452a8a370a6e 0x5ec034892d02b6)) (q (w 0x147424085e10272 0x2a9a0a3c05b0b0e 0x23d430d800f09fa 0x51c53c90290ade) (w 0x56c1028f4b0a3a 0x186a0a3c0690272 0x17429281c191ea 0x29ec5498a791e96))))) (q (q (q (q (w 0x20244a58e350ec2 0x81452a8a370a6e 0x442f0817b125a 0x1a409c815b039e) (w 0x15bc6fd847e80bb 0x18ac77c88ba851b 0x32a17dc3fb0ea6 0x38425787e50116)) (q (w 0x2d4c475836f0cd6 0x231445e885d100a 0x3472065c5370ea6 0x840b287eb023a) (w 0x32c324864b0572 0x20f43f488450616 0x1d4c19783af2066 0x32e34086410e8e))) (q (q (w 0x230433584a90c91 0x1904409881716a6 0x1df406540e18d02 0x3841fd818f1626) (w 0x89c32484650ea6 0x19043a386810c96 0x6c40b2888a8573 0x234408e88230fca)) (q (w 0x1b9c0548cbf18e6 0x192c01084650572 0x1d1c1fd87530c92 0x63a010c6810c82) (w 0x32fc37387b10196 0x38401088bd16a6 0x1d1c340838105f6 0x1e0458e8a5f084a)))) (q (q (q (w 0x1e8c583826b04e6 0xd8476284270d8e 0xfec534875314de 0x29ec5498a7912d2) (w 0x1a40088a370a6e 0xa341dd85b10486 0x1740e085070a32 0x3a3453d8a9314f2)) (q (w 0x51c71a8b570ec2 0x3411580110bc2 0x56407a81cf006e 0x3d2c73188091296) (w 0x81452a8a370a6e 0x5ec034892d02b6 0xa5402240218272 0x1e9427e828c80bb))) (q (q (w 0x2ec453c90290ade 0x126453d83fb0bde 0x1d4c0108aa9198e 0x252c534896914aa) (w 0x8ac7a580690022 0x56c10288091cc6 0x171400740218272 0x7340ac40cb8bae)) (q (w 0xfec5d88a79012a 0x81452a8f4b12d2 0x44404894b02b6 0x29ec3a4858b0bc2) (w 0x239458f8e350ec2 0x3860348139001a 0xfec07084530089 0x29a44b48a5f14f6)))))) (q (q (q (q (q (w 0x2c7c71a87611296 0x398c4048021012a 0x1a4008800d0272 0x361158f4b11ca) (w 0x862bc84570845 0x18346868735193d 0x51e09d84d881c3 0x15840cc80e5140d)) (q (w 0xc0c42040e58926 0xaf421a843b07ca 0x361c42d41658872 0x5ee2f58aa5024a) (w 0x1ea20c7c32105a9 0x29020e0d029205a 0xd843a98f371892 0x54506899c839b))) (q (q (w 0x3164115c12d026e 0x23a40f08014851b 0x7840ed892e852b 0xaf608b81568573) (w 0x25440ee8077123d 0x1dc48e42d5925e 0xb540e981d7002a 0x55c714815d025a)) (q (w 0x3dc200ac111039e 0x104200ac0150222 0xb5619c8f750956 0x45c17dc1cf02ad) (w 0x109c152828d002a 0x45c0ae80150302 0x254200ac1cf002a 0x32ba146c8e903b6)))) (q (q (q (w 0x4b41468ac51dea 0x540e78133026e 0x249c0ee8942851b 0x2bbc58681090d6a) (w 0x4340a98077004e 0x5421382a5039e 0x23ec4744303851a 0x45c0a983c705aa)) (q (w 0xa340ab4153854a 0x388414a42d5839e 0x249c16a80ff052b 0x258c0a9894303ba) (w 0xa3400a8427039e 0xa5435a41538606 0x5408b80ff0572 0xa340a982fb0606))) (q (q (w 0x76c15e894282a7 0x54146815303a6 0x31341c94015839e 0x54e2df82051302) (w 0x19f2146c55510f9 0x116c14ac9971892 0xb560348a20857b 0x2c5451042fb854a)) (q (w 0x98c5db88d48607 0x22ac3ab8f610496 0x19742e8856f11ba 0x13bc7588b17008a) (w 0x118418188d91412 0x138426d845f057a 0x22c445c82fb09ae 0x117c15e83dd05aa))))) (q (q (q (q (w 0x1ac402242d585f6 0x7363aa81cc85f7 0x512181c0410341 0x146465a41458c1e) (w 0xc2e6248e1a860b 0xfe210cc2191b3d 0x7dc08343138e9e 0xc8600883c6820f)) (q (w 0x25ea192c74513fd 0x1d843c7434589aa 0xd562068e42869f 0xb8a1acc40d1b9d) (w 0x1f5c65242e38e9a 0xe163a68cc08703 0x235a1dcc75d1c0d 0x80c2a643c58d6e))) (q (q (w 0x50e0f98142878f 0x2b2a0f9c3a717ed 0x1adc6b943c98d72 0xfe63e98c40879f) (w 0x13fa01fc7d5007d 0x2541ab44018022 0x16002803086af 0xd2a00cc6830031)) (q (w 0x1ddc6a440318e8e 0x10160fb8fca8697 0x285a15fc743057d 0x1c238440d8eaa) (w 0x108e3a786b2800f 0x1121a9c7a306a5 0xc6c02243198632 0xc7618e80448637)))) (q (q (q (w 0x112117c22f0089 0xc3c0224115822a 0x10963548044861f 0x112229c6a50089) (w 0x1a7c022445b8d32 0xc9e193804488cb 0x112188c3110089 0x20c02242898512)) (q (w 0x21e04380448107 0x11203ec07d0089 0x1d4022407980f2 0x8ce119804480eb) (w 0x11212ac2550089 0x964022425784ae 0x97e12f804484b3 0x11212ec25d0089))) (q (q (w 0xa0c02240818102 0x96e12d80448507 0x112148c2910089 0xa5c022428f851e) (w 0x1161498044852f 0x9a2135c27304d5 0x9cc136426984e6 0x8f6139823c84db)) (q (w 0x8fa11dc2730475 0x9cc195423f84e6 0x22613980888527 0xa5a139c6b71ca1) (w 0x21c264432b85f2 0x2544f9447185f6 0x116c148447593f2 0x84e10982150cfa)))))))) (q (q (q (q (q (q (q (w 0xb9210ac75f1bc9 0xbe410942e58812 0xbbc1344213854a 0x11fe0328a34854b) (w 0x3eba24ec1971441 0x1dcc51044a1875a 0x117c15e83dc8953 0x12be5108c490cfa)) (q (w 0x312447180190965 0x12a435088ab0e86 0x127425782d5074e 0x12ce51080691162) (w 0x238c2418b1705e9 0xe9c35688af1892 0x12bc03488b105aa 0x288425486a1093a))) (q (q (w 0xbdc2c485e485eb 0x12bc25988d505ea 0x117c22e84d709c2 0x3124034867d1162) (w 0xb543c882bd1442 0x32a422e8672857b 0x116c46a84610dda 0xbf436782f885ab)) (q (w 0x23543af82d485eb 0xc9c0fe8ccc85ef 0x21c14b40938126 0x1176043805c83fb) (w 0x174771822f1ecd 0x11863b487fe88bf 0x27ea24ec25b0579 0xa62254cc4900d2)))) (q (q (q (w 0xc4415744af863a 0x11fc5de44b3863a 0x28da23fc68717e6 0x137426a89971ce6) (w 0x124c12d8e128993 0x21c09d81591d16 0x135e0018e0c8927 0x136604382fb0995)) (q (w 0xda2270c5fb0a21 0x352277c3eb0e9e 0x8ea024c0d90092 0x197c28282cb0056) (w 0x21d2015c54b0da6 0x4dc15e40d980fa 0xaf227dc80d02b6 0xaf227ec4fb1eea))) (q (q (w 0x144627d84ff80e2 0x321c78880fd0579 0x4ec0fc85439bfa 0x156603e8eb68a9b) (w 0x28ca2afc0710019 0x1da42b08e351926 0x1616041815a8ae7 0x2dba2c3c1010579)) (q (w 0x3a846e489930b8e 0x4dc09682bc8b13 0x4c409582bc8b1f 0x26e04d817e8b3f) (w 0x29520bfc3e91ee5 0x109467a45a196ca 0xdac2c08db4884b 0x92c3a88a8d16a6))))) (q (q (q (q (w 0x19041979043108e 0x32546bb436b8d06 0x169639b87390f12 0xaf22b9c13b0ae5) (w 0xee639f85650772 0x32e42d4c26d06ed 0xce421e8e07096a 0x174608880110ec6)) (q (w 0x97e24a825f0c39 0x16b416a812b01e5 0x2a5c39d85391cae 0x97c3af87af0cea) (w 0x8cc61e42d58dda 0x55c04182088b5b 0x153c06945e582b2 0x266104831b0132))) (q (q (w 0x2952069c3270531 0xb6a18dc9f700d2 0x2b3230bc5711bfe 0x3b44006461980e2) (w 0x2af230ec5610006 0x158422c84990196 0x18a42f6861a8c53 0x157a2f6c6d1138a)) (q (w 0xdca2afc0030ac2 0x300c0ae461b924a 0xabc19f845e8c53 0x17418c830f0482) (w 0xc3e232825d052e 0x118414b833f0965 0xfc439589268633 0x29644a18b4703ee)))) (q (q (q (w 0x11e222fc31b0b42 0xe444a1446188fa 0x67452a446594ae 0x192611a8854833b) (w 0x295227dc82509f5 0x302c3b9465395f2 0x1c1a32ec76f0222 0x1b443f08be51e7e)) (q (w 0x1b8c42c863f0d42 0xcdc1b9861b149a 0xc0c241865d1c16 0x29641f58a2d147a) (w 0x277c125831b0b42 0x2c546248a4f162e 0x295c0ce83038ca6 0x7b4314433794aa))) (q (q (w 0xcdc0cb46299c42 0x44430b433794aa 0xa5a30bca91046a 0x405c219824305fa) (w 0x28f40f9861710d6 0x1cc4399875b07d6 0x39bc76a877113be 0x29643bb831b084e)) (q (w 0x19040ce80ed0b42 0x1d0c52a8c49149e 0x126c1064617866e 0x13bc2bf8e328c7f) (w 0x8d41978855121a 0x1ccc1f581f30c7e 0x1dc451e89df0e62 0x185c52684251daa)))))) (q (q (q (q (q (w 0x1ddc18d84271cde 0xcdc07685a114b2 0x3b5452a423594aa 0xfc43148962884b) (w 0x21ac3f78435124e 0xd244268b3d0fc2 0x5640ad80f5039e 0x168452c8e6f033a)) (q (w 0xcdc18d83a7084e 0x243230bc2350446 0x28f44b188f10f42 0x39bc30b813b0266) (w 0x29341d3823514b2 0x295419b84250d42 0x185e2d0831b084e 0x109430b86ad1459))) (q (q (w 0xfc51e442594aa 0x7cc5dc89630276 0x29644c58111118e 0xc6c00a84270b42) (w 0x29543ae84250672 0x307c22f4425866e 0x45c0ac815d0236 0x109c19b8e6f1286)) (q (w 0xc6c2d08a5907d6 0x293c21289df0496 0x117e52a82351892 0x46c0e78b7d06c9) (w 0xeb4088815902ba 0x109c19b8e6f08be 0xc6c2d08a5907d6 0x293c21289df0496)))) (q (q (q (w 0x117e11a8a551892 0x32446a084f301e1 0x241c48a8cef10d2 0x9d45d58b93151a) (w 0x1d1419783730032 0x2bdc373845f074e 0x10944ef83eb0496 0xcdc7378777046a)) (q (w 0x109c5288a0f033a 0x3124527874b0636 0x3c62d08a5914aa 0x676086823306b9) (w 0x44461e83b910f5 0x1aac51e42359daa 0x7cc4b1802f1d26 0x262c4638c3d046a))) (q (q (w 0x1d7418d85a114b2 0x3862017c33914aa 0x13c71a41f38ac2 0x960148024846b) (w 0x8d2014cc031851 0x12fc014404b8096 0x23a409f830b1c6a 0x3c4012875b0096)) (q (w 0x3c2c0718c308053 0x1d6c2b08c291c82 0xc2c25f8e3481c7 0xa40718e7f0eb6) (w 0x1d6c012804b11d2 0xa607885a11316 0x229c19e849b0459 0xa60148a5481c7))))) (q (q (q (q (w 0x4fe1bc82ef04d9 0x8d61a081411d02 0x9d65268e2314a9 0x312452786830605) (w 0xdea177c27514aa 0x23a40968341027e 0x1d74624807300fe 0x7b46018cea827f)) (q (w 0x23c4493896300de 0x1e84418890d0fde 0x28b401783a70446 0x31245278683027e) (w 0x39bc0148a3d01e2 0xc6c21385a114b2 0x9d41778a570e86 0x3624417402f94aa))) (q (q (w 0x363c13e857d0b02 0x229a09fc24b0d06 0x1bc51688e91c16 0xc24493808500ee) (w 0x29546248a4f027e 0x39bc01789df07d6 0x9d432382ef14ae 0xc6c21385a114b2)) (q (w 0xa451e80f100be 0x572014ca55032e 0x2cec14b402f80fa 0xaba078c37506f6) (w 0x2d0419f837504aa 0x20dc5de413f9686 0x7ac233842911a2 0x120c342824b1c16)))) (q (q (q (w 0x804044815883d7 0x9d615e8f85025a 0xbbe12e845b052d 0xc0e09683411aed) (w 0x1d402ec0f100b9 0x1e406940f184b6 0xfbc3738cec80f3 0x372c16f850c81a7)) (q (w 0x190463287b71582 0x192a16fc7770e96 0x313c3a286cb044e 0xc2e3a283b10d96) (w 0x3a6218dc5171915 0x3c4c3d284bb09ee 0x2ea219bc7830dae 0xee63b086070b92))) (q (q (w 0x32c5d48607001d 0x109676987611ba2 0x1d417d825b0655 0xbec376825e8853) (w 0xabc08a829884bf 0x9b2026c257009a 0x1ce41ac87c90dda 0x1024154813b1aee)) (q (w 0x19841aa42578ec2 0x111c0f783928553 0xaf21aac3cb089e 0x26004800f0026) (w 0x2d4466282f10179 0x125c6538e250932 0xa4c385400f8bf6 0x12ca009c6ff073a))))))) (q (q (q (q (q (q (w 0x2f6382870b1436 0x161a1acc0330475 0xc74387439d9cc6 0x346a1e5c4530daa) (w 0x117e3b085fd1eb6 0xba423e85010635 0xaf4217841f1852 0x3d6c4768eb9029a)) (q (w 0x39c40dd8cf90ac2 0x1f1c3c5851b1d8e 0x17f43b08ba30a3e 0xac1e541bb88be) (w 0x1414088873b013a 0x40f41e686d30ade 0x7ec2a580eb11de 0xbac149402b9bce))) (q (q (w 0xa4e3478a1c813b 0x1bb46ab8bcf1069 0xbae102844e85d3 0x1bcc38682d91435) (w 0x31c400443cb8a82 0xe1c1af8153083f 0x2f8c1758f211bce 0xbe400882050426)) (q (w 0x136026829082a7 0x84e2df85f70c71 0x1c2a22fc5410011 0x2223ec54b0db6) (w 0x16fc00444bf9bce 0x3ab46f386370a82 0xcfc2d444f3840a 0xbe46d7800319ce)))) (q (q (q (w 0x13de7c2844d09fa 0x8147c280d90a21 0x320463b84be8a0b 0x31343018008897f) (w 0x18ec30080088a1b 0x14465d285510426 0x1c428bc07d0579 0xb1c166829880e3)) (q (w 0xb361a08070858f 0x52612d814908a9 0xa6222ac0970011 0xdf4188804d0a2e) (w 0x238422981170212 0x2d8c004404d8936 0x145e36b80088213 0x2e7a28dc5d30011))) (q (q (w 0xf04004457d83f2 0x1d843c18ed30772 0x4d470f80088773 0x45425743c19fd6) (w 0xb0e0fd82c2822b 0x21c1028b6d17ad 0x270c01044af85f6 0x97c22d808717b6)) (q (w 0x1cec24886ed1d56 0x12cc17740218d7a 0x3b8c096841300e2 0x116c12e8a97007a) (w 0x152c004403d8dda 0x1cd41748d0d0827 0x12ce41685fd193e 0x4ae0ae812b00e1))))) (q (q (q (q (w 0x1bb423d80e10011 0xcdc23d800881c3 0x20417b43379da6 0x96414b407580ea) (w 0x382040c45b0622 0xbe4376845b1866 0x38dc179826c81c3 0x16639f80590fa2)) (q (w 0x44e0898ccf06b5 0x1d8429380590b15 0x321c27e40598276 0x1a7469d82a484b3) (w 0xbce1978d4e854b 0x1d8440085c10211 0x1bd425d41098bfa 0xbde3b0897d066e))) (q (q (w 0x115219bc5c30a35 0x22003c00700ee 0xa4e376882d0526 0x102412b85311af9) (w 0x13f62e2800888ab 0x146e14a845b0965 0xdd2298c10f0579 0x15ce09d857304ba)) (q (w 0x64a04bc1f7012d 0x64a2d4c5610222 0xe9423245c18216 0x21c5d34465874e) (w 0xe9c60c45c385f6 0x24e40ea89588b93 0x3a0403842b98572 0x185e22d825d0632)))) (q (q (q (w 0x1222314c4530481 0x15140044489852a 0x31944798b128c73 0x3b60768cf48c7f) (w 0x2230bc2950c2d 0x1c1c39a86f71232 0x374468b464b8e1e 0x194e14a87611752)) (q (w 0x27a42b981bd12dd 0x11dc52f87471fb6 0x86c5f245739a5e 0x2cf452f8b0b08a6) (w 0x20a47ed886b0e8e 0x116462b872f13d2 0x40403882bd0ae6 0x25a42b081e1074a))) (q (q (w 0x15bc22cc0f51b22 0xe0c2b08e4f0ae2 0x252c3298a7b084e 0x34bc0728d468ae7) (w 0x25a42b981991c9e 0x252c3298a7b1b22 0xe72072c2950ac2 0x16c407241998ac2)) (q (w 0x181c28b40e58722 0xa547698aa702ea 0x20a41998fda82eb 0x3b40724333874a) (w 0x1d4c07d8bc881cb 0xe9c197817f07d2 0x318c72440fb8e8a 0x29a407d89e90cf2)))))) (q (q (q (q (q (w 0x15845ad894a873b 0x32ec5c48a088a2f 0x15846bf8d270b12 0x16c428b4573852a) (w 0x3b40728a790b76 0xabc19f837881cb 0x28221bcc2950822 0x365a2d1c5a3068a)) (q (w 0x251a303c2230fb6 0x42c4a2465f8216 0x183e3078ec88cd3 0x3674307810b125d) (w 0x181c3348e3b1dae 0x2c9423180f50cbe 0x31241d38f391c82 0x76c07d465f852a))) (q (q (w 0x197c28b40fb8fb2 0x197e07285b10b76 0x19a634385a314bd 0x2e621dcc2950771) (w 0x27a419786738496 0x36444b4860f0a4e 0x7842b0865314f6 0xe94231860714be)) (q (w 0x19d653c83911296 0xaf433a84250705 0x3d40cc810114d2 0x15842b88e4f0ade) (w 0x29e407284270b62 0x39658a82950cbe 0x1962173c2e704d5 0x37ec39a8be506b2)))) (q (q (q (w 0x109607a8b2486b3 0xd6635086d106b1 0x104c1facacf07e9 0x197e3038a628cb3) (w 0x11f233acd810869 0x1e1c15786ff0646 0x33c3d286650026 0x39f400486d70a96)) (q (w 0xa5464281751892 0x18cc67b86588027 0x3b6c52641758bfa 0x11946248a4f0c0e) (w 0x2c9407a80ed08c6 0x109c00940ed9c82 0xfc458b89568027 0x109457a446587d6))) (q (q (w 0x17842ff81cf08ca 0x242a586330c7a 0x1d143ea8e7d07ea 0x3b400984c312fe) (w 0x3d481e865e8027 0x2c942fd85f508c6 0x29b41d28f391c82 0x5d46248013129e)) (q (w 0x4e0cb829501da 0x4a076c3f10ce9 0x4e07285b11846 0x159c75d872d1a09) (w 0x4d431a8c250826 0x5d60fd85ff16a2 0x314431b854b09c1 0x109609d854287eb))))) (q (q (q (q (w 0x2d8c6428e7d0011 0x1e1c37f80bc88cb 0x2b5401587a50332 0x17d42fd84e51c9a) (w 0x138436b83f50c62 0x33c332829508ca 0x33e213846509c2 0x80c2c244658f5e)) (q (w 0x308c2d8846488fb 0x150e072801314aa 0x2d243dd851316a9 0x21a440e8aad0362) (w 0x2b8407b80f9030a 0x25a40e983f115ea 0x39452a85e10bfe 0x16f43a283a514de))) (q (q (w 0x252c2a18a790faa 0x24b20c2c0131846 0x73c0ee86350aae 0x61475c89e91dd2) (w 0x39452a8a6f0b62 0x308c4a5854314f2 0x20b41a741858026 0x33e42a8854b0012)) (q (w 0x61453d81b19cea 0x16c4072801314aa 0x37ec368864a8027 0x14844c680d081cb) (w 0x121c4c4801881a3 0x1e1407241858e8e 0x134c17c8dfb08a6 0x13c19540e5852a)))) (q (q (q (w 0x1494813404f84b6 0x393c2af85868657 0x246a289c5610ae2 0x16c4289454380fa) (w 0x40f448d8c928acf 0x1cdc3c28e4f0ade 0x16c43688dfb157a 0x1a0c43189e88b0b)) (q (w 0x118c534861d0c82 0x3d40808199057a 0x15842b88e4f0ade 0x161e0098a010b62) (w 0x324c2c685ab1411 0x16142c38a5e8beb 0x4c5008a790ace 0x159c2dd85168acf))) (q (q (w 0x12fa28bc5b114aa 0x4c50084bf840a 0x40a2009cb150a2e 0x39422986d113de) (w 0x171c00440e585f2 0xec441e45178bb2 0x17640044567873e 0xa542b98ea10b12)) (q (w 0x3a346e48c568ae7 0x194a26ac56109aa 0x3a722c2ced32052 0x194a2c3c3a70e8a) (w 0x14bc31545898bb6 0x37046e482bc8b8f 0x15843b4813d1afa 0x32ec6b082bc8bb3))))))))) (q (q (q (q (q (q (q (q (w 0x324c2fa884b1b92 0x35f426a8769181a 0x322400444d58ac2 0x100e14a84028beb) (w 0x31f2157c295055d 0xa545a045ff852a 0x192e14a8c5c8c63 0x242a25dc2950975)) (q (w 0xa546474653852a 0x136e14a84da8cb3 0x24d232fc2951b19 0xa546d74665852a) (w 0x1a6614a8cd28cfb 0x3bf234ec2951785 0xa5455b469f852a 0x1aa614a8ab88d4b))) (q (q (w 0x2cfa33bc2950ced 0xa545b846ab852a 0x1ac614a8f668d5f 0x336a208c2950821) (w 0xa544cd46b3852a 0x79e14a81e68d6b 0x134a151c2950545 0xa5416e44d3852a)) (q (w 0x10b614a842c85bb 0x20ea35bc2950f99 0xa5441346b9852a 0x1af614a8fe68d77) (w 0x7fa360c2951201 0xa5432741ff852a 0xe3614a838c8c9f 0x26f2369c29517c5)))) (q (q (q (w 0xa5407346d5852a 0x1b5e14a8e1481cf 0x2712374c2951751 0xa547ac46fb852a) (w 0x1d0614a8f528e1f 0xc8a3a4c29515fd 0xa5462d4323852a 0x101614a84048eb7)) (q (w 0x1bf21ddc2950775 0xa5414546fd852a 0x106614a84188517 0x2c7a1a9c29506a5) (w 0xa54115475d852a 0x1dbe14a8fe28457 0xf5a169c29505a5 0xa5420043d7852a))) (q (q (w 0x51e14a81468803 0x132172c29505c9 0xa5401e404d852a 0x1dce14a89d2807b) (w 0xc6227bc29509ed 0xa541874319852a 0xba614a82e8861f 0x12ca05ec2950179)) (q (w 0xa542f644b3852a 0x4fe14a813e8bdb 0x2faa14ac29505ed 0xb4402480d5018a) (w 0x113420386b1059e 0x1262ab82070cb2 0x662062c0e70579 0x1c206acda31c9e))))) (q (q (q (q (w 0x102c73d81998202 0x3c2448d4207826a 0x1d842b081f3069e 0x7d60ea81f485ef) (w 0xaf232cc10f1ef1 0x15842af88e51cae 0x1834264477d810e 0x2aac39b80588993)) (q (w 0x20f202cc6110836 0x89c609441b911a 0x216c45f88211eba 0x90c496836f10aa) (w 0x57408d828f0402 0x33942ac84630066 0x1a046ca8c29002e 0x17bc1fd870f0e8e))) (q (q (w 0x3944b4902914be 0xbe42af84890a26 0x28dc4a58a1f14de 0x15843a9832f1402) (w 0x15bc23b8a5e802f 0x1c2a306c5d7030a 0x2a8c69a858b060a 0x1b44387891b0636)) (q (w 0x297c2f686590df6 0x25a41fd837304c6 0x5c3068a090912 0x2954500894b11ea) (w 0x15843d78a6913d2 0x351c4b58e00802f 0x19640c9857102aa 0x640ca8a5f01ea)))) (q (q (q (w 0x25a409a81ef040e 0x23f43fc8aad151e 0x1d141d98b85120e 0x252c2b0801714f2) (w 0x29a44f48a551402 0x28042af82f6802f 0x64e00b8a7b0b0a 0x196417b804b0019)) (q (w 0x362c285610ec2 0x12041b6811b1c69 0x3452f846704c6 0x161453c83b30326) (w 0x1d4c5008a371296 0x29ec3b089e914d2 0xc1424f400d802e 0x40a437784970e1a))) (q (q (w 0x280422d82f90a26 0x2a3c1038968802f 0x29e45c288fd155a 0x252c0708a7b002e) (w 0x35200bca551402 0x27c206ac5612052 0xda442a8b3d0306 0x118c0ea83fb1a3a)) (q (w 0x46c61485e112d2 0x324c387849f0d9a 0x297c3a780d5092e 0x168c7318a7b0cd2) (w 0x252c2b0858511ea 0x3863b2832f146e 0x398c2d186590189 0x22c52240c58ac2)))))) (q (q (q (q (q (w 0x22e0358bf3011a 0x113c38582d10805 0x24b4100854f089a 0x62c0b081630116) (w 0x1f8450f8a6f12ba 0x410c42787f7109a 0x88c1fc8a7b0766 0x14e2045c1d5065e)) (q (w 0x24045808d81ea 0x39a43fa847b12d2 0xfe453d86ed0d32 0x15840628a5f0446) (w 0xcbc52a894b0026 0x3400b80e114f2 0x29545008a3713d2 0x5e30e8678801b))) (q (q (w 0x1c72045d02918d5 0x299a070c32d1642 0x9d473d81591096 0x2ab4070835101ea) (w 0x2e1448388fd0ff2 0x187452a8a7b0fa6 0x4ec3b485611926 0x95c1d98eb90bc2)) (q (w 0x1d1c111808b14f2 0x18740628c9314be 0x185c3b4894b0ac2 0x3409d80170d7a) (w 0x3650084bf1402 0x178410d8a2717c9 0x2cf40f083330692 0x5e1d2882910d6)))) (q (q (q (w 0xcbc07b80f90001 0x297c22980168003 0x2a3459e800100a6 0x21a44358251049e) (w 0x36441f588291732 0x15e42c28a7b0706 0xe942138a1f14de 0x252c0f08753065e)) (q (w 0x1dec15d8f26802f 0x474127886b01f2 0x29fc0bf8bc70242 0x25a41f4868b0f5a) (w 0x1d147748a7b1cd2 0x287c53780130fb2 0x7843a9832f074a 0x29ec1c1867280a7))) (q (q (w 0x14c53c8585002e 0x78419783a5084e 0x14e00680179296 0x33e08485cd019d) (w 0x21743fc80011fa9 0x2e4c0e9890704a2 0xe941f58ee919a2 0x63a28753065e)) (q (w 0x29e400081bb14f5 0x4c2bc8561019e 0x109c4a58a1f14de 0x29a40298a55001a) (w 0x183c3038a5e8003 0x3d4231845912d2 0xe0c2b8856f1b22 0x109c2c280cb14f6))))) (q (q (q (q (w 0x15844a5800d074a 0x7b455d40538006 0x32241ef892d1ad2 0x2a4c4b48bb10a6e) (w 0x78451b8d910e96 0x154348800d1296 0x14c53c85e11c6a 0x1da409d85611926)) (q (w 0x44f486791d72 0x26409f40e194d2 0x311a04cc13b12de 0x62c31587dd0a5a) (w 0x1fdc45b886b07da 0xe945fd854709f2 0x2340b0c7d903c2 0x345c4b484e70132))) (q (q (w 0x38453d8e69069e 0x1542f0805314f2 0x3ae471a8c930096 0x29bc00985610cf2) (w 0x109c51b894b143e 0x4ec3b48a69001a 0x12e52a800113d2 0x14e02580cf0019)) (q (w 0x3b1c4b48d6f14f5 0x1d1409d80131392 0x24b40ee805314f2 0x252c00683a508fa) (w 0x12c00089e90276 0x3eec64480d480a7 0x25a41218135018a 0x29ec1c180391732)))) (q (q (q (w 0x16141978765084e 0x29540f0804b074a 0x3dda02ac00d1296 0x3d438c81b50236) (w 0x25a41f4817f178e 0xcbc1d28e690ac2 0x3ba453d87450fb2 0x29540f08a6f14f2)) (q (w 0x15600680551296 0x116c02a861713d1 0x1f6453f408d8096 0x39a42c2896914f2) (w 0x2cf4435882914f6 0x1543478a5f2086 0x12c52a894b074a 0x35202ac00d011a))) (q (q (w 0x31471a8c890a3a 0x29ec01c89691d72 0x29544a5800d074a 0x27a409d804b0eca) (w 0x25da06ac58500aa 0x18ac52f86690962 0x22dc14380c51912 0x24144b487f91182)) (q (w 0x334401c89071206 0x7841d28a370026 0x23402587651296 0x1f6402a89e90276) (w 0x29e43a28a55001a 0x114423f40e181aa 0x3e421a8d5d1aaa 0x21ac41880f501ee))))))) (q (q (q (q (q (q (w 0x297c27387df02c2 0x3144b485e11a2e 0x287c0098e691d72 0x7841d28a3714de) (w 0x23402587651296 0x1f6402a89e90276 0x295400680d514f2 0x25a2025c0e114f6)) (q (w 0x33c5768a79096e 0x344a58a6f0ac2 0x29ec30b89e90eca 0x14e02580530a36) (w 0x74c1f887451735 0x33c4b48a7b14f2 0xe9400989c91d8e 0x4ec006804b1296))) (q (q (w 0x6000805593d2 0x11947df86ef001d 0x12c006810914f6 0xa6c02a400f8002) (w 0x4331800d00a6 0x27a2007c00f14f2 0x1ac1848a5f111e 0x24b433f868f0a4e)) (q (w 0x17f479184b31532 0x40078a7b0dda 0x341d2804b00a6 0x1df4000c94b146e) (w 0x3fac4b4400d9402 0x6141b9902907f6 0x252c04a8a5f04c6 0x29a453d89e90002)))) (q (q (q (w 0x6410b400f801a 0x3c53c83b30e8a 0x29a4000894b13d2 0x2882007ca7b001a) (w 0x4ec30e8ae5046a 0x2804000800f0ed2 0x2324428400f801a 0xdcc12481af07e6)) (q (w 0x1a0c1d986c90d96 0x25a453c848704c6 0x254734858514be 0xcbc00084a71296) (w 0x3c22a89e90ea6 0x29a40008a01001a 0x1b6c18e8708801b 0xc6412a83790dfe))) (q (q (w 0x3fac09a82fb010e 0x21ac0b2400f8ed2 0x165453c87df115a 0x15e404a8d3114be) (w 0x42538a6f0026 0xe9401c896903c2 0x364c504800f1296 0x5c4f487691912)) (q (w 0xe44b481351fd6 0x29a40008a7b0706 0x3e4a583a5084e 0x15a42a48dbf1441) (w 0x1d8430885910782 0x2822025c08705f6 0x132470f8c350132 0x5c4f4813b0632))))) (q (q (q (q (w 0x129c17d80870096 0x3c2138a690002 0x228a025ca55001a 0x21ac2ca8ae11eaa) (w 0x88c3ec8be91432 0x2542c28a5f14f2 0x129c53780130af2 0x252c0f083a50002)) (q (w 0x5c4f4805912d2 0x29a4006800f0096 0x1b5c5c0400d94aa 0x4d46448aeb1b26) (w 0x2882007c4570eca 0x115c08185611cae 0x3992006c001001a 0x184c68380178e76))) (q (q (w 0x12e24887650276 0x264c39d8d9317b5 0x32029c2151b0a 0x1c2000c00109ca) (w 0x360ad815701fa 0x4bc48d80710af9 0x345c75c400d801a 0x3ec1ce89e91aaa)) (q (w 0x6041c8810b14f2 0x76c3b08a690002 0x40fc800c80ab 0x39ec4b4400d9402) (w 0xe440858a791782 0x29a42a689e90496 0x15344f4800d065e 0x197a02cca010002)))) (q (q (q (w 0x345c097891b0136 0x42c2b085c1055a 0x29ec3b9876103f2 0x1660008a0100b2) (w 0x25a40f2813502ad 0xe440858a791b3a 0x23602c8a7b0002 0x162404cc7d914f1)) (q (w 0x39a44b4800100aa 0x15652a8059011a 0x402cc39114f1 0x26e0858000811b) (w 0x297c111868312e5 0x37bc39e8d2f1956 0x288402f816b1a26 0x26c5c58cbd02aa))) (q (q (w 0x25a409a8feb18ce 0x295453d808d1782 0x27a4125832f03f2 0x340008a010a9a) (w 0x42b98a6900aa 0x2ce46a3408d80aa 0x55c63380fd0eba 0x26e00081e5026a)) (q (w 0x33e29e848b09b1 0x356090811d0fc9 0x26c4b48d9d00b1 0x29ec17d80870002) (w 0xaec68840e194aa 0x93c43580d51522 0x325c76e8bcb003a 0xe9c3a28bc917ea)))))) (q (q (q (q (q (w 0xfa41dc8a790fb2 0x26c4b481db01c2 0x124c4f4832f0ea6 0x287c00982fb010e) (w 0x7652a800114de 0x20342658c050eb9 0x1a8c042855503ee 0xec1c08a5f125a)) (q (w 0x22fc3f088cd10d2 0x215442c8a8d167a 0x4197824b172e 0x27a42ec80008137) (w 0x23400e8a7b0136 0x3565348a5500aa 0x22dc18f8deb0c7d 0x21a443786e5155a))) (q (q (w 0x1d2c184872b0f7a 0x3861f885ef03b6 0x27a409d80d509a9 0x29540008a7b0136) (w 0x2345348055003a 0x7600080550ae6 0xfd202acb4d0001 0x246c02a408d8baa)) (q (w 0x75c49680830126 0x10944f480130b0e 0x7ec0468a79001a 0x173c4df400d8002) (w 0x76000801d0027 0x22ca006c00d14f5 0xe4400040558bde 0x26fc6498d44811b)))) (q (q (q (w 0x43b28c890ac2 0x2822049c135003a 0x1bb43fa85c108f6 0x212c2c6409b8ac2) (w 0xda408d85711926 0xfec3a7891510ba 0x26c1978a7b151e 0x15344f4810b0ac2)) (q (w 0x4500808d14f2 0x25a452a801d0eca 0x1fd47d4408d8126 0x29e46ce8a7b0137) (w 0xe440858561018a 0x29540498969011a 0x3df2046c01d0002 0x40ba8b51092e))) (q (q (w 0x146c0064093803a 0x2340498969003a 0x33141788268801b 0x125c2fd8499194e) (w 0x26fc7be8e670dde 0x74000808d001a 0x21743818d06801b 0x2a3c12189151f1e)) (q (w 0x1d3c24887651782 0x27a4197805907f6 0x25a40008a7b0096 0x2954006801d001e) (w 0x1a5c24880528003 0x24c429d8a20801f 0x1a5c0078001172a 0x7400684570922))))) (q (q (q (q (w 0x361fd80548003 0x20a200ec4c509b5 0x1c7c5d5404b874a 0xa6c53540538c36) (w 0x259c6c8894680ab 0x658a800080b3 0x354a046cf830891 0x3e1c3b740938a4a)) (q (w 0x1e3416783be81ab 0x3ee5f081a3180e 0x2ea07ec7891411 0x43c36f40bb891e) (w 0x40e0f7840b02ba 0x1eec1218fa30b05 0x225c556836f0e36 0x1cf4061411d951a))) (q (q (w 0x28845ee849504ce 0x1a343608a110202 0x330c2ac40c38ece 0x902090c3550482) (w 0x48417784d7193a 0x2dcc04382fb0532 0x122417c8a470f5e 0x4860008a0101ca)) (q (w 0x4be3108b79148d 0xa6426b808b0481 0x4bc04382fb130a 0x3940908a7b0d6a) (w 0x22e0008a0105f2 0x25a2072c001025d 0x2a3455684230912 0x291c0209043108e)))) (q (q (q (w 0x486000809514be 0x156c2b18f8d0fe1 0x347a0b0ce5708e6 0x1ea40e0856d0a7a) (w 0x359c08082bd082a 0x2ab40b08a1102b2 0x1acc3a68041112e 0x12947d383ba82c7)) (q (w 0x7020b2c003021e 0x40415e8415091e 0x131c0b28a1102b2 0x118c363820f1b26) (w 0x58c45e8d971e9a 0x297c1118747148e 0x29a43598001012a 0xffc136837482c7))) (q (q (w 0x3cc2b88ca3054e 0x53c51083410aca 0x58c03f807302a2 0x58e35981f905ba) (w 0x1a5406186dd2051 0x328c63540c3894e 0xd042b280f30542 0x5440a78a210d7a)) (q (w 0x58c061807f00e6 0xb7435986b703f2 0x17a4072812113d2 0xb92090c001148e) (w 0x2de20b2c7630546 0x98c52f816b812a 0x37340b289e906da 0x38f435a894b14d2)))))))) (q (q (q (q (q (q (w 0x29e4045812114f6 0x28043108001148e 0x5d617c86d28243 0x11cc4b5870f0d81) (w 0x27a4187804f094a 0xfec04a84d9099a 0x252c0fa8bb10a56 0xbec04387910c42)) (q (w 0x291c5988a7b0bd6 0x7e45ba404f8002 0x21c0818969009e 0xb1c383404f81ca) (w 0x5fe17c86ed12f2 0x564238856d0b5d 0x2c02b805b02ee 0x111c20487c504e2))) (q (q (w 0xa8416382c90e0e 0x1e240bf84d70482 0x2542e18a0903be 0x21c14c82970002) (w 0xaa417d82f9130a 0x21c081804f02ea 0x4843c88a0101ca 0x13e404894a8017)) (q (w 0x7e46028a111011 0x7e434e40579296 0x3d470188d080b7 0xcb412186c1197e) (w 0x28846bb8ec300e6 0x1bcc105868d1422 0x1a0c3e487cb0dc6 0x13dc52f85a50446)))) (q (q (q (w 0x291c6e68a69012a 0xc0c20487630002 0x200c51041778552 0x40c05f807f0dbe) (w 0x15742ce40bf83de 0x2ab46ef82df188e 0x24141fe83f716a6 0x2e145d884eb11fa)) (q (w 0xc2c2f585bb03ea 0x27a402b87770c82 0x29bc50f868306d6 0x2fc4b4809514be) (w 0x291c53d8ce31662 0x474423417f8002 0x476197904307f6 0x1af4508807f1a85))) (q (q (w 0x372c28588d30562 0x23f41fe83f7155a 0x7d45c28bb10a56 0x338c05f89690bd6) (w 0x15c5348001148e 0x29a434a811d13d2 0x29ec5988ce302fe 0x17ac04a8a5f094e)) (q (w 0x291c07280bf12d2 0x16c0bb40578002 0x291c534836b13d2 0x2fc04a8a5f0002) (w 0x211c1ef8ffc80b7 0x27a41689043088e 0x1a6432789790e0e 0x15c02d86950dda))))) (q (q (q (q (w 0x25452f80bf12d2 0x1d1400580e5094e 0x452381210f22 0x27a2005ca010c42) (w 0x4040928a210852 0x40c572815912d2 0x21c08d8001148e 0x15e0058a0101ca)) (q (w 0x120c342824b00a5 0xa045104053865e 0x13e2dd804e80b7 0x1ac41ba826100b5) (w 0xeea02dcc6b09a6 0x24447a68d670d8e 0x1fe46488cd117e 0x1ac421f86d9031d))) (q (q (w 0x1a0c03f90148207 0x1fe2f4811b0c82 0x90c03f87b314d1 0x27c0818f9f06ea) (w 0x16c81485d70a7a 0x88c09289e90d66 0x297c11f89690e8e 0x2b945c68809017e)) (q (w 0x2cc408d8a79012a 0x45238a7b19c6 0x14d42ce83c880b7 0x6ac2bd817f0a5e) (w 0x24b40ec89690c56 0x287c5c68809017e 0x372c7198905116e 0x23f455682e31662)))) (q (q (q (w 0x1ddc08d804f0f2e 0x29ec2f48ce30e8a 0x280402d8001148e 0x13e07280570016) (w 0x1ad40b280bf1f89 0x30203fca4714f2 0xc541c58ad1088a 0x103c2ff83290cfa)) (q (w 0x5da04fc1ef1646 0xcfc797867d0da6 0x27a46bb84090e72 0x1d1404f8969024a) (w 0x394027807f0f22 0x291c005811b00ae 0x2e50086210002 0x13e1c288570625))) (q (q (w 0x72c080810f1275 0x61c68e40579716 0xcbc09283fb001a 0x1fe0458a78801b) (w 0x5ec29a80a9188d 0xfec1d7800d1a3a 0x25a44a5892d024a 0x73c0f781f90402)) (q (w 0x1045008a6f143e 0x2c1ca81c10a0e 0x17a45988a7901ca 0xcbc0008a4714f6) (w 0x7547cc8368801b 0x17fc4b4812507f6 0x39453c821914be 0x2cc4500800b072a)))))) (q (q (q (q (w 0x45238a7b0bd2 0x36006807f065e 0x176c0858aa10c49 0x11040a78f9e8117) (w 0x1d9c42980c31cca 0x1adc6e2805b02c6 0x17a400689e90d66 0x2c1ca81c114f6)) (q (w 0x291c045894b00fe 0x280453c800101ca 0x29a424389e8801b 0x2bc435a81a50d8e) (w 0x70452f807f001a 0xe545008a790432 0xdb2006c0e50016 0x280202dc8511b4a))) (q (q (w 0x2a3a03fc0e5017e 0x1fc4b483fb2032 0x29ec0068001148e 0x3e147f084fa80ff) (w 0x39403f89e90117 0x341d9894b03f2 0x1d6a03fca010016 0x27e69c840f0a2e)) (q (w 0x1c1c4c2851709d1 0x1a54376869912f2 0x25a4092805b14d2 0x2540858a5f013e) (w 0x27a40ba84a7148e 0x40fc869d1e6e 0xe7c1d8894b00fe 0x39400687910766)))) (w 0x2e500800b072a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(2,66498963746530484617977989),(3,5172554243986944121212337986248756),(4,14631420108),(5,136345951928373),(7,1148554259925229769),(8,1581108),(9,15101255837),(10,100609676443681),(11,1108012516087816393),(12,314471832627739589806016340009),(13,59156649663194098976360092661241380869),(14,9076766473647597699204),(16,1148544913002537000),(17,515044718053547161499015979150),(18,14429528197),(20,1835104),(21,8449622216636043477197),(23,87970863423528),(24,8782545832198088765692615363829798),(28,4685909879624235917343),(29,7261984144513478249273217291558953),(30,140203236188200),(31,38388006850631809420754975),(32,16979599447),(34,8560081975006121230376),(35,128450951049373550557331463),(36,1013416031312806033),(37,96718751479049957876867101),(38,125904617898024),(39,2596462903819903224005941612896297),(40,927845989125062799),(41,21270224053622378788216300367035932713),(42,623991297720391897348741439529),(43,614085362284984117801203712145),(44,569500176397105868537657303093),(45,2393579379406506913671461357297686),(46,74357498019799896817729576),(52,2040001),(54,11363649242107862032389),(56,9799016488),(58,8523301065852458090536),(60,1044925283235307560),(61,936859236700397701),(62,9195003944),(64,127005338173480),(65,9731907624),(67,13490004008),(68,7379346223155702169641),(69,136352932225184),(70,74961702841846459052318865),(72,24483625863555102978187268),(73,1117016417613095055),(74,1876169),(75,923334691171475592),(76,1135043454197047361),(77,631419243914310372026976805012),(78,7084346956006177234985),(81,515044717463179285298995593348),(87,9335079445721493610551),(89,4422080338314117699579800034803847),(90,62871669679760696973426833),(93,62569327503859650416148615),(94,614090199279714842849350058170),(98,136354945867991),(99,103669226418631032005124134),(101,139103053660295),(102,139104932896993),(103,118211393167400),(104,569512871704780454913102643334),(105,945824880326294207710267711535),(106,77078356169947574479085725),(108,123708011225128),(110,419247151880939454853230208444748456411142),(111,262460819745340580137078677510),(112,11693429340264169392744137951289950092572754173969),(113,900801299199983656),(114,136352864411701),(115,1040457422702567571),(116,1491011),(117,15101173893),(118,2596462902913983654076760952406047),(119,314474552489409746191140593681),(120,74357498100874035959226408),(125,5111716931693436549965376409206837),(126,1148555910333448396),(127,10000425012),(130,103365100068916),(131,86321730297989),(132,140204712927447),(134,10000310324),(136,1220660),(137,66497856856305024539598900),(138,1044930230432989224),(139,10537312308),(140,14765039668),(149,720663361688338472),(151,136353804779617),(158,100615985537171),(159,1148518521837371432),(161,557130448407167381323044233351),(162,118211392823431),(163,1148536114761793588),(164,968374534258720808),(169,9408974508405980315688),(176,846811740411749174823963254806),(179,139104932667549),(181,136354811609175),(182,16711753911),(184,8080498149338322731155),(185,968376734893375635),(188,316951037510582242057031966758),(190,1013423726283423879),(196,7708078258839841491549495354630173),(200,837758051981418645),(203,2039848),(204,10000343080),(206,103363018915880),(208,1753174),(209,8080394567646874599564),(215,8458022326779099100543935393898502),(216,140202833838295),(220,62870636590030026458628232),(227,114852675792881974801506333),(228,1143985230362370113),(230,14362271799),(239,14161658060),(243,67102135271649454511538321),(244,5866771763054439981108),(245,255046176679795873351960272937),(249,9076834030390317596806),(254,1044945626281066536),(255,123708011634845),(261,8265145769249180598430),(262,136904768258100),(263,16980336836),(264,14093884498193632993367),(265,1148541614736146592),(266,1148544913740734662),(270,89464532510094128935411720),(277,1013410531606822940),(278,97867541938228),(279,95118829854760),(280,139104864624713),(281,90718635196456),(283,100062269603894),(284,1117012568382734481),(285,774709854475821097),(286,1026915284114505769),(288,1026915284114505781),(297,8377402724799867251619418779992086),(298,100617059360808),(300,855784545252982930),(301,100616522227752),(302,127005875298344),(303,1148544912062472232),(306,136902083084342),(308,819750800901324841),(309,1035927981531652137),(310,1035923583015108649),(311,126034796807881184953008164),(313,34894779011852227190011070858672609295657010184236),(319,2109551357672841624852033526038545),(320,1802387),(321,91820295004200),(322,314474552710815711071929016361),(324,128104984256552),(325,1843357),(326,110514207752337),(327,792724804889280552),(328,1044931881714614312),(329,1148544913942257870),(330,1148557008570081332),(331,1044931881714384936),(332,1044931881580167208),(334,1769972931565568044),(338,9408879935012694573097),(341,14362091593),(343,12483674284),(346,38688836253901174958448669),(348,864778000343506977),(349,126035239624308495621701677),(350,9798992004),(351,8458074321168365905515481684746257),(352,17047003262),(353,123705595330612),(354,8376927352196233098610075601387524),(358,100617327550504),(361,631412290081838163164841181236),(362,347129889647315481635238190767392911687720),(364,1071982619355644077),(365,103366039601204),(371,1035927981732978729),(372,1148555909259911376),(373,123708011675824),(374,37886689664686391772209301811915726876),(377,11363757329598632009769),(378,89467631891887675096342536),(380,12953460776),(381,15638011944),(386,136354408931537),(389,316950433490394291414176800813),(390,32038895664264827462058000),(392,11879702568),(397,129756265242800),(398,11879686184),(399,115457138711701986202050622),(400,950360136756658228),(401,12483698833),(402,1387177408666705956),(403,11879456808),(405,8228180198765087563912),(408,130870721258093759498199066),(409,21270224038767097505053928082387476500),(410,316950433342644675346402902038),(411,123709890871453),(412,12282388532),(413,12550823988),(414,12013690932),(417,8301967182756440096913),(418,127008962724045),(419,250085953045702788528489005064),(421,945882908765635709908103430191),(423,1148544363515273416),(425,76473118375285377283366964),(427,110513200742452),(428,76473745600619275146928169),(429,846774597487591476),(430,103365100077108),(431,9298010295745312423989),(433,1139536059782209623),(434,1396149973036613654),(435,126035239624308496091488276),(437,31133566489225747199598633),(441,11437445230550093045801),(442,104465886920854),(446,842263300809064500),(448,96718751479049957876768785),(449,1144050657679908961),(452,12617924660),(454,8301967165713405845640),(455,16980263069),(456,16980304029),(457,1144019320927789214),(464,114852675792886372512522269),(474,9408879935014238273736),(475,139100906020916),(478,138002199257140),(481,139100905775156),(482,4021840609816753848364),(483,1013430872370716805),(485,5172628536712198101752331728429097),(486,125909182554260),(487,32946918338680239438708780),(488,9335083923479846879284),(489,14765670452),(491,140201625485471),(492,140200014766132),(494,14094467124),(512,14765449268),(514,7785233146720233341073),(518,316950432198946540577253228575),(520,105015642783903),(521,123709689569486),(523,9408965512753544028359),(524,1148557007965905079),(525,1553800149451784236),(526,7084369465202650300469),(527,1148541614669004960),(528,5152281742740121736583994464714894),(533,1139536065151434940),(534,1148557007093473463),(535,864796144030818462),(539,16912449588),(540,96718788507646093580116000),(542,12617965620),(545,8043721781722605985924),(546,110511657312391),(549,9335174025162899816648),(553,15638241320),(557,15638257704),(558,1044945625609961512),(559,123709689569484),(560,125908510875700),(564,1139538263033618577),(567,1013427577661497477),(570,105559827742784),(572,14430011444),(579,3984960646211910934569),(588,122060220784775),(589,125905154768936),(590,824250550828695592),(591,127008492937414),(592,2576175539736011340463570250293277),(593,1035945575462789254),(596,16710942784),(597,97868145918004),(599,123708548587560),(602,76169411045731338307141684),(605,139100905914420),(608,136905774383158),(609,138555176222816),(615,1513259508011958288),(616,2596462901704984106054075324022820),(619,8560325195776761331845),(620,114362699792424),(623,9408974512256620175567),(624,1117016417613045964),(625,123709823770784),(626,15101255881),(631,11437553318590417354774),(633,15101313217),(635,8486371573100363235488),(636,37782510824075525559132180),(637,12282232968),(638,139103053660364),(639,80273543823400),(640,1135037413527888044),(641,9408956496205822722100),(642,123708011634728),(646,1013432525396377759),(647,215421213909605466986906886161),(648,140202833682592),(650,128452427041132916653998094),(651,14832746653),(653,1148544913673740328),(656,126457260597391),(664,10000416902),(668,9298167939327006572692),(671,7637857377803532640389),(673,1117010915222429736),(684,10067419176),(691,14610384314609596538926),(693,9076816019291618295955),(698,1139547610292166804),(706,140204713115863),(709,122060220711062),(711,12282159236),(717,968377283910877236),(719,10671546500),(720,17114595424),(724,14430085172),(726,100614239846440),(729,2576175538225075449395465035399212),(731,38388006945207401125904416),(737,13758963752),(739,871548476862227120910036631569),(740,864776898751209525),(744,77078319195374289580097577),(750,2341748979016412046027744003744239460510766531348294647852),(754,67706930159798051350413352),(761,708140088780875086135868735505),(762,9076766471448373223574),(770,16980385951),(772,97867273379892),(778,1144037465621446861),(780,5534631260843413930014),(781,257522661627091298389806456873),(785,255046176679795866753950859272),(788,8596957448203126874152),(792,140200551833772),(796,119860794851473),(802,15436906723),(804,770062177763965798916230144053),(805,106115490046112),(806,107598678045244540498288645),(808,16980582625),(809,140204712927380),(810,124805576818740),(814,16711745588),(816,1135011021691519029),(818,97868213100596),(819,130306893521044),(822,16980385985),(824,1076477972511776935),(826,2596462902913983654076761086853152),(827,67103500272163014149587092),(829,13208364209366676987945),(836,93393320049403090404974596),(837,2596440602763943589762162969780246),(838,14765596805),(841,2596405942860879737304711298285585),(842,15638257736),(845,9195003956),(847,1139548159443722414),(850,9408636702147627589684),(851,139102315061300),(852,990907380098187316),(853,9408979010358151995444),(855,9408979010354058264628),(856,106115691372716),(860,139101711098013),(861,990902429678821524),(862,1040437629076996246),(863,10738704534),(865,1044949476249747589),(866,14429716627),(871,89464237222577361335427080),(874,127557309030589),(879,136350113390724),(880,1135037413527748780),(884,1148557009710989532),(885,1648386740299874350),(888,2596398522474198902183388778930205),(892,1148544913673674942),(894,120955272724532),(896,8412706204992325353604),(904,9076870068535266394247),(906,250090184470570409514183761951),(907,7896012694752540540980),(910,14093889002891697963059),(917,96718788228421267012968465),(928,12819341489),(932,140202632208556),(940,93092785694959711948185629),(950,123709487816756),(969,314474552120375782775898505247),(974,34714232180086052610982115290339210779670706880544),(975,626473221542612510257459929129),(976,1032480683002375739525413904425),(981,1139548160517439645),(989,14093889002892771967038),(1007,1032480683002375749970774368297),(1008,3481897),(1009,1062972121566273712),(1010,1787965337157812228),(1011,15237542063728671211558),(1013,1823994134176776196),(1014,3318039),(1015,89464347903048400192700433),(1016,8043685748527271575685),(1018,1148544913002610895),(1019,3514653),(1020,3547445),(1021,1121526065158463652),(1022,1022575346974888866813080494109),(1024,1148557009711014095),(1025,10738647187),(1027,3456759802611396243640586916833859183545827332),(1031,140204712501300),(1032,3318043),(1034,3416349),(1036,139647976980532),(1037,3547421),(1040,3514655),(1041,3547423),(1044,96718751479049958212427805),(1045,89767428043307229095829545),(1049,3449129),(1052,126035017979635242799349786),(1054,1783483730447679532),(1055,1819512527466643500),(1060,7674624745370176069774),(1070,3547447),(1071,14942340130748496445506),(1075,123709823656081),(1080,3547457),(1081,76170886951906917381406919),(1083,2596462902913688551228468728619046),(1084,3318085),(1085,1049454175321366676),(1088,3449161),(1089,11363649245956354228265),(1091,96718788372538105295929375),(1092,1044949476249731217),(1096,3318105),(1098,140204712624301),(1099,3383639),(1101,1116968033194614833),(1103,3514711),(1104,97021019962561846709772319),(1106,38387195256937462955900969),(1107,125357748543540),(1115,3514721),(1119,3416421),(1120,3449189),(1125,3449191),(1126,3481959),(1129,4095636594410358423596),(1133,14698127508),(1136,11007057972),(1143,15101296785),(1144,14093884498192089227295),(1148,38388006850631808145678353),(1151,15369732229),(1163,14647106643980540108804),(1165,136353871487108),(1173,21270224056100978138143382098443239432),(1182,26296534901074886576562205),(1190,135254360244371),(1194,120960373202996),(1197,8412620619003259420724),(1199,7379517371482253041727),(1205,1135030266232430748),(1210,110511657099316),(1215,1134992872366907445),(1218,1148545462221480112),(1222,1035942826683719814),(1223,126038633730647414276530217),(1230,15101100189),(1235,419250309122047034703644909542538930888724),(1236,887312490618208308),(1242,14130782456952109105200),(1247,14765711517),(1253,6287839163020111044943508718927876),(1255,118207835955252),(1256,139103322169396),(1267,15100682335),(1272,126034354072493372836585513),(1284,136354073264332),(1288,136351724003460),(1289,84672462872628),(1290,11437373174605322534943),(1292,316950432715576977328081018912),(1293,9150634525732254580777),(1296,136349240836228),(1297,96718788372538105765789725),(1298,139102986592444),(1300,140204712886445),(1321,126035017979635242799374362),(1326,14905541226988472623148),(1331,14765072517),(1336,1148544913673478303),(1337,118210989957172),(1339,125908846616709),(1344,140202430685341),(1346,115457138711705835902058558),(1348,14765711412),(1349,1148536116574019782),(1350,3383607),(1352,3416445),(1356,140203706269907),(1359,140202833682591),(1360,16846127252),(1361,139104060407956),(1362,11437373172956055117855),(1364,1148539965200285846),(1366,3383679),(1367,999917328803684502),(1368,2596462903820604222816333502840863),(1375,123705729663112),(1377,140204712886460),(1379,314474553190408538990240464925),(1380,16711688264),(1385,314474552489432272435614580767),(1387,64987179143083960426365063),(1389,8523251546600273862791),(1390,945824647734861876),(1395,160950945671151468505186172948),(1399,135800693096500),(1401,115457138711704185023766583),(1402,21270224085808818997929907575645798420),(1403,2596462902913688551228468929945641),(1404,2040009),(1406,135802303709236),(1408,123708817088660),(1409,16979828788),(1412,123709823721632),(1415,16644218932),(1416,124826313813698317728014367),(1417,262470492037476332793191841836),(1418,2040023),(1419,2039991),(1420,12617670708),(1427,1148522370866495638),(1428,119860794826885),(1430,9408969986661927780404),(1431,139100503121972),(1432,139654620700759),(1434,139102315061396),(1435,9372053975568166846516),(1438,3416373),(1446,123705595445384),(1447,123707340349576),(1449,3383655),(1452,116010759012502),(1454,9335052421375286984858),(1455,57429880105953286979477646),(1456,2596398512802681696328759917281321),(1458,2089209),(1459,140202833739935),(1460,123709756276891),(1461,9298230997419579539653),(1465,136352864411735),(1466,10738704520),(1467,139103322128532),(1468,136354475868247),(1471,316950433490362739825284775965),(1473,2596457951153752716569418014162964),(1474,14020097521897922011165),(1477,905310946343420049),(1479,58035486799474759088373812),(1480,2150190453584401461496005454520324),(1481,2576175539735826751410799137669158),(1483,11437553318590417354790),(1484,316951035850177090650282180640),(1489,135254830145734),(1494,11437553330685045162015),(1496,314474553264218049226603929629),(1497,11363716799950899028004),(1500,9076662876008936013876),(1501,9224480046622017282231),(1502,89464348029142593159110694),(1503,2596435660675377504125681800609821),(1507,37783433390982034291671069),(1508,316950431387276289435437924384),(1510,1108012517295775942),(1511,130857454665901),(1512,7748434234164989026331),(1513,11437373174605322436639),(1514,140203236450511),(1524,126035239624308496091488292),(1526,1148557009711120574),(1528,2576175535806817837663254319800352),(1530,2596457949942945193948532865024032),(1532,316950432973831394360215969809),(1533,129359785628248726321930260),(1538,110511657296005),(1544,1044961022799355956),(1545,389300641935207681905832873525591345864708),(1547,96718788372538105631416337),(1549,15101288500),(1550,287228385538451353318900097044),(1552,316932297389270077608584019990),(1555,1013430326641557663),(1556,14430011540),(1557,115758484614792717451845673),(1558,1144014365272825887),(1563,16712122569),(1564,116009483796532),(1566,12282265652),(1567,16712122597),(1571,2150128559605231334346751075393563),(1572,2040039),(1573,1144019871287582878),(1574,123709756276895),(1580,83022322901044),(1588,1044958822098567304),(1590,103367511454560235886788630),(1591,123708817088564),(1592,140202833731744),(1596,139104999022653),(1599,123709957988512),(1601,389300641935232441916208542080267184160785),(1603,10738647173),(1609,1108003719927685270),(1615,140204511650014),(1616,125733008169389994585333777),(1617,995397782834741403),(1619,8781663611061588770958),(1622,1031448572636569773),(1624,124825428261902436262141993),(1627,314474553190408551085539557407),(1630,968384431541878919),(1633,963870386419851397),(1636,2596440602764017376740107142537238),(1640,114852638899398225093468220),(1644,8486484173537817460935),(1646,123709822853153),(1648,136900204724276),(1649,1116963634611494999),(1650,14093983877),(1652,93091014645392451370721300),(1654,115457138711705835902189630),(1656,9298059818841827450941),(1660,140202833838287),(1662,1026930676136566916),(1663,287228385649131817761157406740),(1664,1032480683002389265717458804777),(1665,139104060145821),(1668,11843278096073809510436),(1671,1148557009710989502),(1675,1148554259388358860),(1682,114856106887287382635020348),(1684,7416370328338242347144),(1685,139102315454665),(1690,131406069620886),(1691,62871559003799854209179781),(1696,7708107969703015867665382482886701),(1699,9150553446643297149060),(1701,37480722203628425615786028),(1704,2596440609413220087604108717195295),(1705,136354543149262),(1706,13758783636),(1708,107598678076773038438522948),(1709,108312969494662),(1713,1148555359436914878),(1720,14905446623357811671084),(1727,1148554258851373191),(1729,49186425787276915460773513362661474312),(1730,1148544912062988454),(1736,4685909879623765975069),(1737,136354073288905),(1738,1026936177184374916),(1739,13134545706772720951337),(1742,4686035998006323879967),(1744,16980385952),(1745,8412697197792869286036),(1747,1459226207484157956),(1748,2109531549725444853037173026586632),(1754,108202698242201285109932073),(1755,14093884498192558989367),(1761,2596403464562838815329111993745430),(1763,123709823721629),(1766,136354877857879),(1768,17114833101),(1769,140202632143007),(1772,1067478469435760772),(1773,11437445232199360462895),(1776,7674638256168252850309),(1779,15101173920),(1782,4219246330294658346999938901147780),(1788,139103322013844),(1799,136348099903575),(1808,10671497351),(1809,2040037),(1810,15101313169),(1811,108202919607636519910301769),(1816,129757876101284),(1817,115457138711705834291388478),(1820,104465886789671),(1821,17114800357),(1829,123709957939360),(1834,123709823754400),(1835,14094508165),(1841,127008023134343),(1842,1108012517094449353),(1844,17114521759),(1846,1013431976714690720),(1848,140202833731774),(1852,14610298723676822274079),(1859,4706088549684563984937588671193284),(1861,136349979156614),(1864,140201625632927),(1869,139101711081605),(1870,314474553190408538990576066592),(1872,140202162643145),(1873,9408852908469007302810),(1876,140204712927451),(1881,1108007568822427798),(1886,140203236507859),(1888,140204712960220),(1890,67),(1893,17046683745),(1895,13221675141),(1898,16712007863),(1900,136902620020800),(1904,1013431975908999325),(1906,1013431975908974737),(1908,314474552821352054828417941533),(1910,2596452998182788052430182181765142),(1913,139103322054813),(1920,123709152665801),(1927,1013406682913554568),(1933,140204712976574),(1934,14905469169393964777511),(1935,419247152002633912475140212972383449022470),(1936,123708011692208),(1938,123708548587677),(1939,262463237744553761983627837444),(1941,255046176679795867854066466838),(1942,1396163716931960851),(1947,136353804632183),(1952,515044718053547153251739172996),(1953,14905446628856175190060),(1958,107598678076772488547999780),(1960,15100780691),(1962,14352044306644888551455),(1965,1148541614467727495),(1966,107598678058758090038738980),(1967,77078245480481431196590214),(1970,3062960798467169325983717952733216),(1972,96718788498638893922623505),(1976,123707340349588),(1982,1117016417478754461),(1983,9408956494009484419229),(1985,1117016417612955807),(1987,1148554259388268703),(1989,124825944730198056974729238),(1991,127007486189734),(1992,17047486590),(1995,8597146621932096512134),(1997,846786653651258483701507989526),(1998,1148554259522642124),(2000,13758963869),(2003,16845930644),(2004,8412661166796424061076),(2005,631419546219547743431612039302),(2006,1117016417277452492),(2007,2576175539736011340463570250334263),(2008,1117016417411268767),(2009,11437373174605322559519),(2010,126456051982423),(2014,1108012515416318085),(2017,1135037413527748797),(2019,16979828883),(2023,1148557009710866622),(2025,571997215223580456966013124756),(2026,11363757335096324431892),(2028,15235514516),(2030,1116979574845399063),(2031,1117018058960478249),(2032,136352931922057),(2036,1117018055470555173),(2037,118211393167519),(2042,316951036920110767672687640608),(2047,9408843892472384053320),(2049,123709823778973),(2053,2596462901098639416655118619508756),(2054,1116972981668618372),(2056,3969848465594599379602773812884663590067707940),(2059,1029997548557217048855180664870),(2061,1044949476249747591),(2068,139104865722574),(2072,14905446628856040898589),(2074,1026935627428962436),(2078,125908712800453),(2080,396186151126750249011279896612),(2081,11363649245956488470569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2732223 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ab43f58f1d0f75 0x89c07b80430efe 0x332433a88690452 0x12c5df83331fea) (w 0xfac19781e1074a 0x123c80d400d8e8e 0x10e17d85c303be 0xe5c02d8e6514d1)) (q (w 0x10c7d081df0746 0x1cec6c98039024a 0x236c4b48a210e62 0x42c74d838f1f8e) (w 0x297c006894b0d72 0x287c53c80e5012a 0x109c1c18b3114de 0x291c53d85e90016))) (q (q (w 0x189c33a407f8002 0x1d141d387771f5e 0xe0c59883eb00fe 0x29ec2f4800b084e) (w 0x17203fc001148e 0x116c12e837b059a 0x404298409f8ece 0x28a05fc0b10153)) (q (w 0x70c30a85ab0472 0x43c51080b10396 0x4032051c1ed0202 0x3f840aa407780ee) (w 0x4cc09e810b0163 0x2d7450440c183ca 0x2ec453c80cb1a56 0x2d641ef81bd036e)))) (q (q (q (w 0x288412d80bb06ea 0x15640ac815b0202 0x3942f48b31010e 0x25a40998001148e) (w 0x27a453d800b1b22 0x5c81440bb80fe 0x2b6c15e868d1cae 0x9340d740178ece)) (q (w 0x365c7a6827909e2 0x22fc11187470d06 0x634064862a8187 0x15c40af82770b62) (w 0xdfc2b280f30486 0x30c5348767002e 0x2e141ef80f514f2 0x20cc45b867519d2))) (q (q (w 0x1c8c40a8b3d1522 0x21ac436886f065a 0x2cc41848c170de2 0x129c2f484270706) (w 0x25a409983a503c2 0x1fc4f48a7b1b22 0x297c05d82230016 0x3940008a47012a)) (q (w 0x2bd41ef80a2802f 0x24b40428b8b01ea 0x36444b48133002e 0x18840c081e1074a) (w 0x17a400584270706 0x1d1c03f89e914f6 0x4523809514be 0x28941c7401781ca))))) (q (q (q (q (w 0x29e4051c3950bb6 0x3044b48d9d0072 0x27a407280171296 0x5e0058a7b00fe) (w 0xabc504838b16b9 0x1a7c51487311d22 0x37443c18ac30dd2 0x10404c407f9ba6)) (q (w 0x19145dd82ae8133 0x77c37a8ec11452 0x3c6c7e78bed2052 0x2ee6e887830ec6) (w 0xe5406a8d5112d1 0x291c2ed8dd11586 0x14f45e783d68187 0x1fe03f90290de6))) (q (q (w 0x2c4c7a1877b178d 0x3dc0b440c990be 0x1fe440d834d031a 0x23c40881c7120e) (w 0xcbc0648f430d92 0xf9c2dd83a50e8e 0xaec1838ca0811f 0x16ec197808f0193)) (q (w 0x222401686de811f 0xc9c2aa80570372 0x23c02bc92d03da 0x15fc664833507be) (w 0x29bc50f85e30bce 0x479b8a470132 0x25452f800b13d2 0x1fc53c80870352)))) (q (q (q (w 0x39417d85c31f0e 0x376c53440cb802e 0x1fac54682d5107e 0x89c11480f50ef6) (w 0x47c09388690486 0x2fd45e484f9178e 0x29bc50f8cc91446 0x3cdc52380990c42)) (q (w 0x1d1c4f4832f0002 0x252c1d2809514be 0x3e1c03f8a790016 0x5c07282fb0b86) (w 0x120448b8f8a81ab 0x1e5c26c822911fa 0x1de42ae8d9316fe 0x291c04c8a1f0b32))) (q (q (w 0x27a419780011e6e 0x39404a8a5f0e8e 0x40e2dd800b074a 0x29a403680f7100d) (w 0x358c42e87f906ce 0x18ac3c488bb116a 0x23c283852f1412 0x29bc50f883d0206)) (q (w 0x45238099002e 0xe9404a8a5f065e 0x29e42dd80e50b86 0x27a41f083e707be) (w 0x291c04c80c90016 0x2c4f4832f0002 0xf7c02b8a790b76 0x3e1c03f80cb01aa)))))) (q (q (q (q (q (w 0x5c04385c305f6 0x15e4a581a901ca 0x1b671080a902b9 0xc24496808503da) (w 0x2644a580570de2 0xcbc0008a470016 0x39404a8a5f13d2 0x55c60286de80af)) (q (w 0x39402b810b03ca 0x252c0618a7880af 0x15c4b482b5081a 0x3cdc5238099002e) (w 0x2c4f4832f0002 0x1b7c239853e80af 0x3e8454081571412 0x24b44a589690216))) (q (q (w 0x73c0f181e103b6 0x39400b800b00ae 0x56407880a880af 0xf417d84d71422) (w 0x15c3b18001010e 0x40a201ec0e5002e 0x18c420c8895085a 0x2fc06b407f8176)) (q (w 0x23e09981ed02aa 0x1e740d585090b05 0x1c6439089070316 0x2fec5c187f90fee) (w 0x2264435874719d2 0x30e1d2822317d2 0x1ec4b58f971111 0x1ee2aa868d08e6)))) (q (q (q (w 0x244483881b0319 0x2460d680ad0f3a 0xd040488a1117a1 0x48c03d82bd0aca) (w 0x3dc07c87e5006e 0x224c26780c301ea 0x17ac73c8f550c56 0x2142aa808f12d2)) (q (w 0x288c21d892d05fa 0x21ac40f88b51ed2 0xe942dd8a1917d2 0x29bc50f894b03c2) (w 0x452380990c42 0x88c0058747094e 0x39404a8a5f007a 0x5c02b807f14f2))) (q (q (w 0x28240b882bc811f 0x852048c48d092a 0x29a450880911fb2 0x34042d886830d1a) (w 0x452380990fbe 0xe9c01e809514be 0x5c02b807f14f2 0x23c7d0810b0016)) (q (w 0x28440aa409181ca 0x7dc04285551a6e 0x305c21d892d05fa 0x25a40ed809110d6) (w 0x23c1d3810b0182 0x5c01e807f14f2 0x4523800b0132 0x55a005c05701ca))))) (q (q (q (q (w 0x6a436f86190152 0x280452a80d9040a 0xf61458a54802f 0xe1c1af80170725) (w 0xbe4175866d1e42 0x54c500800b14aa 0x28040058a550cda 0x3e7200bc00b007a)) (q (w 0xf631b863d09ea 0x20c78780bf02ad 0x3eb202bc1f1064e 0x7c45b38de7189a) (w 0x2dc6a98634811f 0x20c7878057037e 0x7744968557064e 0x29e40478a7b1dd2))) (q (q (w 0x27a453781f10c0a 0x15e0058a55002e 0x18c023c243008d 0x3740228485014e) (w 0x11a031c64708a6 0x3741488485014e 0x24b46ca864708a6 0x1c403e80830aca)) (q (w 0x28dc1978a1f00be 0x3d442c82fd024a 0xacc10d8fd501ee 0x3ecc42a8b3d1766) (w 0xad40208a790e8a 0x15c4b4893d074a 0x452389e9002e 0x297c7958a68808f)))) (q (q (q (w 0xa3c031845b0486 0x287c101892d0532 0x494197800b14aa 0x2cf45d9821b10b2) (w 0x45238fb310aa 0x354a031c9e9002e 0x3e7431d86370a82 0xacc02380631bce)) (q (w 0x3f545d98a7b01ee 0x29e459e87450faa 0x24f4020885505fa 0x15c4b482b51f66) (w 0x5c0008a47074a 0x2c52a8a3713d2 0x68c7d68634808f 0x7ec075802d1f06))) (q (q (w 0x18e085899d0b9e 0x1b7c5a68f5100e1 0x1f60058a5500c6 0x2454478803d14f5) (w 0x1f44b48fb310ba 0x173c4ce8da114f2 0x291c023894b03f6 0x27a40058a550002)) (q (w 0x5bc33b4047802e 0x15c03e894a8123 0x11428f867080af 0x10417e821b16d6) (w 0xe9415a893d1766 0x1167d98855167a 0x29e47ce88f114f5 0x252c0fd8ef31dc2))))))) (q (q (q (q (q (q (w 0x170c52f8747008a 0x154426684d9012a 0x295402382fb010e 0x3ecc42e89150016) (w 0x27a400b805712d2 0x13ea00bc001148e 0x1160f88f710332 0x5c005850514a9)) (q (w 0x41188a46808f 0x18a414b4057946e 0x312c3c982fd051e 0x28040008a4714f6) (w 0x1dec3fe407d92d2 0x389c33582e101be 0x19041a8884716a6 0x114c1478a5f0436))) (q (q (w 0xac418e832d0cfe 0x1d8c09f837b00ba 0x120c1ba83df00fa 0x29a46e6803704b6) (w 0x56404f80f50152 0x45238a6f0ab2 0x73c022896906c2 0x13ec0fd894b074a)) (q (w 0x28040058a55002e 0x320a02ec745008e 0x24542de83071046 0x23c42f88cb70f26) (w 0x3f43e5407d87e2 0x8bc14783711ce2 0x1d8c7ce8749063a 0x2844075807d14f6)))) (q (q (q (w 0x29e43a2805d0236 0x24b44a583a500ae 0x13ec0e7820303f6 0x45238a6f143e) (w 0x25a451b80471402 0x2c52a8017008a 0x17cc5298b1280af 0x16f418083071046)) (q (w 0x1e4c48a890d0b6a 0xfc44788cb70eee 0x1761d3874503ae 0x4fc1508ca30ae1) (w 0x7ec4a5805d14f6 0x3cc0ab8a7902be 0x4b41a0892d16ee 0x1c404181010aca))) (q (q (w 0x287c022896900ae 0x29540008a4714de 0x11c50080170016 0xdd46258240808b) (w 0x254054825b08ba 0x3b3c0ac84af169e 0x29540438c69002e 0x11e02282fb0016)) (q (w 0x4fc078831d1f55 0x404f80470ec6 0x154426c82fb002e 0x11e0058a55008a) (w 0x31a402384731421 0x5c022808705f6 0x267200bc00b14aa 0x8a01ec5cf007a))))) (q (q (q (q (w 0x155c43382d90126 0x297c49686e30652 0x410c1798c130f7e 0x3e459e8821122a) (w 0x307442a885b10ba 0x25a409283fb154a 0x1ddc1d985e11f06 0x379c53c84f30e8a)) (q (w 0x29bc50f82050cda 0x295400b8001148e 0x24b2011c94b0016 0x7c410189690a1e) (w 0x2c52a8001148e 0x226c8054045802e 0x3d405487450faa 0x36840ad815714f2))) (q (q (w 0x8c50083a5008a 0x479b89e91296 0x1afa023c00b14aa 0x2c52a804703f6) (w 0x2cf45488188808f 0x13bc6d0885514f2 0x252c0118a01008a 0xcbc0058a5514de)) (q (w 0x11c08d828b00af 0x29544f480011e6e 0x3e7427940478016 0x24b202ec2051bce) (w 0x379c1848f9d1c4a 0x45238045127a 0x28040478969002e 0x1160058a5500ba)))) (q (q (q (w 0x1144a581fb0079 0x2c52a804714f6 0x244504403d93d2 0x8c453c40459f06) (w 0x28044b4892d11f2 0x291c10281f10406 0x2c52a80170002 0x2ac3728514808f)) (q (w 0x18f43ca852b079e 0x16d42de8a91131e 0xac448689110b62 0xf7c3588e331562) (w 0x3e0c330896909ee 0x13cc6f3864b0bc2 0x1a14241803d143e 0x29e43bb83b30e8a))) (q (q (w 0x452380171b42 0x28dc4a58a69008e 0x1c653d800b14aa 0x8742da85bd0bb9) (w 0x340441980d319a2 0x21ac4368aad1522 0x7747b485b710d2 0x1ddc0388a010612)) (q (w 0x368453c87450766 0x2c52a8a6f143e 0x1a140008a471662 0x252c53d8a69008e) (w 0x1c651b801700d6 0x2ab478f86e70f7d 0x12e4442887f0ff2 0x3d401b856f08c6)))))) (q (q (q (q (q (w 0x299c2b883df0112 0x17842d384fb09ee 0x18f431b861f0a56 0x29bc50f8fb109c6) (w 0x120c598800b14aa 0x1ac3428001148e 0x11c01e8017125a 0xde51b8a7b14d2)) (q (w 0x1f8a03ec4f70079 0xb442798d530c5a 0xdc03e86b10e82 0x1f54500864b0cc2) (w 0x29e43a283b30eee 0x291c49680710082 0xf40058a550002 0x28dc4a58a7b008e))) (q (q (w 0x1261948048806f 0xdc00588ef14a9 0x1f60e9803e80e3 0x2ab429486e319d9) (w 0x2dc47e84a307be 0x33440be86030686 0x4cc03885b11aa6 0x1d141d9807d12d2)) (q (w 0x291c5988da114f2 0x252c53d80470002 0x1245008557146e 0x2c52a803d006e) (w 0x11c3ea8e0e808f 0x291c01b80491402 0xf40058a550002 0x38c4380403794f6)))) (q (q (q (w 0x284435e82c905a2 0x138c31e8a6703be 0x81432584fb1bce 0x11e0058a55007a) (w 0x225c44187291f35 0x20bc08d8b3d13e2 0xbf417a90411062 0x3f0c11186870e16)) (q (w 0x148c28e8bcd14be 0x379c6a985e10c5a 0x5c0008a4709e6 0xf43258767146e) (w 0x11c0058a55040a 0x8c453c83b31662 0x24b40358001148e 0x9ca023ca37002e))) (q (q (w 0xc9415883c507de 0x23fc718821b0476 0x297c2d885b50b7a 0x2cf454887a119a2) (w 0x21a443586c7155a 0x7743ea8f690b6e 0x24b40238a010612 0x1d145988017143e)) (q (w 0x8c453c87770766 0x29ec0008a47146e 0x1c60a18ada808f 0x5546aa805f1b05) (w 0x1ee41ef80710152 0x1a1c3d08831121a 0xd142f08a5f0446 0x1d9c598808d0c6a))))) (q (q (q (q (w 0x25a461381330eee 0x1f542ab83b300fa 0x29ec01e80491402 0x28dc00b823114f2) (w 0x11c1018001148e 0x2c52a894b006e 0xd2c19888d280bf 0x2ab467682b102be)) (q (w 0xf7c20881c510e2 0xd0c05b890711fa 0x354c66885070c06 0x25a4099805f0b62) (w 0x12450087d500fa 0xecc3bb80470406 0x198c1188a790e8a 0x291c53d8b31006e))) (q (q (w 0x28dc0058a550002 0x295201bc94b007a 0x20c2023c00b00ba 0xaa02ec6cf131e) (w 0x18da015cf9d0bee 0x77c75185710322 0x1d242a582a11412 0x17452f802b0c66)) (q (w 0x252c1d2803d011e 0x5c1848a3700d6 0xdc67c80471402 0x1a14015c00b14aa) (w 0x20e202fc017146e 0x91c5c883c5188e 0x1e6c25c827d0a66 0x118c54888811066)))) (q (q (q (w 0x21ac43682230442 0x1cd43ba8a1b195a 0xac41e5843104fe 0x1d241ef87c7179e) (w 0x18042a08e710de6 0x23c6a989690a0e 0xf43b18a6f143e 0x1a145238483074a)) (q (w 0x5c1848a3700d6 0xdc0238a0103ba 0x29e43a285b11296 0x2954534805f0b9a) (w 0x389202fc0010016 0x24b41018de71f3a 0x2c52a805f00e3 0xa4c52f405f806e))) (q (q (w 0x5c0158cf90d0e 0x295402f8037146e 0x3fa413f402b8016 0xf7c174867f0d1e) (w 0x18042a08e71193e 0x74c1d28a37002e 0xf402f8a7112d2 0x11c500800b14aa)) (q (w 0xaa023c94b006e 0x2c52a80471aa6 0x2c52a803700e2 0x3e0c73680448057) (w 0x25a452f813308ee 0x29e41d388f900ba 0x36842e7899d0216 0x1ac0fd8001148e)))))))) (q (q (q (q (q (q (q (w 0x280400b8309146e 0x2c52a802b03fe 0x1a1453d8037807a 0x11651b801714d2) (w 0x8ac7a884050ae1 0x7ec0c084dd000a 0x2d32002c10b133a 0x11e099813d00ee)) (q (w 0x1402388db0c3d 0xac01e8ee50216 0x2c52a85570002 0x11e022892d000b) (w 0x3e0c05b884903cd 0x3df465b89690266 0x11c02ec5b10ba6 0x291c022892d0aae))) (q (q (w 0x368453c83a70e8a 0x7fc500800103f6 0xf40058a550056 0x1504221404594f6) (w 0x42c031863501f6 0x368401e81ff133a 0x2c52a802b03f6 0x291c49688f912d2)) (q (w 0x40fd8da114f2 0x5c01581ff1402 0xf453d800b14aa 0xdc1a28fde808f) (w 0x3e0c2fc8045146e 0x29e452388f912d2 0x280400081fb1b42 0x5c01e802b03fe)))) (q (q (q (w 0x24b453d800b14aa 0xdc2e78046806f 0xde0058a550056 0xdc2ab805d000a) (w 0xe9c3a28a4714f6 0x40fd8da114f2 0x295401581ff1402 0x3e72002c03d0016)) (q (w 0x7ec00286371caa 0x173c0058a550056 0x160058a550056 0x55c0288b5f04b1) (w 0x297a015c133080e 0x77477440378eb2 0xf40118a00807b 0x24b45238b3114de))) (q (q (w 0x7c46d08a791296 0x29ec000800b14aa 0x25401b8b00807b 0x1f5421d886b167a) (w 0xac500830903ba 0x27a47258f830c06 0x368453c83b3007a 0x2954002801703e2)) (q (w 0x252c4968a7b0016 0x2d8439186748057 0x297c1d2830907e2 0x10433680951402) (w 0x140058a55002e 0x291c53d85f11662 0xac4b481d10002 0x27a201bc92d1296))))) (q (q (q (q (w 0x2804102808b0046 0x25a401b8a7911f2 0x295400280170056 0x291c5988a7b0016) (w 0x392a011c92d0002 0x140058a5503f6 0xac7d08f828057 0x140058a550046)) (q (w 0x23e47928a008057 0x3bcc53c802b12d2 0x295400b892d0046 0x291c53d80050016) (w 0x21403640238002 0x29540118203000a 0x49402b402b8016 0x29ec4f4802b12d2))) (q (q (w 0xde0008a471662 0x25a4099838d1aa5 0xecc0248a0100fa 0x252c53d8da114f2) (w 0x21401b8001148e 0x29540118203000a 0x142a9863d0016 0x2c52a80230406)) (q (w 0xca41958f7c806f 0x36dc5008e4b1612 0xfec552885d122a 0x368453c8005010a) (w 0x2c52a80230406 0xac4b485f1006e 0xf60008a4714f6 0x55407a89a71d15)))) (q (q (q (w 0xbf417f8d371422 0x1fe454884331a82 0xfc448a890d10e2 0x28041d387d511e2) (w 0x25a401e89e903fe 0x1d143bb80370056 0x2141018da114f2 0x287c53d80230aa6)) (q (w 0x5c0008a4714de 0x8e0058a55000a 0x24f450082050a21 0x29540008a4713d2) (w 0xae01180050016 0xf7c3f08e391779 0x31a4573884d0cfe 0x297c2b6822319d2))) (q (q (w 0x5c07a814d012a 0x252c1028a01074a 0x295400285510c66 0x25400240378016) (w 0x21ac231826e807b 0x1a5c2188fa714d2 0x137c1ef87c70cfe 0x18cc6a98e710de6)) (q (w 0x297c1118a5f0aa2 0xe940e88037007a 0x1fc53c87450ec6 0x81450083090056) (w 0x252c54f8969002e 0x2c52a80050046 0x3cc75e826c806f 0x53c0a8834106f6)))))) (q (q (q (q (q (w 0x328c01b80731fc2 0x1d24319829f0542 0xc2401587630aa2 0x25a400b82051402) (w 0x2c52a8005153e 0x3c0201bc0231296 0x2b9c1ef8b270e7e 0x7441118b0101ea)) (q (w 0x3e742378a11074a 0xc240158001006e 0x25a400b82051402 0x29540028023153e) (w 0x3a1a00bc94b0016 0x297c351846d0526 0xdc7ce8601002e 0x8c00285510002))) (q (q (w 0x8c288800b14aa 0x1c40058a55000a 0x5e0058a550046 0x7ec6e38f7f1c95) (w 0x29540028023002e 0x3452d40058016 0x299453684a9012a 0x146248fb501d2)) (q (w 0x3603489fc8017 0x280a00bc0691409 0x1a44fc402380d2 0xde04a8a608057) (w 0x343a01ec06912b1 0x1161ef895f1ffe 0x31342868c7f0011 0x2be451640479bce)))) (q (q (q (w 0x298a024c4c30ca2 0xd62028ca3b012a 0x142ed8d0307aa 0x15e517893f0da2) (w 0x17661f8c37145d 0x18c202fcc3f14c5 0x1b673886f3179e 0x1c66248c371461)) (q (w 0x1fe45f901113e1 0xe5459a85db1449 0x367401c810b14d6 0x14624896700b2) (w 0xe4051893680b3 0x1458b89571b22 0x1a8436887fa8073 0x2c5c4f681eb14c6))) (q (q (w 0x29b400081a114fa 0x20e00282c11892 0x62044ccfd0579 0x1d1c243872d18f2) (w 0x8c23a86ad0ed6 0x2b2476c84a9002e 0x1ae44a34023800a 0x29b4535800b00b2)) (q (w 0xd840028c491462 0x2e00081a10392 0x312451884c1186d 0x16c033891680b3) (w 0x9ec1cf8567061a 0x88c3418487056e 0x20ac3e9804f0032 0x5c23a824b114a))))) (q (q (q (q (w 0x684762800d0952 0x2b2400081cd0e8a 0x154536400d800a 0x6a00cc0051892) (w 0x340434488c51062 0x88c34190430062 0x92c1428a7500a2 0x340e483a70032)) (q (w 0x6e3c880010342 0x2b2476c816d13a9 0x1a843568a2e8063 0x1e7a027c2371daa) (w 0x276c3c18dd1008a 0xfc4111827e808b 0x255c49189e1039e 0x18144778b171b42))) (q (q (w 0xe5433f82650106 0x334215844b015e 0x1426180690b9a 0x1560008029094e) (w 0x14c2d88cdd17e9 0x1d141f58b930faa 0x14e12583a7065e 0x259a023c1f1008d)) (q (w 0x146248a5b0e2a 0x2202dc0010342 0x19e6e888011d52 0x3dc07c82bf1e4d) (w 0x20c41f683e3049a 0x1fbc13f8623068e 0xbb4491806b0612 0x3b140e781fb0406)))) (q (q (q (w 0x68424189e5074e 0x278432082230002 0x20e0028c4913c6 0x77c2df8b691d45) (w 0x20c6f38c710012 0x65c002408392ae 0x2e5c39886488117 0x14402e87d50eee)) (q (w 0x92c1d3832f000a 0x14604587910032 0x1f544788d011219 0x138c209408d874e) (w 0x7ec31b85f72006 0x2460fd8c71066e 0x1ab4624800100fd 0x1fe3418223000a))) (q (q (w 0xfec30d80c718d9 0x49412587510be2 0xc400680228127 0x40d080050b26) (w 0x1a14049400d8116 0x233401d84750906 0x216459e88bf0fc2 0x92c01e8bad10aa)) (q (w 0x12a40d08265008e 0xa4002801700d2 0x360458001001a 0x5e2c98c371db1) (w 0x19c1b585c90985 0x65c03484a904ca 0xa40488e3b0056 0x40d08757002e))))))) (q (q (q (q (q (q (w 0x369a006c005001a 0x23046cb8f4d003e 0x21e46688b831206 0x38cc1f28a5d0b66) (w 0x3404185890d0422 0x7e02b8a38802f 0x25401b81671289 0x21a401d804b003e)) (q (w 0x2cf445f87e1119a 0xdcc42a8859151a 0x164c04580050016 0xfac00081a10bd2) (w 0x276a005cecb001a 0x14f427e401f962e 0x1a0c3a3807f131e 0x1461b87311a56))) (q (q (w 0x11a40f68dec8047 0x248c17e80850aaa 0x8c4358c170876 0x34ac20e893703c2) (w 0xe439886b91cae 0x1ab476a89eb186e 0x2c02c804f003e 0x3b2c2c9808b084e)) (q (w 0x40d0800d0392 0x134400b400b800a 0x13c11186410d06 0x1ddc00d83a700b2) (w 0x17a43a6800b0e8a 0x142c98ecb0392 0x22c00081a11d8a 0x154045400b801a)))) (q (q (q (w 0x34942b840178016 0x186c07a8a910e3e 0xfa467f86c710aa 0x1cc4350865b1f66) (w 0x298c160896d0e5e 0x120c342805300be 0x3ed4045801906d6 0x1e4462481a1162e)) (q (w 0x11c00683a70e8a 0x40058029002e 0x23bc491401b800a 0x255c65b88f90b62) (w 0xe9c023801b13da 0x22c0d080170e8a 0x2c0148b17001a 0x12200bc0050002))) (q (q (w 0x6e00b80050016 0x68400c836b00a1 0x1e4400b80010116 0x66006801b074e) (w 0x11c341808d12ad 0x644f68059009e 0xa458b80170036 0x40d080050016)) (q (w 0x28e2005c00d0116 0x3461b8a2f008a 0x1c458b81971c76 0x40d085930eae) (w 0x28ba00bc0050016 0x65c71d89db06d6 0x164c3ab8071162e 0x1400580010342))))) (q (q (q (q (w 0x30dc0068017074e 0x5e002800b0eae 0x24a439289e70b05 0xfa4184861b018e) (w 0xbb44b2893d024a 0x16c241836b0496 0x2c5c7da81971c76 0x19fc0238c490342)) (q (w 0x1d5c033897f0ed6 0x5c0148091001a 0x20c002800b0002 0x1dac033867f0986) (w 0x38ec3ab800d008e 0x2c5c00b8029032e 0xdaa00cc0050016 0x19c03889db19e2))) (q (q (w 0x68402e8b17186e 0x2440cb8757001a 0x2c00080170052 0x117a000c019000a) (w 0x175c27e40058a96 0x1be403682a48017 0x361da868f0a82 0x5e09a8feb0be9)) (q (w 0x7c46268de7083d 0x6e03782bc8033 0x31c46f382130011 0x8e1018557003f) (w 0x72015c0b50841 0x44424d80e315de 0x42308561012a 0x125c4a682bc803b)))) (q (q (q (w 0x2cda018c7651cc6 0x342444340378276 0x24b42a2870905fa 0xd6c070821b10f6) (w 0x3fd41ca83a90732 0x1a141258a6f0bde 0xe600081e1146e 0x308449580650251)) (q (w 0x1fb443d870905fa 0x92c1ca903106b6 0xee00083eb0d0a 0x20a43938cb110d1) (w 0xabc16b803b1732 0x263451080db02e6 0x25a46a381450902 0x15e476281e10072))) (q (q (w 0x1a141258a6f0ac2 0xf445008a69146e 0xe0c6498d350e66 0x252c53d891b13d2) (w 0x4443688295162a 0xe442d480950022 0x2c018801d0b62 0x42b084611512)) (q (w 0x458a89d114aa 0x2c5448d8c930ed2 0x158454484610016 0x1eaa00ec001086e) (w 0x28da01cc0010786 0x164c01dc0010cba 0x432e403d812a 0xf601e81a0808b)))))) (q (q (q (q (q (w 0xa42ba8231146d 0x68404a8111007a 0x421b801d0002 0x1a9c39f835a803b) (w 0xf600081170786 0x45c2ed8aa10071 0x30441ed40398002 0xcec0008453009a)) (q (w 0x44432a835d045a 0x424d801d0f22 0x24b2024c0010022 0x55407981e300ee) (w 0xe540cf819b17e2 0x145c649873306b6 0x158456e8a890222 0x7845f8404b8002))) (q (q (w 0xc14557404d875a 0x12c43d86570e0a 0x1b8c026894b0a2e 0x29a4125868510ee) (w 0x1ddc51b891b018a 0xfac3e980950222 0x2b7423084791512 0x684000801d0ac2)) (q (w 0x40f2025ca010092 0x398c15e80e70062 0x423084790ac2 0x24b40158968809b) (w 0x2fc40e781dd03a6 0x252c66c8521075a 0x29a43b68c1b0b16 0x13452a84e11236)))) (q (q (q (w 0x2a242d484610b62 0x7404a87af06c2 0x12c02481a10002 0x40f4402b9402) (w 0x13604a8b728097 0x160a027c7310e21 0x156c2f08f831fba 0x7ec2e783d30c6a)) (q (w 0x77449640518002 0x16c46538bf1016e 0x3e0c0be86350946 0xeb403e896903e2) (w 0x31c37180511296 0x29a4241824b15ee 0x1f542bc874f0eee 0x242a08a3707d6))) (q (q (w 0x1bf2028c0011836 0x173c53b83d3009e 0x18ea027c0010c86 0x1f44b481f11f06) (w 0x13e027894b075a 0x7402886ef0d1e 0x306c0048541012a 0x1340148111079a)) (q (w 0x1bbc02740518002 0x14433f868514d2 0x306c004801d0a82 0x1340148111079a) (w 0x13e0008095146e 0x1460fd85cf09c5 0x124015804f1401 0x18e2015c0010022))))) (q (q (q (q (w 0xaf403782d3012e 0x1a94003859f0096 0x454081e50222 0x345c48d8aa8800f) (w 0x6842b085a908c2 0x1a146d4404f8002 0xeb403583090496 0x252c49681cf14d2)) (q (w 0x1447128c71001a 0x306c1e68a091f3a 0x44400e83e916f2 0x445008095146e) (w 0x36000857914f6 0x344b4808f02d5 0xac0248a7b009e 0xda41228d70801b))) (q (q (w 0x4470402b86ca 0x1da408880368093 0x13452340378002 0x27a40888503006e) (w 0xa2026c001001a 0xfc4b4804d1ee2 0x29ec21e8395003a 0x291c0088a01002a)) (q (w 0x27a40888503006e 0x3b2006c001001a 0x173c4aa40158bde 0x388c006401d8002) (w 0xfe5468252801b 0x1f9a026c1e30d25 0x2f1c21a88690e46 0x13e0f083ad0fb2)))) (q (q (q (w 0xb6a028c0010459 0x41ad40538002 0x15e000811680ab 0x43202cc00101fd) (w 0x419e405b8002 0x17e000833880bb 0xeda032c0010675 0x41de40678002)) (q (w 0x1ae00083d280d3 0xf62036c001161d 0x41ee406f8002 0x1fe000847880e3) (w 0x12d2041c0010955 0x425d408b8002 0x23e0008608811b 0x2cb2049c0010e2d))) (q (q (w 0x440740958002 0x26600088a6812f 0x25d204fc0010cc9 0x44d440a38002) (w 0x2ae00089ce814f 0x284a056c00112b5 0x453940af8002 0x2fe0008a88816b)) (q (w 0x832060c0010d51 0x458140c38002 0x460008010818b 0x1aaa063c001165d) (w 0x435740c98002 0x3360008b8e8197 0x2062069c00115f9 0x41c440d58002))))))))) (q (q (q (q (q (q (q (w 0x3660008b1881af 0x10da06dc0011771 0x461c40dd8002 0x386000869a81bf) (w 0x166a072c0011879 0x419040e78002 0x3ae000810481d3 0x31ba076c00118b1)) (q (w 0x44e840f18002 0x3d60008c1a81e7 0x46207bc0010221 0x467040f98002) (w 0x3f6000837c81f7 0x8ca07fc00106a5 0x420041018002 0x41600081468207))) (q (q (w 0x10f2085c00106ad 0x40ce410d8002 0x44600082c2821f 0x174208ac0010229) (w 0x407141178002 0x466000814881c7 0x44a08ec0010b59 0x42d441138002)) (q (w 0x554083801a8003 0x200c15e401b80ae 0x28e22280a30b3e 0x55a083c065055d) (w 0x15c0fd81110a86 0xb9c14f80b28223 0x1cc56b820904d6 0x8f40754073997a)))) (q (q (q (w 0x2ac65182a10716 0x1ca055c00d017e 0xaf409c84990a4a 0x3dc05a853d0156) (w 0x151407f40738002 0x56c399820900aa 0xcc0018a1b03e6 0x1cc6ca802500fe)) (q (w 0x158405f85c50016 0x2f2001c00d01ee 0x1e8c10486f70a8a 0x43c0ae808d00ce) (w 0x15840678d9501c2 0x3405f800b01ee 0x5742a28208804b 0x286c07380e101fe))) (q (q (w 0xc03981391b2a 0x2fc2e2800b004a 0xe006856101ee 0x1652012c74f13d1) (w 0x21c421c8a6f0836 0x2a141d5839b122a 0x76c61685ef002a 0x1ce3bb80250f5e)) (q (w 0x2b4c32084ad1b69 0x243c4f48a5f1196 0x17bc0398a850d0a 0x1ebc4b481db185a) (w 0xe0c500800d004a 0x252a039ca690f5e 0x25a43bb8015075a 0x67c0ae4015804a))))) (q (q (q (q (w 0x3654070810f004b 0x145c07b8561019e 0x52055c00d017e 0x563d783830572) (w 0xc407380e10049 0x145c05580731cc6 0x2fc2d880f70ac2 0x9400a8a00804b)) (q (w 0xc8c104401581ba 0x1e8c0ae85190e16 0x39c070849f00ce 0x398c01886ef092e) (w 0x541c7800b0006 0xe2b080f7017e 0x68200ace650011 0x2b2001c0290006))) (q (q (w 0x3b3c6ca80170e66 0x3dc03f8001026a 0xd200bc00d0ac2 0x167c050810108e6) (w 0x56408a81e503da 0x21c17d85c30146 0x5c0d0402581ee 0x40402840038006)) (q (w 0xdc001403180b6 0x36a001ca470f5e 0xc415e80590282 0xc63b4805f0232) (w 0xd606c810f0579 0xa02cc0330479 0x5e2001cb150022 0xc0d040678496)))) (q (q (q (w 0x1ce0068a5e8007 0x158c0a58d930085 0x2de42f2806b0502 0xaf2021c0f70af2) (w 0x1ac14081df091e 0x2862e1868d09b2 0x82401a83270165 0x4540ae853d01fe)) (q (w 0x21c2e1800b0b8a 0xd845bc804305f6 0xd600180c501ee 0xc01a802516f1) (w 0x21cc004402581ba 0x170c6c984cb006b 0x2de400682fb010e 0x1282021c0f711b6))) (q (q (w 0xc021894b0b76 0x9450087430f22 0x19406b402580e6 0x20408a808d055e) (w 0x41c04f404388b6 0x20622d8081022a 0xc446ca82fb03f9 0x3dc074811d04aa)) (q (w 0x2bc24e40a3801a 0x27c066838b06ea 0x20c2c780a3055e 0x17c07b811d021a) (w 0x65c01289e9013f 0x1604615871c804b 0x92c1f58365172e 0x13b40f0862a8147)))))) (q (q (q (q (q (w 0xf46a5894b0b72 0x3d746ac821b043e 0x24b4389828d08c6 0xe04579831f0902) (w 0x22dc43489151b6a 0x216c546885d119a 0x1b9445f80a310b2 0x19043418067202e)) (q (w 0x338c2f4874d0496 0x19e00683eb14be 0x9a402a829f0479 0x14f4051d01b01fe) (w 0x395c0058f8f091a 0x3439887330ae2 0x158c2358014815b 0x5603585770e76))) (q (q (w 0x14f439e86c30145 0x2c7c7848d1cca 0x28e00680ad002a 0x2de40338a690d2a) (w 0xd84001806d0b26 0x15dc36c805880cf 0x342ed8039007a 0x82418b831a8073)) (q (w 0x1fc4099800b0f46 0x42c2bb808f041e 0x234063805f16f2 0x3940138033021a) (w 0x17c0728083047a 0x2804036806713d2 0xc0128ec501ba 0x3e3c5344027801a)))) (q (q (q (w 0x46c1b282430496 0x7dc042885d02aa 0x36dc1f5892d122a 0x3e201ec5e901de) (w 0x8f402ccc05033e 0x17c08680e50106 0x3e84004803d13d2 0xf6006806d11b6)) (q (w 0x25a44f481330215 0x16ec1d68cb71f5e 0x297c3a1803d1296 0x2804006800316f2) (w 0x8f2001c027004a 0x2be402240258106 0x1dc2001c003004f 0x395c11e403d81a6))) (q (q (w 0x30c01e87310592 0x1ab400680f70ee2 0x19e39f8d94807b 0xe01480110005) (w 0x3d47e9408d81e6 0x342b084e501ee 0x2be0958156815b 0x9e006802714bd)) (q (w 0x2ce0ad8c8709fd 0x30e0f881350d8a 0x372063c91b02b1 0x16c405f408d811a) (w 0x252c1d681d31d3a 0xc061811112d2 0x30e0138743162a 0x2c54213803113d1))))) (q (q (q (q (w 0x2fc2018c08d0186 0x16c453483ad03a6 0x4c05f80ad1296 0x3652009cb150006) (w 0x1584272815519ca 0x7c409a800d00da 0xc58a801312d2 0x27a2009c031011a)) (q (w 0x4c58a87af006e 0x2c5450040138342 0x4e00981a10022 0xc60f880f7015d) (w 0x28201bc3ad00f9 0x2a8c07c8dd90aa2 0x3407b85cd1bf2 0x23401b80dc811b))) (q (q (w 0xa2c018894b12d2 0x4c0088a010006 0x14c02b894a806f 0x8f2029c395075a) (w 0x69c08980550596 0x27a202ac00d00ae 0x40c1f8872b1142 0x18144778969125a)) (q (w 0x280400185cd0082 0x19342cb40ad8022 0x272c01587271122 0x22f442e8d41142a) (w 0x49448a886911fa 0xc31088f11622 0x1d0c3bb80130e9a 0xae1f587d5004e)))) (q (q (q (w 0x7c40788f831c95 0xe544da40af8006 0x178402a889b150a 0xaf431a873f169a) (w 0x267400e86df206a 0x28043ea80630b9e 0xc04c81f10022 0xf1c36f401d801a)) (q (w 0x334403b85b1157e 0x24340ee8a91125a 0x1ddc0018a850cea 0x28041d680f70faa) (w 0x2dc6f040558022 0xbf41848089125a 0x16c46a98ac702fa 0x1402a85e10c6a))) (q (q (w 0x2bc04c801d1296 0x3d4015896903e2 0x29bc3a6800301ee 0xdc05680dd0e86) (w 0x28041f580270026 0x764f4800d0022 0x14c4b4807d1295 0x280400180470516)) (q (w 0x37400e805f0022 0xe01b8013015a 0x4e006802500a1 0xa00ec1970005) (w 0xc022801d007a 0x3c401a84d88007 0x3417d855101ea 0x960088a00803b))))))) (q (q (q (q (q (q (w 0x2cc48d805b005d 0x21c5ba40278d8a 0x6842c28a7a8057 0x40a4050402f8006) (w 0x8241938555130a 0x4bc17d808702ba 0x29ec04680c50052 0x109c017857900da)) (q (w 0x77a01ac00301ba 0x40a4035857708d6 0x2e47a0403780da 0x40406f8e56808b) (w 0x32c6e88f86808f 0x1b7a029c00314f6 0x1b40438159008e 0x35c0878066808f))) (q (q (w 0x1b40294055801a 0x32201ac0dd006a 0xf5c00580090c16 0x31a005cdd1012e) (w 0x291c04380f7016a 0x2fc1a785de80a7 0x188402980010156 0x29ec01a87910cc6)) (q (w 0x22029c003148e 0x45d18095082e 0xd3c2fe876101ee 0x14c52a811109ca) (w 0x198c2138a7b148e 0x145c4df40538006 0x14e402e856a80b7 0x17605482bd0ae2)))) (q (q (q (w 0x29a031c723178d 0x1364266819f091e 0x236c004853d0142 0x15c7d0802b010e) (w 0x18c345402b85f6 0xfa4015894b075a 0x2de40238969024a 0xd43a186210fb2)) (q (w 0x198c0298dcd00e6 0x1404333402b93d2 0x18e0068fc305a2 0x156c44f85e10b05) (w 0x354c6d188cf0c66 0x373437186f31c4e 0x120c0028a7b0cc6 0x19e001800d146e))) (q (q (w 0x2f4144806500a1 0x18c03387050e16 0x1451b80550d02 0xc44b48125003a) (w 0x1e4432080f701ea 0xac01489e90cc6 0x3401a807300a6 0xeb47768bc68057)) (q (w 0x109c04f40318fb2 0x145c060402b8056 0x1241418d851f1e 0x20412f80750aca) (w 0x2ac52340358006 0x398c6ad80788093 0x1fc0718d950412 0x9c03680170ac2))))) (q (q (q (q (w 0x29ec010851b08b6 0x109c0248003001a 0x5e523802b14d2 0x358a010cea100b5) (w 0x25ac10580930116 0x542f280950086 0x11c01a808704be 0xc07b8a7b0ebe)) (q (w 0xac534842716f2 0x5600b86210af2 0x743e486d500a9 0x23422d86ed000a) (w 0x25407a80f70ebe 0x29ec213828b01ee 0x5452a802b14d2 0x281200ac1970006))) (q (q (w 0x5401240178022 0xc7c84015832e 0x9e2bc802e803b 0xdc29e81611e81) (w 0x294006836316f2 0x208444f892d0366 0x370c42d82fd0612 0xfa45e981250bd6)) (q (w 0x2c6e881e112d2 0x2804020894b012e 0x441258753148e 0x5406e80270052) (w 0x3dc34b80a28017 0x314005803b14d2 0x27a400a801d01ba 0x28da005c01d16ca)))) (q (q (q (w 0x9e52380218042 0x3cb411280610fd5 0x20bc42e827904fa 0x1bac33d803f11a2) (w 0x28647a1829d11be 0x25a40f286bb0b62 0x308419a83e707d2 0x29bc125868300ae)) (q (w 0xae00180150612 0x25a40f2804b0161 0xd602b811b024a 0xae3ec81e30055) (w 0x3f415783230089 0x34a40aa8cc3047a 0x24b40fb8085000e 0x2428380350056))) (q (q (w 0x28dc46d8fa11b26 0x3cdc02b8ec5004a 0x5403980270042 0x1cf40094007801a) (w 0x1d7c0048fbd1cca 0x28dc53488db1f42 0x1e00a8057000e 0x35fc05a864500b9)) (q (w 0x291c00785610ec2 0x3400e8791146e 0x167c098807a801f 0x91402740219716) (w 0x171a013c01507ce 0x1e5c3bc8b130bce 0x2a4445b86c90742 0xc24435886f17f2)))))) (q (q (q (q (q (w 0x28641d687431ed2 0x543ec85bb03c2 0xfa409280308057 0x25a2018c1e10eaa) (w 0xac49680310042 0x9451b894b004e 0x1e4476280f714de 0x15e401480730e86)) (q (w 0x2c003800f0eaa 0x2d944f48029003a 0x19bc7af4007803a 0x158c59487f1099a) (w 0x28ac1bb8e5700d2 0x4dc09d80ed0c62 0x36c00980830066 0x17c00880f701ca))) (q (q (w 0x822005c0150ec6 0x2ec047805900f6 0x20c09b8631146e 0x1bc08680db0026) (w 0x1d8c02f801101ee 0x74003800b0af2 0x1e00e8b65002a 0xc51d803d14f5)) (q (w 0x274294400b802a 0x1c437084bd0e16 0x1bcc26f8a99085e 0x440118a9f1ce2) (w 0x3c400486010aa2 0x194c006801501ea 0x1a5c08b400f81ee 0x2432984df001e)))) (q (q (q (w 0x3d4048803b01e2 0x54005800701ee 0x1f640264007801a 0x37434383e90496) (w 0x27a44b4892d14d2 0x16845b2803914be 0x2e006801500ae 0x2de40d085610135)) (q (w 0x15c2538b650016 0x1fd4068400b801a 0x339401681391516 0x26400d8d951f52) (w 0x2de40d0856100fe 0x15c2538b6503ee 0x14e2005c00d0016 0x6840178561069e))) (q (q (w 0x3e01484a70b26 0x3acc39187191ec9 0x1f643a183ad178e 0x406e85391a2e) (w 0x164c0d0802f0ac2 0xae41f4800f0ebe 0x297c4f489691296 0x109c07b8b650052)) (q (w 0xa2000c00d0016 0x1c0008e690556 0x4141554001803a 0x39408682c90052) (w 0x600e80070002 0x74005cb650049 0x3ec53d40018002 0x3e00182c101aa))))) (q (q (q (w 0x137c01980fb1435 0x2240048c2917aa 0x3d6c2e585bf0152 0x6842b081090362) (w 0xb12004c00d002a 0x9fc434821f044a 0xfa44a583ad0862 0x7ec3438309024a)) (q (w 0x29e44968969039e 0x29bc52f89e91e6e 0x643298005003e 0x3dc07a8b650046) (w 0x2400680150af2 0x400384a7001e 0xc16080e4800f 0x1d24317801e8013))) (q (w 0x3d404180050206 0x1c004805f01ee 0xc00b40018002 0x10016) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h28 h44 h60 h76 h92 h106 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2732223 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3380,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u76 Z820 76),(R Z4076 u60 60),(R u76 Z820 76),(R u76 Z820 76)⟩,Z1582,Z2416⟩,⟨⟨Z183,Z3654,Z183,Z183⟩,Z1016,Z1765,Z2650⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z3875,(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,Z1190,(R u101 Z1939 101),(R u120 Z2889 120)⟩,⟨⟨Z671,Z3993,Z671,Z671⟩,Z1447,(R u44 Z2179 44),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3465,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z897,(R Z4098 u60 60),Z897,Z897⟩,Z1601,Z2435⟩,⟨⟨(R Z297 u69 69),Z3724,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1062 85),Z1814,(R u120 Z2684 120)⟩,⟨⟨Z529,Z3900,Z529,Z529⟩,(R u120 Z1223 120),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨Z718,Z4018,Z718,Z718⟩,Z1510,(R u101 Z2307 101),Z3193⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3525,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z934,Z4126,Z934,Z934⟩,Z1640,(R u57 Z2490 57)⟩,⟨⟨(R Z349 u69 69),Z3778,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),Z1856,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z554,Z3951,Z554,Z554⟩,(R u121 Z1277 121),(R u120 Z2045 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z769,Z4037,Z769,Z769⟩,Z1536,Z2358,Z3251⟩⟩,⟨⟨⟨Z147,Z3591,Z147,Z147⟩,⟨Z979,Z4146,Z979,Z979⟩,(R u101 (R u65 Z1704 65) 101),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z421 1),Z3821,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u21 Z1142 21),(R u101 Z1898 101),Z2804⟩,⟨⟨Z619,Z3971,Z619,Z619⟩,Z1341,(R u121 (R u106 Z2093 106) 121),(R u121 Z3037 121)⟩,⟨⟨Z793,Z4057,Z793,Z793⟩,Z1554,Z2382,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z827,Z4080,Z827,Z827⟩,Z1586,Z2421⟩,⟨⟨Z190,Z3663,Z190,Z190⟩,Z1028,Z1787,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u76 Z497 76),Z3880,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1199,(R u37 Z1959 37),(R u120 Z2908 120)⟩,⟨⟨Z684,Z3999,Z684,Z684⟩,(R u85 Z1478 85),(R Z2217 u108 108),(R u121 Z3143 121)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z903,Z4102,Z903,Z903⟩,Z1608,(R u44 Z2454 44)⟩,⟨⟨Z308,Z3729,Z308,Z308⟩,(R u85 Z1068 85),(R u44 Z1820 44),Z2688⟩,⟨⟨(R Z534 u12 12),Z3910,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u120 Z1228 120),Z2009,(R u57 Z2928 57)⟩,⟨⟨Z724,Z4022,Z724,Z724⟩,Z1514,(R u101 Z2316 101),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3564,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z944,Z4131,Z944,Z944⟩,(R (R Z1655 u92 92) u128 128),Z2562⟩,⟨⟨Z366,Z3786,Z366,Z366⟩,(R u85 Z1107 85),(R Z1868 u108 108),Z2770⟩,⟨⟨Z558,Z3955,Z558,Z558⟩,(R Z1309 u28 28),(R u120 Z2049 120),Z2999⟩,⟨⟨Z774,Z4042,Z774,Z774⟩,Z1540,Z2365,(R Z3259 u128 128)⟩⟩,⟨⟨⟨Z157,Z3614,Z157,Z157⟩,⟨Z983,(R Z4151 u60 60),Z983,Z983⟩,(R Z1734 u42 42),Z2616⟩,⟨⟨(R u65 Z443 65),Z3830,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),(R u37 Z1906 37),(R Z2829 u56 56)⟩,⟨⟨(R Z644 u5 5),(R Z3978 u60 60),(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1364 u28 28),(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨⟨Z806,(R Z4062 u60 60),Z806,Z806⟩,Z1559,Z2388,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3447,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4086,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1591,Z2427⟩,⟨⟨(R Z270 u5 5),Z3684,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1037 u92 92),Z1799,Z2675⟩,⟨⟨(R u106 (R u76 Z501 76) 106),Z3884,(R u106 (R u76 Z501 76) 106),(R u106 (R u76 Z501 76) 106)⟩,(R u120 Z1215 120),(R u37 Z1972 37),(R u57 Z2914 57)⟩,⟨⟨Z698,Z4004,Z698,Z698⟩,(R u85 Z1493 85),(R Z2221 u108 108),Z3158⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3509,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,Z4107,Z922,Z922⟩,(R Z1627 u28 28),Z2470⟩,⟨⟨Z331,Z3756,Z331,Z331⟩,Z1076,(R u44 Z1829 44),(R u120 Z2692 120)⟩,⟨⟨(R u76 Z543 76),Z3942,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u57 Z1242 57),Z2022,(R u121 Z2937 121)⟩,⟨⟨Z748,Z4027,Z748,Z748⟩,Z1518,Z2329,Z3213⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3570,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z956,Z4135,Z956,Z956⟩,Z1659,Z2579⟩,⟨⟨Z401,Z3792,Z401,Z401⟩,(R u85 Z1111 85),(R u37 Z1879 37),(R u120 Z2790 120)⟩,⟨⟨(R u76 Z602 76),Z3962,(R u76 Z602 76),(R u76 Z602 76)⟩,Z1313,(R u120 Z2054 120),(R u57 Z3013 57)⟩,⟨⟨Z779,Z4048,Z779,Z779⟩,Z1544,Z2369,Z3263⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3619,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z988,(R Z4157 u60 60),Z988,Z988⟩,(R u106 Z1752 106),Z2639⟩,⟨⟨(R u65 Z450 65),Z3840,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1167 85),(R u37 Z1911 37),(R u120 Z2839 120)⟩,⟨⟨Z651,Z3982,Z651,Z651⟩,Z1384,(R (R (R u106 Z2166 106) u108 108) u122 122),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R u76 Z810 76),Z4066,(R u76 Z810 76),(R u76 Z810 76)⟩,Z1563,Z2401,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4090,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1597,Z2431⟩,⟨⟨Z289,Z3718,Z289,Z289⟩,(R Z1041 u92 92),Z1809,(R u120 Z2680 120)⟩,⟨⟨(R u106 Z505 106),Z3888,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1219,(R u101 Z1986 101),(R u57 Z2919 57)⟩,⟨⟨Z704,Z4014,Z704,Z704⟩,Z1503,Z2276,Z3182⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3517,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z929,Z4112,Z929,Z929⟩,(R Z1631 u28 28),(R Z2485 u128 128)⟩,⟨⟨Z336,Z3763,Z336,Z336⟩,(R u21 Z1081 21),Z1841,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z547 76),Z3946,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u121 Z1265 121),(R Z2034 u56 56),(R u121 Z2941 121)⟩,⟨⟨Z755,Z4032,Z755,Z755⟩,Z1529,Z2344,Z3234⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z969,Z4140,Z969,Z969⟩,(R u37 (R u1 Z1678 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z405,Z3811,Z405,Z405⟩,(R u21 Z1130 21),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z3966,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R (R Z1337 u92 92) u122 122),Z2059,(R u121 Z3027 121)⟩,⟨⟨Z786,Z4052,Z786,Z786⟩,Z1548,(R u106 Z2373 106),Z3280⟩⟩,⟨⟨⟨Z179,Z3639,Z179,Z179⟩,⟨(R Z1011 u28 28),(R Z4165 u60 60),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u106 Z1756 106),Z2644⟩,⟨⟨Z476,Z3866,Z476,Z476⟩,(R u85 Z1171 85),(R u101 Z1934 101),Z2849⟩,⟨⟨(R Z666 u69 69),Z3987,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1390 u92 92),Z2170,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z815 76),Z4071,(R u76 Z815 76),(R u76 Z815 76)⟩,Z1571,Z2412,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3385,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z821 76),Z4077,(R u76 Z821 76),(R u76 Z821 76)⟩,Z1583,Z2417⟩,⟨⟨(R u76 Z184 76),Z3658,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1018,Z1773,Z2651⟩,⟨⟨(R u106 Z492 106),Z3876,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1193,(R u101 Z1941 101),(R u120 Z2897 120)⟩,⟨⟨Z677,Z3994,Z677,Z677⟩,(R u21 Z1449 21),Z2196,(R u121 Z3132 121)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3467,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z898,Z4099,Z898,Z898⟩,Z1603,(R u44 Z2441 44)⟩,⟨⟨(R Z298 u69 69),Z3725,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1064 85),Z1815,(R u120 Z2685 120)⟩,⟨⟨Z530,Z3902,Z530,Z530⟩,(R u120 Z1224 120),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨Z719,Z4019,Z719,Z719⟩,Z1511,(R u101 Z2310 101),Z3204⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3528,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,Z4127,Z936,Z936⟩,Z1646,(R u121 Z2516 121)⟩,⟨⟨(R Z350 u69 69),Z3780,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1104 85),Z1860,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z555,Z3952,Z555,Z555⟩,(R u121 Z1280 121),Z2046,(R u57 Z2951 57)⟩,⟨⟨Z771,Z4038,Z771,Z771⟩,Z1537,Z2359,Z3253⟩⟩,⟨⟨⟨Z148,Z3596,Z148,Z148⟩,⟨Z980,Z4147,Z980,Z980⟩,Z1712,Z2594⟩,⟨⟨(R u65 Z434 65),Z3823,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),(R u101 Z1901 101),Z2806⟩,⟨⟨Z621,Z3972,Z621,Z621⟩,Z1358,(R u121 (R u106 Z2096 106) 121),(R u121 Z3038 121)⟩,⟨⟨Z797,Z4058,Z797,Z797⟩,Z1556,Z2383,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4083,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1587,Z2424⟩,⟨⟨Z258,Z3665,Z258,Z258⟩,Z1031,Z1796,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z3881,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,(R Z1204 u56 56),(R u37 Z1961 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z694,Z4000,Z694,Z694⟩,(R u85 Z1481 85),(R Z2218 u108 108),(R u121 Z3144 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,Z4104,Z906,Z906⟩,Z1610,Z2459⟩,⟨⟨Z309,Z3730,Z309,Z309⟩,(R u85 Z1069 85),Z1822,Z2689⟩,⟨⟨(R u76 Z539 76),Z3913,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1229,Z2011,(R u57 Z2929 57)⟩,⟨⟨Z736,Z4024,Z736,Z736⟩,Z1515,(R u101 Z2317 101),(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3566,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z945,Z4132,Z945,Z945⟩,(R Z1656 u128 128),Z2563⟩,⟨⟨Z379,Z3787,Z379,Z379⟩,(R u85 Z1108 85),(R Z1869 u108 108),Z2771⟩,⟨⟨Z564,(R Z3958 u60 60),Z564,Z564⟩,(R Z1310 u28 28),(R u120 Z2051 120),(R u57 Z3010 57)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,Z1541,(R u106 Z2366 106),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z160,Z3615,Z160,Z160⟩,⟨Z984,Z4152,Z984,Z984⟩,(R u106 Z1749 106),Z2618⟩,⟨⟨(R u65 Z446 65),Z3833,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1158 85),(R u37 Z1907 37),(R Z2830 u56 56)⟩,⟨⟨Z645,Z3979,Z645,Z645⟩,(R Z1365 u28 28),(R u121 Z2109 121),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z807,Z4063,Z807,Z807⟩,Z1560,Z2389,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4087,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1592,Z2428⟩,⟨⟨Z284,Z3689,Z284,Z284⟩,Z1038,Z1800,Z2676⟩,⟨⟨Z502,Z3885,Z502,Z502⟩,Z1216,(R u37 Z1974 37),(R u57 Z2915 57)⟩,⟨⟨Z700,Z4008,Z700,Z700⟩,Z1496,(R u44 Z2228 44),Z3179⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z923,Z4108,Z923,Z923⟩,(R Z1628 u28 28),(R (R Z2482 u108 108) u128 128)⟩,⟨⟨Z333,Z3758,Z333,Z333⟩,(R u21 Z1077 21),(R u44 Z1833 44),Z2693⟩,⟨⟨(R u76 Z544 76),Z3943,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u57 Z1245 57),Z2024,(R u121 Z2938 121)⟩,⟨⟨Z749,Z4028,Z749,Z749⟩,Z1519,Z2332,Z3220⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z957,Z4136,Z957,Z957⟩,(R u37 (R u1 Z1666 1) 37),Z2580⟩,⟨⟨Z402,Z3793,Z402,Z402⟩,(R u85 Z1112 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z3963,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,(R Z1314 u28 28),Z2055,(R u57 Z3014 57)⟩,⟨⟨Z780,Z4049,Z780,Z780⟩,Z1545,Z2370,Z3267⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3620,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z989,Z4158,Z989,Z989⟩,(R u106 Z1753 106),Z2641⟩,⟨⟨Z455,Z3841,Z455,Z455⟩,(R u85 Z1168 85),(R u37 Z1913 37),(R u120 Z2840 120)⟩,⟨⟨Z656,Z3984,Z656,Z656⟩,Z1386,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨Z812,Z4067,Z812,Z812⟩,Z1565,Z2402,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4092,Z883,Z883⟩,Z1598,Z2432⟩,⟨⟨Z290,Z3719,Z290,Z290⟩,(R u21 Z1044 21),Z1810,Z2681⟩,⟨⟨Z512,Z3892,Z512,Z512⟩,Z1220,(R u101 Z1987 101),(R u57 Z2921 57)⟩,⟨⟨Z707,Z4015,Z707,Z707⟩,Z1504,(R u37 Z2278 37),Z3183⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3519,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z930,Z4113,Z930,Z930⟩,(R Z1632 u28 28),(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z344,Z3764,Z344,Z344⟩,(R u21 Z1083 21),Z1845,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z548 76),Z3947,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u121 Z1268 121),Z2042,(R u121 Z2942 121)⟩,⟨⟨Z756,Z4033,Z756,Z756⟩,Z1530,Z2345,Z3235⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z970,Z4141,Z970,Z970⟩,(R u101 (R u65 Z1692 65) 101),(R Z2589 u122 122)⟩,⟨⟨Z406,Z3816,Z406,Z406⟩,(R u21 Z1131 21),(R u101 Z1894 101),(R u120 Z2795 120)⟩,⟨⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z3967,(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,(R (R Z1338 u92 92) u122 122),Z2064,(R u121 Z3028 121)⟩,⟨⟨Z787,Z4053,Z787,Z787⟩,Z1550,(R u106 Z2374 106),(R (R Z3286 u56 56) u60 60)⟩⟩,⟨⟨⟨Z180,Z3641,Z180,Z180⟩,⟨(R Z1013 u28 28),(R Z4166 u60 60),(R Z1013 u28 28),(R Z1013 u28 28)⟩,Z1757,Z2645⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z3868,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,Z1180,(R u101 Z1936 101),Z2850⟩,⟨⟨(R Z668 u69 69),Z3988,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1391 u92 92),(R u44 Z2174 44),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z816 76),Z4072,(R u76 Z816 76),(R u76 Z816 76)⟩,Z1572,Z2413,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3399,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z822 76),Z4078,(R u76 Z822 76),(R u76 Z822 76)⟩,Z1584,Z2418⟩,⟨⟨(R u76 Z185 76),Z3660,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1019,Z1774,Z2657⟩,⟨⟨(R u106 Z495 106),Z3878,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1194,Z1957,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z678,Z3997,Z678,Z678⟩,Z1470,Z2209,(R u121 Z3137 121)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z899,Z4100,Z899,Z899⟩,Z1605,(R u44 Z2447 44)⟩,⟨⟨Z300,Z3726,Z300,Z300⟩,(R u85 Z1065 85),Z1817,(R u120 Z2686 120)⟩,⟨⟨Z531,Z3908,Z531,Z531⟩,(R u120 Z1226 120),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z720,Z4020,Z720,Z720⟩,Z1512,(R u101 Z2311 101),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3545,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,Z4128,Z941,Z941⟩,(R Z1653 u92 92),Z2537⟩,⟨⟨(R Z352 u69 69),Z3783,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1105 85),(R Z1865 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z556,Z3953,Z556,Z556⟩,Z1282,(R u120 Z2047 120),(R u57 Z2953 57)⟩,⟨⟨Z772,Z4040,Z772,Z772⟩,Z1538,(R u106 Z2361 106),Z3257⟩⟩,⟨⟨⟨Z151,Z3599,Z151,Z151⟩,⟨Z981,Z4148,Z981,Z981⟩,Z1724,Z2601⟩,⟨⟨(R u65 Z437 65),Z3824,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1145 21),(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z622,Z3973,Z622,Z622⟩,(R Z1362 u28 28),(R u121 (R u106 Z2100 106) 121),(R u121 Z3039 121)⟩,⟨⟨(R u76 Z804 76),Z4059,(R u76 Z804 76),(R u76 Z804 76)⟩,Z1557,Z2385,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4084,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1588,Z2425⟩,⟨⟨Z261,Z3668,Z261,Z261⟩,Z1034,Z1797,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨(R u76 Z499 76),Z3882,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1206 u56 56),(R u37 Z1969 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z695,Z4002,Z695,Z695⟩,(R u85 Z1487 85),(R Z2219 u108 108),(R u121 Z3150 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3505,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z920,Z4105,Z920,Z920⟩,Z1615,Z2463⟩,⟨⟨Z318,Z3732,Z318,Z318⟩,(R u85 Z1073 85),(R u44 Z1823 44),(R u120 Z2690 120)⟩,⟨⟨(R u76 Z541 76),(R Z3915 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1235,Z2016,(R u121 Z2935 121)⟩,⟨⟨Z746,Z4025,Z746,Z746⟩,Z1516,(R u101 Z2320 101),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3568,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z946,Z4133,Z946,Z946⟩,(R (R Z1657 u92 92) u128 128),Z2565⟩,⟨⟨Z396,Z3789,Z396,Z396⟩,(R u85 Z1109 85),(R Z1870 u108 108),(R Z2776 u56 56)⟩,⟨⟨(R u76 Z592 76),Z3959,(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1311 u28 28),Z2052,(R u57 Z3011 57)⟩,⟨⟨Z776,Z4045,Z776,Z776⟩,Z1542,(R u106 Z2367 106),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3616,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z985,Z4153,Z985,Z985⟩,Z1750,Z2619⟩,⟨⟨(R u65 Z447 65),Z3835,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1159 85),(R u37 Z1908 37),(R u120 Z2837 120)⟩,⟨⟨Z647,Z3980,Z647,Z647⟩,(R Z1366 u28 28),(R u106 Z2161 106),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨⟨(R u76 Z808 76),Z4064,(R u76 Z808 76),(R u76 Z808 76)⟩,Z1561,Z2390,Z3326⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3452,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4088,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1595,Z2429⟩,⟨⟨Z287,Z3696,Z287,Z287⟩,(R Z1039 u92 92),Z1801,(R u120 Z2678 120)⟩,⟨⟨(R u106 Z503 106),Z3886,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1217 120),Z1983,(R u57 Z2917 57)⟩,⟨⟨Z701,(R Z4011 u60 60),Z701,Z701⟩,Z1500,(R (R u44 (R (R Z2247 u12 12) u42 42) 44) u60 60),Z3180⟩⟩,⟨⟨⟨Z87,Z3512,Z87,Z87⟩,⟨Z924,Z4109,Z924,Z924⟩,(R Z1629 u28 28),(R Z2483 u108 108)⟩,⟨⟨Z334,Z3759,Z334,Z334⟩,(R u21 Z1078 21),(R u44 Z1835 44),Z2697⟩,⟨⟨(R u76 Z545 76),Z3944,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u57 Z1248 57),Z2026,(R u121 Z2939 121)⟩,⟨⟨Z751,Z4029,Z751,Z751⟩,Z1524,Z2339,Z3232⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z967,(R Z4138 u60 60),Z967,Z967⟩,(R u37 (R u1 Z1672 1) 37),Z2583⟩,⟨⟨Z403,Z3797,Z403,Z403⟩,Z1128,(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z3964,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,Z1319,(R u120 Z2056 120),(R u57 Z3015 57)⟩,⟨⟨Z781,Z4050,Z781,Z781⟩,Z1546,Z2371,Z3268⟩⟩,⟨⟨⟨Z177,Z3632,Z177,Z177⟩,⟨Z990,Z4160,Z990,Z990⟩,Z1754,Z2642⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R u85 Z1169 85),(R u101 Z1932 101),(R u120 Z2841 120)⟩,⟨⟨Z657,Z3985,Z657,Z657⟩,(R Z1388 u92 92),(R (R u106 Z2168 106) u122 122),Z3105⟩,⟨⟨Z813,Z4069,Z813,Z813⟩,Z1566,Z2409,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,Z4094,Z894,Z894⟩,Z1599,Z2433⟩,⟨⟨(R Z294 u69 69),Z3721,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z1811,Z2682⟩,⟨⟨Z524,Z3896,Z524,Z524⟩,(R u120 Z1221 120),(R u101 Z1995 101),(R u57 Z2922 57)⟩,⟨⟨Z709,Z4016,Z709,Z709⟩,Z1506,Z2299,Z3184⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3521,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z932,Z4124,Z932,Z932⟩,Z1634,(R (R Z2487 u108 108) u128 128)⟩,⟨⟨(R Z347 u69 69),Z3775,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u21 Z1085 21),Z1847,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z550,Z3948,Z550,Z550⟩,(R u121 Z1271 121),(R u120 Z2043 120),(R u121 Z2943 121)⟩,⟨⟨Z760,Z4034,Z760,Z760⟩,Z1532,Z2349,Z3236⟩⟩,⟨⟨⟨Z139,Z3579,Z139,Z139⟩,⟨Z971,Z4143,Z971,Z971⟩,(R u101 (R u65 Z1698 65) 101),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z408 1),Z3818,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1133 21),(R u101 Z1895 101),Z2796⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),Z3968,(R (R (R u76 Z617 76) u92 92) u108 108),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,(R Z1339 u122 122),(R u57 Z2076 57),(R u121 Z3029 121)⟩,⟨⟨Z791,Z4055,Z791,Z791⟩,Z1551,Z2375,(R (R Z3290 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3651,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1014 u28 28),Z4167,(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u106 Z1758 106),Z2646⟩,⟨⟨(R u76 Z486 76),Z3873,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1182,(R u101 Z1937 101),Z2852⟩,⟨⟨(R Z669 u69 69),Z3991,(R Z669 u69 69),(R Z669 u69 69)⟩,(R Z1392 u92 92),(R u44 Z2175 44),(R u57 Z3117 57)⟩,⟨⟨Z818,Z4073,Z818,Z818⟩,Z1573,Z2414,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3412,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z823,Z4079,Z823,Z823⟩,Z1585,Z2420⟩,⟨⟨(R u76 Z187 76),Z3661,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1027,Z1785,Z2663⟩,⟨⟨(R u76 Z496 76),Z3879,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1196,Z1958,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z681,Z3998,Z681,Z681⟩,(R u85 Z1475 85),Z2213,(R u121 Z3138 121)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z901,Z4101,Z901,Z901⟩,Z1606,(R u44 Z2448 44)⟩,⟨⟨Z305,Z3727,Z305,Z305⟩,(R u85 Z1066 85),Z1818,Z2687⟩,⟨⟨Z532,Z3909,Z532,Z532⟩,(R u120 Z1227 120),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z723,Z4021,Z723,Z723⟩,Z1513,(R u101 Z2313 101),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨Z113,Z3563,Z113,Z113⟩,⟨Z943,(R Z4130 u60 60),Z943,Z943⟩,(R (R Z1654 u92 92) u128 128),Z2541⟩,⟨⟨Z353,Z3784,Z353,Z353⟩,(R u85 Z1106 85),(R Z1866 u108 108),Z2753⟩,⟨⟨Z557,Z3954,Z557,Z557⟩,Z1288,Z2048,(R u57 Z2955 57)⟩,⟨⟨Z773,Z4041,Z773,Z773⟩,Z1539,(R u106 Z2362 106),(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z153,Z3613,Z153,Z153⟩,⟨Z982,Z4149,Z982,Z982⟩,Z1728,Z2615⟩,⟨⟨(R u65 Z440 65),Z3825,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1156 85),Z1905,Z2824⟩,⟨⟨(R Z643 u5 5),Z3974,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1363 u28 28),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨⟨Z805,Z4060,Z805,Z805⟩,Z1558,Z2387,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3445,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4085,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1589,Z2426⟩,⟨⟨Z262,Z3670,Z262,Z262⟩,(R Z1036 u92 92),Z1798,(R u120 Z2674 120)⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z3883,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,Z1213,(R u37 Z1970 37),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z697,Z4003,Z697,Z697⟩,(R u85 Z1490 85),(R Z2220 u108 108),Z3155⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3508,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z4106,Z921,Z921⟩,Z1621,Z2465⟩,⟨⟨(R Z323 u5 5),Z3739,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z1827 44),(R u120 Z2691 120)⟩,⟨⟨(R u76 Z542 76),Z3940,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u57 Z1239 57),Z2020,(R u121 Z2936 121)⟩,⟨⟨Z747,Z4026,Z747,Z747⟩,Z1517,Z2325,Z3211⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3569,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z954,Z4134,Z954,Z954⟩,(R (R Z1658 u92 92) u128 128),Z2567⟩,⟨⟨Z400,Z3791,Z400,Z400⟩,(R u85 Z1110 85),(R u37 Z1875 37),(R Z2777 u56 56)⟩,⟨⟨(R u76 Z596 76),Z3960,(R u76 Z596 76),(R u76 Z596 76)⟩,(R Z1312 u28 28),(R u120 Z2053 120),(R u57 Z3012 57)⟩,⟨⟨Z777,(R Z4047 u60 60),Z777,Z777⟩,Z1543,(R u106 Z2368 106),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3618,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z986,(R Z4156 u60 60),Z986,Z986⟩,Z1751,Z2630⟩,⟨⟨(R u65 Z449 65),Z3839,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1166 85),(R u37 Z1909 37),(R u120 Z2838 120)⟩,⟨⟨Z648,Z3981,Z648,Z648⟩,Z1367,(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u76 Z809 76),Z4065,(R u76 Z809 76),(R u76 Z809 76)⟩,Z1562,Z2392,Z3327⟩⟩⟩,⟨⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨(R u85 (R u65 Z873 65) 85),Z4089,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1596,Z2430⟩,⟨⟨Z288,Z3716,Z288,Z288⟩,(R Z1040 u92 92),Z1808,(R u120 Z2679 120)⟩,⟨⟨(R u106 Z504 106),Z3887,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u120 Z1218 120),(R u101 Z1985 101),(R u57 Z2918 57)⟩,⟨⟨Z703,(R Z4012 u60 60),Z703,Z703⟩,Z1501,(R (R u44 (R (R Z2249 u12 12) u42 42) 44) u60 60),Z3181⟩⟩,⟨⟨⟨Z88,Z3515,Z88,Z88⟩,⟨Z927,(R Z4111 u60 60),Z927,Z927⟩,Z1630,(R (R Z2484 u108 108) u128 128)⟩,⟨⟨Z335,Z3762,Z335,Z335⟩,(R u21 Z1080 21),(R u44 Z1836 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z546 76),Z3945,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u57 Z1251 57),Z2029,(R u121 Z2940 121)⟩,⟨⟨Z753,(R Z4031 u60 60),Z753,Z753⟩,Z1527,Z2343,Z3233⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z968,Z4139,Z968,Z968⟩,(R u37 (R u1 Z1677 1) 37),Z2586⟩,⟨⟨Z404,Z3810,Z404,Z404⟩,Z1129,(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z3965,(R (R (R u76 Z614 76) u92 92) u108 108),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,(R (R Z1336 u92 92) u122 122),(R u120 Z2057 120),(R u121 Z3026 121)⟩,⟨⟨Z785,Z4051,Z785,Z785⟩,Z1547,(R u106 Z2372 106),Z3274⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3635,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1010 u28 28),Z4161,(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u106 Z1755 106),Z2643⟩,⟨⟨Z465,Z3861,Z465,Z465⟩,(R u85 Z1170 85),(R u101 Z1933 101),(R u120 Z2842 120)⟩,⟨⟨(R Z665 u69 69),Z3986,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1389 u92 92),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨⟨(R u76 Z814 76),Z4070,(R u76 Z814 76),(R u76 Z814 76)⟩,Z1569,Z2411,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3462,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z896,(R Z4097 u60 60),Z896,Z896⟩,Z1600,Z2434⟩,⟨⟨(R Z295 u69 69),Z3722,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1060 85),Z1813,Z2683⟩,⟨⟨Z528,Z3897,Z528,Z528⟩,Z1222,(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨Z713,Z4017,Z713,Z713⟩,Z1507,(R u101 Z2304 101),Z3192⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3524,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z933,Z4125,Z933,Z933⟩,Z1635,Z2488⟩,⟨⟨(R Z348 u69 69),Z3776,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1102,Z1848,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z551,Z3949,Z551,Z551⟩,(R u121 Z1274 121),Z2044,(R u121 Z2944 121)⟩,⟨⟨Z768,Z4036,Z768,Z768⟩,Z1533,(R u106 Z2356 106),Z3237⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z972,(R Z4145 u60 60),Z972,Z972⟩,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122)⟩,⟨⟨(R u1 Z411 1),Z3820,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1140 21),(R u101 Z1896 101),Z2797⟩,⟨⟨Z618,Z3969,Z618,Z618⟩,(R (R Z1340 u92 92) u122 122),(R u57 Z2083 57),(R u121 Z3036 121)⟩,⟨⟨Z792,Z4056,Z792,Z792⟩,Z1553,Z2379,Z3317⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3652,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1015 u28 28),Z1761,Z2647⟩,⟨⟨(R u76 Z488 76),Z3874,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1187,(R u101 Z1938 101),Z2858⟩,⟨⟨(R Z670 u69 69),Z3992,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1393,(R u44 Z2177 44),(R u57 Z3118 57)⟩,⟨⟨Z819,Z4074,Z819,Z819⟩,Z1580,Z2415,Z3351⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
