import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2687065 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 106114751766697) (lf 188022327394326) (lf 1153058410315186392)) (node (lf 7674638247921714299016) (lf 35738222026805) (lf 139103053652125) (lf 3244331)) (node (lf 121506840682637) (lf 125908377247941) (lf 9076870068535266394278) (lf 3482023)) (node (lf 1035923583082487942) (lf 6376005711) (lf 7584211047) (lf 123156577386536))) (node (node (lf 11074183301) (lf 837769598330101906) (lf 136903762043093) (lf 1139548160517701820)) (node (lf 1220629) (lf 139100905971885) (lf 123710025162911) (lf 3473729)) (node (lf 1318945) (lf 127008023060679) (lf 66528037642341) (lf 3441023)) (node (lf 163831125229612) (lf 53331750412361) (lf 62129856716849) (lf 109963377180726))) (node (node (lf 13355901063) (lf 170428463505430) (lf 14832853147) (lf 141303956119745)) (node (lf 47832447049751) (lf 4228309023) (lf 141302345474265) (lf 3342667)) (node (lf 123705863938193) (lf 12101532530700077006856) (lf 136904835915945) (lf 1376296)) (node (lf 15906218149) (lf 132505178595473) (lf 2056439) (lf 123158724870216))) (node (node (lf 86321394720901) (lf 16711606441) (lf 105181121531399715726917660) (lf 3514795)) (node (lf 120407060603027) (lf 1441187619047604256) (lf 1062977070778040484) (lf 3473761)) (node (lf 1368103) (lf 14631420108) (lf 62129722662989) (lf 105563585773596)) (node (lf 8781505959783715618958) (lf 14430134419) (lf 1024085) (lf 136353804124246)))) (node (node (node (lf 9798992004) (lf 132504104607889) (lf 119311441748119) (lf 138555311210682)) (node (lf 1543675923) (lf 68723839311925) (lf 6510338139) (lf 3375413)) (node (lf 8117414157133615890572) (lf 1026932878649892996) (lf 9076870067985174806694) (lf 3375481)) (node (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 7449927727) (lf 136350717116456))) (node (node (lf 2617319431) (lf 12148170917) (lf 123709622493385) (lf 25636487230)) (node (lf 46732801187861) (lf 9298023808194401632412) (lf 1008928926708973774) (lf 3178821)) (node (lf 53328528793617) (lf 118211393151111) (lf 66528037642313) (lf 1179664)) (node (lf 12483674284) (lf 62127843418185) (lf 13577312605488242360368) (lf 125356540198966))) (node (node (lf 40134925950983) (lf 12282388647) (lf 16846119067) (lf 3162371)) (node (lf 118208171532435) (lf 106115691372703) (lf 9445746397716005191840) (lf 3391829)) (node (lf 1351717) (lf 114912455614601) (lf 136904835899593) (lf 1638472)) (node (lf 1433647) (lf 132506252353741) (lf 2056419) (lf 136352864600136))) (node (node (lf 918828891648401540) (lf 16711688361) (lf 139103053766869) (lf 3326231)) (node (lf 837756402579759250) (lf 9445602264933595480224) (lf 1892455) (lf 3408231)) (node (lf 56628540137479) (lf 7315628109) (lf 132507057823949) (lf 92369580261406)) (node (lf 35737416605737) (lf 1531274456545656852) (lf 696373) (lf 136354475212896)))) (node (node (node (lf 4630814725) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 139105067180253)) (node (lf 12013707411) (lf 68723570810909) (lf 6510338127) (lf 3424567)) (node (lf 88521357615255) (lf 56630687899719) (lf 57731273498697) (lf 3506553)) (node (lf 11879653543) (lf 14966972615) (lf 132507191861423) (lf 109963242962996))) (node (node (lf 4765048839) (lf 12685058197) (lf 1008925627905638600) (lf 141304224751857)) (node (lf 117110136283283) (lf 35738356211759) (lf 1585320401457348640) (lf 3424585)) (node (lf 53330676293661) (lf 1035941177416278150) (lf 132506789404901) (lf 105562780467216)) (node (lf 7315234853) (lf 62127843385361) (lf 132507057856689) (lf 117660629778496))) (node (node (lf 110510650499207) (lf 12282290327) (lf 53332555816989) (lf 3227907)) (node (lf 118209782210711) (lf 864796144299327662) (lf 15504023779) (lf 3473751)) (node (lf 10773348927599370608644) (lf 8560226109437932765320) (lf 136905372803241) (lf 1867876)) (node (lf 11879702695) (lf 132505178546321) (lf 1859763) (lf 126458065109076))) (node (node (lf 96217938927759) (lf 12819341499) (lf 139103322218709) (lf 3309861)) (node (lf 1286173) (lf 46734143692805) (lf 1612345848116068390) (lf 3309933)) (node (lf 127005338443943) (lf 14832738501) (lf 139104127590605) (lf 123155906297886)) (node (lf 62125695639569) (lf 990910679573217476) (lf 16577781975) (lf 138553766936676)))) (node (node (node (lf 13221568645) (lf 12148170899) (lf 9076798002144061472918) (lf 141304224653501)) (node (lf 14161207443) (lf 139100906021021) (lf 6376054815) (lf 3350935)) (node (lf 8191210140627843104918) (lf 12027736546106405347334) (lf 62129454243881) (lf 3416479)) (node (lf 15637749925) (lf 14966972559) (lf 131957436039342) (lf 125356405981236))) (node (node (lf 10134610055) (lf 1499191) (lf 1558297154291458074) (lf 141304224686273)) (node (lf 117110136283269) (lf 4362592287) (lf 123710025212121) (lf 3195211)) (node (lf 123705863954589) (lf 44535120437257) (lf 136905372803303) (lf 131951059927056)) (node (lf 12685025453) (lf 132505178595529) (lf 8892402629997261095088) (lf 131954281152576))) (node (node (lf 110512261111941) (lf 12953510069) (lf 53332555702301) (lf 3350935)) (node (lf 50029725442067) (lf 11806208975238779502624) (lf 130307766132901) (lf 3277149)) (node (lf 125906229502117) (lf 181425459019852) (lf 9150634525732254580904) (lf 2064508)) (node (lf 11745419407) (lf 14430150867) (lf 991333) (lf 123159664394326))) (node (node (lf 927837190414786694) (lf 12550824091) (lf 139103322218653) (lf 3375401)) (node (lf 88521223397525) (lf 125907840344261) (lf 128108608413863) (lf 3285391)) (node (lf 127005875364007) (lf 15906480269) (lf 1080994217999302828) (lf 98967321215016)) (node (lf 132503030849705) (lf 990910679573102740) (lf 25233924200) (lf 138554572243056))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 1540282755446259734) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 35738222026781) (lf 8265136760400524181660) (lf 3260715)) (node (lf 103914386137229) (lf 125907840311429) (lf 8781695141208057757862) (lf 3506545)) (node (lf 1384489) (lf 7449747535) (lf 7584211023) (lf 125355600674856))) (node (node (lf 13221666949) (lf 1482805) (lf 123709622509769) (lf 1153060608667254972)) (node (lf 46731190509587) (lf 139100905971869) (lf 123710025097375) (lf 3506497)) (node (lf 35736342749213) (lf 118210990497927) (lf 62129454227529) (lf 3473791)) (node (lf 1433773) (lf 62127843434569) (lf 13577312605488510992464) (lf 116560447045686))) (node (node (lf 13356032135) (lf 170427993604118) (lf 16846151899) (lf 141303419248833)) (node (lf 47832446984199) (lf 106115691405495) (lf 123709890961569) (lf 3359055)) (node (lf 123708011454621) (lf 114912455614661) (lf 136905372803301) (lf 1474612)) (node (lf 12684992653) (lf 123709085556937) (lf 2023651) (lf 125357748158536))) (node (node (lf 112709673787525) (lf 12953493673) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 120407194820755) (lf 1441187618913386528) (lf 1044961022799544484) (lf 3490145)) (node (lf 56628540153895) (lf 1679437) (lf 62129722662957) (lf 116558702215196)) (node (lf 1450033) (lf 14698569875) (lf 1024053) (lf 125359358771296)))) (node (node (node (lf 1409359877) (lf 7084346957107568115856) (lf 122610110881991) (lf 2072701)) (node (lf 1812127763) (lf 35738221912093) (lf 53332690001999) (lf 3391797)) (node (lf 34636831121431) (lf 1026937276964839556) (lf 1908841) (lf 3424633)) (node (lf 10920940892388331913224) (lf 14027448519) (lf 13503521126143398363182) (lf 138549740404776))) (node (node (lf 4764803079) (lf 12148170901) (lf 136904298930389) (lf 25636356158)) (node (lf 10182836931262867980292) (lf 1564735) (lf 1008928926708908190) (lf 3227975)) (node (lf 53330676293663) (lf 127007486173319) (lf 66528037642281) (lf 85771570872336)) (node (lf 3288703013) (lf 62128917192781) (lf 13577312604388730732592) (lf 136351656640566))) (node (node (lf 40134925950981) (lf 12282388631) (lf 9224371956933029675162) (lf 3187075)) (node (lf 118209782145171) (lf 106115691307167) (lf 9445746397716005126304) (lf 3473749)) (node (lf 29140078370853) (lf 119311039013061) (lf 136904835899561) (lf 1736788)) (node (lf 4228259887) (lf 132505178579089) (lf 2056403) (lf 117661971955796))) (node (node (lf 918828892453707908) (lf 105565331554472) (lf 121510733455517) (lf 3522845)) (node (lf 981871590655615122) (lf 1613893) (lf 61029808136231) (lf 3424615)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 132507057823917) (lf 105563719991326)) (node (lf 62126769446957) (lf 121510599237843) (lf 16712130791) (lf 126459138850916)))) (node (node (node (lf 9463472261) (lf 8855301943827497287824) (lf 8191327264458147414166) (lf 139105067180221)) (node (lf 14161191059) (lf 95509714816837451367415836) (lf 6510338079) (lf 3506487)) (node (lf 122606218076311) (lf 47833655336967) (lf 57731273498665) (lf 3539321)) (node (lf 11342766217) (lf 16040714439) (lf 131407143362735) (lf 116560312827956))) (node (node (lf 10134560903) (lf 12148056213) (lf 1117015867454570696) (lf 141304224751841)) (node (lf 99516339626117) (lf 35738356211743) (lf 12986944728738600452128) (lf 3490121)) (node (lf 53330676293649) (lf 1035945575865442438) (lf 136904835916005) (lf 109960827043856)) (node (lf 7315365933) (lf 62128917192721) (lf 141303419347153) (lf 123158187999296))) (node (node (lf 110512261111943) (lf 105015642841255) (lf 51133398294557) (lf 3252619)) (node (lf 118209782145159) (lf 864796144299262110) (lf 15436906723) (lf 3490135)) (node (lf 125905692598437) (lf 8560262138234951729288) (lf 132506789159081) (lf 1884262)) (node (lf 11879702671) (lf 132506252353681) (lf 1728691) (lf 131955623329876))) (node (node (lf 113810124972175) (lf 12685107355) (lf 123709890928797) (lf 3211559)) (node (lf 33537319477269) (lf 55530236715013) (lf 13208364209916567142438) (lf 3342701)) (node (lf 127005875314855) (lf 15906480325) (lf 139104127590573) (lf 125354929586206)) (node (lf 62126769446929) (lf 990910679573217428) (lf 16577781943) (lf 131956831289446)))) (node (node (node (lf 10000375941) (lf 12550856883) (lf 9076798001593970114710) (lf 1153060609606910172)) (node (lf 12013756563) (lf 139101174472885) (lf 123710025195735) (lf 3375425)) (node (lf 8191210140627843104910) (lf 118211393167559) (lf 66527500755017) (lf 3359103)) (node (lf 11879653513) (lf 16040714383) (lf 131407076245678) (lf 126455917625396))) (node (node (lf 11208351879) (lf 34638307581975) (lf 14967087323) (lf 141304224555201)) (node (lf 810733704834072708) (lf 4228341815) (lf 123710025212065) (lf 3244363)) (node (lf 106113677910161) (lf 12101532530700077023300) (lf 132506789404873) (lf 138548129792016)) (node (lf 15906250925) (lf 114912858284177) (lf 9445818464107209818288) (lf 136352327729216))) (node (node (lf 110512261177481) (lf 12282405033) (lf 68725987057693) (lf 3416479)) (node (lf 87421711769747) (lf 1441187619047702576) (lf 128108474179749) (lf 3318163)) (node (lf 125906229436549) (lf 1695949) (lf 9150666052579047833768) (lf 86871887822876)) (node (lf 16040452263) (lf 14698586323) (lf 991317) (lf 125358687682646))) (node (node (lf 927837191354310790) (lf 16845856923) (lf 139103053717709) (lf 3424553)) (node (lf 103914654638235) (lf 125908377215173) (lf 127008828350631) (lf 3375473)) (node (lf 127005338427527) (lf 8707854109071898083468) (lf 1135039063399170220) (lf 105564391079976)) (node (lf 106114751783057) (lf 1761367) (lf 16712130777) (lf 138555109113976))))) (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 1540282755446259734) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 35738221977645) (lf 9298167940976811278492) (lf 3309867)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 9076843046387410583718) (lf 3539313)) (node (lf 10920940892388331929636) (lf 7449731143) (lf 7584210991) (lf 126455112319016))) (node (node (lf 13221798021) (lf 1387141674136010772) (lf 136904298930391) (lf 7449862207)) (node (lf 29139004465157) (lf 139100905906333) (lf 122610245099679) (lf 3522881)) (node (lf 53328528793629) (lf 127007083520135) (lf 66527500738601) (lf 3506559)) (node (lf 1532077) (lf 62128917192783) (lf 13577312605488510992432) (lf 117659958689846))) (node (node (lf 7305658333200028598407) (lf 1396149973036613654) (lf 14967070875) (lf 1157563658807279808)) (node (lf 10256632915856606773254) (lf 106115691405471) (lf 9445746397716005191888) (lf 3211601)) (node (lf 123708011454609) (lf 119310502125765) (lf 132506789388489) (lf 1490998)) (node (lf 15906349229) (lf 132505178579145) (lf 2023635) (lf 126457259802696))) (node (node (lf 95118293082253) (lf 16711688373) (lf 123709890978005) (lf 3383707)) (node (lf 120409073901723) (lf 12953575601) (lf 1062975421309026468) (lf 3514795)) (node (lf 56627600613383) (lf 6241787981) (lf 13429788191944442740780) (lf 125354795368476)) (node (lf 35737416622121) (lf 981902380739747986) (lf 827477) (lf 126458870415456)))) (node (node (node (lf 4630585349) (lf 8855301943827497320616) (lf 119311441649815) (lf 141304224768237)) (node (lf 10134659219) (lf 68723839311901) (lf 6510338135) (lf 3522869)) (node (lf 52229017165847) (lf 1630279) (lf 62129454243941) (lf 3449251)) (node (lf 97318121824421) (lf 14966989007) (lf 132507192058063) (lf 100067638165556))) (node (node (lf 2617434119) (lf 103915996995749) (lf 136903762026697) (lf 210014103650366)) (node (lf 99516339626131) (lf 35738356244535) (lf 1843297) (lf 3293511)) (node (lf 35736342732817) (lf 127008023044231) (lf 62129453998121) (lf 86871082516496)) (node (lf 4094042157) (lf 62128917192777) (lf 141303419363565) (lf 109964048269376))) (node (node (lf 40134926016521) (lf 12819292327) (lf 1810525) (lf 3195139)) (node (lf 100615985488007) (lf 105015911309471) (lf 9445746397715736690848) (lf 3359063)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 128108474212521) (lf 1753174)) (node (lf 7449485359) (lf 132506252353737) (lf 2056371) (lf 123159530176596))) (node (node (lf 87420906365063) (lf 136352328237236) (lf 139103053766813) (lf 3522847)) (node (lf 981886983952629915) (lf 46734412161093) (lf 1612349146718330950) (lf 3457383)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 139104396091597) (lf 109961766567966)) (node (lf 35737416572945) (lf 121510599237829) (lf 16712130775) (lf 131956697071716)))) (node (node (node (lf 10000343173) (lf 12282405043) (lf 9076798002144061571222) (lf 139105067049149)) (node (lf 10403111059) (lf 139101174472891) (lf 6376087639) (lf 3522871)) (node (lf 7010483411371519295630) (lf 56630687948871) (lf 66528037642343) (lf 3187075)) (node (lf 11879653541) (lf 13893165199) (lf 131957436235982) (lf 117659824472116))) (node (node (lf 11208302727) (lf 103915996881045) (lf 1117015867454554312) (lf 141304224751809)) (node (lf 117108525670533) (lf 4362592311) (lf 1585320401457250336) (lf 3539273)) (node (lf 10625756950164884652048) (lf 1646665) (lf 128108608659657) (lf 116557896908816)) (node (lf 7315234829) (lf 101553310987325458780586000) (lf 9445818464107210014928) (lf 125357211287616))) (node (node (lf 92918464454789) (lf 100617327796375) (lf 68725987057749) (lf 3293443)) (node (lf 819742003734659206) (lf 1581121) (lf 1876069) (lf 3539287)) (node (lf 125906229469349) (lf 8560262142083443769480) (lf 136904835670185) (lf 1966192)) (node (lf 16040468655) (lf 8855446076609906966728) (lf 1126035161941164210) (lf 136353669906516))) (node (node (lf 96217938911367) (lf 12819325083) (lf 139103322218701) (lf 3227943)) (node (lf 51131384602653) (lf 11953940565911115702276) (lf 131407277777095) (lf 3211631)) (node (lf 127004935774343) (lf 13758931085) (lf 130307497500845) (lf 131951999451166)) (node (lf 106114751783081) (lf 972894631594852500) (lf 16577650871) (lf 136354877866086)))) (node (node (node (lf 11074117765) (lf 12282388627) (lf 123709622509781) (lf 1153060609606910140)) (node (lf 14161240211) (lf 139101174472877) (lf 123710025195679) (lf 3408193)) (node (lf 8191210140627843072142) (lf 127007486189767) (lf 66527500754985) (lf 3383707)) (node (lf 8560081976655523119240) (lf 8781650092566125265038) (lf 1974385) (lf 131953475846196))) (node (node (lf 13355835527) (lf 1396149973036613654) (lf 14832853203) (lf 141303956250849)) (node (lf 1237015) (lf 4228341791) (lf 141302345490649) (lf 3260747)) (node (lf 123705863954577) (lf 12101532526851584983048) (lf 132506789404841) (lf 1277980)) (node (lf 12684992677) (lf 132506252353743) (lf 9445818464106941382832) (lf 138551351017536))) (node (node (lf 756683911430455428) (lf 16711606453) (lf 51132995575837) (lf 3449251)) (node (lf 102815008792731) (lf 1441187619047702560) (lf 130307497435301) (lf 3375457)) (node (lf 810742502202318980) (lf 1794253) (lf 9150666052578913616040) (lf 92369446043676)) (node (lf 16040583343) (lf 14295916691) (lf 991285) (lf 126458199326806))) (node (node (lf 44532435656713) (lf 9224227824150620029082) (lf 121510330736797) (lf 3506473)) (node (lf 88521223348365) (lf 117111478853765) (lf 131407143297191) (lf 3441009)) (node (lf 127005875298439) (lf 1695823) (lf 1135037413527748780) (lf 109962437656616)) (node (lf 132504104607919) (lf 188022797295686) (lf 17249018073) (lf 132504104607919))))) (node (node (node (node (lf 1204359) (lf 132504104607917) (lf 119311441748167) (lf 16846119099)) (node (lf 1204243) (lf 35738221977629) (lf 1826911) (lf 3326251)) (node (lf 8117414157133615939724) (lf 954875284611965060) (lf 9076870068535266164902) (lf 3252619)) (node (lf 10920940888539839889416) (lf 5302181903) (lf 7449927759) (lf 131952670539816))) (node (node (lf 1543577607) (lf 12685058227) (lf 136903762043081) (lf 25636487262)) (node (lf 46731190509573) (lf 7084401006900703232156) (lf 122609976598687) (lf 3547567)) (node (lf 35736342749201) (lf 127008023109831) (lf 57731139051561) (lf 3539327)) (node (lf 1532079) (lf 53331750395977) (lf 13577312605488510795824) (lf 123157516910646))) (node (node (lf 1122313) (lf 1396149973036613654) (lf 14698569883) (lf 1157561459784024256)) (node (lf 100615985488019) (lf 106115691372719) (lf 8302034753247350751392) (lf 3375445)) (node (lf 864779649745649808) (lf 128107132035271) (lf 132506789388457) (lf 1572928)) (node (lf 15906218125) (lf 114912724066449) (lf 2023603) (lf 131954818023496))) (node (node (lf 112710479126669) (lf 16711590057) (lf 139103322218715) (lf 3178773)) (node (lf 120409073868947) (lf 12953559201) (lf 1062977070777794724) (lf 3359079)) (node (lf 56628540203047) (lf 7315529805) (lf 139104396091621) (lf 131951865233436)) (node (lf 62126769446959) (lf 1744981) (lf 827445) (lf 131956428636256)))) (node (node (node (lf 2483200005) (lf 8855234388183685070992) (lf 135804653068439) (lf 141304224768189)) (node (lf 10403094675) (lf 33538661785629) (lf 53332690001951) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 47834058006599) (lf 66527500755045) (lf 3473785)) (node (lf 11342766245) (lf 16040730831) (lf 132507192058031) (lf 105565196386356))) (node (node (lf 4764917767) (lf 12685058213) (lf 136904298930377) (lf 210014103650366)) (node (lf 117108525670547) (lf 4362592315) (lf 1585320401457348688) (lf 3375433)) (node (lf 53328528777233) (lf 963883583378350214) (lf 66527500509225) (lf 92368640737296)) (node (lf 4094009381) (lf 53331750363153) (lf 132507057856721) (lf 116561118134336))) (node (node (lf 92918464454791) (lf 12819292311) (lf 53332555817045) (lf 3219847)) (node (lf 118208171532423) (lf 105015642808479) (lf 9445746396616225063072) (lf 3424599)) (node (lf 55528894308389) (lf 7969930299079227113608) (lf 136905372803273) (lf 1835104)) (node (lf 7449468967) (lf 123709085524113) (lf 1859795) (lf 125358553464916))) (node (node (lf 113809185431687) (lf 136352328237224) (lf 123709890928845) (lf 3326241)) (node (lf 981886983818403986) (lf 55531042054213) (lf 1612349146718330918) (lf 3539303)) (node (lf 96218610196615) (lf 15906513101) (lf 139104396091565) (lf 116558836432926)) (node (lf 62126769446953) (lf 121510330671253) (lf 16712130743) (lf 136354743648356)))) (node (node (node (lf 11074084997) (lf 12550840499) (lf 9076770979996205891734) (lf 141304224653533)) (node (lf 12013723795) (lf 139100906021045) (lf 6376054863) (lf 3277117)) (node (lf 8191075032088930599054) (lf 56630687883271) (lf 62129454243913) (lf 3219847)) (node (lf 11342749833) (lf 16040845519) (lf 131957436235950) (lf 123157382692916))) (node (node (lf 13355786375) (lf 846776247694688404) (lf 6376104027) (lf 141304224686305)) (node (lf 117110136348821) (lf 4362592303) (lf 1585320401323032608) (lf 3162443)) (node (lf 88521357631633) (lf 44535120453641) (lf 128108608659625) (lf 117657408552976)) (node (lf 11879686309) (lf 123709085573321) (lf 9445818464107210014896) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 9076653868811560468630) (lf 53332555767837) (lf 3326211)) (node (lf 1269787) (lf 35738356260913) (lf 130307766132933) (lf 3359067)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 8855486620552901755048) (lf 2031736)) (node (lf 12819226791) (lf 8855378520966094717072) (lf 1024121) (lf 138552693194836))) (node (node (lf 113811198828687) (lf 16845889723) (lf 123709890863261) (lf 3309863)) (node (lf 85837127663780156267462668) (lf 117111747322053) (lf 131407277777063) (lf 3244399)) (node (lf 100617059360903) (lf 15906611405) (lf 139104127393965) (lf 136350046027806)) (node (lf 97318524493969) (lf 990909030104334484) (lf 2039929) (lf 136355548954736)))) (node (node (node (lf 13221601413) (lf 12550824083) (lf 119311441764553) (lf 1153060609606779068)) (node (lf 7748434236364146507923) (lf 139101174472861) (lf 123710025162959) (lf 3440961)) (node (lf 8191210140077751713934) (lf 113812943986823) (lf 57731273269289) (lf 3408255)) (node (lf 385069) (lf 1712209) (lf 62129856946257) (lf 136351522422836))) (node (node (lf 11208417415) (lf 170428463505446) (lf 16846135515) (lf 141303956250817)) (node (lf 47832446984211) (lf 4228309039) (lf 123709890961617) (lf 3293515)) (node (lf 123708011454623) (lf 12101532530700077023240) (lf 136904835915977) (lf 1294366)) (node (lf 11611185293) (lf 123709085573265) (lf 9445818463007429755056) (lf 116561655005256))) (node (node (lf 900812293645844612) (lf 16711688375) (lf 105181121531399715726983244) (lf 3482023)) (node (lf 120407194837147) (lf 11806208975238779502624) (lf 1062977070778040516) (lf 3440993)) (node (lf 1026915284316102788) (lf 1794255) (lf 1941613) (lf 98966515908636)) (node (lf 16040452239) (lf 14698602707) (lf 1024101) (lf 131955757547606))) (node (node (lf 7674566190327676371080) (lf 1548349) (lf 139103053717661) (lf 3522857)) (node (lf 103914654638229) (lf 125907571875973) (lf 9076870068535266394310) (lf 3457393)) (node (lf 819750800968704134) (lf 5436465223) (lf 1957999) (lf 116559507521576)) (node (lf 132503030849681) (lf 188022797295638) (lf 16712016089) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ff609182b305b9 0x18aa3ffc31107f9 0xdd403448018582 0x201638e86cc9007) (w 0x1bb427848078d5e 0x58c20186d10cbe 0x1a3a404c3110a3e 0x124c400480b8e3a)) (q (w 0x20360ef80789003 0x17462e385d10a01 0x202407c5810c51 0x1be1b0806b00de) (w 0xfcc2b380230611 0xf6c301861b07e2 0x3e404780e89023 0x1974390862a81f3))) (q (q (w 0x12741b048138d9e 0x2bc00448158946 0xfc41f98023102f 0x186c2e583f29033) (w 0x207606082409037 0x104c20a85f10661 0x208638e871a903f 0x1264411c81307fd)) (q (w 0x171420c48258182 0x127c18d84138826 0x2e417e83f48833 0x199438d862c904f) (w 0x1f5c2b387ce9053 0x170430d482b8fa6 0xb1416581a8905b 0x1d24216874a858b)))) (q (q (q (w 0x10bc3a7482f8eae 0x1a6a418c7570e92 0xb6616c88299052 0xfa4366871d0d8d) (w 0x4fc3dd46c787fa 0x1a72419c7e90eee 0x1c7436e48358e32 0x12d441cc71b106f)) (q (w 0x199438d862a9077 0x1bb438086d0907b 0x1974390862e8da3 0x1c64364483f8dd6) (w 0x1d442a487569083 0x20dc36648438e92 0x1b94371483787fa 0x12d4351c6a3108b))) (q (q (w 0x20d641a868a908f 0x1d5a424c321082d 0x212e3a0874704d2 0x1d1a426c6610e49) (w 0x21463a0884f84c6 0xb8a429c2f707e1 0xc8c2094847908e 0x215e15a862a90ab)) (q (w 0xb8242cc60504f9 0x216e38d86650d36 0x202c34d485d8c52 0x2186170823f10bf) (w 0xfe2100c2010351 0xad4170486385ee 0x219e347823e90cb 0x188a434c71d0df5))))) (q (q (q (q (w 0x173430e486b8ace 0x1a1436d86be90db 0x22437c1a106b2 0xe1c1fe48718162) (w 0x21ce14d861e870f 0x1a1e0d086590d0d 0x6a243ac2a30c3d 0x123425a48778c0a)) (q (w 0x21ee2c0862c90f3 0xd8243ec47f07e5 0xd5243fc46b08fa 0x19a2440c35306d6) (w 0x1c6434546698cb2 0x1b8c42688568d17 0x12042b686228dc7 0x213619184168e33))) (q (q (w 0x220e3aa85210ea1 0x18aa442c85b0c59 0x20d4171488790b6 0x22262e98416906b) (w 0x1a7c385c70d0e15 0x223638e86e69117 0x1312447c6030895 0x11b41b0489188ea)) (q (w 0x1a1634281a09127 0x166a434c8690e35 0xdcc2da48958726 0x10ec1b88360912f) (w 0x133426783911133 0xf8c070844a9137 0x199437384ec81c3 0x216e42d880e913b)))) (q (q (q (w 0x9940bf81a70441 0x217c16e489f84d2 0x228e43f88189143 0x892438c0b910e1) (w 0x20d60a781ef106a 0x8da452c2b505b9 0xdb41548357002e 0x2417b83f908f6)) (q (w 0x174c1ed83dd06c2 0x86421f85d48553 0xbf417b800906c2 0x21c415483f507e6) (w 0x229e05a83f88553 0xd84004847d05ee 0x22a645183db07ba 0xf6c1b0847d10c5))) (q (q (w 0xfd444c83f290c7 0x69c22186089133 0x226411585d49157 0x217c11e422b9156) (w 0x1d4211ec2b30ffa 0xfd418287fd8bbe 0x1cfc06480090172 0x207c14680bd047a)) (q (w 0xf64451822b0e7a 0xb5413587590e96 0x1c6c400422b8472 0x1d1211ec69b0cca) (w 0x217e3a1871b84ba 0x217c456c5e30eb1 0x22c62438856915f 0x2182433c66510cd)))))) (q (q (q (q (q (w 0xc043a84861856a 0x8fa459c3f1106a 0x226440f48b5856a 0xad4450823e903f) (w 0x22de27087509143 0x22e609882871141 0x99c39e87450e86 0x5843a088a302e6)) (q (w 0x22ee2fb884b07b2 0x22f633d870d0d3d 0xe4445fc4450951 0x138a460c11d022a) (w 0xdcc45348c385f6 0xf7431083610012 0x1814451847f07b6 0xa2414387590e7a))) (q (q (w 0x4c441a48a784fe 0x2d4461873d0ea2 0x1d541fc80a10042 0x231617b863108f6) (w 0x2282463c6070ba9 0x2dc43148c98262 0x68c0d382a91146 0x178c3a142a982fe)) (q (w 0x18d445c874690c7 0x1d0c0b088630eb2 0xa1c46288ac9173 0x12341fe48c5885a) (w 0x233633286cd1197 0x994133825d0551 0x23143a342a9885a 0x1d14130874104be)))) (q (q (q (w 0x1d0c21686011172 0xfc423d88ac9173 0xbdc45c800907ba 0x22e63a1842d0086) (w 0x1d42462c6031159 0xfd417d88cf8bce 0x23461ed8743085a 0x8843a388a71191)) (q (w 0x1d144688091113e 0xf6c46285d50492 0xaa43a188b906c2 0xc7421688a90e7a) (w 0x13e402181610bd6 0x23243a342a989f6 0x180445688a78c6a 0x22e631887589153))) (q (q (w 0x12c40f7845b0eaa 0x199434d86dd05c6 0x4c424683fd0d9a 0x97c13087470e82) (w 0x116c454874488b7 0x116e3008161061a 0xa443a386350eb1 0x47c39f4291850e)) (q (w 0x1804148845a9153 0x2316046800888b7 0xfc41f984150046 0x23461ec843f0886) (w 0x227c04b8091103d 0x175404bc24904d6 0x22ec1b0818311a2 0x116c3a6832707b2))))) (q (q (q (q (w 0x17ac15484fb0086 0x25a22dc74309f2 0x229c455409787b2 0xa440b0874502fe) (w 0x11ec4598754903f 0x1d1c09888af0c62 0x28440f823904be 0xd6c30082911132)) (q (w 0x182240fc18307b2 0x1d140bf88a7034e 0x175440f841504a2 0x22ec1ec8183012e) (w 0x116c1ad835d065e 0x13ec02181610522 0x13e42f586010552 0x4ac39f40978e86))) (q (q (w 0x206423f88ac8523 0x1cf43a180430b96 0x22b43a1445b812e 0x207e0a481849033) (w 0x10c19783d91145 0x9ac31a88ac9133 0x1d0c27c85eb0c02 0xbac19d489f8306)) (q (w 0x14b433283f90d5e 0x1d5436680b5075a 0x11fc24683fd0012 0x175440c83dd0c62) (w 0x10c186889f0492 0x17ac300874909f6 0xc9c3a6845b09f2 0xaa404b873d1132)))) (q (q (q (w 0x198436983fc88b7 0xad4246823f0d26 0x228e0428728913f 0x227c3a248a78242) (w 0x116c425874102e6 0x1cf444c83270e9a 0x58418685f7012e 0x4c443040978552)) (q (w 0x116e0b088990e7a 0x1c84367c70d0d9d 0x8aa455c3fd1133 0x116c0f787550c62) (w 0x5fc44f874d064e 0x97442f87470e82 0x25c111826504ce 0x5842f5830d0c02))) (q (q (w 0xf9c27d84f90086 0xa1c17140978552 0x47409b81210e7a 0x4ac15c82e08457) (w 0xff2115c22b0e7e 0x8ac34d86650d9a 0x16d40f181bb0416 0x82e24682d50b7a)) (q (w 0x5240a7855f116d 0x19ec37f81850b56 0x1a7c350865d0cbe 0x22be38686b088b7) (w 0x22ce25a833f0dbe 0x1ca445bc133009a 0x7bc296845b0456 0x1d041058755075a))))))) (q (q (q (q (q (q (w 0x9441308179049a 0x227c246885f0e8a 0x1c34348420b82c2 0x234611f88bb8e42) (w 0x13445348d38c56 0x1b7419f84b5008e 0x1ac419f48a78d5e 0x1ca436f804d0cba)) (q (w 0x474090813b096a 0x235e060873e91ab 0x1a3c12180bd11aa 0xeb429688a70cca) (w 0x7442de8755091a 0x97c0bf874503ae 0x82c42587470306 0x82e0b085f70bfa))) (q (q (w 0x1d4246ac04d0e51 0x7042bd48d989be 0x6a246dc4df09c6 0x1c3433d48dd8542) (w 0x237614b88dc8cf7 0xe541c583910415 0x25c210874d065e 0x13f427d82a90e92)) (q (w 0x25e27c830d0086 0xbac177855f11b1 0xaa62f087588417 0x8ac10948d98e96) (w 0x14b40f7845b114e 0x93436687410cca 0xff4128826102f2 0x12341d6885f0e8a)))) (q (q (q (w 0x18c43a38755113e 0xe541c588d90c6a 0x58418683fb065e 0x25c27d84f90086) (w 0x17943a846cd866a 0x6340dd84e1114f 0x6360e882130422 0x8543a1845b0455)) (q (w 0x5fc108c25304aa 0x7440c681910e82 0x13e4021816103c6 0x18d43a380970e96) (w 0x17543188755075a 0x1d341ef85eb0c06 0x8420c6c4fb0d9a 0x212108c1ef02c2))) (q (q (w 0x62417080470242 0x1a3c33286790d36 0x8443a282b5047e 0x1aa108c16103de) (w 0x54c30b800901c2 0x20427184df02ae 0xbac17780470ea2 0x180c186833b067e)) (q (w 0x84c43386ae8427 0x1d040b98745056a 0x13e402181610422 0x1d12108c3ad09f6) (w 0x84e0b0817310c2 0x115c22580df0e79 0x197436f84b7089a 0xcfc24986b10e7e))))) (q (q (q (q (w 0x84c3a0804d116e 0x84439481f30266 0x25c3a5830d031a 0x1d541d686350e8e) (w 0x17ac30185d50c62 0x1d34193836107be 0x112a0c6c4fb0d9a 0x1cfc108c0df08da)) (q (w 0x180c098812b0e7a 0x1cf406f873e8427 0x113422b84930896 0x1b72115c4b7096a) (w 0xad4109822b10ce 0x14b43a081730e8a 0xd841ef8603031a 0xc9c04b874b02c2))) (q (q (w 0x18d43a386cd0e9a 0x6363188755075a 0x5840b988b50e89 0x82c2d542138e8e) (w 0x1d0429681ef0676 0x1a3c35886ff0426 0x1b84332865d0cbe 0x13e418686dd0dbe)) (q (w 0x1d541d6874709f6 0x84e2b884de8417 0x8ae17582ef0ea2 0x1fc42f812110c9) (w 0x1ca43a88063029e 0x524023804d09c2 0x16ac0c281890abe 0x198434f86fd0cfa)))) (q (q (q (w 0xcec35886b30cba 0x1382031c52d03de 0x148c3a882538ae2 0x1a3c33286af0676) (w 0x63c3a282b5047e 0x24031874102e6 0x10c0b0830d07c2 0x1752031c4fb09f2)) (q (w 0x240d4821f0c0a 0x137c270830302a6 0x17ac0b888a70ae2 0x13ec04b874b0086) (w 0x11c451417389f2 0x6240e881210266 0x8e415a817f05c2 0x1fa0c7c74102c2))) (q (q (w 0x11c394873d00ce 0x62409081330262 0x48408e421f85c2 0x189439f84b501a2) (w 0x1d1410f82ab0572 0x1bf433e85a9031e 0x1974330869f0dbe 0x7bc19d86b10d66)) (q (w 0x18c0b987410a5a 0x584186818d0456 0x1d2c27d84f90086 0x1d1c366874d012e) (w 0x18c43aa83ad0c6a 0xdbc26f88a680c7 0x18c0b9c3d506d6 0x1d2c27d84f9095a)))))) (q (q (q (q (q (w 0x1d341938335012e 0x6a2031c6310d9a 0x5ca0c6c299054a 0x224a0b9c335095a) (w 0x8c1bd418f8902 0xd840d480090aee 0x41c06f80dd011e 0x41e0c7818d0212)) (q (w 0xd84004860301c1 0x63c083806700c2 0x4c410584b680c3 0x1d541d6874708ae) (w 0x1cf409b806081c3 0x1e403d817301c2 0x13e4021806303b2 0xc9c04b874b09f6))) (q (q (w 0x18c431a86cd0e9a 0x18e41c862a80c3 0x47408b827505a1 0x41e32c865681c3) (w 0x17520b9c219013d 0x162c314420b8436 0x1244348865d0e42 0xaa210fc8d3047e)) (q (w 0x18604b874b00c2 0x1b4a115c6350551 0x9d634982558dca 0x18aa14cc30d113d) (w 0x17a442f42a98556 0x116e0a7818485df 0x8ac3a3829905dd 0x1d24190874d02c2)))) (q (q (q (w 0x18604b874b00c2 0x217c115c2b511a5 0x17843ac86350e8e 0x58403084870bd2) (w 0x1752030c0970e96 0x17a43a542998c06 0x1d1a291c09705df 0x1d0c132885f113e)) (q (w 0x148e0b0830d0a46 0x22a232bc5e10e95 0x234c30f84930882 0x89e30185d5044e) (w 0xb8437a81ef043d 0x47435c81210c9e 0x199439f83590d36 0x1a3c24484930922))) (q (q (w 0x87e15a823f11a6 0x89c10f836306c1 0x7640eb86570eb2 0x1d040bf82b50392) (w 0x99412e82670e8e 0x584274874310be 0xc9c04b84fb0086 0x1804205840d080e)) (q (w 0x13e42f585230e9a 0x25c3a585e900c2 0x25e41b84b080c3 0x87e2de81bb0b69) (w 0x15f2113c4210c01 0x5fa10fc5b5043e 0x90a0c8c1d10322 0x1b94359440784ea))))) (q (q (q (q (w 0xcfc291c67d09f7 0x7bc29683ad0312 0x196614688a08c9f 0x232ec3b30969) (w 0xba2328c6530ca2 0x462329c1d703a2 0x2f4122465f81ba 0x19961ef88c68cc3)) (q (w 0x1a5233ec6630cfd 0x5c40d4467f8cc6 0x1a4615586288d1f 0x1a561d6852d067d) (w 0xcea331c6630d19 0x1a040d0468d875a 0x1ace35d83588d03 0x1b8435dc7010dfd))) (q (q (w 0xeb41d987328d9b 0x196c36483e88da7 0x1b262b984e08cb7 0x192632586490001) (w 0x232a203c4070801 0x37c1b0464b861a 0x25e24680968dcb 0x1ea237ac1c5054d)) (q (w 0x179c3da46ff8bce 0x20de18284e28e67 0x61a430c5e30fad 0x4120a7c14f0a4e) (w 0xc141fc486581b6 0x224e2f387f090cf 0x228e15c84930c55 0x22a61ee821d0ba9)))) (q (q (q (w 0x2bc45bc0db013d 0x237e35184b6918f 0x1f3a470c5e90fad 0x1c7433c48e38bce) (w 0x239e31885bc91cb 0x209243ec3dd10f9 0x17a43d748258582 0x23ae2f487a291d3)) (q (w 0xcfa476c5e90f95 0x9e42ea48ef808e 0x76403c427984f6 0x9ee05e840080f3) (w 0x91e12382750801 0x9d631388690b49 0x47408c83950dc9 0xf641fa4119902a))) (q (q (w 0x126415c862a8dcb 0x23c62c08626902b 0x1c82434c8690b51 0x226431748f38e1a) (w 0x68c0d282d28c5f 0x14cc268850485a7 0x127c20848f58bd6 0xf7c24d841091ef)) (q (w 0x32c1f0841691f3 0x32c00448fb8bea 0x23fe2c084f291fb 0x240627986d10801) (w 0x21ba481c3930b31 0xcf22c3c5870b12 0x13442804589900e 0x1bf638686fc900f)))))))) (q (q (q (q (q (q (q (w 0x16a2482c6eb0b4a 0x241427749078df6 0x24262c084ec920b 0x13ba485c5810b49) (w 0xf0c267490d907e 0x23cc375490f88ea 0x20fe41f84ec91e7 0x1332376c7010dd9)) (q (w 0x127c2664701877a 0x23943734911877a 0x23961cf84ce8dcf 0x16ac358c6fd0d61) (w 0x1bf602683b10682 0x9f2489c07103c1 0x22641ff491581ba 0x24662bf84fe922f))) (q (q (w 0x1f1248dc0dd0209 0x1f5a48ec52f0a3a 0x24862eb891f8bb6 0x1412491c5670c39) (w 0x121c08e4925806e 0x24a61d88340924f 0x2495c36f099d 0x17843ea4107820e)) (q (w 0x24be24d8412925b 0x1fb2498c04d0681 0x1dda499c52b0a4a 0x1c408e4935904a) (w 0xb662c082d8926f 0xb6249cc32506a9 0x1ce216cc4990572 0x1a9239cc1ef03da)))) (q (q (q (w 0x7408446a58d4e 0x24f618884f09277 0x245e24c89171029 0x1d5249fc1b70419) (w 0xe724a0c72903e2 0xc44480494380e6 0x1c3437549018b02 0x1c361d887288dd7)) (q (w 0x137a4a2c47107e5 0x6a24a3c56905f2 0x24624a4c29d052a 0x134427f4919861a) (w 0x1cc40f887b89297 0x19b6353866c929b 0x1f1a4a7c4d70c35 0x13924a8c52f0a56))) (q (q (w 0x20324a9c61b0b92 0x7c401480d8736 0xee01d80789007 0x89a03cc4230831) (w 0x144449e42278bda 0x46609c81188833 0x1bf21c3c497070d 0x145c480451183e2)) (q (w 0x195632a80008dfb 0x682000c64d0001 0x1adc1ac41a18d06 0x1a0e35c83588c9b) (w 0xd6235bc6bd06b1 0x1b041ac46b98d7e 0xe26361838886b3 0xe2221cc6d70871))))) (q (q (q (q (w 0x1c7421c43898e3a 0x19ae353866a8873 0x2326c7150c99 0x1c5c34140018e2e) (w 0x19d638386748d07 0x682353c7070d55 0x1be435b41a18df2 0x1ab636d86ac8d57)) (q (w 0x1ae232ac6db0ca9 0x1a6433746b78db6 0x1a661ae88108cdf 0x1ba288c52d0a21) (w 0xbec1ab406f8006 0x141235cc3cd0a8a 0x19fc12046bd8be6 0x71430f46bf8e4e))) (q (q (w 0xdcc2e586c18af2 0x11c440d83f307f2 0x1b5e44582dc8d87 0x1b6e1e6855306a9) (w 0x1be62ed85d90f9d 0x1c1e3c883110f35 0x1fc2360c6c10c35 0x131238ac5d70bb2)) (q (w 0x17743cc4717877a 0x11fc311471d8bb2 0x14242bf86288f33 0x107c1fa48118b92) (w 0x24f61d683409203 0x21da4aac1c10af1 0x21de311861f0376 0x6124abc57f0b49)))) (q (q (q (w 0xb54323495982c2 0x8140fd81a892b7 0x257e0b184ee92bb 0x122431549618b02) (w 0xe941d5835892c7 0x259e2e5841692cb 0xb8a4b4c5a10c59 0xf7c108496b83de)) (q (w 0x27a108c603094a 0x36c10c83e10192 0x17943f740db815a 0x1adc378856492db) (w 0x25be41c84b08de3 0x113e227848912c6 0x6124b8c4890961 0xddc2bc497382da))) (q (q (w 0x75449f49758c3a 0x25e6023818a92ef 0x1a5a4bdc6050c3d 0x25c20d0c2930342) (w 0xdd4035429388a2 0x25c62ec87b48d2f 0x18b24bec16309e1 0x1f6a4bfc2c10926)) (q (w 0xc7c1a749818bb2 0x261605b83f29307 0x11ec429498788fe 0xaf615e862a9313) (w 0x43a42ac0cf10a9 0x18c259410f8cda 0x12ce15582e880c7 0x1fba336c0cf1099)))))) (q (q (q (q (q (w 0x34c47e484d8bbe 0x72c0e6862c91fb 0x8dc10a826e8397 0x17c419084109317) (w 0xf6420f8414931b 0x244e1678912931f 0x187a4c8c1db11b9 0x265611b89938b9a)) (q (w 0xabc31549978536 0x266e19084fe9333 0x189a4cec3d907ed 0x267e24884b50706) (w 0x95a4d0c0250011 0x124c25849a382f2 0xf6405b83f6934b 0xb8c44585f8934f))) (q (q (w 0x26ae06882569353 0x1cee395847f0e75 0x26b60f281e90d09 0x26be2c781790a01) (w 0x22f617088bd0311 0x26c62fa88fd0829 0x17d419180d3082d 0x26d635282dc9367)) (q (w 0x215a4dbc99910dd 0x181431049b99042 0x1a6c40582409377 0x26fe3738188937b) (w 0x2706104813b05d1 0x263620f83d91319 0xc224e1c57f0c4d 0x27161f983f506e2)))) (q (q (q (w 0xf04242813700fd 0x18724e3c35f00e6 0x25bc31549c98c0a 0x272e15a824092df) (w 0x1ada4e6c67f0ddd 0x18a2244c4910912 0x10841f949cf9042 0x1a8c25849d187b2)) (q (w 0x18c415187188d47 0x58c4df84f093a7 0xe2c1ea49bf8a26 0x81c0fe81a893ab) (w 0x275e18d8360840f 0x209a4ecc5e50fad 0x129c20849db87b2 0xbdc4eb49dd8636))) (q (q (w 0xfd44c78417088a 0x86405880c9013e 0x324004409f87b2 0x27c4ed8008888b) (w 0x5fa04fc5ed084e 0x277e28284ff03b6 0x278602883d106a9 0x278e1aa80190699)) (q (w 0x221a4f2c30b0699 0x124c44249e7856a 0x2c41fa49e98572 0x27b60b188bc93d7) (w 0x22d24f7c67b103d 0x58c4b086ef0cfe 0x279e0f789e68ddf 0x189a4f8c43f0c11))))) (q (q (q (q (w 0x27a41cc4b11072 0x109c2f683d90cda 0x7fc0388082813f 0x27d615c888493e7) (w 0xc224fbc3ef046d 0xe4c19849f986e6 0x211438844f589ea 0x27f617d815e93f7)) (q (w 0x1aa0b5c0c302d5 0x4e04180850026 0x1ae25183b70999 0x23ea4ffc3910665) (w 0x18dc30d4a018642 0x281623883f89407 0x2492503c5670c35 0x27ec25a4925806a))) (q (q (w 0x1e0c29087869413 0x76c27e81808a43 0xe441984a0b8086 0xf8420b8a0d882a) (w 0x124c43d4a0f8bda 0x12dc36e88210572 0x1df428d87849423 0x27f617e89fc9427)) (q (w 0xfda50ac5730c41 0x17743bc4a1787b6 0x15ac0ac84e08ef3 0x286e29487869433) (w 0x18627f80610a01 0x1ffc317c5810c5d 0x4ac24784b4943b 0x287e26884e0891f)))) (q (q (q (w 0x14cc510c4d109bd 0x31c06680089447 0x289e1ec8416944b 0x10b4514c9fd07f1) (w 0x28b6226896e9457 0x17ac29984d100c1 0xc3c1c38388945f 0x13b2187c8050b06)) (q (w 0xfc21c3c4030da2 0xbec1f8438987b2 0x28a2519c4291463 0x20142004a298852) (w 0x28de2388622946b 0x23c251cc3cd0b7d 0x23cc31448999132 0x28f60698a269477))) (q (q (w 0x28fe21183cd0999 0xfca520c4d10ba9 0x204a521c3f10046 0x28ba409c48d056a) (w 0xbf41fc4a458afe 0x4c44524a47816a 0x132a524c287114b 0x13fa525c63707a6)) (q (w 0x43c36a4a4d863a 0x127c1db84c6821f 0x29462f8899a949f 0x105a087c10f0809) (w 0x7040ae44058be2 0x295614f862294a7 0x187a424c5f11091 0x13741fb4a57853e))))))) (q (q (q (q (q (q (w 0x296e17d83f494b3 0x188252ec32106a5 0x278c4f24a5f88fe 0xb844b484b493cb) (w 0x95435286dd0e4a 0x232c24686d5100a 0x10541c884168dab 0x17b4210841492d3)) (q (w 0x298e23f89d094c3 0x14fc532c5eb0c01 0x29a6215894494cf 0x29ae1f9837107e9) (w 0xb824dec9bd05b9 0x14e43004a6d83da 0x14cc5324a6f8bd6 0x1044020841494e3))) (q (q (w 0x29d61b9857894e7 0xca606783290825 0x17b41ec842114e5 0x5ec1cb859894ef) (w 0xd8253cc50509fe 0x105c209838d07be 0x17b421383551102 0x106a440c035007e)) (q (w 0x18f43004a7b819e 0x138253ec5ed084a 0xfc20b4a7f8ace 0x2a0e11784e09503) (w 0x18042e085c30c3a 0x135c3004a858ace 0x2a1e40d8a050b8a 0x2a262b3856d0611)))) (q (q (q (w 0x215a44fc163113d 0xf644804a8b891a 0x19fc4e5490185f6 0xf6420f8988951b) (w 0x2a461dc8356951f 0x2a4e223844107e5 0x187a54ac7090bf1 0xa7430f4a9784e6)) (q (w 0x2a5e54b80e89533 0x2a6e2e085cb14e5 0x188a54ec0fb0c3d 0x128442a492b9256) (w 0x2a7e1ee83f290ab 0x138a4e4c5671391 0x126c4474aa189a2 0x2a8e31d8872911f))) (q (q (w 0x186a552c2b505b5 0xdbc1f88aa78b96 0x14344844aa986d6 0x7cc1d885a88a1b) (w 0x2aae0e2857a9213 0x1412556c1ef0b51 0xc842f689df1102 0xad431448818a7e)) (q (w 0x20ee41d862c955f 0x2882558c4d11101 0xbec1a64a2185f6 0x2ace18d83b90a8a) (w 0x26a255ac5910b6d 0x4c416e4ab7850e 0xe2617d83889573 0x105255dc1610311))))) (q (q (q (q (w 0x173c26f4abd87be 0x138c52984de957f 0xd5a560c5cf14a7 0x160441f4ac3879a) (w 0x21aa41fc2ab090e 0x17d412b4ac58c6e 0x2b2623883f0958f 0x572565c35d0955)) (q (w 0x15c1a741bf837e 0x278c1b9830a80af 0x7d41004acd869a 0xe4c01b833283eb) (w 0xc2a100c34d06ae 0x82a1f7c02307de 0x10ac300420b8be6 0x2b46012815c959f))) (q (q (w 0x1384569c4df037a 0x159c435861b0b92 0xeec4a14ad58c62 0x6a40c689ba9287) (w 0x2b5e29485f89377 0x2b661ee80b102e5 0x223e23383df111d 0xb3446e8a150351)) (q (w 0xf0c1b04a15859e 0x230c4994adb876e 0x15d42724add8a16 0x214e23788528aeb) (w 0xffa56fc37f0631 0x9541ff4ae1891a 0x95640e80c10d26 0x1a6c571c8211029)))) (q (q (q (w 0x1064368840295cb 0x1b9c27746d18622 0x21407e808095cf 0x276e20f89da81fb) (w 0x1bda403c179100d 0x123431346f78d4e 0x2bae0ac86c895d3 0x266a576c39b0b31)) (q (w 0xdcc183499b89a2 0x2bc624388f095df 0xfda115c48d0455 0xdbc26f4af385f6) (w 0x2bde217860095eb 0x71e1bc81c70af1 0x288a57cc48d095d 0xe342674afb87da))) (q (q (w 0x2bfe15c82dc95fb 0x133a580c36508c5 0x201a581c3cd0852 0x86c48a48078be6) (w 0x2c161cf84b4922b 0x16dc2df838f0b35 0x2c260128306960f 0x2c2e2b683c90b7d)) (q (w 0x2512495c4751255 0x1c62586c3d9083a 0x23cc4784719853e 0xfbe1b883ee961f) (w 0x2152530c3d914c1 0x107c1c448558846 0x1c6631c87188713 0x18235cc4290d71)))))) (q (q (q (q (q (w 0xdb455440618bd6 0x293e2118a4e9553 0x28f2588c5eb1481 0x107c5594a3d8bea) (w 0x1a6623486989567 0x283a589c51912c1 0x2b744a84a0f800e 0x27a609589e895bb)) (q (w 0x271a408c5c11021 0x125c18749c786b6 0x140c2e18506861f 0x140e289895e892f) (w 0xc3a283c54315a9 0x172c52c430f8746 0x257e30f8623132a 0x296605b82a308fe))) (q (q (w 0xd2c2de859106c1 0x15e41848199032a 0x6a4012837302be 0x180c0e083f307ee) (w 0x265431185cb0c0a 0x11fc05b82a310ea 0x65648e8a1282bf 0x90a0ccc8d50e91)) (q (w 0x11b443a48d582c6 0xdcc311491d8c06 0x2b561b88b089427 0x7342774b1589c2) (w 0x2c5e18884ec839b 0x2c662b782a10c45 0x2c6e1e684290989 0x2c7620c89cd0485)))) (q (q (q (w 0x21c41fb834507e5 0x2c8605f8242963f 0x2ae32486670155 0x1fba324c7150ff5) (w 0x192632485df0e2a 0x1d6a0f0c57f03c1 0x1caa333c72d025e 0x4a633381250252)) (q (w 0x2b22333cafd0991 0xdc209472b883a 0x21a4316472d8066 0x17c419088f890d3) (w 0x15e17e805695fb 0x186a17ec4950c4d 0xfda591c6c10ae6 0xd942584b258b9e))) (q (q (w 0x18c43004b27896a 0x10843a64b298bda 0x1aac36c4b2b8eae 0x266a580cb01165b) (w 0x2cac3a5499b8a6a 0x26d43934b2f8bee 0x228e09582b91146 0x26d60e081b70b71)) (q (w 0x16a2598c3ad10d1 0x12343164b33875a 0x2cde0838358966b 0xb7417182ad1359) (w 0x284e1b88a12935b 0x187431186030905 0x2cee2e6861a9673 0x1c363aa870d0e91))))) (q (q (q (q (w 0x3ba59ec68f092d 0xba259fc09d088e 0xa9a5a0c1c50376 0x2cda5a1c1a3034e) (w 0x1a9c18c42ed85da 0xcb453d46a78d66 0x29ee0b1823e8d67 0x137a407c821101d)) (q (w 0xffa5a2c4e115a2 0x23c0044b47817e 0xf64395408f8046 0x11c41ec8a428e57) (w 0xa0414286869693 0x2d3640287fe9697 0x1c4c33f81631169 0x2a025a8c5f9169f))) (q (q (w 0x10a436d4a818086 0x116e573845a96a7 0x1ffa573c3110a19 0x123457487210d9e) (w 0x2be61d68af895d3 0x21ba351c6a305c5 0x23c22b0c5630ac2 0x27b2455c3111156)) (q (w 0x273427949ed856a 0x2d5601e8330939b 0x62a5abc02102b9 0x231a0a6c14d03d2) (w 0x231e1ee821d018e 0x16a21bfc37f07f9 0x189a5acc3810b06 0x58c122459f8b3e)))) (q (q (q (w 0x2d7641088f096b7 0x16aa5afc5f90e12 0xabc342436586ca 0x223454a4b61856e) (w 0x219e05a886696c7 0x21ba5b2c16109e5 0x49425a43838706 0x1b5e36b85f890df)) (q (w 0x29b25b3c3ad095d 0x113425b4a6d8266 0x3ce07982da96d3 0x11825b5c0c3020d) (w 0xff2230c6ab0db2 0xc40c34adf95be 0x21dc329825696db 0x18ec30f82e90b82))) (q (q (w 0x2dc60be850496df 0x2e005800f0315 0x3e0a582850449 0x13924c9c99316dd) (w 0x1b40224b6f8ae6 0x2dce12c8744808b 0x15142734b758e86 0xac5b64b778ace)) (q (w 0xb401381868057 0x1eca013c02b0802 0xd92015c6370c72 0x6fa1b2c46106d2) (w 0x10dc1b241bf803a 0xa3c112436596b2 0x58c279414b8296 0xda62e484de851f))))))))) (q (q (q (q (q (q (q (q (w 0x90221bc53109bd 0x340c34461817e 0x3659081070022 0x10da008c57302b9) (w 0x6bc4b9443789a2 0x5460d88150835f 0x25ce3a7813f0e7d 0x1a12590c1ef0b55)) (q (w 0x16045564b598562 0x2de635d85a496db 0x1a12550c5371541 0x1002140c281050a) (w 0xe7c4774b7b8626 0x1cf4054874291df 0x2dee0618b7a8153 0x6a2550c1551541))) (q (q (w 0x6a2101c1f90406 0x424082806501ba 0xb340d44065831a 0x6f431140dd859e) (w 0x2df646e861e859b 0x16f21a0c39f0681 0x6a25bfc3cd0aa6 0x246c0d442c38586)) (q (w 0x2dd43a3491b831a 0x2e0e12c87a69703 0xbb2161c2c70585 0xef426542c785e2) (w 0x197c0d442ed8c6e 0x16142d242f181ba 0x16262c483fc8cbf 0x281c2a3856706d1)))) (q (q (q (w 0x2e1610382e886d3 0x16a25c3c9030a01 0x54c36446cd8d9a 0x2e262c7850082a7) (w 0x16ea5c5c4a305d9 0x204c1ff4b8d8b22 0x18dc5034813891a 0x159c2a384e0971f)) (q (w 0x2e4e2b981a89723 0x245a5cac371060d 0x2bbc27049178182 0x1a943824b9789c6) (w 0x18a42bf85009733 0x2ba62c08ae89737 0x138c270802315dd 0xc5c0b4824695df))) (q (q (w 0x91e5cc82e082d3 0xb82034c3bf00d1 0x99c3ab431783ce 0x139a5cec7430bb6) (w 0x2e425cfc56905f2 0x17a45ce4ba189a2 0x197e0f3865e973b 0xcca4abc9570a01)) (q (w 0x2e8e1a983570716 0x13ba5d2c5c309c5 0x270c5174ba79476 0x2eae16782569753) (w 0xd825d6c3c9099d 0x23cc43d447788ee 0x2ec61d985a8975f 0x2ece09981f305c1))))) (q (q (q (q (w 0x2ed6233847506c1 0x14225dbc39f0675 0xab45ac4bb9865e 0x2d6615c887a855b) (w 0x66c5c88b0b0615 0x1b6c4f1834d032e 0x270c0304b91879a 0x2eee0f1818a9387)) (q (w 0x2ef60d4859306c1 0x164c1cb839b01c1 0x77c46088f4977f 0x16640ed81dd1183) (w 0x24a602689289783 0x1e863d085490f51 0x17a45e1c2650e85 0x2f025e3c747178b))) (q (q (w 0x25d443b4bc1977e 0x25740fd82050c0a 0xb14174420585d2 0x2f2629f8af692eb) (w 0xbc257bc54915ed 0x5e44604bcb872e 0x23045e585989183 0xa6c56848c181ba)) (q (w 0x2b4626f84e1053a 0x1d5a5e5c5e90f3d 0x2f1e5e38bcd8bb6 0x138a5e7c1d1092d) (w 0x138a008c4df0022 0x14125e8c2ff02b6 0x15fc2db403f807e 0x2f564a482e897a7)))) (q (q (q (w 0xbe41b083b90b7d 0x2f5e26f8603040e 0x1df2290c9330a41 0x17245eb493392a2) (w 0x2f5e2b389231392 0x1d525ecc5250ea1 0x2e825edc7410a56 0x14ac3f94ba182aa)) (q (w 0x1c9c4784bdd8f0a 0x2e1e5c3850497bf 0x81a5ebc54517ad 0x16341b04be19392) (w 0x284c49185b70c06 0x2d1426f81bd036e 0x1edc2b384d109c2 0x14ac28e87b50f72))) (q (q (w 0x149628581830a4a 0x16d2109c2f90425 0x6a41b0858f0772 0x159c49189c90c06) (w 0x16dc1a18bce97c7 0x2f8c46e858f0b6a 0x134457584df05f2 0x14bc28e87ad0f6e)) (q (w 0x187a5e7c5670a16 0x15bc0d4446d88da 0x29362c68a4c97c7 0x2e245f2c1d10b6d) (w 0x245648a81a897cf 0x2f925f4c5910b69 0x6dc2df4be583b6 0x6de5a284e10696)))))) (q (q (q (q (q (w 0x2c542a184d11446 0x150c2688a2314ca 0x150c0db84de8697 0x29962f48742836f) (w 0x6a258ac311113d 0x2fae2e48605135e 0x137c2708a131611 0x159c31889230b92)) (q (w 0x8e442f4b098a86 0x287e2988a1e97db 0x9d24e1c5c91385 0x2f2213ac6230abe) (w 0x128c2624bc98bd6 0x2e4e3028b9297df 0x18842b980dd1229 0x15c4240861a922b))) (q (q (w 0x1604517875297e3 0x17245a24bf38afe 0x22ec43d4bf58c36 0x2f045174a7b94f6) (w 0x2fe61b386f097ef 0x188a5fdc36f0d81 0x2e4e0c6861f1726 0x2ab25fdcbfb0c35)) (q (w 0x5e45d54bfd97f2 0x2ffe18380109757 0xb362b982cd0d91 0x16a20dec1bd09c9) (w 0x160c48346258c4a 0x23d2483c3a3061e 0x2ab418683371576 0x19f436786bb07fa)))) (q (q (q (w 0xbf439387210e46 0xa0255dc1ef0a5a 0x148c49e4c0183ce 0x300e23c8b928a47) (w 0x12041e3806706f5 0x2212240c57105f2 0x1b5624686d51232 0xf9248cc5f31755)) (q (w 0x82c13e809d088e 0x77c5dc409d8436 0x1a5a03ac07700ea 0x108c57e420b803e) (w 0x111e2f8899a87cb 0x2e7a34bc41d1691 0x18dc585499b8a8a 0x26be2f989ae95fb))) (q (q (w 0x242a29dc53b1499 0x14b44944a4d8a2a 0x5a606181689253 0x73203ac1d900e9) (w 0x144c22d416782ce 0x7665e78524839b 0x2e421bfc38106fd 0x29640af43818c6e)) (q (w 0x116e0c6891482bf 0x2f221c0c5530701 0x97453245258c66 0x159c54189228aa7) (w 0x1a842af8b78922b 0xbe41b04a5989c2 0x245429d8a230c06 0x14fc2f586310ace))))) (q (q (q (q (w 0x7540d44b0b89a2 0x1b525a4c5bf0b6a 0x2f043aa812103de 0x1d442688a2f1616) (w 0x2f4060873f0bca 0x14fc292874f1026 0xad416a83fb0bd6 0x2bac5a446d5978e)) (q (w 0x27241b085c90772 0xa8c4e9891d0c3a 0x274e2b386310a9e 0x229c11588311509) (w 0x18c42a7875302c6 0x154c38d86d5178e 0x1234486422b94ca 0xb6a486c5810a32))) (q (q (w 0x296613f822f14b2 0x296430e855f1209 0x20c430085c10b86 0x14640f78581121a) (w 0xad43a9875502c6 0x8ac4538549178e 0x29942a9871b0daa 0x1d54486874e9063)) (q (w 0x20c4319875302c6 0x1c6c15a86d50456 0x1d245328553178e 0x8bc50f422b8e82) (w 0x1d4a36ac5671612 0x10c43a78b1514de 0x20c6318833507f6 0x229a482cbc707ce)))) (q (q (q (w 0x14b40f7886917e6 0x1d3c3aa848d075a 0x12c59b490d856a 0x12345228b30950b) (w 0x140433e8958948b 0x52442b857f0e4e 0xbac16384e31576 0x241c26885330bd6)) (q (w 0x2fc06181ef0a5a 0xfa24acc2b51046 0x1a9442082db01ea 0x18b444287270e3e) (w 0x11742298a848e3f 0x13fc18686c70b12 0x2fc4ac871f0afe 0x17ac15a88230186))) (q (q (w 0x14b448384d10a66 0x9c163445383de 0x19fc33e880508c2 0xb1a013c7050df6) (w 0x202c402846116f6 0x2c8419c818b0cf2 0x138c2af8149004e 0x7bc29682eb09be)) (q (w 0x16945fc85a8804f 0x3d41f486cb0d76 0x3d616d82e10516 0x3d607a89cf0d35) (w 0x1bec07a836507d1 0x1ba444682c71082 0x1bf42798495017e 0xc440b48a1d0b02))))))) (q (q (q (q (q (q (w 0x241448640bf82c6 0x1d420b4cbc70e36 0xcd41f385e50daa 0x113432d86e8858f) (w 0x17241758a0709e2 0x139c0b183110a3e 0x2c24117875309c2 0xb1c45385430ace)) (q (w 0x18cc38d833507ce 0x75c08c42c782d2 0x15c42bf850109fe 0x11e4601862304ea) (w 0x208c39e80bd0546 0x134431982b508a6 0x209439f81ef0a5a 0x4662f58533178e))) (q (q (w 0x14441b083bf0e51 0x188c265855f0ae2 0xa8c23c891d0272 0x484009819883af) (w 0x1a9433e82e10312 0x1ca409e80128673 0x1dc19c86b51252 0x6440bf835b0716)) (q (w 0x13fc0b08043065e 0x1cf407a857f0a02 0x121c24a802703ae 0x241c412873f0232) (w 0x2bac3aa852d03de 0x182c2f5853309a2 0xad411c833507f6 0x5a43198bc70e36)))) (q (q (q (w 0x9e45384d5058e 0x14b40f78907017d 0x9c15a87550ea6 0x12b416388a709aa) (w 0x2f1c305871b02d2 0x14b428f87f2804f 0x8ac0138740817f 0x18145f1402794ca)) (q (w 0x63407ac61f0c46 0x5a61338a648233 0x9843a24027804e 0x8ae24c8b5883af) (w 0x8aa100c2010b69 0x8ae15a881d1176 0xb1e2e085cd04ad 0xbc2013c0270ead))) (q (q (w 0x162a19cc0dd126e 0x4c439e43658dee 0xd641b18b3887d3 0xc54083844f04fe) (w 0x227c05381311142 0x274c3a9873d02c6 0x30c4538b0b0ace 0x1d0440982b50112)) (q (w 0x88c5e383e710be 0x232218ac74f0c62 0x5ec47a436382c6 0x1464005444f864a) (w 0x2fdc055867d0ea6 0x18b409081310e4e 0xb541fd8bf3110a 0x12343aa81ef0446))))) (q (q (q (q (w 0x30c04480bd056a 0x1d14412873f1026 0x2f1c18a8741114e 0x9c53285530e9e) (w 0x14b452288a68017 0x1d4c418875503de 0x1d043a28b15056a 0xf9c12e8bc70e92)) (q (w 0x2e0058a650e9e 0x23fa055c0f305c1 0x1d5a079c31102c6 0x148c0c5400b8016) (w 0xecc46f8bb2862b 0x1a426544538266 0x1cfc09c84a30212 0x56c2b88361104a))) (q (q (w 0x24744ca862302b2 0x1a631984790546 0x296434f89ef046d 0x7bc28c85810156) (w 0x171c0b189150eaa 0x2bdc3a985c10b86 0x2843a488430a4a 0x117615a84d50c66)) (q (w 0x11d425f8be906c1 0x17243008a0708ce 0x237411784e10b86 0x18cc2b38b090a86) (w 0x3bc03a811688c3 0x119c25c84c30352 0x8dc4ca82170432 0xff208bc5eb0c66)))) (q (q (q (w 0x240c0ee81df124e 0x23d4280813d061a 0x6140c581610332 0x125629984d10bd6) (w 0x1d428081910101 0xe7c38680030032 0x82c18388dd0afe 0x94c08b85a51642)) (q (w 0x12540a4815109c6 0x8e426a822307f6 0xf9c230875503de 0x13445758a71178e) (w 0x45e31985eb0a66 0x2f408b80f30ea5 0x2dec32a86710482 0x2014446867b0d76))) (q (q (w 0x1a6c34f86a11016 0x14b441280ab0e7e 0xcd4230875503de 0x1cf405380a308ba) (w 0x1c6c0348741056a 0x2c01380a107ce 0x2e4538a65178e 0x2212013c2b514f5)) (q (w 0x2c3ab40698b0a 0x28e3188a6e8017 0xffa005cb9d0015 0x29e24682b50c5e) (w 0x1f92055c5791375 0x1d02079c7810a3a 0x14743c3411797b2 0x286c49941518a2a)))))) (q (q (q (q (q (w 0x1274264419192a2 0x176c005445d88ce 0x12562e08b8888c3 0x12e62688ad3143d) (w 0x12fe3a8850f0ea5 0x130e46e897b0351 0x1802278c5c90c3d 0x179c3f74511885a)) (q (w 0x1e4a2a9c79f0a47 0x1f8a2c4c7cf0bce 0x233c3a1458b8bce 0x2d8403486848c5f) (w 0x196e1ee88b680d3 0x1fb2338c6ad15bd 0x18cc56746ad8bce 0xa6014816c8d6b))) (q (q (w 0x28c3188567036d 0x84515416d89a2 0x137c00881c10c2e 0x6de17d88c30a22) (w 0x159c2838afb0861 0x2b3c1a544318146 0x18c42b385070862 0xd821a5c5330bd6)) (q (w 0x2302218c46908f6 0x270c05e845b0346 0x28bc1fd848d07fe 0x17ac29986b50e9e) (w 0x1cf4230874b08fe 0x1cfc43c81210262 0x20144108845091e 0x15fc2d486fb0e06)))) (q (q (q (w 0x28bc0f7852d075a 0x1d241a5874f0eaa 0x17ac29981b70d6a 0x1d5c3a087450e96) (w 0x11841fd862f09a2 0x123e36684b4836f 0x1bfa2d4c0af10f9 0x1e3a363c73304be)) (q (w 0x2952365c78d04be 0x97c3a346cd88fe 0x6dc374c7450dab 0x44010893a836f) (w 0x11fc29a82fb1186 0x841fc401189a2 0x21da37bc305106e 0x1d5a0fdc2e903f6))) (q (q (w 0x17743c641b7836e 0x1c362ee87928dfb 0x6a238dc5dd0f39 0x17743a1471f82f2) (w 0xb7460082e08f1b 0x14d446147f396c2 0xe34042481389a2 0x139240ec073023a)) (q (w 0x1e5a411c5710602 0x1e340db47978bba 0x20c60f58b60836f 0x55e2688157106d) (w 0x2106141828b0d09 0x20c616e883105c5 0x1fcc418819f0501 0x24620cfc48d0ce2))))) (q (q (q (q (w 0x75c3ab4281819a 0x21920dbc1b70f1a 0x6ac17141d7815e 0x14420d5c285044a) (w 0x100a142c5eb0a7e 0xc606182430062 0x1d0c29fc5dd0ead 0x10ac53888ce8fe7)) (q (w 0x11843a587430c66 0x192e32588f490cb 0x1c8436785e70ea2 0x1c9c33f88b502c2) (w 0x21943a787471516 0x6de0db87430fe6 0x5ae4e5816b1169 0x12342f38ba90ea1))) (q (q (w 0x1d0c3f988650e9e 0x157c1668bf490ef 0x14b457c85a3089a 0xd2c2bf8755075a) (w 0x1d442688533145e 0x1c9435d88450bce 0xa143a488770e46 0x6dc13486350e82)) (q (w 0x11843a5874307f6 0x6de3f988650e9e 0xd2e2e085c91735 0x1414280839306c1) (w 0x180c1fb868f0602 0x13442e085cb0c0a 0x16bc2e847258a6e 0xc041b047f39676)))) (q (q (q (w 0x1d962f3876490cb 0x21de56b83ad1411 0x18cc2158a710d85 0x1a243cc42b0146) (w 0x20c40f7828b0506 0x1a0433a816a80d3 0x19609b806482d7 0x124201802d0c9d)) (q (w 0x7bc423402d8626 0x7cc3974403875a 0xb3c163464f83de 0x186c10d86f48ceb) (w 0x86e16382570c3e 0x20442ae832b10c9 0x221a1a5c6030696 0x157624c82b90246))) (q (q (w 0x95203fc06d00fd 0x24640d442558582 0x1cbe1848ac88deb 0x15cc2e686050de9) (w 0x296a37ac6230c3e 0x159c17d8545157e 0x11a41ed83f09023 0xcfc5a686ae908f)) (q (w 0xc4428f804d075e 0x159c29884b8867f 0x45445f811c90fb 0x137a40ec071103a) (w 0x27dc272488587da 0xd8245fc159116f 0x27e41f848c18ae2 0x1442464c61b1486)))))))) (q (q (q (q (q (q (q (w 0x179c3f548df8a9e 0x1064373814e91ff 0x17142fd88c8829f 0x180c43244198b82) (w 0x281a1b4ca0706d2 0x16341f688650c06 0x28c2b38a2f1446 0x1b9e23483608bf7)) (q (w 0xd82464c2650e8d 0x199c34c89058792 0x11c41738b03099e 0x24762e583f0921b) (w 0xef417683970b75 0x13945ab83f6924f 0x25241038b8c9253 0x17643c14295852a))) (q (q (w 0x3d64a480f48f07 0x54c1018ab50351 0x151c2b385c90c0a 0x206c2b683608407) (w 0x290c39749338d32 0x80c1b4472f88e2 0x1fb62ec87ec8407 0x47408d809501dd)) (q (w 0x5ec1958508926f 0xedc262493b8b26 0x2ea4a8c429076f 0xf0c2624959811a) (w 0x1724541497b8852 0x159c503886b0a0e 0x30458e45078a86 0x270e2e5872e932b)))) (q (q (q (w 0x243451b861f0ada 0xb9c267490d88e2 0x273e30f8bfb1397 0xfc455489cb1425) (w 0x24344e785cb0e5e 0x172c564490d88e2 0x28dc30f89f91397 0x27be11880b913a7)) (q (w 0x2024fbc3bd17dd 0x13140a380190732 0x27dc2d889f90416 0x206c50283bd0cce) (w 0x16c6238820b9266 0x16c240dc47113dd 0x2aa44e145b19632 0x1ad2499c47117f6))) (q (q (w 0x150c50389f78b82 0x2a1c5344a0588e2 0x211a504c42b08e2 0x272a4a7c603129e) (w 0x11c451b861f09ae 0x23045538ac89397 0x27da460c47110ca 0x10ac238861f1396)) (q (w 0x239609088e49397 0x2fc3e385190f89 0x1df428b87848f8b 0x130a3c2c7c50f0e) (w 0x7fc00949f79632 0x49439e4a1b8346 0x7244204a1d8962 0x1adc58c84c3135a))))) (q (q (q (q (w 0x2c9c1d0844d08a2 0x28ae09884b50962 0x12da4d6c8411359 0xe9e1d38a4588b2) (w 0xac40f2c1e505c1 0x17643a849ad935a 0x287650e873e94ab 0x73c1c283650631)) (q (w 0x18b411f88cb09d6 0x123457082b50186 0x30e40588051042 0x2eda0e7c2b703c9) (w 0xbac2dd87910e0e 0x2fd449482070a8a 0x159c14d829d10fa 0x18142e585c910d6))) (q (q (w 0x15fc2ee8747140e 0x1c24410848d0c4e 0x7962fc871109f6 0x20e04181c30025) (w 0x16ea0e1c29506c1 0x70c313857f17c2 0x70e23d84690ace 0x17242e688bf0351)) (q (w 0x286c46e89231392 0x494398876b00e6 0x1e3c3b08361025e 0x4841cf85dd0386) (w 0x11a423d84b1095e 0x21140f2844d08fe 0x17e438487111042 0x2b420e1c48d0ace)))) (q (q (q (w 0x159c503886b0b92 0xa6c25c879a83cb 0x16342db42078ace 0x2f5c5f0819506c2) (w 0x11a423d85dd040e 0x142c28e81d903ca 0x29542b387410386 0x254c11a83f68387)) (q (w 0x211458285ba83b3 0x17e44d4871103c6 0x2084313857f07d2 0x79624685f90e12) (w 0x6544fb858d17cd 0xbec43281e50a16 0x9fc3c6815f03b2 0x17042e485cb0c06))) (q (q (w 0x7962b38a0710d6 0x17e42858bd30c4d 0x1b7c0f188210e16 0x123425886a30dba) (w 0xf040ff8082840f 0x1d6c39d88dd00ee 0x4c4099875f0862 0x9fc10381210256)) (q (w 0x11ec23f844d0c16 0xbec27f819480ef 0x142c04b84df061a 0x1b7c2bf870b0bf2) (w 0x20e24684b11072 0x1cc0ac8a1b0351 0x1d6c39d88b70782 0x4c4099875f0862)))))) (q (q (q (q (q (w 0x173404181210256 0x248c4e485c10b92 0x11fc23d85dd00ee 0x182c0e181e5089a) (w 0x1de3a78a550ace 0x20e38e829b12e1 0x25e246825516e5 0x12343aa865d0e51)) (q (w 0x70c09d81fa8387 0x10ca04bc0970e7e 0xfcc1fb81c113fa 0x12a408d41c3932e) (w 0x15e409481d306b6 0x2d0417481fb0352 0x2c404b80ef0242 0x211431582ab0386))) (q (q (w 0x17e438487111042 0x1814301871d02be 0xfec311861f0b96 0x20c24685210bee) (w 0x4bc394412980ee 0xaa4102412f8e7a 0x21142588121025e 0x17e438487111042)) (q (w 0x1484094844d08fe 0x25c403b8083091a 0x168417e86b68107 0x267c3f682e31062) (w 0x1c4c35284b5164e 0x20842468711108a 0x4a629085f90e12 0x7963ae815f0ef1)))) (q (q (q (w 0x81638e815f0e79 0x2c9c03482930d6d 0x68433b81ae80d3 0xffc017819f0ce2) (w 0x23c4034819f9196 0x215c16b87ed10ee 0x73c25a899f0c56 0x19f4352860b0252)) (q (w 0x1e0c38888450e26 0x20842468999100a 0x4a629085f90e12 0x1cf20d0c1310409) (w 0x68409441af88fe 0x1e32041c0770106 0x1d52094c7470536 0x25c0db41a180ee))) (q (q (w 0x23c431582ab0ea6 0x208442284b1089a 0x14ac2fc87090e22 0x123403b87410342) (w 0x247430f40978252 0x18ac0f184b2840b 0x1134311855f0b56 0x81e24683ad15f2)) (q (w 0x6dc11fc8f10ea5 0xaa62468821052b 0xb5e004893b06c1 0x130c0e180b10172) (w 0x15c42e085cb0c06 0x187c278823f0ae6 0x12342fb83fb0c46 0x17e438482a91042))))) (q (q (q (q (w 0x1dc3aa87410a56 0x2eea0e1c0830252 0x5641a88013008e 0x204c29a831d0292) (w 0x1d241b082fb00e6 0x4842468b5d0ea6 0x12bc50e839f0633 0x1134234847b025e)) (q (w 0x81c154815f0386 0x19f441088450d76 0x1c4c38487110e1e 0x1d543a0852b0bf2) (w 0x4a4246808300ee 0x25e3a380970242 0x2c9c149899f0d6d 0x1c243888821108a))) (q (q (w 0x1b5c2fc81e916c2 0x2b720e1c48d1352 0x5445ee84d1045e 0x1e740af87670386) (w 0x81e3c3827f0bba 0x4c43b3815f0e35 0x25c0418077040e 0x7bc29589a880ef)) (q (w 0x9fc04b8741040f 0x57c14a42a980ee 0x1c24410848d0e7a 0x4c40f2852b0bf2) (w 0x1de04b80770552 0x67a008c15f0021 0xe942cf8069149a 0x21dc44384b5056a)))) (q (q (q (w 0x7bc3058207039e 0x2114389867d0d4a 0x201438786bb0e22 0x17e438488211332) (w 0x1d4a034c48d0a56 0xeb43a4873d0022 0x9d42af85811642 0x7bc38786bb0c46)) (q (w 0x484246852b0bf2 0x4c40d780690262 0x1dc0d0874100d2 0x463a78083012e) (w 0xb8c16e81eb0559 0x1de1d58a4480d3 0x24f2041cb2d08c5 0x2daa04bc04b05e6))) (q (q (w 0xc4083419f968e 0x20145a387130cfe 0x116425740318e12 0x20844cf41078756) (w 0x68638888450e12 0x26da0d7cb5d0fd5 0x208442281cf0526 0x1c440d0828b0d4a)) (q (w 0x17e40e187130e12 0xb8a0e1c131091a 0x1d1a0f2c28b03d2 0x81e25680110c72) (w 0xff41ff802f0d4d 0xbd2017c3a516be 0xeb434a833b0096 0x11441d6802e84eb))))))) (q (q (q (q (q (q (w 0x201425884b50eaa 0x17e438888450e12 0xeb43aa402f891a 0x81c3888845096a) (w 0x17743c842958bf2 0x5244bc83508553 0x1d4c17d88130a6a 0x1d5447885a10e92)) (q (w 0xbf41fe830d052a 0x12d41cf81a11602 0x19f4230860b0962 0x1c2441088050e26) (w 0xbc2fc8711108a 0x123452a8741040e 0xbc2468b26805f 0xbe2fc8711108a))) (q (q (w 0x159c3d68a210f6d 0x14bc5ed82078c72 0x1d04017850b0a3a 0xbe52a84ad0022) (w 0x24f4006823b1079 0xd6433f80310096 0x1c4427d830f07fe 0x1c2440287130cfa)) (q (w 0x13442ad400d8bf2 0x157c0a484e509ce 0x24c42d5818b05d6 0xc619a81f1009a) (w 0x12b400886390ea9 0xc4c0068b7283e3 0x1d0c32686a904ea 0xc3c08385dd08a2)))) (q (q (q (w 0x13ec384848d15f2 0x362fc8711108a 0xfe427f84d714bd 0x2dc2bf85c50b96) (w 0x13440db8627130e 0xc3439e8753053e 0x12bc22688ab07fa 0x21143848821100a)) (q (w 0x17dc21983ad0e22 0x123419a84ad07f6 0x11840f88741001a 0x1d1c2fc8a5509aa) (w 0x41e2ee879a801b 0xd8211dc48d16b9 0x1d2409783190776 0x4bc30b8a16825f))) (q (q (w 0x6dc26f82130466 0x1d4c26888130a6a 0x1d2439f82fb0476 0x3c409287550e82) (w 0x42c1ff40f18c72 0x9640db875310f6 0x1412085c2550e8a 0xfdc192817b0b8a)) (q (w 0x56405b80091236 0x204c29a81b702b6 0x1cfc3a981d709a2 0x1cf414f823b05f6) (w 0x1d240f8810b0242 0x1c4c33e800d01e2 0x2084256801114aa 0xbc2fc8709100a))))) (q (q (q (q (w 0x134429a84de805f 0xbc30b823b0ea6 0x343a481f105f6 0x17e438484ad0022) (w 0x27ca006c48d14aa 0x2c9422d86210206 0x9ba017c4df0b92 0x343a340f18472)) (q (w 0x4431c8bda801b 0x81c3dc4103895a 0x1dec295851d0a5e 0x44006850b0206) (w 0x1d02006ca55095a 0x1c444228b270386 0x40e246800d0bf2 0x42e298817d092d))) (q (q (w 0x118430581a10105 0x17e43888845164e 0x1d1408580088107 0x16a443387530afe) (w 0x1cf43ff82fd10ae 0x10cc41088050e92 0x113425685f707f6 0x12c404183fd061a)) (q (w 0x1c244028711108a 0x8943a140838bf2 0x1884050827f046a 0x137c0a485c9164a) (w 0x20c17d854516ee 0x113438986630ace 0x17e438888450962 0x12b400885f70c8e)))) (q (q (q (w 0x3408182d514aa 0x7fc40e4083891a 0x1ffc49d87528207 0x17142e783db06c2) (w 0x1941fc83f30602 0x16a423f88670012 0x19405b878c80cb 0x17dc1fd83350866)) (q (w 0x17e43848805095a 0x1cf409987290522 0xbc3a240658262 0x30c17d854507a2) (w 0x16742b380650e92 0xa4409085f90e12 0x1cf423f81330e52 0x442fb86470262))) (q (q (w 0x20c16a8a55095a 0x1d4a017c48d001a 0x1d2417d84df09a2 0x1d04297851d0a16) (w 0x191c52a8567005e 0xb5425680110bee 0x11444b2400d801a 0xbf2017c4b50962)) (q (w 0xac418b40658b02 0x1a635b80691082 0x17e2041c5d90f85 0x21443a140c393f6) (w 0x340c185dd0217 0x1c244108a8a825f 0x1d0a097c12f0bf2 0x1d14006817b84b6)))))) (q (q (q (q (q (w 0xd42097c5dd025e 0x230a0d0c54d05f6 0x17643f541c38a9a 0x7c60db875283af) (w 0x81e1b7836b09bd 0xbec5bb422587aa 0x343a881550e92 0x1e34097851b0a1e)) (q (w 0x1d4c5d08a54846b 0x8d611a878d001a 0x1d5211dc883025d 0x4bc12ac7530a2a) (w 0x1d54294874884eb 0x55413a8813052b 0x8d4097800d0476 0x146c3a4400d8f1a))) (q (q (w 0x5540db412f8ea6 0x58c45042359026 0x1e9c5a8802a8477 0x1f94008878101e6) (w 0xa6c3a3402b801a 0x18dc0948a3681e7 0x4a60158a550ace 0x121c49389050995)) (q (w 0x2084552885703c6 0x1c4c38481210d4a 0x9fc15a85f90dae 0x280c3018637146e) (w 0x65437e84710ace 0x159c50185cb1466 0x4a4015847114aa 0x78c090892684eb)))) (q (q (q (w 0x18dc15a8aa50dae 0x1d142fc87130d4a 0x4a413a81d910ca 0x172c3018a33032a) (w 0x18dc51b8a0304fe 0x29542b3802b08e2 0x4a600687968057 0x25c213ac00d0e9d)) (q (w 0xab6015878d04b2 0x1e3415680f31589 0x662156c27508e2 0x6f449442b1827a) (w 0x16440e885ba837b 0x28944fb80dd058e 0xcf20e8cb190ed2 0x1cfc1888b8b0562))) (q (q (w 0xef40e887490ea6 0x2054175830510ca 0x2e3c2e5860303b2 0x13ec52a8567158a) (w 0x17e438487111042 0xac0ca82ad0f1a 0xae13a863708e2 0x159c17d85450401)) (q (w 0xac21483cd14aa 0xae1fd82750c6e 0x4a45c18b63051d 0xc443c087b30b02) (w 0x1f9c4ad800d0f82 0x64400687e50022 0x2c5a008c5f70056 0x1c2444681298b02))))) (q (q (q (q (w 0x4a43aa419595ae 0x7462fc8709111a 0x1eb20ecc1910552 0x41a0cac7b9032a) (w 0x1eda083c02b03b2 0xba20cac63b032a 0x78c4a082ab028a 0x1d042c08a4d0c52)) (q (w 0xa6c51b855f0eaa 0x1c3c35d87091042 0x64400881070bf2 0x6543a387530056) (w 0x46008802b0322 0x41e44681290f0d 0x22343aa8ae70ea1 0xac0c885f90e12))) (q (q (w 0x3dc09a40838106 0x117c17180890116 0x1b640d981b5018a 0x1aac37886690cde) (w 0x2ab41b3816506b2 0x242451a84f305fa 0x7bc1878581149a 0x41c5718b4f0eaa)) (q (w 0x19ac44688210d76 0x1c4c384870f0d4a 0x118430583110bf2 0x22626a8191001a) (w 0xed4171807d0315 0x1bc436281b30362 0x2ab41b3837f0d06 0x208435d82fd149a)))) (q (w 0x1c3c352867d100a 0x7bc2fc87130e12 0x1df43e3807d8b02 0x182c04184d50112) (w 0x440158191001a 0x23 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242866692),(5,139096274690133),(6,1139527811834060887),(7,11363487112520941248532),(8,626467180972244047969343299671),(9,515044718053547161499015979150),(19,4169428083101386858537),(20,10847144912193109417993),(21,76473450457213846862897239),(22,6936863888217669286326006142279687),(23,123323420617480157859676189),(24,33618195383758859511485768336414239308130097111057),(29,113260906021007),(31,74357498236005667501695111),(34,59847953106111429574983815),(43,65289853509024612403519621),(48,9187550532977523703905),(49,3579091739247529934880),(50,1720437186975457367),(52,6490650874821122007319212233850909),(53,77379554463060768935116959),(55,4422080338314117699579800034803847),(58,609136323133382041685091147919),(59,12987016787980898795549),(60,1013428127551529110),(62,168800160858391532604751228656003161006121),(63,62870046294216368882516103),(71,108312298430598),(75,812122821762991257833175326725),(78,5071174397523272421231499501068471),(79,9187446939738720084127),(81,1139547611097522392),(83,34155954870289455326355478),(84,98966516178965),(85,626470203840285498540880658589),(95,1080990361453142057),(97,23690420328),(109,968373436358566035),(110,105015642783903),(112,549703412597448901392638066830),(120,136352328122423),(121,139100905971776),(122,9445872508950931841198),(124,837758051981418645),(126,62870636581021727692275848),(129,40047537162667575893057693577821429896),(133,4295393320),(135,232759024105051520956086042646),(139,125355600846953),(140,9445872508950931685533),(151,126457259958377),(165,11363433064927097757716),(166,89464348029149190027550728),(167,255046176679795866753950859272),(168,1080956277666685031),(169,9335097462319832473769),(171,8560329707623531487365),(175,1153060607123431581),(179,13208337187765825708079),(180,16711491669),(181,6287799543196566963586512156196904),(182,626472924403044530714580517032),(185,7748447747163028619411),(189,12282306612),(198,139100905914525),(199,139103053660317),(200,1080973873006977129),(204,109960826789897),(207,123625283051928447866822660),(208,69218862422772157221511304),(213,96725429056282854917668884),(215,15238046558150294536286),(219,139103724535895),(222,39216871107069651019518920144669016232),(223,98967322140813),(225,8449626716386238996644),(227,131957302001805),(229,210013029539887),(230,33249260523574189116170278),(231,1441187618040913952),(232,8854982148117014175817),(235,126459139006566),(240,7010555477762455486575),(242,11806208965891655467037),(248,139100301344855),(250,106115355779241),(253,633901772789642017670159401105),(257,633901773933556344464890044585),(258,77380587498748243787415740),(259,1044961022799651021),(261,191585055290433379673659844153039033810045840131326100),(264,1139531116677685405),(265,9335097462319832735945),(269,348491185552425198702022601028300457607318),(271,633901471333153050184327495884),(274,594281345004146902877802709192),(275,1153058409375523029),(277,4169428079253096161311),(282,76473081517828775259480151),(285,3800322046148986871840),(286,176478126268447),(287,210022156869726),(291,1661864000788758560),(297,9335097462319832735908),(298,131956831363177),(314,1139533865322225751),(316,1108009767241474203),(317,188026622500934),(320,8523220018653901873287),(322,1153058409308397769),(327,108202919607636518030991401),(328,86867928686625),(329,1585320401255530525),(330,131954818097257),(332,9335160511064878760114),(350,210013029621791),(353,106115691372716),(354,106115691282591),(358,77380587552798587014054061),(361,105565935476894),(363,609136323133400058282623778948),(364,279805581928377254618262143007),(374,76473450434700800018735264),(375,1736757),(376,549700692219197856098387468438),(382,210014103625815),(394,2292169806059954773563903186337800),(404,8191327264457945768071),(412,549700692145356836058130727057),(415,31133418946813199529615377),(416,12102005421855090442248),(421,34896172977227628620782226915981097836707658653758),(428,224306412503116),(433,31133418816193965720936477),(436,633901773564567414846898421929),(448,5132046385135418986504954857439401),(449,33551012273072582468943916),(451,33249297426092078395867158),(452,1031445275377049801),(467,12986944719391476154397),(475,77379554490089514531938505),(498,1040455223679312073),(500,85768417058849),(503,125359158239381),(513,279803768797938281253037219872),(514,8523368657784919343254),(515,391851654179504150),(521,999917878962077846),(524,633901773859796389218060247240),(536,139103053717710),(539,1085497268072390852),(540,1860038329325281306),(546,968361341193601156),(547,1071983720276877513),(551,9187519006128850985095),(553,4169401060404111065105),(558,77380587521267891392741535),(560,16979255381),(566,9445872513898667016349),(571,1013431426824650909),(576,9335083938325132976273),(580,222657614962764),(583,279807698175895012607363776544),(586,75868987556423631027691686),(587,1071984270166769830),(607,126459139006569),(632,1153060608063275196),(634,1076488417469587590),(637,3514697),(641,13208364209366676987945),(643,77380587629366377950445736),(646,1612350795918647366),(648,9445854497302006898889),(657,136354743648309),(658,1139547610426384585),(669,9076883578784056991945),(671,2031669),(681,136354744139896),(686,391848904930615325),(688,34156176249234388490338350),(698,8449626711987856973988),(707,4095641104608263618604),(708,125358554120276),(709,125359358738485),(724,1139529467276009619),(728,191585055290433379673659844153039033810045840735305876),(744,1071984270166614182),(765,633901773859769369270167445601),(786,111225344837133135849709616),(791,1867956),(804,16913465572),(805,103372345096056920938913879),(807,756683909819277361),(808,218254266122244),(809,9445602263833211363488),(810,222652312633348),(811,1736829),(812,4611978782642287149085),(813,64381867651527906635710611),(815,13577312604388730609711),(816,1396198901773951014),(818,9076816018191838306482),(819,9445746396616225054880),(822,74356907868128918866485383),(826,9261089779952412516502),(829,3449129),(830,3547433),(831,3547447),(832,217707194990636),(834,222105241501740),(835,224854020571180),(837,3416373),(838,99136086640987943144570948),(839,1040433780048076967),(840,25637150830),(842,99136086609449551411879944),(843,1139534415213011077),(844,77380587593325485431103688),(850,3547457),(854,131956697071669),(856,3023177),(857,74357461301979076927676551),(858,9335174032859749687509),(859,222657145061452),(860,8892362091552025682056),(861,3481969),(862,8560329705973257527462),(863,210560637919254),(864,77380587633869427754893516),(865,633901773527669425848832401556),(867,1121521655836229685),(868,9335097462319832473764),(869,1121495267557163060),(870,9445872506201683009693),(871,3449175),(872,31133566520765789206003734),(873,900799097895395409),(874,16711606336),(875,4464580475937247166496),(877,72846082639502610793832584),(881,194070111068215),(882,972895731307806868),(883,1139532216055480524),(884,16710631478),(885,3449191),(886,3481959),(887,4169432591648816554025),(890,5192923326018621713375473496744086),(891,70126147164368727669645445),(892,15302557817),(895,125356539822133),(896,77380144799411771631329440),(901,3449209),(902,116560313131092),(906,16913301625),(907,77380144799411771899838671),(908,1139543210634780829),(911,1040433780786299047),(914,5132071145447509560596275303620756),(917,1139534415213011140),(918,999917878961578119),(919,626466576952128180762808254664),(921,125357210992693),(924,1080943079768596521),(946,125354794983452),(962,1080990367829262441),(972,9445872506201682968733),(976,9187527987482803634230),(994,1080990367828746281),(1017,5192923329041268353362563037552806),(1022,1867901),(1024,210013230915615),(1025,108313439240333),(1026,3383639),(1027,8781695141208258961583),(1028,31133308234815862091358230),(1029,3383607),(1030,131401304367238),(1031,227056735281214),(1032,76473450452711899523522708),(1033,1040457422299799716),(1035,959353042293014660),(1036,2064564),(1037,5192923325111779756711258466197653),(1038,37222724788103240020365959704943403144),(1039,10921215642752396894246),(1040,3383679),(1041,9335083949870810767524),(1042,5838921759),(1043,7969952822025367494789),(1044,176478999003198),(1045,8744711522236567945300),(1046,1153060609405583580),(1047,119305065365576),(1048,14906410425564845801504),(1049,9150310206077084893214),(1050,279804976653788186213557207060),(1051,8560320698775009263749),(1053,4058720597062372016160),(1055,8228108106532674920518),(1056,1819489987679600669),(1057,128101158518856),(1058,3514721),(1059,1139531116745236676),(1060,8523368657784919367830),(1061,8053588008),(1062,136354743689336),(1063,12148088896),(1065,8302007727800893153481),(1066,1013428127148531847),(1067,210013029670967),(1068,9334908288592877338778),(1069,4169428067158266871840),(1070,495431697299800096),(1071,16710549556),(1072,138552692867125),(1073,1474685),(1074,1031444175731146949),(1075,8449599696438547423365),(1076,34156213156235533949059120),(1077,9445872508951536042172),(1078,1153060608666992819),(1079,12986944728737794744349),(1080,117110136283270),(1081,9445872513898734166197),(1082,9445872513898734067869),(1084,9335174024612942618772),(1086,76473450461726243993059496),(1087,121510330744989),(1088,75264155684704446714396840),(1089,131956697145449),(1090,71335183677961896854233301),(1091,423374103261872160),(1092,9076770979995400429718),(1093,3088705),(1094,3383655),(1095,1139534415481462938),(1096,77380587521269540660576461),(1097,138553766936629),(1098,131407076188334),(1099,77380144857964063808397509),(1100,188573828309086),(1101,77379554463061318557016224),(1102,1860047126223708230),(1103,31133418915278655752429609),(1105,53330676514847),(1106,11806353092076122857501),(1107,1867861),(1108,9224480046622218576019),(1109,508963389050642505),(1110,2064437),(1111,3449161),(1112,210021686714423),(1113,257520848090832965900962103304),(1114,170428664832038),(1115,4787215711312250152694669966196900),(1116,141303956250748),(1117,3137847),(1118,257511175503540295367743766536),(1120,633901773121827541580049457358),(1121,8560320698775009566884),(1122,83023128215684),(1123,959367336615452819),(1124,16711589952),(1125,188022998622278),(1126,227055661408326),(1127,1867829),(1128,210560637919270),(1129,51681207705638),(1130,1396172513025007638),(1131,86867257516055),(1132,2064596),(1133,76171182117838041390874820),(1134,139100905971886),(1135,9445854497302610878665),(1136,138552693194805),(1137,125358553333813),(1138,9445746396616224022561),(1139,76473745654672370307825840),(1140,116561117970485),(1141,116560446799925),(1142,117661971955765),(1143,12102005439999112716358),(1144,210014305050718),(1145,3137895),(1146,1121523316177813670),(1147,74357239914028594649227462),(1148,9076811514592278274246),(1149,972895730301067411),(1150,118209782145156),(1151,126459138850869),(1152,1031442526463664276),(1153,131957435981998),(1155,4169432582853663203376),(1157,13577312604388730921008),(1158,633901773084934052332917293249),(1159,77380587521266241387438240),(1160,77380144799408473029337248),(1161,71937838568131166416920721),(1162,633901773896662857967342469301),(1163,47833118335007),(1164,8523220018653901873302),(1167,138552693194873),(1168,16913170553),(1169,9445872513900143747260),(1170,9076843046387410083975),(1173,77380587521266241387331744),(1174,136353669947512),(1175,8302021240249378193558),(1177,5192923328738667936553635034046664),(1178,1116979577060253751),(1179,549711270910478344857154977934),(1180,70126220906302428157116551),(1183,8855301943827497287845),(1184,131951059410985),(1185,71939277553794800009076881),(1186,9335065929974743187604),(1187,8892375604550803497161),(1188,139101174472878),(1189,9076870068535266418886),(1190,8855301925678172479529),(1191,633901773269419509667948331221),(1192,77379554490089514330611913),(1193,77380587570812985120686244),(1194,1080994217999302821),(1195,61149477853342630497674589169261543472),(1196,810733704968315012),(1198,106115355779217),(1199,633901773121805020831254225044),(1200,13208377720715449131049),(1201,210013231210558),(1203,9261373529272213880982),(1204,9076770979996205965462),(1205,11806425149670160670752),(1206,136354743648341),(1207,436900847075967008),(1209,106113677393950),(1210,77378373745322217581052063),(1211,8855513621256522236069),(1213,77379554490089514330595529),(1214,13208337187766832390185),(1215,1720435537305067551),(1216,125358687854678),(1217,65289669037080275546341511),(1218,8117540287063797440669),(1219,9335025395928627847325),(1220,9335025395928628043977),(1221,74960485212607560323203220),(1222,1040453574143418569),(1223,9076798001594171465878),(1224,1139542110049312935),(1225,42540427871886547525338012640223690902),(1226,31133566489232894025056287),(1229,1085493418036633764),(1230,990910129817288852),(1232,108312969494662),(1233,74357461157846294518423702),(1234,1585320401322639391),(1235,8117535783463230546077),(1236,4464580475937112850464),(1237,74356870862035935812698271),(1238,122113313990048935858929693),(1239,8892375605650314944687),(1240,8191327264458147291268),(1241,7969961829224622252167),(1242,8892402627796626940069),(1243,945814603091556729632995000364),(1244,227055459901495),(1245,9335115471767049961629),(1246,2398355985748178763798),(1247,31133566412661804285370376),(1248,77380144655278989489987729),(1249,626473528386311963368935227592),(1250,68916741670855888258367620),(1251,5111763974927156791759565879345288),(1253,77380587629359780612186300),(1254,11474370266987869290534),(1255,5192923331761425220963724154306753),(1256,1121517267924459668),(1257,42540427879315699914566099891750666372),(1258,8855446076609772716231),(1259,981902929958609095),(1260,138552693194853),(1261,968391031363379333),(1262,74356907868128919269482655),(1263,609136625549358428175966994566),(1264,72846340893919642727358599),(1265,8560262142083443769477),(1266,574473094970082798742581878982),(1267,4169387534761150717984),(1268,495449289687171103),(1269,7969952822025031950483),(1270,257522660409538627833044402184),(1271,42540427879315699914566099891750609045),(1272,138555311235258),(1274,4058707070318423572511),(1275,9445872508950931742894),(1276,1067478469435760772),(1279,1035950524204638342),(1280,8523368657784315240595),(1281,9335178533710866424028),(1282,77380587629366377950486741),(1283,9445872513900143747292),(1284,77380587629359780612186260),(1285,131404995559591),(1286,4990042280206309504225034221305990),(1287,75264118746180302954217619),(1288,279805582297433744278649307167),(1289,1153060606586691772),(1290,626473226191728016115015000223),(1292,8892375604550803300525),(1295,1085497268072390820),(1297,1121526065091354820),(1299,9076770979996407218326),(1300,557139516457718221803860828308),(1301,32156604489002814551100274679851353248610029740061),(1302,995348850271567904),(1303,1121527164602982497),(1304,8449599696438547857609),(1305,8449622216635707965641),(1306,227054990180374),(1307,9445872506202488479932),(1308,77380144848956865694474416),(1309,24092983358),(1310,7969961830873688367239),(1311,77380144799411771564171424),(1312,9224480049372071608498),(1313,990910679573217413),(1315,8117540287063193264261),(1316,11806353092075787296797),(1317,76473450434700800018350225),(1319,8302025743298712903840),(1320,8781695141208057897161),(1321,70126147164355531113824388),(1322,1867897),(1323,9445872513898734166173),(1325,8449581680390569533588),(1326,70126220906306276448305288),(1327,9335178530960543547549),(1328,1121518367436087446),(1329,9335174015816043831444),(1330,1474645),(1331,1153058409308422345),(1332,9335174021313602404500),(1333,972894631594926228),(1334,11806353092076256960529),(1335,1153058409979633880),(1336,1153058409308528856),(1337,9076798002144061571207),(1338,1080994217999245484),(1339,1121518367436087431),(1340,609139043437913678975786860679),(1341,4169428083101185531945),(1342,1121528813937500375),(1343,9335137996365948010660),(1344,9076770979996205637767),(1348,9335137999112780685444),(1349,1720428389808480311),(1350,238048629940246),(1351,1139528917520589001),(1352,72846340893922941463986312),(1353,986407079945396372),(1354,27649843304),(1355,633901773896568241688337932434),(1356,9445872513898734166189),(1357,1130525566757953671),(1358,77380587633858428141805723),(1359,990910679572709523),(1360,1040457421158785193),(1361,9335178524913699397813),(1364,9445872495206566863053),(1365,1135039063399170237),(1366,111225344864159681416273961),(1367,210014103412791),(1368,75264155698215245596508328),(1369,8892362086054467592393),(1371,36573843258872980180303901),(1372,11806353092076257116189),(1374,9076798003793396162710),(1376,70126147096801536703266948),(1377,72846340934460285912645768),(1378,9335137994716412084412),(1379,7932955736241568268438),(1381,1008928925903593630),(1382,586853704731496090487578239174),(1383,9445854497302006997205),(1386,995412079304810661),(1387,206716307120201),(1388,959366236768223379),(1389,123709689569481),(1393,227054990139423),(1394,176477455261727),(1395,13208377720165559361609),(1396,508963389251969097),(1397,9335097462319832539309),(1398,131957435777167),(1399,70126147164364328548991125),(1400,210021687107687),(1401,8449599694789079015572),(1402,8560320698774741164228),(1403,9445854497301805670601),(1406,9335137996365679403184),(1407,1441187618913255455),(1409,77380144799410671918325920),(1411,77380144848956866029813934),(1412,76473745654667421163258044),(1414,1139534415213011092),(1415,197369921331294),(1416,9224493560170953719986),(1417,1612350795918270505),(1418,31133418915280305019871273),(1421,77380144799411771899814089),(1423,66498779337646440900370566),(1424,111225344855152482161532969),(1425,77380587633869427217891501),(1427,1585320401457225760),(1428,9335174030110970544343),(1429,119311306784854),(1431,136903760986196),(1433,111225344864159682557190192),(1434,1720435537305329726),(1437,1153060608667254963),(1438,71939646596761015184359593),(1439,116010960257179),(1441,864795044384989340),(1442,71335183677961894102401192),(1445,1842007985816510510),(1446,1860043277261791305),(1448,4464580496828169379881),(1449,72846082625991811911721096),(1450,1035941177416278159),(1451,810742502202318997),(1453,11437445230550092947478),(1454,227056735281246),(1456,222105711403052),(1458,13208620918393929523270),(1459,12987016787982040137801),(1460,1585388571379499040),(1462,111225344837137533896237097),(1463,9335083949869669654692),(1464,74357498236005667501957255),(1466,12952453172),(1470,9445872513898734067886),(1471,77380144857960215047700649),(1472,4295409716),(1474,77380144655278989490208928),(1475,74357793388417197140197542),(1476,74357830281905344559308966),(1479,9335178533710396661980),(1481,9445872502353861918877),(1482,995412079304810628),(1483,70126147164364328548991108),(1484,3023169),(1489,574473699433001609407595872390),(1490,1112516666678870180),(1491,495453140528119846),(1494,77380144799410672119685280),(1495,1616854395545960510),(1496,111225344864159682556985361),(1497,11806425167262682431505),(1498,139103322218702),(1502,8818584118607547416748),(1503,591805161882311353947127013526),(1505,16711688244),(1506,16711688277),(1508,1153058409308496073),(1509,136351522422869),(1510,2031701),(1512,8560320698774204096645),(1514,77380587377136757714043040),(1519,237502095745118),(1522,9445818463007429484711),(1525,626473529050466816413817823404),(1526,16711606324),(1528,9445872513899338244253),(1533,77380587633869427754893521),(1534,4103505915361204218941152709762555478475636777),(1535,42041541452770861791971978035911262340),(1537,9445872502354197463197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2687065,get4 s2687065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2687065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4a00ec01d02b9 0xdc1a640118022 0x2bc4262408386ae 0x208435d85a3073e) (w 0x16042fc87090e1e 0x10a40a8861b0abe 0x1d542388a330b96 0x22431d87468113)) (q (w 0x182c03e87548113 0x13540a88335001a 0x1d0413a8a550112 0x463a980110056) (w 0xd82015ca351529 0x2e3a03ec3b9078a 0x22631b84710406 0x70a045c2550e9e))) (q (q (w 0x1d22062ca330b9e 0x1d0c0aa80c503a2 0x177413a84710112 0x2954008800d0116) (w 0x460cb8356801b 0x6dc006c00d0ea5 0x18844aa82368117 0x3c62fb80f0818b)) (q (w 0x27da07bc2231701 0x8bc0ce4107834e 0x188426e82368253 0x11c4079895e826b) (w 0x3ce52a82750116 0x17dc079863b04dd 0x6a2079c23904ea 0x180c2b8857305ae)))) (q (q (q (w 0x2a8c31185c10c0a 0x2e43a3863b0536 0x11c426880f30162 0x3452a82750116) (w 0xffc243811a81e7 0x51618283f7167e 0x22a0a8c30509c9 0x1392079c0f301ee)) (q (w 0xaac50a834b0c1a 0x159c5f2849481ef 0x5962688b8f0a62 0x3c607982d501e1) (w 0x31c06681450011 0xaac03a8919017a 0xb8c16d873f0242 0x7bc2f982150aba))) (q (q (w 0xfec39e87550e8a 0x201438986a509a2 0x17e404587410e12 0x9d423881650322) (w 0x3c4079800d14aa 0x2374151829704fe 0x56c0a840758116 0x546140873e828b)) (q (w 0x854454855d0012 0x1d543a281ef0be6 0x1d0452a84d10e7a 0x183c0a2800d0116) (w 0x237403a86370c32 0x3cc04584d10546 0x3c40068a5504ea 0x24571815080eb))))) (q (q (q (q (w 0xa43398001010e 0x63a284e90392 0x18842af84d912ad 0x58400081a90c0a) (w 0x62c0c2804b0092 0x1d140f785f3042a 0x2b1400684d10eaa 0x19f4384814908e2)) (q (w 0x17e438786bb0e26 0x29540ac815b0e82 0x262c0c880018116 0x17dc0788075158a) (w 0x3cc16a808b08e2 0x22a014ca5504ea 0x3dc12b40758462 0x157439f80cd0dea))) (q (q (w 0x17cc10a817d03de 0x4004873d0eaa 0x13442fb87410e8a 0x208405b80b90162) (w 0x2b140c885f90e12 0x22c01480f100ea 0x295423880f3001a 0xd02000c74904ea)) (q (w 0x7540ce4029808e 0x1a3c0d489250ba2 0x4427808a80eb 0x4a40148012819b) (w 0xb6c39481e300e2 0x1a9427d8121025a 0x1c4c38886d70e7e 0x1cf42fc82b5122e)))) (q (q (q (w 0xbac151827f052a 0x54c14b868f1542 0x23743a284d10a6e 0x85c03a80088027) (w 0x4d2014c5c70432 0x11c412d87250026 0x9d404480cd1046 0x22c0aa8aa10052)) (q (w 0x429b815702a6 0x4e0068a5509a2 0x78c394804f0339 0x1a9436b82db025a) (w 0x5aa014c5f90e26 0x197c014828b0506 0x1c4c387867f0d76 0x1d5439e85f9056a))) (q (q (w 0x13a40aa8183052a 0x96c3a281750a6e 0x4c05880b70012 0x13842af81570112) (w 0x22c29b84d102aa 0x3452a82750002 0xd32000c749019a 0x2c40048adb064a)) (q (w 0x11c42148a29108e 0x15cc045815b04ea 0xbec29a84df046a 0x295426880011026) (w 0x18e43dd4001801a 0x1064300400d8c62 0xa600087568027 0x23243a7889f10bd)))))) (q (q (q (q (q (w 0xc4411187410052 0xe844db40758c5e 0x1d2403a87528113 0x1b0c2d886b480eb) (w 0x10ac132881b0832 0x11c4317815f0052 0x2d84314408b80ea 0xea41d185630d6e)) (q (w 0x1c8c55685a505fa 0x2b9c44686ed0df6 0x1e143fb81ef0b02 0x1fbc3c487f50f76) (w 0x18cc31d86370f92 0x1d600080750116 0x232c4db83370299 0xe8440288210cf6))) (q (q (w 0x12d4593869b0d3e 0x7243718a2b0526 0x1234098852713ee 0x22e09882b5145a) (w 0x158406c84510871 0xb404b8b210ca2 0x201445786bb0d02 0x1b842c2828b0506)) (q (w 0x123c20186dd0dbe 0x12341d68131096a 0xb629381ef120e 0x1d4439e808b10bd) (w 0x6dc24682230c62 0x6dc0af87410e92 0xa43a7863100ea 0x25e0af81b68117)))) (q (q (q (w 0x1d543a8802d0e79 0x25c016c7410e92 0x25e3a780750116 0x174c52f83730189) (w 0x17f44c383f90b96 0x31623f80b70546 0x1d3c03a81b7005a 0xb6014808b012e)) (q (w 0xa401688c9036d 0x206c0db402d80ea 0x1d4319842b10f2 0x252a016c029005a) (w 0x7bc4f440758b1a 0x25e31885fa8117 0xd6c1e2859b1369 0x14b459940cd8346))) (q (q (w 0x105c253833081b3 0x10c0bf40f1882a 0x3a2079c50109fe 0x44404a827301f6) (w 0x22094c61f01ef 0xd1c5fd812d97a2 0xf5a09ac3cd10aa 0x5361ae835f0d32)) (q (w 0x5341e68a3317f5 0xa9a0a8c4670c06 0x170c30f8b23026a 0x38c0728abd0826) (w 0x180c1ae888f0252 0xf34264813f0272 0x54209ac467098a 0x55e3ea815387b6))))) (q (q (q (q (w 0x4d41eb8b8f12d9 0xd7c0ab84610fc2 0x4f4262860306ba 0x1f6a09ac4670992) (w 0x2e3c2d78b290bca 0x186c1ae835f07ae 0x169a0abc60308ce 0xad417081659732)) (q (w 0x1f743d2858103e6 0x17bc3d887df0e6e 0xf345fd8af70bda 0x186c2af839f1792) (w 0x2ca40a687ca82d7 0x5ac1eb81570b5e 0x119c30d835d06be 0x5343a541578c06))) (q (q (w 0x16040b282de82eb 0x1f443e982b503e6 0x5443d187af0e6a 0x2fec57b85c50bde) (w 0x2c0ba8bc9079a 0x186c13f855f02ae 0x48430181350c3e 0x4f409f84c5073e)) (q (w 0x2a82005c4670992 0x1f443bf8b3d0686 0x142c28a852b0afe 0x1aec14b85f90b4e) (w 0x1a7c35087930e16 0x2c8c13f82e30bba 0x1f4c1cf861f17f6 0x1f4c0f9861b0abe)))) (q (q (q (w 0x2e3c37c4135879a 0x1cd409a83d702a3 0xd7c23080010f5e 0x4d6233860306ba) (w 0xd7c1eb814d02a1 0x4f4005860306ba 0x53623384c50992 0x2adc5fd8bd10f25)) (q (w 0x104c28a85c3068e 0x44400487d1157a 0x21541f281f301c6 0x1cd43e587d3111e) (w 0x4d430187630f5e 0x4e409f813d0016 0x5341e684c90242 0x2a071c467098a))) (q (q (w 0x4f40a980e30bb6 0x2e23384c9098a 0x38e301835d0d81 0x3a420980070661) (w 0x3de30f827301ee 0x180c2648a9d111d 0x944280411188ce 0x17c40948abc826b)) (q (w 0x1324301835f01ee 0x444447800b08ce 0x446230874d01ef 0x4840b582e70c3d) (w 0x21cc5e54129879e 0x223c30f80fb028e 0x4441e781290fc2 0x119c26284c90c06))))))) (q (q (q (q (q (q (w 0x3ee2ed84610016 0x4463d780010f61 0x1e54225829701f1 0x180c00083db128a) (w 0x180c30f874b08ce 0x3dc23384c90016 0x3e2094c5dd01f6 0xf6c4a2844b04e6)) (q (w 0xb6207cc4670c06 0x152c3e8877f03de 0x2fec3e987af14e2 0x131430085af05ce) (w 0x9fc30d84c90242 0xc4408741398c3e 0x35c16084990182 0x17ac22587a30fa2))) (q (q (w 0x1f5409c85c50bde 0x3e43b787cb0f7e 0x180c07b81290c3e 0x2c23384c90242) (w 0x54c3a5400b81f6 0x119c262800b079e 0x17743ca400b81f6 0x3de0ee82d081af)) (q (w 0x2a5a021c04304ad 0x268c0d440f98c06 0xcc454c80fb8586 0x254073809b0836) (w 0x4fc0a180f9000e 0x17d4447846706be 0x2c21183df0c06 0x188a087c63b0936)))) (q (q (q (w 0x4e62b78129853a 0x26c20d833101f6 0x3e4003809501ce 0x17d41ae835f07ae) (w 0x3ec198409587be 0xd7c00380e70136 0x3a413989928137 0x103459182c30136)) (q (w 0x292c30185f506ba 0x2c21184cb012a 0x126c233863b111e 0x106c0658a96812b) (w 0x17d44478603012a 0x18ec24d846707be 0x1c44ae8bd4812b 0x20343f98ac68137))) (q (q (w 0xcc404d83d70076 0x34408e841b007a 0xd741af80e50592 0x25201dc3df0bea) (w 0x223c301803b14ae 0x18ec265800b0846 0xee087849b08ce 0xf63c984610f29)) (q (w 0x21cc3ca85dd0fc1 0x42ee803c812b 0x119c12f8094807b 0x25601d863b0c06) (w 0x25401e825f0ead 0x180c01d846710e6 0x43cf403b8c76 0x1f5201ec7930d96))))) (q (q (q (q (w 0xf42ee809584be 0xa201ec2d50472 0xf612c803d04be 0x1e5404dc5e70fb5) (w 0x39e18d841081cb 0x107434b80bb1289 0x23ec00440f987b2 0x243454789b313ae)) (q (w 0x18ec1ec841d0d2e 0x9642c480e50076 0xb9c31140e5807a 0x254c14e801c81f7) (w 0xbe42b8837b0c46 0xeda00ec63b0786 0x1c3404a410f893e 0x127c460409584b2))) (q (q (w 0xf6420e86971362 0x97c06b87e1029b 0x25431d803b029a 0xee01e825901ca) (w 0x39a01ec5d90fc1 0x2f2a04ac49f0846 0x35e01d825f04b2 0x1422072c9e30011)) (q (w 0x72073c4d10e3e 0x176c06b401d88ea 0x17a43ea403b8076 0x53624d800a81af) (w 0x11c40a8c5db0e19 0x54e30e829b0eae 0xd3c1aa830b09ae 0x11c454d872d0bda)))) (q (q (q (w 0xd84087849f012a 0x5344eb800915b6 0x54a0abc63b0846 0xd5418584d70a92) (w 0x43c24f872d069e 0xf640048adb06c2 0x5344eb81570b96 0x284a087c63b0846)) (q (w 0xf0c019834f05ce 0xc8c211863b121e 0x105c2e589ce82a7 0x742a985ed0a9e) (w 0x76211863b08ea 0xc8c00e85551795 0x55e2e08966803b 0x1f542f68af70b11))) (q (q (w 0x2a8c31d8a8f003a 0x11d4211832302ae 0x5ae0ab861a803b 0x55c55181510039) (w 0x5ac5478571159a 0xf0c211863b08ea 0x43c00481530646 0x43e00180d4803b)) (q (w 0x54624885830c59 0x54e17d854d09cd 0x83a0bac6470c45 0x29ba0bfc1a5034e) (w 0x11843d1418b8c7a 0xec401841918f4a 0x1a1c37985648063 0x6c614388a2832b)))))) (q (q (q (q (q (w 0x228a0d9c53309c5 0x228c3b741b58512 0x7462a18a528387 0x13920ecc567143d) (w 0x91c59942018ae2 0x18d414f8a128407 0x91e2c089e8846b 0x274a12dc2c114f5)) (q (w 0x24cc05d84cf01fe 0x132213ac4710d86 0xa2624d828188ca 0x1c9a14ac41d04e9) (w 0x76c2cc429d951a 0xfd2154c50509fe 0x19fc5ef42ad8842 0xb0e35f862a8563))) (q (q (w 0xfc2163c47307e1 0x127c53942c9885a 0xb5e24d8a7285a3 0xc9c2ea844906c1) (w 0xf7413c42d989a2 0x2bd446d42df95b2 0x175c3ac42f3869a 0x1fa17ec00105eb)) (q (w 0x2824361407f80a2 0xc9c03a430f8856 0xc5e17d8ac08627 0x296a18cc56909bd) (w 0x129455e4317862e 0x7bc2968202863b 0x58c18884068407 0xab61ec82ac866f)))) (q (q (q (w 0x17c427f83970821 0xe4c1cb84128677 0xfe01f89de867b 0xd062f8832711ed) (w 0x27aa1a1c46f1759 0x283c13a434787ba 0x18cc11385510a82 0x9b634b826d04d6)) (q (w 0x17a13ac63b1219 0x1ec04082570326 0x51c0dc82d3000e 0x3fc15380f91686) (w 0x188c59d889b0c0a 0x27e44a284710c36 0xdd41b5835b0d2e 0x128420b872b0e5e))) (q (q (w 0x9d413685f5082a 0x126c55e405f87b2 0x3e626881b280f7 0xfca0c9c4a510c9) (w 0x2c41f941b388d6 0x153c59441b987ba 0xd7c242426d884e 0x28ec28142a786b6)) (q (w 0x104c405866085a7 0x26fc0c4830d0cf2 0x160415a82d28697 0xc34444825685a7) (w 0xd9627784ed02c2 0x105a1b3c2b51475 0x263c252836b93ae 0x237a1b7c3d9151e))))) (q (q (q (q (w 0x3441b7437b8c62 0xdfe4dc869a86df 0x20ea1c2cb0f1625 0xc05d439f8926) (w 0x290c4fc86cc8747 0x10841ec847f07e2 0x2bc4ac43a58c6a 0x1a5c02f830f052a)) (q (w 0x28f202fc4250c66 0x150c3004295865a 0x37c08d43a98c7e 0x105422185d4876b) (w 0xc4a048c08d0122 0x15a421b43138be2 0x30c25b43b790ca 0x10841ec84108187))) (q (q (w 0xacc5ad43c18bda 0x18842d6861e8787 0x124c15c862c879f 0xbec4eb834c87ff) (w 0x1412201c41f151e 0xc84268853503b6 0x76e2ca85990be2 0x2b2a203c33d1285)) (q (w 0x18e407a441986b6 0xc4e298831281eb 0x682202c32d0809 0x29820d0c053063e) (w 0xc22219ca77118a 0x1c1d144398832 0xfc4047844a8747 0x110e0d682e0811f)))) (q (q (q (w 0x274222dc3051339 0xf642108a430866 0x118e0a084c688bf 0xfca233c2b514d9) (w 0x7742cc448f9656 0x1fe1e3807e892b 0xf1e3a682fd0ead 0x174c1868b651355)) (q (w 0x126606884150826 0xc962f9832516e1 0x10fc257c53b06c1 0x5641fb83770af6) (w 0xf7405888a909be 0x242f982fb1026 0x12c6268832517a2 0x1f5c12e85db0ff5))) (q (q (w 0x1402258c5350962 0x17cc04e824d092a 0x5ce12881728967 0x13440ac84b1172d) (w 0x12de0ee82568963 0x12e62f98179100e 0xd8419789470965 0x1af412b839304e2)) (q (w 0x1c10a84d10be6 0x2641f083dd0b96 0x12bc2bd427187c6 0x13841b98307095f) (w 0x27414b822f09c6 0x69400284d10be6 0xf8c1f083dd0b96 0x9341388500813b)))))))) (q (q (q (q (q (q (q (w 0x27626885f3013a 0x32c1b08947065d 0x140412b83931206 0x9dc30380070d7a) (w 0x134410a809d0baa 0x12ba138c1a70be6 0x2bbc27184e106e6 0x9c40b980b10466)) (q (w 0x175413c86050c0e 0x13442f981a5013a 0x175c3ab409d842a 0x97405884b102e7) (w 0x2bac27081c5046e 0x13440bc81a902b2 0x9c604e8005042a 0x8cc270856b0929))) (q (q (w 0x23425c82570352 0x1af41c9809d042a 0x17cc26882710a02 0x13840e2823687c7) (w 0x180c1b041c582b2 0x175c49644af8426 0x12ce48f87fa8963 0x12bc4f88b1f0962)) (q (w 0x32c04c832f0baa 0x7140d484b904ba 0x1af4280839307c6 0x17cc003809d04e2) (w 0x137a04cc21509a2 0x159c5f583cf172a 0xcac25c859911ba 0x5f435e85010082)))) (q (q (q (w 0x2bac10a85f3064a 0x27604c800909a2 0x201c2c9832f0d79 0x2bbc11b88dd02f2) (w 0x274001815b17a2 0x5cc259821509a2 0x2bbc1928008813b 0x5640e284e30046)) (q (w 0x9c604c821509a2 0xd8204ec25d0139 0x17541ed88650632 0xcbc020825704ee) (w 0x28640d4821509fa 0x17cc04e84d1135e 0x56c00443198b1a 0x221e7c17d065f))) (q (q (w 0x5f41e783e3906e 0x26418c8505079f 0xc662f9809d09a2 0xf8e004815b07c5) (w 0x26426883cf0a01 0x240a1e7c5f3013a 0x5f435e80410972 0x26410a84d107c6)) (q (w 0x4b204ec3cf013a 0xf3c04e8319064a 0xf8a04ec09909a2 0x2dc2096c4d10132) (w 0x15ea18cc5f3065a 0x13841b082970b1a 0x8c4d08303046e 0x138a14bc4d10012))))) (q (q (q (q (w 0x6a43328297065e 0x141427f817904e2 0x4b404c82150be6 0xa5e268809d0632) (w 0x5e45c486130af5 0x19941ef81a90baa 0x2bbc181823706c2 0x240ad84e309c2)) (q (w 0x26410a85f304e2 0xc842688319025a 0x26604e8297064e 0x182204ec5d70ff1) (w 0x4b61ae82770ae2 0x802138c3df0531 0x8060ad83610606 0x2f3213bc5d70f79))) (q (q (w 0xa5e3a580990a66 0xa6604c85330ead 0x95c02080c70011 0x8540ad815901ba) (w 0xa5c000809c818f 0x26429885330fee 0x27604c85310fbe 0x14cc285802b0ead)) (q (w 0x13e412b80bd061a 0xae10a85f30132 0xcbe2fc888b05b5 0x7bc3a043cf8eae) (w 0x9fc01582ab079e 0x26429b85330a16 0x175c3c5402b813a 0x14cc0f787890002)))) (q (q (q (w 0x27414b80990a6e 0x2014186827a813b 0x26428585f90e12 0x1d64146873c84f7) (w 0x8dc063873e879f 0xff408683cf016e 0xaac170832f0802 0x1a94402827b04ae)) (q (w 0x42fc87130e12 0x13e4186850b042a 0xac14b85f30132 0x2642998757013a) (w 0x44413b402b8e9a 0x14cc12c802b0f76 0xae14b83e70132 0x51421f837706c1))) (q (q (w 0x31c076409d88b6 0x4b41fb84e508fa 0x2b1c16c84490602 0x240658ad905be) (w 0xf6443885d5013a 0xa5c015832d064e 0x85426885f309f2 0x11ec304402b8132)) (q (w 0x11241ec830107ee 0x96423f8174813b 0x182407682a50ae6 0xd841cb84a701ce) (w 0x106c224841d013a 0x32c56c82df11f6 0xac04c85330a62 0x134410a83d90baa)))))) (q (q (q (q (q (w 0xddc555409d8be6 0x56c0a282370c22 0xe5c24a40c788b6 0x5f420d8509158e) (w 0x31a076c5f301a6 0x2c404e40c78172 0x175407680c70012 0x85426885f307b2)) (q (w 0x27601580990a62 0x31e0ac82a1046d 0x6a40738179096d 0x39e01582150be6) (w 0xf1a076c2fd0e99 0x27604c809d0a66 0x1d5a086c1590ae9 0x125412b411185ea))) (q (q (w 0x274490412d8a12 0x2b40598008828b 0x14cc0a28756815b 0x21640d440b38132) (w 0x93c07584e50ae6 0x237411b80ad0046 0x80412885090b26 0x34c068800902b6)) (q (w 0x85426885f304e2 0x1d32011c0b30056 0x8c0a2c74b08c2 0x512011c0b3013a) (w 0x2cc04e80230196 0xa84509810c8047 0x12f424f80e706c2 0x175420d84350c0a)))) (q (q (q (w 0x51413883e111f6 0x14cc015809d0046 0x85405980990a6a 0x4b2086c5f309a2) (w 0x9c4100800902fa 0xac04e8023028a 0x85405980990a62 0x4b608685f309a2)) (q (w 0x18820bac15916dd 0x95a100c61d0982 0x8542bf84f70d22 0x17e438488210be6) (w 0xa6404c850b0046 0x62439c894c849f 0xefc04041898332 0x6243a0425780e6))) (q (q (w 0x5413e80eb04ae 0x39c10680ad0036 0x56c2b98237049a 0x5f446e80090402) (w 0x93c284816102f2 0x172c2fc87130cfa 0x9c424f841b0826 0x96414c8023028a)) (q (w 0x14c429b802b013a 0x2cc04c850b0a6a 0x4342f984d1042a 0x2b411b401b825a) (w 0x2df4004848302b6 0x14240bc817d11ba 0x191c21a8157067a 0x9c4096835b0036))))) (q (q (q (q (w 0x27412c8023028a 0x14d429885330056 0x134410a80b30132 0x1fea00dc10d0be6) (w 0x11843f040238bc6 0x11ac1d1402b8faa 0x2661ed83f507e2 0x2761bc83751445)) (q (w 0x250434a86b101b1 0x2ce3a487550332 0x1d0405989770101 0x11bc1b040b38afe) (w 0x24da073c46501b3 0x3ae0bf820f03a6 0x12a2086c5770251 0x762094c35b06ba))) (q (q (w 0x4b62b3843715aa 0x28220bec46f12f5 0x18cc4e5417f8c66 0x74e21488528313) (w 0xb5a03ac53100e9 0x10ac163420187be 0x936319830e841f 0x253a127c5f51355)) (q (w 0xc9c19d425788d2 0x9de09b833884b3 0xc213dc5f506c9 0x225c10f40318306) (w 0xf241de836084fb 0x1f6c23087ce852f 0x14d417f84e28533 0x236c1958074858f)))) (q (q (q (w 0xddc1ed800906c2 0x13441fc83f5068e 0x19e033807e80eb 0x2a7a03fc637146d) (w 0x150c53e42d7815e 0x6360c68a5e85b3 0x29f2140c49d0501 0xdb426642df8a9e)) (q (w 0x146437742fd8992 0xcbe2f38bc2861f 0x28ca19cc5191215 0x119a19dc3db08ca) (w 0x58c0e643658d4a 0xdd60f688bc839b 0xdde5798b1f16ad 0x269a1bccae515fd))) (q (q (w 0x58c5d343c788fe 0xd961b28726879f 0x173c56080171185 0xfde352896a87bf) (w 0x234a1b2c3651515 0x12d21fec2b502c6 0x18e45c243a18742 0x10d623984628803)) (q (w 0xe0a1cac39516a9 0xaf459384b5035a 0x2bfc1ff81cb12c6 0x1c443528821108a) (w 0x4ac44387130e12 0x14242ac41ad8572 0xef417685bd0722 0x194c200836103ba))))))) (q (q (q (q (q (q (w 0x15b42e0860303fa 0x21ac27889f7020e 0x11c451b8b031546 0x1d0a083c2630536) (w 0xa6c3a141cb84c6 0x98e15a83ce83bb 0xa6e10082d106c1 0xaf626885311431)) (q (w 0x106a144c41d0511 0xf8c1968a79007e 0xb4626885f107b2 0xbb600085db0f9d) (w 0x1fe21c1c6371121 0x17a43e943bd8bc6 0x10fe2a486008803 0x742224c0b5102d))) (q (q (w 0xbec52d88c30042 0x2c1a0e8c42d0a9e 0xb9416282cb0ad6 0xb962f18bc28597) (w 0xea42e185c503a1 0x1d445e2882f0e96 0x9a45e182230bee 0x2f0c2f387550e92)) (q (w 0x27fc01b8ac283a3 0x1f3222dc3cd1136 0x178c44944638bd2 0x50c23984c888cf) (w 0xc7e18f834c8287 0xe721b7c41f06dd 0x1d2a18dc31b093e 0x10ec267439d8bb6)))) (q (q (q (w 0x1ec4eb449d899a 0x17d421180cb11f6 0x12a62ed87cc8197 0xdba257c0150011) (w 0xbb43ed436f8bea 0x1384180857a85db 0x12c629984d101f2 0x288a259c26710c5)) (q (w 0xbec5e8823300ea 0x14cc26885eb1026 0x4b6096850680eb 0x4b20b2c16505c5) (w 0x280204bc09702da 0x6c431412d884e 0x15ec5a244b78eb2 0x134457680608973))) (q (q (w 0xe3c1ea44bd8a66 0xf5425e808087ab 0x12b429984d100c2 0x23b42138a5c87ab) (w 0x6dc17f82c7002e 0x1d0c26884b70a66 0x6dc47642c78036 0x24096801b0e86)) (q (w 0x14cc19284b7058e 0x2da430f412d89a2 0x1c0c422816504fe 0xbc414841658b4e) (w 0x1b4c0b2812107d2 0x24fc163c3d50c9e 0x157c2b981bf002e 0x1842bf8a2301f2))))) (q (q (q (q (w 0x98400d8bff05aa 0x6fe2688533096e 0x1b242af820d058d 0x268400c801f09c2) (w 0x17f42e583e1037e 0xcf41cb841b17fe 0xaa40bc825106b6 0x1842bf85eb0a0a)) (q (w 0x6c13084b705aa 0x5e629984d10632 0x476090811d0521 0x47c10884410435) (w 0x1da415c839e837f 0x1db20b2c16503de 0xeb4045c77d0116 0x102c08e81bf02ca))) (q (q (w 0x47630182d50bfa 0x169c0f783ff0ed1 0x1b7437088210d76 0xa4404583ad096a) (w 0x47455e831d090e 0x15c41b082710496 0x68c0ef8b450abe 0xc9c5058903092a)) (q (w 0x1842bf85eb02f2 0x98425b853309a2 0x12dc09681450036 0x47600d8a648117) (w 0x1f4a096c2510679 0x22e3a2808b023a 0x185c45486f70011 0x16640d18b450c1a)))) (q (q (q (w 0x89c18c83d904b2 0x14cc00d82610842 0x1d3208ec5eb09a2 0x47400d84b7036e) (w 0x14cc26880610116 0x25a030c745096e 0x12dc030863104c2 0x2c22030c7450036)) (q (w 0x22e00d826110fa 0x268410e83e11621 0x25e29984d10632 0x1d1a08ec5e30f79) (w 0x97c3a2406180c2 0x10940a6406180c2 0xd843a781658c66 0x12dc1938a230ae2))) (q (q (w 0x6fe212874e82f3 0x141427f82a9025a 0x14cc26885eb02f2 0x240c0d184b8825b) (w 0x23d4193836104e2 0x13442f5824b04a2 0xc0c09a801b0a66 0x14cc26885eb11fa)) (q (w 0x1ec3224135825a 0xc0c1b0417984e2 0x1824319874e841b 0xdcc2ea8b45034a) (w 0x834004830707c2 0x29c4124817910ca 0x4b400d825f0632 0xc9c2808a51026a)))))) (q (q (q (q (q (w 0x134429985eb09fe 0x10842314179837e 0x240c0ab41bf884a 0x13845a280970346) (w 0x25e00d853309a2 0x12e415481a31205 0x25c1b9874f0c66 0x5e40df8a71067a)) (q (w 0x13442f5812d026a 0x18400d87430a66 0x18cc40c40978e8a 0x1912096ca710036) (w 0x29c409687d9036e 0x1d12096c01b04be 0x10ac4764135896e 0x4b409a81b70fb2))) (q (q (w 0x18400d8743012e 0x221404540618e8a 0x159c051850702da 0x6c29984d10c62) (w 0x6c3a18061115a 0x1863a282610e8a 0x22045c6331159 0x217a04bca4705ae)) (q (w 0x1012096c0610dfe 0x177c3da4135819e 0x974030862e82af 0x109c5334061825a) (w 0x5b62e78848825b 0x5e624e8477099d 0xfc20dfc87f1485 0x2712106c3d90842)))) (q (q (q (w 0x2d400441bf837e 0x298205aca630b52 0x1a6c05e88211162 0x1cf41f48ab9137a) (w 0x228c39f8135016a 0x18415a874d07b2 0x15fc45d897e8437 0x2f424b873f0482)) (q (w 0x1014540832d026a 0x86c143873d016a 0x1d3459783d9056a 0x1d0c3a585eb036e) (w 0x12cc3ac421b80c2 0x212c2a0821b043b 0x90613381830bee 0x9043a7808b159d))) (q (q (w 0x17ac133874b0e86 0xa7431642418a82 0x104420b8487017a 0x20845574249856a) (w 0x5a60b482408497 0x1d3c3208acf0e95 0x14cc21582748483 0x14945e282410e96)) (q (w 0x17ac17287590e9e 0x29c44f7826a8483 0x18cc2928471049a 0x10ac0c580610472) (w 0x58440f84b084a3 0x15fc07985010346 0x1a7c410867b0c52 0x134411c85eb0d36))))) (q (q (q (q (w 0x10d2079c0610a66 0xcac4018a79077e 0x2a4c2e98865038a 0xfcc08483f907c6) (w 0x11cc05b82d7020a 0x9fc14681210e7a 0x14b407982db05c2 0x9ac03a82b50e92)) (q (w 0x1d643fe84d10a66 0x62c3aa81ef04a2 0x18411c85eb0856 0x1d60b487410e8e) (w 0x3ce120874f11b2 0x10943a58a71114d 0x3cc03a81450c66 0x133a03ac2410e9e))) (q (q (w 0x6da079c4711266 0xb943ac410984ca 0xf02084c7470212 0x1134031418b894e) (w 0x117c521843880c7 0x124c1608063041a 0xf6403a84ad00c2 0xcbc3a340638e7e)) (q (w 0x7162f2874a836f 0x29c41328a65165d 0x1d4408487470c6a 0x1d1c1328819036e) (w 0x6ce1ed81b28213 0x1b3c46981610c95 0xad4545848d0e42 0x1843a685df0ea2)))) (q (q (q (w 0x24e20dbc10900ea 0xb4432b4241924a 0x5a403082390a66 0x19140964251836e) (w 0x42416a8075095a 0x1ff2096c1b70c16 0x1d41f480db04a2 0x1cfc43181b70212)) (q (w 0x1c1414683f684b3 0x15fc06d8aad0e7a 0x177c3a88a2f04a2 0xeb412c81b70212) (w 0x4b43a4852d00ea 0x5a43a087550e7e 0x8f417040db90c6 0xacc0b4874103de))) (q (q (w 0x1d4084812b00c2 0x80c3a440db81b6 0x109c0b68880825b 0x1d520b6c0610472) (w 0xedc32b40db81b6 0x6a410b866506c2 0xc4c3a18a190b1e 0x1d442f184d1145e)) (q (w 0x14e40db80750bd6 0x38206dc5df01b6 0xe6c1cb8409026e 0xd840a284830b26) (w 0x47a070c43d07d6 0x5142528441081a 0x77c1f683610552 0x3dc0d480f90b26))))))))) (q (q (q (q (q (q (q (q (w 0x38458882170452 0x17ac22684530e52 0x2bac53882b5095a 0x1d540f789e90e7e) (w 0x8e413584d1122a 0x14cc06d875905aa 0x1840b481090e82 0x38603a8a2f0afe)) (q (w 0x23d410183450e91 0x8bc4c883e901f2 0x1d54070861f10ea 0x1d643a082b5122a) (w 0x15fc29984d101b6 0x9ac5388075145e 0xb540b480610472 0x18145de40e18212))) (q (q (w 0x1d451780e10c06 0x18411c826b15d6 0x1d6408482d502d2 0x386268853301b6) (w 0x94c511822f1425 0x8e413580e10ae2 0x42416a816900c2 0x14cc26880db0eb2)) (q (w 0xc5402380b281c3 0x77c18682eb0a5a 0x288c3a482250292 0x94c04e85990552) (w 0x17ac1ad85710426 0x14cc26882d5095a 0x1d540f78075145e 0x36c3ac80e10c62)))) (q (q (q (w 0x2760b487410212 0xf6c520822d0c41 0xc1a059c60308d2 0x18411c81451562) (w 0x3de06d875902d2 0xfa42c9847f1375 0x2bac059820306c2 0xf9c17d821b0e92)) (q (w 0x17ac26e802501ee 0x1d040848061056a 0x134406d875902d2 0x1d4517857f0a66) (w 0x80c4098748823f 0x2efc001812101ee 0x17ac1c9803f13be 0x18408482d50472))) (q (q (w 0x14cc26881690e82 0x3de03a8a2f0afe 0x4841f484870769 0xeb4296820310d2) (w 0x230c0a241b783de 0x77c0db87491562 0x3dc1b08599092a 0x134415a8239023e)) (q (w 0x7bc4f4873f0a66 0x1d6407086310eaa 0x5a4084874101b6 0x1d4517857f00c2) (w 0xf6c1bb40f7813a 0x1d24558844f028a 0xaa424a81df036e 0x8e42f5835f0b32))))) (q (q (q (q (w 0x1cfc29984d1056a 0x18c43aa81ef13d2 0x1840b481090e82 0x3e403a8a2f0afe) (w 0x288c2b980e10c2e 0x3e606d875901ee 0x2efc1a881210259 0x2e1c01f89df006a)) (q (w 0xd842c98393071e 0x1cfc04e80f701f2 0x18c43aa81ef13d2 0x14cc517857f01c2) (w 0x1d043a8875909a2 0xb5403a82390bd6 0x18415a80db02d2 0xfe2f280358212))) (q (q (w 0x1d2a04ec5e70069 0x4d405a403f807e 0xc244f3841907d2 0x117c1068a43090e) (w 0x1840848075095a 0x1d543a683d90e82 0xb42fb8b2b0146 0x5a401a84d5007e)) (q (w 0x18a070c0db0eb2 0xd841f483270316 0x384234847b08fe 0x1d541d6874d0212) (w 0xb42fb8b2b0146 0x5a401a84d5007e 0x1d2403a80db0eb2 0x12344c6874c807f)))) (q (q (q (w 0x3141f489e7090e 0x8e43a0826b0eaa 0x5a408482d500ea 0xdec01a84d500c2) (w 0x1d6401f82850bd6 0x36c4ec406381b6 0x51201ac063006a 0x2b408240c5884e)) (q (w 0x27743368113031e 0x4841f482910546 0x173c208848713ce 0x1d54440832102da) (w 0x2743a18741028a 0x18c01a80c50146 0x5a403a8109007e 0xd603082390bd6))) (q (q (w 0x1d0a01fc5df0eb1 0x92c34d406184ce 0x28cc4c486c080c7 0x1d34230874b08e2) (w 0x17042e285ed00eb 0x1d242aa842f0c02 0x166a04ec21d0c66 0x66c0a38b7f0946)) (q (w 0x2d0c4ff8b5300b6 0x187c58180ff0746 0xc2a02dc47107e6 0x280c5038ac30ada) (w 0xccc25d800300a6 0x16c1c0839108b6 0x18042e085c30b8a 0x99c2a880351652)))))) (q (q (q (q (q (w 0x74410e863d085e 0x28e202dc09d0b3a 0x22540ea81a30afa 0x2761e689e5043e) (w 0x180202dc05b0e91 0x25441b0408b8116 0x18cc238800b02fa 0x10bc02d84b30eb2)) (q (w 0x17b40a2405b8e92 0x16c10e86330c02 0x16e3a48555085e 0x1052005c6330015) (w 0x1802051c3e10192 0x444cd40ad8c66 0x101a008c3c505f2 0x23e206dc9d7094e))) (q (q (w 0x11fc52340e18bda 0x3e616a884a81ef 0x21941f841058bee 0x17b41ec80948213) (w 0x38e23480e28227 0x47e21888650419 0x6b2096ca310d81 0x92c38441358926)) (q (w 0x2de05b874282d3 0x10da0b6c3c90705 0xe820bec56710ca 0x8643a1418b8916) (w 0x1a9431282e0831f 0x66e38786bb0e26 0xcda09cc6390271 0x88c11040c18182)))) (q (q (q (w 0x6de11b8742835b 0x1d0a05dc2230175 0x8c43a140b18162 0x2e605c874283bf) (w 0x1d0a109c2330e85 0x85c3a14215842a 0x5560aa8742842f 0x1d0a0acc1590e85)) (q (w 0x88c135415b82b6 0x576111815c8433 0x1d0a10dc2a30e85 0x23743a1421d8542) (w 0x8964c387428443 0x1d0a114c8270e85 0x27c3a1422d90e2 0x8be4398742813f))) (q (q (w 0x1d0a118c2231581 0x57c3a1423393b6 0x8de1118b4282bf 0x1d0a054c2230151) (w 0x22dc3a1423d97a2 0x7c611181f08497 0x25620dec2230379 0x6e43a142518446)) (q (w 0x94e1a387428373 0x1d0a02fc22300bd 0x31c3a1425987c6 0x2661118098818f) (w 0x1d0a12ec2230745 0x6c3a1417582ea 0x9961e387428037 0xc5a133c22307bd))))) (q (q (q (q (w 0x41c3a142238446 0x9ae15e8742820f 0x1d0a059c0b30e85 0xd43e84285930a) (w 0xec4434429d8faa 0x199c1b041f383e6 0x22150c63b1256 0x422151c05100ae)) (q (w 0x296a154c41d07b2 0xdc11682590b9e 0x966129834d06ae 0x32c159c3d903a5) (w 0xf642118a428197 0xf644d982b98012 0x75a065c0cb0846 0x126c22f87f50712))) (q (q (w 0x75c3fa42bd87ca 0xf6421181130682 0xaf41b041d78712 0x75e1ec81d303ae) (w 0x94403c808f06c1 0xf6421185c11486 0x1b6c137408f8566 0x190c21183230e5a)) (q (w 0x5a62c0816884df 0xa6c06a807b06d5 0x24bc1b040d58846 0xaf6191842300f2) (w 0x9be065826f1635 0x9cc53a86210c91 0x1922074c0e9034a 0x7540378147003a)))) (q (q (q (w 0x293c18d85970346 0x3a4225836115b6 0x103c019803904de 0x290c1f88009057a) (w 0x108c06a85c10bda 0x13a4065838907b2 0x2af200ec2b303ae 0x1e41b0849b011e)) (q (w 0x108c00381b9011a 0x215415c40398566 0x1d5a00ec039003a 0xe242f6803994aa) (w 0x23e14d800880df 0x7452380af00de 0xfcc15983d90846 0x213200ec3d90846))) (q (q (w 0x11c43fd808d1202 0x11941b0811300f2 0x11c438a801d08de 0xd8403c808d1202) (w 0x1be00e846f08ca 0x1cb400a82a300b9 0x296c179834f0a9a 0x1fec2ef87ef05f6)) (q (w 0x1cb4257407987b2 0xf6417d8a5b069e 0x23438a8078811b 0x44c24f80950b86) (w 0x108c1b08adb13ae 0x11bc232847107b2 0x1922037c06f003a 0x2acc16f801d08e2))))))) (q (q (q (q (q (q (w 0x7600e80e700de 0x1caa037c1ed13d9 0x7403f86971512 0x1fe230875880f3) (w 0x1cac4b4807b10c9 0x1fa03dc3d9083a 0x4944d2408d8bc6 0x15a42a284de812b)) (q (w 0x7040ae40af85f2 0x2e9426f83f50042 0xd5a065c5c30b8a 0x284203ec54500fa) (w 0x63c32d40d58256 0x3a64c087e081cf 0x260a089c36d0909 0x65c46141258776))) (q (q (w 0x237c011412b8a8a 0x65c0a941478b66 0x4ac2e185dd028e 0x11a452d801500ba) (w 0xf441dc836107b6 0xbec1a9834d06da 0x211c1b0405d8a8a 0x4ae55982fb151e)) (q (w 0x16400a826714b5 0x89c011405985f6 0x841ab84e70b66 0x24042a282fb002a) (w 0x8421980228043 0x440ae40219202 0x5c4cd8545019a 0x1214089899b06ae)))) (q (q (q (w 0xc8409580210876 0x1742a282fb003a 0x32c46f40118bba 0xbec19a805b0c7a) (w 0x18c42da40178a8a 0xe4c00b82a70ace 0xd45d183330692 0xbec02e80110a7e)) (q (w 0x1ae424240118a8a 0x88c2e78053015e 0x97404c8a5b1022 0x151417d80110006) (w 0xf7437b80ba8023 0x441f883f90b9e 0xd82008c54505f6 0x2405780531522))) (q (q (w 0xb5c2e783db0462 0x151417d83f110ce 0xee40d040178022 0xf741b082310012) (w 0xc7a010c54505f6 0x296a011c3610772 0x11ac0118021102e 0x1514008801708fa)) (q (w 0x16403e402185f6 0x4400b846b0042 0x22008c54505f6 0x5e17d801104a6) (w 0x8601183c50105 0x8e11e85cf0451 0x8c17d8021002d 0x44200bc5450022))))) (q (q (q (q (w 0x16600b82fb108e 0x18042d9821309cd 0x2404185c300b2 0xf6c52d82530046) (w 0xbec2a28011002e 0x8c10988c28047 0x4400b83db14b6 0x107c07640118a8a)) (q (w 0x10402140178022 0xf9c19a882e8047 0x492008c011002e 0x2c4004401780a2) (w 0xba020c9010466 0x2cc0ec40438d0e 0x166239828480a3 0xde202dc5ef11bd))) (q (q (w 0x804198405d8246 0x1f62f6842501c2 0x126204cc4430dad 0xd7c03e40af8bea) (w 0x2d8455c407d806a 0x1ac48783608167 0xb0439f897308ba 0x1d4c28c8581079e)) (q (w 0x1d5c01a810503a2 0x1d340a280010852 0x1ae19a863b095a 0x1ac065c01d05dd) (w 0x3345e18bcc819b 0x1ae035801d0e96 0xbb2002c005021d 0x94420940cd8bb2)))) (q (q (q (w 0x199c173818881c3 0x11c431d842b04ea 0xfcc1c580e081db 0xf6420e8143098a) (w 0x43a6849f0d2e 0x18ec23880ed0eae 0xa62070c2ef00d6 0x21940de40ed8bce)) (q (w 0x2e3c2e485cb0c06 0x5140168567158a 0x384035874d176a 0xac1b48522821f) (w 0x2ed4087863b04d2 0x13d40b5402b81c2 0x2aa42b68afd0b76 0x7f41b0825d04a2))) (q (q (w 0x3d40a68945053e 0x1a5c1ec841d00f2 0x1ac31d8bb501ae 0xd8206bc02b01c2) (w 0x3ec267410f81c2 0xa5c08784750ada 0xac06b842502ca 0x25d2015c5dd0c76)) (q (w 0x20940fa87771066 0x81421587e1005a 0x187c50985710c0a 0x1ac16a84ad146e) (w 0x18ec238810d0bba 0xb9c46080f281af 0x35c3ab863b0856 0xac070806b06ba)))))) (q (q (q (q (q (w 0x20240f8402b8bba 0x121c3a088d70e92 0x2c13482e70502 0x180c30f853f0856) (w 0x18ec3a6802b06c2 0x2e23880e100d6 0x10740a688c104e9 0x384035863b0016)) (q (w 0x1d02015c2ef0017 0xb407440d78396 0x28dc035857301c3 0xa84215841d0396) (w 0x8bc30181dd027e 0x3a631d802b08e2 0x128c1b0857101c1 0xb1417481fb01d6))) (q (q (w 0xa8420e842b01d2 0x77451b815f00d6 0x18ec238822f0c06 0x386015813f0396) (w 0x4fc0708bc3020d 0x72a070c02b0c76 0x62449a40e98056 0x3a43a68001005a)) (q (w 0x38401581dd00d6 0x6e4047406b8e96 0x1cac34b841d1426 0x8bc2e085cb00d6) (w 0x77431d874b08e2 0xac5e18bcd0056 0x1ae00086f88057 0x1ae03580610ead)))) (q (q (q (w 0x1ac3ed80610079 0x121c4558754807b 0x154449984c503e2 0xcd4319842b0026) (w 0xf404d875708e2 0xf42ee803d01da 0x187c50989c2807b 0x82a035c471040a)) (q (w 0x155c0af821d03be 0x10ac009806b0432 0xb43f080350c66 0xac11c814508e2) (w 0x4e066803d066a 0x7ca016c0010289 0x6c441403d8b02 0xb417a408f84aa))) (q (q (w 0x443a4402d87f6 0x26e3a984bf0a36 0x26c00d817b022d 0x6e00d8a548137) (w 0x195439e88410165 0x1240258087118e 0xfa40c381c903ca 0x231c0b081810e7a)) (q (w 0x56c06e8009049e 0x1d242ec8751018e 0x1cfc352867d06de 0x1d1c2fc81350e26) (w 0x1e43a7801b0136 0x524016874d0eaa 0x5ec3a08215036e 0xe841ac4049845a))))) (q (q (q (q (w 0x1a1c14983a70912 0xabc0f488450d0a 0x17e436b89a90e22 0x12e39e874707d2) (w 0x25a4269830511f9 0x11a430a83610baa 0x17d437283f314d6 0x12c3a0408787b2)) (q (w 0x21c20f874902f6 0x8840e48b0d0e9e 0x8b4024827f0436 0x6c3aa809b042a) (w 0x12a024c02d0e9a 0x9fc10d82210392 0x5dc1678ac68097 0x136c2ac408781a6))) (q (q (w 0x15b423d85b9133a 0x6642cd83610796 0x61c25384a503c6 0x8c0b0841b030a) (w 0x34c1ec85f5049e 0x2ce04381490e82 0x2cc06e80c714a9 0x1cfc33e804b036e)) (q (w 0x17e409a87490e26 0x8543a385f7083e 0x1d3c00d87550136 0x1240bd8741161a) (w 0x1b9a059c02d0e9a 0x2cc1f98a6b12d2 0x12406983d90bea 0x2272059c02d0e9a)))) (q (q (q (w 0x1c2422884590b0e 0x17e44b7828b0506 0x1e43a783e90dae 0x8c24381df0556) (w 0x1d1c51e8a73061a 0x26c1ec85f5042a 0x18a2063c0b70e7a 0x1b5c04c82830b0e)) (q (w 0x208438986a50556 0x1c4442282930e12 0x22425a40998bf2 0x106c0e781e5090e) (w 0x2640bd80230e82 0x20844228293074e 0x1c2438883e90d4a 0x17e43a4874f0e26))) (q (q (w 0x1cf4063841f083a 0x12406980b3016e 0x1d5404d801b0ea6 0xf642fa82150e8e) (w 0x1a1a00dc02d0e9a 0x20c40f581e70506 0x1244244819b06b2 0x211425a80770526)) (q (w 0x1c441d683e90d4a 0x17e43a4874f0e26 0x1cf43a3841f083a 0x8c41f87528093) (w 0x28f414a8a73061a 0x85411680b70092 0x167404783d90bea 0x1d2402581b68047)))))))) (q (q (q (q (q (q (w 0x5ec11980250e82 0xfcc218896911fa 0x191c0af80490dca 0x23c0118b0d0e9e) (w 0x17dc1ec801b0b3a 0xb43a685f5042a 0x5600a86e48037 0x1d02011c39d0ead)) (q (w 0x1341ba404982f6 0x1ca44a08bb08097 0x1843a040778eaa 0x18e2c0806280c3) (w 0x1d02044c5db0fd1 0x23cc147408f82aa 0x2662c0851911e2 0x8623483ef0041))) (q (q (w 0xb8c15781e90d0d 0x26e0e78b4b05ba 0x2ce39e81230e7d 0x1d3a063c2910e9d) (w 0x4cc3a740cd87d2 0x3865f6817281bb 0x3843ac801b0739 0x6e5f682d50eae)) (q (w 0xfd41f8847f0175 0x31621680c481c3 0x1ca2074c4a70651 0x4dc03340dd81ba) (w 0x3ae21080b480cf 0x17a048c0930121 0x15443a0405f803a 0x3b62a587408127)))) (q (q (q (w 0x1d0207dc5550e81 0x15343a041078a8e 0x43e29e8740821b 0x1d02088c2610e81) (w 0x7dc3a0411383f2 0x15602a8740822f 0x1d02027c04f0e81 0x5bc3a0405380a6)) (q (w 0x4960b887408247 0x572095c19d0e81 0x60c2ab41358306 0x50e0c18218827f) (w 0x138a018c59d0061 0x70409a4147811e 0x51a0a9c4df09c6 0x9b43d64147820e))) (q (q (w 0x1d540e887bd0f62 0x180c14f846c82ab 0x57601a875282b7 0x244451f807d06c1) (w 0x596212863d05fa 0x3920b5c03b0e89 0x13440ed838f0482 0xc842f884470a6a)) (q (w 0x5be5068a2681cb 0x5c61918033144d 0xd6c535825d0661 0x105c186809882e7) (w 0x17b453b80cf090e 0xc14372409987b2 0x5ee18689cc82ef 0xc342438baf0a19))))) (q (q (q (q (w 0x6062f68a2714c2 0x54a0c1c30f00c1 0x4044e841538b9e 0x216042808101fa) (w 0x12ac08c8b3b010d 0xc241b8837304ba 0x29dc07089c512d2 0x17b4003800301a6)) (q (w 0x1a64594854307b2 0xf640b740038c62 0xde01b8a26800f 0xda00ac0190029) (w 0x54c16440198066 0x2e22019c54905f6 0x1c5a01bc10f024a 0xec3d14087893e))) (q (q (w 0x4d2069c7af0056 0xd0c1b04025804a 0x38620e89110512 0x3f614084a306c1) (w 0x1d1a080c16b0eb1 0x1992087c7530786 0x1540044125842e 0x59c420404f809e)) (q (w 0x1d64547874880ab 0x54e068873e826b 0x1d5a0b3c3ad16d9 0x81c1b0416b8222) (w 0x16fc2db85c90b22 0x24c597860082df 0x17b42f483fb0c62 0x4443a241858eae)))) (q (q (q (w 0x1d440678181056a 0x1d4c21083010832 0x78c0424181806a 0x21a41ca89d50e52) (w 0x1d1415a8249007a 0x16041d681810222 0xd425687530e92 0x17b400c848707b2)) (q (w 0x69c055403d8842 0xd8413881ad034a 0xc8c2698355071a 0x2a3c1c4811101f6) (w 0xb5c00c8755007a 0x117c1068421016a 0x6142f6803505de 0x1d2201ec44d0eae))) (q (q (w 0x632042c7530a2e 0x6b40d281a70af2 0xe341b0860304e2 0xe2419184d306aa) (w 0x643aa8085151e 0x108405a82d70222 0xf4285874b08be 0x1d5c01a85ed030a)) (q (w 0x229201ec44d0bd2 0x24c594406380c6 0xd8426980908157 0x25a454783890123) (w 0x94412e80bb000e 0xdfc452418187b2 0x290c0c04185850e 0x6061ec842113a2)))))) (q (q (q (q (q (w 0x1d5c01a85ed05de 0xf6456844d007a 0x1d5a0c6c4a70325 0x9426f418f82ba) (w 0x159c50385c914fe 0x120406d8360804b 0x63439f40db8422 0x1d540f78247119e)) (q (w 0x1d2c226845f041a 0x17b401a81808327 0x1d5c0c9803c8303 0x109c06d4193831e) (w 0x64e2f4819281b7 0x9b421080030169 0x70c06886748007 0x150c5038be504fe))) (q (q (w 0xc3e7882b1612 0x18c413681190286 0x64c2ce84ad0eb2 0xb5401e85e30eae) (w 0x2ca2001c5e7089a 0xb340d4403d8a86 0x281c11b85c90c0a 0x6043e78b090a86)) (q (w 0x1a068c63104da 0x290c008825d04a2 0x1fc41ec842113a2 0x17b401a80d10fae) (w 0xc22685e705aa 0xe0c987570bc6 0x9631885430049 0x1e2001c5e90005)))) (q (q (q (w 0x1f3c58680e101fe 0x68c01285e70fc6 0x1f32068c6310232 0x344049822714fa) (w 0xe4451e40d18c62 0x4fc12b8143023e 0x3862108035044e 0x160406389f50ee1)) (q (w 0x1f8c3f3818d03de 0x162a063c4870c66 0x3820c9c01d0712 0x27442248193018e) (w 0x1d4c16a845f041a 0x31e2f3874b006a 0x1d3a02fc05f0fc5 0x10842f680ed015a))) (q (q (w 0x3842f3805e81c3 0x113406880c70e96 0x162a001c8ad0006 0x17a4001405f804a) (w 0x1d640c0874a8007 0xe2417b8090818f 0x94405d800712d2 0x10844e88a4304ba)) (q (w 0x17b401a83d9041a 0x2462f180c6800f 0x186c2a185c90599 0x17c2f3856f0fc6) (w 0x17a4048405f8c62 0xe3ab8003089a 0x5b40a6808706c1 0xcbc3a840878c6e))))) (q (w 0x2ca42a180030e66 0x1d1c1d484668123 0x24604880030bda 0xe341cb85ff11cd) (w 0x7f438c815b06c2 0xbb81ea 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139102516093015),(1,968339896823980085),(2,100066162565253),(3,9187469458837173665845),(5,9335065928324132298805),(6,1157564208629350464),(7,11363487112520941248532),(8,132506520821961),(9,9335079445721493610551),(10,972895731307323525),(11,7969925795479465107591),(12,9076770979996406718599),(13,12281454644),(14,123709488275657),(16,42041724001885539687723326195690020999),(17,2031828),(18,626472924403035518565576253481),(19,4169428083101386858537),(20,139104865656919),(21,139103321989175),(22,991319),(23,123323420617480157859676189),(24,61151141169391593008353158916802420753),(25,616563358684819084082625814569),(26,2040039),(27,9076883578784056729640),(28,2031844),(29,139103321989303),(30,9335174030110769217751),(31,2064485),(32,8449577176790337634356),(33,7139687984254185859946244645060637),(34,59847953106111429574983815),(36,12281348136),(37,257513593465923039463133675537),(39,80274080735272),(40,5132058769069689559795526331441204),(41,110510113611816),(42,8194979876379274815578574577606685),(43,65289853509024612403519621),(44,8302007727800892760116),(45,9445854494551952662711),(46,391848905735921693),(47,626472924403013000562339127337),(48,16710533160),(49,34155954870277360362905629),(50,1720437186975457367),(51,7564070381167729320071),(52,6490650874821122007319212233850909),(53,633901773084934052332917293244),(55,257522660409538623984149602312),(58,5192923331761425207447977067167945),(59,111230030490280091118739497),(60,9335137992516717682876),(61,76473634920157584555679894),(62,1121520016971981000),(63,8322211925),(65,8560262142083443753095),(66,126457259892841),(67,76473450434700800018809047),(68,136354475016277),(69,9187586561774139932725),(70,5839167541),(71,125905154768936),(72,75264524574549919195177013),(73,136905372803112),(74,1585320401322631197),(75,8117540287063193264262),(76,41376602901658493364223228086332088361),(77,15090877839912856789024),(78,348491019297543399616420413118836977008841),(79,9187446939738719903796),(81,9076798002144061153427),(83,34155954870289455326355478),(84,85767611654165),(85,9335174030109896794152),(86,9335174032859749687512),(87,59487456041162079727955041471888687207),(88,117107988783156),(89,86871888109601),(90,76473745542069733964357766),(91,117108525670452),(92,117107988668468),(93,5192923331459230637027467162296477),(95,1080990361453142057),(96,3800421132487614603295),(97,4464580493531446640672),(98,139104932798665),(101,123709488177205),(102,123155771826209),(105,1139534415010627648),(106,34155954870292205112139807),(107,12952436776),(108,1013431426824708302),(109,5132066193082372914835716511547537),(110,123154966519841),(113,9445872508401713111253),(114,72544072604082880648913042),(115,64381166666242057993084980),(116,972895730904850567),(117,9335174015816043831430),(118,136904835899432),(120,4990042280206309504225031536951430),(121,5192923328738667936553635033972896),(123,9335025395928023670917),(124,12952993832),(125,136904835670056),(126,633893310419688775145080750239),(128,123708011151414),(129,40047537162667575893057693577821429896),(130,16711688232),(131,132506789388328),(132,69219120722233432773116110),(133,4295393320),(134,128108474212392),(135,93700237387129035210088470),(136,16711606312),(137,132503030849576),(139,97318524297256),(140,9445872508950931685533),(142,138551350526005),(143,76473745600618178522292430),(145,96218475716648),(146,9076816018191838306356),(148,123160269340877),(149,8560081975006121230376),(150,42540427933789595114946386847388500169),(151,126457259958377),(154,968391031631347784),(156,1139543211641413805),(159,8855486620552901754921),(161,105565330513961),(162,16980295892),(163,8892362092100639424552),(165,11363433064927097757716),(167,255046176679795866753950859272),(168,1720437186572705854),(169,118209782145054),(170,9187037056639573753920),(171,125357211492416),(172,125905692565556),(173,1153060607526183069),(174,2039910),(175,1153060607123234868),(178,9187564039927511048352),(179,911158024905830687024360202281),(180,1697919188838391863),(181,12281905192),(183,5192918377281037429373716636500143),(184,74356907868130568133746823),(185,4665489063319903932124473911902261),(186,9335083949869669654580),(187,8449581681490282053765),(188,77379554463061319026475165),(189,11474771090653307527206),(190,76473450461726245939486926),(191,9335174023513430990996),(192,76473745560084132473831477),(193,9186987512094460928052),(194,3579091724402445164573),(196,9335174023513430991036),(197,12986944724889437282336),(198,8449613206687674048671),(199,983142),(200,1139528367697477686),(202,37480722248663321169739820),(204,109960826789897),(207,123625283051928447866822660),(213,96725429056282854917668884),(215,15238046558150294536286),(216,436884901539864605),(217,986407079945412756),(218,563003284097769503),(223,564565947767651439914572292244),(226,1736805),(227,131957302001805),(230,33249260523575288963399721),(232,136902150586440),(233,1013427028241260745),(238,139101174472756),(239,12684795956),(240,7010555477762455486575),(248,139095066730549),(257,279807697917532493240246542368),(262,1121517267924459716),(263,9187491975735597891741),(269,139100905775156),(271,633901471333153050184327495884),(274,9335025395928627650612),(275,1153058409375523029),(277,4169428079253096161311),(278,117107988676660),(282,9335174010317412245661),(285,3800322046148986871840),(287,210022156869726),(291,4169428084750654242847),(292,609131789255712101701691908151),(293,4787215711312250152694669764755508),(294,9335174029560744943764),(299,77380587557302186171629781),(300,574473397201542205999301558324),(301,4169428083100715655199),(305,4058752127206559244329),(306,9335020892328060756020),(309,1085494519158644788),(310,1139547611097391305),(315,67102135271649454511538321),(316,1108009767241474203),(317,7261637493191042687327402715840615),(318,633901471333153050184327495877),(320,77379554476576516424859807),(322,8117540287063797243956),(329,1585320401255530525),(332,1139536064413335652),(334,116556286443604),(340,69219305198682468769243342),(342,1121514519011033236),(344,170981642264670),(353,51681207705622),(354,106115691282591),(357,633898146455071686178689769631),(361,4169428086949677555753),(364,1121528813736173783),(367,1121528813467656393),(375,1736757),(391,508963387104223273),(393,1085494519158989007),(398,9076784491345179041942),(411,3800421132487614603286),(412,13577312604388663361577),(413,1031448024424554697),(415,31133418946813199529615377),(417,77380144799408472895103136),(421,2475676756727030871907466699316289960468070408),(428,224306412503116),(433,31133418816193965720936477),(434,3579060199205053472785),(435,197369719693367),(439,9335020892328396513439),(445,9335174032860353568969),(450,508963389050380329),(451,33249297426092078395867158),(452,1031445275377049801),(462,1736825),(464,12986944728737727979552),(466,626472923923357118407934222493),(467,12986944719391476154397),(468,9187586566722210693313),(478,138554572144693),(480,1121518367436087494),(500,85768417058849),(510,463922443028193321),(512,131955623329845),(513,626467786025530756280627101897),(536,139103053717710),(537,9187478466036428349572),(543,9445854497301805596873),(546,968361341193601156),(548,117108525670534),(559,1121518367771648213),(560,16979255381),(561,123159530176565),(580,222657614962764),(583,8117526774611486638166),(596,123159530381408),(637,3514697),(646,1612350795918647366),(648,9445854497302006898889),(724,1139529467276009619),(811,1736829),(812,4611978782642287149085),(819,9445746396616225054880),(822,74356907868128918866485383),(830,3547433),(831,3547447),(837,3416373),(838,99136086640987943144570948),(843,1139534415213011077),(850,3547457),(854,131956697071669),(857,74357461301979076927676551),(858,9335174032859749687509),(859,222657145061452),(861,3481969),(867,1121521655836229685),(870,9445872506201683009693),(872,31133566520765789206003734),(874,16711606336),(884,16710631478),(885,3449191),(887,4169432591648816554025),(895,125356539822133),(896,77380144799411771631329440),(921,125357210992693),(946,125354794983452),(972,9445872506201682968733),(976,9187527987482803634230),(994,1080990367828746281),(1024,210013230915615),(1029,3383607),(1031,227056735281214),(1038,37222724788103240020365959704943403144),(1040,3383679),(1044,176478999003198),(1046,1153060609405583580),(1047,119305065365576),(1050,279804976653788186213557207060),(1057,128101158518856),(1058,3514721),(1059,1139531116745236676),(1061,8053588008),(1062,136354743689336),(1067,210013029670967),(1069,4169428067158266871840),(1070,495431697299800096),(1071,16710549556),(1072,138552692867125),(1074,1031444175731146949),(1076,34156213156235533949059120),(1077,9445872508951536042172),(1078,1153060608666992819),(1079,12986944728737794744349),(1087,121510330744989),(1094,3383655),(1097,138553766936629),(1100,188573828309086),(1106,11806353092076122857501),(1107,1867861),(1110,2064437),(1113,257520848090832965900962103304),(1114,170428664832038),(1116,141303956250748),(1117,3137847),(1120,633901773121827541580049457358),(1126,227055661408326),(1127,1867829),(1128,210560637919270),(1130,1396172513025007638),(1131,86867257516055),(1135,9445854497302610878665),(1136,138552693194805),(1137,125358553333813),(1138,9445746396616224022561),(1140,116561117970485),(1141,116560446799925),(1143,12102005439999112716358),(1150,118209782145156),(1151,126459138850869),(1152,1031442526463664276),(1160,77380144799408473029337248),(1161,71937838568131166416920721),(1169,9445872513900143747260),(1184,131951059410985),(1188,139101174472878),(1200,13208377720715449131049),(1201,210013231210558),(1204,9076770979996205965462),(1205,11806425149670160670752),(1209,106113677393950),(1214,13208337187766832390185),(1220,9335025395928628043977),(1226,31133566489232894025056287),(1230,990910129817288852),(1238,122113313990048935858929693),(1241,7969961829224622252167),(1248,77380144655278989489987729),(1250,68916741670855888258367620),(1251,5111763974927156791759565879345288),(1259,981902929958609095),(1262,74356907868128919269482655),(1264,72846340893919642727358599),(1282,77380587629366377950486741),(1283,9445872513900143747292),(1289,1153060606586691772),(1299,9076770979996407218326),(1313,990910679573217413),(1315,8117540287063193264261),(1316,11806353092075787296797),(1322,1867897),(1327,9335178530960543547549),(1328,1121518367436087446),(1332,9335174021313602404500),(1333,972894631594926228),(1337,9076798002144061571207),(1338,1080994217999245484),(1339,1121518367436087431),(1341,4169428083101185531945),(1342,1121528813937500375),(1343,9335137996365948010660),(1366,111225344864159681416273961),(1383,9445854497302006997205),(1387,206716307120201),(1389,123709689569481),(1396,508963389251969097),(1400,210021687107687),(1403,9445854497301805670601),(1412,76473745654667421163258044),(1414,1139534415213011092),(1418,31133418915280305019871273),(1428,9335174030110970544343),(1429,119311306784854),(1431,136903760986196),(1434,1720435537305329726),(1446,1860043277261791305),(1448,4464580496828169379881),(1454,227056735281246),(1459,12987016787982040137801),(1466,12952453172),(1481,9445872502353861918877),(1491,495453140528119846),(1497,11806425167262682431505),(1505,16711688244),(1510,2031701),(1526,16711606324),(1528,9445872513899338244253),(1534,4103505915361204218941152709762555478475636777),(1537,9445872502354197463197)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2687065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2ec47184570ec9 0xc0068421004a 0x41402f844d0272 0x1084001844d11d2) (w 0x1084430400d8122 0x17c22a875880bf 0x244210800d08c6 0x281c2b3816e801b)) (q (w 0x4e401288ce80bf 0x117c00188e9020a 0x36456844d001a 0x1d144a085810399) (w 0x55404087530ea2 0xe341cc83350376 0xd841d281c714ea 0x414113815b09ae))) (q (q (w 0x97c31a86cd046a 0x60405a80190e8e 0xfec22f820d0842 0x17b401a8003089a) (w 0x22b4177860b001a 0x66301805e801b 0x1aca006c00d0ead 0xec3d5405f8be2)) (q (w 0x127c15440818056 0x179c3d040918936 0xec01587448177 0xc3a3800d115a) (w 0x36249825a8007 0x21a063c0c90835 0x21e20e84710122 0x25a418e84310211)))) (q (q (q (w 0xa1c03140d187b2 0x203c155827a80c7 0x1d5c210874a81c3 0x3b430040f58bd2) (w 0x2d406780d08213 0x18c39e82ef0bda 0x1cfc07a816b0e8a 0xeb407c874701aa)) (q (w 0x1d5c01a87530eaa 0x18e45688cf0006 0x235207cc5e90fa1 0x129c05e83c102f6) (w 0x95c39f811f01a2 0x1d141138163001a 0x16042f6825f0c6a 0x3601a87530eaa))) (q (q (w 0x1d1439f815301a1 0x343a3830f01aa 0x1d5401a87530bda 0x382006c0350f8a) (w 0x35437d8153111a 0x1d1c0a1858102ce 0x3409f86010c6a 0xd43a987c50bda)) (q (w 0x364568755075a 0xd84106847d02e5 0x18c00682ee81a3 0x1d2407a87570006) (w 0x3608286448007 0x92418683670a19 0x18e2c083d90bda 0x1a5c23880910865))))) (q (q (q (q (w 0x127c06c809081ab 0x117c23888ac81b3 0x1f4467874f01b2 0xe3ab80030e9e) (w 0xbba03ec03501f1 0x6c43ba40038006 0x4143a340d98ece 0x3ec006822681c3)) (q (w 0x275c1c683c0801b 0xe2442384310806 0x109c1ec898905f6 0x23fc01a80f901eb) (w 0x1d5c00180fb006a 0x18c07a875081f3 0xc07d874b084e 0x1a031c5e90eae))) (q (q (w 0x19b44ee80eb0862 0x1e1ec84270bda 0x1d5c070806301f1 0x3d437f4063915a) (w 0x444475811101f6 0x23aa070c0030eae 0x18c070800d0222 0x17b404587570006)) (q (w 0xc3ab80fb084e 0x3ec07a86ac801b 0xc2f187f90eae 0x22006c00d0802) (w 0x10fc46740638146 0x17b43a387590c6a 0x178c0018757084e 0x28e16a81428117)))) (q (q (q (w 0x22344108af1015d 0xeac0ca40af8b02 0x1bec0d58aad0b4a 0xadc057869b0d12) (w 0x7bc42e82ab055e 0x372070c5810a32 0x1da075c0cd01b6 0x38437d80a901b6)) (q (w 0x3ac42d82ab015e 0x91c3a5873f02a6 0x182c03e85190b02 0x10fc2a4864501ea) (w 0x12b421385ed09aa 0x1de0f782d50146 0x1f3c3b980070fe1 0x91c2f185e90bce))) (q (q (w 0x1e03b815d03de 0x26cc1b780b501b1 0xc3ab842707b2 0x28c0038401077a) (w 0x22c3ab8003001a 0xc065874e800f 0x150c4674003800e 0xbba003c0030eae)) (q (w 0xc003863f044e 0x3639980078eae 0x342a18b290239 0x1c00187570842) (w 0x22b2003c00711d2 0x3617784210156 0xc744b4818d01a1 0x1cfc0a98a61144e)))))) (q (q (q (q (q (w 0x2ca40a18759036a 0x17b401a83d90842 0xb643a7854305aa 0x1c467800d05de) (w 0x224a003c7570006 0x362f1801104da 0x342f1826d11c1 0xe3ab8003000e)) (q (w 0x8244e0881d1291 0xc4428f88b2800f 0x1de2468184801b 0x3602683af0019) (w 0xe9c149818b06b1 0x4c434d86dd0136 0x1f61678102809b 0x1eea006c1330019))) (q (q (w 0x1d22040c7fb0102 0xc3a6408b95d2 0x17144c4812c8137 0x2922054c5110b82) (w 0x212c2c082b51052 0x52c02140ab83e2 0x1a2436e82bf0576 0xba021cb5d14f6)) (q (w 0x1b7412180a5033e 0x2d7415888990086 0x1d640f880ab02c6 0x1d5404d8745091a) (w 0x212c1c28744805f 0x4c40ae8755091a 0xbe3ab809b005e 0x8fa021c6d50ead)))) (q (q (q (w 0x25ac34d8821091a 0x1d540888287006a 0x1b52021c7570086 0x1d5c01780430262) (w 0x1d3c39e85e30136 0x1d640058100805f 0x118406987470087 0x178c00187590e9a)) (q (w 0x2ff419c40a5805e 0x1960f7858100ca 0x1bec16e88e50b45 0x160415a880f0d36) (w 0x4c084882d0abe 0x18cc21584710e8a 0x28c0a2815d0a2e 0xc14387570eb2))) (q (q (w 0x1d24052802f0bc6 0x1aec00780648147 0x1a7435088210d16 0x199c090896b0d36) (w 0x95c26a88c106fa 0x93456780a1027e 0x444042842b08e2 0x1fc319818f0e96)) (q (w 0x1d3414380350eb2 0x178c3ab85ef0006 0x1d54052802f0146 0x50c00580ba801f) (w 0x2c11c86c68017 0x11c4054854901f6 0x1184217833501a6 0x1d6431980030e9a))))) (q (q (q (q (w 0x1d2005c02f0eae 0x3ec05685c10b8a 0x1d5c3198003085e 0xb5401787590286) (w 0x1a6a032c00f0016 0x121c4b58835035e 0x2b6c26784c50242 0x11c412680e30142)) (q (w 0x44401a863315ee 0xbc3ab842f0bde 0x1d3423080650e96 0x2c14387590006) (w 0x1524356400b801e 0x2c3e984710152 0x1d643a684610c66 0x1d5c007842f0006))) (q (q (w 0x2a2005c5e3005e 0x2c39e400f81f6 0x211c00b83608017 0x63c045874e802f) (w 0x210a017c0030e9a 0x11fc31a80a90bce 0x10b419a800b0eb2 0x1cca032c757005e)) (q (w 0x1d5c21680f70066 0x1ef423f884b005e 0x1fc3a580650016 0xbe3aa80030e9a) (w 0x3b45c981170255 0xc34286875080cb 0x19c00b804505f6 0x2ecc45a872902c2)))) (q (q (q (w 0x1c84352867f0dd6 0x1cfc59a80bd0e4e 0x160411582b5014e 0x44404b80530e8a) (w 0x11fc574882f0e92 0x2c3a6815d00fe 0xbc001874f0eae 0x291c019402f8eb2)) (q (w 0x20bc23f8749119e 0x1fc01787570016 0x63c57480030e9a 0x1d64001874f0e9a) (w 0xbc0a287d6805f 0x1d54001874d00fe 0x1ac07f80f2805f 0x137402780648067))) (q (q (w 0x133c5f8820f07ae 0x17042e2882d0cce 0x300c08480ff0246 0x11e400780330312) (w 0x112421585a90c66 0x199c460400f849a 0x11e40c4825701fe 0x1ad4467842b0c66)) (q (w 0x3c02181430bde 0x1d640a28759049a 0x2c3ab8003005e 0x64503400b8bc6) (w 0x66046809a801f 0xa0407e870106c1 0x92017c42b0686 0x18c423f8799054a))))))) (q (q (q (q (q (q (w 0x9600585670eae 0xf4402b89e10011 0x3c4674033861a 0x1cf423f81190226) (w 0x22b43ab800b0126 0x1d5c088874500ee 0x3e001874d1096 0x178c00588b90ead)) (q (w 0x1d62007c74b001e 0x1a021c73f036a 0x159c16585bf11de 0x8242a1863f006a) (w 0x1ca435788ad0276 0xcdc19f8b4d017a 0x179c3a8825f0e8a 0x147c256800b0e8e))) (q (q (w 0x1d5c246815d0622 0x1d5a003c0030e9a 0x1d5c0ae80c10dd2 0x1c39f80030e9a) (w 0x2d340264007801e 0x1d4c24680250e7a 0x1d5c001874d006a 0xc44466804c804b)) (q (w 0xd43a980030e9a 0x5840f040458eae 0x13618886d1070e 0x53c2c881611225) (w 0x4a402380df06c2 0x2f413b807d022a 0xb3c0ff8071009a 0x11fc09b81190346)))) (q (q (q (w 0x943a880450e7a 0x147c256800b0c62 0x343948b150e8a 0x12343ab80350ea6) (w 0x1d2c45680030e9a 0x233a001c007001e 0x1d2c0018043004a 0x1d42001c007001e)) (q (w 0x50a003c7490022 0x1d243ac837b0bde 0x1d5c005859d03a2 0x1d2c2f18003001e) (w 0x3631e8a048007 0x1d643ab800b119e 0xe00185e30e9e 0x2e3a4805b0e89))) (q (q (w 0xe00c80030e95 0x18fc39f8973005d 0x660068012801f 0x961a680830665) (w 0x22001c5dd0005 0xac3ac404380be 0x23f403d40458202 0x1ada023c5f50d2e)) (q (w 0xe9c14984890742 0xc4c0be404d8262 0x1f8c01d87f0809f 0x15e2978b508077) (w 0x16e001821b14bd 0x21940d480030249 0x9ac1898037028e 0xde00185f109a2))))) (q (q (q (q (w 0x434191805306a5 0xc17d8041083e 0x229402a82e080a7 0x42c15a80cd009a) (w 0x1cf4352888d108a 0x16c38987090e22 0x4bc3a985c90bf2 0x41c01b8a7f0e9e)) (q (w 0x1d2404780870ace 0xc000874d00a6 0x3341d38068806f 0x5444b1815f0e7a) (w 0x1d542fb874f0c8e 0x1560018747056a 0x5a453985f10ea5 0x11c420e822d0122))) (q (q (w 0xf643a38055161a 0x1c4c35280010e9a 0x1c4442287091042 0x156001875515ae) (w 0x14c3a4803701ae 0xc3ac80010e9a 0xdc0248744806f 0x124c43440378006)) (q (w 0x1cfc1d985810582 0x3a44a087290ea6 0x10c400b852b01ca 0x107c3aa874f0162) (w 0x24041c482fb0082 0x1d240038135003a 0x5e001875909aa 0x159c2f88051009d)))) (q (q (q (w 0x634021401d8006 0xda021c3d9060a 0x107c4d94017802e 0xf643a487450082) (w 0x66200bc0170006 0x5640c382c51382 0x254125873f0292 0x21b439e844d0b92)) (q (w 0x7740af886b1246 0x58c02b87470c72 0xcd42b3801d0ea6 0x1c4442287130cfa) (w 0x76001852f0bf2 0x1c2444689610ea5 0x14bc00e87550bf2 0x10c0c680c68093))) (q (q (w 0x1a3418688010e7e 0x10e2f883d905d6 0x324027c27901dd 0x106c16280730236) (w 0xc9c243873f0242 0x10c45b380950186 0x21141ec844d08d2 0x17c41d685f90e22)) (q (w 0x124c43740518e7a 0x454252804e80a7 0xb1403680cf00be 0x8b4029873f0276) (w 0x1cf4028899d0162 0x1344021826502ea 0xeb439480490be2 0x743aa80550062)))))) (q (q (q (q (q (w 0x1c4c33e83d90bee 0x211427d87091042 0x17e438786bb0e22 0x2dd200ec0030a5e) (w 0x6c3a340318006 0xc00e87450062 0x6e01b80170eb2 0x11c04380550e89)) (q (w 0x1d6400d874f008a 0x1d64000874d002e 0x5e00180608003 0xc8c2a4817106a5) (w 0x17b421082fb0082 0x5c3ab401b8006 0x5da018c001003b 0x160410140378172))) (q (q (w 0x1d4c1f4885f056a 0x2c32020c003006a 0x1d54020874f01aa 0x6c1128749007a) (w 0x43ab8b2b0e8e 0xc43ac83d907f6 0x43ab40318006 0xc0188bc30003)) (q (w 0x2f0c58a87468063 0x1c006874f10be 0x5c01a875309aa 0x9c42f40078006) (w 0xc01a8753091a 0x5fc0ef8188801b 0x2f0c3a3403d8006 0x1c3aa800d0083)))) (q (q (q (w 0xf43a7874d002e 0xc01887590002 0x1e14683628003 0x39a006c5d70001) (w 0xc01b40318006 0x360068756806f 0x121c39f8a7700c5 0x23442f6862b1002)) (q (w 0x217c3a982b502c6 0x1d2201ec003006a 0x1d1a021c00d0036 0x3c2022c5ed0752) (w 0xb0439f8099088a 0xf6401a8581174e 0x58c3a4851f0bda 0x1d14022875502ba))) (q (q (w 0x3400b801b006e 0xb6401e874e8037 0xde0068017006e 0x1d143a986ef0ea9) (w 0xd401b80bf007b 0x6c021800d002e 0x341f38b2f0e9a 0xc030800c8037)) (q (w 0x1d4c58a8748806f 0xc02c4043806a 0x1ca40cc806e808b 0x1cfc0178121027a) (w 0x11439e828d00ba 0x1d4c3a485c50a3e 0x10c3a7863d159e 0x401b801b006a))))) (q (q (q (q (w 0x600685430022 0x20bc3a98b150e9d 0xf9c00080118856 0x6c00685f7006a) (w 0x9c3aa4001806e 0xcec56d4027891a 0x3417d854904b2 0x1f1401e402f8006)) (q (w 0xd4013874f005e 0x401b801b001a 0x4400680350ea6 0x342fb803507ce) (w 0x3442f80370036 0x10400640018006 0x32000c0010006 0x6000800317da))) (q (q (w 0x8a006c00317d9 0x1344d640118002 0x41ce401b8262 0x1d3459487548047) (w 0x1524062874b00fe 0x8ea013c7590002 0x86c3a9874707d2 0x45848bc304fe)) (q (w 0x1d643aa8003006a 0x217c0088027002e 0x195a013c0030022 0x2f0a013c0270002) (w 0x60c3a9402f8006 0x440138003006a 0xde0018040804f 0x42013c011004e)))) (q (q (q (w 0x9e001802710be 0x1d2a01ec07f0e99 0xc05b40418002 0x11e00180b0808b) (w 0x2e2024c00303bd 0xc42f404d8006 0x1460018224809f 0xa12029c003013d)) (q (w 0xb645e640038006 0x9c000874f028a 0x17843aa80410eb2 0x49c02540418082) (w 0x1f9401a808880ab 0x9c00084a880af 0x16e2f0829c80b3 0x1fa202bc30f00ad))) (q (q (w 0x1760138059002e 0x43e680570081 0x1fa202bc02700ba 0x15c3d98059005e) (w 0x8c00e4027804e 0x741878040803b 0x1d6401587530e8e 0xd40084023804e)) (q (w 0x9e2eb80238046 0x74000830f00b6 0x1f5200ec0410046 0x1d5a020c7af005e) (w 0x17840114057806e 0x400e80270082 0x3400840018e8a 0x4601c80018002)))))))) (q (q (q (q (q (w 0x213200ec5d90fa9 0x452a40238bae 0x11c0268008804f 0xe600081568013) (w 0x2712020c0170021 0x41ec8421008a 0x215c45d810e808f 0xd43a3804f0e7e)) (q (w 0x14c4eb83c1090e 0x11453581b30082 0xc43f8969017a 0x4421085ed07b2) (w 0x1c3a2404d8e92 0x1d1c3ac87530e7a 0x1040068035000f 0xdec3aa40538022))) (q (q (w 0x74402685ed00a6 0x1ca2026c7490022 0xad40b180dd0096 0x1d543a289c70a26) (w 0x143a387510ea6 0x40208011006a 0x3400a801f12d2 0xc02382ad037e)) (q (w 0xf642f6804500a2 0x13419a80110842 0x284c18440038002 0x123c1068a430092) (w 0x421083d90bee 0x211434d801a800b 0x2f412286931016 0x58c002843112d2)))) (q (q (q (w 0x1d4c39e8631056a 0xd43aa804f0e8e 0xcd421083d90bda 0x44020800300a6) (w 0xe008802f009a 0x400188a70e95 0xb4c3a940038e9e 0x1600087470ea2)) (q (w 0xc0088041006a 0x440178011009e 0xb43ab40038e9a 0x6e00b80158006) (w 0x7e00180290eb1 0x7c3ac801d0531 0x400183fb00fe 0x124010861e803b))) (q (q (w 0x18c42a7837b0b82 0x2600080090eaa 0x1d4c31883fd0015 0xd424683350eaa) (w 0x1d4c58a804e8017 0xc3ac800b0e92 0x1d1c00a80350036 0xc4019897c8017)) (q (w 0x1ca446b8513008a 0x153c3a88753000e 0x2f411c842d006a 0xb0c37587550002) (w 0xd9442b82b50e42 0x6c001848d009e 0x1e005860b002a 0x1c02780430005))))) (q (q (q (q (w 0x2c01c80150036 0xfec01e874a800f 0xc003800b8cae 0xc01780148007) (w 0x6c00a8035000a 0x72001c015009e 0x40118003005e 0xe3a78003005e)) (q (w 0x1e2003c0010ea1 0xc0e28b0d0092 0x6640f6834a802b 0x12840b2813d0e52) (w 0x58c53e850b05be 0x343a280350ea6 0x5e200dc425002e 0x761e981411222))) (q (q (w 0x7439e80b30cb1 0x543ac80550e52 0x58c15a801b0e7e 0x5c3a9850b0e8a) (w 0x109453e800d0e92 0x1d5c16f863d006a 0xc013874d0eaa 0x9c02b4015800e)) (q (w 0x177c0034015802a 0x29a200ec7590037 0x98a004c42b0012 0x74c004821f0afe) (w 0x13c3a985c50a26 0x1c1e6854f11be 0xc008863d006a 0xfa004c0010082)))) (q (q (q (w 0x243a487450032 0x4400a83fb000e 0x15fc13e40098006 0x2741ad8263004a) (w 0x13c3a981450a26 0x1c21783cd0a9e 0x18f401a801507f6 0x402080030022)) (q (w 0x400981908033 0x2400c8749003a 0x2600a83fb0006 0x4e19a81d10e8d) (w 0x1d244ca800f0e8d 0x5400384ad0026 0x440ae81630006 0x243a2800b0082))) (q (q (w 0x340084007802a 0x5a003c755000e 0x1c16a8745000a 0x440068011006a) (w 0xec01587a8800b 0x425687f10f6a 0x600180050bb2 0x1400080370101)) (w 0x1b0006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h28 h44 h58 h59 h63 h64 h76 h92
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have good : Claims4 f s2687065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1219,(R (R (R Z2194 u41 41) u44 44) u59 59),(R Z3099 u122 122)⟩,⟨Z402,Z1501,Z2375,Z3521⟩,⟨Z712,Z1755,Z2642,Z3830⟩,⟨(R Z985 u81 81),(R u37 Z1960 37),(R u63 Z2811 63),Z4025⟩⟩,⟨⟨(R u65 Z69 65),(R Z1282 u81 81),Z2252,(R Z3209 u122 122)⟩,⟨Z459,Z1544,Z2415,Z3617⟩,⟨Z777,Z1799,Z2658,Z3883⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2016,Z2869,Z4053⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2311 101),Z3309⟩,⟨Z531,(R u63 Z1572 63),Z2473,Z3670⟩,⟨Z818,(R Z1844 u44 44),Z2682,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u85 Z1109 85),Z2047,(R u121 Z2935 121),Z4105⟩⟩,⟨⟨Z284,(R u92 Z1429 92),Z2353,Z3337⟩,⟨Z651,(R (R Z1631 u28 28) u64 64),(R Z2589 u122 122),Z3761⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2765,Z3946⟩,⟨Z1180,(R u121 Z2106 121),(R u58 (R u57 Z2952 57) 58),Z4130⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1228,Z2200,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u1 Z408 1),Z1513,(R u63 Z2385 63),Z3563⟩,⟨Z723,(R Z1761 u97 97),Z2646,Z3858⟩,⟨(R Z1014 u28 28),Z1983,(R u63 Z2824 63),Z4031⟩⟩,⟨⟨(R u1 Z91 1),(R u92 Z1316 92),Z2260,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z478,Z1550,(R Z2429 u127 127),Z3632⟩,⟨Z786,Z1809,Z2664,(R (R Z3895 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2023,(R Z2884 u64 64),Z4057⟩⟩,⟨⟨Z151,(R u92 Z1369 92),(R u101 Z2322 101),Z3317⟩,⟨Z551,Z1585,Z2484,Z3708⟩,⟨Z883,Z1851,Z2687,(R (R Z3928 u12 12) u76 76)⟩,⟨Z1129,Z2051,(R u121 Z2939 121),Z4111⟩⟩,⟨⟨(R Z296 u69 69),(R u92 Z1438 92),Z2361,Z3430⟩,⟨(R Z665 u69 69),Z1656,Z2594,Z3786⟩,⟨Z956,(R u37 Z1913 37),Z2791,Z3963⟩,⟨Z1193,(R (R Z2139 u41 41) u44 44),(R u58 (R u57 Z2956 57) 58),Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1232,Z2217,Z3192⟩,⟨(R u65 Z440 65),Z1519,(R u63 Z2390 63),Z3575⟩,⟨Z751,Z1773,Z2650,Z3863⟩,⟨(R u92 Z1020 92),(R u101 Z1995 101),Z2842,Z4038⟩⟩,⟨⟨(R u1 Z104 1),(R u92 Z1326 92),(R Z2271 u76 76),Z3301⟩,⟨Z495,Z1558,(R (R Z2458 u44 44) u64 64),Z3654⟩,⟨Z793,(R Z1814 u97 97),Z2674,Z3903⟩,⟨(R u21 Z1083 21),Z2030,Z2898,Z4069⟩⟩,⟨⟨Z174,(R u92 Z1375 92),Z2333,Z3321⟩,⟨Z557,(R Z1601 u127 127),(R u121 Z2516 121),Z3721⟩,⟨(R Z908 u17 17),Z1867,Z2691,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u85 Z1156 85),Z2056,(R u121 Z2943 121),Z4117⟩⟩,⟨⟨Z334,(R u85 Z1475 85),Z2367,Z3495⟩,⟨Z671,Z1727,(R (R Z2618 u49 49) u59 59),Z3816⟩,⟨Z969,(R u101 Z1936 101),Z2796,Z3972⟩,⟨Z1201,(R Z2164 u122 122),(R u121 Z3039 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1271 121),Z2221,Z3199⟩,⟨(R u65 Z447 65),Z1536,(R u63 Z2401 63),Z3613⟩,⟨Z773,(R Z1788 u33 33),Z2654,Z3875⟩,⟨(R u92 Z1030 92),(R u101 Z1999 101),(R (R Z2856 u117 117) u127 127),Z4042⟩⟩,⟨⟨(R u65 Z125 65),Z1341,(R (R Z2299 u41 41) u61 61),Z3305⟩,⟨Z505,(R u63 Z1563 63),Z2462,Z3663⟩,⟨Z807,Z1831,Z2678,Z3914⟩,⟨(R u85 Z1104 85),Z2043,Z2908,Z4075⟩⟩,⟨⟨Z183,(R u92 Z1421 92),Z2344,Z3328⟩,⟨Z625,(R Z1627 u28 28),Z2580,Z3746⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2697,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1167 85),(R u121 Z2093 121),(R u58 (R u57 Z2948 57) 58),Z4124⟩⟩,⟨⟨(R Z349 u69 69),(R u85 Z1490 85),Z2371,Z3508⟩,⟨Z698,Z1750,Z2630,Z3823⟩,⟨Z980,(R u101 Z1941 101),(R Z2802 u117 117),Z4017⟩,⟨Z1215,(R Z2169 u122 122),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,(R (R Z2195 u44 44) u59 59),(R u121 Z3137 121)⟩,⟨Z403,Z1503,Z2377,Z3522⟩,⟨Z714,Z1757,Z2643,Z3831⟩,⟨Z989,(R u37 Z1961 37),(R u63 Z2814 63),Z4026⟩⟩,⟨⟨(R u65 Z70 65),Z1288,Z2254,(R Z3210 u122 122)⟩,⟨Z466,Z1545,Z2417,Z3618⟩,⟨Z780,Z1800,Z2659,Z3884⟩,⟨(R u85 Z1060 85),Z2017,(R Z2880 u64 64),Z4054⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2316 101),Z3310⟩,⟨Z532,Z1580,Z2474,Z3680⟩,⟨Z819,Z1845,Z2684,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u85 Z1110 85),Z2048,(R u121 Z2936 121),Z4106⟩⟩,⟨⟨Z286,(R u92 Z1431 92),Z2354,Z3339⟩,⟨Z657,(R (R Z1632 u28 28) u64 64),(R Z2591 u122 122),Z3762⟩,⟨Z945,Z1905,Z2766,Z3950⟩,⟨Z1182,(R u121 Z2109 121),(R u58 (R u57 Z2953 57) 58),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1229,Z2201,Z3158⟩,⟨(R u1 Z417 1),Z1514,Z2387,Z3564⟩,⟨Z730,(R Z1763 u97 97),Z2647,Z3860⟩,⟨(R Z1015 u28 28),(R u101 Z1985 101),(R Z2829 u53 53),Z4032⟩⟩,⟨⟨(R u1 Z92 1),(R u92 Z1317 92),Z2261,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨(R Z480 u12 12),Z1553,(R Z2432 u127 127),Z3645⟩,⟨Z787,Z1810,Z2665,Z3896⟩,⟨(R u21 Z1077 21),Z2025,(R Z2885 u64 64),Z4062⟩⟩,⟨⟨Z157,(R u92 Z1370 92),Z2325,Z3318⟩,⟨Z554,Z1587,Z2485,Z3712⟩,⟨Z894,Z1855,Z2688,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u21 Z1131 21),Z2053,(R u121 Z2940 121),Z4114⟩⟩,⟨⟨(R Z298 u69 69),(R u92 (R Z1441 u76 76) 92),Z2362,Z3458⟩,⟨(R Z666 u69 69),Z1712,Z2613,Z3787⟩,⟨(R Z959 u17 17),(R u101 Z1932 101),Z2792,Z3966⟩,⟨Z1197,Z2144,(R u121 Z3027 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1233,Z2218,Z3193⟩,⟨(R u65 Z441 65),Z1525,(R u63 Z2392 63),Z3578⟩,⟨Z763,Z1774,Z2651,Z3864⟩,⟨(R u92 Z1023 92),(R u101 Z1996 101),Z2851,Z4039⟩⟩,⟨⟨(R u65 Z116 65),(R u92 Z1328 92),(R Z2274 u76 76),Z3302⟩,⟨Z502,Z1559,(R Z2459 u64 64),Z3658⟩,⟨Z797,(R Z1817 u97 97),Z2675,Z3906⟩,⟨(R u21 Z1085 21),Z2031,Z2899,Z4070⟩⟩,⟨⟨Z177,Z1378,Z2336,Z3322⟩,⟨Z558,(R Z1603 u127 127),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3722⟩,⟨Z922,Z1868,Z2692,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u85 Z1158 85),Z2057,(R u121 Z2944 121),Z4120⟩⟩,⟨⟨Z335,(R u85 Z1481 85),Z2368,Z3500⟩,⟨Z683,Z1728,(R Z2619 u59 59),Z3817⟩,⟨Z971,(R u101 Z1937 101),Z2797,Z3973⟩,⟨Z1202,(R Z2166 u122 122),(R u121 Z3040 121),Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1274 121),Z2222,(R Z3205 u122 122)⟩,⟨(R u65 Z449 65),Z1539,Z2409,Z3614⟩,⟨Z774,Z1796,Z2655,Z3880⟩,⟨(R u92 Z1032 92),(R u101 Z2000 101),(R (R Z2858 u117 117) u127 127),Z4043⟩⟩,⟨⟨(R u65 Z126 65),Z1358,(R u101 Z2304 101),Z3306⟩,⟨(R Z506 u76 76),(R u63 Z1566 63),Z2465,Z3665⟩,⟨Z811,(R Z1839 u44 44),Z2679,Z3916⟩,⟨(R u85 Z1106 85),Z2044,Z2909,Z4076⟩⟩,⟨⟨Z186,(R u92 Z1422 92),Z2345,Z3331⟩,⟨Z645,(R (R Z1628 u28 28) u64 64),Z2583,Z3756⟩,⟨Z929,(R u101 Z1889 101),Z2698,Z3940⟩,⟨(R u85 Z1168 85),(R u121 Z2096 121),(R u58 (R u57 Z2949 57) 58),Z4125⟩⟩,⟨⟨(R Z352 u69 69),(R u85 Z1493 85),Z2372,Z3510⟩,⟨Z700,Z1752,Z2636,Z3826⟩,⟨Z981,Z1957,(R Z2803 u117 117),Z4019⟩,⟨Z1216,Z2170,(R u92 Z3088 92),Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1222,(R (R Z2196 u41 41) u59 59),(R u121 Z3138 121)⟩,⟨Z404,Z1511,Z2379,Z3524⟩,⟨Z720,Z1758,Z2644,Z3832⟩,⟨(R Z1011 u28 28),(R u37 Z1970 37),(R u63 Z2815 63),Z4027⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1309 u25 25) u28 28),Z2255,(R u63 Z3231 63)⟩,⟨Z476,Z1546,Z2421,Z3619⟩,⟨Z781,Z1801,Z2662,Z3885⟩,⟨(R u85 Z1062 85),Z2019,(R Z2881 u64 64),Z4055⟩⟩,⟨⟨Z139,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),(R Z3314 u127 127)⟩,⟨(R Z533 u12 12),Z1582,Z2482,Z3690⟩,⟨Z823,Z1846,Z2685,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u85 Z1111 85),Z2049,(R u121 Z2937 121),Z4107⟩⟩,⟨⟨Z287,(R u92 Z1433 92),Z2356,Z3341⟩,⟨Z660,(R u92 Z1637 92),(R Z2592 u122 122),Z3763⟩,⟨Z946,(R u37 Z1907 37),(R Z2778 u53 53),Z3953⟩,⟨Z1187,(R Z2112 u97 97),(R u58 (R u57 Z2954 57) 58),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1230,Z2205,Z3186⟩,⟨(R u65 Z434 65),Z1516,(R u63 Z2388 63),Z3570⟩,⟨Z731,Z1765,Z2648,Z3861⟩,⟨Z1016,(R u101 Z1986 101),Z2838,Z4034⟩⟩,⟨⟨(R u1 Z102 1),Z1319,Z2263,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z491,Z1554,Z2435,Z3649⟩,⟨Z791,Z1811,Z2666,Z3897⟩,⟨(R u21 Z1078 21),Z2028,Z2887,Z4067⟩⟩,⟨⟨Z160,(R u92 Z1372 92),Z2329,Z3319⟩,⟨Z555,Z1591,Z2486,Z3716⟩,⟨Z896,Z1865,Z2689,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1133 21),Z2054,(R u121 Z2941 121),Z4115⟩⟩,⟨⟨Z331,(R u92 (R Z1443 u76 76) 92),Z2365,Z3467⟩,⟨(R Z668 u69 69),Z1723,(R (R Z2615 u49 49) u59 59),Z3789⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),Z2793,Z3969⟩,⟨Z1199,Z2154,(R u121 Z3028 121),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1265 121),Z2219,Z3194⟩,⟨(R u65 Z443 65),Z1530,(R u63 Z2394 63),Z3579⟩,⟨Z771,Z1782,Z2652,Z3866⟩,⟨(R u92 Z1026 92),(R u101 Z1997 101),(R (R Z2853 u117 117) u127 127),Z4040⟩⟩,⟨⟨(R u65 Z117 65),Z1331,(R Z2275 u76 76),Z3303⟩,⟨Z503,(R u63 Z1560 63),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨(R Z799 u12 12),Z1818,Z2676,Z3907⟩,⟨(R u21 Z1086 21),Z2033,Z2906,Z4071⟩⟩,⟨⟨Z179,Z1381,Z2341,Z3325⟩,⟨(R Z559 u76 76),Z1606,Z2541,Z3724⟩,⟨Z924,Z1869,Z2693,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u85 Z1159 85),Z2058,(R (R u121 Z2945 121) u122 122),Z4121⟩⟩,⟨⟨Z343,(R u85 Z1487 85),Z2369,Z3501⟩,⟨Z687,(R Z1737 u33 33),Z2626,Z3820⟩,⟨Z972,(R u101 Z1938 101),Z2798,Z3977⟩,⟨Z1213,(R Z2167 u122 122),(R u121 Z3041 121),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u121 Z1277 121),Z2250,(R Z3206 u122 122)⟩,⟨(R u65 Z450 65),Z1541,Z2412,Z3615⟩,⟨Z775,Z1797,Z2656,Z3881⟩,⟨Z1038,Z2009,Z2859,Z4046⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1362 u25 25) u28 28),(R u101 Z2307 101),Z3307⟩,⟨Z512,(R u63 Z1569 63),Z2467,Z3666⟩,⟨Z812,(R Z1842 u44 44),Z2680,(R (R Z3918 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),Z2045,Z2910,Z4077⟩⟩,⟨⟨(R Z188 u76 76),(R u92 Z1424 92),Z2347,Z3333⟩,⟨Z647,(R (R Z1629 u28 28) u64 64),Z2586,Z3758⟩,⟨(R Z930 u81 81),(R u101 Z1891 101),Z2699,Z3943⟩,⟨(R u85 Z1170 85),(R u121 Z2100 121),(R u58 (R u57 Z2950 57) 58),Z4126⟩⟩,⟨⟨Z371,Z1496,Z2373,Z3514⟩,⟨Z708,Z1753,Z2639,Z3828⟩,⟨Z982,Z1958,(R Z2804 u117 117),Z4022⟩,⟨Z1217,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u92 Z3097 92),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1223,Z2198,(R u121 Z3150 121)⟩,⟨Z406,Z1512,Z2382,Z3525⟩,⟨Z721,(R Z1760 u97 97),Z2645,Z3854⟩,⟨(R Z1013 u28 28),(R u37 Z1971 37),(R u63 Z2823 63),Z4030⟩⟩,⟨⟨(R u1 Z90 1),(R u92 Z1315 92),Z2257,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z477,Z1547,Z2426,Z3620⟩,⟨Z785,Z1808,Z2663,Z3886⟩,⟨(R u85 Z1066 85),Z2022,(R Z2883 u64 64),Z4056⟩⟩,⟨⟨Z141,(R (R Z1367 u25 25) u59 59),(R u101 Z2320 101),(R Z3315 u127 127)⟩,⟨Z550,Z1584,Z2483,Z3707⟩,⟨(R Z824 u76 76),Z1850,Z2686,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u85 Z1112 85),Z2050,(R u121 Z2938 121),Z4110⟩⟩,⟨⟨Z288,(R u92 Z1435 92),Z2358,Z3412⟩,⟨Z663,(R u92 Z1644 92),(R Z2593 u122 122),Z3784⟩,⟨Z954,(R u37 Z1908 37),Z2790,Z3957⟩,⟨Z1191,Z2117,(R u58 (R u57 Z2955 57) 58),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1231,Z2215,Z3188⟩,⟨(R u65 Z437 65),Z1517,Z2389,Z3572⟩,⟨Z747,Z1770,Z2649,Z3862⟩,⟨(R u92 Z1017 92),(R u101 Z1987 101),Z2839,Z4035⟩⟩,⟨⟨(R u1 Z103 1),(R u92 Z1325 92),Z2266,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩,⟨Z492,(R u63 Z1557 63),(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨Z792,(R Z1813 u97 97),Z2667,Z3900⟩,⟨(R u21 Z1081 21),Z2029,Z2897,Z4068⟩⟩,⟨⟨Z173,(R u92 Z1373 92),Z2330,Z3320⟩,⟨Z556,Z1596,Z2487,Z3719⟩,⟨Z898,Z1866,Z2690,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1142 21),Z2055,(R u121 Z2942 121),Z4116⟩⟩,⟨⟨Z333,(R u92 (R Z1445 u76 76) 92),Z2366,Z3475⟩,⟨(R Z669 u69 69),Z1726,(R (R Z2616 u49 49) u59 59),Z3792⟩,⟨Z968,(R u101 Z1934 101),Z2794,Z3970⟩,⟨Z1200,Z2161,(R u121 Z3029 121),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1268 121),Z2220,Z3198⟩,⟨(R u65 Z446 65),Z1533,(R u63 Z2399 63),Z3602⟩,⟨Z772,Z1785,Z2653,Z3868⟩,⟨(R u92 Z1029 92),(R u101 Z1998 101),(R (R Z2854 u117 117) u127 127),Z4041⟩⟩,⟨⟨(R u65 Z118 65),(R Z1339 u122 122),(R u37 Z2278 37),Z3304⟩,⟨Z504,(R u63 Z1562 63),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z805,Z1825,Z2677,Z3908⟩,⟨(R u85 Z1103 85),Z2042,Z2907,Z4072⟩⟩,⟨⟨Z180,Z1393,Z2342,Z3327⟩,⟨Z618,Z1608,Z2579,Z3733⟩,⟨Z925,Z1870,Z2696,(R (R Z3937 u12 12) u76 76)⟩,⟨(R u85 Z1166 85),Z2060,(R u58 (R u57 Z2947 57) 58),Z4122⟩⟩,⟨⟨Z346,(R u85 Z1488 85),Z2370,Z3505⟩,⟨Z696,Z1749,Z2627,Z3821⟩,⟨Z979,(R u101 Z1939 101),Z2799,Z3978⟩,⟨Z1214,(R Z2168 u122 122),Z3052,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u121 Z1280 121),Z2251,(R Z3207 u122 122)⟩,⟨Z455,Z1542,Z2413,Z3616⟩,⟨Z776,Z1798,Z2657,Z3882⟩,⟨(R u21 Z1044 21),Z2011,Z2862,Z4047⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u25 25) u28 28) u59 59),(R u101 Z2310 101),Z3308⟩,⟨Z528,(R u63 Z1571 63),Z2472,Z3668⟩,⟨Z813,(R Z1843 u44 44),Z2681,(R (R Z3919 u12 12) u76 76)⟩,⟨(R u85 Z1108 85),Z2046,Z2911,Z4103⟩⟩,⟨⟨(R Z191 u76 76),(R u92 Z1427 92),Z2350,Z3335⟩,⟨Z648,(R Z1630 u64 64),(R Z2588 u122 122),Z3760⟩,⟨(R Z932 u81 81),(R u101 Z1895 101),Z2753,Z3944⟩,⟨(R u85 Z1171 85),(R u121 Z2102 121),(R u58 (R u57 Z2951 57) 58),Z4129⟩⟩,⟨⟨Z401,Z1500,Z2374,Z3515⟩,⟨Z709,Z1754,Z2641,Z3829⟩,⟨(R Z983 u81 81),(R u37 Z1959 37),Z2806,Z4023⟩,⟨Z1218,(R (R (R Z2193 u41 41) u44 44) u59 59),(R u92 Z3098 92),Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
