import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522869) (lf 57349) (lf 57349)) (lf 35736342700049) (lf 34638576148511) (lf 1876069)) (node (node (lf 110512261111943) (lf 3424615) (lf 110512261111943) (lf 110512261111943)) (lf 127005875298439) (lf 1035941177416278150) (lf 62129856897103)) (node (node (lf 10182728842672787832836) (lf 100065759117336) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 62126769446959) (lf 53331750395921) (lf 16712130791)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 14967070875) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (lf 106113677893785) (lf 860289795624386718) (lf 9076870067985174806694)) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (lf 1433773) (lf 181425459019852) (lf 1657386792662171728)) (node (node (lf 30238650343447) (lf 1277980) (lf 30238650343447) (lf 30238650343447)) (lf 97318390276241) (lf 123709085556881) (lf 16980599003)) (node (node (lf 88521223397525) (lf 126458870415456) (lf 88521223397525) (lf 88521223397525)) (lf 9224227824150620029082) (lf 123709890863261) (lf 3244303))) (node (node (node (lf 2617434119) (lf 3342667) (lf 2617434119) (lf 2617434119)) (lf 55528088969221) (lf 141300197728417) (lf 15369576617)) (node (node (lf 927837190414786694) (lf 3375485) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 14027432077) (lf 811059)) (node (node (lf 118208171548823) (lf 131951999451166) (lf 118208171548823) (lf 118208171548823)) (lf 3691405331) (lf 5839052823) (lf 139104127525053)) (node (lf 17044242358287) (lf 68723570810909) (lf 6376087583) (lf 3277083))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (lf 30239724216359) (lf 125358017413317) (lf 68726792429613)) (node (node (lf 1812111379) (lf 92368640737296) (lf 1812111379) (lf 1812111379)) (lf 91277957943850287122137102) (lf 14027448519) (lf 1728691)) (node (node (lf 13745439023113) (lf 125356540198966) (lf 13745439023113) (lf 13745439023113)) (lf 11363716799950764670996) (lf 8120885321) (lf 141304224751857)) (node (lf 18144022470681) (lf 103915996946589) (lf 53332690051153) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3473719) (lf 1204359) (lf 1204359)) (lf 87046200935750735069642768) (lf 4228309039) (lf 13134568224772871192612)) (node (node (lf 92919001325701) (lf 3178861) (lf 92919001325701) (lf 92919001325701)) (lf 26940786663461) (lf 4899528773) (lf 7449927759)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (lf 62126769446957) (lf 62127843385361) (lf 16577781943)) (node (node (lf 837756402579759250) (lf 138551887888456) (lf 837756402579759250) (lf 837756402579759250)) (lf 1107989974220161174) (lf 68725987057755) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (lf 123708011454621) (lf 35738221944865) (lf 15504023721)) (node (node (lf 918828892453732493) (lf 3424627) (lf 918828892453732493) (lf 918828892453732493)) (lf 1417261) (lf 14631420108) (lf 16175177937)) (node (node (lf 47832446984211) (lf 126454307012636) (lf 47832446984211) (lf 47832446984211)) (lf 106114751733905) (lf 8855378520966094717072) (lf 68726792364093)) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311931) (lf 1008927827197264028) (lf 3178773))) (node (node (node (lf 9597689991) (lf 3359063) (lf 9597689991) (lf 9597689991)) (lf 99517413531813) (lf 1153027620231151776) (lf 16711753897)) (node (node (lf 44532435656713) (lf 3473789) (lf 44532435656713) (lf 44532435656713)) (lf 15906218125) (lf 14832738445) (lf 2056437)) (node (node (lf 100615985488019) (lf 1376296) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 118211661586583) (lf 9445872513899808129212)) (node (lf 88521357615255) (lf 106115557187765) (lf 105784551419033653416149022) (lf 3490079))) (node (node (node (lf 13745036271621) (lf 3490145) (lf 13745036271621) (lf 13745036271621)) (lf 56627600613383) (lf 56630687899719) (lf 139104396091621)) (node (node (lf 10403111059) (lf 1179664) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 14966972615) (lf 8121131109)) (node (node (lf 720660063086346376) (lf 138550679928886) (lf 720660063086346376) (lf 720660063086346376)) (lf 1098981675319574692) (lf 6510157849) (lf 141304224686273)) (node (lf 18144022437905) (lf 7084401006900703232156) (lf 141302345490641) (lf 3195179)))) (node (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (lf 123705863954589) (lf 106115691405495) (lf 15906676901)) (node (node (lf 110511187435657) (lf 3211631) (lf 110511187435657) (lf 110511187435657)) (lf 1333091880732491784) (lf 4899512329) (lf 132507191861423)) (node (node (lf 702645114753925252) (lf 131951596797976) (lf 702645114753925252) (lf 702645114753925252)) (lf 62126769446929) (lf 132505178595529) (lf 140754200477940)) (node (node (lf 981886983952621714) (lf 1884262) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 53332555702301) (lf 3449251))) (node (node (node (lf 7231862348606289805445) (lf 3227975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123708011454609) (lf 11806208975238779502624) (lf 16711999689)) (node (node (lf 9961593105863934074886) (lf 3408249) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094009381) (lf 7315529805) (lf 9445818464107209818288)) (node (node (lf 47832446984199) (lf 100066161770526) (lf 47832446984199) (lf 47832446984199)) (lf 8855301943827497320616) (lf 5839151123) (lf 14020088513050138345532)) (node (node (lf 8117288054694580748428) (lf 131956831289446) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 35738221977645) (lf 1826911) (lf 3293463))) (node (node (node (lf 10134610055) (lf 3178841) (lf 10134610055) (lf 10134610055)) (lf 99517413499013) (lf 1613893) (lf 1941613)) (node (node (lf 82209907429036952849055752) (lf 3408255) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228259887) (lf 5436465223) (lf 2056439)) (node (node (lf 118208171532423) (lf 131952670539816) (lf 118208171532423) (lf 118208171532423)) (lf 33538661834789) (lf 999917328870719638) (lf 8255299647)) (node (lf 87421577519247) (lf 139100906021045) (lf 123710025162911) (lf 3195173))) (node (node (node (lf 40134926016521) (lf 3342691) (lf 40134926016521) (lf 40134926016521)) (lf 10847144907794660253702) (lf 12027664488512367419398) (lf 139104127590605)) (node (node (lf 1220629) (lf 126453501706256) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 14966972559) (lf 7852564533)) (node (node (lf 87971199107208) (lf 125357211287616) (lf 87971199107208) (lf 87971199107208)) (lf 1098981675319459988) (lf 1549304248285069336) (lf 141303956119745)) (node (lf 53328528793617) (lf 35738356244535) (lf 1153045214564941984) (lf 3326251)))) (node (node (node (node (lf 4630683653) (lf 3375425) (lf 4630683653) (lf 4630683653)) (lf 106113677910161) (lf 106115691307167) (lf 1612349146651181094)) (node (node (lf 1155085) (lf 3375473) (lf 1155085) (lf 1155085)) (lf 11879653513) (lf 14027399367) (lf 131407076245678)) (node (node (lf 1237015) (lf 92369446043676) (lf 1237015) (lf 1237015)) (lf 106114751783057) (lf 123709085556937) (lf 8389615675)) (node (node (lf 51129505521685) (lf 123159664394326) (lf 51129505521685) (lf 51129505521685)) (lf 12819341499) (lf 139103322218715) (lf 3522823))) (node (node (node (lf 4764803079) (lf 3162443) (lf 4764803079) (lf 4764803079)) (lf 29140078370853) (lf 106115691421857) (lf 16175112393)) (node (node (lf 96217938927759) (lf 3506553) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 6241755149) (lf 1007715)) (node (node (lf 100615582834835) (lf 117658348077086) (lf 100615582834835) (lf 100615582834835)) (lf 3691421747) (lf 14698569875) (lf 141304224768189)) (node (node (lf 1302559) (lf 138555109113976) (lf 1302559) (lf 1302559)) (lf 68723839311917) (lf 6510338127) (lf 3490073))) (node (node (node (lf 13355901063) (lf 3342681) (lf 13355901063) (lf 13355901063)) (lf 1026915284316102788) (lf 125907840344261) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 3539327) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7449468967) (lf 7449731143) (lf 2056403)) (node (node (lf 7895918115861830975622) (lf 109963377180726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363716799950764785700) (lf 9076798001593970114710) (lf 210014909087806)) (node (lf 8191075032088930599054) (lf 139101174472885) (lf 1008928926708908190) (lf 3227943))) (node (node (node (lf 92918464454791) (lf 3457381) (lf 92918464454791) (lf 92918464454791)) (lf 127005875314855) (lf 118210990497927) (lf 1135039063399170220)) (node (node (lf 15944596496389) (lf 85772107743256) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622121) (lf 62128917192783) (lf 16980549861)) (node (node (lf 50029859676187) (lf 138551351017536) (lf 50029859676187) (lf 50029859676187)) (lf 1396146124410372118) (lf 6376087635) (lf 1157563658807279808)) (node (lf 53328528777241) (lf 4362592311) (lf 6913040483) (lf 3391797))))) (node (node (node (node (node (lf 141838207991812) (lf 3359031) (lf 141838207991812) (lf 141838207991812)) (lf 53328528744465) (lf 4228341815) (lf 59930162274341)) (node (node (lf 84122371432581) (lf 3457383) (lf 84122371432581) (lf 84122371432581)) (lf 819750800968704134) (lf 1035945575865442438) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 105563317338136) (lf 86321931657363) (lf 86321931657363)) (lf 35737416605737) (lf 62127843418129) (lf 16712130775)) (node (node (lf 120407194837147) (lf 126457259802696) (lf 120407194837147) (lf 120407194837147)) (lf 135802505322663) (lf 14698569883) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3522881) (lf 13221568645) (lf 13221568645)) (lf 123705863938201) (lf 1581121) (lf 16175128805)) (node (node (lf 112710479126669) (lf 3539313) (lf 112710479126669) (lf 112710479126669)) (lf 1532077) (lf 1695949) (lf 1657386792662171696)) (node (node (lf 30238247673863) (lf 117658213859356) (lf 30238247673863) (lf 30238247673863)) (lf 106114751766673) (lf 132506252353737) (lf 16980598971)) (node (node (lf 103914654638235) (lf 131956428636256) (lf 103914654638235) (lf 103914654638235)) (lf 1548349) (lf 139103322218653) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3211601) (lf 4764917767) (lf 4764917767)) (lf 55528894341157) (lf 141300197630113) (lf 16712081609)) (node (node (lf 927837191354310790) (lf 3391869) (lf 927837191354310790) (lf 927837191354310790)) (lf 15906218149) (lf 14832738501) (lf 679987)) (node (node (lf 100615582834823) (lf 136350046027806) (lf 100615582834823) (lf 100615582834823)) (lf 12282405043) (lf 52232641470487) (lf 9445872513900345131228)) (node (lf 86441664369572614550798358) (lf 68723570745373) (lf 6376054863) (lf 3490077))) (node (node (node (lf 22541129293831) (lf 3342687) (lf 22541129293831) (lf 22541129293831)) (lf 56628003282983) (lf 125358017388676) (lf 13429734148748914294828)) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 14966989007) (lf 9224480056518695862450)) (node (node (lf 1677910037) (lf 126456051843126) (lf 1677910037) (lf 1677910037)) (lf 103915996995749) (lf 5839069209) (lf 141304224751841)) (node (lf 18144022470673) (lf 139100905971885) (lf 6510321697) (lf 3457321)))) (node (node (node (node (lf 9798992004) (lf 3506487) (lf 9798992004) (lf 9798992004)) (lf 88521357631641) (lf 4228309023) (lf 13134604253569890156580)) (node (node (lf 110511187370117) (lf 3309933) (lf 110511187370117) (lf 110511187370117)) (lf 1333091880732508196) (lf 40136939708425) (lf 7449927727)) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (lf 35737416572945) (lf 62128917192721) (lf 16577650871)) (node (node (lf 981871590655615122) (lf 1753174) (lf 981871590655615122) (lf 981871590655615122)) (lf 1107986125593821334) (lf 53332555816989) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3293509) (lf 11074183301) (lf 11074183301)) (lf 106113677861009) (lf 11806208975238779502624) (lf 16712081639)) (node (node (lf 918828892453707908) (lf 3539315) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288703013) (lf 1679437) (lf 132507057660081)) (node (node (lf 30238650327047) (lf 136349911810076) (lf 30238650327047) (lf 30238650327047)) (lf 132504104607913) (lf 8855446076609906966672) (lf 14020088513050675347548)) (node (node (lf 121506840682637) (lf 131956697071716) (lf 121506840682637) (lf 121506840682637)) (lf 33539064504349) (lf 1135030266232520860) (lf 3227925))) (node (node (node (lf 10134560903) (lf 3424599) (lf 10134560903) (lf 10134560903)) (lf 95119098552453) (lf 9445602264933595480224) (lf 1117024664420122792)) (node (node (lf 44533509398537) (lf 3539325) (lf 44533509398537) (lf 44533509398537)) (lf 8707709976289488437388) (lf 15906480269) (lf 2007267)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 12282388627) (lf 122609976533143) (lf 9335178535360133824700)) (node (lf 88521357582479) (lf 106115557187741) (lf 123710025195735) (lf 3522847))) (node (node (node (lf 22541666164741) (lf 3514795) (lf 22541666164741) (lf 22541666164741)) (lf 56628540203047) (lf 56629748359175) (lf 139104396091597)) (node (node (lf 12013723795) (lf 117657408552976) (lf 12013723795) (lf 12013723795)) (lf 11745419407) (lf 16040714439) (lf 8121131061)) (node (node (lf 720660063086346376) (lf 109964048269376) (lf 720660063086346376) (lf 720660063086346376)) (lf 1098981675319574676) (lf 8120967193) (lf 141304224555201)) (node (lf 35736342749209) (lf 9298023808194401632412) (lf 141302345490593) (lf 3244331)))) (node (node (node (node (lf 4630585349) (lf 3522875) (lf 4630585349) (lf 4630585349)) (lf 88521357598865) (lf 106115691405471) (lf 9003074083391570215076)) (node (node (lf 110512261243017) (lf 3244399) (lf 110512261243017) (lf 110512261243017)) (lf 11879653543) (lf 5436416009) (lf 131407143362735)) (node (node (lf 810733705035423890) (lf 136349643374616) (lf 810733705035423890) (lf 810733705035423890)) (lf 91882494582086001678942224) (lf 114912858284177) (lf 2056315)) (node (node (lf 1286173) (lf 1966192) (lf 1286173) (lf 1286173)) (lf 4228358203) (lf 68725987057693) (lf 3514795))) (node (node (node (lf 1105927) (lf 3293511) (lf 1105927) (lf 1105927)) (lf 7084274890716363292816) (lf 1441187619047604256) (lf 16711999657)) (node (node (lf 9961593105864873598982) (lf 3424633) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7315234853) (lf 6241755205) (lf 1007733)) (node (node (lf 84023517438318590189256710) (lf 105563719991326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855234388183685070992) (lf 6107586579) (lf 114852565098911132447113276)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738221977629) (lf 6510338139) (lf 3326231))) (node (node (node (lf 11208351879) (lf 3211609) (lf 11208351879) (lf 11208351879)) (lf 125906229502117) (lf 55530505183301) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 3441023) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449485359) (lf 6376005711) (lf 2023635)) (node (node (lf 118209782210711) (lf 1474612) (lf 118209782210711) (lf 118209782210711)) (lf 33538661834773) (lf 1108007568553951382) (lf 8255168575)) (node (lf 122606218076311) (lf 139100906021021) (lf 123710025097375) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (lf 10847144912193109417990) (lf 12027736550504854511622) (lf 139104127393965)) (node (node (lf 15944596496403) (lf 131951059927056) (lf 15944596496403) (lf 15944596496403)) (lf 16040452239) (lf 16040714383) (lf 16980582645)) (node (node (lf 87971199090824) (lf 126456722931776) (lf 87971199090824) (lf 87971199090824)) (lf 1499191) (lf 12691900407449786056728) (lf 141303419248833)) (node (lf 53330676293663) (lf 4362592315) (lf 9445746397716005126304) (lf 3457327)))) (node (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (lf 123705863954577) (lf 105015911309471) (lf 1612345298024710182)) (node (node (lf 15944059559941) (lf 3408241) (lf 15944059559941) (lf 15944059559941)) (lf 792726454291169416) (lf 13490512009) (lf 1974385)) (node (node (lf 17044108140563) (lf 100066027552796) (lf 17044108140563) (lf 17044108140563)) (lf 132504104607919) (lf 132505178579145) (lf 1007707)) (node (node (lf 51131384602653) (lf 125358687682646) (lf 51131384602653) (lf 51131384602653)) (lf 12685107379) (lf 123709890977949) (lf 3178761))) (node (node (node (lf 1543626759) (lf 3195211) (lf 1543626759) (lf 1543626759)) (lf 55528357437477) (lf 106115691323553) (lf 16175112361)) (node (node (lf 113810124972175) (lf 3539321) (lf 113810124972175) (lf 113810124972175)) (lf 11879686285) (lf 14027432133) (lf 1007699)) (node (node (lf 118207768879251) (lf 123155906297886) (lf 118207768879251) (lf 118207768879251)) (lf 3959857203) (lf 1761367) (lf 139105067180221)) (node (lf 52229017165851) (lf 68723839311901) (lf 53332689936415) (lf 3522841))) (node (node (node (lf 13356032135) (lf 3178845) (lf 13356032135) (lf 13356032135)) (lf 1026919682362613892) (lf 112713432342661) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 83572547584016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243471) (lf 7449862223) (lf 2056371)) (node (node (lf 7896026205551422750854) (lf 1490998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363716799950764785684) (lf 6510272585) (lf 210014908956734)) (node (lf 8191210140627843104918) (lf 106115557073053) (lf 1004422578034032798) (lf 3309863))) (node (node (node (lf 110510650499207) (lf 3539301) (lf 110510650499207) (lf 110510650499207)) (lf 127004935774343) (lf 127008023109831) (lf 1135037413527748780)) (node (node (lf 29139004497941) (lf 86871619387416) (lf 29139004497941) (lf 29139004497941)) (lf 26941189333009) (lf 53331750395977) (lf 16980549813)) (node (node (lf 32437539397651) (lf 1638472) (lf 32437539397651) (lf 32437539397651)) (lf 1396149973036613654) (lf 14967087323) (lf 3162371)) (node (lf 35736342732817) (lf 35738356146207) (lf 194620404039779) (lf 3424565))))) (node (node (node (node (node (lf 1106053) (lf 3408183) (lf 1106053) (lf 1106053)) (lf 53330676293657) (lf 4228341791) (lf 13134604257418382426180)) (node (node (lf 92918464454789) (lf 3506535) (lf 92918464454789) (lf 92918464454789)) (lf 1035923583082487942) (lf 1646665) (lf 7584211023)) (node (node (lf 99516071190675) (lf 109961363914776) (lf 99516071190675) (lf 99516071190675)) (lf 26941055115281) (lf 62128917192777) (lf 16712130743)) (node (node (lf 102814874558611) (lf 131954818023496) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (lf 106113677893777) (lf 35738356260913) (lf 16711999717)) (node (node (lf 112711552868493) (lf 3359091) (lf 112711552868493) (lf 112711552868493)) (lf 1532079) (lf 1794253) (lf 1657386792661942320)) (node (node (lf 47832447000599) (lf 123155772080156) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607917) (lf 123709085524113) (lf 138555311210682)) (node (node (lf 86322065875085) (lf 136354475212896) (lf 86322065875085) (lf 86322065875085)) (lf 35738222026805) (lf 139103053652125) (lf 3457297))) (node (node (node (lf 4765048839) (lf 3293521) (lf 4765048839) (lf 4765048839)) (lf 55528894275589) (lf 869299194305052832) (lf 16712081577)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 12684992653) (lf 15906480325) (lf 13651140117477859147826)) (node (node (lf 118207768879239) (lf 138549069316126) (lf 118207768879239) (lf 118207768879239)) (lf 12550840499) (lf 52232641372183) (lf 9445872513900345131196)) (node (lf 86441664369572614550798350) (lf 95509714830349899919622172) (lf 6376054815) (lf 3359007))) (node (node (node (lf 22541666164743) (lf 3375457) (lf 22541666164743) (lf 22541666164743)) (lf 30239321546759) (lf 1630279) (lf 13429788193594314162220)) (node (node (lf 10403094675) (lf 105562780467216) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 16040730831) (lf 2007157)) (node (node (lf 10330320810210796666888) (lf 131953610063926) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996881045) (lf 8120885273) (lf 141304224751809)) (node (lf 35736342749213) (lf 139100905971869) (lf 12986944728738600452128) (lf 3522857)))) (node (node (node (node (lf 1089541) (lf 3522871) (lf 1089541) (lf 1089541)) (lf 88521357631633) (lf 4228243487) (lf 13134604257418382180388)) (node (node (lf 110512261111941) (lf 3342701) (lf 110512261111941) (lf 110512261111941)) (lf 1333088032240467976) (lf 5436416071) (lf 13503521126143398363182)) (node (node (lf 99516071190661) (lf 125354526933016) (lf 99516071190661) (lf 99516071190661)) (lf 62126769446953) (lf 101553310987325458780586000) (lf 2039929)) (node (node (lf 981886983952629915) (lf 1835104) (lf 981886983952629915) (lf 981886983952629915)) (lf 1107989974220062870) (lf 68725718605853) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3342661) (lf 13221666949) (lf 13221666949)) (lf 123705863905425) (lf 1441187619047702576) (lf 16175128777)) (node (node (lf 25840603766799) (lf 3252619) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 5436448837) (lf 17248952529)) (node (node (lf 47830836371463) (lf 138548935098396) (lf 47830836371463) (lf 47830836371463)) (lf 132504104607889) (lf 1728595) (lf 14020088513050675347516)) (node (node (lf 121506572181645) (lf 136354743648356) (lf 121506572181645) (lf 121506572181645)) (lf 68723570860085) (lf 1135028616763637916) (lf 3211543))) (node (node (node (lf 11208302727) (lf 3473751) (lf 11208302727) (lf 11208302727)) (lf 99517145063557) (lf 1153027620231053472) (lf 1080990369708572840)) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1433647) (lf 8707854109071898083468) (lf 2007251)) (node (node (lf 118209782145171) (lf 125355600674856) (lf 118209782145171) (lf 118209782145171)) (lf 12550824083) (lf 135804653068439) (lf 9445872510601273245884)) (node (lf 122606352326807) (lf 139101174472891) (lf 123710025195679) (lf 3293473))) (node (node (node (lf 40134925950981) (lf 3228003) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137479) (lf 56630687948871) (lf 139104396091565)) (node (node (lf 14161240211) (lf 123154966773776) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 13893165199) (lf 8389566565)) (node (node (lf 87971199107220) (lf 1572928) (lf 87971199107220) (lf 87971199107220)) (lf 1098977826827436180) (lf 8120770585) (lf 141303956250849)) (node (lf 53328528793625) (lf 9298010295745849426076) (lf 1153045214564942032) (lf 3260715)))) (node (node (node (node (lf 4630618117) (lf 3277117) (lf 4630618117) (lf 4630618117)) (lf 106113677910169) (lf 106115691372719) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11342766217) (lf 12101424440460528091144) (lf 131957436235982)) (node (node (lf 810733704834072708) (lf 138548666662936) (lf 810733704834072708) (lf 810733704834072708)) (lf 91882494649641645491191824) (lf 132506252353743) (lf 1024123)) (node (node (lf 51129237069845) (lf 2031736) (lf 51129237069845) (lf 51129237069845)) (lf 4094124083) (lf 68725718491165) (lf 3547567))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (lf 8265006124671624773776) (lf 1441187618913386528) (lf 15503794345)) (node (node (lf 87420906365063) (lf 3449251) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 7315497029) (lf 958563)) (node (node (lf 84023517546408279781031942) (lf 109961766567966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8855301943827497320592) (lf 14698602707) (lf 141304224768237)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723839311925) (lf 6510338135) (lf 3375385))) (node (node (node (lf 13355835527) (lf 3227993) (lf 13355835527) (lf 13355835527)) (lf 125906229436549) (lf 55530236715013) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 3473791) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243495) (lf 7449747535) (lf 2023603)) (node (node (lf 118209782145159) (lf 138550545711156) (lf 118209782145159) (lf 118209782145159)) (lf 33538661720085) (lf 1108003719927611542) (lf 7449862207)) (node (lf 122606218043535) (lf 106115557138605) (lf 122610245099679) (lf 3309861))) (node (node (node (lf 79791760533807327459983364) (lf 3391845) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 100617059377319) (lf 118211393167559) (lf 1135039063399366828)) (node (node (lf 29138736029715) (lf 136349106503696) (lf 29138736029715) (lf 29138736029715)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 16712114405)) (node (node (lf 1269787) (lf 131954281152576) (lf 1269787) (lf 1269787)) (lf 1396149973036711974) (lf 1794139) (lf 1157563659344281824)) (node (lf 18143888220177) (lf 35738356211759) (lf 1153045214564843680) (lf 3178801)))) (node (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (lf 123708011454623) (lf 105015642808479) (lf 1612349146650951718)) (node (node (lf 9887797121271134789636) (lf 3441009) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 385069) (lf 936859236700815496) (lf 62129856946225)) (node (node (lf 30238247673875) (lf 105563585773596) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849681) (lf 114912724066449) (lf 1007675)) (node (node (lf 85837127663781805736280084) (lf 131955757547606) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12685107355) (lf 139103053766813) (lf 3293453))) (node (node (node (lf 2617368583) (lf 3244363) (lf 2617368583) (lf 2617368583)) (lf 29139809902597) (lf 141300197744801) (lf 16711983305)) (node (node (lf 783713206245908614) (lf 3187075) (lf 783713206245908614) (lf 783713206245908614)) (lf 15906250925) (lf 14832771277) (lf 1007667)) (node (node (lf 87421443301511) (lf 125354929586206) (lf 87421443301511) (lf 87421443301511)) (lf 3557187603) (lf 6376054855) (lf 141304224653501)) (node (lf 52229017165847) (lf 33538661785629) (lf 6510338079) (lf 3162395))) (node (node (node (lf 7305658333200028598407) (lf 3211615) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1026919682631049348) (lf 125907571875973) (lf 62129722466349)) (node (node (lf 7674638256168252833928) (lf 85771570872336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 6375989263) (lf 1859795)) (node (node (lf 1253401) (lf 117659958689846) (lf 1253401) (lf 1253401)) (lf 11363716796102272647188) (lf 8120967255) (lf 210014103650366)) (node (lf 8191210140627843072142) (lf 139101174472877) (lf 1843297) (lf 3375401))) (node (node (node (lf 92919001325703) (lf 3359079) (lf 92919001325703) (lf 92919001325703)) (lf 100617059360903) (lf 118211393151111) (lf 1957999)) (node (node (lf 29138736029701) (lf 92369177608216) (lf 29138736029701) (lf 29138736029701)) (lf 62125695688745) (lf 62127843418185) (lf 16443547829)) (node (node (lf 10404369013426366930962) (lf 117661166649416) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 11437260579116744491030) (lf 14832853147) (lf 3187075)) (node (lf 53328528777233) (lf 4362592303) (lf 15504023779) (lf 3473717))))) (node (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (lf 53330676293649) (lf 34638307647519) (lf 13134604257418382426148)) (node (node (lf 110510650499205) (lf 3539303) (lf 110510650499205) (lf 110510650499205)) (lf 1384489) (lf 44535120453701) (lf 7584210991)) (node (node (lf 99516339626131) (lf 1245208) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 53331750363153) (lf 16577781975)) (node (node (lf 120407060603027) (lf 136352864600136) (lf 120407060603027) (lf 120407060603027)) (lf 1107989974220161190) (lf 1810525) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3178821) (lf 11074117765) (lf 11074117765)) (lf 123705863938193) (lf 35738356162593) (lf 15504023753)) (node (node (lf 918828891648401540) (lf 3391859) (lf 918828891648401540) (lf 918828891648401540)) (lf 12483674284) (lf 1794255) (lf 1657386792527724592)) (node (node (lf 30238650327059) (lf 125354795368476) (lf 30238650327059) (lf 30238650327059)) (lf 132503030833297) (lf 132506252353681) (lf 2072701)) (node (node (lf 103914386186389) (lf 138553498501216) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 1135030266232520908) (lf 3522833))) (node (node (node (lf 79187223900077411688054791) (lf 3342673) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 10773348923201055662084) (lf 1153027620231151792) (lf 16174882985)) (node (node (lf 44533509398541) (lf 3441021) (lf 44533509398541) (lf 44533509398541)) (lf 15906349229) (lf 15906611405) (lf 2023669)) (node (node (lf 118209782161559) (lf 109962437656616) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 12617996332616565440534) (lf 9445872513900345000124)) (node (lf 86441664369572614550765582) (lf 95509714816837451367415836) (lf 6375989279) (lf 3440927))) (node (node (node (lf 40134925950983) (lf 3408225) (lf 40134925950983) (lf 40134925950983)) (lf 56628540153895) (lf 56630151028807) (lf 13429788191944442740780)) (node (node (lf 12013707411) (lf 109960827043856) (lf 12013707411) (lf 12013707411)) (lf 16040468655) (lf 14027448463) (lf 8389599349)) (node (node (lf 88520954929301) (lf 136351656640566) (lf 88520954929301) (lf 88520954929301)) (lf 846776247694688404) (lf 8120967241) (lf 141304224686305)) (node (lf 53328528793629) (lf 139100905906333) (lf 123710025212065) (lf 3162411)))) (node (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (lf 106113677910173) (lf 96111964126363120197550110) (lf 15906676933)) (node (node (lf 92919001391241) (lf 3162479) (lf 92919001391241) (lf 92919001391241)) (lf 1333091880732508168) (lf 5436416069) (lf 132507192058063)) (node (node (lf 99516339626117) (lf 126454038577176) (lf 99516339626117) (lf 99516339626117)) (lf 62125695639569) (lf 123709085573321) (lf 25233924212)) (node (node (lf 981886983818403986) (lf 1867876) (lf 981886983818403986) (lf 981886983818403986)) (lf 9076653868811560468630) (lf 68725987057741) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (lf 123708011454617) (lf 1441187619047702560) (lf 16175128745)) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 6241787981) (lf 16174948529)) (node (node (lf 47832447049751) (lf 92369580261406) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 6107619411) (lf 14020088513050675216444)) (node (node (lf 6936696433977169445004) (lf 138553766936676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860061) (lf 1135030266232406172) (lf 3277079))) (node (node (node (lf 13355786375) (lf 3490135) (lf 13355786375) (lf 13355786375)) (lf 125906229469349) (lf 1153027620096835744) (lf 1117024664419893416)) (node (node (lf 82209907429036952849072136) (lf 3383707) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288719399) (lf 1695823) (lf 2007219)) (node (node (lf 100615985488007) (lf 126455112319016) (lf 100615985488007) (lf 100615985488007)) (lf 1482805) (lf 1108007568553951430) (lf 8255299679)) (node (lf 122608365609119) (lf 103916399665309) (lf 123710025162959) (lf 3178789))) (node (node (node (lf 22541666230281) (lf 3309923) (lf 22541666230281) (lf 22541666230281)) (lf 10846928735012546469894) (lf 56630687883271) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 125353990062096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226767) (lf 16040845519) (lf 8389566517)) (node (node (lf 84122707067016) (lf 123158187999296) (lf 84122707067016) (lf 84122707067016)) (lf 9002857884217955877012) (lf 1549304248956272712) (lf 141303956250817)) (node (lf 35736342749201) (lf 1564735) (lf 1013431976714698912) (lf 3309867)))) (node (node (node (node (lf 2483200005) (lf 3211583) (lf 2483200005) (lf 2483200005)) (lf 123705863954585) (lf 106115691372703) (lf 1612349146651181126)) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11342749833) (lf 13490512069) (lf 131957436039342)) (node (node (lf 810733705035423876) (lf 86871887822876) (lf 810733705035423876) (lf 810733705035423876)) (lf 106114751783081) (lf 123709085573265) (lf 8389615707)) (node (node (lf 51131384569883) (lf 2064508) (lf 51131384569883) (lf 51131384569883)) (lf 94905178124558541550665754) (lf 12839366271999406604316) (lf 3383707))) (node (node (node (lf 2617319431) (lf 3490121) (lf 2617319431) (lf 2617319431)) (lf 1351717) (lf 106115691421873) (lf 16712081637)) (node (node (lf 113809185431687) (lf 3473785) (lf 113809185431687) (lf 113809185431687)) (lf 11879686309) (lf 7315628109) (lf 958515)) (node (node (lf 87421443301523) (lf 1294366) (lf 87421443301523) (lf 87421443301523)) (lf 1466419) (lf 14430134419) (lf 141304224768221)) (node (node (lf 8117414157133615890572) (lf 136355548954736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738221912093) (lf 53332690001951) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3293529) (lf 11208417415) (lf 11208417415)) (lf 810742502202318980) (lf 1459208065542299652) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 3506559) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3154436111) (lf 6375989319) (lf 2056419)) (node (node (lf 6715326495144419672198) (lf 105565330604086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464594523139899412) (lf 1108007568553853078) (lf 210014909087838)) (node (lf 7010483411371519295630) (lf 106115557138589) (lf 122609976598687) (lf 3211559))) (node (node (node (lf 84122371432583) (lf 3424613) (lf 84122371432583) (lf 84122371432583)) (lf 100616656707719) (lf 127008023060679) (lf 1080994217999302828)) (node (node (lf 29139004465171) (lf 138548129792016) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 1712209) (lf 16712114357)) (node (node (lf 32437673631771) (lf 136352327729216) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973036711958) (lf 6376104027) (lf 1157563659344281792)) (node (lf 35736342732825) (lf 35738356211743) (lf 1153045214430625952) (lf 3375413)))) (node (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (lf 88521223381137) (lf 864796144299262110) (lf 15503777959)) (node (node (lf 86321394720901) (lf 3457393) (lf 86321394720901) (lf 86321394720901)) (lf 163831125229612) (lf 745549) (lf 62129856716849)) (node (node (lf 17044108140551) (lf 109961632350236) (lf 17044108140551) (lf 17044108140551)) (lf 106114751766697) (lf 132506252353741) (lf 8255135803)) (node (node (lf 85837127663781805736230924) (lf 125359358771296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819325083) (lf 139103322218701) (lf 3211535))) (node (node (node (lf 4764852231) (lf 3293515) (lf 4764852231) (lf 4764852231)) (lf 55528894308389) (lf 106115557105825) (lf 16711983273)) (node (node (lf 927828394321764486) (lf 3219847) (lf 927828394321764486) (lf 927828394321764486)) (lf 12684992677) (lf 15906513101) (lf 811091)) (node (node (lf 100615985504407) (lf 126454441230366) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 6376054807) (lf 139104664527037)) (node (lf 52229017165839) (lf 68723570810925) (lf 6376087639) (lf 3244315))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 125907840311429) (lf 68726792429645)) (node (node (lf 1543675923) (lf 86871082516496) (lf 1543675923) (lf 1543675923)) (lf 7449468943) (lf 7449731087) (lf 1859763)) (node (node (lf 18143619768341) (lf 123157516910646) (lf 18143619768341) (lf 18143619768341)) (lf 93091568025196665124454420) (lf 6510272537) (lf 1720442135247568958)) (node (lf 1318945) (lf 139101174472861) (lf 6510338141) (lf 3408169))) (node (node (node (lf 110511187370119) (lf 3408231) (lf 110511187370119) (lf 110511187370119)) (lf 127005875364007) (lf 127008023044231) (lf 7584211047)) (node (node (lf 29139004465157) (lf 98966247473176) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622097) (lf 62128917192781) (lf 1135043461982748852)) (node (node (lf 87421711769747) (lf 123158724870216) (lf 87421711769747) (lf 87421711769747)) (lf 100617327796375) (lf 14967070931) (lf 3195139)) (node (lf 53330676293661) (lf 4362592287) (lf 15436906723) (lf 3506485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x26ee0f283f7085d 0x26322b3c56712f5 0x26fe4c589bd8aba 0x1dc4e0c0830015) (w 0xe1436a838c9387 0xd9c3678370870b 0x43c12883e106cf 0x27161a18388871b)) (q (w 0x271e087824d06cd 0x102c4e4c7150eb5 0x273635d875a9397 0x273e03f808b0015) (w 0x226c43ac8c510e9 0x1d34364874893a3 0x1d261eb836a8d93 0x200a3a6c8cf1091))) (q (q (w 0x16f44e54849919e 0x275646288c293a7 0x9841ba49d790ce 0x1fac123829f0812) (w 0x1e043be87830f9e 0x1d624ecc0030ef6 0x2dc06b49db8cfe 0x6224eec4a90156)) (q (w 0xdda0d0c1a101ca 0x27863ad89df8d7a 0x1e443c988d31016 0x12a23c8c84b109e) (w 0xdda427c5d30b9a 0x279609789e38672 0x23044f3c8cf1199 0x27ae397875b13d3)))) (q (q (q (w 0x2a4f6c7150b8a 0x155a4f7c137027a 0x11d42a8c5510da6 0x275444d45578b9e) (w 0x27ce350872b13e3 0x1d724fac0fb06b5 0x263a4fbc797119a 0x27e64c989970cd2)) (q (w 0x26e637b86fb1371 0x27ee3b2876312dd 0x27ec4d3877112f1 0x27ee3688742934f) (w 0xa9a4fec21702e1 0x5c2209c4130832 0x17e430b4419842a 0x233446788ae93ff))) (q (q (w 0x10ac4fb88189403 0x250c10e897693ef 0x231440d4a03934a 0x281e45f883a940b) (w 0x282611782151275 0x148c2f64a0b82e2 0x1e5c45286c4941b 0x1e5c466875a914b)) (q (w 0x22d43fd4a0f9032 0x282e505896e8ff7 0x282c11782171265 0x22844264a0b82e2) (w 0x21243fb4a119106 0x21a643588689427 0x179250aca050ff1 0xe2250bc8d710d2))))) (q (q (q (q (w 0x11dc2aa4a198e16 0x287638a87569437 0x1c4250fc00f06b9 0x17442a94a218de6) (w 0x289638a87589447 0x1d6a513c4790aa1 0x28ae38a8a2987f2 0x2062516c27b00b9)) (q (w 0x20642194a2f919e 0x28ce46687971463 0x88448b4a358eb2 0x28e646788c0946f) (w 0xdaa51dc8491031 0x1eb40994a3d8daa 0x28fe18f82a68f5b 0xb5e16d82d706e9))) (q (q (w 0x113a16dc3f90865 0x200c1ba4a418656 0x291629185f69487 0xd5a523c33906b9) (w 0x22621abc3610d6e 0x292643e8361919e 0x255637b86f312a9 0x1b22525c6bd0eb1)) (q (w 0x1e243d84a4d8cd2 0x1e4e3c987c28f13 0x1b223d8c6f31329 0x1bec4a947c393f2) (w 0x294633f86a4949f 0x12843f78861107d 0x1c0c3884a53853e 0x295e382871094ab)))) (q (q (q (w 0x111a52cc34706d5 0x11e40054a5b8656 0x297e1ec874694bb 0x1e343f84a618df6) (w 0x8840b847f1853e 0x1552531c92112da 0x23144584a658d9a 0x9dc1c24a678ff2)) (q (w 0x29ae360860a94d3 0x254a536c723054d 0x29c64908a6f8216 0x1eca539c67f0eb9) (w 0xadc15347b38f1a 0x29de46287f894eb 0x169453cc66b0d91 0x29f623c855494f7))) (q (q (w 0xe1253fc3e506d5 0x28bc4664a8184ea 0x2a0e519875c945f 0x25b2542ca150869) (w 0x1552543c98d045e 0x8844b74a898dc2 0x17ac3a34a8b8446 0x88c105893a951b)) (q (w 0x2a4632886c8951f 0x2074549c8b51165 0x10cc54bc70f152b 0x2a6e2e885509533) (w 0x21cc54ec8cf10f9 0x2a8638d875a953f 0x2a8e36986e10715 0x186a552c6bd0eb5)))))) (q (q (q (q (q (w 0x1c842c24a9f953e 0x2aa607281d6954f 0xa7a555c59f0bd9 0xd8446647ef8fde) (w 0x1d74556c6a506c3 0x1d62558c67f155f 0x13ac34c4ab386c2 0x2ade3678742956b)) (q (w 0x61e29c81870b09 0x5ca29cca3313b5 0x2a55cc2210216 0x2af60a28abb8276) (w 0x2afe55e89ef1271 0xe2a560c9ef126d 0x1bec53f4ac38e16 0x4e40054a7f8686))) (q (q (w 0xf7c2274ac58286 0x28ec2174ac78442 0x1fee3fd88c69477 0x1cba564c8b5118d) (w 0xd5a565c3570ff6 0x2a1611f830d150a 0x206c566c3f9085d 0xce41ad87f90f1e)) (q (w 0x2b462c9872e959f 0x1cba569c09102d5 0x7f42f24ad58e2a 0x2b66048817095af) (w 0x1cb256dc7150e59 0x21244604add93d2 0x1e5c46689d295bf 0x10bc2f1872e919b)))) (q (q (q (w 0x200c46788191182 0xed438a83f906ea 0x2b7c1ba45e38dde 0x2b7e38a83f90e5e) (w 0xdd24f5c71513d5 0x1e5c4018ae187f2 0x2b96081800a95c7 0x28ec1ba4ae78212)) (q (w 0x28144614ae987f2 0x1f7a575c42f140b 0x5ba576c7f9118a 0x4240b94aef81e2) (w 0x1f8445a881c95e3 0x2bd61ff893695e7 0x2b8e16d8ae31031 0x224257bc1f311f5))) (q (q (w 0x1a3457cc4a1140e 0x212e45a884a95f7 0x2bf60f983ff0865 0x201e46988b5100d) (w 0x236a57fc75b06ea 0x22b43c04b0180e2 0xa9a581c0030fd6 0x22d43f04b0587c6)) (q (w 0xa2c583c89d0fc3 0x2c161e88b049613 0x181a585c33906b1 0xd0c1b64b0d8d72) (w 0x290e3cb8a42961f 0x2c460c1859d0b09 0xdd2589c6c106e9 0xf9c1534b158672))))) (q (q (q (q (w 0x1e343c543d387a6 0x106c15f82a687cf 0xd0c4e2836d06d6 0x43c083800a8f17) (w 0x23e41a1836b0f1b 0xe8c1da83bb11fe 0x29660838a5891ff 0xa9a58bc23f0515)) (q (w 0x43c53f4b198692 0x2c7638a872a9637 0x2bfa58fc3f91629 0x2c8638a85bd0816) (w 0x112a591c4110891 0x194c4b2444b8746 0x2bac3974b2592c2 0x2c9e50a842e95d7))) (q (q (w 0x28143964b2986b6 0x2cb632d872c9657 0x1cb241bc86b106d 0x1e543dd4b2f8d3a) (w 0x11341ed84128f77 0xa598c20f089e 0x111a3c0c7830f02 0x76a3c1c2e905c6)) (q (w 0x4641bd41818302 0x2cd625a872a9667 0x9fc59bcb190711 0x2cee1a183689673) (w 0x20323f2c7950fc9 0x2cfe1ba8b3d8f2a 0xa7a3cac7951001 0x94c59d4b039606)))) (q (q (q (w 0x1fae3f5829e9683 0xa9a41ec83d0941 0xf3c1534b438792 0x228444f43cf87c2) (w 0x2d161868b16913f 0xdaa5a3c02b06d5 0x1ce43714b49857e 0x1af45144b4b86d2)) (q (w 0x141428588e6969b 0x2d4604f81b6969f 0xa5a9c12106f5 0x1fda3bdc77d0ef6) (w 0x22843f1477d8e9a 0x1e3c4618ad48fc7 0x2d5e566881b16ab 0xe825acc1830951))) (q (q (w 0xce41bc4b5b8692 0x2d7e2de893696bb 0xa324f6c40b13d9 0x200c1bc4b61847e) (w 0x28ec58a47978f2e 0x2d8e05080d89477 0x230c1ad86bd0e5d 0x1ef23c7c78f0ff2)) (q (w 0xcdc1c447bd917a 0x230e19380d88ff3 0x1cc25b2c17f01dd 0x233c3ee47318e2a) (w 0x5c2401c80316cf 0x4641bc4b698426 0x39607281d896d7 0x2c525b6c3391641))))))) (q (q (q (q (q (q (w 0x2c9c1ac4b6f87ee 0x2dc6329872a964f 0x2dce32d83bf0e59 0x21762508a0710b9) (w 0x5ca503c2eb0181 0xc2c21a4b758126 0x2d0e1ea8b4296ef 0x1a8a5bcc2bf07d5)) (q (w 0x2d625bdc75706c2 0x213c0ee81db09da 0x2dfe2e885ee96fb 0xa2a5c0c4e10bdd) (w 0x7dc21a4b838fca 0xffc3ad4b858776 0x4fc1c44b878b8a 0x2e2e36086069713))) (q (q (w 0x200443b8b8d86ba 0x232c4638825116a 0x2e3e17580c29003 0x1a8a5c8c073051d) (w 0xc645a14ab39566 0xda25c9c44d0892 0x1b4436a87450c22 0x442308c6f70e22)) (q (w 0xadc1b44b9581c6 0x2e5e15e87450db6 0x294a5ccc67f0ead 0x1d5a0bcc17702f2) (w 0x22d44694aad955a 0x107c15183309737 0xa8c20f4b9d85ca 0x1dc452a4b9f8542)))) (q (q (q (w 0x21da5d1c6f71743 0xe641f54ba59592 0xfae015810f1676 0x2cea5d3c5cf0a9d) (w 0x153a5a3c343168e 0x15525d4c5350b96 0x1c2c0a68bab8a6e 0x2ebe0a6800a975b)) (q (w 0x2ec6039806f11cd 0xf2e1e583db054d 0x6bc0db859b0321 0x2ece114844f0576) (w 0x21f25dac67f0c39 0x18643968a399472 0x2ede37685f90ca6 0xa8c1a2825906d1))) (q (q (w 0x16402d838a9773 0x1a243458a529777 0x1a8c45a889c977b 0xba4142489d9102) (w 0x1b845518389177f 0x10242df8a529783 0x134c258865b0806 0x1a9435187590eae)) (q (w 0x233c45a889911a6 0x99c30e887d1102 0x18625e1c67f0e2a 0x5c244ec653113a) (w 0x2eec5df4bc5809a 0x51c2aa838b0712 0x1c5433f8bb6977f 0x17e433f889c978f))))) (q (q (q (q (w 0x5cc010836c913b 0x17144e54bc9821a 0xdf436185469797 0xdf2426c809109a) (w 0x234c404875f0d7a 0x220444188b51142 0x2f364e886a28ebf 0xf2a5e7c67f0c2d)) (q (w 0x2f46226844f082a 0xc6c15383cb1645 0x1a8a591cbd1064a 0x1ae430b4bd38cfe) (w 0x4bc2e2884c97ab 0x20341be484d8816 0x236430c88250d82 0x4bc2e28bcb0ebe))) (q (q (w 0x17340c7480d8816 0x167c28c85f697af 0x21de45a887697b3 0x22025edc6510e89) (w 0x1c545564b9b9736 0xd961b28612955b 0x112422783250825 0x220e450888297bb)) (q (w 0x17d25efc5d10be9 0x17da5f0c5150b9e 0x166c2f84be38b42 0x2d9c43e4be58b96) (w 0x151c3be835e90fb 0x1df6298833d01ee 0x25ec5b3c6431325 0xb8c0a1828497cf)))) (q (q (q (w 0x2bc25f4c3870712 0x2b40bc4beb8116 0x2fb6329872c815b 0x51c2aa861f0715) (w 0x21e6450887897df 0x2fc60b8801f02d9 0xdb41b5839916f1 0x2fce085836696f3)) (q (w 0x104c5fac2e30899 0x104a5fbc3d51686 0x2fe6224844f0646 0x104c18c80b905e9) (w 0x2fe41ea8b4317ee 0x2fee36d836a97ef 0x104420a8325054d 0xe1a5fec449089e))) (q (q (w 0x2b244594bff84fe 0x1d1c2d181109167 0x10441534ac98ed6 0x300e228849c9803) (w 0x301600f802106cd 0x2642603c6e7132d 0x29d2604c9930cfe 0xdc41a28a7585ca)) (q (w 0x1a9a1b8c44f06d6 0xdb2605c72b13e2 0x17da365c6cb0dbe 0xf9c0014c0d897e) (w 0x303e38a8c0a87cf 0x30461d183ef0891 0xe1a609c31b1685 0xe2a60ac41517ea)))))) (q (q (q (q (q (w 0x10545a14c178502 0x203260cc44f089a 0x2e40ee480d8cfe 0x30761cc841e9837) (w 0x307e37e825506d9 0xe1a610c4f70be9 0xba41c542ed85da 0x27da611c343138a)) (q (w 0x308c15349f78cfe 0x1862612c6d10e46 0x1c245ff4c278bf2 0x30ae38489c49853) (w 0x30b64e28c231839 0x27da5a4cb4906d9 0xfbc1c249f7861a 0xc2c4794c2f84be))) (q (q (w 0x20944114c31861a 0x30ce46c84311047 0x10741c282eb03b9 0x30de1718384986b) (w 0x11a461cc5f90c35 0x30f615b83309877 0xdac611878b1859 0xc3c488478b8686)) (q (w 0x2ec27a4c3f91b6 0x310e3b88a569883 0xc3c4c94c458dee 0x14c0694c4791d2) (w 0x104c2264c49809a 0x140884c4b843a 0x15c1c34c4d8012 0x31465cd875c989f)))) (q (q (q (w 0x17c2440c8b51101 0xf341534c538b62 0xa941f64c5587ba 0x30dc2264c578542) (w 0x19f43104c37882a 0x2394187897498b3 0x1c546198b8698b7 0x20943e54c3387fe)) (q (w 0x2b7656e89c88f97 0x24a262ec715170d 0x10ca62fc9b50776 0xffc5194c619046) (w 0x304c5fe4a3398ba 0xc942274c199832 0x1b5c3094c6387aa 0xdc422446d78e86))) (q (q (w 0xd1c0ad437187b2 0xb0412c415b8686 0x14c5c742c1804e 0x281e0298a06971f) (w 0x2712632c6f71675 0x1bdc5874c678e0a 0x1d260858748961f 0x2e22523c6eb148d)) (q (w 0x1be436b4b898e0a 0x2e5e1f18b968daf 0x2ce23e1c7270f85 0x1bc44004b398e12) (w 0x2df61088b7c9003 0x2f025fcc21917f1 0x1bec5a54bc18da6 0x2fbe3838bee9697))))) (q (q (q (q (w 0x2eca5fbc21917ed 0x1e1c0014bb38546 0x1dfe3bf80028f0f 0x11a001c7850005) (w 0x1f9c14f40478f32 0x1e663f4829e8f0b 0xb8214fc7ed053d 0x203c1cb42e18fe6)) (q (w 0x1fa640883968fcf 0x12821cbc813072d 0x20ec25047ed9072 0x203e41f84a08fe7) (w 0x17ea250c8410941 0x21c42fd481190da 0x17ee43785fa9027 0x1b1241cc8a70d89))) (q (q (w 0x22ac362483b9152 0x1f1646787c48d8b 0x1fa23f3c8cf0fcd 0x231441c47e9918a) (w 0x1e9645087a49073 0x20ea170c8a105c1 0x21ac3dc483b916a 0x1f2643587c88f73)) (q (w 0x11a3d3c8250f4d 0x20941cb4047904a 0x209645e888e872f 0x1fb23c2c8bd0f09) (w 0x22fc3e847ed917a 0x1dfe45f877e8fa3 0x1fca3ccc8bf0f31 0x22b43d547f3917e)))) (q (q (q (w 0x1f4e45687d28f57 0x20a23ecc8ad0fb1 0x22b44184829915a 0x20fe45688549063) (w 0xa408c8ad1021 0x225414f4003912a 0x1e76430879c853f 0x1f323d1c8610f45)) (q (w 0x218441547cd90c2 0x20ce43088329057 0x215a420c8611089 0x21843c3484590c2) (w 0x203e430880e8f0f 0x2e5a42ac6f7168d 0x2ce41c248578df6 0xf6e1ed8bb290c3))) (q (q (w 0x2772435c70b177d 0x8fc5c6486d800a 0x21c654b843490df 0xd62447c23f0c19) (w 0x2a6244ac23f14d6 0xed449648a187fe 0xcec58148a78766 0xd6c11e88a9867a)) (q (w 0x8412c48ab86ae 0x2252456c36d1692 0x22563788a7710ea 0x1e5443b8b8b06b1) (w 0x194c39688cb118e 0xdda45ac6ef047e 0x2fb245ec3f7025e 0x2cf41bb48bf8dda)))))))) (q (q (q (q (q (q (q (w 0x2f2c467c8d9118b 0x24b609783390816 0x277633b82c70e8d 0x1caa19ac2e50669) (w 0x27540e188bf032e 0x2f2c46c88d10f96 0x194c38a85c50816 0x1f2e20589e4832f)) (q (w 0x29ae3878a6706b5 0x2a542174b398672 0x2e2e1d98870968f 0xffc5a3cb470e1d) (w 0x2e5e2b0897a971b 0x2a625d9c6e9131d 0x2a5c4dd4a998622 0x2efe126836c9377))) (q (q (w 0x26ba4eec9dd0e85 0x17b24d7c6e70dd2 0x1bb40cb4bed8a2a 0x70c05681c6832f) (w 0x1a9a056c1c7015e 0x21e430340af960e 0x22d41ac86b90ffa 0x2c1e329823f0de2)) (q (w 0x112418c83231801 0x10542264c01889e 0x300462a831918d3 0x22d435e8b0698d7) (w 0xb9417780d2916b 0x31b60158368960f 0xa9c5dccbb9068a 0x113c224885705ca)))) (q (q (q (w 0xb040db4c6f86e2 0xb0c33b4c7186ce 0x1d143a38369098e 0x29b2639c6d10daa) (w 0x29b63648747057a 0x31d613182691605 0x31be1ec86fb18dd 0xdac01582c304b1)) (q (w 0x1b243a386db06d2 0xd145dc836a98ef 0xc8c18c82a69773 0x31ee08e878098f3) (w 0x17e433f82670c31 0x31fe2d98aa098fb 0x320627c84ff0941 0x1a82641c71b0ead))) (q (q (w 0x1b642aa4c858caa 0x32042d98c82990f 0x1c743f84c838d3e 0x31fc34f8c810eb2) (w 0x32261338c268d3f 0x322e205812113c1 0x2652646c30d0869 0x14d45884c8f8ad6)) (q (w 0x3ba588c7210baa 0x5fc1a385370296 0x2ee463c4c91820e 0x203c44586669927) (w 0x325e1a08376992b 0x105c1c44c99823a 0x1c2c1a181531937 0x327e02f8290993b))))) (q (q (q (q (w 0x2052650c7230e8d 0xf1e1e38815853e 0x1d6a651c2b704b1 0x32962a987130b62) (w 0x17e4653c2670c35 0x102c2de875c9953 0x175c2ea84a89957 0x32be0798786995b)) (q (w 0x26cc658c5f9179d 0xdd2659c46508ee 0x9941bc4cb58d7a 0x27c04380dc996f) (w 0x2d405080d29973 0x32f6202875a9977 0x24a263dc12318f5 0x1fc265fc91f08ee))) (q (q (w 0x1a7e641869f0806 0x289a641c12106ed 0x194c3024a2782a2 0x330e38a88be9983) (w 0x29f2662c997131e 0x175c2a84a7d82a2 0x332638c872e998f 0x332e37686531639)) (q (w 0x2a666c261051d 0x2eba667c14b02a2 0xb4c3ac4cd182aa 0x22243324cd385a2) (w 0x8144b648898fda 0xb3c65a8cd299ab 0x1e143fa4cd785a2 0x199218ac3150feb)))) (q (q (q (w 0xf9c4164cd9855e 0x337600c8cdb88ae 0x186a66fc34306d5 0xb441ba4ce18d82) (w 0x10e021861a99c7 0x339616982cf184d 0x337a673c879116d 0x10a674c6fb07b2)) (q (w 0x12b422b40438082 0x33b62fc860499d7 0x33be37d83d91675 0x33c625984b70c19) (w 0xf641b786db0e8d 0x1fc44464cf38df6 0x1c743ad4cd999b2 0x10ba67bc3f319eb))) (q (q (w 0x19b412c4cf987e6 0x33f600b828c99f7 0x33fe120806b0521 0x2712680c6fb132d) (w 0x54c1c74d038e16 0x11942d885509a0b 0x332684c1191a0f 0xfec21940cd8166)) (q (w 0x342e38e875887f7 0x3436407888b0cc5 0x33e244bc8970d19 0xc0c3f74cf98752) (w 0x2bcc1474d0f85f2 0x5542aa4d118866 0x10ba689c70b08f2 0x283c2174d159046)))))) (q (q (q (q (q (w 0x16942ce84a8941f 0x345e391874a8b3b 0x154268ccc511911 0xdda656cccf195a) (w 0x2d3642489e7169a 0xa3a68dc4331032 0x1ae43994d1d90fa 0x99c14647338c0e)) (q (w 0x1cac5d286049a3f 0x3486376865f095a 0x17e464484d90c35 0x11942a844d984ce) (w 0x12a2692c1191a47 0x1d12693c5110a36 0x215412c4d298e46 0x1d12695c6f71676))) (q (q (w 0xa9c5828d2d8cda 0x34ae5cf8d2a9a5f 0x221a616cc67185a 0xeec5754d31967a) (w 0x2cac2174aeb8b26 0x16e42d9880e9657 0x16e42d9883c9a67 0x182635a86089a6b)) (q (w 0x10aa521ca430fb9 0x279c3ac442b95e6 0x99c68e861a95e7 0x15a44bd4d1d8bf2) (w 0x2e4c1788b429a6f 0x86610c8bf917ee 0x2e4e192831b054d 0x1552112c225089d)))) (q (q (q (w 0x8644744bf788fe 0x11d42544bf9926e 0x34ee18e80d89a73 0x16f44c9830d1a35) (w 0x256c4b6840b0242 0x34f642483769a37 0x281421a4d3f9032 0x350e23b85509a83)) (q (w 0x351623a85d70a9d 0x34625a6c3f91699 0x264c4c883f90cfe 0x34662d8898f12da) (w 0x2a0a68dcd1b126d 0x34426a3c3ff0b7a 0x21540054d4984ce 0x27da39cc6e30e72))) (q (q (w 0x24dc4c885bd07fe 0x2c42a83a31326 0x190c3188bad12da 0xa1c3818c2d02aa) (w 0x5342a487389a97 0xa1c61681551a96 0x1de41a186310bfe 0x1c0c37b86430bba)) (q (w 0x2cec1f281108a93 0x1d2a39cc6f7161e 0xb0c25481110b4a 0x1ce412c82bf1692) (w 0x154436c85350bae 0x16c00480051a26 0x54c611838b050a 0x5741a187790a92))))) (q (q (q (q (w 0x18c432182870bba 0x34dc64787030dee 0xb0e636836a857f 0x10bc57083a3066e) (w 0x15261fc8823167a 0x1ce669b8b67191d 0x125c24c84cd0951 0x1cdc39087350582)) (q (w 0x52c3718b4b0aaa 0x351453e800b068e 0x125e2ee8779050e 0x11e40a88d190aa1) (w 0x17fc24b85370016 0x31f42a48886892f 0x256c24b899104ce 0x190c15f8d1b0c62))) (q (q (w 0x34dc64787030dee 0x1af457944978e72 0x99c2198ae31032 0x25844d483f90cfe) (w 0x18c439c830d092e 0x25b415f8d37191e 0x116c28e849c857f 0x99c44e4497810e)) (q (w 0x14e22a4c991132e 0xe8c5ed45398e2a 0x1c0c15f87108e6b 0x1a8a15fcc8f0dee) (w 0x227c3038c270512 0x235443a88810e6f 0x1d5c39cc8d111a6 0x5542a84ae38b7a)))) (q (q (q (w 0x14dc0054af388f2 0x1bb43298ae29697 0x24dc33f85f90e2a 0x1d944c88ae3932e) (w 0x1c0c3888c9d0c62 0x1dbc4c9898f0dee 0x256c38186f70e22 0x2d9e69b8c8f057e)) (q (w 0xbf4183869f0d41 0x23544cb85490ca6 0x31f454e88831132 0x264c4c789910cfe) (w 0x1dbc3b2863116ce 0x1c0c37b82bf0e22 0x1d6215fcc8f1a6e 0x324c22283ef0e72))) (q (q (w 0x17e438a86ed0ca6 0x251446f83d70cfe 0x24f448b8941127e 0x31e465c4549850e) (w 0x6bc0c185a70a3a 0xf5c087809f036e 0x1a7e53e800a8b4f 0xb0412c82b701a5)) (q (w 0x2c1b480b500f6 0x32442d3869f0dc2 0x23a449083d71772 0x80c0ef82870bba) (w 0x1d94318854903f2 0x80c66a87110ede 0xafc0ef81f903da 0x323c37b87031a6e))))))) (q (q (q (q (q (q (w 0x7e605181b683db 0x80e18e80b901b1 0x2a0a15fc41d17fd 0x7b44c5454987fe) (w 0xb0c67d836883db 0x169e36886d50e8a 0xfea34fc7650e21 0x339421943fb85fe)) (q (w 0x114c32f86048e73 0x1142384a7d8dda 0x31ec136837896cf 0x2f6e3f787eb0f0e) (w 0x134626a84d10c2d 0x2ffe06d801d01b1 0x16aa636c3b50e59 0x22e22d5c5af094a))) (q (q (w 0x143c2fa45af90d2 0x27ca65cc5d31927 0x30266ac67f0e2a 0xbbe0ed81d905de) (w 0x2dee33f871516f5 0x65a510c7631441 0x1440614197825e 0x6b405544f189e2)) (q (w 0x36c15d80250992 0x1c54559402581aa 0x4340b940ab8ca6 0x1bec1b841ad8116) (w 0x179c54642bb8ed6 0x2a363b3874286e3 0x25a559c7051441 0x5b40b881150012)))) (q (q (q (w 0x2e4c6344cfb97e2 0x34665fe83cd18aa 0x1a9260bc709182d 0x51c0b64d1b913e) (w 0x352e02784809a8b 0x35362a985550b9e 0x1d726a7c1411445 0x1340b74c5998b2)) (q (w 0x19443024d518716 0x35560a385529aa7 0x27aa6abc27d0709 0x34624f5c5930782) (w 0x20c0b94d198ed2 0x1a7a6adc1091ab3 0x1d84388469f8de6 0x2a8c2aa4d5d8de6))) (q (q (w 0x142c3534d5f828e 0x154c27484809ac3 0x358e38185370aaa 0x84c6b2c13d02e1) (w 0x119c30b4d6780ee 0x16f453944678d02 0x5140b84d6987fe 0x169c6394d6b80ee)) (q (w 0x2f2e4f38bca8b4f 0x35b60b6804b02e5 0xbc0b9844106cd 0x2d2412c4d6f8046) (w 0x1c241424d7186da 0x3040ee4d7385d6 0x2e2620e8b888183 0x35d605c82e301a5))))) (q (q (q (q (w 0x319a176c2f105d9 0x313e1a18705189e 0x253a6bbc0570509 0x1bb4660494f8c4a) (w 0x284430d4cc18bf2 0xd861b086a09423 0x29d26bcc67f1732 0xb8c1424d7b8822)) (q (w 0x2cea6bfc3851afb 0x2e6c3ac4d7b9af6 0x31ae1188c6a9b03 0x181a6c1c3e11681) (w 0x74c0d84d858bf2 0x148c2fa41cd839a 0x11241cf8a7483a7 0x21244574d87889e))) (q (q (w 0x362e1fc83769b13 0x17c26c6c3b51169 0x2245784d8f8ee2 0x2cbe59787589b23) (w 0xecc566c1ff1599 0x1c3c67386049b27 0x2e062e78b809b2b 0x2d563878b551161)) (q (w 0x17d4273c4e703b9 0x366628b85f49b2f 0x366e1ce83d7031d 0x5b26cec21502d9) (w 0x8540c54d9f8442 0x1c1c2aa418b8442 0x368e1ef86c89b43 0x286a6d2c09302dd)))) (q (q (q (w 0x361c1b34a1b8e0e 0x1ed419c8d3c9b0f 0x6dc00e816a9a7b 0x1f240e14da78212) (w 0x36ae3ca887a9b53 0x36b62a984e90aa9 0x2b4a6d7c22f02d9 0xce46414db18426)) (q (w 0x279659e89e49b67 0x10ba6dac8cb15a9 0xc2c2194db79a7e 0x36ee37b836a9b73) (w 0xbdc6dec3ef0899 0x30860ef8c209b7f 0x154a6d9c40b1b65 0x15426e0c54f00b2))) (q (q (w 0x7cc2194dc388fa 0x5442ac4dc587ee 0x372602b85549b8f 0x1a826e5c2230be1) (w 0x17c24e8c60513a2 0x16c42f64dcd8422 0x221c59e8ae09b9f 0xce4377835a9ba3)) (q (w 0x37561d9835a9ba7 0x37026ebc4130889 0x1b226ecc6d10db2 0x1acc3874ddb981a) (w 0x17c26eec3f913b6 0x10ba6efc76b045e 0x17445134de183ee 0x378e19c835a944f)))))) (q (q (q (q (q (w 0x17ba6f2c51f0bdd 0x7ac2174de78a32 0x37ae457870e9bd3 0x4141a3853701dd) (w 0x28044e54ded8276 0x19a63348d289bdf 0x173c694c1451b85 0x37c62e985ee9b87)) (q (w 0x297a553c5cb154d 0xfe42164a5f8ed6 0x37d6045849c9be7 0x2cb20dac0a30369) (w 0xce46c54b2d8772 0xc4428486a49bef 0x37ee29a8dc09bf3 0x1a926fec55f03d9))) (q (q (w 0x14dc50d4dff861a 0x380e04988ac9c03 0x1272702c3e51499 0x5142a8807f09c6) (w 0x382603f816a9c0f 0x6ca705c4810a9d 0xa3a706c2210216 0x7bc4504e0f84be)) (q (w 0x384e29a85529c23 0x50c70ac07f02e1 0x35460a18d509c2f 0x38663a586510d4d) (w 0xe3a526c7671499 0x15ec2ec4e1b8e16 0x387e37083889c3b 0xe2a710c3b31719)))) (q (q (q (w 0xb40b74e2384f2 0x13c6af4e258046 0x1762713c70b009a 0x16c42f74e29894a) (w 0xd0c37e836c9c57 0x38be04981709c5b 0x9ca701ce0302dd 0x93c71642738fb2)) (q (w 0x414086800a9c63 0x154c23f8b4a9c67 0x28b25a5c7070aa2 0x1a5a516c47f016a) (w 0xd141b442e785ce 0xc5c51f4e35849e 0x38de3848386947f 0x128271cc02d08c5))) (q (q (w 0x294a71dc4b70aee 0x9ba71ec4030812 0x38fe30b861b05b2 0x237a620c5131881) (w 0x2bda720c20703e6 0x1adc1bb4af7840a 0x391637b8a549c87 0xf7e1ef87690d91)) (q (w 0x345e15383d31a2d 0x2a9a072c0e301c9 0x63a553c5990a6a 0x14642544e47873e) (w 0x1d2a725c50f1c93 0x1b7436686d906ca 0x5c1f38e3a86cb 0xd64397835b0e5a))))) (q (q (q (q (w 0x14409f80be9c77 0xa6a028ca07070a 0xd6a05fc02b003e 0x391c0ec48a99152) (w 0x1c541e08ad09c9b 0x393e1df872e95a3 0x91a728c1470aa1 0x1e1c3e98131196e)) (q (w 0xa6a3e9c7ef0fd6 0x6a406b4e538572 0x194c30340d781b6 0x2fbe5f7886a8353) (w 0x39561dd81e5168d 0x395e3f188b70e1d 0x3ba72cc1e51719 0x7942174e5b8d9a))) (q (q (w 0x397e71381709cbb 0x1d12730c8491bd5 0x28b2731c59f0cee 0x314430c4a2d80f2) (w 0x3996403875898a3 0x2e62733c6d90aa5 0x16d43ab4e698b62 0x8546eb4e6b8e2a)) (q (w 0x1bf41e48e349baf 0x2a461d18a909c6b 0x221a736c5a30e8d 0x138c2fb4e6f8f2a) (w 0xaf615e86769ce3 0x39ce36686cf10d5 0x380273ac08902e5 0x149c5ef4e018276)))) (q (q (q (w 0x376e2cf8dda9cef 0x39e611685270be9 0x39ee17b83a3089d 0x1fda73ecb9b1731) (w 0x75427847978f2e 0x13c62618e3883ab 0x360a15fc709057d 0x1c0c5114d838dfa)) (q (w 0x19a637c86689447 0x297a71cc6f70585 0x5445164a5f8df6 0x38361eb8e0c945b) (w 0x357a447c6f1111d 0x246b14d5f8e16 0xfee0f783fa9ac7 0x31ca568c6ef15a1))) (q (q (w 0x7fc5754c738d8e 0x34862578d2095d7 0x31da2d3c6c70b4d 0x7cc6a34c778df6) (w 0x35be0168d6e9a8f 0x2e2a635c76b18d5 0x1bc44374b8b8dd6 0x34be37d8d2e90df)) (q (w 0x44e0898007022d 0x27aa08bc6eb1671 0x1c1461649eb8dde 0x2eae0718baa9673) (w 0x182a616c24919dd 0x39fe2fc823f0de2 0x381207cc0f9195d 0x2c044824caf8b46))))))))) (q (q (q (q (q (q (q (q (w 0x10c5814b019762 0xd64168839301be 0x2c541bc828b06ba 0xce459e87e50f2a) (w 0xab41ac4b0384ce 0x1f943ca8b030516 0xa2a581c2670672 0x99c67282dd1486)) (q (w 0x37c3c34a439912 0x182c1bc80190086 0x29dc43a884906ba 0xce437887df0fba) (w 0x2ec6133823f0bf2 0xce43ca8a1f1605 0x2c0e25a8456943f 0x182c30380130916))) (q (q (w 0x2ec41468a1f10f6 0x186c37887ef1056 0xce452185f904ce 0x14cc3624a43847e) (w 0x20a422b45338e3e 0x1c7e25a86c5907a 0x290c38f853319b5 0x181c24584b5055e)) (q (w 0x1bc450f887b0c16 0xa3401c828b09b2 0xe62fc82670c36 0xd72245c8131149) (w 0x17fc37144d9848a 0x1c7e26286c88a67 0x1bc41ae8dab0c15 0xe4c1ca8374943f)))) (q (q (q (w 0x2c4e58986189763 0x185a168c2d305a2 0x33962fc8cdb88d2 0x381633683e30d91) (w 0x3a0600480050229 0x3a0e61d8d3106f1 0x3a16094834106f1 0x5b26acc10d1ab1)) (q (w 0x22fa743c13b020a 0x7f448b4b0d961a 0x7c446e41fd91be 0x26120f8c1fd03ce) (w 0x178a0fec50b0a0e 0x39c42f845e38672 0x3a262d1874a9ce3 0x3a2e28f85a10be5))) (q (q (w 0x3a3616782d90d49 0x10b2747c87510dd 0x34fe1fc83391a7e 0xddc1ba80410265) (w 0x15c02d85509d23 0x12c02785509d27 0x2806500870e9d2b 0x52c5a54e979396)) (q (w 0x294a74cc0070ba2 0x182c30384b50cae 0x1c1c23b8ba89d37 0x1c6c2df87569d3b) (w 0x3a8610d81d89d3f 0x3a8e2df85c314a5 0x232c752c8230859 0x148428b84a89d4f))))) (q (q (q (q (w 0x37a61ff8de89d53 0x26a2755c7031ab9 0x1792756c6330c7e 0x114c3024eaf8b22) (w 0x1d844c94eb194a6 0x7cc5944eb3932e 0x16f43ad86b3154a 0x1c3c4ca4eb587fe)) (q (w 0x2a4c2de875b0d66 0x7cc1ff842f103a 0x71401d83e69d6f 0x3fc0ca80f70386) (w 0x3aee324897a9d73 0xa7c11c8ebd9292 0x71c0be82df0f82 0x3ec2b481630386))) (q (q (w 0x7cc2de83ff01ea 0x3aac31f89aa82c7 0x266c31b899c853f 0x3aba14fc949053e) (w 0x2c40be85710a0e 0x1e843df883d10b2 0x20f2283c78107ce 0x141427f8571107e)) (q (w 0x3ab44a7894c8f7f 0x37c07081c28f83 0x5f43de87a881c3 0x151c14f417d8202) (w 0x13fc1218239007e 0x27343f687850ef6 0x5c3ad871d18fe 0x71c26f82df01c2)))) (q (q (q (w 0x16f41ff875d03e6 0x90c11c87c0853f 0x123401e81790c36 0x1c342b8850709f6) (w 0x2c201ec4df05be 0x1e043d0883d0a02 0x214401e8547007e 0x5f40ca85e5053e)) (q (w 0x70c0e382df09be 0x1d3400b86b9139a 0x265c0f980e1153a 0x1d7463f87c502c6) (w 0x16f44e4875b0e3a 0x8e471f403d87fe 0xfe44987eb0d1a 0x1f3c058c28f048d))) (q (q (w 0xa7416982d90c0a 0x12c42808075007e 0x13546758c81107a 0x71201fc8270f36) (w 0x65441e81c789be 0x1f6c01f85e50b22 0x4b43c0878707ce 0x2a9445e855b0a82)) (q (w 0x1ae43598c7f0eba 0x1ea4080875b0e3a 0xffc2de81f301c2 0x71c250403f802e) (w 0x71e2c881951d72 0x222468886050f81 0x104346829d05a6 0x1fcc3c088910086)))))) (q (q (q (q (q (w 0x13ec2478493107a 0x71c2f284d50f7e 0x2144080803f0ae2 0x1c3435c86b30f52) (w 0x1d6c38e8163002e 0x3843ae89c918fe 0xfe1ff85bd03e6 0xa7416986050161)) (q (w 0x2c4021868c8163 0x12b42b888530fa2 0x1efc3f684b109f6 0x5f40ca85e509aa) (w 0x10401a803b038a 0xfc412877b025a 0x1c3435c86b3007a 0x7cc0708a9d002e))) (q (q (w 0x31fc3e2884902c6 0x16f43ad871d0eba 0x21d43f0886907fe 0x206440d881d1042) (w 0x3ad41ff81f3085e 0x2a940f98b271d6e 0xffc2de875b0d66 0xf6235861a8077)) (q (w 0xfe4cd823f1295 0xffc01d8d1511b1 0x19fc628403b83e6 0x1dec3cd40b18bf2) (w 0x91c3c387d481c3 0x1fac3ec826e825b 0x5f62828aae82c7 0x1d720e2c5050d49)))) (q (q (q (w 0xf9c25041c78b6a 0xde43608618848f 0x399458a426f953a 0xa7e135868b0812) (w 0x14dc385814d0aa5 0x1236261871e85bf 0x1d1436487210b51 0x130e11f835c8927)) (q (w 0x265226fc6db156d 0x3ec49044fb8ada 0x141e11785f68a03 0x3b60768583031d) (w 0x15c60a28e9502d5 0x1b8436981470711 0x1fb442d85968b07 0xd6c00b812c8e3f))) (q (q (w 0x134c350412d86b2 0x22bc4f386850eae 0xfa23a6c8b7113e 0x1a321f4c2a1054a) (w 0x43460f468d85a6 0x131c25f85ee8f37 0xb2616480a88f43 0x388a3decb971315)) (q (w 0x1c146ae47bf8e12 0x1f1611f82908f83 0x22ea3e7c47f1b8d 0x51c1c547d19706) (w 0xce473083768fab 0x1f6e1338b148fb3 0x276a410c26716a5 0x20fe4f388258e2a))))) (q (q (q (q (w 0x2ef2428c67f0155 0x21663ac89c90b82 0x1872444ce570521 0x196c52948919a46) (w 0x100c15a8a429127 0x29dc19c87db06b2 0x181c3ee8a9d1092 0x17e411f87df10ea)) (q (w 0xe1c6bb83888fbf 0x253e3ef828a917b 0xd624cec2310bed 0xce41488a4395da) (w 0xcca55bc6f1047e 0x20e25a9c6350c5a 0x46446245318a62 0xa0e02b82829073))) (q (q (w 0x2282462c0571789 0x1b9c5004b8383ca 0x51c0b84bc59392 0x348e0f588a09a2b) (w 0x2cf44f38aa506e9 0x10ca6aec8bb115e 0x154a6bbc3ff03d6 0x4fc4fe4dc79546)) (q (w 0xe12755c0931c47 0x15141bd4ead827e 0xac415a86069d5f 0xe941d887f09d6b) (w 0x3ae650a842c9d6f 0x253a75fc6cf070d 0x253e133823f0de2 0x3b0619d833d18e9)))) (q (q (q (w 0x2b82705cdc11c15 0x22ec59e826719c2 0x1eb2670c8af153a 0x1d23d6c3410efe) (w 0x814219407581c2 0x3b0e374870e81c3 0xda2762c1410aa1 0x2bfa763c6c70daa)) (q (w 0x357438786b70d66 0x3b2e03982909d93 0x33846ae8b3d1d5d 0x3abe13383f91176) (w 0x12026e4c05b1b91 0x1a0c5294ecd80b6 0x3b461aa84349d9f 0x3b4e58b887d184d))) (q (q (w 0x178a76ac2d514a5 0x37c09645e384ce 0xce43ed835b06ee 0x2c7c59688bf04da) (w 0x2cf438a86ef076a 0x23444ea88d90f2a 0x1cda76bc3f9104a 0x231c4648a9d10ee)) (q (w 0x32c239bc5f91182 0x20fc4394ed988d2 0x154402d8bc09db7 0x276a5e0cdc70aa6) (w 0x235445f86a3084a 0x2a7444189d51132 0x1c5433f865310fe 0x195c32a8a529dbb))))))) (q (q (q (q (q (q (w 0x5045f88b4a9dbf 0x1dc0b84ee1842e 0x8fc37883589dc7 0x35261fc8d489dcb) (w 0x22fa773c8071049 0x28bc2164ea79d4e 0x1542404ee9904a 0x17e411f81a89dd7)) (q (w 0x31ec3f541a98dde 0x3bbe19d83589ddb 0x3bc62dc86890ead 0xa42779c0fd08ad) (w 0x30e277ac23b0606 0x342a77bc26908de 0x1a143524ef987e6 0x14942f744d389a6))) (q (q (w 0x1fac13287809df7 0x3bfe186842c9dfb 0x3c0638b85770e55 0x3c0e38c83ad0e59) (w 0x294a782c6870fd5 0x1c545cc4f07855a 0x3c2e184842c9e13 0x1e643eb4f0d8772)) (q (w 0x1cac25786a09e1f 0x227c45889d50cb2 0x3c3c1384f11916e 0xff41f987ee84e3) (w 0x3c4e5ea89da9e1f 0x10b278ac3111141 0x168c6d14f178616 0x97c30e4da38ed6)))) (q (q (q (w 0x3c6e29386b09e33 0x186278ec30b1715 0x19fc5cc8f1f8d72 0x3c8e0ff8b8a9e43) (w 0x1862792c1310f01 0xd6216ac2d505ba 0x1e542168b150512 0x1eba16ec823167a)) (q (w 0xd6a793ce910006 0x1c3c45d879515de 0x3ca61fc87da95df 0x36e25b2c34b16c9) (w 0x8ec3f74f2b840e 0x80454c4f2d901e 0x1d9c1f28e6c9e5f 0x3cc6330872c9cdb))) (q (q (w 0x33a4677802b0221 0x3cd603782909e67 0x3cde1ec876b18ed 0x3ce63a587130ead) (w 0x1cb2657c767195d 0xfe43ac47198e32 0x8fc1d983569e77 0xf1640a83c49e7b)) (q (w 0x20561d8824306ad 0x2912798c3b91e61 0xa246134f3f8ece 0x42c1eb8c709e83) (w 0x3d0e0858a7e98e3 0x3d161ec876b089d 0x31c2139c2730fd5 0x30bc5394c718442))))) (q (q (q (q (w 0x10541534c2f9e42 0x3d261c48f478822 0xa4267ec00f19f9 0x1faa7a5c00f002e) (w 0x8bc7a242fb85f6 0x8e41d883569e9b 0x32f638e8cbc9e9f 0x1d727a8c2af0521)) (q (w 0x100c67a4f538d0e 0xce411c89d899eb 0x17ec45249d9847e 0x3d561118a448bf7) (w 0x3d5e18382fd0fd5 0x249a17dc30505f5 0x247a7acc99f0b46 0x3bba7adc97f0b46))) (q (q (w 0x168c48b4eef875a 0x168c7aa4f5d928a 0x3d7e10b89169eab 0x320425084b50d4d) (w 0x8e41de83569ec3 0x3d96133861c9ec7 0x17ee3a7867f0bf5 0x35ca3a7c2b30521)) (q (w 0x1d9c4b24d7380a6 0x4a464b4f6792be 0x30663b98c18992f 0xe141c48d7303b9) (w 0x35ce1a1813f082e 0x1d227b4c14f0709 0xc3435347498dfa 0x3d0c10589309ed7)))) (q (q (q (w 0x3dbe04889fc9edb 0x398a51bc215146d 0x28fc5368e350e46 0x3d14520831710ae) (w 0x28fa71ac6fb07b2 0x398e22784490822 0xf3462a8a3f18d1 0x1b1c51e4a3f9cc6)) (q (w 0x31a604f8030947b 0x3dc61d283b10fdd 0x2492305c5f90c15 0x2372547ca8f1ebe) (w 0x237a7afc20b0426 0x3d7e7af8917043e 0x29a27b9c6530c19 0x93c59d4a698286))) (q (q (w 0x106c1534f758dfa 0x1e3447c4f77883a 0x1274323852a9ef3 0x88c11688dc9ef7) (w 0x3dfe05c80d49efb 0x181a7c0c3111715 0x38d27c1c2370ca2 0x9dc7b44e358ed6)) (q (w 0xf645fd8a609ed3 0x53c0054bfb8df6 0x1a1c3ac4f858292 0x336c35c89da9f0f) (w 0x3e2620e8a8099b7 0x3c3c3ac869d0859 0x1c541da872d16e6 0x1d64346842c9f17)))))) (q (q (q (q (q (w 0x1d9c28a85f28d1b 0x2c8e3b98b228be7 0x6067bb8181054d 0x1a8a7c6ccd30859) (w 0xc5c1e54f8f8d0e 0x5ca731ce6317a2 0x85c0b64f91852e 0x116c24e4f93827e)) (q (w 0x3d243c54f958a32 0x3b1a7cbc3431692 0x1872729c2491ca6 0x187633f88251736) (w 0x38c00281430221 0x3e6e00687869f33 0x3a8a4f8c9f1117d 0x2e6c6134f9d867e))) (q (q (w 0x3e8629084a89f3f 0x41c0bf8e5b06d5 0x149c2fb4e5b868e 0x1ac27d2c7671f47) (w 0x1e465d4fa78d22 0x2f5633f8bd49977 0x38d25f9c3e517e5 0x4dc0054fa9845e)) (q (w 0x1f409e89fc9f57 0x3ebe41f88c09f5b 0x3ec608583cf06cd 0x37e27d9c8231145) (w 0x334c7c74fb59132 0x3ede15586a29f1f 0x224a190c3211975 0x168425448938cb2)))) (q (q (q (w 0x3ecc2194cbb8b36 0x3a6e35c8e9a9f73 0x1a8a7ddc2d90eb1 0x373226ac6a709aa) (w 0x8a47314dcd8b46 0x3ef654e89fe9cc7 0x12a27dfc57b0b51 0x3e327e0c5990b3e)) (q (w 0x36046134f8d87fa 0x3f1611b8d849f87 0x1fba7e3cbbb0015 0x10741c74fc98f9a) (w 0x11bc23682469f97 0x3f3628586a4848f 0x3f3e10383110865 0x315217fc2ff1505))) (q (q (w 0xffc5394c15982a 0x19b47a384469fa3 0x2cf46fb4fd38656 0x3f5e20984489fab) (w 0x27627ecca9d0071 0xb9453649d9847a 0x256431e896094db 0x21cc3f28fd89fb7)) (q (w 0x17e411f860710f6 0x215c2094fd98672 0x169a7a2cf450892 0x22f22d3c76507b2) (w 0x22aa7eec3870f06 0x2a444374fdf9ec6 0x1844637486f86ae 0xf643b2822f1f52))))) (q (q (q (q (w 0x3f8610e8fd69523 0x1d6c34386851d35 0x21827f1ccbd0eba 0x3c82430cf470272) (w 0x279c7904fe591b2 0x4fc61b4f21953a 0x174c6cb4fe7842a 0x3fa63348b929b2f)) (q (w 0x2a927f5c66d054d 0x4fc6d84fed945e 0x3fc644d86a29fdf 0x30363a18c0d13b9) (w 0x5c25e6cbcd1b09 0x1e1c7b84ff3827e 0x2d144018b149feb 0x24c21fac3f504c2))) (q (q (w 0x201c5394ff787fe 0x12fc4ee4ff98fb6 0x3ff611185f69ff7 0x3f2a7fdcffb0e85) (w 0xc047b84fcb84fe 0x3b3e3408ece9fff 0x169428e80a30999 0xd622d2c67108b2)) (q (w 0x7dc54250018472 0x2d460848b50a007 0x3f2a7f6cfed1651 0x16040c84fcb8e12) (w 0x401644f8f6a8b03 0xa3a752c3ef1d49 0x3ae41ad406780ce 0xb22803c33907f2)))) (q (q (q (w 0x1c0c51042c98996 0x1e6e1a1879aa013 0x39b258ec6e71639 0x1d9c7aa4e6d8df6) (w 0x402e1168efa9eab 0x378a806c76d03a5 0xabc66c4de38dd6 0x35ee21b8d7a99b3)) (q (w 0x1c3a727c6ef1c9d 0x1bc426c500f8dce 0x371e3858dc689b3 0x3dca5b9c6ef16e5) (w 0x8a45914f738dda 0x31b63778c6c9647 0x3b825b8c6ed16e1 0x1da47e94ee18ba2))) (q (q (w 0x3a5e3758e969fa7 0xe2168c26b05a1 0x78c0564039847e 0x78e3778e3a815b) (w 0x38ee37d83e514b1 0x1f7a190c20d0641 0x8546b947df8de2 0x3f663788fd89ae7)) (q (w 0x28f27c5c6ef1f15 0x31da808c3e50216 0x314a63bc3e50b46 0x85c65c4c5383be) (w 0x23643608b3ea027 0x2cfe33f8a7318a2 0x1d1c36487231fd5 0x3fae2e28fd098a3)))))))) (q (q (q (q (q (q (q (w 0x405654e87e30071 0xaf63a282bd089d 0x60280bc2b50d45 0x186a60dcf771836) (w 0x207a80cc3751a62 0xd7280dc0d10f4a 0x13c424e501d847a 0x2b140b844f182e6)) (q (w 0x3fb67f6842ea03f 0x22046fb85411961 0x408646c88d3167a 0x14fc30b8d311bed) (w 0x19fc8108a730a7a 0x2ed229fc3f90bf2 0x5aa5dac46904ce 0x102c4f250218106))) (q (q (w 0x408e1178c6e93cb 0x276a812cedf0c09 0x17342f849db9e3e 0x143c6f850278b32) (w 0x23e47bc8a7e9be3 0x2c1465082a6a053 0x88c7404ca18df6 0x40b608c8df6a057)) (q (w 0x8fc53b887510dd 0x3a3e53b8e8e90df 0x18c44ca4ff19fe2 0x277639089dca05f) (w 0x241c2b1902f12f5 0x40c628b85eea05f 0x23a2819c56312b1 0x1fe281ac1f518d6)))) (q (q (q (w 0xa9a3fcc35b07de 0x3ffc219427f84fe 0x40de7878fff885e 0x60c0e88ea901a9) (w 0x174c05d81dc83a3 0x1124536844ea073 0x241c2b2902e94db 0x40ee17282a6a05f)) (q (w 0x1a8281ec3a31bd1 0xc24787503f89fa 0x410e2d18920a083 0x74604f821103a1) (w 0x41161d383b70fdd 0x410621790410869 0x3a7c2508655207d 0xeac1de87eea07f))) (q (q (w 0x410414e8f70a08f 0xffc7f65037a06e 0xe8c2148e189fdb 0x386619d835a8853) (w 0xec41ab82ab0869 0x130e37884c2a083 0x2652824c56312f5 0x8e43e9504b8aca)) (q (w 0x3b44148504d847e 0x413619c904c9da3 0x3b420c3c1870951 0x352768c8230fca) (w 0x402011c0290046 0x3c12014c77b0f52 0x13f435386a50cba 0x2c5232ec83d1eae))))) (q (q (q (q (w 0x3c8a3bdc40904c2 0xc4447047a9861a 0x2e7c19a4f05861a 0x3c8e05a80d4866b) (w 0x32da7abc76b14d9 0x150c2fd41318262 0x1c7468583770eb6 0x279c4ec87870806)) (q (w 0x12a22a1c3390262 0x1fc444b45fb8a3e 0x3dc07f8786912f 0x2bb65768356996f) (w 0x32dc823504f8522 0x411e73884a8996f 0xe8c1d98ddb2086 0x3ae675c8ee4a0a3))) (q (q (w 0x355a829c3391dc9 0x13626abcc550872 0xcf466e505581fe 0x3fc01c4cdd86ae) (w 0x29dc3f188830986 0x415e19c88051012 0x416636986e1070d 0x108615082a30841)) (q (w 0x416e33682b90d61 0x1f943ca8cfd0985 0x8fc7ec8d8510f6 0x3f6613383390de2) (w 0xce47ec87351dc9 0x30ec43e8b608e6b 0x1c4430885a690fb 0x114444745a787b2)))) (q (q (q (w 0x41762b0897e96c3 0x1ac282fcdab06ad 0x99c61d506189de 0x314662a8c50a0c7) (w 0x17b2832c0fb1bc5 0x220c42650678a1e 0x1ac2426c26720c6 0x158c4c150698d32)) (q (w 0x30c45808290a0d7 0x221c3ca8734a0db 0x41c61178d18a0df 0x4172650ce051941) (w 0xbe42194e058aba 0x1ba47a08d84a0bb 0x41761fe905ca0e7 0x41ca83ac31d054d))) (q (q (w 0x22c443a8bd30cfe 0x22dc44f88af153a 0x41de1408e36a0e7 0xf9a83cc2671e41) (w 0xa2c07b80ff04d2 0x128464a82391ec6 0x2f4c74f86a50962 0x22ec3ca87e50cfe)) (q (w 0x22dc44f88af13ce 0x225283dc6eb0e1e 0x337611f8ee519ba 0x41f6340846d13fd) (w 0x41fe0cd8199022d 0x1d72840c67f1d3d 0x4a47925083881a 0x421676f86a69e4b)))))) (q (q (q (q (q (w 0x95a843ceaf0e1d 0x3e48224257804e 0x134435c8b9881f3 0x2a7483d86a50b86) (w 0x22dc44f88af13ce 0x41ee33f86eb0e1e 0x2d3272ec3b31cb9 0x3bea5a6c5c5025e)) (q (w 0x279c66d4efb844e 0x3cd266dc67f153a 0x10445ad4f35861e 0x42261fe842c96b7) (w 0xa2845c67d155d 0x41bc831508d81be 0x156c4c3506f8da2 0x32dc772508f934a))) (q (q (w 0x1fd418950918986 0x7fc10388dc8627 0x10d450a8ee48feb 0x3f8a50ac1ff0766) (w 0x22cc3874aa19542 0x3f8e3798a549167 0x1d7270fce1f0aa5 0xe146e383ef0b62)) (q (w 0x353629b8d4ca127 0x363a84ac6cd0a9d 0x1bdc52b50978452 0x426e0a98388a133) (w 0x1792640cc810bc9 0x98477e45bb8b76 0x20f42c680289dfb 0x5dc3f440298f02)))) (q (q (q (w 0x1d6434e8c6ca13b 0x1fdc3ca89e71196 0x1bbc19c835b200e 0x41341ac50078e2a) (w 0x427e19c8b3d0f2a 0x17ba818c5d32061 0xe2a273c5d309ce 0x3a047bb83431ca6)) (q (w 0x264a2e9ca6904ee 0x10c41888e538c8a 0x42861d981fb1032 0x264c3198c090d49) (w 0x142c218881f113e 0x7fc32289930622 0x3ed2218c3b3131a 0x309c4b688e9153a))) (q (q (w 0x30244c784190426 0x18fc14a8bf11326 0x1924005897b0c8a 0xe24534825f0696) (w 0x18cc4c887051d5a 0xfbc2184a69827e 0x10644b689fd14d2 0x254c490821311d2)) (q (w 0x82c0b785d31c66 0xe2a218c13f1fe6 0x2c1a585d3852a 0x4fc218808900fa) (w 0x4e42e944318e0a 0x22403e800b0696 0x27a466245d38e0a 0xde2534c72718ba))))) (q (q (q (q (w 0x3d407e8efd18f6 0x9ac7e14ead8672 0x304c6254fc38812 0x2fd25eecc6317ba) (w 0x68c0c44bf585d2 0x304e0e480e9073a 0x3fea625c4fb130d 0x318e37985230c7a)) (q (w 0x129c63186a90a51 0x16643798743094a 0x158c4834c638e42 0x17b46318994a147) (w 0x318e2cc85f10436 0x241a852c565120d 0x429e4bd84fb89f6 0x85c63190a98e1a))) (q (q (w 0x1542855c5990be2 0x262c55381c90932 0x17c410b8c63214a 0x7262cc85ed2156) (w 0x6242a880090901 0x1202631c39d1826 0x1b1c70550ab9b82 0x1b22631cc630e8e)) (q (w 0x17c455381a30d52 0x111a705c5990bda 0x62436484110d56 0x37040748c1302ae) (w 0x2a9c63187071c26 0x17b439084a70a6a 0x16642f882290392 0x1be433b85270466)))) (q (q (q (w 0x6243a386c90546 0x1c1c70980e91826 0x1c8425284a718c6 0x7242cc85ed0be2) (w 0x14a2355caa70a6a 0x129c35582271c16 0x16642f685f1094a 0x1ec47108a4e8d57)) (q (w 0x384c60987470dca 0x1c1c49b892112da 0x1aac6ef822318c6 0x1c842538535154e) (w 0x7242cc85f103be 0x262a553c7bd0d57 0x382e4838c638aca 0x151a0d0c39d0341))) (q (q (w 0x1f2442588d7139a 0x4bc23481c30f8e 0x26440ba840b0b8a 0x1c14380858512b6) (w 0x25ec4ca8a210da6 0x1aac55389371316 0x16642f881df0e42 0x18f44ca41758392)) (q (w 0x1c842cc8ffb0387 0x401440f46ab8a46 0x19043e3c4351292 0x369418887c69097) (w 0x23a40ef823312da 0x262c16f895a8f8f 0x254c07d8565022e 0x1f1c5308ddf120e))))))) (q (q (q (q (q (q (w 0x68449081890d56 0x1614609839d0346 0x264c0e484f70be2 0x17b40ba85230a4a) (w 0x1d0c32887470746 0x212a0d0c7210b32 0x26548528a870622 0x68429a863d1316)) (q (w 0x1d0c7fd83a30ca2 0x77c2ee87210e8e 0x264c47484f70be2 0x17b40ba85230a4a) (w 0x3e0454341a18b32 0x384c490898b214a 0x77c2ee8c130346 0x1b1c4c988e90be2))) (q (q (w 0x1c843668585149e 0x14940d087b10a46 0x68e2cc85ed02ea 0x88c5438f811241) (w 0x23a42f881df0bba 0x1ec42918a4f1326 0x17b40ba85250342 0x384c4c5439d8b32)) (q (w 0x3a60c4856501d2 0x3a41148f1512d9 0x19dc151839d120e 0x1ec42c281a30d92) (w 0x1b1c36686e50df2 0x23a449b89930342 0x7240ba85230a4a 0x12942f885ed03be)))) (q (q (q (w 0x3c72074c5990e42 0x7ac46f417583f6 0x7a447241a18402 0x3a20d1c1a11266) (w 0xe763b581c98b96 0x262a355c6c71d7d 0x42944ca439d873a 0x1f1e559822f073a)) (q (w 0x1ec43b58a571329 0x137c3848c149097 0x1a943288c090d92 0x227c2fb84f70d4e) (w 0x31ac623870f116e 0x42944a490711326 0x212c4a986eb147e 0x166453087c7073a))) (q (q (w 0x31ba1cec76b0e42 0x429442547c7947e 0x94c7a384489097 0x2b224e6ccef07b2) (w 0xe1c1c286d101c6 0x111c7f483330f06 0xf643b582531e8e 0x33a4677802b0686)) (q (w 0xb7c7994aa798d6 0x31dc79b85e71316 0x1c9c6808aa70f8e 0x25ea3e3c84b0ed6) (w 0x241c4ca856d1436 0x3d241c582a1050a 0x295429b8aa7829a 0xd2c004876b0e16))))) (q (q (q (q (w 0x262a564c84b1316 0x1b1c36686f3154e 0x212c004834b1592 0x2b2623a854e954f) (w 0x1b244bd85e71f82 0x10e47a3866d0ada 0x264c12f8d190d56 0x8fc72b8f35051a)) (q (w 0x23a44a4898f00de 0x1ec4527898b120e 0x1dac36386cd0dca 0x2642609cc6b1096) (w 0x130c7608c158c5a 0x15b43db897b14ee 0x2c8c49080fb02ca 0x3cd41488993060a))) (q (q (w 0x31ac474806f1cae 0x395c14686f1047e 0x24dc00581e9001a 0x1bc08c815302aa) (w 0x1bc411f8c6b11d2 0x31de3788e5683d3 0x1b6c21c8d2d1e8d 0x97c68c838b070a)) (q (w 0x31dc79a828d1326 0x1bc11f899503d2 0x263c4a9870b14aa 0x262c48388e91292) (w 0x31ac3e3884b0ed6 0x95a0f4cc13154e 0x133436486d707ba 0x1dac28c84590ce2)))) (q (q (q (w 0x2a9e2e7906684af 0x95e3b582570952 0x5943dc88b90e1d 0x3ec81a85570232) (w 0x1bc12b90431f82 0x25241ce8c6b11d2 0x25ea12bc9530dd6 0x95e12b8c138ada)) (q (w 0x241c12b8a551329 0x212c3e3876b1316 0x33b20f4c1e90df2 0x1d14458865110ea) (w 0x264436c86cd0e1e 0x173c23a86350a9e 0x114424684a908c2 0x2654385839d0ed6))) (q (q (w 0x2a12bc98f2012 0x11d424e8af3011a 0x11862e782df0a1e 0x227c31a8bd31321) (w 0x111c38782f7116e 0x3f4c33989931e8e 0x12a47e086c90ca2 0xe7412b8c1308c2)) (q (w 0x26544a986eb0ed6 0x19c43644257a012 0x2a339c4a91f82 0x118422e8af305be) (w 0x95c33985cf1826 0x1dac8048995073a 0xe1c19b8a6a84af 0xe8c21c8c5504ea)))))) (q (q (q (q (q (w 0x254c37580fb04ae 0x28fc73189210e16 0x95e80489950ed6 0x30b4799814d1e91) (w 0x1c2c73182570686 0x212c0f4898b120e 0x3c7c3ac41e98ed6 0x10e62e78ac884af)) (q (w 0x9fe2fe827f0c41 0x324a230c40d1f0d 0x189c4c847c78b9e 0x264c623907b1097) (w 0x1f1c8388c6b1316 0x12a4821894912a6 0x2acc1ce8727132a 0x7a4117876b17b2))) (q (q (w 0x8bc3b589cd0c02 0x1f9464f4a6b83d2 0x1c3c27488bb09e2 0x1f1c25444f18bea) (w 0x143c11f84f09593 0x25244c78c471766 0x41c463589950952 0xe745ec89531566)) (q (w 0x8bc3b58a6b18de 0x8bc3b58a3f03d2 0x1dac5ec904703d2 0x13c60f4822f073a) (w 0x3f9c61b81470bb5 0x17dc2948ddb18aa 0xe743b585f11ce2 0x31ac83884f1045e)))) (q (q (q (w 0x2734811439d83d2 0x7a4117876b147e 0x29ae3de8994939b 0x13c45354c2d8a76) (w 0x51c67d4c379566 0x28fc63589cd186e 0x8bc278839d0b46 0xa0a0f4c76b03d2)) (q (w 0x1b74310428397ea 0x13c6383854f073b 0x138427282830c9e 0x12a45f085cf0bea) (w 0x7a43b5900919f6 0x16642d1859f045e 0x139627084a88507 0x290a327cd1b116d))) (q (q (w 0x8dc4ca82910dd6 0x263c37c86d714aa 0xce41d18c47156e 0x147c25f84bb00e2) (w 0x23a44a9895b1bb6 0x7a44bd84a91292 0x17c42e58e710a0e 0xa0c25dc76b045e)) (q (w 0x1dac7e085cf1b32 0x3e8425d4283845e 0x141c2f88e710b96 0xa0e117876b0506) (w 0x1dc05b847d00b9 0x19cc0058145118a 0x2de2e78d9880bb 0x1664086805d0665))))) (q (q (q (q (w 0x112453682bb05ca 0xf6474388571fd2 0xa0c37d8f4d2046 0x27ea02ec76b045e) (w 0x45c4ca42838d8e 0x7a44ad89530977 0xc5c22783a31c6a 0x3f8c078822f0ed6)) (q (w 0x2aea339c05d0ed6 0x8bc339816d1ada 0x19cc05f8e748ce7 0x8bc3b5831717ea) (w 0x31546ed40bf80ba 0x2fc254822f0ed6 0x256a05fc76b0392 0x154408c86eb0fb2))) (q (q (w 0x1b1c84a467387de 0x254c33989948daf 0x112471a8fe303d2 0x8bc2fa84e100ba) (w 0x31543b580bf0b9e 0xc5c5fa829a8ce7 0x19cc0448e750056 0x15440a2813b0016)) (q (w 0x2fc2e785f509c2 0x1763b5822f00ba 0x1f1c0e48bd90951 0x1763b5822f00ba) (w 0x12a205fcbd91591 0x45a339c76b0392 0x241c4a9904301f6 0xe8c0f4899512b6)))) (q (q (q (w 0x183c08bc74507b2 0x3a54381849d08c6 0x173c21c86d71bb2 0x2c72584a9154e) (w 0x1dac0e4805d1a72 0x183c31e81168fb3 0x173c74a849d08c6 0x2c72584a9154e)) (q (w 0x34e43ec86d90d9a 0x45e3b581c900ba 0x3ec6d9886f1009 0x256c49b8921131e) (w 0x1f6648389531292 0xf6421f825d0536 0x1274246845907ba 0x1740f4804b00ae))) (q (q (w 0x8a410e85190b3e 0x15e23c876b17b2 0x1d0a1eec6d1190d 0x12361ee828314ca) (w 0x87402e81e90fb1 0xf7452f8bd90452 0x131424e80810ce2 0x14643b5859f091a)) (q (w 0x45c005805708f2 0x206002815680af 0x15fc2ec411780ae 0x1d72246c5510aaa) (w 0x41922bfc5b90d0a 0x194c09647d98782 0xea4751412d8cb6 0x3d04303465b8772)))))))))) (q (q (q (q (q (q (w 0x234446988751102 0x17e4784867f16f6 0x237a4e6c6530dda 0x27ee048808b1f56) (w 0x24d447381371381 0x5cc0b68d6d13f6 0x27ee20b8a189383 0x286615182a50665)) (q (w 0x329251fc3bf2001 0x153a521c6d10db2 0x29b636a8a658dc2 0x3a9a55dc21b1ced) (w 0x1c3a564c3f90e2a 0x20744248a931c86 0x17340744bf59032 0x1fc44468666986f))) (q (q (w 0x31ae27f8c848ccf 0x2632637c13f1855 0x1db484c4c778ab6 0x156c4c6864d190b) (w 0x29c41b54c87890a 0x3ba40f283a31927 0x28ce1a783ff1466 0x3e4c1c588c51c65)) (q (w 0x28cc49b8ac1042e 0xa1c186864d0f36 0x28ce4c889930686 0x18fc4c78edd1db1) (w 0x1c144c88a331292 0x264c37b8ab3132e 0x1214622896d190a 0xe8c1dd8c929467)))) (q (q (q (w 0x3a946374c93869e 0x29a466289371196 0x18cc3128949061a 0x25b46498c851326) (w 0x1bdc5598997188a 0x194c39b4c9f8686 0x263c66289490dda 0x28cc4bd863d0c92)) (q (w 0x264c64f89911812 0x31144b68c93190a 0xd0c37b8ab3132e 0x3a4c2f588c49467) (w 0x51c3c5838b1c66 0x311484c8a331316 0x28ce37b83430e0a 0x138c31b833110d9))) (q (q (w 0x2ce45cf82350946 0x14d421e81cf0bb2 0x37247138277118a 0x29540858e331d26) (w 0xe2c6118c670dee 0x3e5c3828343028e 0x1bdc382898b028e 0x321c5f341cf9466)) (q (w 0x8d60e7869b0c56 0x18c4198c55b12f5 0x264c4fb899110db 0x11044b683ff046a) (w 0x9345e4894903be 0x4e449b800b0f36 0xe8c7cb85b5027e 0xd0c1b68dbb1aa2))))) (q (q (q (q (w 0x73c519898d0dee 0x25ea11ac7052132 0x156c4c789f78c7a 0x2f9a643c5b50162) (w 0x26446438c9f8ab6 0xe2c1f7825f0502 0x42c7198f99189e 0x26341a18705046a)) (q (w 0x264a0e7c1cf1466 0x1f8c5a282358c56 0x326c4b68f3d0ffa 0xe2c12f81cf12a6) (w 0x263c3df89490e0a 0xecc01d4a338c4a 0x1a7c4f58996990f 0x1c142de8c8712da))) (q (q (w 0x32961e088b493d7 0x2acc31589971326 0x28cc49b89eb131a 0x2b9c4908625131e) (w 0x1efc1f782811292 0x254c38283890716 0x33123dfc0f1039e 0x1c9c1e0835f0ff6)) (q (w 0x2a121afc98f0de2 0x265c34f896d0766 0x77c11f899306be 0x2fc44c789490c56) (w 0x254c38286250c66 0x73c0c98115039e 0x1efc1a5833701e2 0x156c5fb898a93d7)))) (q (q (q (w 0x1b843828ab3131a 0x27ac4908ae70f7e 0x1882519c63112f6 0x1dc0278c472116) (w 0x14142de81711326 0x18cc4a483ef0e0a 0x18ac4c9863112f6 0xe1420b89370442)) (q (w 0x310c4c64bf78502 0x265c6c6896d17ee 0x18cc4c989491466 0x1b3c0e789530c56) (w 0x248457387bf0dbe 0x18944c747bf93d6 0x181a3dfc7bf13d7 0xd7c46386c110ee))) (q (q (w 0x1c5432983c1117e 0x25b21afc98f0de2 0x2acc34f898d190e 0x252411f835f132e) (w 0x1c1431586331326 0x24dc07881cf12a6 0x50c5738921027e 0xd7e3df8625131e)) (q (w 0x1b3c5f7886d1315 0x1efe52b86cd0c66 0x112449083db1e8d 0x22d409c83a30782) (w 0x26345438daf1f26 0x1c1434f89970f7e 0x264c1af81cf12a6 0x263c31989490c56)))))) (q (q (q (q (w 0x262a1edc96d0c4a 0x21b60a387bf8ab6 0x164c6074a3392f6 0x8ac4908c4717df) (w 0x1414519816d1b3e 0x1dc44cb898d0ca6 0xd7c4b683db0eca 0x18cc4a4862b1326)) (q (w 0x263c378863112f6 0xf6e0e789530c4a 0x24dc1d9820b1241 0x1f8c40f8afd086a) (w 0x5b402f81df0522 0xc3411f835f02de 0x36344cb8ab3131a 0x2524312898f07b6))) (q (q (w 0x264c0e789530c66 0x2acc4c6886d0c56 0x25ec1ed8d8d132e 0x18c44c98949131e) (w 0x254c31586330c4a 0x2bac490435f839e 0x28ce1da803a87b7 0x23a40f7830b1865)) (q (w 0x36440b989490106 0x4fc49b81471316 0x248457381390016 0x1f044cb83b50286) (w 0x2632575c1cf12a6 0xed457582230076 0x254c49087c1132e 0x2bae09f8937039e)))) (q (w 0xc2c038842b0521 0x23644118e5c8857 0x2634559899718ba 0x2bac1d983ff0076) (w 0x51c4c581cf12a6 0x575c13f126e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(17,7674732831760427630725),(18,66800826099900788803485832),(20,2535531480880623379406947543465988),(28,7261835529744121302002566739337220),(29,436884902009806879),(30,13208332681418627137543),(31,8412679160296561352741),(33,1612345298024325127),(35,130868802688602808906743815),(40,7600914342913118437519),(43,76472860093842898354847876),(46,1139534415212847257),(51,10920801280799883444231),(58,21761550277852453192908804),(64,6715326495144419672197),(85,4612194985665198800944),(86,5801001902343641559859117187842065),(87,1337631218984419376),(88,4169428086951623770150),(91,9445746393866841620625),(95,77380587521267341570154656),(96,4503205020737253030085446568378502),(102,370272078236985594391291418254612587675654),(107,62870636581021727692275848),(112,11806353092076257017881),(114,8191075032088595030158),(116,1153060607929073883),(118,116010960257179),(124,19647295278696244109811718),(137,98966516727957),(139,42041399441233758642840394191246385298),(150,419248647587069647715306335967024550920198),(152,11437373169107428777991),(173,7896021713497137275014),(177,17531416839961858464342022),(186,4464404828953300410385),(188,23576857594774246954082331),(190,34156213124710336087703600),(192,549700692219197856098387468438),(195,75566055071188231870718099),(197,8043649699386536173714),(203,309519165702383328294594666525),(208,711647910324084761),(209,864777999537676313),(212,107599010140683813456879657),(214,905323041642455173),(218,66498484090639526938230929),(225,15369576568),(226,13577312605487772540976),(227,1720435537305329726),(228,1153060607929049303),(230,67405731727066671241920652),(231,136901480063129),(232,557121078272726585324201902213),(233,9445818456959444656288),(234,122607224676495),(241,517280375533267470266346813816649917022214),(244,139103321989303),(246,8412530502476195242009),(248,711654512695975969),(252,66498484090639526938181777),(254,1080973868241920017),(257,72845455265533977341075596),(268,1153027619626934417),(274,9445602263833278390417),(282,16711999600),(291,31133160660864922755940356),(299,14094924821460748320806),(311,124833028351988749761298454),(312,30829748429675369062522886),(313,30829748465705265861550086),(319,609138438938101360918879723692),(321,1153060609405583580),(335,549495783079452719),(349,9335065917328211574932),(350,42540427933790804778689802671530410144),(351,1040432131183337631),(352,125355601207437),(353,1098981675319574661),(356,130302598054029),(360,13209264929289064030255),(362,1612345298024652847),(363,1396146124410445839),(365,1441187618577842208),(366,8782570580117619737042018246213673),(367,122060220588179),(368,128452426897000134244352014),(371,131957436039345),(374,1108016912255041711),(375,549707643026093256057979797638),(381,1783457341564592145),(383,33248928320056223494045713),(393,33852062992223840661471248),(394,33852284393686771224117264),(400,6383334645262242160775),(408,13422567511),(410,8855301951524279926928),(427,1387141674136010772),(431,136904701304985),(432,1724940787072729168),(434,626468994951359375908892221589),(435,103366241058964),(440,76473782561664169179316385),(450,104465886920854),(454,99517413433477),(459,130870721258093759498174490),(462,9076870067984168173734),(482,37479061866046405432672284),(483,37478951172067865758367772),(485,106115557081245),(487,103915996954781),(489,139100905914525),(493,47152719200491897925148734),(494,138003139313814),(495,9335137998564367016093),(499,224851335888900),(500,864795044384989340),(501,5111771392894879034405464686370949),(506,34155880939180379420876841),(509,1441187618040832017),(521,106115691282591),(524,869282149525799048),(528,105015575683230),(532,61149619874779626260955356431613665313),(533,180758893067900761519392292881),(536,1121496923871895705),(540,9076811512392852299977),(549,9445602264932790042685),(560,1720442135448510495),(563,13208377720165357969481),(581,1022661787384852826866206785586),(582,74357203016031898994720918),(585,633901773675279406684966453404),(587,923348437818286213),(592,224306412503116),(605,1116925696628138004),(609,11363649242107862130708),(616,1612345298024800335),(617,1657386791655301168),(618,1657386792527716400),(620,11363649242107861958661),(623,1153060608667254963),(626,119860794851527),(627,68010194853064910488985750),(632,8781690632659889864870),(637,16644243529),(640,85765463941141),(643,9445746396615688069273),(664,126035018222850515277332499),(665,75566940623003356736667826),(668,37783101291024319976439840),(671,34155954888303853835837493),(673,4605525852907653741202617226711445052175040516),(676,4058707070318423572511),(680,122060220711062),(683,1013428127551529110),(691,13422764129),(696,8191322730618124664967),(703,1720437186572705854),(704,1004404982089474194),(705,968389931113570457),(718,139103053660317),(722,9335083938325132976273),(723,77380587629368024801648808),(725,138553499295900),(727,3088737),(733,106389051208812818512216095),(745,1121496923871846537),(753,37782732329121247551463465),(761,76473450434700800018735264),(765,1085491219885859022),(772,13134608761018009550884),(773,13134604254669603110948),(776,9445872513349582291125),(782,4612194981814827728934),(807,1697919189308276784),(813,37782437136186119910039598),(814,980559736458795251114854268969),(819,37480722248663321169739820),(820,9445872508951535780027),(825,9335065929424517562561),(838,63478060952963170955203656505872597052),(847,139104933036225),(853,134702926586022),(866,3320765255824928448516),(868,1153060608667254972),(869,124806717800596),(875,134705074331846),(908,14020088509751603200059),(911,3542193746400837730332),(920,1711436585126035516),(921,7708197100478817945882237258399780),(922,51180470761051022679028470000407453737),(923,943345372953688209717109497897),(924,886461785994385625646570528800),(932,8449478080004806123673),(934,1697924137312157775),(935,10920963410386737242120),(943,108505151017481638055821334),(957,1396146124611772457),(958,19275712700806748665472476677243322387),(959,216055242866692),(960,218254266122244),(961,1153027620096827559),(962,213858904293420),(963,222652312633348),(964,3318039),(965,74357940782199410422628500),(966,99516339626118),(967,126035128903311657187844116),(968,1544786353395785750),(969,3514653),(970,3547445),(971,1391642524783001622),(972,216057927548972),(973,1031424932129742981),(974,3318029),(976,1067476821644779680),(977,3318031),(978,3481873),(979,3547409),(980,36574175444388092433473565),(981,3252501),(982,212942311368808125136680042500),(984,16980549752),(985,3350807),(988,3514649),(989,3547417),(990,14362935417),(991,14362091593),(992,139104932995255),(993,9445872497403911602276),(994,10920927384338698674184),(995,9445746393866841956512),(996,3514655),(997,1396163716932083743),(998,3318049),(999,74357461301979076927676551),(1000,1697883450549518372),(1001,421966752096624259329823143097241952206852),(1002,9076766458802244731033),(1004,93091900341310668878880793),(1005,11437445230550093045801),(1007,10957829906074121445417),(1008,3449129),(1009,3481897),(1010,3547433),(1011,124826092160020613624643610),(1012,126035017979635242799349786),(1013,217707194990636),(1014,213861052039244),(1015,222105241501740),(1016,224854020571180),(1017,216060075294796),(1018,702640713217089569),(1020,6247591279737933690714596791722004),(1021,3121461),(1024,14056905428455328612372),(1025,2548009),(1027,3137847),(1030,37783101291036414134501407),(1031,222657145061452),(1032,218259904036963),(1033,224307217989731),(1034,11363649248705133256724),(1040,93695551328666361425813529),(1041,3547457),(1042,1720443784716410942),(1044,3252549),(1045,3318085),(1048,3252551),(1049,3318087),(1051,3514697),(1052,1950141655940522034),(1053,15532708012996233412658),(1054,217709342736460),(1055,1860055373164896318),(1056,3318097),(1058,3318105),(1060,3383607),(1061,15369576550),(1062,255046176679795876100739244063),(1063,123710025072799),(1064,4612194981816908103728),(1066,1121499673590669445),(1067,1153060604975915181),(1068,7748189990480797316849609201778719),(1070,192970331111500),(1072,8523265057398753271955),(1076,3514721),(1077,69521167673649411661299865),(1078,824242854582558793),(1079,1032519373351505834276999733268),(1080,4464634519132641296416),(1082,3416421),(1083,3449189),(1084,3481957),(1086,255046176679795866753950859272),(1088,3449191),(1089,3481959),(1092,4464634509785517293576),(1095,13134568224770857803817),(1096,108207052178234428816678950),(1097,37783101318059662709833774),(1098,15385039458423552778281),(1099,33854018585804027250196524),(1102,4612194981816907989030),(1103,3481969),(1104,4464634519131835858975),(1106,15237560107816880586802),(1107,1134992872366907445),(1108,6247269378149671555080554283057156),(1109,6247269378149671555080555692457990),(1110,73752887527039391577047177),(1113,25569468532),(1114,4612194980714644938793),(1118,74357424264358147099312296),(1119,14020088513050473963580),(1121,72845455256526777146785932),(1122,91819959591047),(1126,1860055372090761247),(1127,1724912745834758166),(1151,604170053135926692917126078488),(1174,562997785868541983),(1191,3800484172986658979881),(1194,136905640345652),(1230,9445746396615688069265),(1235,1157562001754161216),(1239,138553766912117),(1244,134702322122872),(1245,36574285980734597969993757),(1246,15033376855),(1247,15034138745),(1248,5903647235698736742416),(1249,84122438606985),(1250,1107989974220185750),(1251,846776247090651269),(1252,210015110283326),(1253,1720443783440949279),(1254,4612194981816908365865),(1255,110511187443849),(1256,287236245327382477558554165316),(1257,1720443783642275871),(1258,3416445),(1259,3121505),(1260,767540355810700743991263117318),(1261,115465624150921100168511526),(1262,633901773675297423283573186764),(1263,1396183508611162134),(1264,14094708639879789994006),(1265,1396149973036736534),(1266,1950106471098654751),(1267,3383679),(1268,3137917),(1269,16711999588),(1270,37783211921961260826419231),(1271,87421443301508),(1272,13614260143428863828028),(1273,309521886338996907253506474064),(1274,93091568025196665124397081),(1275,16711983176),(1276,130300450308196),(1277,7932969247040450322582),(1278,1013397337601654920),(1279,1612349146651205702),(1280,25703686260),(1281,9150310206077084893214),(1282,3121473),(1283,113260906021007),(1284,869283249036984350),(1285,5645379301272462032926),(1286,9445818456959444811977),(1287,4501428928088392564768),(1288,1544791303614152742),(1289,2548021),(1290,250093206785087918140614320157),(1291,14130642861308592652320),(1292,1080966726785761424),(1293,1040449725517078678),(1294,210015110414430),(1295,30528992813381748808515604),(1296,139104933036257),(1297,9187491976835109216406),(1298,210015110414398),(1299,1013428127148531847),(1300,1720442134173589559),(1301,1720443783441031223),(1302,8523364128893101547655),(1303,3137857),(1304,1855518784765689888),(1305,563003284097769503),(1306,4501500985682430394400),(1307,869283249036443676),(1308,3121511),(1309,19647332235249081842450464),(1310,135802303979668),(1311,93091900318791571029205033),(1312,9445818439364976648352),(1313,1720513060794449982),(1314,9445818456959310438560),(1315,11363739315200122454036),(1316,3023207),(1317,210014103388211),(1318,9335137994716412084412),(1319,16980549684),(1320,1657386792192180272),(1321,3320765255823988736044),(1322,140754200461527),(1323,140754200461495),(1324,1098981675319402643),(1325,9445818439365111021737),(1326,968384434159108228),(1327,9335178524913699397813),(1328,9445872513898734166197),(1329,689133215487098908),(1330,1108007568553853107),(1331,3088693),(1332,68913383913006881357398047),(1333,16644751560),(1334,122060220711091),(1335,86321931657268),(1336,84122639171612),(1337,1720437186975481918),(1338,105015844151461),(1339,3416373),(1340,9445872508950931939516),(1341,9445872508949925167261),(1342,13134644785966536564809),(1343,1139511323186667668),(1344,855784546259771542),(1345,4058707070319363227680),(1346,279804976653788186213557207060),(1347,88520954478656),(1348,1108003719122149526),(1349,725165861937872960),(1350,76473782561672966145056988),(1351,725163659088871452),(1352,9335174021312259989657),(1353,3449209),(1354,3088705),(1355,21542936692),(1356,36574286196910129332617233),(1357,1013428126947205270),(1358,3383655),(1359,1607841698397339686),(1360,7748761916965927480603726164819999),(1361,116010759012502),(1362,210013029646387),(1363,9445746396616157946057),(1364,57429880105953286979477646),(1365,9445872500154973159629),(1366,4612194985664729186352),(1367,4169459608299785142320),(1368,4169428083102393548848),(1369,139104932864183),(1370,131407076188334),(1371,30527590802285351592599560),(1372,869294244422164616),(1373,9445818456958974550161),(1374,118207768879236),(1375,689133764974657566),(1376,84122774044702),(1377,968374537145335958),(1378,100615582834820),(1379,9445872482559699689625),(1380,37783101282017120587538480),(1381,309521886338902304169849552916),(1382,11806353092076122857501),(1383,35061247115800046077214740),(1384,1711436584387518493),(1385,7416311777694326096017),(1386,1711436585662906428),(1387,106389051217826614903808017),(1388,905311496300576913),(1389,1711436585663037500),(1390,37783433390988083551780924),(1391,309520072064607569498224345126),(1392,1396151622304153638),(1393,76168156315812319745286185),(1394,707149264137011332),(1395,86321931657350),(1396,2398346975799809458208),(1397,9187564016833135829057),(1398,1337602078234935316),(1399,378854991757621300092794740786),(1400,720662262310830213),(1401,999917328266616967),(1402,10603733055),(1403,711652310518341665),(1404,201766424133708),(1405,33854018585810625662386222),(1406,1441205211434975263),(1407,4501428926438655279142),(1408,900803498021822473),(1409,1459226207484157956),(1410,139100905971886),(1411,7047444454062500708488),(1412,1661854653530554404),(1413,11363716799950899028004),(1414,7708197100478817968404084289929252),(1415,1121496924677243028),(1416,1139531116677685405),(1417,108210298332287599078989862),(1418,1396149973036736550),(1419,10920927384338698674214),(1420,100617327853740),(1421,1139511323186667653),(1422,1711436585998581852),(1423,1396151622304178214),(1424,4612122897831168360479),(1425,1085491218207924381),(1426,8855464076159572877366),(1427,287221736446443471758726299680),(1428,287221736446443471758726266900),(1429,309521886338974364513270726688),(1430,114852565098911132782436397),(1431,7748821340808228381947603509018673),(1432,1153027619291390109),(1433,1396198901773951014),(1434,114852565098911131373248581),(1435,9076653868811292082326),(1436,616563055420211393316076634262),(1437,1098981675453816996),(1438,3547447),(1439,4169428083101185531942),(1440,9003042535651304448173),(1441,106115557138606),(1442,89464680070542517336350758),(1443,4464634519132775612448),(1444,1098977826827509908),(1445,1040453574142902404),(1446,1860034479222349855),(1447,900799097895395409),(1448,66497856775238581711151237),(1449,8523301082897371725968),(1450,563016481660174396),(1451,37783211921949166198513696),(1452,927853684095951003),(1453,9224241334949502181530),(1454,1396146124611698710),(1455,10603995231),(1456,13134969048988199067689),(1457,62870636653085369849487502),(1458,63475357754257671850197139),(1459,12027664488512367419431),(1460,716156463458951304),(1461,1396198901304148006),(1462,4612122897831369687071),(1463,11437274089915827929119),(1464,14020088513050473963612),(1465,14020088513050473570349),(1466,905316444572688532),(1467,11806208974137992675345),(1468,623995531359238162279860240532),(1469,4612194984565821653040),(1470,68009604521225754697244822),(1471,8302025743298779676831),(1472,8302025743298712887456),(1473,4464634519131835850781),(1474,11806479192864883712025),(1475,1720442133703827487),(1476,9187302805307445731481),(1477,4464404828953770197021),(1478,4464634519132641165343),(1479,113260906135695),(1480,10920801280799883444249),(1481,132504104681649),(1482,702645114888167556),(1483,13422764119),(1484,1720442135448969310),(1485,3137895),(1486,8855301951524280008862),(1487,105565935476894),(1488,1121530462735098049),(1489,1121520016703365301),(1490,3121509),(1491,9076811512392852299974),(1492,1108009218089869510),(1493,1108003719121903763),(1494,118210789040275),(1495,968374535333134468),(1496,1396149423549374502),(1497,15301812341),(1498,108203030283588564769234985),(1499,309521886228302928163606331430),(1500,9003038032051945513128),(1501,1107994922022486151),(1502,4095641104608263618604),(1503,9002826357370692731013),(1504,74357424408490927696707734),(1505,309519165776170312837313724457),(1506,68727597678654),(1507,4612194981816908087334),(1508,9002826357370088792197),(1509,1860055371419672607),(1510,287236245327382478658266857508),(1511,1612350795918622790),(1512,9445602261084499345565),(1513,1657386792527913008),(1514,1612356294147891270),(1515,68010305438936717872816274),(1516,9445872500153832251552),(1517,51509674068472335329081600336944316420),(1518,77380144799395826363531423),(1519,9445746393866908729503),(1520,9445818456958974943392),(1521,9445746390018416705693),(1522,9445746396066401747101),(1523,16711024712),(1524,609136019573621941037767655577),(1525,905311496569036933),(1526,9445818456959444811983),(1527,309520072839564495720645263389),(1528,87971199107205),(1529,1139510222534189209),(1530,1445722005000609814),(1532,1153027619625877520),(1533,9445872497404247711892),(1534,9445818439364976763040),(1535,7674638256168252850309),(1536,9445602263833748177041),(1537,936859236700323909),(1538,103366240837765),(1539,16912425077),(1540,16108011631),(1541,309521886338996906152921006128),(1542,5192923331761572848961158962184352),(1543,37783212016548400020979760),(1544,1153027618216861757),(1545,13422764057),(1546,16174882918),(1547,1040432131183132807),(1548,8892344059559316725920),(1549,549700692145356836058130727057),(1550,864796144500588702),(1551,1031423832416747653),(1552,1153045214563803169),(1553,1107986125795221654),(1554,9335183005420965167254),(1555,1612349146651205670),(1556,1040435979809603759),(1557,1040435979809628310),(1558,16644636759),(1559,115465624466195064988426334),(1560,1080943079768596521),(1562,8191178623676855869590),(1563,1153060607929049247),(1564,1612345298226036774),(1565,13208332683068834390054),(1566,8855301943827497287845),(1567,8855121781692070961176),(1568,71939277553794800009076881),(1570,1121520015226888373),(1571,131951059410985),(1572,6494006103054195196039),(1573,136352864600089),(1574,85772108734599),(1575,1121500773102297223),(1576,77380587606848379209392302),(1577,1153045214429700129),(1578,139101174472878),(1579,1135011022027219100),(1580,945860547475350514149565907006),(1581,8855301925678172479529),(1582,1720443782971269151),(1583,9298194926832661831741),(1584,1950094376940470304),(1585,14362288153),(1586,1121499673590669476),(1587,1121500773102297238),(1588,59243416400319521383055493),(1589,13577312605488041173069),(1590,14020088513050138124341),(1591,8523251546600475189401),(1592,68916889154720540321357977),(1593,77380587620358628872519861),(1594,31131979875570177766735876),(1595,15033098313),(1596,106115355779217),(1597,1787959290313760772),(1598,13208377720165559099433),(1599,210013231210558),(1600,1010265461698397453190494371872),(1601,11437260579116744433689),(1602,1121528813467394229),(1603,436884901539864605),(1604,13208364209366676987945),(1605,14094708639879320035353),(1606,11806425149670160670752),(1607,16643792921),(1608,968373436358566035),(1609,73751153519571917215375421),(1610,37480722248671019093557292),(1611,1396163717401862163),(1612,1396149973036507155),(1613,9076667379610442522774),(1614,968380035039142047),(1615,136896714645591),(1616,9445872508950931742894),(1617,1026918033095172228),(1618,4612194980714175078429),(1619,13208332681418425950249),(1620,13208332683067693391913),(1621,1720435537305067551),(1622,968386083359547524),(1623,9335137994716411764893),(1624,1612350795918647366),(1625,886440029462153668466274345061),(1626,1396183508611162150),(1627,2250741493063529701382),(1628,9445746389468392456351),(1629,123709890871453),(1630,210013029621791),(1631,7932996253789706584092),(1632,13134644792563942072388),(1633,1711436585461653564),(1634,1711506412167635004),(1635,968387732626989206),(1636,14020088509750529458235),(1637,1711436585461653596),(1638,10920720216006993453064),(1639,118208171532420),(1640,118209782145156),(1641,210014908588079),(1642,37783212016548400759275600),(1643,1720545485649223727),(1644,37480832969660160073408558),(1645,15237519568272670400574),(1646,8458527406315127535696094236581894),(1647,1098981675453816980),(1648,13909308940825890578473),(1649,11437229051170506792998),(1650,13208364209366677250121),(1651,3088741),(1653,1459210814321369092),(1654,13134604257418516668484),(1655,1139516820879220900),(1656,13134604253569554685988),(1657,77380587498735597255950484),(1658,210013029621815),(1659,210013029670971),(1660,1441220604597854240),(1662,1333088032240345093),(1663,10920927381589449711621),(1664,16443154556),(1665,968378385771700374),(1666,74356870862035935812698271),(1667,118207567093831),(1668,118203875909655),(1669,210014103388219),(1670,33853944789827131569438764),(1671,1819489987478298665),(1672,19647332181198188725927944),(1673,968389382095954055),(1674,968374535937269896),(1675,76473561164703735578198173),(1676,1139543209829392544),(1677,1914091971422060592),(1678,31133566412661804285370376),(1679,10920936392636995239944),(1680,4612235513113841639501),(1681,4464634519131835850777),(1682,122060219670551),(1683,132505782591689),(1684,999917328669024391),(1685,5050884550002666913483924413153438),(1687,77380587633869974691815598),(1688,2941239),(1689,222657614962764),(1690,217709812637772),(1691,13422567449),(1692,981902929958609095),(1693,72845455265533976401526924),(1694,1265545583842992150),(1695,2398346975800010866710),(1696,1715907196182986784),(1697,1040453574143320214),(1698,968374535937269908),(1699,495449289687171103),(1700,31132238179530654026563592),(1701,1035941177416278153),(1702,609136020865038153478327918729),(1703,9076811512392851906713),(1704,9076622340863711936647),(1705,13135149197371340767300),(1706,9076798001593969991833),(1707,76471679385118692879810695),(1708,815239503753126021),(1709,720662262310903941),(1710,1697908740726382630),(1711,968382783818088601),(1712,13577312604388260708369),(1713,9187514494832574906515),(1714,720663361822457991),(1715,87421443252359),(1716,14093821435703349223455),(1717,968361891083722887),(1718,87971199090823),(1719,9482513769128321556613),(1720,73752887527039391577047172),(1721,67102504256082619969822873),(1722,52896666541324006669254792),(1723,1441187618107940889),(1724,4501514520123564343376),(1725,9002880407713986551985),(1726,1035925232349929606),(1727,69520245214845237038596230),(1728,197370525368382),(1729,1031424932129906845),(1730,13134604257418516668452),(1731,77378373745324965554774164),(1732,3088695),(1733,1396151622304153622),(1734,4612194980714980483113),(1735,9187491980684071280800),(1737,11806353092075787296797),(1738,4464634542774893166660),(1739,77379554422519023688474774),(1741,8043649714781443809426),(1742,869282149525799060),(1743,869281050014171284),(1744,1040449725517054102),(1745,1139540463197888669),(1746,905316444102901908),(1747,66497856775238581711192197),(1748,129660762420795607546544150),(1749,2924853),(1750,1108003719927685270),(1752,7416307274094698725521),(1753,1396146124611641369),(1754,1945623766286172220),(1755,19647332235249081641074710),(1756,11806208975237504303121),(1757,1121499673456427156),(1758,1153027619291398207),(1759,1153027618216861745),(1760,1108007568553951367),(1761,1013428127551135879),(1762,11806353092075787255839),(1763,999917327058518166),(1765,9445746397716004708505),(1766,9445872500154972758173),(1767,1153045214430625887),(1768,1616828004045307942),(1769,11363757332347545362452),(1770,93091568047714663261249556),(1771,7121289985950399848601),(1772,138003609215111),(1773,9445872500153832145056),(1774,115466288269738199998799927),(1775,9335065933273747693721),(1776,11806208975238779346969),(1777,11363739317949035880468),(1778,8892344075504718553248),(1779,8302034753246612496544),(1780,1441187618913247257),(1781,27649843316),(1782,968373436022988947),(1783,1697925785304096799),(1784,8302025738900263403679),(1785,1441187618913443888),(1786,7674750867053080682629),(1787,1396151622304178198),(1788,13577312605486161862673),(1789,1108007568822427783),(1790,1026920227352682521),(1791,13577312605486631624745),(1792,1040449724912705683),(1793,604183655359389975044328439956),(1794,123158725075031),(1795,64987400661665223802036359),(1796,7416311777694326096007),(1797,14362542201),(1798,8117436686676624883865),(1799,1333157302144147464),(1800,4464634519131835850769),(1801,1108007568822427798),(1802,905311496300576903),(1803,905324141154082951),(1804,11363716799951167463444),(1805,7932955736241568268438),(1806,1008928926910234782),(1807,9076798001592627814550),(1808,36574285980730748135792669),(1809,1013410532143865992),(1810,108312164221061),(1811,968374535467376775),(1812,1008928925903593630),(1813,1013430876397371487),(1814,1031424932129833108),(1815,905316444572688534),(1816,1031424932129874068),(1817,99516071190662),(1818,9335065917328211648672),(1819,1040435979809603750),(1820,1121499673456427141),(1821,139100368904339),(1822,3320765255824324354092),(1823,886453927976544622506294968326),(1824,711647912471830561),(1825,1396180210076278806),(1826,140754200223925),(1827,981889732597473426),(1828,1013429776953229513),(1829,123709689569481),(1830,4503234731599910820776388678795406),(1831,14020088513049064284205),(1832,999917328065290393),(1833,16711491696),(1834,37783396497476294484942877),(1836,4464634519132641157149),(1837,6936791010669057196179),(1838,11806208975238309601309),(1839,7932924198398115102855),(1840,20871848052),(1842,170982246301758),(1843,1130538761300140182),(1844,1720497661390233703),(1845,1720443784515035223),(1846,9335178533710127866013),(1847,2941237),(1848,1153045214430617760),(1849,9039940542241757790361),(1850,761196308224704645),(1852,9445818456959444263057),(1853,1153027618216845361),(1854,1616859344019447902),(1855,13134545706772720951337),(1856,98966516703367),(1857,255046176679795867854066466838),(1858,1396163716931960851),(1859,968373436425642131),(1860,76473782561670216627486877),(1861,77380144799411770892746909),(1862,1657386790648406055),(1863,15385071001762416369684),(1864,6288235297788053268561628361850898),(1865,122060220457095),(1866,122060220211335),(1867,4612231005663037661215),(1868,1040455223410417811),(1869,59153140836046250494941566485804728356),(1870,1040455223679312073),(1871,210014103625815),(1872,68010268423848631332905102),(1873,3505273228957730586668),(1876,123709689569425),(1877,8301940157311056339097),(1878,8052884153005523859052699559600149),(1879,13909308950171739414569),(1880,484581366492105583956321944599634261688364),(1881,141303955292272),(1882,13134604253569890099245),(1883,1842007985816510510),(1884,250083535267882063511752671273),(1885,16711491656),(1886,16710697000),(1888,31131795439656287464644612),(1889,25233924197),(1890,999917328065093785),(1891,135802303979684),(1892,544987236119535654),(1893,10920801280799883427865),(1894,1035941177416278183),(1895,34156250045217882449068076),(1896,1072075721021279122924192833544),(1897,33249260523574189116170278),(1898,27203708975712865310048295),(1899,4612194981814492127285),(1900,13208377720165559361609),(1901,1607853794032148542),(1902,13245325257006199382081),(1903,34156176249234388490338350),(1904,1040455223410417817),(1905,720660063086321799),(1906,11363649245956354228265),(1907,1400688211173105726),(1908,37783101291024319976538160),(1909,1035941177416278159),(1910,17531453733450004876681220),(1911,11363757363134139375652),(1912,1720442134777831503),(1913,97925795618181276881854485),(1914,10920927390935567114248),(1915,13208332683068834127879),(1916,210014103412795),(1917,8302034753246343700625),(1918,17531453724441157293981700),(1919,11806425149670295044137),(1920,14020088509751603486811),(1921,14020088509751603191861),(1922,756683909819277361),(1923,27203708975711765798461486),(1924,1720443784716410974),(1925,11806425149670295044141),(1926,11806479219254303899693),(1927,222105711403052),(1928,113945870734200160901775437),(1929,115465624150921100168577086),(1931,11806208975238779445265),(1932,1612380483202375750),(1933,77380144857966263972266129),(1934,36572404358785437163298833),(1935,1612356293946564646),(1936,1860048775423967270),(1937,62870046294216368882516103),(1938,1787976884513071108),(1939,51509329277412593564895366843241381892),(1940,11437445232199360487465),(1941,11806353092076256960529),(1942,250091091644622525645348741157),(1943,36574286196910129332559889),(1944,114852565098911131977130029),(1946,10920981420936351916049),(1947,76472970819353782246613160),(1948,945862663575195233759448121438),(1949,1720442135247331383),(1950,93091014645392451370721300),(1951,9335137992517053128864),(1953,1139511323186667673),(1954,633901772974109457307273527455),(1955,106115691372716),(1956,9076667379610442629270),(1957,1333091880732368901),(1958,9335065917328211706009),(1959,11363487112520941248532),(1960,10920963408737201324040),(1961,1720437186371239983),(1962,9335137992515777699993),(1963,76473561115164140952322208),(1964,9335079443514820132892),(1965,9335047906772287815708),(1966,8302030215556687446044),(1967,725163654659670032),(1968,1010270297401675909507230244912),(1969,11363433064927097757716),(1970,13208364209364596613161),(1971,9482765964655509372982),(1972,855784545857036423),(1973,13577312604387119996969),(1974,76471236537145840095379486),(1975,8301940144115842990225),(1976,1819489987679658030),(1977,13134644792563807584292),(1978,1031427681043259561),(1979,105015642783903),(1980,6678405983748827086872),(1981,4543769844176793034921651578470536),(1982,1013398437112283152),(1983,62870599701049876713406600),(1985,13135149224310382305378),(1986,100615985488004),(1987,1720442135448633391),(1988,824254950418931862),(1989,1000371018179327175831755169845),(1990,14094753691269427855407),(1991,14094969864054763257903),(1992,761199057473577108),(1993,1013410532143866004),(1994,8301958181607116439685),(1995,9076897063191639670932),(1996,824244503850426503),(1997,222660030251014),(1998,28715198291620080034103340),(1999,1724939137335468070),(2001,9445818456959310102673),(2002,9335137992517052792977),(2003,77380144848943670346776751),(2004,9335065917328211648665),(2005,716156463525970052),(2006,1013402835562471559),(2007,1715940185089040446),(2008,815247201072816281),(2009,3023169),(2010,15200626083972602404881),(2011,13577312605488510509093),(2012,1661864000788758560),(2013,1720442132025958439),(2014,1860047126156582982),(2015,1008928926910218396),(2016,139103322218702),(2017,4501501006575768625199),(2018,13134824938198639894629),(2019,9076694401208206639236),(2020,158883322904620),(2021,8523220018653901873302),(2022,13577312605487772336145),(2023,11806425167262682431505),(2024,14093821435703147896863),(2026,1950094376470749206),(2027,9445602263833009979551),(2028,3984960646211910934569),(2029,1121496369484857398),(2030,5192905994554511962466671706652840),(2031,6247269378149671555078905619709958),(2032,9445746381770938744991),(2033,140754468937943),(2034,15939599230480971186214),(2035,9445602261084432228505),(2036,77380587593330981445533873),(2037,14093821435702678134815),(2038,287230501269316142261292228628),(2039,7416415363784491827345),(2040,279807698323486957053413761044),(2041,824246703410585736),(2042,19647295310230786880356356),(2043,819741997962616886),(2044,34155954856764911877791785),(2046,9445746396615687774361),(2047,122113314206227216940310560),(2049,2292162368747832821461460438949908),(2051,309519164374105167747145441300),(2052,139104932864215),(2053,8302034753246343667857),(2054,9187564039927510933664),(2055,25233956985),(2056,1139546507558756505),(2057,9445746389468392448153),(2058,8621046651157975999391358970568708),(2059,13577312605485356417069),(2060,31133455732201210788593702),(2061,97019248719316160239206408),(2062,93091567993669817861308421),(2063,824246703007793284),(2064,5903647236803349586053),(2066,59152998851747757809397008876540739630),(2067,9445872500154771439775),(2068,76471310414191377426645016),(2069,8301845569623179829383),(2070,1396198901975277621),(2071,15503392855),(2072,8302025738897511932049),(2073,900819986871140377),(2075,14906410425564845744160),(2076,68009715161141307633746065),(2077,105015844151468),(2078,1441255788969713689),(2079,8276169015705240427658534074302537),(2080,96725429056282854917668884),(2081,139103322218524),(2082,1819489987679600669),(2083,9445746396616359248032),(2084,13422485529),(2085,16643711001),(2086,51509349549918677013035279974718914564),(2087,18135842865286575351300104),(2088,633901772974222031897009561653),(2089,11363649245956488470569),(2090,11363649242107862032389),(2091,93997782959210404992327709),(2092,116011228913830),(2093,77380587593335930254500013),(2094,1441187618040913952),(2095,1607818055877165076),(2096,77380144848951916751347888),(2097,108202661339699891323461673),(2100,633898146602645627224366383278),(2101,1035937872303808537),(2102,732933046185504256287144484900),(2103,348491185572767002525676530430427879874601),(2105,113945723119710775861354537),(2106,1085469776657350801),(2107,1040435979809603719),(2108,15237519568273140015145),(2110,13208377720165559361615),(2111,4464530930843183751197),(2112,1720437186975457367),(2113,1720435537103675423),(2114,7464206539121390931488225091780654),(2115,36574286151886227888332841),(2116,1441187618913386543),(2118,1033125767164584837124),(2119,1117015866312949847),(2120,762601591532319595810621988870),(2121,14094280846850437333102),(2123,9187491980684071280797),(2124,140754199961781),(2125,9076766462650871070879),(2126,1032478867289171909012273487901),(2127,589388335077722505852585262766898217631748),(2128,1020137854238716622161028816913),(2129,10201260105),(2130,10201538647),(2131,16644636824),(2132,13423018105),(2133,609136020754357694537387278535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31d434481790fcd 0x186c4ff8a7d04c6 0x1fdc3fe8a9d10f2 0x17e41e087151dca) (w 0x3b0450885468c37 0x3d1c154861b0d86 0x8fc45e877d07de 0xf044c78c570bf2)) (q (w 0x18dc4a48bfd0d9e 0x19141178a571242 0x3408c87051646 0x1dbc09c81430016) (w 0x190c4bd846912da 0x1c9c1af899115d6 0x17140e789530dde 0x4fc49b81471316))) (q (q (w 0x25ec0a3898b18ee 0xd245c942a98c86 0x186e45e844d0693 0xaa43bec7c1132d) (w 0x354481588c48553 0xe241c582e9050a 0x1db43228a570d9e 0x1a6c64f47c18e0a)) (q (w 0xd7c15487c1131a 0x389c00547e7839e 0x2b42508cbf102e2 0x23a4490830b1a82) (w 0x28440ef82130416 0x358c1da803b126e 0x29543b7864312da 0x1df44a989491ce6)))) (q (q (q (w 0xd7c15487c1131a 0x19143f3898b039e 0x1df651989528553 0x2484188821f11d1) (w 0x16f41ff8c8702fa 0x254c324897b1812 0xaa44c9835f039e 0x2e623e0c5d302e2)) (q (w 0x1c542de8ad113d2 0x25b4531869f132e 0x73c4a987050f82 0xaa44c9835f1322) (w 0x279c85047c18ba6 0x1c5460483ff0eb2 0xaa41af81cf12a6 0x8b44cb892111d2))) (q (q (w 0x26345438ab30446 0x1f062e981710f82 0x17143f3cbc11315 0xed42164a118b62) (w 0x1dc44b683ff14c7 0x2482575c1c5131a 0x5b4568807715ce 0x1dc4115898d02e2)) (q (w 0x2bac1868c4712da 0x1bd431e871112f6 0x263c41189d5113e 0x273446c88d111aa) (w 0x25240e789531e12 0xaa460489911326 0x1c141af87c11422 0x1526186854895d7))))) (q (q (q (q (w 0x1a7c4c6896d03e6 0x284457589971566 0x1c143e089491812 0x1f06154899306be) (w 0x25ec0ef8ad911d1 0x2abc0be8a830a16 0x8e427f86669423 0x22641458dff0d46)) (q (w 0x97c7908ed30fba 0xfbc1f983fd070a 0x1f9a508c30d1422 0x302450885b10b6a) (w 0x2acc34f898d12da 0x73c4a98705132e 0xaa44c9835f1322 0x1f0449b84311292))) (q (q (w 0x263c37a8a568fcf 0x254c2118d8d0ef2 0x1c9c1548993039e 0xe14026800a9423) (w 0x105c20c834b17e2 0x24dc3828c9b042a 0x23140054aeb8f82 0xe241c2834b1783)) (q (w 0x27f410b83ef003e 0x1c145088ee91f26 0x2524186835f1322 0x264c3e089370862) (w 0x2bac4b683b50552 0x10c60e789530fce 0x3e7c73547c190da 0x1a7c4c789971812)))) (q (q (q (w 0x1c143e0897b0c7a 0x10c40a3898b0552 0x97c4b6835f1322 0x11341498be88f83) (w 0x1f044c68a870ee2 0xd7c382838106fe 0xa6a149c96d0862 0xbdc4a485d30496)) (q (w 0x194c2e28b7b139a 0x1bd4355898f1e8e 0x2acc3b8899714ae 0x4fc49b82a91326) (w 0x262c09c81430016 0xd7c4c88431028e 0x1a7a125c29312da 0xdfe4b682938e0a))) (q (q (w 0x8842ad8beb12f5 0x23444ea8ad11242 0xdfc4cb8c091cd6 0x254c4b6824b131a) (w 0x262c154835f039e 0x4e40a1800b028e 0x30242a4424b8862 0xdfe4c986491292)) (q (w 0x25ea2a4c6491291 0x16dc0f9855b06fe 0x51c4c582a906be 0x92c218813f126e) (w 0x16de1868ee886ff 0x264431f83ff1292 0x24dc154899306be 0x265c1da8431027e)))))) (q (q (q (q (q (w 0x92c1bf898d1566 0xed453481cf12a6 0xdfc4c68ab3132e 0x4fc4c589370496) (w 0xaa44c98431028e 0x11220e7c1cf12a6 0x562125c2290796 0x35ec5e842a981c6)) (q (w 0xd7e11483d70892 0x428a1bfc20116ed 0x7b44a54431839e 0x1f0650087588ba7) (w 0x1c7a3f3c6e70e2a 0x21742e4486d896e 0x252e29085ee90bb 0x2172508c6710c25))) (q (q (w 0x16846f34a698d12 0xbbc27681d895d7 0x102c3ed4b778aa2 0x2fde270848097d3) (w 0x712619c2f70155 0x20fc40c41c59f72 0x310e2018d0a907f 0x185a674c67f1a8d)) (q (w 0x2c725b3c61916ce 0x1ff267dc8b113aa 0x34b619c87f7202a 0x17c26a8c21d17bd) (w 0x27c43514d7b897a 0x27c6329867f0e2a 0x37ca6c8c40b1905 0x1b9c38a83f9165e)))) (q (q (q (w 0x36662928b7e965f 0x2a6a6d7c7030a9d 0x19fc3f34a9b8282 0x181624386049b93) (w 0x3f926f3c46714a5 0x395e4048b3d1106 0x113a467c339119d 0x1c3a731c44914ea)) (q (w 0x3e3c5294cfb99f6 0x16542c683af0786 0x39ce2e78dc09cd7 0x287273bc5cb1b81) (w 0x1cb2752c4d30d0a 0x3a9e3f888930786 0x26763b985271339 0xf0c182874f0e59))) (q (q (w 0x1d3473588be860b 0x27543298715163a 0x227c45789e71162 0x1dc005474f916e) (w 0x17e416a87389cd7 0x3afe03d8f228e73 0x7dc3988a051919 0x7bc21a47318776)) (q (w 0x16545294ec18616 0xebe1d783c30b1a 0xf2a1e1c26716b9 0x175470943198632) (w 0x1bbc1da8b2696bb 0x71618681c4964f 0x22fa531c30d14c5 0x1e5446483590d7a))))) (q (q (q (q (w 0x194c6c2887b10f2 0x2c647a44ee98dde 0x3c5617b844e9633 0x13ae27584ef0aa1) (w 0x2e9a277c0731a3d 0x278a5d3c70708f6 0xf041ab4d1f87de 0x15f40c84f3381f6)) (q (w 0xeec0fd84348323 0x3e062e58e129e83 0x3e7e28a876d0bd9 0x17e473f8267153d) (w 0x2a7c22a8d2c953f 0x2a54fc3391dca 0x2ca2015c02b01ce 0x39e19c81f701f6))) (q (q (w 0xa451584db0eb1 0x5c07b804113ce 0x2ca46db85951032 0x2ba45ab842f164e) (w 0xfe407387150672 0x36e2014c3bb0dde 0x138c29540e783de 0x27c460888508a57)) (q (w 0xfbc7d7872c95d3 0xbdc227844d0746 0x1c54376865315d2 0x2c9e27b8c0e95d3) (w 0x30a594c10902d5 0x360464440c385e6 0x272c4f48b7085e7 0x1dc45744b578e2a)))) (q (q (q (w 0x36061168fa29823 0x1f742a888491665 0x3b746584b3388ca 0x3e8e1fc80b09f43) (w 0x2e627dccfb30d45 0x20c43f98d350e36 0x2a241c747f3905e 0x186430b825f08ca)) (q (w 0x99c65a82f29513 0xbce6448887167a 0x342c35182631dbd 0x2a744f3889f184e) (w 0x206440f85c10b8e 0x7ac1ff84331506 0x99c59f4cb5861a 0x2d2a69ac3f9167f))) (q (q (w 0x22045894ccf999e 0x89c2fb4b13967a 0x7ac1ff8c609fa7 0x2f4c1558d8498c3) (w 0x27fa7f2c6e90cae 0x231c54e88770c0a 0x3bf2302c5f91182 0xd242234ffb867e)) (q (w 0x236458988d28693 0x54c70f4b138eb2 0x1fcc5b34e1f882e 0x400654e89e70fe7) (w 0xc665e883191801 0x3fa618d8c551fd1 0x15621a6c34d01dd 0x30a2acc1530e16))))))) (q (q (q (q (q (q (w 0x1c2c6aa40c389e6 0x54c10781da89e7 0x1c0c0a08e1283b7 0x2a744f38f129aab) (w 0x1b9c5aa4f138cfe 0x2b5e2858ad696ab 0x3fa2500ca0114e5 0x5046d84fe98ed2)) (q (w 0x40562328616a00b 0x1afe29686bf0a9e 0x3cea811c07f0939 0x13ac62049df93be) (w 0x31062518e2889d7 0x3682714c5c516ad 0x5341c54da188fe 0x3c6a815c70b0696))) (q (q (w 0x2f12196c32d0ee6 0x23344574f1b8816 0x292652486a0919b 0x12a2158c2b10c19) (w 0x2b6a81ac5cb0b9e 0x89c2f74adb8dce 0x419e1fc8f2aa0cb 0x1a5a838c39f2075)) (q (w 0x51470442f185e2 0x3f445cd8cb08d2f 0x3c3c25b880e9c13 0x1d64396872f0b86) (w 0x279c4658e9f143a 0x41ee38a87f70f2a 0x38c00f804b0015 0x10660a08418a117)))) (q (q (q (w 0xae61cc82b92075 0x36b42aa849b1a95 0x119478c8d049a97 0x54c2a985510dc2) (w 0x3c6600984569b5b 0x46e08d811f0f01 0x25b408fc3bb1241 0x42564df8994a077)) (q (w 0x954254845f1421 0x117c3094a118dfa 0x2a22fc6fd04aa 0x429c3cd90a1a056) (w 0x187c312862708fe 0x18943138a6aa14f 0x173475050a7a14e 0xbb413f4ea18306))) (q (q (w 0x2d241e48b4304ff 0x1bf41a1870919be 0x2d0c5a050ada14e 0x2a0a5a0c6fd1e8e) (w 0x7ac48b50af8b8a 0x42ce0a18c16a163 0xd0c83b82ed1681 0x17f438482810c42)) (q (w 0x308c5a04621a14e 0x9fa83bc7091856 0xb0c1e48b4307aa 0x188483b80e30016) (w 0x1bf41a18709215a 0x42cc005427fa14e 0x13ec310c3430f36 0x13ee313897b0c4a))))) (q (q (q (q (w 0x189c27d814d0f79 0x41de2b6890689f7 0x1bf438484fb0f15 0x414310427f84fe) (w 0x13ec31390a889f7 0x9fe312899504fe 0x24ea27dcc3118b5 0x2bea310c8ed03de)) (q (w 0xb4c34e84db0aee 0x208c216875b0eb2 0x12dc45789e71176 0xed456a871518da) (w 0x1a7645889d50dce 0x2da62dc30b1e81 0x1dac7a24f418462 0x2b827a2c21d07b2))) (q (q (w 0x398635e86b31cc2 0x102c3878d8906f5 0x12dc57c4d898dce 0x1b9c5aa872d0d1a) (w 0x1c5439785770e2a 0x22c44ea88bb1046 0x1b9c38788af13ce 0x1a363f38bc509b6)) (q (w 0x3aa257cc15f085d 0xabc39650a79f02 0x423a856c3b9085a 0x1d947f14e059c0a) (w 0x17562ea8d54a11f 0x40e25a8c21f16a1 0x1bbc7814d558436 0x326e3828c9a9e07)))) (q (q (q (w 0x39da4fdc15313f5 0x86c6cc4e778a6a 0x34163858d049b33 0x169a5a0c4151681) (w 0x1da462845a78de6 0x28fe3778a3e98a3 0x76a72fc1431cbd 0xce401c41db882e)) (q (w 0x8361068c1a8073 0x33725eec77317b9 0x1c2c5444c1b94ee 0x4b6377812c9513) (w 0x33763b9822f03a5 0x8bc66e857b1489 0x16b285ac7732073 0x145427a50b78946))) (q (q (w 0x2b6c1598b0aa173 0x22ec3ca86e7077e 0x2c7285dc8b113aa 0x1b9c4498ea70b2e) (w 0x1fb442d84a10e2a 0x1c5c2bb872e8b2f 0x3a747258d508fdb 0x31745178de890b7)) (q (w 0x2c760cb89a8945f 0x3a9e2d183e5036d 0x27d2671cce30515 0x2a4fac6ef0782) (w 0xe4c1bb50bd828a 0x4341b34395872a 0x26642b1897ea17f 0x372e2cd8dcaa183)))))) (q (q (q (q (q (w 0x34b4009800f143d 0x99c3ef8b0b051a 0x3e11f85f90672 0x35b40b980210015) (w 0x34b61118367143f 0x2f7a6dcc1fb1b71 0x34ea6bdc5d11af6 0x2f947544d3b8a4e)) (q (w 0x89c2d190c38bee 0x431e2b68982a18b 0x432628b85cf0bdd 0x42ba865c5cb0951) (w 0x255438850af87fe 0x17c425e85f492ab 0x42ae85586d6897b 0x3cec2aa883911b1))) (q (q (w 0xfe436186bb0a5a 0x80418882da8d87 0x15ec85b85da9073 0x2ca285bc5f50bee) (w 0x3bd477e4b298116 0xcfc77ac30d19fe 0xbca866cc9906ee 0x200c1bd50cf8cfe)) (q (w 0x220c01c48039722 0xde4146880900d6 0xe2868c23f0fbe 0x201453b84c301fa) (w 0x434e40488830fc6 0x34e25dfc343177d 0x166c2c250d595d6 0x99c76941838306)))) (q (q (q (w 0x1e0e62b8782a1af 0xa34145830f00e9 0x43661858d1080eb 0x120a86dc3a3168d) (w 0x32dc52344838c5a 0x406286ec6eb1616 0x338438786b70d6a 0x4147e346b784ce)) (q (w 0x385280cc343021a 0xd0c5614e15828a 0x278620589e09587 0x39a86fc7791c89) (w 0x2a561fb870f152a 0x365637485f91b29 0x2b62870ca9d1871 0x20ac6754ad98456))) (q (q (w 0x98c30c4ceb8fde 0xcfc6db46838d06 0xbb445e50e38752 0xc9e193907485db) (w 0x42aa5f1c21117c5 0x350479850758d9a 0x350637683b90606 0x3942461c0a11185)) (q (w 0x439623d90ab8b9e 0x1d2a873c1092041 0x160c27946cf8d9e 0x4c00d8888a1d3) (w 0x3384692837a8027 0x22ec59e83f904ce 0xfdc0f78a9899c3 0x43b608c8d88a1d7))))) (q (q (q (q (w 0x36ea775c4ed1dd5 0x2e4a877c347020a 0x38d45dccfe91772 0x8bc37d83d91e9a) (w 0xf6437d8bb89c6b 0x1f94671432b8656 0x378a37dc261167a 0x2d0c4a94bb98782)) (q (w 0x3fa626b861699c7 0x2cd2878c3d912a5 0x39845894b358966 0x12a2730c3f904ce) (w 0x1fa2739ce771ce6 0x1fa638e833f0806 0x1e2a555c7671555 0x3432879c6cd0da6))) (q (q (w 0x1d6426d8a531f0e 0x36840054d0d9392 0x2f565ea8b98a1eb 0x3fea87bc653111d) (w 0x1fc6b24ffb8682 0x31ca87ccfab1acb 0x1a7c1ec87650c22 0x31ce41984708c23)) (q (w 0x11046dd81671389 0x1c1484c8343087a 0xf64195844ea1f7 0xf6603783148657) (w 0x2b76377871515b9 0xf62868c26721a1 0xa34157877b1762 0x253c3ef90d3001e)))) (q (q (q (w 0x99c19c823f1fb2 0xf66400872a855f 0x1cae19c90d30fb5 0x393a5d8c637131d) (w 0x36ca3fdca3f0ff6 0x284e19c89f51426 0x40bc09290d11321 0x25244c5898f0672)) (q (w 0xce48684e4f92b6 0x60e2e68182a05f 0x1a2c13582d105c1 0xb82168c40905ae) (w 0xb5c345826b19ae 0x408c00542d78812 0x2a170ce0108ee 0x408e0d68e871c2a))) (q (q (w 0x408a868cd6d0015 0x14dc43550d3842a 0x2fc4005834b1c02 0x21ae0a38e151c5e) (w 0x1272298c33d0a61 0x1aaa02dc05b009a 0x1e0c58c4e1584ea 0x3d1c3858d03070a)) (q (w 0xfb41cd88bc8f07 0xd247ee439b98ae 0x22ce4598ada8693 0x179c2668651132e) (w 0xd241d1839b1832 0x116c7ca862d003a 0x173c2e5854b0952 0x3d1c323870b0a46)))))))) (q (q (q (q (q (q (q (w 0x7a43b98b230f06 0x131e263867a88b7 0x18b417683430735 0x1dcc0f4843f0d62) (w 0x16b455342ed8a46 0xe6e34c84a3094e 0x13d623a85cf09e9 0x17b42c38cfb132d)) (q (w 0x19bc27a84a90b96 0x2f41cd86b10ca2 0x8c421d8f47082a 0x1c2c0028bfd0692) (w 0x26bc59187731aa2 0x191c291862d03d2 0xb1c1cd86b08cf7 0x7a47a38415086e))) (q (q (w 0x186a21bc5230ee6 0xe6a21fc31b087e 0x7a435882ed0542 0x1dcc226870b0a46) (w 0x131c22d8a0c85db 0x7a44d78773058e 0x10dc21f82ec8737 0xbb6591870b0ee6)) (q (w 0xd2417686390735 0x1dcc323862d0e16 0x10dc31c867a85db 0xbb63168b2305da) (w 0xe6e37583c11165 0x3e5221bc501120d 0x128c002808b0906 0x35fa21fc2ed1c16)))) (q (q (q (w 0x40e4705443b8876 0x8bc705445b8ee6 0x17dc59185ac8907 0x148c3b9845b0906) (w 0xbb421f845b83d2 0x12c1c242ed9326 0x116c4c9404b809a 0x116e7c084a8887f)) (q (w 0x5345d68f811a71 0x155c25444838e16 0x131e38581551cee 0x131e26384830015) (w 0x10fa30dc5cb1419 0x41a221fc2ed098e 0x3d1c20a8b930cde 0x41a2263c4a30822))) (q (q (w 0xa84192866f0c5a 0x1dcc0f48b230f06 0xa8666884a30a46 0x382a33dc1431c15) (w 0x19ee33d800b0272 0x318c48385db19b9 0xa1245ec4a50946 0xe14005832510c2)) (q (w 0x1dcc70b8fe7089a 0x382c10e84170c8e 0x10fc150867b117a 0xa864bd899305da) (w 0x254a176cf0314a5 0xacc1ab43259a5e 0x10142068a52887f 0x218670082848cf7))))) (q (q (q (q (w 0x22f6719800b1b4a 0x2bcc02d8c4108c5 0x51c1c58c23117a 0x42fa02dc3430e16) (w 0x1444246425184a2 0x308c45e805b08f2 0xd0c38581470716 0x2c645a18b4104a2)) (q (w 0x51c64e8c23138a 0x254c48389bf0e16 0x16e150897b1326 0x16a45ec5931241) (w 0x2184005405b8ad6 0xa8402d898c90c3 0x146c31684c680b7 0x17642889060898f))) (q (q (w 0x18b455a849c8a23 0x840178d270d62 0x34640d582cb04b6 0x18e43a287210926) (w 0x10445c984c7082a 0x1da47a3866d0d92 0x3efc27989be8357 0x241a12dc769158e)) (q (w 0x263412d82cb8ad6 0x10445c984c70542 0x1b344c9897b0ed2 0x16c1a782a10356) (w 0x3d1c33686c912f6 0x25ec32389930ed2 0x6ae20a8c551326 0x23f4486823f1b09)))) (q (q (q (w 0x1046165898c84b7 0x4e421d44938542 0x31442be818b0012 0x2e4c36386d116b6) (w 0x124c68c84470692 0x264c3b481ab14b6 0xd264c9897b0c5a 0x3b0a21dc56b1319)) (q (w 0x2434487825b19ce 0xd2418d844684b7 0xd264c987690356 0x361212dc6eb04b5) (w 0x21d42ae899b007e 0x26444c6870f1162 0x22c577403f8dd6 0x1b8c19b834b0016))) (q (q (w 0xe8c375873b0e7e 0x124e38581470bfe 0x14441c4857b09bd 0x51c6ab8493098f) (w 0xfc38590e90b06 0x1da412d8fe71a32 0xfe62a862d0636 0x3f9c8748147098d)) (q (w 0x96e385831b0ed2 0x306c66c82690515 0x225477284b50676 0x22ec45887e50f2a) (w 0x2434487823f1d86 0x96c4df431b91fa 0x18b401f86510636 0x1c9c4bd82a10876)))))) (q (q (q (q (q (w 0x315416683a30356 0x18e402d89930692 0x25ec323899312f6 0x205c207403f9326) (w 0x7ac68841ab8f32 0x1640ee425b80e6 0xc6e0e7890680b3 0x7221a4c569120d)) (q (w 0x28bc49b440f8ec6 0x10c44bd44939316 0xc3c0578f348863 0x12d61ff8aa0815f) (w 0x3682263c5210bed 0xee43f844df82a2 0x146e59c89528a23 0xd7a2bdc31b12b5))) (q (q (w 0x25221afc6f70ee2 0x429c2f7457d9b1a 0x263a2c1c5d102a6 0x1894319896d0afa) (w 0x23a428480ae8afb 0x8a4318831912f6 0x194c11f857d0ee2 0x18944ad857b131e)) (q (w 0x2c1a18cc6331292 0x20743f0906d044e 0x30a41f7896d1dfe 0x8dc16083a3079e) (w 0xd0c587836b115a 0x15f637b863106be 0xd7c24983a31a55 0x53c4b6878d189e)))) (q (q (q (w 0x15f43c68c1702aa 0x254c1a1835f1292 0x18cc4ad86250632 0x2ce218cc57b02ba) (w 0x57462682a9188a 0x124e64d896c86bf 0x44442a8b4312d9 0xd7c15f849301c6)) (q (w 0xc642bd815d0c66 0xd7e4ad86250686 0x2d0a249cba112d9 0x3e5c4b68159057e) (w 0xdac6b88007000a 0x18cc380849306be 0x18941a1857b02ba 0x24820acc6f712b6))) (q (q (w 0xa2c3f1881f170a 0x2de411b838704be 0xd0c37b8727161e 0x262a15fc30d0846) (w 0x187c561435f8862 0x10c62e881530aa2 0x25ec49b83ff04b5 0x2e7c1f5425b861a)) (q (w 0x10c412d825f070e 0x108c1a1872706be 0x1bdc3188159057e 0x256c380857b0632) (w 0xfae0fb892084b7 0xe2c1f7825f1a22 0x96c08880e318ce 0xc3415f897b00e6))))) (q (q (q (q (w 0x15ec0ae870102b2 0x256c31883430632 0x330a088c6331292 0x363448e41599196) (w 0x32944c7425b924e 0x4444a989211292 0x44631986250632 0x256a15fc5d11b99)) (q (w 0x264c08889971566 0xc6620a8c288223 0x251a218ccd121e9 0x36344cb44938ad2) (w 0x2a8a2ecc98f0afb 0xa06218800b0502 0x247a218c1ed12a5 0x34dc2bd461f990e))) (q (q (w 0x3ae247ec631102f 0x251e19d83a507e6 0x115a517c65317dd 0x157c18d4a5b966a) (w 0x21d44ea8b0c9547 0x151a55ac6530dda 0x3ec80145478912 0x23f44c64ac78766)) (q (w 0x84c7f941118222 0x2f8c25448fd8122 0x2bce376898e95df 0x3fb2088c62b0221) (w 0x1e344904b0783d6 0x2c662d18fd2961b 0x2ce60b590e71cd5 0x8fc2618dab1ee5)))) (q (q (q (w 0x2d6e6b789529687 0x1bc432983c10e65 0xfc61f890e28e67 0xbb25bccfab02d9) (w 0x1e540ac42ed96e6 0x2e4e5d28cca82b3 0x17c1d18f150f89 0x1f943ca81731dca)) (q (w 0x3dcc5a1887b01e2 0xfbc619487b847e 0x22d41d18449089e 0xfbc3c885469687) (w 0x11247518f250a5e 0xefc1d687eb14a6 0x22d434386850746 0x21ec22984551686))) (q (q (w 0x254c19c8949045e 0x25ec08887110dee 0x6d222ac7710e02 0x12a419990710b42) (w 0x24842ba842105ca 0xeb45298449089e 0x1a141d183bf0782 0x2e9c5a188b50d0e)) (q (w 0x114c22a898b1dc2 0x1bdc4a9833910f6 0x25244c7897b0d9a 0xdcc380822f0e22) (w 0x18c431586250222 0x263431989070ee2 0x265a0dac62b1326 0x6d638081b50d3e))))))) (q (q (q (q (q (q (w 0xcce1bb8ffb06f5 0x1c6c34386852049 0x28a43ae8cf50d72 0x206c43a881913ce) (w 0x4441fc896c88ab 0x1e4637b87108a8f 0x254a2a3c1b50a8d 0xce416e47918f22)) (q (w 0xbe475c866285bb 0x203c57d888b053a 0x1d642bb84b709b6 0x236456a872d1456) (w 0x125214ec2dd1196 0x3ad4758447388e6 0x3ae41d98920892b 0x3c144c789490672))) (q (q (w 0x2772407c22d0446 0xecc8288ddb2086 0xc344c78eb90746 0x1bcc4c9880f1292) (w 0x255419c86250c56 0x44439387010ec6 0xce438a829c901f 0x2a14ec6ef076a)) (q (w 0x42f45a5487b9ad6 0x29645388d2c9117 0x2b241d183bb2076 0x1bdc1a7830d131e) (w 0x265c11a81111292 0x18cc0da8547101e 0x2556483898d0c4a 0x77c59e902d02d9)))) (q (q (q (w 0x194c45f8b2b1196 0x401c07886ef0e2a 0x9940f14afb876a 0x28ac79d8b1f0d0a) (w 0x236406f884914ee 0x34fc40c881b1196 0x37e1868a6305ba 0x1bbc8038afb129a)) (q (w 0x25544a98339076a 0x1c5408882350c4a 0x151c4c6880f132e 0x37a2a3c633120e) (w 0x401c37783390e2a 0x151c4b640df876a 0x4c484841b5836a 0xce459e87950df6))) (q (q (w 0x4ec5a54547847e 0x367c490480f9116 0x4643ca84c301e2 0x222e19c8b3d06ee) (w 0xe8c1e08a370889 0xc3c5174955916a 0x1bb41158a3711be 0x2c23f848c95f7)) (q (w 0xc3c46f8d59157e 0x11141eb8917145e 0x25544a98afb1d0e 0x250449789350a0a) (w 0x2556376853b0bba 0x366c005804903ad 0x5045f884191d0e 0x330c4c94abf842a))))) (q (q (q (q (w 0xce41ad87951196 0xe8c0788abf12a6 0x17540a0844502da 0x18c43808955042a) (w 0x6d431586330222 0x130c4a445d58dda 0x272446c87950672 0x137c026839c92ab)) (q (w 0x254c743800b08fe 0x203c07885b112aa 0x50420c8bf102da 0xbc449b84df842a) (w 0x18ac319870107de 0x275417642f18222 0x226c34285890b1e 0x1a9c5568c0f14e2))) (q (q (w 0x194c3768715145e 0xbb4282897a85db 0x264c10a816d05ee 0x2fc4204880f0b62) (w 0x24dc10a814109be 0x1c0417885d505ce 0x44431586330c62 0x50466342e7836a)) (q (w 0xb9c23d893705db 0x31c4445895285cf 0x161c2c989211292 0x236420586250c66) (w 0x4440da82e713a6 0xbc45ab899285e3 0x44431582e70b7a 0xb9e312898f036a)))) (q (q (q (w 0xf5c7438c0521a1 0xbc61108ab90216 0xb9e84782e7132d 0x6d226fc63112f5) (w 0x137e4c584df0ab6 0xb9e483896d05ce 0x254a2c9c3f90539 0x356486845d59b76)) (q (w 0x24f2445ce870216 0x222c4a98d8d0c4a 0x250449789171c82 0x77c26f863311f6) (w 0x24be0da82e703fe 0x37c4a6c6531299 0x16c41fc8add0c4a 0xed40888633101e))) (q (q (w 0x96a4aac4df05ce 0x18cc87389190c4a 0xb9c0ff81df0846 0x1894477425b836a) (w 0x255412d88e11b1a 0x81c26f86330282 0x254c48382e7036a 0x108c0da85dd21be)) (q (w 0x96e26f872705ce 0xfe4722829d12a5 0x24bc12d89510ef2 0x177431981110c2a) (w 0x1c9c1738423036a 0x164c4a9425b89be 0x254417381110c2a 0x177486f429d8c66)))))) (q (q (q (q (q (w 0x1c9c1738423036a 0x2caa48cc4df11c3 0x1c5431280df129a 0xa741da86ef07f2) (w 0x444319891912a6 0x6d206fc25b05ce 0x238417380df0efa 0x23a206fc62b09be)) (q (w 0xcc44c5425ba0ce 0x37c4cb429d836a 0x11562de845481bf 0x27ac0da81191c86) (w 0x212408882e707ee 0x368404b44df9032 0xdac10f80210dc2 0xf945f9816d02de))) (q (q (w 0x1bc422a477d8de6 0x10cc26f877d12a6 0xb9c0da83f703e6 0x37c4f581110c66) (w 0xc344a44455926e 0x115631982e708aa 0x3dac30184910521 0x254a248c30d0a0a)) (q (w 0x25ea26fc21f1116 0x207c3f0889f0922 0xfdc0f98433103a 0x25241868111036a) (w 0x24dc173863313d6 0x1156315899308aa 0x15fc3bd8c7f14a5 0x228c7b5865507f2)))) (q (q (q (w 0xec41d2884913ce 0x1f1455b87dd0fca 0x141408882e7061a 0x18cc4a489eb036a) (w 0x254c02f823512f6 0x504105877d02d6 0x37e06f863308aa 0x1ecc0bb817b1d21)) (q (w 0x128419f83a70fd2 0x31fc7b586551dbe 0x207c42489e7113e 0x1a1c34288191036) (w 0x24840ff81c50866 0x141429d811107f2 0xb9c18689eb036a 0x18cc4a480df046a))) (q (q (w 0x13fc79640df92f6 0x1acc35c86a70c0e 0x31fc5148cf51dbe 0x1a144f38875113e) (w 0x206440d881f0d0e 0xfe418684331506 0x5ec0ff892082f7 0x44411a89eb036a)) (q (w 0x2854490445585ce 0x203c08689530672 0x37c08884550b62 0xb9c18689eb036a) (w 0x3a6c5144455846a 0x279c43c8c7f0afe 0x130c2d887f70ffa 0x1bc411f894707ea))))) (q (q (q (q (w 0x4244a9880f0672 0x4441fc84550216 0x27ac0da80df01e2 0x252411a82e7061a) (w 0x18c4483829d0c66 0x42e10088e881bf 0x37a0dac1ed1291 0x37f424941eda182)) (q (w 0x174c4cc41ed83da 0x263429d81b4846b 0x263214ec63301be 0x189429d8953036a) (w 0x26320dac0df0c66 0x6d411a82e78abe 0x18944a9863301be 0x25ec2b180de836b))) (q (q (w 0x1cc449042358c62 0x263c25486530b42 0x89c26344558b0e 0x124e11390c28923) (w 0x37c2cf8455132d 0x131e290906488ab 0x252a2bfcb590361 0x16c4254821b08aa)) (q (w 0x48467a8f81126e 0x32648668ef50232 0x207442489e70fc2 0x1c0416d8d111032) (w 0x4441fc80df00e6 0x15fa22ac30d131e 0x333c263810f013e 0x248449b8cbb0ba2)))) (q (q (q (w 0x11540ef81f703d6 0xb6a22ac99301be 0x1d140ef86511f72 0x265c3b18b05016e) (w 0x13c433e86930156 0x154408c880304be 0x2e9c23d85cf0db2 0xfe437b80df08aa)) (q (w 0x264c186898f0222 0x13743cf80b2816f 0x33c3bf8cf50242 0x326467f8ef5219a) (w 0x21244f387e10f4a 0x207440f826504c2 0x142441c8d111032 0xc3405b88e90402))) (q (q (w 0x262c1fc8993131e 0x44406f897b00e6 0x18c411a896d0c4a 0x18cc4a481b512a6) (w 0x6c404f85288167 0x189414e40b796b2 0x1bdc38087110ee2 0x1894388877103da)) (q (w 0x1bdc06f87010166 0x18ac31889530c66 0x22fc1d78cca8167 0x194c6b041b18e2a) (w 0x7b60fe88f2836b 0x9c20fec6851125 0x18c469b429d874a 0x1c0438842db81be))))))))) (q (q (q (q (q (q (q (q (w 0x15a45f343af8de6 0x131e7e085f688ab 0x13761188f411d52 0xb6c4c68763075d) (w 0x15fe10e8d7a875f 0x1a9a2e9ce490bed 0x2522301c88f095a 0x18c44bd80730c66)) (q (w 0x330c245463181be 0xf9c31589930e2a 0x333c511800d0a5a 0x47409189370ba2) (w 0x37c30a81190242 0x2cc37781110672 0x264c2c387328247 0x149c2f8898f047e))) (q (q (w 0x35442e886251292 0x24dc47487710c66 0x7dc0f081f512da 0x262c091816503be) (w 0x1ee44658631131a 0x1ff43ff879510f2 0x265c4fa83c10fee 0xebc088833905b6)) (q (w 0x48e05980df01f6 0x2ba0fac3290449 0x12442fb88e909ee 0x2f9406f84a91976) (w 0x18cc4a487710452 0x161c59340af9326 0x3d0473885f5188e 0x264c32980af0b9e)))) (q (q (q (w 0x8a43b886ef0c56 0x2cc3198949047e 0x18944c68921131e 0x3f52057c3af132e) (w 0x331459588cb02be 0x263c4c98653200e 0x18ac4b683b507f2 0x1bbc06f81110e2a)) (q (w 0x2bc05983af132e 0x262c09182db0c4a 0x3ab43f540af846a 0x2ce19c8a3f1ba6) (w 0x19fc83e8fc30361 0x27a466140df8e2a 0xd6a091cf090223 0xce40148ad50332))) (q (q (w 0x58a0afc3bb0dde 0x2dec0d8c045059e 0x3c0c1228cea844b 0x36147e18d7919da) (w 0x1bbc43a867f0ca6 0x23444ea871516e6 0x12bc76742359e12 0x3fda122c6a30d4e)) (q (w 0xaac78742db87f2 0x20946c286a31066 0x279c43b889f16ce 0x230446388c909a2) (w 0x3b742fc8ccb13e6 0xca638a86530cfe 0x17b42fa82230b59 0x2ba21d7c4a70946))))) (q (q (q (q (w 0x3a21f3c771045e 0x20fc6f4448b8ec6 0x52c2a944af87fe 0x102c773414b8a6e) (w 0x13fc80044d19b66 0x194c5b889f31182 0x13fe38a85f90cfe 0x163c2f08a490fe5)) (q (w 0x17e47848ef109fe 0x13fe33f86530e2a 0x2f32296c0af1321 0x189618486570486) (w 0x13ae69c85d709d5 0x12422ebc7031751 0x119460144918b42 0xf5e1eb89528c57))) (q (q (w 0xda2252c4a513b9 0x332a318c25307aa 0x13fe37684ff13d2 0x254a319c1411b39) (w 0x102c4f142c38586 0x1c0623a82ec8d27 0x181a399c4751c0d 0x277a3bec6571f6e)) (q (w 0x22ec4578b3d13ce 0x173c7cf479f87f2 0x1fce28f8aaa8f67 0x254a3c7c6ef0f1d) (w 0x84c810480398ce 0xd1e1a389529073 0x1a9241fc85512a5 0x2e5a42ac68719a6)))) (q (q (q (w 0x151c4c788798c72 0x254c2ae898d2086 0xcae3b4832b1292 0x18e4445cec3131d) (w 0x14ec19588bb0f7a 0x223e32387bc8657 0x2634543832b1489 0x4102195c7690846)) (q (w 0x124a3b4c1f701f6 0x248438684230eee 0x2c3405a8b629193 0x7346d848e19242) (w 0x28c75f8e0b15ce 0x64c82190310952 0x1d8c4ca85d10436 0x1ef42e68ea91632))) (q (q (w 0x3aa458c8763132a 0x29aa0e6c5cd0ba2 0x149475487631622 0x410c0e685ef0be2) (w 0x254a0e6c1930436 0x9244a943e187c2 0xda61b489528493 0x254a1b6c36d12a5)) (q (w 0x27144a9438d871a 0xdae1b589529233 0x254a1e4c3c912a5 0xdbc4a943d587aa) (w 0xd9e1b3895286df 0x254a497c9c712a5 0xd3c08a410f821e 0x41e0838952822b)))))) (q (q (q (q (q (w 0x254a082c10512a5 0x1bdc4a9410d821a 0x1bfe1a786fe8def 0x254a37ec6fd12a5) (w 0xd0c4a9424d849a 0xfb61a783ec8687 0x254a1b1c36312a5 0xf444a94345868a)) (q (w 0x93e127895287a3 0x254a129c25312a5 0xd3c12e425584aa 0xf961f2895284bb) (w 0x254a1f1c3e312a5 0x29fc4a9494b9372 0x254655c8952929b 0x254a4aacb3b12a5))) (q (q (w 0x2c6c4a9499998ca 0xf3e1e789529373 0x254a4e2cb0f12a5 0x30144a949c7988a) (w 0x215e42b895293bb 0x254a4efcb4912a5 0x1e2c4a949e9960a 0x27ae61189528f17)) (q (w 0x254a50acbc912a5 0x1b2c4a94a23983e 0x28be64889528d97 0x254a0adc15b12a5) (w 0x34044a948ad915a 0x29fe68189529493 0x254a55bccef12a5 0x32744a94ab999be)))) (q (q (q (w 0x2bee679895295bb 0x254a582cbf912a5 0x313c4a942198432 0x6b60d68952961f) (w 0x254a58ccd8312a5 0x361c4a94b1b9c72 0x29865308952964f 0x254a52fca5f12a5)) (q (w 0x39144a94b3b9bda 0x2d2671989529687 0x254a1b2c36512a5 0x38344a94b4b9c06) (w 0x2dc6718895296af 0x254a5bdce2d12a5 0x3a1c4a94ba1995e 0x2ea66ac8952974b))) (q (q (w 0x44a5e4c34f1d01 0x3b1c4a94113869e 0x1e6e3cd895297df 0x254a1a7c34f07d1) (w 0x3d344a943e9984a 0x2ff67a1895297f3 0x254a601ce6d12a5 0x31c44a94c059e6e)) (q (w 0x307e7cb8952981f 0x254a611cc2b12a5 0x1d244a94c259ae6 0x30a67bc89528e93) (w 0x254a615ce5b12a5 0xaec4a94c339eea 0x306660c89528577 0x254a5fdcbfb12a5))))) (q (q (q (q (w 0x3db44a94a3d947a 0x31367d48952988b 0x254a627cfb112a5 0x29644a94bf397e6) (w 0x2a46548895294b3 0x254a628d01112a5 0x169c4a94c579c76 0x319681489528b4f)) (q (w 0x254a633cca112a5 0x2f744a94c719926 0x324684c895297bb 0x254a637cc6f12a5) (w 0x2e8c4a94c85990a 0x2d065a089529747 0x254a649cf4512a5 0x28444a9445f88be))) (q (q (w 0x1e363c689529423 0x254a13fc27f12a5 0x2b0c4a94c9b9d4e 0x327685f89529587) (w 0x254a5dfcbbf12a5 0x408c4a94ca1a032 0x32be87d8952994b 0x254a663d0d312a5)) (q (w 0x43cc4a94cd99c6a 0x946128895299bf 0x254a586cb0d12a5 0x18444a94ce7a1de) (w 0x2afe55f89528c23 0x254a178c2f112a5 0x23844a946318c62 0x254e296899491c3)))) (q (q (q (w 0x365a675c30f1111 0x170433d4b6b96d6 0x136c42e467b8b8e 0x33be38a87591392) (w 0x227c45789e71d49 0x101c3f74cf3916e 0x1e1c3d781330802 0x8e41ab40038006)) (q (w 0xde43bd8eec8267 0x100c4ec44018672 0x1ebe07e901c880f 0x8e458a84030801) (w 0x1f8c2778401847a 0x34063fb87fd1092 0x16c427b836114e5 0x340e33f85f10bee))) (q (q (w 0x3c041c98cd31e0d 0x2754459874d0d46 0x1f9c45b889f1162 0x3c4445789e7143a) (w 0xe4e38a86e70e1e 0x2174202840d0b2d 0xa12206c5c10b8e 0x5c41c588c5052a)) (q (w 0x1dac6ed9046852b 0x23163758e208b2f 0x48c33f853d13fd 0x32343c7881a8a7b) (w 0x34666d58f329a23 0x89c17182eb01b5 0x2f942e94d2b879e 0x3c822e9c7c71976))))))) (q (q (q (q (q (q (w 0xea42884d2d8b6a 0x11dc6fa82e08a23 0x3bf4033878685c3 0xefc1218ee880cf) (w 0x34fe11781ac9a5f 0x15526abc6530725 0x39cc0ab8f811a72 0x1c3c3c788b082af)) (q (w 0x21626acc0fb0782 0x167c69c48598e2a 0x40ec6f04d618b32 0x25226b5c4231242) (w 0x2644323870f19c2 0x15440a9895b0c5a 0x25b44cb90d50dce 0x26543b987670b36))) (q (q (w 0x8448068bdf0bde 0x1c3a2cdc5230ba2 0x26544c889af19c2 0x1744321862d0c72) (w 0x35226b7c7271292 0x23a44c8806f0616 0x1d9c2fa821b0c5a 0x17440fb8d6f132e)) (q (w 0x25242cd89210a46 0x26541fc86b69a93 0x119423b900d1322 0x35244838a9b042e) (w 0x35426a4c9490ba2 0x23a26b7c5230ee6 0x2d5462d85871b32 0x1c3c45d882318b7)))) (q (q (q (w 0x265c4ca903b0dce 0x384c69c8aab0c86 0x256c38581530aa2 0x148c2e889491a92) (w 0x35bc4b6859b1242 0x2f142c68a689557 0x2d52534cb550fce 0x29a61dd8a690b2a)) (q (w 0x2d5445987ed10d9 0x1b9c38788b113aa 0x2c1368f9a9a93 0x11f6232847d1872) (w 0x2a7423e82ed20ed 0x1854604859b12f6 0x1fbc49083b5145e 0x17e445283410752))) (q (q (w 0x42b424f8f010cc6 0x22c44ea88bb1046 0x17242bc867f111a 0x29a46a4851110c6) (w 0x6e429d85dd0d16 0xfe45e287e70d12 0x1b9c38788af0e2a 0x12a42d08de488fb)) (q (w 0x218c2e4857508fa 0x24841088d490a22 0x3024344868b14d2 0x6e42ee87e7178a) (w 0x18541fc85d10a76 0x127e1088e8a88fb 0x3aac4a48ef71835 0x22bc1fc8a9d12b6))))) (q (q (q (q (w 0x12ac7618bc51162 0x18e425483b5131e 0x17344c5899512da 0x265c3b687730b62) (w 0x3cfc52285ef16fe 0x85c6f884850a46 0x29cc74f8ed48cc7 0x279c790907d19ee)) (q (w 0x1c3c31288af153a 0x3aac4ad4c398de2 0x273411a89491a93 0x30e44b64d71890a) (w 0x265c3b1876b132a 0x2dfc2d8898b1ae2 0x392c25585f70bde 0x264c10b8df10952))) (q (q (w 0x198e30a86631812 0x265438783110c9d 0x122c27b88e912da 0x198c2f7900b1bbe) (w 0x264c30a8c09042e 0x12b4350448b8de2 0x195445b8d95113e 0x26544b68c390e1e)) (q (w 0x1c043b1876b1316 0x185460482171972 0x264c6b889970de2 0x198c2e6848a895b) (w 0x35c44cb84ad1f82 0x352432544ad9326 0x2a744ff85451bee 0x1c3c45d88af167a)))) (q (q (q (w 0x1dac4c5899512da 0x3f0465c87010ec6 0x185460482170916 0x263c25685b10de2) (w 0x3304049862a8917 0x2a7443b894913fe 0x2304463873709ee 0x18546048ccb13e6)) (q (w 0x18ae4c986530e2a 0x27fc00d84d70d89 0x12cc43a8a9d1b0a 0x1a844e8889b1132) (w 0x161c2bb85ef09ee 0x122c4cb86530c56 0x17e437884ad0b62 0x264c10b8485131e))) (q (q (w 0x263a245c6151812 0x190c31b897b20c6 0x25243b38b431316 0x41bc4c744ad8c8a) (w 0x190c510863712f6 0x1ec432289490ece 0x3df482844b3932a 0x253c00790570616)) (q (w 0x25b43788267163e 0x12cc4c581c900ba 0x25243b38637131e 0x39e2259c9950c8a) (w 0x2b844748aa50b62 0x2cf446a83f91b72 0x221c44189211046 0x33642568c5112da)))))) (q (q (q (q (q (w 0x252413384b30f22 0x12b63b389950c8a 0x2a741ba86c1194d 0x12ce45d88af167a) (w 0x922bbd0a512a5 0x5c45a985f503aa 0x16641728e4b00fe 0x3d5c22488571692)) (q (w 0x293c8788bf90576 0x1dac2ee8423150e 0x30dc80984a883ab 0x22ec59e87cb126e) (w 0x2f640ea86eb0e1e 0x15844bd8577150e 0x254c4c885dd1316 0x45a0eac76b0846))) (q (q (w 0x1745d385570a6e 0x33ac11f8afa822f 0x7c4a4898f1766 0x18d4313805f0042) (w 0x23a43168f951326 0x11dc3b58e9d09ba 0x378c1de80ac8aef 0x20144058a770f92)) (q (w 0x248409085011b66 0x43c41b545998816 0x3ac2cc864f949e 0x15c29b8bab1436) (w 0x14642f685b10aee 0x45c7e084a90956 0x137447480bf0452 0x216c23b8e9d126e)))) (q (q (q (w 0x2644383876b06e6 0x254c0ea805d120e 0x45e2ee89be817f 0x262c4c68c4d2149) (w 0x265408b8649132a 0x223c4ca41178c92 0x15de308899489bb 0x17144df8b3f017d)) (q (w 0x26fa2ccc53b0816 0x25242cc89371926 0x15dc4c9853b022e 0x33d463f90848b33) (w 0x1a1434389e7113e 0x3b0c55788af116e 0x263c31a8949188e 0x189c4c988e90a16))) (q (q (w 0x16f4205822b0aee 0x24dc2118ca5150e 0x198e2cc898b198e 0x2a4c4a486411115) (w 0x29cc55888d3061e 0x23a428586631322 0x2a1c115840b0b7a 0x262c6638ca5126e)) (q (w 0x264c21185770b32 0x2a1c45e84fe8b33 0x108c2428993194a 0x263c04989510a76) (w 0x37bc76146638c8e 0x10642a889370b62 0x263c0a2807f08f2 0x1a6c242805b12b6))))) (q (q (q (q (w 0x4382362c643132a 0x3b0c2aa88af08ca 0xd1c29b8b4b0d8e 0x5ba42bc98f0276) (w 0x215c005808b21da 0x1b145a48633126e 0x256c331894904ce 0x265434d848500b6)) (q (w 0x117c054405b8c86 0x88411583d50592 0x11741b380310d96 0xc612a81ad0116) (w 0x40bc2188ba31319 0x14ec05789910242 0x2a1c73d40a98c02 0x265c590800f129e))) (q (q (w 0x2d0c34f86e50672 0x99c054890714aa 0x2644381876f0846 0x19144a48bb1015e) (w 0x1b841a38156801f 0x99c6c440a98daa 0x191c4a4862d1322 0x10420abc9370242)) (q (w 0x318c0ae82c988fa 0x117631189908823 0x225c0398cd71999 0x25ec59e87e513ce) (w 0x22bc26d83b90752 0x1f9c3468aab1176 0x10c44c6870f178a 0x2524208859308ba)))) (q (q (q (w 0x318c29d86e70d36 0x166c609441187f2 0x208c6b58c63131a 0x15ac373870f1176) (w 0x8c634445f87f2 0x2ec28b824d010a 0x28b465d800b161a 0x264c79788e91192)) (q (w 0x64c1088a2f08be 0x1a744c688231ad6 0x1c9c387856b1176 0x26441fc8c630dce) (w 0x26342c388c88047 0x194c21888e919f6 0x1c3c2ec874f1e5e 0x8c4a484111326))) (q (q (w 0x318c29d86e70e4e 0x3bea011c98f07f2 0x33ec2d8903b0b0e 0x194c5e28b4711d2) (w 0x26340ab899321d6 0x8c49b81eb0ad6 0xfe421186e7131e 0x264460986271826)) (q (w 0x185460487e68047 0x15b40ab897a8823 0xb241fc80230822 0x8e631815d0046) (w 0x26344ad81e912d9 0x3a42544157932e 0x55a074c7c717b2 0xdb20abc3fd0812)))))))) (q (q (q (q (q (q (q (w 0x337a164c6d714da 0x2ea2208c4f3028e 0x1b541b6445f845a 0x143c1d7447d8d8e) (w 0x16f420580b0875f 0x12ce13384b28163 0xde22cdcac502d9 0x3d42132c2650256)) (q (w 0x16b473845d98472 0x131a2d6c4a3094e 0xecc6db44c797c2 0xfe486746238672) (w 0x1b1623e87908d3b 0xd0c1f78faf18d9 0x309c12f838b070a 0x194c33f87151dba))) (q (q (w 0x44608888248d97 0x215e35e8dd11e3d 0x3c7a42dc3f91626 0x21de4048b131106) (w 0x223e1fc8b1f0cfe 0x2c4a463c58718a5 0x28ea464c26707f2 0x6401c494f876a)) (q (w 0xe619c84c31cfe 0x22b4010863d012d 0x1bdc0b98d6d0d8a 0x1f6a4e8c7910daa) (w 0xdaa43bc26710ee 0x29bc0b949f3868e 0x28b610e8bdc93ff 0x22a251dc6bd0e59)))) (q (q (q (w 0x8e411e86c10d06 0x1a9a454c35706b6 0x2d041c24aab992a 0x2ac64498392955f) (w 0x22ba57dc6c720e9 0x16f465e4b219796 0x2d2e3758dd4967f 0x2dca50bca171fa1)) (q (w 0x1c543ca907b1196 0x4bc3114b538dde 0x1140b14ba787ee 0x58e1d28e18808b) (w 0xc2435182b50859 0x2f761fe8f529797 0x2fe604f810f036d 0x1202155c2ab1615))) (q (q (w 0x175e38185d71cee 0x19fc42a8e8d1e3d 0x227c45789e7153a 0x1c2c6d64855916e) (w 0x17042e384a0986f 0x1ae44178b668943 0x20be68587590f32 0x30e666982cf1e3d)) (q (w 0x34e2626c7671419 0x175a266c499099a 0x379a2ebc0af094e 0x1044f142d585aa) (w 0x39a435f4041962a 0x272235dc67f0d76 0x354c3a546bf87fe 0xac2628c7130d72))))) (q (q (q (q (w 0xf9436442b1856a 0x32c21a42b58ece 0x167c53c40c98192 0x1dac68181d48197) (w 0x24dc328840b045e 0x392c39090270e86 0x1dac52285f71326 0x233c5394743845e)) (q (w 0x191c19584ac919f 0x233c2cc432b8bba 0x102c097832b1326 0x404c2fa89370b62) (w 0x7543a18fc10a1e 0x1d0e117876b1316 0x1c3c49b89e51175 0x262c0ea832b0916))) (q (q (w 0x1b9437c8a490f62 0xcae48387270e86 0x1b6c5d582c300ad 0xdc42a6854b17f6) (w 0x293c878876b0bce 0x1b642f3854e8dcb 0x153e3a286c90da2 0xcae195805d120d)) (q (w 0x192a2f3c615017d 0x34f40b24743a012 0xf74223811907de 0x347c223473b8e76) (w 0x1b8c3da873f1092 0x4642a680eb02ca 0xf340c640eb8a6e 0x1b1c36a874701de)))) (q (q (q (w 0x140439d80eb0aaa 0x3ae29b815d0226 0x3ac37283dd14c1 0x1d0c046829900ae) (w 0x724195849d00be 0x167c2f684c50afe 0x2f6411481df0a32 0x179c2ff866b0ed6)) (q (w 0x2e6c3ad408d8ce2 0x280c4d6840b1966 0x2f54645893e81d7 0x22bc59e8a9d13ce) (w 0x3ac5d9870f1176 0x15fc19585dd0e26 0x19ac4c98bd90ce2 0x11942f385b10846))) (q (q (w 0x14642cf85ed011a 0x3ae2428ebb0ed6 0x279c6d98bd5127d 0x22ec4578b3d153a) (w 0x32ca077cbb30e1e 0x26b42058c831a62 0x297c19c80ef1406 0xcac2ee8ebb01d6)) (q (w 0x264c3388bd90afe 0x16c421184850cd6 0x1dac28c859f0bda 0x23604684650bce) (w 0x249c4778f630159 0x202c53b886f0f92 0x4842058c83100a 0x3f6449e40ad8672)))))) (q (q (q (q (q (w 0x301428080ad127e 0x16c42f3808d1292 0x19c42f682290462 0x14642bf859f17b2) (w 0x1944195876b0956 0x19dc2108446811b 0x127404a86470532 0x3d0402b84630012)) (q (w 0x1dac55387411aa2 0x2b6339850f08ea 0x24da040c0070101 0x1272075c8491b66) (w 0x2432080950c1e 0x35440408057015a 0x11d428785571e82 0x1dac1b9808d0ce6))) (q (q (w 0x12ea02bc32b02ba 0xe8c87885012012 0x173c3e386d70a9e 0x368c195876b08ea) (w 0x3ac3fb408180ae 0x1a7c28089951bc6 0x1b2414183a321e2 0x204339857f0b3e)) (q (w 0xcac3b580571b46 0x15c631832a80af 0xdcc31e8e4e8103 0x2044ca8ebb02ba) (w 0x169c195848500ae 0x1dac04089951d76 0x1743de4057890a 0x23602b89070103)))) (q (q (q (w 0x1df462187f1207d 0x21d444c88d5059a 0x21fc54e888318aa 0x1bc467285f9057a) (w 0x19fc26784a30c02 0x2cf45b58936812b 0x21dc44383ef0816 0x18fc4a482671eca)) (q (w 0x264c33f8095131e 0x1a7c23484ad0da2 0x1ec44ca897b03aa 0x241c02e822f1316) (w 0xce402b876b011a 0x25ec2b1898a811b 0x2b60468057012b 0x2b4075d0091895))) (q (q (w 0x312a056c08d00ae 0x15b404640ef80ae 0x23602b897b015a 0x25ec4a984ad2145) (w 0x44e02b898b015b 0x44c02e80ef1225 0x42a2077c1132012 0x15c04080ef00ae)) (q (w 0x15c075408181de 0x3ae02b90a9120e 0x15c0758095120d 0x1d1c390859681d7) (w 0x1ef4117876b0f62 0x3ac02e8fc100ae 0x15c3de40ef811a 0x36f2089c0eb00ba))))) (q (q (q (q (w 0x19c42948d0318f2 0x17dc3688993181a 0x1a7c1418651045e 0x26543d8876b1f82) (w 0x23402b81d50226 0xf34075805d0102 0x2a44535408181de 0x15e040805700ba)) (q (w 0x9341b3408181d6 0x19e03387ee811b 0x85c50a8ac102d9 0x28847d686d51692) (w 0x3ae5278995126e 0x14fc07585c51c11 0x254c32284691326 0x15844b6898f132a))) (q (q (w 0x158c48380811316 0x1a744c940eb9316 0x2b44c7895312da 0x252424280811316) (w 0x12143de40ad81d6 0x2e9a056c0ad01d7 0x39f465840ef83ca 0x279c7dd8b148227)) (q (w 0x2a0c6c4091092 0x1b1c1e78a590586 0x3da41a189191f12 0x2efc70a83ce83ab) (w 0x7547c2810f125e 0x21403c800a83ab 0xbdc18680d31292 0x3be41fe8ea280f3)))) (q (q (q (w 0x19fc4128f091e22 0x275459688af13ce 0x386a042c7151162 0xa0e0aa827d083a) (w 0x19fc54e89e713b5 0xaf661989488533 0x4362166c6e71ca9 0x31d401e432b80e2)) (q (w 0xcec19e823d1152 0xf61ad83570d82 0x14c02685e901ad 0x5545ce838b0aa2) (w 0x2eec37b863714aa 0x3f3206bc3430e0a 0xf3648888db187e 0x11d619c80fb1695))) (q (q (w 0x39d225dc8bd132d 0x272c49b4519845e 0x1cba29fc99712b6 0x16a22a6c5870782) (w 0x1d62253c4a3094e 0x524154436186c2 0xaa658788030016 0x153e358867d0f81)) (q (w 0xcca2bfcd270939 0x2cf43f289d5060a 0x1b9c38788bb1162 0x256c49087150816) (w 0xf5c4748937132a 0x18cc08c805f13ba 0x35140b68173132e 0x8bc15d845f1292))))))) (q (q (q (q (w 0x4344c68ba30a32 0x2a15dc98b001a 0xaec4c6822f174a 0x3efc53042bb9316) (w 0xc162a883dd1882 0x3dea28cc4630e65 0x1432084630e66 0x12722cbc07f08f2)) (q (w 0x252225fc4c5097e 0x3c6c48d424f849e 0x3c6c4ad44c5922e 0x17445d18995126e) (w 0x5c472f8e950b62 0x8bc02e8997028a 0x16a64f3853e8b4f 0x262c15d85a71319))) (q (q (w 0x1b34370836a8577 0x1b9c466870e8b4f 0x2d2431945e7926e 0x262c2b3807f0bce) (w 0xf5c1b345e78576 0xd1c1b645e994de 0x1054430460f820a 0x256c0a38ac314fe)) (q (w 0x179c2b3808b00fe 0x942045c2bb1316 0x16c4c8425187aa 0x263a20ac10d0062) (w 0x264c4748c47036a 0x1c3c45b889f1292 0x8ac20a81b58dce 0x262c0868031035a)))) (w 0x51409d800b0576 0x4159316 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1744443222983347055652775141621764),(7,9187564034428005441567),(9,4464634521330859188229),(17,563016478237319193),(18,66800826099900788803485832),(20,4611978782643293782045),(21,98417364869254),(24,69218419633334002146910260),(28,7261984144513478249273217291558953),(29,436884902009806879),(30,487335527061660918545664849490701720035348),(31,9334921796638550655048),(32,1396149973036736519),(33,1612345298024325127),(34,21460573363691889757585447),(35,130868802688602808906743815),(37,104465886683271),(40,7600914342913118437519),(43,1139534413736124471),(44,67102725648525156399825031),(45,4888625280125145970259440052265012),(46,1139534415212847257),(51,49182916603560622927600243270150668292),(58,49183727934602858485059269188141498372),(60,396184943713932991428850884657),(64,139103321989175),(66,113945870707176913198833729),(69,477895635693901348968069775412),(70,846769648611401780),(74,14362935321),(84,4564074536701151770123606389096500),(85,4612194985665198800944),(86,9335079445721493610551),(87,2040039),(88,34155954888309350722748447),(89,51513832128326560638222427171619938329),(91,326707630253518710233325391745822972084357),(95,9335065921727062917175),(96,4503205020737253030085446568378502),(97,131402243891334),(100,11806281034482084618249),(101,9445872508951267483836),(102,370272078236985594391291418254612587675654),(107,186344840991352959359561564902962060739559110862757940),(111,7708202052238864384420896125149213),(112,11806353092076257017881),(114,8191075032088595030158),(115,11806208975237504294929),(116,77380587521269540593410208),(117,14362288201),(118,116010960257179),(119,3210026233041367851037),(124,19647295278696244109811718),(130,84122639949876),(131,86321663205428),(133,79169199546393),(134,84122639835188),(135,86321663090740),(136,4612194981816908103740),(137,4501514517374651056198),(138,702643465285042229),(139,9335016382131162390580),(141,1787946096174227460),(143,85770296107069),(145,4612194981816908365884),(150,51177813418727111886528013115288862726),(152,11437373169107428777991),(153,11363464594522804396052),(165,1108007568553533587),(171,68176163889199),(172,1391681011918348348),(173,7896012694752540540980),(175,114859316620724867921518621),(177,11363716802699946532884),(186,4464404828953300410385),(188,23576857594774246954082331),(189,279804977834532935916308471840),(190,34156213124710336087703600),(192,549700692219197856098387468438),(193,9224385467181551575197),(195,75566055071188231870718099),(197,8043649699386536173714),(198,1860053720004730927),(200,995397782834733202),(203,309519165702383328294594666525),(208,711647910324084761),(209,864777999537676313),(212,107599010140683813456879657),(213,19345137664825822487609374),(214,905311496300437556),(216,21460573363693539025027111),(218,72543961648859272662949985),(225,15369576568),(226,279807697917532493240246542368),(227,1720435537305329726),(228,1153060607929049303),(230,1139534411454455953),(231,16711606425),(232,557121078272726585324201902213),(233,9445818456959444656288),(234,7010586999660842557492),(237,67103315957858958371430554),(241,517280375533267470266346813816649917022214),(244,139103321989303),(246,8855337954478413062225),(248,711654512695975969),(250,9445602263832808628369),(252,66498484090639526938181777),(254,37783101327077308130345006),(257,72845455265533977341075596),(262,67102135271649454511538321),(268,1153027618150424628),(274,170159960996664974923241723954263440556071),(282,309519165776233376427377352757),(290,7464206541237490789713134821441580),(291,31133160660864922755940356),(292,95119098552372),(293,9445746381771072979101),(294,92919806599220),(295,125905154768936),(296,869289846107054132),(297,125905692565556),(298,125905155432500),(299,14094924821460748320806),(301,11806564778851130859561),(302,1026915284114505781),(306,11437229051169969790983),(311,124833028351988749761298454),(312,30829748429675369062522886),(313,30829748465705265861550086),(319,127008962437172),(320,8523364136589078970500),(321,7932924208295196221575),(329,139104932602039),(330,609136019315345003807532851350),(332,1860048775423705126),(334,2068966730215651793863039443591174),(335,549495783079452719),(336,8301904128510815764552),(340,616558824106055749874933071924),(341,93091568025197764837515309),(343,2353036843725960079999665409695769),(344,13134604253567876833325),(346,76473450484242045186842676),(348,12819341489),(349,869278847165186100),(350,1031427681042202664),(351,9445872500154502996125),(352,125355601207437),(353,1098981675117879348),(356,8191322751509583790132),(357,10201538657),(358,4612230989720588640285),(360,128461577598983638876569647),(362,59485244978705468047328414006742827052),(363,128462463042699176935047215),(365,100066161860671),(366,1072091135268264128056886992937),(367,122060220588179),(368,8523364150336397279385),(371,15033098265),(374,968387732626989209),(375,549707643026093256057979797638),(376,968380033294082100),(377,4058747622507218919465),(381,1783457341564592145),(383,33248928320056223494045713),(386,42540427869409156473973668845448249396),(393,33852062992223840661471248),(394,33852284393686771224117264),(396,1040437629077045423),(397,16711606296),(400,6383334645262242160775),(402,77380587633869974691758132),(403,132503634845841),(404,2535588436701527899523787031904321),(405,22065294563942284115836945),(406,8892402629996791210129),(408,13422567511),(409,93694038664121072536961028),(410,8855301951524279926928),(417,12282388532),(418,12550823988),(419,12013690932),(420,10201342025),(422,7748474768760792842387),(423,864795044049289269),(427,1387141674136010772),(431,136903560593591),(432,4501514521223411400766),(433,103915862663220),(434,626468994951359375908891959348),(435,103365100077108),(436,1098981675118133300),(437,1098981675118002228),(438,1098976176620339252),(439,9002857882567748780084),(440,76473782561664169179316385),(447,11806208974137992618001),(450,104465886920854),(454,95118292983860),(457,563016481458995308),(458,1396149423549374486),(459,130870721258093759498174490),(461,563016481122983965),(462,9076870067984168173734),(471,77380550627781392637436057),(481,11437445226701668032534),(482,37479061866046405432672284),(483,37478951172067865758367772),(484,106115557187636),(485,106115557081245),(486,911196410071675537309932265496),(487,103915527053364),(488,139100906020916),(489,139100905914525),(490,106115557072948),(491,106115556941876),(492,2535603292888878156238792583053332),(493,47152719200491897925148734),(494,138003139313814),(495,9335137998564367016093),(496,103915459944500),(497,139100905906228),(498,139100905775156),(499,616562148762605031712776577125),(500,9335183005420361007156),(501,85766269313049),(502,9298010295745312423989),(504,4611978784842451255318),(506,34155880939180379420876841),(509,1441187618040832017),(512,93693780400695191879852057),(515,767541866967975262277731500038),(518,63140865400599605625402719970435522591),(519,1139547610023682263),(520,67103315953355358341333044),(521,106115691282591),(522,38219382121042301025704065743421358132),(524,968380033428299912),(528,105015575683230),(532,61149619874779626260955356431613665313),(533,180758893067900761519392292881),(536,8412152194057900466201),(539,85772107948053),(540,9076811512392852299977),(541,15033376793),(543,11363685274753373151252),(549,9445602264932790042685),(554,136896714645529),(557,9076811512392583839894),(558,16175112294),(559,1013394038529761332),(560,1720442135448510495),(563,13208377720165357969481),(569,54504960145278104104783959583291932678),(570,93091752515156500069720089),(574,135800693096500),(577,8302003219252859297939),(581,594280135930640709930380484661),(582,74357203016031898994720918),(584,1153045213423575185),(585,9445746396616157536401),(586,484581366492105583956321944599634463113262),(587,923348437818286213),(591,77380144799411770892738717),(592,224306748031007),(594,77380587606847829990670555),(595,123160135065756),(598,76473450434662860155838519),(599,37783101291024319842082841),(601,13909308940825689251881),(602,7748761916965927480603726366146591),(605,138548934877277),(606,1153045214564819104),(607,1067465825119158408),(609,11363649242107862130708),(610,55011954666223189134917660),(611,77380587593328783898837152),(614,584374197506527094928519495820),(616,37783101291018821814181913),(617,1657386791655301168),(618,1657386792527716400),(620,11363649242107861958661),(622,136355616833705),(623,968360241816281140),(626,119860794851527),(627,68010194853064910488985750),(629,539806844529100977525486698641),(631,89464311009554755215458329),(632,8781690632659889864870),(633,999917328870596761),(634,71939388270291888180371598),(637,1080969473349263401),(639,309519165776233378077987225672),(640,85765463941141),(643,9445746396615688069273),(648,1842040971433844782),(652,564565645314808583023066407044),(653,616563055420211386168579899444),(661,8855446084306689687696),(662,2039910),(664,126035018222850515277357075),(665,75566940623003356736667826),(668,37783101291024319976439840),(670,108203473050491128044511292),(671,1720513608335736926),(673,4605525852907653741202617226711445052175040516),(675,130869946607429905199472669),(676,16711753768),(678,114856106887287382634569757),(679,5192893616968061177321394935857214),(680,122060220711062),(683,1013428127551529110),(684,8191322758108935544991),(691,13422764129),(696,8191322730618124664967),(699,1139542660073062452),(701,16710549528),(702,9297667975437206593577),(703,8892312538760978399368),(704,1004404982089474194),(705,609134509523296185109586370705),(713,37783064393032572460245033),(715,554662124889831547990548021383),(716,76473413433110314126598196),(717,824246703007891588),(718,139103053660317),(722,9335083938325132976273),(723,116011094409268),(724,1860125196784222302),(725,138553499295900),(726,9445867996554338762908),(727,3088737),(731,37783101291024319976538153),(733,106389051208812818512216095),(745,9445746393866438967453),(746,1121499673254854708),(747,1121520016971981000),(748,10920963413135516311560),(753,37782732329121247551463465),(756,869284898573328436),(761,76473450434700800018735264),(765,1085491219885859022),(769,7464808181607925262507409217552425),(770,943345372842998735326683996233),(772,13134608761018009550884),(773,13134604254669603110948),(775,1098968479300739124),(776,1139547611030102068),(781,77380144799410672321093833),(782,4612194981814827728934),(783,60452046801771206751461407),(784,8264852992934283845665),(785,19647332212729982784610326),(786,287236245327359959558202499117),(789,594271973024684867354740170844),(792,9003042538399747907636),(793,968380033428299924),(807,1139516820543406132),(813,37782437136186119910039598),(814,980559736458795251114854268969),(817,4624921764605117210218205887127604),(819,37480722248663321169739820),(820,9445872508951535780027),(829,427883750270271519),(833,13208377720165357707305),(838,37783396479482237142155324),(841,1396146124611641366),(843,7933005263191407755399),(846,4169428086949677555753),(847,139104933036225),(853,134702926586022),(859,36573806387909428907532329),(861,115465624749957575640670291),(863,1720443783441031199),(865,74356870898024594281078839),(866,1153058404811571252),(869,609121813219240698730718732353),(871,9335178530961013309619),(875,134705074331846),(891,16712114228),(893,15975128093302922223652),(894,16443547700),(895,1135043461982748725),(896,968387732828315801),(908,14020088509751603200059),(911,3542193746400837730332),(917,31133566376633007601950745),(920,309519165960660268822827343897),(921,7933032307332046069895),(922,51180470761051022679028470000407453737),(923,943345372953688209717109497897),(924,108210667235642776568061984),(932,8449478078354129362996),(934,1697924137312157775),(935,13909408048058460839965),(943,108505151017481638055821334),(948,96725429056282854917644313),(957,1396146124611772457),(958,911231467592139176660731445293),(959,216055242866692),(960,218254266122244),(961,633901470373719669426405736598),(962,213858904293420),(963,222652312633348),(964,3318039),(965,74357940782199408342237236),(966,86321663098932),(967,15385147558008749203476),(968,140754200477748),(969,3514653),(970,3547445),(971,1391642524783001622),(972,216057927548972),(973,1031424930250530868),(974,3318029),(975,1697917537020731414),(976,1067476821644779680),(977,3318031),(978,3481873),(979,3547409),(980,36574175444388092433473565),(981,3252501),(982,212942311368808125136680042500),(983,93091567993669817861349381),(984,16980549752),(985,9187564039927376830671),(988,3514649),(989,3547417),(990,14362935417),(991,14362091593),(993,9445872497403911602276),(994,10920927384338698674184),(995,9445746393866841956512),(997,1396163716932083743),(998,3318049),(999,74357461301979076927676551),(1000,1697883450549518372),(1001,421966752096624259329823143097241952206852),(1002,9076766458802244731033),(1004,93091900341310668878880793),(1005,11437445230550093045801),(1007,10957829906074121445417),(1008,3449129),(1009,3481897),(1010,3547433),(1011,68727597809726),(1012,1878034033922203674),(1013,217707194990636),(1014,14020088509750731038780),(1015,222105241501740),(1016,224854020571180),(1017,1139543211977195725),(1018,702640713217089569),(1020,6247591279737933690714596791722004),(1021,37783433282871452972195881),(1024,14056905428455328612372),(1025,1121500773102043188),(1027,3137847),(1030,37783101291036414134501407),(1031,1040453574142926980),(1032,218259904036963),(1033,224307217989731),(1034,11363649248705133256724),(1035,136902620225590),(1040,93695551328666361425813529),(1041,3547457),(1042,1720443784716410942),(1044,3252549),(1045,3318085),(1047,63477898173745781884998598458960363564),(1048,3252551),(1049,3318087),(1051,3514697),(1052,5866753748655930482821),(1053,15532708012996233412658),(1054,217709342736460),(1055,1121499673590276148),(1056,3318097),(1058,3318105),(1060,3383607),(1061,15369576550),(1062,255046176679795876100739244063),(1063,123710025072799),(1064,4612194981816908103728),(1066,1697919188838514735),(1067,4538394494720771809318),(1068,945823972746265074029241401375),(1069,495452588222111782),(1070,29017724957496355706208286),(1076,3514721),(1077,968384433085481113),(1078,4021822604766240948252),(1080,4464634519132641296416),(1082,3416421),(1083,4058747601066272399401),(1084,132506520068183),(1085,7932820611757925081220),(1086,255046176679795866753950859272),(1088,3449191),(1089,3481959),(1092,4464634509785517293576),(1093,25234800761),(1095,4169428067157797150758),(1096,108207052178234428816678950),(1097,37783101318059662709833774),(1098,15385039458423552778281),(1099,33854018585804027250196524),(1102,4612194981816907989030),(1103,3481969),(1104,4464634519131835858975),(1106,15237560107816880586802),(1107,1134992872366907445),(1109,6247269378149671555080555692457990),(1110,73752887513523093794529332),(1113,563016481660305468),(1114,4612194980714644938793),(1118,85770296369245),(1119,14020088513050473963580),(1121,72845455256526777952116878),(1122,4464404828952696447005),(1123,1153045206041075745),(1124,4501501006573352706089),(1136,4219177004745321274628355721166876),(1150,905324141086974097),(1151,604170053135926692917126078488),(1164,1107989974219931700),(1174,562997785868541983),(1187,3726535069304258691113),(1189,134698496884788),(1190,1139511321575981108),(1191,37781330218940160975093792),(1192,869281050014056500),(1193,983142),(1194,1098981675453677620),(1228,1121499673590530100),(1230,1085491220019945617),(1235,1157562001754161216),(1239,138553766912117),(1244,1139511321575858228),(1245,36574285980734597969993757),(1246,15033376855),(1247,15034138745),(1248,5903647235698736742416),(1249,84122438606985),(1250,1121496923536261172),(1251,1121520015226888244),(1252,210015110283326),(1253,1720443783440949279),(1254,4612194981816908365865),(1255,110511187443849),(1256,633900561945212380243838500916),(1257,1720443783642275871),(1258,3416445),(1259,3121505),(1260,767540355810700743991263117318),(1262,103363288014900),(1263,1098976177224319028),(1264,14094708639879320035350),(1265,1396149973036736534),(1267,3383679),(1268,139100905914420),(1269,1107986125392363572),(1270,37783211921961260826419231),(1271,87421443301508),(1272,4612194981816908087344),(1273,1098981673104728116),(1274,11363757328498918924313),(1275,16711983176),(1276,130300450308196),(1277,968380035039117471),(1278,1013397337601654920),(1279,720662262310830132),(1280,4464634545523806421054),(1282,3121473),(1283,113260906021007),(1284,869283249036984350),(1285,5645379301272462032926),(1286,9445818456959444811977),(1287,4501428928088392564768),(1288,76473007717344430653481012),(1289,4611933745546032029721),(1290,9002812836675132104756),(1291,2292167330180651074158434042773535),(1292,1080966726785761424),(1293,1040449725517078678),(1294,210015110414430),(1295,743181909715222674),(1296,139104933036257),(1297,1031422181135917108),(1298,210015110414398),(1299,1013428127148531847),(1300,1720442134173589559),(1301,1720443783441031223),(1302,1085491218207727668),(1303,968361341596360756),(1304,1855518784765689888),(1305,563003284097769503),(1306,4501500985682430394400),(1307,869283249036443676),(1308,3121511),(1309,14020088509751603200051),(1310,135802303709236),(1311,11363757328498919055401),(1312,9445818439364976648352),(1313,1720513060794449982),(1314,9445818456959310438560),(1315,11363739315200122454036),(1316,16442687540),(1317,210014103388211),(1318,9335137994716412084412),(1319,16980549684),(1320,1657386792192180272),(1321,3320765255823988736044),(1322,140754200461527),(1323,140754200461495),(1325,940932357460513315244919529476),(1326,968384434159108228),(1329,96718677764131257546350633),(1330,1108007568553853107),(1331,3088693),(1332,2535600813079347882304091724169245),(1334,122060220711091),(1335,86321931657268),(1336,84122639171612),(1337,1720437186975481918),(1338,105015844151461),(1339,3416373),(1341,9445872508949925167261),(1342,13134644785966536564809),(1343,968378385771446324),(1344,855784546259771542),(1345,4058707070319363227680),(1346,279804976653788186213557207060),(1347,88520954478656),(1348,886430054901723552358106718306),(1349,725165861937872960),(1350,76473782561672966145056988),(1351,725163659088871452),(1352,9335174021312259760180),(1353,3449209),(1354,36574285980731848251400209),(1355,21542936692),(1356,36574286196910129332617233),(1357,1013428126947205273),(1358,3383655),(1359,255046176163273525740431646761),(1360,7748761916965927480603726164819999),(1361,136901479374935),(1362,210013029646387),(1364,57429880105953286979477646),(1365,61147003104701658305468266212588126252),(1366,4612194985664729186352),(1367,8449478081103512387636),(1368,309521583996848017357943554094),(1369,139104932864183),(1370,15385147569556372815908),(1371,1139516820879081524),(1372,1098981675453546548),(1373,9445818456958974550161),(1374,118207768879236),(1375,539806844012529086469766324276),(1376,84122774044702),(1377,968374536339898420),(1378,100615582834820),(1379,34155880939179279103795225),(1380,37783101282017120587538480),(1381,309521886338902304169849552916),(1382,11806353092076122857501),(1383,35061247115800046077214740),(1384,1711436584387518493),(1385,7416311777694326096017),(1386,1711436585662906428),(1387,106389641527148872808505361),(1388,905329638242435217),(1389,1711436585998581820),(1390,968380035038961716),(1391,309520072064607569498224345126),(1392,1396151622304153638),(1393,76168156315812319745286185),(1394,707149264137011332),(1395,86321931657350),(1396,77378373619193386508279909),(1397,8302034745000006516893),(1398,1337602078234935316),(1399,77379554472068518281207965),(1400,720662262310830213),(1401,15301845109),(1402,10603733055),(1403,711652310518341665),(1404,96716463925156080141918229),(1405,9039940546092196282568),(1406,1441205211434975263),(1407,4501428926438655279142),(1408,900803498021822473),(1409,1459226207484157956),(1410,1153027610968834064),(1411,287230501269316142261225070612),(1412,1661854653530554404),(1413,11363716799950899028004),(1414,81922609283100),(1416,1139531116677685405),(1417,4501501006573151379494),(1418,1396149973036736550),(1419,10920927384338698674214),(1420,1031424931592904756),(1421,1121499673254731828),(1422,38219929577725129666117929398366887965),(1423,1396151622304178214),(1424,1697925784834334751),(1425,1085491218207924381),(1426,8855464076159572877366),(1427,77378373745313420347080756),(1428,7416311779893550694533),(1429,309521886338974364513270726688),(1431,7748821399743472791143216371433527),(1432,1153027619291390109),(1433,89770933429067899971493926),(1434,14020088513050675093573),(1435,9076653868811292082326),(1436,48362825751357528080531601),(1437,968358592548855860),(1438,3547447),(1439,210013230948383),(1440,1031430430359216180),(1441,140754200223796),(1442,89464680070542517336350758),(1443,4464634519132775612448),(1444,84122639843380),(1445,93091752515155400356765716),(1446,1860034479222349855),(1447,900799097895395409),(1448,8117414155484079988869),(1449,765084727379687571499856134197),(1450,68727597662268),(1451,8117436673482284015668),(1452,927853684095951003),(1453,9482513769126442344500),(1454,1108005919286091926),(1455,10603995231),(1456,13134969048988199067689),(1457,62870636653085369849487502),(1458,63475357754257671850197139),(1459,886463599641378489965073776712),(1460,716156463458951304),(1462,4612122897831369687071),(1463,11437274089915827929119),(1464,1031424931324395572),(1465,14020088513050473570349),(1466,905316444572688532),(1467,549710363109187388973622886534),(1468,5903674260050381160580),(1469,1031424930988851252),(1470,68009604521225754697244822),(1471,8302025743298779676831),(1472,8302025743298712887456),(1473,4464634519131835850781),(1474,11806479192864883712025),(1475,1720442133703827487),(1476,9187302805307445731481),(1477,4464404828953770197021),(1478,4464634519132641165343),(1479,113260906135695),(1480,10920801280799883444249),(1481,1607853794032132188),(1482,702645114888167556),(1483,13422764119),(1484,1720442135448969310),(1485,3137895),(1487,105565935476894),(1488,9335137994716411568180),(1489,1121520016703365172),(1490,968361891083739188),(1492,720660062750679092),(1494,118210789040275),(1495,968374535333134468),(1496,16712081508),(1497,15301812341),(1498,108203030283588564769234985),(1499,309521886228302928163606331430),(1500,93091900341310668878880788),(1502,4095641104608263618604),(1503,9002835359620735737908),(1504,752189108969947268),(1505,309519165776170312837313724457),(1506,68727597678654),(1507,4612194981816908087334),(1508,85771907293237),(1509,111232981829720293580980269),(1510,287236245327382478658266857508),(1511,1612350795918622790),(1512,9445602261084499345565),(1513,1657386792527913008),(1514,14094924823110016024646),(1515,68010305438936717872816274),(1517,51509674068472335329081600336944316420),(1518,1720437186371264559),(1519,9445746393866908729503),(1520,9445818456958974943392),(1521,9445746390018416697501),(1522,9445746396066401747101),(1523,16711024712),(1524,11437445226701668032543),(1525,905311496569036933),(1526,9445818456959444811983),(1527,135802303840308),(1528,87971199107205),(1529,1139500876215558196),(1530,1445722005000609814),(1531,1035942826683719814),(1532,66497856775238581174181940),(1534,1139511321576022068),(1535,7674638256168252850309),(1536,9445602263833748177041),(1537,9335178533710127669300),(1539,16912425077),(1540,16108011631),(1541,309521886338996906152921006128),(1543,68916889154713392757547060),(1544,616562148762636556910168170597),(1545,13422764057),(1546,16174882918),(1547,1040432131183132807),(1548,8892344059559316553780),(1549,1032472520945181810018459394054),(1550,864796144500588702),(1551,9076897063189559279668),(1552,1153045214563803169),(1553,1040435979809374260),(1554,67102504256075472540213300),(1555,1612349146651205670),(1556,5608481308422950846488),(1557,6936691930377273630772),(1558,16644636759),(1559,115465624466195064988426334),(1560,1080943079768596521),(1562,8191178623676855869590),(1563,886432171444276624987261878375),(1564,14094924821460748214319),(1565,13208332683068834390054),(1566,8855301943827497287845),(1568,123160269267102),(1569,210014103363639),(1570,76470498649366287536783390),(1571,131951059410985),(1572,6494006103054195196039),(1573,136352864600089),(1574,9335137992517187502281),(1575,783716505653289012),(1576,7221164290312465483973489970683972),(1577,1153045214429700129),(1579,139098758209588),(1580,945860547475350514149565907006),(1581,435598818557398448732360341776632318861341),(1582,1720443782971269151),(1583,9298194926832661831741),(1584,1950094376000806937),(1585,14362288153),(1586,76471310283577087125323800),(1587,9445872508950931685428),(1589,13577312605488041173069),(1590,14020088513050138124341),(1591,8523251546598998745140),(1592,73751042726502087084449844),(1593,14942250052158476574726),(1594,31131979875570177766735876),(1595,15033098313),(1597,1787959290313760772),(1598,13208377720165559099433),(1599,210013231210558),(1600,1010265461698397453190494371872),(1601,11437260579116744433689),(1602,1121528813467394100),(1603,436884901539864605),(1604,13208364209366676987945),(1606,11806425149670160670752),(1607,16643792921),(1608,140754199961652),(1610,37480722248671019093557292),(1611,1396163717401862163),(1612,1396149973036507155),(1613,76472859846120726573711412),(1614,846766900167876660),(1615,136896714645591),(1616,9076694401206528942132),(1617,1026918033095172228),(1618,968384431541919796),(1619,13208332681418425950249),(1620,13208332683067693391913),(1621,1720435537305067551),(1622,968386083359547524),(1623,9187347844051558932532),(1624,1612350795918647366),(1626,279807698139019522912918167577),(1627,2250741493063529701382),(1628,9445746389468392456351),(1629,123709890871453),(1630,210013029621791),(1631,7932996253789706584092),(1632,13134644792563942072388),(1633,1711436585461653564),(1634,1711506412167635004),(1636,14020088509750529458235),(1637,1711436585461653596),(1639,1040453574142976132),(1640,118209782145156),(1641,210014908588079),(1642,37783212016548400759275600),(1645,15237519568272670400574),(1646,8892344075503443386521),(1647,7785390790849267400756),(1648,113949449821378075852988457),(1649,106115557081140),(1651,1121499671577124916),(1652,4169428084750654242847),(1654,13134604257418516668484),(1655,945823972488073720587438506014),(1656,13134604253569554685988),(1657,1697925786579361840),(1658,210013029621815),(1659,210013029670971),(1660,1441220604597854240),(1661,563016481660305500),(1662,1333088032240345093),(1663,10920927381589449711621),(1664,765078076811692448469817278489),(1666,7932955736241568268447),(1667,118207567093831),(1668,118203875909655),(1670,63473172402020505893931246749171007532),(1671,1819489987478298665),(1672,2535581002713029497046704324870164),(1673,968389382095954055),(1674,968374535937269896),(1675,76473561164703735578198173),(1676,13171538247721515458585),(1677,1914091971422060592),(1678,31133566412661804285370376),(1680,4612235513113841639501),(1681,4464634519131835850777),(1682,122060219670551),(1684,999917328669024391),(1685,557135888794662531743066685492),(1686,15237519568273341603878),(1687,4612194981816908029997),(1688,2941239),(1689,222657614962764),(1690,4169428083101386858537),(1691,13422567449),(1692,981902929958609095),(1693,72846082454832482526281868),(1695,8301940162807540523060),(1696,37783433323410446352719904),(1697,1040453574143320214),(1698,968374535937269908),(1699,495449289687171103),(1701,9076834030390988685449),(1702,609136020865038153478327918729),(1703,9076811512392851906713),(1706,8301967182756440096913),(1707,563016481458995301),(1708,37783396497491137287921689),(1709,720662262310903941),(1710,1697908740726382630),(1711,968382783818088601),(1712,9335065932723656401095),(1713,9187514494832574906515),(1714,905311496703254663),(1715,87421443252359),(1716,14093821435703349223455),(1718,87971199090823),(1719,8892344071655152689311),(1722,52896666541324006669254792),(1723,1441187618107940889),(1724,4501514520123564343376),(1725,9445746393866707402911),(1726,1035925232349929606),(1728,9445818456959310045329),(1730,13134604257418516668452),(1733,1396151622304153622),(1734,4612194980714980483113),(1735,9187491980684071280800),(1736,1396146124410314777),(1737,11806353092075787296797),(1738,544994935452770372),(1746,905316444102901908),(1747,66497856775238581711192197),(1748,129660762420795607546544150),(1751,1121518367436062918),(1752,7416307274094698725521),(1753,1396146124611641369),(1754,1945623766286172220),(1759,1153027618216861745),(1760,1108007568553951367),(1761,1013428127551135879),(1762,11806353092075787255839),(1763,999917327058518166),(1764,563016481458937918),(1765,9445746397715937599641),(1767,1153045214430625887),(1769,11363757332347545362452),(1771,7121289985950399848601),(1772,138003609215111),(1773,9445872500153832145056),(1774,115466288269738199998799927),(1777,11363739317949035880468),(1780,1441187618913247257),(1781,27649843316),(1784,8302025738900263403679),(1785,1441187618913443888),(1787,1396151622304178198),(1788,13577312605486161862673),(1789,1108007568822427783),(1791,13577312605486631624745),(1792,1040449724912705683),(1794,136354475868247),(1796,34155954888307702462160927),(1797,14362542201),(1799,1333157302144147464),(1800,4464634519131835850769),(1801,1108007568822427798),(1803,905324141154082951),(1804,11363716799951167463444),(1805,7932955736241568268438),(1806,1008928926910234782),(1807,9076798001592829141151),(1809,1013410532143865992),(1810,108312164221061),(1811,968374535467376775),(1812,37783101282031965806452767),(1813,1013430876397371487),(1819,1040435979809603750),(1822,3320765255824324354092),(1823,886453927976544622506294968326),(1824,711647912471830561),(1825,1396180210076278806),(1827,981889732597473426),(1829,123709689569481),(1830,4503234731599910820776388678795406),(1832,999917328065290393),(1833,16711491696),(1835,1400681613432176678),(1836,4464634519132641157149),(1838,11806208975238309601309),(1839,968374535937269895),(1840,4464607518425933602857),(1841,9445602263833949544608),(1842,170982246301758),(1843,1130538761300140182),(1844,1720497661390233703),(1847,2941237),(1852,9445818456959444263057),(1854,1616859344019447902),(1855,13134545706772720951337),(1857,255046176679795867854066466838),(1858,1396163716931960851),(1860,76473782561670216627486877),(1863,15385071001762416369684),(1865,122060220457095),(1866,122060220211335),(1867,4612231005663037661215),(1868,1040455223410417811),(1870,1040455223679312073),(1872,68010157743385838343037070),(1876,123709689569425),(1878,8052884153005523859052699559600149),(1879,13909308950171739414569),(1881,141303955292272),(1882,13134604253569890099245),(1883,1842007985816510510),(1884,250083535267882063511752671273),(1885,16711491656),(1886,16710697000),(1888,11806208974137992667153),(1889,25233924197),(1890,999917328065093785),(1892,544987236119535654),(1893,10920801280799883427865),(1894,1035941177416278183),(1896,1072075721021279122924192833544),(1897,33249260523574189116170278),(1899,4612194981814492127285),(1900,13208377720165559361609),(1901,1607853794032148542),(1902,13245325257006199382081),(1903,34156176249234388490338350),(1904,1040455223410417817),(1905,720660063086321799),(1909,126457260597391),(1911,11363757363134139375652),(1913,97925795618181276881854485),(1916,210014103412795),(1917,8302034753246343700625),(1918,17531453724441157293981700),(1919,11806425149670295044137),(1921,1711436585125765173),(1924,1720443784716410974),(1925,11806425149670295044141),(1926,11806479219254303899693),(1927,222105711403052),(1928,113945870734200160901775437),(1929,1860048775423770686),(1931,11806208975238779445265),(1932,1459208065542299657),(1934,36572404358785437163298833),(1935,1612356293946564646),(1937,62870046294216368882516103),(1938,1787976884513071108),(1939,51509329277412593564895366843241381892),(1940,11437445232199360487465),(1941,11806353092076256960529),(1943,36574286196910129332559889),(1944,114852565098911131977130029),(1945,11363757328497979400217),(1946,10920981420936351916049),(1948,945862663575195233759448121438),(1949,1720442135247331383),(1950,93091014645392451370721300),(1955,106115691372716),(1956,9076667379610442629270),(1957,1333091880732368901),(1959,11363487112520941248532),(1962,9335137992515777699993),(1964,9335079443514820132892),(1965,9335047906772287815708),(1966,8302030215556687446044),(1967,725163654659670032),(1968,1010270297401675909507230244912),(1969,11363433064927097757716),(1970,13208364209364596613161),(1971,9482765964655509372982),(1973,13577312604387119996969),(1975,8301940144115842990225),(1976,1819489987679658030),(1977,13134644792563807584292),(1979,105015642783903),(1982,1013398437112283152),(1983,62870599701049876713406600),(1984,1108009218089869462),(1985,13135149224310382305378),(1986,100615985488004),(1987,1720442135448633391),(1989,1000371018179327175831755169845),(1990,14094753691269427855407),(1991,14094969864054763257903),(1992,761199057473577108),(1993,1013410532143866004),(1994,8301958181607116439685),(1996,824244503850426503),(1998,28715198291620080034103340),(2000,4612194981816908169281),(2001,34155954888307702126534694),(2002,9335137992517052792977),(2003,77380144848943670346776751),(2006,1013402835562471559),(2009,3023169),(2010,15200626083972602404881),(2014,1860047126156582982),(2016,139103322218702),(2017,4501501006575768625199),(2018,13134824938198639894629),(2019,9076694401208206639236),(2020,158883322904620),(2021,8523220018653901873302),(2022,13577312605487772336145),(2023,11806425167262682431505),(2024,14093821435703147896863),(2027,9445602263833009979551),(2028,3984960646211910934569),(2029,1121496369484857398),(2031,6247269378149671555078905619709958),(2032,9445746381770938744991),(2033,140754468937943),(2034,111234310031324049505558573),(2036,13208364209366475989071),(2037,14093821435702678134815),(2039,7416415363784491827345),(2040,279807698323486957053413761044),(2042,19647295310230786880356356),(2044,34155954856764911877791785),(2046,9445746396615687774361),(2047,122113314206227216940310560),(2050,7933005262641651941521),(2052,139104932864215),(2053,8302034753246343667857),(2055,25233956985),(2058,1612398075388420194),(2059,13577312605485356417069),(2061,97019248719316160239206408),(2063,824246703007793284),(2069,118209782268051),(2070,1396198901975277621),(2071,31133566345106709893292054),(2073,900819986871140377),(2074,123710025162956),(2075,14906410425564845744160),(2076,77380144799410121357140121),(2077,105563586273341),(2078,1441255788969713689),(2080,96725429056282854917668884),(2081,139103322218524),(2082,1819489987679600669),(2084,13422485529),(2085,16643711001),(2086,51509349549918677013035279974718914564),(2087,18135842865286575351300104),(2088,633901772974222031897009561653),(2089,11363649245956488470569),(2090,11363649242107862032389),(2092,116011228913830),(2093,77380587593335930254500013),(2094,1441187618040913952),(2095,1607818055877165076),(2097,108202661339699891323461673),(2101,1035937872303808537),(2105,113945723119710775861354537),(2107,10201538633),(2108,15237519568273140015145),(2110,13208377720165559361615),(2111,4464530930843183751197),(2112,1720437186975457367),(2113,1720435537103675423),(2115,36574286151886227888332841),(2116,1441187618913386543),(2117,10134659209),(2118,1033125767164584837124),(2119,139104932782273),(2121,14094280846850437333102),(2122,16644833494),(2123,9187491980684071280797),(2125,9076766462650871070879),(2126,1032478867289171909012273487901),(2127,589388335077722505852585262766898217631748),(2128,968374536339767428),(2130,10201538647),(2132,13423018105),(2133,8302003220901925413017),(2134,940931148534693700615275003949),(2135,4058675545121031979039),(2136,5829873724570430832665),(2137,1040432131183157383),(2138,8892344073854175944857),(2139,633901470742749140235861606556),(2140,72846562295392469364818062),(2141,13909408048054568132653),(2142,968358042658816132),(2146,9445872500154502979729),(2147,1035937873578999833),(2148,8302025743298712567953),(2149,1013432526134952140),(2152,720660062952112260),(2155,33249260523575288963399721),(2157,6973414259193159335968),(2158,762607636235218156049880293382),(2162,8523409190181364228249),(2163,5903665252851260727429),(2165,36574286196910128862846993),(2168,139101174472756),(2171,107599010140682711730659369),(2172,7416311780993062330500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b4115862d0369 0x1054005810d0062 0x262c15d813b028a 0x403c2d78ad68063) (w 0x6d43168992836b 0x15442d88a7111d2 0x18e402d441588ee 0x6d44c9405b9322)) (q (w 0x16c453888e900b6 0x22f420a8a5d0aa2 0x2b640b7810d020a 0xaec4c589510062) (w 0x159c15d40318116 0x7b2018c03100b7 0x10f4182408b969e 0x2ae4650814714fe))) (q (q (w 0x6d63858a4f21e2 0x7b608283470c9d 0x29fa182c2551939 0x99c60a44159682) (w 0x18e45d9870f1aba 0x256c2de840b0b32 0x177410a81b5126e 0x32941108ca51292)) (q (w 0x265c15d898b00b6 0x198c4c840318062 0x2d5a02dc6410c6a 0x29bc1eb8221164e) (w 0x161c2ee87750976 0x23485e8da4836b 0x165c62085508b33 0x4340b3800b14ba)))) (q (q (q (w 0x24c20c85990456 0x7b60f690f1194a 0x159a2cbc5dd0ace 0xc42cb899700b6) (w 0x2b5a018c2bb1316 0x23d42de8ccb13ae 0x26b44cb81b51256 0x264c178822b1286)) (q (w 0x24c20c864103da 0x16e2ee8649194a 0x260405784ff1305 0x33544c841b5930e) (w 0x2bcc4c785050ca6 0x16c0da8995015e 0x16e4c582bb0062 0x6d65f8807d0015))) (q (q (w 0x265202dc05b1325 0x16e018805b0c7e 0x265c0f6d08f1329 0x16e4c5803100b6) (w 0x16c0f682f10975 0x16e15d80311316 0xc402d86451329 0x7b66988ca680b7)) (q (w 0x113c224834514e9 0x112611085e90e92 0x27ca20ac1470829 0xc44ca4597820a) (w 0x16660a389ea8063 0x8ac5d28ba910f5 0x17942d488648b5f 0x22e04584bb03e2))))) (q (q (q (q (w 0x75c6eb8a1901d9 0x18c40458413157e 0x3a5437085350b62 0x5140b880491a96) (w 0x2e94326800b082a 0xe820f8c2f1194a 0x1b846a543a1868a 0x1c0c05785d502de)) (q (w 0xbd431882a6882b 0x62c37083a100aa 0x3a4c6ec85510d2a 0x16c46948dfb1b82) (w 0x1bdc381863d0116 0x16bc178908f015e 0x10f42218caf042a 0x1dbc673800b028a))) (q (q (w 0x1462045cb430882 0x29742a8848d1882 0x2c0a2808b0c9a 0x7c410a844119ce) (w 0x1bdc84787030bba 0x16bc5a1876f015e 0x3104295849c8117 0x1614266418b8a96)) (q (w 0xb040c4818b14da 0x1b841a2864d0cea 0x32744ee84150db6 0x16bc0578b1b060a) (w 0x4343198251000e 0xbc48478b5b0b56 0x29b2003cb430ede 0x19e42518c410902)))) (q (q (q (w 0x193436f83630c26 0x1c2208ca5142a 0x4341288b5b0c66 0x1bdc3b7808b000a) (w 0xc4057908f1686 0xaec2ee898b00b6 0xc61158ee2800f 0x5bc02785a70aa9)) (q (w 0x27740b9405b828a 0x6bc0c88c0e8117 0x62e4de80068313 0x1a0c8c9970aee) (w 0x18f458e41f18ab6 0x258c49f892903ce 0x20320f3c0af1306 0x3f6c49e825184ce))) (q (q (w 0x19244a4863d139a 0x1c2da81e712f6 0x25220f3c1f1132a 0x99c4cf81f18c7e) (w 0x2754440837d01be 0x236446888d3167a 0x272c20589a1066e 0x2bc2ea812f0b8a)) (q (w 0x2694492895f1276 0x6444c9800703ce 0xd0c2ea899481bf 0x37e00389bd01be) (w 0xb0426481f5014d 0xa8c5ab81af004e 0xd9c2248e63164e 0x23486840278442)))))) (q (q (q (q (q (w 0x622053cce70442 0x62611083670582 0x29c0c4830521a1 0x1dd42ea8ce7068a) (w 0x29e06f80270442 0x9c05387652129 0x9e003853b01be 0x328c12c84210889)) (q (w 0x2c1b581390dfa 0x5cc0b6802102b6 0xd9c003853b1ada 0x30b2053c027045e) (w 0x434206fc0070baa 0x2345ba80df068e 0x9e013822f014e 0x9c10a8d6d16f1))) (q (q (w 0x9e01382150116 0x1e42045ce05000d 0x9c51e808b0ede 0x2362ae89948117) (w 0x2692053c643000e 0x1c29d80a7137e 0x22e013808b0c86 0x37c37e8d3f1945)) (q (w 0x113c520834506d6 0x22c11787731cc6 0x176a013c367004e 0x2c8449b408b8b5a) (w 0x26544ad80a7a01e 0x43e48788997000e 0x8bc69f802702da 0x37c3b889d081bf)))) (q (q (q (w 0x8bc5ba81730122 0x256c128899081bf 0x86431b8993126e 0x1b144e8802104b2) (w 0x1c057877102e6 0x9c878899707aa 0x26520adc949045e 0x30b400341898ac2)) (q (w 0x56e0ad80df0323 0x37c00387711859 0x8bc7c886c483cf 0x37c0ad81e70322) (w 0x2e64373895281bf 0x21944ea89e70e5e 0x1c542da8ad710ce 0x1c49088e9117a))) (q (q (w 0x43c44cb83d70746 0x56e01380df131a 0x156c0b9809112f5 0x256c1288b048323) (w 0x252400380af1322 0x8ac0c8898c83cf 0x56e06f800702b6 0x62e4ca80df0315)) (q (w 0x56c0c58c7717cd 0x265206fc0df000e 0x37c0ae815b8636 0x1c4c6855d0317) (w 0x24dc2e281228323 0x265c1d1813f131e 0x1c06f802721e2 0x5a436388ac83eb))))) (q (q (q (q (w 0xd0c0fa8f491502 0x6447a38ce3045e 0x7d606f802707aa 0x16c42e28c25126d) (w 0x403c45789e71732 0x37c00381f516e2 0x43c44cb87150316 0xc644c88993004e)) (q (w 0x6441178ce31832 0x9e01380df0686 0x8bc29d8e170f79 0x37e01380071692) (w 0x310c2e184091561 0x279c5cc9081104a 0x1b9c6f5867f0e2a 0x37c4ad8057132e))) (q (q (w 0x40e4045418b800e 0x28b42b0897b19ba 0x14ec0c589930ee6 0x256c02b822f14de) (w 0x15e013800701be 0x256c49b884d131d 0x28b432286371292 0x271c5f384691326)) (q (w 0x22e02b8995000e 0x2f5a02bc0571329 0x3f840ee81d70792 0x193402486310826) (w 0x4f47d68d6502e2 0x1a6c117861514de 0x434082808b0016 0x1bdc38886d5004e)))) (q (q (q (w 0x79a06fc0570ee2 0x271c33f8aad061e 0x42dc27b808b132e 0x2a44003853b01be) (w 0x9c1178a6f0ee2 0x24da09ec94900ae 0x1c06f813d0b8a 0x37c31f898e81bf)) (q (w 0x15c548899707ce 0x32bc70b40578116 0x37e128895a8117 0x24da09ec2151ac9) (w 0x265c045813d01be 0x2c34d80070c22 0x22e013810d020a 0x37e003853b2129))) (q (q (w 0x22e4a480570116 0x14ec0458be72129 0x22e2428057000e 0x2f9c003853b09b9) (w 0x62e04584851326 0x12ec0c5869b0c55 0x1bb45378057131a 0x45c4cb8641131e)) (q (w 0x22c01380070a76 0x1c02b898d0662 0x1f603e894880af 0x29a045c3432165) (w 0x254c05f8997027a 0x2d24045895b000e 0x37c02b80271322 0x1c4a9853b0f7a))))))) (q (q (q (q (q (q (w 0x1e02b852d00ae 0x3d92013c5b11559 0x15e33f8f091736 0x358c5f880310015) (w 0x141a018c22b015e 0x6d2053c5a10a3e 0x8540a084191ac6 0x4ec6b140bf815e)) (q (w 0x3a5404b40df815e 0x45e10a841917e2 0x2bc0a08d4b0831 0x423c4cb413d8e06) (w 0x1cd483c87f68317 0x1a7c4c789490da2 0x156c4bd863d0c92 0x262c3d880070b6a))) (q (q (w 0x1c344a987650316 0x73c4ad8081131a 0x2044c68c9f132e 0x262c4cb81cf12b6) (w 0xc54033418b8316 0x1c41d687e50df6 0x2a7c443812900da 0x11a48318e8310fa)) (q (w 0x198411f82670672 0x1b3409e41299fb2 0x262c0078a55126e 0x4f63b781cf12b6) (w 0x108c72981291291 0x1c344a9818b000e 0x4f45f381cf12b6 0x4a64c98bb11326)))) (q (q (q (w 0x101c03a8cfd06b9 0x1f743fb846f1d0a 0x16d469680571cae 0x2c4c19c86ef0ab6) (w 0x252433f82670e2a 0x311c013811680af 0x5044bd80310a0a 0x24dc02b898b0c7a)) (q (w 0x1dc44c6867f16da 0x1c34d818b02ba 0x18fc4a482670252 0x73c4ad870d12a6) (w 0x62c0ae8056804f 0x254c31f8129000e 0x29544c581cf12b6 0xc638686f5004e))) (q (q (w 0x19fc5e18dbf1625 0x11a40188a870e2a 0x18f452a897b1316 0x18fc4a48267004e) (w 0x254c0c584230dea 0x4a40e7895b0e1a 0xc65438ae8804f 0x263c0c581290846)) (q (w 0x156c3868953004e 0x3f644a4864912f6 0x256c0c581290ca6 0x9c4c78007039e) (w 0x35e202bc70d12a6 0x25ec28287150b7a 0x15c4c580bf126e 0x194c7ec89490c92))))) (q (q (q (q (w 0x73c4ad818b0252 0x254c013898f000e 0x4a421180310e1a 0x254c013898f0316) (w 0x2fc5af40318e1a 0xcc4282898b1af2 0x194c7ec894912f6 0x1c0e7895b0252)) (q (w 0x1c344a98027131e 0xc438a8771131a 0x3f644a486490316 0x4a4013898f0ca6) (w 0x1c4a981cf12b6 0x2522013c18b0e1a 0x1f12018cebb116a 0x252202bc23f15da))) (q (q (w 0xc0c3f840758c8e 0x3adc217843507e6 0x136c44b40bfa0ba 0x2a94094cf3b022f) (w 0x55c7c3413d8d7a 0x64625886668317 0x3c0c5b982d51049 0x22644ea8a9d13ce)) (q (w 0x1a842c785891136 0x1bbc32985f919aa 0x6d633f85050e2a 0x10400bc0172119) (w 0x7ec0f288de83cf 0x7dc0f288fa83eb 0x8ac85888f88457 0x24ec0f5890a8457)))) (q (q (q (w 0x7cc48b425195ee 0x20c46f42bb83fe 0xb5648b800b03f6 0x7bc005808311b9) (w 0x5cc09c82d503ca 0xb560ef816d1ada 0x5c403b81f51241 0x77c16a8b491f32)) (q (w 0x24840fd88e883eb 0x4fc0ef817100ee 0x2d247c942d583ea 0x3e4a0fac1f505aa) (w 0x277a16ac1f514de 0x1347bb838b0d8e 0x5b2178c3430096 0x7d453782f583be))) (q (q (w 0x23a40f78936860b 0xb541828ac50106 0x77c0fa8a6f02e6 0x2ea4720862083eb) (w 0x4fc0a181390016 0x24920a1c1f503be 0x313c3fa88ed03f6 0x20c010847d13d6)) (q (w 0x7d40ef810d02d2 0x2d9400540838286 0x29bc0b48cdf05e2 0x1bdc3828c1e82d3) (w 0x77c0a1816c85ab 0xc166b3800a85e3 0x7ec47682f1020a 0x77c49d8169124a)))))) (q (q (q (q (q (w 0x20c0a181f50846 0xaec18287f482d3 0xbd40418a6f020a 0x5b2041c14302d2) (w 0x7940f9892514de 0x77c0fa81430106 0x24dc0f589070107 0x27c0108f7e8287)) (q (w 0x80400588e91d52 0x53c04181df120e 0x109c3e841698292 0x16c412f8bc50e1e) (w 0x2a0461a83851292 0x3ddc0b486e703be 0x277c4cb83cf046e 0xd0c4a68a3d08fa))) (q (q (w 0x1b4c36881830d8e 0x148479141698286 0x35540eb84a9034a 0x1b440c18383009a) (w 0x23820d2c0b50da6 0xf845f78a751d52 0x6941c28f770836 0x2c34483820111d2)) (q (w 0x60c0b4810f1f0a 0x20c0ef86d10da6 0x6ba0b4c1430326 0x6be04f89dd03a2) (w 0x382a0e8c04d1e45 0x3f1c2a841d78106 0x28bc48c8f77071a 0x5a40eb81530ba2)))) (q (q (q (w 0x23b20a1c3430286 0x242a0b4c8db040a 0x26320ebc201040e 0x20c0a18907040a) (w 0x266453a8c488287 0x41c1e780a10016 0x27ac7bb841b021e 0x1c1440182d50716)) (q (w 0x26620fac343134a 0x2841908c491946 0x43c61483cf1632 0xb541c589eb1eee) (w 0x81448987051006 0x64c0ef834303ea 0x75c0b482510286 0x35d41c341f58106))) (q (q (w 0x27c7bb83cf0042 0x7ee4ef836b06da 0x30a400586f70e0a 0xaee0c983431226) (w 0x1bdc382810f03f5 0xaec10289a51f0a 0x5a40fa814f0292 0x77c1a1825103ae)) (q (w 0x2da0b4c1430106 0x145c29085251976 0x43c04f8bff1a76 0xb8c7c280b78172) (w 0x27c45680d483af 0x3aa40ea810f1446 0x416436881831f0a 0x2e40eb83870d56))))) (q (q (q (q (w 0x6ba04fc343083a 0x27c1e78f85021e 0x56c0f58936813f 0x77c0a18169013e) (w 0x2a7461d8904813f 0xa2c48887dd0c86 0xe1c185825f113a 0x3ddc11b890d1292)) (q (w 0x27144cb8a23177e 0x30a4632800b13be 0x54c0a781491212 0x1c140f7890f11f6) (w 0x244c46d80af0dee 0x50c0c980830686 0x190c1af40b9813e 0xe1c12f8bc711e6))) (q (q (w 0x23bc4cb8f770746 0x288c4dc838d0586 0x1c1400588f1021e 0x53c0a480af0dee) (w 0x8040d088f502a6 0x50c1a1809f0172 0x42c18d8912813f 0x328a05cc1430106)) (q (w 0x35629380db0c6e 0xc3414c87dd0515 0x252411b80d51222 0x13402982771332) (w 0x43c614825f079e 0x243c1c589eb07de 0x2bc382880305aa 0x20c0ef83431226)))) (q (q (q (w 0x27c0b481430326 0x22646ff40d58172 0x250449c8cdb0cfe 0x3ddc06b8935127e) (w 0x28416084f70a4a 0x252461e80d301b6 0x2c026805304ee 0xfbc05781df0846)) (q (w 0xf3c4cc8107021e 0x146c16081d0809b 0x149c3228637050a 0x27ac1e78999009a) (w 0x1c1440182d50716 0x77c2118343015e 0x7ac05c809f02d2 0x28c791404d81aa))) (q (q (w 0x3ddc106804b109e 0x34e29380b51186 0x60c10180a30951 0x75436886d3050a) (w 0x246461183851aaa 0x2a051c0d30a4e 0x3ddc1e7838d1856 0x34c05180d7883a)) (q (w 0x2d9405b800a8147 0x75436982851afa 0x35c48c8c23070a 0x34ac51e40b78f1a) (w 0x24641c2804b034a 0x2ac4a5836881a7 0x2d8c4d680791946 0xf3c58c80a10642)))))))) (q (q (q (q (q (q (q (w 0x34c1f7841d1eee 0x26cc750867f1d52 0x240028c17016a 0x250c05189b7016e) (w 0x2e406a81eb009a 0xd0c0a18169013e 0x20c48383eb03be 0x168c33682b4809b)) (q (w 0x20e631899480f3 0x12a204fc1cd11d1 0x41c0d940a196ba 0x1d9c06540a382fe) (w 0x2e610f90e6816f 0x2d92065cd37120d 0x1bbc77740d38292 0x35e28784f481ab))) (q (q (w 0x3cc206dc6fd0c61 0x1c20841078dda 0x43e1da8c708217 0x18920a1c68b1f85) (w 0x79446241498de2 0x5a61698c38829f 0xa020bfc68703f9 0x1c547c641a599a2)) (q (w 0x7363858582835f 0x31420e8c21f1671 0x8f482641d58d66 0x7d632a860283af) (w 0xf620fdc67f1969 0x19144a441fd8dda 0x80e18f89488403 0x2522106c2491291)))) (q (q (q (w 0x18ec4a44249862e 0xa06314894884a3 0x252215ac6411291 0x18d44a442bb8c5e) (w 0x23e04789488583 0x2522049c0931291 0x9344a440898112 0x9d613a8948849b)) (q (w 0x252213dc27b1291 0xa5c4a4427984f2 0x9de13b8948852f 0xa1214dc29b1291) (w 0xa1c12c4285850e 0xb4e143832e84b3 0x192a16ac2870c99 0xa1c04b42e3850e))) (q (q (w 0x1b043948606812f 0xa1e377835d06ae 0xe1422282750795 0x2952178c153082e) (w 0x334c18942f58eda 0xcfc16c813c860b 0x3cec083837706f6 0x428209ec71507f2)) (q (w 0x1c2c3ea42d98112 0x243c0138972861f 0xb941c24313815e 0x22145ea42e584ea) (w 0x13e42dd431791ae 0xc7e1da8dd28633 0x12a2190c04302c9 0x12f45f081d30bae))))) (q (q (q (q (w 0x174449b41d38eda 0x12406c432f9316 0x1634449404981ba 0x407c025800a81bb) (w 0xcfe03e800a8097 0x35145f88e5f15c9 0x10321a2c1470442 0x19fc6e48f091e22)) (q (w 0x22bc4f388b113aa 0x15421a3c7150e1e 0x4642d886b9202a 0x102c4f18a010eb2) (w 0x279c54e88bb167a 0x19fc375870f115e 0x9dc0aa838486c7 0xdf61d88f0a86db))) (q (q (w 0x2b92047c08f02e1 0x51c0b8816d1c4e 0xe360f489008707 0x4640a3869312bd) (w 0xabc1fc872a8743 0x6160c2834c855f 0xa121a6c279061d 0x5e40ce43c99d26)) (q (w 0x8ec122417983ca 0x2ad439887190e2e 0xc343768653117e 0x207c44f881b13aa) (w 0x9161dd81f7191a 0x2cf44f38a4b1905 0xf3e20588bb115e 0x1c3c3598e651c85)))) (q (q (q (w 0xf3e2058121079e 0x2a744f386bb1149 0x330424786a087ab 0xf6632988731132) (w 0x22421f0c3c10245 0x30bc84985b104be 0xf9e33f8a9d13ce 0xe8449d43eb9bd6)) (q (w 0x154477581dc8743 0x7b60f687da880f 0x279c5398d071e25 0x10460ef90da881b) (w 0x3572209c1271fe9 0x10561338ce10b62 0x2cf44ea89e70279 0x4f645d88b1115e))) (q (q (w 0x3b3220dc1191b15 0x9341b3442189d2 0xfbc5184427821a 0x1340a9880307ce) (w 0x11062068818887b 0xb62221c3f90c45 0xba4142444584f2 0xd2c0a6902b0712)) (q (w 0x112627e8c9485d3 0x3862227c24f16f5 0x183c005447d875a 0xa5e03e8089052e) (w 0xeec1d48fc90411 0x1ac11e904e891f 0x128e133888e80d7 0x1bbc33082430c0d)))))) (q (q (q (q (q (w 0xa3403183148487 0x437407b8efd162e 0x130c37d83bd0756 0x41543f29053047e) (w 0xb7a18ac3390f2a 0xb640058bad0842 0x2fb216cc07d0112 0xbac05e43bd8b9e)) (q (w 0x39e46948a9b09e2 0x2f62e7847b2172 0x1a6482d82d30d61 0x2040f4895a85a7) (w 0x19bc358442192da 0x2fa44a244c98a3e 0x12a2266c9b512d2 0x29c25444dd97c2))) (q (q (w 0x29e1178be117ca 0x1f4274c0890015 0x13d6106895489e3 0x4e609c81050f15) (w 0x13f613b81551585 0xf8e52783e309e9 0x2c19b824d06dd 0x4640a883770f1a)) (q (w 0x14dc06944f5945e 0x141e1f78b4681a7 0x2bc21c6c38d1229 0xc447e645178442) (w 0x146e7258b7e8a33 0x14860498beb203d 0x88c4ff452b8446 0xa6a2c1c0930aef)))) (q (q (q (w 0x92a15cc3810572 0x92e114844d0492 0x10bc02082ad0539 0x7cc1fb8dc5059e) (w 0x4dc278429d96de 0xb3e1a1834c826f 0xa121a6c54b092d 0x87c0fc438185d6)) (q (w 0x278c20982dc83f3 0x9945b783f704c2 0x238a209c339167a 0x143224bc91b1ab6) (w 0x11ec2a844d589aa 0xade15b8b628a97 0x43722c2c1411071 0x22ec3ca83390df6))) (q (q (w 0x12a2c4c6eb0e1e 0x14c1c0404b97e2 0x47a588aa8703 0x14e02982848b4f) (w 0xa142c1471231 0x28fa001c03502c2 0x1c48641618672 0x16ae1d68cc88b53)) (q (w 0xb722d4c5a912e1 0x16424045ad876a 0x94412e40599dd6 0x12060a988fa84bb) (w 0xbac7758a651c35 0x51c385841d03ba 0x2ef48418a5285d7 0xb740208ff4883b))))) (q (q (q (q (w 0x2cf43bd86eb07f2 0x12060a384808b5f 0x16ee7e78fb30a31 0x13c4105814102e1) (w 0x75441d45cf81be 0x10e02181348bab 0x4d641187952081 0x26522edc6db0d9d)) (q (w 0x173c06545e78402 0x21d436185d48b9f 0x234446984650912 0x1bc470485f90746) (w 0x263c01d8d690672 0x56c0f8893712b6 0x1c0c2b485df0b9e 0x179c0578c091326))) (q (q (w 0x254c2c387b1132a 0xee4ca854912f6 0x256c1fc84411599 0x254c483815b0282) (w 0x321c49b83b31326 0xec4ca82011242 0xec2a48d368077 0x173c49b403b932a)) (q (w 0x265401d8a330976 0x2cda2e7c9950a92 0x173c4cb45d59eee 0x417c73f403b8076) (w 0x18f44c745cf847e 0x264c301cd8d0bd3 0x234c4408a888c23 0x34dc32186108c27)))) (q (q (q (w 0x256a308c03b132a 0x18444a9815b0bc6 0x3d3c55545e38076 0x206c40f8a77113e) (w 0x2ca40054611861a 0x87c56946218d2e 0x227c3408dfe8c47 0x205a308c81f0c22)) (q (w 0x3b4a312c9930946 0xc344a3814918ea 0x13ac25446298cfe 0x228a275cb110b4a) (w 0x23a403785191da2 0x3d4314898f09d6 0xc6c0a9820501fa 0x19fc674895b126e))) (q (q (w 0x264c18686250946 0x128c0ad895a8b4b 0x265c4c985a50a02 0x254c4ca85e30076) (w 0x34cc23281128b4b 0x1d2c7b8871307ba 0xe8c32884b704c6 0x161c5428ff11da6)) (q (w 0x12e404e4625861a 0x3cd4068879d047a 0x1f943d38135206e 0x142c28c88a31046) (w 0x263c27588e900de 0x8142b4897b0c4a 0x256c49b831b02a6 0x302418684a31a8e))))))) (q (q (q (q (q (q (w 0x64c4cb86f31326 0x3d8c529409d815e 0x13e42f08bdd1df2 0x206c30889e714ee) (w 0x7fc21a8a851032 0xc342c8858b0766 0x2744c98c091242 0x2bc2f1803b0b4a)) (q (w 0x3f8a01dc953132a 0xec4cb869b1d66 0x256a01dc5e3132a 0x73c4c9809d8946) (w 0x4d6804898c81a3 0x186c2eb44b98076 0x207c6bb44eb8eda 0xc2c03782910fc6))) (q (q (w 0x2f8c248893711d2 0x8fc27584a90a3e 0x18dc3d9876d131e 0x17ea285c98d120e) (w 0x1ecc3b68ffd09d6 0x142c1004569931a 0x392c02c450b8ad2 0x2d742f784e70aa2)) (q (w 0x24dc1f7821102a6 0x12bc2db895b065e 0x1c0c057853b1dae 0x1664838993076a) (w 0x154413b8e4b17ed 0x54c5ae8dc70bde 0x256c19789370422 0x2bc29d8ed7095e)))) (q (q (q (w 0x241c02c83b50e06 0x142c4a98993131a 0x3b5c4ad4059932e 0x73c4a9899309cf) (w 0x12e44cb850b00b2 0x103202cc03b0b0e 0x12e61fc8849205a 0xcba285c135132d)) (q (w 0x17b44f385b10d7e 0x12a479e851f0fee 0x1ecc3b684eb131e 0x24da2b4c53b0c6e) (w 0xfbc54e832f186e 0x206460484af12b6 0xc346468acf0a72 0x2bc29d85691326))) (q (q (w 0x15a60fb86ef076a 0x54c0f886cb131d 0xa4257895b126e 0x14042b482011326) (w 0x2634490890703ee 0x1c0c28583b512a6 0x1a6419384c88053 0xd3c1698723054e)) (q (w 0x19ac28f80b7151a 0x1bcc05787b30952 0xa2169c40f0ec6 0xa602c803b0b0e) (w 0x77c50783ff065d 0x147c2f685f70b62 0x1ecc3b684eb0952 0x73c4ad43278a76))))) (q (q (q (q (w 0x1c5419380d0869f 0x40244cb88a71322 0x264a068c98d015e 0x73c27343278402) (w 0x40244cb832712a6 0x164014898d01a2 0xa64ca803b0b0e 0x84424f85f30951)) (q (w 0x60a01dc7670ba2 0x16629a8f810da2 0x1d2c1e98fcb05d5 0x1b6436686e10eee) (w 0x40d2068c14109e6 0x60e26385f10a3e 0x1152047c22d011d 0xbae4c689070d36))) (q (q (w 0xd82193c2671a01 0x423c4b643618cfe 0x2c245e9440f8052 0x21dc71e83070472) (w 0x25b222ac67f04ce 0x224c22a449f8052 0x21dc20484030b1e 0x14c0ee44558cfe)) (q (w 0x54c1078385186a 0x12ec2d88b5f082e 0x142e31e80ca80a7 0x142c4cb89cd131d) (w 0x14e057899100a6 0x1bbc0b087af17b5 0x1fdc1e1811d132e 0x99c19c90791cae)))) (q (q (q (w 0x19fc43b84090806 0x16e422a89968a17 0x14c4ad850b0b66 0x892029c0af1322) (w 0x194c0898c27075a 0x2dcc0f8898f198a 0x234446989d51102 0x19fc4cb87151e12)) (q (w 0xdcc4c980af1322 0x30d41018180844b 0x2d7c0a9820f05e2 0x60625d82250b62) (w 0x7c44c781b50469 0x2bc4c88993132e 0x14c0c085df12b6 0x4ca029c993120e))) (q (q (w 0x14c4c64133877e 0x14e175840f093e 0x244a0c0c6f505a9 0x14c4d281b5991e) (w 0x89638387ce80a7 0x7a604081e912cd 0x1edc5de88750485 0x4641f681650722)) (q (w 0x13247a38783088e 0x17e425587730cfa 0x17b42708afa846b 0x90e36680af1b5e) (w 0x264c4c783e11241 0x2ba44c742eb92a6 0x3d1a178c9531326 0xbc21c8cbd10406)))))) (q (q (q (q (q (w 0x90c2d882eb0452 0x29540f88549132e 0x265438187710d3e 0xa44b6858700a6) (w 0x264c268895a85e3 0x126412143e192a6 0x24dc1f08a570dae 0x1dc42f885ed043a)) (q (w 0xa42108997120e 0x90e02989950b0e 0xf8452b86f505d5 0x90c2d885d1126e) (w 0x10844cb8771120e 0x90e02989950052 0x264c6048c471559 0x2bc0c08a5685d7))) (q (q (w 0x16c427b82ea8303 0x8a484b84930bee 0x1dc421089970486 0x161c4ca80af0052) (w 0xa44b6805305e2 0x122411a8fbc8487 0x15c79982f70fee 0x163411f895b0b9e)) (q (w 0x24844c7800f0782 0x2c040ef863712a6 0x80434d8be7090a 0x17b42e88937133a) (w 0x10844cb89070a02 0x147c2fb82290052 0x1db43d984eb0952 0x161c4ca80530486)))) (q (q (q (w 0x2af2007c02912da 0xa60b9816d0112 0x146a029c773014d 0x9c24f40a780b2) (w 0x25b2007c00f132a 0xefc3f54235804e 0xbec0674243875a 0x26c0b2811b0382)) (q (w 0x386a037c17700de 0x3bac2ac86e10702 0x1c2c2e88e1e8137 0x46e2ab845a819f) (w 0x54c575855716b1 0x70611485d103b6 0x12406c80c30659 0x105c7a382c5058e))) (q (q (w 0x149c1188c01089a 0x31c03740498ee6 0x1ee43c9819d033e 0x3ccc3fe87ff0f4a) (w 0x3ec039823f00ae 0x26c0ee406f8782 0x30e73784c28137 0xb82063c3390985)) (q (w 0x350c2468e2509c6 0x11dc3838147034a 0x2064566419d9c02 0x14620cfc3b30972) (w 0x76e33f83e71132 0x11fc0b7802b0535 0x26a015c4f1066a 0x51c7c082171c9a))))) (q (q (q (q (w 0x394477582df0e16 0x3dc07f8f268463 0x1a3c05e42c58672 0x7cc2de8a16817b) (w 0x5b408184f0858f 0x13c428b42f182e2 0xbee178813b157a 0x1e02069c0d30015)) (q (w 0x298a196c12b024e 0xed41ff8ad5140a 0x83c1018fd6866b 0x3be402242039662) (w 0xe0630f8934841f 0x4d64ca80cb0269 0x194c665860519a9 0x25cc207c67f07db))) (q (q (w 0xe44125444792e2 0xfb44c7424b8452 0x2bc0f889910cfe 0x3b5c4b643918dde) (w 0xe444cb43ed92b6 0x264c4ca8135001e 0x1e5401e439192f6 0x2b2c43f88cb0472)) (q (w 0x1bbc38a878f0e5e 0x311c68d8808807b 0x31ec27b8ea90786 0x1fac10e8bdf0f5e) (w 0x100c19c8937064e 0xa7c3fd867f10ee 0x1c54377833909a2 0x1dc40c0899112b6)))) (q (q (q (w 0x26a0c0c5d7015e 0xcbc28081530422 0xcd401e83ef126e 0x1bbc4b683b50b6e) (w 0x2bc29d899107da 0x4d44cb89930302 0xe44065800f131a 0xf64bd8907132a)) (q (w 0x50455e8109122d 0x16ec7af817302e2 0x26e33f83f9033e 0x14b44b682c712b6) (w 0x141406f84f1004e 0x265401e800f039e 0xf9a09ac98d1326 0x2b544b088c1028e))) (q (q (w 0xed44c8840f1dae 0x2bc4c986ef088e 0x28844cb81f1004e 0x265400781350e06) (w 0x13e46394135807a 0xb1c0f98fff1c12 0x26c40c826d0b7a 0x14ec1fc84b9111e)) (q (w 0x84c10f83808137 0x51c68a81db11ce 0x28844bf809b12b2 0x1c0c29d83291312) (w 0x9c4b580df09e2 0x26140f889810de2 0x3c09a80af1306 0x14b204dc03d132a))))))))) (q (q (q (q (q (q (q (q (w 0x4d61a782350946 0x2a6c5ef8d7b09c9 0xed42d68db48303 0x85c0c0419f87f2) (w 0x76e22084328303 0x265401e81350135 0x26e377819e807b 0x263a01ec03d1325)) (q (w 0xf54460413589fe 0x8e638a85f91996 0xf4136c5491329 0x30e0618c88864f) (w 0x14b419c867f131e 0xc14643299326 0xbcc817865704ce 0x302411f8fd90fbe))) (q (q (w 0x3d407e898f1322 0x2bc29d863d0652 0xce406140039326 0x265400189068187) (w 0x4d2001c327007a 0xa4c4cb41358c7a 0x7f2146c95b12da 0x4d20fec23f0ca6)) (q (w 0x12144c9852d0a76 0x10844af4135851a 0x269c3798a57132e 0x263a146c135132e) (w 0x8a460841fd83fa 0x7f4280898d131e 0x14b431e896d0e2a 0x7f609a828d1326)))) (q (q (q (w 0xe344868b930351 0x243c481890b0c7a 0x264c001813503fa 0xf44ca80af001e) (w 0x3d843064003864e 0x3adc43a889f1dbe 0x206c40f85b90b66 0xfd40bd89471d72)) (q (w 0x814070823f0de2 0xc34251890f1352 0x26aa070c3f90672 0x4d648889b10e56) (w 0x15f2070c3f901c2 0x128c4d089a91442 0xfe40708135015e 0x38638180af0c7a))) (q (q (w 0x2a744f38e69186d 0x2fc64041358cfe 0x221c442882310d2 0x1ae438d87531512) (w 0xc340ed83ef0cfe 0xfbc3098756817f 0x34cc0a98a83017e 0x195413187ef126e)) (q (w 0x251c5e681491da6 0x263c11f86f10bf2 0xc34674867f040a 0x256c31e852d120e) (w 0xc9c007899301c2 0x2fe0018995007a 0x98c3cc88530add 0x263c4a381491da6))))) (q (q (q (q (w 0x121405789910cfe 0x2fc31e830d0a76 0x265401e83270006 0x2fe1f781348007) (w 0x3863cc88530ae5 0x2002001c0031325 0xc4329835306a2 0xc4c4b882391996)) (q (w 0x24ca018c7031326 0x13ec20580f1200a 0x19fc86b88770186 0x13ec7e640c39326) (w 0x235420e41fd91ca 0x44c441871b0e3a 0x13dc24e84651962 0x24cc2de83190bca))) (q (q (w 0x11440fe809111fa 0x226473f877d18d6 0x25bc1f3886510e6 0x1bc44c9867f1566) (w 0x21ac0ef81470bf2 0x18f44b880c312ae 0x9c2a4815d0626 0x30c01889788187)) (q (w 0x121431e89710de2 0x5ea018c02702ba 0xd3a061c5bd03e6 0xc42a4852d0946) (w 0x3c4ca803d0006 0x265410080039326 0x263c37882ae8063 0x12201ec69b0a5a)))) (q (q (q (w 0x1bc02b88e905ee 0x10dc49081e10782 0x256c0678b23126e 0x1a6c5f38073131e) (w 0xf44c68421132e 0x3c06589070c6e 0x25b40188003132a 0x2dc1d1842a8063)) (q (w 0x24dc0d084a907fe 0x431415f83bd11d2 0x24da01ec9212086 0x23a43c9821b02f2) (w 0xc2c3ff84cf17c2 0x3f0422982f90606 0xb4c2e780571e7a 0xf40c983b301f6))) (q (q (w 0x175c4c8898f047e 0x108c0578073131a 0x25ec3b082010c6e 0x23a455d8936807b) (w 0xdfc6f4898d0eda 0xed456a88cb1046 0x32c01e89970dde 0x3c4ca80030402)) (q (w 0x2f9a018c9070062 0x2654001803d8d36 0x5ba018c031090a 0x1ae457f40499792) (w 0xe44c7405783da 0x29dc43a87e31106 0x26443ed88051012 0x26d201cc95b07f2)))))) (q (q (q (q (q (w 0x18dc01c406f8b26 0x2bc3b086f314ae 0x1bbc0cf834e8073 0x80411a8039132e) (w 0x3c4ca80030062 0xf040ac89f48007 0x11b42e18112801f 0x21b439640318e2a)) (q (w 0xbfa01cc71515aa 0x1e1c3f58f0f0d16 0x18603080690f02 0x2cc410182490795) (w 0x11a4133805680d3 0x2aa402540578672 0x4fc20b816d00a2 0x2fac573859a80a3))) (q (q (w 0xd6465b835c819f 0x262c198898c8227 0xc4c541598006 0x3d943598e7c82f3) (w 0x3a140eb85410226 0x102420183790262 0x41e47fc8e570fee 0x152413383390cfe)) (q (w 0x5e44ca85b512a6 0x44e4c9895b02b2 0x5e40898aa31329 0x56611a89068227) (w 0x44e4c681131241 0x44c0cfc421132d 0xce400789808343 0x3e81981f10ac6)))) (q (q (q (w 0x1fdc42483c320d5 0x3ec81981251ba6 0xf044ca80af02f2 0x75c007899283af) (w 0x3e0bc89950342 0x75e4ca800306bd 0x9c483400f801e 0x224a0f6c00f132a)) (q (w 0x4204621872d0b86 0x1e544f388cb1e12 0x1bbc14f835b0fee 0x80e38a867f0672) (w 0x265418980031316 0x5cc09b816c840b 0x6546d44137842e 0x27b409783170332))) (q (q (w 0x4dc49985c50816 0xf04377820501e2 0xc4c001898b08d2 0x427a09bc9951206) (w 0x221c07b80ff0806 0x2ed4101861d053e 0x11a41e086ef0e2a 0x262c4b5813704ce)) (q (w 0x265400783130006 0x67c0f689570226 0x9c48841378226 0xc6c09b417392ea) (w 0x3e4ca800f02e6 0x158c4ac81250885 0x4de007817903ee 0x4da0b9c56302f1))))) (q (q (q (q (w 0x7c4056413783ae 0x2744a9419992b6 0xc4ca89970332 0x666273852c813b) (w 0x3c0898995013a 0x264c09b815b12f6 0x256c2518990801f 0x6844ca80af04da)) (q (w 0x2b1c4c7409d801e 0x27431e85490636 0x264c00781a1132a 0x374c0928796813b) (w 0x6a2089c33904ce 0x256a092c23f1a32 0xf0407d89910226 0x9b40bc8159015e))) (q (q (w 0x4942f44113932a 0x44c136831b0a5a 0x2744ca800f1326 0x2740cc8994801f) (w 0x6c2089c993001e 0x2edc7d089f108fa 0x30244c7814916a6 0x3ec1e086ef0e2a)) (q (w 0xc4c5831b1322 0x26540f88373015e 0x3c04e81131326 0xcf41238bce824b) (w 0x2a7453b89f50d82 0x206440d858d0b2a 0x7dc5c2806b1a22 0xc6c18683c101f6)))) (q (q (q (w 0x3c04e81790a5a 0x264c4ca8113024a 0x157c0ac400f9242 0xc4ca898b131a) (w 0x27628984a880d7 0xfe46c58807038d 0x262a089c67f0672 0x2642092c00305ce)) (q (w 0x262c1a780af0226 0xbc2089c9950006 0x46409789370416 0x241c1a7800f0226) (w 0x128c4ca80031316 0x26340928907069e 0x1ac4ca80af1322 0x1524824406b9326))) (q (q (w 0xc4ca898b0227 0x2560018094824b 0x17dc10881fb126d 0x18f44c784a51c96) (w 0x10844c98125012a 0x2bc4c885a30de6 0x26544cb8763001e 0x2b44bd412580d6)) (q (w 0x128c1a7854903e2 0x10844c98907069e 0x1ac4cb8991024a 0x4964ca80af0006) (w 0x2f1c1fe83f30089 0x4be6978fa10222 0x9e499802711f5 0x24da09bc1591329))))))) (q (q (q (q (q (q (w 0x3c034824b07c2 0x1ac4ca8771024a 0x13dc29282ea80d3 0x2bc6c785f70b62) (w 0x27342f441498ee2 0x32ec28785f50b62 0x1a42b1897b0292 0x5644b682290ee2)) (q (w 0x2bc001898b1322 0x1ac092800f132a 0x264418d84e6801f 0x4940078995015e) (w 0x4bc4c74069812a 0x26441da8ed703e2 0x4940078995015e 0x1a400781250c06))) (q (q (w 0xf2007c993132a 0xf6007899502e6 0x2472034c1af1155 0x2bc037406b83c2) (w 0x1be007869b132a 0x15c2c38c53129d 0xce437783f915be 0x5643b68267076a)) (q (w 0x262c05789910af6 0x265401e82010006 0x373c57f4057801e 0xfe404d87150b0e) (w 0x4da04ac5230672 0xf4483409b807a 0x4be2f3800e824b 0x3c34d8be71329)))) (q (q (q (w 0xe001898b0ab6 0x265c4ad84ad1321 0xc4c681cf015e 0x4964ca8125001e) (w 0x15e001898d00ae 0x1bc133809512f5 0xc4c6876d025e 0x1c9c02b800f132a)) (q (w 0x26542bd809b024a 0x2e2414a4003807a 0x1c140578217027e 0xf60208270801f) (w 0xc3758af906b5 0x1be156901680af 0x24da04ac5670005 0x16ba04dc921013e))) (q (q (w 0x2cf40018df7023a 0x334c269885c813f 0x33bc0bf81ab143a 0x356423e86590b1a) (w 0xc37580fb0736 0x6ec1cb411d8e2a 0xeb419d8cbd080a 0x1c5445789e71176)) (q (w 0x185c0228618824b 0x1bac51d835a825f 0x62c09741378006 0x52633f86bd0d82) (w 0xea0b9d0770005 0x198456d403b9622 0x16aa0bcc003077e 0xc3758f0310da))))) (q (q (q (q (w 0xeb465e87ed0b8e 0x265a0ccc0030dd6 0x3fd402b41a18136 0xb441fc8d8b0082) (w 0x15e07a80fd0672 0x3d61df843f026d 0x4de00186eb02c5 0xc37582ab1be5)) (q (w 0x158400141638762 0x3540f383768353 0x2c2a0d5c3390806 0x37dc0af831f03ce) (w 0xed400186eb07f2 0x1bac85d870e82bf 0xd2c7a441b18006 0xa0ddc70b029a))) (q (q (w 0x135435341c78aba 0xeac1ad41cf8cce 0x75e00186eb0676 0x2c7a0f0c19f1319) (w 0x263201ec3f9007a 0x15ac0f041a18342 0x54c2a841e78006 0xcbc4ad893708ee)) (q (w 0x15ac4c68c6312f6 0x7ee160897a83db 0x264a101c99102e6 0xa102c9910576) (w 0x318c00142358ad6 0x91e2b280028473 0x27a125cf771a09 0xc37587950f5e)))) (q (q (q (w 0x79c38788bb0672 0x27e10180030dd6 0x264a04ec51d0139 0x35dc7d2826d861a) (w 0x23a40d09043044e 0x39c72e8921131a 0x7b454b81a187fe 0x1bac2b581e71322)) (q (w 0x14ec101800302e6 0xc6318997013e 0x98c0ab8256813f 0x10c0b241578d16) (w 0x4bc3c4875500c2 0x5240b48f0f060a 0x10bc35e86c1067a 0x2d2c0a781d71716))) (q (q (w 0xecc0fb84750ed2 0x1e543dd882301f6 0x22bc4f38a9d1176 0x10e00186eb0e1e) (w 0x20bc3ae86b91fd1 0x1f0a030c3f91e76 0x263482189930ece 0x1e1c26c80610cfe)) (q (w 0x326402083a31ee2 0x58c02b8de305a2 0x208c45b833907f2 0x2a7445d8795167a) (w 0x1c3c45789e70a76 0x15e00181e10dd6 0x4bc71f868908e1 0x1e643eb87ef1066)))))) (q (q (q (q (q (w 0x54c10880a68293 0x171c1d8882e814f 0x29344c98c091fa2 0x24dc1ff8de90746) (w 0x256c490898f014e 0x18544c6904312f6 0x279c54e88bb1046 0xc375870f115e)) (q (w 0x78429d804300ae 0x115c3328d9483af 0x7241de84a90956 0x263482189930ece) (w 0x20ac446867f0002 0x1fbc3f8812f0292 0x22ec3ca8137102a 0x1c3c457853b153a))) (q (q (w 0x17e400181e10dd6 0x182c58186068293 0x1bac7b883551056 0x24da0f3c5f90006) (w 0x10dc4bd895b014e 0x37a44c681732086 0x75c0a480fd03ce 0x22c443a88bb1046)) (q (w 0x15c00186eb0e1e 0x8d40f0853b0086 0x217a021c173013e 0x135c5b385c91062) (w 0x348c35c871b0c2e 0x5a41fe87590eba 0x22bc4f38a9d0d16 0x15e00186eb0e1e)))) (q (q (q (w 0x8d40f0853b0086 0x10e11c809f02e6 0x3f7c36080650641 0x3ec1d981f71696) (w 0x2a7445d87950f76 0xc375870f115e 0x844588851a80cb 0x68449b8921014f)) (q (w 0x208c4c6897b2086 0x279c0ab88bb00ca 0x1bac38788af153a 0xc63181e10006) (w 0x5cc04f82350086 0x98c78f87568087 0x10c4cb409f8d16 0x22ec3ca80f48087))) (q (q (w 0x47207ac8b113aa 0x24da07ec0030fb2 0x318c08ec96d1ade 0xb044c8414992f6) (w 0x25ec15a898e82d3 0xc33f83930ca6 0x264c0a4898c8343 0x10c11a80030342)) (q (w 0x25620a4c20302e6 0x33b20d0c96b0542 0xe6a0ebcb350cbe 0x2e620f3c0030ca6) (w 0x27544f38b730cf6 0x1c3c45888af1e22 0xc375867f1b92 0xa844b642278e2a))))) (q (q (q (q (w 0x1d44bd423992b6 0x5cc10182271326 0x2120a4c1490086 0xe2101c0030dd6) (w 0x95e4ea85c10b8e 0x37a41ff881b141e 0x3ec1da86eb03d6 0x46a131c7150006)) (q (w 0x1c2c108815315d6 0x262c197893712b6 0xc108c0231242 0x524123826301f6) (w 0x5cc4bd8043046a 0x206a146c235131a 0x1bac6f48b0704ae 0x25ea12bc3b50006))) (q (q (w 0xa4e00182570422 0x264a14fc14f0005 0x263c0f382ab80ea 0x91c11a8293056a) (w 0x10c0a4828d02e6 0x8d44c6817312f6 0x264402b80648293 0xa7c2ee800303da)) (q (w 0x1bac07d81f7159e 0x95a02bc3b50006 0xc02b821104c6 0x227c07e40578bba) (w 0x22dc07a879513ce 0x264c80788bb115e 0x25b44c589371ade 0x3ec02b85dd0006)))) (q (q (q (w 0x89c425898e80cb 0x194509823903ce 0x212a032c0570006 0xd744c7840104ce) (w 0xce400186eb0986 0x100c3f68cee81eb 0x2cc39784b719ea 0x1c5400186eb1166)) (q (w 0xeb475682428167 0x27544f380f50166 0x6c40c68b3d0f2a 0x256c45d88b1115e) (w 0x248449b81c1201e 0x1c54001896d1316 0x52403280570bba 0x3a3a059c1730086))) (q (q (w 0x209c7b98cf11de6 0x1e1411f86531996 0x2dcc0cc8461131e 0x21d44ea89e70c4e) (w 0x89c45888af1322 0x1c543758239201e 0xc02b80650bba 0x2124457900e80af)) (q (w 0x2cc00180571b66 0x42a4021814902e6 0x10e001843b0006 0xc37583b500d1) (w 0xc2b2804280af 0x28fc35e8b728087 0x10e021890680cb 0x1a60a9870b0235)))))))) (q (q (q (q (q (q (w 0x14f2030c16300c1 0x2ce3298adb1472 0x41e41e18d091ec9 0x3ee65d818681eb) (w 0x5740a782c51695 0x10419c87950086 0x1c3c45d8b3d07f2 0x255a07ec0030dd6)) (q (w 0x34520a4c96900ba 0x2bc20b9ce5f088a 0x10c1788ac50112 0x357c01583848113) (w 0x3b84815808f061e 0xae0218279028e 0x81434d842312b6 0x24820c3c98b1322))) (q (q (w 0x2f7401e41b181fa 0x203c07885b1026e 0x46402180b902da 0x24dc87588e91bee) (w 0x58c0d882231dc2 0x2cf43ca89e7030e 0x1c3c45d88af1046 0x10c10286eb1322)) (q (w 0x5ca01ec0031316 0xae021802b045e 0x343205cc69b12b6 0x1964205858d072e) (w 0xe6c49e872f032a 0x1e540f383c11772 0x2dcc45789e71176 0x1c3c45889d50e2a)))) (q (q (q (w 0x4de19c80030dd6 0x278c0b9c00d0659 0x330c205880f0486 0x131449389170b62) (w 0xac0218ee1026e 0x275445d8b3d0d36 0x22bc38a818d1162 0xae00186eb0e1e)) (q (w 0xac11182fb12d9 0xf40cf80430172 0xe4a015c2051316 0x194c001869b1812) (w 0x25cc021805d136a 0x81401e802b1352 0x5041d0402b9316 0xac4c6403d8086))) (q (q (w 0x4b420580408057 0x2ee41cd80f7126e 0x1e5459e83390782 0xc375870f1176) (w 0x4b617d80428173 0xae4c882810055 0xac386818903f5 0x3bc49b41378006)) (q (w 0x10c11182171242 0x4de09b899081df 0x5c1ad4187853a 0x57400186eb06b2) (w 0x88409640178086 0x4dc1608566831b 0x2820cac0030c2a 0x1c7a050c1410e02))))) (q (q (q (q (w 0x12dc2e185bf20fe 0x22cc5aa8bc5168e 0xfe41da80030dd6 0x7065cb80028363) (w 0x71c4ad81b112d9 0x28042a28f1283cf 0x24847aa899303db 0x4640b680f11696)) (q (w 0x22bc59e87951bee 0xce4375870f1176 0x2634077804307f2 0x256c4b68003038e) (w 0x6540f389971322 0xad424540ef8382 0x256c03a892d126e 0x10c0e38137131a))) (q (q (w 0x15740f041378382 0x3bc211813703cf 0x53c49b40ef8006 0x24c2958e231242) (w 0x25b40e3898d0382 0x4de02180ef0006 0x263a0e0c1951321 0x24841e082b50166)) (q (w 0x15845cb85210542 0x7040e3898d045e 0x4dc02180ef0006 0xc09b842303ce) (w 0x42b43f840b39316 0xffc5c684a1024a 0xed400187150dd6 0x22c44ea88bb1046)))) (q (q (q (w 0x1cbc25b83ff178a 0x1c5463686eb076a 0x3be45889d50006 0x61c092c3630555) (w 0x1c3c45d8b3d1046 0x2cc00185670dd6 0x12a42558bbc826f 0x24dc58883a50e02)) (q (w 0x1840218921002e 0x121454e88b705ae 0x14ec07e83390ace 0x37dc3ca882302c6) (w 0x31fc45d8b3d0082 0x1c3c45789e707f2 0x264400180b30dd6 0x256c0ca8137132e))) (q (q (w 0x5740af895a80c3 0x2cf403081378086 0x22c44ea88bb0f2a 0x25b400186eb0e1e) (w 0x24847aa899280c3 0x1d9c0e4905082bf 0x88c4cb80171326 0x10c4c684b91242)) (q (w 0x1840158795115e 0x37dc29d80fd0672 0x22ec59e83f90082 0xc05986eb0e1e) (w 0x58e0af898c802f 0x11477d83fb11c5 0xa641be8ef90b62 0x259433f8fd11e26)))))) (q (q (w 0xffc48d85a31eaa 0x22ec4118043029e 0x1bac38788af13ce 0xc4452841878006) (w 0x17bc4718f6709ee 0x17446b0900b01d2 0x61c4988a9b042e 0x1bac38788b7113e)) (w 0x257c29d802b0006 0x74c0430166 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,983093),(3,12953264180),(7,9187491959240775688345),(9,4464634521330859188229),(11,58035154514827122275950632),(17,563016478237319193),(18,66800826099900788803485832),(19,1121483172929060888),(20,968361891083747368),(21,459419944321720360),(24,4612194981816908308559),(28,940872213068828986233145753628),(29,76473450434699700171169949),(30,11437990250224087203893),(31,9334921796638550655048),(32,1396149973036736519),(33,1245237),(34,21460573363691889757585447),(35,130868802688602808906743815),(36,5756073284212867784757),(37,7010586994712637522066),(38,100609676443681),(40,62266800977612557794877584),(41,8892344071654615523481),(43,63477127932411746995665101302867853318),(44,8302021239695863947414),(45,74356870853012241870020660),(46,1139534415212847257),(48,864791190523256872),(50,114859316620751256066301993),(51,49182916603560622927600243270150668292),(52,8302003219252859297951),(53,7084252321032924553241),(55,1657386792661786669),(58,16174882856),(60,9335137992513898651700),(62,84121834545192),(64,139103321989175),(65,16644751385),(66,113945870707176913198833729),(68,824246703275548712),(69,1040432129505288244),(70,16643792983),(71,1013394038865403944),(73,110511187370024),(74,13422567477),(75,7379346223155702169641),(77,1139534402796355600),(78,119860794826897),(79,14094924817611853520937),(80,9076766470348660269209),(81,66497856775239681491230772),(83,76472860116368593610072221),(84,4564074536701151770123606389096500),(85,4612194985665198800944),(86,9335079445721493610551),(87,2040039),(88,34155954888309350722748447),(89,14361731112),(91,1139543211977056444),(92,47757182069733277808525341),(94,77380144826435018595885209),(95,1022603458964752863781058306111),(96,4503205020737253030085446568378502),(97,34155881083301065189040159),(99,11363649243207575085076),(100,11806281034482084618249),(101,13423018081),(102,370272078236985594391291418254612587675654),(103,7416415364334516117638),(104,192332887398338845852733510555731214234564855898284185),(105,64986515028775958184247428),(106,1387177408666705956),(107,8781663607213298098318),(109,1031430429486719028),(110,309519165997558267717840388125),(111,1121514518138265747),(112,297134626821326288816120889368),(114,8191075032088595030158),(115,11806208975237504294929),(116,626458415115885278347242414120),(117,14362288201),(118,116010960257179),(119,13909408017268108279839),(122,68628657152622197525870482604440330281),(124,19647295278696244109811718),(125,75566165760659873382768787),(126,387345305773187101),(130,84122639949876),(131,14020088513049668362285),(133,8191322743262508384308),(134,84122639835188),(135,9002812832824961802301),(136,4612194981816908103740),(137,136895036456985),(138,702643465285042229),(139,33854018585813373099032620),(141,9076811512392449597590),(142,8892344071655151632414),(143,85770296107069),(145,4612194981816908365884),(146,532374969879725120162109915167),(148,63473111530030778348448003184524640300),(150,7932969234394656448552),(151,7261375016049396473587210377330728),(152,11437373169107428777991),(153,11363757328498583478292),(154,1022603459223115387545618096231),(155,114859391231924220696469557),(156,74357940782199408543555636),(158,933444572685569779638280314902),(161,549495786166476847),(164,68010010273013839327395894),(165,1108007568553533587),(167,544971292596756509),(171,115465624200456847309004841),(172,16710631448),(173,12281905176),(175,9335065921724378644508),(176,11363757329598632009769),(177,9334957808942291091484),(180,13489717288),(185,1788002173280575511),(186,4464404828953300410385),(188,1711436584655953965),(189,279804977834532935916308471840),(190,34156213124710336087703600),(191,4612194986215491715130),(192,9445746395516645925017),(193,77380587593328784234438816),(194,7748474770410060284051),(196,16643711049),(197,14093870985745684758575),(198,7932969232745120571432),(200,37480722248666069948809260),(202,15502581800),(203,309519165702383328294594666525),(204,945901042579012316225293508636),(206,69823731192474289803870361),(207,15100510272),(208,68009456595949507293216822),(209,864777999537676313),(210,1040449723704688772),(212,5839069237),(213,6288309585977326452157963638603797),(214,905311496300437556),(215,14094753692918695297071),(216,4612118411824733806645),(218,136349643374689),(221,968380035039068307),(225,15369576568),(226,279807697917532493240246542368),(228,1153060607929049303),(230,68010194889089859217252497),(231,33618284352602951630077136792639886404946955173904),(232,5792966772361092284561),(233,9187564039927511048352),(234,881489781532283384274107539524),(235,940942028867070232280397815885),(237,532359555780377133958941769760),(240,8322285632),(241,517280375533267470266346813816649917022214),(243,68177841807424),(244,1139547060267655288),(246,1022575046735921038088408121367),(248,16711983144),(250,911231467481404650877782196265),(252,66498484090637877402304657),(254,7464521003396424211307206332121129),(256,16712081448),(257,113945870693660615684661301),(262,95118829191208),(263,7748152836864412503717249489895463),(264,4564039850500814930626944503611417),(268,1153027618150424628),(274,8523395679382683246727),(275,563012082740928543),(277,711654513232584737),(280,38219868970687517556864845125224964137),(284,8301579830301693575222),(290,309519165776233360482378162201),(292,106114751782952),(293,7932924208294994952351),(294,90718635196456),(295,125905154768936),(296,16175112232),(297,125905692565556),(298,125905155432500),(300,1026915284114505769),(301,11806564778851130859561),(302,8892105353382479700008),(306,11437229051169969790983),(310,131945757810729),(311,124833028351988749761298454),(312,30829748429675369062522886),(313,30829748465705265861550086),(314,100617059360808),(315,100616522227752),(316,127005875298344),(317,127004801294376),(319,127008962437172),(320,15504023592),(321,7932924208295196221575),(322,9076766462650870865972),(323,881506399871442015295228903444),(330,609136019315345003807532851350),(331,1098962430912266280),(332,1860048775423705126),(333,792724804889280552),(335,35737684926493),(336,8301904128510815764552),(340,616558824106055749874933071924),(344,13134604253567876833325),(346,15369576488),(347,62870525936592130573213838),(348,57733181580107307199561768),(350,1031427681042202664),(351,9445872500154502996125),(352,15503794216),(353,1098981675117879348),(355,34155954870292205112139807),(356,8191322751509583790132),(357,10201538657),(358,4612230989720588640285),(359,8523364136589279526952),(362,1080990369708572713),(364,69521167628613413709619240),(365,100066161860671),(366,1072091135268264128056886992937),(367,122060220588179),(368,8523364150336397279385),(369,1117024664420122665),(370,824256050333138984),(371,15033098265),(372,74357424376948135702872105),(374,968387732626989209),(375,549707643026093256057979797638),(378,1121530463808921815),(393,136896043286552),(394,8782582973724329835368807894687773),(397,16711606296),(402,77380587633869974691758132),(405,22065294563942284115836945),(407,123710024106014),(409,93694038664121072536961028),(415,689131016531509288),(417,12282388532),(418,968380035038945433),(419,309521584107541999747116744735),(420,10201342025),(422,67405547466815706261233797),(427,1387141674136010772),(432,4501514520123564228670),(434,626468994951359375908891959348),(435,103365100077108),(436,1098981675118133300),(437,1098981675118002228),(438,968378385771323432),(439,9002857882567748780084),(440,76473782561664169179316385),(446,11806425149670294986797),(449,7932924198398383562884),(457,563016481458995308),(458,1396149423549374486),(461,563016481122983965),(462,9076870067984168173734),(471,77380550627781392637436057),(481,11437445226701668032534),(482,37479061866046405432672284),(483,37478951172067865758367772),(484,8486502191232848289833),(486,911196410071675537309932265496),(487,544996031742599193),(488,139100906020916),(489,139100905914525),(491,106115556941876),(492,124523971615292470328074313),(493,47152719200491897925148734),(494,138003139313814),(495,9335137998564367016093),(497,1139511322648936488),(498,139100905775156),(499,15237978979419355488359),(500,9335183005420361007156),(501,64986514988223768180957287),(504,4611978784842451255318),(515,569519521387264314457717989526),(518,15237978961274930520126),(520,6973594405930455801918),(521,1072091135268232599010264997892),(522,113949191062536994731515945),(524,968380033428299912),(525,1396198901975277618),(531,846760851511083048),(532,61149619874779626260955356431613665313),(536,8412152194057900466201),(540,9076811512392852299977),(541,15033376793),(542,5050852360840381470029183678054448),(548,2515298598248603967193475201966124),(549,9445602264932790042685),(551,1031424929914322984),(558,16175112294),(559,1013394038529761332),(563,13208377720165357969481),(569,54504960145278104104783959583291932678),(574,11363757363134139375636),(576,968374535332282392),(577,8302003219252859297939),(581,594280135930640709930380484661),(582,74357203016031898994720918),(583,20771134706411903997629874393642631184),(584,1153045213423575185),(586,484581366492105583956321944599634463113262),(587,55012028439693078640689168),(595,123160135065756),(599,37783101291024319842082841),(601,13909308940825689251881),(602,7748761916965927480603726366146591),(606,1153045214564819104),(607,1067465825119158408),(609,11363649242107862130708),(610,55011954666223189134917660),(611,77380587593328783898837152),(614,767598995169893507983779209257),(617,1657386791655301168),(622,77380144799409572540940448),(623,968360241816281140),(628,689131016531525672),(631,89464311009554755215458329),(632,84122438541352),(633,999917328870596761),(634,421990680797018712929182810861039008514088),(638,968374534258720808),(643,7047201235487997526048),(648,1842040971433844782),(653,68010194902618253036880031),(664,126035018222850515277357075),(665,75566940623003356736667826),(668,37783101291024319976439840),(671,1720513608335736926),(673,4605525852907653741202617226711445052175040516),(675,130869946607429905199472669),(676,16711753768),(677,1040453574143369366),(678,114856106887287382634569757),(679,5192893616968061177321394935857214),(680,122060220711062),(683,1013428127551529110),(691,13422764129),(696,8191322730618124664967),(699,1013396238089912372),(701,16710549528),(703,8892312538760978399368),(704,1004404982089474194),(705,8301940143016330559528),(706,7932816108158431928453),(708,36572035423903963240701958),(715,1098981673440272436),(716,9076766458802043297844),(718,139103053660317),(723,51181281718182166958315573308438159365),(724,1026875694917255192),(745,9445746393866438967453),(746,9076622338665963839638),(747,1121520016971981000),(748,10920963413135516311560),(749,1139540462862303411),(772,13134608761018009550884),(775,1098968479300739124),(784,532374971318814406173913153682),(785,7416298266895443984529),(793,968380033428299924),(813,37782437136186119910039598),(814,980559736458795251114854268969),(819,37480722248663321169739820),(820,9445872508951535780027),(833,13208377720165357707305),(838,37783396479482237142155324),(843,7933005263191407755399),(846,4169428086949677555753),(859,36573806387909428907532329),(891,16712114228),(894,16443547700),(895,1135043461982748725),(896,968387732828315801),(921,7933032307332046069895),(923,943345372953688209717109497897),(924,108210667235642776568061984),(934,1697924137312157775),(935,13909408048058460839965),(943,108505151017481638055821334),(957,1396146124611772457),(959,216055242866692),(963,222652312633348),(965,74357940782199408342237236),(966,86321663098932),(970,3547445),(973,1031424930250530868),(975,1697917537020731414),(976,1067476821644779680),(977,3318031),(979,3547409),(980,36574175444388092433473565),(981,3252501),(982,212942311368808125136680042500),(988,3514649),(990,14362935417),(991,14362091593),(995,9445746393866841956512),(997,1396163716932083743),(998,3318049),(1001,421966752096624259329823143097241952206852),(1005,11437445230550093045801),(1008,3449129),(1009,3481897),(1010,3547433),(1011,68727597809726),(1012,1878034033922203674),(1013,217707194990636),(1015,222105241501740),(1017,1139543211977195725),(1018,702640713217089569),(1020,6247591279737933690714596791722004),(1025,1121500773102043188),(1031,1040453574142926980),(1032,218259904036963),(1033,224307217989731),(1040,93695551328666361425813529),(1041,3547457),(1042,1720443784716410942),(1044,3252549),(1045,3318085),(1048,3252551),(1051,3514697),(1052,5866753748655930482821),(1054,217709342736460),(1055,1121499673590276148),(1056,3318097),(1058,3318105),(1060,3383607),(1061,15369576550),(1064,4612194981816908103728),(1066,1697919188838514735),(1067,4538394494720771809318),(1068,945823972746265074029241401375),(1069,495452588222111782),(1077,968384433085481113),(1080,4464634519132641296416),(1082,3416421),(1084,132506520068183),(1088,3449191),(1089,3481959),(1092,4464634509785517293576),(1093,25234800761),(1098,15385039458423552778281),(1102,4612194981816907989030),(1103,3481969),(1104,4464634519131835858975),(1106,15237560107816880586802),(1107,1134992872366907445),(1109,6247269378149671555080555692457990),(1113,563016481660305468),(1123,1153045206041075745),(1124,4501501006573352706089),(1151,604170053135926692917126078488),(1164,1107989974219931700),(1187,3726535069304258691113),(1189,134698496884788),(1193,983142),(1194,1098981675453677620),(1228,1121499673590530100),(1239,138553766912117),(1245,36574285980734597969993757),(1247,15034138745),(1248,5903647235698736742416),(1249,84122438606985),(1250,1121496923536261172),(1251,1121520015226888244),(1252,210015110283326),(1253,1720443783440949279),(1254,4612194981816908365865),(1255,110511187443849),(1257,1720443783642275871),(1258,3416445),(1260,767540355810700743991263117318),(1262,103363288014900),(1264,14094708639879320035350),(1265,1396149973036736534),(1267,3383679),(1268,139100905914420),(1269,1107986125392363572),(1271,87421443301508),(1272,4612194981816908087344),(1275,16711983176),(1276,130300450308196),(1277,968380035039117471),(1278,1013397337601654920),(1283,113260906021007),(1284,869283249036984350),(1285,5645379301272462032926),(1286,9445818456959444811977),(1288,76473007717344430653481012),(1293,1040449725517078678),(1294,210015110414430),(1295,743181909715222674),(1296,139104933036257),(1298,210015110414398),(1299,1013428127148531847),(1300,1720442134173589559),(1301,1720443783441031223),(1303,968361341596360756),(1306,4501500985682430394400),(1307,869283249036443676),(1313,1720513060794449982),(1314,9445818456959310438560),(1315,11363739315200122454036),(1316,16442687540),(1319,16980549684),(1321,3320765255823988736044),(1325,940932357460513315244919529476),(1326,968384434159108228),(1329,96718677764131257546350633),(1331,3088693),(1332,2535600813079347882304091724169245),(1334,122060220711091),(1335,86321931657268),(1336,84122639171612),(1337,1720437186975481918),(1341,9445872508949925167261),(1342,13134644785966536564809),(1345,4058707070319363227680),(1347,88520954478656),(1349,725165861937872960),(1351,725163659088871452),(1353,3449209),(1354,36574285980731848251400209),(1356,36574286196910129332617233),(1357,1013428126947205273),(1358,3383655),(1360,7748761916965927480603726164819999),(1367,8449478081103512387636),(1371,1139516820879081524),(1374,118207768879236),(1376,84122774044702),(1377,968374536339898420),(1378,100615582834820),(1380,37783101282017120587538480),(1384,1711436584387518493),(1386,1711436585662906428),(1388,905329638242435217),(1390,968380035038961716),(1392,1396151622304153638),(1393,76168156315812319745286185),(1394,707149264137011332),(1395,86321931657350),(1396,77378373619193386508279909),(1397,8302034745000006516893),(1399,77379554472068518281207965),(1401,15301845109),(1402,10603733055),(1405,9039940546092196282568),(1406,1441205211434975263),(1413,11363716799950899028004),(1416,1139531116677685405),(1418,1396149973036736550),(1426,8855464076159572877366),(1428,7416311779893550694533),(1429,309521886338974364513270726688),(1431,7748821399743472791143216371433527),(1433,89770933429067899971493926),(1436,48362825751357528080531601),(1437,968358592548855860),(1438,3547447),(1439,210013230948383),(1440,1031430430359216180),(1441,140754200223796),(1442,89464680070542517336350758),(1443,4464634519132775612448),(1446,1860034479222349855),(1448,8117414155484079988869),(1450,68727597662268),(1454,1108005919286091926),(1456,13134969048988199067689),(1460,716156463458951304),(1467,549710363109187388973622886534),(1470,68009604521225754697244822),(1472,8302025743298712887456),(1473,4464634519131835850781),(1475,1720442133703827487),(1478,4464634519132641165343),(1479,113260906135695),(1480,10920801280799883444249),(1482,702645114888167556),(1483,13422764119),(1487,105565935476894),(1488,9335137994716411568180),(1489,1121520016703365172),(1490,968361891083739188),(1492,720660062750679092),(1494,118210789040275),(1495,968374535333134468),(1497,15301812341),(1500,93091900341310668878880788),(1504,752189108969947268),(1506,68727597678654),(1508,85771907293237),(1509,111232981829720293580980269),(1510,287236245327382478658266857508),(1513,1657386792527913008),(1514,14094924823110016024646),(1518,1720437186371264559),(1519,9445746393866908729503),(1520,9445818456958974943392),(1523,16711024712),(1524,11437445226701668032543),(1525,905311496569036933),(1528,87971199107205),(1529,1139500876215558196),(1530,1445722005000609814),(1532,66497856775238581174181940),(1534,1139511321576022068),(1537,9335178533710127669300),(1539,16912425077),(1540,16108011631),(1541,309521886338996906152921006128),(1545,13422764057),(1546,16174882918),(1549,1032472520945181810018459394054),(1550,864796144500588702),(1551,9076897063189559279668),(1552,1153045214563803169),(1555,1612349146651205670),(1560,1080943079768596521),(1568,123160269267102),(1569,210014103363639),(1570,76470498649366287536783390),(1571,131951059410985),(1573,136352864600089),(1574,9335137992517187502281),(1579,139098758209588),(1580,945860547475350514149565907006),(1581,435598818557398448732360341776632318861341),(1582,1720443782971269151),(1583,9298194926832661831741),(1584,1950094376000806937),(1585,14362288153),(1587,9445872508950931685428),(1589,13577312605488041173069),(1590,14020088513050138124341),(1591,8523251546598998745140),(1598,13208377720165559099433),(1602,1121528813467394100),(1606,11806425149670160670752),(1607,16643792921),(1608,140754199961652),(1611,1396163717401862163),(1613,76472859846120726573711412),(1615,136896714645591),(1616,9076694401206528942132),(1618,968384431541919796),(1620,13208332683067693391913),(1621,1720435537305067551),(1622,968386083359547524),(1628,9445746389468392456351),(1630,210013029621791),(1631,7932996253789706584092),(1632,13134644792563942072388),(1633,1711436585461653564),(1637,1711436585461653596),(1639,1040453574142976132),(1640,118209782145156),(1641,210014908588079),(1646,8892344075503443386521),(1648,113949449821378075852988457),(1649,106115557081140),(1652,4169428084750654242847),(1656,13134604253569554685988),(1657,1697925786579361840),(1659,210013029670971),(1660,1441220604597854240),(1661,563016481660305500),(1663,10920927381589449711621),(1666,7932955736241568268447),(1668,118203875909655),(1671,1819489987478298665),(1673,968389382095954055),(1674,968374535937269896),(1675,76473561164703735578198173),(1678,31133566412661804285370376),(1680,4612235513113841639501),(1681,4464634519131835850777),(1682,122060219670551),(1689,222657614962764),(1690,4169428083101386858537),(1691,13422567449),(1692,981902929958609095),(1696,37783433323410446352719904),(1697,1040453574143320214),(1702,609136020865038153478327918729),(1703,9076811512392851906713),(1706,8301967182756440096913),(1707,563016481458995301),(1712,9335065932723656401095),(1714,905311496703254663),(1716,14093821435703349223455),(1718,87971199090823),(1723,1441187618107940889),(1728,9445818456959310045329),(1730,13134604257418516668452),(1733,1396151622304153622),(1736,1396146124410314777),(1737,11806353092075787296797),(1738,544994935452770372),(1747,66497856775238581711192197),(1752,7416307274094698725521),(1761,1013428127551135879),(1764,563016481458937918),(1765,9445746397715937599641),(1772,138003609215111),(1773,9445872500153832145056),(1774,115466288269738199998799927),(1780,1441187618913247257),(1784,8302025738900263403679),(1787,1396151622304178198),(1788,13577312605486161862673),(1791,13577312605486631624745),(1792,1040449724912705683),(1797,14362542201),(1799,1333157302144147464),(1800,4464634519131835850769),(1801,1108007568822427798),(1803,905324141154082951),(1806,1008928926910234782),(1810,108312164221061),(1812,37783101282031965806452767),(1813,1013430876397371487),(1819,1040435979809603750),(1825,1396180210076278806),(1827,981889732597473426),(1829,123709689569481),(1832,999917328065290393),(1836,4464634519132641157149),(1839,968374535937269895),(1840,4464607518425933602857),(1843,1130538761300140182),(1852,9445818456959444263057),(1860,76473782561670216627486877),(1866,122060220211335),(1867,4612231005663037661215),(1868,1040455223410417811),(1870,1040455223679312073),(1876,123709689569425),(1879,13909308950171739414569),(1882,13134604253569890099245),(1886,16710697000),(1888,11806208974137992667153),(1889,25233924197),(1890,999917328065093785),(1892,544987236119535654),(1893,10920801280799883427865),(1900,13208377720165559361609),(1901,1607853794032148542),(1902,13245325257006199382081),(1903,34156176249234388490338350),(1904,1040455223410417817),(1909,126457260597391),(1916,210014103412795),(1917,8302034753246343700625),(1919,11806425149670295044137),(1926,11806479219254303899693),(1929,1860048775423770686),(1931,11806208975238779445265),(1932,1459208065542299657),(1934,36572404358785437163298833),(1935,1612356293946564646),(1938,1787976884513071108),(1940,11437445232199360487465),(1941,11806353092076256960529),(1943,36574286196910129332559889),(1948,945862663575195233759448121438),(1949,1720442135247331383),(1950,93091014645392451370721300),(1957,1333091880732368901),(1959,11363487112520941248532),(1962,9335137992515777699993),(1964,9335079443514820132892),(1965,9335047906772287815708),(1966,8302030215556687446044),(1970,13208364209364596613161),(1971,9482765964655509372982),(1973,13577312604387119996969),(1975,8301940144115842990225),(1977,13134644792563807584292),(1982,1013398437112283152),(1984,1108009218089869462),(1985,13135149224310382305378),(1987,1720442135448633391),(1989,1000371018179327175831755169845),(1991,14094969864054763257903),(1994,8301958181607116439685),(1998,28715198291620080034103340),(2000,4612194981816908169281),(2001,34155954888307702126534694),(2002,9335137992517052792977),(2003,77380144848943670346776751),(2010,15200626083972602404881),(2016,139103322218702),(2018,13134824938198639894629),(2019,9076694401208206639236),(2021,8523220018653901873302),(2023,11806425167262682431505),(2024,14093821435703147896863),(2034,111234310031324049505558573),(2037,14093821435702678134815),(2039,7416415363784491827345),(2052,139104932864215),(2053,8302034753246343667857),(2055,25233956985),(2061,97019248719316160239206408),(2069,118209782268051),(2074,123710025162956),(2077,105563586273341),(2078,1441255788969713689),(2081,139103322218524),(2082,1819489987679600669),(2084,13422485529),(2085,16643711001),(2094,1441187618040913952),(2097,108202661339699891323461673),(2105,113945723119710775861354537),(2107,10201538633),(2108,15237519568273140015145),(2110,13208377720165559361615),(2112,1720437186975457367),(2115,36574286151886227888332841),(2116,1441187618913386543),(2117,10134659209),(2119,139104932782273),(2125,9076766462650871070879),(2126,1032478867289171909012273487901),(2130,10201538647),(2132,13423018105),(2133,8302003220901925413017),(2134,940931148534693700615275003949),(2135,4058675545121031979039),(2138,8892344073854175944857),(2142,968358042658816132),(2147,1035937873578999833),(2148,8302025743298712567953),(2149,1013432526134952140),(2162,8523409190181364228249),(2165,36574286196910128862846993),(2171,107599010140682711730659369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c4b28f670305 0x17bc27b88548307 0xdf477c85b1008a 0x19fc7e88f130532) (w 0x246c2d182230306 0x22ec411814f07fe 0x1c3c45789e70056 0x257c001853b0dd6)) (q (w 0x602022c0430166 0x10347b3814f8392 0x85c2e8840707de 0x3a402289310282) (w 0x10c00b896912be 0x654375870f115e 0x14ec030802b0006 0x4da00bc96d0166))) (q (q (w 0x275445d8795167a 0xc375870f1162 0x5b200bc01712da 0x1160218b2915ca) (w 0xa030c767029d 0x245a074c0b3024a 0x24c20c8a37025a 0x24da092c0b30086)) (q (w 0x10c049841901d2 0x159c0ca89910166 0x10a096c003002e 0x264a09bc0b3031a) (w 0x17403a89450172 0x3a420c81251276 0x14ec01580430126 0x108c0f0402b8166)))) (q (q (q (w 0xf0409b89208173 0x1042e3812703c6 0x1e542058e9706ee 0x2cf419c88b113aa) (w 0x1c54375870f1176 0x39408a40e98006 0x17444fe8eeb003e 0x249454d86330282)) (q (w 0x28240598195122e 0xa2072c1370086 0xc0728bb901e2 0x3a40218a090166) (w 0x22ec3ca802b0172 0x4b400186eb0e1e 0x264a00bc95b002e 0x654375899107d6))) (q (q (w 0x2cc00b81470006 0x972014c0750086 0xdb44d1829b173e 0x2b9c54c82f704ee) (w 0x22841ff88ed0212 0x2a2c111821f02de 0x1bac04481df05b2 0x5c0a38003032a)) (q (w 0xa404a80b30086 0xa7c490402b8372 0x6546a684f08113 0x10c00b81470e16) (w 0x2244b640b98166 0x1fe45a3402b8056 0x34540b781df01e2 0x5c0a3870b0dd6))))) (q (q (q (q (w 0x39600180b30086 0x3a601480951319 0xecc3878a6701c9 0x2e468a8a0b151e) (w 0x51c00186eb01d2 0x2540598043002e 0x2e2014c02b0052 0x10c1178d150126)) (q (w 0x3a401480170166 0x17fc37f86e2802f 0x247479489288053 0x25b2015c0171236) (w 0x87c049c95b04b6 0x5c02181710167 0x256c6c9896c8173 0x208c05c802b01cb))) (q (q (w 0x1bac38788bb167a 0x27404940e98006 0x2e408a8e25093a 0x11dc700801702de) (w 0x3a40218a1b0a6a 0x1bac38788bb1046 0x2cc5f5409d8006 0x22ec41180170086)) (q (w 0x2cc07289208167 0x51400588bb1046 0x1c3c021809d0276 0x24a04ec0030dd6) (w 0x1bac38788bb1046 0x2740488003002e 0x263404a898d0086 0xffc07388e88127)))) (q (q (q (w 0x24da04ec937002e 0x27431180b38112 0x22ec4118043028e 0x24c00186eb0e1e) (w 0x5c1368afc813b 0x1ccc2318639126e 0x2c2a8848d1882 0x10c081810914ba)) (q (w 0x51c385809d0166 0x22ec41180930086 0x27600186eb0e1e 0x82c594869701a5) (w 0x3c7449040b3828e 0x1fd400b800311d2 0x10c0a38db10166 0xf4c2ce874a8173))) (q (q (w 0x1b343708283132e 0x344c1ee84bf00ae 0x2b9c52e803300fe 0x1c040a381030212) (w 0x3d3c021870b0142 0x263a069c01701e2 0x1ea479e89930c72 0x1c3c45d87951242)) (q (w 0x34c00180170dd6 0x24c04e80b901e2 0x279c45d87951046 0xc375870f115e) (w 0x4222049c09512da 0x263204ec01705f2 0x9f420f40938126 0x1d2c1c583890e46)))))) (q (q (q (q (q (w 0x27445540b98bb6 0x5c7a780030dd6 0x24c41858e1081a7 0x1bac0218df7092e) (w 0x2cf40058003002e 0x22ec08c813b0282 0x1bac387816d1ada 0x24c11181930006)) (q (w 0x126c5d640e58086 0x5ac03f8b290016 0x24c11180e5028e 0x7e425440e98086) (w 0x49602182232192 0xa9426586cd1a2d 0x160425485550546 0x246e18571009e))) (q (q (w 0x6dc0d98125012e 0xed44cb85a31b4e 0x5ac7c080170746 0x11a004c0430446) (w 0x6fc0de8e5108ca 0x10b43ad82890b62 0x1af449b83ff171a 0x241ab835b01a6)) (q (w 0x88c0b5805f01d2 0x279c45d87951046 0x5c375870f115e 0x1c2c02181470006) (w 0x23da023c09301ca 0xa441858c311eaa 0x5c02183b506aa 0x1c9431c802881d3)))) (q (q (q (w 0xa6001870d0eee 0x21c44a081ef11e5 0x3d544c88c3117aa 0x61423280e90052) (w 0x2eb4700834b0a6e 0x168400585f70b62 0x1fc5948e4b15d6 0x17c7c0811b0c46)) (q (w 0x22ec3f2822302d6 0x1c3c45789e7153a 0x51c00180170dd6 0x24c072870b0086) (w 0x23a47d289928053 0x3bc77f89970b46 0x24dc04e83ff1d82 0x88c02380290012))) (q (q (w 0x1bac38788bb1046 0x10c0a38003002e 0x2604980e50e16 0xed46d385a3132d) (w 0xa602182230746 0x17bc254851f0eed 0xc3868b810be2 0x11e2e880431536)) (q (w 0x2df447b83ef1e2d 0x11c2c385a115aa 0x88c00180170dd6 0x2a6c0a3870b1f02) (w 0x1cf406840e98086 0x168c01d82bf1b4e 0x2c0e8802901d2 0x1744059804f05be))))) (q (q (q (q (w 0x208c4ea80091536 0x1c3438788bb1162 0x51c0b580030dd6 0x10c049822301ca) (w 0x251454a88f68013 0x5c00186eb12d2 0x104c70888e28053 0x5c375870f1176)) (q (w 0xa4411e89370006 0xa46ed87671862 0x1dc74a85cb0952 0x370c111817100be) (w 0x34c1d187e5028a 0x3d3c005803300ae 0x1e5445789e71046 0x5c375870f1176))) (q (q (w 0x10c08181090006 0xe0c049800901e2 0x2408480930446 0x3a2402340298086) (w 0x7642d087a1034e 0x1546ec8afb0952 0x174402c8a2708fe 0x370c0a280291536)) (q (w 0x2408181090016 0x2602180930446 0x5d400140298112 0xa449b403b802e) (w 0xac07e895a8053 0xa4004853b1dc2 0x22ec59e80430126 0xae00186eb0e1e)))) (q (q (q (w 0x11c2c38ad5132d 0x229c015870b1f02 0xa410b81410012 0x22c44ea80430126) (w 0x11e00186eb0e1e 0x391c8728fcb0181 0x270c4e78b770462 0x85c00b816b0ae2)) (q (w 0x5043858f8105be 0x10c2e884f30dc2 0x34142768a06809f 0xb7c5bb8e4703ba) (w 0x9405d8fc080ab 0x7c02a81cd1d52 0x1b840278bc9022a 0x1c2c16f84f31f02))) (q (q (w 0x2a6c00480470056 0x174402182170282 0x264b680930052 0x276438e83ab2139) (w 0x9941bb8589024e 0x2cf445883390816 0x5c375870f1176 0x2fa449d401f8006)) (q (w 0x9600b89a112be 0x15442d8907912b5 0x22bc0218479028a 0xc00b86eb0e1e) (w 0xa631c89911326 0x4cc1f7844b1155 0x38741ef84cd178a 0x1ccc35686af0d52))))))) (q (q (q (q (q (q (w 0x1a5c0788463093a 0x1e5459e80090442 0x1fc01980051176 0x5142a885b11882) (w 0x1bac387804308f2 0x160148003002e 0x279c54e809f0092 0x5c375870f115e)) (q (w 0x5142a885b100fe 0xae001804308f2 0x7c3bd80051251 0x2cf4015893f12c6) (w 0x5c375870f1176 0x1c3401482e30006 0x24da002c003002e 0x2cf4014c7db0816))) (q (q (w 0x5c375870f1176 0x3d2015c95b0006 0x22bc54e88bb167a 0xc00b86eb0e1e) (w 0x17c44440338cfe 0x40c1e2816b055a 0x2ca44ec800b1616 0x10408c81270442)) (q (w 0x102c3bd89e11252 0x16f459f89d3003e 0x14015893f12c6 0x10c0048423004a) (w 0x279c45d8795167a 0x5c375870f115e 0xe7450d40058006 0x2c5433e811904be)))) (q (q (q (w 0x16f42058cab13c2 0x279c49b84770e0e 0x1c3c45d8b3d115e 0x2a82012c0030dd6) (w 0x8fc2058d430b62 0x944cf893b007a 0x2cf431689930c4e 0x279c45888751176)) (q (w 0x5c375870f115e 0x16002895b0006 0x16c4522854d0989 0x27540298cdd0ee6) (w 0xc375870f1162 0x10c0048005045e 0x297436880fa804b 0x154459485570236))) (q (q (w 0x278c2d8811915d6 0x7c20589cb1252 0x22bc4f38033127e 0x1c540128993045e) (w 0x1c3c45d8b3d099a 0x17400b80030dd6 0xae0048043000a 0xac498822712c5)) (q (w 0x133438a80251326 0x1bac38788bb167a 0x1402e80170006 0x3162015c0090086) (w 0x350c50d85b10dba 0x2c544f1825f0232 0x251201ec4770e0e 0xf4205893d21ee))))) (q (q (q (q (w 0x264c31382e108a2 0x21d445d8b3d0c5a 0x1c3c45789e71162 0x17400180170dd6) (w 0x3a7472580090086 0x2d8201ec0050056 0x189c1708961164a 0xf40a48715004a)) (q (w 0x21d402180090846 0x5c375870f1162 0xac74e8e4b0006 0x2b444904005800a) (w 0x22c44ea8997131a 0xfc1f38990804b 0x241a28485004a 0x22bc0028043028e))) (q (q (w 0x9600186eb0e1e 0x24021822f10d5 0x67400280250057 0x1602180050056) (w 0x1e5400b84c3131d 0x22012c3391176 0x3c402180050c66 0xc375870f004a)) (q (w 0x2642015c95b0c72 0xac4ad89930066 0x5ac07880248057 0x273c3138009042a) (w 0x10c0028e010282 0x1bac387802b12b6 0x2b6402840258006 0x50410a8701004a)))) (q (q (q (w 0x160048043000a 0xae4c68025812a 0x22ec59e80291321 0xc00b86eb0e1e) (w 0x101c2e8898c8053 0x5c00287db07de 0x8540a088bb167a 0x944c880090086)) (q (w 0xc375870f0052 0x11ec176402992b6 0x263402e89968067 0xf601280090086) (w 0x264c00f80531241 0x263449b80090086 0x5cc32e403f804a 0x17040cc89e3101e))) (q (q (w 0x7c20585b10b8e 0x144bd89370a7e 0x22c44ea88bb167a 0x22dc44f88af13ce) (w 0xa400b86eb0e1e 0xc012803d0e4e 0x263200fc03f0086 0x9400f80431dc2)) (q (w 0x432c407401f8052 0x7e00f895a804b 0x105c4fd834b0095 0x29406c4029842a) (w 0x11ec1918b8f0952 0x2eb417481bb2056 0x397c04b800b1d52 0x8bc7c08bf102e2)))))) (q (q (q (q (q (w 0x2400280170056 0x10c00f81470e16 0x10c00f81470052 0x6ac23e40058012) (w 0xc021815d0dd6 0x3dc07f85428013 0x22bc3758bb90b12 0xce400181310f2a)) (q (w 0x7e45d8b3d002e 0xa60018005137d 0x2e5a015c0051315 0xb741d9802b02be) (w 0x10c4cb81e107f2 0x5c375870f1176 0xc01485dd12b6 0x263c43c8002807b))) (q (q (w 0x2bba01fc02b1326 0x2e5c85a85231972 0x24843b980430006 0x2a1c4b6803f062a) (w 0x1f2c0d88993126e 0xa42ee803d0056 0x1c3c45d8b3d0086 0xc4ad80170dd6)) (q (w 0xecc0228920807b 0x25ec08c82dd1aca 0x7842b08df707f2 0x85c2ee80170dd6) (w 0xc59e87cb126e 0xf0c408403f8086 0x1f4c020cf250a62 0xc00b86eb047a)))) (q (q (q (w 0x311a022c7eb0672 0x347a58ac11b62 0x24dc34d87e50086 0x2cf401587cb007a) (w 0x5c375870f1176 0x36078800312b6 0x291c00680410201 0x22c4021815d008a)) (q (w 0x243f587ab0e2a 0xac3ca803f02c2 0x2cf44ad80290ef6 0x5c375870f1176) (w 0x3452d40418006 0x10411f80c71ee6 0x21d400487eb1052 0x2cf43bd88b113aa))) (q (q (w 0xfc38a879502c2 0x1c3c45d895b007a 0x158401480170dd6 0x260158003172e) (w 0xac01f8547003d 0x22ec4ad803d0052 0xc00b86eb0e1e 0x3f4442540098012)) (q (w 0x168c021900b0b62 0x13dc7158f38801b 0x19fc5e98dff0ca2 0x22dc44f88af13ce) (w 0xc3400186eb0e1e 0x168c0218223002e 0x3242ec8666803f 0x3be46ff83a30a06))))) (q (q (q (q (w 0x55c33f8bd3003e 0x1f9441186271322 0x22bc4f38a9d1176 0x1bac38788b7113e) (w 0x5c18685dd0006 0x143de86f90c02 0x12ac254401f8006 0x121480581cf0b9a)) (q (w 0x1c3c45b889f0086 0x23a42ee80030dd6 0xfe0d4802a807b 0x106001855d0055) (w 0x6bc67983f301b9 0x22bc4f3839b16aa 0x22ec4118a630782 0xc3400186eb0e1e))) (q (q (w 0x18e44bd4045802e 0xc01585611326 0x24dc0788fee808f 0xec14f8f3d11d2) (w 0x24021897b02c6 0x1bac38788bb0f2a 0x263c0c48003002e 0x1c3401485dd008e)) (q (w 0x126001802b132e 0xa4024801f132d 0x23a4006809a803f 0x22bc4f38921003e) (w 0x25ec02486eb0e1e 0x360148003132e 0x3d3c3f788410079 0x36c46aa80f11f82)))) (q (q (q (w 0x24dc1f783f3027e 0xa7c474809d1dfe 0x25ec006803b0766 0x1e5441180090086) (w 0x265c375870f1176 0x5c024830d0006 0xac2b086010052 0x1af4261400d8006)) (q (w 0x5ac13980f10316 0xdcc021813f0916 0x279c45d87950012 0x5c375870f115e) (w 0xc4c785dd0d36 0x21d42e284b4803f 0x1c3c45789e71162 0x263c11f80490dd6))) (q (q (w 0x5c001802b001a 0x306c1d8801e8077 0x22dc44f81f512f6 0x17c4a388b110ea) (w 0xc3411f8889006e 0x1f94006898f168a 0x124375870f1176 0xec49b8217002e)) (q (w 0x62402180290006 0x36001802b0e1a 0x64415856108ad 0x225414380d50fde) (w 0x21d43ca823f02f2 0x279c45d8823035e 0xed439784b7115e 0x22c44ea871518da)))))))) (q (q (q (q (q (q (q (w 0x5c375802b0e1e 0x383a00cc00d0006 0xcdc3c3838f00c6 0x14bc40888a50a62) (w 0xe410487090fd6 0x1f344c883ef07e6 0x298c6468cf30b4e 0x1147c5820300ca)) (q (w 0x644c78047061a 0x24dc09f80290bba 0x1c541da8c5d035e 0x24021815d001a) (w 0x22ec3ca87e51046 0x22bc4f388b113aa 0xac00b86eb0e1e 0x67c4df400d8006))) (q (q (w 0x5e001800d000a 0x25b401f82a1137d 0x240018005001a 0x32f40bf8a1c800b) (w 0x1445789e70b8a 0xf04397858d0736 0x1c3c45889d50e2a 0x5c00186eb0056)) (q (w 0x37c47b78050800b 0x161c0028937027e 0x33c49083c10e5e 0x22c44ea897b1c2e) (w 0x244b686eb0e1e 0x2a1c4c680170e2a 0xc00680430082 0xe001802b0ac2)))) (q (q (q (w 0x1032002c5b119c1 0xfe4457879f0232 0x349430b40098cfe 0x234c59e88811c86) (w 0x2562006c6b511b2 0x19fc0e240178ada 0xf44334401987f2 0x19fc464401f8006)) (q (w 0x33e40948a2a8053 0x9ba015c71520ba 0x159c4ca40379092 0x145e24039856a) (w 0x24da002c3f90e1e 0x16c42de85510282 0x99c35b84651d92 0x105201dc99107f2))) (q (q (w 0x28bc310403d87f2 0xc0a08a6f188a 0x106103832a807f 0xe416586270075) (w 0x256c2b385dd137e 0xa413388568073 0x189c4d980438cfe 0xe44ca4045936e)) (q (w 0x11e003896c8073 0x1af478f875106e9 0xc01c80468093 0x1c4bb40478596) (w 0xc01c80471226 0x18dc4c94039991e 0x2a025c039008f 0x29bc10f8d6d1752))))) (q (q (q (q (w 0x640f8404f8006 0x18f44bd870d12a6 0x6601c804b02b2 0x23a44e084df0f7d) (w 0x81c0f9892114e2 0x241c00c81df03fe 0x66001803902b2 0x12e1fc82670531)) (q (w 0xc5f98a6f143d 0x6600c895a80a3 0x14e03d80870015 0x6401c863d1a6d) (w 0x3abc002898a8033 0x9444cb8c070e1e 0x241c003896d1742 0x421c53440398006))) (q (q (w 0x1561fc86e7059a 0x4644748bf501cd 0x2a6c2a88e79126e 0x18e44bd85611316) (w 0x119402a89970ece 0x99c76486b70b62 0xfe401c892104a2 0x1c4b68019131a)) (q (w 0x265422e8003120e 0xda201cc9930c6e 0xc1b540558006 0x166001836e80af) (w 0x41202ec00306cd 0xc086405f8006 0x19600186f680c7 0x1bf203bc003149d)))) (q (q (q (w 0xc1a1407b8006 0x22600183d080ff 0x952049c00304a5 0xc1f240958006) (w 0x26e0018a70812f 0x255204ec0031295 0xc4cc409f8006 0x2ce0018802814b)) (q (w 0x20fa05dc0031389 0xc67140c18006 0x32600189c6818f 0x27a2067c00313b9) (w 0xc4f540d18006 0x3560018a2e81a7 0x246206cc0031491 0xc55b40dd8006))) (q (q (w 0x3a6001832481cb 0x10c2077c003078d 0xc0d640f18006 0x3de00182c281eb) (w 0x2d0a07dc0031675 0xc1b240fd8006 0x4060018ba481ff 0xfa2081c0030f35)) (q (w 0xc5fe41058006 0x4360018c028213 0x315a08ac003183d 0xc63341258006) (w 0x4a60018c90824f 0x3212096c00318dd 0xc5d141318006 0x4de0018b408267)))))) (q (q (q (q (q (w 0x284209dc0030f15 0xc13f413f8006 0x53e0018c9a8293 0x32820abc0031585) (w 0xc652415f8006 0x36e00180da82c3 0x8620b1c00315b9 0xc537416b8006)) (q (w 0x5d600183d682e7 0x2a20bcc0030f19 0xc5fc40a98006 0x616001845e8307) (w 0x2aba0c3c0030591 0xc08541898006 0x62e001824e8217 0xaa2003c003000d))) (q (q (w 0xc2cb418d8006 0x1e60018078832b 0x22a02dc00300b5 0xc126408b8006) (w 0x28e00180a28333 0x832026c0030099 0xc2cc419d8006 0x6a6001860e834f)) (q (w 0xaf20d5c003052d 0xc22741ad8006 0x6c60018426835f 0x15da0d9c0030b05) (w 0xc27a41bf8006 0x4e600181388383 0x10f20e2c00307c5 0xc27e41c78006)))) (q (q (q (w 0x73e00185a8839b 0xa120e8c003059d 0x644c640038006 0x7760b98b3883b3) (w 0x27bc005805f02d9 0x45a07acd6501ea 0x2f143f383a90772 0x7e401241178d1a)) (q (w 0x96864817316a2 0x5740b6c6392151 0xe601c8637132a 0x1d6c1bd8d090965) (w 0x2cf4133804913ce 0x1264578a9d1176 0x892053c5a3014d 0x17402a81790dc2))) (q (q (w 0x256c01c899283c7 0x2f2c26984488073 0x22646ff86a30e36 0x19fc69a80291032) (w 0x12e18683f90096 0x7ce67b81bd0729 0x37e408c808f11d1 0x235459e889f1c86)) (q (w 0x243878ddd11b2 0x264415a8c0912f6 0xfe401c81d90d36 0x23a0fac1f1132a) (w 0x7e647a8185157a 0x25b20fdc3f91b91 0xad4854800703ea 0x7d40f8899483eb))))) (q (q (q (q (w 0xcbc00641f58502 0x241e7870f1bba 0x26441fc853b0cfe 0x212420d840c801b) (w 0x302473041ff87f2 0x25b434d82039322 0x265c04081f50072 0x18f4022420583b2)) (q (w 0x81e80489b2808b 0x1804025804512f5 0x1160fa80390d36 0x81c022900912ed) (w 0x8140ec89970102 0x333c5ae813e808b 0x17f40a085d10066 0x189c4bd42058e0e))) (q (q (w 0x39c0f7901a840f 0x1c618680710a12 0x264038802511d1 0x410c1118097036e) (w 0x6de83b809b1242 0x16c4407854b027d 0x279c08c8a291f02 0x10cc359881917ea)) (q (w 0x41dc0db81e51706 0xc341fc87070bfa 0x81c0fa803903b2 0x24da09fc045132e) (w 0x42a40ec8045040a 0x265c0228627027e 0x1c401288f4827f 0x168c04b814f0132)))) (q (q (q (w 0x1c6057822302e6 0x2b8204cc1770fd1 0xfe41308f870d7a 0x2620bbc9e71092) (w 0x4fc4ca41b7874e 0x1fba022c045015e 0x78209fc30705fa 0x12a200cc019008a)) (q (w 0x260c62f87c715d6 0x1a6c2118777040e 0x11ca022c5b10072 0x19c000806d0026) (w 0x15e44528341008a 0x204c7b5817f0aea 0x14440ef8c21106a 0x3bfc78684330752))) (q (q (w 0x208c3f28837113e 0x22dc67986870b62 0x2f1445d88af1172 0x403c37387e70eee) (w 0x14ec34d86010e1a 0xfe4211872703b2 0x1c540fa8029061a 0x302a009c0390032)) (q (w 0x17c40bf84f70b0e 0x28ac2d885c10bea 0x1161fc8715144a 0x7d4014801312a5) (w 0x4e01c80190e2a 0xe42058dc91321 0x1c4b640678032 0xda0bfc90700db))))))) (q (q (q (q (q (q (w 0xcbc1338f651a4a 0x2a7429d89911812 0x403c45780670d36 0xe40ec81f50032) (w 0x25b400390a88033 0x6600c86270026 0xde4b681331329 0x4e0ec80130032)) (q (w 0x80a00cc2b512f5 0x76434d819f0c4e 0x19e4bd80190072 0xebc2558dcb0951) (w 0x1ddc32d903b0b62 0x108c1fc8eff1456 0x241c41189e702ee 0x318c45d88af02fe))) (q (q (w 0x25ec0338727201e 0x76401c869b1316 0x6638680190026 0x6600c81c312f5) (w 0x19e4ca801301d6 0x12c4c840eb83e2 0x19c0578601033e 0xe40ec801901d6)) (q (w 0x254c01481588097 0x1c5407580670e1a 0x262c2b180390096 0x26ea009c0190026) (w 0x79421940198746 0x8b4012403987ee 0x3c4c1078298804b 0x35da025c9e70cfe)))) (q (q (q (w 0x4c4ad4067861a 0x3ae12889928027 0x1ec08181a90015 0xae20d4c0130316) (w 0x9d406983872116 0x6bc0d6818b00fe 0x426c49b41c38026 0x265c6e484af07de)) (q (w 0x241c4ca81c301a2 0xe8c0a4807f1322 0x6a438580eb035a 0x7660f88013039a) (w 0x2b1403e82e50535 0x9d40c581030352 0x1c144ca8e0b0026 0x4c0d680d10386))) (q (q (w 0x21438741a983b2 0x7644c58995180e 0x265c00981491322 0x2160f880eb0352) (w 0x9d414d908b0311 0x62c4b680c70492 0x21400981af035a 0x2e4253848c810b)) (q (w 0x34404f80930baa 0x4e40d3800b1f8e 0x1ec0818109158a 0x4c385842300fe) (w 0x2e64c682cb0127 0x69c7e383dd01d1 0x1ec0818ac50272 0x7c009870b00fe))))) (q (q (q (q (w 0x108c05c816d0ece 0x265c4c9860113f2 0x7c31b8994803f 0x19c4049401f9326) (w 0x24dc16585670142 0x265c385898d19d2 0x5244c8801f061a 0x24e04289950026)) (q (w 0x2b1400183ef03b5 0x4c385804d0206 0x24da050c085061a 0x2f4c03488a318c2) (w 0xc344cb86510ce2 0x21404980a1120e 0x4c0a48991003e 0x3a2436c8d128173))) (q (q (w 0x31e009807b02f2 0xffc5c186b31469 0x167c22c80fe81d3 0xcbc0a980690aa6) (w 0x31c49080e9126e 0x265c385853b009a 0x42a405c867f061a 0x7c04280930142)) (q (w 0x265400981491322 0xcbc733874a818f 0x76c08d83ff0b3e 0x31c02c809519a2) (w 0x1fc03d90a90172 0x265c385853b009a 0x21404980a1061a 0x5244c8801f132a)))) (q (q (q (w 0x1bc0c840938026 0x417477c86a517a6 0x208c4f3889f191a 0x180445d88af116e) (w 0x214009830d009a 0x4d440c406f8cfe 0xfbc1ff8435126e 0x1acc0498a350746)) (q (w 0x265433f806f0e1e 0x264400f830d009a 0x7e04280130292 0x1be31e8d371319) (w 0x265c00f90090636 0x43c283401f8026 0x13403f807b0006 0x7c3938c070e16))) (q (q (w 0x5b44c9407b8026 0x24da049c99500f6 0x24c0338dc9017e 0x22bc411807b120e) (w 0x301c38a870f1176 0x5244c88085132a 0x1ee00f87270026 0x2bd429c40938c6e)) (q (w 0x24c4c9830d038e 0x5244c8801f00f6 0x7e009804d010a 0x11c203dc7130a9d) (w 0x20f415988311d96 0x2f4c35284b114a6 0x1f8444f868304d2 0x171c54e82991e26)))))) (q (q (q (q (q (w 0x207c35c871b0e3a 0x28d45418819103a 0x19fc18683ff1aee 0x264c31c87bc8127) (w 0x4a050c01f132a 0x42ba050c0a10636 0x262c02681491812 0xc3434d8013003e)) (q (w 0x20a050c0850142 0x11e02380a1003e 0x5244c88feb1315 0x20644f3801f0026) (w 0x284023830d1aee 0x7c4c54047810a 0x21600f89be8107 0x28610b80f50f79))) (q (q (w 0x24dc0428c63120e 0x7e023801f132a 0xc6c041856313ed 0x241a00fc013003e) (w 0x7c0bf4047800e 0xa842b583468107 0x265c603856d0876 0x554005809501ca)) (q (w 0x36c0dd870b01ba 0x262c4ca8937026e 0x52403f899112da 0x412c041801f0026) (w 0x58c4c540858106 0x21400f801312da 0x2142b28082810b 0x7c4b64083932a)))) (q (q (q (w 0x7c0378158810b 0x20c04280c90106 0x16f45e240138026 0xea00fc98d126e) (w 0x241c2b380750c5a 0x26544c6899312b6 0x2634647896d1316 0x1be03a85668077)) (q (w 0x962041c6090c19 0x1d406c809f01ee 0xffc03f8567003e 0x69c1538399126e) (w 0x2e7c009870b0006 0x264c165870b0006 0x84c07a8566803f 0x22ec4118f2b11d2))) (q (q (w 0xc1f7806f1d86 0xb2c009898f0e16 0xec4ca801f1326 0x7e4b6898d1316) (w 0x2f74184812b04e1 0x278459f8d691d92 0xfe42de80c315fa 0x279c45d8b3d1046)) (q (w 0x58201dcec3115e 0x208c7e788e90426 0x3b0c2b383f91176 0x263c4ad803b126e) (w 0x7c4ca82cb0026 0xee4b6898d1316 0x10cc4c8830d03a1 0x22ec45788230532))))) (q (q (q (q (w 0xfbc026898f1d86 0x51c1c5825f0006 0x1be009870b00fe 0x25b44ca898d0596) (w 0x7e4c5803b003e 0x1741cf819d054d 0x6c4005805f01f6 0x4ec0af85508077)) (q (w 0x17202fc0770e16 0x2160bc800b0332 0x25600f843b008d 0x269400f80070369) (w 0x6645d7401f812a 0x7340bc80bb022a 0x7a04ac70300ca 0x3f44c540b98402))) (q (q (w 0x2e600f80b90ef2 0x16e381817300b5 0x32a05dc013131d 0x49404b808500b6) (w 0x7c05c898b0a92 0x2e60a08b6880b7 0x24da05fcebd003d 0x119c05c8a53036e)) (q (w 0xc44184888111d2 0x5f413588d111a6 0x19fc2fc8fa314e6 0x31e2c8858b07f2) (w 0x2e42068fb511d1 0xb1a05cc67f0282 0x2e449b85bd018e 0x15ec1fc85051242)))) (q (q (q (w 0x8044c980650356 0x2ec2a480bf0196 0x264402d801f1316 0x152469b801f015e) (w 0xea02dc96d003e 0x73400181a701a2 0x16e02d898c8173 0x16c2a480070195)) (q (w 0x7a02dc98d003e 0x51c08a40bf97ce 0x99c02088e8818f 0xfe424280df009e) (w 0x5742bd80af1322 0xd2400f805b12da 0xfe41ed4041817e 0x15ec0098af30e2a))) (q (q (w 0xb5407e8761132e 0x4c0ae8485015e 0x3c4483404f92da 0x2fc020804f0026) (w 0x2f9a020c01f00b6 0x7c02080070692 0x5440bc80588083 0x2632027c55114da)) (q (w 0x1a7448740418082 0x2fe0098903121a 0x7f2065c26710b5 0x2a7449988990426) (w 0x32c4b88c7d0162 0x4c34d867f04ce 0x126c031816e8197 0x504762814b14ba))))))))) (q (q (q (q (q (q (q (q (w 0x30c0bd893f0b62 0x77c06583131352 0x2bc05f82d502c2 0x15ec009869b0e06) (w 0x3c400f805b0082 0x4fa061c01300b6 0x265c4e6889d1a66 0xf34621816b0eca)) (q (w 0x226446a88fb18d6 0x99c54e88830162 0x73c1898c7d0cfe 0x1c211869b01e2) (w 0x58c57140b18026 0x423c05880bb12b6 0x7c02d80410186 0x263400f80af1322))) (q (q (w 0xfbc76d8d84803f 0x7e00f898a8083 0xb9c2bd405b811a 0x16c64f801e811b) (w 0x16c2ad8ebc8163 0x34d404640c3803e 0x16d44b689530186 0x16c38680b1003e)) (q (w 0x16c173804680b7 0x3f0200fc98d003e 0x31c093815f2156 0x7c3b38077034e) (w 0x1ba40eb405b8e16 0x1461118050811b 0x370c00540b1824a 0x2dc0d881950952)))) (q (q (q (w 0x26ec0e483a30187 0x1dc4c989210ece 0x1dc06140cb8162 0x24da061c7670392) (w 0x7c3b381c90302 0x5c45f8833e81b7 0x37610b81410202 0x7c05d86e90195)) (q (w 0x32c06d89408197 0x1372065c01f01ba 0x42a206dc7670392 0x32c48340df80ea) (w 0x29ec06d40cb932e 0x3963b380970446 0x360405b801911b9 0x264405e8fc10952))) (q (q (w 0x3943b381c901ce 0x3a60c0893e8033 0x147c05b84110bed 0x3a405e8fc10952) (w 0x208c3b381c90032 0xf44c9870f1176 0x1ba438783f9003e 0x265c06589070176)) (q (w 0xe8c72c40199316 0x16c061891b1262 0x2f600f80dd0162 0x2f44b2870b0171) (w 0x42a205cc0bb0dd2 0x2dc07b800b0906 0x34a05ec07f00ee 0xe8c0688b8d0902))))) (q (q (q (q (w 0x134374801f017a 0x244448081cd0e16 0x36a05cc0bb0172 0x238c1d1822d016e) (w 0xffc07381e5168e 0x246c38788bb1046 0x2f600f80e500b6 0x16c05e80611261)) (q (w 0xdc45e0405b803e 0x55c1ee80d100c6 0x31c09c815f00be 0x25943858147034e) (w 0x1ba4211801f00b6 0x1d1202dc0bb00ee 0x7c3b3807700f6 0x2e402d890680bf))) (q (q (w 0x664cb898b0032 0x6fc2b8810109d1 0x248202dc1730446 0x2f142d8805b059a) (w 0x37449b801f07f2 0x57c0854061803e 0x16c48d870b1ca2 0xffc1668bc50b62)) (q (w 0x7c06e8937003e 0x294a030c01900c2 0x136c2e08117011a 0x22843f38bc519a6) (w 0x22bc4f3887507fe 0x41c45d882319f2 0x1ba438788b113aa 0x262a03dc0bb0e2a)))) (q (q (q (w 0xd43d6406180c2 0xa3c1458ae10022 0x4f417c8261037a 0x1451581170056) (w 0x1f9459e882307f2 0x22c44ea81071176 0x22bc4f380190e2a 0x1605d86e90e1e)) (q (w 0x45c2d886150791 0x69c1c583ef178a 0x1c2c0a3905d0006 0x22ec411807f009a) (w 0x256c05d86e90e1e 0x262c0308019000a 0x14547d34005920e 0x3443b38fc10e82))) (q (q (w 0x61c0b385508023 0x19417a89928033 0x42015c01f132a 0x3472008c0d1063a) (w 0xac4c540359666 0x16483806d000a 0xae002815d01bd 0xac387803d1829)) (q (w 0x57485480bb0dd2 0x11442bf403d800a 0x120c69c8d9500a6 0xe8c02f80b70ca2) (w 0x39c6f482f711d2 0x22ec41183ff1a46 0x264429186e90e1e 0x7c3b381c90c5a)))))) (q (q (q (q (q (w 0x1863f9806880bf 0x1d402f8937065e 0x17e00f895b132e 0x40ac08282790a65) (w 0x3dc0058537029a 0x1fc38581cd038a 0x342034c01300ee 0x24dc034824b04ea)) (q (w 0x304a036c07f038a 0x2ec002803d00be 0x17e0f5807a807b 0x84449b83bb18b5) (w 0x22ec411807b803e 0x12046c6e90e1e 0x17c015808d1826 0xae01e80bb000a))) (q (q (w 0x1d431680491321 0x1c3c00f811d0816 0x304c05d802b0dd2 0x121411c403d800a) (w 0x1242b681a08093 0xf40158005003e 0xac63180048057 0x1d4625402b9326)) (q (w 0x313201ec9972012 0x168c04b8a7b206a 0x2e542a840498ece 0x2a469c805701ee) (w 0x1d9c0e480b7206a 0x17e4cb809d0092 0x99c33e875f184d 0x18b433589b30d62)))) (q (q (q (w 0xc7462685b1206a 0x8cc02f80d10022 0x190c29184c70092 0x265c04083730ece) (w 0x96402a405f803e 0x1e408686db01ee 0x343a02ac013012e 0x3cc3c380f90132)) (q (w 0x59412082f908d6 0x1ee42778b911952 0x202440587e31106 0x20841338073100a) (w 0xfe44a9897b1242 0x48402f812103d6 0xfe401e80550372 0x7c0ae809d132e))) (q (q (w 0x34434880d680ab 0x155c53680f70396 0x1fcc7e08d61195a 0x250c5ef85d1141a) (w 0x1d9c04e86430a46 0xd45c8405f932e 0x1cc10d88e90616 0x254c4bd81d304ce)) (q (w 0x24dc01ac5d1132a 0xfe401e805500be 0x7c01580050176 0x7c4cb808112da) (w 0x3f040698126807b 0x15638587670aae 0x1274017802d00b1 0x72429180b71a72))))) (q (q (q (q (w 0xd3481a402d8ece 0x21c0168011189a 0x124119805519a2 0x1d9c04e8523098e) (w 0x182008c07f132e 0x190c4b380110ba2 0x4a44ad4011932e 0x265c3b38c4b005b)) (q (w 0x7c0ae84230022 0x25b409981e88023 0x265c002803d0022 0x464c5801f0056) (w 0x2162017c02b1329 0x2cf443a88d914fa 0x208409083f1100a 0x24dc1fc8d410bf2))) (q (q (w 0x1c5400f803712a6 0xac00280bb12f6 0x2f8424884a8807b 0x1401e81df0346) (w 0x1db410081330022 0x7c01786430bae 0x80401e80108093 0x24ca008c02f0c86)) (q (w 0x124008822b00d6 0xbc099800502ba 0xfe401a4011803e 0x8040088037003e) (w 0x2ec00f802f0c86 0x1db4016802b000a 0x264c4c5801f005e 0x69c60e803a800b)))) (q (q (q (w 0x1c0e6870b0006 0x22bc5a689368023 0x1405d86e90e1e 0x1d147c1809e8057) (w 0x1c4c35c83a30ece 0x2e1c5c6899701b2 0x256c026893718ba 0x22c443a801f0056)) (q (w 0x1ba438788af13ce 0x14ec05080050176 0x5fc4838005003e 0x1594002402b932a) (w 0x24da015c9950056 0x7c29d89070142 0xbe100802a805b 0x256a01ac6430055))) (q (q (w 0x28aa01dc013015a 0x42b45708a7d1f3a 0x2cf443a89d511aa 0x221c43f88831046) (w 0x17e483182670286 0x1bb438a800512a6 0xd44bd83f90176 0x15ec017802b0e1a)) (q (w 0xd44bd803b132e 0xac002853b003e 0x25ea017c02b02b2 0xba01ec9970076) (w 0x1600280352092 0x140158131003d 0x240b440059326 0x244c48086e90e1e))))))) (q (q (q (q (q (q (w 0x7c0d98909121a 0x12015c013000a 0x14400f402f8086 0x11440ea4035824a) (w 0x14c2d8849d1452 0x17bc43a89e70087 0x22c445788db03be 0x1c3c70888a11c96)) (q (w 0x244c23b8e9d0dd2 0x264401a8909121a 0xac186895b005e 0x7c04b85a3024a) (w 0x4c4cb8077000a 0xac40f980ee8057 0x5dc77f84511142 0x1494160849d061a))) (q (q (w 0x279c4c88cbf0122 0x23744118b3d10ea 0x22ec45888af0012 0x246c374870f21d6) (w 0x249c49188f91256 0xffc002801f0056 0x222a015c013090a 0x195c04140358026)) (q (w 0x21142b940498476 0x2640704051a08a 0x126228804900a2 0x266c4d680090069) (w 0x23a028c013000a 0x1e7c47589090232 0x1ba47618a990012 0x14e002867f003e)))) (q (q (q (w 0x28d440c86bd03fd 0x8b447a83110072 0x14c4c5891302c2 0x19fc0f283ff003e) (w 0x26a2028c051000a 0x2a6202ac0130582 0x8b44d988f10dd2 0x1400f81610582)) (q (w 0x15602a83ff1316 0x15602a82c1121d 0x79402a805112b5 0x392c02482e080a3) (w 0x262c48989b31d3a 0x21d45498035135a 0x206440d881d02ee 0xc344ad8039005e))) (q (q (w 0x1774242802b00a2 0xae0098005003e 0x2a5404b802511dd 0x26b47ac89271766) (w 0x4c00f85dd1336 0x1b040de8d8a804b 0x3bc11d8eb51542 0x279c0bb8eff03e6)) (q (w 0x22bc4118b3d10ea 0x3b0c45088bb1162 0x1418683ff0dd2 0x25ec038898a8093) (w 0x264401280491256 0xffc4cb801f005e 0x241c015895b000a 0x4c0588926804b))))) (q (q (q (q (w 0xee01d897c8093 0x4040c290bd011d 0x1ba48758f7d11ba 0x1401d80b11256) (w 0x246a01dc01f0092 0x241c012803b0162 0x960158997003e 0xee00980ad12f9)) (q (w 0x61404781952179 0x2a645c688ef0746 0xffc00289ad1766 0xe2024c013003e) (w 0x37e418888a31046 0x19fc029897b03f2 0x7c0f283ff000a 0x23c41b8880e8073))) (q (q (w 0x1f40478a4302e2 0x6540d8800b028a 0x2e3445783a313ce 0x143748ec31532) (w 0x14600f83ff00ee 0xec024803912a6 0x241c03b81e5003e 0xedc180804a8073)) (q (w 0x2e340288b83115e 0x259c48086e91d86 0x1401c896112ba 0xe600981e507fe) (w 0x2074549803512a5 0xffc1868433005e 0x259a024c1e5000a 0x2a4c02489611d86)))) (q (q (q (w 0xe41868433103a 0xffc015802503ca 0x960098997000a 0x85c07a402b926e) (w 0x23e2024c01f0073 0x7c0248909014e 0x2240764049932e 0x74010814f00b2)) (q (w 0x16140b882ef0dc2 0x333c23f8d4f00c6 0xbc4c880330e0e 0x85c06e81411536) (w 0x241c00f85d100ee 0x265c00f80490076 0x1304294401d8056 0x17bc0ee8b81029e))) (q (q (w 0x2a6c2d1817301aa 0x174401f82170282 0x744ae89011236 0x265c002869b003e) (w 0xaa00ec02b004a 0x3da012c01f0072 0x333c77f8a6d0746 0x243c41182c108ee)) (q (w 0x174476180091176 0x94484890d1226 0x265c03b8005003e 0x2600983f90056) (w 0x3f042f784f70851 0x10cc52189910066 0x208c4f3889f1dfe 0xd445d88af116e)))))) (q (q (q (q (q (w 0x85c2e883f900ee 0xbc002830d0282 0x9600f803b01ba 0xbbc02c8089031d) (w 0x384c41c80210dc2 0x11fc03181711a9e 0x203c01987071d32 0x2a6c01780251366)) (q (w 0x1dc10b80dd0282 0x7c01d85d10326 0xac4cb8009120e 0x24a2004c95b003a) (w 0x172200ec1b30582 0x17d40228e4b0aea 0x74186843303be 0x2cbc1d4851110c6))) (q (q (w 0x16c441189d513ce 0x1a1445d88b1115e 0x1f9c01a8bc50d0e 0xfe400285dd03f6) (w 0x76009801f15e6 0x7449582230ba5 0x1a6c3938777003e 0x2d1a00ec423000a)) (q (w 0x7c5e28b55118e 0x26540098af30043 0x1c9c3bb801d0776 0xfe421180050d36) (w 0x256c48380091316 0x6c44078c5e803b 0x961d1801f00b6 0x24f44d480330a51)))) (q (q (q (w 0x3dac2478653018a 0x30842fa84bd008a 0x94186843303be 0x16c441189e7113e) (w 0x22bc45b83a90772 0x845e286871176 0x7ec4d787e70e1e 0x1c9c002869b0bba)) (q (w 0x2654009801f07f2 0x1434d87270eee 0x74004898b0846 0x2652004c95b120e) (w 0x262c483800500de 0xbc4d440098012 0x2b2200ec01312c2 0x14186802f18be))) (q (q (w 0x584111801d12b6 0x40244cb80af0a92 0x76004898b003e 0x2cac49f81e51251) (w 0x2bcc38a811f0222 0xb6c00980050ca6 0x3740d581bf0176 0x40244cb801d05aa)) (q (w 0x19405780050d36 0x4c00f80091316 0x121c43a8cc0803b 0x3e84412836111a2) (w 0x24144cb87150ca6 0xfe405f85492012 0x744868901121e 0x262c05780050846))))) (q (q (q (q (w 0x76009801f0012 0x2e7c2f582590031 0xa54031815f0022 0xc0d380c7001e) (w 0x1c0c03280af028e 0x4c00f812900fe 0x55447f81108007 0x97c1c3838b07de)) (q (w 0x243c33f8edd184e 0x28844cb8003121a 0x262c381801d00fe 0x7c00480af00ca) (w 0xe0098423000a 0x1400f82c10019 0x2460980028013 0x10a004c95b0006))) (q (q (w 0x245c46f8efb024a 0x3600f80771eba 0x17446678a6d01ed 0x11dc74e8e4b001a) (w 0xada006c077003e 0x2c7548259016a 0x28c0c18b1103c6 0x239c7ad891f0ba2)) (q (w 0x1dc00f85dd126a 0x2644006856d0026 0x10cc1d181df03ee 0x208c43a89e71dfe) (w 0x3cbc45d88b1115e 0x2ec3748ec31a46 0xc341fc802f132e 0x256c0018009000a)))) (q (q (q (w 0x8c0014009932a 0x264ca895b0012 0x36034903d00d9 0x1ce47f28ef9025d) (w 0x22c443a867f0bf2 0x227c45789e7153a 0x460028ec3116e 0x36001800d132d)) (q (w 0x1a6c2a8847705c5 0x54c00f85d1000a 0x19c49b90a90026 0xc0ae8005001a) (w 0x2a4c01a400d8012 0x364ca800d103a 0xe8c16f80851241 0x2f145c682cd0b62))) (q (q (w 0xffc0e686e7009a 0x2ec3a782108033 0x1400f80350032 0x42a4004800d0006) (w 0x1ea004c00302ba 0x1b9c18680031a46 0x3480788bb1046 0xc60980050012)) (q (w 0xbc4a94009932a 0x40244cb400d92b6 0x279c1ec4019803e 0x263c604897b104a) (w 0xffc002869b12a6 0x6438680af0026 0x70200ec0090a92 0x23641d18551167a)))))))) (q (q (q (q (w 0x2094088811f08ca 0x24dc4a9832f1f42 0x7c032870d000a 0x256c1fc80090032) (w 0xcca00ec01d0176 0x1f840908d4119fe 0x20744b189a91092 0xffc03385391032)) (q (w 0x14186871503d6 0xa44d440218026 0x8e009800512c2 0x1a6c1fc8c090155) (w 0x13a012c005061a 0x246c23283a3046e 0x3e844f885d1179a 0x258c498867f048a))) (q (q (w 0x8c3768653004a 0x1400e830d0042 0x1c5400f8065015e 0x7600180090032) (w 0x1c54211903b1655 0x4c002865315e6 0x2cc0a989368043 0x2ec01083ef07fe)) (q (w 0x860268019012a 0x26a404981c71279 0x84186804d015e 0x140018009003a) (w 0x21444c840038026 0x8e002830d07fe 0x8c18681c7126d 0x740108003000a)))) (q (w 0x264400480af0032 0xe4c58009015e 0x7a004c01f033e 0x10e42544019833e) (w 0x3dc06786cd1f2a 0x3a7423b8bad034a 0x76385807f003e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,704577),(2,112),(3,1581209),(4,1015894),(6,100063611723817),(7,9187491959240775688345),(8,792318198949170896952258527264),(9,229),(11,900819989152841753),(12,1015872),(14,1040449724912992439),(15,224),(19,1121483172929060888),(22,66526292197400),(24,4612194981816908308559),(27,123709487513664),(30,1013427577325797500),(32,472930878219031813412224802852),(35,1581080),(38,12281454625),(43,134153036513428),(46,12617810068),(50,2040053),(63,1499315),(66,846763051407425576),(69,127005875183751),(77,10268876828),(82,136901815623844),(87,2040039),(93,100),(96,136901815623813),(100,136904298733751),(102,370272078236985594391291418254612587675654),(106,118208171581587),(108,2007164),(123,134153036513413),(136,4612194981816908103740),(137,136895036456985),(145,4612194981816908365884),(150,1040435979809448089),(173,12281905176),(180,13489717288),(186,12953559197),(191,524312),(198,75263528333258758529654916),(203,309519165702383328294594666525),(207,15100510272),(231,125351036977176),(240,8322285632),(243,68177841807424),(246,1022575046735921038088408121367),(274,8523395679382683246727),(316,127005875298344),(317,127004801294376),(352,15503794216),(432,4501514520123564228670),(457,563016481458995308),(458,1396149423549374486),(462,9076870067984168173734),(586,484581366492105583956321944599634463113262),(648,1842040971433844782),(653,68010194902618253036880031),(671,1720513608335736926),(676,16711753768),(813,37782437136186119910039598),(923,943345372953688209717109497897),(924,108210667235642776568061984),(934,1697924137312157775),(935,13909408048058460839965),(959,216055242866692),(975,1697917537020731414),(977,3318031),(979,3547409),(1015,222105241501740),(1041,3547457),(1042,1720443784716410942),(1064,4612194981816908103728),(1082,3416421),(1103,3481969),(1104,4464634519131835858975),(1113,563016481660305468),(1252,210015110283326),(1254,4612194981816908365865),(1258,3416445),(1267,3383679),(1296,139104933036257),(1358,3383655),(1396,77378373619193386508279909),(1401,15301845109),(1438,3547447),(1443,4464634519132775612448),(1446,1860034479222349855),(1545,13422764057),(1555,1612349146651205670),(1582,1720443782971269151),(1611,1396163717401862163),(1632,13134644792563942072388),(1633,1711436585461653564),(1637,1711436585461653596),(1656,13134604253569554685988),(1661,563016481660305500),(1680,4612235513113841639501),(1707,563016481458995301),(1736,1396146124410314777),(1812,37783101282031965806452767),(1819,1040435979809603750),(1829,123709689569481),(1870,1040455223679312073),(1900,13208377720165559361609),(1902,13245325257006199382081),(1903,34156176249234388490338350),(1916,210014103412795),(1932,1459208065542299657),(1949,1720442135247331383),(1977,13134644792563807584292),(1991,14094969864054763257903),(2000,4612194981816908169281),(2018,13134824938198639894629),(2055,25233956985),(2105,113945723119710775861354537),(2110,13208377720165559361615),(2112,1720437186975457367),(2130,10201538647),(2132,13423018105),(2147,1035937873578999833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696166 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x1433f8d570175 0xc4b640218012 0x5d406a80848047 0x243c16090a8804b) (w 0x1b0424a4007800e 0x4846c885c1072a 0xe72014c9370a7e 0x94112827b08fe)) (q (w 0x1c1c00f80290ba2 0x1d3c33e897b1242 0x2cf43a687270726 0x3e3c45888751176) (w 0x279c38a88b7113e 0x22cc0b490c7115e 0x1b9c38780070ca6 0x8401180bb000a))) (q (q (w 0x1c0b480170012 0x5fa003c0210046 0x16c429f40178006 0x8a4725851b0bde) (w 0x7c4c889211d3a 0x22bc4f387271826 0x332c2c3865320e6 0x5c01188b113aa)) (q (w 0x1c80780bb0e9e 0x7a003c0050012 0x1c00bc003006e 0x304c00e8990800f) (w 0xe4c33f896d008e 0x2ec32988b30746 0x1c00486e7000a 0xe4c580170006)))) (q (q (q (w 0x1e7c1fc81ed115d 0x19fc37480030e1e 0x7c2ee81e1000a 0x3b7c83940078176) (w 0x4483e90811df2 0x208c54e89e70e72 0x13438788bb115e 0x1433f80bb0dd2)) (q (w 0x67c001800712b6 0xb40014007803e 0x1c3c4578b4d0aca 0x2600180bb0dd2) (w 0x4600f85dd03c2 0x38c005808b2149 0x2d1c1d1805701ee 0x38dc1c5804d07de))) (q (q (w 0x7c06c8279033e 0x1c2403f80bb0dd2 0x1c4c8801112b6 0x4b449b400b8006) (w 0x22841f78565120e 0x2644026830d0866 0x208c008895b000e 0x1ba4002870f1176)) (q (w 0x1e00580030176 0x1e00381e70005 0x241a004c00912b5 0x332005c05d0136) (w 0x115c78c8001002a 0x109435385610a1a 0x20b442387a31392 0x33c428887ef0cb6))))) (q (q (q (q (w 0x1b9c00f85dd1ee6 0x3e3c62e83b90752 0xc00386530e2a 0x15940054001800a) (w 0x279c44f8001046e 0xe8c1dd87a710ea 0x22c445788b70e9a 0x33ec38788b31176)) (q (w 0xc00280bb0ca6 0x13400386e70e2a 0x159400140018012 0x38a2000c00102fe) (w 0xc00281970336 0x210c00d877e800f 0x143464b8cc10c0e 0xc446908b3d10ea))) (q (q (w 0x21441b088d911a2 0x7c2ee83f91e76 0xc432986ed0e2a 0x3b7476c85f90cfe) (w 0xc0028fa108de 0x2e00089948013 0xf2004c0091321 0xc29d801f0a92)) (q (w 0x2bc00480ba8023 0x34005801112b6 0x1c09140098002 0x24dc00180050b8a) (w 0x2ba4114821d1242 0x2644002801f0176 0x6400f896d0ee2 0x24005895b015e)))) (q (q (q (w 0x7c5108996800f 0x26003800b0e0a 0x6003800102b5 0xe8c43a8fc50149) (w 0xfbc412811111a2 0x3b74613825f070e 0x2c382807f0cfe 0x240028653000e)) (q (w 0x2bc57980bb1322 0x3600980090016 0x400581130005 0x1fc007801e8003) (w 0x9c483800b000e 0xc0e789cd0b8a 0x3400080090016 0x7a007c013000a))) (q (q (w 0x46003800b0192 0x15c11b80410319 0x330c1d180a50182 0x19fc007815d0e6e) (w 0x19403f80030a76 0x1bb400080070016 0x3400889710ca6 0x25cc0098009000a)) (w 0x2c057800d0022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h42 h44 h59 h63 h64 h92 h106 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3570,(R u1 Z3 1),(R u1 Z3 1)⟩,Z794,Z1565,Z2541⟩,⟨⟨Z177,Z3787,Z177,Z177⟩,Z982,(R Z1814 u97 97),Z2812⟩,⟨⟨(R Z481 u42 42),Z3924,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1191,Z2026,(R u121 Z3027 121)⟩,⟨⟨Z647,Z4106,Z647,Z647⟩,Z1384,(R u101 Z2317 101),Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,Z815,(R Z1605 u127 127),Z2646⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z518,(R (R Z3950 u42 42) u106 106),Z518,Z518⟩,Z1220,Z2052,(R u121 Z3137 121)⟩,⟨⟨Z698,Z4134,Z698,Z698⟩,Z1496,Z2370,Z3385⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3670,(R u1 Z102 1),(R u1 Z102 1)⟩,Z899,Z1648,(R u116 Z2689 116)⟩,⟨⟨(R Z349 u69 69),Z3873,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨⟨Z545,Z3977,Z545,Z545⟩,(R u57 Z1251 57),(R u44 Z2179 44),Z3204⟩,⟨Z735,Z1519,(R u63 Z2398 63),Z3446⟩⟩,⟨⟨⟨Z146,Z3756,Z146,Z146⟩,Z941,(R (R Z1759 u97 97) u106 106),Z2771⟩,⟨⟨(R u1 Z411 1),Z3900,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1154,(R u101 Z1985 101),(R u121 Z2944 121)⟩,⟨⟨Z567,Z4057,Z567,Z567⟩,(R Z1314 u28 28),(R u44 Z2231 44),Z3301⟩,⟨Z778,Z1543,Z2437,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3577,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,(R u63 Z1571 63),(R Z2564 u52 52)⟩,⟨⟨Z181,Z3810,Z181,Z181⟩,Z990,(R u44 Z1820 44),(R u63 Z2823 63)⟩,⟨⟨Z496,Z3930,Z496,Z496⟩,Z1197,Z2030,(R u121 Z3040 121)⟩,⟨⟨(R Z665 u69 69),Z4112,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1390 u92 92),Z2332,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,Z819,Z1620,(R u116 Z2677 116)⟩,⟨⟨(R Z297 u69 69),Z3837,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u116 Z2897 116)⟩,⟨⟨Z528,Z3954,Z528,Z528⟩,Z1225,Z2060,Z3178⟩,⟨⟨Z708,Z4141,Z708,Z708⟩,Z1504,(R Z2377 u106 106),Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R u65 Z115 65),(R u65 Z115 65)⟩,Z920,(R Z1655 u92 92),(R u116 Z2693 116)⟩,⟨⟨Z371,Z3877,Z371,Z371⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨⟨Z550,(R (R Z4023 u42 42) u106 106),Z550,Z550⟩,(R u121 Z1274 121),Z2211,Z3208⟩,⟨Z751,Z1527,Z2404,Z3465⟩⟩,⟨⟨⟨Z152,Z3762,Z152,Z152⟩,Z946,Z1773,Z2790⟩,⟨⟨(R u65 Z443 65),(R (R Z3907 u42 42) u106 106),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u57 Z2948 57)⟩,⟨⟨(R Z612 u92 92),Z4063,(R Z612 u92 92),(R Z612 u92 92)⟩,(R Z1336 u92 92),(R u44 Z2241 44),Z3305⟩,⟨Z782,Z1547,Z2469,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,Z807,Z1580,(R u116 Z2580 116)⟩,⟨⟨Z185,Z3820,Z185,Z185⟩,(R (R Z1015 u28 28) u52 52),(R u44 Z1833 44),Z2842⟩,⟨⟨(R Z507 u106 106),Z3936,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1202,Z2043,(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R Z670 u69 69),(R (R Z4117 u42 42) u106 106),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1447,Z2344,Z3333⟩⟩,⟨⟨⟨Z87,Z3645,Z87,Z87⟩,Z823,(R Z1630 u64 64),(R u116 Z2681 116)⟩,⟨⟨(R Z323 u5 5),Z3859,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1081 21),(R u37 Z1908 37),Z2909⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,Z1230,(R u57 Z2080 57),(R Z3182 u64 64)⟩,⟨⟨Z719,Z4150,Z719,Z719⟩,Z1511,Z2382,Z3428⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3725,(R u65 Z125 65),(R u65 Z125 65)⟩,Z926,Z1712,Z2753⟩,⟨⟨Z379,Z3882,Z379,Z379⟩,(R u21 Z1131 21),(R u37 Z1959 37),(R u121 Z2935 121)⟩,⟨⟨Z556,Z4030,Z556,Z556⟩,Z1293,(R Z2218 u108 108),(R u63 Z3226 63)⟩,⟨Z761,Z1533,Z2415,Z3489⟩⟩,⟨⟨⟨Z160,Z3774,Z160,Z160⟩,(R Z959 u17 17),(R Z1787 u33 33),Z2796⟩,⟨⟨Z459,Z3911,Z459,Z459⟩,(R u85 Z1170 85),(R u101 Z1999 101),(R u57 Z2955 57)⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4071,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R Z1340 u92 92),(R u44 (R Z2247 u42 42) 44),Z3309⟩,⟨Z786,Z1554,(R Z2484 u108 108),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3614,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1587,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z247,Z3826,Z247,Z247⟩,(R u116 Z1034 116),(R u116 Z1850 116),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨Z512,Z3943,Z512,Z512⟩,Z1216,Z2048,(R u57 Z3112 57)⟩,⟨⟨Z684,Z4124,Z684,Z684⟩,(R u85 Z1475 85),Z2358,Z3349⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,(R u1 Z92 1),(R u1 Z92 1)⟩,Z894,Z1635,(R u116 Z2685 116)⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,(R u85 Z1104 85),(R u37 Z1914 37),(R u57 Z2923 57)⟩,⟨⟨Z541,Z3971,Z541,Z541⟩,(R u57 Z1239 57),(R u121 Z2109 121),Z3188⟩,⟨⟨Z724,Z4165,Z724,Z724⟩,Z1515,(R u63 Z2390 63),Z3437⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3732,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z932 u81 81),Z1750,Z2767⟩,⟨⟨Z403,Z3886,Z403,Z403⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨⟨Z560,Z4053,Z560,Z560⟩,(R Z1310 u28 28),Z2222,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z772,Z1539,(R Z2432 u127 127),Z3501⟩⟩,⟨⟨⟨Z173,Z3780,Z173,Z173⟩,Z971,Z1800,(R Z2803 u117 117)⟩,⟨⟨Z470,Z3918,Z470,Z470⟩,Z1187,Z2019,(R u121 Z2977 121)⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2287 37),(R Z3314 u127 127)⟩,⟨Z790,(R u63 Z1560 63),(R u57 Z2490 57),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3572,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z795,(R u63 Z1566 63),Z2560⟩,⟨⟨Z178,Z3789,Z178,Z178⟩,(R Z983 u81 81),(R Z1817 u97 97),Z2813⟩,⟨⟨Z486,Z3925,Z486,Z486⟩,Z1193,Z2027,(R u121 Z3028 121)⟩,⟨⟨Z648,Z4107,Z648,Z648⟩,Z1385,(R u101 Z2320 101),Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R u65 Z65 65),(R u65 Z65 65)⟩,Z816,Z1606,(R u116 Z2674 116)⟩,⟨⟨Z288,Z3832,Z288,Z288⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z520,Z3951,Z520,Z520⟩,Z1222,Z2054,(R u121 Z3138 121)⟩,⟨⟨Z700,Z4137,Z700,Z700⟩,Z1500,Z2371,Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3690,(R u1 Z103 1),(R u1 Z103 1)⟩,Z901,Z1652,(R u116 Z2690 116)⟩,⟨⟨(R Z352 u69 69),Z3874,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z546,Z3978,Z546,Z546⟩,(R u121 Z1265 121),Z2183,Z3205⟩,⟨Z747,Z1520,(R u63 Z2399 63),Z3456⟩⟩,⟨⟨⟨Z147,Z3757,Z147,Z147⟩,Z943,(R (R Z1763 u97 97) u106 106),(R Z2776 u53 53)⟩,⟨⟨(R u65 Z434 65),Z3902,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1156 85),(R u101 Z1986 101),(R u121 Z2945 121)⟩,⟨⟨(R u44 Z569 44),Z4058,(R u44 Z569 44),(R u44 Z569 44)⟩,Z1319,(R u44 Z2232 44),Z3302⟩,⟨Z779,Z1544,(R u44 Z2448 44),Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3578,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z804,(R u63 Z1572 63),(R Z2565 u52 52)⟩,⟨⟨Z182,Z3816,Z182,Z182⟩,(R (R Z1011 u28 28) u52 52),Z1822,(R u63 Z2824 63)⟩,⟨⟨Z497,Z3931,Z497,Z497⟩,Z1199,Z2031,(R u121 Z3041 121)⟩,⟨⟨(R Z666 u69 69),(R (R Z4114 u42 42) u106 106),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1391 u92 92),Z2333,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3639,(R u65 Z69 65),(R u65 Z69 65)⟩,Z820,(R Z1627 u28 28),(R u116 Z2678 116)⟩,⟨⟨(R Z298 u69 69),Z3841,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1077 21),Z1905,Z2901⟩,⟨⟨Z529,Z3958,Z529,Z529⟩,Z1226,Z2061,(R Z3179 u64 64)⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,Z1506,(R Z2378 u106 106),Z3415⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R u65 Z116 65),(R u65 Z116 65)⟩,Z921,Z1656,(R u116 Z2695 116)⟩,⟨⟨Z372,Z3879,Z372,Z372⟩,Z1128,(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,(R u121 Z1277 121),Z2214,Z3209⟩,⟨Z755,Z1529,Z2409,Z3467⟩⟩,⟨⟨⟨Z155,Z3763,Z155,Z155⟩,Z954,Z1775,Z2793⟩,⟨⟨(R u65 Z446 65),Z3908,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1167 85),(R u101 Z1996 101),(R u57 Z2950 57)⟩,⟨⟨(R Z613 u108 108),Z4067,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1337 u92 92),(R u44 Z2242 44),Z3306⟩,⟨Z783,Z1550,Z2471,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3596,(R u1 Z39 1),(R u1 Z39 1)⟩,Z808,Z1582,Z2592⟩,⟨⟨Z187,Z3821,Z187,Z187⟩,(R u116 Z1022 116),(R u44 Z1836 44),Z2851⟩,⟨⟨(R Z508 u106 106),Z3937,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1205,Z2044,Z3105⟩,⟨⟨Z671,(R (R Z4120 u42 42) u106 106),Z671,Z671⟩,(R u21 Z1449 21),Z2345,Z3337⟩⟩,⟨⟨⟨Z88,Z3649,Z88,Z88⟩,Z824,(R (R Z1631 u28 28) u64 64),(R u116 Z2682 116)⟩,⟨⟨(R Z326 u5 5),Z3860,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1083 21),(R u37 Z1910 37),(R u57 Z2915 57)⟩,⟨⟨Z534,Z3966,Z534,Z534⟩,Z1231,(R u57 Z2083 57),Z3183⟩,⟨⟨Z720,Z4151,Z720,Z720⟩,Z1512,(R u63 Z2385 63),Z3430⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3726,(R u65 Z126 65),(R u65 Z126 65)⟩,Z927,Z1724,Z2764⟩,⟨⟨Z400,Z3883,Z400,Z400⟩,(R u21 Z1133 21),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨Z557,(R (R Z4039 u42 42) u106 106),Z557,Z557⟩,Z1294,(R Z2219 u108 108),(R u63 Z3227 63)⟩,⟨Z763,Z1536,Z2417,Z3491⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,(R Z962 u17 17),(R Z1791 u33 33),Z2799⟩,⟨⟨Z460,Z3914,Z460,Z460⟩,(R u85 Z1171 85),(R u101 Z2000 101),(R u121 Z2973 121)⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4072,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,Z1341,(R u44 Z2248 44),Z3310⟩,⟨Z787,(R u63 Z1557 63),Z2485,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,Z812,Z1591,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z258,Z3827,Z258,Z258⟩,(R Z1036 u92 92),(R u116 Z1854 116),Z2859⟩,⟨⟨Z513,Z3945,Z513,Z513⟩,Z1217,Z2049,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z687,Z4125,Z687,Z687⟩,(R u85 Z1478 85),Z2359,Z3351⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3663,(R u1 Z99 1),(R u1 Z99 1)⟩,Z896,Z1640,(R u116 Z2686 116)⟩,⟨⟨Z335,Z3864,Z335,Z335⟩,(R u85 Z1105 85),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z542,Z3972,Z542,Z542⟩,(R u57 Z1242 57),Z2170,Z3193⟩,⟨Z728,Z1516,Z2391,Z3439⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3742,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z933 u81 81),Z1751,Z2768⟩,⟨⟨Z404,Z3895,Z404,Z404⟩,(R u21 Z1143 21),(R u37 Z1972 37),(R u121 Z2941 121)⟩,⟨⟨Z564,(R (R Z4054 u42 42) u106 106),Z564,Z564⟩,(R Z1311 u28 28),(R u44 Z2228 44),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨Z773,Z1540,(R Z2434 u127 127),Z3505⟩⟩,⟨⟨⟨Z174,Z3783,Z174,Z174⟩,Z972,Z1808,(R Z2804 u117 117)⟩,⟨⟨Z471,Z3919,Z471,Z471⟩,Z1188,Z2022,(R u121 Z2979 121)⟩,⟨⟨Z624,(R (R Z4103 u42 42) u106 106),Z624,Z624⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2304 101),Z3317⟩,⟨Z791,Z1561,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3574,(R u65 Z19 65),(R u65 Z19 65)⟩,Z796,(R u63 Z1569 63),(R Z2562 u52 52)⟩,⟨⟨Z179,Z3791,Z179,Z179⟩,(R Z985 u81 81),Z1818,(R u63 Z2814 63)⟩,⟨⟨Z488,Z3928,Z488,Z488⟩,Z1194,Z2028,(R u121 Z3029 121)⟩,⟨⟨Z650,Z4110,Z650,Z650⟩,(R Z1388 u92 92),Z2325,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,Z817,Z1608,(R u116 Z2675 116)⟩,⟨⟨Z289,Z3833,Z289,Z289⟩,(R u85 Z1066 85),(R u101 Z1891 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z522,Z3952,Z522,Z522⟩,Z1223,Z2055,(R (R Z3155 u117 117) u127 127)⟩,⟨⟨Z702,Z4138,Z702,Z702⟩,Z1501,Z2375,Z3395⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3694,(R u1 Z104 1),(R u1 Z104 1)⟩,Z903,(R Z1653 u92 92),(R u116 Z2691 116)⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z547,Z3979,Z547,Z547⟩,(R u121 Z1268 121),Z2188,Z3206⟩,⟨Z748,Z1524,(R u63 Z2401 63),Z3460⟩⟩,⟨⟨⟨Z149,Z3758,Z149,Z149⟩,Z944,Z1765,(R Z2777 u53 53)⟩,⟨⟨(R u65 Z437 65),Z3903,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1157 85),(R u101 Z1987 101),Z2946⟩,⟨⟨(R Z586 u28 28),Z4061,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1331,(R u44 Z2233 44),Z3303⟩,⟨Z780,Z1545,(R Z2459 u64 64),Z3515⟩⟩⟩,⟨⟨⟨⟨Z35,Z3579,Z35,Z35⟩,Z805,(R u63 Z1573 63),(R Z2567 u52 52)⟩,⟨⟨Z183,Z3817,Z183,Z183⟩,(R (R Z1013 u28 28) u52 52),(R u44 Z1823 44),(R Z2829 u53 53)⟩,⟨⟨Z499,Z3932,Z499,Z499⟩,Z1200,Z2033,Z3052⟩,⟨⟨(R Z668 u69 69),(R (R Z4115 u42 42) u106 106),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1392 u92 92),Z2339,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R u65 Z70 65),(R u65 Z70 65)⟩,Z821,(R (R Z1628 u28 28) u64 64),(R u116 Z2679 116)⟩,⟨⟨Z308,Z3854,Z308,Z308⟩,(R u21 Z1078 21),(R u37 Z1906 37),(R u116 Z2902 116)⟩,⟨⟨Z530,Z3959,Z530,Z530⟩,Z1228,Z2064,(R Z3180 u64 64)⟩,⟨⟨Z715,Z4145,Z715,Z715⟩,Z1507,(R Z2380 u106 106),Z3424⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R u65 Z117 65),(R u65 Z117 65)⟩,Z923,(R Z1657 u92 92),(R u116 Z2696 116)⟩,⟨⟨Z374,Z3880,Z374,Z374⟩,Z1129,Z1957,(R u121 Z2933 121)⟩,⟨⟨Z554,Z4026,Z554,Z554⟩,(R u121 Z1280 121),Z2215,Z3210⟩,⟨Z757,Z1530,Z2412,Z3473⟩⟩,⟨⟨⟨Z157,Z3769,Z157,Z157⟩,Z956,Z1782,Z2794⟩,⟨⟨(R u65 Z450 65),Z3909,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u101 Z1997 101),(R u57 Z2951 57)⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4068 u42 42) u106 106),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1338 u92 92),(R u44 Z2243 44),Z3307⟩,⟨Z784,Z1551,(R Z2482 u108 108),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3602,(R u1 Z42 1),(R u1 Z42 1)⟩,Z809,Z1584,Z2594⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,(R u116 Z1025 116),(R Z1841 u52 52),(R (R Z2853 u117 117) u127 127)⟩,⟨⟨(R Z510 u106 106),Z3938,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1206,Z2045,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z678,(R (R Z4121 u42 42) u106 106),Z678,Z678⟩,(R u21 Z1452 21),Z2349,Z3339⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,Z827,(R (R Z1632 u28 28) u64 64),(R u116 Z2683 116)⟩,⟨⟨Z331,Z3861,Z331,Z331⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u57 Z2916 57)⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,Z1232,(R u121 Z2102 121),Z3186⟩,⟨⟨Z721,Z4152,Z721,Z721⟩,Z1513,(R u63 Z2388 63),Z3432⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3727,(R u65 Z127 65),(R u65 Z127 65)⟩,Z929,Z1728,Z2765⟩,⟨⟨Z401,Z3884,Z401,Z401⟩,(R u21 Z1140 21),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨Z558,Z4048,Z558,Z558⟩,Z1305,(R Z2220 u108 108),(R u63 Z3231 63)⟩,⟨Z768,Z1537,Z2421,Z3495⟩⟩,⟨⟨⟨Z163,Z3776,Z163,Z163⟩,Z967,Z1796,(R Z2801 u117 117)⟩,⟨⟨Z462,Z3915,Z462,Z462⟩,Z1180,Z2009,(R u121 Z2974 121)⟩,⟨⟨Z618,Z4075,Z618,Z618⟩,(R (R Z1363 u28 28) u59 59),Z2276,(R Z3311 u127 127)⟩,⟨Z788,Z1558,(R Z2486 u108 108),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,Z813,Z1596,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z272 u5 5),Z3828,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1044 21),(R Z1866 u108 108),Z2863⟩,⟨⟨Z515,Z3946,Z515,Z515⟩,Z1218,Z2050,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z694,Z4129,Z694,Z694⟩,(R u85 Z1481 85),Z2365,Z3378⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3665,(R u1 Z100 1),(R u1 Z100 1)⟩,Z897,Z1642,(R u116 Z2687 116)⟩,⟨⟨(R Z347 u69 69),Z3866,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1106 85),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z543,Z3973,Z543,Z543⟩,(R u57 Z1245 57),(R u44 Z2175 44),Z3199⟩,⟨Z731,Z1517,(R u63 Z2392 63),Z3441⟩⟩,⟨⟨⟨Z139,Z3752,Z139,Z139⟩,(R Z934 u81 81),Z1754,Z2769⟩,⟨⟨Z405,Z3896,Z405,Z405⟩,(R u21 Z1144 21),(R u37 Z1973 37),(R u121 Z2942 121)⟩,⟨⟨Z565,Z4055,Z565,Z565⟩,(R Z1312 u28 28),(R u44 Z2229 44),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z775,Z1541,Z2435,Z3508⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,Z979,Z1809,Z2806⟩,⟨⟨Z473,Z3922,Z473,Z473⟩,Z1189,Z2023,(R u121 Z2981 121)⟩,⟨⟨(R Z643 u5 5),Z4104,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1367 u59 59),(R u101 Z2311 101),Z3318⟩,⟨Z792,(R u63 Z1562 63),(R u121 Z2516 121),Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,Z797,Z1570,(R Z2563 u52 52)⟩,⟨⟨Z180,Z3792,Z180,Z180⟩,Z989,Z1819,(R u63 Z2815 63)⟩,⟨⟨Z491,(R (R Z3929 u42 42) u106 106),Z491,Z491⟩,Z1195,Z2029,(R u121 Z3039 121)⟩,⟨⟨Z651,Z4111,Z651,Z651⟩,(R Z1389 u92 92),Z2329,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R u65 Z67 65),(R u65 Z67 65)⟩,Z818,Z1614,(R u116 Z2676 116)⟩,⟨⟨(R Z296 u69 69),Z3835,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z524,Z3953,Z524,Z524⟩,Z1224,Z2057,Z3158⟩,⟨⟨Z703,Z4139,Z703,Z703⟩,Z1503,(R Z2376 u106 106),Z3399⟩⟩,⟨⟨⟨Z113,Z3696,Z113,Z113⟩,(R Z906 u17 17),(R Z1654 u92 92),(R u116 Z2692 116)⟩,⟨⟨Z369,Z3876,Z369,Z369⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 Z2930 121)⟩,⟨⟨Z548,Z4022,Z548,Z548⟩,(R u121 Z1271 121),(R Z2196 u59 59),Z3207⟩,⟨Z749,Z1525,(R u63 Z2402 63),Z3463⟩⟩,⟨⟨⟨Z151,Z3759,Z151,Z151⟩,Z945,Z1771,(R Z2778 u53 53)⟩,⟨⟨(R u65 Z440 65),Z3906,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R u57 Z2947 57)⟩,⟨⟨Z592,Z4062,Z592,Z592⟩,(R Z1335 u92 92),(R u44 Z2240 44),Z3304⟩,⟨Z781,Z1546,Z2465,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,Z806,Z1574,(R u116 Z2579 116)⟩,⟨⟨Z184,Z3818,Z184,Z184⟩,(R (R Z1014 u28 28) u52 52),(R u44 Z1829 44),Z2838⟩,⟨⟨Z502,Z3933,Z502,Z502⟩,Z1201,Z2042,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z669 u69 69),(R (R Z4116 u42 42) u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1393,Z2343,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,Z822,(R (R Z1629 u28 28) u64 64),(R u116 Z2680 116)⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,(R u21 Z1080 21),(R u37 Z1907 37),(R u116 Z2904 116)⟩,⟨⟨Z531,Z3963,Z531,Z531⟩,Z1229,(R u57 Z2076 57),(R Z3181 u64 64)⟩,⟨⟨Z718,Z4146,Z718,Z718⟩,Z1510,(R Z2381 u106 106),Z3427⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3722,(R u65 Z118 65),(R u65 Z118 65)⟩,Z924,(R Z1658 u92 92),(R u116 Z2698 116)⟩,⟨⟨Z378,Z3881,Z378,Z378⟩,(R u21 Z1130 21),Z1958,(R u121 Z2934 121)⟩,⟨⟨Z555,Z4027,Z555,Z555⟩,Z1288,(R Z2217 u108 108),(R u63 Z3225 63)⟩,⟨Z760,Z1532,Z2413,Z3488⟩⟩,⟨⟨⟨Z158,Z3773,Z158,Z158⟩,(R Z957 u17 17),Z1785,Z2795⟩,⟨⟨Z455,Z3910,Z455,Z455⟩,(R u85 Z1169 85),(R u101 Z1998 101),(R u57 Z2953 57)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4070,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1339,(R u44 (R Z2244 u42 42) 44),Z3308⟩,⟨Z785,Z1553,(R Z2483 u108 108),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3608,(R u1 Z43 1),(R u1 Z43 1)⟩,Z810,Z1585,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z190,Z3825,Z190,Z190⟩,(R u116 Z1031 116),(R u116 Z1847 116),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R Z511 u106 106),Z3940,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1213,Z2046,(R u57 Z3111 57)⟩,⟨⟨Z681,(R (R Z4122 u42 42) u106 106),Z681,Z681⟩,Z1470,(R Z2351 u42 42),Z3341⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3658,(R u1 Z91 1),(R u1 Z91 1)⟩,Z883,Z1634,(R u116 Z2684 116)⟩,⟨⟨Z333,Z3862,Z333,Z333⟩,(R u85 Z1103 85),(R u37 Z1913 37),(R u57 Z2918 57)⟩,⟨⟨Z539,(R (R Z3970 u42 42) u106 106),Z539,Z539⟩,Z1235,(R u121 Z2106 121),Z3187⟩,⟨⟨Z723,Z4162,Z723,Z723⟩,Z1514,Z2389,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3730,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z930 u81 81),(R (R Z1734 u33 33) u42 42),Z2766⟩,⟨⟨Z402,Z3885,Z402,Z402⟩,(R u21 Z1141 21),(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨⟨Z559,Z4050,Z559,Z559⟩,(R Z1309 u28 28),(R Z2221 u108 108),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨Z771,Z1538,Z2426,Z3500⟩⟩,⟨⟨⟨Z172,Z3778,Z172,Z172⟩,Z970,Z1799,(R Z2802 u117 117)⟩,⟨⟨Z465,Z3916,Z465,Z465⟩,Z1182,Z2011,(R u121 Z2976 121)⟩,⟨⟨Z621,Z4076,Z621,Z621⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2278 37),(R Z3312 u127 127)⟩,⟨Z789,Z1559,(R Z2487 u108 108),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,Z814,(R Z1603 u127 127),(R u116 Z2630 116)⟩,⟨⟨Z284,Z3829,Z284,Z284⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1875 37),Z2869⟩,⟨⟨Z517,Z3949,Z517,Z517⟩,Z1219,Z2051,(R u57 Z3124 57)⟩,⟨⟨Z697,Z4133,Z697,Z697⟩,(R u85 Z1487 85),Z2369,Z3384⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3668,(R u1 Z101 1),(R u1 Z101 1)⟩,Z898,Z1646,(R u116 Z2688 116)⟩,⟨⟨(R Z348 u69 69),Z3868,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z544,Z3974,Z544,Z544⟩,(R u57 Z1248 57),(R u44 Z2177 44),Z3202⟩,⟨Z733,Z1518,(R u63 Z2394 63),Z3445⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,Z936,Z1757,Z2770⟩,⟨⟨(R u1 Z408 1),Z3897,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨⟨Z566,Z4056,Z566,Z566⟩,Z1313,(R u44 Z2230 44),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z777,Z1542,(R u44 Z2436 44),Z3509⟩⟩,⟨⟨⟨Z176,Z3786,Z176,Z176⟩,Z980,Z1811,(R u63 Z2811 63)⟩,⟨⟨Z476,Z3923,Z476,Z476⟩,Z1190,Z2025,(R Z2998 u106 106)⟩,⟨⟨Z645,Z4105,Z645,Z645⟩,Z1381,(R u101 Z2313 101),Z3319⟩,⟨Z793,(R u63 Z1563 63),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3569⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
