import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2607457 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 86871082516496) (lf 155653) (lf 155653)) (lf 125906229469349) (lf 12101532526851584983048) (lf 132506789159081)) (node (node (lf 110510650499205) (lf 100066161770526) (lf 110510650499205) (lf 110510650499205)) (lf 15906250925) (lf 62128917192721) (lf 9445818464106941382832)) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3260675)) (node (node (lf 981886983952621714) (lf 126458065109076) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228341815) (lf 8634112179769926238370) (lf 3490121))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 647245) (lf 68726792429645)) (node (node (lf 112710479126669) (lf 12080021539) (lf 112710479126669) (lf 112710479126669)) (lf 16040468655) (lf 132505178546321) (lf 843863)) (node (node (lf 7822230218758660702340) (lf 116560447045686) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 828762948696850582) (lf 121510733455517) (lf 3408153)) (node (node (lf 87421577519247) (lf 125359358771296) (lf 87421577519247) (lf 87421577519247)) (lf 581699) (lf 61029808136231) (lf 3539285))) (node (node (node (lf 1543626759) (lf 125354526933016) (lf 1543626759) (lf 1543626759)) (lf 10920940892388331929608) (lf 15906513101) (lf 9298226494919463764140)) (node (node (lf 792713258540826760) (lf 15302156388) (lf 792713258540826760) (lf 792713258540826760)) (lf 7583703057) (lf 186923151433748) (lf 68726792364093)) (node (node (lf 118209782161559) (lf 14362894422) (lf 118209782161559) (lf 118209782161559)) (lf 1414164371881811994) (lf 53332690034775) (lf 3522857)) (node (node (lf 6509813785) (lf 15772467302) (lf 6509813785) (lf 6509813785)) (lf 117111478853765) (lf 62129454243881) (lf 3244397))) (node (node (node (lf 40134925950983) (lf 109961632350236) (lf 40134925950983) (lf 40134925950983)) (lf 1433773) (lf 16040730831) (lf 62129856946281)) (node (node (lf 1220629) (lf 11274838056) (lf 1220629) (lf 1220629)) (lf 12550824083) (lf 122609976533143) (lf 1153060608667254972)) (node (node (lf 828746454143238280) (lf 1032259) (lf 828746454143238280) (lf 828746454143238280)) (lf 8389107757) (lf 1008928926708973774) (lf 3277119)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 118211393167559) (lf 128108608659657) (lf 3506553)))) (node (node (node (node (lf 1204357) (lf 98965710602256) (lf 1204357) (lf 1204357)) (lf 125905692565637) (lf 128106595147973) (lf 9150666052579047833768)) (node (node (lf 92919001391241) (lf 117658348077086) (lf 92919001391241) (lf 92919001391241)) (lf 15906349229) (lf 114912858284177) (lf 2056371)) (node (node (lf 86321931657349) (lf 123157382692916) (lf 86321931657349) (lf 86321931657349)) (lf 846777897163456660) (lf 68725718605853) (lf 3350935)) (node (node (lf 103914386186389) (lf 136353669906516) (lf 103914386186389) (lf 103914386186389)) (lf 8523341871) (lf 1603340847951945764) (lf 3244363))) (node (node (node (lf 13221568645) (lf 86871619387416) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 1695949) (lf 132507057823949)) (node (node (lf 918828892453707908) (lf 1597475) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 8855446076609906966672) (lf 25233924200)) (node (node (lf 30238247673863) (lf 126456051843126) (lf 30238247673863) (lf 30238247673863)) (lf 101717107974297) (lf 123709890928797) (lf 3244315)) (node (node (lf 122608365592719) (lf 131956428636256) (lf 122608365592719) (lf 122608365592719)) (lf 1859779) (lf 127008828350631) (lf 3318163))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 128104447402149) (lf 13758931085) (lf 62129856897071)) (node (node (lf 936845489248256136) (lf 1335403) (lf 936845489248256136) (lf 936845489248256136)) (lf 97318390276241) (lf 121510330785989) (lf 1711436585126035516)) (node (node (lf 100615985488007) (lf 15302418532) (lf 100615985488007) (lf 100615985488007)) (lf 12819325083) (lf 69825498701911) (lf 3309867)) (node (node (lf 1946361873) (lf 15436071014) (lf 1946361873) (lf 1946361873)) (lf 125907840311429) (lf 66528037642341) (lf 3408241))) (node (node (node (lf 40134926016521) (lf 125354795368476) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 13893165199) (lf 111225344864161882050265136)) (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 169328817643556) (lf 122060220711062) (lf 141304224686305)) (node (node (lf 101165338640520) (lf 123158724870216) (lf 101165338640520) (lf 101165338640520)) (lf 139100906021045) (lf 6510338141) (lf 3440961)) (node (lf 1859747) (lf 118210990497927) (lf 132506789404841) (lf 3375485)))) (node (node (node (node (lf 1335431) (lf 116557896908816) (lf 1335431) (lf 1335431)) (lf 8412526037914533249156) (lf 114912455598217) (lf 1941739)) (node (node (lf 6198790635083801870468) (lf 10604077086) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 123709085556937) (lf 137454121795762)) (node (node (lf 117108257235077) (lf 15772057652) (lf 117108257235077) (lf 117108257235077)) (lf 101717107957911) (lf 68725987057693) (lf 3514795)) (node (node (lf 121508719730837) (lf 125358687682646) (lf 121508719730837) (lf 121508719730837)) (lf 105015642808479) (lf 130307766132901) (lf 3359055))) (node (node (node (lf 11074183301) (lf 98966247473176) (lf 11074183301) (lf 11074183301)) (lf 127005875298439) (lf 1794255) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 13423108168) (lf 113810124972175) (lf 113810124972175)) (lf 1450033) (lf 14295916691) (lf 17181909176)) (node (node (lf 87421443301523) (lf 136351656640566) (lf 87421443301523) (lf 87421443301523)) (lf 136901614297241) (lf 139103053717709) (lf 3162407)) (node (node (lf 999903581552459918) (lf 126459138850916) (lf 999903581552459918) (lf 999903581552459918)) (lf 55531042054213) (lf 1044962122311188646) (lf 3490145))) (node (node (node (lf 10134610055) (lf 86871887822876) (lf 10134610055) (lf 10134610055)) (lf 101716168319113) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 12013707411) (lf 16643981347) (lf 12013707411) (lf 12013707411)) (lf 797232803100295312) (lf 120960574963860) (lf 139105067180221)) (node (node (lf 6715326495144419672198) (lf 1597547) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 9224227824150620029082) (lf 105785658228184424664186910) (lf 3424565)) (node (node (lf 6509797393) (lf 16644923512) (lf 6509797393) (lf 6509797393)) (lf 8412670170696942895236) (lf 66527500738601) (lf 3506545))) (node (node (node (lf 84122371432583) (lf 131951865233436) (lf 84122371432583) (lf 84122371432583)) (lf 1925307) (lf 1712209) (lf 132507192107217)) (node (node (lf 46730922074117) (lf 11275165736) (lf 46730922074117) (lf 46730922074117)) (lf 1387141674136010772) (lf 14967087323) (lf 141304157569248)) (node (node (lf 102815008792731) (lf 15772221512) (lf 102815008792731) (lf 102815008792731)) (lf 139100905971869) (lf 141302345474257) (lf 3178821)) (node (lf 29139809902597) (lf 127007486173319) (lf 136905372803301) (lf 3473789)))) (node (node (node (node (lf 873787397950718084) (lf 126453501706256) (lf 873787397950718084) (lf 873787397950718084)) (lf 30239321546759) (lf 8560226109437932765320) (lf 1941613)) (node (node (lf 86321394720901) (lf 138549069316126) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 123709085556881) (lf 991287)) (node (node (lf 117110136348821) (lf 12080627764) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841255) (lf 123709890978005) (lf 3326229)) (node (node (lf 990895282651873428) (lf 131955757547606) (lf 990895282651873428) (lf 990895282651873428)) (lf 499761) (lf 1044961022799544484) (lf 3391829))) (node (node (node (lf 1105927) (lf 109961363914776) (lf 1105927) (lf 1105927)) (lf 57727649128457) (lf 6241787981) (lf 139104127393965)) (node (node (lf 783713206245908614) (lf 14362632278) (lf 783713206245908614) (lf 783713206245908614)) (lf 62125695672361) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 100615985504407) (lf 13423370312) (lf 100615985504407) (lf 100615985504407)) (lf 833265998702641304) (lf 9298167940976811344076) (lf 3408169)) (node (node (lf 253981) (lf 136354743648356) (lf 253981) (lf 253981)) (lf 117111747322053) (lf 62129454243941) (lf 3457381))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034123428) (lf 7449862223) (lf 1080995317913796782)) (node (node (lf 14161207443) (lf 1032227) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 1761367) (lf 1153060609606910172)) (node (node (lf 84122774184073) (lf 16643981379) (lf 84122774184073) (lf 84122774184073)) (lf 68723570860085) (lf 123710025162911) (lf 3359031)) (node (node (lf 794649) (lf 1925246) (lf 794649) (lf 794649)) (lf 56630687899719) (lf 62129453998121) (lf 3408249))) (node (node (node (lf 110511187370119) (lf 10603487262) (lf 110511187370119) (lf 110511187370119)) (lf 7315234853) (lf 62127843418185) (lf 9445818464107210014928)) (node (node (lf 46732801122309) (lf 138549740404776) (lf 46732801122309) (lf 46732801122309)) (lf 103916265447589) (lf 16846151899) (lf 3187075)) (node (node (lf 102815008776339) (lf 13422805064) (lf 102815008776339) (lf 102815008776339)) (lf 1135011022429913244) (lf 1153045214564942032) (lf 3342663)) (node (lf 88255274378863047984037892) (lf 8486466157489704943750) (lf 136904835899561) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 9663963152) (lf 155655) (lf 155655)) (lf 125905424130181) (lf 12101532530700077023240) (lf 136904835670185)) (node (node (lf 92919001325701) (lf 13087522846) (lf 92919001325701) (lf 92919001325701)) (lf 12684992677) (lf 101553901350691461298487312) (lf 9445818463007429755056)) (node (node (lf 99516339626131) (lf 109963242962996) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 1810525) (lf 3293443)) (node (node (lf 1286173) (lf 14227955796) (lf 1286173) (lf 1286173)) (lf 4228309039) (lf 1876069) (lf 3539273))) (node (node (node (lf 9463472261) (lf 138548129792016) (lf 9463472261) (lf 9463472261)) (lf 127005338443943) (lf 745549) (lf 110016824881924623630434348)) (node (node (lf 112711552868493) (lf 12080930868) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 132506252353681) (lf 843831)) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552431766) (lf 139103053766813) (lf 3424537)) (node (node (lf 122606218076311) (lf 126458870415456) (lf 122606218076311) (lf 122606218076311)) (lf 1614019) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331913224) (lf 14027432077) (lf 1957999)) (node (node (lf 936828446616682632) (lf 15435874339) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318524493969) (lf 186922681532436) (lf 208915598770268)) (node (node (lf 100615985488019) (lf 15033172035) (lf 100615985488019) (lf 100615985488019)) (lf 12819341499) (lf 69825498701915) (lf 3195179)) (node (node (lf 253969) (lf 131956831289446) (lf 253969) (lf 253969)) (lf 125907571875973) (lf 66527500755017) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 116558702215196) (lf 22541666164741) (lf 22541666164741)) (lf 1417379) (lf 14027448463) (lf 62129722695761)) (node (node (lf 29138736029715) (lf 13087604776) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 122060220809414) (lf 1720444884026638398)) (node (node (lf 84122707067016) (lf 1597566) (lf 84122707067016) (lf 84122707067016)) (lf 8389107741) (lf 1008928926708908190) (lf 3350935)) (node (node (lf 1351843) (lf 16644030584) (lf 1351843) (lf 1351843)) (lf 127007486189767) (lf 128108608659625) (lf 3539321)))) (node (node (node (node (lf 1335429) (lf 100065222246416) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 110514274869385) (lf 9150666052578913616040)) (node (node (lf 110511187435657) (lf 123155906297886) (lf 110511187435657) (lf 110511187435657)) (lf 15906218125) (lf 132506252353743) (lf 1859795)) (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 53332555767885) (lf 3416479)) (node (node (lf 103914386186381) (lf 138552693194836) (lf 103914386186381) (lf 103914386186381)) (lf 8523341855) (lf 1603338648727093284) (lf 3260747))) (node (node (node (lf 10000375941) (lf 10200834072) (lf 10000375941) (lf 10000375941)) (lf 100617059360903) (lf 1679555) (lf 132507057823917)) (node (node (lf 87420906365063) (lf 1335363) (lf 87420906365063) (lf 87420906365063)) (lf 16040583343) (lf 8855446076609906933904) (lf 141303956185273)) (node (node (lf 47832447000599) (lf 12214689846) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 139103322218701) (lf 3227941)) (node (node (lf 855771350710796430) (lf 136354475212896) (lf 855771350710796430) (lf 855771350710796430)) (lf 1613893) (lf 131407143297191) (lf 3408225))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 101716705222823) (lf 15906611405) (lf 69826572574799)) (node (node (lf 936845489248239752) (lf 1925283) (lf 936845489248239752) (lf 936845489248239752)) (lf 132503030833321) (lf 117112149942421) (lf 141304224768237)) (node (node (lf 118208171532423) (lf 15435874371) (lf 118208171532423) (lf 118208171532423)) (lf 16845889723) (lf 69825498701903) (lf 3326251)) (node (node (lf 237593) (lf 16107044971) (lf 237593) (lf 237593)) (lf 125908377182341) (lf 62129454227529) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 126454307012636) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 16040845519) (lf 13577312605488242360368)) (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 169328817643540) (lf 999917328870719638) (lf 141303956250849)) (node (node (lf 101165338624136) (lf 125357748158536) (lf 101165338624136) (lf 101165338624136)) (lf 139100906021021) (lf 1585320401457348688) (lf 3473729)) (node (lf 1351717) (lf 127007083520135) (lf 136904835915977) (lf 3391869)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 128106595131529) (lf 1958123)) (node (node (lf 7379454317793297612932) (lf 15771877406) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4228243495) (lf 132505178579145) (lf 1040505)) (node (node (lf 117110136316053) (lf 131953475846196) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091751) (lf 68725718556749) (lf 3547567)) (node (node (lf 121508719730829) (lf 126458199326806) (lf 121508719730829) (lf 121508719730829)) (lf 105015844192430) (lf 128108474179749) (lf 3178833))) (node (node (node (lf 13221666949) (lf 100065759117336) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 1794243) (lf 139104127590605)) (node (node (lf 96217938911367) (lf 14227767331) (lf 96217938911367) (lf 96217938911367)) (lf 3288719401) (lf 14698602707) (lf 16712007864)) (node (node (lf 100615582834835) (lf 138550679928886) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280873) (lf 121510330736797) (lf 3227943)) (node (node (lf 999903581552427150) (lf 15301697636) (lf 999903581552427150) (lf 999903581552427150)) (lf 46734143692805) (lf 1071984270166769830) (lf 3514795))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 1695823) (lf 132507191861423)) (node (node (lf 14161191059) (lf 16644333688) (lf 14161191059) (lf 14161191059)) (lf 1080961229026328744) (lf 117112082825364) (lf 141304224653533)) (node (node (lf 7895918115861830975622) (lf 1925315) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 123710025195735) (lf 3473717)) (node (node (lf 794653) (lf 16912449643) (lf 794653) (lf 794653)) (lf 8412670172895966150788) (lf 57731139051561) (lf 3539313))) (node (node (node (lf 92918464454791) (lf 136349911810076) (lf 92918464454791) (lf 92918464454791)) (lf 1053944579064430754) (lf 53331750412361) (lf 132507192107185)) (node (node (lf 46732801155093) (lf 15771959336) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 16846135515) (lf 141303889133792)) (node (node (lf 120407194837147) (lf 131954818023496) (lf 120407194837147) (lf 120407194837147)) (lf 139100905906333) (lf 1153045214564942032) (lf 3293509)) (node (lf 55528894308389) (lf 127008023044231) (lf 132506789388489) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 9664552976) (lf 1089541) (lf 1089541)) (lf 56628540153895) (lf 1044945627757707400) (lf 68727060930661)) (node (node (lf 95117487743109) (lf 10604232734) (lf 95117487743109) (lf 95117487743109)) (lf 11879702695) (lf 132505178579089) (lf 1040487)) (node (node (lf 117110136283269) (lf 12214362166) (lf 117110136283269) (lf 117110136283269)) (lf 100617327796375) (lf 139103322218715) (lf 3211543)) (node (node (lf 990895282651873420) (lf 136353804124246) (lf 990895282651873420) (lf 990895282651873420)) (lf 175926021685296) (lf 1062975421309026468) (lf 3424597))) (node (node (node (lf 1543577607) (lf 116558433779736) (lf 1543577607) (lf 1543577607)) (lf 10920688686960707141640) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 927837190414786694) (lf 15033172003) (lf 927837190414786694) (lf 927837190414786694)) (lf 3288670225) (lf 1744981) (lf 16846119099)) (node (node (lf 118208171548823) (lf 14227767363) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424628740264) (lf 8265136760400524181660) (lf 3424553)) (node (node (lf 6509813789) (lf 138553766936676) (lf 6509813789) (lf 6509813789)) (lf 125907840344261) (lf 66527500755045) (lf 3506533))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 100949364644900102929432590) (lf 1080995317913600174)) (node (node (lf 12013756563) (lf 1335422) (lf 12013756563) (lf 12013756563)) (lf 12148170899) (lf 1540282755446259734) (lf 1153060609606910140)) (node (node (lf 101715094462613) (lf 16644595832) (lf 101715094462613) (lf 101715094462613)) (lf 4094074925) (lf 123710025097375) (lf 3522871)) (node (node (lf 794641) (lf 136355548954736) (lf 794641) (lf 794641)) (lf 47833655336967) (lf 66527500509225) (lf 3424633))) (node (node (node (lf 110512261111943) (lf 10940039198) (lf 110512261111943) (lf 110512261111943)) (lf 11879686309) (lf 62128917192777) (lf 9445818464107210014896)) (node (node (lf 83418980840616371454885892) (lf 11275321384) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103916265447573) (lf 14967070875) (lf 3195139)) (node (node (lf 981871590655615122) (lf 117661971955796) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429847708) (lf 140752589668560) (lf 3408201)) (node (lf 88255274414894044026257412) (lf 1646665) (lf 128108474212521) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10939924496) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499013) (lf 12101532530700077006856) (lf 9150666052579048063144)) (node (node (lf 110511187370117) (lf 109961766567966) (lf 110511187370117) (lf 110511187370117)) (lf 11611185293) (lf 123709085573321) (lf 2056419)) (node (node (lf 117108525670547) (lf 116560312827956) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 53332555817045) (lf 3318163)) (node (node (lf 51129237069845) (lf 15772319828) (lf 51129237069845) (lf 51129237069845)) (lf 4228309023) (lf 59930162274341) (lf 3162443))) (node (node (node (lf 10000343173) (lf 9664708624) (lf 10000343173) (lf 10000343173)) (lf 100616656707719) (lf 745551) (lf 110016824868412175078228012)) (node (node (lf 112710479093893) (lf 12214255651) (lf 112710479093893) (lf 112710479093893)) (lf 11745419407) (lf 8855446076609906966728) (lf 712759)) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 123709890928845) (lf 3473689)) (node (node (lf 105014032031887) (lf 15033262176) (lf 105014032031887) (lf 105014032031887)) (lf 1630403) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 4764917767) (lf 10201423896) (lf 4764917767) (lf 4764917767)) (lf 101716168335525) (lf 14832738501) (lf 69826572574823)) (node (node (lf 7674638247921714299016) (lf 15436374118) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030849705) (lf 1531274456545656852) (lf 208915598770236)) (node (node (lf 118208171532435) (lf 15033983072) (lf 118208171532435) (lf 118208171532435)) (lf 12685107355) (lf 53332690034719) (lf 3244331)) (node (node (lf 6509813777) (lf 136354877866086) (lf 6509813777) (lf 6509813777)) (lf 125908377247941) (lf 66527500754985) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 117658213859356) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 1482805) (lf 122060220809366) (lf 141304224751857)) (node (node (lf 101165338640532) (lf 116561655005256) (lf 101165338640532) (lf 101165338640532)) (lf 68723570810909) (lf 1008928926440472734) (lf 3375425)) (node (node (lf 1368227) (lf 16912466044) (lf 1368227) (lf 1368227)) (lf 113812943986823) (lf 136905372803303) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 6641602578041397330052) (lf 114912455614601) (lf 893035)) (node (node (lf 110512261177481) (lf 125354929586206) (lf 110512261177481) (lf 110512261177481)) (lf 8707709976289488437388) (lf 123709085573265) (lf 1859763)) (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 1396149973036613654) (lf 68725987057749) (lf 3449251)) (node (node (lf 103914386137229) (lf 14228111444) (lf 103914386137229) (lf 103914386137229)) (lf 96114251522628260181950494) (lf 13134568226422339960868) (lf 3293515))) (node (node (node (lf 11074117765) (lf 10939990040) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 1794253) (lf 139104396091597)) (node (node (lf 96216999387271) (lf 1597603) (lf 96216999387271) (lf 96216999387271)) (lf 16040452239) (lf 14430150867) (lf 17181909224)) (node (node (lf 84023517438318590189256710) (lf 15772074038) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101717107875993) (lf 123709890863261) (lf 3309861)) (node (node (lf 999886538786652302) (lf 138553498501216) (lf 999886538786652302) (lf 999886538786652302)) (lf 46734412161093) (lf 1071984270166999238) (lf 3440993))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 101716168335497) (lf 14832738445) (lf 69826572574767)) (node (node (lf 10134659219) (lf 16107044899) (lf 10134659219) (lf 10134659219)) (lf 132503030833297) (lf 121510330671253) (lf 141304224768221)) (node (node (lf 118209782210711) (lf 15436636262) (lf 118209782210711) (lf 118209782210711)) (lf 12550824091) (lf 53332689936415) (lf 3457327)) (node (node (lf 6509797401) (lf 16108052592) (lf 6509797401) (lf 6509797401)) (lf 7822338331541218279556) (lf 62129454227497) (lf 3457393))) (node (node (node (lf 79791760533807327459983364) (lf 10469859356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 16040714383) (lf 13577312604388730732592)) (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 169328347742228) (lf 1794139) (lf 141304157634800)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996946589) (lf 141302345490653) (lf 3522881)) (node (lf 29140078370853) (lf 127008023109831) (lf 136904835915945) (lf 3416479)))) (node (node (node (node (lf 1335443) (lf 123154966773776) (lf 1335443) (lf 1335443)) (lf 30239724216359) (lf 1044949476249747652) (lf 1925347)) (node (node (lf 7379454317793767399558) (lf 131951999451166) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 7449468967) (lf 114912724066449) (lf 991335)) (node (node (lf 99516339626117) (lf 136351522422836) (lf 99516339626117) (lf 99516339626117)) (lf 105015777091735) (lf 68725718556701) (lf 3178761)) (node (node (lf 846763051944411276) (lf 14362173526) (lf 846763051944411276) (lf 846763051944411276)) (lf 105015844126878) (lf 1062977070778040516) (lf 3211601))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 139104127590573)) (node (node (lf 113810124955783) (lf 14228414548) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688745) (lf 14430134419) (lf 140754200363192)) (node (node (lf 118207768879251) (lf 12214845494) (lf 118207768879251) (lf 118207768879251)) (lf 136901614280857) (lf 139103053717661) (lf 3309863)) (node (node (lf 8191210140077751713934) (lf 15772450916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 55530236715013) (lf 1071983720075411622) (lf 3391845))) (node (node (node (lf 13355835527) (lf 10940022812) (lf 13355835527) (lf 13355835527)) (lf 128105521225897) (lf 5436465223) (lf 131407143362735)) (node (node (lf 10403111059) (lf 16912449571) (lf 10403111059) (lf 10403111059)) (lf 1080961229026328720) (lf 990909030104334484) (lf 141304224653501)) (node (node (lf 1253401) (lf 16107044931) (lf 1253401) (lf 1253401)) (lf 4094124085) (lf 123710025195679) (lf 3506485)) (node (node (lf 204817) (lf 16913358972) (lf 204817) (lf 204817)) (lf 1630279) (lf 66528037642313) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 138548935098396) (lf 110510650499207) (lf 110510650499207)) (lf 1417261) (lf 62127843434569) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 131952670539816) (lf 29139004465157) (lf 29139004465157)) (lf 103915996995749) (lf 14832853147) (lf 1157563659344281824)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 851282596235411612) (lf 123709958095056) (lf 3342661)) (node (lf 55528088969221) (lf 7896134315035445444742) (lf 132506789388457) (lf 3539325)))) (node (node (node (node (lf 2483101701) (lf 15771762704) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 1044949476249747592) (lf 68727060930637)) (node (node (lf 112709673787525) (lf 11274616867) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 132506252353737) (lf 1040471)) (node (node (lf 6641530511650192507012) (lf 13087719478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530086) (lf 123709890977949) (lf 3277079)) (node (node (lf 990895282651824268) (lf 138552827412566) (lf 990895282651824268) (lf 990895282651824268)) (lf 1597507) (lf 1062977070777794724) (lf 3473749))) (node (node (node (lf 2617319431) (lf 117657945423896) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929636) (lf 14027432133) (lf 8855504637150434525356)) (node (node (lf 927837191354310790) (lf 15033720928) (lf 927837191354310790) (lf 927837191354310790)) (lf 7583703081) (lf 51132995510293) (lf 1135045110511911098)) (node (node (lf 100615582834823) (lf 14228676692) (lf 100615582834823) (lf 100615582834823)) (lf 1116994424628641944) (lf 9298167940976811278492) (lf 3457321)) (node (node (lf 2080579601) (lf 15301853284) (lf 2080579601) (lf 2080579601)) (lf 112713432342661) (lf 57731273498665) (lf 3539301))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560118009301034123400) (lf 14027448519) (lf 1076488969238724782)) (node (node (lf 14161240211) (lf 98967321215016) (lf 14161240211) (lf 14161240211)) (lf 12550856883) (lf 122609976631495) (lf 1153060609606779068)) (node (node (lf 101715094462601) (lf 16912449603) (lf 101715094462601) (lf 101715094462601)) (lf 4094074909) (lf 122610245099679) (lf 3359035)) (node (node (lf 1335331) (lf 138554572243056) (lf 1335331) (lf 1335331)) (lf 56629748359175) (lf 132506789404901) (lf 3449251))) (node (node (node (lf 84122371432581) (lf 92369580261406) (lf 84122371432581) (lf 84122371432581)) (lf 12685025453) (lf 53331750363153) (lf 8892402629997261095088)) (node (node (lf 86321931657363) (lf 100067638165556) (lf 86321931657363) (lf 86321931657363)) (lf 101716973625493) (lf 14698569883) (lf 3227907)) (node (node (lf 981886983952629915) (lf 123159530176596) (lf 981886983952629915) (lf 981886983952629915)) (lf 1135011022027194524) (lf 140752589652176) (lf 3424585)) (node (lf 125905692598437) (lf 12101532530700077023300) (lf 136905372803273) (lf 83572547584016))))) (node (node (node (node (node (lf 1106053) (lf 92368640737296) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 114912455614661) (lf 8855486620552901755048)) (node (node (lf 110512261111941) (lf 116558836432926) (lf 110512261111941) (lf 110512261111941)) (lf 15906218149) (lf 132505178595529) (lf 2056403)) (node (node (lf 117110136283283) (lf 117659824472116) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 68725718605909) (lf 3326211)) (node (node (lf 86322065875085) (lf 131955623329876) (lf 86322065875085) (lf 86322065875085)) (lf 8523341879) (lf 1603340847951945796) (lf 3195211))) (node (node (node (lf 11074084997) (lf 85772107743256) (lf 11074084997) (lf 11074084997)) (lf 127005875314855) (lf 12175328519692063703106) (lf 139104396091621)) (node (node (lf 112711552966797) (lf 12215148598) (lf 112711552966797) (lf 112711552966797)) (lf 16040452263) (lf 8855378520966094717072) (lf 2039929)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 139103322218709) (lf 3522841)) (node (node (lf 105014031999119) (lf 15772418144) (lf 105014031999119) (lf 105014031999119)) (lf 1728707) (lf 128108608413863) (lf 3211615))) (node (node (node (lf 4765048839) (lf 15771828248) (lf 4765048839) (lf 4765048839)) (lf 92919941079177) (lf 15906480325) (lf 62129856897103)) (node (node (lf 936845489248256140) (lf 1925155) (lf 936845489248256140) (lf 936845489248256140)) (lf 132503030849681) (lf 1531274456545656852) (lf 208915598639164)) (node (node (lf 118209782145171) (lf 15301640259) (lf 118209782145171) (lf 118209782145171)) (lf 16845873339) (lf 53332690001999) (lf 3260715)) (node (node (lf 794655) (lf 138553901154406) (lf 794655) (lf 794655)) (lf 117111747289221) (lf 57731273269289) (lf 3375473))) (node (node (node (lf 40133852274697) (lf 123155772080156) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 29139004465171) (lf 116559507521576) (lf 29139004465171) (lf 29139004465171)) (lf 33538661720085) (lf 118211594469526) (lf 141304224751841)) (node (node (lf 828746454143238280) (lf 117661166649416) (lf 828746454143238280) (lf 828746454143238280)) (lf 103916399665309) (lf 1843297) (lf 3408193)) (node (lf 1466531) (lf 127008023060679) (lf 132506789404873) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 109960827043856) (lf 1204359) (lf 1204359)) (lf 8412490009117514285188) (lf 128106595147913) (lf 909419)) (node (node (lf 110512261243017) (lf 126454441230366) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 132505178595473) (lf 1728691)) (node (node (lf 99516071190661) (lf 12080472116) (lf 99516071190661) (lf 99516071190661)) (lf 101717107957927) (lf 53332555767837) (lf 3482023)) (node (node (lf 121506572181645) (lf 123159664394326) (lf 121506572181645) (lf 121506572181645)) (lf 105015911309471) (lf 130307766132933) (lf 3342667))) (node (node (node (lf 13221601413) (lf 92369177608216) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 1695939) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 13422362659) (lf 96217938927759) (lf 96217938927759)) (lf 8781505959783715618958) (lf 14698586323) (lf 140754200363192)) (node (node (lf 84023517546408279781031942) (lf 131953610063926) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 136901614297257) (lf 139103322218653) (lf 3326245)) (node (node (lf 999903581552459926) (lf 15033417824) (lf 999903581552459926) (lf 999903581552459926)) (lf 55530505183301) (lf 1071984270166999206) (lf 3473761))) (node (node (node (lf 13355786375) (lf 10201579544) (lf 13355786375) (lf 13355786375)) (lf 128104447402121) (lf 15906480269) (lf 132507192058063)) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (lf 132503030800529) (lf 120960574963908) (lf 139105067180253)) (node (node (lf 118209782145159) (lf 1925187) (lf 118209782145159) (lf 118209782145159)) (lf 16845856923) (lf 69825498701855) (lf 3391797)) (node (node (lf 237585) (lf 16643981419) (lf 237585) (lf 237585)) (lf 8412634141899923931268) (lf 66527500738633) (lf 3482023))) (node (node (node (lf 79791760605864921497911300) (lf 15771861020) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532067) (lf 8781650092566125265038) (lf 141303419363565)) (node (node (lf 29138736029701) (lf 126455112319016) (lf 29138736029701) (lf 29138736029701)) (lf 1387141674136010772) (lf 6376104027) (lf 141304157634784)) (node (node (lf 87421711769747) (lf 13422649416) (lf 87421711769747) (lf 87421711769747)) (lf 139100905971885) (lf 141302345490641) (lf 3547567)) (node (lf 55528357437477) (lf 118211393151111) (lf 128108608430249) (lf 3441021)))) (node (node (node (node (lf 1597587) (lf 125353990062096) (lf 1597587) (lf 1597587)) (lf 56628003282983) (lf 936859236700815496) (lf 2056427)) (node (node (lf 7379454317793767399556) (lf 136350046027806) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 7449600047) (lf 132506252353741) (lf 991319)) (node (node (lf 117108525670533) (lf 138550545711156) (lf 117108525670533) (lf 117108525670533)) (lf 101717107859607) (lf 105181121531399715726917660) (lf 3293449)) (node (node (lf 990878240020267148) (lf 15772336214) (lf 990878240020267148) (lf 990878240020267148)) (lf 516145) (lf 1062977070778040484) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 13087473688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1384489) (lf 5436448837) (lf 130307497500845)) (node (node (lf 113811198828687) (lf 14362001443) (lf 113811198828687) (lf 113811198828687)) (lf 3288703017) (lf 14698569875) (lf 16980599003)) (node (node (lf 87421443301511) (lf 13422362691) (lf 87421443301511) (lf 87421443301511)) (lf 136901614182553) (lf 139103053652125) (lf 3375401)) (node (node (lf 2080612377) (lf 131956697071716) (lf 2080612377) (lf 2080612377)) (lf 97926681115943859833552900) (lf 1908841) (lf 3424613))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (lf 6789194545579406164104) (lf 6376005711) (lf 1080995317913796814)) (node (node (lf 12013723795) (lf 16912769148) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 1261021641035644936) (lf 16107724912) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 8389107771) (lf 123710025162959) (lf 3522869)) (node (node (lf 6509764625) (lf 1032299) (lf 6509764625) (lf 6509764625)) (lf 47834058006599) (lf 66528037642281) (lf 3375481))) (node (node (node (lf 92919001325703) (lf 10470015004) (lf 92919001325703) (lf 92919001325703)) (lf 4094009381) (lf 53331750395977) (lf 141303419347153)) (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 14967070931) (lf 3162371)) (node (node (lf 120407060603027) (lf 138551887888456) (lf 120407060603027) (lf 120407060603027)) (lf 1135011022429913260) (lf 140752589668572) (lf 3211591)) (node (lf 55528894275589) (lf 8486430125394151096454) (lf 136904835899593) (lf 3359103)))) (node (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (lf 88859811120685952352403462) (lf 1044949476249731208) (lf 68727060930605)) (node (node (lf 95118293082253) (lf 11275624488) (lf 95118293082253) (lf 95118293082253)) (lf 11879702671) (lf 123709085524113) (lf 1040439)) (node (node (lf 7822122132367603810436) (lf 109963377180726) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855785096552530070) (lf 139103053766869) (lf 3293463)) (node (node (lf 1302559) (lf 14362329174) (lf 1302559) (lf 1302559)) (lf 565315) (lf 1892455) (lf 3490133))) (node (node (node (lf 4764803079) (lf 123155503644696) (lf 4764803079) (lf 4764803079)) (lf 10920940888539839889416) (lf 14832771277) (lf 9298240007368015970476)) (node (node (lf 1187857) (lf 15301640227) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 186923151433796) (lf 2072701)) (node (node (lf 118207768879239) (lf 14362001475) (lf 118207768879239) (lf 118207768879239)) (lf 1116994424494424216) (lf 1826911) (lf 3506473)) (node (node (lf 253977) (lf 15435915366) (lf 253977) (lf 253977)) (lf 125908377215173) (lf 62129454243913) (lf 3408231))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 10994736881380318609442) (lf 14966989007) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 100066832859176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12282388627) (lf 118211661586583) (lf 1139548160517701820)) (node (node (lf 101715094446217) (lf 16913031292) (lf 101715094446217) (lf 101715094446217)) (lf 8389107765) (lf 122609976598687) (lf 3522875)) (node (node (lf 303139) (lf 16107159664) (lf 303139) (lf 303139)) (lf 98531217821735768159698950) (lf 136904835916005) (lf 3473785))) (node (node (node (lf 92918464454789) (lf 98966650126366) (lf 92918464454789) (lf 92918464454789)) (lf 11879686285) (lf 62127843385361) (lf 9445818464107209818288)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 103915996881045) (lf 16846119067) (lf 3252619)) (node (node (lf 981886983818403986) (lf 125358553464916) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564735) (lf 15504023779) (lf 3457353)) (node (lf 99517145063557) (lf 12101424440460528091144) (lf 136905372803241) (lf 85771570872336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x454102836d0611 0x279e16b831e840b 0x27a614182850329 0x27ae38687ef0d85) (w 0x172c2c689ed8f6e 0x624f7c61b0762 0x1ed24f8c079010a 0x3cc17549f38fda)) (q (w 0x27de3fc875893eb 0x1eac4fcc7ed0fd5 0x16ba4fec6c313f7 0xcc1e749ff8d1a) (w 0x1b6426784d10c4e 0x602500c4af0d6e 0x280e0cb819d068a 0x28162ad85550869))) (q (q (w 0x134401981050031 0x1a1c2684a07899e 0xe4a505c6d91413 0x1fda506c2e105be) (w 0x40c0ca4a0f8ff2 0x4dc00c4a1182de 0xf842744a138262 0xf042694a158aae)) (q (w 0x1f2250cc11b142f 0x3ac1754a1b93f2 0x134250fc35d143b 0x1fb43b34a218226) (w 0x28963ee87509447 0x1e62513c6030d69 0x28ae3d58a298fda 0x1652516c6270b29)))) (q (q (q (w 0x89c2d84a2f8bf6 0x1ec63d987b09463 0xbb2519ca230e9d 0x139a51ac70b0e9e) (w 0x1f743cd4a3787ce 0x28ee2ac84e49473 0x13a251ec3b9099d 0x1ae41a84a3f87d2)) (q (w 0x290e2fe86b49483 0x135a096c71b0259 0x186436f471b8772 0x291e3fc87c6948b) (w 0x292647e81131241 0x1b82525c6030d65 0x1c1438f4a4d8c4e 0x2464089898c8e0b))) (q (q (w 0x1d243d4878c8e3f 0xc82527c25f084e 0xb6c1814a51844a 0x2956083801894a7) (w 0x1d2a52bc3e90031 0x13423a5c25f0e12 0xdc436e4a59895a 0x297634e89e294b7)) (q (w 0x10d252fc53509a1 0x1072530c5210a66 0x9ca531c41b087a 0x1fb43a74a6584f6) (w 0x234c4ad801894cf 0x29a631686e092b7 0x1ecc3aa4a6b8a6e 0x29b626182ed0f3e))))) (q (q (q (q (w 0x130a537c3710605 0x1e7a538c70b0f32 0xe9452b4a738f66 0x29d630c86e094af) (w 0x29de3b487dd0fb5 0xc8253cc55909d1 0x1adc2804a7b8d1e 0x29fe295857294fb)) (q (w 0x97a540c5230869 0x291c3fb47498e92 0x291e2978a5a8fef 0x10d2541c4470cf1) (w 0x1402542c4f1088a 0x620bbc4b702ee 0x62543c13f026a 0x4d4441c87b1106))) (q (q (w 0x2222544c13b027e 0x2a2445c89411426 0x79c19088a69513 0xb5c5374a8b83ca) (w 0x4f4099801894df 0x1fba546c963126a 0x2a3e1758a25944a 0x14441b28a918d8e)) (q (w 0x29845034a9381d6 0x2a563ee87ee94c3 0xbc454bca250d8d 0x295608d8a549533) (w 0xc1a54dc5110d8d 0x10fc1bd841f004e 0x641dc84d70a62 0x1a3c25784b1086a)))) (q (q (q (w 0x2a7e2798690953b 0xee400c843505b6 0x2a7426984d10782 0x45c26b4a9d94aa) (w 0x10d400c85330772 0x2a8653084af0962 0x10d4551c5330e35 0x10fc26b4aa5895e)) (q (w 0x10d44f883b9083e 0x1bc24f8c4af0962 0x10d428f86410cfa 0x13441dc83bf080e) (w 0x27c61d289f109a6 0x2a9e08881010031 0xbaa4f8c3a513e2 0x22c0b14aa99466))) (q (q (w 0x2ab634f899e9557 0xd7c54bca9705d1 0x2ac602f816a955f 0x29841e384f30a79) (w 0xb8c34884d309a2 0x2a1e0ad8135150e 0x2a9c2698a8509a1 0x9ac27c86bc950b)) (q (w 0x2a142724aa784da 0xcac4194a85895a 0xcd447e4ab39062 0x2482559cab30662) (w 0x1a4255ac83b0662 0x4d426882e30d9a 0x1b362568a8502b6 0x20cc542c69f109d)))))) (q (q (q (q (q (w 0x288c3f54ab7844e 0x1d3c3f687389447 0x1734174823d1573 0xba255dc1f3057a) (w 0x4240b54abd944a 0x1cec3ee8768957f 0x2b0e27d85609583 0x2b160d981ab08ca)) (q (w 0x16c0f283e313e1 0x16624f8c5ab0b4e 0x1aec3484ac7877e 0x298408c8aa49593) (w 0x8cc130826b153a 0xd942888a96953b 0xccc1958a9c952f 0x213a54ec6b303ca))) (q (q (w 0x1a944194aa58d3a 0x2b36552883c9597 0x3845474acf87ce 0x20a2568c4d10d8e) (w 0xd3c0da8ad3838e 0x2b2c18b83130d7a 0xfb42328535107a 0x2984503843108d2)) (q (w 0x16c0f283a50d0e 0x209c2d386b3108e 0x12b456641b583a6 0x281e19c830f0d22) (w 0xe941fa84ad14c1 0x281a530c05b03ca 0x169c35985a9046e 0x89c56541b5836a)))) (q (q (q (w 0xfb441e81b5105e 0x211c0e9882714c2 0x2a1455941b5959e 0x169c35981b505ca) (w 0x281e0d98ad2836b 0x1ff2542c7dd0ef9 0x1f5437e4acb80d2 0x2102566c0050e8a)) (q (w 0xa1c31f4ad58b2a 0x9ca56bc5950b32 0x1a7c4194ad986de 0x2b763ee873a95b7) (w 0xda456c4adf8f96 0x2b8634e883c95b3 0x1b1a4fec9fd0ad5 0x1b1a3f5c70b0fd6))) (q (q (w 0xf2c56b49fb93f6 0x2b961af82e895c7 0x2b52573c2d70609 0x2b561d583b10c32) (w 0x2ba63cc87ed0ef5 0x281a575ca2b097d 0x213c56d83190636 0x10d425986b70d22)) (q (w 0x20f41d2884707da 0x140218dc5a9154a 0x19b2503c1730a46 0x176415e83fd15aa) (w 0x18cc2ca4ad5905e 0xeac1d8884115db 0x2bc6319859695df 0x1ff441380a10185))))) (q (q (q (q (w 0x9040ed81d300be 0xff43c087110e7e 0x2adc41785d9057a 0x84c1ea831b15de) (w 0x6d441d85a90b4e 0xc6e372884908f6 0x9cc579c22d15b5 0x209c0ce836b06e6)) (q (w 0x130c25f80e10a1e 0xff43bd870b0f32 0x2bbc2ca88410b96 0x10f421f84410886) (w 0x159c1ea831b094a 0x211c2d485a703ca 0xfb41fd81b51076 0x11ec4278aa5107a))) (q (q (w 0x9ca18dc6e51092 0x6741b5c36b06e6 0x12fc070850f104e 0x1dec38587990986) (w 0x165442085cb07fa 0x10fc220844315de 0x211c2b384a5087a 0x2bd6424847b07f6)) (q (w 0x1142540c5371501 0x9cc00c86390066 0x5cc0b880cf086a 0x2a041b5819d0336) (w 0x6435b817695ef 0x2bdc0508099086a 0x2bd40e988271502 0xc6c15280bb017a)))) (q (q (q (w 0x16c0f283d5074a 0x20ec42385a90b4e 0x2a9441e83ed036a 0x7cc2c5431b8dca) (w 0xb243da882f15eb 0x1dec14688310e16 0x641fe8031022a 0x1ae406785cb04e6)) (q (w 0x1b7c0ce819b1082 0x11042218aef0b2a 0xf5425584a5087a 0xe94540884907f6) (w 0xe4a146c84706d6 0x12ae0d981ad0692 0x37a383c7090e0d 0x159c378470985b6))) (q (q (w 0x1c2c3cc84be8f6b 0x9ca577c77b1503 0xc14181838f0506 0x6257cc2d713ce) (w 0xb5c18181150206 0xd8c4188ab3104e 0x2bee185835306be 0x1aec57ec2dd0d21)) (q (w 0x18ac21a82730966 0xec442085950c52 0x1e6c25f88470756 0x2bec36387ef0e1a) (w 0x7941d2823315ff 0xfb42d485a700b6 0x6d441d850d107a 0xc6c4268aa5156e))))))) (q (q (q (q (q (q (w 0xc6c3da884f15e6 0x1ed60818a528637 0x1734529c1f30479 0x2c0627e869095e7) (w 0x29ba581c2dd04e5 0x2b3c41c4b05822a 0x2bfa18dc31b159f 0x20e434f8833045a)) (q (w 0x143434e883d07ce 0xe94372884f109a 0x16a42d3805b03ca 0xc6c23281b51076) (w 0xf5455b8ad495ff 0x6d441d85a90b4e 0x1f343d6870d0efa 0x11ec2b587af0e1e))) (q (q (w 0xc6c29f8aff1092 0x1a7c559470f959e 0x2841468af68f5b 0x76c21a85630ffa) (w 0x8b418786910d6e 0x1acc23d869f1066 0xe941f384dd1072 0x1194423805b03ca)) (q (w 0x143c4138aff1092 0x1c3c286884d109e 0x159c2d385a90636 0x213c57081b51076) (w 0xa3635b8690836b 0x6d418dc5a70d59 0x1c343cd84be836b 0x162a386c6c70fde)))) (q (q (q (w 0x27d2387c1f30ba6 0x1c443aa87af86be 0x3cc28684c10f3e 0x2b3e1af82ea956f) (w 0x13043cf87110eaa 0xa0433c479f81e6 0x1a9449046818d02 0x19e4340864095ab)) (q (w 0xa6c12582328d03 0x2bde34f89228497 0x1cfc57fc2bd0481 0x11ec20187810e22) (w 0x1ecc3c047118bb2 0x24d2584c73f160f 0x2c3634e8b0b8d4a 0x12fa393c7130e4d))) (q (q (w 0x1a7c47e4b0f8762 0x2c4e07688589623 0x23f458ac69f1231 0x2c6651c87ee962f) (w 0x29cc2604b1b898e 0x2c7e3638b1d8fe6 0x1bf637f86fd0009 0x100237fc35f1521)) (q (w 0x5c40d74b218ba6 0x2c9634e89069647 0x2c9e4b5861b12e5 0x24d4594c6a5133d) (w 0x2b262598ac89657 0x2c82596c0350419 0xec44854b2180d6 0xec448f4b2f9206))))) (q (q (q (q (w 0x7640da4b31924e 0x8b4581831e836b 0x169c3594b3383ca 0x2cde16b8300966b) (w 0x1d0259cc2d71221 0x1c4c3ad47418e26 0x2cee11182728eb7 0x100a59ec5d90801)) (q (w 0x1ac59fc47b0bb2 0x2d0e07982ec9683 0x97a5a2c7130ead 0x81c59b4acd959a) (w 0x2d2619586b2968f 0x13025a5c32b15cd 0xff23ccc70b0f32 0x1d1412f4b4d88f6))) (q (q (w 0x1e6e4f5879a8e8b 0x26da4f5cb1d0d85 0x1e242134b1d8ba6 0xdb41b382728f13) (w 0x1f363e787cc969f 0x2d461d885cb07f9 0x2d4e4f286e513bd 0x130a5aac689060d)) (q (w 0x27cc3bd4b578762 0x2d6e15e8af296b3 0x1f4a5aec9f30e71 0x1c4e3b6866d0e26) (w 0x24a5afc0310605 0xa0c1814b61804e 0x2d9634f892696c7 0x1dfa5b3c6e50d59)))) (q (q (q (w 0x3cc589477f8f9e 0x36e06d82e29627 0x6725b4c69f1259 0xcac59b4b6b8132) (w 0x1ac033880696db 0x2dc619589e696df 0x1ce25b9c6350b2d 0x2dde0f98b75946a)) (q (w 0x12fa5bcc3ab0985 0x1bdc0024b7b8a16 0x1a7c49946f78df2 0x2df634e89e48df3) (w 0x1f3c39e4b7f933a 0x2d0e0ef8b428e7b 0x10d2556caad1245 0x1f743914b8182e6))) (q (q (w 0x2e0e34e89188e47 0x1a7449a4b85920e 0x92a5c4c923170f 0x1a744ef424b83ca) (w 0x248a5c6c9991717 0x1a744cb4b8f8d3a 0x2e4e34e88fa9723 0x26325cac69d1319)) (q (w 0x1a744bd4b978d3e 0x2e6e25684e49733 0xbaa5cec69f171d 0x2a72385c70b0e9e) (w 0x169c02d83a507c6 0x2e4c4744a9d8b52 0x2e8634f88fa973f 0xf2c2cc4ba391be)))))) (q (q (q (q (q (w 0x2e9e37886ac974b 0x12c418380350031 0x295426884d70d1e 0xa241a3837a94ab) (w 0x2eae1af86c49753 0x2eb60f985d3047d 0xfd25d7c69d1339 0x16c0f283a51542)) (q (w 0x2ec60b781989543 0x29825d9c09f018d 0x2ca2530caa107ce 0x1a944ce4aa187da) (w 0x2ede16680c6976b 0x15825dcc3cb09ad 0xba25ddc46509f2 0x1a744744bbd83d6))) (q (q (w 0x2f060358bac977f 0x2f0e25882df0d21 0x37a5e2c69d12f1 0x2f260828bc782de) (w 0x2f2e30d83630d91 0x27625e6c75505d5 0xcd458a4bcf8d3a 0x169c3598bd19566)) (q (w 0x12925e9c1b502aa 0x2f5606080c90142 0x2cd25e8c15517a1 0x1a4259ac1b50662) (w 0x1a744c84bd78972 0x2d6a5edc9bd17b3 0x25ea5eecb511612 0xcc43594bdf972a)))) (q (q (q (w 0x2f7623d8bdc97c3 0x2f8e34f891f125e 0x18cc5788b2d0b29 0x8341e6859897cb) (w 0x1adc34882e30012 0x10d25f3cbe5086a 0x2f965f28be70966 0x2d4c4bc8bdd1379)) (q (w 0x2f745f18b6497bb 0x2f9437283d50426 0x9ac13686ad0d9a 0xcdc02d823304c2) (w 0x7941d282e50d66 0x1d643fc873697bb 0x2f745cb8ab48e6f 0x9b435686cd02aa))) (q (q (w 0xcdc02d823304d6 0x7941d282e50d66 0xfb435983371746 0x2f4c0da85a90b4e) (w 0x2cd45ce46cd966a 0x2cd459547598d9a 0x2ab2366c6cd0eb2 0x6623accb3507ce)) (q (w 0x1a743ac4aad82e6 0x2cd436683e71656 0x1d6637c89e48d9b 0x1a42366cb350d9a) (w 0x592595c17f01ba 0x3dc5484b9781c2 0x186c3614b9d86ca 0xa9415181b29747))))) (q (q (q (q (w 0x79435983370466 0x1a7c4404bdd80b6 0x1a4406d81aa97c7 0x2f8c5ee84dd154e) (w 0x8cc13582a50546 0x16c0f286b3066e 0x2cd457b82e50d7e 0x6d42d485a70d3a)) (q (w 0x1af45954b358d9a 0x2cac27f8b009657 0x2cae19b86b29603 0x1a7c55a4bdd8466) (w 0x135c28186c2956b 0x284c3fc83cb0fd2 0x152426d8be30f46 0x4941d283d503ca))) (q (q (w 0x19f430c864115ee 0xe941fa842908ba 0x56c02d824b0d7e 0xfb42568a8689b7) (w 0x98413589f109b6 0xcdc12582330de2 0xe940f286b30662 0x16ac2d485a700b6)) (q (w 0x1b3435f81b50ace 0x2f5a26dcb3505ca 0xb8c58081730d7a 0x2f8c09d81310362) (w 0x8cc13582a50546 0x1afc0f28331066e 0xd34348464185ca 0x1904359434f869e)))) (q (q (q (w 0x169c02d83a509b6 0x2cd436681b50b52 0xcdc135823289b7 0x4c434886b305c6) (w 0x15842b284f70272 0x79427084651776 0x4e45ee44e180b6 0x138426d826d1126)) (q (w 0x169c02d81e5166a 0xb940da85670b52 0x13861988b6889b7 0x1a4226dc1c709b5) (w 0x6cc06d84dd154e 0x1376135813b0356 0xb942d481e51652 0x226c15182a5126a))) (q (q (w 0xcc419b8233038e 0x1afc0da805b03ca 0x169c35984db0d9a 0xd161a28376836b) (w 0x2aea26dc2a50175 0xcd4359456186be 0x19060aa87ac8acb 0x1e8e35986cd9232)) (q (w 0xdea0dac1b517a5 0x9941be47ad8506 0x6d4356437986f2 0x1a9449341b58b4e) (w 0x1b123f4c99106fb 0x3cc1af89f1951e 0xf9c5944a138c36 0x2aee19586ae950f)))))))) (q (q (q (q (q (q (q (w 0x6cc0d784691701 0x15d2502c3a5140a 0x12641fa8af78ab2 0xc5c50284290a5a) (w 0x21dc41286b30672 0x6fc0e581d51136 0x1f743b4839b06fe 0x1ac2ec82410e76)) (q (w 0x276402d83a512f2 0xaf40aa835f05ca 0x84c4ef89e511f6 0x9c31b820c9603) (w 0xeec20f85950b32 0x13cc2ba4b358922 0x6425b869109f2 0x2b5c21a84070786))) (q (q (w 0x1acc19c830f166a 0x15844de8b0107c6 0xe940f2821311f6 0x27642d485a700b6) (w 0x279417286eb13be 0xc6c0da89af0dce 0x165c4de4b0182aa 0x29825c0c6190c36)) (q (w 0x3ac4c688771542 0xd7c4ec82eb13ea 0x6d44d786e713ca 0x2c0411389350636) (w 0x1f743f786c494c3 0x2e0453087511543 0x16a42d386b3048a 0x27941af86eb13be)))) (q (q (q (w 0xc6c0da89af0dce 0x137444d4a619602 0x137649a839b070a 0x2c062cc84470b2d) (w 0x1fb43a782e903d6 0x2cd41fa84dd0ece 0xd7c17283a50852 0xaf419886e713ca)) (q (w 0x277c359833711f6 0x2cb42cb44dd8dd6 0x26f426e863f15ae 0x98415282a30ac2) (w 0xcc419b823311f6 0x16c0f282130d66 0x277c37389e513b2 0x298442782e50dd6))) (q (q (w 0x6d44d785a90b4e 0x2c2420044dd8636 0x158603583b10482 0xf542b08a8712f1) (w 0x904550873a8ac3 0x84c54e897900d6 0xaf42b2884f13b2 0x173437389e50c36)) (q (w 0x6d44d786eb13be 0x1acc19988fb0636 0x1cee26e89190b4e 0x84c39d85611319) (w 0xcac49a8565109e 0x1bac4ef85cd057a 0x23ec18d81b5135e 0x24642d386b30666))))) (q (q (q (q (w 0x14a452a473b89ba 0xd8c43b8561131a 0x84c2e6873b06a6 0x213c37389e5074a) (w 0x79419589350aca 0xccc47d82bd00b6 0x137448c85a70d66 0x6d44d786eb13be)) (q (w 0x14a443b45618636 0x1d3e22e85748e77 0x209406380a115ad 0x10040ea84710756) (w 0x1cfc3d987810806 0xaf44ec806b0482 0x72c43b478193be 0x25e42ec87810f67))) (q (q (w 0x26f44ef83d5150e 0x8cc47d82a50ac2 0xcac1258333126a 0x16c0f282130d66) (w 0xc6c37586e70b52 0x137448c8565109e 0xc6e2d381b5135e 0x134a26ec7410479)) (q (w 0x14545ce4561895a 0xec43cd84be8b53 0x186c36247818c36 0x1f743db85868f37) (w 0x1b2252ac7ef0fdb 0xc7a3a8c751152a 0xbb2530c3310272 0x1d5e3fa876f0eae)))) (q (q (q (w 0x3dc54ec515163d 0x2c7e15280bc9543 0x1764596c06b0481 0x2e06076885a966b) (w 0x3225cec5150981 0x1fdc3354bbb815e 0x106c24e86048fef 0x1bac3574605882e)) (q (w 0xb4a5ebc5e517a7 0x2f7614e839504ca 0x2f9613082650729 0x177c5f3c57f0b61) (w 0x24003815297d3 0x2ba6574840497d7 0x1b1454aca950f6d 0xd0c1bd4bed8b1a))) (q (q (w 0x2fc62ab84e297df 0x2d7e16b8b5f16d9 0x2fce259855309c5 0x51c5fac4b509cd) (w 0x1ac032880e97ef 0x2fe62fb86b280cb 0xc025fdc0ed1539 0x2ff613282d9041e)) (q (w 0x2ffe02c805b0641 0x196a600c1eb0611 0x2d642004c0388ce 0x301e142819c980b) (w 0x1aca604c57f0b5d 0x1f743e54c0b8bd6 0x303e1518234981b 0x30463478a7b063e)))))) (q (q (q (q (q (w 0x303a609c04d02d1 0x139c190831f17fe 0x9c1824c0f8282 0xbba60ac10f02d6) (w 0x306607b8c1786ca 0x306e29584910af9 0x130a3dbc7dd0f6d 0x15642bd47dd965e)) (q (w 0x307e0a08a8a983b 0x155c2bd4c0f981e 0x15f2611c48b1843 0x14742bb4c258a5a) (w 0x21455f4c278aa6 0x30ae1ea85b49853 0x2fb2616c2130c86 0x30625f6c3b10c36))) (q (q (w 0x169c1904c198ea6 0x30c60a08c2f89ce 0x592619c7cf0f71 0x1aca61ac169004a) (w 0xd0c3d64c378bbe 0xc223d6c3050606 0x30343be4c398216 0xabe05782ae8efb)) (q (w 0x30643e787b90e1d 0x30660f983b10f73 0x114261dc22d0639 0x5c41a84c3d8756) (w 0x940138308987f 0x310e048841c9883 0x25b2622c1710331 0x1b6a623c5db0b8a)))) (q (q (q (w 0xa745324c498c4e 0x312e02785b094cb 0x19b2626c11309a5 0x1012627c6c31436) (w 0x11042be4c5188fe 0x1c1e383800498a7 0x31562bf85dd0b61 0x101262bc2810b35)) (q (w 0x1341904c5980d2 0x3176118832098b7 0x317e4ef82bf1049 0x322630c0af0365) (w 0xd0c1ca4c638156 0x319e135837a98cb 0xc72634c20b0609 0xa8c1904c6b854e))) (q (q (w 0x100a636c2d713ce 0x11fc322866b0efa 0x279c6368c6498df 0x31c61f5841c98cb) (w 0x1f6a5b1cb630609 0xd4c60047db981a 0xaf415d881e9803 0x1db63b7876c981b)) (q (w 0xe4419182a50365 0x31d623f866c98e7 0x67263bc4a30195 0x9ec1694c79805a) (w 0x31b457c8c6498f7 0x107257cc2d70606 0x30263ec49d0bce 0xc7263fc04d00a6))))) (q (q (q (q (w 0x11fc3fe4c8180ae 0x307e1858c1e9907 0x1652642c52709a1 0x16b2643c6290776) (w 0xa42694c898afe 0x323609c81649917 0x2972647c58f0db1 0xfac63e4c918d2e)) (q (w 0x25dc1b188609927 0x176c2eb8972992b 0x3266342859a992f 0x326e4bb83b11375) (w 0x32760168285041d 0x136a58fc053163d 0x78c64e44db80a6 0xb8e0f382e2993b))) (q (q (w 0x197235ec6170d79 0x184c32b465d8c26 0xfe61d283f88caf 0xfda32cc6130cb1) (w 0xea42c043f7874a 0xfd61d283f48b03 0xf4a25cc3a70971 0xe8c1e643d38746)) (q (w 0xf3e1d183ce879b 0x8ca1e8c3a307a1 0x79411a423383ca 0x196e309865a846b) (w 0x18fa31ec6110c79 0x184431d463f8c22 0x83e0f1820e8c77 0x842106c1e30419)))) (q (q (q (w 0xd3406d421183c6 0xd363688ba881b7 0x300a532c1e314c9 0x1bac5214ba98c26) (w 0x189630686249807 0x87a311c60d0c45 0xe7c1db421f83c2 0xf7e1d083de876f)) (q (w 0x7ea0fcc1df03f1 0x236c54641fb83be 0x2d7e1958b5e951b 0x2ff264fc32f1495) (w 0x172c5f64bfd84de 0x28062198a0097db 0x31ba57dc83715f5 0xc2c6074c6f8b7e))) (q (q (w 0x1c0e3818004981f 0x1237dc6fb0009 0x1d0c12f40058e02 0x97e3a3825e8e03) (w 0xd0214cc74d0531 0x1d7c1a047438eba 0x1d1e3c284268683 0x109a3a6c787084d)) (q (w 0x1e34213475d8f16 0x109e3c784268ebf 0x1d0a22dc79108b5 0x1fe422d47438ff2) (w 0xa663e7829888b7 0x1cc21a0c76f0681 0x1f943a347318fca 0x1bee3f386fa8e8f))))))) (q (q (q (q (q (q (w 0x1d32380c7e70e01 0x1f54395474d8fce 0x1cce3ea87328e57 0x97a002c7c50009) (w 0x1f143ae425f8f8a 0x1c5e3d487168ebb 0x1c0a3b7c7a90ee5 0x1ea43af47038f52)) (q (w 0x1cbe3b1872e8ebf 0x6238cc7630e31 0x10bc00c476392a6 0xe9e1d38018885f) (w 0x621d1c3a30031 0x254400c47739152 0xe761ce80188f0b 0x621d2c3a50031))) (q (q (w 0x10ac00c43a98752 0x10ce21980188857 0x623c3c8e30031 0x24e400c478b9292) (w 0x1e3e49e80188f1b 0x623c8c95f0031 0x255c00c47a992c6 0x1f3e4a080188f8b)) (q (w 0x623eac91d0031 0x20dc00c47e5929a 0x1fe64a280188fcf 0x6241bc9010031) (w 0x217c00c480d901a 0x5e00b84348033 0x10d242fc8ad0869 0x4c21a400d801a)))) (q (q (q (w 0x10d6465885e8027 0x16023b1c8cb0ec5 0x79c06d458183d2 0x1dce0ee877281b7) (w 0xe723c2c8c90f09 0x7a41d4439d9156 0x1e1e44f87868753 0x1e323c5c8c10f15)) (q (w 0x22d43c7478d9162 0x1e4646b87908f1f 0x1f123d4c8db0f51 0x22e43e747c5919e) (w 0x1f5645387d48f9f 0x1f9a3f2c8c50fc9 0x22f43fc47e7905a 0x20de45188368ff3))) (q (q (w 0x62402c8051019 0x2ccc191401990aa 0x21562168a00901b 0xbb242fc82d15f5) (w 0x18642cd489f83e6 0x7cc2c648a98d92 0x232e0f982e8915b 0x21d2471c0791925)) (q (w 0x25aa480c35d06be 0x107a48ec5db0ba2 0x24e624e85f3077e 0xc145b18027041d) (w 0x250653388ca927b 0x34009801712b5 0x27cc2c4494593a2 0x12741e1841e9293))))) (q (q (q (q (w 0x4cc1d1494d8be6 0x4cc4ad4951827a 0x2af43624953827a 0x1b724abc1f30c36) (w 0x1a1c4afc63d0512 0x134426b8963888e 0xb52500c5271416 0x186c63a42d5853a)) (q (w 0x180420e4abd8582 0x19144864afb893a 0xec44bc4b339226 0xe1449a4c75937a) (w 0x173c4de4c938716 0xd8c42c4ca192f2 0x257c36c4ca386be 0x3296245857292bf))) (q (q (w 0x1e6a653c4b10745 0x1e1a654c7c913f2 0x20da655c13d0266 0x16ba656c13d0266) (w 0x14d43704caf844e 0xa7415480c09963 0x32d601883009967 0x6725fecbfd05b2)) (q (w 0x32e61848cb7993a 0x18f265dc47b0809 0x8745664cbd850e 0x1a4c4c64217842e) (w 0xb645fe8302843b 0x2b3609386fc85b3 0x1b7a5fec5370335 0xc1c31e8cbf8d12)))) (q (q (q (w 0x67464e809f0142 0x330e34384e69983 0x3316306860f0ccd 0x331e0f081df0479) (w 0x1adc2ae84b3140d 0x12d40a280de940f 0x40c0b782db1993 0x4bc002871c9997)) (q (w 0x1d7c3e18624800b 0x1c763ed86a88c4b 0xc1a3e1c0e10985 0x1a7c4f147db83d6) (w 0x333e05583a2999b 0xf3a668c27b041d 0x4642684cd3806a 0x1a4c43b4cd58a6a))) (q (q (w 0x3366349899e99af 0x28f266dc3e5082d 0x1df42024cdd8a62 0x157c2ae894499bf) (w 0x338e34d89c499c3 0x161612185850cd9 0x339603583b10809 0x276400680130f51)) (q (w 0x26404080ca99cf 0x318e03a8c6299d3 0x302675c5030981 0x22fa676c0ab013e) (w 0x2b32677c1df0b12 0x3ec0ab4acd8252 0x33c60a787a881f7 0x161a51fc14b147d)))))) (q (q (q (q (q (w 0xe7c4a3895d0c36 0x183436289d299e7 0x262c3cd897e99eb 0x252630d894899ef) (w 0x271a67cc9f91745 0xbc1e74cfb8d2a 0x4640ce84d50892 0x33fe2af84e899fb)) (q (w 0x318e6748c6312b5 0x256a680c5331289 0x12fa681c1450296 0xb5c19e4d05873e) (w 0x163219ec309060e 0x1d1c3c9401f803e 0x341e1f384e28f27 0x2792157c391055d))) (q (q (w 0xd5c3634d098d26 0x343631086c29a17 0x7a687c06b047d 0x1a2436e401f83ea) (w 0xf9c2d64d11860e 0x345625684d49a27 0x13a268bc06b0805 0xd41d14d1980b6)) (q (w 0x347611683249a37 0x3400b80130f15 0x7d403182429a3f 0x34862568a3680c7) (w 0x346a691cb070fc1 0x29dc3544d1b83c6 0x34960a6832494ef 0x349e1ea853f09d1)))) (q (q (q (w 0x14f2694c60d0b0d 0x31a695c4d3088a 0x11ba696c0b1091e 0x2c4247864f07da) (w 0x5c1d24d2f8abe 0x34ce34a89929a63 0xace15982b70e91 0x34d6328822d0b5d)) (q (w 0x1f3a69bc6991245 0x265c00b800d0026 0xe363b0838c9a73 0x139a3b0cac10481) (w 0x2512560c3e9029e 0x8fa69dc5370a46 0x341a69ec58b16ba 0xf9c20e4d07895a))) (q (q (w 0x25126a0c5e71a7f 0x31a6a1c4870926 0x17943594d458132 0xb626a4c32b1a8f) (w 0x353635e8d4b868e 0xf3a6a7c6e50d61 0x354626884d3088a 0x83a6a9c009020e)) (q (w 0x35561958b3716be 0x26f26abc32b0d61 0x1a6c4944d598d36 0x35761d584009ab7) (w 0x2dc46328be51aa9 0x357e0098d1a98cb 0x11146b0c00d079d 0x1e226b1c4d109a6))))) (q (q (q (q (w 0x339a2a1c54b0a86 0x275a673c9d9002e 0x1a7c4de4d658d3e 0x2c762ec8b1c9acf) (w 0x277a6b4c11b1695 0x69c0614d6b8d3e 0x79c0f18300834f 0x13ac34585b09adb)) (q (w 0x35c628689329adf 0x2a026b9c3f309cd 0x46c00c4d758a1a 0x27cc2c34d778232) (w 0xf841f48d309af3 0x35ee16380c69a63 0x273400b80130f89 0x35fe08383a49afb))) (q (q (w 0x13a26c0c4ad1431 0x157c2714d8387ce 0x1d420e4d8587c2 0x298c1e9841a9b0f) (w 0x35de0838d769b13 0xe940f3828d0869 0xa9c1194d8b8752 0x10726c6c5b10b5a)) (q (w 0x131a6c7c0750942 0x1a8c4e444c79456 0x12a26c9c69f1b23 0x10726cac41d14c6) (w 0x36566ca8d9788be 0x10522c0c6150b01 0x27226ccc41d0052 0xf4c20a4d9b8d3e)))) (q (q (q (w 0x367e08384d29b3b 0xc2c26f8a8b1821 0x260434d898c9517 0x368e34d886a9b43) (w 0x32d41814da590ee 0x369e34d8934996b 0x36ae6c98da99252 0x105a5b2cb651379)) (q (w 0x36b604083bd092a 0x1af26d7c69b1361 0x53c2744db189e6 0x12d41d34db387d2) (w 0x36de050819c9b6b 0xb1c6dcc0af018d 0x36f61c88c3a9b77 0x36fe08c8b4f0605))) (q (q (w 0x1ac26e0c69b1325 0x1a3c1834dc38de2 0x118432d4dc5993a 0x27be28689ee9b8f) (w 0xebe1d786210b0d 0xf3a310cd051275 0x27e46864dc9888e 0xe7c1fe89369a1b)) (q (w 0x8c0634dcb8742 0xc6c2d74dcd8192 0x169423383f68637 0x33400683a48b4b) (w 0x133c26985250a32 0xd2c35e4dcf80b2 0x374e1df820e9ba3 0x2ea6eac4850af5))))))))) (q (q (q (q (q (q (q (q (w 0x375e0d781ad0552 0x2a26ecc6e70d61 0x9fc015844d031e 0x2fda054c0c30192) (w 0x1ba436c418f87ce 0x113629384d684ff 0x257a6edc6270db1 0xec43864ddd8b1e)) (q (w 0x377e49e816a8e1b 0x2af26f0cb1b0d91 0x131266fc47f19be 0xf6463744c594e6) (w 0x378e02783f698df 0x16726f2c13b1475 0x1346254de78c32 0x37a6314859c9897))) (q (q (w 0x37ae190804d02cd 0x1b226f6c35f0f35 0x37be1af861b14aa 0x8d26f8c14109c9) (w 0x37ce02d82a70b56 0x32aa6fac07d02d5 0x29ec2734df780fa 0x1e41d34df98282)) (q (w 0x37f623283f69bf7 0x12d42738dff89ca 0x1c409b81689c03 0x381603e81669c07) (w 0x83a703c13f02d1 0x5aa704c0350b26 0x374a705c1650096 0x2d8c1074dd38782)))) (q (q (q (w 0x1b7a706c305041f 0x2ec0d94e0f8c6a 0x18ac10385968177 0x16b40da85ae9c23) (w 0x38562bf85969c27 0x381270bc5f10d5d 0x15fc2ca4e198212 0xa6c0604e1b8bbe)) (q (w 0xaac6354e1d815e 0x387e25684e698d7 0x2fa26e9cdd309ad 0x32045b84e218462) (w 0x1b9470b4c8185ae 0x389602b82349c47 0x389e2ef857f1c25 0x133a714c3e70829))) (q (q (w 0xefc2674e2b895a 0x38be29386e09c5b 0x387a5a3c36d168d 0x15646324e31829e) (w 0xb5c5ff814f09d2 0x38d62dc85889c67 0x13020d1c1a3032d 0x15fc3484e3789de)) (q (w 0x38ee1af89569c73 0x38f6267803309a1 0x246e48d869f12c1 0xfda55fc083157d) (w 0x341271fc6030bda 0xb6c68d4d058a1a 0x2f32720c3090606 0x1a744b044c5898a))))) (q (q (q (q (w 0x390e087839c979b 0x135a722c49d0ae5 0x15e2723c1170782 0x16b2724c6e90946) (w 0x2dc0d94e4b87c6 0x393e2e8858a9c9b 0x280a3a7c5570e9d 0x12142ba4e51814a)) (q (w 0x348c2004e538aae 0x118e23181b29cab 0x100272bc0f705d5 0x39661cf83a10bb6) (w 0x393e1cf81f31c9d 0x1aa272dc2870419 0x176c72c8d239a46 0xefc2694e5980d6))) (q (q (w 0x39362ad8e4c9cbb 0x24da72fc3e70835 0x1b7a730c94b146e 0x36646ce4e638a6a) (w 0x39965a282ea9b3b 0x2bd2525c3371495 0x11ec4aa4e67873e 0x17dc2f889371b96)) (q (w 0x1dfc6198e67128e 0x16dc1cf84bf0f3a 0x137626e87bc9b97 0x4240ce802302c5) (w 0x39ae5e6893e9cd3 0x1ef2736c48d0af5 0x11942734e6f968a 0xcd41814e7189ca)))) (q (q (q (w 0x39d624d86829ce7 0x131273bc5eb0d59 0x111426944c581ee 0x34ac2684e7989a2) (w 0x1c3c73782e89a57 0x1b1a73dc35f03e6 0x17943564e7d8fea 0x3a062ef86ac9cff)) (q (w 0x1392741c52509ad 0x2d32742c4e300b2 0x13a25a6c39f0742 0x3a260a58e8787de) (w 0x1eba745c4ad1d09 0x11ac32d47af968a 0x117c25980129d1b 0x107453184e709d2))) (q (q (w 0x1ab2747c04d00ae 0x189c2cb4e918dd6 0x3a561e685989d27 0x83274bc05709cd) (w 0x3cc2614e998c6e 0x2d643874e9b873e 0x25544708947169a 0x16dc2f285ed0bbe)) (q (w 0xbe42cb4e9d873e 0x11342c786ac9d3f 0x384175444d9416 0x3a8e2568cdc9d43) (w 0x12b4752c10d14bd 0x3aa6243841e9d4f 0x106a755c3e914c5 0x1a1c7424ead87d6)))))) (q (q (q (q (q (w 0x3ac662986e09d5f 0x134251fc559147d 0x12442ba4eb38a52 0x3ade1df84d69d6b) (w 0x12c42684eb98226 0x3af609f8e869d77 0x2144a64ebf8aae 0x3b06145863e929b)) (q (w 0x15d2761c4b11cb9 0x154c53e4ec58ab6 0x3b26047841c9d8f 0x133c765c6870db1) (w 0x105a766c43d0882 0xf9c2d94ecf810a 0x3b4e29685749da3 0x3b56160847f0cd5))) (q (q (w 0xe7276bc2890c7d 0x17b43594ed98202 0x3b7615e866a9db7 0x1bc276fc35f0d91) (w 0x12d451b4ee18d7e 0x363474785b09dc7 0x3b62747c5eb07ce 0x15fc7474ed98222)) (q (w 0x3b9e2fe86ac9dcb 0x43452c4ee98dca 0x126c05080ca9dd7 0x17cc1df84149ddb) (w 0x105a777c3e1090e 0x4fc274807908be 0x3bce1fb84e29de3 0x38aa77ac11314b1)))) (q (q (q (w 0xdfc1924ef7877e 0x3bee25984e49df3 0x3bf64ac869312c1 0x165277fc68b0b29) (w 0xb5c1904f018c52 0xe8469184009e07 0xb7c19043a1873e 0x166472d85949e0b)) (q (w 0x107a783c68b1cb7 0x4047614f09893a 0x3c2e03c81689d87 0x4f46f54f0d827a) (w 0x3c3e350893e9bd7 0xfdc788c04f02d1 0x50427384e508ca 0x1a6c4b04f139236))) (q (q (w 0x3c5677e8c371296 0x3c5478bc3311df9 0x1b943574f159236 0x3c6e3ec86a89e33) (w 0x23842e88e4f13e6 0xcc419688ff12b2 0x3c7e48d8f1d8652 0x3c865e68561127d)) (q (w 0x139c7908f111db1 0x3c7c48d8141095a 0x3c544a38bcd127e 0x173c2dd8e609e23) (w 0x39865148f1a8b9f 0x27cc0478e4f11c1 0x1aa41d087d9126e 0x59c537805f11fe))))) (q (q (q (q (w 0x143c070895d10ba 0x398431084c31a0a 0x246c0a0839f0b9e 0x21721d0c93b1e3e) (w 0x257430c86df06d6 0x34142c385030a1e 0x22ac51489f30c42 0x173e49d839f129e)) (q (w 0x89c47046219e36 0x246c2dd85d11296 0x29ec18f82a30c42 0x5041d086870d1e) (w 0x24fc7888f1f1236 0xe8678a8947179a 0x372c084850f10b9 0xe7420788e102ce))) (q (q (w 0x169c02d83f71c7e 0x1acc27284e708ca 0x2dc434782df11fe 0x246c0a08323063e) (w 0x292c78682348b77 0x188635982a30bd6 0x372c6a7850d12b9 0x24dc74e88e10c0e)) (q (w 0x2384127816891c3 0x246c0a086b30c42 0x3c7c1d089590b76 0x2f3449f8f15128e) (w 0x38047218b4a91c3 0x50411382250492 0x304c11a42499236 0x1dea537c2a30282)))) (q (q (q (w 0x25543438b4d0b9e 0x92453785e51862 0x23842db893711fe 0xc6415186b30c42) (w 0x256449d85bb1236 0x3c544a38f1f0742 0x252a124cbcd127e 0x24dc74e85bb8d36)) (q (w 0x173c2f585ba8b9f 0xb5c35988ff12c2 0x246c0a082490642 0x256478a89471e3e) (w 0x3c445e6893f0742 0x21740858af88493 0x1e6c1af836311fe 0x25546798c330fe2))) (q (q (w 0x1ac435986eb0b6e 0x251c4a788ab0282 0x250c6ec895d1e2a 0x39ac48d83310492) (w 0xe8615d82428493 0x133a124c2491df9 0x89c19045bb8a4e 0x188608983048b9f)) (q (w 0x2176014803302cd 0x2386026804f1bf1 0x2f824a7c42d0ac5 0x5a2204cbf70812) (w 0x3b640b2495591c2 0x1a744aa893e92bb 0x25624aec91b12ba 0x246c4ae83310d26))))))) (q (q (q (q (q (q (w 0xd7c750495d92c2 0xf2c78e894694df 0x22ac48d895d12a2 0x3b64014816b0492) (w 0x22ac4ae813d12a2 0x3c624a3c2491236 0x304c60849518bca 0x2f842fc8f1314f6)) (q (w 0x50442e83d1186e 0x9244558bcd127e 0xe724a3c91b128e 0x50442e84091e1a) (w 0x3c3c4a382491236 0xe762fb8be08493 0x251c1248c0b1295 0x23c0b442499dfa))) (q (q (w 0x1cce399821e8813 0x9224a3c2850419 0x20d2124c91b1e2e 0x1e3a4a5c2491cb2) (w 0x2614009800d002e 0x3fc087878e92bb 0x13941f98db4930b 0x4243c74b4d89d2)) (q (w 0x2840cb4bcd81fa 0x17c45f04c318a5a 0x3416150865a99e7 0xa0c6dac0350419) (w 0x390e2cb8dcb8b2a 0x189c52686d90d0a 0xcbc5134e4f8dca 0xcac08c8304944f)))) (q (q (q (w 0x7645694e5985ae 0x3a407c87069cc3 0x3a762ea86a89cd7 0x3400980170fcd) (w 0x41c3844ed9908e 0x12cc7634efd8962 0x383c1394ec78a36 0x3c3e1c8838f15b2)) (q (w 0x4a0bfc34902fd 0x9ca1a4c4850922 0x1b7436c82890686 0x27340068d7c9e23) (w 0x34417982e29afb 0x3c4e09b816285e7 0x2a6a78ac17f0359 0x5042744a9b86ca))) (q (q (w 0x3c762928a3c9e2f 0x9ac1bb4f1f8d16 0x1a7c46c437784c2 0x2b960ef8ae49e43) (w 0x2292791c69d116d 0xcc40b24f258d3e 0x1012794cf251e4f 0x3847944f2b9612)) (q (w 0x30dc4614f2991b2 0x3cbe0a08f229e5b 0x2292798c8d91e4a 0x1a7446c4f219e42) (w 0x3ca67988f289e67 0x331a798c69b11b1 0x3cbc4154f35857a 0x23646ec88bb03b2))))) (q (q (q (q (w 0x3c8a797c32b18da 0xc0c0668773029e 0x2b645af832b05ae 0x3c8e0ee88c71e5e) (w 0xcac0ec8dd91175 0xc0c3b980ff1056 0x231c7978ad916be 0x3cbe19582d703ba)) (q (w 0x8c479bc69b1185 0x236479183211e5e 0x214a791c32b05ae 0x3cc44614f2f8396) (w 0x52408a87729e73 0x6fc0e5887910a6 0x3cc47964f3b819a 0x2a546774f2d8656))) (q (q (w 0x22fc2e5861b0f36 0x230c60588af1e5a 0x235437588cd1e62 0xb5c18183531e46) (w 0x2a5619586b10656 0x2a54796c1d91175 0x2d3c7974a959e76 0xcac54a8c6d118e)) (q (w 0xa1463f4f2f83ba 0x40c1398a650ee6 0x21e44298803071e 0x7740df81cb03aa) (w 0x2d7c1808321118e 0x31b416b8f2f0606 0x77654a8b710656 0x186c6638b5d19dd)))) (q (q (q (w 0x177c44e88bf057a 0x233479b85b70bda 0xcac2b286b10dd6 0x235446c81dd1056) (w 0x17946e141dd9e46 0x3c8c0ee8f391692 0x27b467741dd8656 0x139a401c8bf0c36)) (q (w 0x78468748798282 0x53c52849ed83be 0x77434988d094a3 0xec42c541dd91b2) (w 0x1a4c46c4a9583be 0x8b460448d191a2 0x302615e88cc96bb 0x3c82687c68f0609))) (q (q (w 0x1a8c46141dd83ba 0x81c5b94f23914a 0x3cc62568e5c9e5f 0x3cde30c83530dbd) (w 0x344a79acf351139 0x1cf459a4f3b8afe 0x3cfe22383cc9e7b 0xfd27a0c50d0981)) (q (w 0x2b927a1c5af08ce 0x3d160ee88a114ce 0x22fc677861b1199 0x33be2db85f90bfe) (w 0x3d1e0ee8ae51141 0x3d2611483eb0b61 0x1aca7a5c4410b29 0xd4c53a4f4d865e)))))) (q (q (q (q (q (w 0x113c145863c94eb 0x22bc54a88be8c7b 0xbb4794882a952b 0x77445081df1686) (w 0x3d461988dd89e9f 0x2eea604cc09198d 0x117c2be4bbb8586 0x3d561d58e1a9ea7)) (q (w 0x16dc2f885fd1529 0x3d5e3a98c330d5a 0x1ab419885e51e45 0x3d5c5a1882b0d62) (w 0x39f25a1c1dd1142 0x22ec5a2835f0a1a 0x1b943758f4f11aa 0x2d0e0ee88a11686))) (q (q (w 0x22bc46185c713d9 0x1dcc7188ac107e6 0x38f408681051056 0x214c363850314b2) (w 0x1ce454b88a50fea 0x2b947a2869f168a 0x235445d88d906be 0x12b40ef86e50dd6)) (q (w 0x3ccc45b8b431166 0x229273ec1dd1142 0x27b441583310d46 0x214a452c7530e7a) (w 0x23541ae80e114be 0x229457282e905da 0x17f42f288af1186 0x39f435886ad0b6e)))) (q (q (q (w 0x12b40ee88a103be 0x3ccc45b8b431166 0x22ec0ec882a914b 0x17fc3598e91066e) (w 0x27b2452c8a5113a 0x27b623d806b1e56 0x27b445785f71005 0x14d429488d51176)) (q (w 0x134442983ab0a06 0x228407080eb09a6 0x12b445288cd03ba 0x200e2db8f33116e) (w 0xbb245dc6e71e59 0x22840ef86ad1006 0x3d1c46a88bb03ba 0x1cf44528c089007))) (q (q (w 0x2fa2401c8030ea6 0x34841f38ee5062e 0x1acc45f88af1186 0x16dc2e685d90b82) (w 0x22dc46382371006 0x200e45288cd1e66 0x3c9245dcf4d1e41 0x2364401889d1e9a)) (q (w 0x27b62f68f3891b3 0x200e401889d11b2 0x236639e875305d1 0x227415e835d198e) (w 0x77c752885313da 0x229446681dd1142 0x20ac79988b7095a 0x23524f6c5b71006))))) (q (q (q (q (w 0x3cd2572c9ed1e8e 0x2b943a98c3319de 0x22944668f450e72 0x27b64f688d50b6e) (w 0x23541ae8ea510a5 0x22840ef8f4705e2 0x3ccc45b84ad03ba 0x22bc77288c290a7)) (q (w 0x2d6c2ec85c1117e 0x214c3a9873d198e 0xcc4794889d057a 0x20ac4f686b3066e) (w 0x228446381e11006 0x233479988b703ba 0xf0c3b94803914a 0x3b947108bf70836))) (q (q (w 0x17c45788c307ce 0x22fc2db85d90b82 0xaf45ad8cc70476 0x77c46381e1046e) (w 0x3ccc45b81dd1142 0x1d4c39e88a5119a 0x77445d889c83bb 0x17e43018a9483bf)) (q (w 0x77c40188b30b6e 0x1d4c61981dd113a 0x200c7a788b283bb 0x4d477141dd83ba) (w 0x7760ee88d083bf 0x19ec34184610cb9 0x8ee2518c1c83c3 0x1a0a33dc0350799)))) (q (q (q (w 0x3c6a3b9c62d092e 0x14ac758480394ce 0x214e251857a9057 0x10aa44ec4ad1909) (w 0x92441a48a191c2 0x20d62278ec08493 0x922452c32b1901 0x44c4c248af9d36)) (q (w 0x22de21f8ecc9167 0x2af242ac51f10a9 0x144c68648bb8b96 0x230e0078e00917f) (w 0x1892463c5d319c9 0x172c66f46258c1a 0x23461958c64919b 0x25604a8007012d))) (q (q (w 0x393a04bc4b11aa5 0xcac71948d58be2 0x106c0198d88930b 0x17142e889b093db) (w 0x2af60668bf4952b 0x2b96282850b084d 0x296a5a1c0171abd 0x296e29a81191412)) (q (w 0x1960328acb1071 0x1b84565c63d0339 0x7de0fb82ec97eb 0x1aba574cae9097d) (w 0x17fc78c4c09865e 0x320622386e098cb 0x19ea663c49f0af9 0x39ac5724cdf888a)))))))) (q (q (q (q (q (q (q (w 0x2b960ee8b0f0986 0x162a604c5ff1811 0xf3a672c2ed1cde 0x55a677c0350b26) (w 0x26d468f412b8256 0x347e2978bf49a1b 0x354e09f81350f51 0x357e00780070245)) (q (w 0x12fa6bfc11b1afd 0x43c6fa4d898a0e 0x4d407f81649beb 0x44c10786209c03) (w 0x38ce34c8934841f 0x1a5c69b4e4f8d26 0x24c4352899a9a6f 0x7444284d379a6e))) (q (q (w 0x7143ff4e7d9002 0x15da0e2ce7d0376 0x1b042604e7d9ea6 0x3a6e29786de8d83) (w 0xa4614882950cd5 0x13a268cc0571a31 0x2d32758c04b009e 0x540048559028a)) (q (w 0x1fde3fb86e29d83 0xe6a766c3e717e5 0x32771c7f50eda 0x1b6278dc499091a) (w 0x85a790c95f0c6a 0x77437b421783ba 0x1bee0ee86fa8def 0x1bf2383c1dd0e0d)))) (q (q (q (w 0x77438146fd83ba 0x1d260ee87488e07 0x1d123a5c1dd0e95 0x774380474583ba) (w 0x97e0ee825e8e03 0x293a002c1dd0009 0x7741594a4f83ba 0x2b360ee8acc8567)) (q (w 0x3d320eec1dd1cd5 0x1b946044e6b8bf2 0x3f4084895a9e47 0x3ca627885629e4b) (w 0x3b6a795c5e11e75 0xcc46054f2d865e 0xf9c18b85b29e67 0x7cc4744f359a42))) (q (q (w 0x3cd46054f399322 0x7742134f358bd6 0xa1c13d867c9e77 0x1bde37b87149e8b) (w 0x19aa38ac47b0fed 0x4c3fc47f788f6 0x3d1e4d38017001a 0x3b627a7c707084d)) (q (w 0xff27a9c5370a46 0x13927abc47307ae 0x32027acc4b5028e 0x1a2436c4c81888a) (w 0x212464188389eb7 0x6f40e488509907 0x1a4c34a89c8837b 0x3d7e07588629ebb))))) (q (q (q (q (w 0xa2e14582890339 0x161a59dc1e51675 0xca46364c05980a 0x4fc75881629ec3) (w 0x3d960a08b9a9ec7 0x3d9e5a683f709d1 0xdd27b4c2090b39 0x16c27b5c26104d6)) (q (w 0x2c0a7b6c22907e6 0xcbc191831f0442 0x43c1948c689607 0x112c22085749edf) (w 0x395e1ae8e569ee3 0x135a7b9c3ad1e9d 0x27ba7bac3c10222 0x84c61549ef83e6))) (q (q (w 0x2b7e56f82429857 0x1b6e30886170db5 0xfd27bbc2130b69 0x7cc1214f79809e) (w 0x39043478c4c9ef7 0x39060898e0b0606 0x5aa7bec1410641 0x55a7bfc169019a)) (q (w 0x1c9c0ab4f8181e6 0x12b47794f838fc6 0x187c5274f859d16 0xc74712831e9f0f) (w 0x137626e85889c4b 0x84c0f98b390639 0x90a2c4c2410486 0x2ce60f988d991b2)))) (q (q (q (w 0x16527c4c0330799 0x99c6dac5971b6a 0x304a7c5c6150c22 0x128c33c4c1380ae) (w 0x184c70989a70dd6 0x5a27c6c6150c22 0x1a4c4ec4f8f8282 0xb4c7c68f9193a2)) (q (w 0x3e36136826705a2 0x27427c9c69f13b1 0x17947c849d18d26 0x9b413382d31f1a) (w 0xb5c194820e84db 0x27462f689d09f1b 0x32be30a8613195d 0x38f27cac4ad0b75))) (q (q (w 0x3e662938f97895a 0x9b613689d1195d 0x27624e8ca7b09c9 0x9b67c9892d04da) (w 0x2702496c69b13b1 0x299c1744caf8d36 0x3e6e1af82f09f27 0x4b27cec3b115e9)) (q (w 0x1bdc036412d8df6 0x1bde07e876280db 0x270237dc5070d85 0x9b61368763925a) (w 0x24b60a68a7b09d5 0x58a7cfc06b0485 0x30a6f1c4e71bc6 0x16c74b4fa18132)))))) (q (q (q (q (q (w 0x3e8e02d83f69d2f 0x1ac2324c649149d 0x384c6574fa58662 0x1b9c4d389d91f4f) (w 0x3ea635686150c26 0x1cd2577c3b115dd 0x184c7d34fab8e06 0x2da230ac9d90c2a)) (q (w 0x27643598fa78656 0x3ebe1978b689f5b 0x24441af895711e6 0x27544ec86b31f5a) (w 0x269c37589cd1f52 0x3e2a30ac6ad0c2a 0x18544da8fad1f5e 0x133a30ac6b313b2))) (q (q (w 0x3cc3854957879e 0x161c5ac83fc8e17 0x3e2e2f6876296b3 0x24427d4c61511e6) (w 0x99c1a9835f1aaa 0x1d8a7d6cfa9046e 0x3ebe30a89cd0bca 0x380c0b28c350ded)) (q (w 0x20740ec88470276 0x21bc0e3889303b6 0x1bde4ec8b9103a6 0x16223b1c5df0ec5) (w 0x1db43a0839b06fe 0x16dc7d6879b0fea 0x3ea47d782bd0c2a 0x1ac5b48589936a)))) (q (q (q (w 0x1a6c4e085eb12e2 0x37644ea8fa90c2a 0x21be37b89a713b2 0x1fb63f783b10fd9) (w 0x184430b852f0db1 0x18543b1886e8c2f 0x21be02f81688ec7 0x1d8c42385890282)) (q (w 0x4ec61a8b4c8b13 0x27642c48b688ec7 0x37644ea8bcf132e 0x32ba2c4c6f7134e) (w 0x18544ec85890bbe 0x1bde7c586148b13 0x2072449c1d9108d 0x224c4d384a303aa))) (q (q (w 0x184430989cd0cfe 0x18542c486ab04da 0x3e9c1ba426d908e 0x99c44989a70c2e) (w 0x1aac36d89d904e2 0x1e6a133c6150b12 0x3e9c48842719dc6 0x16242ef89b51c76)) (q (w 0x276413389d50c2a 0x32bc13686f711e6 0x1541fb426793b2 0x2764270826684db) (w 0xd7c46542678b12 0x16262948af689c3 0xaca308c3b11b11 0xadc12146138e06))))) (q (q (q (q (w 0x1e4c24142b783de 0x99e1338f908c2b 0x12c416f81431791 0x1b6e03584048c2f) (w 0x1bf237bc49f0ae9 0x19b23c9c7450432 0xaf41cd481d857a 0x10e621c866c908f)) (q (w 0x224e09c832913cd 0x2ee2479c02902d5 0x29dc1cd4911822e 0x1c3e1d8870e92e3) (w 0xec4540499793e6 0x2f1a4dac50d134f 0x1540d649c185be 0x275607c86fc939b))) (q (q (w 0x116622c84570cd5 0x145a4ecc6e9148d 0x272a28bc75d0f4a 0x18345d546658cca) (w 0x7cc1ae82f08ebb 0x179c24e84148f4b 0x29de1ab86c4948f 0xf5e1d983d71e9d)) (q (w 0x16c2399c7330e89 0x19343714b698462 0x2e46055805c8c9b 0x2ee628985070f11) (w 0x2f1e4d0852f10d1 0x2f264b4852f10c1 0x21b25e7c35905d1 0xf5a436c9a50a5e)))) (q (q (q (w 0x10e21ebc3ad07b6 0x251a21cc5170876 0x13bc21c443b805a 0x184200443988b2) (w 0x1dbc39643db87b6 0x13be2ee859488b3 0x13ba28bc6350419 0x99c13944ef8afe)) (q (w 0x1cb61338ae284e7 0xdaa3b7c2671019 0x99c5a7436b84ce 0x251e1338ad6901b) (w 0x1a02502c2671409 0x99c532468184ce 0x2b5e1338ad894cb 0x3256cc26715f1))) (q (q (w 0x99c009400d84ce 0x5e13380168027 0x3582571c2671ac5 0x99c6df4af984ce) (w 0x32be1338dce969f 0x3c3a698c2671a61 0x99c7884d6184ce 0x36261338e8e9ac7)) (q (w 0xd226dfc2671dc9 0x99c78d434984ce 0x2d0e1338b429b9f 0x2cea581c2671605) (w 0x3441b426784ce 0x3a3e1c187489677 0x3b8e00680170fa9 0x8b41638651055d))))))) (q (q (q (q (q (q (w 0x3b963228edc855f 0x34787c0170f21 0x3c4624884850692 0x3c6e248848519cd) (w 0x3400b80130fc9 0x23c3008f089e9f 0x5c0098b3a9f17 0x7f431585969677)) (q (w 0x78c1824f918bea 0xeac4544fa783ce 0x3400b87869153 0x2d478a81b29f53) (w 0x3cc4194fad826e 0x26401b4faf91fa 0x340098f0e9f63 0x2bee0478afa9e1f))) (q (q (w 0x3ece42480f31225 0x5aa7dac0f31081 0x186c2c64fb78112 0x27c0b882729f73) (w 0x3eee1b5819d0332 0x3ef61c8838f04e5 0x20ca7dfc2830dc1 0x2b5c36e4b819702)) (q (w 0x40c08a87e69f83 0x12647874fc3904e 0x3ea60098fa89f8b 0x21da771c0131dc5) (w 0xb5c2e74fc78a1e 0xdac62282728b9f 0x1f942f78a30988b 0x3f2e06688369f93)))) (q (q (q (w 0x3dca7e6cad7166d 0x5243fc4f738766 0x3c43834fcf8286 0x3f243c6470781ca) (w 0x156c59d4fc98752 0x1ba46524fd18aaa 0x3ef459182729fa7 0xbac13b81f89647)) (q (w 0x2d2c46941f985da 0x256a7eac1e31146 0x16c27ebc1490286 0x3f662f68f439e86) (w 0x1f927edcba90b5d 0x1a6c4864fdd8d42 0x1aca7f0c5ed1fbf 0x3d443c84fe38bf2))) (q (q (w 0x2e8a7f2c13d0266 0xd8c54e4b199632 0xec403388cc953b 0x3f9e34e87a880cf) (w 0x27227f4c1490f51 0x30227f5c6a11db6 0x1a844e44fed8dd6 0x1c09e811e9fdf)) (q (w 0x7f45b94ff1819a 0x3fd632885ae9fe7 0x25127fbc51d1289 0x9ca7fcc48d0932) (w 0x128c2be4ffb82ea 0x25127ffc6e91ffb 0x156c7e950018ab6 0x400e1d58a809fa7))))) (q (q (q (q (w 0x30e2676c07319d9 0x18d41394c3986e2 0x401e09887d4a00b 0x1ea25e9c5ff17a5) (w 0x4c4446500980ee 0x2034184500b8f16 0x314c36c500d8216 0x2bc41e64c5392be)) (q (w 0x165c0198f3e95e3 0xb246764f3f8b32 0x3e1e30e8f8699db 0x403e28e852d002d) (w 0x40466148f7f106d 0x251a4e6c0591399 0x14bc42c5013879a 0x405e2978576a02b))) (q (q (w 0x3fda80cca73161d 0xeec2ce4ff78a5a 0x99c7fa501b8c52 0x4c43e2426784e6) (w 0x107c22e83f8a03b 0x1a744de501f8836 0x2eac1d58de6a043 0x408e0b7895a9bcf)) (q (w 0x2c0a812c4911289 0x1a747f54b039f7a 0x32445868feb865e 0x401e09b9006961b) (w 0x4c609b81310f51 0xe92813c69d135d 0x141c527502997fe 0xe44192502b8a26)))) (q (q (q (w 0x1304515856aa05b 0x40be24b857c9457 0x223a818c33717a5 0x4cc19050338d42) (w 0x40de52a879aa06b 0x3fba81cc61b0762 0x1c4c1cd503b8d3a 0xb2416182728e27)) (q (w 0x146c2958944a07b 0x41061fa85b4a07f 0x672747c3811d1d 0x3fd4139504386a6) (w 0x3ef4192868d05ba 0x3fae7f58934a08b 0x411e4948f511345 0x21da824c32f0d61))) (q (q (w 0xec4536504b81ee 0x1864456504d83e6 0x11ac23684aaa09f 0x2b145f450518caa) (w 0x39dc48f5053855a 0x1a462850559252 0x249c2f8892e98a3 0xfd41538be8a0af)) (q (w 0xe7c7b950598cb6 0x416e0b789e8873f 0x2d5282ec5f70d59 0x3d5425f4b55993a) (w 0x417e28186d31eab 0x9ca830c64f0b65 0x11ac5915063987e 0x414e1169052a0cb)))))) (q (q (q (q (q (w 0x3ef482990650cb5 0x41961568ac4a0a7 0x145e2ca85170b31 0x419e1e1820b0b31) (w 0x26e2834c0570b61 0x299c44f506b8b3a 0x41be1508b5ca0db 0x30a838cfdb0b61)) (q (w 0x8b483150738162 0x41942d85063864a 0xb7418789ff04e6 0x36d4365906313ff) (w 0x4c3c650658afe 0x418283ac017001a 0xeec576506187c6 0x41de3278ce695db))) (q (q (w 0x9ca831cfbd20c5 0x1ab44ba50798c5e 0x17942f38974a0f7 0x392e3278e4aa0fb) (w 0x219a83fc5f10d59 0x9ec2cb50818396 0x148c36f50839b6a 0x17947f750858d6e)) (q (w 0x421e34e86e50d5a 0x26f25acc3d516b1 0x364449a5089a09a 0x165c640867aa117) (w 0x1b9462486850b2a 0x6ca624c5f10c4e 0xf6c572508d9f7a 0x174c5838a731eae)))) (q (q (q (w 0x421c6484ae58762 0x38562ee8e14a10f 0x3472847ce7712f1 0x7644274d1d9f7a) (w 0x1a8484789c8a123 0xa7c169508f8d3a 0x41ca849c0cb0186 0x371c139865b013e)) (q (w 0x302c1988b0aa0e7 0x25e40ec884f1fde 0x1dba84ac6e7135e 0x1a344ff50979f7a) (w 0x5a24ffd0971f7a 0x425284cc3310272 0x3232847d08f0d3a 0x1d9c1cd50958662))) (q (q (w 0x249284ec9412137 0x1ae48025095a12a 0x427e0ec89aea00b 0x428631985370db1) (w 0x24a2851c2650725 0x429632186451c4e 0x4222853c1550671 0x42a67f790899d02)) (q (w 0xa440308fab043d 0x1cfc3e88b5b0486 0x275c0f986a515ca 0x92407480f9137a) (w 0xaf423d85d901e6 0x3fbc740859f0523 0x1cfe47d90a913be 0x2092572c44112bd))))) (q (q (q (q (w 0x250424c877b18a2 0x31d435b835319ce 0x314c2be8bf5137a 0x21dc2978e7d1d02) (w 0x26bc84480e101ee 0x277c2ec873f07f6 0x38e41e68f068e7f 0x31462ef81e70016)) (q (w 0xdac36e90050dc1 0x1cfe39f8fee9f57 0x1b621bac34306e9 0x1cfc47d4ae595ca) (w 0x416402c8a048e7f 0x1b82502c65517d2 0x40161b582730c72 0x2d72844c22d2059))) (q (q (w 0xdac7de822d140a 0x428436e8c511e42 0x4162502c5df0a5e 0x2d7419286550292) (w 0x31462ef822d0722 0x2c0f18af10a2d 0x3c861e6851695e3 0x3efc5b95059800e)) (q (w 0x1a7439f4fbf8c6a 0x1b540848c788e7f 0xeac70d85170b32 0x1f2451484c320be) (w 0x15fc71386431dba 0x26bc35f8b530bbe 0x7644278fef0dce 0x21dc2ec904d137a)))) (q (q (q (w 0x1afc5a9847b03a6 0x3cea63cc6e7135e 0x142c28283db1eae 0x18459f43db897a) (w 0x15047b983d7167f 0xf6c25f856b0a8e 0x1f445148a850f62 0x11ec2ec87c90f96)) (q (w 0x389c14843d781d2 0x1fdc3218fef0b3e 0x176415e8c7907ae 0x2d4c4d7896113ae) (w 0x1cfc34e86e70d7e 0x9cc16e8a608523 0xa445c943d79f7a 0xa4684790871232))) (q (q (w 0x3eaa1edcb091975 0x1a2462845418a5e 0xa4634e82908a8f 0x3472323c6470c91) (w 0x15fc7df8fab13fe 0x1cfe0848b6a8c93 0x6024b0cec50cb5 0x13f425c418189f6)) (q (w 0x2aa41cd40dd81ba 0x2bf406e835089f7 0xe1c27d40dd85ba 0x2cc156904086a3) (w 0x4345e640b3816e 0x13f616b8f6e816f 0x401a2e7c3270b9d 0x17cc80d49ff8272)))))))))) (q (q (q (q (q (q (w 0x2c262f390609553 0x1dca57ac5bd15e9 0x179c72547738dd2 0x1b6124806c96d7) (w 0x3eb23b1c5590ec5 0x18347c34bcd801e 0x191e307864698f3 0x2b62059c2a50165)) (q (w 0x331421c4ad99f4e 0x34761b887b48873 0xe525e6c4311799 0x8c445283210292) (w 0xb646aa87a904c2 0xdc468e8b0505ae 0x2ffc71043958656 0x2c1468e83950f52))) (q (q (w 0x26ba1cac2d70656 0x213c7a88d1d83a6 0xe561ca88770396 0xa42725cd1d10ed) (w 0x1b9c73b4291872a 0x4ae035812a872b 0xa467f782911615 0x270a585c82b1dc5)) (q (w 0xa4279dc5d90b8e 0xa463528feb0d3a 0x1b7437086b920f1 0x1a741484f5786d6) (w 0xcdc19788328523 0x25e42fb89bc9edf 0xa461488c909ee7 0x40027c3c6890649)))) (q (q (q (w 0x31845914fa78aaa 0x12140064c619f7a 0x2de42ca4fad8922 0x3fae2e0823c96f3) (w 0x5927f7c173035d 0x76441350019e4a 0x1a744e4500783a6 0x41064a08738a037)) (q (w 0x90a660c3711981 0x1f40b143db87b6 0x32de65b8d10a0bf 0x15e2688c3351bb1) (w 0x3dc42d5061891a 0x423e8258918a0f3 0x21a2854c0f710d5 0x14bc65b50ab81ee))) (q (q (w 0x2d5474d4cb786e2 0xdc42978acb033a 0x39fa5aaccb70dd2 0x1a8c4e24cb78dca) (w 0x101c21e83cca15b 0x42c62aa8576a15f 0x121476250b38a36 0x15fc6e58e14a16b)) (q (w 0x5c00683a89b97 0x3cc42150b78026 0x278c37486aca173 0x42ee0ec869d135e) (w 0x21cc84b82611ead 0x55c0e58897024a 0x149c8368721037e 0x1ac0ec89ab0dd2))))) (q (q (q (q (w 0x262448a88f71372 0x42ec2f2907d067e 0x32dc469507d8522 0x254283ecaa520fa) (w 0x41f683e89310672 0x90a85dc2911729 0xe5481350bd96ee 0xe544be50bf94ba)) (q (w 0x1b9c35650c19312 0x43164ed89a92187 0x7cc4b2806b2179 0x25a4373907aa17b) (w 0x1ac5ba8242a0f7 0x17340f9907b16eb 0x2682863cc91057a 0x225a864c9b92186))) (q (q (w 0x42fc86350cb837e 0x23aa85fd0c9218a 0x2422863c8f72186 0x431c85f89152186) (w 0x259285fd07d03b2 0x22dc6be50c780d6 0x2254859857d1cfa 0x26a43738527037e)) (q (w 0x41d2864c291130e 0x257c12186b700d6 0x39f483688b70e72 0x409c37385270afa) (w 0x42f40f990c9057a 0x257e86482bd0522 0x223445b90b31a19 0x149c0df857d1cfa)))) (q (q (q (w 0x257c4bf89a10dce 0x257e2db82910bd6 0x36f4631863905a5 0x28434784b108a2) (w 0x21cc7d383b919ba 0x6fc0e58575112e 0x754410849f0a4e 0xcfc4c4860b1356)) (q (w 0x2e4c0ec829112be 0x21fc45b8fd08c17 0x149c0df857d0aee 0x245448289090dce) (w 0xa4485f81d90c16 0x182e5c38aa520fa 0xa1c36980311ba5 0x2b1c35685950a2e))) (q (q (w 0x15fc860895f877e 0xf546ae4c638bbe 0x28142a3854099bb 0x2bc4373888710c6) (w 0x177c2bf892112fa 0x19241888c508a83 0x151e2ef86af1f56 0x7ac2d78b7320a5)) (q (w 0x2cd412181250426 0x15fc390873902ae 0x19262ec806b0bbe 0x3ef47e790650edd) (w 0x7ac5b98ba50d5f 0x15fc26c835316ea 0x6fc44588bd0bbe 0x1aba3b7c1cb10ce)))))) (q (q (q (q (q (w 0x165c5b98ba50daa 0x299c3b782f103d6 0x219c29a85470c92 0x15fc49288bd1116) (w 0x72c2a085d90bbe 0x136414882bd037e 0x41ec65b90c52186 0x177c14881d918c6)) (q (w 0x1a3c6de45418c16 0x192624685748a8f 0x15065c985411921 0x430c357c1d91211) (w 0x182c2a089150bbe 0x12c452f4541954a 0x1d45c8460b820a 0x1dbe11883eb0292))) (q (q (w 0x2e94502c03109ad 0x7941904af18796 0x1a5c2a04b7583ce 0x151e2a384d48a83) (w 0x26ba628c22d04e5 0x2dd484b4c638dd2 0x26408b819c9abb 0x6846e780c29ba7)) (q (w 0x2c40d941a182e6 0x2572829c55b1fa3 0x2b1a832c51b0a56 0x32283dc57f0bc2) (w 0x41f605881b308be 0x324212fc25f0719 0x9ca1c6c5411e5a 0xe345c3429d853a)))) (q (q (q (w 0x15fc1018ba4871b 0x149c29788628a83 0xea41d28a30a12f 0x68604c81a09463) (w 0xe32859c43d079d 0x4145d8438d8d4a 0x42f6246895c9763 0x297c26b89631415)) (q (w 0x5c1d149638a6a 0xf2c1e284350026 0x2640b7878ea17f 0x2802860c199033a) (w 0x25aa862c6e71d02 0x2c7658e89730b9a 0x12c425784350749 0xf8c1f583c10772))) (q (q (w 0x17ac20e841f09a2 0x312c0f283a6a193 0x102c34584b10b62 0x432426884d70052) (w 0x32dc86250c98bd6 0x1b6e2ec86daa18b 0x324407090c5213d 0xe3685d869d071a)) (q (w 0x433601780290185 0x1721c6c38d1549 0xfc61f885b508da 0x30a16acbe505a9) (w 0xf3c2dd50cf8156 0x314c45b868721a3 0xe5408885df0afa 0x431486185270dce))))) (q (q (q (q (w 0x2ae41784c53996e 0x17c0708ab98486 0x3b6a869c16902ca 0x1a7c49250d5866e) (w 0x32446299026a1af 0xa445ca90d9871a 0x17cc77f8e5ca1b7 0x133a77fc627077e)) (q (w 0x437e28f90dd895e 0x372a870c1010f89 0x1a3c18e4dcb8bba 0x6ac56181b2a1c7) (w 0x232a561c0af20fa 0x1a943ea507d968a 0x18bc13e867ea1cb 0x43a61ae885aa1cf))) (q (q (w 0x4c1d3811d09a9 0x42fc21a8017001a 0xcdc63250eb8c66 0x43b62988ce698cb) (w 0x2052737ce6f05e1 0xed42c550ef891e 0x3d1a0fac5d303ea 0x43421dac51f0a62)) (q (w 0x3b22868c5271c7a 0x33408e4ec98bde 0x23543428e9ea1e3 0x189c6ed8e23149a) (w 0x1a1c8684e238be2 0x372434385ba9d3f 0xbec08d8e2f0dba 0x30340328242a1e7)))) (q (q (q (w 0x43ce29390f2a1eb 0x149c57288b71d3d 0x1136293844c916f 0x2b9635b8c8f21bd) (w 0x42fc8758ecb0b75 0x10d41d34c8f8a4e 0x1a1c85080131d3f 0x323c2dd860b1222)) (q (w 0x25b2647c527217e 0x170679d89730b82 0xe82765c0e102ad 0xb1c13943a180d2) (w 0x35b66b688a2858f 0x268a12fc29704bd 0x37140ce42978d36 0x1c40b04dc599fa))) (q (w 0x14d45658e629e77 0x14d408c8cc09597 0x16742bf86089983 0xeac30c81eb0b36) (w 0x1a462c866d0486 0x62cc3fb057e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,212945636025492529259076435972),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(15,107598382910851807147368453),(49,89464348029139843910148101),(50,900803498021822473),(51,37783101282028116575985681),(54,21761550277852453192908804),(74,900812294652559497),(75,1026937826452086931),(84,8154397711225463095432),(89,69823804974946434722029711),(91,707149264137011284),(93,549707644132965457223742521478),(109,100067639189659),(110,619038331847659695132846284983),(125,46528578005512307081399403127746134020),(149,84628017435285879810891796),(150,212945635140021792123253735428),(152,716156463525953662),(187,9224371956933029240979),(191,981889732597473426),(192,1004404982089474194),(199,1040449724912951443),(208,557121078272726585324201902213),(209,67405731727066671241920652),(211,62871189992352237745176712),(218,1121523314164293729),(222,86871887781905),(226,86871888756833),(238,15089819494550180372486),(239,1040449724912705683),(240,77380144848956866029813934),(250,1603336997580382213),(251,1387164214124249093),(252,93098061459254595310223364),(253,10773348927599370608644),(258,828761848849604741),(262,810742502202318980),(263,564565040003244952883033219204),(264,1026919682362613892),(267,2150190453584585897409895756611588),(270,14228070484),(271,10847144912193109417990),(281,819750800968704134),(282,1035923583082487942),(285,9445818456958974550161),(292,548888),(293,833265998501306502),(303,311994441502403637526588129310),(307,596757225156504618829234905250),(310,1035941177416278159),(312,4612194980714779213872),(313,102266259734690),(319,9335178533710866424028),(325,1067474069576982676),(326,1139534965237235890),(328,16979255381),(331,126458870620256),(332,128452426897000134244352014),(334,860289795288826018),(343,8892371075658985758865),(345,1819512527466668073),(347,10920940921525658525704),(355,8892168410377017901201),(362,1080968925808935056),(364,8412562077158187901096),(369,837769598330101906),(377,837771247731761301),(397,75264413966151874183225470),(414,74960337607122626161082516),(416,1950092727538901018),(418,1135011022027194523),(420,1013429776953188487),(422,138004615635100),(423,124258908332187),(424,4685743240939995267092),(437,1139514621251829917),(442,860291444757594268),(443,138551150149807),(444,138551150149788),(446,125356540198999),(454,1139537711398584407),(458,1139547610426384585),(462,1121522214787014809),(463,262470492295739760873408970758),(464,10920940906132227260433),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(471,13134644787616005333065),(474,9335061429123894853728),(475,11953940565911115702276),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(491,75262384563062547856744601),(493,2292169806059954773563903186337800),(495,12027736550504854511622),(504,69823804943402543954854023),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(516,905324691513876630),(531,15053020595190753755202),(533,923326993851793540),(535,932334193106534532),(537,986377388634980484),(538,119860593524899),(540,61147003104702867452716371966354128924),(541,98967322140813),(550,77380587629359780612186260),(556,2662693),(557,124825649582289029129879566),(561,8191295734861366812822),(597,8191174119527405502606),(604,981902380739747986),(610,3394583752918306299933),(611,1589821251701473300),(621,113260906021007),(622,32644834507252272699064356),(624,1387177411485278249),(631,1085497268072390852),(637,279256165802967060),(638,1031424932129742981),(651,626467786025566774630070681732),(672,8560329707623531487365),(673,119688342092277903713206338),(675,4685781376443353282171616854532244),(688,118211795779732),(690,136904768397465),(704,15436906723),(706,61150491679154695724429164440912732168),(708,8302003224201131188381),(722,1076488417469587590),(724,68725181423645),(733,1139534415078768836),(736,1080990367828746281),(743,1040432131384615062),(770,5030607103040759198264794079887496),(773,139102516387987),(776,12544348975607361216585),(777,262463237744567271133242507268),(778,2271892347914856037619194541916176),(779,959367336615452819),(784,7859141737249454194841),(785,13429788193594314162220),(786,307042076661112988414421516332),(797,1135039063399366828),(798,131957302001805),(799,1135039063399170220),(800,1121498022309519412),(803,279808000370424893023302664236),(804,1013431976714690705),(806,14093884491595489198127),(811,131957436235982),(812,131957436235950),(813,131957436039342),(814,131407076245678),(818,111230030337156604477898832),(829,954875284611965093),(832,633901471333153050184327495884),(855,123157382332441),(862,138555311210682),(864,12544348980005004877844),(870,1121498024121671732),(877,99136086532888357612363801),(891,1013431976714641553),(892,138550679953532),(893,1711436585126027349),(894,1787965337157812228),(895,68725651185684),(896,1769972931565568044),(897,1823994134176776196),(898,3318039),(899,15089819494548301324294),(900,7748447747163028619411),(901,1878047777884643353),(902,4612140932572992053308),(903,13134536690777708732457),(904,34155733401264832295256072),(905,34156139369251541321482288),(906,2576145827361938038853907807453232),(907,3318025),(908,3350805),(909,990909029768831124),(910,24764162152),(911,689132665060360244),(913,3449113),(915,3547417),(917,3252517),(918,623994323909329235074650570885),(919,3350821),(920,3186983),(921,262474118076966323544475885574),(923,2548009),(925,1013431426488451100),(926,3481897),(927,8117414155484079988869),(928,3547433),(929,1860020734991491098),(930,1783483730447679532),(931,14352044320389790793794),(932,1819512527466643500),(933,1842030525603495980),(934,14499618272979467206722),(935,1013430876867518663),(936,1391681011582730300),(939,209460522156052),(940,16912924796),(941,3547447),(942,208915598762037),(943,14942340130748496445506),(944,11843278096073809510408),(945,69823768085953089964859545),(950,3547457),(951,8523301086194899755143),(953,9335137996365679403184),(958,3023177),(959,3481929),(960,4612194980716792684617),(962,80273342496875),(963,756685010740740136),(964,14610298737421724516418),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1134987379439861884),(969,17613609726801645310645872814238875652),(972,229254349103124),(973,1711436585461653564),(975,563000536660877337),(977,1121523862644924468),(978,11363649242107258052628),(980,80273342496894),(982,76169374120719644240347284),(983,1950127363832848409),(984,3514721),(985,10470015001),(986,846777897163399315),(987,3449189),(988,2535551290036761647528482061975581),(993,186926976639044),(994,1080944183911415920),(998,3481969),(999,963850593599782998),(1002,819735405523927094),(1005,846776247694557221),(1006,102767107283359978630840340),(1010,1035908187637710950),(1011,684627416702812184),(1012,125358688354404),(1013,229256563753020),(1014,14056905430107817680969),(1019,111225344864159682557190192),(1020,1008886589873487968),(1025,20737630312),(1026,657604719426961424),(1030,851279847053607069),(1038,13577312604388730732585),(1045,1153060607928934588),(1050,138554573168781),(1051,810728206269186100),(1059,1441214007326769193),(1065,1153054010859307153),(1066,9445872508950864896200),(1070,887310291930628229),(1071,75262384463962462849835032),(1078,1139532208941039644),(1079,101165338640393),(1084,968389381894627481),(1089,711649014467035166),(1097,855784546662342809),(1102,1139534415213011092),(1103,1387164214124421140),(1104,4361225675818556087332549472362628),(1106,1121500773102297223),(1108,940903649198728926824843747388),(1110,107598382910851808959569961),(1111,186922681524277),(1113,815235655193903188),(1115,633901773527669425848631042248),(1117,13577366650332836864017),(1119,1878069770868924493),(1121,1035946125218201747),(1123,99135643833552435346219033),(1125,1387164214594281513),(1126,37783101282021519170609160),(1128,75264044810566526567694486),(1130,76473745654667421699965096),(1132,31434285157986374970015752),(1136,7932928714642126086279),(1137,8892371098750474723463),(1145,887310291930611845),(1152,138548934582325),(1160,1031445275242373253),(1165,1491011),(1166,1026930674324283433),(1174,67103315980377507874783391),(1180,8892362091552025682056),(1182,68915560935102388437680265),(1184,1878056573977665577),(1186,1117012568181407864),(1187,76171182117838041390874820),(1188,15385147569556574478372),(1189,66525352976425),(1190,8892362091551219982469),(1191,1008928925903593630),(1192,1139547611097522360),(1193,9150409303414520447096),(1194,7932928714642126192775),(1195,68916889244808478203641988),(1197,1116972980930379896),(1198,981901280825409620),(1199,5132066193989583901000432711270568),(1200,72544367733975860045529247),(1201,77380587588826833404272788),(1208,544992733677715504),(1218,616563056637840618469367021703),(1227,15385039467770274029609),(1235,1878056576125411401),(1242,15385147562959034818633),(1248,63475357754257671850197139),(1254,999908529354784903),(1256,8191322743814277611670),(1258,119989023840511190087385094),(1260,9335178533710127866013),(1267,855785096552554646),(1268,779213455781740692),(1269,563009333223923732),(1270,70126110207819738898407560),(1271,309519165702428380786294431785),(1272,563009331076177940),(1273,3416421),(1274,1387155418501259289),(1275,3383607),(1276,3416445),(1277,194072191664188),(1278,4612172460519766851664),(1279,716156463525953590),(1280,77380587588826834210037908),(1281,66498963570875804693971084),(1282,990909029164556421),(1283,1139531116677685405),(1284,138003474981012),(1285,9445872506202152935572),(1286,105015374364819),(1287,3383679),(1288,6936791010669057171596),(1289,4612194980716322660377),(1290,1013428127551529110),(1291,959382182840926341),(1292,959382182841196677),(1293,3121521),(1294,1387141674135953433),(1295,169328347684889),(1296,990909030104211609),(1297,3121473),(1298,3121461),(1299,1153058407294886057),(1300,3416405),(1301,3579091739247865626644),(1302,9335137996365948010692),(1303,8707894651363880632489),(1304,574474000446768720772995268740),(1305,2629941),(1306,229251731456020),(1307,1040449725517078678),(1308,3449173),(1309,1013428127752511638),(1310,990909030104408265),(1311,1013428127148531847),(1312,9334908288592877338778),(1313,1153058409979388088),(1314,1139548159443697773),(1315,8892371098750475092164),(1316,6715303975492518330420),(1317,136902687924377),(1318,9445872508951536042172),(1319,262470492037476332793191841836),(1320,7932928714643804070023),(1321,89464348029142593159110694),(1322,1715930838636208196),(1323,7933005284632488460420),(1324,120960709206164),(1325,1153060607123431581),(1326,16643981399),(1327,1139527817807241364),(1328,9187334333253817720985),(1329,1044947826982305928),(1330,105015844151461),(1331,3416373),(1332,9445872508950931939516),(1333,9445872508949925167261),(1334,382843355278901268),(1335,169334790922293),(1336,229253879201812),(1337,3514709),(1338,1153060607592603709),(1339,208915598770235),(1340,1013428126947205270),(1341,950360688727212182),(1342,9335052421375286984858),(1343,9445872500154973159629),(1344,229254349103172),(1345,77380144857964063808397509),(1346,3449161),(1347,1040442028196872247),(1348,689133764974657566),(1349,569517405619501529370367164550),(1350,689133764974985270),(1351,209460992057364),(1352,563000534983155732),(1353,563003283292266521),(1354,1035953266741813289),(1355,563003283292323869),(1356,4612100382582011887636),(1357,1711436584387518493),(1358,68725181227028),(1359,1017935026519163058),(1360,562996686692458525),(1361,959379434061930644),(1362,10201260056),(1363,138555311251631),(1364,1085493418036633764),(1365,905307647808536721),(1366,8117553784115361456276),(1367,68725651185700),(1368,101165338624009),(1369,1121498015665127448),(1370,9187433413541708333080),(1371,563003285439946777),(1372,257509664014224383754369138696),(1373,1153058409375260853),(1374,118210788761747),(1375,828755250706063493),(1376,968389382095954055),(1377,4543789646985258791548028705710216),(1378,67707742001203571594543246),(1379,8560320698775009566884),(1380,1017933926738911410),(1381,626473226597592426628607352980),(1382,14647012062339038109700),(1383,169333179719700),(1384,66498779337604652276875317),(1385,86871619936280),(1386,116560447070292),(1387,1139514621721690274),(1388,828762948898046100),(1389,100065759715352),(1390,3449129),(1391,13614165527149926449160),(1392,117657945759768),(1393,68916815457832183499653268),(1394,77380587557302186238763221),(1395,828762948898160788),(1396,31435465893739874790965256),(1397,194069977014340),(1398,9335097462319832735945),(1399,1481739808916807753),(1400,8560320698775479427205),(1401,89464680070535919931039782),(1402,13134545706772720951337),(1403,1013430876867526815),(1404,8412697195593711812805),(1405,8892344063958369771673),(1406,1126024165750956215),(1407,10920981455571303841800),(1408,1044961022799618212),(1409,75262384554053699334561942),(1410,9334881264245931221125),(1411,3514697),(1412,1085494517682479270),(1413,633901772974222057194032382006),(1414,1384535),(1415,1531279404817883209),(1416,100067638763572),(1417,810733700538114069),(1418,12080046132),(1419,12215287860),(1420,1535796199994204252),(1421,1715922041267847188),(1422,1080989268317118505),(1423,113260906135695),(1424,99135643779503741924089881),(1425,549700692219197857197899096214),(1426,117659824807988),(1427,8855464086055177527368),(1428,14362329143),(1429,136904768299161),(1430,89464347903039054343880729),(1431,8412616116498780954676),(1432,8412616117598292582454),(1433,8855473082259450224692),(1434,89464679944432381115809817),(1435,846777897297813668),(1436,31435797822528365793714184),(1437,981897982156111924),(1438,99136086501361510953328648),(1439,99136086609449551411879943),(1440,99136086609449551411879961),(1441,981897982156251301),(1442,3547445),(1443,8449437548707872874653),(1444,136904768413877),(1445,1121496924677243028),(1446,8523395679379461947524),(1447,64382089111547529435299997),(1448,99136086627470547662479430),(1449,1157562001888608368),(1450,76472970819332340091953300),(1451,1531279404348022804),(1452,60148044490977614657822788),(1453,10920981453922841731110),(1454,8781695141208258961583),(1455,1121499673590669445),(1456,7379454324941129851014),(1457,828761849185280148),(1458,15302312036),(1459,139104932995304),(1460,8560329705973257527431),(1461,1085494518957596873),(1462,1121499673590669476),(1463,756683907134595081),(1464,1121500773102297238),(1465,9335097462319832473764),(1466,101167352012950),(1467,1337624618223345684),(1468,102767402575407293557022740),(1469,1531277205324800068),(1470,16912449623),(1471,16913186940),(1472,6715317487940734992405),(1473,12080308276),(1474,14362771508),(1475,12214526006),(1476,14362787894),(1477,16107044951),(1478,16107880560),(1479,117659959025718),(1480,59847953106111429574983815),(1481,11275001896),(1482,14227791956),(1483,101165338640405),(1484,117661972291668),(1485,122060220833942),(1486,1531292598487195668),(1487,14362673192),(1488,11274739752),(1489,1711436585461653596),(1490,8560320698775009263749),(1491,1135044011403051232),(1492,131957435981998),(1493,208915598770229),(1494,89464237222577360865640456),(1495,138552827437180),(1496,8117526762517597233299),(1497,7674638263315883761806),(1498,138552827412535),(1499,8892267487367984693388),(1500,119688268305299409180672066),(1501,7674633757517367353480),(1502,169335864131637),(1503,117659019501608),(1504,89464237222577360865640473),(1505,1126024165952250003),(1506,13422485576),(1507,9335079443514820132892),(1508,9335047906772287815708),(1509,14020088508101866258461),(1510,8191286701271551254663),(1511,1387177408666705956),(1512,136901614051380),(1513,1121528813467402409),(1514,4868332964281059952613237246247048),(1515,1121528813870391480),(1516,125358687903844),(1517,15302574180),(1518,1080968925809016990),(1519,14363033684),(1520,136904768413849),(1521,100066162368542),(1522,12819210398),(1523,1044962122512515238),(1524,1121523316177813670),(1525,963857191877664901),(1526,37783101282028116576272420),(1527,1135012122142802076),(1528,1013428127752904902),(1529,123709756727494),(1530,633901773527669423098173825172),(1531,118210789040275),(1532,136904567234744),(1533,562996686692261913),(1534,9334975842585274433676),(1535,896317493198864519),(1536,828761847171096613),(1537,1121528813467541688),(1538,32644834507266018540814344),(1539,8117414164280978415764),(1540,1153058409979240617),(1541,136904701452472),(1542,131951059410985),(1543,569517405582540486678446145689),(1544,569516195697485668369336287366),(1545,101166278189191),(1546,828761849185116293),(1547,11363757328497979400212),(1548,37782658488106155097006109),(1549,1153060607928934601),(1550,1153045214095081631),(1551,968375087236669593),(1552,1153045214095081679),(1553,1153054010859249871),(1554,1153045213625295005),(1555,1153045214363574429),(1556,905324690708570245),(1557,1071983720074371111),(1558,1040455766186188839),(1559,576949881706115761722038304918),(1560,8301958157414907936913),(1561,3481957),(1562,101165338640517),(1563,136904701681848),(1564,9334881263145278742681),(1565,8523251547150365376687),(1566,8707854109071897624645),(1567,75564874335441879278280861),(1568,846777897163235461),(1569,4706034071859358359526735292186756),(1570,626464157218722869561510830228),(1571,1035937873579024425),(1572,76473745654667421163258044),(1573,1044962122310688903),(1574,959382182505652377),(1575,37783101313563760603562032),(1576,8523233532201361793186),(1577,9335174024612942618777),(1578,1085494519158849702),(1579,8449626707038779580580),(1580,33618195383758859511485768336414239308130097111057),(1581,6789226075723526119559),(1582,8523224525002509566087),(1583,1080943083862237225),(1584,549700692145365843257385468049),(1585,1157564208629399648),(1586,1139547611097014425),(1587,1135011021691650204),(1588,8449437547608159715461),(1589,1076461478293684399),(1590,828762948898250902),(1591,314470925933311835585707646984),(1592,8560329696077853819015),(1593,8191183131675536384150),(1594,1026930674659663941),(1595,8892344050210917417096),(1596,309519165997544756919495245870),(1597,1080961229026295973),(1598,8892371098750475092104),(1599,792725353370058887),(1600,1153060606586691772),(1601,8855337958878606925848),(1602,1139534415078768788),(1603,8892375604550803497161),(1604,1071984270167023814),(1605,959382179284066437),(1606,828762947421675668),(1607,5192923325414011220622115417260184),(1608,2031703),(1609,12214329375),(1610,1135017067729715261),(1611,1080973869852729385),(1612,1130533264211607716),(1613,9298185943824139460677),(1614,125355601207437),(1615,136902688039081),(1616,1026930674659958889),(1617,98966516506685),(1618,9445818456959444811983),(1619,7859263343234412232836),(1620,1661896989560578108),(1621,6752265019837868179496),(1622,6752319063033396625460),(1623,557137400726875964603970633879),(1624,9445872506201682968733),(1625,860283745827127432),(1626,846777897163571333),(1627,139104932995303),(1628,564567155771016743521914953876),(1629,99136086640987943144554504),(1630,1080994217999302821),(1631,1139540462862303411),(1632,626470203840253960698702569617),(1633,138003139313814),(1634,1657386792460812336),(1635,1153045214430568593),(1636,7932901679850289528979),(1637,968373436358566035),(1638,16643981367),(1639,59545574077252983581696132),(1640,1026918033095172228),(1641,1026932878649893029),(1642,1139527817807437981),(1643,10469974044),(1644,14362288214),(1645,7674777890300112208007),(1646,12101960436988187844616),(1647,995412079304810661),(1648,9150589481488032718968),(1649,136354877923448),(1650,3837377668280903565332),(1651,119860593524862),(1652,7674750854955835465861),(1653,186931808477204),(1654,6383334645262242160775),(1655,1049450876786745509),(1656,7932924193449842868350),(1657,1121528813735829657),(1658,208924121587772),(1659,114857251049340192068108348),(1660,1878069771674361948),(1661,138553901154425),(1662,564567156693471051244407005341),(1663,968387732626989206),(1664,74961555258889419034435704),(1665,9150553421901131186296),(1666,131957436039345),(1667,1040453574143418569),(1668,16912449657),(1669,208915598639163),(1670,1026940575633997924),(1671,950360688592978068),(1672,1139547610023370905),(1673,8781695141208057897161),(1674,990910129817288852),(1675,99135754491495030974652441),(1676,122060220457095),(1677,108312969494662),(1678,15033417757),(1679,633901773527669425846952894612),(1680,1040449725718405270),(1681,22079807592),(1682,7932955736241568268447),(1683,118207567093831),(1684,1603340298196131908),(1685,76170591758968490734878868),(1686,8892262985418564313228),(1687,8892371093253319286929),(1688,65894390187793823386845316),(1689,126458199482454),(1690,8892375605650314944687),(1691,16644751542),(1692,981902380337037398),(1693,9335169515514481582200),(1694,31435797858550565071781896),(1695,8560329699926614810760),(1696,8892371093253386739848),(1697,9150670547930928717944),(1698,7674638254518985408645),(1699,136905372786872),(1700,1121528813870047413),(1701,9261292448533922095272),(1702,76171587928187214358814888),(1703,139104932995256),(1704,8412674679794329354372),(1705,968358042658701438),(1706,75264044833085625088704680),(1707,140754199961781),(1708,15301664868),(1709,126456052047926),(1710,8523224525002106986646),(1711,954862087519248519),(1712,5132068668962635908014202881851551),(1713,77380587633858430155210914),(1714,876599),(1715,15301640247),(1716,9187437916045448609925),(1717,16107044919),(1718,103366442377268),(1719,70126220933327874010955926),(1720,9297978721614351212598),(1721,1040449725516660871),(1722,1878069770600489028),(1723,959366236432547868),(1724,1878060425221546052),(1725,8892267488467496321164),(1726,1080983771162443888),(1727,7859209291242790887558),(1728,968391031363379333),(1729,1040453574143320214),(1730,968389382498754719),(1731,8560226109437932347527),(1732,75264155684704446714396840),(1733,626461136084909589234153734276),(1734,70126220951332925597876358),(1735,8892375589155761168519),(1736,15436070967),(1737,1884215),(1738,594281344819665938696702656648),(1739,8560293666731079549064),(1740,1044949476249747589),(1741,15435874359),(1742,70126110207823587592184006),(1743,959382182505652371),(1744,15436775508),(1745,126454307217436),(1746,15436316700),(1747,12214657078),(1748,15436529718),(1749,1884342),(1750,923348437818286213),(1751,126459139055716),(1752,138555311235258),(1753,999917328266616967),(1754,71335183677961894102401192),(1755,8117490733720443977873),(1756,7674638264415529607308),(1757,8892267488468435869836),(1758,8523224525002509770911),(1759,75264155698215245596508328),(1760,126458199531606),(1761,1135044011402985656),(1762,4624934147632545862865663305162900),(1763,131957436063918),(1764,1067478469435760772),(1765,72846488535441619373424808),(1766,936845489248256133),(1767,1013429776952729733),(1768,138555311210687),(1769,8117526762517462917253),(1770,1153045214564835529),(1771,67102983763327300746215558),(1772,139104932864184),(1773,9445872513900143747292),(1774,5192923331761425261500518847054021),(1775,68915560935102388437721236),(1776,37782916774054982498877460),(1777,569517405582639575214419263636),(1778,1013428127752511641),(1779,114856513184054455839531061),(1780,8892375604549394137252),(1781,6789226075723727536263),(1782,1711436585461653557),(1783,37783101295547712826540085),(1784,999917328870596761),(1785,131404995559591),(1786,828761847507329157),(1787,55314555042511816999641128),(1788,7932991765588678590617),(1789,63778253305456582278062212),(1790,1035950523265114246),(1791,69521167673658758919274630),(1792,968375087102369939),(1793,828749752879423623),(1794,6789090952341408063621),(1795,968375085223182471),(1796,1049447026616762533),(1797,101165338624135),(1798,68915560935102388437680260),(1799,9335178527112722612397),(1800,8892375604550803300525),(1801,9187550532977523703905),(1802,1085497268072390820),(1803,1153058409979617464),(1804,6789108968389319204997),(1805,1121526065091354820),(1806,6457112614357020278920),(1807,118211795796118),(1808,9187519006128649724039),(1809,77380587629366377950445736),(1810,69520245219352135872135336),(1811,1121527164602982497),(1812,8560329699926614810820),(1813,120960709206212),(1814,1031445275242807497),(1815,9445872506202488479932),(1816,968391031162069127),(1817,12214845561),(1818,13134590746619634556964),(1819,1531276106215890964),(1820,1126026915805282482),(1821,563012082606710825),(1822,120960574963845),(1823,9187528000683587739782),(1824,959370087072440473),(1825,71335183677961894706446504),(1826,9445818456959444811977),(1827,990909029500035205),(1828,9335137992517187502225),(1829,15033663614),(1830,8301967182757513912470),(1831,1491065),(1832,544759511306613043529272934533),(1833,1013430876867518665),(1834,13909313446075121041416),(1835,169330495365149),(1836,9187437916045448609949),(1837,70126147164355531113824388),(1838,1031441426750709908),(1839,8560329699926145007752),(1840,10604445793),(1841,9335178530960543547549),(1842,238048294379540),(1843,13134550210372281212969),(1844,8117414155484080029829),(1845,136904567087273),(1846,1153045214564835473),(1847,1607818055877165076),(1848,118211594543254),(1849,9187325324955051303060),(1850,77380144848956864352092305),(1851,140754200355017),(1852,117112082899092),(1853,4612140922126490574889),(1854,140752589652175),(1855,140754200436967),(1856,140754200355045),(1857,1013427027905642644),(1858,122060220809351),(1859,999917328668999815),(1860,999917328669073543),(1861,122060220833927),(1862,131957436178606),(1863,1819512527802261548),(1864,136905372795105),(1865,9335137996365948010660),(1866,574473397570472581674774593668),(1867,118211594215559),(1868,71637304344289428509073540),(1869,9335178530961348853917),(1870,206716307120201),(1871,65894242622850078675615876),(1872,169334790389813),(1873,1139528917520589001),(1874,1139527817807241369),(1875,1139528917520195737),(1876,8892375592454497796232),(1877,8560257636834548449415),(1878,8560329692229227577479),(1879,138003609215111),(1880,122060220211335),(1881,1013427028240867476),(1882,1013431976714674377),(1883,1031445275242733716),(1884,8449599694788474871961),(1885,120960574455955),(1886,999917328669024391),(1887,1013428127551135879),(1888,1040455223410417811),(1889,1031441426146336915),(1890,1013430876397756575),(1891,1139534415481462938),(1892,8523332621290513440921),(1893,1261089810957910024),(1894,1040455223679312073),(1895,7674750867053080682629),(1896,8781695141207319584934),(1897,1013431975909367965),(1898,13577312605488242302993),(1899,1135039063399170237),(1900,981897982155882520),(1901,136904701313193),(1902,13577312605488242360361),(1903,1711436585126035509),(1904,141303352131709),(1905,981897982156128310),(1906,111225861386504545709457449),(1907,140754200436937),(1908,139104932995273),(1909,990910129816969369),(1910,8892253978219175354504),(1911,8892362086054467592393),(1912,64987400661665223802036359),(1913,69521425950599287018160262),(1914,990910129817165977),(1915,1031445275377049801),(1916,824256599484973119),(1917,122060489285782),(1918,959366236768223379),(1919,9335137994715606622356),(1920,8892375604550803497156),(1921,828762948898177174),(1922,828762947891413139),(1923,70126147096801536703266948),(1924,8892375602350102446216),(1925,905324690440110215),(1926,905324692453400711),(1927,1135026966690889852),(1928,9298172442926567202940),(1929,716156463324659847),(1930,549711270947250233615007760526),(1931,999917328065290393),(1932,1139547611097530552),(1933,1013429776953188478),(1934,1013427028241260745),(1935,1022440824767094985),(1936,42041541452770861791971978035911262340),(1937,1139547611097129129),(1938,9150292209824074612856),(1939,1121496922798080148),(1940,1008928926910234782),(1941,1071983720276877513),(1942,136904701305001),(1943,9335097462319832539309),(1944,1031442526463664276),(1945,1121523314298642585),(1946,75264413961639477590433975),(1947,1139548159443050557),(1948,8412679160296561352741),(1949,6789090952341408063623),(1950,128452537627004172000083993),(1951,70126147164364328548991125),(1952,1531292599292960788),(1953,70126220951341722898841734),(1954,8892402627796626940069),(1955,1008926177124515936),(1956,8560329705973458739335),(1957,8560320698774741164228),(1958,136904768413865),(1959,1035947774888738918),(1960,1139547610023387289),(1961,9335047910074916995096),(1962,102767882208768708227858517),(1963,77380587593326032367927453),(1964,122060220588179),(1965,1153060608667254963),(1966,1884281),(1967,7822122094977765023765),(1968,824258249356419222),(1969,999917325045104775),(1970,999917329071923353),(1971,549710364806472495737670254724),(1972,8707908163811694452869),(1973,103915929854108),(1974,8560329705974398263431),(1975,1121498023382663192),(1976,130307229204685),(1977,1121524408776425544),(1978,990909029500002437),(1979,1071983720075411495),(1980,963883583378350217),(1981,89464348029142593159110664),(1982,7932928714643804045465),(1983,101165338615944),(1984,10330559516384411435016),(1985,1697870804890583048),(1986,8486502191235465855176),(1987,1130507972356915350),(1988,954875284611965077),(1989,8892344063958235553945),(1990,68916630855267512113897604),(1991,968375087236587656),(1992,1085493419445690537),(1993,229252201357348),(1994,1139534415213011140),(1995,120960709206149),(1996,1139534415213011077),(1997,1387177408263913492),(1998,107598235323379624643567657),(1999,89464347903039054343864345),(2000,7674552679528794226821),(2001,1035941177416278183),(2002,140754199961753),(2003,9150598493085333971064),(2004,981897982156013608),(2005,77380587539282836839481501),(2006,1013429776953188485),(2007,6715425574331791884309),(2008,59243416400319521383055493),(2009,8855247886883912065045),(2010,8412399899736201928725),(2011,828755250437587089),(2012,107599010140684363212816420),(2013,626464157218677831915835392145),(2014,860288145685758111),(2015,77380587552798587014054061),(2016,77380587633858429484122274),(2017,6678405983748827086872),(2018,76170628652454438862200956),(2019,702630817612669013),(2020,490279570148915054280358805576),(2021,6641507992001781465140),(2022,76471347316702669704560802),(2023,8264965591174996852832),(2024,8191286718314182787217),(2025,9335137992517053178015),(2026,824248351939559476),(2027,9150409306713055330424),(2028,616563963369094323334083297414),(2029,72544109506583723806933158),(2030,1035908187637710935),(2031,126455917830196),(2032,9187527986387922968628),(2033,136904567095465),(2034,75263934130086690006532220),(2035,80273342496855),(2036,6752224486341374673022),(2037,89464680079540369936924708),(2038,1121528813467394217),(2039,8191340761509711290518),(2040,7822243731756700311687),(2041,9335097462319832473769),(2042,8892375605650314879142),(2043,9150598491985956544632),(2044,9150598490336890331256),(2045,6420241645857810899091),(2046,1153054010859290769),(2047,1139543211977179281),(2048,74960189925075398150897784),(2049,229261395591253),(2050,633901772789696058665725083805),(2051,10470228065),(2052,6235688627930359955582),(2053,68914417101837637952241694),(2054,55617266207344130883035289),(2055,1013431426018943123),(2056,497707513021960159250187599924),(2057,5111761501465225093730987721425028),(2058,9335065932721306370076),(2059,1153060607929073821),(2060,1932099771653857353),(2061,15435874391),(2062,72541415930626955229036656),(2063,70126184003803232857030790),(2064,15301640279),(2065,74959267587872811111186552),(2066,74961702832839809687953528),(2067,15033172055),(2068,60150848751903525773131908),(2069,2535563671855448907461402672087084),(2070,6752310067929776644246),(2071,1153054010859290829),(2072,1121528813467279513),(2073,126454441107486),(2074,6789226075724599992467),(2075,37783101313563761207443516),(2076,37783101295547712356819004),(2077,1884247),(2078,837766848812695697),(2079,9335169517714511872120),(2080,1337624618693206057),(2081,990878239617548349),(2082,4888635188480499354405059534512278),(2083,76473745605086036437499958),(2084,140754199961769),(2085,702630816807034901),(2086,3726625148993387438100),(2087,107603142170822826023886889),(2088,8818584112558756847766),(2089,8301967182756440096913),(2090,9445854462108909502518),(2091,9187527987483609169974),(2092,42041541452770861791971978035911262343),(2093,6383316630863732703379),(2094,140754200338633),(2095,689133216293068933),(2096,9445746397716005118097),(2097,41543060570417834259477853543242899606),(2098,9335065932723455115348),(2099,8560320698774204096645),(2100,8560329705973257265287),(2101,74962108724252676436459620),(2102,1878056573507805204),(2103,8560329707621518287023),(2104,8855482117502895767718),(2105,4868370096436650122207210983530632),(2106,981897982156275784),(2107,8892407130847169839230),(2108,6715317451105015078933),(2109,1040457422299799716),(2110,1950114168015593513),(2111,140754200436965),(2112,123155772080153),(2113,71335183677961894102442152),(2114,1139540462795194525),(2115,16980516951),(2116,8523220018653901873302),(2117,15436529790),(2118,67102135271651103913197710),(2119,810733703290069013),(2120,10201579617),(2121,72543223797123918272233608),(2122,75263897128512151328915510),(2123,1139534415614607388),(2124,1121496923200757896),(2125,228702579818544),(2126,3726521559055132393513),(2127,15033417753),(2128,9445872513899338244253),(2129,105015575691437),(2130,616563357282479176532825481270),(2131,833265998702641177),(2132,8486204891529061244949),(2133,8412417914134711410709),(2134,136354877866039),(2135,954878033323925636),(2136,1153045214430716063),(2137,1026935627428962436),(2138,1013430876330598559),(2139,124809201172684),(2140,8486186877130551762965),(2141,16980279383),(2142,68010121088617062100770900),(2143,1031444175731146949),(2144,4462655056205404788154478449705044),(2145,139104932921569),(2146,9335174024612942618772),(2147,7822320253360564019209),(2148,75264155657681749908463764),(2149,136350046027801),(2150,936857034120347781),(2151,7674561686727914750087),(2152,76472970819349935096955080),(2153,3732342222062484112931456928784420),(2154,136904701190297),(2155,123157517164640),(2156,9335092949921024442455),(2157,1139537711398125655),(2158,120960977641668),(2159,139102919499972),(2160,72543408178985816348983408),(2161,950363987329343654),(2162,819735405523927127),(2163,77380587593335930254500013),(2164,819740898182479925),(2165,42041642864817066882996140408101372056),(2166,9335047916675745300606),(2167,8892339564757392293904),(2168,6641530511650326749316),(2169,5192923325111779743193311751872661),(2170,732933046185504256289761730596)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2607457,get4 s2607457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2607457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43de24a848919cd 0x438287cc69312f1 0x183c33250e18222 0x74c43b46658c1a) (w 0x17ec1df8418a1f7 0x43fe05587a8a1fb 0x3fa2880c5fb158d 0x17544bc4fe98286)) (q (w 0x110421e8594a207 0x277a252c4a5220b 0x341d35103a206 0x27242e18978a20f) (w 0x44260888f068b87 0x442e20f804f0829 0xc92886c71f109d 0x1a6c427510f8292))) (q (q (w 0x444e08d87e6a223 0x32804c1012011 0x107a88ac4870926 0x3cdc456511784a2) (w 0x17bc7a44f379282 0x32f41834f498d16 0x2d8288cc6df197b 0x2d8606580c70092)) (q (w 0x443a88dc2bd1f3d 0x1b54721510f8462 0x447634989ae9c87 0x447e10583cb0b35) (w 0x26ba890c69b11f5 0x44964d191238d36 0x3eea893c69b13c5 0x161465d42af855e)))) (q (q (q (w 0x1dfc39e847b057a 0x42444d745858f9a 0x74c0ed87fea253 0x21dc0868962a257) (w 0x421c89489af03a6 0x39e466949638d3a 0xc24739868f189a 0x38243104cd38226)) (q (w 0x1b5c51084d70d1e 0x43640898cd306de 0x32444b1903b0d66 0x288419890d69443) (w 0x219a510cc91135e 0x7540e588151982 0x40ec510838d107e 0xe1c46f4a21a10e))) (q (q (w 0x111c88c4cc191f6 0x135c343868f1cc6 0x14d408c837119aa 0x40ec1c6900719a7) (w 0xff461687f699ab 0x1ce43bd87c914a6 0x27cc79b4c2d88f6 0x26f448c82bd185a)) (q (w 0x1a2c1d5869d16a6 0x334c75284d70d0e 0x334e35f8535021a 0x5ac0b2807d2039) (w 0x43ea739ce0321c2 0x2e4c58e8cd30d3a 0x421c5108cd52076 0x258e5e28c9112c6))))) (q (q (q (q (w 0x43148798c530719 0x258c81d86e71bb2 0x24c2510cc9112c7 0x50451b4b938d3e) (w 0x9661938258978b 0x314e1f385ef0b61 0x19964e5847b0cc9 0x1e12669cfa30645)) (q (w 0x3356009800d002e 0x1d7279bcbab121d 0x12b4271475d93f2 0x421e1af890ea03b) (w 0xaf44b7860311e1 0x16dc4e58cc50cca 0x331634d89be8ccb 0x14fc37150c58bda))) (q (q (w 0x435e19189d106fe 0x14fc4df85a709d1 0x436630786e30d36 0x157c0da839d1f45) (w 0x2bcc27284e71366 0xc7c448890f0d1e 0x43641bf838b16e2 0x23c415e90d70426)) (q (w 0x1f1c3a08a0f218a 0x2f844e586650fa6 0x183c7a88d4f134a 0x2522332c3310282) (w 0x26cc4e587bf03e6 0x23c41ce85fd0b46 0x169c71f83f7137e 0x3a5c2db83d508ca)))) (q (q (q (w 0x1a3c5f084e509ce 0x183c5b8831f121e 0x168e10983310282 0x12b469483b11305) (w 0x302c61789b312de 0x16dc34d89bf186e 0x183c37187fb13e6 0x1efc2b28f368f7f)) (q (w 0x183437187fb13f2 0xdfc19881410c1e 0x19944e985a30632 0x2f842d38cc48633) (w 0x50418c853f09d2 0x435c3ae87fa8633 0xc6419082d7121e 0x183c198866513a6))) (q (q (w 0x1a4c4e743198282 0xc6649583190b47 0x275a307c4ad14bd 0x72c43646658d26) (w 0x168a3aec5770ace 0xc64422875d0dce 0x1e123aec99513ae 0x36cc1f08f591b32)) (q (w 0x21b61d88d288f7f 0x33124a4c64f1911 0x1efe24287bf0bd6 0x2d2c587820b1365) (w 0x1fbc070890f1472 0x183436189eb0f3e 0x19c2ef89b293d7 0x118440d89cb0b5a)))))) (q (q (q (q (q (w 0x140c2ba848d0916 0x1a2c0a7878513d6 0x407427184e91306 0x3d6434d89bf07da) (w 0x273c4e987bf12de 0xc64422875d0d26 0x1d76495899513ae 0xf1c1e5851915f1)) (q (w 0x32bc3c28e3d0782 0x12b45cd901d1d16 0x3d3447847bf9192 0xec44368b210b6e) (w 0x331240dc7b7150a 0x206c4b7c96f07ce 0x272a40dc7ef07aa 0x23c42e5832f17a6))) (q (q (w 0x2a143db8b2110da 0x2d7c843486d8762 0x21b44b748f186a6 0xf544788cf50fde) (w 0x6fc448486d93a6 0x21b643684e9029a 0x2744195881b1e6d 0x1e140a78d1909d2)) (q (w 0x274c7ac860d10da 0x53c5a68cc49037 0x1e167ac88c90f0a 0x112c22086ab0ae5) (w 0xbc40f5859b0b32 0xbc6195890f01e6 0x2fe44e88c371f45 0x2d14178486d89d2)))) (q (q (q (w 0x243c5d5835f0fea 0x33541e4886d0656 0x53451d8efb0d16 0x26cc3c281bf1122) (w 0x3d643df89831036 0x21142d189d30c1a 0x24ac4ca89d70632 0x14ac66a42f18eba)) (q (w 0x1b9c2bb45a38a36 0xbc42d18665139e 0x6fc42242f18eba 0xc6417885591122) (w 0x2692178c99513ae 0xe2c37145a383b2 0x211417885a28c1b 0xbc64ca89d70632))) (q (q (w 0x3d1218cc5eb0b59 0x98421484930cba 0x199634f89ae8b47 0x71c440475d924a) (w 0x1e4e10a87928f0b 0x904330866308b5 0xec02080450aa2 0x1c0463c86fd0f4e)) (q (w 0x198414c445b8e8a 0x4b401d80410482 0x1a7c18686a508b6 0x14240c287430f26) (w 0x1dac1248bab0d8e 0x2b744fc876513ee 0xba40f881ed0ed2 0x1d9c53382eb01ce))))) (q (q (q (q (w 0x2eaa01dc2bd0736 0x21ac2bf85970c32 0x33d40f5803b10d2 0x299c84e86ab05d2) (w 0xe6c351876713f2 0x279201dc901057a 0x55401d80418d3e 0x6e443b403b97a2)) (q (w 0xee01d869f025b 0x6164d686eb13b9 0xec33286eb1ad5 0x15d201dc3371742) (w 0x6ca14cc5550a32 0x129c0ad810121fe 0x1554257857509a2 0xefc1e283cb217e))) (q (q (w 0x165434584ce88b7 0x31e44c6845308b6 0x92428185090a2a 0x142630c89df02aa) (w 0x165c4cf868b1bc9 0x2d1417481eb0d4a 0x186428486c70fea 0x226c1c0838306fe)) (q (w 0x277c71d89bd070a 0x15645cd4381870e 0x2634352899f0276 0xe1c44d8b451cae) (w 0x44242674383870a 0x156c324450989ae 0x73c412850908b6 0x1b242818515131a)))) (q (q (q (w 0x26f41c083830fea 0x226c37589df1c76 0x21dc66089af13ca 0xec1bf8387070a) (w 0xcd419886ab066e 0x15d201dcbd11202 0x333a1c0c55b08c6 0x6cc26884a7019e)) (q (w 0x15542578575035e 0xf141df8381217e 0x98485143818796 0x15fc5d586191b6a) (w 0x1a6c3b3892913f2 0xaf449a837f0736 0xe0e46f8e3b124e 0x216a1c0c3810a11))) (q (q (w 0xf2c4ff445b9542 0x16721c0c5090702 0x30c1e5802d106a 0x414c058815d13fe) (w 0x15c477181cf1016 0x24841c085190a4a 0x216c453890108b6 0x24cc4978e3b124e)) (q (w 0x6e4440438191be 0x1bac49783830702 0xec42d8933124a 0xcd419886ab066e) (w 0x1fda01dcbd11202 0x71c42843818bb2 0x116e01d838383a6 0xfda231c1410649))))))) (q (q (q (q (q (q (w 0x154627284e70abe 0x192630d85cd0ccd 0x16bc2d6805b0465 0x198e3a882ea8cc3) (w 0x393a332c51b0aed 0xc5c2d747018282 0x1d465c989e28e87 0x33623b2c69712f5)) (q (w 0xaac1c947a78d2e 0x79c0f486908727 0x7540df88008f7f 0x211602d83249037) (w 0x21b64828291120d 0x36d2448c3e109c5 0x2242478c597050a 0x36641d348918aae))) (q (q (w 0x22446d98f5912df 0x260e2ab848507c2 0x15fc2da81e518a1 0x2dbc03288e49367) (w 0x272e2ab8dd4937f 0x3d3c1d18d31148d 0x4c00b800d1afa 0x27ae14888b493a7)) (q (w 0x27de69c829112b9 0x27fe271868b0b69 0x297e22e801307ed 0x5c21a83a31f29) (w 0x12646e7895d0026 0x2bce2ab8e6c9543 0x542332c5530cc9 0x1b6257cc4e70ab2)))) (q (q (q (w 0x13dc2b14ba19986 0x167227bc4e909ce 0xe8a628c3bf0bf6 0x287263cc14f028e) (w 0x3f5c1924a1d86ca 0x1bcc3704c8985ae 0x15fc2ef85ac9983 0x20240458902998b)) (q (w 0x42fc29284ce999f 0x33d63478e7899ab 0x12d416f814701bd 0x34a634784e29a33) (w 0x35ae1d283a709c5 0x24826d9c38704e1 0x31626eac9230522 0x1bac6ab4c5988fe))) (q (q (w 0xc8460988b29c7f 0x2e544bd814115b2 0x33da459c2d70662 0x1afc1b282ef144a) (w 0x33de2ef859885df 0x227c3a9886f0b09 0x239c2db833101c2 0x25f445989050bda)) (q (w 0x261c2f589651ea2 0x38ec4c545858bca 0x17b44c388e70b0a 0x1acc45989050bca) (w 0x30dc4bf45858662 0x25f22c2c3310b0a 0xbbc4c58f51038e 0x17b44c388e703e6))))) (q (q (q (q (w 0x38445989050bca 0x2dc4318139110e 0x161461b897f027a 0x3c9c19886b30662) (w 0x2dc0a08b98816f 0xd7c1cd40b7931a 0x2de05b8da085df 0x16160f281e90b61)) (q (w 0x39fa437c8b907ce 0x17c472d489f8dd6 0x368634f87d49167 0x540058011183e) (w 0x307c1988da0983f 0x236c008800b002a 0x396e35187d4983f 0x307c45c869d11b5))) (q (q (w 0x3f6c5f44c1f91a6 0x307c4164e978bbe 0x38563138e14983f 0x1ea279bc69311b5) (w 0x447a14fdb8d26 0x19227a1c1e903ca 0x78c2cb50878e3a 0x37f427350a383d2)) (q (w 0x37f625681411eca 0x166a862ce79079d 0x12cc21a50d78c66 0x3ad62968eb4a1b3) (w 0x307a4eac0e913a9 0x11a40d64c1f9e6e 0xfda6ebc4e91bae 0x17cc563440f881e)))) (q (q (q (w 0x2a6a870c1e903c6 0x11741fb4a25944a 0x15362a6856a9537 0x43ce1a9835f1ad9) (w 0x2c060f481e31601 0x362a87fc1d9183d 0x542da83ed21b2 0x7a40f280110016)) (q (w 0x1f54692887a9b17 0x79c00a83870716 0xdfc0f280110016 0x442619590e4a1b3) (w 0x15aa4b1c96313d5 0x10c435e44c7898e 0x4466079904c93d7 0x256a30ec61d0d85))) (q (q (w 0x540058f379e6e 0x22a4540512d8022 0x44be34a87e49153 0x1b12898c69b11b5) (w 0x44c43f251338eae 0x44d629484d6a263 0x7a40f2865f20e1 0x10fc2bb507184d2)) (q (w 0x22d41d88c04a26f 0xd4c1b183071aee 0x1ac00881e303ce 0x236c86c8271183e) (w 0xaf430d8e3b1146 0x301624c857c84e3 0x5460f81d5100a 0x22f429580110016)))))) (q (q (q (q (q (w 0x22dc2be5139a1fe 0x1b9c89c8d8a916f 0xf542d2827111ae 0x1e1c2f5878d0b6e) (w 0x3a5c3c590710bda 0x7a413490ff117a 0x2c00a865f03ca 0x371c61042718022)) (q (w 0x16d437382690cb6 0x15f22d2c1e503d2 0x2b347654c219b8e 0x342c1a98745060e) (w 0x85461085030d92 0x79c32f8d570faa 0x2324455826903c6 0x228c30d90ff117a))) (q (q (w 0x1f244fc87271c76 0x1d0415b8063165a 0xaf432186490fa6 0x1ac008800b002a) (w 0x43641cd4063983e 0x18c35588db21e6 0x235c32487d30eda 0x9c42da86430b4a)) (q (w 0x17b43c68787057a 0x1e2c83885b70bd6 0x7a40f2865f1d2e 0x5487f88bd04d2) (w 0x1922031c0110016 0x43cc15e879b1436 0x16142f686ab0f0e 0x197c3738ba911ae)))) (q (q (q (w 0x5487f88bd04d2 0x85632180110016 0x38ec35891091145 0x85403188b90f0e) (w 0x7a41348e970f16 0x2c00a865f03ca 0x289c87242718022 0x18c45c82711fb2)) (q (w 0x9a474b878b042a 0x5432f81e503d2 0x258a10ac0110016 0x85446b83951fb2) (w 0x794008865f1d2e 0x43fc45e826903d2 0x1efa10ac0631172 0x5425d84b90d7a))) (q (q (w 0x4641bd427184de 0x79c1318d6d060a 0x79e451826f03c6 0x1e3c0f386ab0af5) (w 0x119446b8e3b04e2 0x1e2c4b187870862 0x17ac2f683f508ba 0x8542d785b50bbe)) (q (w 0x7a40f280631172 0x2c00a90ff117a 0x32a433340638022 0x79e30d85b90c8a) (w 0xf34224843d0195 0x54031913083d3 0x22da031c0110016 0x14642bb42158a4e))))) (q (q (q (q (w 0x1a5c4ad42638aa6 0x1696801859a84e3 0x3cda322c69912b5 0x54005801100c6) (w 0x1efe24f8af680c7 0x256a455c14d18c1 0x4ec53c48b78d26 0x139c0a08da09193)) (q (w 0x3f6c4ad49639db2 0x289e0318d6a9437 0x1ea444181bf12c5 0xe942198a270ab2) (w 0x18c1d3842b085e 0xe9c1d284e692c7 0x71c76c8a8900c6 0x10cc4b18f4703b2))) (q (q (w 0x1364031842b085e 0x1b84844836a92c7 0x17b45184a279eb6 0x1876289861c9463) (w 0x29e607280f10e05 0x16c42d682a70cb5 0x30860358f809513 0x34e2685c50d0ad5)) (q (w 0x10ac21789630d2e 0x251a6b6c0630866 0x38ec6868d8b8bee 0xea432f8d6d128a) (w 0x10ac21783a30866 0x133a6d0c6bf00c6 0x38ec3c54ecb8a52 0x1e442dd89f69e6f)))) (q (q (q (w 0x258c1d383a31b42 0x18c219842b085e 0x1e446c58f369b43 0xe8c1d4865f13ee) (w 0x10cc215842f12c6 0x1d5c5d14f3780c6 0x1afc6c5878b03e6 0x38421583a90cbe)) (q (w 0xe9c267850309a6 0x1d5e79b80630746 0x14d47c0c1d30031 0x3cdc26787570f22) (w 0x36847a383a70746 0x18c219842b085e 0x41d44b18d3904e2 0x18c215842f0866))) (q (q (w 0x36866b6895a8eaf 0x10cc4b186a11a71 0x3cde031842b085e 0xe9479b8fc921c9) (w 0x10bc21989631a72 0x1e1c7e4c0630856 0x1a9469c47578eae 0x10cc215842f12c6)) (q (w 0x35343484fd980c6 0x1f5419582d71a9b 0x35b44a28d8b1fb2 0xe9c1d183a90cbe) (w 0x10ac217843320ea 0x3f243ab883700c6 0x1a6c3d44d6d8d7e 0x3d1a7e4c7e51b17)))))))) (q (q (q (q (q (q (q (w 0x16ec6bb87e7039a 0x1e444fb84d3189a 0x258c1d383a31ada 0x18c215842f0866) (w 0x43923abc757106e 0x10bc4b18d391462 0x3f7403184330856 0x10ac21789631a72)) (q (w 0x3892518c0630866 0x1a446e886bd04d6 0x1a943ea832b05ae 0x35326b6c3a90b3e) (w 0x353619582d7186e 0x1c843c589f91795 0x1f546c6812b0bbe 0x35dc6b687e51a9a))) (q (q (w 0x134c281879101c2 0xe941d484cf0b76 0x31343f38a310f0e 0x34e43ab83a3074e) (w 0x10cc215842f12c6 0x7643f345bb80c6 0x3d1c1d183a7189a 0x10cc215842f0b76)) (q (w 0x3cdc3f245bb80c6 0x1af42ef8d4a9797 0xb5c3488bcb1512 0xe941d4865f0656) (w 0x16ec4fb8a31074e 0x10bc215843312c6 0x258c69c90e500c6 0x18c219842b085e)))) (q (q (q (w 0x2c3658687868b77 0xa2c2cd8283180d 0x1e4471d8b0c9797 0x10bc4b18d390522) (w 0x20dc03184330856 0x177c4a34b0d8b76 0x3cdc3f28b0d1a1a 0xa441d183a90cbe)) (q (w 0x10ac21789631a72 0x315a586c0630866 0x38ec3c84c0784f6 0x2a242ef878b1442) (w 0x197c3d4869b0fca 0x20dc1fd83a50752 0x1e1c586878f0b76 0x10bc4b18d391462))) (q (q (w 0x1d5c03184330856 0x156c5e647579b42 0x2c362ab8e849463 0x5a5e6c5531d09) (w 0x15fc1f6869109fe 0xbe41a6859a98af 0x3bf4258834e869b 0x234c7de8c889a97)) (q (w 0x297652e899a9913 0x10626a6cf4b128d 0xa1c220820d004e 0x134a20cc9470b2a) (w 0x43c3e74d6d8222 0x4f43e74d7781fe 0x44c1814da18266 0x3d2e03a90ce9e6f))))) (q (q (q (q (w 0x17f47b98e3b13bd 0x1a844cf4fd987f6 0xf8c1f089c92007 0x41c628c852519ce) (w 0x36762f583e31b39 0x33be73c8cef09a5 0x4366246849919cd 0x1ab2226c44d1401)) (q (w 0x282c34384471bba 0x3902500c4d109ae 0xcd46ef4a0b866a 0x1ea217aca0b05ea) (w 0x1aca6eec4b11c16 0x82c6ee8c4d1c12 0x282c141833505ea 0x282e8628c4c85eb))) (q (q (w 0xbd42b2825302d5 0x24644c6871f066a 0x1c7e256900285eb 0x3b6c4e486031aa2) (w 0x377619986b30666 0x1a8c49a8a512005 0xbdc3d48edb1392 0x7fc1998ddd020e)) (q (w 0x3fa458141ff8402 0x7fc4c6420191b6 0x21da0ffc9e31232 0x1acc0e58e09226a) (w 0x213c4f181d9135e 0xbfe17f82f90506 0x7824a4c3ed1291 0x786130827b050e)))) (q (q (q (w 0x29464f182f52121 0x5cc85f90d91d89 0x135c0ce8199193a 0x226c41285290232) (w 0x72c0df81d510ee 0x37762568b289607 0xbfc5288b03135d 0x246417a884f03fe)) (q (w 0x23620ffc98d13c6 0x279415e85d906be 0xbd637586e713be 0x277c1af82bd1571) (w 0x38bc2db85f113ca 0xd7c55c42ff8d5a 0x277c4f282bd0bb2 0xa0c17f86eb0dce))) (q (q (w 0xc4108820d050e 0x23ec17281eb01c2 0xbd603582f485ff 0x164e01a85930421) (w 0x164c26b85290f65 0x1ac17f82f50d5a 0xbd647d82e503d6 0x135c75b80350421)) (q (w 0xefc7838e2c85ff 0xbfc01882110bee 0x36641df821085ff 0x23ec7ec9071082a) (w 0x149c4f285191e36 0x213c17a897905fe 0xbd64f1912905ca 0x3c1a17fc0351409)))))) (q (q (q (q (q (w 0x17c40f048d9877e 0x444013816a83c3 0x236646c8e5c940b 0x29462c189791ee6) (w 0x2ae64cf86a51519 0x2d4c39c835f1f25 0x1c4610d8711047e 0x33bc3478deb1821)) (q (w 0x17c388893517c2 0xfec1ec8ab902ce 0x27240f588db14a2 0x23ec5028211186e) (w 0x43b21ecc99f05ca 0x119426786f109e2 0x139c5cd85930be2 0x8446a984ad0d66))) (q (q (w 0x21dc1ae90d28b27 0x277c55c810d057a 0x7ac2db85f107b2 0x23ec50285930422) (w 0x1ac435982e50ace 0x2794658887687b3 0xa0c5de835f06ba 0x164e172820d050e)) (q (w 0x7844ef82bd1fd5 0x86c2c987530e7a 0x23ec0f58e811392 0x786172820d0422) (w 0x3de42c9c55d1df5 0x312c8288d8d217e 0x2d4a388c3bf0afe 0x43432f8877152e)))) (q (q (q (w 0xcc482881630cb6 0x389c35583310e22 0x386c0e3889b0262 0xa1c0f086a31392) (w 0x7ac108820d04c2 0xf64198893505ca 0x294671d89e48e23 0x44401a8ddd09a5)) (q (w 0xf6419889350e22 0x149c17f81e087b3 0x7861ec89af0dce 0xaf45028a8d21a5) (w 0x1bac2db835f13be 0x3e945f0833113ca 0x23ec0f589351ea2 0xbba388c3d9135e))) (q (q (w 0x227c4ef8ab9857a 0x324c3b386a31392 0x3794174889b14ce 0x27944cf835f095a) (w 0x1c4418581e10d4a 0x23ec17a83d9135e 0x5920f0c9e303d6 0x4c609881692012)) (q (w 0x2a3217ac3371409 0x38d21ecc1670d46 0xf6430d80e11cde 0x2cac2fc8253137a) (w 0x277c4f2835f05ea 0x27240f58bd31bb2 0x24d2129c3371db6 0x71c4d742f58d46))))) (q (q (q (q (w 0x7844f1889b04a6 0x4c6088813084a7 0x180c098871f19dd 0xcdc76d89c91656) (w 0x4c60f089e304a6 0x33b43d4810520b5 0x14a457b8b2884a7 0x2f3459443d9935e)) (q (w 0x12bc26881050f52 0x80449a83d921b2 0x209429482ff04a6 0x72c0ea89af10ee) (w 0x134a100c84f03b2 0x94e25680350062 0x7fc0f081310401 0x213a0f0c98d13c6))) (q (q (w 0x226c0988201837e 0x806100889a8263 0x26340ff81e10261 0x348406687a88263) (w 0xc47278f5d1582 0x23ea0f0c4ad1e62 0x170c2ed857f1eda 0x3d720ffc9790b6e)) (q (w 0x80c3d443d99ae6 0x25e42ed81ff11f6 0x9cc1a5832483ff 0x34d416f8bc3044e) (w 0x23ec0fe8e33028e 0x440c0ff85db0afe 0x16dc46d89790b86 0x4c44c686a903c2)))) (q (q (q (w 0x7fe0e6887683c3 0x170e4c681190f65 0x7ac07082ed1231 0x170c0f087e3168a) (w 0x12b41ec41e1909e 0x7840808d530f52 0x786098898d0062 0x139c2788465217d)) (q (w 0x138a2e1c4ad169a 0x393a388c5ad08d6 0x4c446d871f98f2 0x78425684d3006a) (w 0x11ac2744a67931a 0x349c2b54a8d88ce 0x170c7ae4b0387fa 0x134c268803514ce))) (q (q (w 0x7844c684ad11b6 0x148443b41e18262 0x2f4e0a38cf094cf 0x32608d0691b19) (w 0x213a658c5330a42 0x2fc2380c1d90e02 0x14640064bf187da 0x393a678c2ff0a4a)) (q (w 0x26bc5f88cf117a6 0x2092380c4ad0e02 0x1c047ae4d27818a 0x213c7c68e4e8e03) (w 0x4c40f0821103b2 0x37764c68253131a 0x12b4678855709c9 0x1ea42ab8e869bd7))))))) (q (q (q (q (q (q (w 0x149428c810719ce 0x37ac10884cf09a6 0xf643d44deb895a 0x84425681071c13) (w 0x37744d78deb006a 0x26340f081310e02 0x146450a8b428423 0x8442688e791aa2)) (q (w 0x37744d78deb006a 0x263425681310e02 0x28dc7ae421183c2 0xd42568d51095a) (w 0x1c0601a88db0e3e 0x41442781b710ed 0x139c1f987a90202 0x226c3808035095a))) (q (q (w 0x263409881e11eba 0x213c0808e08836f 0x26340f08701095a 0x427a0f0c131006a) (w 0x7847ae8b4d0ab2 0x4c401a88db036e 0x4c446d80350e3e 0x7865fb8e4e836f)) (q (w 0x21dc4d78a9713c9 0x339c08285250a62 0x24641f684f10f52 0x173c27384e507b2) (w 0x133c0188e4f17a6 0x3d7425681eb09a6 0x1c06292902e8b9f 0x4c410881b70b9d)))) (q (q (q (w 0x3540ca41b7931a 0x3ac60b4211819a 0x1c7e2588d9e8b9f 0x267a54bc5db1f3d) (w 0x4c40db8b438d2e 0x65c1a2819c8263 0xd1621b83b6836f 0x6721dbc1f319c9)) (q (w 0x166c1e6802f0066 0x3bea21bc6df0d0a 0x1bac2b94c178aa6 0x15fc67b4d9f8916) (w 0x37765a28ace99ef 0x157485f4deb8fc6 0x38be1f38a469c13 0x21da6b6c3c11ad9))) (q (q (w 0x14842684e35821a 0x21dc75289e49c83 0x44d2743c35f06ba 0xa6c5c84eb7821a) (w 0x2b0e0558ac51586 0x3b16258810709a1 0xc6e2bf831b1989 0x3dce01880d10749)) (q (w 0x27927b3c5591ecd 0x134a7bcc9af1bb2 0x1a747bc48f391e6 0x3f944aa899d0ace) (w 0x376408881010f22 0x159c34f8f7892ab 0x13440148ca69ef3 0x14a475b8e0b02d6))))) (q (q (q (q (w 0x32340dc8898994f 0x24cc4aa8ca710ea 0x25566ec88d71ef2 0x104c06b8cef0c41) (w 0x594705816b0746 0x382c1d34413989a 0x23ca209c4130962 0x104e2098a051a1e)) (q (w 0x2454502c6931231 0x329e09a84e6991b 0x343e21484310a79 0x246275bcf4d1621) (w 0xf840064f4d8d36 0x3644b74d319a62 0x2a34388846100ae 0x389c2bf8be91512))) (q (q (w 0x11846ce405787ce 0xc6618c8a890852 0x2e124b7cc9f1621 0xf147414f79895a) (w 0x3e367a6890c9d07 0x146459d4f939d02 0x3f963c0890a9fb3 0x2cea5e8cbd10d61)) (q (w 0x23f27f4c499091a 0x39427f5c90d0d46 0x30da728c42d0a5a 0x400e7a6890d0d9a) (w 0x2f2804c10902c5 0x3d4458b505b855a 0x1aac5e84b17922e 0xae01580caa0d3)))) (q (q (q (w 0x202403e84a302d6 0xac481888dd0576 0x1b243f68904a063 0x2afc0b58ca30222) (w 0x186c15e88dd0106 0x1e8c2db90311226 0x1b26801890b162e 0x24146518b2f1bc1)) (q (w 0x1fb607081110212 0x1f4404847f189d 0x240c36686c902d6 0x140c485861b0fda) (w 0x400c3d185b7162e 0x24645eb8fde8d93 0x1b2636686c91226 0xaf465181e71231))) (q (q (w 0x1c80890031216 0x243430188dd010a 0x1b242fe89130bd6 0x1e8c8348b170f46) (w 0x1e8c2f58f8c83cf 0xd4c654866c8d93 0x20240ce82bf08fe 0x42430d807d0046)) (q (w 0x67405284a68fdb 0x15f473e83530e7e 0x2acc35582bd1b66 0x242c0aa87ed02d6) (w 0x2c5c3d185b72006 0x197c364890303ce 0x38f2052c9190212 0x2e8a0f3c1e71ef2)))))) (q (q (q (q (q (w 0x2cbc3d185b714aa 0x400c485861b0d92 0x2c5c0f389050a2a 0x1e8a052c0a510b2) (w 0x29446e89191fc2 0x79e2f28fde814b 0x24643d180a51226 0xb7c617840e814b)) (q (w 0x238441b84b517ee 0x2946568169195a 0x2acc5f08b250aae 0x2c5448c815511fa) (w 0x4fc09a8836881f 0x1b245a68fde8d93 0x3f40b246c99146 0x24643648b248f47))) (q (q (w 0xc62052c0a5081e 0xf9c51b80570d16 0x23f40a68f8d0bd6 0x21b477488a3162a) (w 0x21fc48b89030976 0x39dc7ef4057838e 0x15c48486e7081f 0x15e4818919122e)) (q (w 0x2e6c2ae8d3109cd 0x1b260a684ad1d46 0x2464451869d120e 0x240c02b89050672) (w 0x71c4844057922e 0x3f7c4818917072a 0x1b3448c805710fe 0x240c6058fde80af)))) (q (q (q (w 0x246202bc91900ae 0x15e481805712de 0x2c42366c49b1b75 0x3d3448687ed9e5a) (w 0x5146b5486d9232 0x4724b7cb4d0296 0x74c42c4abf800e 0x17645758b02962f)) (q (w 0x2bbc1fd8b2f08f6 0x241c3218e271216 0x15c43688dd1706 0x390c3698e6895d7) (w 0x386c2bf85df12de 0xeac597853f1d02 0x2a143d88b030ad6 0x2bac76e87cb0fa2))) (q (q (w 0x21fc753813b120a 0x228c0ec81c71062 0x2e0c48383fb122e 0x15c23d85d9162e) (w 0x2bae43688dd1226 0x23f41c385690dc5 0x20c2577c5df17c2 0xe1c47e4b0383b2)) (q (w 0x15a443f87152132 0x2cbc65d805f038e 0x2c0c7538aef120a 0x1f1c3e58a0f150a) (w 0x241c1fd89171dba 0x176448c8b171706 0x237415e805708f6 0x1841ef438790da))))) (q (q (q (q (w 0x11ec2ec8b511976 0x2d5c5598b968ad3 0x15a43bd8a290d3e 0x142c597874d0eee) (w 0x3a9c09d89050a0a 0x7640e3883110fe 0xfec48b890f11fe 0x246458b8b83120e)) (q (w 0x242c02b886d11ba 0xe1c321864b1c4e 0x244c2cf891915d6 0xce202bc917196e) (w 0x3e321c3c13b029a 0x1b9c10a405780ae 0x15dc2ac887e8a17 0x20c40e59015037e))) (q (q (w 0x3d34486838d120e 0x15c48480a50dce 0x154c7f44057922e 0x2cea2b4c5770afa) (w 0x15a428e8af30a5a 0x192e0e588588ad3 0x15a603388090ad2 0x41427383f30ead)) (q (w 0x3b2c52c8e3d18f2 0x2414256864b0a52 0x8dc30383390ad2 0xfec05288311146) (w 0x15a602b890b0cbe 0x237482485ed1fd5 0x15a67c986ad0ad2 0x3f7a38ac5ff1d21)))) (q (q (q (w 0x15a448989191cfe 0x1df63be881c8ad3 0x12b478e88911675 0x1fb63f689188f8f) (w 0x36fc2bf89831511 0x20da436c3e70bd6 0x53c0a3856f1b32 0x302c51b84e30672)) (q (w 0x21b418c868b0d5a 0x3b341f387c70fda 0x29432f88a30bd6 0x5345cd47c79206) (w 0x21b61f98e308fdb 0x2bae30d85b90b0d 0x27ee28689fb0ad5 0x19b2577c6191b69))) (q (q (w 0x92a15cc5d90572 0x16e2d685af00b6 0xd3c34884ff0d79 0x2c5e66a8b3a8497) (w 0x34427284f90d21 0x35c3484b97819a 0x134426984f30b86 0x35e2bf84ad172e)) (q (w 0x3f2a2e1c62909dd 0x305c5e684d11c7a 0x12b45f88b170a32 0x2f5e0a684ea962f) (w 0x25ba651c46d20b5 0x15a43584ca98406 0x4ec77d4cad9206 0x35ae349891499ab))))))))) (q (q (q (q (q (q (q (q (w 0x1b7636f866f0db9 0x2aaa2a7c54f0c19 0xa9c2d8460d8276 0x196c1f3857f0bc2) (w 0x1e420b42a78cae 0x37860428dfa8caf 0x32324a7c429129d 0xeb45bd4dfb80ae)) (q (w 0x25262ee8948875b 0xf7a5bdc071219d 0xfe1fe8405007e 0x10162a584730ad5) (w 0x152e16f81470641 0x3bee03d83e521f9 0x139a645c1111915 0x1f227a6c4ad009e))) (q (q (w 0x3e945884d799af2 0x246405286bf0de2 0x2c46502891500ae 0x2c443208d471fbd) (w 0x190650289151232 0x1ac42b4840f1205 0x103e32088310d5e 0x21fc32081bf1061)) (q (w 0x1afc20786f10ab2 0x334215456980ae 0x12b471e8a59079e 0x2c442228fd89623) (w 0x138c7458b9b195e 0x2c5c5f883fb0ad2 0x244c25688a30f8e 0x15c35f840f0de2)))) (q (q (q (w 0x3341d245699fbe 0x2c4680e8e8b1736 0x20c420786eb0d5d 0x3322207c5690c82) (w 0x103c6b5417982f2 0x15a602790ce881f 0x2cea320c00f157d 0x345255fc5530aae)) (q (w 0x103c48c4b178796 0x38f45888a58995f 0xaac32d4d15895a 0xf0463c8d209ad7) (w 0x240848e509ef3 0xbc22483cc9ca3 0x218408588389f27 0x28a43ee4fcb9206))) (q (q (w 0x3f665148b568fbb 0x2af427380d5032d 0xcdc4264fdf896a 0x102c67b4fe191f2) (w 0x17dc12682510b62 0x9f414e440b8afe 0x12547a5429d8686 0x3fae2ed86a8892b)) (q (w 0x3b7412086431eed 0x26fc0ab4f77857a 0x32466488cd8937f 0x400e41e80eb10c9) (w 0x20bc2ed8c591091 0x155478750119096 0x331e2948cc6a02b 0x2da280ec6971339))))) (q (q (q (q (w 0x12dc54f503187d6 0xc4c6b585ae953f 0x412616b80dd0606 0xb5c18183170e11) (w 0x41a61558324a0b7 0x4122838c22d16ba 0xd0c00b83f5190e 0x15fc2d8832508ce)) (q (w 0x12c4343800f05ae 0x12dc06c80d3096a 0xd0c1898302a093 0x2dac00b434385ae) (w 0x111c1e690c58c7e 0xda417c85990b2e 0x242bf80dd13ce 0x12d4258868704ca))) (q (q (w 0x16ba06cc4b701b2 0x34c06c83432092 0x321c1fa40d98afe 0x119c5d48147002e) (w 0x3c2d885af064a 0x364348834b0d76 0x376135857f05ae 0x16642cb84472189)) (q (w 0x3344f382fd1e7e 0xd2c06e905b020e 0xd3c35c83470d76 0x15fc13280d90d22) (w 0x72c42540d985ae 0xd0e64880dd90e6 0x1a444f5865b1e56 0x40c08380d31e7e)))) (q (q (q (w 0x18ac1838b6d01fe 0x81c79785970512 0xb5c2bf822d04e6 0x35aa1a7c0d9002a) (w 0x9cc17e85970c56 0x33483883250642 0x119c06c801505ae 0x15fc1a785af0b62)) (q (w 0x165c144830693d7 0x1a744c74c87840e 0x2972824c9af1e5f 0xcac0a38c919922) (w 0x321c1398c6b20e2 0x3641a785af13d6 0x36616b857f002a 0x82c8338f3f18d1))) (q (q (w 0x27ae7f387ce869f 0x78c0318e15119d 0x336666c899a98d7 0xe8a82dc2710f9d) (w 0x16640198f3f2062 0xb5c2bf8207190e 0xcac6484c8781b2 0x8c42d88bff218b)) (q (w 0x3644f582d70afe 0x27ac862834e93d7 0x3d0a1a7c2d70afe 0x27ae03188cf21c2) (w 0x12bc85f8f010025 0x164192834b0d22 0x9cc16b85ab07ea 0x27ac2bf8d351c22)))))) (q (q (q (q (q (w 0x416a2d5c64f069e 0xe8a708c2310416 0x3842780c599174a 0x8c4780866f1576) (w 0x15fc06c85ab0b62 0x346c2ca834f13d6 0x16ac2d882311e02 0xd3c4f580d90afe)) (q (w 0xe941058f008b57 0x15fc2d785ad0462 0x38461a789eb01b2 0x82c7a1c7570f89) (w 0x41c45d4505b9e02 0x416c11885b100b2 0x27ac06c82d70afe 0x9c24f5ce11069e))) (q (q (w 0x1f3c2ca866f1576 0x16ac8189067077e 0x15fc1a78e1113d6 0x291c2b1434f81b2) (w 0x416c219842f029a 0xefc4378d211a0e 0x15fc818906707ce 0x16ae1a784d901b2)) (q (w 0x41dc3378abb116d 0x10cc2ca85ad13d7 0x82c68d83a50856 0x15fc06c8f0120b6) (w 0x176c72a8fea9c23 0x9643c34e5580d6 0x2aec41688d31caa 0x19cc1ea83ab1dea)))) (q (q (q (w 0x16642d78db10cde 0x428c2c28c6b1162 0x7941378063119e 0x364708800b03c6) (w 0xb5c1a784ad0d22 0x2da20f2c5ab0afe 0x193c31f425987e6 0xc1c2cb800d06d2)) (q (w 0xe8c0198d1b0792 0x27ac3e2426f8afe 0x165410589630856 0x9cc564826f0b32) (w 0x16b42c2822d190e 0x79406c82d70b62 0x9be2bf834f04b2 0x8b47fa86d10c7d))) (q (q (w 0x2b2425982730d22 0x3cfc1e48307001a 0xe9410585990b2e 0x79406c82d7190e) (w 0xfb41f3857f04b2 0x3a5206cc34f04de 0x36400581e31602 0x9640f2826f07ce)) (q (w 0x233a06cc57f069e 0x18cc35e406380c6 0x277a0f2c42d0696 0xd3e4ed826f8d26) (w 0xd3a2c2c2fd1a31 0x16ae06c85dd0bbe 0x435a146c4b30519 0x19ce105800d0792))))) (q (q (q (q (w 0x3954368c693109d 0x20b634988fa8f0f 0x21ca3c3d0f90f0e 0x72c44b83531422) (w 0x1e0c3b681bf0736 0x25d415e806b0802 0x3e4c3c3884b11ee 0x432c42547878756)) (q (w 0x233e24c80c89163 0x27ae4178c590ff9 0x100c23f911b100d 0x221255dc9eb16de) (w 0x233c55d880f0386 0x1f7c3a08b070f9a 0x22c435487e30fc2 0xaa40be85371982))) (q (q (w 0x29947de82730e12 0x7ac10382f905fa 0xdfc1a587870b36 0xc9434886330126) (w 0x51c25a80170652 0xa3433989630a96 0x17842db82d70afe 0x177403185e30bbe)) (q (w 0xfcc06c85a707aa 0x20e2154c5ab07da 0x348c201434b83aa 0x233e23f80650f0f) (w 0x233c4178b6f0f0d 0x212a1a5c34b08fe 0xda1a5c34b03aa 0x7943484037822a)))) (q (q (q (w 0x258c0a384b5064a 0x7ac2cd8835006e 0x1f8c1d587410486 0x19415e86a91caa) (w 0x203c41088070ffa 0xb5c2bf80950696 0x178c2ef85e10b6e 0x17742d383f307aa)) (q (w 0x5d435e403781b2 0x12d408187090d22 0x25616b857f028e 0x2842168fbd1405) (w 0x5d46928a0282eb 0xc1c2cd836d0896 0xe9410583c9022a 0x15fc01b80a1012a))) (q (q (w 0x169c2ee806305ae 0xde21683f301b2 0x424c4df89eb1071 0x1c9c3a08b070f9a) (w 0x1aa43f187e10fbe 0xc1c070802501ba 0xd3441a86370882 0x1a4410583c90b36)) (q (w 0x4940a384df074a 0xb5c2bf831d064a 0x178c2ef85e10b6e 0x3642d385dd00c6) (w 0x16ac154803707e6 0x20e480887fc812b 0x9484981759036 0x1f8458387e30e82))))))) (q (q (q (q (q (q (w 0xd2e35487df0f9a 0xe9c1a58bef060d 0x3747de8691096a 0x20d431b844103ca) (w 0x16dc16b857f0b22 0x18c2f185df0bc2 0xdc1f980d90bba 0xde04a85ab0552)) (q (w 0xd2e10583c90b35 0x258c25a8dd10d21 0xb5c2bf80370696 0x16ac154842d07e6) (w 0x3b5c2cd4037812a 0x82c6348cb50066 0xb5c2bf854b2052 0x3642d385dd00c6))) (q (q (w 0xd2e0e58860812b 0x1f8458383fd1072 0xc54272434d8d52 0x1f34062817489bf) (w 0x1f7c2388741160e 0x1aa41a687e30fc2 0x98413e80bd01ba 0x137c692819706f6)) (q (w 0xc1c27f84f309f2 0x3e4c01480330d22 0x166c56484b30756 0xb5c2bf820b001a) (w 0x177c2ee85e10b6e 0x3642d383d50bc6 0xdc04a83ed07e6 0x16142cd434d8552)))) (q (q (q (w 0x258c1e684b518ae 0x178416b857f069a 0x2542d583f301b2 0x15e204ac2a9006e) (w 0x1454361434d88e2 0x137e47c885706f7 0x16164bb8c950d89 0xdee426837b1f85)) (q (w 0x18de25a8b97002d 0x11c41a680cb1029 0x31641bd8d171682 0x2c1c3e684df0b0a) (w 0x1f7c376874113f2 0x13e43f187d90fc2 0x37434886a909e6 0x3408a80250966))) (q (q (w 0xa041838637074a 0x164441a863f1dae 0x15fc01b80950c32 0x177c2f085b705ae) (w 0xf542ee80630bc6 0x16ac1f683f301b2 0x152c4b140378552 0xd1204ac4fd0652)) (q (w 0x8413b81fb08b2 0x2c1c1cd8a971a2e 0x1f8c3f0876d0e82 0xdfc15e8e550d52) (w 0xb5c1728147064a 0x9dc362898a8553 0x1cbc27681fb0ce6 0x11d43b887750e8e))))) (q (q (q (q (w 0x2a5c68b834508f2 0x1d044fc8b070c32 0x1f8c3ec87e10b36 0xaf472a86a90756) (w 0x24ec172857f0b06 0xaa41d2820b0036 0x239c4b2883b1312 0xbc42d58095006e)) (q (w 0xc2c26c83f307da 0x177c2f085b70b06 0xf542ee80630bc6 0x262200dc0d90b4e) (w 0x40d481440378eca 0x25616b84fd0652 0x7ee41e81cb10c9 0x1d047cf42778d2e))) (q (q (w 0x23a441e89670fc6 0x22c2154c6970d52 0x15540d6434d8bbe 0x39544b3445982e6) (w 0x137e474883d1336 0x36400d85df1921 0x161634b89da8037 0xc9402c81430749)) (q (w 0xb5c10582071f7a 0x17742ef85848b23 0x3642ee899901b2 0x177c34b8a5c8b0b) (w 0x72c07d45ab81b2 0xa5410f80030086 0x186439887190cce 0xd142cd87710eea)))) (q (q (q (w 0x3e7c68b81eb0042 0x1d0458387cd166a 0x1f8c3f087df0e4e 0xaf403583ab0d52) (w 0x20f44cd896709be 0x160c18585ab11d2 0x16dc172857f0b3e 0xf542f185df0bc2)) (q (w 0x169c04a801b0976 0x161406c85dd00c6 0x13cc225800c8007 0x5f2010cb17223e) (w 0x13542cd85330b22 0x315c27f83c503ca 0x51c77e8d4b064a 0x35fc3488021074a))) (q (q (w 0xc1f983ed095a 0xb5c2bf85a70036 0xe06c85dd00c6 0x258c3e2401b97ee) (w 0x1b3c2258ed68043 0x2c5c105911f060e 0x3ee2358d6a812b 0x8c427585b5064a)) (q (w 0x46c04a417d829e 0x25400d8020812b 0x15fc256869102fa 0xc06c85dd05ae) (w 0x81c1b783068037 0x26cc11690688043 0x177403182d704e6 0x196a04ac00301b2)))))) (q (q (q (q (q (w 0x1b7a0bec6bd0862 0x1a5c44441e58a62 0x23a457f8998868b 0x177c00d8c9086df) (w 0x6fc428401b81b2 0x137e09e8c5c89ab 0x9ba27fc14f18b9 0x34622c2c0d90bba)) (q (w 0x2032125c4b50496 0xc1c2da83250556 0x72c0f5821310ca 0x92c41e82a9166a) (w 0x1d0415e869705ae 0x22222c8ce9d0fc6 0x50c2d5c83d037e 0x164634b8591028e))) (q (q (w 0x1644194813315b1 0x178c2f085b70afe 0xc06c85dd00c6 0x137c7a145918b0a) (w 0x177416b84fd0652 0x53c154463781b2 0xc1463481eb1e86 0x53c2d542a985ae)) (q (w 0xdb484945aba21e 0x5d2361c8130686 0x1b0c0a68ca3219a 0xc1c2cd8f930052) (w 0x18642d58f430416 0x190c76e866708e2 0xaa418b83150b6a 0xc2f082d70afe)))) (q (q (q (w 0x316415e86970036 0x16dc2ef87e30e82 0x1f7c3e687e1160e 0x178c2c285dd1d3a) (w 0x5d62c8863701b2 0x213441385151151 0x84c1168b35101a 0xd4c1cd837f064a)) (q (w 0x18c16b857f060e 0x27e415e80d90bba 0x16d46b583248553 0x17c10983f10b57) (w 0x82c121823d1e86 0x16dc16b857f03d6 0x1b0e00180d90bba 0xd9e1b3836d0129))) (q (q (w 0x18dc0ba86c30551 0x1f643b687410b22 0x161415e8e9d0fc6 0xaa61b3830682eb) (w 0x22122c8c2d70d86 0x21842c8814d037e 0x1aa43f187410396 0x259c15e86371072)) (q (w 0x3642db86970bc2 0x15fc0ba89670496 0x1a5c2c285e105ae 0x15fc125417581b2) (w 0x178c416424b85ae 0x35120bac17501b2 0x20347a182a1055a 0x221c2da83070292))))) (q (q (q (q (w 0x204410981eb08e2 0x3e7c7bb8863037e 0x1f340e58c59166a 0x1f843ef8741160e) (w 0x20ec0358e9d0fc6 0x16dc16b857f0c6e 0xc2ee80630bbe 0x239c15e85e112ca)) (q (w 0x164606c85e30036 0x6c2c881470ec9 0x218c0f582a88b23 0x1f8c3a081cb1f3e) (w 0x2b64194883b1d3a 0x239c4b282bd0b22 0x17842db82d702ea 0x3642f185850036))) (q (q (w 0x189471b86e282eb 0xe6c13c86c113ca 0xc94321837f0cce 0x84c23a84790b6a) (w 0x1ac59a8f9f1eee 0x1d043b682bd05ae 0x283c3ec8a290fc6 0x1aa43ef87cd0fae)) (q (w 0x1b041cd42799296 0xc94321837f0cce 0x2e747e182310b6a 0x38416b8279109a) (w 0x28a43f1876d057a 0x1aa43ef87cd0fb2 0x18da10ec21d21f2 0x874416427981fe)))) (q (q (q (w 0x17842db857f0b06 0x178c2c2801b0006 0x8760ba827901b2 0x23a40df814d10f9) (w 0x259a154c82f0d2e 0x6fc0358885029a 0x1f8c393812502ae 0x2e747e145918d52)) (q (w 0x164441e884d029e 0x1a5c35487d91452 0x3e0c74e462581c2 0x18944b2883b00d6) (w 0x9e410e81250552 0x17842db817501c2 0x161400d80d90bc6 0x40c08a8f4282eb))) (q (q (w 0x9e613c8ad8843b 0x254c13c42a98652 0x3642ef84fd0652 0x81c343906284f3) (w 0xd9c0b7830701be 0x3642ee806305ae 0x9e41258343069a 0x37e06c85df02ea)) (q (w 0x3d0c1188c891161 0x9e42ee820b040e 0x372103c0d90bbe 0x37c103830706ce) (w 0x177c0ba827905ae 0x68c2bb40df81b2 0x20844d580991fee 0x225c7eb81d503b2)))))))) (q (q (q (q (q (q (w 0x203432a86ed037e 0xc1c18b85b501ba 0x18c16b857f15ce 0x9e442585dd0006) (w 0x37c06c85df02ea 0x82c7eb90ca8347 0x9e442580df0346 0x37e06c85df02ea)) (q (w 0x30c30c8f930b35 0x190c02580510cce 0x7ac43985b5043a 0x72c410821308e2) (w 0x31645968f771f3e 0x1c9439e877f0f9a 0xaf42bf812502ae 0x25d447b806b13b6))) (q (q (w 0xf3460341a381c2 0x371c04f8429018e 0x2ac2da8c890cb6 0x422408a821d0462) (w 0x72c410889710e6 0x37c0d181d5037e 0x15fc0ba82791096 0x17742f085b705ae)) (q (w 0xc06c85e30bbe 0x10a421b40df8036 0x3224297865b0c6a 0x6fc0ec88971356) (w 0xb5c19282ab06e2 0x87410382310b6a 0x225c4398ccb022a 0xc2bf81bf0396)))) (q (q (q (w 0x37c148899b0bba 0x177c4c482791096 0x5d606c85e10036 0xc1c34884b5040d) (w 0x8404a83690d72 0x266c16b857f02ea 0x37c00d89890522 0x432a04ac0d90bbe)) (q (w 0x212c4cd8095029a 0x177c4c482790522 0x25606f801b01b2 0x5d611683171f99) (w 0x166c31a8a4104e5 0x874019831502f6 0x195456b83070602 0x82c33981750b6a))) (q (q (w 0xa340a7814d1e86 0x177403182d70afe 0x5d606f800301b2 0x16440ab8291218d) (w 0x1aa43f18727024a 0x20ec148883c82f7 0x2a5c1b887da8347 0x26644b38865057a)) (q (w 0x81e070829101da 0x5241b8852f2181 0x2044443886312fa 0x31640df81cb03b2) (w 0x3841038965130e 0x1f8c3a082d702f6 0x1f7c3e687e1160e 0x23a20bdc1a30d52))))) (q (q (q (q (w 0x5ec103c8e70522 0x16dc31b817502f7 0x178c2ef85dd0bc2 0x25406f801b01b2) (w 0x51c099817a82eb 0x17742f085b702ea 0x6c06c85e30bbe 0x16d20bac09501be)) (q (w 0x84c844852f12c2 0x218c4be817b88e2 0x7647bb8b35110e 0x1ac15e81bf0396) (w 0x263a125c965130e 0x2cd47bb888902f6 0x9dc03581bf03b2 0xa444cc8967057a))) (q (q (w 0x1d0416b81a30496 0x1aa43ef87cd0fc6 0x5d4154417b840e 0x92c5fb817a8497) (w 0xc00d809502ea 0x16dc2f085dd0bc6 0x9de2bf80df01b2 0x19cc7a182310b55)) (q (w 0x5d4125817b051a 0x178c001801b012a 0x3642db85e10bba 0x9dc2bf82d701be) (w 0x194606824084f3 0x2c424680c480cb 0x5ec2ab84e88553 0x6c04a81750496)))) (q (q (q (w 0x17842ee85e30006 0x15fc06f80d90b6e 0x874183430184f2 0x3f047a1853b0416) (w 0x16d4116823115ae 0xc043798cc3151a 0xa3403182790852 0x2540ba824b02f6)) (q (w 0x177c2f180030036 0x3642db85e10bba 0x9dc2bf82d701be 0x6e85f85948007) (w 0x2564c482911335 0x190206cc80305d5 0x12bc26984cf0a42 0x6c74c8cf681bf))) (q (q (w 0x5d62ef857f217e 0x5ee22784491c35 0x8b60808111085d 0x94709868b09a5) (w 0x106c25086750122 0x302a125c5e7082a 0x41c88942779566 0x3d0c2f3841a84f3)) (q (w 0x107a180c3a50746 0xd0e1dc83158926 0x189c2778cdf1c29 0xc6e2ef831a869b) (w 0x226a1b3c1371e75 0x305c6e743698d26 0x14642928944886f 0x13f60b881b0889f)))))) (q (q (q (q (w 0x419229dd0e100c5 0x149c1da45858a4e 0x15062f18540876b 0x1fb22c8c1411b41) (w 0x78c7b945ab8ab2 0x18de2ae8cd48c4b 0x9e20bcc2e102f1 0x14bc72442798226)) (q (w 0x1b062598bcc8ce7 0x329a226c6e70899 0x14dc80246c3896a 0x1c2628f8ae48d9f) (w 0x1c4238cc48d1541 0xf643d3471187da 0x1c962bf8e9687b3 0x40e2397c43513a5))) (q (q (w 0x44c50545c98b92 0x1d1e2148d9c8e63 0x26fa3b2c06320e5 0x39c46f1477182aa) (w 0x1dfe08c8dc48eeb 0x31623c3c0f314e1 0x173461647c5846e 0x30c14f80bc8fb7)) (q (w 0x12f43f5429f8196 0xa0c0ce47eb86be 0x6da141c43b036e 0x170a3f6c8350516) (w 0x15542bc45c38776 0x2a0c34048038a3a 0x21f6245846e8d03 0x5bc454c00d1e85)))) (q (q (q (w 0xeec39748cf82e6 0x167c71789491d9a 0x984633493b8cbe 0xe9c43c87d492a7) (w 0x1bac7fe4879874a 0x39f424c8d0c92c3 0x371c20a49b38afa 0x17ac70983e30caa)) (q (w 0x29c3188450937f 0x14bc1b8819c814f 0x24007809293a7 0x17841e1859893d7) (w 0x125605084949417 0x2906246849920e9 0x43544b6c69b12d9 0x9c2dd4a7192f2))) (q (q (w 0x3f2c1848e0b02d6 0xd4c1b18c950f6a 0x25dc481833502aa 0xc2637589730dce) (w 0xdfc1c588931109 0x1fd448f876d0736 0x25ac59386c51b66 0x25b44b98335186e)) (w 0x29c447282bd0612 0x1b9c375897712e6 0xcd4358890312f2 0x3099206)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,127008962437301),(2,212945636025492529259076435972),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,71335183677961896652873934),(15,107598382910851807147368453),(16,9335083925129450070164),(21,7674638250120938848389),(27,136353804877908),(29,77682782190751096599945312),(31,6653437518339196800118881595760708),(32,16912449591),(43,136901278269492),(45,71939646596776408280121521),(49,1966243),(50,732933046185504256289761730598),(51,37783101282028116575985681),(54,21761550277852453192908804),(74,1139547059529613432),(75,1026937826452086931),(82,1121520014354227252),(83,72845898136035275568423069),(84,8154397711225463095432),(89,69823804974946434722029711),(91,1121512867729973332),(93,549707644132965457223742521478),(107,571997517233660919837176782980),(108,544992733543440404),(109,100067639189659),(110,136349912072312),(111,8080633278769633886343),(125,131957436178623),(149,84628017435285879810891796),(150,10470015007),(152,11073994836),(186,41376907172466382389112919395623305348),(187,9224371956933029240979),(188,968376734893375635),(189,1121523316177870989),(190,9298289548613519884462),(191,981889732597473426),(192,1004404982089474194),(194,9482761497890326970464),(199,1040449724912951443),(208,557121078272726585324201902213),(209,1139528367697231896),(211,62871189992352237745176712),(218,1121523314164293729),(219,76170444013856571673182348),(222,86871887781905),(226,86871888756833),(238,15089819494550180372486),(239,1040449724912705683),(240,118210788745337),(242,9335178530960543686844),(243,9187564044322738266164),(244,64080448024510723427205252),(250,1603336997580382213),(251,1387164214124249093),(252,93098061459254595310223364),(253,117658214400086),(255,85770363478041),(256,10604445822),(258,828761848849604741),(259,1139528367697362984),(262,810742502202318980),(263,564565040003244952883033219204),(264,846763051743076492),(266,77380587588826834210037960),(267,2150190453584585897409895756611588),(270,1080963426908545158),(271,10847144912193109417990),(278,7859245309593845407878),(281,819750800968704134),(282,1035923583082487942),(285,9445818456958974550161),(292,548888),(293,2865984719296317465459196090040519308830883937),(297,118211795525765),(300,8560329705974398378119),(303,311994441502403637526588129310),(305,1153045214363574485),(307,596757225156504618829234905250),(310,1035941177416278159),(311,16107118704),(312,1116972980930379863),(313,102266259734690),(315,9187518990725822185496),(316,959366236432547864),(319,9335178533710866424028),(321,76170444013854373186871444),(325,1067474069576982676),(326,1139534965237276850),(328,16979255381),(331,126458870620256),(332,1013430326977495199),(334,105016045478050),(335,62871743390167550533894278),(339,8855513641600037798089),(340,68009715098090362155139208),(343,42041723999407240355317562715971682449),(345,1819512527466668073),(347,10920940921525658525704),(348,111225344855139287552073769),(355,8892168410377017901201),(362,1080968925808935056),(364,8412562077158187901096),(369,837769598330101906),(375,1441220604396478512),(376,7181353014),(377,837771247731761301),(378,12214845543),(383,120960574595205),(384,69822882403525879189782660),(388,9187491968584946090036),(394,8892375591354986168456),(396,5050914272654343878450337178788038),(397,1121527164602982526),(414,74960337607122626161082516),(416,1950092727538901018),(417,8892375595753301155976),(418,117658348363806),(420,1013429776953188487),(421,109961632350233),(422,76473450461726246140805320),(423,16644964464),(424,4685743240939995267092),(435,6789117975588439728263),(436,10604191774),(437,1139514621251829917),(439,732933046702085125956226564104),(442,860291444757594268),(443,138551150149807),(444,138551150149788),(445,7707939625876936411628901512159256),(446,125356540198999),(448,111225344864155832655675433),(449,10604478561),(451,7932933216593492828311),(454,1139537711398584407),(457,131404458836150),(458,1139547610426384585),(462,1121522214787014809),(463,262470492295739760873408970758),(464,10920940906132227260433),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(470,1531277205324800073),(471,13134644787616005333065),(474,1139532216055480416),(475,3837377668280903606292),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(491,75262384563062547856744601),(492,115458788352121),(493,2292169806059954773563903186337800),(495,12027736550504854511622),(504,69823804943402543954854023),(506,963883583378350214),(507,1035941177416278150),(508,1035945575865442438),(514,12987079838376689000521),(516,905324691513876630),(517,75264155698207547941265545),(519,968391029953650740),(521,70427788134289397806997652),(524,343044507402265591544174252189366915236005),(531,15053020595190753755202),(533,923326993851793540),(535,932334193106534532),(537,986377388634980484),(538,119860593524899),(539,8302003221998215504005),(540,61147003104702867452716371966354128924),(541,98967322140813),(550,9335174029560744943764),(551,9150598491986426708088),(556,8302021208909404094606),(557,77682782190751096734187673),(561,7932955736241568268441),(586,7564070381167729320071),(594,594281345004146902877802709192),(597,8191174119527405502606),(604,981902380739747986),(610,3394583752918306299933),(611,29319919527918515213860884),(618,86871887806489),(621,113260906021007),(622,32644834507252272699064356),(623,8523224525002509590663),(624,1387177411485278249),(631,1085497268072390852),(635,8265109732204750291094),(637,279256165802967060),(638,8191210155471250104462),(639,8523364137141049639047),(644,574473397349116151990498689177),(645,76473745650163272652595400),(651,626467786025566774630070681732),(669,125908377215139),(672,1040457422299537541),(673,119688342092277903713206338),(675,4685781376443353282171616854532244),(677,968375087236694163),(678,12986944727638283509791),(679,1720444884026662943),(680,69521167673658756234920070),(688,118211795779732),(690,136904768397465),(692,7674741838409926541447),(704,15436906723),(706,1139534415615606868),(708,8302003224201131188381),(712,824242854582845526),(713,120410952949910),(721,72846340956972236735357093),(722,126039224589476452859871317),(724,68725181423645),(725,1013428127954034847),(733,9187293780513253261425),(736,1080990367828746281),(737,1085494519158907081),(740,37783396483985288355979324),(743,11363757328497979400217),(770,5030607103040759198264794079887496),(773,139102516387987),(774,7933005262641651941521),(775,1139528917520195732),(776,12544348975607361216585),(777,262463237744567271133242507268),(778,2271892347914856037619194541916176),(779,959367336615452819),(782,1711436585461522509),(784,7859141737249454194841),(785,13429788193594314162220),(786,896314743211597958),(795,120410952949913),(797,1135039063399366828),(798,131957302001805),(799,1135039063399170220),(800,810733705035423879),(802,1116972980930379831),(803,279808000370424893023302664236),(804,111225787599531549271654441),(805,98966515908633),(806,14093884491595489198127),(811,7674750867053080682631),(812,131957436235950),(813,131957436039342),(814,131407076245678),(816,71939646596776408078729384),(817,4612172457768705761300),(818,1153060607929049303),(825,9335137992517186986129),(829,954875284611965093),(832,633901471333153050184327495877),(855,123157382332441),(862,138555311210682),(864,123709756727431),(865,118210788794515),(868,76472491149954224238117023),(870,8892253977669553758348),(871,77380587431177754084917405),(872,10201538584),(877,99136086532888357612363801),(878,9335178533711067709628),(891,1013431976714641553),(892,138550679953532),(893,1711436585126027349),(894,1787965337157812228),(895,68725651185684),(896,1153054010859233485),(897,1823994134176776196),(898,3318039),(899,15089819494548301324294),(900,9445872504553489522901),(901,1878047777884643353),(902,4612140932572992053308),(903,13134536690777708732457),(904,8560329705974398599375),(905,34156139369251541321482288),(906,136905372737705),(907,3318025),(908,76472860107361394892087380),(909,990909029768831124),(910,24764162152),(911,117111143178387),(913,3449113),(914,9187559539626887987366),(915,3547417),(917,3252517),(918,623994323909329235074650570885),(919,557138912068617926376648736870),(920,68916630976875148285780100),(921,262474118076966323544475885574),(923,2548009),(925,1013431426488451100),(926,3481897),(927,8117414155484079988869),(928,3547433),(929,71939646596776408280129687),(930,1783483730447679532),(931,75264155693709997171663049),(932,1819512527466643500),(933,1842030525603495980),(934,14499618272979467206722),(935,1013430876867518663),(936,16644489336),(939,80273342496881),(940,16912924796),(941,3547447),(942,15033876576),(943,14942340130748496445506),(944,11843278096073809510408),(945,69823768085953089964859545),(946,594283459037677015221595676808),(950,3547457),(951,8523301086194899755143),(952,84632186827337429963423764),(953,9335137996365679403184),(954,69521167673658755832266900),(958,12138466566639385706537),(959,564567156693426008650593665181),(960,4612194980716792684617),(962,100066162122806),(963,1878047778421514265),(964,14610298737421724516418),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1134987379439861884),(969,2150098843603716459575852614696964),(972,229254349103124),(973,1711436585461653564),(975,563000536660877337),(977,828748653367836819),(978,11363649242107258052628),(979,1753209),(980,80273342496894),(982,76169374120719644240347284),(983,1950127363832848409),(984,3514721),(985,10470015001),(986,846777897163399315),(987,3449189),(988,2535551290036761647528482061975581),(991,8302025743298309906577),(993,186926976639044),(994,500950148459655933253254766961217501470737),(995,616563963332205327787416420404),(998,3481969),(999,963850593599782998),(1002,819735405523927094),(1005,566268244598924268051997398369379956424745),(1006,126038929310941590243934228),(1010,1035908187637710950),(1011,684627416702812184),(1012,125358688354404),(1013,15385147554161062486037),(1014,76171182140351088638009492),(1019,111225344864159682557190192),(1020,1008886589873487968),(1025,9445746396065931976861),(1026,657604719426961424),(1030,851279847053607069),(1037,10604380185),(1038,13577312604388730732585),(1045,1153060607928934588),(1046,11275280424),(1050,138554573168781),(1051,810728206269186100),(1058,7342659925882862485639),(1059,1441214007326769193),(1065,1153054010859307153),(1066,9445872508950864896200),(1070,887310291930628229),(1071,75262384463962462849835032),(1078,1040449725718257799),(1079,1044962120633180246),(1084,64985740238497216365363254),(1086,72846562295392469364818062),(1089,711649014467035166),(1096,1013428127752904905),(1102,1139534415213011092),(1103,136905372786913),(1104,4361225675818556087332549472362628),(1106,1121500773102297223),(1108,8855419053362740609158),(1109,549710363957796167558068674705),(1110,107598382910851808959569961),(1111,186922681524277),(1112,136350046290040),(1113,616566985794377865346520776836),(1115,1116972980930379903),(1117,13577366650332836864017),(1119,1878069770868924493),(1121,1035946125218201747),(1123,99135643833552435346219033),(1124,1013428126947205273),(1125,1387164214594281513),(1126,37783101282021519170609160),(1127,72543150154257864512987270),(1128,75264044810566526567694486),(1130,76473745654667421699965096),(1132,574473397090807682966138028164),(1136,7932928714642126086279),(1137,8892371098750474723463),(1144,71335183677961894102368397),(1145,7859258832487355416709),(1152,138548934582325),(1160,1031445275242373253),(1165,1491011),(1166,1026930674324283433),(1174,67103315980377507874783391),(1180,8892362091552025682056),(1181,8892371100951109099721),(1182,68915560935102388437680265),(1184,1878056573977665577),(1186,1117012568181407864),(1187,76171182117838041390874820),(1188,1085494519158989007),(1189,66525352976425),(1190,8892362091551219982469),(1191,123160269267102),(1192,1139547611097522360),(1193,138551150108828),(1194,9187491975733852708988),(1195,68916889244808478203641988),(1197,1116972980930379896),(1198,981901280825409620),(1199,5132066193989583901000432711270568),(1200,1121528813467697297),(1201,968354193227153521),(1206,126457260007496),(1207,8523395679379462021252),(1208,544992733677715504),(1217,70125999540869394259697826),(1218,616563056637840618469367021703),(1227,15385039467770274029609),(1235,1878056576125411401),(1241,77379665184064755805069412),(1242,15385147562959034818633),(1247,616566683636709944032788775009),(1248,63475357754257671850197139),(1253,1153045214095073481),(1254,999908529354784903),(1256,8191322743814277611670),(1257,9335065910729531097228),(1258,14647097636781151133702),(1260,9335178533710127866013),(1267,855785096552554646),(1268,779213455781740692),(1269,900812294652584073),(1270,70126110207819738898407560),(1271,309519165702428380786294431785),(1272,563009331076177940),(1273,3416421),(1274,1387155418501259289),(1275,9335034403677772824780),(1276,3416445),(1277,4612122919273994256444),(1278,4612172460519766851664),(1279,8781690632659889864870),(1280,77380587629365827590594708),(1281,66498963570875804693971084),(1282,12080586804),(1283,1139531116677685405),(1284,138003474981012),(1285,8523427210626784854149),(1286,105015374364819),(1287,3383679),(1288,6936791010669057171596),(1289,4612194980716322660377),(1290,1013428127551529110),(1291,959382182840926341),(1292,959382182841196677),(1293,136349240836228),(1294,1387177408263856153),(1295,169328347684889),(1296,9335079439123485098071),(1297,3121473),(1298,1391681010844213277),(1299,42540427899124553931712959405897261206),(1300,3416405),(1301,3579091739247865626644),(1302,9335137996365948010692),(1303,8707894651363880632489),(1304,8301967165713808564359),(1305,2629941),(1306,229251731456020),(1307,1040449725517078678),(1308,3449173),(1309,1013428127752511638),(1310,990909030104408265),(1311,1013428127148531847),(1312,8302016732800453058632),(1313,1153058409979388088),(1314,1139548159443697773),(1315,8892371098750475092164),(1316,6715303975492518330420),(1317,136902687924377),(1318,9445872508951536042172),(1319,262470492037476332793191841836),(1320,9297726528831848095785),(1321,89464348029142593159110694),(1322,1715930838636208196),(1323,7933005284632488460420),(1324,120960709206164),(1325,1153060607123431581),(1326,16644751480),(1327,8486484173537817460935),(1328,9187334333253817720985),(1329,1044947826982305928),(1330,105015844151461),(1331,995415928467341340),(1332,9445872508950931939516),(1333,9445872508949925167261),(1334,382843355278901268),(1335,169334790922293),(1337,3514709),(1338,1153060607592603709),(1339,208915598770235),(1340,14942245541958624911366),(1341,950360688727212182),(1342,9335052421375286984858),(1343,9445872500154973159629),(1344,229254349103172),(1346,3449161),(1347,1040442028196872247),(1348,8855482117502896029894),(1349,569517405619501529370367164550),(1350,131406069620886),(1351,209460992057364),(1352,563000534983155732),(1353,563003283292266521),(1354,1035953266741813289),(1355,89464975092337560468619289),(1356,4612100382582011887636),(1357,1035942826683719814),(1358,68725181227028),(1359,1017935026518900883),(1361,959379434061930644),(1362,10201260056),(1363,138555311251631),(1364,1085493418036633764),(1365,905307647808536721),(1366,8117553784115361456276),(1367,68725651185700),(1368,101165338624009),(1369,1121498015665127448),(1370,9187433413541708333080),(1371,563003285439946777),(1372,11806479219254102499369),(1374,118210788761747),(1375,8302039254097393516596),(1376,968389382095954055),(1377,4543789646985221825997339110736007),(1378,67707742001203571594543246),(1379,8560320698775009566884),(1380,1017933926738911410),(1381,626473226597592426628607352980),(1382,14647012062339038109700),(1383,169333179719700),(1384,66498779337604652276875317),(1385,86871619936280),(1386,116560447070292),(1387,1139514621721690274),(1388,828762948898046100),(1389,100065759715352),(1390,3449129),(1391,13614165527149926449160),(1392,117657945759768),(1393,68916815457832183499653268),(1396,31435465893739874790965256),(1397,13134644792563942072388),(1398,9335097462319832735945),(1399,70126147164346734483931245),(1400,8560320698775479427205),(1401,1153045214095073425),(1402,13134545706772720951337),(1403,1013430876867526815),(1404,4564094347066658453600804680122502),(1405,8892344063958369771673),(1406,1126024165750956215),(1409,98966247841844),(1410,9334881264245931221125),(1411,3514697),(1412,1085494517682479270),(1413,633901772974222057194032382006),(1414,1013428127752904839),(1415,1531279404817883209),(1416,8191322759755786788996),(1417,810733700538114069),(1418,12080046132),(1420,1535796199994204252),(1421,1715922041267847188),(1422,1080989268317118505),(1423,113260906135695),(1424,99135643779503741924089881),(1425,549700692219197857197899096214),(1426,117659824807988),(1428,14362329143),(1429,136904768299161),(1430,89464347903039054343880729),(1431,8412616116498780954676),(1432,8412616117598292582454),(1433,8855473082259450224692),(1434,89464679944432381115809817),(1435,846777897297813668),(1436,31435797822528365793714184),(1437,981897982156111924),(1438,99136086501361510953328648),(1439,99136086609449551411879943),(1440,99136086609449551411879961),(1441,14362329209),(1442,3547445),(1443,8449437548707872874653),(1444,136904768413877),(1445,1121496924677243028),(1446,8523395679379461947524),(1447,64382089111547529435299997),(1448,99136086627470547662479430),(1449,1157562001888608368),(1450,76472970819332340091953300),(1451,1531279404348022804),(1452,60148044490977614657822788),(1453,10920981453922841731110),(1454,8781695141208258961583),(1455,1121499673590669445),(1456,515043509127709535219842424972),(1457,828761849185280148),(1458,15302312036),(1459,139104932995304),(1461,1085494518957596873),(1462,1121499673590669476),(1464,1121500773102297238),(1465,9335097462319832473764),(1466,101167352012950),(1467,1337624618223345684),(1468,102767402575407293557022740),(1469,7674561691126296838279),(1470,16912449623),(1471,16913186940),(1472,6715317487940734992405),(1473,12080308276),(1474,14362771508),(1475,12214526006),(1476,14362787894),(1477,16107044951),(1478,16107880560),(1479,117659959025718),(1480,59847953106111429574983815),(1481,136351656697976),(1482,14227791956),(1483,8338914727846705537171),(1484,117661972291668),(1485,122060220833942),(1487,14362673192),(1488,77380587570808036982833302),(1489,1711436585461653596),(1490,8560320698775009263749),(1491,1135044011403051232),(1492,131957435981998),(1493,208915598770229),(1494,89464237222577360865640456),(1495,138552827437180),(1496,8117526762517597233299),(1497,7674638263315883761806),(1498,138552827412535),(1499,8892267487367984693388),(1500,119688268305299409180672066),(1501,7674633757517367353480),(1502,169335864131637),(1503,117659019501608),(1504,89464237222577360865640473),(1505,1126024165952250003),(1506,8523364151435908800665),(1507,9335079443514820132892),(1508,9335047906772287815708),(1509,69219342092158518741409940),(1511,1387177408666705956),(1512,140754199715892),(1513,968374535333118078),(1514,4868332964281059952613237246247048),(1515,8191322758108935544991),(1516,125358687903844),(1517,15302574180),(1518,1080968925809016990),(1519,14363033684),(1520,136904768413849),(1521,100066162368542),(1522,12819210398),(1523,1044962122512515238),(1524,1121523316177813670),(1525,963857191877664901),(1526,37783101282028116576272420),(1527,1135012122142802076),(1528,1040455223410835663),(1529,123709756727494),(1530,633901773527669423098173825172),(1531,118210789040275),(1532,136904567234744),(1533,562996686692261913),(1534,9334975842585274433676),(1535,896317493198864519),(1536,828761847171096613),(1537,1121528813467541688),(1538,1153045214430601361),(1540,1153058409979240617),(1541,136904701452472),(1542,131951059410985),(1543,569517405582540486678446145689),(1544,70126220951332925597876375),(1545,101166278189191),(1546,828761849185116293),(1547,123709756727446),(1548,37782658488106155097006109),(1549,1153060607928934601),(1550,1153045214095081631),(1551,1335320),(1552,84627943648308485461057558),(1553,1153054010859249871),(1554,1153045213625295005),(1555,1153045214363574429),(1556,905324690708570245),(1557,1071983720074371111),(1559,576949881706115761722038304918),(1560,8301958157414907936913),(1561,3481957),(1562,101165338640517),(1563,136904701681848),(1564,9334881263145278742681),(1565,8523251547150365376687),(1566,8707854109071897624645),(1567,75564874335441879278280861),(1568,846777897163235461),(1569,4706034071859358359526735292186756),(1570,626464157218722869561510830228),(1571,1035937873579024425),(1572,76473745654667421163258044),(1573,1044962122310688903),(1574,959382182505652377),(1575,37783101313563760603562032),(1576,8707894644217054830756),(1577,8523413693780588830886),(1578,1085494519158849702),(1581,6789226075723526119559),(1582,8523224525002509566087),(1583,1080943083862237225),(1584,549700692145365843257385468049),(1585,1157564208629399648),(1586,1139547611097014425),(1590,828762948898250902),(1591,314470925933311835585707646984),(1592,8560329696077853819015),(1593,8191183131675536384150),(1594,1026930674659663941),(1595,8892344050210917417096),(1596,7932987261437885997188),(1597,1080961229026295973),(1598,8892371098750475092104),(1599,792725353370058887),(1600,1153060606586691772),(1601,8855337958878606925848),(1602,1139534415078768788),(1605,959382179619610757),(1606,16644472884),(1607,5192923325414011220622115417260184),(1609,12214329375),(1611,1080973869852729385),(1612,1130533264211607716),(1613,9298185943824139460677),(1614,125355601207437),(1615,136902688039081),(1616,1026930674659958889),(1618,9445818456959444811983),(1620,571997517344341360090379731103),(1621,6752265019837868179496),(1622,77380439947313101619494964),(1623,118211795648564),(1624,995412629462950021),(1625,860283745827127432),(1627,139104932995303),(1628,564567155771016743521914953876),(1629,99136086640987943144554504),(1630,594282856124428834031961260180),(1631,1139540462862303411),(1632,76473708756679523212951740),(1633,138003139313814),(1634,1121527164602982598),(1635,9445746392766927315089),(1636,7932901679850289528979),(1637,968373436358566035),(1638,16643981367),(1639,6641516992599805034512),(1640,1026918033095172228),(1641,569514685130579030131716055190),(1643,10469974044),(1644,16644751446),(1645,7674777890300112208007),(1646,12101960436988187844616),(1648,9150589481488032718968),(1649,136354877923448),(1650,3837377668280903565332),(1651,119860593524862),(1652,7674750854955835465861),(1653,186931808477204),(1654,6383334645262242160775),(1655,8597142120531425009812),(1656,1013427027972497541),(1657,1121528813735829657),(1658,117111747141780),(1659,1121523316177797284),(1660,1878069771674361948),(1661,138553901154425),(1662,564567156693471051244407005341),(1663,968387732626989206),(1664,74961555258889419034435704),(1665,9150553421901131186296),(1666,131957436039345),(1667,1040453574143418569),(1668,16912449657),(1669,12987070831177568526416),(1670,1026940575633997924),(1671,1135030266232430748),(1672,1139547610023370905),(1673,8781695141208057897161),(1674,999920077985456290),(1676,968374535534575763),(1677,108312969494662),(1678,15033417757),(1679,633901773527669425846952894612),(1680,1040449725718405270),(1682,7932955736241568268447),(1683,62870636513462784875282448),(1684,122060220711091),(1685,76170591758968490734878868),(1686,8892262985418564313228),(1687,8892371093253319286929),(1688,8043748802220925706402),(1689,126458199482454),(1690,8892375605650314944687),(1691,16644751542),(1692,981902380337037398),(1693,9335169515514481582200),(1694,31435797858550565071781896),(1695,8560329699926614810760),(1696,8892371093253386739848),(1697,9150670547930928717944),(1699,136905372786872),(1700,1121528813870047413),(1702,76171182117838041390915780),(1703,139104932995256),(1704,8412674679794329354372),(1705,968358042658701438),(1706,75264044833085625088704680),(1707,140754199961781),(1708,15301664868),(1709,126456052047926),(1710,8523224525002106986646),(1711,954862087519248519),(1712,5132068668962635908014202881851551),(1713,77380587633858430155210914),(1714,876599),(1715,15301640247),(1716,9187437916045448609925),(1717,131957436039359),(1718,959382182840967301),(1719,70126220933327874010955926),(1720,9297978721614351212598),(1721,1040449725516660871),(1722,1878069770600489028),(1723,7896021699202881994838),(1724,1661887643107762244),(1725,8892267488467496321164),(1726,1080983771162443888),(1728,968391031363379333),(1729,1040453574143320214),(1730,968389382498754719),(1731,8560226109437932347527),(1732,75264155684704446714396840),(1733,80273342496871),(1734,70126220951332925597876358),(1735,8892375589155761168519),(1736,15436070967),(1737,1884215),(1738,594281344819665938696702656648),(1739,8560293666731079549064),(1740,1044949476249747589),(1741,15435874359),(1743,9187564039927511089359),(1745,126454307217436),(1746,15436316700),(1747,12214657078),(1748,15436529718),(1749,1884342),(1750,923348437818286213),(1751,126459139055716),(1752,138555311235258),(1754,71335183677961894102401192),(1755,8117490733720443977873),(1756,7674638264415529607308),(1757,8892267488468435869836),(1758,8523224525002509770911),(1759,75264155698215245596508328),(1760,126458199531606),(1761,1135044011402985656),(1763,131957436063918),(1764,1067478469435760772),(1765,72846488535441619373424808),(1766,936845489248256133),(1767,1013429776952729733),(1768,138555311210687),(1769,8117526762517462917253),(1770,1139528367697477686),(1771,67103315804720627518144646),(1772,139104932864184),(1773,9445872513900143747292),(1774,238052656455700),(1775,68915560935102388437721236),(1776,7785431311701242953865),(1778,1013428127752511641),(1779,114856513184054455839531061),(1780,8892375604549394137252),(1781,207266330877972),(1782,1711436585461653557),(1783,37783101295547712826540085),(1784,999917328870596761),(1785,131404995559591),(1786,828761847507329157),(1787,55314555042511816999641128),(1788,7932991765588678590617),(1789,12080611380),(1790,69521167687169556727668870),(1791,69521167673658758919274630),(1792,968375087102369939),(1793,828749752879423623),(1794,6789090952341408063621),(1795,968375085223182471),(1796,69219231389185426411004063),(1797,101165338624135),(1798,68915560935102388437680260),(1799,9335178527112722612397),(1801,9187550532977523703905),(1802,1139543212379906212),(1803,1153058409979617464),(1804,6789108968389319204997),(1805,1121526065091354820),(1806,6457112614357020278920),(1807,118211795796118),(1808,9187519006128649724039),(1809,77380587629366377950445736),(1810,69520245219352135872135336),(1811,1121527164602982497),(1812,8560329699926614810820),(1813,120960709206212),(1814,1031445275242807497),(1816,968391031162069127),(1817,12214845561),(1818,959350843269693468),(1820,1126026915805282482),(1821,563012082606710825),(1822,120960574963845),(1823,1121528813467394229),(1824,986405430476644500),(1825,636377653311096785366848798888),(1826,9445818456959444811977),(1827,990909029500035205),(1829,15033663614),(1830,8301967182757513912470),(1831,1491065),(1832,8301958157964865118341),(1833,1013430876867518665),(1834,4464440867097980248089),(1835,169330495365149),(1836,9187437916045448609949),(1837,819735405523927143),(1838,1031441426750709908),(1839,8560329699926145007752),(1840,10604445793),(1841,9335178530960543547549),(1842,238048294379540),(1843,13134550210372281212969),(1844,8117414155484080029829),(1845,136904567087273),(1846,1153045214564835473),(1847,1607818055877165076),(1848,118211594543254),(1849,72543408318602903630782576),(1850,77380144848956864352092305),(1851,140754200355017),(1852,117112082899092),(1853,4612140922126490574889),(1854,140752589652175),(1855,140754200436967),(1856,140754200355045),(1857,1031448024021835924),(1858,122060220809351),(1859,7859258815443112534069),(1860,999917328669073543),(1861,122060220833927),(1862,131957436178606),(1863,1819512527802261548),(1864,136905372795105),(1865,9335137996365948010660),(1869,9335178530961348853917),(1870,206716307120201),(1871,65894242622850078675615876),(1872,169334790389813),(1873,1139528917520589001),(1874,1139527817807241369),(1875,1139528917520195737),(1876,8892375592454497796232),(1877,8560257636834548449415),(1878,8560329692229227577479),(1879,138003609215111),(1880,122060220211335),(1881,1013427028240867476),(1882,1013431975708008605),(1883,9187523482788295598132),(1884,8449599694788474871961),(1885,120960574455955),(1886,999917328669024391),(1887,1013428127551135879),(1888,1040455223410417811),(1889,1031441426146336915),(1890,120960574726291),(1891,1139534415481462938),(1892,8523332621290513440921),(1893,1013427028241186973),(1894,1040455223679312073),(1895,7674750867053080682629),(1896,8781695141207319584934),(1897,1013431975909367965),(1898,13577312605488242302993),(1900,981897982155882520),(1901,136904701313193),(1902,13577312605488242360361),(1903,1711436585126035509),(1904,141303352131709),(1905,981897982156128310),(1906,111225861386504545709457449),(1907,140754200436937),(1908,139104932995273),(1909,990910129816969369),(1910,8892253978219175354504),(1911,8892362086054467592393),(1912,64987400661665223802036359),(1913,69521425950599287018160262),(1915,1031445275377049801),(1916,824256599484973119),(1917,69218862422775455957721223),(1919,9335137994715606622356),(1921,828762948898177174),(1922,828762947891413139),(1923,70126147096801536703266948),(1924,8892375602350102446216),(1925,905324690440110215),(1926,905324692453400711),(1927,1135026966690889852),(1928,9298172442926567202940),(1929,716156463324659847),(1930,549711270947250233615007760526),(1931,999917328065290393),(1932,1139547611097530552),(1933,1013429776953188478),(1934,1013427028241260745),(1935,1022440824767094985),(1936,42041541452770861791971978035911262340),(1937,1139547611097129129),(1938,9150292209824074612856),(1939,1121496922798080148),(1940,1008928926910234782),(1941,1071983720276877513),(1942,136904701305001),(1943,123159664648288),(1944,1031442526463664276),(1945,1121523314298642585),(1946,75264413961639477590433975),(1947,7859159753297432559769),(1948,8412679160296561352741),(1950,128452537627004172000083993),(1951,70126147164364328548991125),(1952,1531292599292960788),(1953,131951194325124),(1954,8892402627796626940069),(1955,1008926177124515936),(1956,1040447525889581191),(1957,7674750845609181282439),(1958,968391027940466823),(1959,1035947774888738918),(1960,1139547610023387289),(1961,9335047910074916995096),(1962,102767882208768708227858517),(1963,77380587593326032367927453),(1964,122060220588179),(1965,1153060608667254963),(1966,1884281),(1967,7822122094977765023765),(1968,824258249356419222),(1969,999917325045104775),(1970,999917329071923353),(1971,4564074537305577696359785356640388),(1972,8707908163811694452869),(1973,103915929854108),(1974,8560329705974398263431),(1975,1121498023382663192),(1976,130307229204685),(1978,990909029500002437),(1980,69823399142073764716929186),(1981,89464348029142593159110664),(1982,7932928714643804045465),(1983,101165338615944),(1984,702641815212294241),(1986,8486502191235465855176),(1987,1130507972356915350),(1988,954875284611965077),(1989,8892344063958235553945),(1990,15436513332),(1991,968375087236587656),(1992,1085493419445690537),(1993,116561655931021),(1994,1139534415213011140),(1995,120960709206149),(1996,1139534415213011077),(1997,1387177408263913492),(1998,107598235323379624643567657),(1999,89464347903039054343864345),(2000,7674552679528794226821),(2001,1035941177416278183),(2002,140754199961753),(2003,9150598493085333971064),(2004,981897982156013608),(2005,77380587539282836839481501),(2006,1013429776953188485),(2007,6715425574331791884309),(2008,59243416400319521383055493),(2009,8855247886883912065045),(2010,8412399899736201928725),(2011,828755250437587089),(2012,107599010140684363212816420),(2013,626464157218677831915835392145),(2014,860288145685758111),(2015,77380587552798587014054061),(2017,6678405983748827086872),(2018,76170628652454438862200956),(2019,702630817612669013),(2020,126453636186244),(2023,8264965591174996852832),(2024,8191286718314182787217),(2025,9335137992517053178015),(2026,824248351939559476),(2027,9150409306713055330424),(2028,1878056575655550996),(2029,80273342496889),(2030,1035908187637710935),(2031,8117535775214275813516),(2032,9298280511169976664088),(2033,136904567095465),(2034,564555064188211039435382923316),(2035,80273342496855),(2036,8302016732799110881332),(2037,206716306792489),(2038,1121528813467394217),(2039,8191340761509711290518),(2040,7822243731756700311687),(2041,9335097462319832473769),(2043,9150598491985956544632),(2044,9150598490336890331256),(2045,6420241645857810899091),(2047,1139543211977179281),(2048,74960189925075398150897784),(2049,7895909108658213396501),(2051,10470228065),(2052,707149264204136581),(2053,68914417101837637952241694),(2054,55617266207344130883035289),(2055,1013431426018943123),(2057,5111761501465225093730987721425028),(2058,76170628674970787597508732),(2059,1153060607929073821),(2060,1932099771653857353),(2061,15435874391),(2062,138552827412601),(2063,70126184003803232857030790),(2064,15301640279),(2065,74959267587872811111186552),(2066,74961702832839809687953528),(2067,15033172055),(2068,60150848751903525773131908),(2069,2535563671855448907461402672087084),(2070,6752310067929776644246),(2071,1153054010859290829),(2072,8560329705973458854023),(2073,126454441107486),(2075,37783101313563761207443516),(2077,1884247),(2078,837766848812695697),(2079,9335169517714511872120),(2080,1337624618693206057),(2081,990878239617548349),(2082,4888635188480499354405059534512278),(2083,76473745605086036437499958),(2084,15034138720),(2085,702630816807034901),(2086,3726625148993387438100),(2087,107603142170822826023886889),(2088,8818584112558756847766),(2089,8301967182756440096913),(2090,9445854462108909502518),(2091,9187527987483609169974),(2092,42041541452770861791971978035911262343),(2094,140754200338633),(2095,689133216293068933),(2096,9445746397716005118097),(2099,8560320698774204096645),(2101,74962108724252676436459620),(2102,1878056573507805204),(2103,8560329707621518287023),(2106,981897982156275784),(2108,6715317451105015078933),(2109,1040457422299799716),(2110,1950114168015593513),(2111,140754200436965),(2112,123155772080153),(2113,71335183677961894102442152),(2114,1139540462795194525),(2115,309521583996848025056068370473),(2116,8523220018653901873302),(2117,15436529790),(2118,67102135271651103913197710),(2119,810733703290069013),(2120,10201579617),(2121,72543223797123918272233608),(2122,75263897128512151328915510),(2123,1139534415614607388),(2124,1121496923200757896),(2125,228702579818544),(2126,3726521559055132393513),(2127,15033417753),(2128,9445872513899338244253),(2130,616563357282479176532825481270),(2131,833265998702641177),(2132,8486204891529061244949),(2133,8412417914134711410709),(2134,136354877866039),(2135,954878033323925636),(2136,1153045214430716063),(2137,1026935627428962436),(2138,1013430876330598559),(2139,124809201172684),(2140,8486186877130551762965),(2141,16980279383),(2142,68010121088617062100770900),(2143,1031444175731146949),(2144,4462655056205404788154478449705044),(2145,139104932921569),(2148,75264155657681749908463764),(2150,936857034120347781),(2151,7674561686727914750087),(2152,76472970819349935096955080),(2153,3732342222062484112931456928784420),(2154,136904701190297),(2156,1013429776952729726),(2157,1139537711398125655),(2158,120960977641668),(2159,139102919499972),(2161,950363987329343654),(2163,77380587593335930254500013),(2164,819740898182479925),(2165,42041642864817066882996140408101372056),(2167,8892339564757392293904),(2168,6641530511650326749316),(2170,732933046185504256289761730596),(2171,981899631221940350),(2172,13422764104),(2173,10470015073),(2176,8449626716386238996644),(2178,1044961022799651021),(2179,65894242622850079749456006),(2181,1044949476249731207),(2182,671105619348324376),(2183,8523251546600273862791),(2184,10201391128),(2186,1085487370991116421),(2187,70125372288514444963946661),(2188,3726625148993387438105),(2190,15033376864),(2192,11275132968),(2193,15033229408),(2194,15436873824),(2195,16643981415),(2197,10470162529),(2198,2031779),(2199,1035908187637710969),(2201,4612172440176049815572),(2203,1153045214564851917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2607457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a421b1c1051d75 0xccc76d48938be2 0x156489b8c1c94e3 0x5a40278f669507) (w 0x2a8609d88c9186a 0x3d3a55dc4a31af5 0x2bcc2be8ae58932 0x1c246474ae7984e)) (q (w 0x2bfc7ff821495ff 0x4346638e7d0d5a 0x2b9c4c982911302 0x1c62573c52f0dce) (w 0x1c66297857d184e 0x271257fc6931391 0x2c5e3738b019eba 0x2c9e1488993184e))) (q (q (w 0x15f2572c48d15c9 0x14bc5938ae5162e 0x11bc155865895cb 0x19660a583ef0366) (w 0x3d0c10e809913a5 0x5bc0d64b279996 0x12342ab857496d3 0x2b9458b871896df)) (q (w 0x3ffc5738a00962f 0x1a5c4e286e714b6 0x2b944c08b171326 0x406c4c94a018a5e) (w 0x2b9e1c584fa95cb 0xdc44e1890d0582 0x20ac24b888f06a6 0x15dc7a785591392)))) (q (q (q (w 0x14bc070857d1cfa 0x1b9c3328a011032 0x3544614a0195ca 0x3562ac8a03032e) (w 0x1a1c06a8eaf1de5 0x110422184910db2 0x10a437386650a5e 0x110e297857c81ab)) (q (w 0x6fc4474b178dce 0x3d3c2ab9016973b 0x1b9c3328b1701aa 0x3565808a0115ca) (w 0x410a500c35314d5 0x156468a4ae58a06 0x2c5e2fe8e909603 0x139a5e6c69b13c9))) (q (q (w 0x3cc5ab4c0798f2 0x2f365e689c6985b 0x1d6262bc8f91db6 0x1d6647c8c57065e) (w 0x231a62bc5d31ef5 0x72c43a4c598efa 0x31a66258f1298cf 0x279435883310df1)) (q (w 0x3c3461a879098d7 0x5045d74c878662 0x2ebe4f286f913ca 0x321a644c0852011) (w 0xcc41908c8f85be 0x24043d18c869923 0x1dac19882bd0736 0x32441098b5b0e7a))))) (q (q (q (q (w 0x6141ce89bb0eb2 0xc7a1cec56718d6 0xcc41ce837f191e 0x1cf66098790873b) (w 0xc7c19182df186a 0x7cc536476b86fe 0x271c71089bb1936 0x2384411899d18de)) (q (w 0x17c4bb8071009e 0xcc40b280e102d2 0x84c3b0839a98df 0xb7c07e83211202) (w 0x30d402f8c6f0f22 0xcc415e816902ca 0xe743b589770bb2 0x279402089330662))) (q (q (w 0x1d642b38c6b030a 0x43c39e439d975e 0xb5c56c832101fe 0xe7402b8335175e) (w 0x2ed21cec9e50df2 0x24cc086852914b2 0x262c4aa83310076 0xe762b38c6b073a)) (q (w 0x1be659a87370619 0x54c3508dbd138d 0x24003880d15b2 0x3b4706830310ea) (w 0x267442688d701c2 0x1cde02b82d70656 0x174c7cf8fd90e71 0x30ec0258cb28e7b)))) (q (q (q (w 0x634406821d18da 0x7540e5882310ea 0x1cf40f58b371696 0x15c16b832b11ae) (w 0x24cc1ce884d2232 0x1cf63ac82bd0082 0x5343b0c1bf1131 0x1cf4070873715b2)) (q (w 0x61437586b30c0e 0x446402b8d570656 0x10449982370ace 0xe74426875912ee) (w 0x14a463347379376 0xb5c5a58e0d05fe 0x10449982370656 0x262c3ac839d109a))) (q (q (w 0x29645bf473d8e6e 0x245c07588750a52 0x262c1ce884d0e7a 0x40523b5c0e10e6e) (w 0x15dc73e88990932 0x6fc41185290afa 0x21340e581d510ea 0x240639b898b073a)) (q (w 0x1ac48bcb7718ad 0x1d6415e839d109a 0x31740a4876092ab 0x1acc08d86070f22) (w 0xcac16b80970e7a 0x8dc32f895500ae 0xe74426875912ee 0x24cc39b898b1376)))))) (q (q (q (q (q (w 0x240239bc76b0082 0x1cde2b38737030a 0x1a3c61b8bff1515 0xfbc7e290ce8e7b) (w 0x43323b0c5591d62 0x1aac78789470162 0x1e446e78c1d1da6 0x1a2c04f873d0ec2)) (q (w 0x305c2748f591156 0x22640a685591476 0x235c0ea81bf1046 0xe744268759046e) (w 0x319c02089330e6e 0xe761ce884d0cbe 0x2dfa39ec3f51511 0x61483f439d873a))) (q (q (w 0x159c39b839d13ba 0xe7477389dc873b 0x105239bc567030a 0x3c443458d99180e) (w 0xf9c76689831512 0x10449988d70bd6 0x2f3439b865f073a 0x14a4723473796fe)) (q (w 0x5cc28e85008eb3 0x12bc28c8e2c8a03 0x6b427885388ec3 0xb7c53045398336) (w 0xfd402c8ac48ed7 0x2ea423380b30556 0x10a400390128167 0xaae2bf8a891b1a)))) (q (q (q (w 0x6da46bc5031971 0x386c2cb8f9303fa 0x1062480c57f0fda 0x10662bf907b077e) (w 0x30dc398868f041d 0xd4c46b420f9816 0x235e09f8f0a8e63 0x398a4aac55912dd)) (q (w 0x2a8c343868f197a 0x46429a837109a2 0x1d343f986fa94c3 0xf7c5ab877714e6) (w 0x11e423a80430b42 0x2cb433381571642 0x1ce43bd87c90cda 0x3f6430d82bd0e42))) (q (q (w 0xf7e03583b10ba6 0x16864c9869b133d 0x144e28385130c29 0x3ef418e82131a79) (w 0x38345b181eb17d6 0xcac16b8b4b15b2 0x1bee2c182371172 0x1dde61987f10f35)) (q (w 0x231c22a81d50c29 0x28a445f8b070c22 0x1aa472a87d90fc2 0x2cb230ac3b10ba6) (w 0x2ba245fc2b30f26 0x109421185070906 0xec42e981bf02da 0x1c1c3cb80ed00d6))))) (q (q (q (q (w 0x3c407286fd0e52 0xd041cd82bb057a 0x7644ca8e8f117e 0x1ac3a082b70eda) (w 0x29e407880e50ba6 0x172430a416d927e 0x5b449186fb1336 0xec42e98995127e)) (q (w 0x241c0ec806b02aa 0x18520b6c0e12232 0x248c37d899b210e 0x1d1445f8b2d052a) (w 0x1bf40b683570566 0xec44ca893f14f2 0x446448381d902aa 0x174c0358741056e))) (q (q (w 0x5b607880e501c2 0x395432f804706dd 0x8dc4ca893f0c2a 0x76403583b10ba6) (w 0xe5c59642b38e82 0x248c0948219061a 0x5b4159899b0df6 0x5541d885d301c2)) (q (w 0x1d6c88c890700d6 0x156c69c41298e82 0x1bac296851d0af6 0x2224251899b12c2) (w 0x204c4cc861510ca 0x7541ef81cb037e 0x263c4ca893f0252 0x20ac69c412983b2)))) (q (q (q (w 0x3f643ec416d9cfa 0x5b4373899b1d3a 0x8744cc80ab08b2 0x14bc1b88b551ffe) (w 0x49440988651112 0x55c0ea81cb037e 0x7644c7806b046e 0x1c9c2c19119120e)) (q (w 0x21920b6c129133a 0x5b407080ed16aa 0x263c11b8129133a 0x160c88c890703b2) (w 0x7645aa898e8253 0x3cc076890710ca 0x3b62c1823701c2 0x3b409487a116ad))) (q (q (w 0x75424140ed933a 0x1d343ca85870c36 0x2c843088455075e 0x1e0c3d087bd118e) (w 0x24fc076812903b2 0x3b61d885d3132a 0x4a659d83f717e5 0x5b64828caf1709)) (q (w 0x20c210cc3eb1b0d 0x2a1448488c7014a 0x19b43e487cb136a 0xace6fd861b0b9a) (w 0x27c1478ffb106d 0x6743a580390132 0xd5c1b086fd0332 0x140c5dc842706a6))))))) (q (q (q (q (q (q (w 0x1b14070801f01ca 0x27e47ec8a810c22 0x243c4518a2913e6 0x37ec30d85cd11fe) (w 0xd5c81584be803f 0x161c3dd877714e6 0x2cb415b8649052a 0x186c2e687390f92)) (q (w 0x2c4a186c06b057a 0x20c41868fd9003e 0x11fc4848809014a 0xacc23d847908ea) (w 0x23fc4878903165e 0x7e15e8dfb0b06 0x2c92159c5eb1c51 0xfec1a0c9190f8e))) (q (q (w 0x281448a816d003e 0xd5e41886af121a 0x107c1d58b19097d 0x24242868481199e) (w 0x37ec2388357014a 0x5b400f85eb07f6 0xd5e4868a05122a 0x294484850d189d)) (q (w 0x37ec30d85cd057a 0x7641a0890886c3 0xfec1ab83611062 0x281448a816d003e) (w 0x7e48c869b121a 0x33da0b6c3c709ad 0x84c0f58be919ba 0x2a1456e82411f3e)))) (q (q (q (w 0x23c45b0434180d6 0x202423885972106 0x199c76a866b0c32 0x176400f890b057a) (w 0x192c418435791ba 0xb1e16682c686c3 0x2e0c48386eb1959 0xf2467b436f962e)) (q (w 0xfb45918b3b0412 0x25bc6628b5d182e 0x21fc3218559070e 0xce43e581bf06ae) (w 0x177c61b83410afe 0xaf42ec83611f1a 0xdbc48988a311ba 0x20c45c189071206))) (q (q (w 0x17e475b4357814a 0x4a21abc91906ae 0x3fa424c848d0d82 0x1dec07087dc8253) (w 0xf5404c8b51032e 0x4a45f9817312de 0x15642ba84711fd2 0x4a6481890b1146)) (q (w 0x11c47f48b5917e5 0x20242e5861b165e 0x240c1ab890b00ce 0x103c48280a51062) (w 0x2e0c483836f1226 0x410a1b0c91900ae 0x27e43ee879b01c2 0x3cb459943979216))))) (q (q (q (q (w 0x1fec34f86e311fa 0x14fc55f80a1072e 0x21fc1c583610aea 0x140c28a88590252) (w 0x19c46e88091fca 0x240c1ab890b003e 0xdbc48980a51062 0x2464207890500ae)) (q (w 0x3e3200fcb83120e 0xdbc48983fb0f8e 0x7e00f8b83120e 0x19e2568b111aa1) (w 0x2f847d281e70de1 0x15c48c801f0d7e 0x23f400f89091606 0x9c563401f962a))) (q (q (w 0x370a02bc68b1e0e 0xd043e540a59a8e 0x11ec71386431dba 0x2eda094c5d9057a) (w 0x7c64641e7813e 0xfb42ab8f16803f 0xd860148f6886af 0x25342d18f8b0419)) (q (w 0xdbe2f98aa90776 0xae21cbc10920bd 0x178420c42b98c3e 0x1aec7c88266875f) (w 0x20c80443c78afe 0x1d8c09d896f0676 0x9b6234826c881f 0x25ea20cc4351a61)))) (q (q (q (w 0x2c34009442381da 0x62c6dd44278d82 0x29fa21ac0af0362 0xca456c44558dd2) (w 0x594044833a8903 0x4dc805448382c6 0x2b0c3c54137833e 0x6ac0b8816f04e6)) (q (w 0x67e04f81371182 0x141e30b81490f15 0x15ee2aa855b1a19 0x161e2af855d1a19) (w 0x2ab22e4cfbd16c9 0x161c5ec46158a42 0x15ec0ec89a08c3f 0x1a5c4dc46498142))) (q (q (w 0x1340cf464b9322 0x1dac05783230f16 0x3ef432583d70662 0x161c2bd809f1182) (w 0x192442081370142 0x161c4c8837d0132 0x64c61f41378142 0x1e2c35d817705c2)) (q (w 0x2bc0558d0d04e6 0x28404f88c10162 0x1fa20bbc1370132 0x5bc3c581490296) (w 0x2640bb81b10366 0x230404f85c9026e 0x268455b89ba826f 0x2104291900f02ef)))))) (q (q (q (q (q (w 0x25fc081801f01fa 0x28ec4c84193820a 0x26ec55b89a10d3a 0x34340c98a7d137a) (w 0x34c0d480b102de 0x3f4420810512fe 0x15d20c9c103003e 0xdf6807819f8932)) (q (w 0x2ff21ebcab7003d 0x26841eb89bb06d6 0x25fc420819306fa 0x230408280fd0206) (w 0x2bc058816f026e 0x33245ec41938352 0x2bc0c989bd141a 0x117c686419382de))) (q (q (w 0xa7427880c7087e 0x6a64608195032e 0x161c29c82911321 0x25fc0d681370af6) (w 0x26841eb89ba86fb 0x6441be852d0a6e 0x25fc09b81ad0352 0x268424c857a86fb)) (q (w 0x66c14e80c703b2 0x3f4081884106fa 0x64c0d681a9020a 0x64e0b781371182) (w 0x6a60a181450fd1 0x1dac32541938326 0x21046b389271a32 0x2684299897f156e)))) (q (q (q (w 0x644278900f1a1a 0x203400f80b1035e 0x6ac057836b1376 0x2f6a0c8c8c102de) (w 0x210455b89a10ab2 0x65c08280fd12fe 0xdac00f89bb0322 0x6bc0d580af101a)) (q (w 0x5bc09b88c10352 0x14dc0bb41918326 0x34344bf8841201e 0x7c08280fd0162) (w 0x6540d781ab09e2 0x644108819b1422 0x5de09b816f0326 0x14fc23d835f13f5))) (q (q (w 0x18ea0c8c49512d6 0x2dec22881210516 0x6444d0852d0932 0x1e2c09b849507a2) (w 0x1afc17284bb02ee 0x6464de861f0cbe 0x2dec24d858717b5 0x64e0bb878b026e)) (q (w 0x64e0c98ab71081 0xf440538121036d 0x128c24a852d16f6 0x26dc0c989a10af6) (w 0x5dc3c581370322 0x29e35f82e50976 0x1b7a0c8c1d91081 0x174661829b06d6))))) (q (q (q (q (w 0x64c1f98dae8327 0x23040c8807117aa 0x14dc0a5855f0156 0x161c24a89bd0cbe) (w 0x15644d081770f16 0xa444c885870882 0x6420c9c0a71376 0x1e2c09b819316f6)) (q (w 0x26442ac89a102ee 0x64e05389bb0522 0x26dc24d862d08a1 0x125429b83d10326) (w 0x26ec14889910b0e 0x5dc3c58137014e 0x12b486840a78976 0x6a67bc841a8327))) (q (q (w 0x3d0a108cd731e85 0x12b46428f990202 0xdf6292816c853b 0x18821ebc13f1ae5) (w 0x3d0a29cc2d70652 0x3d0a2c3ce0d01fe 0x285a2e4c117020a 0x28942e7461f822e)) (q (w 0x14062aa85008c43 0x77c1f386571e85 0x1926292871a8c77 0x303a1f2c3e50829) (w 0x3d0c16f81df096a 0x50446b8409186a 0x53c0a38f428813 0x179c1f38d988c97)))) (q (q (q (w 0x7c5898f5e8caf 0x1abe34b8d328cdb 0x219235dc3e3148d 0x12c19146fb8d2e) (w 0x37cc62146fd809a 0xe9420a47078462 0x1c6e0a7814718f2 0x51c5fb8c171a61)) (q (w 0x1ca62a98e44828f 0x264a3a5c5e710dd 0xbfc1d3474d8d2e 0x2b623adc4d11d8a) (w 0x263a3b5c4b102a6 0x1a5c4c847778d2e 0x24cc28684c68f07 0x3a4449288d508fa))) (q (q (w 0x2d34405853f0cb6 0xce40af815b0196 0xf342148445087a 0xa1c33085950756) (w 0x10ec106826104f6 0x36fc48f8f3f0062 0x229c2ef857f01c2 0x1fb442d447d9242)) (q (w 0x34544908f3f0b52 0x15bc24f857107ea 0x202c15480cb1512 0x2204114824d03aa) (w 0x229c37881bf0e4a 0x20d41308f6f1d02 0x7f42cb82811f22 0x177c2bf8ff31266)))))))) (q (q (q (q (q (q (q (w 0x131e61b8333003e 0x33dc2cb83c50c7d 0x2e3a1e2c5df0afe 0xbcc71c8aa71a2a) (w 0x229c28c84af09a2 0x177c2d78ba904d6 0x1bc41228be90afe 0xbce49a8c371d02)) (q (w 0x3a0c30c80e12265 0xd7c1798ee30036 0x7c74089330de2 0x2fa423381eb0666) (w 0x177c61b82450b5e 0x112c87542f38afe 0x35c3058ee30036 0xe344918f6d0eae))) (q (q (w 0x2fa42d7846705e6 0x229c2ef857f048a 0x24bc61b8333066e 0x34434842f38a82) (w 0x3db42568a590eae 0x1b2c369838d1246 0x15041798597078a 0xcdc74085df0afe)) (q (w 0x24bc2638c370666 0x12d46cb84e285e7 0x1d5c20583e7054e 0x15fc7b68c37079a) (w 0x67442d43c58bbe 0xcc01781cd0817 0x1b4c4928e13078a 0x18fc3738dd50daa)))) (q (q (q (w 0x15fc67b8597088e 0x131c7b78e810bbe 0xbce61b82f3125e 0x1b9c1e2c1d91249) (w 0x1e5661b8f6f1d02 0x220434e89551245 0x80c3ca86f1037e 0x3a04453893505e6)) (q (w 0x2e3a179cc371ede 0x1a4417087d507e6 0x9141e384af17d2 0x24842cb801b0a82) (w 0x384c55b866f0c9e 0x99c49a8933124a 0x131c17986e50dd6 0x15fc1998f6f003e))) (q (q (w 0x30dc74088a70bbe 0x99e3788e80848b 0x4343f682830b2d 0x30446b942838a52) (w 0x1c7c0ba42e187e6 0x1f5406b8ee3217e 0x12b41708711114e 0x35e2bf85df048a)) (q (w 0x15fc06b82531749 0x384c49240d78bbe 0x177c2bf86eb0cde 0x98432d866082eb) (w 0x165c22381750c7e 0x36341f68e8119ee 0x9142bf85df000e 0x5d439242e19712))))) (q (q (q (q (w 0xb8410582091b6a 0x1c6c68df31d02 0xbce122857f0bbe 0xafc0348adf0ccd) (w 0xa8415680c51016 0x9c0f5864305e6 0x24bc2ec8619005a 0x2e246df891f11be)) (q (w 0x3a040ba863f0882 0x177c12282091b6a 0xafe170820b0afe 0xce41bb819d0075) (w 0x112c15f8e130cc2 0xb46da81750c7e 0xb8410582090062 0x30dc74085df0afe))) (q (q (w 0x288c5d54175848a 0x2acc1728aef05de 0xaf44408c93037e 0x1bac3ea892f1d82) (w 0x16bc4928261045e 0x177c2bf8e130cc2 0x24cc46f8c371d02 0x82e0ba82451712)) (q (w 0xec6da900f0fd9 0x2ea42b387d504c2 0xaac37883ed07e6 0x36fc74085df0afe) (w 0x35c23e820b02ea 0x30dc12283391712 0x3b040df8880857f 0xfcc17285bb1566)))) (q (q (q (w 0x177c15586f1057e 0x5d406b8c371d02 0x9145c48dbf0cbe 0xbf417c819c857f) (w 0x5540e6833910b6 0x11f46e5840a85c3 0xb8455982e50b52 0x165c7c983cd088a)) (q (w 0x1bac33789250b2a 0x5d410582bf125e 0x2e246df80d71242 0x3a042ef857f1266) (w 0x6720bac245186e 0x3b8c42d817b0a6e 0x395c23e8e43151a 0x2d14172813b0c6e))) (q (q (w 0x4a43e98ab31066 0x36fc48f85d90fee 0x15fc70984bb1baa 0x237c15e81c71102) (w 0x1b9449790a5048a 0x3a0461b86e7124a 0x82e2ef8175126a 0x216c6c6810d18d1)) (q (w 0xb944af81d30166 0x15fc7098ab31066 0x1b9412281c71102 0x82c49080d7186e) (w 0x5d474086e7124a 0x437c77140b38bbe 0x15fc1df8aed137e 0x1b9c49285df0dca)))))) (q (q (q (q (q (w 0x82c4908e8102ea 0x247c09480b281af 0x1b9c497892501ae 0x91446f81750dca) (w 0xb8c14640b39d02 0x5d61a68e2281af 0x27d2105c0590365 0x764426424586aa)) (q (w 0x177c170cbe1057f 0xbe605b883a85e7 0x185c68d825915c1 0x1434288883b104e) (w 0x213c0e38829155e 0x165c0f58003003e 0x13e435e43c78afe 0x16540ec83c68817))) (q (q (w 0xbcc5f08e810cde 0xbce2ef857f1c26 0x386a1e3c12911d1 0x2bc439683cb0896) (w 0x2f0c7a185df0afe 0x159c133444b8afe 0x18fc6da426785e6 0x11f60ec81a285e7)) (q (w 0xf0c50580271cbe 0x131e2bf82670bbe 0x131c7a1818f08f9 0x15fc2ef903104ce) (w 0x11f618b8a8c831f 0x30dc70985b11512 0x3982263c5df0afe 0x3414683110b26)))) (q (q (q (w 0x9846da86331e42 0x384c26383ed1752 0x39ac13385df0afe 0x259a263cc370006) (w 0x131c10381a30252 0x99c1c6818f1cd6 0x764424418f8006 0x2f84059818f098f)) (q (w 0x259a0c7c0b30bbe 0x257a1e3ce6b078e 0x2bc47a145419cd6 0x36d436586d31786) (w 0x12b4388865b04c2 0xc73586ad04b2 0x26622ddc57f0bbe 0x99c1c6883d078e))) (q (q (w 0x2f842a085bb0006 0x15fc7098003031e 0x32dc05982670bbe 0x38e20c7c0b304ce) (w 0x96468d82df096a 0x139a133c5df0afe 0x1c39e43c7862e 0x251c143820d0852)) (q (w 0x177c2bf8e1b19ee 0x17641a087ee8a83 0x16ee00f82bd1756 0x261c7d9835f2265) (w 0x3cc8994661803e 0x16ec4b286cb86be 0x43d22ddc01f073a 0x1b143fa87412126))))) (q (q (q (q (w 0x16ec41c885f0bb2 0x251c220843b04b2 0x397c1ce86610afe 0xa1c1068253004e) (w 0x386c30c8cf703d6 0x16ee00185df17c2 0x16ec41786cb11cd 0x2f8474086f1073a)) (q (w 0x94c0f58619003e 0xa1c10680271cbe 0x177c67b80031c36 0x16ee3738664873b) (w 0x314330c1d51029 0xab42dd883f094a 0x2bf4139906f16ba 0x18cc00686b70966))) (q (q (w 0x10ec5f080630afe 0xa1c10680271cbe 0x177c67b80031c36 0x30da1cec39d07da) (w 0x16c42d68a8908fa 0xe762ef857f073a 0xa345d4826105e5 0xc5c5f483ed001a)) (q (w 0x177c2bf8c370622 0x30dc3a1864b0006 0x177c2bf864b0792 0x305c3784311873a) (w 0xf240064317851a 0x20fc06586608793 0x36d413286bd0dce 0x12d422386912106)))) (q (q (q (w 0x3d0c1e68093215e 0xc5c85f8f930792 0x9647408c37061e 0xc441ce800317c2) (w 0x16b41f685af1a26 0x330a18bc57f0bbe 0x36d413382611752 0xc2ef857f0b2e)) (q (w 0x10ee0df888a8793 0x11f641f8f470b26 0x2a24252c2611751 0x111c23e86e705e6) (w 0xc5c7408a8d0792 0x15fc5f0839d0622 0x2cc0c780030bbe 0x404c06387068623))) (q (q (w 0x1a4425c8009062f 0xc3c218846d0896 0x196c6e3817d1c42 0x9941408ba90e4a) (w 0x1b9c41a82f304c2 0x177c5f08c370afe 0x1bc21cece810006 0xe721e4c98f071a)) (q (w 0x112c18b439d888e 0x5f4710842908da 0x2ea4392865b1b8e 0x23c401a826104ca) (w 0xe7484185971b6a 0x3a042bf83c90dce 0x5f600185df17c2 0x251c220841f0a81))))))) (q (q (q (q (q (q (w 0x83401385df0afe 0x33dc0018e1b050e 0xe34373898e862f 0x1af4225897a873b) (w 0xbcc39c82650e16 0x259c2148431166a 0xc00f857f07ea 0xaf42ef8be1107a)) (q (w 0x15d21fac99911d2 0x12dc54f8e3909f2 0xf8c2038d39074a 0xd7c1fa83bb0786) (w 0xc00f80630afe 0xf2434e8737062e 0xc6c1098231061e 0xc5c0be85af0b5a))) (q (q (w 0x2f847408c37073a 0x5f600185df0afe 0x5f2187c7371359 0x5f6059818f0622) (w 0x99c63c840b1699 0x18ac2ca8597006a 0x99e2bf85df04ca 0x18a416e8ac91e8d)) (q (w 0x25241338db504e6 0x15fc2ef8d350006 0x3cbc44f88bd196e 0x2cc0be889f135e) (w 0x2ce0598e6b031e 0x5f66e98bb10ead 0x20ca0c7c1d91065 0x7647b74267a1aa)))) (q (q (q (w 0xc4679689251db6 0xf4a18bc50d0f01 0xbc22483a50962 0x127c20e841f0196) (w 0x130a017cf49011a 0x24841cecfaf1662 0xf0e34e8923095a 0x2eec20e8ba900b5)) (q (w 0xf0c046849f005e 0x220451c81d51016 0x186c5d581bf0fde 0x1b9c49a801f1266) (w 0x1ab486a83331ede 0x17b4031868b1db6 0x3cb449780b3124e 0xd8c1e9402f8622))) (q (q (w 0x32c1d28449201e 0x24821e1c49f19d2 0x3b8c78f8c310f86 0x16c0b886850a02) (w 0xf8c10c83c3207a 0x127c20e841f0756 0xa64771405b811a 0x216c5fd89211e3a)) (q (w 0x10741f18ba900b6 0x202c046849f1776 0x1fbc4408a3903aa 0x17b4031879b037e) (w 0x24bc0598927005e 0x24cc199801f06be 0x1acc7968311072a 0x16e79682670bda))))) (q (q (q (q (w 0x28740708eb310b5 0x28e41ce892105d6 0x2eac3fa87ef168a 0x1b9c499861b06be) (w 0xcdc7b7801f0d5a 0xbc02d8edb0666 0x3cb4493892f0622 0x40da017c0b30bda)) (q (w 0x1dfc26b83530756 0x17340e5885b0232 0x237c1fd89270c36 0xa660e5885a80b7) (w 0x249402dc05b0a52 0x24bc01790a703b2 0xd8c3ab43118166 0x3b8473b43339c8e))) (q (q (w 0xe762b38311123e 0x134486484af0691 0xf0e08c85290666 0xe7449283390532) (w 0xbc4978311123e 0xe541e2431182aa 0x32021cec3111266 0x11340c98f9505f6)) (q (w 0x248c0ec89250dce 0xbc1ce8a210672 0xc4449981550166 0xa740e989248327) (w 0x3a9c42d84ad1ae6 0x249c4978e3b1266 0x22040e389248623 0xc4409f8387053a)))) (q (q (q (w 0x38ec4998b871246 0x64c4198ab3066a 0x237c49780b3124e 0x347c8744193805e) (w 0x274771429d86a6 0x202c5798dcf053e 0x250439c8c5700d2 0x71c49285bb053a)) (q (w 0x56c0ae88810eae 0xcd409f8387026a 0x24cc3559055057a 0xbc46f892f1c76) (w 0x167c49381551566 0x14ac602409d8166 0x1b8214ecaf31dc6 0xd4c87486190a5e))) (q (q (w 0x1ce44f98941115a 0xa7440580690486 0xf6a14ec1f30b76 0x4134070816300be) (w 0x2cc404e829d124a 0x167c35585eb20aa 0x7cc0c989210b9a 0x24bc71d8933057a)) (q (w 0x554559802f11be 0x1e1204ec0b3124e 0xf6c02f8163070e 0x247c598904d01c2) (w 0x249c0f989210b9a 0x1e1214ec8df057a 0xf9c04589ed0c1a 0x1b9c4928335053a)))))) (q (q (q (q (q (w 0x237c71d89330d5a 0x2cc49381551566 0x139c0ae8d94853b 0x36241f3868b09c6) (w 0x2cc403483da853f 0xa74405829f123e 0x27435686e7124a 0x7cc71d82bd1266)) (q (w 0x237c2e681551566 0x2cc493892f005e 0x20ca04ec1931242 0x2d5414c429d83aa) (w 0x249c4199119003e 0x2bcc585429991be 0x7c2dd829905f6 0x20cc88c829d1016))) (q (q (w 0x309214cc92711be 0x309c771829f8932 0x24cc1ef8b8115e6 0x248c495891b0532) (w 0x764492829d1016 0x249c46f891f1066 0x280c4f590928533 0x15d40ce855906da)) (q (w 0xbee24c80a10a5a 0x2fc4274868b1821 0x3b8a188c3ed0aae 0x11c43be42fb85f6) (w 0x154c1ea85751642 0xc4417d851d17e6 0x186c1ef80e11702 0xa6437386ab1266)))) (q (q (q (w 0x764492829d1016 0x247c5989119003e 0x237c2e6892b1236 0x2cc493892f005e) (w 0x27441981931242 0x3f7c42d41939246 0x12c22489630396 0x3b8c20e82b31b32)) (q (w 0x3b34188856d0ade 0xf9c27384e30bd6 0xf146c48e770d16 0x248c04e88330326) (w 0xce204ec92f005e 0x173462c419385ca 0x2765c3809c8533 0x2a0436280e10e61))) (q (q (w 0xc3442d89f91fb2 0x24ac48d861b0396 0x249c88c801f0762 0x24ca14ec47511be) (w 0x11ec492829d1bb2 0x37641e2429d8166 0x24cc30d829885f7 0x2cc493829d05f6)) (q (w 0x302c48f429d91be 0x274497802f053a 0xbee71d801e853b 0x258c03e81c31015) (w 0x42c700816b1c16 0x2e8a1cec51510b6 0x38ec00f839d1636 0x249c6ec893311be))))) (q (q (q (q (w 0xe6c6008fb8878b 0x1fd43f7876d0f6e 0x324c15e839d1746 0x24cc49388df0b9a) (w 0xbec1e280e11bb2 0x37643b189331102 0x237c497892700c6 0x302c598829d1066)) (q (w 0xbc04e8b871246 0x4ec440439d8166 0x130c07081c702ca 0x258a1e2c77b1452) (w 0x5ac1e4c13f0212 0x17c1ea86c309ce 0x11ec2e68cbb16a2 0xfd60e9885b078a))) (q (q (w 0x17c0b583c902d1 0x74c42d83c51976 0xe7449283f5096a 0x248c605891f1662) (w 0x173414e8833170e 0x249c497802f11be 0x5aa14ec09d0166 0x4d443c8c8b0222)) (q (w 0x12b404e8063027e 0x21e21cec29d1242 0xf162568d510202 0xf1442e81110ac1) (w 0x12b460580b31ae6 0x2484031839d0793 0x35421cec09d053a 0x38ec52443f591e6)))) (q (q (q (w 0x7c60a820e880f 0x101c1fa868f1c76 0xe744918a211266 0xbc46f80b3124e) (w 0xa744908c0b125e 0x52c6b9420f813a 0x2494107818e873b 0x302c02d891e841f)) (q (w 0x237c4978e3b003e 0x83c6ec8933005e 0x249c04e829d1242 0x2924209405b8166) (w 0x38ec00f805b1066 0x83c6ec86b31266 0x237c04e829d1242 0x18c0598927125e))) (q (q (w 0x44c209405b805e 0x313c8498c82813b 0x327417f85030ae2 0x2d2c5b1893d1c1a) (w 0x355c16b832b0c36 0x9e44c28ae0841f 0x27442785b7041e 0xaf4031832b0d66)) (q (w 0xcac359809d105e 0x2cc172827700c6 0x5aa107c05b005e 0x3a841988f271bee) (w 0x2d143e688bb100e 0x23943cd87f50fe2 0x38ec1af882f1e66 0xbc02d820f003e))))))))) (q (q (q (q (q (q (q (q (w 0x9de547879a841f 0x2d5c53987f30d89 0x9de1af827684f3 0x239440383b11199) (w 0x32ac02f8c2900fa 0x3dc42b816502d6 0x20bc198827701c2 0x83c17c802f1c76)) (q (w 0x2fb4184429d80b6 0xc245f688388613 0x2d2c18181eb06a6 0xc2600f82d705f2) (w 0x3fc2c88c5d0ead 0xdea1fac2d7021e 0x20f41d8898514aa 0x186c35f83f51072))) (q (q (w 0x137c3ab437b9816 0xdec552810f01fe 0x302c35985b70612 0xa7400f8ab305ae) (w 0x83c17c802f0166 0x23843c5420f80b6 0x21a43d18e5102d2 0x223460b8d0d0372)) (q (w 0xcc41ab87630282 0x377a14ec06317b6 0xa7442043098216 0x83e02d80b3041e) (w 0x3ee407081eb1695 0xa761d889f31fb2 0x2e7a13cc61b04f1 0x14a413b80e114b2)))) (q (q (q (w 0x9de71d8a1311ce 0xfac4de8e3117b1 0x312a199c5290666 0xc8c867868d0d56) (w 0x7541bf8817221e 0x8c42838c2509f6 0xdee29483630eae 0xdec203c1bf1119)) (q (w 0xf3c070843d0892 0xaf47658e3d09a2 0xcce1af83330a52 0x1aac62587650b5d) (w 0x443c53d9089071e 0x1a2c34782310292 0x373c2bd857486f7 0xdec3c5811706fa))) (q (q (w 0x205c29483631366 0x6fc44681d5095e 0x2b9c4de43338666 0x192c5a680a7111a) (w 0x10dc2ba40a780c6 0x101c1bdc559029a 0xd7c8108991014e 0xccc4bf80f3057a)) (q (w 0x29c281879e814f 0xccc4bf81d5102e 0xbc059827711da 0x3832053c20f00b6) (w 0x3964294811905fe 0x2fb213bc2d70656 0x2d2c18181eb06a6 0x2efa17fc2d70656))))) (q (q (q (q (w 0x23ec17f821d130a 0xcac60588e511da 0x43d213bc27711ce 0x211c3b48add1966) (w 0xd4c4068c3b06fe 0xc0c49e81eb193a 0x2c7403182d71696 0x1dc217fc32b1816)) (q (w 0x3840c6880d1966 0x299406090f48667 0x2cdc16c81eb193a 0x1da456e87230666) (w 0x2c740aa8063108e 0x30440d433386fe 0x2cdc16c8c9d14ca 0x2294195833306a6))) (q (q (w 0x144092804b043a 0xbfc10e8c5d0292 0xcac16b8c0b04ee 0x16c05980a7003e) (w 0x1461078155005e 0x84c3fa874100c9 0x54c3cd8c7b0552 0x1c1298cf121c6)) (q (w 0x1eb464e835312a6 0x3834677893d15b2 0xb5c35f8b4b0606 0xcac3598097163a) (w 0x2f945f78d5480cb 0xcac4528c5d0292 0x75440b40a785ae 0x33c43b580650552)))) (q (q (q (w 0x24f463d8c9d04a6 0x46c4a98b4b19de 0x1acc053875716be 0xb5c0aa86bf012e) (w 0x3ee2032c32b1816 0x21a443088630762 0x8f439c89f30396 0x1eb40f5831d0426)) (q (w 0xb5c19586bf1696 0x9e45ca4097857a 0x25945fd886082a7 0x54e0aa81fb02a6) (w 0x54c4bf8bfb10d1 0x13a42d38f0282a7 0xd2a0fdc559029a 0x6fc443427784f2))) (q (q (w 0xaa413b84068553 0x3840a98b4903f6 0x302c58e8065012e 0xbc10780510656) (w 0x16c5af83530166 0x21a45ab886282a7 0x2cb439c81cb1452 0x47c06683210426)) (q (w 0x25c070834b02a6 0x2cc58e82bd00ca 0x1441078155005e 0x16c1958c0b05ae) (w 0x1940e5885680cb 0x196028820f005e 0x25e1b280eb1cc9 0x215c04b87f51bd9)))))) (q (q (q (q (q (w 0x38ec434411f91da 0x2cc08f801f0396 0x7c028820f005e 0x29042be405180ca) (w 0x41b42dd873921ea 0x1b9c2b38bc912ce 0xaf448b406583e6 0x2042032c06500d6)) (q (w 0x25ec08fc71903aa 0x1b9c03280f30cda 0x2c747a8838d003e 0x26cc40b4065872a) (w 0x156480b415383aa 0x26442dd815283f7 0x1b9c2b38065178e 0x3ea2032cf51071a))) (q (q (w 0x201c579857d0932 0x81c29785bb03aa 0x196373806510ae 0x2bcc2be84991db1) (w 0x250453a858c82a7 0x54c87a873913e6 0x2c740f983b10a5e 0x20e417c88270b76)) (q (w 0x1940d1882f1082 0x3d4401780b3003e 0x1cdc373839500b6 0xcac6ec406580a2) (w 0x1cdc02d806502a7 0x44644b3406580a2 0x81c4c881a312f6 0x2a0c5798ed8841f)))) (q (q (q (w 0x6e40e788290ffa 0xe3410785bb0396 0x2cc0328153003e 0xe5402d8f51005e) (w 0x19602887370dce 0x1940a9c3950a15 0x14605980510e6e 0x25cc88c8153130d)) (q (w 0x26dc7a883951092 0x1e8c4504065803e 0x30344388e1902d2 0x25043b3839b0372) (w 0xcc4031835f0716 0x35f447a89df0282 0x1d8c0a08895182e 0x54e198806306ae))) (q (q (w 0xaec1af904118ad 0x17c7a1807d103e 0x594705816b0266 0x21241988a6d01c2) (w 0x7cc4b991190762 0x19439b89b7003e 0x366438d420f91ea 0x1cbc3458491146e)) (q (w 0xf9c76689830632 0x83c2f58b8b1332 0x83e031859f130e 0x3de4256856d099d) (w 0x173a13bce771a0e 0x1b1c43887f5168a 0xaa61af85030a52 0x9dc16cc69d1331))))) (q (q (q (q (w 0x2e3213bc06313be 0x54c16c42ff895a 0x2ac049415393be 0x10f422480c70196) (w 0x133c71e8895079e 0xac487a82a9037e 0x7cc42487391f3e 0x23d458e8973136e)) (q (w 0x83c13b815305fe 0x7c47a80650e6e 0x1cdc1af8941136e 0x23d44db801f00ca) (w 0x3d0c0a48c5c80cb 0x36f44068b5f0f6a 0x21c40df889502a7 0xcac16b80630396))) (q (q (w 0x18c0a9420f80ca 0x161a0a9c2d70656 0x21c40e7881f1bea 0x21247a88309014e) (w 0x19419582d7041e 0x16c01780b300a2 0x2b640a08b8c80a3 0xb5c26f8587021e)) (q (w 0x26a2032c8490656 0x2882032c06503b2 0xa444c380a79816 0x225473984c6841f) (w 0x9de0ed881f038e 0x232c4b990190ea9 0x261c286835f1816 0x26dc10789dd04ee)))) (q (q (q (w 0x19400f88f51352 0x2cc017805b00a2 0x29cc2868b0e841f 0x192c10842778eaa) (w 0xaa60a083c88423 0x207a16cc0511b85 0x29b40ed80e11c0a 0x37e42738231074e)) (q (w 0xec40f9806317ee 0xbfe88c88490282 0x152c184cc351e85 0x2f8417f85a707e6) (w 0x25cc88c88490282 0x18c15442ff9816 0x38f410842a980b6 0x21c4199c5350c16))) (q (q (w 0x12b415488490396 0x26dc16c82ff130e 0x19400f88f51352 0x2cc017805b00a2) (w 0x30ba032c20f1332 0x83e325821105be 0x26a40328331098d 0x2132032c05100b6)) (q (w 0x210441e8e3b071a 0xcc403280b303b2 0xb6602d832b003e 0xb6417fc1d9105d) (w 0xb6602d8331005e 0xd2e413860f05f1 0x39e07080e701d2 0x38407a80f90695))))))) (q (q (q (q (q (q (w 0x17ac1f3831881eb 0x20e403083da8633 0x183c42085cd0632 0xaf40f9835d104e) (w 0xd2e4208e3b109a 0xbe41d883191071 0xdf642083ab0ac2 0x1ce45ad803d0485)) (q (w 0x17340f9834b1282 0x1b201ec2bd1082 0x90c10f82950702 0x27cc3a087c916b6) (w 0x1c0c39a858b0f7a 0x9242cf837d007a 0x38415e85cd03e6 0x38ec42680f501ce))) (q (q (w 0x20bc03280b31082 0xcac00f82d9005e 0xf602d81db0662 0x42247dd8e711ea5) (w 0xf4036c68d0d16 0x210471d884d00c6 0x7c41780650166 0x76c3fe900701c2)) (q (w 0xb641988e61070e 0xf6017805b0656 0xc64073d04d1071 0xcca07ac84105f2) (w 0x534569421f895a 0x3d4073868b146e 0xf4803821f05f2 0x20bc4208e3b109a)))) (q (q (q (w 0xcc4032802f0166 0xb6402d832b003e 0x38ec4bb403d83b2 0x30d410740f592d6) (w 0x30d43ab42d98282 0xb6434784b509be 0x20bc16cc14117c2 0x19402d802f03b2)) (q (w 0x6d42a54333807a 0x8c453d434b8d86 0x30d41bec2110eae 0x54c803434b8696) (w 0xfd456c41539052 0x13640a983c98282 0xf40a0834a82a7 0x1f6a1a5c05b00ca))) (q (q (w 0x3eec0368503134e 0xbe41d880e701c2 0x401c0ed821f0ffa 0x18c15e8e3b109a) (w 0x2cc0a9801f1082 0x357413080650666 0x20a40a68c0b1072 0xd2c01e805b038e)) (q (w 0x25e418b89e480db 0x1b60ec806c81cf 0xbe20a9c2531ad1 0x259c07a82911442) (w 0x1ce45588c5681eb 0x4e48694253857a 0xaf40f981c71112 0x27cc1d5904e8667))))) (q (q (q (q (w 0x1a1c12984d71cc6 0x2194752810d0a6a 0x20f4199835306ba 0x2c7405282f91442) (w 0x14401e806d01ea 0x76403280b3005e 0x1f43ab425380b6 0x3c9c0b58e0b0266)) (q (w 0x28843784333821a 0x94c42089911f4a 0x14403681d905f2 0x94e059802f00b6) (w 0xd9c70c81770ead 0x205c0e3888d0272 0x143454881db01c2 0x74c4dd886906be))) (q (q (w 0xd2e42089910522 0x101e09c81c71111 0x17c82680e102c2 0xa440d182bd07b6) (w 0x7cc4f783b116fe 0x2c7412984bb0696 0xf403681d901ea 0x2cc017805b00ca)) (q (w 0x81a07ac03d1816 0x201a053c8e9014e 0x74c42b833303b6 0x19401e805b05fe) (w 0x23920d1c02f01ea 0x68c47383171816 0x3d447680a711f2 0xf4032802f0166)))) (q (q (q (w 0x288405240a780da 0x1b5c3ad40f59816 0x14e479b8fa5014a 0x76441e83f509be) (w 0x29603180f505ae 0x20f41fa840715b1 0x42ec37840f583b2 0x7c05280f51aae)) (q (w 0x2cc01e806d014e 0x194028805b005e 0xb5c26f8586807b 0x1acc0a9820e80db) (w 0x72c41f40a5895a 0x2b5c4338c6d0282 0x29e0318b5f160a 0x317441f821d2101))) (q (q (w 0x29c3258e0d00da 0xc32036d04905ae 0x173414c829d08ea 0x20fa053c61b0762) (w 0x1b418780a70792 0x302c4b480a512fa 0x250c4d0904909b2 0xbec036c8eb134a)) (q (w 0x20fa052c8eb1342 0x302c4b4911905b2 0x2944d68291131e 0x1b400f88eb1342) (w 0x288471d830e814f 0x7c47582a9131e 0x25f460589a100da 0xbc02d8065014e)))))) (q (q (q (q (q (w 0x3d601e80510166 0xbc02d80a500c9 0x29601e80510166 0xe344c7821f2101) (w 0x3d441f80a5135a 0x16c03680a712fa 0x14401e80b300ca 0x1a2c51b406d805e)) (q (w 0x25f488c89690632 0x219c445821f070e 0x23ac4d081cb037e 0xe344c7801f107e) (w 0x38ec4d683310656 0x23ac036832b003e 0x144032803d1342 0xbe059802f00b6))) (q (q (w 0x363c2508d990ff1 0xf9c5fb81d5102a 0xf62f2911912d2 0x179401e8be1107d) (w 0x32c0128092807b 0x2b8c028c0a30936 0x34bc8228d731e8e 0xac4109814d0b26)) (q (w 0x3e7c11f88151116 0x250439c81d5037e 0x22f41fd85d300d6 0x20fc256823703e6) (w 0x1ab40c2835f17c2 0xf44be8b670cbe 0x179449280b31342 0x19d4159405b805e)))) (q (q (q (w 0x16c4b48f791e6a 0x179401e897d0d5a 0x268449288bd005e 0x351a01ed0490166) (w 0x2494017805b865e 0x7a01ec03d11d6 0xbc492803d1a92 0x19644f802e807b)) (q (w 0x1b6296851d0019 0x213a051c1f30f71 0x23ec4de89792232 0xf6032803c814b) (w 0x15f2032c69d0f9d 0x2d143fa86c70a06 0x3092053c35f093a 0x15940c740f5892e))) (q (q (w 0xd7c0c2c01f02a7 0x12fc53987f30d8e 0xf4286802f0bca 0x2cc49389210762) (w 0x2b8c08883c4831f 0xe1c31b8d731ce2 0x12b419c81c71102 0xb945c389230d66)) (q (w 0xf401785e50166 0x63c11b83fb114e 0xf401785e5030a 0x61413388de830b) (w 0x3b8a0c2c03d03b2 0xce20c7c4870926 0x3b8c584824d02a6 0xacc6a083b902ba))))) (q (q (q (q (w 0x1794359803d031e 0x248c48f8d21005e 0x5762ae878482a7 0x248c01e8d0702a6) (w 0x1f520a9c185123e 0x1f520a2c04b028a 0x139c34584b51896 0x195c3a38563028a)) (q (w 0x2cc0ae818f1a82 0xf9c01e85670bca 0xbc0c2891f1246 0x9346a0414582a6) (w 0x12cc6088c53031e 0x13a427186b30d16 0x179449183e7028a 0x2e1c0c2891f005e))) (q (q (w 0x51465b8932828b 0x6d41e34145805e 0xba0a9c145007a 0x9dc465415d9cfe) (w 0x193c1f685b2830b 0xbc02d8144831f 0x68e1de82b280b7 0x391c3458b6b1961)) (q (w 0x17945f041b58c3e 0x83e0a2802f040f 0x16c4b380ed11d1 0x87e0598991107a) (w 0x61600f835f0309 0xb5c27f885f0e19 0x5140ec81850656 0xf417f803d0a1a)))) (q (q (q (w 0x83c10f805b0322 0x20e20c2c0b3007a 0xf4107818503b2 0x87e0ec803c830b) (w 0x2b8c3fe82cd00a1 0x164c82281db1db2 0x63c0e38829029a 0x21b435984ad02a6)) (q (w 0x2cc10f8c1f05f2 0xbc0a2803d0bca 0x76441e4051830a 0x16c103803d00a2) (w 0xafa028c145005e 0xbc0ae86e5041e 0x14634e8051007a 0x1440a2832b1815))) (q (q (w 0x54e5f0883c80b7 0x2dfc5cc8ab70d3a 0x20bc83e87f4830b 0x143455b81910d8e) (w 0x83c01e80b306be 0x1b9401e85e505c2 0x14464f802f02ba 0x64602d801f028a)) (q (w 0x257433a81a3074d 0x1a2c2af8e1304b2 0x53451b859309d2 0x2fdc0c881c7110e) (w 0x61426c83e70e96 0x1b940a2803d0bca 0x7c028802f02ba 0x3de4125418580b6)))))))) (q (q (q (q (w 0x13641f3886d0e96 0xcbc5f0815d007a 0x51401785e50d66 0x204c15d909c8323) (w 0x443c1bf83eb1b1e 0x6d43e790310d1a 0x222431088650c2e 0x23a479c81c706be)) (q (w 0x2cc4ce899102a6 0x7c0ae86e5007a 0x1794359832f00b6 0x6140c88145005e) (w 0x213a01ec69d00a2 0x17940a2821f17c2 0x1a94017c02f007a 0x339a028c99f007b))) (q (q (w 0x1bac1888c2701ea 0x26bc7dc89df0bca 0xc2c3a982771866 0x138402883b1005e) (w 0xec40f980a310ee 0x16e11b89790ba6 0x19bc15584a50c7d 0x7ac67b8597088e)) (q (w 0xc2c740835f05d2 0x1afc01782370976 0x26f418d85df0afe 0x19bc7aa40a380b6) (w 0x26bc286831b1d02 0x29cc02d89bd1126 0x19a2059c0a30eaa 0x31462f882508fe)))) (q (q (w 0x110467b820d004e 0x36d40bd8619088e 0x98415082ad05e6 0x277c1558ba90bb2) (w 0x28c3a987cd0166 0x15fc2ef831b0c86 0xc2c35f805b137a 0xb944bc84bb005e)) (w 0x5b846e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,127008962437301),(2,212945636025492529259076435972),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,71335183677961896652873934),(15,1474612),(16,9335083925129450070164),(21,7674638250120938848389),(23,16711999542),(27,136353804877908),(29,77682782190751096599945312),(30,16711999575),(31,6653437518339196800118881595760708),(32,16912449591),(40,136904701558910),(43,4706086068968265568331064403099785),(45,616563962409467273496653897769),(49,1966243),(50,963850593599783039),(51,68916963040793621295284356),(54,1013431426018943109),(74,1139547059529613432),(75,1950127361685168153),(78,8597142106236498755737),(82,68916151172351655517265973),(83,93398965383687061780799541),(84,8154397711225463095432),(91,1121512867729973332),(93,549707644132965457223742521478),(106,1139537164662710374),(107,626465972267852926118792691858),(108,544992733543440404),(109,100067639189659),(110,136349912072312),(111,8080633278769633886343),(115,76169705900866804061577301),(118,64681257979041852273532953),(122,1153054010859167901),(125,131957436178623),(143,633901772974208549691603976217),(148,616563963479319867582683881497),(149,84628017435285879810891796),(150,10470015007),(152,11073994836),(155,8412431456273702166628),(163,68010010372119423368839315),(182,990909029768396933),(186,5192923331459230673061211648098472),(187,8412431456273836417124),(188,968376734893375635),(190,544757999522153730336105742449),(191,981889732597473426),(192,1004404982089474194),(199,8892375605649576943782),(201,833265997897203765),(207,1013431976714674321),(208,557121078272726585324201902213),(211,62871189992352237745176712),(212,4706091021332959406636873138061448),(219,76170444013856571673182348),(222,86871887781905),(226,86871888756833),(238,15089819494550180372486),(239,1040449724912705683),(240,118210788745337),(242,9335178530960543686844),(243,8892267487368790024334),(244,64080448024510723427205252),(250,1603336997580382213),(251,1387164214124249093),(252,93098061459254595310223364),(253,9445872500154502996125),(255,85770363478041),(256,10604445822),(258,828761848849604741),(261,8191250689517163757703),(262,810742502202318980),(264,72544072541029185182908548),(266,77380587588826834210037960),(267,2150190453584585897409895756611588),(268,8560329696077853892743),(270,1080963426908545158),(278,7859245309593845407878),(281,819750800968704134),(282,1035923583082487942),(285,9445818456958974550161),(290,1387155418434150425),(292,548888),(300,8560329705974398378119),(303,311994441502403637526588129310),(305,1153045214363574485),(310,126457260597391),(311,16107118704),(312,1116972980930379863),(313,102266259734690),(316,37783101282028116576272404),(319,9335178533710866424028),(321,343044507402265591545059763450102485852313),(325,1067474069576982676),(326,1139534965237276850),(328,16979255381),(331,126458870620256),(332,279807093602250689957939453977),(335,1153045213423575185),(339,8855513641600037798089),(341,41875550220003728541434520971601428648),(343,42041723999407240355317562715971682449),(345,9187518998432739565764),(347,10920940921525658525704),(348,111225787599515054718165033),(355,1085469776657268881),(362,1080968925808935056),(369,837769598330101906),(375,1441220604396478512),(376,7181353014),(378,12214845543),(380,1121512867729408024),(384,69822882403525879189782660),(388,8855265901834727997574),(390,4638725161255325708640665357180290271344402457),(391,138555176222816),(392,70126220946838673497178280),(394,8892375591354986168456),(397,1121527164602982526),(414,74960337607122626161082516),(416,8539511007100832527803783011704857),(417,8892375595753301155976),(418,117658348363806),(420,1013429776953188487),(422,76473450461726246140805320),(423,16644964464),(424,4685743240939995267092),(427,8523409190181364228249),(432,8707908163810150654085),(433,120960574529683),(435,6789117975588439728263),(436,10604191774),(437,1139514621251829917),(439,596756620619803342067488686233),(442,860291444757594268),(443,138551150149807),(444,138551150149788),(445,68010194889089859150028933),(446,4868350298161102777780991939346545),(448,111225344864155832655675433),(449,10604478561),(454,1139537711398584407),(457,131404458836150),(458,1139547610426384585),(459,707149264204210309),(462,1040449725516734599),(463,262470492295739760873408970758),(464,10920940906132227260433),(465,887298196832829572),(466,896305396087570564),(467,950348591616016516),(468,124804368744580),(470,1531277205324800073),(471,5111761501162993580274487555162280),(474,1139532216055480416),(475,3837377668280903606292),(481,616563963332196332137597870193),(486,954875284611965060),(487,1026932878649892996),(488,1026937276696404100),(489,1026937276964839556),(491,1040449725516685447),(492,115458788352121),(493,2292169806059954773563903186337800),(495,170159960956095201538446178750666138394644),(498,8560226112736668975239),(504,69823804943402543954854023),(507,1035941177416278150),(508,1035945575865442438),(514,12987079838376689000521),(516,8855405539813737554073),(519,337598494008041116387044492097518868603033),(524,8043748803320638677191),(529,64685353223780759960363033),(531,1013428127752880263),(533,923326993851793540),(535,932334193106534532),(537,986377388634980484),(538,4888610422728648514998616997470353),(540,61147003104702867452716371966354128924),(541,123155906297881),(545,1153060607928959133),(550,9335174029560744943764),(551,9150598491986426708088),(554,9335137992517187403981),(556,8302021208909404094606),(557,77682782190751096734187673),(561,7932955736241568268441),(576,824258247879999636),(577,74960116241681894742327441),(586,7564070381167729320071),(597,8191174119527405502606),(610,3394583752918306299933),(618,86871887806489),(621,113260906021007),(622,32644834507252272699064356),(631,1085497268072390852),(635,8265109732204750291094),(637,279256165802967060),(638,8191210155471250104462),(639,8523364137141049639047),(640,9224385467181551575197),(644,574473397349116151990498689177),(645,76473745650163272652595400),(649,20771459326487225480858085001590751248),(651,626467786025566774630070681732),(669,125908377215139),(673,119688342092277903713206338),(675,4685781376443353282171616854532244),(677,968375087236694163),(678,12986944727638283509791),(679,1720444884026662943),(680,69521167673658756234920070),(688,118211795779732),(690,136904768397465),(692,7674741838409926541447),(704,15436906723),(706,1139534415615606868),(708,8302003224201131188381),(712,824242854582845526),(713,120410952949910),(720,15436791894),(721,72846340956972236735357093),(722,126039224589476452859871317),(724,68725181423645),(725,1013428127954034847),(733,1139547610023682263),(736,1080990367828746281),(737,1085494519158907081),(740,1080981019094589574),(770,5030607103040759198264794079887496),(773,139102516387987),(775,1139528917520195732),(776,12544348975607361216585),(777,262463237744567271133242507268),(778,8080633274370178130068),(779,959367336615452819),(782,1711436585461522509),(784,4612122896730717134873),(785,13429788193594314162220),(786,896314743211597958),(795,120410952949913),(797,594281042256102087718092349572),(798,131957302001805),(799,1135039063399170220),(800,810733705035423879),(802,1116972980930379831),(803,279808000370424893023302664236),(804,1013427027905683604),(805,1080982120351064196),(806,14093884491595489198127),(811,8892371093253386739845),(812,4868347824397788202099940827185287),(813,131957436039342),(814,131407076245678),(817,4612172457768705761300),(818,1153060607929049303),(825,9335137992517186986129),(829,954875284611965093),(832,633901471333153050184327495877),(855,15436791929),(861,8892371098750877769924),(864,123709756727431),(868,76472491149954224238117023),(870,8892253977669553758348),(871,77380587431177754084917405),(872,10201538584),(877,99136086532888357612363801),(878,9335178533711067709628),(891,1013431976714641553),(892,2292093043198753985496359578574870),(893,117658214146076),(894,855785096552194183),(895,68725651185684),(896,1153054010859233485),(898,3318039),(900,9445872504553489522901),(901,1878047777884643353),(903,13134536690777708732457),(905,34156139369251541321482288),(906,136905372737705),(907,3318025),(908,77380587521265688409940052),(910,24764162152),(911,117111143178387),(915,3547417),(916,77380144799410672321093833),(917,3252517),(919,557138912068617926376648736870),(921,262474118076966323544475885574),(923,138555177050236),(925,1013431426488451100),(927,8117414155484079988869),(928,3547433),(930,1783483730447679532),(932,1819512527466643500),(933,1085494517279514710),(934,126458199482470),(935,1013430876867518663),(936,16644489336),(940,1013427027636887685),(942,15033876576),(943,14942340130748496445506),(944,1031448024424554697),(945,69823768085953089964859545),(950,3547457),(951,8523301086194899755143),(953,9335137996365679403184),(954,69521167673658755832266900),(955,123159664599136),(961,125358687854692),(962,100066162122806),(963,1878047778421514265),(964,14610298737421724516418),(965,1026900988382969956),(966,900800198816596040),(967,954843394345042004),(968,1134987379439861884),(969,2150098843603716459575852614696964),(972,229254349103124),(975,563000536660877337),(978,11363649242107258052628),(979,1753209),(980,80273342496894),(983,1950127363832848409),(984,3514721),(985,10470015001),(986,846777897163399315),(987,3449189),(991,8302025743298309906577),(994,500950148459655933253254766961217501470737),(998,3481969),(999,963850593599782998),(1010,1035908187637710950),(1011,684627416702812184),(1013,15385147554161062486037),(1020,1008886589873487968),(1025,9445746396065931976861),(1026,657604719426961424),(1030,851279847053607069),(1037,10604380185),(1038,13577312604388730732585),(1045,1153060607928934588),(1046,11275280424),(1050,138554573168781),(1058,7342659925882862485639),(1059,1441214007326769193),(1065,1153054010859307153),(1066,9445872508950864896200),(1078,1040449725718257799),(1084,64985740238497216365363254),(1086,72846562295392469364818062),(1089,711649014467035166),(1096,1013428127752904905),(1097,136905372770529),(1102,1139534415213011092),(1103,136905372786913),(1108,8855419053362740609158),(1109,549710363957796167558068674705),(1110,107598382910851808959569961),(1111,186922681524277),(1112,136350046290040),(1113,616566985794377865346520776836),(1115,1116972980930379903),(1121,1035946125218201747),(1124,1013428126947205273),(1125,1387164214594281513),(1127,72543150154257864512987270),(1128,75264044810566526567694486),(1131,968384433152532615),(1132,574473397090807682966138028164),(1136,7932928714642126086279),(1137,8892371098750474723463),(1152,23021427557448562566071506277631207028303213076628),(1160,1031445275242373253),(1165,1491011),(1166,1026930674324283433),(1174,67103315980377507874783391),(1180,8892362091552025682056),(1181,8892371100951109099721),(1184,1878056573977665577),(1186,1117012568181407864),(1188,1085494519158989007),(1189,66525352976425),(1191,123160269267102),(1192,1139547611097522360),(1195,68916889244808478203641988),(1197,1116972980930379896),(1198,981901280825409620),(1206,126457260007496),(1207,8523395679379462021252),(1208,544992733677715504),(1217,70125999540869394259697826),(1218,616563056637840618469367021703),(1227,15385039467770274029609),(1235,1878056576125411401),(1247,616566683636709944032788775009),(1248,63475357754257671850197139),(1253,1153045214095073481),(1254,999908529354784903),(1256,8191322743814277611670),(1257,9335065910729531097228),(1258,14647097636781151133702),(1260,9335178533710127866013),(1267,855785096552554646),(1268,779213455781740692),(1272,563009331076177940),(1273,3416421),(1275,9335034403677772824780),(1276,3416445),(1277,4612122919273994256444),(1278,4612172460519766851664),(1279,8781690632659889864870),(1280,9445872508949924913213),(1281,66498963570875804693971084),(1283,1139531116677685405),(1284,138003474981012),(1287,3383679),(1290,1013428127551529110),(1292,959382182841196677),(1293,136349240836228),(1295,169328347684889),(1296,9335079439123485098071),(1297,3121473),(1299,42540427899124553931712959405897261206),(1300,3416405),(1301,3579091739247865626644),(1302,9335137996365948010692),(1303,8707894651363880632489),(1304,8301967165713808564359),(1305,2629941),(1306,229251731456020),(1307,1040449725517078678),(1309,1013428127752511638),(1310,990909030104408265),(1311,1013428127148531847),(1312,8302016732800453058632),(1313,1153058409979388088),(1314,1139548159443697773),(1317,136902687924377),(1318,9445872508951536042172),(1319,262470492037476332793191841836),(1320,9297726528831848095785),(1321,89464348029142593159110694),(1323,7933005284632488460420),(1324,120960709206164),(1325,1153060607123431581),(1326,16644751480),(1327,8486484173537817460935),(1328,76473413554718502404137117),(1329,1044947826982305928),(1330,105015844151461),(1331,995415928467341340),(1332,9445872508950931939516),(1333,9445872508949925167261),(1335,169334790922293),(1336,136904701288617),(1337,3514709),(1339,208915598770235),(1341,950360688727212182),(1344,229254349103172),(1345,1153045214095057055),(1346,3449161),(1347,1040442028196872247),(1352,563000534983155732),(1353,563003283292266521),(1354,1035953266741813289),(1355,89464975092337560468619289),(1356,4612100382582011887636),(1357,1035942826683719814),(1358,68725181227028),(1360,557138005042184789482498416793),(1361,959379434061930644),(1363,138555311251631),(1364,1085493418036633764),(1365,905307647808536721),(1368,101165338624009),(1370,9187433413541708333080),(1371,563003285439946777),(1372,11806479219254102499369),(1373,8892344049661161619596),(1374,118210788761747),(1376,968389382095954055),(1379,8560320698775009566884),(1381,626473226597592426628607352980),(1382,14647012062339038109700),(1383,169333179719700),(1384,66498779337604652276875317),(1386,116560447070292),(1388,828762948898046100),(1389,100065759715352),(1393,68916815457832183499653268),(1394,707146514753626173),(1395,4685743239840147955732),(1397,13134644792563942072388),(1398,9335097462319832735945),(1400,8560320698775479427205),(1401,1153045214095073425),(1402,13134545706772720951337),(1403,1013430876867526815),(1404,4564094347066658453600804680122502),(1405,8892344063958369771673),(1407,15436030054),(1408,8302025743299115237535),(1411,3514697),(1412,1085494517682479270),(1416,8191322759755786788996),(1419,136905372737737),(1422,1080989268317118505),(1423,113260906135695),(1425,549700692219197857197899096214),(1427,5132043908952739868304146605154438),(1428,14362329143),(1429,136904768299161),(1430,89464347903039054343880729),(1436,31435797822528365793714184),(1438,99136086501361510953328648),(1439,99136086609449551411879943),(1440,99136086609449551411879961),(1441,14362329209),(1442,3547445),(1443,8449437548707872874653),(1446,8523395679379461947524),(1447,64382089111547529435299997),(1449,1157562001888608368),(1450,76472970819332340091953300),(1451,1531279404348022804),(1453,10920981453922841731110),(1457,828761849185280148),(1459,139104932995304),(1460,8191070527389523140750),(1462,1121499673590669476),(1463,1013430876867518609),(1464,1121500773102297238),(1465,9335097462319832473764),(1466,101167352012950),(1468,102767402575407293557022740),(1469,7674561691126296838279),(1470,16912449623),(1480,59847953106111429574983815),(1481,136351656697976),(1483,8338914727846705537171),(1485,122060220833942),(1486,126454441230361),(1488,77380587570808036982833302),(1490,8560320698775009263749),(1491,1135044011403051232),(1492,131957435981998),(1494,89464237222577360865640456),(1497,7674638263315883761806),(1500,119688268305299409180672066),(1502,169335864131637),(1504,89464237222577360865640473),(1505,1126024165952250003),(1506,8523364151435908800665),(1507,9335079443514820132892),(1509,69219342092158518741409940),(1510,16913318012),(1511,1387177408666705956),(1512,140754199715892),(1513,968374535333118078),(1515,8191322758108935544991),(1518,1080968925809016990),(1519,14363033684),(1520,136904768413849),(1521,100066162368542),(1522,12819210398),(1523,1044962122512515238),(1524,1121523316177813670),(1528,1040455223410835663),(1529,123709756727494),(1530,633901773527669423098173825172),(1531,118210789040275),(1532,136904567234744),(1535,896317493198864519),(1537,1121528813467541688),(1538,1153045214430601361),(1540,1153058409979240617),(1542,131951059410985),(1545,101166278189191),(1546,828761849185116293),(1547,123709756727446),(1548,37782658488106155097006109),(1549,1153060607928934601),(1550,1153045214095081631),(1551,1335320),(1552,84627943648308485461057558),(1553,1153054010859249871),(1555,1153045214363574429),(1556,905324690708570245),(1557,1071983720074371111),(1558,12544240880419003080729),(1561,3481957),(1562,101165338640517),(1563,136904701681848),(1564,9334881263145278742681),(1566,8707854109071897624645),(1568,846777897163235461),(1570,626464157218722869561510830228),(1571,1035937873579024425),(1572,76473745654667421163258044),(1573,1044962122310688903),(1574,959382182505652377),(1576,8707894644217054830756),(1578,1085494519158849702),(1579,89464237222577361335427080),(1581,6789226075723526119559),(1582,8523224525002509566087),(1584,549700692145365843257385468049),(1585,1157564208629399648),(1586,1139547611097014425),(1590,828762948898250902),(1592,8560329696077853819015),(1593,8191183131675536384150),(1594,1026930674659663941),(1595,8892344050210917417096),(1597,1080961229026295973),(1598,8892371098750475092104),(1599,792725353370058887),(1602,1139534415078768788),(1604,905309847033135237),(1611,1080973869852729385),(1612,1130533264211607716),(1614,125355601207437),(1616,1026930674659958889),(1618,9445818456959444811983),(1620,571997517344341360090379731103),(1624,995412629462950021),(1627,139104932995303),(1629,99136086640987943144554504),(1631,1139540462862303411),(1632,76473708756679523212951740),(1633,138003139313814),(1637,968373436358566035),(1638,16643981367),(1640,1026918033095172228),(1641,569514685130579030131716055190),(1643,10469974044),(1644,16644751446),(1645,7674777890300112208007),(1648,9150589481488032718968),(1649,136354877923448),(1650,3837377668280903565332),(1651,119860593524862),(1653,186931808477204),(1654,6383334645262242160775),(1657,1121528813735829657),(1658,117111747141780),(1659,1121523316177797284),(1660,1878069771674361948),(1661,138553901154425),(1662,564567156693471051244407005341),(1663,968387732626989206),(1664,74961555258889419034435704),(1665,9150553421901131186296),(1666,131957436039345),(1667,1040453574143418569),(1668,16912449657),(1669,12987070831177568526416),(1671,1135030266232430748),(1672,1139547610023370905),(1674,999920077985456290),(1678,15033417757),(1680,1040449725718405270),(1682,7932955736241568268447),(1683,62870636513462784875282448),(1684,122060220711091),(1685,76170591758968490734878868),(1686,8892262985418564313228),(1688,8043748802220925706402),(1690,8892375605650314944687),(1691,16644751542),(1692,981902380337037398),(1693,9335169515514481582200),(1695,8560329699926614810760),(1696,8892371093253386739848),(1697,9150670547930928717944),(1702,76171182117838041390915780),(1703,139104932995256),(1704,8412674679794329354372),(1705,968358042658701438),(1708,15301664868),(1709,126456052047926),(1710,8523224525002106986646),(1711,954862087519248519),(1712,5132068668962635908014202881851551),(1713,77380587633858430155210914),(1714,876599),(1717,131957436039359),(1718,959382182840967301),(1719,70126220933327874010955926),(1720,9297978721614351212598),(1721,1040449725516660871),(1722,1878069770600489028),(1723,7896021699202881994838),(1724,1661887643107762244),(1728,968391031363379333),(1729,1040453574143320214),(1730,968389382498754719),(1732,75264155684704446714396840),(1733,80273342496871),(1734,70126220951332925597876358),(1735,8892375589155761168519),(1736,15436070967),(1737,1884215),(1740,1044949476249747589),(1741,15435874359),(1743,9187564039927511089359),(1745,126454307217436),(1746,15436316700),(1747,12214657078),(1748,15436529718),(1749,1884342),(1750,923348437818286213),(1751,126459139055716),(1752,138555311235258),(1754,71335183677961894102401192),(1755,8117490733720443977873),(1756,7674638264415529607308),(1757,8892267488468435869836),(1760,126458199531606),(1761,1135044011402985656),(1763,131957436063918),(1764,1067478469435760772),(1766,936845489248256133),(1768,138555311210687),(1771,67103315804720627518144646),(1772,139104932864184),(1773,9445872513900143747292),(1774,238052656455700),(1776,7785431311701242953865),(1778,1013428127752511641),(1779,114856513184054455839531061),(1780,8892375604549394137252),(1781,207266330877972),(1783,37783101295547712826540085),(1784,999917328870596761),(1786,828761847507329157),(1788,7932991765588678590617),(1790,69521167687169556727668870),(1791,69521167673658758919274630),(1793,828749752879423623),(1795,968375085223182471),(1796,69219231389185426411004063),(1797,101165338624135),(1799,9335178527112722612397),(1802,1139543212379906212),(1803,1153058409979617464),(1804,6789108968389319204997),(1805,1121526065091354820),(1806,6457112614357020278920),(1807,118211795796118),(1810,69520245219352135872135336),(1813,120960709206212),(1814,1031445275242807497),(1816,968391031162069127),(1817,12214845561),(1818,959350843269693468),(1820,1126026915805282482),(1821,563012082606710825),(1822,120960574963845),(1823,1121528813467394229),(1824,986405430476644500),(1827,990909029500035205),(1829,15033663614),(1830,8301967182757513912470),(1831,1491065),(1832,8301958157964865118341),(1833,1013430876867518665),(1834,4464440867097980248089),(1835,169330495365149),(1837,819735405523927143),(1838,1031441426750709908),(1840,10604445793),(1843,13134550210372281212969),(1844,8117414155484080029829),(1846,1153045214564835473),(1847,1607818055877165076),(1848,118211594543254),(1850,77380144848956864352092305),(1851,140754200355017),(1852,117112082899092),(1853,4612140922126490574889),(1854,140752589652175),(1855,140754200436967),(1856,140754200355045),(1858,122060220809351),(1859,7859258815443112534069),(1860,999917328669073543),(1861,122060220833927),(1862,131957436178606),(1863,1819512527802261548),(1864,136905372795105),(1865,9335137996365948010660),(1869,9335178530961348853917),(1870,206716307120201),(1871,65894242622850078675615876),(1873,1139528917520589001),(1874,1139527817807241369),(1875,1139528917520195737),(1876,8892375592454497796232),(1877,8560257636834548449415),(1878,8560329692229227577479),(1879,138003609215111),(1882,1013431975708008605),(1884,8449599694788474871961),(1886,999917328669024391),(1887,1013428127551135879),(1889,1031441426146336915),(1890,120960574726291),(1891,1139534415481462938),(1892,8523332621290513440921),(1893,1013427028241186973),(1894,1040455223679312073),(1895,7674750867053080682629),(1896,8781695141207319584934),(1898,13577312605488242302993),(1901,136904701313193),(1902,13577312605488242360361),(1903,1711436585126035509),(1906,111225861386504545709457449),(1907,140754200436937),(1908,139104932995273),(1909,990910129816969369),(1910,8892253978219175354504),(1911,8892362086054467592393),(1912,64987400661665223802036359),(1915,1031445275377049801),(1916,824256599484973119),(1917,69218862422775455957721223),(1919,9335137994715606622356),(1922,828762947891413139),(1923,70126147096801536703266948),(1924,8892375602350102446216),(1926,905324692453400711),(1930,549711270947250233615007760526),(1931,999917328065290393),(1932,1139547611097530552),(1933,1013429776953188478),(1936,42041541452770861791971978035911262340),(1937,1139547611097129129),(1938,9150292209824074612856),(1939,1121496922798080148),(1940,1008928926910234782),(1941,1071983720276877513),(1944,1031442526463664276),(1950,128452537627004172000083993),(1951,70126147164364328548991125),(1952,1531292599292960788),(1953,131951194325124),(1954,8892402627796626940069),(1955,1008926177124515936),(1957,7674750845609181282439),(1958,968391027940466823),(1959,1035947774888738918),(1960,1139547610023387289),(1963,77380587593326032367927453),(1964,122060220588179),(1965,1153060608667254963),(1966,1884281),(1968,824258249356419222),(1969,999917325045104775),(1970,999917329071923353),(1973,103915929854108),(1976,130307229204685),(1978,990909029500002437),(1982,7932928714643804045465),(1983,101165338615944),(1984,702641815212294241),(1986,8486502191235465855176),(1987,1130507972356915350),(1988,954875284611965077),(1991,968375087236587656),(1993,116561655931021),(1994,1139534415213011140),(1995,120960709206149),(1996,1139534415213011077),(1997,1387177408263913492),(1998,107598235323379624643567657),(2000,7674552679528794226821),(2001,1035941177416278183),(2002,140754199961753),(2003,9150598493085333971064),(2005,77380587539282836839481501),(2006,1013429776953188485),(2008,59243416400319521383055493),(2009,8855247886883912065045),(2010,8412399899736201928725),(2011,828755250437587089),(2012,107599010140684363212816420),(2013,626464157218677831915835392145),(2014,860288145685758111),(2015,77380587552798587014054061),(2017,6678405983748827086872),(2019,702630817612669013),(2020,126453636186244),(2023,8264965591174996852832),(2024,8191286718314182787217),(2025,9335137992517053178015),(2026,824248351939559476),(2027,9150409306713055330424),(2029,80273342496889),(2030,1035908187637710935),(2031,8117535775214275813516),(2032,9298280511169976664088),(2033,136904567095465),(2035,80273342496855),(2037,206716306792489),(2038,1121528813467394217),(2039,8191340761509711290518),(2040,7822243731756700311687),(2043,9150598491985956544632),(2044,9150598490336890331256),(2048,74960189925075398150897784),(2049,7895909108658213396501),(2054,55617266207344130883035289),(2055,1013431426018943123),(2062,138552827412601),(2063,70126184003803232857030790),(2065,74959267587872811111186552),(2066,74961702832839809687953528),(2067,15033172055),(2068,60150848751903525773131908),(2070,6752310067929776644246),(2071,1153054010859290829),(2073,126454441107486),(2077,1884247),(2079,9335169517714511872120),(2082,4888635188480499354405059534512278),(2083,76473745605086036437499958),(2085,702630816807034901),(2086,3726625148993387438100),(2088,8818584112558756847766),(2089,8301967182756440096913),(2091,9187527987483609169974),(2092,42041541452770861791971978035911262343),(2094,140754200338633),(2096,9445746397716005118097),(2099,8560320698774204096645),(2101,74962108724252676436459620),(2106,981897982156275784),(2108,6715317451105015078933),(2109,1040457422299799716),(2114,1139540462795194525),(2116,8523220018653901873302),(2117,15436529790),(2118,67102135271651103913197710),(2119,810733703290069013),(2120,10201579617),(2122,75263897128512151328915510),(2123,1139534415614607388),(2124,1121496923200757896),(2125,228702579818544),(2127,15033417753),(2128,9445872513899338244253),(2132,8486204891529061244949),(2133,8412417914134711410709),(2134,136354877866039),(2136,1153045214430716063),(2137,1026935627428962436),(2138,1013430876330598559),(2139,124809201172684),(2140,8486186877130551762965),(2142,68010121088617062100770900),(2143,1031444175731146949),(2144,4462655056205404788154478449705044),(2145,139104932921569),(2151,7674561686727914750087),(2154,136904701190297),(2156,1013429776952729726),(2157,1139537711398125655),(2158,120960977641668),(2159,139102919499972),(2163,77380587593335930254500013),(2167,8892339564757392293904),(2168,6641530511650326749316),(2171,981899631221940350),(2172,13422764104),(2173,10470015073),(2176,8449626716386238996644),(2178,1044961022799651021),(2179,65894242622850079749456006),(2181,1044949476249731207),(2182,671105619348324376),(2184,10201391128),(2186,1085487370991116421),(2187,70125372288514444963946661),(2188,3726625148993387438105),(2190,15033376864),(2192,11275132968),(2193,15033229408),(2194,15436873824),(2195,16643981415),(2197,10470162529),(2198,2031779),(2199,1035908187637710969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2607457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c84673800901ad 0x9ac32a8db50c66 0x4162004c57f04c2 0x2ea432d8d8d0852) (w 0x1b940ba40a38afe 0x177c18d80090146 0x14425d802f0616 0x28e0e3889a8013)) (q (w 0x3840b180b38276 0x174c1ed904d00be 0x2ce206bc2bd03e6 0x20ac412835300d2) (w 0x39f42be8ce721b2 0x1b9c2dd85d30a5e 0x1a48478ce480d3 0x277c15e80d7135e))) (q (q (w 0x2942e981f3196e 0x279400489bd18ea 0x25e4028823700b6 0x435447d400985ca) (w 0xd7c13c405b8012 0x1564654406981e6 0x6fc480889b1e7e 0x26f428188770afe)) (q (w 0x1cdc034879f0b52 0x236c02d884f2186 0xb944bc80510976 0x197c00488fb0bda) (w 0x2960ea882480b7 0x424206bc1d51a4d 0x16c4d78145a1aa 0x209202dc00911f6)))) (q (q (q (w 0x2a4407081db1f6e 0x25444f2835f0a1a 0x23ec0ec884f066e 0x54e02d89df0012) (w 0x277c0a98715135d 0x2600488fb00b6 0x1e4c5668e8f0df1 0x29dc5dc875f03de)) (q (w 0x27e454086111f72 0x11e41868a2913e6 0xa6407880e508ea 0x31d42e5861b07be) (w 0x275c185891b137a 0x31a02dc979057a 0x18644128e1b1f26 0x199c76a82ad08e2))) (q (q (w 0x34143e58ba90cd6 0xd0415583110c86 0x279402d85df0636 0xaf426c84bb0616) (w 0x277c53888fb0bb2 0x2400f802f113e 0x110a02dc97900a2 0x1b8430c829908e2)) (q (w 0x26f43d9852f06e2 0x23ec02d86e71d02 0x7c44f89df14e2 0x1c4a02dc9790012) (w 0x37d41a9882508fe 0x5940b58d531882 0xe1409683350216 0x27944de889b0c36))))) (q (q (q (q (w 0xcd46888c370ec6 0xaf42ec805b109e 0x227c4ef8a7111f6 0x25e402888db005e) (w 0xf6a02dc009003e 0x30e408581eb1562 0x39c15e81d310ee 0x23ec4de8c7513be)) (q (w 0x435461b85b70bca 0x2400f83350aca 0x264bc805b135e 0x3964d7812913bd) (w 0x16c4d780092121 0x213c04680a48013 0x3b3478d8ec9083a 0xf9c2f58145135e))) (q (q (w 0x236028800900b7 0x1ea40e58fdf10ed 0x11246a9804b109e 0x339c1598d99083a) (w 0x3b34188856d0ade 0x138c51b8e770bd6 0xc2c0468d890d16 0x14400483e7005e)) (q (w 0x764059884e814b 0x1a2c51b80a5135e 0xbc185808d1b12 0x2ca2004c0510012) (w 0xce202dc02f00b6 0xc2c76284d10202 0x77c594408d8962 0x427a052c30b0672)))) (q (q (q (w 0x2a1c20e40b38ae2 0x2942b2884f0166 0x17ac359805b011a 0xbc004898d1cee) (w 0x1bc41e187b2814b 0x15944278e7713be 0x2ce004898d0bd6 0x213c059889f213d)) (q (w 0x16c04686d70aca 0x39dc01785eb0d66 0x339a059c009131a 0x148429989df1612) (w 0xddc1bc8e3b0466 0x1b5c4f280b3003e 0x23ec046800f0616 0x4c483d89bd00b6))) (q (q (w 0x263473b85eb0d66 0xc1a046c02f0012 0x277a059c2db020e 0x76c2e689af113e) (w 0x22c41282bb1672 0x1acc18583391d0e 0x23ec83d89bd0bd6 0x29402f84b100b6)) (q (w 0x4c404680b3003e 0x22e0178009131a 0x1d604080750f51 0x3841db81d92219) (w 0x1bc42e6851f09a2 0x277c1d584af135e 0x363c20d90f7093e 0x17ac73b83eb0432)))))) (q (q (q (q (q (w 0x2634098907b137a 0x20602d88fb0012 0x43dc24f90df0de1 0xc041e0841f0942) (w 0x39dc2f588db0102 0x2060458009131a 0x3dd426b811b0671 0x21dc2b88d1c811b)) (q (w 0xf8c180808d1962 0x236c20f841b07d6 0x339c68e8a66814b 0x2ce2b886f1090e) (w 0x26ba073c53521f5 0x206040882503b6 0x173430d8d791039 0xe5444f804113be))) (q (q (w 0xfac20e84710102 0x2941d583c10602 0x1acc46d802f0616 0x41ec4de8e770bd6) (w 0x23ec004898d0262 0x3c6a020c08b00b6 0xe9a040c57121ba 0x133c046868b1896)) (q (w 0x17ac359802f0616 0x13401287a8811b 0x118434585b309a6 0x2cc77484a9137e) (w 0x2044d7808d087e 0x39dc46d840d0822 0x1d4004898d0bd6 0x16e02d808b0082)))) (q (q (q (w 0x214040c1d5109d 0x17ac20a83eb0f52 0x22c0208075104a 0x1e4040405b80b6) (w 0x209402d83c10f52 0x2634045804100ea 0x2c7465d40418012 0x25e403589df01ca)) (q (w 0x43ea02dc9af0082 0x26340ec884f021a 0x4242045c9af0012 0x1c41d3408d9656) (w 0x2ca2052c163072e 0xbc04580b394b2 0xba045c009131a 0x244c680b38166))) (q (q (w 0x4643d9910c81cb 0x244c682e501ca 0x38ec28589e481cb 0x2fc42a990bf137a) (w 0x277c02088db1a2a 0x39400f808b113e 0x3c6004898d0996 0x8dc4de8a2114a1)) (q (w 0xce4141803a820f 0x177c61b8e812186 0x3c44cf81070afe 0x104017830b046e) (w 0x22c44f89df0ace 0x39400f8009131a 0x226c5808b2881cb 0x17b4595884f037e))))) (q (q (q (q (w 0x263446d80e511f6 0x2cc017808b0012 0x1bc2045c009131a 0x2634045856701ce) (w 0x2fc457140b38012 0x2cc4d740e58a32 0x10426484cd01ca 0x2ce004898d0116)) (q (w 0x27941af861b0cc5 0x2cac538801f071a 0x39604585030bda 0x159c294803b02d5) (w 0x1c84095884f0de2 0x23ec51089e519f2 0xa4059899f01ca 0x25e401789bd1aa2))) (q (q (w 0x133426485030082 0x277c004898d0116 0xee04088248053 0x312c17180c5066a) (w 0xbc1858d8d001e 0x93406b884e8103 0x11b471c80811656 0x2ea432d8db117d2)) (q (w 0x98413282811b8e 0x165c36988350c7e 0x15fc2ef831b186e 0x263426481310052) (w 0xa604584450012 0x213c0e5873b00b5 0x7c67c83350ef6 0xeac004898d1c76)))) (q (q (q (w 0x16e4ef808b0a06 0x279422685351c95 0x23ec06bc05b018b 0x1ac474085ed137a) (w 0x22c26680290d5a 0x4242014c009131a 0x1bfc072c01f066a 0x39fc35989af16a6)) (q (w 0xa432f85e5113e 0x165a014c08b0a06 0x4c42bf831b0cde 0x392073c5e50012) (w 0x23ea072c9bd1cf6 0x39c072808d811a 0x39fc35989af16a6 0x25e432f85e5113e))) (q (q (w 0x213a072c3ab0082 0x14a4595887701d6 0x1afc71d86f111f6 0x22c26680c513be) (w 0x3940148009131a 0x28844f240c58d56 0x23ec059805b133e 0x2634062801f14e2)) (q (w 0x10407289bd0012 0x21dc0e5884e80b7 0x1bc400f8529013a 0x2cc4cf8a21020e) (w 0x16c76d86b311f6 0x244c6808b11b6 0x16e02080e513be 0x7c37880eb0e75))))))) (q (q (q (q (q (q (w 0x2045958a71109e 0x196c6d8846d1c72 0x9941408dc71752 0x1b4c41a863f04c2) (w 0x177c18d8c370b2e 0x1324098805b0afe 0x22c2228009131a 0x35a014c0e50052)) (q (w 0x26f435880e5099a 0x1ab42f688fb1d02 0x244c6808b0052 0x1ea429284268053) (w 0x76438f811b135e 0x12b418581550672 0x35cc3d4405b933e 0x20608081111aa6))) (q (q (w 0x38ac2f6805b109e 0x12b42b086ad0d62 0x2634017803d133e 0x20201ec0090052) (w 0x70444d405b895a 0x15b44d784ad073a 0x16c427803d1c56 0x244c680290ac2)) (q (w 0x1ea408281fe8103 0x19c2b689af0102 0x4c467b804111b6 0x16c4278e2b007a) (w 0x244c680290ac2 0xf408b81fe807b 0xa42b0805b109e 0x339a01ec009131a)))) (q (q (q (w 0x26bc5f885190a4a 0x26342568e2b007a 0x2602880290012 0xa60068cb102d9) (w 0x26017869f0011 0xbe5a6813f1e85 0xbe01781351699 0x390201ec13b19fd)) (q (w 0x312c6384041895e 0x16e29b8a0280a3 0x441a033cfad1b31 0x20624884850692) (w 0x22a2045c00d1d3d 0x403c28e809d8026 0x108c4c840b38a5a 0x27600b809c818b))) (q (q (w 0x35e6028c2715e6 0x233c0cb8099094d 0x4c04540e5800e 0x148c29b809c81cf) (w 0x147c298809c81e3 0x29e37580a6820f 0x27c208dc4910139 0x25b2075c0eb06ca)) (q (w 0x4ae4bc81298012 0x5164e1869b13bd 0x5120a9c69b10ed 0x15644c8415d8012) (w 0x4444421416d911a 0x5ee0048d9082eb 0x1a6c42141858d3e 0x37ba0d1c0090323))))) (q (q (q (q (w 0x1a6c4e141b58b72 0x7fe34f892883df 0x83e00482078d36 0x36a20f7c00903dd) (w 0x445c55442198012 0x236210fc4930776 0x37842b2901f000e 0xefc2fb800909a6)) (q (w 0x4e470c424b9d86 0x2489088ee849b 0x99e1638dcc84a7 0xfe213bd0bf099d) (w 0x12b44484279939a 0xa0e85f8e2a8503 0xf8401e4299820e 0xa762f38ed0807b))) (q (q (w 0x19a150c3e11de1 0x373404942a99d9a 0x13c54d42ab8192 0x9b404f8bb30182) (w 0xace1df8508855b 0x367a08cc119003d 0x125c22a42bf8aae 0x42e085801e85b3)) (q (w 0xdaa16dcb71003d 0x257453580a11b76 0x128c3748fd31006 0xb860c19097116a) (w 0x4302171c4992179 0x15645ef42f3843a 0x6c46b08ad485f7 0x66c84280ab0c7a)))) (q (q (q (w 0x22d400f837105e6 0x281c4bd86b705c2 0x425c2ba82e302e6 0x26020d8c2fb0306) (w 0x6c417290db0d2a 0x1b9c503898912f6 0xbec2ba857705c6 0x6c60c18567212e)) (q (w 0x7a170c36d003d 0x81400f42e3860a 0xbce4f3801e840b 0x7a17dc303003d) (w 0x44c00f42ff8656 0x476172811c8227 0x7a090c2e50241 0xb940914115822a))) (q (q (w 0x40e081801e8247 0x7a07fc0ff003d 0xbf400f410f821e 0xc0e193801e85fb) (w 0x7a182c329003d 0xbdc00f42d785ae 0xc1e172833e85ef 0x832186c2e50675)) (q (w 0xdc400f420d85ca 0xc5e5b6801e8623 0x36a18cc80d003d 0x310400f40db85ca) (w 0xc9e626801e8637 0x7a194cb63003d 0x31b400f432b95b2 0xcd660a801e8667)))))) (q (q (q (q (q (w 0x7a19ccccb003d 0x33f400f433b867a 0xcfe50c801e867b 0x7a1a0cb4f003d) (w 0x261400f434b91a2 0xdc675c801e86db 0xdda1bccb47003d 0xb94783437785ca)) (q (w 0xe1e6c0801e870b 0x7a1cacdf5003d 0xb946af439d94b6 0xef67b0801e876f) (w 0x7a1e0c2e51ed5 0x3f0c00f43c393b2 0xf1e1728fb2878b 0x7a1e4c7b5003d))) (q (q (w 0x2d5400f43dfa01a 0xf8e172851687c3 0xdd21fad067003d 0xb94459437585ca) (w 0x102e71f801e880f 0x43c21c6c2e50719 0xb940db441185ca 0x104e38f801e836f)) (q (w 0x37a010c021003d 0x87400f40df85ca 0x108e1728640843b 0xdba001c003003d) (w 0x274c00f436f85ca 0xebe17283ae886f 0x7a02bc2e500ad 0x298400f4443964e)))) (q (q (q (w 0x11366bb801e8897 0x7a207c2e5081d 0xb94241401f8902 0x11b617288d888ab) (w 0x2602159c2e50565 0x382a172c9890012 0x30ac2014475876e 0x4247d844798482)) (q (w 0x5240a187ce88fb 0x1484299809c88ff 0x46e242811a8903 0x3fdc61390250af9) (w 0x3b3c31d44839396 0x28f40a3448587ce 0x28f20a3c4ad002a 0x449c4e24491895a))) (q (q (w 0x307c43c87e6894b 0x1ea458b88b6894f 0x12b45608f971e86 0x197c04e4147828e) (w 0x231468a44b78e5e 0xa0425b8ecd0aa6 0xe9225cc4ad147a 0x5547ba8101183e)) (q (w 0x305c20c84e6898f 0x546448842702a2 0x10662488147095a 0x33450a8c17002d) (w 0xe1c72d40cd8922 0xe1e51f84b9028e 0x10641c38e3d0239 0x1812066c4ad019a))))) (q (q (q (q (w 0x387c57d8b1702b2 0x109c2638f430746 0x12442cf8ef7095a 0x55460f81011eea) (w 0x12742c441598972 0x41421381511e86 0x12b40ac80cd1c8e 0x12b42688491028e)) (q (w 0x12b4448809c819b 0x51e06685250a32 0xa042278695096d 0x14642928147162e) (w 0x5bc7a140cd819a 0x26742d58932828f 0x5464c589ad1132 0x16d20acc29116f9))) (q (q (w 0x156420742819ad6 0x1bec43943878012 0xaae25182aa881f 0x1066611903f0af9) (w 0xeec31485f30b29 0x1e409f8162884f 0x42407e842a889f 0x2b2c343833c8923)) (q (w 0xc4408c85350896 0x112e00485a0867b 0x1a6c4c9800919b1 0x17cc88a841e896f) (w 0x131e225899a8973 0x35d225bc4b7133d 0x132628686ff0fd6 0x1292265c10d1cb9)))) (q (q (q (w 0x13362fb85e10d5e 0x3b0c6f083bf083e 0x14f226fc53b095a 0x74c43944e1887e) (w 0x17dc283c9ab09f3 0x20427082b30a13 0x14ec76184af09be 0x350c220863e8a2f)) (q (w 0x44045258a2f03fa 0x137c257868b077e 0x14760ed88208a33 0x92c07389ab0912) (w 0x20428b810d1546 0x3b0c257853b09be 0x3228bc519095a 0xebc357451988ba))) (q (q (w 0x10fc073848708ba 0x3b0c25784df095a 0x178435743af8a2e 0x145c25683af0566) (w 0x110422e80e68567 0xefc2fd8a2f0836 0x14ec6f084af0d16 0x14621d7c4df1d86)) (q (w 0x1a2c20d838515da 0x20840e888728a2f 0xacc266851683a3 0x137c6f084ad077e) (w 0xebc76184af0a76 0x20840ed89aa8567 0x117420d85e10d5e 0x10fc12580e70912)))))))) (q (q (q (q (q (q (q (w 0xebc15983710226 0x12b46f084df0102 0x3b0c1df853b095e 0xd2466d809c8103) (w 0x38b41df87610a4a 0x35b47618f4300f2 0x1784756424b8102 0x41c27884e08567)) (q (w 0xfa415084e9082e 0xacc3578079027e 0x3b0c7a1824b00f2 0x2042658e2d1ada) (w 0x6ec44b42a1877e 0x41740ddc9ab10e6 0xd2422d81ba8693 0x1bd41a44371835a))) (q (q (w 0x13d41b88bf91c06 0x41c254809d09e2 0x92c22e805900aa 0x132c6b68ec31e86) (w 0x204716843f0542 0xd24284841a8693 0x3d0c12582a100f2 0x2042658d6d1d86)) (q (w 0x142420f4349877e 0x1e412582a10692 0x132c1df8ec31e86 0xe92125c0811ada) (w 0xa8620f841500f2 0xea420d808f080d 0x3b0c29d83a512b6 0x2046b683bf064e)))) (q (q (q (w 0x116a1a4c24b0be6 0x132c35686b304f2 0x147c27a84f10566 0xa84243843f0026) (w 0x38b429d8ec31ada 0x1e420d83e90102 0xdc61df824b0be6 0xfa41b882790375)) (q (w 0xacc20d84f109ea 0x132c1a480790026 0x121c24e8e2d087e 0x2046b685f30542) (w 0x92c29d83bf1d86 0x106c1f486ae8377 0x92c2f980790566 0xf8a0ddc3bf0376))) (q (q (w 0xea420d853d011e 0x12740dd83a50866 0x92c2f982a1087e 0xc9c2658e2d1ada) (w 0xefc29d8ec30102 0x42dc313801a8103 0x2a4c41e401b8a7a 0x7420ddc865133a)) (q (w 0x74625086771dce 0x2fe442581cd10e5 0x2040e88c5104a2 0x20540e4883e839b) (w 0x127404081cd10ce 0x1a442bf86af0942 0x24420880d109d2 0x13cc72e8025023a))))) (q (q (q (q (w 0x121c00d84af09e2 0x105421f849d0942 0x17cc04083bf0836 0x39743128e3881a3) (w 0x170c29e84af09e6 0x72668783f920f6 0x210a0e6c69510d5 0x7460408a930d2a)) (q (w 0xefc75190df0035 0x33ec125ceef0be6 0x159c1f381cd03a2 0x189c27786ae839b) (w 0xefc34b81cd0376 0x1dda0ddc0d10102 0x72406841cd8a4e 0x1aba0e4c1bb039a))) (q (q (w 0x1d841df8d390d76 0x7260e485250d2e 0x21c01280571cb9 0x1a544d14057877e) (w 0x6ec0e480cd07ce 0x3ac43941bb81a2 0x19dc356884b13c2 0xc420f859d0c32)) (q (w 0x17cc04083bf004a 0x3cc429d8b111e62 0x2aa40f586208063 0x33412584f10a7a) (w 0x168c10f820c81d7 0x72655485f30d66 0x278443980eb1355 0x107c01381c91096)))) (q (q (q (w 0x13c429e84e11552 0x3341f3824b0062 0x3442f98081077e 0x6ec52e40318376) (w 0x1b9433c40eb8062 0x119c58b8d0f0c4e 0x2480f83f9081a 0xefc068803101d6)) (q (w 0x24e429e40318be6 0x11b4345807b084e 0x108c06f8e5d1dfe 0x2041df8031000e) (w 0x2bc408e40318be6 0x133c26b868b0962 0x17cc04083bf0062 0x1ec75480128063))) (q (q (w 0x12bc1c283a7084e 0x133c48883630d16 0xc42f983bf0a76 0xe9c2438efa81a3) (w 0x14ec25880e7070a 0xf9206fc5f3077e 0x256a075c013090e 0x91c52185b3225e)) (q (w 0x19c433b809104a2 0x105456385950942 0x4141d283a90836 0x20429d80df1cba) (w 0x344299852101d6 0x2461df85f30062 0x148404880570971 0x17cc1df803101a2)))))) (q (q (q (q (q (w 0x3ac1fa842e8063 0x3974020868b01ce 0x17cc29d81191546 0x1061df80310826) (w 0x1054267849d0035 0xe94215842f074e 0xc420985f30a76 0x442a00dc041077e)) (q (w 0xcfa02bc0eb0926 0x6a048c3f50d16 0xc404883bf00ae 0x40a469b401b8be6) (w 0x1a3472e859d05fa 0x17cc04884331d0a 0x133c27884130a76 0x6c25783bf0062))) (q (q (w 0x278c2a489fc80af 0x1abc26389e11356 0x437c3b080570c32 0x15fc88584710a06) (w 0x17cc04884331d0a 0x133c27884130a76 0x6c25783bf0062 0x19dc17e859c80af)) (q (w 0x15c068c6ad0d66 0x14ec04884332216 0x6c2578e5d0826 0x15e1df85f30062) (w 0x6b40de81c51029 0x12c02486af1096 0x3a1406880570836 0x1d8402080810afe)))) (q (q (q (w 0x133c27a84f11cba 0x10cc88584a1095e 0x104c29d80910036 0x1061df85f30062) (w 0x10456382f70d21 0x12bc72e84cf09e6 0x17cc1df80310036 0x12c425780e68037)) (q (w 0x10602c88448063 0x15e416825311ed 0x3ba435685f11441 0xd5417540598dca) (w 0x2463d787e28103 0x672068c3890c99 0x342a06fc099022a 0x1bcc7ad40e788f6))) (q (q (w 0x24660836b2112 0x4160798b7881d7 0xfda0ddc2a30b69 0x242188bf30d82) (w 0x7164ea84c0837b 0x1b820e4c7990fb1 0x29a20e6c6e90622 0x306c67341d18a56)) (q (w 0x418210fc6651396 0x36c14642478ab6 0x247a740db9d8e 0x154c4a2424b928a) (w 0x53c115902c84a7 0xa3626487d884f3 0x14c026856f0191 0x53c5ee832109d2))))) (q (q (q (q (w 0xb5c5ff88930d62 0x1b4442542a185fe 0xbde6b889208567 0xa464c68291133d) (w 0x29cc3fa8de70985 0x3cc1758755168a 0x11c20042fd86be 0x110420b404780c2)) (q (w 0x1a2c1f84327888e 0x247462a8c46867f 0xc043a58f428693 0xd8e1ca88208603) (w 0xdc609a813f12b5 0x26221c2cfe300ad 0x1dc02b438985f2 0x2409a88c280ef))) (q (q (w 0xe563518924826b 0xc0626c81df0601 0x3d1a1d7c6510539 0x408a1dfc55f0aba) (w 0x6be0d981af0156 0xf8e0a686a11079 0x256a1f2c6a11111 0x3b44b3436386c6)) (q (w 0x204c34b882081db 0xf961f2888e87e3 0xfd60e581b91051 0xfd61fa84d5104d) (w 0x398444581bf107d 0x10367c087f887f3 0x104e182810b0655 0x3fc00c81b91105)))) (q (q (q (w 0x1f44004415821e 0x105e4288883039e 0x70c00c807d0ffd 0x5ac09984170372) (w 0xc8220bc1651c16 0x44c20a8ff11826 0x105618282d7082e 0x105409c82d718b5)) (q (w 0x2a744f04417860a 0x103c01b86af012a 0x58484c80e10226 0x31747868aa1082e) (w 0x307c18282d71462 0xde20a813902aa 0x102c22686971289 0x3d0c21784a70866))) (q (q (w 0xc2c08780ff0856 0xdc00f8155183e 0x7a01bc4150272 0x44e01b810b0272) (w 0xd8a207c413006d 0x3d0a1b1c8970386 0xc1416b840b066a 0x102e34b8590866b)) (q (w 0x1f41f881c30689 0x4cc19a83630816 0xc142078141027a 0xdc085816b0226) (w 0x71c8134037860a 0x248194113806e 0x131c09c8113112e 0x71c88e41138282))))))) (q (q (q (q (q (q (w 0x44c1a280370226 0x219a089c1410272 0xf7c8958815039e 0x58403e8027077a) (w 0x55460f8305021e 0x7a087c113006e 0x317414b401f8226 0x104c00f80ff081a)) (q (w 0xdc18282d7135e 0x103200fc10f0226 0x3fc1c1912b1c06 0x43c01b83050216) (w 0x7c18281130656 0xda40df86d1003f 0x3fe24f8a40806f 0x31407f8f4b01d9))) (q (q (w 0x652062c97b1322 0x3b604c831b0342 0x3d7207fc04d219d 0x40a45eb83a709fe) (w 0x2dd41798fbd040a 0x1e9c0a685590672 0x2052085c2d7006e 0x20fa087c7fd03b2)) (q (w 0x4472089c1d503b6 0x42c368813383b2 0x299463f410b803e 0xc6404f87f9062e) (w 0x3ef41c781150206 0xb6c19583210666 0x4e616b88bd1356 0x33b463f8cd1062d)))) (q (q (q (w 0xf1418c8379013e 0xc841998fbd022a 0x307c42582db0656 0x60c16b813903b2) (w 0x44c08783f90216 0x387418e4139803e 0x2647de8319004e 0x65619482fb05c6)) (q (w 0xb5c60f83c50fce 0x4540ca41a18306 0x6840ec88bd1f9e 0x43c09c81490286) (w 0x7c16b83f90226 0x127c05980e48273 0x373455d848d0932 0x39605781150132))) (q (q (w 0x3f5c7a18c030555 0x524110829b01ca 0xe4418e80af0286 0x45407640e585ae) (w 0x27dc6e88e2481db 0xea40048fed0d22 0x3d0c1d3842b085e 0xc640768fd70866)) (q (w 0x5240a682d70682 0x24c0d340ed8286 0xc5c0c68c091c4a 0x128c60186eb0012) (w 0x78c03188d31faa 0x52407280ed0016 0x1a6c44d40e585ae 0x22c40df8009111e))))) (q (q (q (q (w 0x7c085813901ca 0x213c0d188b081db 0x42c09c80e501da 0xf8c41440e5803e) (w 0x1ff400481c31086 0x394085801f1096 0x204c350881881db 0x206c410814d0012)) (q (w 0x42c07280ed03aa 0x2434d881881cb 0x42c0ea8821104a 0x300c5ab883881db) (w 0x186c39c88491452 0x20f426e823d02b2 0xaec420836d0b7a 0xc5c02b837903d6))) (q (q (w 0xc6417c82251f7a 0x4641e288290426 0x210c190833301c2 0x2416d832b0386) (w 0x3b460f884b0ffa 0x42c0c1801f05ae 0x213a076c0e50272 0x7c42581598346)) (q (w 0xa841f2418d8216 0x30404f8c9d1f7a 0x134029822518f6 0x40c08a80091e86) (w 0x3fa060c319062e 0x385c11a834b193a 0x30425186eb1fda 0xc841998319062e)))) (q (q (q (w 0x2416d832b16ea 0x3b4072813905ae 0x433a060c18d037e 0x318437e8fa70142) (w 0x234c05581e71f7a 0xf244ad40ed8946 0xe447de8319040a 0x338a08ac2f311a6)) (q (w 0x225c4f1811518ba 0x3940c681bf0182 0x335a060c2d70216 0x1b4406080e58396) (w 0x56406e410b803e 0x45600f80c10216 0x21dc09cc0091b45 0x42c06e81150396))) (q (q (w 0x372060c01f0182 0x7c06082ff01ca 0x30417f80dd0da2 0x18bc0e640e5803e) (w 0x7c159410b8a5e 0x11ba08ac0c105fe 0x11c432180b507de 0x2074333809d043a)) (q (w 0xaf430c86390516 0x27c2b44159940e 0x42c41290d90886 0x1a1c5eb8693140e) (w 0x3942ac811503aa 0x3a6c38e8158831b 0xc0c02b85d7031a 0x304085852f0622)))))) (q (q (q (q (q (w 0x15d20acc0e50ab2 0x281c0ac88211ff2 0x4540ea82ff0ab2 0x56606080e50a5e) (w 0x208404a81191f75 0x464010833c831b 0x3140018dc08043 0x8740cd869702e6)) (q (w 0xfc41488fbb013e 0x15c17f8159031a 0x4540ea80c10606 0x84130852f0622) (w 0xd3c16b80e50216 0x39408580c105fe 0x863d380948007 0x2747c3863303c9))) (q (q (w 0x18546228e4d0456 0x14bc18880210232 0x312010cfbd0292 0x155434b81ab030e) (w 0xfc404a8c610156 0x52401083e1067a 0x51a010cfbd00ae 0x10dc19d8199005a)) (q (w 0x2562978311043a 0x842ac82791645 0x8616b80950292 0x4c1d2855917ad) (w 0xe7400689f7002e 0x3f4c34386b70c5a 0x841e181cd0dd2 0xbfc181801f0006)))) (q (q (q (w 0x14bc08a81d50182 0x1564339400381ca 0x234c34b88051172 0x54005801100c6) (w 0x39406082ff0006 0x1392001c11503aa 0x285475a85930116 0x37a010c559147e)) (q (w 0x34b4055809300da 0xb3417081e70196 0x1564455809f0946 0x860a683390042) (w 0x1b641286931041 0xbfc00f912d0042 0x75407280c10606 0xb8406f4021822a))) (q (q (w 0x256a045c1af18c2 0x36ec18c80df01fe 0x3fdc0458fa70142 0x128c16b832520a6) (w 0x6947fb819a8117 0x27c16681e71a5a 0x128c1c88fbd0632 0x37c7eb808a812b)) (q (w 0x2847d3408b812a 0xc6421a80af1576 0x13f413340c58946 0x3e9c82980b11fae) (w 0x37e251852d1fee 0x22c0b781030331 0x208404a80c501be 0x39406082ff0f4e))))) (q (q (q (q (w 0x44b4010811503aa 0x2722010c0c105fe 0x27944ef89bd15d6 0x42c4602809c8117) (w 0x156c73640958166 0x8437680e5012a 0x1b406082ff0006 0x4540ea80c105fe)) (q (w 0xc88e89aa8007 0x4540ec80c105fe 0xc01b88b08007 0xe00f80c105fe) (w 0x74200fc94b126d 0x326436f40218dd2 0x16e216805a806f 0x44ba036c5f51459))) (q (q (w 0xe8c26c8f430e96 0x17f432e8680812b 0x25446986eb1dd2 0x1d2c13483d30852) (w 0x127406683a309b2 0x1a544ad40959e86 0x1f9404a88930183 0x13641d18f430e96)) (q (w 0x3d0c4498a1a812b 0x16240e58018818b 0xe8c60f81bf10f6 0x25406290b307a2) (w 0x3f2200cc7a900ca 0x7643fc40658012 0xe8c60f8019012b 0x1f3c0048fdc8033)))) (q (q (q (w 0x231400488b6818b 0x139a06fcd8b0f52 0x191437286b102b6 0x647a188790ac2) (w 0x1e4406f83a7074a 0x2514632805881cb 0x3d0c07287cf0d2e 0x37c2158433085e)) (q (w 0x14d408e40598f22 0x252072c4d3099e 0x1f9c7f387cf1f2a 0x16600c879100b2) (w 0x22da07fc1c90d51 0x15a081cf431dd2 0x40c3c8410b8c02 0x10ac21790750f52))) (q (q (w 0x1e1a081c0df0866 0x1a8c43c41158762 0x1644fb8fdb0496 0x10bc21587910866) (w 0x3c8c72d411981be 0x3d0c125911900ae 0x1e442198fdb128a 0x40c06f842f0856)) (q (w 0x4643f380590f1e 0x1b603684068207 0x251403681030f15 0x641d48f431fb6) (w 0x10bc21587910866 0x376404a406d81be 0x1b43728bd10fce 0x138a081cf430f22))))))))) (q (q (q (q (q (q (q (q (w 0xbfc0ec87f915f2 0x1b945e887e70206 0x27dc1d383a51e86 0x10bc21587910866) (w 0x166036805901be 0x37a036c49d0235 0x157c7444015802a 0x40e0a6847e81bf)) (q (w 0x43a08cc559077d 0x24461410f8226 0x46e0048f848227 0x27020a3c009208d) (w 0x45c01441438286 0x56603e847c8053 0x325a017c063005d 0x34c5cb40638692))) (q (q (w 0x56e286851281a7 0x142a0c3c64b06f9 0x2d432c418d819a 0x6562ec83da816b) (w 0x15a0ccc3650989 0x17fc02b41a1866e 0x69616480568347 0x15a0d3c2cb00ad)) (q (w 0x180c02b41af8bf2 0x7362fa80568393 0x15a0e8c5e300ad 0x17bc02b41e38bd2) (w 0x816197805683cb 0x15a10ec2cf00ad 0xb0c02b4221858a 0x8f612a80568457)))) (q (q (q (w 0x15a044c08900ad 0x20c02b408f811e 0x1fe03f80568107 0x15a039c07300ad) (w 0xcb402b407b80f6 0x93e127805684ab 0x15a111c22300ad 0x89c02b42298452)) (q (w 0x7f60fe8056844f 0x15a101c20300ad 0x94402b4087810e 0x896112805684a3) (w 0x15a12bc25700ad 0x96c02b425d84ba 0x8ce11b823280af 0x83211ac2370469))) (q (q (w 0x8dc168420d846e 0x99e11b82d284b7 0x181a134c2370c11 0x8dc049428b846e) (w 0xa6e11b83068127 0xc320c9c2370325 0x197c3e24237846e 0x16602c8a1a8543)) (q (w 0x92a146c28d0d51 0x10ac3d4869b0d26 0x832125c42f0866 0xa1e2ca8599050e) (w 0x16c2155c1a10d65 0x25043ec42b3844e 0xb1603086128587 0x92e0aa8c1f0495))))) (q (q (q (q (w 0x16455b80a70ff1 0x1e3412587e71e86 0x7cc88c8f9b0182 0x92c3f380f300b2) (w 0x3042f88286814f 0x647a180a70f16 0x2450d40a78752 0x162053c0a70fca)) (q (w 0x16612587e7156e 0x1bac35a82051cb5 0x29c0d180590ff2 0x256c00487e51e86) (w 0x3b2c04a40599fb6 0x12b400c8561023a 0x92c3f380590f1e 0x1f3c13880c50033))) (q (q (w 0x1bac35840598032 0x196032895a812b 0x5dc40b40a79fb6 0xbb2060c869111a) (w 0x760778157003a 0x15e11381e300ad 0x9c128854b014d 0x31612a8f7c804f)) (q (w 0x26c0d2807f0195 0x69c11082728137 0x5de15e819481df 0x6564d38ae51281) (w 0x191c03082950e65 0xaf40bb8b5b0702 0xd543e4873903e6 0x71c44b417786b6)))) (q (q (q (w 0x94646982af0443 0x174c5d682c514a5 0x5dc12889da84e3 0x3841d885030a0a) (w 0xe8441080f710e6 0xd7c4f085d303e6 0x85c4e287931262 0xd541ad873904e2)) (q (w 0x413407c89cf01d2 0x114c69d8250850f 0xec40bb878913b6 0x208407b887301c2) (w 0x27842e981f30742 0x27143c9893106be 0xd6c39c8271042e 0x3e44e780e906aa))) (q (q (w 0x188c4564177a09a 0xfc3ce847b1866 0xa1c0bb8425097e 0xd7c3bd85d30762) (w 0xd6c39c8271042e 0x3e44e780e906aa 0x7743bc89d50f82 0x11dc01f4177a09a)) (q (w 0x7743bc81770842 0x85c3bd85d30762 0xd541ad873904e2 0x413407c89cf01d2) (w 0x273c1aa8271008e 0x3e407485d30762 0xfe3bd8739209a 0xba43a98c330e1d)))))) (q (q (q (q (q (w 0x554124803f03e6 0x3c14053403f932e 0x9540418077049e 0x3e62ab8252808f) (w 0x31a0bbc22b1b71 0x832024c0cb0092 0x1144142802d805a 0x9404941dd8b36)) (q (w 0x5a409e80a68457 0x3f4053413d9efe 0x8940a78322849f 0x387c7388cd284a3) (w 0x2240b44253895a 0x594470824e84e3 0x30d4127c14102d2 0x1446cc80a6850b))) (q (q (w 0x17842bf82a708c2 0xbb2028c3e71e56 0x2b041ca40e381c6 0xa9e6588e46850f) (w 0x1ac4356828b0341 0x6bc15542af8012 0xb266ee87bc858b 0x16ca129c14104a5)) (q (w 0x387a165c3eb0452 0x80c5d242cf9bfe 0x6a2101c1d10afe 0xfda0d4c1e507ce) (w 0xb462148e790846 0x1582169c2050729 0x168c10642d78796 0x2f141138a7a85b7)))) (q (q (q (w 0x3ba170c2550282 0x954062825d05ba 0xeec2f98314818b 0x1460ef805084bb) (w 0xf5c1f9833f09ed 0x7cc737870e85c7 0x8140e486b285d3 0x353c0c981a285db)) (q (w 0x3d6c13c42f396ce 0x111c21185631eae 0x354473883cf088a 0x1c0a78e8b01ca) (w 0x2d9c2f884ad001e 0x192007c6e510aa 0x45e307860b022e 0x15420a7c4ad059d))) (q (q (w 0xb3e00484ad1e9a 0x4492025c04b1e99 0x7445f342f98012 0x34c69842fb844e) (w 0x3a8c52c8065157a 0x1a9c45e84ad050e 0xa1e00485811346 0x2e00580110029)) (q (w 0x340098017014d 0x56295851b0023 0x165474987730cf5 0x376c1a3868501de) (w 0x734313800b149a 0xbfe2ab8ca4839b 0x23244ff82a50171 0xfb443e88531d7a))))) (q (q (q (q (w 0x96c33f40b98aae 0x83212dc65d21ce 0x4c02c4303806a 0x19fa006c00d002e) (w 0x33d200bc4970c62 0x42182c2df023a 0x98e61182630e02 0x16603b808300b1)) (q (w 0x11e12a804702d1 0x20e04c807f0185 0x22412a824d0279 0x4f6239854c8133) (w 0x3e3a0a1c4b50285 0x354435424d84aa 0xc360588010860f 0x1302188c06d15ed))) (q (q (w 0x125c008431585ce 0x27c0d280ca862f 0x1cc0a58b908197 0x2cfa18cc3f30452) (w 0xa9411a431b87ba 0x18415a8242863b 0x15143c481c5149e 0x36da09ec8af027a)) (q (w 0xb9c09e42b58922 0xae43638f4106b2 0x1d0430e80e708f6 0x1f644fc8a290fc6) (w 0x1f7c3e687e10f62 0x39e28685d70d52 0x2cb461081270f25 0x654070904c824f)))) (q (q (q (w 0x14e029831c827b 0xe7a0cac0e1036d 0xd7c4b8406180c2 0x13241af909a85cf) (w 0xca61ac86c6863b 0xcae039807f1e85 0x82e136820b07ed 0x92a196c2ad17ad)) (q (w 0x395c43b41118222 0x92e3f18b45131a 0x1ea2197cfc71319 0x162199c0fd0212) (w 0x78c11380c50a96 0x9540a08160818b 0x3bb418680c8866b 0x3ef40d282ac861b))) (q (q (w 0x2ac128822500ba 0x95419a83330632 0x17600580890276 0x3bb4186848f0021) (w 0x1747194225843a 0x71c0ed889b104a 0x42419a405d909e 0xc7c16f8059014e)) (q (w 0x172128c25504a2 0x534414405d8d26 0x1760ec805c855b 0x17602e869321f5) (w 0x8d2186c55f1155 0x11ec772433598fe 0x281c186809c866f 0x27600586330c6a))))))) (q (q (q (q (q (q (w 0x226c30c8ceb01d5 0x28a42b381c7103a 0x1aa43ef87cd0fb2 0x2c4bc89df08f6) (w 0xc4c2da430d8282 0x157c1f681611fa2 0x3ac23c80f100be 0x3b7444d86190c86)) (q (w 0x159c0e382bd103a 0x1f8458387e30e82 0x11ec35487df0f9a 0x2c0a0897913be) (w 0x20942bf830d01c2 0x277c3ef87cd0542 0x1a9c4bc87e1160e 0x3c635487e30e82))) (q (q (w 0x166c00281eb01c5 0x1141d583b3013a 0x30845a086db1136 0x2094078884f0382) (w 0x1c9c00f86a70542 0x2c1c3f18b450e82 0x1aa43ef87cd0fc2 0x277c23d893509b2)) (q (w 0x2ae2002c57f12f2 0xca40738edd04be 0x1db44f2850d0572 0x1f343ec89f90fc6) (w 0xbc402e86a90fbe 0x25e44ef847b09b2 0x147ce89bc808b 0x1f644f98979008a)))) (q (q (q (w 0x1a4c7ae805d0d52 0x1160058a26800b 0x39e35486930495 0x1b340084005800a) (w 0x22ac0d5855f0316 0xdac1b98391015e 0x3c60058a07029a 0x2c40f3855f2119)) (q (w 0x586005814d091e 0x126c6db8b7b0665 0x3c400885370142 0x27920c5c161140e) (w 0x764427818b051a 0x76c41281c71136 0x163498005126a 0x3e4c5e5802d006d))) (q (q (w 0xb636f819d0d0a 0xa941368d290649 0x62e0a083910366 0x1861fe80610805) (w 0x126c6db8b7b0921 0x12440ce41ab8142 0x34d412c8f9306d6 0x18b42bf85dd09de)) (q (w 0x19ec27741c18016 0xd3470a86270382 0x2dec29b82b48383 0x3c450381370022) (w 0x2c0e0888d02c2 0x3c40d58010826f 0x3c60058a0702c2 0x3c40d5c5370021))))) (q (q (q (q (w 0x39a078ca0702c2 0x2f82002c699000a 0x278c4278141008e 0x81412a884a808f) (w 0x24d40ec804681cf 0x223c04c8818808f 0xab204cc0091086 0x1a6c04c424b8282)) (q (w 0x3af4792409983b6 0x1b3c5fa8ce1128a 0xe441c7836b1f56 0x225c3798a0704a2) (w 0x76412580991096 0xc2c02385670a06 0x5a204cc1c70016 0x5ec4f1424b8276))) (q (q (w 0x1e12128c04702f7 0x68409a80590496 0xfec34f89311066 0x94604c825103b2) (w 0x5ee04c817b1269 0x247c41981c90555 0x5ec0ec8b930d3e 0x36aa04cc2510132)) (q (w 0x68c78c817b840a 0x281c11242518012 0x71c41088970112 0x2c062422583b6) (w 0x764112884a818b 0x3eaa04cc09904a2 0x68c35642258de6 0x97e34d82e484a3)))) (q (q (q (w 0x2d1450f428d931a 0x4041eb80648543 0x26427c4065895a 0x242878da28557) (w 0x264197825f065e 0x1604069425f8556 0x3a8c77b80d38022 0x108c08e814f1ce2)) (q (w 0x62156c4ad0822 0xad608080591c0e 0x296471e82ad0342 0xaac004825f095a) (w 0x134204cc5030132 0x97e256884b021a 0x21cc28182ab83b2 0x278428689890a22))) (q (q (w 0xaac4c442ad8132 0x43473042ab90e6 0x32408742b994b2 0x1ac4859826d047a) (w 0x1bc485f8e1f0d5a 0xae42af855d0296 0x159c08685c90096 0x12b471e8d150012)) (q (w 0x36940058a591c56 0x7245d340c98012 0x43c28880c8821f 0x370a064c5670a06) (w 0x159c06481d91fc2 0xe2435182f68193 0x324286898c821f 0xb9434d8099055a)))))) (q (q (q (q (q (w 0x26415680c90a1a 0x1a8c34d80468193 0xab40648009138e 0x68c04640478132) (w 0x2b6a046c2ad008e 0x1acc10281a103b2 0x11c156808d0346 0x9cc16e831e808f)) (q (w 0x2bd2046c00b1f7a 0x210a04cc1f31cde 0x21a2064c86b021a 0x213a0e4c841021a) (w 0x157c704423d9c6a 0x20a40868850855b 0x2640e481c7055a 0x29641d580e10192))) (q (q (w 0x241af8d151c56 0x43c17241c98016 0x144415581d90392 0x11c28186bf0a1a) (w 0x7260ea8820821f 0xab4155cdf11725 0x12b44f181c7112e 0xd741d580991372)) (q (w 0x27144f08ea710e6 0x38f426780e100ca 0x140c4c484ad09a2 0x764425810f008e) (w 0xfe26c803e80cb 0x386405342b992ea 0x65c11b816f06ce 0x4ec31980a101d6)))) (q (q (q (w 0x19540dd40eb8016 0x33844a281b307da 0x4ec7dd80af01d6 0x3ae005857f140e) (w 0x208415c89b90442 0x159c28180e103b6 0x764425810f13c2 0x11c032850f10e6)) (q (w 0x2e4411782248377 0x3ac79283f300e2 0x225c09d81db1042 0x6ec82689b9038e) (w 0x11c2b3850312ea 0x764425810f13c2 0x2c032850f10e6 0x446f0832681d7))) (q (q (w 0xf43798a371742 0x71c44b8a070276 0x140c07581df07ce 0x212c08789e10ace) (w 0x194287887303b2 0x8da075c00b138a 0x76c0b2882101e2 0x832078c13b01c2)) (q (w 0x3c444b41bb86e6 0x43c02389e1038e 0x143c43981d91096 0x4dc49840f180ca) (w 0x190c410869f0a9e 0x1fec8828f4503b6 0xd451a83cd041a 0x189c27781eb13c6))))) (q (q (q (q (w 0x26e42bf8e150bba 0x27840238975209a 0x12ec0ec884b021e 0x3c4032850f10e6) (w 0x28dc6f08d40806b 0x225c503813b1a86 0x3ac01a81df038e 0x764425810f13c2)) (q (w 0x2714032850f10e6 0x32201ad1270016 0x2452c81d903a6 0x1961988284808f) (w 0x71c447813b03fe 0x21ac0ec88431392 0x140c02382e50a1e 0x1652023c0350012))) (q (q (w 0x376c3428e930606 0x76411e40c98c4e 0x1a6c0c1898d14b2 0x1a6c87d40eb8a06) (w 0x192075c04701d6 0x3ed449380f18282 0x42440788934821f 0x143c0a9869b0d46)) (q (w 0xd6023803501d6 0x2c774800f022d 0x1b942f880c8801f 0x2684131897e808f) (w 0x38450080988193 0x296471e83ab079e 0x11c77484ad1c56 0x2c3728f5704c2)))) (q (q (q (w 0x25f408f883a81d7 0x98402380c901d6 0x32600586e51eae 0x2482075c0d51345) (w 0x3ac77580b70d46 0x32412841178012 0x2407586e5022e 0xa642328e308193)) (q (w 0x1ac414587090326 0xfe209bc0090d5a 0x1b9c0a9c9a1055a 0x33477b8286844b) (w 0x4da117c4ad1c7a 0x29642e4822f044a 0x8be0058d151c56 0x25f441d86e7023d))) (q (q (w 0x448a117c22f023f 0x3ac2c1818d831a 0x45c117811f0012 0x430c16986b2822f) (w 0x24075818d035e 0x37644be411f823e 0x45c08f81a11dd6 0x32601a85030192)) (q (w 0x224c0b681bf1081 0x98a08bc4d902a6 0x2644d1811f8dd6 0x29641d580e1022e) (w 0xd7c0048d151c56 0x1ca40de41178016 0x3d400841538dd6 0x25f415f86eb02a6)))))))) (q (q (q (q (q (q (w 0x54c18b40f5822e 0x45e15f86eb0afa 0x1d720a9ceeb12fa 0x68c3598e91040a) (w 0x3d60a980f502db 0x26f20a9c35f15cd 0x2e7442140998132 0xb24045418d8d36)) (q (w 0x154c2ac90bf031a 0xeac07082f90aae 0x2468a8e2b14b2 0x3d4146800b061e) (w 0x3bac146408b861e 0xd428180c90116 0x11c88c89a08117 0x2489180ea808f))) (q (q (w 0x3d67d283948193 0x16ec0d7d02f0021 0x8be37280c9057e 0x42064c0350191) (w 0x35c01d423d8c66 0x94634d803b8dce 0x10f441581bb1931 0xabc72886332142)) (q (w 0x15f473e806d0022 0x1b9c0fd85bb04a2 0x94634d82f48377 0x3246ec81bb040a) (w 0xd428180eb045e 0xcb445540c98012 0x3ae00584b30aba 0x45a0ddc03505f1)))) (q (q (q (w 0x1aac88242858a06 0x1d3c7d18a5f13a2 0x305c274868b00da 0x15dc004814d1476) (w 0x42143c5590aea 0x202a157c48d0932 0xd4215cc83303aa 0x303415c869b2172)) (q (w 0x64c5fc81bd055e 0x15d41af8009050e 0x1bdc40f42b98ab2 0x212417481d512e6) (w 0xb261af8e3b078e 0xae600482b91b5d 0x86c3a98f3d12f1 0x64c49a8acf17f2))) (q (q (w 0x277c14380f3057a 0xae44e489bd109e 0x86e00485590592 0xa1e10d80090319) (w 0x80215cc1bf1135 0x140c14282870436 0x22c01a80c9061e 0x3c4107408b8376)) (q (w 0x2404580f12116 0x1b43a78fa28117 0x5344e88c1709d2 0x15642ba8009040a) (w 0x240c68009040e 0x436424f81bc8193 0x213c2ba81d5104a 0x32606482010ab2))))) (q (q (q (q (w 0x30a446b8f7f014d 0x42400c418d811e 0x1640b4816b027e 0x3240d0818d026a) (w 0x22e28181bb0116 0x39c477b83b901a5 0x108c208811d029e 0x12b47158a591c7a)) (q (w 0x3efa064c28d0012 0x268436c85f10d0a 0x25a402391190c5e 0x5a023c6e51dd2) (w 0x1ae4139865d058e 0x8413f83c104b6 0xafc008862d092e 0x2c2dd86e70012))) (q (q (w 0x10413c8d62802f 0x1b4343868f1536 0x5342b984e509d2 0x16ec37380090ab2) (w 0x37640c983f50016 0x8617c8503061e 0x145443b85150271 0x72c6d140218042)) (q (w 0x3764102908b0322 0x8417c8009061e 0x10628a8da48043 0xd428180c90042) (w 0x852010c08b0012 0x16ec71580cd217e 0x5c55a86e71cfa 0x26c2064c1551bb2)))) (q (q (q (w 0x38ec2ab8553217e 0x26044e18d151c56 0x32418781170d36 0x32600582f90012) (w 0xeac07090bf0131 0x38ac52c85570aa6 0x26344e4835d1a2a 0xbe400480c910ee)) (q (w 0x38f415a40998016 0x3260d084ad14b2 0x368a04cc099051a 0x140c00b830f0a2a) (w 0xc3a069c2f90012 0x14541ae8351028e 0x270c43590a9057a 0x34e00480d30d36))) (q (q (w 0x14541878f5105e9 0x2406988771392 0x10418740d385f2 0xbe406981a11bb2) (w 0x2404580210132 0x98a010c0350a06 0x16ac45840418dd2 0xd401089ab1312)) (q (w 0x844f180211726 0x1ba40fd88b08117 0x251414f81c88133 0x212c374866505fe) (w 0x15d47fc81c881a7 0x212c08bc559140e 0x140c01a89ab1162 0x9ec19a41398042)))))) (q (q (q (q (q (w 0x32fc3428f3f0642 0xdcc04f8e0f1f76 0x53404e88ab18e6 0x9a40ea89311042) (w 0x26e425d859f0d3e 0x5a600589752232 0x2084104827b03d1 0x169c0ea8b730b2a)) (q (w 0x13fc19084e70456 0x383c65f802d0d0e 0x5346ae83730c6a 0x6362bf829b1096) (w 0x5c415183930b69 0xfcc0d681b30956 0x52e2ac814b0156 0x66c019816f0241))) (q (q (w 0x18cc05081dd005a 0x340c1158fa08067 0x11bc32a90511f76 0xcc00883ed0162) (w 0xd4c4108ff90296 0x634498835103aa 0x281c0b489c50afe 0xa6c07984bb0ab2)) (q (w 0x26e406989db057a 0x2c42589752232 0x45c45840339162 0x340c5b480a6822f) (w 0x2c405a80838106 0x48404d8272816b 0x3eec0cd816f02e2 0x44050817706d6)))) (q (q (q (w 0x2c5038ff9016a 0x4860108ce2816b 0x9ca041c5590105 0x5bc0b8832b0196) (w 0xdac00880a10336 0x3fe404180af0162 0x7240058a070632 0x8d41fb892c8107)) (q (w 0x31cc3df80ed02c2 0x2bda057c559029a 0xd8404940ed893a 0x18ac0558c770bba) (w 0x79c166809f015e 0x208449884a31156 0x44640ea89b90d3e 0x140c2ac80ed12ea))) (q (q (w 0x22c42580351356 0x22c400580210536 0x169c6a640938042 0x2ac1fb83211f12) (w 0x2f5c3428689032e 0x12cc280817308b2 0x3fe404f82470932 0x31cc04681d51042)) (q (w 0x15640a685790906 0x276c71d89b90976 0xd4449888b113c2 0x24c4ed86ed057a) (w 0xd44d585030536 0xd7c425808b01e6 0x236010813913c2 0x56a039c073014d))))) (q (q (w 0x1fec1ff86e308ae 0x24e1af870b0ef6 0x24c1d583b120d5 0xdfc144867d0c86) (w 0xb7c0b78d250336 0x9c02f80a707aa 0x32c04d809f1ade 0x273c0a688ab044e)) (q (w 0x2fc4ba855912b2 0xc640f1821d0946 0x26ac07681c90242 0x278432f8503006a) (w 0x84425808b0272 0x845c9800b011a 0x13c0211162 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1499188),(2,532378297340395715772730220597),(4,2040039),(5,163),(6,119860593524789),(7,344407132433973907136753597756915105857589),(8,14631420108),(9,119860593524871),(10,139103322218702),(11,5132066196709519394160257404411945),(12,968354193227153461),(13,132506520821961),(14,11364455386439483572229),(15,109959283499049),(16,1121514512769065013),(19,596752084491319834934720045109),(20,981901830580838533),(21,7674638250120938848389),(22,344404972195081936977151843401985480368169),(23,8855477608954727702660),(24,117112150016204),(25,23112760238990208551307307406704130382235840192553),(26,968339897092644917),(27,76473265985273360310304932),(29,5132066196407287939256600178655358),(30,968387732828315801),(31,41210428966243100691753169309418299433),(32,1139543211977138389),(34,5192923327529852774867304413634710),(35,42041886283444080644969957611329101849),(36,936845489248239751),(37,118211795296391),(40,8855477612803018793113),(41,126455045546025),(43,72846303851798961427906600),(44,689131016530862120),(45,76472121967350578936955020),(46,968383879168401448),(48,446468079780808867878734050117595882135570),(49,7379589433477626142761),(50,9187446923243092648086),(51,8560302679977648242821),(52,37783101282028116576215065),(54,123709689569481),(57,657605269384101928),(58,905303799182205054),(59,84121834545192),(61,110510113611816),(63,79723788017704),(64,169328750534676),(65,2821381867603635065665460283398772332819709977),(67,110510113595432),(68,84122371432488),(69,7932784564815406989365),(70,532361672839515613939049603113),(71,110511187370024),(72,1697925784700100633),(74,136905372737720),(75,1950127361685168153),(76,626472622171562597759988203640),(78,5132043912580033989117679601164433),(81,10604232801),(82,522459663867091640850098307217),(83,9798992004),(84,8154397711225463095432),(89,1080987620459790493),(90,12706374327609513618145153725793244009481118845899930958471208),(91,1121512867729973332),(92,633898146676437116465285030041),(93,549707644132965457223742521478),(96,8412377381734373883920),(98,596756922334564751978342555688),(100,75263749806794126469275688),(101,7674624743720103247912),(102,123709488275657),(104,1720444884227964975),(105,5132063720829440823399707674083448),(106,1139537164662710374),(107,77380107905922524633079953),(108,544992733543440404),(109,76472897032376939128995893),(110,136349912072312),(111,118211392823431),(113,1387137824704372755),(114,626462042926812198160168943669),(115,833266544430874648),(117,4665496491564233520239575076937873),(119,1085469776657268776),(120,1121514516997447833),(122,9445854485202076491872),(124,9150598493086072537208),(125,131957436178623),(127,544992735691186196),(129,824246153117728854),(130,841870561897736548819130556441),(131,1139542661952872654),(133,132506789158952),(135,5050884556952735601300378116071445),(136,959350843269857414),(137,1121514518138241171),(138,15385039467770274029593),(139,5132063715993553054950569569878041),(140,1004420928095117408),(141,9187478466036428816584),(142,5756068780064155664437),(143,1121528813467656405),(145,7822122130718134927413),(147,1814684250943548268314327283269622598974394343745229365252),(148,136902620471368),(149,16711745608),(150,10470015007),(152,11073994836),(153,15033376793),(154,1121514518138265747),(155,2854839792544333451138224962332121134566645801),(156,76472490897725702842064949),(158,1032489448267970274396159254569),(161,7932924197848627708051),(162,16108011632),(163,9335173981723733786678),(167,8486470664937689759878),(168,76166901860644766840438814),(169,4686035973815927037972),(172,7231862353554964619397),(174,16712073328),(182,136905371680808),(186,15436283928),(188,968376734893375635),(189,136904634212392),(190,544757999522153730336105742449),(191,981889732597473426),(192,1004404982089474194),(194,2039863),(195,594281042255993991428075192433),(197,569519521387264310610433925273),(199,8892375605649576943782),(200,126454038781976),(201,833265996822650921),(202,76170443977819527175381013),(204,4612100396326914007069),(207,1013431976714674321),(208,136901614051368),(209,136905372803112),(210,97318390079528),(211,132503030833192),(212,571993285771868272863092998184),(213,1139532216391024797),(215,9445818456959310577870),(216,76472860080309007312625748),(218,37783101291044113199169589),(219,76170443977819527712964661),(222,1121520016971981000),(224,42041723999409961619228518872127873177),(226,119998431797099967476572166),(228,136349106503705),(230,5192923329040936284947638702899240),(232,128108608659496),(239,1040449724912705683),(240,118210788745337),(241,132506789404712),(242,128108608430120),(247,136905304825968),(250,1603336997580382213),(251,1387164214124249093),(252,93098061459254595310223364),(253,9445872500154502996125),(254,125905692565544),(255,126456052047974),(257,1040457422299242536),(258,136901614297128),(259,15436529791),(261,69521425910061392343842975),(262,774709854475821097),(263,16711598207),(264,72544072541029185182908548),(267,2150190453584585897409895756611588),(268,16711598134),(269,338961118857215176510249189440563022569513),(271,9445872500154503340158),(272,136350046027873),(273,127005338427432),(274,42706581430781691401274279670168977504),(275,127005875298344),(276,127004801294376),(278,7859245309593845407878),(279,76473745654662473561907296),(281,819750800901324841),(282,1035923583015108649),(283,1116994424627699753),(285,9445818456958974550161),(286,1139541013222342862),(290,1387155418434150425),(292,548888),(293,968375085625974920),(294,968374535467368488),(295,7932928714642394652804),(296,1491047),(297,569517405693293012563434856601),(298,101717107744808),(299,6789194543930004275240),(300,8560329705974398378119),(302,1085493418036633736),(303,74961518351890469444583448),(307,1080961229026328617),(310,126457260597391),(311,16107118704),(312,828746454143213608),(315,8449599697538059485390),(319,9335178533710866424028),(320,72544072590566583067730086),(321,8449599697538193727694),(325,8855486620552901754921),(328,139102583947390),(331,126458870620256),(332,76473413559224851750363342),(333,1116994422614433833),(334,8892402627247341117606),(335,1153045213423575185),(336,238047824420889),(339,959379983817744517),(340,70126220946838673094656133),(341,74961592138865114746970232),(342,8449613206687674048671),(343,123709689569425),(345,8560329705973257527336),(347,10920940921525658525704),(348,10604232729),(353,1697912588882845737),(354,136904566841384),(355,1085469776657268881),(357,8781695141206379520040),(359,75263565330339043696885897),(360,4665481634772789365172564762230837),(362,1080968925808935056),(363,1031442526463230085),(364,1139543211977195725),(365,4888635188179079686844482884902953),(368,8523364146486898270248),(369,4685791280567023553266623397822599),(371,4612231011161065562160),(374,136902688038952),(375,1441220604396478512),(376,7181353014),(377,9335174030107614576693),(380,16711942240),(381,1040457421293019176),(382,70126146885093315177783321),(383,9445818456959310553295),(384,69823399088004176815374468),(386,527424420936141807935334416437),(387,1139537164662259740),(388,8855265901834727997574),(391,138555176222816),(392,8302025744948517216415),(394,12544200348021551439909),(396,8523364123394603802664),(397,99136086636484343516962823),(398,4612122914324648206384),(403,1067465825119158408),(405,1080944184649654312),(407,954848891366023261),(409,707149264137011326),(411,911162256478245238453016535081),(417,8892375595753301155976),(422,76473450461726246140805320),(424,4685743240939995267092),(427,8523409190181364228249),(437,1139514621251829917),(439,596756620619803342067488464949),(440,9150553418602596302968),(442,860291444220592181),(443,138551150108725),(445,68010194889089859150028933),(450,136904567095336),(451,4685793756447692437855229415989301),(454,1139537709519003701),(458,123157516968032),(459,707149264204210309),(464,10920940906132227260433),(467,950348591616016516),(470,1531277205324800073),(471,8892371093252916764838),(474,1139532216055480416),(475,954848892909838389),(492,115458788352121),(506,10604478616),(508,15033680024),(514,12987079838376689000521),(516,8855405539813737554073),(524,633901773822875877823273894008),(540,61147003104702867452716371966354128924),(541,123155906297881),(549,16711860310),(551,968384431072116871),(554,74960116120083055401639989),(561,7932955736241568268441),(570,7822248235356461785141),(576,1080985420899664029),(577,77380403053824954267312248),(578,72544072541028086879649945),(586,7564070381167729320071),(594,16644882552),(595,7932757550916841160728),(603,1753174),(612,1878069770600489013),(621,113260906021007),(631,1085497268072390852),(635,8265109732204750291094),(637,279256165802967060),(640,9224385467181551575197),(643,136354475507832),(654,136349106503777),(673,119688342092277903713206338),(675,4685781376443353282171616854532244),(677,968375087236694163),(704,15436906723),(706,1139534415615606868),(713,120410952949910),(722,126039224589476452859871317),(724,68725181423645),(725,1013428127954034847),(736,1080990367828746281),(740,1080981019094589574),(773,139102516387987),(775,1139528917520195732),(779,959367336615452819),(786,896314743211597958),(795,120410952949913),(804,1013427027905683604),(805,1080982120351064196),(811,8892371093253386739845),(818,1153060607929049303),(868,76472491149954224238117023),(872,10201538584),(878,9335178533711067709628),(895,68725651185684),(898,3318039),(903,13134536690777708732457),(907,3318025),(908,77380587521265688409940052),(915,3547417),(917,3252517),(921,262474118076966323544475885574),(923,138555177050236),(927,8117414155484079988869),(928,3547433),(930,1783483730447679532),(932,1819512527466643500),(934,126458199482470),(935,1013430876867518663),(936,16644489336),(940,1013427027636887685),(942,15033876576),(945,69823768085953089964859545),(950,3547457),(951,8523301086194899755143),(954,69521167673658755832266900),(961,125358687854692),(962,100066162122806),(975,563000536660877337),(978,11363649242107258052628),(979,1753209),(984,3514721),(987,3449189),(991,8302025743298309906577),(998,3481969),(1037,10604380185),(1059,1441214007326769193),(1078,1040449725718257799),(1084,64985740238497216365363254),(1086,72846562295392469364818062),(1097,136905372770529),(1102,1139534415213011092),(1109,549710363957796167558068674705),(1112,136350046290040),(1124,1013428126947205273),(1125,1387164214594281513),(1131,968384433152532615),(1137,8892371098750474723463),(1166,1026930674324283433),(1181,8892371100951109099721),(1186,1117012568181407864),(1188,1085494519158989007),(1191,123160269267102),(1195,68916889244808478203641988),(1197,1116972980930379896),(1207,8523395679379462021252),(1217,70125999540869394259697826),(1235,1878056576125411401),(1268,779213455781740692),(1277,4612122919273994256444),(1279,8781690632659889864870),(1281,66498963570875804693971084),(1283,1139531116677685405),(1284,138003474981012),(1287,3383679),(1290,1013428127551529110),(1295,169328347684889),(1297,3121473),(1300,3416405),(1301,3579091739247865626644),(1305,2629941),(1307,1040449725517078678),(1314,1139548159443697773),(1323,7933005284632488460420),(1326,16644751480),(1327,8486484173537817460935),(1329,1044947826982305928),(1335,169334790922293),(1345,1153045214095057055),(1346,3449161),(1352,563000534983155732),(1353,563003283292266521),(1354,1035953266741813289),(1355,89464975092337560468619289),(1356,4612100382582011887636),(1357,1035942826683719814),(1363,138555311251631),(1364,1085493418036633764),(1365,905307647808536721),(1371,563003285439946777),(1372,11806479219254102499369),(1376,968389382095954055),(1383,169333179719700),(1384,66498779337604652276875317),(1407,15436030054),(1411,3514697),(1416,8191322759755786788996),(1419,136905372737737),(1423,113260906135695),(1430,89464347903039054343880729),(1438,99136086501361510953328648),(1441,14362329209),(1442,3547445),(1446,8523395679379461947524),(1459,139104932995304),(1463,1013430876867518609),(1481,136351656697976),(1485,122060220833942),(1486,126454441230361),(1488,77380587570808036982833302),(1497,7674638263315883761806),(1502,169335864131637),(1504,89464237222577360865640473),(1505,1126024165952250003),(1507,9335079443514820132892),(1510,16913318012),(1511,1387177408666705956),(1513,968374535333118078),(1515,8191322758108935544991),(1520,136904768413849),(1521,100066162368542),(1522,12819210398),(1528,1040455223410835663),(1531,118210789040275),(1532,136904567234744),(1535,896317493198864519),(1547,123709756727446),(1548,37782658488106155097006109),(1550,1153045214095081631),(1552,84627943648308485461057558),(1553,1153054010859249871),(1558,12544240880419003080729),(1562,101165338640517),(1566,8707854109071897624645),(1571,1035937873579024425),(1572,76473745654667421163258044),(1578,1085494519158849702),(1579,89464237222577361335427080),(1584,549700692145365843257385468049),(1585,1157564208629399648),(1594,1026930674659663941),(1598,8892371098750475092104),(1602,1139534415078768788),(1604,905309847033135237),(1611,1080973869852729385),(1616,1026930674659958889),(1633,138003139313814),(1638,16643981367),(1648,9150589481488032718968),(1653,186931808477204),(1657,1121528813735829657),(1664,74961555258889419034435704),(1667,1040453574143418569),(1668,16912449657),(1680,1040449725718405270),(1682,7932955736241568268447),(1685,76170591758968490734878868),(1693,9335169515514481582200),(1695,8560329699926614810760),(1696,8892371093253386739848),(1697,9150670547930928717944),(1703,139104932995256),(1708,15301664868),(1709,126456052047926),(1710,8523224525002106986646),(1714,876599),(1721,1040449725516660871),(1729,1040453574143320214),(1730,968389382498754719),(1737,1884215),(1741,15435874359),(1747,12214657078),(1748,15436529718),(1750,923348437818286213),(1751,126459139055716),(1755,8117490733720443977873),(1764,1067478469435760772),(1768,138555311210687),(1771,67103315804720627518144646),(1772,139104932864184),(1776,7785431311701242953865),(1778,1013428127752511641),(1780,8892375604549394137252),(1781,207266330877972),(1783,37783101295547712826540085),(1784,999917328870596761),(1788,7932991765588678590617),(1790,69521167687169556727668870),(1799,9335178527112722612397),(1802,1139543212379906212),(1807,118211795796118),(1813,120960709206212),(1821,563012082606710825),(1831,1491065),(1832,8301958157964865118341),(1833,1013430876867518665),(1834,4464440867097980248089),(1843,13134550210372281212969),(1844,8117414155484080029829),(1848,118211594543254),(1850,77380144848956864352092305),(1852,117112082899092),(1858,122060220809351),(1861,122060220833927),(1862,131957436178606),(1869,9335178530961348853917),(1870,206716307120201),(1874,1139527817807241369),(1875,1139528917520195737),(1877,8560257636834548449415),(1879,138003609215111),(1882,1013431975708008605),(1886,999917328669024391),(1887,1013428127551135879),(1894,1040455223679312073),(1903,1711436585126035509),(1908,139104932995273),(1909,990910129816969369),(1910,8892253978219175354504),(1916,824256599484973119),(1924,8892375602350102446216),(1930,549711270947250233615007760526),(1931,999917328065290393),(1938,9150292209824074612856),(1939,1121496922798080148),(1940,1008928926910234782),(1951,70126147164364328548991125),(1960,1139547610023387289),(1964,122060220588179),(1966,1884281),(1969,999917325045104775),(1970,999917329071923353),(1976,130307229204685),(1987,1130507972356915350),(1994,1139534415213011140),(1996,1139534415213011077),(2002,140754199961753),(2013,626464157218677831915835392145),(2014,860288145685758111),(2037,206716306792489),(2039,8191340761509711290518),(2043,9150598491985956544632),(2044,9150598490336890331256),(2048,74960189925075398150897784),(2049,7895909108658213396501),(2055,1013431426018943123),(2062,138552827412601),(2077,1884247),(2079,9335169517714511872120),(2082,4888635188480499354405059534512278),(2085,702630816807034901),(2086,3726625148993387438100),(2091,9187527987483609169974),(2094,140754200338633),(2108,6715317451105015078933),(2116,8523220018653901873302),(2117,15436529790),(2122,75263897128512151328915510),(2124,1121496923200757896),(2127,15033417753),(2133,8412417914134711410709),(2134,136354877866039),(2137,1026935627428962436),(2138,1013430876330598559),(2145,139104932921569),(2156,1013429776952729726),(2158,120960977641668),(2167,8892339564757392293904),(2172,13422764104),(2188,3726625148993387438105),(2190,15033376864),(2193,15033229408),(2194,15436873824)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2607457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x65c07581d11e7d 0x69404f81fd0d0a 0x22ac259850102e6 0x1a7c41089311ff2) (w 0x25d403481d51372 0x140c2ac84830af2 0x22c25d80351356 0x276c04689e11096)) (q (w 0x8409c80270dda 0x278c01088b10016 0x42240c540278042 0x1a3c37686df06d6) (w 0x2c09d8df10d0e 0x2b3c51982ee80d3 0x3840c48e9b13c2 0x3d8c75781ad06fe))) (q (q (w 0xe1c54d826d0416 0x3dc44ed82c100d2 0x3fe40088821092e 0x15d43a78c1700da) (w 0x1564464813b0aee 0x125c07c40698016 0x22e37484190aee 0x57c05e8261036d)) (q (w 0x2847768049018e 0xb340ca8152811b 0x23480040938562 0x225c05080930092) (w 0x70c410408d93c2 0x125c1b8808d0127 0x155c07c89e31ca2 0x2360458069112e)))) (q (q (q (w 0x251404dc4b30555 0x15d4245849713c6 0x26ac013808d811a 0x2ae0108503006a) (w 0x17c4ba83d51679 0x58c555845517ee 0x38425e8a8500b6 0xe2c42384fb0ed2)) (q (w 0x39441b889e3112e 0x262407c80a100d2 0x140c06b86ed1d4e 0xaf401380351356) (w 0x2be01080ab13b6 0x99413582670091 0x67406781811e4a 0x1a405783530336))) (q (q (w 0x3fe40558503004e 0x26ac07c80a10aa6 0x2e4a055c021006a 0x278c0558089049a) (w 0x3a6a055c021004e 0x70c44b40af8d0e 0xd44d5802700d2 0x8405588210a06)) (q (w 0x554073824e8157 0x24c04d8ff8817f 0x2ac2ba8069112e 0xd401089ab004e) (w 0x9e01089e30a06 0x39c0a08c35017d 0x2f941ba409382aa 0x199417f80108137))))) (q (q (q (q (w 0x372055c6e905b2 0x2e4a05fc021004e 0x6e444b40c78282 0x3fe2073c559019f) (w 0x73c2ba8821182e 0x21cc28180e7018e 0x844d580bf004e 0x8601089e3006a)) (q (w 0x9e2a985570505 0xdc403b822905c5 0xc4201ac1091e4a 0x7644d54077982e) (w 0xfb411e40bf9096 0x361415380a681d7 0x3b625686171582 0xc9207cc5930021))) (q (q (w 0x9b45eb868f00a6 0x285460b894480a7 0x285460b80108243 0x52e005836a8273) (w 0x2d320a9c00b074d 0x2c3b1415b8016 0x5a60058fbc82c3 0x31820b7c00b2089)) (q (w 0x2c7dd41718016 0x606005898282ef 0x25ba0c5c00b1155 0x2c588418d8016) (w 0x65e0058de0832b 0x8b20cdc00b10f1 0x2c16341a58016 0x77600586c88377)))) (q (q (q (w 0x295a052c00b0149 0x2c0d441e78016 0x2e00580ee8353 0x22740138e850b91) (w 0x2fc2978989095a 0x20c05a81c881df 0x374297884b0ab2 0x20e45884bb017e)) (q (w 0x1a7c49882110949 0x2fc2568f990c16 0x2d40418988816b 0x2622041c9e301ba) (w 0x8456841c98f3e 0x2fc29484ad06be 0x20c4f081e98392 0x20e425802101ba))) (q (q (w 0x2ae29380270155 0x2e4a04cc099017d 0x278c0df88970b56 0x27840e4884b017e) (w 0x8404180dd0132 0xcc4f140839096 0x2fc06e852f01de 0x2d44f140338106)) (q (w 0xcc4dc91191312 0x37404189751096 0x37405f852f01a6 0x212c01081e88067) (w 0xce01989e101ba 0x45a041c3e70551 0x37405f884b0a5e 0x2d43768482816b)))))) (q (q (q (q (q (w 0x2d606e80bf0066 0x26605a809901b9 0x8404c86ff13c1 0xcc066898901e6) (w 0x9da019c84b017e 0x12b47388593020e 0x14e02981b28133 0xcc2568de5019d)) (q (w 0x3fe4015802e816b 0x2084073808908aa 0xd4460b81cf0562 0x2d44c480f7018e) (w 0x278c498835d0066 0x59c31282568057 0x37e402c82d507e6 0x9c42a583230642))) (q (q (w 0x50412a822702c2 0xcc252802b016b 0x33a015c8730a0e 0x24c411b90ad02c2) (w 0x21cc283802b0066 0x305c78a80528057 0x3c5c1368f590282 0x67c0e7882080a7)) (q (w 0xd5c00880e7207e 0x2fe0198141182e 0x1bb40dc8a83112d 0x305c1ab8011017e) (w 0xac25280330282 0x312015c50710e6 0x333449880bf84aa 0x316252802b0066)))) (q (q (q (w 0x33a069d03f0115 0x33e28388730b56 0x22c81f864f0171 0xcc283802b0dd2) (w 0x17746f4408b894a 0x2a644dc83ab03d6 0x251407b8c190332 0x33c1ab8c171312)) (q (w 0x8434f89310282 0x21cc1ae89750056 0x129406280330a0e 0x22e4f1808b13c2) (w 0x974554808505b5 0x65c6a040b98be6 0x4ec2c98a371a86 0x71c4d540c583be))) (q (q (w 0x31606280cf912e 0xcc015808b094a 0x2854069802a81bb 0x22c06e8033018e) (w 0x3c241d5819881a7 0xac010810b011e 0x3344c488730066 0x34c4f0808b01ba)) (q (w 0x4e41b789b8811f 0x1fd45a2808f0f4a 0x31c06989e10d8e 0xcc01089e306ba) (w 0x262443980f70056 0x23e04580dd019a 0x77c471865712b5 0x22c06e849d011e))))) (q (q (q (q (w 0x2512015c0330056 0x292045cce11fde 0x1bfa047c775096a 0xc9c5d040c781c2) (w 0x34ec4a280fd03ce 0xf450381631912 0x3ad409040d38276 0x147206ec13b0ab2)) (q (w 0x2082044c0330112 0x3c9401a81db0632 0xac019808902c6 0x88201ac9ab094a) (w 0x26ac01980350276 0x97c7388480806b 0x22625681550276 0x56c070853f1455))) (q (q (w 0x26e2073cc3502ca 0x1eac022813d013a 0x33842b585370142 0x841cb815b0a7e) (w 0x262409d89db08f6 0xcc01584a50112 0x262407382370a3a 0x276c23d813b0112)) (q (w 0x84019802b094a 0x14fc1cb818c808b 0xd7c0ed89fb1042 0x2624379804513c2) (w 0xac019813b0112 0x26ac4ed847b094a 0xd44d589750442 0x22609d808a808b)))) (q (q (q (w 0x12b412f8e711a01 0x7043a8408b8b26 0x3a9c02284a51372 0xca04ec0330056) (w 0x26ac4ba8035007e 0x3a9c4c4809d007f 0x22a04ec02b0066 0xffa045c13b02aa)) (q (w 0xeac23880610472 0x13ac2ce868307aa 0x12cc0b9862b13d2 0x33844a2817109da) (w 0x39d2030c2b1139e 0x18615880610c52 0x256c2228bbd02b1 0x6ec1668179036e))) (q (q (w 0x18a424d80a10d06 0x18418e837f0112 0x101437787f5168a 0x2524074813b0d8e) (w 0x96426487ab0ef6 0x76c4108ccd1262 0x26ac37f80e106be 0xac04589890042)) (q (w 0x17742bf89e10066 0xfc4dc89e3094a 0xcc04e808b1312 0x11401a89750056) (w 0xfe1b88162806b 0x3fda01ac035019d 0x14a4775404587da 0xcc01a802b1312))))))) (q (q (q (q (q (q (w 0xcc049875080c3 0x8c0b540898056 0x12d40178f251406 0x8e5f885571d7a) (w 0x35cc017c353015d 0x5940708f2506a2 0x2514728863306e2 0xc2c11b80db0046)) (q (w 0x14bc03489db057a 0x15fc01989e30056 0x842011c4a51372 0x38407e84fb005e) (w 0x8342d28766805f 0xb41a983730736 0x25147288633005e 0x24c40a08357182e))) (q (q (w 0x844dc857f0046 0x22415e80610976 0x12944f1838b13b6 0xcc2978069112e) (w 0xfa011c02b006a 0xd4c410805f0e7e 0x1ce442381c30486 0x41344d380e10ece)) (q (w 0x225c1c5802303e6 0x84297806913c6 0xd403080330056 0x22415e89750bb2) (w 0x114464402393b6 0x1294015803300d2 0x1b1c5118ab8805b 0x278c017c35f0716)))) (q (q (q (w 0x8c4f0802d112e 0x276c01a80210112 0x1a2c14084628047 0x8441f982310d1e) (w 0x8ca016c0fd1e4a 0x3af443e89ff054a 0xd5c32783ed0aae 0x8c044808d1fee)) (q (w 0x12940158033006a 0x34c0cb8a368047 0x278411081df0276 0x14437989b91c76) (w 0x129401180330056 0xd64d5808913b6 0x16c46b802d046d 0x2514728844912b6))) (q (q (w 0x77c376852f1ca6 0xac24180dd0112 0xd4766806d090a 0xae0118033094a) (w 0xcc01184a5018a 0x238c033895a805b 0xac2f3802d1d9a 0x129401181df07ce)) (q (w 0x7640ba40238066 0x26c2015c0230012 0x29ba016c5bf0b96 0xeac3fa84d3168a) (w 0xb42019c1b51dbe 0x21aa01ace2b0a66 0x268c01fc0d50396 0x944028c009008b))))) (q (q (q (q (w 0x8146ec912280b7 0x240ba805100b6 0x36a2028c0230056 0x5ec1c2405b830a) (w 0x16ac5ce40618012 0x2232033c9a31252 0x186c01940698b56 0x614033869b137a)) (q (w 0x12b4187800900c2 0x2252019c00902ea 0x24bc2d58061837e 0x21244d489df0d3e) (w 0xac01180210066 0x1e7c4c0403380a2 0x1a6c3cf898c80cf 0x19e187800900ce))) (q (q (w 0x144004802102ea 0xce01980230056 0x10ea028c79f12f9 0x8940724089829a) (w 0x44c0a78007026e 0x1a7c49280891736 0x160c2568009135e 0x149c01381948113)) (q (w 0x12b40448c851f32 0x9c29280108113 0x61401140278aae 0x2724017888e8117) (w 0x192c06382d6805f 0x9c5cd808b1b52 0x22418782f9037a 0x8c004802b0042)))) (q (q (q (w 0x38ec6ac40898066 0x64c2d58061005e 0x1acc17c90c3061e 0xac01080890516) (w 0x5d401180090066 0xfa019c0230012 0xfe011869b0012 0x72c43b852f0075)) (q (w 0xac17c8023007e 0xac01080670046 0x240ba80330046 0x93410740338046) (w 0x28a01dc13500b2 0x4d402c803b0496 0x449401180330342 0x248201dc0230012))) (q (q (w 0x6940b5403f816e 0x3242b68e8b0236 0x4d402c81a10d62 0x26c41d88dee80b3) (w 0x6d2016c02d1302 0x1a6c4de898d18ea 0xb140048145005a 0x6846ec8567061e)) (q (w 0x8c010803b00b2 0xb6011812b0066 0x1b7a01dc0091b35 0x1a2404d90dd0b1e) (w 0x3a9404c8299020e 0x39c414586f117fe 0x2f847d282531c3e 0x8640a083311bfa)))))) (q (q (q (q (q (w 0x16600484ad030a 0x2449480f110d5 0xeb40e2854280c3 0x2a143d8831b0ad6) (w 0x1f243e587d11452 0x21da033c47b066e 0x184033893501e2 0x614178803f03a6)) (q (w 0x55412484d900b2 0x2489280090b82 0x30745418a5e807f 0x19402940599192) (w 0x1cdc0a0802f0ab2 0x159c00481471252 0x9e0138f6480c3 0x9c03284750611))) (q (q (w 0x3d4439b8e3b137a 0x1a6c49a81410662 0x6f409a808b00c2 0x8c019802d007e) (w 0x9e011815d0042 0xb649980f110e9 0x9e01180270255 0x24d400482ed1ab5)) (q (w 0x22c013802305da 0xfe3cf830e8067 0x417400486e7052d 0x21ac059821a80c3) (w 0x1a6c004802f1302 0x1bc406681810396 0x17dc0c98061061e 0x112017cbf920ba)))) (q (q (q (w 0x8c01580090d36 0xc3c71d8dae808b 0x24010802f008a 0xac01180270066) (w 0x7bc01180090322 0x2cc3df402f8046 0x6fc41288771136 0x17dc0c081d50396)) (q (w 0xc3c373821e808b 0x24d402289bd1c76 0xbc42789df135e 0x9c01181850056) (w 0xcc4204402b8066 0x2401d8929005f 0x246c98da68067 0x9c0158033005e))) (q (q (w 0x44644be40278046 0x7643ae402b9342 0x17c444986b3040a 0xd2017c00902ea) (w 0x2e6c70f8119055a 0x7640df888b029a 0x2425686b30326 0xce01785f11126)) (q (w 0x194c0ea90ef0cf1 0x52c29b85230022 0x1b946248627008e 0x25f40e588670be2) (w 0x7644be803f1126 0x5d401788930066 0x5ec359402f8012 0x26f2019c1a30012))))) (q (q (q (q (w 0xd64bc898d2232 0x9c011800f10cd 0x9c17981cb0082 0x16ac447400f8046) (w 0x249201dc9a31252 0x268201fc193012a 0x399c10b404580d2 0xadc5e780e303ea)) (q (w 0xfc02281f31782 0x1edc0df803b0b8e 0x1fbc1788741168a 0xd7c363869f0fea) (w 0x1364035800f061e 0x9c01180090042 0x3c08f8968801f 0x8c0138033005e))) (q (q (w 0x26ba007c1d90042 0x8c013800f023e 0x2f1c117400f83b2 0x206a01dc1cb10d2) (w 0xfe431871903f6 0x60c00b8c230b09 0xac01d9119007e 0x4a43728033005e)) (q (w 0x204411d8886802f 0xae01586eb0f3e 0x203c44286eb0475 0x7540df802b12d2) (w 0x3c01a8017061e 0x9c019802f03b2 0x240ba80210046 0x1a8c3c2400f8046)))) (q (q (q (w 0xae0ec816c802f 0x374455382350649 0x9408e83051786 0x164c0088d2b0686) (w 0x5346c280ed1736 0x2400d85811dd2 0x17f435981931582 0xbe06683f9095a)) (q (w 0xc3c0178b1700a1 0x3ba4010802b03b2 0x5d40118027001e 0x255a007c0230012) (w 0x39c4003894f1e52 0x242568dfd1eca 0x71c5f140078282 0x68c359402ba116))) (q (q (w 0x74c42d402f8342 0x39e408690991b26 0x53c1678e710026 0x18dc09d8009095a) (w 0x41e4047880a8067 0x415c82681db01c2 0x2434f891f1242 0xbc32f80092116)) (q (w 0x209201dc0330276 0x76c070904b011e 0x27944c6835f1522 0x2401d8b67040e) (w 0xb201dc0330276 0x43c855402d83a6 0x25aa01fc70f0dfe 0x2d143db803f1196)))))))) (q (q (q (q (q (q (q (w 0xd7c36387f50fde 0x353c05b830b005a 0xcc01d833119e6 0x3e94015402d805e) (w 0x7fa019c0090dca 0x33cc0034017802e 0x159c004802b000f 0xb4019402b805a)) (q (w 0x22143db803e8067 0xd7c36381c70fde 0x2f341858cf3016e 0xb40178009002e) (w 0x3c9a00bc0330056 0x1bfc49a80e10282 0x5c4e489e50d46 0x16200bc0090066))) (q (q (w 0xae31b80090dd6 0x244d186e501e9 0x1a7c0709094805b 0x26bc016830f0dfe) (w 0xe52015c0170056 0x2408f89a3000e 0x6e4032886a800f 0x24494888f0282)) (q (w 0xb6015869f0d36 0x19423a8c350031 0x1a8c49a81410662 0xac003802d1392) (w 0x1e09a8009002e 0x2402d85fd17c1 0x8c013800f000e 0x3e52e80078042)))) (q (q (q (w 0x29a00bc22702dd 0x54a00cc7590c2e 0x442010c07100fa 0x14d40bb40238202) (w 0x2ecc02480bc804f 0x6dc1bb827d013e 0x2481d402b833a 0x1e00780070896)) (q (w 0x26043807b014d 0x1a007c07f00e5 0x1a4c003402d8d32 0xce0998006805f) (w 0x263201dc0070da2 0x1a01fc007000a 0x1b4400340458d2a 0x14634b8006808f))) (q (q (w 0x21b444e85c907e9 0x393c7ae89e50b56 0x166003803b0d26 0x218c44381b11021) (w 0xbec075810480b7 0x1f64514857f03a2 0x62c15780ca80c3 0x15645038061102e)) (q (w 0x205c060832a80cb 0x30b4503806500c2 0x27944c688771136 0x7543498e4f1eba) (w 0xec02c81cb037e 0x1c74e87d91452 0xbc202cc0070f4e 0xf5470f40619aca))))) (q (q (q (q (w 0xeac0ab8e55024a 0x1ac44e8f9501c2 0xd4c1d5803680cb 0x211c26180350c32) (w 0xa5414980d10cce 0x33ac26087330872 0x30841228043024e 0x1db42b3805b01e6)) (q (w 0x1f645148b450e4e 0x7c3eb8a0f00c2 0x2cb43ef87cd07f6 0x2a5c0f881ed03d6) (w 0x7540df81cb0e82 0x3a743f185d5057a 0x1a24707401f800e 0xde6ae832106e6))) (q (q (w 0x17241e585470295 0xdc0a4810302fa 0x2224409869f1246 0x1944cf878310ca) (w 0x754183801f0a4e 0x315c10981cb037e 0x1a9c15e829b165a 0x1f8c3a087270baa)) (q (w 0xec74e805900d6 0x7e0038d09000e 0x1c74e80970fc5 0x216c2d58850806f) (w 0x15dc2ac88008087 0xdc021852901ae 0x1bb401681d5037e 0x1e9c35f80070d4e)))) (q (q (q (w 0x2444c64037800e 0x7c01b802f0087 0x1140038e9d0076 0x84200fc0070d2e) (w 0xde2568f990c16 0x7c01dc26f000d 0x25ea00fc0070da2 0x116003897d00ba)) (q (w 0x26344d78005133d 0xb449a4005800e 0x7a033c02f00b3 0x4544de40418082) (w 0x10400a81cd131a 0x267c4f2818f0dd2 0x427c4e481e3044e 0x7c1fd8067005e))) (q (q (w 0x10600386a90fb2 0x9fc34186b90015 0x3e640558dc92166 0x12dc3748f950a4e) (w 0x732005c5b707f6 0x3852034c6e9069a 0x26ba039cca10262 0x1cc25d829100ba)) (q (w 0x1ce00383fb13ca 0x279400580691941 0xfec00389c900e6 0x1c00f80410d26) (w 0x3152005c0070d2e 0x8fc72a821307aa 0x385427781eb0756 0x1d0403585db0c4e)))))) (q (q (q (q (q (w 0xd2020cfeb0fc6 0x1c9c1fd804100ca 0x267c0038feb0fc6 0xbc4e489e50066) (w 0x2e028800b003e 0x75c02b800f1049 0x4c400b8617034e 0x267c0f1814d10ee)) (q (w 0x2adc022802d126a 0x26bc4e483fb1526 0xce0fe82fc801f 0x3cc0198ca101b1) (w 0x16ac0a6898d002e 0x3c4cf802d126a 0x27240f1835f07f6 0x10a007c2b9000e))) (q (q (w 0xb449a909f0b56 0x1c44d800f1fd6 0xbc005801f133e 0x2e0038697037e) (w 0x2a007c05b02a1 0x1c36880070d2a 0x5e097801c8017 0x267c43b860f1319)) (q (w 0x202c0138920803b 0x88c499885b1102 0xdc4b4401f844e 0x9e4308965123e) (w 0x7c42d85c91241 0xf9c16585b3044e 0x6200fc02703ca 0x21944c788130ede)))) (q (q (q (w 0xce49189671112 0x7e0a8801f12f6 0x9a007c00f12f9 0x54400780331a0e) (w 0xe400080168067 0x3e1c5e180a703f2 0x26f42bf82030206 0x644d8935044e)) (q (w 0x4943338f871489 0xbac0ab83530732 0x1f8c5a2872700de 0x1c35487df0f9a) (w 0x774013401783aa 0x219400c898e804f 0x5c01c802712ce 0x11ac1da800103ee))) (q (q (w 0xcc007864301f6 0x2d14393865f003e 0x24d411382a113ca 0x226c0ea86a90fc6) (w 0xc42000c007037e 0x21dc4d78a070a5e 0x3e25d829112f2 0x7640df889b0002)) (q (w 0x1d1438b87050e56 0xa845a280810e92 0xbc4f2802d1392 0x600386a90fc6) (w 0x407080f30039 0x1f8c01789e50542 0xca000c0070d52 0x754007801f1d1a))))) (q (q (q (q (w 0x764147865f1136 0x1f8c01682a113ca 0x27240df80070d52 0x60058001005e) (w 0x52c36e85230355 0xebc14e868510ee 0x89c1598a1f031e 0x25e41f3802d126a)) (q (w 0x78c35487e3168a 0x277c4cf80071392 0x4005802f13ca 0x784004400180c2) (w 0x26bc766806d1a7e 0x27244bc83e703b2 0x42db8007005e 0xbc4cf40018016))) (q (q (w 0x1c34b80010013 0x3e7ae80068003 0x2c00bd0f9000d 0x760b48d248033) (w 0x34840d4808717a5 0x1a3400e82b8803f 0xbc49a82270566 0x640f283e7005a)) (q (w 0x6000800f04ea 0x663a6838d0011 0x480e80070002 0x53409c4001800e) (w 0x6fc0c3889b1b5a 0x2fdc03a8c7d13be 0x75441281d9135e 0x25e449a83e70536)))) (q (q (q (w 0x2c353802f1392 0x601680070002 0x480e80070032 0x53403b4001800e) (w 0x26bc066898c8033 0x1a54000401d92f2 0x7c4c64001800e 0x2adc0168935133e)) (q (w 0x400589c912f2 0x1a540038697005e 0x1404008401f800e 0x192485a8a090062) (w 0x744cf40278a52 0x14400f800b005e 0x9c444401d81e6 0x9e07080cd2006))) (q (q (w 0x140c49a80190571 0x26bc4cf86ff0d32 0x14400e802f12f2 0x4003800b003e) (w 0x3cc013898c8033 0x76005802f12f2 0x26f42e882c30d51 0x26f200dc0070036)) (q (w 0x1aa47ae85d11276 0x1c4ef8b431bd6 0xd7c00d401f92f2 0x277c00f80f3131a) (w 0xbc4bc80190002 0x37ac354400b8016 0x400e80070bae 0x427c0df80190016))))))) (q (q (q (q (q (q (w 0x11c0038697005e 0x405f8e4e8003 0x3c004803b000e 0x393c05a80008017) (w 0xbc003865f1392 0x1c88e80090016 0x1a004c0070d2e 0xf407c400b8f4e)) (q (w 0xb84727400f8276 0x167c004800b00ba 0x6ba004c001000e 0x6663186651846) (w 0x2600380091eb9 0xc2c30b8029094d 0x113c0a1819a8037 0x760a0830b1912))) (q (q (w 0x12b40258e710035 0x28c4d7401b8b26 0xcbc07b80fe803f 0xf640114027931a) (w 0x40a08007095a 0x263419780fe8047 0x6c00240238046 0x5040aa801d02c6)) (q (w 0xbc26c801f0002 0x39e4008400580ce 0x40a084ad1ce2 0x26bc0028877004e) (w 0xbc003801f0b26 0x1603380010282 0x4424a81db1049 0xccc08680df007e)))) (q (q (q (w 0x8c00081410b26 0x26bc00f800501c2 0x160338007005e 0x465b78db70019) (w 0x25dc4c583150741 0x39a4281852f1046 0x4004835306be 0x3424b86ec8037)) (q (w 0x1a9c3a785770aea 0x156400088c9000e 0x129c0ef8f5c803f 0xc2c0aa80791912) (w 0x40a0800702c6 0x1b5461e402380ce 0xf54008802b0802 0x2fdc80780a1053e))) (q (q (w 0x1c41ab84a7001a 0x209486c8397011e 0x3fac3f08b070386 0x55444d802312f2) (w 0x305c18580070012 0x19c0a0816300be 0x360178001000a 0x6c1098ef90735)) (q (w 0x1db43a08a290482 0x20943f187d90576 0x25e405380a51fd6 0x740278f590d1e) (w 0x23242d585591bca 0x58c02f802f001a 0x1c00480670282 0x3be2006c001000a))))) (q (q (q (q (w 0xac40dd82e705ba 0x30c02486ed163e 0x209486c80a1053e 0x226c35389e50386) (w 0x93c0af8007005e 0x4fc0338c170026 0x42405380051d7e 0x46000800d01fa)) (q (w 0x52c13386391d35 0x12402a80ad1986 0x209486c80a10186 0x14b400880190386) (w 0x93c60b815f0026 0x24017889b00ce 0x4fc0028ebf0ace 0x3407e8109014e))) (q (q (w 0x3a6c00f40118002 0x6b42968f710312 0x305c02a8eaf0026 0x4fc00888c90ab2) (w 0x3f408480a71d7e 0x360008005001a 0x34017812d1135 0xd5c84480ba8023)) (q (w 0x65c6eb805302fe 0x240b18f630042 0x1a3c09d8c171eb2 0x4e00085591be2) (w 0x6cc692846909b5 0x667ac8dd702fe 0x2c400a85a913c9 0x941bd90d90152)))) (q (q (q (w 0x1a3c1db81230032 0x37c40098c17131a 0x21dc02c85ab1eb2 0x232409d8559005e) (w 0x4002800d0022 0x1e40268062800b 0x240008007009e 0x107422f84f6801b)) (q (w 0x16dc1f484e90023 0x4e0068001027e 0x24741f9894909ed 0x240098c97188e) (w 0x4e000813f000e 0x77c00acaff000d 0x17140008085014e 0x29a00cc009000e))) (q (q (w 0xc0200dc08503be 0x5200ec01b0106 0x5600480070b8a 0x541f380111b05) (w 0x462db80130032 0x362db800d1d55 0x4e54a80b91385 0x16dc09c800d003a)) (q (w 0x2400385c50bae 0x200ac0010282 0x1c2e285d70026 0xf9c53140138012) (w 0x3c00680130036 0x5042db80150022 0x176c00b40018002 0x1400480070002)))))) (w 0x1d42000c00b00ce 0x61410c40059c9e 0x40014005800a 0xa))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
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
  intro h16 h28 h32 h44 h58 h59 h64 h108 h122 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2607457 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3897,(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R Z1842 u44 44),Z2692⟩,⟨⟨Z180,Z3965,Z180,Z180⟩,(R u85 Z1106 85),Z2031,Z2910⟩,⟨⟨Z489,Z4037,Z489,Z489⟩,(R Z1336 u122 122),Z2325,Z3323⟩,⟨⟨(R Z670 u69 69),Z4117,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1554 32),Z2537,Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,(R u37 Z1873 37),Z2770⟩,⟨⟨Z288,Z3983,Z288,Z288⟩,(R u85 Z1159 85),Z2056,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z509,Z4054,Z509,Z509⟩,(R Z1391 u123 123),Z2362,Z3433⟩,⟨⟨Z761,Z4133,Z761,Z761⟩,(R u37 (R u1 Z1672 1) 37),Z2613,Z3715⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3932,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2804⟩,⟨⟨(R Z400 u80 80),Z4002,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1202 32),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3178⟩,⟨⟨Z548,Z4084,Z548,Z548⟩,(R (R Z1470 u25 25) u61 61),Z2383,Z3515⟩,⟨⟨(R u16 Z784 16),Z4149,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1753,Z2654,Z3813⟩⟩,⟨⟨⟨Z151,Z3949,Z151,Z151⟩,(R u85 Z1060 85),(R u101 Z1987 101),Z2860⟩,⟨⟨Z459,Z4020,Z459,Z459⟩,(R u121 Z1280 121),Z2214,(R Z3210 u122 122)⟩,⟨⟨(R Z612 u80 80),(R Z4101 u127 127),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u32 Z1515 32),(R Z2429 u127 127),Z3610⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4165,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1796,Z2676,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3901,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1847,Z2698⟩,⟨⟨Z184,Z3971,Z184,Z184⟩,(R u85 Z1111 85),Z2044,(R u121 Z2941 121)⟩,⟨⟨Z496,Z4041,Z496,Z496⟩,(R Z1340 u122 122),Z2339,Z3328⟩,⟨⟨Z703,Z4121,Z703,Z703⟩,(R u32 Z1562 32),(R (R Z2563 u49 49) u58 58),Z3665⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3919,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,(R u101 Z1889 101),Z2791⟩,⟨⟨(R Z298 u69 69),Z3990,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),Z2061,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z520,Z4058,Z520,Z520⟩,Z1423,Z2368,Z3445⟩,⟨⟨Z770,Z4137,Z770,Z770⟩,(R u101 (R u65 Z1704 65) 101),Z2636,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1019,(R u101 Z1938 101),Z2813⟩,⟨⟨(R Z404 u80 80),Z4007,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1220,Z2148,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z555,Z4088,Z555,Z555⟩,(R u85 Z1487 85),Z2388,Z3524⟩,⟨⟨(R u16 Z788 16),(R Z4153 u127 127),(R u16 Z788 16),(R u16 Z788 16)⟩,Z1757,Z2658,Z3827⟩⟩,⟨⟨⟨Z160,Z3953,Z160,Z160⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z2882⟩,⟨⟨Z469,Z4024,Z469,Z469⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),(R (R Z2221 u108 108) u123 123),Z3304⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4105,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1533,(R u16 Z2439 16),Z3616⟩,⟨(R u85 (R u65 Z875 65) 85),Z1800,Z2680,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3907,(R u65 Z26 65),(R u65 Z26 65)⟩,Z933,Z1857,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z188,Z3975,Z188,Z188⟩,(R u21 Z1130 21),Z2048,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z500,Z4045,Z500,Z500⟩,Z1370,Z2345,Z3337⟩,⟨⟨Z716,Z4125,Z716,Z716⟩,Z1596,Z2580,Z3680⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3923,(R u65 Z69 65),(R u65 Z69 65)⟩,Z982,(R u101 Z1895 101),Z2795⟩,⟨⟨Z335,Z3994,Z335,Z335⟩,Z1182,(R u121 Z2100 121),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z539,Z4062,Z539,Z539⟩,Z1430,Z2372,Z3498⟩,⟨⟨(R Z774 u80 80),Z4141,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1726,(R Z2644 u123 123),Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3940,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1029,Z1957,Z2839⟩,⟨⟨(R u65 Z440 65),Z4011,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1229 u96 96),(R (R Z2166 u108 108) u122 122),Z3193⟩,⟨⟨Z559,Z4093,Z559,Z559⟩,Z1496,Z2405,Z3566⟩,⟨⟨(R u16 Z792 16),Z4157,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1762,Z2662,Z3831⟩⟩,⟨⟨⟨Z172,Z3957,Z172,Z172⟩,(R u85 Z1073 85),Z2011,Z2888⟩,⟨⟨Z474,Z4028,Z474,Z474⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2304 101),(R (R Z3314 u96 96) u127 127)⟩,⟨⟨Z647,Z4109,Z647,Z647⟩,Z1545,Z2475,Z3632⟩,⟨Z897,Z1810,Z2684,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z944,Z1867,Z2753⟩,⟨⟨Z284,Z3979,Z284,Z284⟩,Z1154,Z2052,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z504,(R Z4049 u127 127),Z504,Z504⟩,Z1378,Z2356,Z3420⟩,⟨⟨(R Z720 u80 80),Z4129,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u32 (R u16 Z1620 16) 32),(R Z2591 u122 122),Z3708⟩⟩,⟨⟨⟨Z88,Z3928,Z88,Z88⟩,Z1008,(R u37 Z1907 37),Z2799⟩,⟨⟨(R Z347 u69 69),Z3998,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1195,Z2112,(R u121 Z3138 121)⟩,⟨⟨Z544,Z4080,Z544,Z544⟩,(R Z1441 u96 96),Z2376,Z3509⟩,⟨⟨(R u32 (R u16 Z780 16) 32),Z4145,(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1749,Z2648,Z3780⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1037,(R u37 Z1972 37),(R Z2854 u127 127)⟩,⟨⟨(R u65 Z447 65),(R Z4015 u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),Z2170,(R Z3205 u122 122)⟩,⟨⟨Z593,Z4097,Z593,Z593⟩,Z1507,Z2415,Z3572⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R Z4161 u127 127),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,Z1773,Z2666,Z3859⟩⟩,⟨⟨⟨Z176,Z3961,Z176,Z176⟩,(R u21 Z1083 21),Z2023,Z2906⟩,⟨⟨Z479,Z4032,Z479,Z479⟩,Z1325,(R u101 Z2316 101),Z3318⟩,⟨⟨Z656,(R Z4113 u127 127),Z656,Z656⟩,(R Z1549 u96 96),(R Z2485 u80 80),Z3651⟩,⟨Z906,Z1817,Z2688,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3898,(R u1 Z9 1),(R u1 Z9 1)⟩,Z925,(R Z1843 u44 44),Z2693⟩,⟨⟨Z181,Z3968,Z181,Z181⟩,(R u85 Z1107 85),Z2035,Z2911⟩,⟨⟨Z491,Z4038,Z491,Z491⟩,(R Z1337 u122 122),Z2329,Z3325⟩,⟨⟨Z671,Z4118,Z671,Z671⟩,(R u32 Z1558 32),Z2541,Z3660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3916,(R u65 Z62 65),(R u65 Z62 65)⟩,Z969,(R u37 Z1875 37),Z2777⟩,⟨⟨Z289,Z3984,Z289,Z289⟩,(R u85 Z1166 85),Z2057,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z510,Z4055,Z510,Z510⟩,(R Z1392 u123 123),Z2365,Z3434⟩,⟨⟨Z763,Z4134,Z763,Z763⟩,(R u101 (R u65 Z1692 65) 101),(R Z2617 u49 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3933,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1015 u28 28),(R u101 Z1935 101),Z2806⟩,⟨⟨(R Z401 u80 80),Z4003,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1214,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z550,Z4085,Z550,Z550⟩,(R u85 Z1475 85),Z2385,Z3519⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4150,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1754,Z2655,Z3816⟩⟩,⟨⟨⟨Z155,Z3950,Z155,Z155⟩,(R u85 Z1061 85),(R u101 Z1988 101),Z2871⟩,⟨⟨Z462,Z4021,Z462,Z462⟩,Z1282,(R (R Z2217 u108 108) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4102 u127 127),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,(R u32 Z1516 32),(R Z2432 u127 127),Z3613⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4166 u127 127),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1797,Z2677,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3902,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1848,Z2699⟩,⟨⟨Z185,Z3972,Z185,Z185⟩,(R u85 Z1112 85),Z2045,(R u121 Z2942 121)⟩,⟨⟨Z497,Z4042,Z497,Z497⟩,Z1341,Z2340,Z3331⟩,⟨⟨Z705,Z4122,Z705,Z705⟩,(R u32 Z1563 32),(R (R Z2565 u49 49) u58 58),Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3920,(R u65 Z66 65),(R u65 Z66 65)⟩,Z979,(R u101 Z1890 101),Z2792⟩,⟨⟨Z331,Z3991,Z331,Z331⟩,(R u85 Z1170 85),Z2062,Z3096⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1424,Z2369,Z3491⟩,⟨⟨(R Z771 u80 80),Z4138,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1712,Z2639,Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1020,(R u101 Z1939 101),Z2814⟩,⟨⟨(R Z405 u80 80),Z4008,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1221,Z2152,Z3186⟩,⟨⟨Z556,Z4089,Z556,Z556⟩,(R u85 Z1488 85),Z2390,Z3525⟩,⟨⟨(R u32 (R u16 Z789 16) 32),Z4154,(R u32 (R u16 Z789 16) 32),(R u32 (R u16 Z789 16) 32)⟩,Z1758,Z2659,Z3828⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R Z2884 u64 64)⟩,⟨⟨Z471,Z4025,Z471,Z471⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),(R Z2222 u123 123),Z3307⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4106,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,Z1536,(R (R Z2456 u44 44) u64 64),Z3617⟩,⟨Z883,Z1801,Z2681,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,Z1860,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z191,Z3976,Z191,Z191⟩,(R u21 Z1140 21),Z2049,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z501,Z4046,Z501,Z501⟩,Z1372,Z2346,Z3339⟩,⟨⟨Z717,Z4126,Z717,Z717⟩,(R (R Z1601 u96 96) u127 127),Z2583,Z3689⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3924,(R u65 Z70 65),(R u65 Z70 65)⟩,Z983,(R u101 Z1898 101),Z2796⟩,⟨⟨Z343,Z3995,Z343,Z343⟩,(R u32 Z1187 32),(R u121 Z2102 121),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z541,Z4063,Z541,Z541⟩,Z1435,Z2373,Z3501⟩,⟨⟨(R Z775 u80 80),Z4142,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1727,(R Z2645 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,Z1958,Z2842⟩,⟨⟨(R u65 Z441 65),Z4012,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1230 u96 96),(R (R Z2167 u108 108) u122 122),Z3198⟩,⟨⟨Z560,Z4094,Z560,Z560⟩,Z1500,Z2409,Z3568⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4158,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1763,Z2663,Z3832⟩⟩,⟨⟨⟨Z173,Z3958,Z173,Z173⟩,(R u85 (R Z1075 u69 69) 85),Z2016,Z2889⟩,⟨⟨Z475,Z4029,Z475,Z475⟩,Z1317,(R u101 Z2310 101),(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z648,Z4110,Z648,Z648⟩,Z1546,(R Z2482 u108 108),Z3639⟩,⟨Z898,Z1811,Z2685,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3912,Z35,Z35⟩,Z945,(R Z1868 u108 108),Z2764⟩,⟨⟨Z285,(R Z3980 u127 127),Z285,Z285⟩,(R u85 Z1156 85),Z2053,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z505,Z4051,Z505,Z505⟩,Z1381,Z2358,Z3424⟩,⟨⟨(R Z721 u80 80),Z4130,(R Z721 u80 80),(R Z721 u80 80)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R Z2592 u122 122),Z3710⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3929,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1010 u28 28),(R u37 Z1913 37),Z2801⟩,⟨⟨(R Z349 u69 69),Z3999,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u32 Z1199 32),Z2117,(R u121 Z3150 121)⟩,⟨⟨Z545,Z4081,Z545,Z545⟩,(R Z1442 u96 96),Z2377,Z3510⟩,⟨⟨(R u16 Z781 16),Z4146,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1750,Z2649,Z3782⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,Z1983,(R Z2856 u127 127)⟩,⟨⟨(R u65 Z449 65),(R Z4016 u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1271 121),(R (R Z2192 u41 41) u44 44),(R Z3206 u122 122)⟩,⟨⟨Z594,Z4098,Z594,Z594⟩,(R u32 Z1511 32),Z2417,Z3579⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4162,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,Z1774,Z2667,Z3860⟩⟩,⟨⟨⟨Z177,Z3962,Z177,Z177⟩,(R u85 Z1103 85),Z2028,Z2907⟩,⟨⟨Z484,(R Z4033 u127 127),Z484,Z484⟩,Z1326,(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z666 u69 69),Z4114,(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1550 u96 96),(R (R Z2486 u80 80) u108 108),Z3653⟩,⟨Z908,Z1818,Z2689,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3899,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R Z1844 u44 44),Z2695⟩,⟨⟨Z182,Z3969,Z182,Z182⟩,(R u85 Z1108 85),Z2042,(R u121 Z2939 121)⟩,⟨⟨Z492,Z4039,Z492,Z492⟩,(R Z1338 u122 122),Z2330,Z3326⟩,⟨⟨Z678,Z4119,Z678,Z678⟩,(R u32 Z1559 32),Z2560,Z3661⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3917 u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,Z970,(R u37 Z1879 37),Z2778⟩,⟨⟨Z291,Z3985,Z291,Z291⟩,(R u85 Z1167 85),Z2058,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,(R Z1393 u123 123),Z2366,Z3436⟩,⟨⟨Z764,Z4135,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),Z2626,Z3746⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1017,(R u101 Z1936 101),Z2811⟩,⟨⟨Z402,Z4004,Z402,Z402⟩,Z1215,(R (R Z2142 u41 41) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z551,Z4086,Z551,Z551⟩,(R u85 Z1481 85),Z2386,Z3521⟩,⟨⟨(R u16 Z786 16),Z4151,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1755,Z2656,Z3823⟩⟩,⟨⟨⟨Z158,Z3951,Z158,Z158⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨Z463,Z4022,Z463,Z463⟩,Z1288,(R (R Z2219 u108 108) u123 123),Z3301⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4103,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,Z1519,(R Z2433 u127 127),Z3614⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4167 u127 127),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1798,Z2678,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z930,Z1851,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z186,Z3973,Z186,Z186⟩,Z1128,Z2046,(R u121 Z2943 121)⟩,⟨⟨Z498,Z4043,Z498,Z498⟩,(R (R Z1362 u25 25) u28 28),Z2341,Z3333⟩,⟨⟨Z714,(R Z4123 u127 127),Z714,Z714⟩,Z1579,(R Z2567 u58 58),Z3668⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3921,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u101 Z1891 101),Z2793⟩,⟨⟨Z332,Z3992,Z332,Z332⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z534,Z4060,Z534,Z534⟩,Z1428,Z2370,Z3495⟩,⟨⟨(R Z772 u80 80),Z4139,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1723,(R Z2641 u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R u101 Z1940 101),Z2815⟩,⟨⟨(R u65 Z434 65),Z4009,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1224,Z2161,Z3187⟩,⟨⟨Z557,Z4090,Z557,Z557⟩,(R u85 Z1490 85),Z2391,Z3540⟩,⟨⟨(R u16 Z790 16),Z4155,(R u16 Z790 16),(R u16 Z790 16)⟩,Z1760,Z2660,Z3829⟩⟩,⟨⟨⟨Z163,Z3955,Z163,Z163⟩,(R u85 Z1068 85),(R u101 Z2000 101),(R Z2885 u64 64)⟩,⟨⟨Z472,Z4026,Z472,Z472⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2276,(R (R Z3312 u96 96) u127 127)⟩,⟨⟨(R Z640 u5 5),Z4107,(R Z640 u5 5),(R Z640 u5 5)⟩,Z1543,Z2464,Z3619⟩,⟨Z894,Z1808,Z2682,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3909,(R u65 Z31 65),(R u65 Z31 65)⟩,Z941,(R Z1865 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z192,Z3977,Z192,Z192⟩,(R u21 Z1142 21),Z2050,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z502,Z4047,Z502,Z502⟩,Z1373,Z2348,Z3351⟩,⟨⟨(R Z718 u80 80),Z4127,(R Z718 u80 80),(R Z718 u80 80)⟩,(R (R Z1603 u96 96) u127 127),(R Z2588 u122 122),Z3690⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u101 (R Z1904 u69 69) 101),Z2797⟩,⟨⟨Z344,Z3996,Z344,Z344⟩,Z1189,(R u121 Z2106 121),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z542,(R Z4064 u127 127),Z542,Z542⟩,Z1436,Z2374,Z3505⟩,⟨⟨Z776,Z4143,Z776,Z776⟩,Z1728,(R Z2646 u123 123),Z3776⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3942,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1033,(R u37 Z1959 37),Z2851⟩,⟨⟨(R u65 Z443 65),Z4013,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1232 u96 96),(R Z2168 u122 122),Z3199⟩,⟨⟨Z565,Z4095,Z565,Z565⟩,(R u32 Z1501 32),Z2412,Z3569⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4159,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,Z1765,Z2664,Z3854⟩⟩,⟨⟨⟨Z174,Z3959,Z174,Z174⟩,Z1076,Z2017,Z2893⟩,⟨⟨Z476,Z4030,Z476,Z476⟩,Z1319,(R u101 Z2311 101),(R Z3316 u96 96)⟩,⟨⟨Z650,Z4111,Z650,Z650⟩,(R Z1547 u96 96),(R (R Z2483 u80 80) u108 108),Z3641⟩,⟨Z899,Z1813,Z2686,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3913,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R Z1869 u108 108),Z2767⟩,⟨⟨Z286,Z3981,Z286,Z286⟩,(R u85 Z1157 85),Z2054,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z506,Z4052,Z506,Z506⟩,(R Z1389 u123 123),Z2359,Z3427⟩,⟨⟨(R Z723 u80 80),Z4131,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1659,(R Z2593 u122 122),Z3712⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3930,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1011 u28 28),(R u101 Z1932 101),Z2802⟩,⟨⟨(R Z352 u69 69),Z4000,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1200 32),Z2135,(R Z3155 u127 127)⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,(R Z1445 u96 96),Z2379,Z3512⟩,⟨⟨(R u16 Z782 16),(R Z4147 u127 127),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1751,Z2651,Z3783⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,Z1040,(R u101 Z1985 101),(R Z2858 u127 127)⟩,⟨⟨(R u65 Z450 65),Z4017,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1274 121),Z2207,(R Z3207 u122 122)⟩,⟨⟨Z599,Z4099,Z599,Z599⟩,(R u32 Z1512 32),Z2421,Z3589⟩,⟨⟨Z830,Z4163,Z830,Z830⟩,Z1775,Z2674,Z3861⟩⟩,⟨⟨⟨Z178,Z3963,Z178,Z178⟩,(R u85 Z1104 85),Z2029,Z2908⟩,⟨⟨Z486,Z4034,Z486,Z486⟩,Z1328,(R u101 Z2320 101),Z3321⟩,⟨⟨(R Z668 u69 69),Z4115,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1552 u96 96),(R (R Z2487 u80 80) u108 108),Z3654⟩,⟨Z922,(R Z1839 u44 44),Z2690,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3900,(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,Z1845,Z2696⟩,⟨⟨Z183,Z3970,Z183,Z183⟩,(R u85 Z1109 85),Z2043,(R u121 Z2940 121)⟩,⟨⟨Z495,Z4040,Z495,Z495⟩,(R Z1339 u122 122),Z2335,Z3327⟩,⟨⟨Z702,Z4120,Z702,Z702⟩,(R u32 Z1560 32),(R (R Z2562 u49 49) u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3918,(R u65 Z64 65),(R u65 Z64 65)⟩,Z971,(R u37 (R Z1888 u5 5) 37),Z2790⟩,⟨⟨Z293,Z3986,Z293,Z293⟩,(R u85 Z1168 85),Z2060,Z3052⟩,⟨⟨Z515,Z4057,Z515,Z515⟩,Z1422,Z2367,Z3439⟩,⟨⟨Z767,Z4136,Z767,Z767⟩,(R u101 (R u65 Z1703 65) 101),Z2630,Z3752⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3935,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1018,(R u101 Z1937 101),Z2812⟩,⟨⟨(R Z403 u80 80),Z4006,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1218,(R (R Z2143 u44 44) u58 58),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z554,Z4087,Z554,Z554⟩,(R u85 Z1482 85),Z2387,Z3522⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4152,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1756,Z2657,Z3826⟩⟩,⟨⟨⟨Z159,Z3952,Z159,Z159⟩,(R u85 Z1064 85),(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨Z465,Z4023,Z465,Z465⟩,Z1305,(R (R Z2220 u108 108) u123 123),Z3302⟩,⟨⟨(R Z615 u108 108),Z4104,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1532,Z2435,Z3615⟩,⟨(R u85 (R u65 Z873 65) 85),Z1799,Z2679,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,Z932,Z1854,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z187,Z3974,Z187,Z187⟩,Z1129,Z2047,(R u121 Z2944 121)⟩,⟨⟨Z499,Z4044,Z499,Z499⟩,Z1369,Z2342,Z3335⟩,⟨⟨Z715,Z4124,Z715,Z715⟩,Z1591,Z2579,Z3670⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3922,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u101 Z1894 101),Z2794⟩,⟨⟨Z334,Z3993,Z334,Z334⟩,Z1180,(R u121 Z2096 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z538,Z4061,Z538,Z538⟩,Z1429,Z2371,Z3496⟩,⟨⟨(R Z773 u80 80),(R Z4140 u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1724,(R Z2642 u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3939 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,(R u101 Z1941 101),Z2838⟩,⟨⟨(R u65 Z437 65),Z4010,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1227,(R (R Z2164 u108 108) u122 122),Z3192⟩,⟨⟨Z558,Z4092,Z558,Z558⟩,(R u85 Z1493 85),Z2392,Z3564⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4156,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1761,Z2661,Z3830⟩⟩,⟨⟨⟨Z164,Z3956,Z164,Z164⟩,(R u85 Z1069 85),Z2009,Z2887⟩,⟨⟨Z473,Z4027,Z473,Z473⟩,(R (R Z1313 u25 25) u58 58),(R u37 Z2278 37),(R (R Z3313 u96 96) u127 127)⟩,⟨⟨Z645,Z4108,Z645,Z645⟩,Z1544,Z2469,Z3620⟩,⟨Z896,Z1809,Z2683,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3910,(R u65 Z32 65),(R u65 Z32 65)⟩,Z943,(R Z1866 u108 108),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z193,Z3978,Z193,Z193⟩,(R u21 Z1144 21),Z2051,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,Z1375,Z2353,Z3357⟩,⟨⟨(R Z719 u80 80),Z4128,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u32 (R u16 Z1614 16) 32),(R Z2589 u122 122),Z3696⟩⟩,⟨⟨⟨Z87,Z3927,Z87,Z87⟩,Z989,(R u37 Z1906 37),Z2798⟩,⟨⟨Z346,Z3997,Z346,Z346⟩,(R u32 Z1193 32),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z543,Z4079,Z543,Z543⟩,Z1440,Z2375,Z3508⟩,⟨⟨(R u16 Z778 16),Z4144,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1737,Z2647,Z3778⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1036,(R u37 Z1960 37),(R Z2853 u127 127)⟩,⟨⟨(R u65 Z446 65),Z4014,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),(R (R Z2169 u108 108) u122 122),Z3200⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4096,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u32 Z1504 32),Z2413,Z3570⟩,⟨⟨(R u16 Z795 16),(R Z4160 u127 127),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1770,Z2665,Z3858⟩⟩,⟨⟨⟨Z175,(R Z3960 u127 127),Z175,Z175⟩,(R u21 Z1081 21),Z2022,Z2899⟩,⟨⟨Z478,Z4031,Z478,Z478⟩,Z1322,(R u101 Z2313 101),Z3317⟩,⟨⟨Z651,Z4112,Z651,Z651⟩,(R Z1548 u96 96),(R (R Z2484 u80 80) u108 108),Z3644⟩,⟨Z903,Z1814,Z2687,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,Z962,(R Z1870 u108 108),Z2768⟩,⟨⟨Z287,Z3982,Z287,Z287⟩,(R u85 Z1158 85),Z2055,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z507,Z4053,Z507,Z507⟩,(R Z1390 u123 123),Z2361,Z3428⟩,⟨⟨Z724,(R Z4132 u127 127),Z724,Z724⟩,(R u37 (R u1 Z1666 1) 37),Z2594,Z3713⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3931,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1013 u28 28),(R u101 Z1933 101),Z2803⟩,⟨⟨Z353,Z4001,Z353,Z353⟩,Z1201,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3158⟩,⟨⟨Z547,Z4083,Z547,Z547⟩,(R Z1446 u96 96),Z2382,Z3514⟩,⟨⟨(R u32 (R u16 Z783 16) 32),Z4148,(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,Z1752,Z2653,Z3786⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1986 101),Z2859⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R u121 Z1277 121),Z2211,(R Z3209 u122 122)⟩,⟨⟨Z605,Z4100,Z605,Z605⟩,(R u32 Z1513 32),Z2426,Z3596⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4164 u127 127),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1791,Z2675,Z3862⟩⟩,⟨⟨⟨Z179,Z3964,Z179,Z179⟩,(R u85 Z1105 85),Z2030,Z2909⟩,⟨⟨Z488,Z4036,Z488,Z488⟩,Z1331,(R u101 Z2322 101),Z3322⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1553,(R u121 Z2516 121),Z3656⟩,⟨Z923,(R Z1840 u44 44),Z2691,Z3896⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
