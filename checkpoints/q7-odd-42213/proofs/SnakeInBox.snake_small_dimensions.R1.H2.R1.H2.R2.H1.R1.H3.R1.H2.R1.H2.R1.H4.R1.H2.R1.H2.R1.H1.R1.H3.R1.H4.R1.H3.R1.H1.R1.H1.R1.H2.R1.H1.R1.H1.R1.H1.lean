import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2752700 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1376296) (lf 57349) (lf 57349)) (lf 11879702671) (lf 120960574849172) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 139654620758136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 101717107859607) (lf 139103053652125) (lf 141304224768221)) (node (lf 51131384569877) (lf 96114251522628260181950494) (lf 1062975421309026468) (lf 3227927)) (node (lf 56627600613383) (lf 14027432133) (lf 132507057823917) (lf 3211615))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (lf 7583703057) (lf 8120967255) (lf 8121131061)) (node (lf 29139004465171) (lf 12819341499) (lf 123710025195679) (lf 14093884496544365527102)) (node (lf 86441664369572614550798350) (lf 1441185969645944864) (lf 1071983720075411622) (lf 3457321)) (node (lf 1384489) (lf 14966989007) (lf 69826572574767) (lf 3408231))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 16846119067) (lf 7986667575)) (node (lf 30238650327059) (lf 8389107765) (lf 53332690051153) (lf 1148555359906676926)) (node (lf 6509830161) (lf 1630279) (lf 66527500738601) (lf 3424567)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 140203773255855) (lf 3359091))) (node (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (lf 101716973625493) (lf 105181121531399715324264476) (lf 16980599003)) (node (lf 50029859676187) (lf 851282596235411612) (lf 15504023779) (lf 3195139)) (node (lf 99517413531813) (lf 663561) (lf 1080992019110461608) (lf 3424585)) (node (lf 15906250925) (lf 14698586323) (lf 132507057856689) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 1753174) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 5839052823) (lf 679987)) (node (lf 5570207763) (lf 828762948696850582) (lf 69825498701915) (lf 141304224653533)) (node (lf 88521223348365) (lf 105015642808479) (lf 108203214782563847118798886) (lf 3490077)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 139104127590605) (lf 3408225))) (node (node (node (lf 1543577607) (lf 139648446742556) (lf 1543577607) (lf 1543577607)) (lf 132503030833321) (lf 991317) (lf 7852564565)) (node (lf 46732801122309) (lf 16845889723) (lf 140202833862863) (lf 141304358985951)) (node (lf 122606352326799) (lf 175926021586976) (lf 7047274597) (lf 3244331)) (node (lf 10920940892388331929636) (lf 16040714439) (lf 13503521126143398363182) (lf 3178861))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 837769598330101906) (lf 53332555816989) (lf 17181909224)) (node (lf 47832446984199) (lf 33538661785629) (lf 123710025212065) (lf 141304358969585)) (node (lf 123705863954577) (lf 12027736550504854511622) (lf 7584161833) (lf 3359035)) (node (lf 1532077) (lf 132506252353743) (lf 1974385) (lf 3375481))) (node (node (node (lf 918828892453707908) (lf 136354475212896) (lf 918828892453707908) (lf 918828892453707908)) (lf 846776247694688404) (lf 139103053766869) (lf 16846119099)) (node (lf 120407194837147) (lf 4228341815) (lf 59930430971941) (lf 3293443)) (node (lf 125905424130181) (lf 745551) (lf 62129722662989) (lf 3244363)) (node (lf 15906349229) (lf 981902380739747986) (lf 9445818464107209818288) (lf 3359103)))) (node (node (node (node (lf 2483200005) (lf 1966192) (lf 2483200005) (lf 2483200005)) (lf 3288719401) (lf 122060220809366) (lf 2056371)) (node (lf 14161191059) (lf 136901614297269) (lf 69825364451415) (lf 1153060609606910140)) (node (lf 8117288054694580748428) (lf 860289795624386718) (lf 131407277777095) (lf 3227941)) (node (lf 100616656707719) (lf 8707854109071898083468) (lf 1080994217999302828) (lf 3228003))) (node (node (node (lf 2617434119) (lf 116559507521576) (lf 2617434119) (lf 2617434119)) (lf 1080961229026328744) (lf 14967087323) (lf 8121147495)) (node (lf 117110136283283) (lf 1548349) (lf 122610245099679) (lf 140204578824415)) (node (lf 8191210140627843104910) (lf 6778691653) (lf 62129454243881) (lf 3375413)) (node (lf 101716168335525) (lf 16040714383) (lf 132507192058063) (lf 3285391))) (node (node (node (lf 2751602697) (lf 126458065109076) (lf 2751602697) (lf 2751602697)) (lf 11363716799950764785684) (lf 68725987057741) (lf 140754200363192)) (node (lf 118209782145171) (lf 95509714816837451367415836) (lf 1013431976714698912) (lf 141304224751841)) (node (lf 29140078370853) (lf 127008023044231) (lf 128108608659625) (lf 3375425)) (node (lf 3288703013) (lf 123709085556881) (lf 13577312605488510992464) (lf 3473785))) (node (node (node (lf 113810124972175) (lf 136354743648356) (lf 113810124972175) (lf 113810124972175)) (lf 11437512784544503578662) (lf 139103322218709) (lf 68727329366109)) (node (lf 981886983952629915) (lf 8523341879) (lf 107598678058756990325784612) (lf 3449251)) (node (lf 125906229436549) (lf 1794255) (lf 68726792429645) (lf 3277139)) (node (lf 4228259887) (lf 6241820693) (lf 1007733) (lf 3473791)))) (node (node (node (node (lf 11074084997) (lf 86871887822876) (lf 11074084997) (lf 11074084997)) (lf 62125695672361) (lf 6510272597) (lf 137454121795762)) (node (lf 12013756563) (lf 136351858475188) (lf 69825364353055) (lf 2089087)) (node (lf 8117414157133615890572) (lf 1144019320927797406) (lf 1071984270166999238) (lf 3309863)) (node (lf 127005338427527) (lf 7449731143) (lf 69826572574823) (lf 3424613))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 14967070931) (lf 8523800663)) (node (lf 117110136283269) (lf 68723570860085) (lf 140202699579551) (lf 1153061709118554334)) (node (lf 2214846481) (lf 125907840311429) (lf 66528037642341) (lf 3506485)) (node (lf 128105521160329) (lf 7583965263) (lf 132507191861423) (lf 3441009))) (node (node (node (lf 86321394720901) (lf 139652204838996) (lf 86321394720901) (lf 86321394720901)) (lf 103916265447603) (lf 68725718556701) (lf 8389615675)) (node (lf 118209782145159) (lf 103915996946589) (lf 1153045214430625952) (lf 1157564759124345056)) (node (lf 55528088969221) (lf 663623) (lf 136905372803301) (lf 3506497)) (node (lf 7315234853) (lf 1080978823360118928) (lf 132507192107241) (lf 3219847))) (node (node (node (lf 6493974569610265067656) (lf 136354877866086) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 101717107957927) (lf 139103322218653) (lf 14020088513050138345532)) (node (lf 51129237069845) (lf 69823216705567) (lf 128108474179749) (lf 3244303)) (node (lf 30239724216359) (lf 7315529805) (lf 13429788193594314162220) (lf 3490133)) (node (lf 7449600047) (lf 120960574963908) (lf 974947) (lf 126453501706256))))) (node (node (node (node (node (lf 141838207991812) (lf 1474612) (lf 141838207991812) (lf 141838207991812)) (lf 16040468655) (lf 1761367) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 139654889193596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 105015642742935) (lf 9298167940976811278492) (lf 139105067180253)) (node (lf 85837127663781805736280084) (lf 105015911309471) (lf 1062977070777794724) (lf 3277079)) (node (lf 56628540203047) (lf 14832771277) (lf 139104396091597) (lf 3277151))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 132503030849705) (lf 991319) (lf 8389566565)) (node (lf 46732801122323) (lf 12685107355) (lf 123710025162959) (lf 14093884494345342271550)) (node (lf 86441664369572614550765582) (lf 175926021685296) (lf 1908841) (lf 3522857)) (node (lf 26940786663461) (lf 16040730831) (lf 69826438291535) (lf 3424615))) (node (node (node (lf 13355835527) (lf 125356540198966) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 9224371956933029675162) (lf 2039929)) (node (lf 47832446984211) (lf 4094009373) (lf 53332690051105) (lf 141304359002361)) (node (lf 10625756950164884652048) (lf 6912860231) (lf 7047258153) (lf 3473719)) (node (lf 385069) (lf 7584096337) (lf 1080995317645164718) (lf 3424627))) (node (node (node (lf 112710479093893) (lf 125359358771296) (lf 112710479093893) (lf 112710479093893)) (lf 846777897163571364) (lf 123709890978005) (lf 16980598971)) (node (lf 10404369013426366930962) (lf 1135011022429913260) (lf 15436906723) (lf 3227907)) (node (lf 125905692598437) (lf 12101532530699875680264) (lf 1117024664621449384) (lf 3490121)) (node (lf 12684992677) (lf 14295916691) (lf 9445818464107210014928) (lf 3473789)))) (node (node (node (node (lf 9798992004) (lf 1835104) (lf 9798992004) (lf 9798992004)) (lf 16040583343) (lf 52232641470487) (lf 111830139851395718072385586)) (node (lf 10134659219) (lf 855785096552431766) (lf 69825498701911) (lf 141304224522429)) (node (lf 103914654638229) (lf 140200551833775) (lf 108203214755541699262988326) (lf 3522845)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (lf 132503030833297) (lf 991329) (lf 7852564533)) (node (lf 10182981046450943836164) (lf 12550824091) (lf 123710025097375) (lf 141304358887647)) (node (lf 87421577519247) (lf 175925887369248) (lf 57731273498665) (lf 3260715)) (node (lf 10920940888539839889416) (lf 13893165199) (lf 13503584177088541343790) (lf 3309933))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 68725718605909) (lf 140754200363192)) (node (lf 10256777031044682629126) (lf 68723570810925) (lf 141302345474257) (lf 141304358969569)) (node (lf 123705863938193) (lf 127008023109831) (lf 8121032745) (lf 3522875)) (node (lf 1532079) (lf 123709085573265) (lf 62129856946257) (lf 3408249))) (node (node (node (lf 9961593105863934074886) (lf 139653010145376) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 846777897163456660) (lf 121510733455517) (lf 1144052860663316666)) (node (lf 120409073885339) (lf 8523341883) (lf 59930162274341) (lf 3326211)) (node (lf 99517413499013) (lf 181425459019852) (lf 62129722662957) (lf 3260747)) (node (lf 15906218125) (lf 1744981) (lf 9445818464106941382832) (lf 3383707)))) (node (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (lf 62125695688745) (lf 118211594469526) (lf 1859795)) (node (lf 10403111059) (lf 136901614297257) (lf 69825364451359) (lf 1153060609606779068)) (node (lf 8117414157133615939732) (lf 1144019321196298414) (lf 128108608413863) (lf 3309861)) (node (lf 127005875314855) (lf 1695823) (lf 1135039063399170220) (lf 3342691))) (node (node (node (lf 4764917767) (lf 117659019165736) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 14832853203) (lf 8121147479)) (node (lf 99516339626117) (lf 4094124085) (lf 140202699612319) (lf 140204578824383)) (node (lf 8191210140627843072142) (lf 55531042086981) (lf 8121032807) (lf 3391797)) (node (lf 101716705222823) (lf 8781650092566125265038) (lf 132507192058031) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 131955623329876) (lf 92918464454791) (lf 92918464454791)) (lf 11363716796102272647188) (lf 53332555702301) (lf 2056315)) (node (lf 100615985488007) (lf 103916399665309) (lf 1153045214564941984) (lf 141304224686305)) (node (lf 55528357437477) (lf 117661570228358) (lf 136905372803303) (lf 3408193)) (node (lf 4094042157) (lf 132505178579089) (lf 13577312605488510992432) (lf 3506553))) (node (node (node (lf 113811198713999) (lf 138553766936676) (lf 113811198713999) (lf 113811198713999)) (lf 11437512784544503578646) (lf 123709890928797) (lf 14020088513050675347548)) (node (lf 981886983952621714) (lf 4228243487) (lf 107598678076771388835266596) (lf 3514795)) (node (lf 810742502202318980) (lf 14631420108) (lf 68726792429613) (lf 3391829)) (node (lf 7449485359) (lf 5704818709) (lf 958563) (lf 3506559)))) (node (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (lf 7583703085) (lf 712789) (lf 8389599349)) (node (lf 14161240211) (lf 136351858475176) (lf 105784551419033653416149022) (lf 14093884496544902529118)) (node (lf 1302559) (lf 4228358193) (lf 1071984270166999206) (lf 3375401)) (node (lf 127005875298439) (lf 7449862223) (lf 62129856897103) (lf 3457381))) (node (node (node (lf 11208302727) (lf 136350717116456) (lf 11208302727) (lf 11208302727)) (lf 3959873587) (lf 16846151899) (lf 8523800631)) (node (lf 810733704834072708) (lf 68723570860061) (lf 140202699514015) (lf 1153061709118554302)) (node (lf 6509830175) (lf 125908377182341) (lf 7584161893) (lf 3522869)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 140203773452495) (lf 3457393))) (node (node (node (lf 95117487743109) (lf 123159664394326) (lf 95117487743109) (lf 95117487743109)) (lf 101716973740181) (lf 68725718491165) (lf 8523833435)) (node (lf 819742003734659206) (lf 139100905971885) (lf 1859683) (lf 1157564758855909600)) (node (lf 55528894341157) (lf 663621) (lf 132506789388457) (lf 3522881)) (node (lf 7315365933) (lf 1728595) (lf 141303419363565) (lf 3375485))) (node (node (node (lf 7674566190327676371080) (lf 136355548954736) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 101717107957911) (lf 139103053717709) (lf 114852565098911132447113276)) (node (lf 33537319477269) (lf 69823216672815) (lf 1062977070778040516) (lf 3178773)) (node (lf 56628003282983) (lf 6241755205) (lf 13429788191944442740780) (lf 3178845)) (node (lf 7449468943) (lf 120960574963860) (lf 974931) (lf 131951059927056))))) (node (node (node (node (node (lf 1106053) (lf 1490998) (lf 1106053) (lf 1106053)) (lf 12819226791) (lf 6376054855) (lf 811091)) (node (lf 1543675923) (lf 855785096552530086) (lf 9298154428528259072156) (lf 139105067180221)) (node (lf 88521223397525) (lf 140200551866551) (lf 1892455) (lf 3162395)) (node (lf 56628540137479) (lf 15906513101) (lf 139104396091565) (lf 3318163))) (node (node (node (lf 13221666949) (lf 131951865233436) (lf 13221666949) (lf 13221666949)) (lf 132503030849681) (lf 794709) (lf 8389566549)) (node (lf 29139004465157) (lf 16845873339) (lf 140202833862871) (lf 115457101795695841518534718)) (node (lf 88521357615255) (lf 175926021685280) (lf 62129454243941) (lf 3162411)) (node (lf 22542605918217) (lf 14027448463) (lf 69826438291503) (lf 3457383))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 12550856883) (lf 1810525) (lf 1693419988264583272)) (node (lf 30238650327047) (lf 8389107757) (lf 6510321697) (lf 141304359002353)) (node (lf 88521357631633) (lf 6912925767) (lf 8121098345) (lf 3506487)) (node (lf 163831125229612) (lf 6510223377) (lf 1144046262788145326) (lf 3539315))) (node (node (node (lf 112711552966797) (lf 126458870415456) (lf 112711552966797) (lf 112711552966797)) (lf 846777897163571348) (lf 139103322218715) (lf 17114816731)) (node (lf 87421711769747) (lf 1135011022429847708) (lf 1876069) (lf 3252619)) (node (lf 99517145063557) (lf 647245) (lf 1941613) (lf 3162443)) (node (lf 11611185293) (lf 14698602707) (lf 9445818464107210014896) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 1867876) (lf 1089541) (lf 1089541)) (lf 16040452239) (lf 118211661586583) (lf 2056419)) (node (lf 10403094675) (lf 855784546461073558) (lf 69825498701903) (lf 139104127525053)) (node (lf 121506840682637) (lf 140200551833759) (lf 108203214782563847118569510) (lf 3359007)) (node (lf 100617059377319) (lf 15906611405) (lf 130307497500845) (lf 3514795))) (node (node (node (lf 1543626759) (lf 116558836432926) (lf 1543626759) (lf 1543626759)) (lf 132503030800529) (lf 6376104027) (lf 7852433461)) (node (lf 99516339626131) (lf 16845856923) (lf 140202833862815) (lf 141304358887615)) (node (lf 8191075032088930599054) (lf 1613893) (lf 66528037642343) (lf 3309867)) (node (lf 10920940892388331929608) (lf 16040845519) (lf 13503584176538181550126) (lf 3342701))) (node (node (node (lf 2751537159) (lf 123159530176596) (lf 2751537159) (lf 2751537159)) (lf 11363464594523139899412) (lf 68725718605853) (lf 17181909176)) (node (lf 100615985488019) (lf 68723570810909) (lf 141302345474209) (lf 141304358904033)) (node (lf 88521290514576) (lf 118211393151111) (lf 132506789404901) (lf 3277117)) (node (lf 12483674284) (lf 132505178595473) (lf 62129856946225) (lf 3424633))) (node (node (node (lf 87420906365063) (lf 126459138850916) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 139103053766813) (lf 2072701)) (node (lf 837756402579759250) (lf 4228309039) (lf 107598678076773038304280644) (lf 3350935)) (node (lf 125906229502117) (lf 1695949) (lf 68727060930637) (lf 3293515)) (node (lf 1433647) (lf 5704933397) (lf 9445818463007429755056) (lf 3408255)))) (node (node (node (node (lf 9463472261) (lf 2064508) (lf 9463472261) (lf 9463472261)) (lf 7583703087) (lf 122060220711062) (lf 1859763)) (node (lf 12013723795) (lf 136901614280873) (lf 69825364418639) (lf 1139548160517701820)) (node (lf 8117414157133615939724) (lf 1144019321196298398) (lf 127008828350631) (lf 3211559)) (node (lf 100617059360903) (lf 6376005711) (lf 1135037413527748780) (lf 3375461))) (node (node (node (lf 4765048839) (lf 125355600674856) (lf 4765048839) (lf 4765048839)) (lf 3691421747) (lf 16846135515) (lf 8121147447)) (node (lf 117108525670533) (lf 4094124061) (lf 140202699579599) (lf 140204578693311)) (node (lf 1318945) (lf 125908377247941) (lf 66527500754985) (lf 3424565)) (node (lf 101716168335497) (lf 1712209) (lf 140203907735759) (lf 3375473))) (node (node (node (lf 92918464454789) (lf 136353669906516) (lf 92918464454789) (lf 92918464454789)) (lf 93091568025196665124454420) (lf 68725987057693) (lf 8523849851)) (node (lf 118208171532423) (lf 139100906021045) (lf 9445746397716005126304) (lf 141303956250849)) (node (lf 29139809902597) (lf 126457663250566) (lf 132506789404841) (lf 3440961)) (node (lf 7315267629) (lf 132506252353681) (lf 13577312605488242360368) (lf 3539321))) (node (node (node (lf 927837191354310790) (lf 139653278580836) (lf 927837191354310790) (lf 927837191354310790)) (lf 11437512780695877238806) (lf 139103322218701) (lf 14020088513050675347516)) (node (lf 1286173) (lf 8523341871) (lf 107598678076773038304034852) (lf 3547567)) (node (lf 1026915284316102788) (lf 1679437) (lf 68726792233005) (lf 3424597)) (node (lf 4228243495) (lf 102762974726246480931749908) (lf 958515) (lf 3539327)))) (node (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (lf 3288670225) (lf 8120885333) (lf 8121131109)) (node (lf 7748434236364146507923) (lf 4228358203) (lf 123710025195735) (lf 14093884496544902529086)) (node (lf 52229017165847) (lf 4228259873) (lf 1044962122311188646) (lf 3408169)) (node (lf 819750800968704134) (lf 7449731087) (lf 62129856897071) (lf 3539301))) (node (node (node (lf 13355786375) (lf 117659824472116) (lf 13355786375) (lf 13355786375)) (lf 3691405331) (lf 14967070875) (lf 7986798679)) (node (lf 954848892909928580) (lf 4094074925) (lf 9371954918371161129118) (lf 1153061709118423230)) (node (lf 2214830097) (lf 116561924366468) (lf 62129454227497) (lf 3359031)) (node (lf 8560118009301034123428) (lf 6510223437) (lf 140203773452463) (lf 3482023))) (node (node (node (lf 95118293082253) (lf 126458199326806) (lf 95118293082253) (lf 95118293082253)) (lf 103916265447589) (lf 105180088500219139439820828) (lf 8523833403)) (node (lf 963857191810515078) (lf 139100905971869) (lf 6913040483) (lf 3162371)) (node (lf 55528894275589) (lf 565257) (lf 136904835899561) (lf 3547567)) (node (lf 11879686309) (lf 12470404365078758055954) (lf 132507192107217) (lf 3391869))) (node (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 105015777091751) (lf 121510330736797) (lf 14020088509751603462204)) (node (lf 51129505521685) (lf 69823216672799) (lf 1062977070778040484) (lf 3293461)) (node (lf 30239321546759) (lf 7315497029) (lf 139104396091621) (lf 3293533)) (node (lf 11879702695) (lf 117112082825364) (lf 974899) (lf 1277980))))) (node (node (node (node (node (lf 1204357) (lf 1736788) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 6376054807) (lf 811059)) (node (lf 1812111379) (lf 855785096552530070) (lf 1826911) (lf 139105067049149)) (node (lf 103914654638235) (lf 140200551866527) (lf 108203214782563847118798918) (lf 3244315)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 132507057627309) (lf 3375457))) (node (node (node (lf 13221798021) (lf 138548935098396) (lf 13221798021) (lf 13221798021)) (lf 97318390276241) (lf 8120967253) (lf 8389566517)) (node (lf 46732801187861) (lf 12819325083) (lf 123710025162911) (lf 141304358985967)) (node (lf 105014166282391) (lf 1441185969645944864) (lf 66527500755045) (lf 3195179)) (node (lf 57727649128485) (lf 14966972615) (lf 69826438094895) (lf 3539303))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 12282388627) (lf 68725987057755) (lf 141303956185273)) (node (lf 47832447049751) (lf 8389107741) (lf 12986944728738600452128) (lf 141304359002337)) (node (lf 123705863954589) (lf 6912794631) (lf 66528037642281) (lf 3522871)) (node (lf 1433773) (lf 7583965201) (lf 1144045712428351662) (lf 3252619))) (node (node (node (lf 918828891648401540) (lf 131956428636256) (lf 918828891648401540) (lf 918828891648401540)) (lf 828761849185206420) (lf 123709890977949) (lf 17114816699)) (node (lf 102815008792731) (lf 1564735) (lf 59930162520101) (lf 3260675)) (node (lf 125906229469349) (lf 745549) (lf 68727060930661) (lf 3195211)) (node (lf 15906218149) (lf 14430134419) (lf 8892402629997261095088) (lf 3539325)))) (node (node (node (node (lf 4630585349) (lf 1884262) (lf 4630585349) (lf 4630585349)) (lf 1450033) (lf 122060220809414) (lf 2056403)) (node (lf 12013707411) (lf 101717107974313) (lf 69825498701855) (lf 1153060609606910172)) (node (lf 6936696433977169445004) (lf 140200551768223) (lf 128108608643271) (lf 3211553)) (node (lf 127005338443943) (lf 15906480269) (lf 139104127393965) (lf 3539297))) (node (node (node (lf 2617368583) (lf 123155906297886) (lf 2617368583) (lf 2617368583)) (lf 797232803100295312) (lf 6376087635) (lf 8523817079)) (node (lf 117108525670547) (lf 9224227824150620029082) (lf 140202699612375) (lf 141304358756543)) (node (lf 8191210140627843104918) (lf 6778626117) (lf 7584161895) (lf 3326251)) (node (lf 10920940892388331913224) (lf 14966972559) (lf 140203907735783) (lf 3211631))) (node (node (node (lf 2751537157) (lf 125358553464916) (lf 2751537157) (lf 2751537157)) (lf 11363716799950764785700) (lf 68725987057749) (lf 16712007864)) (node (lf 118208171532435) (lf 68723570745373) (lf 1153045214564942032) (lf 141304224751857)) (node (lf 1351717) (lf 127007486173319) (lf 136904835916005) (lf 3277119)) (node (lf 1417261) (lf 132506252353741) (lf 62129856913457) (lf 3449251))) (node (node (node (lf 96217938927759) (lf 131956697071716) (lf 96217938927759) (lf 96217938927759)) (lf 11437260579116744491030) (lf 123709890928845) (lf 68727732019293)) (node (lf 981871590655615122) (lf 4228309023) (lf 107598678076773038304280612) (lf 3416479)) (node (lf 125905692565637) (lf 1794253) (lf 68727060930605) (lf 3342667)) (node (lf 3288719399) (lf 51132995624981) (lf 974965) (lf 3441023)))) (node (node (node (node (lf 10000343173) (lf 2080894) (lf 10000343173) (lf 10000343173)) (lf 3288703017) (lf 999917328870719638) (lf 1728691)) (node (lf 14161207443) (lf 101717040857256) (lf 69825364418591) (lf 1153060608667254972)) (node (lf 8117414155484147122316) (lf 1144019321196232862) (lf 131407143297191) (lf 3227943)) (node (lf 127005875364007) (lf 7449747535) (lf 1957999) (lf 3391845))) (node (node (node (lf 9597689991) (lf 126455112319016) (lf 9597689991) (lf 9597689991)) (lf 3959857203) (lf 14832853147) (lf 8523800679)) (node (lf 117110136348821) (lf 8389107771) (lf 122609976598687) (lf 140203773386943)) (node (lf 2214846493) (lf 117111747289221) (lf 7047274537) (lf 3473717)) (node (lf 128105521225897) (lf 6510223439) (lf 140203907735727) (lf 3408241))) (node (node (node (lf 92368171745412) (lf 138552693194836) (lf 92368171745412) (lf 92368171745412)) (lf 11363716799950764670996) (lf 68725718556749) (lf 8389615707)) (node (lf 118209782210711) (lf 139100906021021) (lf 1153045214564843680) (lf 1157564759124410608)) (node (lf 55528894308389) (lf 5436399685) (lf 136904835915945) (lf 3473729)) (node (lf 4094009381) (lf 1080987069898670284) (lf 13577312604388730732592) (lf 3187075))) (node (node (node (lf 114910844559501) (lf 131956831289446) (lf 114910844559501) (lf 114910844559501)) (lf 11437512784544503480342) (lf 123709890863261) (lf 14020088513050675216444)) (node (lf 18143888236565) (lf 8523341855) (lf 130307766132933) (lf 3383707)) (node (lf 1368103) (lf 6241787981) (lf 13429734148748914294828) (lf 3473749)) (node (lf 7449468967) (lf 117112149942421) (lf 1007735) (lf 1179664)))) (node (node (node (node (lf 11074117765) (lf 116558702215196) (lf 11074117765) (lf 11074117765)) (lf 7583703081) (lf 794711) (lf 8121131093)) (node (lf 1220629) (lf 94905178124558541550665754) (lf 140202833862875) (lf 14093884496544902398014)) (node (lf 86441664369572614550798358) (lf 4094042145) (lf 1071984270166769830) (lf 3424553)) (node (lf 1035923583082487942) (lf 14027448519) (lf 69826572574799) (lf 3359079))) (node (node (node (lf 10134610055) (lf 136351522422836) (lf 10134610055) (lf 10134610055)) (lf 12282405043) (lf 14698569883) (lf 7986798647)) (node (lf 1237015) (lf 4094074909) (lf 1843297) (lf 1153061708313116862)) (node (lf 6509830173) (lf 125358017388676) (lf 8121032805) (lf 3408183)) (node (lf 8560081976655523119240) (lf 7583965261) (lf 131407143362735) (lf 3539313))) (node (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (lf 103916265447573) (lf 105181121531399715726983196) (lf 17114833147)) (node (lf 32437673631771) (lf 139100905906333) (lf 194620404039779) (lf 3187075)) (node (lf 10773348923201055662084) (lf 860241) (lf 136905372803241) (lf 3342663)) (node (lf 12685025453) (lf 14430150867) (lf 132507057856721) (lf 3416479))) (node (node (node (lf 7674638256168252850316) (lf 139654083887216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 105015777091735) (lf 139103053717661) (lf 141304224768237)) (node (lf 51131384602653) (lf 69823216607263) (lf 1044961022799544484) (lf 3211543)) (node (lf 56628540153895) (lf 7315628109) (lf 132507057823949) (lf 3342685)) (node (lf 12819243183) (lf 990909030104334484) (lf 1007715) (lf 1294366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221609b82ef0649 0x221e42584211099 0x221c213841d10b5 0x5ac16c826a884f) (w 0x8fc14348878166 0x2cc0b2826a9113 0x223632a869e9117 0x43a447c63b05fa)) (q (w 0x1a7a448c1e303ca 0x1e5a2fdc5fb0c02 0x1e5e3db86018fbe 0x103a449c38b00cd) (w 0x1fac39e4895896a 0x223e247888e912f 0x146a44cc7df0fb9 0x166434e489b8c2a))) (q (q (w 0x227e30786b8913b 0xfec2be8025067d 0xf84330868f07f2 0x41404680ec9143) (w 0x46415180f2820b 0x180c13948a38222 0x2bc00548a58d3e 0xfe41fd8025114f)) (q (w 0x22ae30783fa9153 0x8d413948ad8d1e 0x22c632f868e915f 0x1f6c459c7eb0fd1) (w 0x394056810e916b 0x22e644c87b6916f 0x22c245dc5d10ce6 0x137428348bd8d86)))) (q (q (q (w 0x1fa43f587c8917f 0x230e2f985069183 0x1d9a462c7df0ea5 0x197c34948c78fb2) (w 0x1bdc3e0860a9193 0x232e36186508f83 0x1cd2466c6c30c91 0xc3414348cf8f9e)) (q (w 0x1dce3ef877291a3 0x1d643c5c78d0f15 0x2356462873291a7 0x1fcc46bc78b098d) (w 0x1dd63e787748fe7 0x1a4246cc4a70821 0xbc434f48db8cbe 0x237e3f5875091bb))) (q (q (w 0x1d42470c7eb0fb5 0x1bfc06548e3912e 0x239639e82708dff 0x932473c23504a5) (w 0x1ed2126c2570bea 0x121c26342578fd6 0x1bce379870891d3 0x1db2384c7970bad)) (q (w 0x7141b5872d0f0a 0x23b60c8828891d7 0x23be058824304c9 0x1cba478c16104d5) (w 0x1f2a397c1c50dda 0xfea479c7330fbe 0x181c27848f587be 0x23e616e869291ef))))) (q (q (q (q (w 0xfea380c7c70e01 0x11f41b948fb88fe 0x1cca47fc46b11fb 0x160c34b47df8fbe) (w 0x2032481c4811203 0x992482c8110a72 0xc140e6490785ba 0x237e46f87e89213)) (q (w 0x2354195490b8652 0x95430483f4921b 0x18263c6877884ab 0x104a279c4f31019) (w 0x159434b47798c2e 0x24463e787cc921f 0x245632289138eaa 0x1fac3cf49178652))) (q (q (w 0x246e32d869e9233 0x110a48ec6170511 0x11d4267491f8cc2 0x1cb639681c49243) (w 0x1a7412bc2570fd1 0x249623c88f89247 0x10c4493c38706e5 0x135c26c83a71253)) (q (w 0x18dc46f889c9257 0x241e11f8906925b 0x1f82497c8e30649 0x23fc45448cf919e) (w 0x24c63e787e09153 0x934467c8cf0ced 0x87c486824c9267 0x111433b490d82ae)))) (q (q (q (w 0xcdc21a8482926b 0xcde1fe83fb1152 0x24a61fe892907f5 0x72c21d86a90cd5) (w 0x24a412d8618926f 0x238c137425b926e 0x1f6a49cc2ef110a 0x19dc137893b912e)) (q (w 0x203432a82f10c46 0xff4360833b102e 0x33c00580b9066e 0x115405f89390ffe) (w 0x96c3fe8411058e 0x205440383df1152 0x96e13684bf052e 0x1f6c19284c50ced))) (q (q (w 0x9c439e87eb0ea2 0x24e632a82f10c76 0x9c212dc1a104b5 0xbc431d86771276) (w 0x109412d493b8caa 0x205c364881084b7 0x9dc19582f1043e 0x1bdc377873d0ea6)) (q (w 0x115433b87db0fba 0x20543fe813f058e 0x186449b8411017e 0x109440383df1152) (w 0x8cc2fa85fd0c06 0x9b40ce820504b6 0x96e0d0804902ee 0x200c49bc2911009)))))) (q (q (q (q (q (w 0x179c2bf880c927b 0x93410783b502ae 0x1e2439a832b098e 0x1f8437786f10ea6) (w 0x27c36c83730fba 0x1aa421d86530cee 0x4fc22a84871252 0x9e43fe84110c32)) (q (w 0x22a431382c10502 0x12fc1ef8815100a 0x109440346a9927a 0x12412d86a9127f) (w 0x104424388dc84b7 0x9dc13880bf0c06 0x1d4437b873d0fd2 0x1aa6178863b0652))) (q (q (w 0xfe448683351019 0x10ec340809f06e6 0x9e420886191252 0x24f440282bf0502) (w 0x22a43fe813f0d52 0x109410f880707be 0x1b0c36788171022 0x96e024817704b6)) (q (w 0x193a340c2f104e1 0x1454404834b04b6 0x9c212dc5130a2e 0x1aa631d82f1125e) (w 0x15942b384fd1019 0x33c19b800a8e7b 0x121c04f84110d82 0x131c12882e70ffe)))) (q (q (q (w 0x1e2439a8325110a 0x1f8437786f10ea6 0xf0c39e867d0fba 0x2054408862708aa) (w 0x1aa440b86c30d92 0x200c09f82bf046a 0xa540d887fd100a 0x12fc40088a90326)) (q (w 0x12432783df02ee 0x145c28a88090696 0x1f7212dc25b0a26 0x14561928337918a) (w 0x144c324825b127d 0x1c7c3e7875484b7 0xb0431389388de3 0x1cf633486188e6b))) (q (q (w 0x93a12dc41f04b5 0x4ec3ff4789919e 0xdac46387ae8fd3 0x6a2462c5a91153) (w 0x1f3c3b048cf829e 0x24a632f86b88ec3 0x1d063f787cf0e81 0x1b8a49cc0510fed)) (q (w 0x250600187290f8e 0x13ec27f81e70b25 0x251616d81cc9287 0x251238fc7cf0e3d) (w 0x1f7433b494585aa 0xcec4a149478dde 0x252e11a824e9293 0x99a4a6c5ff09dd))))) (q (q (q (q (w 0x1bdc472494f847e 0x1a0631d86808def 0x9c2472c60704e1 0x17c03d4951846a) (w 0x255631d895092a7 0xb5e16b82df0399 0x4cc09682a70625 0xc4e37686ea854f)) (q (w 0x732375c2430139 0x99c132830303c6 0x2a376c23f1112 0x9944abc0b3015a) (w 0x200c49e87fd047e 0x9b415882c1058e 0x256e122861892b3 0x257629e81570351))) (q (q (w 0x25524afc6550ce5 0x24f4444495585e2 0x18624b0c8051006 0x150c27849638cc2) (w 0x159c423496582ae 0x145433b49679086 0x25ae46a832492d3 0x161c1b9496d84a2)) (q (w 0x17962f585e5073e 0x178e2f581e10bc5 0x6ce0fe81b30339 0x19d24b7c6670399) (w 0x189c1958971866e 0x15bc33a49738582 0x1d8a4bbc2c112eb 0x173433a47638f1a)))) (q (q (q (w 0x1dd63ba87e08f1b 0x1b8e37286e30005 0x1cf2372c0e7025d 0xdf4339473d87ca) (w 0x25e611f826286fb 0x1d1a391c6f50e45 0x25ee13887478dea 0x1cea4bec18f0399)) (q (w 0x25040e2473b8dea 0x25fe2b286729283 0x253a4c0c16d12f1 0x1ca40e249838522) (w 0x26162ff84ec8e53 0xdaa4c3c54310dd 0xb4c0e647698ed2 0x1ef43dd42d385b2))) (q (q (w 0x1b0c364887c8f77 0x220c367887e9313 0x184413449899312 0x257610f895c9317) (w 0x1efa4c6c6010e39 0x1bd63ad85d70dea 0x9924c7c02304c9 0x264124499183c6)) (q (w 0x92614889788133 0x13f24c9c2911111 0x180c34f49958b16 0x1b7c36e8002932f) (w 0x1b7e3de87208dbb 0x1c8632082ef04ed 0x9ba4ccc65f0d75 0xb82137c2770bfa))))))) (q (q (q (q (q (q (w 0x8d413a427783d2 0x27c22283fa9337 0x267e19d84fe933b 0x1aa417885f512d1) (w 0xb0433a45f58caa 0x24bc4a849a18c4e 0x268e02e807e925f 0x9444d2c6030ced)) (q (w 0x1bbc39987dd134f 0x1c163eb87048ddf 0x1862399c33b0801 0x2723eec3e3048e) (w 0x269a4d4c0af01ca 0x269e31387e50e72 0x93a4d5c7eb0e35 0xbdc34f496b92d6))) (q (q (w 0x26be2b38672935b 0x18624d8c3df0821 0x1e02156c2ad0556 0xb8a3c0c36b118e) (w 0x87419542e38546 0x26ce0f182e4918f 0x26d634d82570ba5 0x18e4245865511b9)) (q (w 0xca4471826e936f 0x26ee28986489373 0x13424dec32d0801 0xf7c1fe49bf873e) (w 0x270e365880a9383 0x202a4e2c3e70c31 0x26ec40b86cb04b6 0x271e2fc84ec9377)))) (q (q (q (w 0x13ba4d6c4971359 0x272e12989c98c0e 0x98a491c9230ba5 0x784348861103ba) (w 0x273e2cc869a939b 0x38606f80e111d5 0x1a6c4e8c2570ba9 0x27563e787ee93a7)) (q (w 0xc5a4ebc6d50c95 0x14724ecc1c70392 0x3724edc54f09c2 0x7324eec007000a) (w 0x24c43cc49df8b7a 0x13d44f1c67513c3 0x279e251840e93cb 0x263e11f898f0491))) (q (q (w 0x27a61f2849d081d 0x27ae06883e70825 0x1e7a4f6c4ad0d79 0x159c284867511c2) (w 0xa22470c62309ba 0x133a4f7c0470092 0xea42e249f1890a 0x168c2d288ea93e7)) (q (w 0x27de270851a93eb 0x1e8c2e987cf0f71 0xa1c102819e93f3 0x14224fdc617123a) (w 0x166447049f993f2 0x1e5c2e948e18caa 0xb3422c825493fb 0x17fc2834255814e))))) (q (q (q (q (w 0xfd43ba867a93ff 0x1dd63e787988cf7 0x274a3ccc9d50f45 0x1ef43d249d38caa) (w 0x27561e484d68f4b 0x135a500c4a709ad 0x1362501c3c90946 0x119c2694a0588ee)) (q (w 0x26ac3cf4a07893a 0x26ae2b386748f3f 0x2792504c3b509b1 0x9524f2c3310ace) (w 0xa2212ac7770e6e 0x1e6a3bbc4130a26 0x153c327479b8f7a 0x99415089b28f7b))) (q (q (w 0x65c14249b384ce 0x1f3649887cc9417 0x9aa498c0e7055d 0x2142506c0170032) (w 0x274a507c8530b32 0x22e42eb4a118b32 0x183435d48b98ce6 0x98a50ac5211427)) (q (w 0xc4c0014a178c2a 0x22e632a88b88627 0xa2250cc4a50829 0xd142864a1b8336) (w 0x287e0378132943b 0x2422510c2a1062d 0x72c17249098616 0x28960b882669447)))) (q (q (q (w 0xa12513c3b509ad 0x8141444a298412 0x1a8a515c23f1112 0xc9e2cc832711be) (w 0x28b63318a2b0399 0x2882517c4dd0a11 0x99a510c8891456 0x129420849919322)) (q (w 0x28ce10f83269463 0xc9e24b82f7064d 0x28d60bb82e70515 0x1fea51bc5990ba5) (w 0x186251cc21f043a 0x1d743ad4a3b854a 0x28f61e385d68eb7 0x28fe1a284dd0a15))) (q (q (w 0x1594520c6530d29 0x28ac3768a209487 0x28fa522c23f04ca 0x195433b4a3f8c7a) (w 0xec0208078948f 0x2400280bc9493 0x292e0228284817b 0x1e8a4f2c62513c9)) (q (w 0xf1c3fb47a38f9e 0x293e23883fa949b 0x13f2528c4e10a31 0x19544f241e183c2) (w 0x294e27b868e93cb 0x26b252ac6550d39 0x16dc4b749ad8caa 0x242a52bc6bf0d7a)))))) (q (q (q (q (q (w 0x140252cc9ad05ee 0xc1c35e4a5b8c1a 0x5d252ec96f039a 0x224a52fc01f03ca) (w 0xaac04c48938042 0xaae31088e68133 0x28fa473c291131d 0x18dc44e498f8a52)) (q (w 0x2986317869e947f 0x259246ec63b11b9 0x31c39049658c56 0x26b631c89ac8e43) (w 0x273212ac62504a9 0x149447049cd85b6 0x279629d89e491c3 0x28ca193c63d064d))) (q (q (w 0x18e452c4a338c6e 0x1bb651586ec94b3 0xa374c6e90005 0x1b9c00146e18dc2) (w 0x1b9e39281c48007 0x712392c7270389 0x1d2414f41c58e56 0xa7e3a5829e8e4f)) (q (w 0xdaa395c76506d5 0x1dac1b547498ece 0x1d963b6836a8e97 0xf721b5c76f06d5) (w 0x1e4426f43dd8ee2 0x137e3c984de8ecf 0x182a3b5c7c30c15 0x1fac386460b8f8a)))) (q (q (q (w 0x1c9e3f587268e1b 0x1c2a3b5c7cf0ed5 0x1d7414f470b8eba 0x1b9e3eb86e6853f) (w 0x1b82395c7d70e55 0x1f6439246e18fb2 0x1d263ec87488e4b 0x1c5a388c7c70e21)) (q (w 0x1f1c3b347178f8e 0xe3d880028ebb 0x1d2a0e2c7b10389 0x1e1437e474b8f62) (w 0x1d9e3c2877c8dfb 0x1d92374c7850dd1 0x18dc47047658f0a 0x1dbe1b788a08edb))) (q (q (w 0x14023b8c1571395 0x1114309867d0aca 0xcaa3bec40107fa 0x55c27a4785922a) (w 0x55c47b824e8f23 0x1ec617b89168f27 0x1f0e15f82c1104d 0x1f1611c82371281)) (q (w 0x1f1e126825102aa 0x99c4c8801902e9 0x1f7c30087928f9f 0x272412747938c56) (w 0x1f9c3f0873b0eea 0x55c29e85670cea 0x31c13947d78c4e 0x188c4d547d985de))))) (q (q (q (q (w 0x22860c9851c8fd7 0x238624f84a906e5 0x164447bc1e90d25 0x10041c4860f122f) (w 0x26ae23888ad07f6 0x199c4c882e504c9 0x23cc12842e58c22 0xa1a479c2350c8a)) (q (w 0x244c19249c99212 0x272e17b89138c8a 0x28f611085671479 0x24a435e820b0621) (w 0x24544424a638cbe 0x29960b28266922b 0x206e16082c71035 0x133a48bc9170d1d))) (q (q (w 0x29a62548a678792 0x29ae1fc8389122d 0x13842d781930a35 0x1e6c2774a6d8ab6) (w 0x1f5c12785ff0e6e 0x159c0ab862b0a7a 0x29c619683fe94df 0x1f5e3eb860314dd)) (q (w 0x364537ca490511 0x29d632e88dc94e7 0x175a131c02304c5 0xcac3ab87bb0786) (w 0x29de10f85670a7a 0x29e61358a5f0231 0x250253dc1e70b21 0x1af253ec17b0302)))) (q (q (q (w 0x122448d4a7f8cbe 0x2a0630784129237 0x24c2541c17f145d 0x87c19549318482) (w 0xf9c067809c950b 0x27605680e50486 0x2b63b287ab0af5 0x1f422bdc23d04e5)) (q (w 0x14f44384a878dbe 0xe342c84a898a8e 0x2a3633186929517 0xb4616881c50e99) (w 0x1a23a6c1dd02e9 0x5fc28540698716 0xbf424786a2951f 0x2a4e05b83fa9523))) (q (q (w 0xe343494a9588fe 0x2a6605c83fa952f 0x9c254dc75b0655 0x5f413a4a9d8c06) (w 0x13742cc8506953f 0x1b402e80789543 0x2a9617c869e9547 0x1d1c452c8b31149)) (q (w 0x13b23c3c78f0f0e 0x19543f5478f8ace 0x2aa604f83fa954f 0xffc1c58021067d) (w 0x19da555c0b70232 0xf7c5494aad8cb2 0x7c40f9869c955f 0x9a411f829a9563)))))))) (q (q (q (q (q (q (q (w 0x1ea42bc4ab384d6 0x2a7455845798e56 0x24a20f8c1f103de 0xc3453f4ab58d8a) (w 0x2ae63628a7e956f 0x2ab255dc6070a15 0xcc2854abd856e 0xb9c13840338062)) (q (w 0x2b062d785ea957f 0x1a4a561c4dd09d9 0x2982562c2690c22 0xffa563c2eb0cba) (w 0xbac1924ac987be 0x19bc27387c09597 0x19be4c2867489cf 0x6ba566c0270015))) (q (q (w 0x35c1464a87950e 0xd042438414959f 0x2b4e246869e95a3 0x120a56ac65d0d39) (w 0x24a256bc3fd070e 0x161446d4ad98b6a 0x1b144644adb85b6 0x1d943d5857695bb)) (q (w 0x2b863d985a895bf 0x146a565c2b71595 0x2b6a571c5b3032e 0x18dc2d44ae58d8a) (w 0xc02573c69f0d42 0x1bc40d643018e9e 0xca2574c3290e9f 0x18343604aeb8de2)))) (q (q (q (w 0x2bbe3ad832495db 0x1ebc175865d15cd 0x1a82573c74911d6 0x237c350c6a30bee) (w 0x1e6435046a38652 0x229644b88a495e3 0x6b2541c63f1505 0x22cc34f479f8f3e)) (q (w 0x27864f084ec95e7 0x2fc57ac3410829 0xff41c3833e95ef 0x1c0588af987f6) (w 0x120c0a2807a95f7 0x2bf61b88071079a 0xbc428ac515148d 0x24a41058a5c95ff))) (q (q (w 0x5d256dcadb14fe 0x239e148897911ce 0x7344a285850d21 0x28844ec88e69603) (w 0x249c1fe48e79326 0x1d1c3d3492787f6 0x2c0e1878a569443 0x25a622a82c712d1)) (q (w 0x1d924b8c9710649 0x1da2582c48d0912 0xc82244c48d0912 0x18ec34e46f18de2) (w 0x216425c882c960f 0x2c2e2a986489613 0x1b243244b0d8d92 0x1b3c16e8902961f))))) (q (q (q (q (w 0x5fc3cf850a9623 0x1e7e29584dd0c7e 0x261a589c6c311b5 0x159c2eb49878a92) (w 0xf5e1cf83d6962b 0x104a58bc61104cd 0x18fc5474b1986a2 0x9a452f810e951f)) (q (w 0x2c76112807e9637 0x2c7e3a8889704e5 0x2a452c63b1149 0x123c4524b218162) (w 0x18ec3c348a585de 0x2c8e32b86728f0f 0x147428c82090339 0x2c9e3a88328964b))) (q (q (w 0x9924dcc17f1371 0x82c2e1426384c6 0x2cae53f89291653 0x9ba589ca971625) (w 0x24b41944b2d817e 0xf9c005492d8caa 0x2cc632a869a965f 0x2cce2c1847b1161)) (q (w 0x2cd605b82d304c9 0x123c59bc2f70d45 0x297c30b82689673 0xcbc2b884ec9677) (w 0xe2419f4b3d8c46 0xbb40c18270967f 0x5403f4b418c7e 0x12bc20740158102)))) (q (q (q (w 0x2d164dd851a9687 0xd525a3c6990a32 0x2d2e2888b498752 0x22ea5a6c09301e5) (w 0x26d245dc5990caa 0x26d631b85990caa 0xc625a7c6d10c99 0x193218ac3150396)) (q (w 0x195449143198d96 0x121c53049238ace 0x2d4e369868e96a3 0x1a3a5aac4710801) (w 0x181433d4b578afa 0x18241fa467b8bfe 0x2d665a586b88c13 0xb042b389e10cf9))) (q (q (w 0x159427649e18c56 0x19544a387ec96b7 0x2d76367864c928f 0xd525afc6c90ca1) (w 0x104c5b0c411074e 0xd0c2834b6387ce 0x16643504b658b36 0x2da6299883696cf)) (q (w 0x2dae133899102e9 0x2db62c0816d09f9 0x2dbe28c825b0a35 0x192a5b8c4e109f9) (w 0x138427d4b738ab2 0x7f403c4b758a9e 0x82c5144b7780de 0x2de61ef84129453)))))) (q (q (q (q (q (w 0x264a5bdc19b13b5 0x67a525c23f1496 0x13845b74b7d808a 0x2e0641b8b7f8a9e) (w 0x1e3a4e7c637139d 0x17423c7c4dd0c46 0xf7c1fc425784ae 0x1af4514896e9707)) (q (w 0x67a5c2c9090d7e 0x11c434b4b8783fa 0x2e2e3cc869c9713 0x28924c0c2d91301) (w 0x3645bc4b8d8166 0x105425388e6971f 0x239e11f89ef01b2 0x2e4626e852509dd))) (q (q (w 0x1f5a5c9c4e10c31 0x941fd4b958582 0x1e3434e4b9787f2 0x2e662db86be8f1b) (w 0x1b4c5cdc3d509a9 0x2e7e2d786b8973b 0x228a4dfc4a3137d 0x12a435f406380c6)) (q (w 0xe940994ba18b6a 0x2e8e0538250874b 0x14825d2c7cb0c89 0x12b435f4ba78b76) (w 0x16d425d86be9753 0x2eb623f86949757 0x135a492c65f1249 0x1cec3ce4baf8796)))) (q (q (q (w 0x10441d384129763 0x2ed623d88f49767 0x2ede1fd838707f9 0x225256bcad707f5) (w 0x12d42084bb98696 0x2c7e58f83249777 0x141a5dec21d0651 0x195446e4bbf8b2e)) (q (w 0x2f0e36586489783 0x1e725e2c6d50c99 0x153c3244bc78eb6 0x289e09a8a269793) (w 0x10025e5c6d50c91 0x52426b4bcd88de 0x103c0238410979f 0x3541a6841497a3))) (q (q (w 0x2f4e1ef8bd0869b 0x14640cc83ad0b89 0x35420b41998a3a 0x2f5e2be84fc97ab) (w 0x17425ecc0450825 0x134a5edc4ed0f2e 0xbc41394bdd828e 0x15643244bdf846a)) (q (w 0x2d5427b864897c3 0x160c19f4be3915a 0x157c3244be58afa 0x1ae459486bc97cf) (w 0x8d4313825097d3 0x2fb615f825097d7 0x2fbe21f843707f5 0x2f425f8c5b50d7d))))) (q (q (q (q (w 0x8d41284bf38c1e 0x2fde25284ce97eb 0x17a25fcc3e307f5 0x7ac2c94bfb83fe) (w 0x247e24e891e97fb 0x110a5ffc2f10645 0x1362600c49f0cca 0x183c3474c038702)) (q (w 0xe041c283f9180b 0x25d61628974980f 0x302623b814709a1 0x17525e7c4ad179d) (w 0x164a605c221078e 0xf945e84c0d83d2 0x2f9e36a8be6981f 0x1752608c5570c9d))) (q (q (w 0xb0433e4c13843e 0x2b6e3628ada982b 0x17aa60bc13f0649 0xd542074c198b6a) (w 0x30761f284109837 0x193254dc21f1535 0x1b3c3254c1f8d86 0x308e10e81ae9843)) (q (w 0xa22612c47107f1 0xdbc25e4c278326 0x30ae35784bc9853 0x2b623c2c2c70f09) (w 0x7940b94ad98952 0x30b6147826483cb 0x253e1478167129d 0x2cba498c3071261)))) (q (q (q (w 0x2cbe20a841106a2 0x30be23b805f0221 0x30c61bf842d06d5 0x5ca619c5af0a3d) (w 0x13844504c35804e 0x2d962978b649143 0x30de05180a90625 0x30e61f180b10dd5)) (q (w 0x247e23283e5123d 0x30ee299854510ed 0x73261ec9091331 0x1a4c34781e90542) (w 0x310600b81ba987f 0x2d0a3e2c7c504a1 0xb2c33b4b4387ca 0x22862a888a09887))) (q (q (w 0x1c440648a9f02bd 0x311639687290dd2 0xc8a623c5f111b9 0x42403e4c498ea2) (w 0xa4432641098102 0x3136148864e9897 0x23b2627c0b914c9 0x4dc48948ed81b2)) (q (w 0x5c0e04c51858e 0x4dc1924c5382ca 0x27de0cb89f698ab 0x265262bc1710679) (w 0x68414d4c5982da 0x1d2e3a583dc8537 0x3042578caf10a11 0x1d0434e4c5b852a))))))) (q (q (q (q (q (q (w 0x317e2ae864e98bb 0x192a630c3890679 0x122c34d4c638d96 0xea41a9448b8caa) (w 0x319e2a3864498cb 0x193a634c5af168d 0xac44874c6b8526 0xe3c0f58590921f)) (q (w 0x1646368864883d7 0x1a4a4dec09f1379 0xe8426c4c6d88fe 0x31be17b83248743) (w 0xff2634c55318d1 0x1a5a638c32d013e 0xf3c2f64c738b0a 0x11fc47a4c758b06))) (q (q (w 0x31e61ef8a4e98ef 0x273a63dc52d0c89 0xe3c5fe4c7d8f32 0x292e1488a4a871f) (w 0x2eea534c6cd14d1 0xe0c6034bbb87be 0x301e0a58c2e97fb 0x2a423b7c4690edd)) (q (w 0x14945504a918c76 0x1f6632087d89543 0x28f23c8c62b0f21 0x197c1724a3d8a76) (w 0x2d8e0048b6285cb 0x23ca589c65f1625 0x4fc4b448f38c6a 0x7c631d81f092d3)))) (q (q (q (w 0x2ce22f9c5f30cf5 0x18bc4e5467b8276 0x245631a89149397 0x1ec23b8c62b0ee1) (w 0x188c33747b18c5e 0x139e33884e68cdf 0x2a0a338c36d15f9 0x18dc5504a838a56)) (q (w 0x2bee1f18afa9543 0x122a57ec6c31625 0x1884479448b8c72 0x239e14888e691e7) (w 0x2c4e1c3838b0229 0x13c2578c63715e1 0x2ce626e81570c56 0x11fc05b88ab11f1))) (q (q (w 0x2da62a58b68985f 0x24a20f5c1eb0231 0x1b345cd4c7f8d8e 0x192e149864a9737) (w 0x464003814701e5 0x45e52f8175022e 0x5d6330846d11f1 0x1a5a640c4e30c31)) (q (w 0x1b3c5f04c838712 0x192e2af864a97c3 0x18ac1298bb109e1 0x13c6472850884a7) (w 0x13e601384f9067d 0x2396319863d10f1 0x321626e83450a0d 0x1a5a643c65f0c31))))) (q (q (q (q (w 0x2c82644c58505b6 0x8f413a4b218172 0x1a9c30c4c8b8186 0x323e4a687ea991b) (w 0x1cd24efc9df0a41 0xe842694735846a 0x324623c86948743 0x7be0f781f70ba9)) (q (w 0x30b21eec42f07b9 0xc40654c2d847e 0x1912649c27304e2 0x274435048c19182) (w 0x196c248869a93a3 0x4b60a4812c992b 0x325e248849511d5 0x32663f3875b0645))) (q (q (w 0xf4464dc3cb06e5 0x2ade3638ab6993b 0x265a64fc6cf0c91 0x157463549978bfa) (w 0x155c2ae886c9943 0x329622984c69947 0x17c44cb813b12d9 0x329e17b848f0d3e)) (q (w 0x32a637487190311 0xc4a655c42b1025 0x28408f8121005a 0x3292656c0a501f2) (w 0x1da403580e3078a 0x1ae37186f90e0e 0x328c37ccc6b1009 0x1c1c5c088348e0f)))) (q (q (q (w 0x214043811e8e0f 0x38c38286fa810f 0x54438340e38156 0xbc070850b02b6) (w 0x1ac1af83bd06b2 0x131c1ce81fb0b2e 0x47c09180e301f2 0x246400885ff114a)) (q (w 0x246c386813b010e 0x123c34f865d0d42 0xe74090402f85ee 0x114c07c8cad06d6) (w 0x2ba4276870680d7 0x16a40e181f30af2 0x1ebc06280330062 0xd843b487490dc6))) (q (q (w 0xf0c1af83bd06b6 0x2ac03584c7072e 0x17fc2f885970df6 0x223448d869f0022) (w 0x123c09d80870d42 0xef4395403385ee 0x38c07c84c7072e 0xcc36e802d0242)) (q (w 0x21c48c8011005e 0x1a8448d870d0276 0xbdc247869f0cba 0x1d64300878b084a) (w 0x4ec19287510ea6 0x25ac6558ca705ee 0x1a7c2f889970276 0x142a016c2f7091e)))))) (q (q (q (q (q (w 0x155c635402f868e 0x193c2ab880e8067 0x64c2a8851a80d7 0x155c37c408789c2) (w 0x2114149806a81c7 0x18bc31d881301c6 0x2032035c02d0c6e 0x203c5bf880102ae)) (q (w 0x18bc409806b12d6 0x165c01685ef0c6e 0x123c17b86a1132e 0x2bbc3fa402d8276) (w 0xb609d82f7005a 0x1ae0af86e90e25 0x3e63948717030d 0xdca08fc3c30ba9))) (q (q (w 0x1422090c48108da 0x48e48c82750c0e 0x169417d8c5d12a1 0xe1c64141878306) (w 0x9d6308868e83f7 0x11721a3ca4d1021 0x1aa1adc72b0ef6 0x1ae12782510022)) (q (w 0x167c34d83950ba1 0x1f443dd87c91166 0x71c0e582e086bf 0xe7614789788397) (w 0x1b021dec1f30b51 0x238c442450b9212 0x2e8a2bcc2ef04e6 0x212a2d4c62d057e)))) (q (q (q (w 0x313a2f7c4230852 0xf41a946f9851e 0x1c1e04f82aa8e0b 0x6ba386c54d0a35) (w 0xd445ea471782ae 0x1d660bf89508e93 0x27d23d7c6551139 0x20d634e888d0926)) (q (w 0x2f4c442c3df1835 0x229657a850c913b 0xa1a471c56f11d5 0x23aa526c28516fa) (w 0x30d427d4aef885a 0x1140ce4af589fa 0x2e0609b87b096fb 0x2e5a5d1c3df1849))) (q (q (w 0x10425eac47107be 0x8fc1424c35923a 0x75c0ed84ee989f 0x2abe2398aae83af) (w 0x30c246ac8d50645 0x291c0c285a3186e 0x1a7446e82510cea 0x22cc3ef889912a2)) (q (w 0xc8c3a88753112e 0x18b431b82f1046a 0x29f2618c2c10caa 0x1a0261bc2370472) (w 0x1d1c31b817f1576 0x2aee3e489190faa 0x317615b82c511d5 0x1bfa635c3311671))))) (q (q (q (q (w 0x187432246e18dc2 0x195c22586728dff 0x27b618689ec9907 0x1eca5ecc04917b1) (w 0x16ae2d587b38e5e 0x23aa651c04906a9 0x87c6244ca58b3a 0x195433a4c49912e)) (q (w 0x9cc042806a994f 0x61411a875904a2 0xb044aa89750fd6 0x1cec3a386550c4e) (w 0x1ebc3f688990fea 0x111c4fa475985e2 0x174c18d8a3e93eb 0x22643da87f10fd6))) (q (q (w 0x159c3d089190f4a 0x23aa18dc6550b32 0x93a2b4c56b0ad2 0x1d62656c1570c56) (w 0x32643f547598c6e 0x1ebc46f83229933 0x10c1aa4caf8c6e 0x32c611b824e8087)) (q (w 0x123624685a30d35 0x6ba34dc6e70f51 0x26a2373c153042e 0x1ea61f18247019a) (w 0x26a624884950ed1 0x1b8a56ac2eb15a9 0x175a0bec72902fa 0x87c1914cb3843e)))) (q (q (q (w 0x195c2168672996b 0x196415c8674996f 0x32ee14788889973 0xd4a0e9c1d311d5) (w 0x19544e74cbd808e 0x18bc460888c997f 0x86c1914cc18c36 0x1c9438a4cc3858a)) (q (w 0x19cc1bb85d0998b 0x1eec3e588990ada 0x33140c443778fa2 0xbd4175872c998b) (w 0x28fa664cb05198f 0x2d43994ccb93fe 0x33360bb850c8e67 0x273c667c5ff0a11))) (q (q (w 0xba43944cd18b32 0xc8c0d189508e53 0x7d40fc85088347 0x324c001870299a7) (w 0x1c0e0a08bbc8007 0x324e3b281530e59 0x33561cd83950ba9 0xc8a55bc4ad156d)) (q (w 0x1b1c53f40fb81f6 0x104103819e99af 0x1b3435f4cd98266 0x11dc08c4cdb861a) (w 0x337e2b9867499bb 0x932670c6590ce9 0x932671c157057e 0x337a672c2bd02b6))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c4924cdf858a 0x202c40b87fd102a 0xadc67049259006 0x339e0cd851c99c3) (w 0x33a60a882bd0499 0x6ba32ec65d1549 0x16843504aa583aa 0x115c225876899d7)) (q (w 0x32c615c8cb099db 0x9320f2c01f03c9 0x1c32164c1510592 0x1432386c4e10b5e) (w 0x16f463f4cef82fe 0x33ce2a684fa99e3 0xc92061c0c30af5 0x33ca080c10101fa))) (q (q (w 0x1664609457b89c2 0x1e0e0e2878299e7 0x2e62619c5551865 0x33d64a28b99861e) (w 0x73267bc4dd09dd 0x9045314cf9861e 0x33ee301824e94c7 0x93c03581d10645)) (q (w 0x33ee67d867680d7 0x200a67ec47506e5 0x2b7267fc7fd014e 0x13d256ec6c519ea) (w 0xb4c4784cf58ace 0x1fda478c30b1212 0x8a40e64d018272 0x39c0e64d038446)))) (q (q (q (w 0x34160b3839c81cf 0xc0e18483030399 0x1a4a0f1c1e30d2d 0x255c3fe4d07928a) (w 0xaf40ad824e9a13 0x34362ce85d49a17 0x13ba687c23f184d 0xabc0e64d118aca)) (q (w 0x34562d0869c9a27 0x345e45089f3010d 0xc8a68cc1d9049d 0x13521dec69d077a) (w 0x1b940e644d58792 0x2ac419146e58606 0x34762d085d29a37 0x2322325c6d50c95))) (q (q (w 0x8ec64b48c98d86 0x34862d9851a9a3f 0x24c60e6896f1261 0x348e36983d509b1) (w 0x2a8a2dcc5b90bd1 0x16644ff4aa380a6 0x349e1c3833c9a4b 0x26ba4ebc55f13ad)) (q (w 0x1d6c3df4985930a 0x34ae2cb851a9a53 0x3182696c76b0fc1 0x34be27f84fd004a) (w 0x238a551c2271545 0x11dc1b948e38ada 0xca2233c4671a63 0x17043604d339a52))))) (q (q (q (q (w 0x34de19e89429a6b 0x297269cc47917b9 0x16ec63f4b039606 0x346e17a8d1a9a77) (w 0x2a8268ec2151a39 0x7840df4d3d868a 0x1cec03541e182c6 0x2e2c517406b8eb6)) (q (w 0x35064f7800a9a7f 0x350e22b844b11d5 0x302a34dc69b0aed 0xc241464d458f76) (w 0x35261e784d89a8f 0x352e31e86411089 0x2d9a5eec4ad17b9 0x1bd41914d4d8f32))) (q (q (w 0xba417689408deb 0x353e17b8b669283 0x236a6a8c5bb010d 0x34840e64d538b16) (w 0xc0c1468615048a 0xc7e18f85d68c2b 0x16fc1d683b1054d 0x1aec1d68a7e854f)) (q (w 0xb243e34d558cbe 0x93448787708f8f 0x25146a98a5c8ee3 0x262a52eca7f061e) (w 0x11428e498b94be 0x355e2de851a9aa7 0x20426acc5411019 0x33426adc8010a8e)))) (q (q (q (w 0x355a6aec9191166 0x7324bec1cd12fa 0xc1c0e64d578b0a 0xb7c2db8c3c9abf) (w 0x14ac67b42df85ae 0xc9446f899699ef 0x33e246fc2f10d52 0x2b8c0e64307860e)) (q (w 0x2dc267cc60d0cc6 0x170c4cc4d618a9a 0x27f64fe8b909333 0x8c26b1c4ab099d) (w 0x806041807b0402 0x12062c484810d1d 0x245a1bcc3790159 0x52c0404917870a))) (q (q (w 0x26666aa89989acb 0x1a3a6aac2a105c1 0xde46094917922e 0x359e0cb8d4686f3) (w 0x78e2c581e31329 0x32ca2c5c2350b51 0x16f44fb45a98f2e 0x26562cd8ca48f2f)) (q (w 0xfa2652c151049d 0xabc04dc09b087e 0x6b221fc24512b6 0x23541284d69809a) (w 0x1a26b5c23505e2 0x8fc37c40698042 0x343e1478d0e8df3 0x2ce256cc6c715b1)))))) (q (q (q (q (q (w 0x18e464a4b398a56 0x31d63698c74992b 0x2cc2645c6411915 0x186c4af4d6d8c5e) (w 0x30e32080c292bf 0x2fd25efc63b17bd 0x12e456d4bf58c42 0x310e3138c4295b7)) (q (w 0x3212633c61b18cd 0x14b451b4c858c7a 0xc6e292831a9adf 0x31aa3d7c6370f5d) (w 0x18fc6774c6b8a86 0x25de313897699df 0x342a246c6370919 0x188c67a4d0b8c56))) (q (q (w 0x24c6169893099eb 0x26ba60ac6271829 0x1b1416f49af8c46 0x61e31d818685bf) (w 0x23c2531c23f14c5 0x16ec15348f1851e 0x357631b8d5c854f 0x27f2668c63719a1)) (q (w 0x190462249fd8a4a 0x32162948c84988b 0x30fa551c1451545 0x2bf253fca7f19e2) (w 0x29726b8c373128a 0x181c4bd4a5d895a 0x16645b38af10fea 0x152429b887692f7)))) (q (q (q (w 0x1a5c3318d5690ef 0x201216bc2d70d26 0x18441464af18526 0xc0c50f86e49aaf) (w 0x236e54b88da943f 0x16b254bc5310351 0x102455045ad8f66 0x1fbc3a387a317be)) (q (w 0x28845ef44098fea 0x2d9c20284070a0e 0x13742cc85250812 0x4fc3fe440585e2) (w 0x3ee07d8328880f 0xc3e25d830f1a69 0x13842a785bb168d 0x198c0f381168813))) (q (q (w 0x23e40ba8697158a 0x324208bc2dd08f2 0x11e40f581191316 0x45e08b86d305ba) (w 0x2c2a0bac56909d9 0x356440041eb8d9e 0x340c2f2897c8f67 0x1ff468489068bcb)) (q (w 0x251454681cc91f3 0x25f61058d16920f 0x1dc24c5c0bf17bd 0x1dc60ab87df0c02) (w 0x3394126815d0f89 0xac0c54a8d8c56 0xaf40fa87250e2a 0x243419481f58566))))) (q (q (q (q (w 0x19843474ac5843e 0xe842b28bfd06e6 0xd8409a8cb309b2 0x1edc4ae81af158a) (w 0x11c43b887530e3a 0x14f420f880b0da2 0x7ac0ab8811043e 0x200c400880d100e)) (q (w 0x2b1620d85051026 0x1644648c41f1015 0x2b1656288130a9e 0x23ee05783e311f5) (w 0x267c681c0230801 0x23dc4584d178676 0x31b43fe48b18cbe 0x31b623d837291ef))) (q (q (w 0x46269ac2f51a29 0x1ea6acc059016a 0x4ae074812b193a 0x1c625580710265) (w 0xc02562c4231589 0x7fc0e64301838a 0x13840b4899e9ae7 0x25f64be80869aeb)) (q (w 0x4ae02c81470255 0x29fa6bbc381067d 0x29fe32f86c7095a 0x201421180331025) (w 0x108c4094033958a 0x16442ab8296958b 0x23da6bcc26d169e 0x324247bc2b1057e)))) (q (q (q (w 0xce0198ac51af2 0xdca5cec14b1739 0x5446224d79866a 0x2f244d54c4582ae) (w 0x31126bdc1eb0da2 0xb7c4814c45846a 0x1b7437d80aa9afb 0x2b146bd8c908dbb)) (q (w 0x106c4038033013e 0x1a3c12282768067 0x9166ab828d0d26 0x29c213bc0c9153d) (w 0x1bee3b88793013e 0x26f63c989bd0499 0x3092538c72f15c1 0x23546564a9f867e))) (q (q (w 0x11a41f083f891ab 0x35fe04f877095c3 0x36062c281df0bd1 0x360e0e381c90621) (w 0xdca6c2c58906e5 0xcb43c84d8788d2 0x1e46307856507fe 0x183c3038d1116a5)) (q (w 0x180423886fb195a 0x1e4434946fb82ae 0x27c37d82b11712 0x1bee30084710ee2) (w 0x9323b8c60f07f1 0x127c5cf47919762 0x18ac3ef86fa9763 0x34460bf898e8df7))))))) (q (q (q (q (q (q (w 0xdca25dc4bb1731 0x1dbc4568b998b06 0x11c45cb8a9e9b13 0x362e04580ba953f) (w 0x30926c6c60f153d 0x1a4c59f8d8f8c1e 0x97c05c8d919712 0x2d3c13682969b27)) (q (w 0x1cec47b824c9b2b 0x33dc54f879d0c1e 0x55c31585650b06 0xcb43cd8b3891ef) (w 0x183c54683f90e6e 0x2a365c48b530562 0x93c3738c370355 0x1e7403e873b1272))) (q (q (w 0x6c01082b1075e 0x1a4c2678cf7001a 0xf242b285e1167e 0x36244568b550c1e) (w 0x18ac2388649149e 0x6ae37d871d02ae 0x1b9e51c8939035d 0x1f267bc3c91ac5)) (q (w 0x133c0a6801b075e 0x33dc2f08b3f00d2 0x22b45aa83c90742 0xebe23880699b12) (w 0xeba2f0c4711b25 0x2ff46c643af9912 0x1642456c471122e 0x11c45f14b558ab2)))) (q (q (q (w 0x19845298ae097c7 0x1a4c27b8d8e94a7 0x309227bc4711712 0x11c46bc8d85180a) (w 0x13de27b859095c3 0x21dc41c852f106d 0x20e62548d3a906f 0x135a483cc89120d)) (q (w 0x12ec6af4bfd8952 0x14461144bb9756 0x308e05b87fc980b 0x1a4a644c2250399) (w 0x7e418047718ee2 0xc062cb8c8483f3 0x2aae5558b3b0231 0x3fe07f80fd0499))) (q (q (w 0x2cee16182170655 0x203a67bc5991929 0xe0427d4d3b8066 0x23405d4d5f870a) (w 0x1afc25687fe811b 0x3616069828c9ac7 0xb4262ac2bf18a9 0x29ec13441d783ae)) (q (w 0x66c6c242d18d2a 0x64c1478c4e94f7 0x361604286dc989f 0x36260b8833b0a01) (w 0x363e15f813f12d5 0x16a629585a91721 0x23dc0c0817b1519 0x6ac3d0809f131e))))) (q (q (q (q (w 0x200440685370df6 0x11c421186d31026 0x15842c888128357 0x203c64884230356) (w 0x2d3c6ca893c8357 0x108c64881ab107e 0x26ac1d785908357 0x30bc5628b4f0bc2)) (q (w 0x6ae64884710356 0xc8c34e82b11481 0x15942b58765198e 0x174c64a83bf0772) (w 0x1d6c3da87f11826 0x34f43d389190f4a 0x21ec440821f0b32 0x20ec4728879106e))) (q (q (w 0x1b4436986c710e2 0x108c64884710356 0x2eb41c482d08357 0x2a54200860f0c2e) (w 0xb4623f80b705ba 0x2d3c6bd85e10065 0x2b1464881ab0da2 0x1c94159824e8357)) (q (w 0x624654871502ba 0x9cc0648d0b0c56 0x1d1c39d89510186 0x87c2e940c9846a) (w 0xebe1ef8a308313 0x28922f0c7cd0c89 0xf7c20746fb8172 0xb9c24386a08e2b)))) (q (q (q (w 0x29423e6c28b186a 0x5e40be483b8b62 0x33b422686dc82fb 0x2682371c6e30ed2) (w 0x22cc3f3869d0b9a 0x9446b587310e76 0x18ec32a8627046a 0x12ac1d284d08ed3)) (q (w 0x20fe2a4811e874b 0x174a438c23f0511 0x34fa43cc5670a7a 0x60e31d82fb0306) (w 0x146c28c80490339 0xbee3638b2a833b 0x24c151810701d9 0x1dbc1ec4107824a))) (q (q (w 0x327a440c36f06e2 0xdbc1b883d90bbe 0x204c33084650d1e 0x11942698149099e) (w 0x49460e85ee91cb 0x134c0a4888111ca 0x2022092c465099e 0x23942118125123e)) (q (w 0x2396140851a824b 0x198460e81070d25 0x41e48f846509a6 0x272a47bc41b1012) (w 0x22042f7491f857e 0x110c16a81049103 0x108c1f08a4f107a 0x1a4c2f784650cc2)))))) (q (q (q (q (q (w 0x119426981250cc2 0x234221483d820e 0x17bc1f08a4f172e 0x22040a5883d0496) (w 0x119426984cf0cc2 0xa8c082408d820e 0x19841f08a4f0886 0x87c193410588ca)) (q (w 0x2fa4428883110b2 0x245c4298bc90aba 0x4d426786490bbe 0x1a4c158868f09a6) (w 0x414416884b10aa 0xdc4083808d0d26 0x49423284d30cc2 0x34a4659408d91ee))) (q (q (w 0x126024828c820b 0xf7c5ea80bb149d 0x186428784e2820f 0xcc45614125881e) (w 0xc9e1d485e88547 0x454089801d00cd 0x19e1cf8372803b 0x2eba287c3d106e5)) (q (w 0x127404645df8946 0x20b600280da8cc3 0x19e633c85f10cf9 0x19f62dd834b0a31) (w 0x364418c0d10015 0x212e35b85c4907b 0x1462440c4a519ad 0x329247bc4e10a9e)))) (q (q (q (w 0x2d442084a418596 0x2eda528c60f0ca6 0x1b545854a8d8c2e 0xbc432a8c989657) (w 0x1dd44e3864496a3 0x2e924e3c61d1222 0x19bc33a86010bee 0x271e4e387e10c3a)) (q (w 0x34f25d2c6d51895 0x2bcc3a84bad8636 0x324615f802c95e7 0x13fa64cc2bf1219) (w 0xb040164ca58a9e 0x14437881ae9953 0x195c47146f1843a 0xb0419146598cb2))) (q (q (w 0x33b610f8cae99af 0x3582685c4871661 0xf446044d3d8afa 0x18bc460869c9813) (w 0xd6a69fc61b0caa 0x1e0424d4d6b86fe 0x35ee2528c7e8f03 0x13ac20084450cf1)) (q (w 0x168c3c044eb865a 0x28c05480029b2b 0xd5420b4003846a 0x1af435f860f0b6a) (w 0x36661cf83549b2f 0x19ea08fcd33023d 0x111c5914d338b32 0x146c5e189f29647))))) (q (q (q (q (w 0x134a6cdc54f13b6 0x19945f44d9d8706 0x13640858d909b3f 0x11c44d588ad0176) (w 0x368623184d29b23 0x12744424da3893a 0x159c4e3488586e2 0x159c19889c69b4b)) (q (w 0xbc43c68bfe938f 0x287a3c6c61b0caa 0x166469f4a1f81ae 0xb0458f452d8a5a) (w 0xd5c2764da7846a 0x2d965b288ea9b53 0x147428c82090b89 0x36b6252840e9b57))) (q (q (w 0x158a6d7c23f0c31 0x36c629085190326 0x2f426d9c4a317a1 0x4e452c4db5893a) (w 0x199c2f285189b6f 0x16bc2aa860d0cca 0xdca2f2c6cd173e 0x13841a586190882)) (q (w 0x30e41f182ac9b73 0xa3c0c881ba9b77 0x36fe363808c9b7b 0x370666a859f1ad9) (w 0x1cbc47182cf0ce9 0x37163658bdc9b87 0x371e3a988990cf1 0x372633c83371509)))) (q (q (q (w 0x13e65db84f907f9 0x32b267dc89919f5 0x26963ef8899134a 0x33ea463c141118d) (w 0x4e41954cfb8fbe 0x2f8c4d54dcb843a 0x113422d88ea9357 0x20ea15dc2bb059e)) (q (w 0x5fc4cd42cf8696 0x266e0138d029077 0x1564681c57f09f5 0x2a5e10f8a969b9b) (w 0x25aa6e7c4b11839 0x47a6e8c6270582 0x335a08fc21f0a92 0x8c1fe4dd3843e))) (q (q (w 0x35e2011c3df004e 0x2cbc2098431074e 0xeb42074dd587be 0xeb420a4dd78a32) (w 0x354c5924dd98752 0x279e1a589e69aa7 0x11bc6edc46306e5 0x20a6efc99b1bbb)) (q (w 0x94a094c07d0252 0x11bc6a4425389ba 0x22c049810e9a93 0x3ce21b80f29bc3) (w 0x46221bca870c89 0xcaa171c11105c6 0x94a543c2c7027a 0x2d8c6c8425382ae)))))))) (q (q (q (q (q (q (q (w 0x1b44324855f0aae 0x2d8e5ea8299052e 0x1f414681b500ad 0x77c4ec800900ea) (w 0xb8408381cb029a 0x9d449586630216 0x293c238868f0d2e 0xe041b68bd5167e)) (q (w 0x104c5d18a9f0716 0xf7c5b18411094e 0x6d624e8c1c820f 0xb861e486d5099d) (w 0x35e2495c4e11949 0x11ac1fd4b3f8962 0xf8c05883fa88d7 0x13845a288f696c7))) (q (q (w 0x2f041cd869c91ef 0x28401888b30dc6 0x2c7c22d87510022 0x2bfc1928dd112da) (w 0x18ec32a82350d52 0x2d16163862705e2 0x2b025dec1391779 0x144450c4ac18d9a)) (q (w 0x129435e86b904fe 0x2d2c13f86be8a23 0x183c5f98a311b5a 0xc6425286cb0a22) (w 0x286613f84108a23 0x120e1b683710905 0x32ba518c3351799 0x22d43d74bcd85e2)))) (q (q (q (w 0x206c4a38bc0994b 0x251e1b88d9e9037 0x18e1b7847700c5 0x2a0a6cfc20d00e9) (w 0x2a1a5c5c6371716 0xbdc28a4dc79b8e 0xadc1628d428a2b 0x87c4918b510b3e)) (q (w 0x378e29e863b05e2 0x1c6c20a88971659 0x2cb63cf81ad0682 0x4126f2c31b1541) (w 0x1de414641058aca 0x142428381770682 0x18ec54e8b8a8ef3 0x2a0c3d3874702fe))) (q (q (w 0xbc40bf897a953b 0x36a4bdc5310c6e 0x33c00540db896e 0x379e59780d51717) (w 0x2be26f4c0050175 0x87c4e84deb9b16 0x1d1c3d184f09bdb 0x36440578d8a89e3)) (q (w 0x1b445ea81071356 0xbdc4964107969e 0x2fcc5a58dac9b23 0x26c25a5c4a50c1e) (w 0x7445c84dad81ae 0x35be30e856b1ade 0x24643ba8da9117d 0x22fe26e87db0fc2))))) (q (q (q (q (w 0x2dba6d4c351171d 0x8ec0be4a139426 0x1fd427887ee8477 0x4c2278c63b0d3a) (w 0x8642eb413181d2 0x27cc0ce42198a92 0x104421d86189bdf 0x1862047c08b011e)) (q (w 0xff421a8dd5012a 0x13841ef808f07f6 0x35e42bf857a811f 0x23e003808e812b) (w 0x10ee5a18c0f06a9 0x367a6eac5e112bd 0x227c44a43b18762 0x37c61d1839f1b3f))) (q (q (w 0x332a583c2f1160d 0x332e2cc89191166 0x186c31785e1148d 0x23064608b669be7) (w 0x37d634a85db0d25 0x30a217dc4a505f5 0x12d455a4c2986da 0x15341674ab58b6a)) (q (w 0x5160a28a1e859f 0x1d2e21780890e95 0x287e12380d10511 0x2a3cfc21d0f3d) (w 0x37de5e989b10116 0x37a26fccc29067d 0x28d46684de98012 0x186c6534a3596ce)))) (q (q (q (w 0x334619d8ac8994f 0x24a2599c6c51665 0x197c35e8c3f0416 0x2e5c6fb88f49bf7) (w 0x52c2684dfd87be 0x38063628dfa9bff 0x19be30088990cdd 0x302a701c20b0b89)) (q (w 0xe2c19e4e058a76 0x1e64550438b8042 0xdfc3b24e079a9e 0x19d433b8495198e) (w 0x1f9c64a8b310d3a 0x18e4398873b1166 0x77c6b94c958caa 0x35ce0dd81df8542))) (q (q (w 0x6b42e981771a55 0x2c8e3118b229a57 0x185c1a08ccd159d 0x333606b8411082a) (w 0xd9e230836708bd 0x8fc13282810dd5 0x27dc105828c88bf 0x319428e4461832e)) (q (w 0x1bae1f3800909c2 0x8fc150827d04c9 0x13fc63084fc84fb 0x138421f888904ba) (w 0xf9c1f1860f000e 0x1bac28d4097812e 0x1384048809704fa 0x9f60688352812f)))))) (q (q (q (q (q (w 0x147428d828d0752 0x25c30c82a90012 0x34ba21fc4e1047e 0x2c4045888904c2) (w 0xa94154843f08be 0x138404b8619055a 0x2c46974097847e 0x5b427e81e904d2)) (q (w 0x8fc2708197039a 0x1604701443f812e 0x73413086b309fa 0x118414682890c32) (w 0x25c11f808b0122 0x10fc28d851d0752 0x7a4134409189c2 0x21820f4c16d09fa))) (q (q (w 0x109c42a88690832 0x73413e84608833 0x146c1d4809103d2 0x2404b843f0a3a) (w 0x2892048c23f09c2 0x28ea04bc1711a5e 0xdc413481cd07d2 0x13f41a98d2f0b02)) (q (w 0x13ea13ec00502e2 0x15f467c8df51a4e 0xd3c23085c5128a 0x66c28e851b008e) (w 0x2c2708c59047e 0xd4c28e44278122 0x25140cb89f70b7e 0x140b88d2f04d2)))) (q (q (q (w 0x109e11f84e1084e 0x9a42c982d50399 0x13f4697833903d2 0x2c0b8827d09fe) (w 0x146c28c89f70336 0x9f6048823f09c2 0x242404d89451a25 0x109c643865f0b7a)) (q (w 0x9f411f84e118b2 0x250c62b84fc8137 0x18641f4836f0b26 0x24411f84e112de) (w 0x109e13e85af0136 0x13840b68d2f03d1 0x1774267443f847e 0xdbc19e84fb0bb6))) (q (q (w 0x18641f484390866 0xa4414684190552 0x14744f7804713e6 0x24411f84e10336) (w 0x734048800b04fa 0x133a213c43f084e 0x18641b984390866 0xa942d885db0bba)) (q (w 0xce413484190b26 0x13fc27e8d2f0522 0x7342138171012e 0x26c13e823f09c2) (w 0x32f428e4097887e 0x25c0cb85bf08c2 0x25e13e823f09c2 0xf846bc8d0306e5))))) (q (q (q (q (w 0x11c14682a90c32 0x73411f851706a6 0x25c2708ae316da 0x267c005409b8b62) (w 0xa960b8800a84fb 0x10660cd827d84fa 0x1384048809b0a3a 0x106428d409b812e)) (q (w 0x106604b809109c2 0x5b40f483f709fd 0x27cc35989090c32 0x14740238461051a) (w 0x8fc270827d0336 0x26c20c80970122 0x24413e40978832 0xd44673409b89c2))) (q (q (w 0xb542d885928833 0xce413484fd06e6 0x13840058025159a 0x9415284fe804b) (w 0x65c21f81cd0e7a 0x24411f851d0a32 0x138404b84190136 0x34843428592804b)) (q (w 0xf940e68619032e 0xce413483730e7a 0x5c427f84fd1a5e 0x24411f843f0016) (w 0xd2c27084190136 0x19aa012c097004a 0xaa42c685891212 0xf944b1409186de)))) (q (q (q (w 0x26e2148812812f 0x26a152c3d11ac9 0x19ca154c0250a9e 0xb5640a8d0908b2) (w 0x2182154c2a9100d 0x12840964427958a 0x334005412d81d2 0xc0c14680470873)) (q (w 0x10fe11f817102da 0x2024012854f1589 0x10d41c6837288bf 0x3c221accd11b12) (w 0xffc280847d087e 0x36e422083350122 0x34461c8dbb051a 0x2c8430c84350016))) (q (q (w 0x117c1a8834b07be 0x8fc27085130552 0x3c64f58091804a 0x9a4341838d1819) (w 0xffe66881711b12 0xa341d686b11c05 0x3640cd84170a42 0xffe05c83fe886b)) (q (w 0x10d41ff80f10015 0x8fc27083df0c32 0x24604880250a9a 0x204c078c4231011) (w 0x942a7809107ff 0x24633389de804b 0x10d633583710b89 0x204221fc47b0d29))))))) (q (q (q (q (q (q (w 0x2a120c4c8010312 0x2724522445f8562 0x201a230c23f1322 0x9415445018852) (w 0xaa620d8808804b 0x28e40d64513900e 0x226449a45179272 0x17766bc84fa8b7f)) (q (w 0x2a341fc847d1bd1 0xd3c5d346838c2e 0x1b2c62546858336 0x1ace17b87fe8d63) (w 0x7cc2e7837f1189 0x291c4d0839b085a 0x298434e83230c8a 0x22cc3a987cb0fce))) (q (q (w 0x18bc39887df0e76 0x173e16086550c36 0x17341cd842d1189 0xc8c530869d03e6) (w 0x22cc3ea875b0c5e 0x19544d0837f0f92 0x226430d82c1148e 0x87454345cd8f96)) (q (w 0x21a636a8bc88dd7 0x19d41de837f1151 0x1954317861b1be6 0x1d6c32a8677085a) (w 0x22cc3e588990faa 0x186c31786450f92 0xef669f8cc10736 0x2e6a454c54f11ed)))) (q (q (q (w 0x2efc36048f78296 0x19d24b1c6530bfe 0x2726162832303aa 0x291a4efc13714b1) (w 0xbc41638323066e 0x27be2a88d7493d7 0x36b2425c20b1095 0x127c6df49f7894e)) (q (w 0x1c60a480709477 0x2f8a546c4791739 0x1b4427b4ae38da2 0x2e6e3138cb889ef) (w 0x26aa1f2c3e51b69 0x12d46f849ab8da2 0x2e9e3128c82973b 0x294a13bc64104ed))) (q (q (w 0x18a41514a5388d2 0x29063138a408547 0x375a031c00700c5 0x12d46cf4bbf8696) (w 0x246306809097c7 0x271a606c4e11b35 0x189c67d49c78a72 0x94e29582529873)) (q (w 0x269262bc6371995 0x14a445f49a58c46 0x31861638dc6917f 0x2aaa202c63d0809) (w 0x18bc3c64aab816e 0x32632080c88f1b 0x319667f81470ffd 0x2ec636686651761))))) (q (q (q (q (w 0x146a52bc90914ad 0x320e306896f03fa 0x257a074c0e906e5 0x186c4718dc308ba) (w 0x1cac3bd836b0caa 0x1dee0e38a228e57 0x257e32b842d0ced 0x26ba1c8c5870721)) (q (w 0x11cc6e249af8caa 0x321e17884f09447 0x2e2265cc4a517a1 0x2bc5fc4b898da6) (w 0x2fe62ac8bca815f 0x28062538d9d1401 0x2c7265ecde3135d 0x143c26c4b1d87aa))) (q (q (w 0x52c503850f8bbe 0x332e0fd833e940f 0x183c1b68bf31835 0x339e158890299a3) (w 0x368267cc6350c89 0x2e7426b4cfb8942 0x1af45a586be9a07 0x134c1c184d69697)) (q (w 0x349e11a896c9a27 0x2c1a38bc5430e2d 0x1822697c51b0b2e 0x166454e46058c0a) (w 0x27b636589ec8c13 0x28da54ec3531b55 0xcec4e04a378a62 0x8fc1478a649acb)))) (q (q (q (w 0x1d1c3ad81a294cb 0xdb40028d368347 0x2c962708dab164a 0x284a6bac21d15d1) (w 0xc4a509c6c90b5e 0xac44894d8982aa 0x2a1e1108a869b37 0x36762ce817b0a11)) (q (w 0x2cf26cfcbc71509 0x1c262b383bf0e12 0x3222514ca291499 0x51c5024c898456) (w 0x189422c89ea940b 0x2d663238b589b43 0x305a6d6c559161d 0x25bc4ad4db585e2))) (q (q (w 0x165c41f495b839a 0x1fe02f807e907f 0x3e0078013086d 0x9ba009c56f0431) (w 0x5fc29a8abb15ee 0x8663ea874705e2 0x19d221bc4731bfd 0xc7e1df856d063e)) (q (w 0x2752021c3ab0085 0x12a426a43ab8952 0xdf61bd837c89ab 0x14d61f28db306e5) (w 0x2aee270854d16d9 0x300e2378c0307f1 0x105a6d9c6650d79 0x9f41a881991aa6)))))) (q (q (q (q (q (w 0x336a6dcc4e107be 0x1b4c4904cdb8b5e 0x30406286dc9243 0x25b4062cb1f0022) (w 0x36ee17782351ba2 0x2ac06182ed0e51 0x57c38987110dfa 0xf8c57c40ab8022)) (q (w 0x1cec0d1894a8187 0x68e58c800a82bf 0x200a37ecd25139d 0x8f411d42e585ca) (w 0x1c4605a88a68477 0x3072383c14f0e0d 0x17846534713895e 0x1ca61c685948bc3))) (q (q (w 0x1362453c41d1011 0xa2a4e7c4d70862 0x165260ec03b0072 0x2c044014595838e) (w 0x329c0ec824c9603 0x266c00541d98596 0x11444fa4b6396c6 0x13f419a859293eb)) (q (w 0x34962a784e11256 0x1ef2578caf10f79 0x2bc65788dbf852e 0x24ac130825d0231) (w 0xe3c2c9838d0712 0x1ef449b8af084bb 0x379c2fe8d0a871f 0x122c39d8809049e)))) (q (q (q (w 0x30e452387ed0fce 0x32a43ff82c10c4e 0x202464a824c8917 0x2b341fd8419013e) (w 0x1ff42ee87a907c2 0x11142278455100e 0x205c65487ff0916 0x9440182c10c4e)) (q (w 0x138427e8027029e 0x176c27d8af5039e 0x16c440a8ca11792 0x2dbc2cb802518d2) (w 0x2dd2245c54f09c2 0x345c4a4833b071a 0x2c1c6c54f09c2 0x24fc2edc4e10fba))) (q (q (w 0x1b642708b6f0d4e 0x153c24584bf1792 0x1ea620f88088917 0x153c270848b0832) (w 0x164e2c98af48917 0x376249bc79712b5 0x345c00549498502 0x2bd433f86890fba)) (q (w 0xf7c5df85c5038e 0x9465086490832 0x202233fc4e10a9e 0x1a26012848b0066) (w 0x24fc34488cd0cfd 0x122c2a784e116de 0xe3c24581eb071e 0x91c1f38b928917))))) (q (q (q (q (w 0x153c2708419159a 0x1a2614084128cff 0x5cc1b680051539 0x2dd4495894303ce) (w 0x1b9a54ec54f09c2 0x1f9c09a87230402 0x19542a4867512e6 0x106440b8959043e)) (q (w 0x13844a1838503ca 0x6440a88110c4e 0x24ac0a781e702e6 0x153c4018b750aca) (w 0x19820f2c801004a 0xdcc40583858da2 0x2b361a58b750b12 0x26ec30b840d0519))) (q (q (w 0x1a643cb895b1212 0x153c2708acd03ca 0x7965ba892b03ce 0x1ef435582810829) (w 0x153c28c851d1792 0x25243de46ab89c2 0x147428c86ab1b56 0x7962a784e103ca)) (q (w 0x25c4f981c70b25 0xd2c2068373191a 0x1ef413d828113b6 0x942a784e11792) (w 0x20f419c87bd11ca 0x9ee0f2854f09c2 0x103604b81b50db1 0x202a28ec33906e5)))) (q (q (q (w 0x2bd40e4866b0da2 0xcf41f383890c32 0x10346bc851d0016 0x10645e487bd04f2) (w 0x146c13d81e5004a 0x153c28c834b168e 0x1a9c4f9440d89c2 0x2bd433f81c71502)) (q (w 0x942a784e109fa 0x71c4f944199792 0x1b445e185931b56 0x376420c83891016) (w 0x79413d840d1792 0x122c012854f09c2 0x1c69b41e5871e 0x9ee2ed861907d2))) (q (q (w 0x10d45bd827906e2 0x7244f98c0d0b8a 0x13843688593038e 0x2f24012854f0f7a) (w 0x216c01986d8881b 0x10361c4840c8833 0x2dec1b685db1a6d 0x7244f985c5086a)) (q (w 0x13f457a8027038e 0x138420c86d1081a 0x270c012854f1792 0x24dc54e440d9792) (w 0x250c1c6836f07d2 0x5cc003854f09c2 0x24ac0128b7503ce 0xcc368885a83cf)))))))))) (q (q (q (q (q (q (w 0x28e46db87fe87d3 0x9ea20cc8010fee 0xdc42c981c90cd6 0x66c13c835306da) (w 0x103428d8519168e 0x2f243de83e903ce 0x79e012854f09c2 0x79a13cc49f1b65)) (q (w 0x7961c7848b03ca 0x79e33484331725 0x79413dcb2b1015 0x7961c78ca10916) (w 0xd4e2dd834b17c5 0xa5a1c7c3d109b1 0x2e5440143e98496 0x10ce6488802881b))) (q (q (w 0xd1a21ac0d51631 0x132c26688b90402 0x2dac52f899b088a 0x159c4c189910f9e) (w 0x312c11f82910c46 0x1ffa245c6b1102e 0x34c3fe880913be 0x2c8405b88e71436)) (q (w 0x205c291823f0916 0x87c35882910c9e 0x201407181e51002 0x13365ca88008917) (w 0x122e071848b1006 0x205a266c0e30999 0x9940a782b113ca 0x1ac411f88071306)))) (q (q (q (w 0x17cc27645199006 0x34243f084590eea 0x195447382d512b2 0x19b440b88090662) (w 0xb5604f86230ace 0xb5228ec2c50e5d 0x193c29185190836 0x1334401893d0d62)) (q (w 0x122c40380e303ca 0xb560f2880d100a 0x143a245c4a71a71 0x243c27a44cd8296) (w 0x1b9c38e86010f26 0x55c1988479099a 0x1ff41c289870c56 0x144c400880d100e))) (q (q (w 0x1b4407181e51006 0x2d3a27ac2d5102a 0x201427a850f8522 0xdca27ac2d5102a) (w 0x1ffc3fb8a010bbe 0x243409a8137027a 0x2004406880719fe 0xe1415f880301ea)) (q (w 0x13d428788030a26 0x1b4440280e303ca 0x41a27ac2d5102a 0x1b4462585910a22) (w 0x205427a81ab1012 0x38c40281e505aa 0x55c3ef89bc85ab 0x13d422289a489eb))))) (q (q (q (q (w 0xb5616a88108a1f 0x68a288c30b1415 0x23ec5cb81a3907a 0x91c3bb451988fe) (w 0x20522c9c83d0346 0x20344048b950066 0xa44401881103ca 0x107c41945db900a)) (q (w 0x6ba2edc0e30bb6 0x2a14194895d03ea 0x14f40ab87530e3a 0x31dc40341f5843e) (w 0x28405185df8ffa 0x2a42ef40a3813e 0x201a054c09f014a 0x27c19689c107e6))) (q (q (w 0x1ff463b893e87e7 0x20345ca8815057e 0x7d41f987930bbf 0xa4440185db0a0a) (w 0x20440f2880d0a7a 0x27c07188051002 0x28c21286dc83eb 0x20345ca88150152)) (q (w 0x38c400881103ca 0x4fc14888030bb6 0x201a051c80503ea 0x203419689c10662) (w 0x257401581ae8153 0x55c2ef87930e3a 0x28c10f880d0a7a 0x20440f2809f0152)))) (q (q (q (w 0x200c2ed80e31002 0x1ff2015c8050522 0x1462051c4071932 0x28c49f80a987be) (w 0x20345ca88150056 0x204407181e51002 0x176c40282911006 0x28e07188008057)) (q (w 0x68c005819b1239 0xa2c2188c2a83eb 0x2ecc2c9825b172e 0x193432789b10826) (w 0xb54402893f07be 0x260a1f9c02b0236 0x8c20684319642 0x10364068425100e))) (q (q (w 0x10c43fe8433102d 0x24fc01180a9183e 0x36441e840d102a 0x204440281e507e6) (w 0x24fa054c0a30056 0x35c2308a1b1642 0x31b21f9c23f0ffe 0x201c1ef8b971766)) (q (w 0x28c5ca8815084a 0x79440683f31006 0x35c6e788110056 0x28e05487ff100a) (w 0x28c0fa83e70b25 0x2a43ff80d70c9e 0xae3d4802b100a 0x188c3008899191d)))))) (q (q (q (q (q (w 0x3cc08740a38ace 0xb54015880a8153 0x4a400b80568057 0x200a02bc06107a6) (w 0xcc41b14061989a 0x2592094c80d0a86 0x9343cd87390c0a 0x55c16680a704aa)) (q (w 0x2cac01540a788b2 0x34c426c41f59016 0xb4c08c4255939e 0x6fe02a81be85ab) (w 0x1a221e9c5950bcd 0x96e40281f504b6 0x2e5a1f9cb0b0055 0xd2c28f440d91fe))) (q (q (w 0x10940fa44318b62 0x1fdc11580568867 0x231c4d88373124e 0x1d4c06b8dcf0c2a) (w 0x10c4654850f0ffe 0xf7c4ac825b127a 0x201c2a18da90c9e 0x154c0f2880d1002)) (q (w 0x10cc015880503ea 0x1b3c40a80e31012 0x7d420f802b07e6 0xac1f986c9102e) (w 0x15e10f88788057 0x38e23189e7124d 0x188c30088991309 0x11bc1b941e58ace)))) (q (q (q (w 0x96e2068af883eb 0x20421f9c2c117d5 0x3240554433961a 0x1d1c10d831d042a) (w 0xc942628a468157 0x1fd43f6875b1132 0x10cc40b82f1136e 0x200c16086270056)) (q (w 0x23f405740c9852a 0x10346f3800b0962 0x5dc3fe84350862 0xb439a89690ffe) (w 0x2c3440b865505e2 0xb04064880907be 0x201c2ab802b0c4e 0x3262e482951006))) (q (q (w 0x32606481eb1029 0x31dc47d80b50015 0x4405086e0863b 0x311a219cd8f12da) (w 0x22cc4d88433090e 0x2c7c3a880bf0062 0x1ff42038c170d52 0xb43ff8435063a)) (q (w 0x18ec40483df046a 0x2a42219c02b05e2 0x1ffc13985970e82 0xd4421a80bf0a3e) (w 0x1ff418e8b1917b2 0x18ec1788433057e 0x20241ef88cd102e 0x200c11a88070066))))) (q (q (q (w 0x24d447a43518056 0x17dc3a9809f1132 0x4ec6dd832512da 0x14661608627046a) (w 0x146228fc4b91bcd 0x103428f87ff05de 0xf7c5dc802b0ffa 0x2fc3894519900e)) (q (w 0x17dc04f857915ae 0x8d4177896912da 0xf7c1608627097e 0x6fa2bcc13f01ea) (w 0x2a1c19587f7041e 0x159c60a87e70eb6 0x27bc01189bb101a 0x1ffc25c851f081e))) (q (w 0x146422a813f0af2 0xf7c32486d90d32 0x12fc403802b1012 0x20441a888150582) (w 0xa5440185570192 0xc9883e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509978373950099690528759772688326662),(7,299617157098853695484477120517),(9,13577366650331427348521),(10,7674638256168252850309),(14,544755279439118145865691381904),(17,118211795525765),(18,127008962437301),(21,16711999542),(22,572010483016966175),(23,108203214755541699262726151),(25,139103724535895),(33,15436669071),(36,7342659925882862485639),(43,13577366650333441073193),(48,136904768413748),(49,68009641239055924328562821),(51,119860794851527),(52,348491185451045348006409484063862376595604),(53,71946818278979343635815823866727645190),(56,8301967182756440096913),(63,62871706577752443885592718),(67,1071983720276615337),(70,1153060607929073883),(71,8523427206779434082451),(72,9408970008105223291046),(74,72846304058987637320040653),(75,1139534965237276850),(76,100067639189659),(77,2031701),(78,968373436358566035),(81,126035128889807458127020068),(83,309520072396739039215455903773),(84,4482878044082744748514611005898892),(85,39553148191220939966150367737778261005002128719893),(86,37480722248671019093557292),(87,120960574529683),(94,116558702747783),(97,1026937822962147460),(98,160627235338296661227070977358947600793621),(100,9187518981937447051348),(109,67405547475812460155519110),(112,23576857594774246954082331),(113,69823768112991733582282900),(115,783720903834050715),(116,927853684095951003),(120,1753209),(121,995397782834733202),(124,17531416839961858464342022),(125,1441185968840482837),(127,11363613213309903577117),(128,1441203012210237461),(130,11843877110562605891625),(131,5152358512251890425212172022489268),(132,62870636581021727692275848),(139,626466576951970530033482834068),(143,4169459609947844452384),(144,139103053660317),(145,8377402724799867251619418779992086),(146,75566460935595447331471538),(148,99140329306547157371002888),(149,557121078272726585324201902213),(150,68010157743385838343037070),(152,67103463518288104782012558),(162,67103315912816914783772817),(175,1072091741612741830889848610857),(186,484581366593525060521805575663116125421614),(190,17531453724441157293981700),(193,314473646274736963223181254703),(195,4686022490505305563183),(196,13577884594527158501480),(204,628946084066479763374172848263),(206,71939646596776408078729384),(209,8523364151434700537988),(213,1139536064345866327),(217,833265998501306502),(218,123709756727446),(226,220455974060076),(229,103915929854108),(233,27203708975711765798461486),(235,484582695882368074248633360126632775761948),(236,940927521831035346569444827156),(239,12819341489),(240,70126147164342885991891080),(241,77380587552798587014054061),(242,126035128889807458127282244),(243,8523427207879213932722),(244,70126147164347284642439316),(245,139104932995303),(247,13577312602188096593959),(248,14094708658021262041135),(250,1013431426824708302),(252,38085258778803848509489182),(253,1153060606586691772),(256,594274089346039146732810502280),(268,933473892936837314568285249577),(285,2029371555881054167044),(290,5192923322692636696759908521181334),(292,1121499673590669476),(294,1387141674136010772),(297,31133566403653505653219348),(298,9445746390018483814557),(299,14130714927699797540944),(301,8412674679794732081300),(302,343046002946039934956563432079658300211357),(305,846777897163571333),(311,1396149973036613654),(314,1153060608667254963),(315,11437373169107428777991),(316,1153061707440677054),(317,136905372786784),(318,70126147164364877029589126),(333,136351858475049),(335,130870721258093759498174490),(337,13134568226422474448981),(338,68009641311112967805321352),(339,72241841050081336164081814),(340,1753173),(341,11363739315200122454036),(342,124258908332187),(349,4612104896077780860957),(356,11363433064927097757716),(359,1085494519158989007),(360,9335133490566223274141),(361,103915996954781),(362,66497598583873594096517260),(363,9445872508950931685533),(367,9408979020801432281245),(368,9187564039927511089359),(369,623988277361513036796581281932),(370,9408969982263881269300),(381,77078356133924276428005582),(384,1612420065151197271),(385,105015642783903),(387,140200551743647),(391,1148555357825917087),(393,224851335888900),(394,139650796011678),(396,140204444491960),(397,13245334270803194994789),(398,1139528917520195718),(399,7708226811039982191973114246176801),(403,77380144848943670346965168),(411,3121473),(419,16107307089),(422,999917328669073543),(425,1153061707843297487),(429,29017651170518961356374044),(431,933445177517486532621052477519),(435,12839492374438441811996),(437,224306412503116),(443,933444573054567718107344601165),(444,500916249433740749382464930390936947884073),(446,14020088513050675093573),(450,1139547610023682263),(453,14228693133),(454,76171514195261264894795909),(455,9445746396615486472337),(456,72845898136035275568423052),(462,846777347407683748),(464,1153045214430617760),(466,68010194853064910488985750),(469,9445881516150522241184),(471,1148541614467752086),(472,131402243891334),(478,314474553374966073163514363964),(489,5111763979158803083382923770331311),(491,1080987069898653895),(494,14757823148216879308818),(498,123709756727431),(500,101717040758837),(505,1387177408398270484),(511,2031830),(514,38387564200851427450871861),(515,10469777441),(516,1148554809681158351),(518,959382183176544389),(524,72541747994534431377301591),(531,16644751480),(536,8892375605649576943782),(537,5132066193686761704366274209349685),(538,1040449725516734599),(539,8302034749398522765457),(540,824246153117745284),(541,9408875427566655824078),(543,9335178530960543686844),(559,1441255792191021088),(560,828762948898046100),(563,123709890871453),(565,986405430476644500),(576,9445872513899338244253),(577,1135030266232430748),(580,1783495277937418316),(581,9445872500154502996125),(582,14093884496543895789647),(605,9445881516149313994911),(614,77379554481081215698051217),(618,77380661380305079072579744),(623,224307217989731),(627,8376944686985294753913264056713253),(629,940898810617582739228304310309),(632,314473646274736963220564008998),(633,107602810183476545084489764),(634,1032508491542867359161358131241),(635,9335174023513430991036),(636,1049455825259896980),(640,1736825),(645,9408965508355497320620),(647,1032506372676056076587421311017),(648,9408879910273146044591),(649,1753300),(650,38388006981251042021474335),(651,10921553434718440333350),(654,1842040971165384750),(655,1148544913002193028),(662,4686036011203685048382),(666,1013428127752880263),(692,34156176249234388490338350),(701,1085497268072390852),(709,1387155418165714973),(712,139104932921569),(724,287236245253572983264370827300),(725,38085295888475773427105836),(726,38085258954455229361668140),(732,77380144848943670346776751),(735,15385579921719079895100),(742,113945944534690002662572085),(743,93394205601241306692567093),(750,71335183677961896652873934),(752,314474553374993101358751350844),(753,9445818464106941382829),(754,9408924972110761935017),(759,14363033721),(762,38388006873147058443042848),(765,1720444882952806462),(768,3416421),(772,38387564200851425773150249),(773,130568490055422470280331314),(778,596757225156310956348273844374),(805,1121528813467394217),(812,4612240023311276949550),(814,14093884494344268242975),(816,1153060607929049303),(823,126035128867289459990233148),(824,5111763974927156791759565879345288),(828,1711436585126035516),(829,572017632325533727),(830,9408884439714182652111),(832,1396185707164614694),(833,7859236321088100524167),(834,9408879933364500881543),(845,33853944789819433645621292),(848,1720444884026638398),(849,4685968442362444513312),(856,1148554809278128309),(857,10604240959),(879,3481897),(881,309513120224685469469543284740),(882,549700692219197856098387468438),(883,10921553434718440333348),(884,222652312633348),(885,1441220602986995729),(886,6789226077373397647508),(887,126035128903311657187844116),(888,31434358976484018573541393),(889,3514653),(890,34156139369251541321482288),(891,15237542063728671211558),(892,959367338091946117),(893,8449568153646822473861),(894,7748766872050815147554488925798470),(895,1693419988264484965),(896,3252503),(897,1441205211233591313),(898,117661570228361),(899,11363937525265336819765),(900,37783101295547713229266992),(901,3547421),(902,1148550411634647206),(904,117108525670534),(906,122060220833990),(907,10920927384338698674184),(911,3449129),(912,1396163716931960863),(913,3547433),(914,216057927548972),(915,124826092160020613624643610),(916,1135037413527888044),(917,4237314471934856119136044651306018708541358126),(918,222105241501740),(919,224854020571180),(921,1031445275242373253),(922,4686035998005652791334),(925,3547445),(926,1017933926738911410),(928,3137847),(931,3547447),(932,8523395679382683246727),(933,28715161434176124608938005),(934,1026918033095172228),(935,11843278096073809510408),(940,4686036006804967055413),(941,3547457),(942,218259904036963),(944,3449161),(945,3514697),(946,222657145061452),(947,3318109),(948,314474553079592963810383011860),(949,127243944051482240049889330),(950,38388006967746293205008422),(951,1153060609002791125),(952,9445872497405590012092),(953,3416405),(954,3449189),(956,59487313999912299240833095701996822626),(957,138551150108828),(958,7707882690308159222093468123693116),(960,29017724957496355706208286),(961,192968183365676),(962,309521584181342487387371208733),(963,13023973324872827199510),(964,309521886338902304169849667620),(965,3514721),(966,7748821399743546596138310986858551),(967,107599010140684363347304516),(968,1607818055877165076),(969,126034354072493372836585513),(972,3137895),(973,3481957),(975,31133566412661803815411720),(977,3449191),(978,3481959),(980,1753185),(983,14093884498193834369086),(984,38387859407305048609521695),(985,125355600846953),(989,3481969),(990,136904701681848),(992,124826092412252981700476978),(993,138548934582325),(994,6247269378149671555080554283057156),(995,6247269378149671555078905619709958),(998,945851176566060885467527635054),(999,68915560935102388437680265),(1003,4612194980714644938793),(1004,1396163716932059167),(1006,1126024165952250003),(1007,3416373),(1012,10603995169),(1013,14020088513050473963580),(1017,14130642861308592652320),(1037,445705566935737877955129081911),(1046,819742003734659205),(1048,968374535333134468),(1050,519972560685230351204675234091710829395999),(1051,131956831748201),(1052,1148557008704381135),(1053,93696104915636158239940630),(1054,118209782145156),(1055,13577880060690088460329),(1061,1080995317175402687),(1076,1121528813870424289),(1080,828762948898177174),(1083,131956831232041),(1088,1148557008301646014),(1090,8486515704233505497222),(1091,828761848849604741),(1092,855785096552554646),(1093,6936804533563372576901),(1094,14093884498194169839678),(1095,14093884498192760234015),(1096,6383316631413488566420),(1097,108313439240333),(1098,1148536116574019782),(1099,3383607),(1100,3416445),(1101,1071984270166614182),(1102,1035949974516048078),(1103,1153061708313116883),(1104,1040457421293019305),(1105,544759509646406076895413289100),(1106,7261652348470038079608838326902822),(1107,14362288213),(1108,1121527164602982526),(1109,138003474981012),(1110,77380587588826834210037969),(1111,11437512784544503603222),(1112,1153061709319733421),(1113,3383679),(1114,3137917),(1115,56826191963905616159858828),(1117,2576175539736601708340871393149008),(1118,1148557009912430812),(1119,943345977527278481473954160721),(1120,2576165636820861038088427181686846),(1121,108203214814092343112425542),(1122,33854018585810625662386222),(1124,1148557009912299708),(1125,1148557009912398008),(1126,140204713124072),(1127,10921215642752396894246),(1128,9408668240540568117398),(1129,2892097),(1130,30527664611779644701933609),(1131,15827743316089871400992),(1132,1013428127752511638),(1133,9445881522749269713084),(1134,1720444884831944759),(1135,4685896366076239069216),(1136,140202833862860),(1137,37783101318059662709833774),(1139,5152348602384162128301071193669767),(1140,12987512183940916576288),(1141,3320765255823988736044),(1142,7932928714643804070023),(1143,959370087072440467),(1144,77076068480927015890034836),(1145,4464580473187998277652),(1146,120960709206164),(1147,77077913344508114605678737),(1148,9334881264245931032604),(1149,139102516387987),(1151,121510330744989),(1152,9445872508950931939516),(1153,9445872508949925167261),(1154,131956697145449),(1155,9445872508950931742894),(1156,140200551833772),(1157,210560637861920),(1158,34155880916661280966967316),(1160,3449209),(1161,36574359997418663529906208),(1162,36574286156374983437443101),(1163,77380587633869427754893521),(1164,3383655),(1165,14093884494344469831742),(1167,314473344264642960957980794909),(1168,9335137992517187403981),(1169,2576175540341064627155385100779568),(1170,567521729212481564),(1171,981901830849675412),(1172,1153061709319880926),(1174,38388006967746290587664416),(1175,35665599345142918407307296),(1176,9408654724793481027741),(1177,309521886338902304169849552916),(1180,9664012297),(1181,314474553190408536241461411878),(1182,136901613240372),(1183,1736801),(1184,2324537475457372700676),(1186,139100905971886),(1187,9445881515601102094555),(1189,11363716799950899028004),(1190,107598936367221066481573924),(1191,1031424932129874068),(1192,11437512784544503603238),(1193,62871706505693199774892168),(1194,1396185707164639270),(1195,99516339626118),(1196,1121496921522806845),(1199,14020088509750731038780),(1200,1121500770886664244),(1201,7261734054629726861080875672330310),(1203,8855464076159572877366),(1204,4612235521360111583261),(1205,35061136435334504106983456),(1206,35061136435334504106950676),(1207,140204578291884),(1208,37783433390988081404280864),(1209,4612235516959112167456),(1210,14020088513050675388461),(1211,14020088513050473570349),(1212,846777897297813668),(1213,4685981958111276490793),(1214,76775645023141754001875113),(1215,14020592917858611003484),(1216,8449437548707872874653),(1217,1121496924677243028),(1220,1157562001888608368),(1221,1396198906136027189),(1222,2924841),(1223,1612345298226176038),(1224,828761849185280148),(1225,1121500773102297238),(1226,34156250045217882449068076),(1227,1720444882952634419),(1228,77380661434356521609183406),(1230,117112081981461),(1231,8560320698775009263749),(1232,1711436586065690677),(1233,62870636653085369849487502),(1235,15790975927630359339028),(1236,1783495277803135052),(1237,9335174029560744943764),(1238,1720444885033213983),(1239,14020097521898996146268),(1240,122060220833942),(1241,76169374120719644240347284),(1242,314474553079800153585719427120),(1244,31132127499066211769253910),(1247,8302025743298712887456),(1248,118211795779732),(1250,1126024166086426771),(1251,4612231016111485395004),(1252,114859759342613977125863469),(1253,38387859407305049414828063),(1254,9445872477612233072813),(1256,314470926191642825358326612016),(1257,2576175540341064627155384631164976),(1258,9445818456959444705440),(1259,1121528813467402409),(1260,139650795937950),(1262,117658348609669),(1264,309519165813126866775161995317),(1265,13171538285660035973180),(1267,1040455223410835663),(1268,123709756727494),(1269,38388006981251041686061085),(1270,9408965514403012599967),(1271,1040457422299537541),(1272,5192920848324896149781944565596316),(1274,314474553005990655443782287404),(1275,1013428127954034847),(1276,2393604140929220610521119093817382),(1277,69521019982603231002017926),(1278,287236245327382478658266857508),(1279,108203399286036679835312198),(1281,9445818456958974943392),(1282,9445746390018416697501),(1283,9445746396616157536401),(1284,1153045214430232657),(1286,846777897163235461),(1287,8855473099851636269140),(1288,2576175540341064600133237111128112),(1289,77078208564476386293039201),(1290,77380661366797577248817318),(1291,1022420481855627428),(1292,8191322758108465799351),(1293,8523224525002509566087),(1294,108203214782563847118708774),(1295,968375087236694163),(1296,2941239),(1297,9408960997608440193181),(1298,8449437547608159715461),(1299,1153045214563803169),(1300,72241804080033096134967464),(1301,828762948898250902),(1302,76473819184913246393303190),(1303,108203214782563847118823462),(1304,1031448024021835924),(1305,314470925933343354736590790688),(1306,63477898356985088577031112086896042078),(1307,111225861386506744732450857),(1308,131951059410985),(1309,140204712927451),(1310,1657393389933207569),(1311,14093884496544566927422),(1312,11363757328498919055401),(1313,1139531664621265005),(1314,9371774752393350267028),(1315,14020097521899197399100),(1316,6494006103054195196039),(1317,1121500773102297223),(1318,69520245219352135872135336),(1319,1139534415078768788),(1320,115461677007078480159907902),(1321,9445872504553489522901),(1322,14093884498194169970750),(1323,9445881516150320717996),(1324,4686035992507624718367),(1325,1130533264211607716),(1326,77380661434350473959612575),(1327,125355601207437),(1328,14093884496545103724606),(1329,77380661434346622716108958),(1330,824258248953725061),(1331,9445818456959444811983),(1332,1148550411231920335),(1333,5192923331761425261497770068058322),(1334,9408924972111030050985),(1335,3732416506929978754610264835981447),(1336,33854018585804027250196524),(1337,4361173682034490242070852326752391),(1338,1720444882952609847),(1339,37783101282034712773468192),(1340,4624934140076169162931527503552660),(1341,8523251546600273862791),(1342,31131979875570177766735876),(1343,9408979015306290364575),(1345,13208364209366676987945),(1346,1441214007192395808),(1347,1441220607818833937),(1348,1117018059497611305),(1349,1080994217999442092),(1350,9335137992517186986129),(1351,108202698242201285109932073),(1353,990909030104211613),(1354,1139527817807437981),(1355,10920981455021548027940),(1356,990909030104211589),(1357,1950120765085261856),(1359,9335079445721427624140),(1360,13208440776058035019846),(1361,6383334645262242160775),(1362,89464532510089730620424200),(1363,14020097521898996146236),(1364,120960574963733),(1365,564567156693371961605902041245),(1366,14020088509750529458235),(1367,1013428127954018461),(1368,14093884496544902029359),(1369,9150431836806961201300),(1370,1148557009375387855),(1371,1148557008301383839),(1372,1148557009375445182),(1373,1085494519158710445),(1374,1711436585662906427),(1375,11437841578103627202598),(1376,77077913376038260135559344),(1377,107598678076773038438522948),(1378,2031703),(1379,1720444884764835899),(1380,990910129817288852),(1381,1441221708136013856),(1383,7932955736241568268447),(1384,118207567093831),(1385,115457101795695840645996606),(1386,1720444884563640379),(1387,76170591758968490734878868),(1388,1148557009375469775),(1389,9408979020803177095327),(1390,77078356138423477673042079),(1391,33853944789827131569438764),(1392,77380587539285588571758798),(1393,9335174023513430990996),(1394,1148557009375109293),(1395,7748194939218307931000001173766188),(1396,31434358922440823179313160),(1397,163281637867552),(1398,1148548762098712766),(1399,28715419661567709145317420),(1401,11843381719552337100862),(1403,122060219670551),(1404,1026937827122905220),(1405,125358621237395),(1406,1148557009912176828),(1407,38388006981251042021662752),(1408,77380587633869974691758132),(1409,9445881516150320627871),(1410,1824027674583752780),(1411,1720444884832075831),(1412,8228216247351033626654),(1414,140204444623079),(1415,140204444623080),(1416,9335174030109158318237),(1417,7564052382712339865754),(1418,111225787599528250737033264),(1419,1130504673687797908),(1421,4624854909797813294788254985568404),(1422,72846082454832482526281868),(1423,35665599345142918205931542),(1424,117110136283270),(1425,14020088505353087230043),(1426,42208100627672544263590092244939882664),(1427,226503556464672),(1428,1080995317645164735),(1429,136905372786913),(1430,302206466937805720125092042900195741319176),(1431,1040453574142902404),(1432,14093884498194169970782),(1433,1148557009375371469),(1434,7859141737249454276765),(1435,4685968442361504858143),(1436,13134545706772720951337),(1437,1441176622521909277),(1438,13134644787616005505101),(1439,69219231389185426411004063),(1440,1396172513025081391),(1441,140202431144134),(1442,4686035974915774218269),(1444,131407076188294),(1445,77380661344276282187899070),(1446,981886983952621719),(1447,139104932864184),(1448,38388006967745190941876272),(1449,9335178533710866424028),(1450,1139547611097506017),(1451,9445872513900143747292),(1452,631424987086797864001653383302),(1453,107603142224867673034735684),(1454,139104932995256),(1455,1148554810352271544),(1456,8486470663288355209350),(1457,990909028157923462),(1458,59485346415513798543873614750517936172),(1459,14093884491596093440062),(1460,126455112474729),(1462,8892375604550803300525),(1464,1062977070912282788),(1465,1153058409979617464),(1466,1121526065091354820),(1467,52896666541324006669254792),(1468,118211795796118),(1470,819750800968704151),(1471,1121527164602982497),(1472,38387859407305048609513501),(1473,120960709206212),(1474,77380661294714143680905388),(1475,1035925232349929606),(1476,9335137998564702724284),(1477,968361341193601156),(1478,8449437547608159789189),(1479,968391031162069127),(1480,107598678099293235598630948),(1481,1126026915805282482),(1482,563012082606710825),(1483,120960574963845),(1484,1139543212782469326),(1485,1711436585125765173),(1486,1153061706769506511),(1487,9445881521099398504670),(1488,9445881516150522241214),(1489,1139534415213011140),(1490,1121528813467394229),(1491,1711436585126027349),(1492,9445881514501254660255),(1493,9445881516149314142367),(1494,4686036006804967432279),(1495,9445746397715132317841),(1496,1148550411634614491),(1497,118211594543254),(1498,1139528917520588948),(1499,117112082899092),(1500,1148544913002610895),(1501,1148536116775346326),(1502,1441185968370737169),(1504,1720444885033271351),(1505,140204444549345),(1506,136905372737720),(1507,2924865),(1508,140754200355045),(1509,136905372795105),(1510,38388006967746290453504048),(1511,9445881507353287975057),(1512,122060220809351),(1513,122060220833927),(1514,1139534415213011077),(1515,9335137996365948010660),(1516,118211594215559),(1517,2353039321721917269672125079879748),(1518,9445881507354093281437),(1519,1396185707164639254),(1520,139104932995301),(1522,1139543212782297220),(1523,136905372737705),(1524,77380661420845722727334094),(1525,11363757332347545362452),(1526,11363716796102272589844),(1527,120410818699412),(1528,9445881516150320914622),(1529,138003609215111),(1530,11363739317949035880468),(1531,9445881507354093740240),(1532,136905372770529),(1533,77380144857966262831538351),(1534,9445881507353288368288),(1535,1441221703773904944),(1536,9408852908469007302810),(1537,9445746392767531688096),(1538,1333122667058069521),(1539,8301958157414907936913),(1540,8302034744997187920017),(1541,1657386792662138897),(1543,122060489285767),(1544,136904701313193),(1545,13577312605488242360361),(1546,1711436585126035509),(1548,77380661380308926557970608),(1549,8486502191235264528518),(1550,855785096552194183),(1551,140204713124024),(1552,1139547611097530552),(1553,117110136283164),(1554,1139534415078768836),(1555,8523224525002509721750),(1556,1144037465621373086),(1558,846777347407683732),(1559,1153060607123431581),(1560,38388006922700398239588400),(1561,9408924972108949561510),(1562,8191322743814277611670),(1563,31131795439656287464644612),(1564,15385147558008749203492),(1565,131956831363177),(1566,9445881522748464226476),(1567,9445872513898734149806),(1568,55617081717386495296446597),(1569,14020088513049064284205),(1570,51509349549918677013035279974718914564),(1572,1400681610680434729),(1573,140754199961781),(1575,1040435979809628329),(1576,309521584181342487388310724637),(1577,70124486754712069675851909),(1578,1441185969176043549),(1579,124826276857169123924820030),(1580,9335097462319832539309),(1581,136904701288617),(1582,4612091385279905505326),(1583,136904567095465),(1584,4612172457767900258321),(1585,1148554809748234424),(1586,8301845569618615451669),(1587,13872514559911377379369),(1589,13134545706773861802025),(1590,1139532216391082190),(1591,1441221703773716511),(1592,117112081784853),(1593,9445872508950931800237),(1594,9335137996365679403184),(1595,1139528917520195732),(1596,1139534415213011092),(1597,13872496543863466238055),(1598,13245334269153927553118),(1599,1148557009174143198),(1600,1126026365982359730),(1601,77078282337941882249027756),(1602,1612349146651205719),(1603,38387896273771601955577894),(1604,132503634845841),(1605,1396163716931960851),(1608,572010482547023901),(1609,250091091644622525645348741157),(1610,765085332285346270827097063468),(1611,38386900045993434027507756),(1613,1013429776953213073),(1614,123709689569425),(1615,139104932995304),(1616,136904567087273),(1617,126457663250599),(1618,14056991010046415265854),(1619,14020097521899533074492),(1620,572025878662783007),(1621,2031713),(1622,11363649245956354228265),(1623,38388006967746290587762736),(1624,11363757363134139375652),(1625,13577312604388730732585),(1626,1441214007326769193),(1627,14020088509751603486811),(1628,1148541614467727495),(1629,855784546662424726),(1630,7707630123940714529717895234437161),(1631,14093884498193834369118),(1632,4686036011203080994878),(1633,1441220607819104301),(1634,30829748429675369062522886),(1635,222109872152620),(1636,4685909896117984157740),(1637,9445872501802562715780),(1638,59487456038678643604649163526769541223),(1639,108203399286036679835312166),(1640,1130529965207118029),(1641,108203214755541699262930991),(1642,13577312602189103489072),(1643,1441220604396478512),(1644,569519520464782982939780833430),(1645,77077913371531361771774111),(1646,68009641365157813406564492),(1647,14020088513050675290157),(1648,1711436585663037499),(1649,11363649242107258052628),(1650,1387164214124453908),(1651,9445872508949924913213),(1652,1387137825308483604),(1653,14093884491595489198127),(1654,38388006967746290587762729),(1655,108202919607636518030991401),(1656,9408979015306290380975),(1657,111225861386504545709457449),(1658,107599010140684363212816420),(1659,14093884491596093415511),(1660,1693419988130267191),(1661,9445746396066267529375),(1662,1139534415615705294),(1663,98966516178965),(1664,9663946783),(1665,77380661308245835431665824),(1666,1031427681043259561),(1667,9445872513898734067886),(1668,99515802632220),(1670,111225344837137533896097839),(1671,1040432131384615062),(1672,13208332683068834242601),(1673,1153045214564819104),(1674,115457101795695841719599151),(1676,93091568245876895357747245),(1677,115464222261428491102158895),(1678,13577375657532561621039),(1679,314465485176778209904411656236),(1680,8892375605650314879142),(1681,9335137992517052792977),(1682,623997044287580282018168406180),(1683,35061136435335603819905044),(1684,3023169),(1685,500944830249556484759200505876703185543176),(1686,115154685855335948302827570),(1687,945856316234981845352651374647),(1689,4685981958111477760031),(1690,14093884496544902553647),(1691,623994323909329235074583462020),(1692,9445872500154972758173),(1693,139100301344855),(1694,1139543212379906212),(1695,4686036011203483729982),(1696,7342632904285098229892),(1697,37782363340203724858834988),(1698,1914091971422257169),(1699,6752310067929776644246),(1700,9445818456958840709280),(1701,126456051982423),(1702,13245334264205454065726),(1703,14093884491596093440031),(1704,9408879935013768323241),(1705,70126220951332925597876375),(1706,860291444757594268),(1707,1130507972356915350),(1708,66498779238544706290983045),(1709,131952670613609),(1710,124826276857169123925016614),(1711,1044961022799651021),(1712,1085497268072390820),(1713,9445881514501254660126),(1714,1031442526463230085),(1715,8523220018653901873302),(1716,10920940892388331929607),(1717,32946770778245046251143196),(1718,14093884498194371297374),(1719,911231467998003576728762228781),(1720,77078356174450074729226414),(1721,57733181584613656612864136),(1722,31434358890913976117501960),(1723,125358352932996),(1724,1031444175731146949),(1725,1148557009174143191),(1726,77380661434357069687218333),(1727,8458398706495536010598005502025769),(1728,77380587593335930254500013),(1729,105015575683230),(1730,3099179117818564100100),(1731,1139532216055480524),(1732,15089675365617135403014),(1733,810733704968315012),(1734,9335183030162929918156),(1736,38388006967746289648009247),(1737,5192923325111779774725655969046677),(1738,2576140873485865556092630396928030),(1739,5192928280801130306443336580513926),(1740,126457864577158),(1741,57126209620345600900317216),(1742,886400735609443500039457857577),(1743,1607847193405104160),(1744,4686035991408582983709),(1745,9445746396066402181280),(1746,37783396483986938697121852),(1747,37783285573811974187515926),(1748,1040449725718257799),(1750,140204444623077),(1751,1126024165750923445),(1752,614090803816416130059610931383),(1754,11806488217657130016797),(1756,345766766337638051919249331661254302171282),(1758,55315034761450421757214855),(1759,9187519006127575957672),(1760,7748791630851859145610763730280496),(1762,9408960997608909955229),(1764,37783101313557161385992224),(1765,1441184868859109393),(1766,9187564042126802657476),(1767,120410952949910),(1768,4611965270744698748960),(1769,11806479219254102499369),(1770,314474553374993101358751350876),(1772,131406069620886),(1773,1013431426489106636),(1774,123709890928846),(1775,1013427027972497541),(1776,6936696433976968110220),(1778,4686036006804967432262),(1779,1040453574142976132),(1780,98966516703367),(1781,68916630976864151491764356),(1782,314470926191642825358326612009),(1783,5152326320672602221548028760015016),(1785,4686036011203080978492),(1787,999917329071644804),(1788,76775202269755489448607876),(1789,1153061709319749852),(1790,122060556394709),(1792,1148557009375445212),(1793,1144046262788145343),(1794,1657386792662114321),(1795,38387564200851427920756767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752700,get4 s2752700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6c0bb88b31a5d 0x6fe32a8a471276 0xc8c08080ab049d 0x8d43ad873b064a) (w 0x1d742b689a88157 0x182c55386751782 0x6fc05587e70fea 0x8d428283db0c26)) (q (w 0x1da432a863b0c4e 0x2f7a055c2c105e2 0x136c3a387c10816 0x6fc40d87e70fb6) (w 0xfec2228473148e 0x18ec31382350156 0xbc43b4809f0caa 0x376a055c8030582))) (q (q (w 0x279c47a8101976e 0x27c055880907be 0x205c16082f10ed2 0x1b443658811102a) (w 0x3244058b2b0c92 0xac14a88071006 0x2ae60885570342 0x2f7a001c0310005)) (q (w 0x121c05f86a10e82 0x326178840f0826 0x8d4139800304e1 0x159c5b8880c8007) (w 0xe6c46243518aca 0x104e21280aa8817 0x104e2098be71015 0x164428cc93f1015)))) (q (q (q (w 0x15e605583eb0aae 0x6fc52384db1a59 0x19543b483f107da 0x20442bc88150582) (w 0x155c31d82f10826 0x200c055862d046a 0x14620dfc02b18b6 0x205c1f585571786)) (q (w 0xa5a055c0ab037e 0x26ac5a78bc91b26 0xac13686d108e2 0x19bc3a941bf9656) (w 0xfdc6018135150a 0x14f42b3832d067e 0xfb65ca88030172 0xd1c3ec81490ffd))) (q (q (w 0x1eec33a8cb30c06 0x1d4c3ab88971132 0x188c09a8a850ea2 0xfc6408853d0ace) (w 0x1bd41fbc2ef0ffd 0x136426983b5095a 0xfb45c1880907e2 0x1ff41638b51102e)) (q (w 0x159c10f802b016e 0x20345ca88030a7a 0x2ac4008b2b1022 0x13641c0837287db) (w 0x263467a44138742 0x1ff40a7814b0dce 0xfc415882c704d2 0x185c1f0832d0826))))) (q (q (q (q (w 0x23d41fd84011012 0x200c29e802b07da 0x2cac408880d172a 0x2eba1f6c0ab1002) (w 0x205c3fb81350952 0xb1c4f58c611b92 0x11cc23787fd06e6 0xac1f6844508c6)) (q (w 0x188c0558801043e 0x2cac408880d0ace 0x51c20c880887db 0x11cc5578aab0296) (w 0x2d4415882c70ffa 0xac1f686cb102e 0x20345ca8803043e 0x2ac4008b2b1022))) (q (q (w 0x5dc4678d2487db 0x165c0ce851b038e 0x1d54459871f0d3a 0x153c270826d0ea2) (w 0x10da0cec02b0c76 0xd3c44981990796 0x2fbc30b8d7903d2 0xfec08c840104fa)) (q (w 0x11cc05b80af0226 0xac416381350ffa 0x15240ce83230652 0xa5c40b82f10caa) (w 0x13842a787bd1786 0x87c0df881507da 0xac1368b2b1022 0x34da0ccc0ab1002)))) (q (q (q (w 0xe2c0b8826119ba 0x153c2708b7509fa 0x9740e38dee833b 0xac1368b25033a) (w 0x1724055854f09c2 0x238c69541bf8f7a 0x24e4249854919aa 0x1c7c3dd8bc11a2a)) (q (w 0x1d443aa87571166 0x52c0a383290ffe 0x87c2a784e1026a 0x1ff415b80ab1002) (w 0xac178863b058e 0x66434c81bf0caa 0xb0440182b11016 0x6fe40a82c70ffa))) (q (q (w 0x51c498858d0339 0x1d5a0cec54f18c6 0x205a0f4c7f71a8a 0x202c0df825d9786) (w 0x53c1a841bf8a9e 0xbbc37886f504c3 0x51c3fb83470ffe 0x172401581350296)) (q (w 0x2ac4008549043e 0x1b9c1308d2a84fb 0x17242a784e11272 0x2ac4008549043e) (w 0x1d5c3dd87550e3e 0x6bc025820084c3 0x5b41c5833d0702 0xd445ba814f02e2)))))) (q (q (q (q (q (w 0x87c2e4854f0aca 0x1c7c05588010a92 0x22a20b8c2610eaa 0x19d40c486550b2e) (w 0x1d5c44c87bb02e2 0x172440386250ea6 0x5c605588010a92 0x16f41b982d30339)) (q (w 0x1ffc20486cb04f2 0xbc417788171152 0xac0b8832305ce 0x200410f85c90332) (w 0x20542a7827d0156 0x2ac015826d1b7e 0x1ff46d0825c82e3 0x664403802b02e2))) (q (q (w 0x2ac400821f0a9e 0x5c640581bf102a 0x202c0b888691021 0xed45e787fe82e3) (w 0x28f465982ef0fee 0x19bc3a987b70646 0x2d4440b86cb0662 0x14f42b3821f0056)) (q (w 0x62605588011022 0x67617882ed0b59 0x16b40bc83610359 0x200429e802b0a0a) (w 0x50a0dfc3970156 0x1c94475870f0926 0xefc0df8d1d1782 0x1fb438e82c7147a)))) (q (q (q (w 0x32cc1cb819d0652 0x1edc02b85670a7a 0x20340c482c5056e 0xac0cc880702e2) (w 0x204410f88150a0a 0x2ac400875304f6 0x168465e41439016 0x87c31d82f11246)) (q (w 0x694094419d8a7a 0x1ee43a3876104e2 0xee41cc8cb30f7e 0x28220d2c80d0a7a) (w 0x1eec28b8cb30296 0x5e413887430dbe 0xb1428281a50b5a 0x62416387fd056e))) (q (q (w 0x181c0f2844519ea 0x1b2c19884ed0bf2 0xac44c819d102e 0x159c05588010a7a) (w 0x5c4406827b1022 0x66440388150c4a 0x6960a186011016 0x69417382ef1ac5)) (q (w 0x67440b86cb0b2e 0x9ec40881431132 0x201c40a8171101a 0xac05588010332) (w 0x2f743ff41a59016 0x1ffa0dfc44505de 0x9c40be80c11b8a 0x1efc3a381bf04e6))))) (q (q (q (q (w 0x181c2fc81a500ae 0x33d4276844502b2 0x205c365833103ca 0x50c3008899033a) (w 0xb1c16282b70ffa 0x20442b3853d0312 0x18940b8880d04f6 0x2ac400802b102a)) (q (w 0x3064058199100e 0x50e41c8cfd14fd 0x5c6139823b04dd 0x1dcc3a880fb07e9) (w 0x32d207dc73f112e 0xb0c2b584ed178e 0x3ec13981710c0e 0x279c20a83db017e))) (q (q (w 0x111423a83730696 0x4a207dc629043e 0x1d5420787610682 0x245c19489390c1e) (w 0x133c09a8149076a 0x205c31d80fb09a6 0x379c3fe800d0286 0xe1401584a71a72)) (q (w 0x204410f85910a46 0xcc405588011656 0x363688bc9101a 0x196c2d0859f02e9) (w 0x23743508a750bfe 0x1d4c30087511166 0x133c64e814c8253 0xca4094848709a6)))) (q (q (q (w 0x4a63ff87fd026e 0xd1c34b81051779 0x4a426682dd0fee 0x4163ff8811043e) (w 0xdcc3fe84a301f5 0x205c082847508f2 0x193414b83851002 0x148c055802b04da)) (q (w 0x18a459588110b22 0x1b445e4880d0662 0x6644038513001a 0x12946788d7081f7) (w 0x2baa094c3851072 0x5643fe81af026e 0x41407d8479009e 0x148c1c2800d0ffe))) (q (q (w 0x2004408821f0b22 0x2f2440683310c52 0x205c31d8b2b100e 0x1b4432682970252) (w 0x66428980ab04da 0x4a440b82f10056 0x1b44289864d052e 0x9b440581990182)) (q (w 0x28f2006c0ab0056 0x15da060ca871a52 0x1eac0e1821111aa 0xdfc1cd8765118a) (w 0x3ee5e0869d085a 0x1362082c34906c5 0x2682094c471115a 0x1f9c3fa8a4701f6))))))) (q (q (q (q (q (q (w 0x8d431d865502be 0xfea07dc6270582 0xf7c22284551846 0x12dc38a41439012) (w 0x1e1c05f8bb282b3 0x11a423d84c706e6 0x37e20b8c3df088a 0x5c45c18dfd172e)) (q (w 0xac34c848f05fa 0x1ffc1ef800d097e 0x5d63d4800c82e3 0x29da0c4c3e108d5) (w 0x6663fe8407058e 0x159c33784eb0145 0x2c3440b419d9132 0x57c13b8940834b))) (q (q (w 0x57e11a86410e8e 0xb9c1788a13102d 0x6be2a9800d0056 0x6fe311894d1341) (w 0x2e5411dc7bd1019 0x9b44018801052e 0x3212ec02b0156 0xe3428f4261927e)) (q (w 0x9b42a782611b72 0x5d433680ab0056 0x1edc19681e484ef 0x50c05b83df07fa) (w 0xf0c13cc8071966 0x20342b3853d084a 0x2004203809d04ee 0x5d4201800d0156)))) (q (q (q (w 0x9763ff881104ba 0x159c21282790331 0x6662a483c30806 0x1ff43df82c71535) (w 0x9dc2cb809d1826 0x5d40cc880d16fe 0x152400683c304ba 0x2ac40088110ffe)) (q (w 0x2dfc3dd883e84ef 0x2e54542880d0eae 0x87c13b88030582 0x2ac12e88011022) (w 0x235411d425d801a 0x9b44008297043e 0xb0401582350156 0x97401582ef1006))) (q (q (w 0x113c0a188068477 0x2dfc2cb811e8287 0x340cc880084ef 0x66605581750476) (w 0x66440082771019 0x4ec01582ef0156 0x666408800d04ba 0x6b211dc4250019)) (q (w 0x8f406580290a86 0x1224138826f0e02 0x29c42b8821102f2 0x1a74569867319be) (w 0x18ec32a888f111a 0x6bc2e4802b0a0a 0x22cc44b80ab1002 0x2af43aa871f0ea2))))) (q (q (q (q (w 0x50c31187531132 0x340ba84030332 0x6cc1e98b7c8053 0x10c41e68bb317b2) (w 0x2edc0c483730b62 0x1c0c3fe87f7016e 0x205c32a802912d2 0x201c586864f07be)) (q (w 0x2ac13688010476 0x5d4006866d0056 0x13940cc81af0aa6 0x3ec40040298c46) (w 0xa440185c90a0a 0xac0558199035e 0x32e58681988053 0xa60658029102d))) (q (q (w 0x1cf41b98095127d 0x2db42d981cd0482 0x13845bf82cf1006 0x1414400880d01f6) (w 0x5d4006802b0156 0x6640d785530b92 0xa60cc81a50052 0x2d0c2578c0f16b1)) (q (w 0x9040f38372812b 0x251468381cd15fa 0x232c2de829718b2 0x2dfc204865f0d86) (w 0x203440a84e10a9e 0x34055802b04da 0x177449f40cb8052 0x13841b6836f0b12)))) (q (q (q (w 0xa440a800d0a9e 0xa9c09a811e81f7 0x4c20a1c3a91aa6 0x274409a8407090e) (w 0x87c1e18549023e 0xdc42e28e03041a 0x87c33d87ff05e2 0x205c40086cf1022)) (q (w 0x2dfc2cb802b0156 0xa440a8bc9001a 0x4c40a183728263 0x87c33d87ff01f6) (w 0x165c5e486cf1022 0x2054270854f16fe 0x341368801101a 0x205c17880290156))) (q (q (w 0x37ea065c02b0196 0xf0464940fb8d86 0x17c42ff85d709de 0x246c46e8a750ad2) (w 0x167c45986010f76 0x1d443a987570b42 0x18ec10f83290d46 0x36c5d9413185e2)) (q (w 0x1a1c0028373024a 0x2ed447a8af908d2 0xa5c12f8afb04b2 0xac13686490c9a) (w 0x20540d5880907be 0x2ac06584e50052 0xb4420340db84c2 0x10cc24388030262)))))) (q (q (q (q (q (w 0x1b0c34588171bfa 0x150c01582b101b6 0x204400688091002 0x139413081ab03d6) (w 0xa440a80ab0196 0x101c21a831c81b7 0x121c19f81311852 0x12fc6fe8b83172e)) (q (w 0x20042a1802b001a 0x7ac408880907be 0x32c27282610356 0x205c01488150156) (w 0xd2c0ac81708057 0x11ec23f8373080e 0x202440b802b08d2 0x6ac0f588110786))) (q (q (w 0x2ac06584e504c2 0x360068029102a 0x2bf41a9809506e5 0x307c466865f0d86) (w 0x6ac40480db001a 0xa4055881504c2 0xdca006c0cb09ca 0x52c1c740298312)) (q (w 0x44402c83d88057 0x196c3c0409581d2 0x1fac15d89ae8157 0xf143fd40cb8caa) (w 0x4962cf88e281b7 0x6fa098c46918d9 0x1cdc39d879b0fce 0x50e1608627049e)))) (q (q (q (w 0xdca0acc2ef1b4d 0xac26983a1093e 0xb2c68c867482e3 0x1b2c5a541758c4e) (w 0xe8c4f84179894a 0x251c5f486b906da 0x66614a88028313 0x32fc0d2c8b5154d)) (q (w 0x291c07e8250835f 0xb1c3138235168a 0x137429289e08367 0x79e23980ae837f) (w 0x7ae1f380cf0821 0x83611a82f112d9 0x166431184dd17b5 0x211442189670a4a))) (q (q (w 0x56c4fe423b908e 0x2a5a12cc21b0ad6 0x11dc015425d82fe 0x9866bc83f88057) (w 0x9de006849f128d 0x2e0a13cc5250f1d 0x9f6098827b9af2 0x12d444a83a91251)) (q (w 0x17a4329897e852b 0x98c40142978d72 0x1e401e8d9884c7 0xa9e021805d1346) (w 0x200a15dcaaf1005 0x128c17042d1816e 0xbf61e7892085db 0xcf62db8bfb0d75))))) (q (q (q (q (w 0x1bba1a4c4b91605 0x264c401434f8c4e 0xdc4257843a86a3 0x90e121880286a7) (w 0x3a21b0c6c91755 0x1c6038812f1812 0x25b205bc0b705a9 0xafc4b4813f0c06)) (q (w 0x2ac42ea40e98c4e 0xb6440142d58b42 0x5ae0b5880285b3 0x200a0b0c1611005) (w 0x221c401426784ce 0xe36444880286df 0x200a132c2651005 0x9a440142918522))) (q (q (w 0x9ae135880284d3 0x200a1c7c8b71005 0x92c05d43979116 0x2ce05988028177) (w 0x200a058c0b11005 0x2e4401425f84be 0x5960b288028173 0x200a147c28f1005)) (q (w 0x904401423f847e 0x59e0b388028483 0xa620b6c16d1005 0x92c0b942998496) (w 0xb7616e880282e7 0x200a16dc2db1005 0x924401439992f2 0xe8e37688028493)))) (q (q (q (w 0x200a169c2d31005 0x92c04c43c19306 0xf1650688028133 0x200a1e6c9cd1005) (w 0x26cc40143d39322 0xf6e4a2880287b3 0x200a1f6ca451005 0x289440143f19456)) (q (w 0x102650b880287eb 0x200a209ca951005 0x1f3c401409d813a 0x10ce57288028833) (w 0x200a21acadb1005 0x2c44401443b9566 0x122657d880288d7 0x200a26dcb351005))) (q (q (w 0x29e440144eb9496 0x13f658d880289db 0x200a28bc8e71005 0x2a6440145199302) (w 0x153e5c688028a3f 0x200a2a9cc531005 0x30b44014557929e 0x15ae61788028ad3)) (q (w 0x200a2bccb211005 0xe7440145898df2 0x72e12581ca873b 0x200a2c9ccbb1005) (w 0x298c4014595945a 0x16c656e88028b5b 0x200a2d9c24b19fd 0x343c40145b79a12)))))))) (q (q (q (q (q (q (q (w 0x175649888028b8b 0x200a2edcd051005 0x45c40145dd91e2 0x177e52e8802822f) (w 0x200a122c24b0489 0x92c6aa45f391f2 0x182e62788028c0b 0x200a335c24b1a75)) (q (w 0x312c401466f920e 0x19ee5d288028ce7 0x362a019c24b0065 0x92c171467f8496) (w 0x1a266d7880285c7 0x200a350cdbd1005 0x92c6f546a791de 0x41e12581068d53))) (q (q (w 0x1a0a355c6b11005 0x118440146838496 0x1ac61258c6488c3 0x37a236ec9571005) (w 0x1bec401424b8496 0x9601288028dc3 0x200a373c8711005 0x299440146ed962e)) (q (w 0x1bd65b188028ddf 0x200a37ccabb1005 0x2dc40146fb9526 0x21540068850816f) (w 0x56606381588e03 0x1eec3e488b31b81 0x54412647038fa2 0x17b41c085028e1f)))) (q (q (q (w 0xf1c4e843818afe 0x2ac40e947138442 0xd7c2e98cb7053a 0x1eec3e588990bc2) (w 0x22cc5988d3f0fa2 0x18bc32283770f92 0x1caa0e9c6550c36 0x12643c082f905fe)) (q (w 0x188448f429d8926 0x20444828da485f3 0x87c4dc42ff901a 0x2a141a787528e4b) (w 0x23ac19981e48e57 0x159c44c8ba71a86 0x1ce62ee860a83cb 0x52c0fe82070101))) (q (q (w 0x17dc667474185a6 0x22c5e8800a8ebb 0x12941ef8bd5149e 0xadc28e4765875e) (w 0x5f46b486e88a3b 0x17d60bf85f482fb 0x36523b4c6551069 0x37cc69f8cc1089a)) (q (w 0x1dcc22d8df28ee7 0x181c5474773858e 0x1ae23bbc91904e2 0x329a3c0c665095e) (w 0x54416581a903aa 0x2f545f28ba28f0f 0x6d46bc478f9712 0x1e5e1ef8ba31766))))) (q (q (q (q (w 0x4623cdc4a51a05 0x54455240a98152 0x8d415f8b1e8f57 0x1cae04f872a8f73) (w 0x15da304c2f10c11 0x189c33b89a106fe 0x5fc39a45778582 0x1f3e0a7877c8f7b)) (q (w 0x8fc1738ca51341 0x28bc0bb82890516 0x18dc2cc86550636 0x6943d747d98ace) (w 0x13c43d2875c834b 0xbc44aa85990e86 0x1fae0bf8c8689e3 0x1f123fdc2c1125d))) (q (q (w 0x5440aa86071b3a 0x3432401c24d04a2 0x11541a742138426 0x11c024481b859a) (w 0x1aee48486ba8093 0x1f1a419c0ad0bad 0x143439d818102f6 0xd3c33b87a10fce)) (q (w 0xb3431385990caa 0x19dc2e589fe82f7 0x1b345d045cb8cf2 0x20d60b582688f8f) (w 0x18845f6483985b2 0x1fce3f98d4e907f 0x25da423c29504f9 0x195439d8c950fce)))) (q (q (q (w 0x31c3dc48518c4e 0x18dc63d40c785de 0xd601a80f88f73 0x86c2e981db0645) (w 0x76e17a8cea81f3 0x86e02c80b30231 0x174242dc1d11295 0xf941aa48698772)) (q (w 0x7bc3ae43e593d2 0x24642cc863705aa 0x1f443dd87c91166 0x133c668806683df) (w 0xdaa16ac60f081e 0xf92438c4930932 0x33321b8c00d06e2 0x334c5b243e59232))) (q (q (w 0x254401888ae90f3 0x34741af81e48063 0x159c32a897519c2 0x1eec3e588990c52) (w 0x2d6c34a41e58fa2 0x1a5a1afc6530bfe 0x33f2314c6d305ba 0x11d4480446588ca)) (q (w 0x1e003882c8d2b 0x201a286caf70a19 0x5f439646978b66 0x204c0cc8b4e82fb) (w 0x1a4c0fd8d8c905b 0xffa0fdc4710ee2 0x144c15881fb0da2 0x205c17389988ee3)))))) (q (q (q (q (q (w 0x42c202896d0396 0x4a4408809f026a 0x7ec324855f1356 0xcc11a862b0da2) (w 0x204c289866b101a 0x1dc44048423105a 0xb6c12f80688067 0x7ec1f485610ad6)) (q (w 0x343688b4f0c92 0x144c23881ab10c2 0xce078803304da 0x31a034c5990e25) (w 0x1a4a063c641026e 0x6ae32f89990396 0x2662202cc7d1541 0x30f448485c10b76))) (q (q (w 0x1a4454586928ad7 0xf8c27186888b83 0x15e4005855705ca 0x8fc30582850322) (w 0x16544e243e38b12 0x98c27181610016 0x309c1ed85db0732 0x19ae1f8823f11da)) (q (w 0xa12344c8ed1061 0x2412389c23f0bba 0xa123b8cc3b004a 0xe40b0839d1ae6) (w 0x8fc1f182891212 0x14cc407439d8322 0x17142c4868887c7 0x943d985c5851e)))) (q (q (q (w 0x1712344c23f07c6 0x36a42bc45c5847e 0x1ece01283df15f2 0x2f54416c42b1015) (w 0x1e3c41647b38f66 0x204421188091063 0x138c19d883c910f 0x1a1c1b986191766)) (q (w 0x27041fd8bb708d2 0x8fc2bc888707be 0x11a621188090f66 0x1a1e06c81951a8d) (w 0xfec5db8bb31b0d 0x202423480d907be 0x97c41847b38846 0x2411f8b8f1a82))) (q (q (w 0x204423487b3000a 0x230a234c4231012 0x1f243f787b90f46 0xb9c2cc8c5716ce) (w 0xd04024880f090e 0x15e45c78da917a2 0x1dc41ef823f0c5e 0x31e441647b38b92)) (q (w 0x205c23487b30f73 0x9a2234c4231012 0x6a4020814f0b6e 0x51c25381770266) (w 0xbdc3ff80d7159e 0x9a63fe823f05ce 0x17fc0eb80251019 0x2b1c5b3869f101e))))) (q (q (q (q (w 0x17243b8862f03b6 0x2cc06c8b2e83af 0x1ff401281170b6e 0x28dc5218a3e822f) (w 0x75c2438117101e 0x9a41948cb5026a 0x1dc433681a1043e 0x1ff423c82dd0b92)) (q (w 0x22cc3ae8a3e822f 0x27020ebc5991232 0x319c4004017802e 0xf7c2438a1884d3) (w 0xb444048cc104ca 0x1ff411f842307c6 0x19dc15882c70582 0x201c32a861b05ce))) (q (q (w 0xaec40542dd8852 0x1ff421189f51012 0x1a7e16382c1056e 0xd6c09b84230ee5) (w 0x244c2f0837f0986 0x168c16e842d0d3e 0x1d6c44c8d3f1392 0x330432287d50f96)) (q (w 0x186c17385050a66 0x10a4403862f0caa 0x10ec467880085bb 0xb4455881f70b8a) (w 0x108c3fe8a711012 0xadc16287231166 0x1f242e682b1058e 0x19141de839b0faa)))) (q (q (q (w 0x186c3218cc11a7e 0x7de407862f0caa 0x10b621186891011 0x257c1bf853f15bd) (w 0x226453089a1148e 0xc8c3a887531166 0x186c0e181f30b4e 0x20320f9c2c10caa)) (q (w 0x53c2b284e91ac2 0x1f9c07b829e8b4f 0x20fc2d389a112e2 0xb0430d82371962) (w 0x15dc27480fe81ef 0x226419289a1148e 0x29843fa87ed0eb6 0x29c4397839b0f5a))) (q (q (w 0x204432a861b01ee 0x3de2e782c1101e 0x21c14fc53f1019 0x1d6c19181a71002) (w 0x19542d389a10fce 0x131422e41a78582 0x1fb43ad8c39064a 0xe6c3bf8a610fea)) (q (w 0x29c4397836506d2 0x186c07b81a71962 0xb0440788110caa 0x3de2e781f30b2e) (w 0x20043ba808709e5 0x272410b81d50fc2 0xe6c1ad43658646 0x29844d0895f06fe))))))) (q (q (q (q (q (q (w 0x1d4c45988991872 0x100419683650ea2 0x195430d87fd08e6 0x202c2cb82c1100e) (w 0x116c2058a6086b7 0x1d4428a88b3089a 0x195430d8c55026e 0x27c1ad43658582)) (q (w 0x69c127824d0c0e 0xc0c3ff8ca906ca 0x165c0f980f7039e 0x173c160880f0c36) (w 0x10a440381f7085a 0x3de16e82e71022 0xc5c21e82a10225 0x179c1d6820b06e6))) (q (q (w 0xb8c1ea805f086e 0x46c09c89d90fee 0x27dc0784113826a 0x27c3fe81130ffe) (w 0x131412680ff1016 0x83c2b285a7088a 0xc8c19289a1148e 0x1fd43f6875b1132)) (q (w 0xb042e780f70d3a 0x203c0fb8523085a 0x2044214880705ba 0x1a6430d866d05ce) (w 0x356a07bc62f0caa 0x3fe4828c3b12fa 0xaec47584511015 0x1ff46708cb7100e)))) (q (q (q (w 0x32c2b381e5135e 0x946618809101a 0x203c3ad88990846 0x16843ea87cb0b9a) (w 0x34fc322839b0b32 0x3dc2e480ff1982 0x186c17386990c5e 0x13bc2fc86448197)) (q (w 0x1d4c3aa86011222 0x2dc239880a81ef 0x3dc19481350fd2 0x20040a78a5f043e) (w 0xb4416985690876 0x25c207bc80d0c86 0x4dc07fc9130bee 0x3fa089c61b058e))) (q (q (w 0x310420040ff8c36 0x53c1d7827f107a 0x17f431981431012 0x1ff43f4880b08e6) (w 0x4e43fb82270226 0x1ffc17382c101fe 0x32c40b8909061a 0x1cbc3bf845c834f)) (q (w 0x85432b837b03cb 0x335c4d08c1519c2 0x1f543e5875b1132 0x3fc3f481a70c8a) (w 0xbfc400832d0326 0x201c07b82c10fae 0x24240e7830b0c36 0x159c08987fd0b92))))) (q (q (q (q (w 0x205c18687ff101a 0x3fe21482e70196 0x27bc425883d1361 0x374c40080871aa2) (w 0x1724065881705ce 0x267433b4087804a 0x17f42fb82510227 0x1f7c44c89110c8a)) (q (w 0xf7c04387530eaa 0x201c01282c10c36 0x782043c0ff0852 0x15444508d510e0a) (w 0x1d6c6e988010326 0x202431986450faa 0x3fc01284e1010e 0x205c484861b05ce))) (q (q (w 0xe742bc40878196 0x176c2ab828f05b2 0xdec3f481e481ff 0x305448982150cae) (w 0x3dc1608cd71342 0x3d43ea875b07d6 0x2264406856719c2 0x3de30d86450f96)) (q (w 0x142428382150069 0xccc4ca80570ba6 0x338407b8807174e 0x203426e856704f2) (w 0x1f2c44c860104da 0x1f443dd87c91232 0xd630d86310c8a 0x10ea07bc5db1001)))) (q (q (q (w 0x5b407f82d105a6 0x5b65c7800a81ff 0xa9c44a81e7081a 0x4d43f487f71016) (w 0x335c489820f0442 0x14041ef80ff0582 0xc3432182e7006a 0x205c48481cf0616)) (q (w 0x19143ea875b0196 0x186c043880f0c62 0x1ff201ac4231012 0x203c318803518a2) (w 0x1ffc30d82e7010e 0x15140658817061a 0x29b42a58800806b 0x32c40b83e3053e))) (q (q (w 0x3142043c0351022 0x111414b40ff8c36 0xec426a81a78952 0x268c041803700ea) (w 0x1fdc1ea86cd00ba 0x1fa409c820f1016 0x1d6c4898323026a 0x19143e588990faa)) (q (w 0x1ffc07f87fd0c36 0xec40d3811883c3 0x20c01b85b700ea 0xf540a586cd1346) (w 0xde41687fd00ba 0x19143e588990fee 0xac43ff80ff0c36 0x203c31881e10582)))))) (q (q (q (q (q (w 0x242401a8811010e 0x32c40b830d0616 0x23b4453407585ce 0x177426d85b7100e) (w 0x8fc3fe830b051e 0x1fdc64480748107 0xb040418801177a 0x1f543ad80ff03c2)) (q (w 0xb9c40786310c8a 0x2424182830b0c36 0x32c40b830d0ffe 0x1d604380351022) (w 0x2ef43fb8c89006d 0xac43ad88991002 0x7843ea87cb0106 0x186c173864501fe))) (q (q (w 0xc343ff83050616 0x32c40b80871212 0x35d201bc0351022 0x64c400808380a2) (w 0x15e4493411982ee 0x227c2808bb91b52 0x202c3668bb1094a 0x18cc40485af0856)) (q (w 0x20440658817006e 0x203201bc075006a 0x87408c88d50e1a 0x55c0a141198272) (w 0x17a42a68565101a 0x1fdc64483d51582 0x12942f288010232 0x2024215880b0d9a)))) (q (q (q (w 0xb040f085fd0c66 0x21c03a85af006e 0x24243ff80351022 0x205c186830b060a) (w 0xba01ac2e70196 0x8e40aa880314fa 0x9342fe8607046e 0x1042017c53704a2)) (q (w 0xc64252827f113e 0x376459440378d96 0x3418c803704fe 0x1d629482a2806f) (w 0x143a043c2f10b99 0x95c34e40cb8a86 0x50e0b388008233 0x2a3a06dc3c301b5))) (q (q (w 0x90415741679442 0x7863088264834f 0x1a3a0f2cc5f1001 0x27c01741f394d6) (w 0x22640898bea83ef 0x2002089c6270fbe 0x21e43d741c18382 0x24644598b9b12ee)) (q (w 0x111c3db87b51132 0x137445d85d108a2 0xf0c32a86270ace 0x88629785990c6e) (w 0x95e2b684511175 0xb4a008c0111b09 0xa3c11f8285031a 0x16400c8b76852f))))) (q (q (q (q (w 0xf041e9800b0baa 0xd4414285b7019a 0xc3411f829109d6 0x7f420c80788547) (w 0x1642ea806f031a 0x16dc005836f0a9e 0x234414280d3019a 0x67a153c30d047e)) (q (w 0x51409981c700da 0xa34078830d0972 0x516409830d047e 0xa3c0a280d701e1) (w 0x101c1518813054e 0x4fc0a087e90fee 0x288c5624145826a 0x2ea2151c0d71012))) (q (q (w 0xa4436586ef1452 0xa8c403841d1026 0x2024186823f0166 0x334069800b01ae) (w 0x107435588128547 0x98c3bd8a4c854f 0x32745e742dd847e 0x1df2199ccfb062f)) (q (w 0x20440ce880d0676 0xd6e44c83330d9a 0x6400f83cb0401 0xd6c3668ddf02d6) (w 0x2da432287cb0666 0x162435588130c36 0x1fdc15388070172 0xa8c3fe82c7027a)))) (q (q (q (w 0x334404800b0c7a 0x203c09a80d701a6 0x5144058ab7102a 0x164c66c828c803f) (w 0x8fc256830d003e 0x7e0a2880b026a 0x10ec1528c9b0e81 0x6a40d6814f0096)) (q (w 0x19943668811043e 0x5dc400850b0d7e 0xdcc1e8807e827b 0x1c8c09e849f0952) (w 0x186c5b486450faa 0x71c10482070c62 0x25845c3819f1026 0x203c11f826d051a))) (q (q (w 0x204c148828880ff 0x1fc1858035033e 0x1fe3fe823f0b6e 0x92414881dd14dd) (w 0xd416c805d1026 0x1b0209ec23f1212 0xdcc47081150882 0xf2c1e884670b86)) (q (w 0x174524807b0456 0xdca08ac0410076 0x5ae3e383d512a6 0x8c41528c9b0101) (w 0x7340d380eb02d6 0x654169811512de 0x4f4146803b0082 0x1fe3fe823f00fe))))))))) (q (q (q (q (q (q (q (q (w 0xa9404083cb0051 0x80c220850a8053 0x44445188e1038e 0x2403b83d1016e) (w 0xdca03bc2d108e6 0xecc28580b78cca 0x238447b82310406 0x1dc03d805d00be)) (q (w 0xa623982d10052 0x202401482a7100d 0x36401f80470072 0x4e43fb807f0ffa) (w 0x1ffc09b8699124a 0x4d40a2880b003e 0x1746f080a88053 0x142a03bc1c905b2))) (q (q (w 0xf441b98665093e 0x1e403d82030796 0x2a41ea82308153 0x201a03cc07900f6) (w 0x1aac409841d03ce 0x1ee00580d11012 0x202a054c07900b2 0x26c403407b80f6)) (q (w 0x6415d83c101d7 0x202c054807b13ba 0x1cc1b9407b80ee 0x142c054c66512de) (w 0x4464ee8063094a 0x2a408ac8e10a15 0x4440058093180e 0x16dc03b807b0762)))) (q (q (q (w 0x202c09a807f0052 0x1ff40a28699124a 0x1ffc09c87f7026e 0x24c0d34029803e) (w 0xe5c0f081cd0016 0xe3414b818d00ee 0x1ff42db85dd0e26 0x584350407b851e)) (q (w 0x14c1428909044e 0xa4147807b0322 0x1ffc09b81390fee 0x7e09a823f003e) (w 0xc8c67081f900ad 0x1d6c44c87bb02a6 0x1f543e587d10146 0x9a42b382c7043e))) (q (q (w 0x20443fe861b0c66 0x203448288151012 0x9434c826d1026 0x2adc2568cdb0236) (w 0xc343058801001a 0x35c1ff4029803e 0x45203dc01f001a 0x1dc048807900be)) (q (w 0xe4023803f008a 0x1eec02b85971a02 0x201c13482d10fa2 0x24943ff841d0c66) (w 0x204c40688091022 0x3434c813501ba 0x1ec25f801f004a 0xe4202bc80101ea))))) (q (q (q (q (w 0x2c4c23b8065079e 0x1ae416c8b4d11c2 0x28543068909060a 0x37402280470a42) (w 0x15c2d78bb10d9a 0x15e03d801f026a 0x15546a085530ddd 0x64c147823f1866)) (q (w 0x1ab423384d280bf 0x10246d886850d6e 0x2cc36e81611a82 0x17c2ee890905a6) (w 0x15c147860b0a22 0x940068135047e 0x22441354057803e 0x9fc185890905a6))) (q (q (w 0x378452f826a80bf 0x9411f851105a6 0x158a032c08b0e72 0x2bb435f851b0d9a) (w 0x34043ff4079801a 0x127c2548373180e 0x13f416985bd00f2 0x1ce402f80650502)) (q (w 0x8fc02b808b0126 0x1ec00f8025026a 0x17e09b87fe80af 0x1ec02b80658ffa) (w 0xf14265820080af 0x2e1416986cd09da 0x1ce4012823f0a22 0x199c360407980b2)))) (q (q (q (w 0x43c23380f30b76 0xdca03fc0590436 0x1b0433280910696 0xa0403f82d30b7a) (w 0x18c01a807700f2 0x2c49285b70fee 0x1a6409a81391026 0x129425f801f001a)) (q (w 0x19402f80d901a2 0x1ec3ff807b00ae 0x18e3f4880a80af 0x1084405407781ae) (w 0x7c00688131012 0x206202bc05700ee 0x202a03bc13f0276 0x271c4034079880e))) (q (q (w 0x20440068813075e 0x203440a82c70052 0x12b466d8057004a 0x7c0328079156e) (w 0x20d400540298ffa 0xb4c36e80e500f7 0x359c256812f0dca 0x1fe11f830d14f6)) (q (w 0x11cc6ac81e70015 0x66c0cb82d30a02 0x249411f8035051a 0x204c25f80f50d32) (w 0x1ffc09c87f7001a 0x7c02b813500fe 0xe3c03d407f8052 0x16dc0a087f700ba)))))) (q (q (q (q (q (w 0x175409a80f51016 0x29ec6b382d300c6 0xa403f8063061a 0x7e00f8057047e) (w 0x108c40482bb0a01 0x43a02bc0630053 0x1ee02c83c50256 0x99c1d180d30de9)) (q (w 0x8fc2f7847305a2 0x350420a407f80ae 0x2741c6830306de 0x15c03f80d7094e) (w 0x5044054057847e 0x8ac36d83cc80ff 0x2c01a8a73102a 0xdbc02e8643047e))) (q (q (w 0x35c04e838d0606 0x1fdc031801f026a 0x15e078805700fe 0x2a8c524874d0491) (w 0x16dc169851900ba 0xa241f883030166 0x8fc409835107da 0x15c07a801f026a)) (q (w 0x17603f87f700c6 0xb4c00c8b770509 0x99413380590606 0x8fc2db800b07a6) (w 0x17406980cd01ea 0x4d4031807f0fee 0xf4423380948033 0x16400a8b1d0796)))) (q (q (q (w 0x7f4005806f0166 0xc2414280cd01a6 0x2cc03d4015847e 0x33406982d30016) (w 0x3641544015802a 0x3d440382650b6e 0x166169823f09b6 0xac46768bc51021)) (q (w 0x16dc2f98265102a 0x3440780f5047e 0x37b202ec80105ee 0xf5440888370b32) (w 0x20044078817076a 0x1bc0ff808080df 0x13ac02c8809092e 0x17406c803f0072))) (q (q (w 0x205c17b8813001a 0x15c00c80150ffe 0x203201fc135003e 0x125c1a28e071942) (w 0x1bba02cc00d101e 0x202406c883d0b6e 0xfc325881100b2 0x5440987ff102e)) (q (w 0x15c07a801f026a 0x24644c740158032 0x8740bb81a90e36 0x203440082850a56) (w 0xfd43778303029e 0x16dc00583d30782 0x35c06980cd1012 0x3409c880f0ffe))))) (q (q (q (q (w 0x3d411f88130fee 0xaa200ac01500ae 0x64418185190a2e 0xb442db87ff100e) (w 0xd441f681390512 0x7c11f88130fee 0x5400c805701ea 0x2045b9874c807f)) (q (w 0x6a202cc3d50daa 0x14c410f81d70e36 0x20040a780591022 0xec02081910492) (w 0x2cc2db817705a6 0x203c14483f105ce 0x205c006835107da 0x7c09a823f1026))) (q (q (w 0x5400c805701ea 0x2f41e94015807e 0x1e411f80f113ee 0x6600a80650606) (w 0x203c40882c719d9 0x1b5440a88170ffa 0x6443268b4f1002 0xb9c00c88130512)) (q (w 0x8fc50d8079003e 0xe3400a806501a6 0x6600a806501a6 0x19ac1318de7033d) (w 0xe3401a881507b6 0x35c25386e707e2 0x1e4032823f01e2 0x204201dc019002a)))) (q (q (q (w 0x5dc4ac880d0eda 0x20544fd8ca113ae 0x35c5a788d90dce 0x201a01fc00d101e) (w 0xfb42bc80578836 0x20242c4805680b3 0x2d3c1ec82dc80af 0x144c006823f0af2)) (q (w 0x164066800b00ae 0x7c40b803f1012 0x204c00c807900ca 0x140200ac0150076) (w 0xa4440980f113ee 0x1b9200cc079002a 0x16dc00582d3106a 0x129c0998041040e))) (q (q (w 0x8fc146809d01ea 0xd4416803b81ae 0xa4440980f1026a 0x204a01fc019002a) (w 0x541488041905a 0x11e42c2862880af 0x22cc3dd811680b3 0x1f443ad87230c02)) (q (w 0x19143ea87cb0f92 0xc0c02c8d5b1022 0x201c30f80570076 0x18bc01f881508d2) (w 0x4d4409881701e2 0xa3c4008291003e 0x6600c80f5002a 0x5414880291025))))))) (q (q (q (q (q (q (w 0x5600c806300ca 0x236a00cc6d30d29 0x12d41b9401f8cbe 0x1b345fb4029895e) (w 0xfe423f80ba8077 0x1b2c13b403f87fa 0x16625b834c80af 0x227202ec07f0fed)) (q (w 0x18d4457406f801a 0x1fe3138cb080f7 0xc2045c00d17d1 0x14c410940318c6a) (w 0x24e36385de8123 0x1c2204ac5a50305 0x18bc6ea40a38a76 0x2ee31785e08153))) (q (q (w 0x962066c14b02e1 0x4dc17c40dd8c56 0x3ce2d0812481cb 0x346a087c5f712c5) (w 0x18dc37e41118caa 0x29e31380a6822b 0xd7a08bc64102b1 0x18bc460411b8be2)) (q (w 0x4ae0aa8c44824b 0x2002097c5250fb1 0x8a4400413d8abe 0x5160b088008283) (w 0x20020aac55d1001 0x154440041598ab6 0x5ae2aa880082c3 0x20020b8c2931001)))) (q (q (q (w 0x88c4004183845a 0x65e0db8800832b 0x200202ac0551001 0x594400405380a6) (w 0x66e147880082cb 0x20020d3c1b91001 0x63c400418d831a 0x64e0c98800831f)) (q (w 0x20020b1c1631001 0x6c4400416982d2 0x6460c888008363 0x20020ccc1991001) (w 0x6ec40041b7837a 0x67e0d0819e8373 0x8ba0b9c1a102e5 0x6842b041bb8342))) (q (q (w 0x6860d083e8837b 0x5ea0e4c6370ed1 0x1eac653417b8a62 0x50c27f41dd8596) (w 0x1f2c160850e83c3 0x5640f041f98dfe 0x7f62ac806083c3 0x20e20ffc6690885)) (q (w 0x1752100c6110166 0x2cc1b786ed061e 0x5040ca81cc8167 0x80e3628d7c832b) (w 0x81e178863b04e5 0xdca104c13d1795 0x1b546898a0306e2 0x3734297885e8427))))) (q (q (q (q (w 0x3442e83f90c26 0x86e19a846f10c2 0x13ec2bf854510bd 0x148c19a83f90c26) (w 0x11bc19a8b830436 0x88e2cd88688437 0x14b465f83770539 0x22cc3e588990b32)) (q (w 0x195431786450f92 0x7e62a081f8844f 0x1932114c2ef1a4d 0x37da115c28b0d5e) (w 0x6640f2422d816a 0x4ae174812a845f 0xd8c602832d0f9d 0x8c602887610e3e))) (q (q (w 0x5fc1778c490e41 0x11f419a84008493 0x2d04095825c84b3 0x225c36f82711916) (w 0x8d431f87310e6e 0xf7c423412b82fe 0x29e19880a684bb 0x165c3038abf0d81)) (q (w 0x225c48c8cef151e 0x40a132c17f0c7e 0x1f2a134c13701c2 0x23cc37f809f033a) (w 0x9ce5b08b78833b 0x5842708169133d 0x2edc125835482d3 0x5dc452427786da)))) (q (q (q (w 0x22cc51a87cd090e 0x4ca140c5991232 0x315a099c4150086 0xa3e4598b6715a2) (w 0x6b2149c1351b35 0x35040b641ad8e36 0x2e401183c082db 0x121c6a68aa08047)) (q (w 0xa5e5bc89b10682 0xd4414082e7164d 0xa4400a863701ae 0x1a72140c0610a46) (w 0x68409e429d9216 0x23d2151cc9f16ba 0x20403e8109021a 0xb5c13a86868103))) (q (q (w 0xe1c1c4824b097a 0xfc57c8bb3067e 0x2400280d917a6 0x1dbc64f855907be) (w 0xf7c139403f8d9e 0x11c0648840821b 0xf601e8b78808f 0xf200bc01b002d)) (q (w 0x8140cf401b8072 0x91c0688a1f050e 0x14c46ae81ac807b 0x8162cc8850835b) (w 0xdaa123c3bf0159 0x238c2b6807f1b12 0x47608e891284e7 0x308213ac37f0d35)))))) (q (q (q (q (q (w 0x4f45af42a5827a 0xbd42d28a54854f 0x14c40bf84f08553 0x15cc0ad84ee85a7) (w 0x15cc4f1815b8c4e 0xc9a16cc6270596 0xe0c19e42dd873e 0x160c00f868f07b6)) (q (w 0x2e742f5401f8cbe 0x63c69042f98b6a 0xa842e0418f82d6 0x299a150c3111b06) (w 0x6ec2f443098946 0x37ea0ddc5c71b02 0x31cc52b430f88ca 0x9e01381728623))) (q (q (w 0x5042f6417383c6 0x306a0f1c1590b02 0x1cc2193c4a51972 0x8dc03f80df0e4e) (w 0x31c4126407f859a 0x1e9c3d0873b0f26 0x178c64140df82ae 0x296a11bc5af1582)) (q (w 0x5be2c6816f0672 0x1c5435f83a9064d 0xfea199c4a507be 0xcf62bc83398202) (w 0xd2e1e785870bd1 0xdca1a6cd4906e5 0x368c1a6435b9406 0x12ac1b9434d9406)))) (q (q (q (w 0x16046b0435f99f6 0x5141cc416382c6 0xd960b2826686c7 0x14e0c880530371) (w 0x66c0c880d90dcd 0x66c16d836286d3 0x2fcc5a4840e85b7 0xd8e35e86bf0c1e)) (q (w 0x30621b5c2fd06e5 0x50c1c083730792 0xc421b7c6cd02b2 0xb7c1b984af08da) (w 0x80e3628ab50406 0x6e614181df0371 0x2112141c4af06e5 0xdca16fc6310c6a))) (q (q (w 0x8dc33e8311879e 0x1b342528b9f0c1a 0x151440842379762 0x7c3c0837286ef) (w 0xc3a1bdcab50d8a 0x992187c4a50d8e 0x104420a860f0682 0xe0e41d8381817e)) (q (w 0xbee363879b05f5 0x18c400a821f0f09 0x203c40288150ffa 0x90439e43878a8e) (w 0x35ec6ec830e8483 0x2ad400f8282871b 0x2902141c6c51572 0x2341b5438f846a))))) (q (q (q (q (w 0x23625286cd15b2 0x1b343e380b70d79 0xae455640b7894a 0x21cc101882086d7) (w 0xe4616087888407 0xe245fa82b1087d 0x11ec5db83f9013e 0x2ad46c38e00872f)) (q (w 0x11420b439b9666 0x194c08940459946 0x201403d82e70d82 0xebc05f83df0582) (w 0x205428087150752 0x140438a83a918fe 0x8fc0cd8364873b 0x1d1c1ce4365907a))) (q (q (w 0x188432287d50f96 0x103c5e883551876 0x202c16f850107be 0x16fc5cb439d8856) (w 0x1b0432286530f96 0x203c01a82c10c62 0x140431083df102a 0x31fc1ce883d073f)) (q (w 0x30ec208842b1016 0x103c5e883550752 0x2e2a1cec50107be 0x245417f87ff0676) (w 0x20143fe861b058e 0x31fc15d832d102a 0x15e41b283fd105a 0x30ec1aa83a9073a)))) (q (q (q (w 0xf7c2078bd10822 0x1c1c27f42ff8a02 0x5860b08d791592 0x199422180991725) (w 0x138428083df02c2 0x2640ce880c8133 0x20544088ddd0582 0xbfc1ef89e7061e)) (q (w 0x1f5439d8501105a 0x188440286350c8a 0xdcc047800a8133 0x264482821b02d2) (w 0x100c4168cb913ce 0x23e28082ff07be 0x140404ccddd172d 0x20b41d789e7107a))) (q (q (w 0x140404782ff07be 0x32e44f3833c811f 0xbfc047882d07be 0x360c394408f8a02) (w 0x65417c82dd02b2 0x29a409386b90cce 0xf7c19383330b6a 0xd3438a83af0736)) (q (w 0x5ac11b41618d9a 0x16c02a807c82d3 0x6540f1814d0d52 0x5841828909061a) (w 0x1b34199834d075e 0x1c5465c8d990086 0x5a41938a6908e6 0x8403e405587be)))))))) (q (q (q (q (q (q (w 0xdbc17c81a7067e 0x65417289c1029a 0x15409386670af2 0x16d453486b908e6) (w 0xccc0218d9906da 0xd340b48327110a 0x1b341d78cb90e2a 0x14041ef808f105a)) (q (w 0xb9c440881480ab 0xebc05f880500f6 0x1f543a38501105a 0x16e310880519f2) (w 0x279c1f98ddd1551 0x140441683df101e 0x1f243a3873b0706 0x201431a86450faa))) (q (q (w 0x188402a854b00b6 0x203c172826480b7 0x1f2415d86430536 0x279c16f8645100a) (w 0xd0463c88150c36 0xfec2318bb706e6 0xf7c38a8cb90af2 0x154416854b00b6)) (q (w 0x152c02a405b8a02 0x1f65ca880c80f7 0x2c40789e70131 0xf7c65c83af01a2) (w 0xc9c1d4839e811f 0x1d9438a808f0a0a 0xebc068800b00f6 0x16c41683df1972)))) (q (q (q (w 0xe1c408407b8a02 0x147c5db80b701c6 0xd403d82bb0af2 0x2c136876500aa) (w 0x32e41d7805b01a2 0x186c280882d07be 0x20b42808765102a 0x154252882c80ab)) (q (w 0x16e06b87fe80ab 0x204a03dc3c319e5 0x4f464f408f82e2 0xa2a071c8130133) (w 0x22f440b416182e2 0xa440b41698712 0x5a66fe8b8302d2 0xb9c17881611009))) (q (q (w 0x30a440680d5052e 0x1a641ef8bd9066a 0x2020b0c00d101e 0x10c1eb87f7041e) (w 0xbc4064806913a2 0x5543278171100a 0x16641e18161067e 0xf7c00684bf101e)) (q (w 0x5a4040c01b090e 0x2e0c5cb831d1022 0x38c49f83df1bfa 0x203a064c4451026) (w 0x32440881618a5e 0x326409800d01c6 0x22f407d84af1731 0x163c30240e3956a))))) (q (q (q (q (w 0x232436180290356 0x38c00688bd01f6 0x19fc125810c82d3 0xf7c47a8b97032b) (w 0x69e006893f033b 0x32622280c91026 0xbbc31f80c51ba1 0x189c16082350452)) (q (w 0x5c441e822a818b 0x37f440b88050357 0x23d43888bd9172e 0x8a43ff41e387be) (w 0x12fc03186270582 0x78c65487fe8437 0x78e47a809f0436 0x17440b820d0475))) (q (q (w 0x65c0b8810901b6 0x19243268d770086 0x35436c8d7916f2 0x78c25c84b70962) (w 0x3425f87110036 0xcb41ef8b971bfa 0xb0447a809f1706 0x644086401b8c4e)) (q (w 0x20a440e883d0356 0x1dc40c802d0452 0x6bc4104043801a 0x12dc25888291af2) (w 0x208c41280430972 0x2e5c5c1800d0036 0x27c6fe848707be 0x115431382c111ea)))) (q (q (q (w 0x204c49f8815088a 0x2c3c40b401b8192 0x10e409801b027a 0x1de46e81130fd9) (w 0x193c2438171100a 0xb0409e83df1bfa 0x1114021893f0caa 0x32440a801b1026)) (q (w 0x55c3c88b388037 0x183c0228d568087 0x35c1b086bd1b2e 0x116364800d061a) (w 0x2842064c18104e5 0x18dc408821f0786 0x42625b8b3e81b7 0x205c65481818ffe))) (q (q (w 0x10c40683350052 0x23d4196809f101e 0x341608dfd1706 0x113c4098807032f) (w 0x2b20d5c01b088a 0xb242eb8c130b36 0x1d4c3ab87df0f76 0xafc10f83c3150a)) (q (w 0x20ca056c537027e 0x1d5c3ef87bb19d2 0x304a0f1c21f0ea6 0x1d5c0f187bb0b36) (w 0x3440741e38a62 0x1b0c2408028841b 0x204a10dc65f01f6 0x23d449f422b841a)))))) (q (q (q (w 0x367c5c84237813e 0x213c09d81570c56 0x86c2b28b090562 0x216445e80fb1192) (w 0x111411b423b90a6 0x1b0c10d81f2846f 0x205c125c3df0cbe 0x180c202423b8476)) (q (w 0x2e3c1a0880d04a6 0x340de864f0342 0x34cc19684870302 0x23d43888811043e) (w 0x205411d8dfd1706 0x2b20c0c807088a 0x1124056c13f121a 0x21f441387c308a6))) (w 0xafc056423b8302 0x20a443f84530892 0x15b 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6287839156976330528628998995689493),(3,100066162565253),(6,2040039),(7,299617157098853695484477120517),(8,3099219652964123844614),(9,13577366650331427348521),(10,12281348129),(11,118211795296389),(12,1139543211977056444),(13,7932640436982947160104),(14,544755279439118145865691381904),(15,9445881522748665733172),(17,9187446939737511731252),(18,127008962437172),(19,887303695665373225),(20,140202699579596),(21,1153045213423575185),(22,572010483016966175),(23,59489200080769155095847803053544906772),(24,11437526295343385714695),(25,1139536065151549495),(26,105015642398841),(27,77078208559968937301237943),(29,9408924968811891450064),(30,69521167556555819269013545),(31,42208120932367788447174027178050379829),(32,2031840),(33,31133566403657354145243156),(34,77078208564470887661101215),(35,37222745120032257746624693468308176949),(36,896320791733747847),(41,55617340003327623834951720),(42,17114521721),(43,1148554810285105371),(44,118211392823431),(45,118209782145054),(46,15033565217),(47,10603470877),(48,136904768413748),(49,15033679905),(50,10604478497),(51,119860794851527),(52,38387564205356127059689489),(53,71946818278979343635815823866727645190),(55,1121518367436087502),(56,557140120071893146995522715793),(58,1603340847884836949),(59,4320673218782312668289961453609013),(60,15033663521),(61,111225861386504545709596713),(62,1026889442100944937),(63,309521884346505321572083163165),(64,1526545168395697214637116012993890476761984028093335380008),(65,3837202013051022475281),(67,113945944534690002662514741),(69,77380661420850671200747726),(70,1148557009375469783),(71,101717107474472),(72,13577312601638340780073),(73,9408979014206778236980),(74,38387896246749454301323311),(75,1139534965237276850),(76,139104932995112),(77,2031701),(78,968361341596360756),(81,4612194980717195272240),(83,4612140928722553610269),(84,38388007003782237519675484),(85,314473947989642491072568983582),(86,345766764795914922895037091560513979359252),(87,120960574529683),(88,117107988783156),(89,631411988735849494144059744308),(91,9408924968811555815614),(92,117107988668468),(93,38388007003782237519675452),(94,116558702747783),(96,563012082606514193),(97,1026937822962147460),(98,309516142760500876927945662492),(99,391843407708020765),(100,3434484920534732911179818839794505888987144210),(101,126038375570805974517588009),(102,9445881507354093265041),(109,594249606863909745847870144553),(110,4169459613248996679725),(111,888905331254898457229746675753),(112,23576857594774246954082331),(113,9408979025202968756439),(114,4686017987455299608605),(115,783720903834050715),(116,4612122901679660310548),(117,2031828),(120,1753209),(121,38388006967750691788636218),(123,1031427681042202664),(124,111232981829720296198225965),(125,1148557009912316124),(127,37783396506504934216425501),(128,8302030245799030014100),(130,54504960150234700186573878032135684102),(131,5152358512251890425212172022489141),(132,8449613206687674048671),(134,1035946126090616966),(135,886442145340542829720847048774),(136,115464222261430140369600559),(137,1032506375812097156255091974197),(138,945894393560867997995703713862),(139,4612077861835095932959),(140,2576168112700828914875934930763838),(141,881489780646695517812570234948),(142,2454463750953809590510124739584023),(143,4169459609947844452384),(144,139103053660317),(145,8377402724799867251619418779992086),(146,314473344264683521396938883134),(148,77380587588826834210037920),(149,93393688993309356171108393),(150,68010157743385838343037070),(151,455617248347862558440222941285),(152,139103053717710),(153,69521425950588288814538902),(158,136905372803112),(160,132503030833192),(161,125905154768936),(162,95118829191208),(170,136904835899432),(172,132506789388328),(173,107599010100150317097590829),(175,71946818246792297967018685369199771652),(176,15435964521),(177,1085494519158644776),(178,90718635196456),(179,93997819861729392307134505),(180,77078356174451174844629045),(181,132506789404712),(182,64987621946024667106132100),(183,1130529414310109317),(184,136901614297128),(185,42540427889220429376047691204699529257),(186,114859316620756203868667949),(188,9408961002007292469438),(189,172884213976875017562918399795935517581332),(190,49183545358258336129383385634940534788),(192,2776769484015493714113772322830846092739158036),(193,132503030603816),(195,4686022490505305563183),(196,42540468503563585627910612355464724636),(198,100617059360808),(199,1085494518957334568),(200,100616522227752),(201,127005875298344),(202,69521167687145365189984309),(203,616560638417257468646096543785),(204,136901613223976),(205,101717106917416),(206,8486493184036210704437),(207,1035923583015108649),(208,101717039816745),(209,8523364151434700537988),(210,38388006967746293205024828),(211,9187469458833347977269),(213,7932662967625736495157),(214,314470925933343347038734303240),(215,38388006967746293205286972),(216,101716034101288),(217,114859316629765052525092893),(218,123709756727446),(219,8560118009300832780328),(220,472950223541218124266982146088),(221,2854841154338435447385114712755921550065139753),(222,1080992019110461481),(223,37783101291044113199169589),(224,8560118003803140194344),(226,220455974060076),(228,7748194943147648823081680679305247),(229,103915594154037),(233,38388007003780588386484328),(235,124826276857169123924754470),(236,940927521831035346569444827156),(237,1720444884227964975),(238,63144333707500738232306340074820542472),(239,12819341489),(240,8892362092100639424552),(241,436943164452586984370200815823245619306516),(242,136904567095336),(243,123709353599123),(244,1445734652807331944),(245,122060220391571),(247,113945944480637461352546351),(248,14094708658021262041135),(249,633901773896658352168087757010),(250,1013431426824708302),(251,59489200162474104752176152275830800425),(252,64379912125497863817306153),(253,9445872501804441968828),(254,1121528813735829556),(255,8191345281055680061594),(256,1130498624762978356),(257,631422266228859393751405854748),(258,765085332285332756179924254773),(259,1396185707164614678),(260,136905372737576),(262,2039910),(265,9187564039927511048352),(268,933473892936837314568285249577),(269,77078356174456122982981789),(272,38388006967746293205311541),(273,13577312604388730921039),(275,172884214037729677036866542886198855761951),(276,35061062625840209923923988),(277,983142),(278,999917329071710357),(279,136904566013992),(280,38459999285591145650704896277840824144815255265297),(283,118204010307605),(285,2810232856133512669195634481434672182604406804),(287,12282388532),(288,1017933926738911284),(289,12013690932),(290,5192923322692636696752211268649013),(291,307043285919019038964047265836),(292,34155954825238614974472223),(293,631425893781194099072488349853),(294,1387141674136010772),(297,31133566403653505653219348),(298,9445746390018483814557),(299,2576175539736601690325922725101645),(300,1031441426414805140),(301,8412674679794732081300),(302,77380661434350473490129109),(303,103916265185332),(304,8449599697538059485390),(305,846777896961876020),(307,828760198978109492),(308,47189460025189667374672633244995002388),(309,846777896022474804),(311,1396149973036613654),(314,33853944789828779494457388),(315,69521093886685212860186677),(316,13134644792563942072388),(317,8449599697538193727694),(318,9335083945472898539726),(320,5050852360840381533085078569517104),(321,9408979020803177168948),(327,1022603457747123634779745738814),(328,136901614297140),(329,57127685373383396863836222),(330,9445881522746920943823),(331,532378597727203238605038067774),(332,136351858475061),(334,38387896309803694757904416),(335,15301812329),(336,5192923331761425220945029906153630),(337,1139547611097120821),(338,1139547611097137192),(339,1148554810351878184),(340,14093884498194169913391),(341,11363739315200122454036),(342,124258908332187),(349,1013428127953821748),(356,11363433064927097757716),(359,1085494519158989007),(360,117108525670452),(361,4685981958108659228713),(362,633901168695811224612172939479),(363,9445872508950931685533),(364,37783433336941040000999469),(365,1139511322648936488),(368,9187564039927511089359),(369,623988277066311086771828523061),(370,9408969982263881269300),(374,9187564039927376830671),(381,77078356133924276428005536),(382,1139543211977195725),(384,1612420065151197271),(385,105015642783903),(387,140200551743647),(388,9445818456959310553295),(392,1085491219885859022),(393,224851335888900),(394,139650796011678),(395,9445881507353959063697),(396,140204444491960),(397,13245334270803194994789),(398,1139528917520195718),(399,7708226811039982191973114246176801),(403,9408875429215654789326),(411,3121473),(412,1013427028241268884),(419,16107307089),(420,9445881516149850865823),(421,77380144857960215316136109),(422,9445818456958974992544),(423,15385147558008749203476),(424,1121500773102043188),(425,140203169374423),(429,77380144799409572540940448),(431,77379554494589265062920351),(433,9445881510103007027390),(435,12839492374438441811996),(436,968374534258720808),(437,14020088509750529450037),(440,136904298946775),(443,16107118697),(444,500916249433740749382464930390936947884073),(445,9408979020804720877620),(446,14020088513050675093573),(448,8377266582831490986025017424551959),(450,1139547610023682263),(453,14228693133),(454,1148557008301645974),(455,11363757329598632009769),(456,37783433390979284707196964),(459,6247608631150315877753205851349045),(460,846777897297674292),(464,1153045214430617760),(465,6789226065278165745716),(466,68010194853064910488985750),(469,9445881516150522241184),(471,1148541614467752086),(478,314474553374966073163514363964),(493,139100905914420),(494,14757823148216879308818),(498,68625898509699940230862837066196910183),(504,828762948495392820),(505,1387177408398270484),(507,10603716663),(515,10469777441),(521,1139527817807241268),(531,16644751480),(536,8892375605649576943782),(537,1148557009375043636),(538,9408979020803176914996),(540,824246153117745284),(559,1441255792191021088),(560,828762946817654836),(562,139103322218702),(563,123709890871453),(565,9335174030109158121524),(577,1135030266232430748),(580,125358620958772),(581,9445872500154502996125),(582,14093884496543895789647),(605,9445881516149313994911),(614,77379554481081215698051217),(621,7859141735599918260276),(623,224307217989731),(627,8376944686985294753913264056713253),(629,1121500773101920308),(634,1032508491542867359161358131241),(635,9335174023513430991036),(636,1049455825259896980),(640,1736825),(646,7261652348468857451956025294110743),(649,1753300),(650,38388006981251042021474335),(652,8449437548707335872564),(654,224858516987950),(666,1013428127752880263),(693,77380661434356520065622188),(700,117107988676660),(701,1085497268072390852),(709,1387155418165714973),(712,139104932921569),(714,76473819184913245789143092),(724,287236245253572983264370827300),(725,38085295888475773427105836),(726,77380661434346622581719092),(728,77078356138423477672861748),(729,85767611654165),(732,77380144848943670346776751),(741,4237628892841830226480252541472067797706653756),(742,113945944534690002662572085),(759,14363033721),(762,314474552710793190325012996128),(765,1720444882952806462),(768,3416421),(770,860291444220592181),(772,4685981958111746252841),(778,596757225156310956348273844374),(812,4612240023311276949550),(814,14093884494344268242975),(816,1153060607929049303),(823,9445872508950931685428),(824,5111763974927156791759565879345288),(825,140754199961652),(828,1711436585126035516),(829,1121528813467394100),(832,1396185707164614694),(833,7859236321088033054773),(835,7932924208295196221575),(843,116558701961237),(845,33853944789819433645621292),(849,4685968442362444513312),(851,959370087072161844),(852,68916630976850957016530997),(853,1148554809278128180),(856,8301759959442106073109),(857,10604240959),(861,9445881521099196784812),(879,3481897),(880,8449568153646620778548),(881,309513120224685469469543284740),(882,549700692219197856098387468438),(883,828762947891413044),(884,222652312633348),(885,1441220602986995729),(888,31434358976484018573541393),(889,3514653),(891,15237542063728671211558),(892,1085494519158644788),(893,990909030104014900),(895,1693419988264484965),(896,116556286443604),(897,933445177628180507861923258416),(901,3547421),(903,11363464594522804396052),(904,117108525670534),(906,122060220833990),(907,10920927384338698674184),(912,1396163716931960863),(913,3547433),(914,34155954712645874571542550),(917,368943914808284803894631276576),(918,222105241501740),(919,224854020571180),(921,1031445275242373253),(922,4686035998005652791334),(925,3547445),(931,3547447),(932,8523395679382683246727),(933,28715161434176124608938005),(935,11843278096073809510408),(940,4686036006804967055413),(941,3547457),(945,3514697),(947,3318109),(949,127243944051482240049889330),(953,21104030033898921319984609404047835165),(954,3449189),(955,68627683121558699099494753616242483238),(956,59487313999912299240833095701996822626),(961,192968183365676),(963,63144333707500738232306340074820542502),(965,3514721),(966,7748821399743546596138310986858551),(967,9335137992516717682876),(969,126034354072493372836585513),(971,9335083949321189236886),(972,3137895),(973,9445881507353758130336),(975,31133566412661803815411720),(977,3449191),(978,3481959),(980,1753185),(983,14093884498193834369086),(984,38387859407305048609521695),(988,1139528917520121977),(989,3481969),(990,38388006922706995309355049),(992,124826092412252981700476978),(993,138548934582325),(994,6247269378149671555080554283057156),(995,1148550411231813822),(1006,1126024165952250003),(1007,3416373),(1012,10603995169),(1013,38387896273771601955577897),(1017,2576145825246059586599376893771807),(1021,37783285573811974187565088),(1037,15385147560757058314260),(1046,1835129),(1053,93696104915636158239940630),(1054,118209782145156),(1055,11363739314100409442324),(1069,93091568025197764837515309),(1080,1837538473331490847),(1083,131956831232041),(1088,1148557008301646014),(1094,14093884498194169839678),(1095,14093884498192760234015),(1099,3383607),(1100,3416445),(1101,1071984270166614182),(1103,1153061708313116883),(1109,138003474981012),(1112,1153061709319733421),(1113,3383679),(1117,2576175539736601708340871393149008),(1119,943345977527278481473954160721),(1126,140204713124072),(1129,2892097),(1131,15827743316089871400992),(1132,1013428127752511638),(1134,1720444884831944759),(1135,4685896366076239069216),(1137,37783101318059662709833774),(1140,12987512183940916576288),(1141,3320765255823988736044),(1145,4464580473187998277652),(1146,120960709206164),(1149,139102516387987),(1151,121510330744989),(1153,9445872508949925167261),(1154,131956697145449),(1156,140200551833772),(1158,34155880916661280966967316),(1161,36574359997418663529906208),(1164,3383655),(1171,981901830849675412),(1174,38388006967746290587664416),(1177,309521886338902304169849552916),(1180,9664012297),(1182,136901613240372),(1183,1736801),(1189,11363716799950899028004),(1193,62871706505693199774892168),(1194,1396185707164639270),(1196,1121496921522806845),(1199,14020088509750731038780),(1204,4612235521360111583261),(1205,35061136435334504106983456),(1206,35061136435334504106950676),(1209,4612235516959112167456),(1213,4685981958111276490793),(1220,1157562001888608368),(1221,1396198906136027189),(1223,1612345298226176038),(1227,1720444882952634419),(1232,1711436586065690677),(1235,15790975927630359339028),(1237,9335174029560744943764),(1238,1720444885033213983),(1239,14020097521898996146268),(1240,122060220833942),(1242,314474553079800153585719427120),(1247,8302025743298712887456),(1248,118211795779732),(1252,114859759342613977125863469),(1253,38387859407305049414828063),(1257,2576175540341064627155384631164976),(1258,9445818456959444705440),(1260,139650795937950),(1267,1040455223410835663),(1270,9408965514403012599967),(1275,1013428127954034847),(1276,2393604140929220610521119093817382),(1281,9445818456958974943392),(1282,9445746390018416697501),(1283,9445746396616157536401),(1287,8855473099851636269140),(1294,108203214782563847118708774),(1295,968375087236694163),(1297,9408960997608440193181),(1299,1153045214563803169),(1303,108203214782563847118823462),(1304,1031448024021835924),(1305,314470925933343354736590790688),(1307,111225861386506744732450857),(1308,131951059410985),(1309,140204712927451),(1310,1657393389933207569),(1312,11363757328498919055401),(1315,14020097521899197399100),(1320,115461677007078480159907902),(1321,9445872504553489522901),(1323,9445881516150320717996),(1324,4686035992507624718367),(1332,1148550411231920335),(1345,13208364209366676987945),(1346,1441214007192395808),(1347,1441220607818833937),(1348,1117018059497611305),(1350,9335137992517186986129),(1351,108202698242201285109932073),(1359,9335079445721427624140),(1370,1148557009375387855),(1377,107598678076773038438522948),(1378,2031703),(1381,1441221708136013856),(1383,7932955736241568268447),(1386,1720444884563640379),(1387,76170591758968490734878868),(1388,1148557009375469775),(1392,77380587539285588571758798),(1393,9335174023513430990996),(1395,7748194939218307931000001173766188),(1396,31434358922440823179313160),(1399,28715419661567709145317420),(1401,11843381719552337100862),(1404,1026937827122905220),(1407,38388006981251042021662752),(1408,77380587633869974691758132),(1410,1824027674583752780),(1411,1720444884832075831),(1415,140204444623080),(1418,111225787599528250737033264),(1425,14020088505353087230043),(1430,302206466937805720125092042900195741319176),(1433,1148557009375371469),(1435,4685968442361504858143),(1436,13134545706772720951337),(1437,1441176622521909277),(1438,13134644787616005505101),(1447,139104932864184),(1449,9335178533710866424028),(1450,1139547611097506017),(1451,9445872513900143747292),(1452,631424987086797864001653383302),(1454,139104932995256),(1459,14093884491596093440062),(1468,118211795796118),(1472,38387859407305048609513501),(1473,120960709206212),(1479,968391031162069127),(1480,107598678099293235598630948),(1482,563012082606710825),(1483,120960574963845),(1485,1711436585125765173),(1486,1153061706769506511),(1489,1139534415213011140),(1492,9445881514501254660255),(1494,4686036006804967432279),(1496,1148550411634614491),(1497,118211594543254),(1499,117112082899092),(1501,1148536116775346326),(1504,1720444885033271351),(1505,140204444549345),(1506,136905372737720),(1509,136905372795105),(1510,38388006967746290453504048),(1511,9445881507353287975057),(1513,122060220833927),(1514,1139534415213011077),(1515,9335137996365948010660),(1516,118211594215559),(1519,1396185707164639254),(1520,139104932995301),(1528,9445881516150320914622),(1529,138003609215111),(1532,136905372770529),(1534,9445881507353288368288),(1535,1441221703773904944),(1536,9408852908469007302810),(1538,1333122667058069521),(1541,1657386792662138897),(1545,13577312605488242360361),(1546,1711436585126035509),(1550,855785096552194183),(1551,140204713124024),(1554,1139534415078768836),(1556,1144037465621373086),(1560,38388006922700398239588400),(1562,8191322743814277611670),(1563,31131795439656287464644612),(1567,9445872513898734149806),(1569,14020088513049064284205),(1579,124826276857169123924820030),(1582,4612091385279905505326),(1587,13872514559911377379369),(1589,13134545706773861802025),(1591,1441221703773716511),(1594,9335137996365679403184),(1595,1139528917520195732),(1596,1139534415213011092),(1600,1126026365982359730),(1602,1612349146651205719),(1604,132503634845841),(1608,572010482547023901),(1611,38386900045993434027507756),(1614,123709689569425),(1615,139104932995304),(1617,126457663250599),(1619,14020097521899533074492),(1620,572025878662783007),(1621,2031713),(1622,11363649245956354228265),(1623,38388006967746290587762736),(1625,13577312604388730732585),(1626,1441214007326769193),(1628,1148541614467727495),(1632,4686036011203080994878),(1633,1441220607819104301),(1634,30829748429675369062522886),(1635,222109872152620),(1636,4685909896117984157740),(1637,9445872501802562715780),(1642,13577312602189103489072),(1648,1711436585663037499),(1649,11363649242107258052628),(1650,1387164214124453908),(1651,9445872508949924913213),(1652,1387137825308483604),(1654,38388006967746290587762729),(1655,108202919607636518030991401),(1659,14093884491596093415511),(1661,9445746396066267529375),(1672,13208332683068834242601),(1679,314465485176778209904411656236),(1681,9335137992517052792977),(1689,4685981958111477760031),(1690,14093884496544902553647),(1694,1139543212379906212),(1695,4686036011203483729982),(1700,9445818456958840709280),(1701,126456051982423),(1711,1044961022799651021),(1714,1031442526463230085),(1717,32946770778245046251143196),(1718,14093884498194371297374),(1719,911231467998003576728762228781),(1724,1031444175731146949),(1725,1148557009174143191),(1727,8458398706495536010598005502025769),(1736,38388006967746289648009247),(1740,126457864577158),(1747,37783285573811974187515926),(1750,140204444623077),(1754,11806488217657130016797),(1762,9408960997608909955229),(1764,37783101313557161385992224),(1765,1441184868859109393),(1767,120410952949910),(1769,11806479219254102499369),(1774,123709890928846),(1778,4686036006804967432262),(1779,1040453574142976132),(1785,4686036011203080978492),(1787,999917329071644804),(1790,122060556394709),(1794,1657386792662114321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11140cec00d0339 0x2b5416488ea84cb 0x1f7c1dd84c103b6 0x1d443a981e31166) (w 0xafc09f832b121a 0x207c10f84530892 0x18dc1328853141e 0x60411d8169015a)) (q (w 0x6ac00d8445046e 0x2b61158813001a 0x60640b821b1019 0x2162056c4250159) (w 0x220a0edc85701c6 0x240c30c828d0d6a 0x10c12982b10466 0x78c101887483c7))) (q (q (w 0x3645ec84e3067e 0x27c00585590342 0x2bc324864d065a 0x37f45c188f5172e) (w 0x344c481db07be 0x13ea057c0f50b92 0x2d5c3068bd7004e 0xc7401f82a2804f)) (q (w 0x12fc40a81db900e 0x2b422280af0d32 0x8ac00d81ab1026 0x2b60bf89548037) (w 0x204c00d8445034d 0x15642be80268037 0x12e402240278d9e 0x6e212801a808b)))) (q (q (q (w 0x31e41a6810b0f1d 0x10a057c863109e 0xcb419f809f19ce 0xf7c5c188f5172e) (w 0x1b3c16b81c7004e 0x71c01380af100e 0x1922013c6cf05ae 0x1b3c01380af827a)) (q (w 0x2e3a013c00d101e 0x294c0d0827d074e 0x34324864d037a 0x18c59b882e834f) (w 0x219c084821f0b32 0x21ac24386d110c6 0x1c4412581a70da2 0x203c6fe8b8311ea))) (q (q (w 0x202a0d3c807001a 0x6ae272824b020e 0x6ac42681bd0b21 0x69e00681a709ca) (w 0x202a0d5c10710c5 0x11a0e3c1550b22 0x3746638297107a 0x6ac43588670b32)) (q (w 0x1c4412581c7020e 0x203c1ef88f5172e 0x129407d4047801a 0x69c023880681bb) (w 0x19b41b38767004e 0x9e07a801b088a 0x11e4058bf91019 0x148c0a58c050ff1))))) (q (q (q (q (w 0x2f2c36a834d0dbe 0x10c12688650e6e 0xcb404f804702ae 0xb040068b8311ea) (w 0xdc41884047900e 0x210432a807681f7 0x121c5e5817110d6 0xf7c6fe864f161e)) (q (w 0x11c403813d0582 0x20440d7880e808f 0x205c24382c1101a 0x128c24e84a51af2) (w 0x346fe8b831016 0xb540454077902a 0x15c25284cf173a 0x1dc40341a78d96))) (q (q (w 0x9c023c815008e 0x205a013c01b088a 0x1fdc0ab86f105ee 0x136409a880d0ffe) (w 0xf3c502802b0562 0x2641b985231206 0x2fe417683850b22 0x1de36780e31016)) (q (w 0xbc444b898b051d 0x6ae00d880a81c7 0x1fdc3ff82f700d1 0x117a034c5910a46) (w 0xb543df86930eb6 0x133c09a83b51826 0x13940de41af89a6 0x6bc2438068838f)))) (q (q (q (w 0x148c1c2800d0b32 0x1b44503848b0b22 0x71c0c041e39022 0x6062c8800d03c6) (w 0x201470280e30f69 0x148c2cc880d0fee 0x37440b41c78b22 0x5c40aa8811038e)) (q (w 0x1b442c88a070302 0x203c03b81ab169e 0x1de006801b088a 0x2600680090079) (w 0x26d44e983b911c5 0xc9201ec5990c6e 0x25ac2fe80dd95e6 0x20340ab87ff05ee))) (q (q (w 0x121c160862d0caa 0x281426c8135102e 0xdcc1e7803b099e 0x2fe417686d506e2) (w 0x191c6af4181888a 0x26fc6518067186a 0x23640da84150c26 0x1344269800d01ae)) (q (w 0x30c440741c7894e 0xdc464e8a39100a 0x129c268800d038e 0x210c1f287b4838f) (w 0x2f3431b8c1305ce 0x14c410f859919da 0x20420f1c86f10da 0x71c0f14203972a)))))) (q (q (q (q (q (w 0x13441da82c1001a 0x51c1018817094e 0xbdc67641c79b8a 0xb040f1c8110ffe) (w 0x71e006880f038e 0x205c0d3c00d034d 0x11140c081c70407 0x6ac0138077102a)) (q (w 0xbc417b882a804f 0x1954407863701ba 0x121c09a88170582 0xec2678a0509b2) (w 0x19441b98171079e 0x4f417686d506e2 0x26fc65140dd801a 0x5c406b8c35082a))) (q (q (w 0x20120c0c4a7001a 0x37440881c78eb2 0x3440781470302 0x86e0b888048303) (w 0x1ffc40682f70349 0x20443ac821b03ca 0x604407821b8582 0x37410180dd001a)) (q (w 0x1dc40a81ab004e 0x6744034027888a 0x171c644834a80ef 0x72c0dd8663039a) (w 0x160c1e7801916a6 0x5a400682ed06e6 0x30fa06ec3850da2 0x185c6cc80490d0e)))) (q (q (q (w 0x133c20884150c1e 0x1b4400684a701ae 0x111406e88108093 0x6bc2438a3281bb) (w 0x1ffc2cc82bf05ee 0x3406e880f0ffa 0x164429183850da2 0x2d3c0d0804900ca)) (q (w 0x20540b48817088a 0x3ea024c80b088a 0x12940d384cf05c2 0x11643fe40dd8d96) (w 0x1cc42c540498092 0x20443fe880501c6 0x5c42918817101e 0x20545a785910132))) (q (q (w 0x111440580dd001a 0x4bc41040fb8092 0x20740b880d703ca 0x824412821b0eb2) (w 0x3ec22c88231052 0x1dc40580dd0092 0x9c006801b088a 0x1b4c085834c8037)) (q (w 0x204a013cc790f1e 0xcd429a401b8036 0x3ee4ec86048093 0xbf4330830906e5) (w 0x2ec41a9412f8da6 0xec53483cf06e6 0x18dc2cc81188077 0x5a6110880c8233))))) (q (q (q (q (w 0x9ea0c0c2cb0e1d 0x126a0d3c49d0946 0x39c00e41ab8686 0x39e25a8bf0803b) (w 0x2ecc6e7813104c1 0xa5409841bb87be 0x1d446da41cb83e6 0x3820f9c2bf01c6)) (q (w 0x40c2638b3b076e 0x1bcc3c5875305e6 0xafc4d3881b01d2 0x123c3f940e1827e) (w 0x121c46b40e98276 0x291c19b8dd28207 0x192209dc2c105ee 0x2041fc420382aa))) (q (q (w 0xc7423f822d016a 0x34408816118ee 0x2eca040c3df1026 0x7cc098880500b6) (w 0xf7c04087fd033a 0x344088161101e 0xf0c074893f1026 0x344078811102e)) (q (w 0x5a2040c01b1026 0x20436c88150406 0x344078811102e 0x72a040c4bf1026) (w 0x24fc05ac65f07be 0x20440986c30406 0x8b46b2800a82d3 0x1fa425c81eb17a6)))) (q (q (q (w 0x43a0cec4bf00f2 0x12e433b87150682 0x1cec3ff82e70fce 0xfcc114896d0f42) (w 0x189c006880f069e 0x1ffa087c2350582 0x2f4c062800b019e 0x35e401480f51766)) (q (w 0x35941fe8bb715ae 0xf7c0ce810f013e 0x3440784bf07d6 0x201449f80c5902a) (w 0xd4c00d81e5011e 0x34407852f0102 0x20640881691026 0x1c4402d82690ff9))) (q (q (w 0x20140b88053021a 0x53c10782150fee 0x2c5451e822307e6 0x1eec04f815b1722) (w 0xff439d870b0eea 0xcbc3f387e10fc6 0xb040df8c15065a 0x13742b3880707be)) (q (w 0x189c040880d084a 0x14bc1e18169102a 0x3400d880f1022 0x16400540539026) (w 0x33e361825c8103 0x16c0dd410f86a6 0xb4c07488050ffe 0x56e408800d101e))))))) (q (q (q (q (q (q (w 0x340ad810f102d 0xa3c173877882b7 0x3a43da805b1232 0x6842cc863700f6) (w 0x193c46684dd102e 0x21dc0ad81bd101a 0x20441e1800d101e 0x36c6648cae80f7)) (q (w 0x22ec2b7821f0582 0x203c43b881704ae 0x189c40883c3001a 0x9da06dc07b102a) (w 0x56e1b98b8308fa 0xf7c5bc8bbb1af2 0x20120b4c00d06a6 0x341a98877018a))) (q (q (w 0x18c160872a818b 0x204441e80d71aca 0x12fc06d8169018a 0x205403e807b102a) (w 0x14c49f881100f6 0x41a029c8130036 0x18e405859102aa 0xd4c36180cf0169)) (q (w 0x1332031c00d00c6 0x38143fe87f708f2 0x38c39887b50b16 0x554047880d100a) (w 0x16445a786d10b32 0x205c0b0880706e2 0x18c006880f1016 0xa82031c81300a6)))) (q (q (q (w 0x35ec1c6820b024e 0x202c32f82fb1102 0x1b0c60f820302e2 0x204c006881100c6) (w 0x22fc45d406380a6 0x159c4d785990c6e 0x1ffc17b87ae80f7 0x20143ed89f71166)) (q (w 0x205c1608759148e 0x189c006880f1016 0x369a03ec811102a 0x201409a82e70c7e) (w 0x5c405f879b06c6 0xebc19384a50d96 0x34407880b0632 0x18c03e83df102a))) (q (q (w 0x1f6409801b00a6 0x20340f28171038d 0x203c40b816100f6 0x2054313800d0036) (w 0x23e408881300c6 0x80c4068331037d 0x203c40588070d96 0x1f40478811001a)) (q (w 0x204c00d8063102a 0x5c40f2406380a6 0x11c40d38df680fb 0x7d40d3408f97aa) (w 0x1cec01740b58946 0x24cc3d087e702a2 0x189c32a834f0cee 0x1d1c41d8804818b))))) (q (q (q (q (w 0x19dc6b287e7107a 0x5ec3138655013e 0xd043fe8815059a 0x1c542398471017e) (w 0x204405a8dfd1362 0x3440786371016 0x18ac03d8814819f 0xdc4067880d020e)) (q (w 0x203c408880b102e 0x18c43b80530036 0x1a8a03dc813001a 0x119417b84cd00ca) (w 0x129c25180690ffe 0x344078599090e 0x2a12034c8130da2 0x135c09a814903d2))) (q (q (w 0x19e06b841500ce 0xbdc4b686030539 0xafc03387ff00ca 0x11e423a85b30ffa) (w 0x21dc3688069035e 0x18dc2cc880b06e2 0xb4c402821f0c5a 0x34407806300a6)) (q (w 0x4ca033c8111026 0x16c35884a705ce 0x4ec06281e3195e 0x201403388150582) (w 0x201c31682d3043e 0x203c408880b102e 0x18c029801b00f6 0x202a033c813001a)))) (q (q (q (w 0xdc0d0405380a6 0x129436583630c9a 0x18c0338053001a 0x7ac00540379026) (w 0x2ad4599837280a7 0x249c0038bba80c7 0x341a983df15f2 0x39c13f8bba80cf)) (q (w 0xfca034c6c90c9a 0x1cec0358bdf010a 0x61408987e70e7e 0x195411a82f1148e) (w 0x201431382c10e6a 0x193c04c8171102a 0x203c2ac84e507be 0x24fc5fc880b001a))) (q (q (w 0x1ae5fc88171016 0x373c5d9810902b5 0x1ffc02d89b116f2 0x327c0d088151952) (w 0x156400683df0c9e 0x202c49f8bf91016 0x1ae5fc806b102e 0x1f142468b3d0e95)) (q (w 0x1cec3ba815d0bf6 0xe443b581850fda 0x61c08987e70fc2 0xb6411a82f10e6a) (w 0x20141608655148e 0x193c04c8171102a 0x4f420183eb07be 0x14a426e862b0c6e)))))) (q (q (q (q (q (w 0x1ee49f800d101e 0x203403d82091015 0x1da03dc06b102e 0x1de1f5802708e2) (w 0xfac4098473008d 0x324402d810c808f 0x76c15187fd007e 0xfac40b8037001a)) (q (w 0x249a01fc4bf1026 0x16c04f8dcf1766 0x32a440289330ffe 0x205416087bd0caa) (w 0x205c006880f007e 0x2034315807b02ae 0xf7c00d803700d6 0x14543ff403f9026))) (q (q (w 0x68440a87c313ee 0x2f1403b8047026a 0xfc40586d5069a 0x2034315881700f6) (w 0x6c409803700d6 0x1a5c67187fc807f 0xac0a5835a808f 0x202c1b886d5008e)) (q (w 0x1cec60287f7127e 0x201c635879d0e46 0x203429b8157007e 0x6c035807b101e) (w 0xae01b8813001a 0x3843fe847d032d 0x121c405809f06ea 0x1bc193892706e6)))) (q (q (q (w 0x11403488150ffe 0xd4c09e81a100c6 0x341ef8b0f0c9a 0x11649f803f8d92) (w 0x1bc43fe814b0fed 0x4d40ab82c1014e 0x148c09e881505ce 0x2340bc8213101a)) (q (w 0x202c2528bf9161e 0xac01f8807008a 0x6e01b88130036 0x19545238d6b0ce9) (w 0xde0c986148057 0x3b201fc41b10a9 0x199460082ad0fba 0x6c3d4404587c2))) (q (q (w 0x2d3a031c80b008f 0xde451b406982e2 0x1ae10f859919ee 0xca03bc8b10ad5) (w 0x1ee36888050406 0x205403d81a1169d 0x83203dc01b1026 0xc5c3fb4085838e)) (q (w 0x15c101880d0182 0x31c40b87ff0d96 0x452042c085100a 0x15b448c88b3192e) (w 0x2a144b987510ade 0xbd41758655043e 0xba43fd408d99da 0x268422680fd11c6))))) (q (q (q (q (w 0x17fc2cd859d0cee 0x1e9c3f38a8f19de 0x94405080a502be 0x8d40bf812b1482) (w 0x7da04cc627057e 0x189c1e382310026 0x1f7c3a889190eaa 0x1d5c3dd87531132)) (q (w 0x2012053c6eb0027 0x352c10683450132 0x1ec0428877001a 0x20240318813001a) (w 0x1dc40b407b8036 0x1f7c3dd8ce900d6 0x1d443a987571166 0xe4c1d08135150a))) (q (q (w 0x6f452984e515c2 0x11c44d58649013e 0x8ac403806902c2 0x3440a841b0da2) (w 0x204c00d8809057e 0x205c6f2880c80d3 0xd140b8807d0632 0x2024409822b00d7)) (q (w 0x325c01e40778036 0x3140c0844d08b6 0x304c1ca80c8807b 0x45450e8cf7146e) (w 0x1f8c48c88b30f76 0x28407e8a470fb6 0x23417582f5007a 0xafc2cc8ced040a)))) (q (q (q (w 0xd1431e821f0c4e 0x21615f80a6807b 0x24643138181005d 0xbe3a987df0ea2) (w 0x37242e580910cb1 0x12a426784450cee 0x27c51883730726 0x246444c87bb005e)) (q (w 0x2a143a887530eae 0x1fdc64e8bcf00be 0x205c3658057010a 0x2e5431382bf101a) (w 0x204c31e803d068a 0x201c106801b1012 0x21dc00d88090836 0x1a403b8813001a))) (q (q (w 0x1ff4408806300f6 0xf63d4880a805f 0x80c0fd810b0251 0x2b82034c9ab0da2) (w 0x13dc529810b0742 0x16440de86d108f2 0x205403489ab001a 0x204c00d80630a26)) (q (w 0x234c2634069805e 0x1fdc09c811680ef 0x1b2c51180cd0ffe 0x203c2398759102e) (w 0x1ac402407b801a 0x6c404880f00f6 0x1a40178813001a 0x1a0c146406b80c6)))))))) (q (q (q (q (q (q (q (w 0x6b41b98d7902ee 0x254a042c4870942 0x21464e83730096 0xe940368071025a) (w 0x12e0a3847301a6 0x124424a88990055 0xd1c60589d30f6e 0x78c173804b0fee)) (q (w 0x189c07a859919da 0x87c16084bf07d6 0x12e5ca880d0c7a 0x1ffc3fb80131b95) (w 0x205c3658a23019a 0x2034399800b0096 0xb040f38473100a 0x3443b807b172a))) (q (q (w 0x1ac404820d068a 0x18c40980690036 0x6c2898811005e 0x32745fe84668027) (w 0xd7a017c14b019a 0xf540a484d71a92 0xd7c4ea83728097 0x2a034cd4919f6)) (q (w 0x1acc192406b8186 0x1fdc69181350292 0x13d43a9871d180a 0x7ec158880d02ae) (w 0x11c45aa86490a46 0x205c40980130daa 0x1ffa036c80b102a 0x30144d687f70096)))) (q (q (q (w 0x55c065871d0fda 0x14dc3248559101a 0x2024006880f102e 0x4c36a82c10036) (w 0x28ec1b9404b9026 0xc02038cb3315b2 0xc343078ba901be 0x1b5400d880913da)) (q (w 0x4c4098b0f0a46 0x16d444f83fc80f7 0xcb46ee84c9013e 0x1f7c3c984f5049a) (w 0x55c58785230daa 0x4c4098dad101a 0x2365aa8032810b 0x4c09e8bcb00c5))) (q (q (w 0x12c03640639026 0x11c405880700c6 0x11e00d88090836 0x183c107834b0d75) (w 0xcb41ae83f90e2e 0x11c3648649027a 0x107c40588130026 0x30da025c01b1012)) (q (w 0x22ac65686bb039e 0x1e7404f80a50e76 0x165c0258b390086 0x1e841b9898f190a) (w 0x29a427a80450e3a 0xb0403d852909c6 0x2f140d08071102a 0x36b4406800d101e))))) (q (q (q (q (w 0x11c3648649027a 0x106c40388130026 0x6c404841f1016 0x8442d540438ffa) (w 0x1d4c190807f190a 0xb9c0e7865301be 0x295c35c889f010a 0x12a41d587c70b6a)) (q (w 0x1940218ddd0726 0x14a434c85c90ffa 0xb0403d87ff02ae 0x2f140d08071102a) (w 0x36b4406800d101e 0x11c3648649027a 0x106c40388130026 0x6c404841f1016))) (q (q (w 0x301406687f68087 0x10c23984f50e3a 0x4f440a81570582 0x202c403864900e2) (w 0x202420f841b0a52 0x3440786c90036 0x204c0238dad101a 0x6e41680138026)) (q (w 0xee41df80ab16cd 0x15140f782f51a6a 0x10e31887c91166 0x2c1c62b865b0355) (w 0x1162cc88b305e2 0x68a023c18d0509 0x12e1ef8bd511f6 0x1e5a031c1dd0025)))) (q (q (q (w 0xcfa036cbd5107a 0x2f543cb8a51072e 0x81c40a80bf184a 0xf7c11a808705e2) (w 0x22cc3ea873b0e8e 0xddc31086450f92 0x4c02a88170c5e 0x1734025881480e3)) (q (w 0x1ffc07282f70ffa 0x1914038880513ee 0x205c31783770c42 0x6c407801300aa) (w 0x4c21188090a02 0x191407187c88097 0x15440b862f0c42 0x20f414740718026))) (q (q (w 0x89c40a8bd505ee 0x1c440289f70ffe 0x12fc31086450f92 0x202402a88170c5e) (w 0x26c280804b0026 0xddc00d86430846 0x91200dc8110026 0x11c45ea86a901f6)) (q (w 0x1b4c03680270f1e 0x12e4fb83df0036 0x4c1658573194d 0x2e6c6b5836a80db) (w 0x4ba038c0130c42 0x1264038407b88e2 0x188415c865d12be 0x34f440a40718026)))))) (q (q (q (q (q (w 0x743ff407f829e 0x4d402e81390032 0x5040c183290fee 0x6dc0f681f10242) (w 0x53c3fe8cc50862 0xc415882b302ee 0xaac14c883f102a 0x21c17888f312aa)) (q (w 0x5ac321826d046a 0x1d1c3ad801b101e 0x1f2445987d50e76 0x205c31786210c8a) (w 0xa3200cc01300aa 0xbdc00ec23300b6 0xb042e6803504a2 0x4c02a88170c42))) (q (q (w 0x20b2042c7d50e76 0x21440a85010096 0x191400c88050326 0x205c317880f0c42) (w 0x7fa00cc01300aa 0x69c0e68d79055a 0x37740b1804b9706 0x63c280882d07be)) (q (w 0x6414f82cf09c2 0x203c404801b0026 0x76403f880c8033 0x1cec44c8ce5049a) (w 0x4c00d87d50f96 0x63c025407f857a 0xf7c16784e11bba 0x1914280882d053e)))) (q (q (q (w 0x188400c81cf00fe 0x205c317880f0036 0x66009880900aa 0x140441683df0671) (w 0x27c3dc88088097 0xa03fc0130032 0xbc45ef88dd023a 0x1f2445987d50e8e)) (q (w 0x4c31786210c8a 0x4c03f85008007 0xfbc04483dc80ff 0x93c2cb84e71ada) (w 0x1a6c56782331136 0xdfc0e287ff0326 0xb9c17b82eb100a 0x21c4d081111be6))) (q (q (w 0x205432a82c10b9a 0x203c0b585c900fe 0x1cec3ad80190036 0x22cc3e588990faa) (w 0x18bc31086450f92 0x4c4048055102e 0x188442d8bfe80ff 0xda042c2bd0026)) (q (w 0xde0b587ff00b6 0x17342438a8d1029 0x7443fb824f132e 0xc8c3fe880b0272) (w 0xbdc072802d1396 0xaf40428805006e 0x1cec459807f039e 0x19143ea87c90eb6))))) (q (q (q (q (w 0x18bc407801b0c42 0x4c4048055102e 0xde3dc8500805b 0xb414f82cf0095) (w 0x4c4048019013e 0x4c211880f0036 0x9c5ea81948033 0x4c016c82d18f2)) (q (w 0x12e00c85050036 0x4c4048501102a 0xc4001801080ff 0x2f7c0d983f31296) (w 0x1954009862105e2 0x130c56540038582 0x12342238ae711d6 0x1c40e440118caa))) (q (q (w 0x27dc3ff82f701ca 0xdfc3e488b307d6 0x19544d082c11be6 0x1f2c44c8055102e) (w 0x4c31886210c8a 0x4428080319016 0x26841bf8003100a 0xaa432a82c11be6)) (q (w 0x1cec44c88b300fe 0x1f2c3e4875b0e8e 0x172431086450faa 0x6431885330036) (w 0x4c4048055102e 0x140402588088023 0x35e41c5404b8026 0x1b9428184b70962)))) (q (q (q (w 0x1ff40c681b105c6 0x4d407e8acf050e 0xcac0ac87ff00b6 0x27c406823305ee) (w 0x2724222856503aa 0x7640368175006a 0x205432a8df30176 0x226404288050096)) (q (w 0x1f543e5875b0e76 0x440e782bd0c8a 0x18844048055102e 0x6431885330036) (w 0x4600984230026 0x15f42bd846502e5 0xb3c270854d1a7a 0x35fc63c40198da6))) (q (q (w 0x2034214880708e2 0x1f2c00d86d30032 0x15440b862f0c8a 0x4c008854b0c42) (w 0x4c40a8019905a 0x44417582748097 0xef44d081f91be6 0x12c32a85010582)) (q (w 0x1d6c00d85c9101e 0x22cc3e588990faa 0x205c31786450f92 0x442a5862100aa) (w 0xb4280404b8026 0x1414009801b102a 0x201200dc8090096 0x10ac28080030062))))))) (q (q (q (q (q (q (w 0x1cec3a3804b0036 0x19143e588990faa 0x202402a88170c5e 0x4c008854b0c42) (w 0x4c00c88088007 0x5dc00e4019902a 0x6a412782e705ee 0x85c15e88050646)) (q (w 0x1c8c3a3875b015a 0x18bc32287d50e76 0x18844048055102e 0xc0a880130a96) (w 0x6600c880f0022 0x1b8c0c585a31ad9 0x15d438c87ff10e2 0xd43748313159e))) (q (q (w 0x8e40bb8c430cea 0x13402788050466 0x29043c386550596 0x640c08063071e) (w 0x226445980030386 0x1f2c3e487230e76 0x205c31786450faa 0x152c310880900aa)) (q (w 0x4c21180130022 0x217c02a887e8007 0x129c0c1814c8023 0x1ec013834d18ea) (w 0x148c4828a9f0da6 0x15c4561401387be 0xc120401986fa 0x63c0f08d79039a)))) (q (q (q (w 0xc27086f9059e 0x309402485788037 0x20241ef882d006e 0x7640a80030846) (w 0x5b2013c003045d 0x9c409402d8012 0x2e46b24031803a 0xbc42cc811e806b)) (q (w 0x126006810e806f 0xdc3ff82811009 0x3440784071a66 0x31e201bc003043e) (w 0x205c01b880b011e 0x104c5f088110092 0x20541ef801d1026 0x109c018c0030062))) (q (q (w 0x97c27b401d803a 0xf40018ae3169e 0x760188815003a 0xaec3fe80ff0ee5) (w 0x204c405880f0a66 0xc404801d0036 0x2264459878c8037 0x1f2c3e482c70eb6)) (q (w 0xaec32287fd0faa 0x6c405881106ee 0x186c31d82f11956 0xc00e88091026) (w 0x4fc2fa401b958a 0x16643f54031858e 0x86416383bc806f 0x10ac40582bb0ffa))))) (q (q (q (q (w 0x152c3228cc1090e 0x7430d863b0b92 0xf6001880905e2 0x1cb415d8b051015) (w 0xb1c15b831f0ffa 0x1eec4e48cb50652 0x1f442d0875b1132 0x330469f87d50f96)) (q (w 0x20442a58c67043e 0x18ec32a8809007a 0xc178801d0c36 0x6e00d88130846) (w 0x1d3a01ec8970eed 0x87c2a48a8700a2 0x205c02a80f08093 0x99a00dc8130036))) (q (q (w 0xd2025c2430162 0xc02540358006 0x26c40da80b48097 0xd4402883d009b) (w 0x108c00d8809105a 0x7040ef8c1c8037 0xc0c8819b036e 0x6e00d881280a3)) (q (w 0x121c3ff8bd300a5 0x14e31d888d111e 0x181c5bc8341151d 0x1e8c1378271017e) (w 0x14c3fa87ef0e8e 0xbc431d817f0a6e 0x34327893d101e 0x2741fb40538006)))) (q (q (q (w 0x2f4c05f800b0e4a 0x96447f80291776 0x9c1ef82d10df6 0xc00d80351022) (w 0x121c03b8a848053 0x1ff46fb82c708aa 0x18e1ef866d15ae 0x2fe42ac80531015)) (q (w 0x6c0138035003a 0x203c01b881080a7 0x1c643b806d900a 0x3400e865500a6) (w 0x205a029c01b004e 0xa403140779b5a 0x202c408819d0786 0x205c1a98805101e))) (q (q (w 0x9c01a800d003a 0xa600d805300ee 0x1ffc03282ef0e49 0x7ac402880f1022) (w 0x2d405f8bd30016 0xa41b882bb009a 0xd4013805300ee 0xc00d800d1012)) (q (w 0x27404088fe8053 0xd600183df0df6 0xc2026c0270035 0x2f2c405403188aa) (w 0xa400d8559083e 0x6c006807080a7 0x14c00e8655009a 0x18e03b801a80a7)))))) (q (q (q (q (q (w 0x2ba2038c41f0051 0x24e41778077826a 0xbc1b987ff0742 0xb4412c8a2308e6) (w 0x204410f800d10ee 0xc00d80570d96 0x1fdc18b87fe80f7 0x1ff416380490492)) (q (w 0x205c365805700f6 0x5fc038880b1022 0x134014801b003a 0x34407805300c6) (w 0x225c09140298036 0xa601488048093 0x3dc02580510015 0xa4411f86e10286))) (q (q (w 0x6a025c0030036 0x136001802903fa 0x1b84404802d00f9 0xc00d8291047e) (w 0x6c0aa804a80a3 0x14602880288097 0x8fc0164053883e 0xd42016c0030522)) (q (w 0xb9c3ff84eb0872 0x203c40b892d14b2 0x87c0018015001a 0x8fc37080511022) (w 0x7400d804d0522 0x7600180290096 0x14c00e86ab1015 0x6e001801b0052)))) (q (q (q (w 0xc943a886030ded 0x7609f82c712d2 0x75a014c531006d 0x22a01bc2f102fe) (w 0x12e25c805917e6 0x99a026c01b127d 0xc13540518006 0x18e00182d080a7)) (q (w 0x97a038c0030161 0xc05c407b8006 0x1fe001823e80fb 0xd42040c0030731) (w 0xc1d140858006 0x226001893c810f 0xfc2045c00307b5 0xc209408f8006))) (q (q (w 0x26600182e48123 0x10d204ec0030865 0xc580409f8006 0x296001846a8143) (w 0x136a053c0030911 0xc13140ab8006 0x2c60018518815b 0x16b205ac0030b29)) (q (w 0xc2d840b98006 0x24e00180928183 0xaea061c0030cdd 0xc33940c58006) (w 0x326001867a818f 0x1aaa065c0030d4d 0xc23040cd8006 0x34e0018578819f))))) (q (q (q (q (w 0x1b9a012c0030049 0xc03040db8006 0x37e00186fa80c3 0x662070c0030521) (w 0xc0b240e38006 0x56001801481cb 0x512073c0030335 0xc00f40ed8006)) (q (w 0x3c600182da803f 0xda2059c0030165 0xc01140f58006 0x3de00182008047) (w 0xdea07dc0030505 0x6c28040038006 0x13440540fd9026 0x42609c8082820f))) (q (q (w 0xf60bf863f0079 0x202c00d8bf901d5 0x2bfa026c811009a 0x189422c82c7026e) (w 0xf61a0803c81d7 0x196c07c8cd5048d 0x1d443da8c130ba6 0xdc2cc897b0052)) (q (w 0xde2a4821f05e2 0x3f207cc0e3169d 0x139401b410b804e 0xde407810b009a) (w 0xde01b800d01f9 0x4027800f0209 0x10bc3e0823d02fa 0x1d7c26f8cb301e6)))) (q (q (q (w 0xca415b851d144e 0x1d8c3dd8cb51986 0x1684243875b0e46 0x1f243e987d10e06) (w 0x34fc36b8cc10faa 0x190c2a38c670c36 0x18ec34c85c909ca 0xbc433681070806)) (q (w 0x19540858029043e 0x203a000c04d006e 0x13401b86550052 0x3404d400f8216) (w 0x4380800f801e 0x1954085801b0052 0x122000c04d006e 0x17ba024c9190a1a))) (q (q (w 0x202401f80010036 0x9c000c0010036 0x190c0148700804f 0x9c0008655001e) (w 0x205c01b801b009a 0x24e403b879a8003 0x3e10f802f08ce 0xca439283810ea1)) (q (w 0x3c3fe805f043e 0xd8c173880f02fe 0x2f0c29184a5001a 0x1b2c2e4805701ba) (w 0x41c000804d0216 0x5bc005402781fa 0x7ac1838189090a 0x3c01380930096))))))))) (q (q (q (q (q (q (q (w 0x148c40782e702fe 0x3745e184a506c6 0x6c00086cb00ae 0x34085804d0b92) (w 0x144a000c0fd020e 0x2014000800f8036 0x67c05880bc8003 0x21406d808f0606)) (q (w 0x9400d80d7010e 0x6e00080e10216 0x544078d91102d 0xc640268025043e) (w 0x42c0838b4f102a 0x1ffc07e800101c2 0x600780fd0036 0x3e317863b1091))) (q (q (w 0x6e03e80e500a1 0x2c03880d1019d 0x1fc07380f50036 0x9e43888dc804b) (w 0x2c03e80e500a5 0x38c32740298196 0x1932017c041027a 0x1a6401786d901c6)) (q (w 0x4406402f8082 0xcfc06a8c28806f 0x2e5c5c18dfd01a6 0xfe00083df11ea) (w 0x3a401480590ffd 0xfc222868b0262 0x203c40882970786 0x1934152800d0d32)))) (q (q (q (w 0x202440282f101c6 0x202401280370082 0x96405893f005e 0xa66fe848300dd) (w 0x41ef806315f1 0x1ff40188804805f 0x34018c815101e 0x17404187f6807f)) (q (w 0x19c429582f102fe 0x20344078811100a 0x94020800d000e 0x5c0108bb30002) (w 0xbc4e0825b0046 0xf7c031809101be 0xfa00bc0010082 0x8c0b6402181c2))) (q (q (w 0x84018802f80fe 0x1040538025001a 0x1ec66540218002 0xf7c1fd8b83172e) (w 0x23a438a40318002 0x1e2c547834106b2 0x9bc3a187450f4a 0x11140988bb3017e)) (q (w 0x101c26e852b0062 0x203c36782f102fe 0x344088089101a 0x6f2018c00107be) (w 0x84018864f16ba 0x104012800d002e 0x59c13740178002 0x104420780bf0682))))) (q (q (q (q (w 0x5c49f402182fe 0x182440740179016 0x34018c001101a 0x5e00b8041004a) (w 0x2014004802f127d 0x9402080170112 0x202c20f88091016 0x31e403d878e8013)) (q (w 0x9609a8912802f 0x1e3c1a680130525 0x4e00086d31012 0xd3415885410049) (w 0x1b4c404878f0026 0x62009c61d1022 0xaa00cc5270c3a 0x3fc24988710a3a))) (q (q (w 0x22646608009097e 0x9631786450f96 0x1ff4015c0c51011 0x226400c80250ee6) (w 0x34fc3e585a30c02 0x12fc29380950c8a 0xfac30e862f0012 0x3fa00cc65505e2)) (q (w 0x9600087fd053e 0x1ff4163829f0779 0x4c40a80190056 0x2401b862f05e2) (w 0x20f404740138002 0x20245ea8017100a 0x11c440886d30186 0xbdc0124019902a)))) (q (q (q (w 0x2406289f70ffe 0x201440480258c5e 0x4e00480130032 0x140200cc05b011d) (w 0xf242dc40138026 0x22c36984650d1a 0x29417683728057 0x2a0a017c37108f2)) (q (w 0x17a42cb86a50f32 0x2d4c0a68653044a 0xdcc1e7858309b2 0x4bc17680c3090e) (w 0x31c40280af06e2 0x3440786370daa 0xeca01fc009005e 0x1d40398795007a))) (q (q (w 0x1a4415785650142 0x22c112802a807b 0x1a442ec803c8057 0x185c1f380ef0056) (w 0x280c010814d0c1e 0xfc23283c90946 0x2bc1b88699062a 0x31c4028bcb0a46)) (q (w 0x201c006880f09ba 0xbc36a864d002e 0x87459640178012 0x84c0a487f71272) (w 0x5fc5e58523094e 0x31c402800d101e 0x952015c6d5015e 0xbe1ea814b1406)))))) (q (q (q (q (q (w 0x237c1ef84870041 0x19407582c7100e 0x4243fb802f0ffa 0xac3ff8017102a) (w 0x201426e817f05e2 0x31c057880f0a46 0x204c36a800d1796 0x2400988091022)) (q (w 0x3143fe4013806e 0x2a422b845b100e 0x5e30e80090ae2 0x287c05a81931901) (w 0x2b400583e701a2 0x1fc07380f501e2 0x4045cb402b8002 0x1d246f389e701a6))) (q (q (w 0x22017c3df094e 0x108c009403d8412 0xcc424403f9026 0xf601e803e8097) (w 0x1a045e082a91a3d 0x19543118b3d1392 0x1d1c30088990fe2 0x1e843d288150eb6)) (q (w 0x5fc178808d0f4e 0x203c40284dd1a22 0x18e420180370a86 0x2401f800d0026) (w 0x3240044013807a 0x4e4088013007e 0x204c3fe80c50a01 0xca01ec0091012)))) (q (q (q (w 0xdd401340338002 0x2e8c196833f0236 0x4004847117aa 0x1804459872f0a02) (w 0xac416182b5042a 0x272c5c087cb0f92 0x204c29c861d0dfe 0x4c0048033101a)) (q (w 0x3c4028001026e 0x1ffc013c815007a 0x2b543c18044807b 0x16640928d6f0086) (w 0x18041788009097e 0x1eec3e488b30f96 0x14e430e86450fa2 0xbc280403f8026))) (q (q (w 0x2034409803f101e 0x205400780090066 0x2014000803d004e 0xadc1628aee801f) (w 0x5c66085a10b3e 0x14e405481d30176 0x2034409861d0ace 0x3c40282f11012)) (q (w 0x62007c0010026 0xac158808b18de 0x140200cc01501ce 0x16c3ff84a71362) (w 0x1d6c00c821f0f62 0x14e431786450faa 0x202440688130c3a 0x3c00a80130012))))) (q (q (q (q (w 0x167c62e40158002 0x2ec403844b0b42 0x5c01280a903a6 0x204c30e85670a72) (w 0x5440a8809101a 0x3e0008013001e 0x1fb41ab860104f1 0x159c6f287af0232)) (q (w 0x149407c88150caa 0x201440782f10062 0x3c0068013101a 0x69200ac0010012) (w 0xa2417380d912b2 0xc6c5178177050a 0x203440786370b32 0x1845a78523102a))) (q (q (w 0x202400a807f01c2 0x4c004800f001a 0x56211800f8002 0x12a00bcb4f0095) (w 0x54007840301c6 0x2400b80010012 0x400a800f0806 0x3c5d68012802f)) (q (w 0x5e00b8815006e 0x83200ac0151025 0x22200bc015002e 0x66009800d0062) (w 0x2d3c40a865500d9 0x172400a800d0032 0x4c00b853d0012 0x2d3c40a4017806e)))) (q (q (q (w 0x5c00a80e10012 0x203c5d6880c8013 0x24006800f0026 0x205a004c001002a) (w 0x204c004880900aa 0x2e404b400f958a 0x2ad400f86b706e6 0xe00180fb0d8a)) (q (w 0x4c41b984b30181 0x2ccc362809d0976 0xe04f80028027 0x2e00580990fb9) (w 0x39c03f830b008d 0x2e069800a802b 0x242407681b90101 0x64414482850072))) (q (q (w 0x1fc00d80ab0016 0x205a005c01501ce 0x38c60f40158012 0x2cc4934017801e) (w 0x19c27c8af915ae 0x20241ef864f06a6 0x660008807001a 0x544058017083e)) (q (w 0x37da00dc00f01c6 0x19e43d487e50206 0x1ff403c8455058e 0xf0c00d806300fa) (w 0x5c40a85671016 0x541538811100e 0x4406800f01c6 0x5400780e30632))))))) (q (q (q (q (q (w 0x109418c880a802f 0x3c0718015002e 0x540058806802f 0x5c007800d09c6) (w 0x202a005c4250002 0x5c0058015019a 0x19c3d4400b801e 0x4031880b1026)) (q (w 0x2054311801c802f 0x18fc20f88090006 0x34271880f02fe 0x1ff43ff881305de) (w 0x5c406880b100a 0x1c5200bc0010016 0x12e407b800516b2 0x641a48035161e))) (q (q (w 0x1b2403180131012 0x16405841f1026 0x204c3d484b90051 0x5c00980051016) (w 0x31a002c015105a 0x1441688130d92 0x8c0164005802a 0x1440340138016)) (q (w 0x49c00340059022 0x11bc069806b016e 0xebc01d834d1972 0x4366880907be) (w 0x1e7a00bc423000f 0x1a40a487f71272 0x1e9c3a387210ffe 0x203c0bf8d11068a)))) (q (q (q (w 0x20344028813001a 0x1b344038007002e 0x40058005002a 0x54066800e800f) (w 0x1922003c005000e 0x400686cb037a 0x108c00840178016 0x1c43f801710f6)) (q (w 0x21b2002c009000a 0x2a2429e8531001a 0x52003c0010016 0x10400681bd119a) (w 0x400285c9102a 0x2c8c47540098016 0x22642cd859d19c2 0x1edc05189f902a6))) (q (q (w 0x13740bf863f0b52 0x203c2b38623162a 0x87c003880d100a 0x1e000800b0786) (w 0x202c00380130f51 0x140048041001a 0x5c00a4007900e 0x3c00380050b92)) (q (w 0x82003c425000b 0x2c35f889f05ce 0x1e003880a8013 0x11dc19282c70ff9) (w 0x16d402483730ea2 0x18fc0bf80090b2e 0x22400584a509ba 0x2f0c2918037041a))))) (q (q (w 0x84c09a83710632 0x341b182e701ba 0xc40a86cb094a 0x54003800d09c6) (w 0x340de8001001e 0x3c00a80071786 0x106c40480010016 0xa)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h32 h44 h64 h76 h100 h122 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2752700 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3922 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1158 85),(R (R Z2169 u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z404,Z4166,Z404,Z404⟩,Z1375,Z2375,Z3187⟩,⟨Z690,Z1579,(R Z2592 u122 122),Z3425⟩,⟨Z946,(R u101 Z1932 101),Z2792,Z3752⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u32 Z1202 32),(R u44 Z2229 44),(R u57 Z2950 57)⟩,⟨Z465,(R u85 Z1475 85),Z2412,(R Z3235 u64 64)⟩,⟨Z748,(R u32 (R Z1627 u28 28) 32),(R Z2646 u123 123),Z3512⟩,⟨Z989,(R u101 Z1986 101),Z2815,Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),(R u101 Z2322 101),(R u57 Z3015 57)⟩,⟨Z524,(R u32 Z1513 32),Z2437,(R Z3263 u123 123)⟩,⟨(R u32 Z797 32),Z1765,Z2662,Z3575⟩,⟨Z1039,Z2025,Z2852,Z3833⟩⟩,⟨⟨⟨Z289,Z4130,Z289,Z289⟩,Z1328,Z2355,(R u121 Z3137 121)⟩,⟨Z622,(R Z1547 u96 96),(R u121 Z2516 121),Z3319⟩,⟨Z920,(R u44 (R u36 Z1836 36) 44),(R Z2696 u100 100),Z3654⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),Z2898,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3930 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1168 85),(R u44 Z2179 44),(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),(R Z1391 u123 123),Z2385,Z3198⟩,⟨Z708,Z1596,Z2616,Z3456⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),Z2796,Z3759⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3960,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1221,(R u44 (R u36 Z2237 36) 44),(R u57 Z2954 57)⟩,⟨Z479,(R u85 Z1488 85),Z2416,Z3240⟩,⟨Z759,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u36 Z2650 36),Z3521⟩,⟨(R Z1011 u28 28),(R u101 Z1996 101),(R Z2829 u53 53),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1282 u81 81),Z2333,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨Z532,Z1517,Z2465,Z3295⟩,⟨Z812,(R Z1791 u33 33),(R u36 Z2666 36),Z3589⟩,⟨(R u85 Z1062 85),Z2045,Z2859,Z3858⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4138,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1339 u122 122),Z2361,(R u121 Z3150 121)⟩,⟨Z648,(R u32 Z1554 32),Z2554,Z3325⟩,⟨Z925,(R u37 Z1879 37),Z2765,Z3665⟩,⟨(R u85 Z1111 85),(R Z2112 u97 97),Z2909,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z3936 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1187 32),(R (R Z2219 u108 108) u123 123),(R u121 Z2941 121)⟩,⟨(R u65 Z441 65),Z1424,Z2394,(R Z3206 u122 122)⟩,⟨Z719,(R Z1600 u96 96),Z2626,Z3491⟩,⟨Z970,Z1957,(R Z2802 u117 117),Z3769⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4023,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1230 u96 96),(R u101 Z2304 101),(R u57 Z3001 57)⟩,⟨Z495,Z1500,Z2421,Z3251⟩,⟨Z774,(R u36 Z1726 36),Z2654,Z3563⟩,⟨Z1017,(R u101 Z2000 101),Z2838,Z3823⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4117,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1311 u28 28),Z2343,(R (R Z3104 u108 108) u122 122)⟩,⟨Z554,Z1525,(R Z2483 u108 108),Z3302⟩,⟨Z894,Z1811,Z2677,Z3614⟩,⟨(R u21 Z1077 21),Z2052,(R Z2880 u64 64),Z3862⟩⟩,⟨⟨⟨Z335,Z4145,Z335,Z335⟩,(R Z1363 u28 28),Z2367,Z3175⟩,⟨(R Z668 u69 69),(R u32 Z1560 32),Z2565,Z3333⟩,⟨Z929,(R u101 Z1895 101),Z2770,Z3703⟩,⟨(R u21 Z1131 21),(R u44 Z2130 44),(R u57 Z2915 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1195,(R u44 Z2224 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u65 Z449 65),(R (R Z1443 u76 76) u96 96),Z2402,Z3211⟩,⟨Z723,(R Z1604 u96 96),(R Z2641 u123 123),Z3505⟩,⟨Z981,(R u37 Z1970 37),Z2811,Z3778⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R u101 Z2313 101),(R u57 Z3011 57)⟩,⟨Z505,Z1507,Z2427,(R Z3258 u123 123)⟩,⟨(R u32 Z785 32),Z1757,Z2658,Z3569⟩,⟨Z1035,(R u36 Z2017 36),Z2842,Z3828⟩⟩,⟨⟨⟨Z284,Z4123,Z284,Z284⟩,Z1315,Z2348,(R u57 Z3112 57)⟩,⟨Z558,Z1543,(R Z2487 u108 108),(R Z3314 u96 96)⟩,⟨Z899,(R u44 (R u36 Z1823 36) 44),Z2684,Z3618⟩,⟨(R u21 Z1083 21),(R Z2060 u100 100),Z2886,Z3868⟩⟩,⟨⟨⟨Z400,Z4151,Z400,Z400⟩,Z1369,Z2371,(R Z3182 u64 64)⟩,⟨Z678,Z1569,Z2583,Z3385⟩,⟨Z941,(R u37 Z1908 37),(R Z2777 u53 53),Z3713⟩,⟨(R u21 Z1144 21),(R (R Z2164 u108 108) u122 122),(R u57 Z2920 57),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z3923 u12 12) u76 76),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1159 85),Z2170,(R u57 Z2925 57)⟩,⟨⟨Z405,Z4167,Z405,Z405⟩,Z1384,Z2379,Z3192⟩,⟨Z694,Z1591,(R Z2593 u122 122),Z3427⟩,⟨Z954,(R u101 Z1933 101),Z2793,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3954,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1215,(R u44 (R u36 Z2231 36) 44),(R u57 Z2951 57)⟩,⟨Z469,(R u85 Z1481 85),Z2413,(R Z3236 u64 64)⟩,⟨Z749,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2647,Z3515⟩,⟨Z990,(R u101 Z1987 101),Z2823,Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4057,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),Z2325,Z3052⟩,⟨Z528,(R u32 Z1514 32),Z2439,Z3291⟩,⟨(R Z799 u12 12),(R u36 Z1771 36),(R u36 Z2663 36),Z3577⟩,⟨(R u21 Z1044 21),(R u36 Z2028 36),(R Z2855 u117 117),Z3837⟩⟩,⟨⟨⟨Z291,Z4133,Z291,Z291⟩,(R Z1336 u122 122),Z2356,(R u121 Z3138 121)⟩,⟨(R Z643 u5 5),(R Z1548 u96 96),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3321⟩,⟨Z922,(R u36 Z1841 36),(R Z2699 u100 100),Z3658⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),Z2906,Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z3931 u12 12) u76 76),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1170 85),Z2183,(R u57 Z2929 57)⟩,⟨(R u65 Z434 65),(R Z1392 u123 123),Z2388,Z3200⟩,⟨Z709,Z1597,Z2618,Z3458⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),Z2797,Z3762⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3965,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1224,(R u44 (R u36 Z2240 36) 44),(R u57 Z2955 57)⟩,⟨(R Z481 u12 12),(R u85 Z1490 85),Z2417,Z3245⟩,⟨Z761,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2651,Z3522⟩,⟨(R Z1013 u28 28),(R u101 Z1997 101),(R Z2830 u53 53),Z3816⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1288,Z2335,(R (R Z3100 u122 122) u123 123)⟩,⟨(R Z534 u12 12),Z1518,Z2475,Z3296⟩,⟨Z818,Z1808,(R u36 Z2667 36),Z3596⟩,⟨(R u85 Z1066 85),Z2046,Z2862,Z3859⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4140,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1340 u122 122),Z2362,(R Z3155 u117 117)⟩,⟨Z654,(R u32 Z1557 32),Z2560,Z3327⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2766,Z3666⟩,⟨(R u85 Z1112 85),Z2117,Z2910,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z3937 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1189,(R (R Z2220 u108 108) u123 123),(R u121 Z2942 121)⟩,⟨(R u65 Z443 65),Z1429,Z2398,(R Z3207 u122 122)⟩,⟨Z720,(R Z1601 u96 96),Z2630,Z3495⟩,⟨Z971,Z1958,(R Z2803 u117 117),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4024,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u101 Z2307 101),(R u57 Z3002 57)⟩,⟨Z502,(R u32 Z1501 32),Z2424,Z3252⟩,⟨Z775,Z1729,(R u36 Z2655 36),Z3564⟩,⟨Z1020,Z2009,Z2839,Z3825⟩⟩,⟨⟨⟨Z173,Z4120,Z173,Z173⟩,(R Z1312 u28 28),Z2344,Z3105⟩,⟨Z555,Z1532,(R Z2484 u108 108),Z3304⟩,⟨Z896,(R (R Z1813 u97 97) u100 100),Z2678,Z3615⟩,⟨(R u21 Z1078 21),Z2053,(R Z2881 u64 64),Z3863⟩⟩,⟨⟨⟨Z336,Z4146,Z336,Z336⟩,(R Z1364 u28 28),Z2368,(R Z3179 u64 64)⟩,⟨(R Z670 u69 69),(R u32 Z1561 32),Z2566,Z3337⟩,⟨(R Z930 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2771,Z3708⟩,⟨(R u21 Z1133 21),(R u44 Z2132 44),(R u57 Z2916 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3944,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1197 32),(R u44 (R u36 Z2225 36) 44),(R u57 Z2947 57)⟩,⟨(R u65 Z450 65),(R (R Z1445 u76 76) u96 96),Z2404,(R Z3232 u64 64)⟩,⟨Z724,(R u32 Z1608 32),(R Z2642 u123 123),Z3508⟩,⟨Z982,(R u37 Z1972 37),Z2812,Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4031,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1248 57),(R u101 Z2316 101),(R u57 Z3012 57)⟩,⟨(R Z506 u76 76),Z1510,Z2428,(R Z3259 u123 123)⟩,⟨(R u32 Z787 32),Z1758,(R u36 Z2659 36),Z3570⟩,⟨Z1036,Z2019,Z2849,Z3829⟩⟩,⟨⟨⟨Z285,Z4124,Z285,Z285⟩,Z1317,Z2349,(R u57 Z3117 57)⟩,⟨(R Z559 u76 76),Z1544,Z2488,(R Z3315 u96 96)⟩,⟨Z901,(R u44 (R u36 Z1829 36) 44),Z2686,Z3619⟩,⟨(R u21 Z1085 21),Z2064,Z2887,Z3873⟩⟩,⟨⟨⟨Z401,Z4162,Z401,Z401⟩,Z1370,Z2372,Z3183⟩,⟨Z683,Z1571,(R Z2588 u122 122),Z3412⟩,⟨Z943,(R u37 Z1910 37),(R Z2778 u53 53),Z3742⟩,⟨(R u21 Z1145 21),(R (R Z2166 u108 108) u122 122),(R u57 Z2921 57),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3924 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1166 85),(R u44 Z2175 44),(R u57 Z2926 57)⟩,⟨(R u1 Z408 1),(R Z1389 u123 123),Z2380,Z3193⟩,⟨Z698,Z1592,Z2594,Z3441⟩,⟨Z956,(R u101 Z1934 101),Z2794,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3957,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1218,(R u44 (R u36 Z2234 36) 44),(R u57 Z2952 57)⟩,⟨Z476,(R u85 Z1482 85),Z2414,Z3237⟩,⟨Z751,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2648,Z3517⟩,⟨Z992,(R u101 Z1988 101),Z2824,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4058,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1274 121),Z2329,(R (R Z3074 u28 28) u64 64)⟩,⟨Z529,(R u32 Z1515 32),(R u44 Z2448 44),Z3292⟩,⟨Z805,(R u36 Z1773 36),(R u36 Z2664 36),Z3578⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2029 36),(R Z2856 u117 117),Z3841⟩⟩,⟨⟨⟨Z293,Z4134,Z293,Z293⟩,(R Z1337 u122 122),Z2358,(R u121 Z3143 121)⟩,⟨Z645,(R Z1550 u96 96),Z2541,Z3322⟩,⟨Z923,(R u37 Z1873 37),Z2753,Z3661⟩,⟨(R u85 Z1108 85),(R u121 Z2102 121),Z2907,Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3932 u12 12) u76 76),Z35,Z35⟩,(R u85 Z1171 85),Z2211,(R u121 Z2939 121)⟩,⟨(R u65 Z437 65),(R Z1393 u123 123),Z2390,Z3204⟩,⟨Z712,Z1598,Z2619,Z3460⟩,⟨Z967,(R u101 Z1939 101),Z2798,Z3763⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3970,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1227,(R u37 Z2278 37),(R u57 Z2956 57)⟩,⟨Z491,(R u85 Z1493 85),Z2418,Z3246⟩,⟨Z772,Z1712,Z2652,Z3524⟩,⟨(R Z1014 u28 28),(R u101 Z1998 101),(R Z2832 u53 53),Z3817⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4115,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1309 u28 28),Z2339,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨Z550,Z1519,Z2477,Z3298⟩,⟨(R (R Z824 u76 76) u96 96),Z1809,Z2674,Z3602⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2047,Z2863,Z3860⟩⟩,⟨⟨⟨Z331,Z4141,Z331,Z331⟩,Z1341,Z2365,Z3158⟩,⟨(R Z665 u69 69),(R u32 Z1558 32),Z2562,Z3328⟩,⟨Z927,(R u101 Z1889 101),Z2767,Z3668⟩,⟨Z1129,(R u44 Z2121 44),Z2911,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3938 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z1191 32),(R (R Z2221 u108 108) u123 123),(R u121 Z2943 121)⟩,⟨(R u65 Z446 65),Z1435,Z2399,(R Z3209 u122 122)⟩,⟨Z721,(R Z1602 u96 96),Z2636,Z3500⟩,⟨Z979,(R u37 Z1960 37),(R Z2804 u117 117),Z3775⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1239 57),(R u101 Z2310 101),(R u57 Z3003 57)⟩,⟨Z503,(R u32 Z1503 32),Z2425,Z3253⟩,⟨Z777,Z1755,Z2656,Z3566⟩,⟨Z1023,Z2011,Z2840,Z3826⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,Z1313,Z2345,(R u57 Z3106 57)⟩,⟨Z556,Z1533,Z2485,Z3307⟩,⟨Z897,(R (R Z1814 u97 97) u100 100),Z2680,Z3616⟩,⟨(R u21 Z1080 21),Z2057,(R Z2884 u64 64),Z3864⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4147,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1365 u28 28),Z2369,(R Z3180 u64 64)⟩,⟨Z671,(R u32 Z1562 32),Z2567,Z3339⟩,⟨(R Z932 u81 81),Z1905,Z2773,Z3710⟩,⟨(R u21 Z1140 21),Z2142,(R u57 Z2918 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3945,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1199 32),(R u44 Z2226 44),(R u57 Z2948 57)⟩,⟨Z455,(R u21 Z1449 21),Z2409,(R Z3233 u64 64)⟩,⟨Z731,(R u32 Z1614 32),(R Z2644 u123 123),Z3509⟩,⟨(R Z983 u81 81),(R u37 Z1974 37),Z2813,Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4040,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1251 57),(R u101 Z2317 101),(R u57 Z3013 57)⟩,⟨(R Z507 u76 76),(R u32 Z1511 32),Z2432,(R Z3260 u123 123)⟩,⟨(R u32 Z791 32),(R (R Z1760 u97 97) u100 100),Z2660,Z3572⟩,⟨Z1037,(R u36 Z2022 36),Z2850,Z3830⟩⟩,⟨⟨⟨Z287,Z4126,Z287,Z287⟩,Z1325,Z2351,(R u57 Z3118 57)⟩,⟨(R Z560 u76 76),Z1545,(R u57 Z2490 57),Z3317⟩,⟨Z903,(R u44 (R u36 Z1833 36) 44),Z2688,Z3620⟩,⟨(R u85 Z1103 85),(R Z2086 u33 33),Z2888,Z3874⟩⟩,⟨⟨⟨Z402,Z4163,Z402,Z402⟩,Z1372,Z2373,(R Z3184 u64 64)⟩,⟨Z684,Z1572,(R Z2589 u122 122),Z3418⟩,⟨Z944,(R u37 Z1911 37),Z2790,Z3747⟩,⟨(R u85 Z1156 85),(R (R Z2167 u108 108) u122 122),(R u57 Z2922 57),(R (R Z3918 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3929 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),(R u44 Z2177 44),(R u57 Z2927 57)⟩,⟨(R u1 Z411 1),(R Z1390 u123 123),Z2382,Z3194⟩,⟨Z700,Z1595,Z2615,Z3445⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),Z2795,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1220,(R u44 Z2235 44),(R u57 Z2953 57)⟩,⟨Z478,(R u85 Z1487 85),Z2415,Z3239⟩,⟨Z756,(R (R u32 Z1630 32) u64 64),Z2649,Z3519⟩,⟨Z1002,(R u101 Z1995 101),Z2826,Z3792⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1277 121),Z2332,Z3096⟩,⟨Z531,(R u32 Z1516 32),(R Z2459 u64 64),Z3293⟩,⟨Z807,(R u36 Z1775 36),Z2665,Z3579⟩,⟨(R u85 Z1060 85),(R u36 Z2030 36),(R Z2858 u117 117),Z3854⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4137,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1338 u122 122),Z2359,(R u121 Z3144 121)⟩,⟨Z647,Z1553,Z2548,Z3323⟩,⟨Z924,(R u37 Z1875 37),Z2764,Z3663⟩,⟨(R u85 Z1109 85),(R u121 Z2106 121),Z2908,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z3933 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1182,(R (R Z2217 u108 108) u123 123),(R u121 Z2940 121)⟩,⟨(R u65 Z440 65),Z1422,Z2392,(R Z3205 u122 122)⟩,⟨Z718,Z1599,Z2623,Z3470⟩,⟨Z969,(R u101 Z1941 101),Z2799,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3972,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1229 u96 96),(R u37 Z2287 37),(R u57 Z3000 57)⟩,⟨Z492,Z1496,Z2420,Z3247⟩,⟨Z773,(R u36 Z1724 36),(R u36 Z2653 36),Z3525⟩,⟨(R Z1015 u28 28),(R u101 Z1999 101),Z2837,Z3820⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4116,(R u36 Z157 36),(R u36 Z157 36)⟩,(R Z1310 u28 28),Z2341,(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨Z551,Z1520,(R Z2482 u108 108),Z3301⟩,⟨Z883,Z1810,Z2675,Z3610⟩,⟨Z1076,Z2051,Z2866,Z3861⟩⟩,⟨⟨⟨Z334,Z4144,Z334,Z334⟩,(R Z1362 u28 28),Z2366,Z3166⟩,⟨(R Z666 u69 69),(R u32 Z1559 32),Z2563,Z3331⟩,⟨Z928,(R u101 Z1891 101),Z2768,Z3670⟩,⟨(R u21 Z1130 21),Z2124,(R u57 Z2914 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3939 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z1193 32),(R Z2222 u123 123),(R u121 Z2944 121)⟩,⟨(R u65 Z447 65),(R (R Z1441 u76 76) u96 96),Z2401,(R Z3210 u122 122)⟩,⟨Z722,(R Z1603 u96 96),Z2639,Z3501⟩,⟨Z980,(R u37 Z1961 37),Z2806,Z3776⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1242 57),(R u101 Z2311 101),(R u57 Z3010 57)⟩,⟨Z504,(R u32 Z1504 32),Z2426,Z3257⟩,⟨(R u32 Z780 32),Z1756,(R u36 Z2657 36),Z3568⟩,⟨Z1033,(R u36 Z2016 36),Z2841,Z3827⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4122,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R Z1314 u28 28),Z2346,(R u57 Z3111 57)⟩,⟨Z557,Z1536,(R Z2486 u108 108),(R Z3312 u96 96)⟩,⟨Z898,(R u36 Z1819 36),Z2682,Z3617⟩,⟨(R u21 Z1081 21),(R Z2058 u100 100),(R Z2885 u64 64),Z3866⟩⟩,⟨⟨⟨Z395,Z4150,Z395,Z395⟩,(R Z1366 u28 28),Z2370,(R Z3181 u64 64)⟩,⟨Z672,(R u32 Z1563 32),Z2579,Z3341⟩,⟨Z936,(R u37 Z1907 37),(R Z2776 u53 53),Z3712⟩,⟨(R u21 Z1142 21),Z2152,(R u57 Z2919 57),(R (R Z3895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3950,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1200 32),(R u44 (R u36 Z2228 36) 44),(R u57 Z2949 57)⟩,⟨Z459,Z1470,Z2411,(R Z3234 u64 64)⟩,⟨Z747,(R u32 Z1620 32),(R Z2645 u123 123),Z3510⟩,⟨(R Z985 u81 81),(R u101 Z1985 101),Z2814,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1265 121),(R u101 Z2320 101),(R u57 Z3014 57)⟩,⟨Z512,(R u32 Z1512 32),Z2435,(R Z3262 u123 123)⟩,⟨(R u32 Z793 32),(R (R Z1761 u97 97) u100 100),(R u36 Z2661 36),Z3574⟩,⟨Z1038,(R u36 Z2023 36),Z2851,Z3832⟩⟩,⟨⟨⟨Z288,Z4129,Z288,Z288⟩,Z1326,Z2352,(R u121 Z3132 121)⟩,⟨Z621,Z1546,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3318⟩,⟨(R Z906 u17 17),(R u44 (R u36 Z1835 36) 44),Z2691,Z3651⟩,⟨(R u85 Z1104 85),(R u121 Z2093 121),Z2897,Z3875⟩⟩,⟨⟨⟨Z403,Z4164,Z403,Z403⟩,Z1373,Z2374,Z3186⟩,⟨Z687,Z1573,(R Z2591 u122 122),Z3424⟩,⟨Z945,(R u37 Z1913 37),Z2791,Z3749⟩,⟨(R u85 Z1157 85),(R Z2168 u122 122),(R u57 Z2923 57),(R (R Z3919 u12 12) u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
