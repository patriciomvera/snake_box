import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2750126 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 155653) (lf 155653)) (lf 30239321546759) (lf 15906480269) (lf 15906676909)) (node (node (lf 756683911430455428) (lf 12214255651) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 5839052823) (lf 137454121795762)) (node (node (lf 7822230220957683957892) (lf 12214689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 100617327796375) (lf 69825364418591) (lf 17248952545)) (node (node (lf 52229017165847) (lf 136354743648356) (lf 52229017165847) (lf 52229017165847)) (lf 1728707) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 1409359877) (lf 123154966773776) (lf 1409359877) (lf 1409359877)) (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 132507191861423)) (node (node (lf 783713206245908614) (lf 15435874339) (lf 783713206245908614) (lf 783713206245908614)) (lf 16040583343) (lf 8120967253) (lf 7986667575)) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (lf 1531963) (lf 122609976598687) (lf 3293449)) (node (lf 6509830173) (lf 1026932878448541828) (lf 66527500755017) (lf 3391835))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 132506252353681) (lf 13577312604388730732592)) (node (node (lf 5570224147) (lf 116559507521576) (lf 5570224147) (lf 5570224147)) (lf 97318390276241) (lf 53332555817045) (lf 17114816731)) (node (node (lf 828750302433935496) (lf 876616) (lf 828750302433935496) (lf 828750302433935496)) (lf 8523341883) (lf 1153045214564942032) (lf 3457321)) (node (lf 417827) (lf 44535120453641) (lf 136905372803303) (lf 3424615))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (lf 1925307) (lf 6241820755) (lf 1007735)) (node (node (lf 10537312403) (lf 123157382692916) (lf 10537312403) (lf 10537312403)) (lf 11363716796102272647188) (lf 15101305037) (lf 14093884494345342271550)) (node (node (lf 981886983818403986) (lf 126458199326806) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551768223) (lf 107598678076773038304034852) (lf 3408183)) (node (lf 88255274414894044026257412) (lf 1053962173398220994) (lf 1941739) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506559) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88858040197222780681601030) (lf 7449731143) (lf 69826572574823)) (node (node (lf 112710479126669) (lf 1335363) (lf 112710479126669) (lf 112710479126669)) (lf 7449468967) (lf 122060220809414) (lf 7852564565)) (node (node (lf 30238650327047) (lf 139650191573046) (lf 30238650327047) (lf 30238650327047)) (lf 855785096552431766) (lf 140202833862875) (lf 3195139)) (node (node (lf 105014166282391) (lf 131956831289446) (lf 105014166282391) (lf 105014166282391)) (lf 55530505183301) (lf 1071984270166999206) (lf 3162443))) (node (node (node (lf 4630683653) (lf 131951059927056) (lf 4630683653) (lf 4630683653)) (lf 26940786663461) (lf 62127843434513) (lf 9372026984762366017742)) (node (node (lf 927837191354310790) (lf 1925283) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288719401) (lf 6376104027) (lf 17181909224)) (node (node (lf 100615985488007) (lf 1925315) (lf 100615985488007) (lf 100615985488007)) (lf 16845889723) (lf 9371954918371161129118) (lf 3293463)) (node (lf 123705863954589) (lf 56630687948871) (lf 62129454227529) (lf 3375457))) (node (node (node (lf 2617319431) (lf 126454307012636) (lf 2617319431) (lf 2617319431)) (lf 6789194545579406164104) (lf 5839167571) (lf 132507057856721)) (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 1466419) (lf 53332555767837) (lf 17248919773)) (node (node (lf 101165808402568) (lf 17046683720) (lf 101165808402568) (lf 101165808402568)) (lf 4228243487) (lf 1153045214564843680) (lf 3195179)) (node (lf 1466531) (lf 5436416009) (lf 132506789388457) (lf 3178861))) (node (node (node (lf 1122313) (lf 123155906297886) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 102762974726246480931749908) (lf 1007715)) (node (node (lf 117108525670547) (lf 15772057652) (lf 117108525670547) (lf 117108525670547)) (lf 828761849185206420) (lf 14832803997) (lf 1153061709118554334)) (node (node (lf 6241394717) (lf 136353804124246) (lf 6241394717) (lf 6241394717)) (lf 1144019321196232862) (lf 130307497435301) (lf 3522871)) (node (lf 125906229469349) (lf 7315497029) (lf 1941613) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 9663963152) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 16040730831) (lf 69826572574767)) (node (node (lf 918828892453707908) (lf 14227767331) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702695) (lf 999917328870719638) (lf 8121147495)) (node (node (lf 10256777044238822162438) (lf 14228676692) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136901614297269) (lf 123710025162911) (lf 3318163)) (node (node (lf 8191210140627843104918) (lf 16108052592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 55531042086981) (lf 1908841) (lf 3293515))) (node (node (node (lf 10000343173) (lf 10469269532) (lf 10000343173) (lf 10000343173)) (lf 10920940892388331929636) (lf 62128917192777) (lf 1974385)) (node (node (lf 6493974569610265067656) (lf 16644333688) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672361) (lf 16846135515) (lf 140754200363192)) (node (node (lf 7896026205551422750854) (lf 16644595832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 483381) (lf 6510338081) (lf 3178789)) (node (lf 10805813393) (lf 118211393151111) (lf 57731139051561) (lf 3539297))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 10994736881380318609442) (lf 14430150867) (lf 8892402629997261095088)) (node (node (lf 14161240211) (lf 136350717116456) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 15101305051) (lf 16779149532)) (node (node (lf 50029859676187) (lf 126458065109076) (lf 50029859676187) (lf 50029859676187)) (lf 69823216705567) (lf 106993846205060452603936802) (lf 3326251)) (node (lf 24741763391493) (lf 1695949) (lf 1117020816129425576) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 15771877406) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879686309) (lf 120960574963908) (lf 679987)) (node (node (lf 14295474325) (lf 12214362166) (lf 14295474325) (lf 14295474325)) (lf 11437260579116744491030) (lf 69825498701915) (lf 17249067257)) (node (node (lf 121506840682637) (lf 15033262176) (lf 121506840682637) (lf 121506840682637)) (lf 175926021586976) (lf 1062975421309026468) (lf 3440961)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 13429734148749316948012) (lf 3449251)))) (node (node (node (node (lf 1335443) (lf 9664225296) (lf 1335443) (lf 1335443)) (lf 100617059360903) (lf 13893165199) (lf 140203907735783)) (node (node (lf 96216999387271) (lf 15033172003) (lf 96216999387271) (lf 96216999387271)) (lf 12819226791) (lf 6510272585) (lf 8523800663)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (lf 12416622761) (lf 140202699612375) (lf 3449251)) (node (node (lf 2214846493) (lf 17047576702) (lf 2214846493) (lf 2214846493)) (lf 117111747289221) (lf 57731273498665) (lf 3424599))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 132506252353743) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850312) (lf 100066832859176) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62125695639569) (lf 14967070875) (lf 8255135803)) (node (node (lf 12416458903) (lf 14362001480) (lf 12416458903) (lf 12416458903)) (lf 368669) (lf 141302345490653) (lf 3227943)) (node (lf 1008894837821505680) (lf 1035941177349128326) (lf 66527500509225) (lf 3457381))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 1433763) (lf 14430134419) (lf 974965)) (node (node (lf 29139004465157) (lf 13087703092) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 14832853149) (lf 14093884496544902529118)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866551) (lf 59930162274341) (lf 3391797)) (node (lf 55528088969221) (lf 1794255) (lf 893035) (lf 3441009))) (node (node (node (lf 9731907717) (lf 11274616867) (lf 9731907717) (lf 9731907717)) (lf 15906218125) (lf 120960574849172) (lf 2056371)) (node (node (lf 99516339626117) (lf 117659958689846) (lf 99516339626117) (lf 99516339626117)) (lf 11437512784544503480342) (lf 69825498701855) (lf 141304358969569)) (node (node (lf 990879889489084556) (lf 139653010145376) (lf 990879889489084556) (lf 990879889489084556)) (lf 680003) (lf 108203214755541699262988326) (lf 3547567)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 132507057823917) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (lf 56628540153895) (lf 1695823) (lf 130307497500845)) (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 103367511432038389123694614) (lf 8121131109)) (node (node (lf 1237015) (lf 15772074038) (lf 1237015) (lf 1237015)) (lf 855785096552530086) (lf 69825364353055) (lf 141303956250849)) (node (node (lf 86441664369572614550798358) (lf 139653278580836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1859779) (lf 127008828350631) (lf 3424585))) (node (node (node (lf 2483101701) (lf 125353990062096) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447522) (lf 1712209) (lf 140203773452495)) (node (node (lf 927828394321764486) (lf 15436374118) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452239) (lf 8120868937) (lf 2039929)) (node (node (lf 14429905047) (lf 876611) (lf 14429905047) (lf 14429905047)) (lf 516155) (lf 140202699579551) (lf 3211535)) (node (lf 6509830161) (lf 1630279) (lf 66527500754985) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 117658213859356) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104447385737) (lf 1080987069898670284) (lf 132507192107241)) (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 132503030833321) (lf 53332555816989) (lf 17114816699)) (node (node (lf 87970997764232) (lf 1925192) (lf 87970997764232) (lf 87970997764232)) (lf 4228309039) (lf 1013431976714698912) (lf 3506473)) (node (lf 811043) (lf 4899528713) (lf 132506789404841) (lf 3457383))) (node (node (node (lf 13355901063) (lf 10603790366) (lf 13355901063) (lf 13355901063)) (lf 1053944579064430754) (lf 6241820741) (lf 974947)) (node (node (lf 12147925139) (lf 125356405981236) (lf 12147925139) (lf 12147925139)) (lf 101716973625493) (lf 123709890863261) (lf 141304358756543)) (node (node (lf 981886983952621714) (lf 14362173526) (lf 981886983952621714) (lf 981886983952621714)) (lf 860289795624386718) (lf 130307766132933) (lf 3424567)) (node (lf 99517413531813) (lf 1679437) (lf 1958123) (lf 3391859)))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1106053) (lf 1106053)) (lf 88859811084653856798556166) (lf 7449862223) (lf 62129856897103)) (node (node (lf 112710479093893) (lf 1597603) (lf 112710479093893) (lf 112710479093893)) (lf 4228243471) (lf 122060220809366) (lf 7852564533)) (node (node (lf 47832447049751) (lf 589891) (lf 47832447049751) (lf 47832447049751)) (lf 855784546461073558) (lf 123710025195679) (lf 3227907)) (node (node (lf 122608365609119) (lf 136354877866086) (lf 122608365609119) (lf 122608365609119)) (lf 55531042054213) (lf 1044962122311188646) (lf 3195211))) (node (node (node (lf 4630814725) (lf 136349106503696) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 62127843418185) (lf 8855513644349823500462)) (node (node (lf 82209907429036952849072136) (lf 16107044899) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 6241869851) (lf 140754200363192)) (node (node (lf 118208171532423) (lf 16107044931) (lf 118208171532423) (lf 118208171532423)) (lf 12550824091) (lf 9371950412022486253726) (lf 3359007)) (node (lf 10805829777) (lf 98530627489893313900199942) (lf 62129454227497) (lf 3473761))) (node (node (node (lf 4764803079) (lf 10469859356) (lf 4764803079) (lf 4764803079)) (lf 8560081976655523119240) (lf 6107603027) (lf 141303419314385)) (node (node (lf 10403111059) (lf 11275165736) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 53332555702301) (lf 140754267504860)) (node (node (lf 101165808386184) (lf 117661971955796) (lf 101165808386184) (lf 101165808386184)) (lf 8523341871) (lf 1153045214430625952) (lf 3244331)) (node (lf 1859747) (lf 99135754491495030974873608) (lf 136904835899561) (lf 3309933))) (node (node (node (lf 40134925950983) (lf 125354929586206) (lf 40134925950983) (lf 40134925950983)) (lf 368677) (lf 121510330785989) (lf 1007699)) (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 99517749035156) (lf 14832738461) (lf 1153061709118554302)) (node (node (lf 1946329101) (lf 139652339056726) (lf 1946329101) (lf 1946329101)) (lf 1144019320927797406) (lf 1062977070778040516) (lf 3277117)) (node (lf 125905424130181) (lf 7315628109) (lf 62129722662989) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 92368640737296) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 14027448463) (lf 69826438291503)) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (lf 12819243183) (lf 6510272597) (lf 8121147479)) (node (node (lf 10671546515) (lf 14362001475) (lf 10671546515) (lf 10671546515)) (lf 12416639145) (lf 140202833862863) (lf 3326211)) (node (node (lf 8191210140627843072142) (lf 16643981419) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 55531042021381) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 11074084997) (lf 10940022812) (lf 11074084997) (lf 11074084997)) (lf 10920940888539839889416) (lf 53331750363153) (lf 62129856946225)) (node (node (lf 7674566190327676371080) (lf 17046683683) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703085) (lf 14832853147) (lf 2056315)) (node (node (lf 10805764245) (lf 17046683715) (lf 10805764245) (lf 10805764245)) (lf 483357) (lf 6510321745) (lf 3227941)) (node (lf 15100813469) (lf 127007486173319) (lf 66528037642313) (lf 3342691))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 14698586323) (lf 9445818464107209818288)) (node (node (lf 7748434236364146507923) (lf 139649252048936) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 123709890977949) (lf 17181802716)) (node (node (lf 87421711769747) (lf 14227955796) (lf 87421711769747) (lf 87421711769747)) (lf 69823216672815) (lf 15504023779) (lf 3457327)) (node (lf 55528357437477) (lf 1679555) (lf 1117024664621465768) (lf 3342703))) (node (node (node (lf 9731907719) (lf 131951999451166) (lf 9731907719) (lf 9731907719)) (lf 11879686285) (lf 120960574963860) (lf 111830139851395718072385586)) (node (node (lf 12147925125) (lf 13087719478) (lf 12147925125) (lf 12147925125)) (lf 11437512784544503578662) (lf 69825498701911) (lf 17249067249)) (node (node (lf 121506572181645) (lf 15772418144) (lf 121506572181645) (lf 121506572181645)) (lf 1597507) (lf 1892455) (lf 3473729)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 13429720636300764741676) (lf 3473785)))) (node (node (node (node (lf 1597587) (lf 9664266256) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 16040845519) (lf 132507192058063)) (node (node (lf 113809185431687) (lf 15033720928) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 8120967255) (lf 8523800631)) (node (node (lf 12282224791) (lf 15301640259) (lf 12282224791) (lf 12282224791)) (lf 16711622837) (lf 122610245099679) (lf 3514795)) (node (node (lf 2214846481) (lf 136355548954736) (lf 2214846481) (lf 2214846481)) (lf 125907840311429) (lf 66528037642343) (lf 3473751))) (node (node (node (lf 13221601413) (lf 10469531676) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 123709085573265) (lf 111225344864161882050265136)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7583703057) (lf 14698569883) (lf 2089211)) (node (node (lf 12416376969) (lf 15033172040) (lf 12416376969) (lf 12416376969)) (lf 1423169371576303644) (lf 123710025212065) (lf 3375401)) (node (lf 1335331) (lf 4899528773) (lf 132506789404901) (lf 3539301))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 14698569875) (lf 1007733)) (node (node (lf 46731190509573) (lf 12080185396) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 123709890928845) (lf 14093884496544902529086)) (node (node (lf 120407060603027) (lf 139652204838996) (lf 120407060603027) (lf 120407060603027)) (lf 140200551866527) (lf 107598678076773038304280644) (lf 3473717)) (node (lf 55528894341157) (lf 1925327) (lf 909419) (lf 3457393))) (node (node (node (lf 92918464454789) (lf 11275624488) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693858444) (lf 1761367) (lf 1859795)) (node (node (lf 117108525670533) (lf 123157516910646) (lf 117108525670533) (lf 117108525670533)) (lf 93696104730988573316399126) (lf 69825364451415) (lf 141304358904033)) (node (node (lf 990878240020267148) (lf 126459138850916) (lf 990878240020267148) (lf 990878240020267148)) (lf 811075) (lf 108203214782563847118569510) (lf 3178821)) (node (lf 1368103) (lf 13758931085) (lf 16175177933) (lf 3219847))))) (node (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (lf 56628540203047) (lf 6376005711) (lf 8855504637150434525356)) (node (node (lf 24740957888517) (lf 548899) (lf 24740957888517) (lf 24740957888517)) (lf 4228243495) (lf 118211661586583) (lf 8121131093)) (node (node (lf 30238650327059) (lf 131953610063926) (lf 30238650327059) (lf 30238650327059)) (lf 855785096552530070) (lf 105784551419033653416149022) (lf 3162371)) (node (node (lf 86441664369572614550798350) (lf 15435915366) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1613893) (lf 131407143297191) (lf 3457353))) (node (node (node (lf 4630585349) (lf 126453501706256) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 62127843434569) (lf 140203773452463)) (node (node (lf 927837190414786694) (lf 1925155) (lf 927837190414786694) (lf 927837190414786694)) (lf 8781505959783715618958) (lf 8120967241) (lf 1693419988264583272)) (node (node (lf 118208171532435) (lf 1925187) (lf 118208171532435) (lf 118208171532435)) (lf 483379) (lf 140202699514015) (lf 3457297)) (node (lf 10625756950164884652048) (lf 56630151028807) (lf 57731273269289) (lf 3211615))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (lf 101716705222793) (lf 1080978823360118928) (lf 141303419363565)) (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 51133398294557) (lf 16846119099)) (node (node (lf 101165808402580) (lf 16107044936) (lf 101165808402580) (lf 101165808402580)) (lf 4228309023) (lf 1153045214564941984) (lf 3522857)) (node (lf 1351843) (lf 44535120437257) (lf 136904835915945) (lf 3506535))) (node (node (node (lf 13356032135) (lf 116558836432926) (lf 13356032135) (lf 13356032135)) (lf 1417261) (lf 6241820693) (lf 974931)) (node (node (lf 14295408787) (lf 126455917625396) (lf 14295408787) (lf 14295408787)) (lf 101167217918116) (lf 15101304989) (lf 140204578824383)) (node (node (lf 1286173) (lf 15772336214) (lf 1286173) (lf 1286173)) (lf 1144019321196298414) (lf 130307766132901) (lf 3473719)) (node (lf 125905692598437) (lf 6241787981) (lf 1925347) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 85771570872336) (lf 1204357) (lf 1204357)) (lf 88859811120685952352403462) (lf 14027448519) (lf 62129856897071)) (node (node (lf 112711552966797) (lf 589859) (lf 112711552966797) (lf 112711552966797)) (lf 7449600047) (lf 118211594469526) (lf 7852433461)) (node (node (lf 47832446984199) (lf 1597512) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974313) (lf 123710025162959) (lf 3252619)) (node (node (lf 7010483411371519295630) (lf 139653412798566) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 46734143692805) (lf 1071984270166769830) (lf 3244363))) (node (node (node (lf 78582687194285503361908741) (lf 139647641436176) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727112241189) (lf 62128917192781) (lf 9372026984762365821102)) (node (node (lf 82209907429036952849055752) (lf 16107462768) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7583703087) (lf 104576584825608357357961242) (lf 17181909176)) (node (node (lf 118209782210711) (lf 16107724912) (lf 118209782210711) (lf 118209782210711)) (lf 16845856923) (lf 1843297) (lf 3522847)) (node (lf 15100813471) (lf 98531217821735768159698950) (lf 66527500738633) (lf 3490145))) (node (node (node (lf 1543626759) (lf 15771861020) (lf 1543626759) (lf 1543626759)) (lf 8560118005452542083208) (lf 5704933395) (lf 9445818464107210014928)) (node (node (lf 12013723795) (lf 15771959336) (lf 12013723795) (lf 12013723795)) (lf 3959873587) (lf 12839366271999406604316) (lf 17181917420)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 8523341855) (lf 1859683) (lf 3260715)) (node (lf 1351717) (lf 647235) (lf 136905372803241) (lf 3342701))) (node (node (node (lf 40134925950981) (lf 126454441230366) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 117112149942421) (lf 1007667)) (node (node (lf 10537312389) (lf 136351522422836) (lf 10537312389) (lf 10537312389)) (lf 101167217803412) (lf 8265136760400524181660) (lf 1153061709118423230)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 516145) (lf 1062977070778040484) (lf 3375425)) (node (lf 125906229502117) (lf 7315496973) (lf 62129722662957) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 98965710602256) (lf 1335431) (lf 1335431)) (lf 127005875314855) (lf 14966972615) (lf 110620845065368920025317422)) (node (node (lf 9961593105863934074886) (lf 14362001443) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702671) (lf 5839167561) (lf 8121147447)) (node (node (lf 12282159251) (lf 14362894422) (lf 12282159251) (lf 12282159251)) (lf 136901614297257) (lf 123710025097375) (lf 3350935)) (node (node (lf 8191210140077751713934) (lf 16644923512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 97926090784102505085681668) (lf 66527500755045) (lf 3490125))) (node (node (node (lf 13221568645) (lf 92369446043676) (lf 13221568645) (lf 13221568645)) (lf 10920940892388331929608) (lf 62127843385361) (lf 62129722499121)) (node (node (lf 7674638247921714299016) (lf 17046986878) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288670225) (lf 14967070931) (lf 8523833435)) (node (node (lf 12416376981) (lf 17047249022) (lf 12416376981) (lf 12416376981)) (lf 434221) (lf 6510223393) (lf 3309861)) (node (lf 123705863938193) (lf 127008023044231) (lf 66528037642281) (lf 3375461))) (node (node (node (lf 9597689991) (lf 10603487262) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 14295916691) (lf 9445818464106941382832)) (node (node (lf 1220629) (lf 100067638165556) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 14832853205) (lf 2089087)) (node (node (lf 102815008792731) (lf 15772319828) (lf 102815008792731) (lf 102815008792731)) (lf 69823216672799) (lf 8634112179769926238370) (lf 3522863)) (node (lf 29139809902597) (lf 1794253) (lf 1117024664621449384) (lf 3375473))) (node (node (node (lf 92918464454791) (lf 136350046027806) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 117112082825364) (lf 2056419)) (node (node (lf 14295408773) (lf 12214403126) (lf 14295408773) (lf 14295408773)) (lf 11437512784544503578646) (lf 69825498701903) (lf 17249067233)) (node (node (lf 720662262378037388) (lf 131956428636256) (lf 720662262378037388) (lf 720662262378037388)) (lf 565315) (lf 108203214782563847118798918) (lf 3506497)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 16175177957) (lf 3506553)))) (node (node (node (node (lf 873787397950718084) (lf 116557896908816) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427527) (lf 14966972559) (lf 132507192058031)) (node (node (lf 113810124972175) (lf 15301640227) (lf 113810124972175) (lf 113810124972175)) (lf 16040452263) (lf 8120885321) (lf 7986798679)) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (lf 16711622825) (lf 140202699612319) (lf 3547567)) (node (node (lf 6509830175) (lf 139654083887216) (lf 6509830175) (lf 6509830175)) (lf 125908377182341) (lf 62129454243913) (lf 3490135))) (node (node (node (lf 11074183301) (lf 13087506460) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 132506252353741) (lf 13577312605488510795824)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 97318524493969) (lf 9224371956933029675162) (lf 2056411)) (node (node (lf 12416458901) (lf 15301640264) (lf 12416458901) (lf 12416458901)) (lf 1564735) (lf 141302345490641) (lf 3408169)) (node (lf 303139) (lf 40136939708425) (lf 136904835916005) (lf 3359079))) (node (node (node (lf 11208351879) (lf 100066161770526) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 8043744303020015894674) (lf 958563)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 15101305045) (lf 14093884496544902398014)) (node (node (lf 981871590655615122) (lf 123159664394326) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015642808479) (lf 107598678076773038304280612) (lf 3522869)) (node (lf 55528894275589) (lf 1794243) (lf 876643) (lf 3482023))) (node (node (node (lf 11342520453) (lf 12080021539) (lf 11342520453) (lf 11342520453)) (lf 1433647) (lf 6376054855) (lf 1859763)) (node (node (lf 117110136348821) (lf 125356540198966) (lf 117110136348821) (lf 117110136348821)) (lf 105015777091751) (lf 69825364451359) (lf 17249018097)) (node (node (lf 990879889489035404) (lf 15772450916) (lf 990879889489035404) (lf 990879889489035404)) (lf 1614019) (lf 128108608643239) (lf 3227975)) (node (lf 30239724216359) (lf 15906611405) (lf 16175177901) (lf 3416479))))) (node (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (lf 56628540137479) (lf 6375989319) (lf 1957999)) (node (node (lf 86321394720901) (lf 1597475) (lf 86321394720901) (lf 86321394720901)) (lf 3154436111) (lf 122609976533143) (lf 8121131061)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 123710025195735) (lf 3187075)) (node (node (lf 122606352326811) (lf 15772467302) (lf 122606352326811) (lf 122606352326811)) (lf 46734412161093) (lf 1071984270166999238) (lf 3539273))) (node (node (node (lf 2483200005) (lf 15771762704) (lf 2483200005) (lf 2483200005)) (lf 1384489) (lf 62128917192783) (lf 131407143362735)) (node (node (lf 927837191354318991) (lf 1335403) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450033) (lf 1794139) (lf 141303956185273)) (node (node (lf 118209782145171) (lf 1597547) (lf 118209782145171) (lf 118209782145171)) (lf 12819325083) (lf 9371954918371161194702) (lf 3490065)) (node (lf 10805829789) (lf 56630687899719) (lf 66528037642341) (lf 3318163))) (node (node (node (lf 1543577607) (lf 125354795368476) (lf 1543577607) (lf 1543577607)) (lf 128105521225897) (lf 1728595) (lf 141303419347177)) (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328720) (lf 53332555767885) (lf 17249034461)) (node (node (lf 101165137297544) (lf 16643981384) (lf 101165137297544) (lf 101165137297544)) (lf 8523341879) (lf 9445746397716005126304) (lf 3162411)) (node (lf 1368227) (lf 4899512329) (lf 136905372803301) (lf 3539303))) (node (node (node (lf 7305658333200028598407) (lf 117658348077086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401453) (lf 5704818709) (lf 974899)) (node (node (lf 99516339626131) (lf 12080472116) (lf 99516339626131) (lf 99516339626131)) (lf 101167217918100) (lf 14832804045) (lf 140203773386943)) (node (node (lf 2214830093) (lf 131955757547606) (lf 2214830093) (lf 2214830093)) (lf 1144019321196298398) (lf 128108474179749) (lf 3506487)) (node (lf 99517145063557) (lf 7315529805) (lf 2056427) (lf 3539315)))) (node (node (node (node (lf 1335429) (lf 86871082516496) (lf 1335429) (lf 1335429)) (lf 96218610196615) (lf 14966989007) (lf 69826572574799)) (node (node (lf 918828891648401540) (lf 1335368) (lf 918828891648401540) (lf 918828891648401540)) (lf 91277957943850287122137102) (lf 122060220711062) (lf 8523817079)) (node (node (lf 10256777031044682629126) (lf 14227767363) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12416639157) (lf 140202833862871) (lf 3293443)) (node (node (lf 8191075032088930599054) (lf 16107044971) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 55530236715013) (lf 1071983720075411622) (lf 3260747))) (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (lf 10920688686960707141640) (lf 62127843418129) (lf 9372022478413690945710)) (node (node (lf 114908697059465) (lf 16643981347) (lf 114908697059465) (lf 114908697059465)) (lf 3288703017) (lf 14967087323) (lf 16712007864)) (node (node (lf 118209782145159) (lf 16643981379) (lf 118209782145159) (lf 118209782145159)) (lf 1126004372998078618) (lf 6510338141) (lf 3293473)) (node (lf 123705863954577) (lf 127008023109831) (lf 66527500738601) (lf 3514795))) (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 6107586579) (lf 9445818464107210014896)) (node (node (lf 12013756563) (lf 131952670539816) (lf 12013756563) (lf 12013756563)) (lf 3691405331) (lf 123709890978005) (lf 17181917404)) (node (node (lf 32437673631771) (lf 125358553464916) (lf 32437673631771) (lf 32437673631771)) (lf 69823216705591) (lf 6913040483) (lf 3309867)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 1080992019110461608) (lf 3244399))) (node (node (node (lf 40134926016521) (lf 10604077086) (lf 40134926016521) (lf 40134926016521)) (lf 892973) (lf 121510330671253) (lf 811059)) (node (node (lf 12147990677) (lf 139650057355316) (lf 12147990677) (lf 12147990677)) (lf 1499191) (lf 1826911) (lf 1148555359906676926)) (node (node (lf 86322065875085) (lf 126458870415456) (lf 86322065875085) (lf 86322065875085)) (lf 401441) (lf 1044961022799544484) (lf 3408193)) (node (lf 125906229436549) (lf 100344827939109294114897932) (lf 62129722466349) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 16040714439) (lf 110621361578709332567638062)) (node (node (lf 87420906365063) (lf 14362632278) (lf 87420906365063) (lf 87420906365063)) (lf 16040468655) (lf 8120885333) (lf 8523800679)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (lf 16711622839) (lf 140202833862815) (lf 3391749)) (node (node (lf 1318945) (lf 17046683755) (lf 1318945) (lf 1318945)) (lf 125908377247941) (lf 57731273498697) (lf 3375445))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331913224) (lf 62128917192721) (lf 13577312605488510992464)) (node (node (lf 7674638256168252850316) (lf 98967321215016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703081) (lf 16846151899) (lf 8523833403)) (node (node (lf 10805764233) (lf 14227767368) (lf 10805764233) (lf 10805764233)) (lf 434205) (lf 12986944728738600452128) (lf 3211559)) (node (lf 15100813457) (lf 963883583311200390) (lf 62129453998121) (lf 3391845))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (lf 1925293) (lf 14698602707) (lf 9445818463007429755056)) (node (node (lf 46732801122323) (lf 12080144436) (lf 46732801122323) (lf 46732801122323)) (lf 12550856883) (lf 121510733455517) (lf 69826438225983)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 105015911309471) (lf 1876069) (lf 3375413)) (node (lf 55528894308389) (lf 1695939) (lf 1925227) (lf 3408241))) (node (node (node (lf 11342520455) (lf 139648580960286) (lf 11342520455) (lf 11342520455)) (lf 15906218149) (lf 990909030104334484) (lf 2056403)) (node (node (lf 14295670933) (lf 116560447045686) (lf 14295670933) (lf 14295670933)) (lf 11437512780695877238806) (lf 53332689936415) (lf 141304358969585)) (node (node (lf 990879889489084564) (lf 136354475212896) (lf 990879889489084564) (lf 990879889489084564)) (lf 581699) (lf 108203214782563847118798886) (lf 3522881)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 132507057823949) (lf 3539321)))) (node (node (node (node (lf 1089541) (lf 117657408552976) (lf 1089541) (lf 1089541)) (lf 127005875298439) (lf 16040714383) (lf 140203907735759)) (node (node (lf 113810124955783) (lf 15302156388) (lf 113810124955783) (lf 113810124955783)) (lf 12819226767) (lf 6510256201) (lf 7986798647)) (node (node (lf 12282159239) (lf 15435874371) (lf 12282159239) (lf 12282159239)) (lf 1116994424628740264) (lf 140202699579599) (lf 3383707)) (node (node (lf 2214830097) (lf 139654620758136) (lf 2214830097) (lf 2214830097)) (lf 954875284410613892) (lf 62129454243881) (lf 3539287))) (node (node (node (lf 13221666949) (lf 10469572636) (lf 13221666949) (lf 13221666949)) (lf 128104447402121) (lf 123709085556881) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 11274879016) (lf 1543675923) (lf 1543675923)) (lf 132503030849705) (lf 1810525) (lf 2056379)) (node (node (lf 12416360585) (lf 15435874376) (lf 12416360585) (lf 12416360585)) (lf 4228341791) (lf 141302345490593) (lf 3424553)) (node (lf 319523) (lf 5436416071) (lf 128108608659625) (lf 3408231))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (lf 1532067) (lf 1744981) (lf 958515)) (node (node (lf 46732801122309) (lf 117659824472116) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 123709890928797) (lf 14093884496544365527102)) (node (node (lf 981886983952629915) (lf 125358687682646) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551833775) (lf 107598678058756990325784612) (lf 3359031)) (node (lf 88255274378863047984037892) (lf 1925339) (lf 1007723) (lf 3539313))) (node (node (node (lf 11342585993) (lf 12080930868) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 6376054807) (lf 1728691)) (node (node (lf 117110136283269) (lf 126456051843126) (lf 117110136283269) (lf 117110136283269)) (lf 101717107859607) (lf 69825364418639) (lf 17249018081)) (node (node (lf 1302559) (lf 131956697071716) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 131407277777095) (lf 3293511)) (node (lf 56628003282983) (lf 14832738445) (lf 15906676941) (lf 3359103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x268625284a1126d 0x268e4a5849b1299 0x268c250849712b9 0x269627488509347) (w 0x724d3c3370da2 0xc124d4c07300f2 0x79c17649ab85a2 0x10824d7c0f9135b)) (q (w 0x58c28a819300c6 0x26c612d8293052e 0x1f5c3dbc7fd0f6d 0x26ce1fd808e8faf) (w 0x1d7a4dac51f0911 0x7f417949b79002 0x1d2c0ef825106a6 0x1c2c383870d0e62))) (q (q (w 0x1cc634d80090e0a 0x1b6a4dcc67d0b11 0x26c05a49bb8c12 0x1ba24dec3e10122) (w 0xfc1d049bf8cee 0x1b2c23884730bea 0xbd24e0c4530d7a 0x1d9c4e1c6dd0cda)) (q (w 0x1e7438c871b100a 0x142c1f0471b8f32 0x19dc23947678a2a 0xbd23cec6cb0f33) (w 0x271e08589c58596 0x122a4e4c6bb0d95 0x20043ff49cb823a 0x44c08c801c939b)))) (q (q (q (w 0x274637889c8939f 0x274e47585f511c5 0x27564ab85f5129d 0x15d24ebc1ad0291) (w 0x20043f549d98a9e 0x3dc23949db8ffe 0x1e2e3fd878a93bb 0x19ca4efc6bb0d9d)) (q (w 0x1ac23f0c71f0fc2 0xc6c46849e18de2 0x1bc435449e38632 0x279e2cd863e93cb) (w 0x1d5a4f4c65d0d49 0x1ebc3d649eb936e 0x14da4f6c7750f5b 0x27c640489ef8f5a))) (q (q (w 0x23b24f9c5110915 0x278e4f188b7063a 0x98a4fac6bb0d99 0x7140f181e912fa) (w 0x27e61a386dc93ef 0x277a4fdc8010ed9 0x26dc3b649fd8dea 0xdc4500c2f313ff)) (q (w 0x214418e88349407 0x20dc07b8840940b 0xa2c14382f2940f 0x28263af82f2850f) (w 0x236a505c2cb05c1 0x1f52506c93701ee 0x28463de8a0f9002 0x3dc4ac4a138c7e))))) (q (q (q (q (w 0x17d43694a1591da 0x1c463888728942f 0x23bc394c0f712b5 0x1d3c3d387909433) (w 0xc1a50dc251079e 0xb541734a1d8426 0x94438a8750943f 0x288622884728ea3)) (q (w 0x272a511c2130611 0x3c446e49cb8a46 0x11ca503ca0701de 0x69c42c4a2589d2) (w 0x27b64f68370944f 0x1d62514c27104c5 0x24c400e47598ffa 0xc4c48049319162))) (q (q (w 0x17ec3694a2b9196 0x251a517c4eb145b 0x98a518c8bf063a 0x27ec3ff435986b2) (w 0x1232519c37113f7 0x14fc3674a358cfe 0x6cc0d38868946f 0x28ee2f486d29473)) (q (w 0x1dc43f7c7f10fdd 0x28fe1b886a5147b 0x29060d684dd0a89 0x20fa521c1b30285) (w 0x14442474a45866e 0x292640087bc948f 0x1ad436e4a4b8f6a 0x293e33f8306949b)))) (q (q (q (w 0x12f2525ca4b0af1 0x13842a04a518d7a 0x2956164830694a7 0x27f23a7c74f04a1) (w 0xc744bb4a5789ba 0x283c3ff4a59918a 0x296e27286ce941f 0xf82317c4170c5d)) (q (w 0x12f252ec4af07ee 0x720adc45b02b6 0x45c42bc85710c2 0x219a430c11d0242) (w 0x218444b8915139e 0x224c4e7886494bf 0xc1c44149cf9222 0xb9a530c1c70392))) (q (q (w 0x39400e4a6385a2 0xadc5014a6581ea 0x25ac4b383470d36 0x52a501c6f10dfa) (w 0x64a533c19700d2 0x207c43380b90276 0x280c0cb81a3033a 0x237c16582990522)) (q (w 0xc6c46188f90442 0x1abc354831d062e 0xedc20c840d082a 0x1940fd81c706fe) (w 0x29a61ce84749407 0x299423a8a5d08e5 0x236c24f88dc94bb 0x17a42b6894e94cb)))))) (q (q (q (q (q (w 0x54c4d44a6b83ae 0x218c05c811d031a 0x122a4d4c81b107e 0x237252ec45114ba) (w 0xc6c46a4a6d8636 0xc5c47b4a6f862e 0xb74363868094e3 0x297409a811708e6)) (q (w 0x127c47b4a5d88a2 0xfd43684a7391ea 0x1b7422186b309d6 0x674298883f1352) (w 0xdc40cb81a30342 0x1c7c38c876d100a 0xadc179875f0ec6 0x25244a283470d36))) (q (q (w 0x1c660fd81c70a5a 0x8c432081cd14d5 0x1d7c38f873b0faa 0x10c42db82b705e6) (w 0x256c4ab83470d36 0x29cc1658719093e 0xa641488a5d14ca 0x88412d825d0536)) (q (w 0x7ec0e383170636 0xdfc37e86f1044e 0xd1c179471980ca 0xebc38c86ae9353) (w 0x1c662c085831406 0x884466825b14b9 0x1abc18b831b063a 0xebc03281c706fe)))) (q (q (q (w 0x1c642c085831406 0x297624f88c09407 0x29ae351831d1462 0x1aba53aca5d117d) (w 0x160438c8a0314d6 0x52a38cc5810d52 0x1fc43b84a0381da 0x124c49b4a6b8e7e)) (q (w 0x29e638c8a778932 0x63420a84b90a4d 0x1b1c239418d8326 0x1c743cf45278d02) (w 0x111c363c7690906 0x44c16e852705ee 0x218c0c68103026a 0x14b41d1819d0a62))) (q (q (w 0x11ec2c181fb038e 0xd1c4a445278932 0x63443b453186e2 0xbdc1a283470206) (w 0x1db438f875f05e6 0x7ec29685270a62 0x14c20c6c49908f6 0x25240cb83471402)) (q (w 0x1bc424c81fb031a 0x23d414d825b0636 0x71c18e82210532 0x1c6424c86a900ca) (w 0x160453c86af062e 0xb2c37e8945056e 0xc5c51888f50d42 0x160435786a30d52))))) (q (q (q (q (w 0xc6c46d87190932 0x160435787190932 0x149e3628680831b 0x14c60ce834d06e1) (w 0x1ba22c1c7f10f05 0x1fc43b146c58d76 0x1b741798719900a 0x1d2c3f4870a8ec7)) (q (w 0x1fc439f47838012 0x1c7e38f8a088e7f 0x12f60ab84d90979 0x26a23cfc2d304c5) (w 0x17fc2b64a018d36 0x28c633782f29413 0x1a6c53cc2cb05e5 0x29f60eb855e94f7))) (q (q (w 0x64c0c7832706c9 0x1c4e38a871294ff 0x1a0238ac2d501a5 0x39c50f4a8185ae) (w 0x2a0e0eb8230943f 0xb5c1314a858b56 0x29ee1a38a7a950f 0x157a544c6bd0d01)) (q (w 0x271a545c1d70b62 0x1b0c13149c78d42 0x2a3615b82348d87 0x1c2e386870b0011) (w 0x1c3646d838b11c5 0x2a3e47e838b11e9 0x71c10d8a870609 0x2a4616882e4950f)))) (q (q (q (w 0x1da23a2c71d0e89 0x2a4e17987698e3a 0x94238ec71d0eb9 0x1d2c128475d8f06) (w 0x1e0e2d8897e8e97 0x1f6a3c6c78d079d 0x1bc44c147db8fba 0x1bc437e899c952b)) (q (w 0x2a6633c82ea952f 0x1cf254dc2b71509 0xf41734a9d8f6e 0x1e163ee8784953f) (w 0x206a550c0cf05b9 0x5f2551c431086e 0xc445484aa5810e 0x2aa618889aa954f))) (q (q (w 0x1b72555c6010ad9 0x26a64d48aad8cda 0x1c1638387050011 0x1b0a383c7dd0e81) (w 0xd1417c46c38bce 0x1aec37547418d42 0xbe433382f0955f 0xbe6264883885e3)) (q (w 0x15ba558c2cb05ed 0x16c41194ab3873a 0x54c0bb4ab583ae 0xede1bf83b6956f) (w 0x1a0255cc39d08f1 0x110a55dc45505b2 0x6c405880b90112 0x2afe03c80b2957b))))))) (q (q (q (q (q (q (w 0x1cea560c337109d 0x1d7e3af8ac39002 0x522562c31d0d61 0x65c0a24ac78356) (w 0x2b2e1a28a789593 0x1aba566c34d0db9 0x11442454acf863a 0xcb4195868095a3)) (q (w 0xf3c3c587a495a7 0x2b560438abe8f17 0x1aba56bc29b0149 0x27fc1784ad98636) (w 0x16043544adb86e2 0x2b7e18886aa95bb 0x2b740c686ff12f1 0x2b8e206854295c3))) (q (q (w 0x2b82572c3170d5d 0x11d256ecadd0de2 0x20043da4ae188a2 0x2ba624a893a95cf) (w 0xc12566c5011599 0x1572575c3170236 0x1b62576c2e10cde 0x54450d4aef8c12)) (q (w 0x2b9c3ff414f829e 0x2b9e507863e8fff 0xda2578c7f11009 0x162a579c25304aa) (w 0x2bde2de8af58aa6 0x2a9a57cc50d0911 0x122254fc2d1153e 0x123257dc4570a0e)))) (q (q (q (w 0x1bb257ec12708b2 0x7d41724aff8a2e 0xc1a580c25505a6 0x18b2581c06300ca) (w 0x9d40be4b05882e 0x2c262a98588960f 0x1f0431c87f10fb1 0xc1414c82248fb3)) (q (w 0x18fa585c67f149e 0x1f642bb4b0d8faa 0x2c3e02c81488fb3 0x3cc0a5803305d1) (w 0xbec33884829623 0x18e217dc7650f36 0x19a42ba479b8fae 0x42c28082fa8faf))) (q (q (w 0xf0431f42fb86aa 0x2c4e2f486cc8783 0x216a578caf10f81 0x1d9e46c88e90ece) (w 0x15223e1c7dd0f85 0x14442a44b158872 0x10e42868548962f 0x10f4271854a9633)) (q (w 0x141c26985449637 0x1ef656187bc963b 0x2b0e2468581060d 0x5123dcc7dd0f71) (w 0x1aba58fc1490062 0x3bc1764b218b7a 0x2c960aa832e9647 0xbb2593c3850abd))))) (q (q (q (q (w 0x24fa594c0310066 0x1b32595c5b90b46 0x18244a84b2d8bea 0xa4c5144b2f92ae) (w 0x2cc602d858a9453 0xb92599c0f708e9 0x19f41744b358cfa 0x2ce62288b32966f)) (q (w 0x2259dc3f50a95 0x143c24747138e26 0x154c2dd858a967b 0x2d0610f8306967f) (w 0xd62566c6991599 0x7bc174435986be 0x26ac14c83069687 0x153c2bb4b4585a2))) (q (q (w 0x2d26287848a968f 0x2d2e006800b0261 0x2d360fd833d0611 0x20a25a7c6090c71) (w 0x1dda5a8c2b7056a 0xd644d547778ef2 0xe9c2a7857896a7 0x2d5e35986d096ab)) (q (w 0x1a025aac69d16a9 0x2bc43704b598192 0x1a641d386090af6 0x1f063f887c096b7) (w 0x161a5aec4dd08e5 0xd423a4b5f8aa6 0x1cb63bc872c96c3 0x25125b1c11b0289)))) (q (q (q (w 0x15c25b2c5b90b6a 0xd6c3764b678cea 0x7d2361c6c304c6 0x26ca5b4c03904ea) (w 0x17456b49b38076 0x2da60e28b6895af 0xb72111c1c70445 0x178c31442dd8392)) (q (w 0x18ae2f1862a8c53 0x15521dcc37f0771 0xe0422e45558706 0xe7e1be839e88bb) (w 0x8821d0c37d0741 0x71c1124221838e 0x18b62f1862c844b 0x7d2302c5e10c09))) (q (q (w 0x7140f841f5838a 0x7de0e281f683e3 0x7ca0fcc1c503f1 0x178c31741f3838a) (w 0x2a861958aa08c5f 0x2c12514c1c51451 0x17642f94b058bc6 0x17c62ec85f08be7)) (q (w 0x832104c1bf0411 0x6fc105420d837e 0xeae1bb83aa8417 0x185a1d6c3770759) (w 0xdd41ca46178bb6 0x18562ed8614872b 0x77a2a8c5dd0aa1 0x6f40f041df837a)))))) (q (q (q (q (q (w 0x282e3438a0a83c3 0x2b5254fc311153d 0x165c5aa4ad58362 0x26ee34b89ba96ab) (w 0x27e25b5c68f0db9 0x1a2c54549f98d36 0x1d0608587409517 0x1c6a17dc69b05f5)) (q (w 0x97c580471b8d36 0x27061ee89c09603 0x2d6a3b1c69b0ec5 0xa544d84b5b8b3a) (w 0x26f600b89bc9363 0x22398c1bd0e61 0x1c24004470f8e1e 0xb638b802c8013))) (q (q (w 0x942384c74704a1 0x1d3412847178e92 0x1d1e3a9828e84a3 0xf3a147c755051d) (w 0x1e3c1e747498f12 0x1d4e3c883ce8e9b 0xfba1e7c793079d 0x1e8425643ef8f2a)) (q (w 0x15463d98550895b 0x19ca3aac7e30ce5 0x1f9c33947898fca 0x1cae400872a8ce7) (w 0x12b2016c7fd0059 0x1ff43aa44ad8ffa 0x1c963ee87248eab 0x1e223a3c7dd0e8d)))) (q (q (q (w 0x1ebc39347898fe2 0xfbe3d783ee8e4f 0x1c22147c779051d 0x1fe43a447098ff2) (w 0x263fd80088e93 0x1cca38bc7fb0e2d 0x1fa439c47338fd2 0x1de63f4877c8e73)) (q (w 0x1d32128c7d104a1 0x1e9c390474d8fa2 0x1cbe3d3872e8e43 0x1c3a3bec7a70efd) (w 0x1e9c3a9470f8f4e 0x1dfe494801c8ea7 0x721ebc3d70039 0xdf400e43818702))) (q (q (w 0x1e3e443801c86fb 0x723c8c9270039 0xdfc00e437386e6 0xe0e1c1801c86ff) (w 0x721e9c3d30039 0x22f400e43dd87ba 0x1e5648e801c8f27 0x723d0c90d0039)) (q (w 0x24d400e47a79222 0x1ece496801c8f5f 0x723e8c9150039 0x248400e47dd91e6) (w 0x1f9648c801c8fc7 0x723f3c8d90039 0x6c1f0401d907a 0x1fa644583e08037))))) (q (q (q (q (w 0xf82008c01107c1 0x22a43f44017802e 0x1dfe454877e87c3 0x2a822aac1cb0aa9) (w 0x6ec3c747e98392 0x1e4645387908f1f 0xe0a1b9c88906e5 0x70c2a843838396)) (q (w 0x1e4e43d87928aa3 0x1e823cac89f0f29 0x224c3d347a1911e 0x1ebe45a87ae8f4f) (w 0x1f423d9c8ad0f65 0x220c3ee47d1912e 0x1f8e45187e28fbb 0x1f9a3f2c89b0fc9))) (q (q (w 0x20cc00e47e790fe 0x1fc65438308803b 0x26c23fcc3d51381 0x2c4de47fb8026) (w 0x20060eb8aec8ffb 0x28fa41ec1d70ac1 0x16bc49e4887869a 0x6c49848898b72)) (q (w 0x222e4ca8011002e 0x22f608f811506f9 0x236608f81151261 0x23ce1a2810b05e9) (w 0xbd2486c2150b15 0x144c00b49118ed2 0x19dc36749158a12 0x137448ec4731233)))) (q (q (q (w 0xb1e14982c69243 0xb9a493c355138d 0xb5417449298cf2 0x3d43c9492d83d2) (w 0x127449b493581ca 0x1a0c4a749b1892e 0xe9c47249bd8d0a 0xa841b149c191b6)) (q (w 0x2a1e35d86c50dda 0x2a86475860911c9 0x2bb61a683451211 0xba251fc2bb147d) (w 0x16b44c14b6d83ce 0x16cc49e4b6f9292 0x16b447a4b718b4e 0x16b449b4b7391fa))) (q (q (w 0x169c4ab4b75929e 0x10e42a04b77929e 0xdf25bdc51316f3 0x11e44ee8b7d88aa) (w 0x218c1a288f496ff 0x1a0c34388e29703 0x236c2d688e29707 0x2e1e27486d2970b)) (q (w 0x1acc2c786070db5 0x1adc4fc4b898cea 0x2e3621180ba9717 0xb4c5c7c03d05c9) (w 0x1dec1ca4b919602 0xbb45b4817c872b 0x2e4e13b86048ef7 0x15da5cac6bb0dd9)))))))) (q (q (q (q (q (q (q (w 0x2e5e2a786090406 0x18da5ccc4f11499 0x19dc2464b9b8bd6 0x2e7e1018b46973b) (w 0x2e862ec85db0c71 0x2e8e0df81bd0461 0x1af428d84570979 0x116409280d2897b)) (q (w 0x2e96073815305aa 0x1f2e3a987cb0be5 0x1fca5d3c2cf05e9 0x16ac4c04ba98e0e) (w 0x148c5ca4bab8b6a 0x2ebe1fe8604975b 0x1daa5d8c069046d 0xe82128c33b04a2))) (q (q (w 0x13bc36e433b8082 0x2ece10185788ed7 0x2ed61aa84f90dc1 0x11ca5cbc69b172d) (w 0x1b3a5dbc4e901fa 0x3fc2394bb987fa 0x148428d888a9777 0xbca5dfc48b177b)) (q (w 0x5c3d74bc18cda 0x15d25e1c9990022 0x1b725e2c54f0c12 0x157444e435186a2) (w 0x270a5e3c1bd0386 0x1ea43b489c3939a 0x14842474bc98f62 0xa0414186da9797)))) (q (q (q (w 0x1d243e485f0979b 0x2f045e647498bb2 0x17c25e7c28104fe 0x1bcc36245f184d2) (w 0x2f4e2ee855c97a3 0x15e25eac6f31729 0x6f41194bd78cde 0x1442bc4bd9837e)) (q (w 0xa0c13f8b4680a3 0x146027805097b7 0x156a5eec33d05e5 0x19e43674bdf8a9e) (w 0x1d443e64be185d6 0x1b625f1c5d90be2 0x2daa5f2c5df0bb6 0x1b2a5f3c3410d6e))) (q (q (w 0x17645e94be98bd2 0x2fae020837c97a7 0x1e525f6c0270465 0x2fbe008801b002e) (w 0x8da5f8c691168d 0x7145f54ba99752 0x2fce096830a97d7 0x2fd61d184ef091d)) (q (w 0x2438b81fd11e1 0x2fde35b86da8013 0x27d25fcc61f0d89 0x1bcc4ef4bfb8bfa) (w 0x18563e9861497fb 0x1d3a3bcc7790f19 0x1622157c2a9055e 0x1f423e9c61d0436))))) (q (q (q (q (w 0x259400d8011002e 0xdc4535823497ff 0x1b8433086de9803 0x1b861b889fb0dbf) (w 0x1b7a4fdc6bf0da1 0x26dc4e14c0395e2 0x301634f8b9e9387 0x8ca603c7bd0469)) (q (w 0x153c101855f153a 0x2e7c2048578953b 0x80c34f854f0b32 0x2e7e1d1848e8813) (w 0xfdc1d04c098206 0x3ac605c47308ea 0x1afc3664c0d801a 0x1b1415086c2981f))) (q (q (w 0x7d25fdcbfb172a 0x30461888a91153e 0x304e13185fd0d99 0x304260ac6f70d59) (w 0xe8260bcaa915e6 0x11d41fb8c198022 0x1da43e34c1b88e6 0x13d42788752983b)) (q (w 0x1c7e38f873a89e3 0x2f0e4cc801b1785 0x26a260fc69b0db5 0x30864db89a9939a) (w 0x1bdc611c5c10d51 0x309e37b86a8984b 0x1b7a614c80b0dbd 0x148c42f4c2b8c0e)))) (q (q (q (w 0x301c2bc4c2d9266 0x16642a7869f0406 0x30be37889f4980f 0x30023c1c5b70f05) (w 0x1bc45ca4c3183f6 0x110e20684429867 0x30d60e481c505c9 0x30de248867b0b15)) (q (w 0x2eca61cc3b50919 0x5c3d94c3b8d3e 0x270a61ec9910036 0x1a6c5e449c38d36) (w 0x72454483e09793 0x270a61fc38306fe 0xa7411049c3868e 0x1552620c58b0b0e))) (q (q (w 0x1db41b84c438bca 0x2b6a622c3471386 0x31261a28c478406 0x3002625c0eb08e9) (w 0x2e3c1734c4d8406 0x313e150862a971f 0x30ba628cb950d8a 0x40c1784c539772)) (q (w 0x315e22c838098ab 0x272262cc08902f9 0x2a9a62dc5fb09ce 0x1aec60886cd04ee) (w 0xd343704c118de2 0xe8262fc4f918bb 0x8141794c6187f2 0x1222631c69f0686)))))) (q (q (q (q (q (w 0x2b742c44c658a32 0xee256ec6d50b0e 0x15fe2bf8c67882e 0x18c20a8487076d) (w 0x436086820a98d3 0x6440c7829f0149 0x31ae37f86ac853f 0xd9e1b3825b06d5)) (q (w 0x2421b5c6f90d59 0x9cc01b83ff02e6 0x2daa01bc0b30172 0x14ec51b417389de) (w 0x28de38086ca84e7 0x1b2a636c4dd08f1 0x15fc3744c6f8bea 0x31ce02d83b898e3))) (q (q (w 0x31d6245848d0a1a 0x2cc24f9c11d13e5 0x1640a34b3180b2 0x192c2214c77860e) (w 0xf540488293016a 0x14a457981b906d2 0xb5c18486e30316 0x2c0c1d8806500be)) (q (w 0x110e228848d0916 0x122a325c5e90ab5 0x1e40a54c798246 0x1ab263ec0ed18f7) (w 0x293c2464c7f8dfa 0x10541dc4c818246 0x1234642c48b1907 0x522644c459190f)))) (q (q (q (w 0x322e03981ab0232 0xe9630583a50ae9 0x13e4646c6090dbd 0x2ca40a34c8f869a) (w 0x16c0a34c9181e6 0x51a649c121091a 0x15c0a54c958242 0x2940c94c97828a)) (q (w 0x326635b86dc814b 0x326e2fc81ed0ad9 0x162264ec5b3119d 0x15b264fc587031a) (w 0x171c3554ca18aa6 0x16f42a9856a9947 0x329e228848c994b 0x327a654c6fd1945))) (q (q (w 0x2bba655c5bd0aa6 0xf442764aef8d2e 0x32be5078636995b 0x1b4a658c45108e1) (w 0x2bc436d4cb389ba 0x32de0978ca6996b 0x32e62a785930ab9 0x32ee0df81c105e5)) (q (w 0x243a65ec5530d01 0x32fe485849f08e6 0x32fc48b86ff0a89 0x12ec2458139026a) (w 0x11ca65fc4b30972 0x235a660c471007e 0x127c4854cc38636 0x31ac663c917198b))))) (q (q (q (q (w 0x32c1b98cc1121e 0x12cc25c84bb0916 0xb245884cbf997e 0x332e2e283b89993) (w 0xbb417382d517d5 0x140438d8482999b 0x11cc06283728907 0x12cc25d871b9982)) (q (w 0x334624c890a999f 0x335665f8cd39226 0x151266bc6ff122d 0xcdc41d4cd9827a) (w 0x235c66ec1b319b7 0x1ab448b831b0a8a 0x335625984b919aa 0x1bfc66fc493122d))) (q (q (w 0x333c487891319aa 0x181c6554cbf997e 0x1bfc0d6854499ab 0x338e251890a99c3) (w 0x24bc6678ce5921e 0x12944854cbf997e 0x157a673c917199f 0x11444e54ce98b5e)) (q (w 0x33b6287893299d7 0x2b8a38dc4510e35 0x22c0be4ae38a1a 0x6cc0d6815c8117) (w 0x1c6e38d8ce499df 0x42c1bc83770905 0x33c624e890a8907 0x1c6e38d8cf39226)))) (q (q (q (w 0x33d600d801106e5 0x137438d4cf78872 0x243a38dcce519ce 0xcdc46b4cf989ba) (w 0xdd40eb8ce899f7 0x7c2674c68706f6 0xddc5d94cfd84ee 0x10f467b4bb386f6)) (q (w 0x7bc16a837299ef 0x1b4267fc2ed05ce 0x24646604d0189d2 0x340e1b986ff09ba) (w 0x3d42748a2119a5 0x2fac1758cfa9a0b 0x334a683c37301ea 0x20ec683847508a2))) (q (q (w 0x340c48b80f51a0a 0x17fc3684d0386e6 0xdec1ba8a7c9a0b 0x341e18d8b8e94fb) (w 0x1aec3f0869b1265 0xde61bd83790d66 0x3b40be802f0285 0x3316662890e9a13)) (q (w 0x340e38d892f1a06 0x152c28a83f50021 0x1afc0b181a90a8a 0x249427286d30d9e) (w 0x341c46b4d0b8dfe 0x245c685883b066e 0x1c6c4978cbf1a06 0xc6c3564d0386e6))))))) (q (q (q (q (q (q (w 0xc6c594814a9a17 0x1dea0b6c0f902da 0xc6c0d38cff135e 0x58c0b080f902da) (w 0x32fc68187e90656 0x5b61b9871b125e 0x1eea195c43b0a91 0x26be170877b8e3a)) (q (w 0x2ca624584150919 0x32c06889250036 0x1bfc663890e99ff 0x3143678a21198f) (w 0xcdc66181449a07 0x20ec6178529030e 0x340c27084eb07fa 0x32c06880c50916))) (q (q (w 0x243a0c3ccff07a2 0x1b3c23986ff19be 0x337e18d82e69987 0x33fe41d8cfb99f6) (w 0x33c668891709ca 0x3140688cc3018a 0x217a0c3c1871226 0x33ec41d81530906)) (q (w 0xd1c06280cf0d36 0x1a243ff855a9077 0x17a42ff891b0dba 0x138451086d3121e) (w 0x13bc28685910036 0x20ec489848b0d52 0xdec1ba89250dfe 0x1a6c06580d1018a)))) (q (q (q (w 0x105429447ff868e 0x120c489848b091a 0x20ee499869b10be 0x1ffc41d815319fd) (w 0x32c06880c5068e 0x2882065c933019e 0x1aec06540cf89ce 0x245a065c1870d66)) (q (w 0x1cf411b415399a2 0x23c4065816c830f 0x32e38d892f197e 0x5b623983f708e9) (w 0x2eca38dc3af1369 0xdc23ffc69f0b4a 0x80c565483b856a 0xc7418d88bb11ae))) (q (q (w 0x249467b4cbf8d3e 0xcb419386ec9987 0x33de2ce890a865b 0x1aa267dc7030d59) (w 0x16443574cff8b7a 0x343638186a89a07 0x26ba687c4db08f1 0x58a4d7ca7d03ae)) (q (w 0x18c2454a7d88ae 0x148c0b14d118912 0x11446888ad30972 0x127c48b4d138026) (w 0xe5c2aa8ad29a2b 0x139c078847102c2 0xed41d88017019e 0x12e40098121091a))))) (q (q (q (q (w 0x249406584511a22 0x2c0618d8b008aab 0x2540a181970309 0x7f4391806900de) (w 0x2b2c1a28009046e 0x22141e68335056e 0x1c00280031246 0x1da43a2872d11e2)) (q (w 0x75c4d787bb01aa 0x2c0446b82cb1516 0x217c0b183210242 0x534478837b06ea) (w 0x1644065800b0026 0x171445d85c11256 0x16f448d86891216 0x3452001c555121e))) (q (q (w 0x242c27780030a22 0x123a001c555121e 0x32c1da80030242 0x12ec25c8d108007) (w 0x123a001c0cb0006 0x5c09580058762 0x4c27284e102ba 0x1c6778544800f)) (q (w 0x344422b8013124a 0x2624f89170dfe 0x32fc42f40959216 0xdc20a6c51118d6) (w 0xadc190c345033a 0xf3665f8c7f1256 0x31fc49583471919 0xc6c53d88d68e47)))) (q (q (q (w 0x80c1e68c2d0e46 0x5360a6891709de 0x1ab439186f11265 0x201c0a68094879b) (w 0x1f1c3e187770ed2 0x2562c888bb1766 0x536403831d0799 0x127c5e28ced122d)) (q (w 0xddc277814d0f86 0x242c2e5891b0b22 0x242c00485cd1256 0x243c001891f012a) (w 0xe06588f10aaa 0x331c004c4511a21 0x300c2ba40958d52 0x24ac4998609068e))) (q (q (w 0xddc35486fd0de2 0x33dc495414d86f6 0x13bc0a686a90dfa 0xc065809511e2) (w 0x87420d862c812b 0x12320a6c58b0b0e 0xed433d821d8242 0x123c686814c879b)) (q (w 0xed42c58061167a 0x1c8e24f890e8aab 0x15b2442c48d08a2 0xe7c2b749238bea) (w 0x155444289169603 0xf342c580611216 0xc04a891f076a 0x18424640038196)))))) (q (q (q (q (q (w 0xf346898722812b 0x29f21e6c9331216 0x1be40958d11065a 0xf3448b8b3d0a1e) (w 0x1a6c48f8933076a 0x4c47880030d3e 0x180c0f840038196 0xf366688cd6865b)) (q (w 0x5842728499122d 0x12cc1fe860504aa 0x1ed41bc86cf0d9a 0x22ec48d868b1516) (w 0xdd435485c50b7a 0xc6c46b82cb06f6 0x243a2aac6ad0c62 0x308c4954603892a))) (q (q (w 0x23c41e6890b0aaa 0xc48980cb0026 0xb2c1a382f4879b 0x1c8e37f8d0a8aab) (w 0x245a442c5c70d51 0xc743564a7d8e46 0x30b637f85cf1517 0x12e400b85ff1965)) (q (w 0x42c42f8ce10a2a 0x2ecc3e3876905ee 0x30b42e588bb0406 0xb2c35086ff124a) (w 0x245c26e8a7d11ae 0x1aa448f892b0b3a 0x1aa25d9c9170dfe 0x30b63ce8c6d0ac6)))) (q (q (q (w 0x32fe2fa85fb0741 0x331e26e879d18da 0x22ec66bc5cd0d51 0x246c2cb868b135e) (w 0x285c66380d511ae 0x1bfc00584dd1766 0x29f446b82cb122e 0x10f400b49af923e)) (q (w 0x15142a584b9081e 0x244c4d7860294fb 0x1ba462786ec935f 0x1f1c3b48a008ddb) (w 0x242a663c66d1767 0x23c400180cb135e 0xc66943cd879a 0x3c45124003879a))) (q (q (w 0x24ba4d7c451079b 0x33860018cd3999e 0x33b625d84b308e5 0x33de0018cf1125d) (w 0x57625c851102b9 0x29f2686c6771a21 0x2cec3694a7d8e02 0x5744d78ce49677)) (q (w 0x28444f3415d8026 0x206430482bb0aea 0x108c21f892b1266 0x15142a18a7d0dea) (w 0xddc6778007002e 0xec4009837b124a 0x242c1da891f0b42 0x1a92003c121091e))))) (q (q (q (q (w 0x1a541a389bb0cb6 0xf3466d88d68763 0x12cc671890f13ba 0x244c0ae80070976) (w 0x24bc34a80cb19ee 0x338448b88f10006 0x1e16587548007 0x32e07884df08e5)) (q (w 0x243c4ee845119e5 0x5c661415d99c6 0x284622889dc93cf 0x34a53ec7eb0d49) (w 0x45c07182d508b2 0x338622a84729987 0x303a671c01719e9 0x24944f34c0f8bea))) (q (q (w 0x249467149e78872 0x242c2518cf899c7 0x120aec15d19df 0x33d628680058242) (w 0x294267bc0d50285 0x14346714cf98a0e 0x2bc14f4d138a0e 0x63c0a180550826)) (q (w 0x45c6608372815f 0x244c228848f0242 0x103c206890b093a 0x143466e85429a2b) (w 0x33bc68a849d1226 0x249a68ac8d71216 0x1b42363c10b0d8e 0x1a5435287eb06f2)))) (q (q (q (w 0x16b41bcc6870596 0xfe41cb891b124f 0x141c671890b08e2 0x33bc678891308a2) (w 0x23c40ae8d1511ae 0x11c433b86ca9a2f 0x294268cc3f107ea 0x15aa528cce308a6)) (q (w 0x11c433d83790b22 0x249a1bcc3970bfe 0x1144238890b07f2 0xde448d8cf11226) (w 0x345468b8a5119de 0x57446b8cef0006 0x15020aecce511e2 0x125448943798dfe))) (q (q (w 0x1bfc66e854a924f 0x2946270872311ae 0x150a677c2b71889 0x24ba678c4e30352) (w 0x244a528c15d14a2 0x152c68984df0c06 0x336c52881b30a92 0x24bc485831b11ae)) (q (w 0x57449786ad02ba 0xaec21a863e8c07 0x24bc37f860294a3 0x115c688460382ba) (w 0x345e07283729a2b 0x163c33d8489124d 0x8d43ff81fb123e 0x1e1c3c087451492))))))))) (q (q (q (q (q (q (q (q (w 0x206415c806f0796 0x1044206892b1216 0x243c67189e70876 0xdd41bb84dd09a2) (w 0x1bfc35485910846 0x163c33a86ce924f 0x8d43ff81fb123e 0x1e1c3c087451492)) (q (w 0x206415c806f0796 0x1044206892b1216 0xddc67189e70876 0xae637f842306ea) (w 0x1b2c32481b70889 0x151415c83d90d7a 0x23c43548591124e 0x57449786ff0c06))) (q (q (w 0x217c1aa84828573 0x1a84284850b1266 0x344c207891319c6 0xae630188f10572) (w 0x1b3a241c70319ad 0x1bfc324c6bd09a2 0x1e1e37f8a8a8f03 0xae445d815d125e)) (q (w 0xfd41f986d28573 0x24bc37f86030572 0x54e0a9815d82ba 0x30a215cc2b70c7d) (w 0x3d468b46038ed2 0x244c4d78cda8fff 0x172c567481982a6 0x245c40c8cc490bf)))) (q (q (q (w 0x2c666481982ba 0xc6c478c3f70742 0x11444ee8b3301ee 0x245c485849f121e) (w 0x235c0a9891302ba 0x324c1b9491f9032 0x3dc18d8cc3073a 0x127c48784511666)) (q (w 0x244c0ae89170006 0x247c40c88d702a6 0x3c451040039216 0x193e310864e82a7) (w 0x339a40cc2270ba1 0xe001892f02ba 0xdca0aec0f514d1 0x122248fc07700fa))) (q (q (w 0x40c17b49278772 0x279e19e830a9257 0x122a534c1fb0469 0xb641834c2988ae) (w 0xc1c10a8c749927 0x48c48f82d908b2 0x33f42b5491f8006 0x47c63b4cd78ade)) (q (w 0x110e221814898ef 0x32dc004805b0a72 0x17a43204539823e 0x1c0450b4cdb8da2) (w 0x345e37886ac99fb 0x334a68dc6fd0d55 0x1ffa669c003062e 0x11c407a80f10a72))))) (q (q (q (q (w 0x1ab4357845108ea 0x333c4978cd30006 0x14e66628cd11226 0x245a662c0ef14c5) (w 0xc18b853918d6 0x334615a8236999f 0x334e667849d125d 0x344c68ec4db08e1)) (q (w 0x128c48784510916 0x242c66989130246 0x24bc29c89170006 0x13742384539999e) (w 0x137437a89c8999f 0x334e10a83069393 0x298a68fc0f705d1 0x348e0018d2181ee))) (q (q (w 0x349601a803f028d 0x202691cd2319c9 0x51c0a281b7123e 0xc29c81231a4a) (w 0x247c3ff8ce4923f 0x235c66e8148923f 0x3202672c0030246 0x3394693c05900b6)) (q (w 0x33cc6918003123e 0x1fb43db8ce8923f 0x1a3c1cb86a51236 0x2d2424589331a26) (w 0x244c48784591237 0x242c24e84a30b72 0x14e401a813b06e6 0x235c34383131176)))) (q (q (q (w 0xdce001891f061e 0x48c3ff8cdd0285 0x12742518913121e 0xc48f830f11ae) (w 0x246a1b9c90b06e6 0x16e4489890f08a2 0x47c485849d0946 0x235c45d868706e6)) (q (w 0xc48f830f0626 0x14a21b9cce70a72 0x349c221491b87aa 0x1ab43ff80f10887) (w 0x14e418b8d250d5e 0x24bc091849f121e 0x1264489800306e6 0x338a29cc9171216))) (q (q (w 0x14e4510816d095e 0x1144245848d082a 0x127c489890f0246 0xc48b890b0932) (w 0xdcc497831718d6 0x144c5fc43738006 0x1ffe39c820c8a73 0x5c008801b0f4d)) (q (w 0x3cc3d3490b92aa 0xed462b490f81c6 0x1e9a48fc48f0916 0x2b92499c0e101da) (w 0xa5c3164bf98b8e 0x315e02081f0852f 0x243266ec6fd142d 0x16741d2490d8aa6)))))) (q (q (q (q (q (w 0x68c0ce880e874b 0x197c32c82f499c7 0x27ee4fd826299cb 0x339e268845719f1) (w 0x2622674c32702c1 0x2aba679c5a10b66 0x4461e4cf986b2 0x115c6324c3d9322)) (q (w 0x344e674818e98cb 0x348e1ec8525172a 0x2432694c123091d 0x107c315490d8b7e) (w 0x1d7c5d14d2b8546 0x1ef45d14d2d9402 0x22ac1d382b70af2 0x16442de85c71142))) (q (q (w 0x34b2697c1c3037e 0x65c0a14d2d856e 0x1db4117837100d2 0xd1c3b289b70e0e) (w 0x21e444082b71402 0x7040df831d062e 0x12644464d31837a 0x204403f88789a67)) (q (w 0x300269ac2bb056e 0x1fc42a8879069a 0x1a40cb81bf0356 0x18fc36b85369a6f) (w 0x1d143d687df08ca 0x6fc1178c010e86 0x32243c74465837a 0x1b5e2e2807700fa)))) (q (q (q (w 0x26bc056816b1061 0x11943a188910e4e 0x10dc36b8879045e 0x1abc2c88d371022) (w 0x5140cb81bd037e 0x34c40a38d3500d2 0x34cc44a416b81aa 0x5ae37e88ab02d6)) (q (w 0x5ae0b586f11165 0x5ac232c6ff1131 0x21e4383822e82d7 0x1a8417b807d0eca) (w 0x44c44088950f1e 0x7040df811b023a 0x15c0348103037a 0x225409188808daf))) (q (q (w 0x13e40ce8d33188a 0x1bc437f88b31132 0x1b5e08186d710aa 0x1b5c69a86fd1155) (w 0x225469984648daf 0x6746774465823a 0x22cc44c88ab09f2 0x220437886ff0dfa)) (q (w 0x33be18e831710f2 0x22ac0d882bb1021 0xdc419b86fd1062 0xd1417889b70eda) (w 0x2282698c197037e 0x6fc2e2888d16b6 0xdc45358ba29a67 0xd346998879056e))))) (q (q (q (q (w 0x2264455859109f2 0x1bfc37e86af1166 0x48c44a8a6b8de2 0x52c0cb8d311102) (w 0x119442a8cef0dae 0x26b443c46d78206 0x22043c78c45056e 0x22540918121022e)) (q (w 0x22ac27c819d14d6 0x1bfc37e88b31132 0x119442a81030de2 0x5ac36b887d0636) (w 0xadc5d1416b81aa 0x30c08f878e88cb 0xc441688a9f05ce 0x26b61888b450daf))) (q (q (w 0xb941ac81e31821 0xc4416881bb114a 0x310c1948b5894d7 0x84c10a82630f1e) (w 0xb4445281bb03c6 0xb9c071878e96b3 0x304618882d1153e 0x182421b8a13168d)) (q (w 0x322c455881116a2 0x6fc635889918fe 0x87c45085990d2e 0x30441b4889d10f2) (w 0x1b5c1838b591722 0xb9c54f82e51166 0x29ac18882d1135a 0x29ae1888cc49427)))) (q (q (q (w 0x1dc439f8d031745 0x20c40cc82b706e2 0x21e41ab885514d6 0x7b40f488ab04c6) (w 0x26b41728a131952 0xb4445281bb067a 0x1b5c55449ad8622 0xc4435646d7935a)) (q (w 0x1a741d38578935b 0x1aba509c1c3037e 0x48c2464a6b8622 0x2e46251888c96b3) (w 0x12744464c119122 0x2db2677c895198b 0x127444a4b6d81fe 0x34ce2878d289a63))) (q (q (w 0x6f469ac38b0abd 0x12944464d378386 0x1edc2f48bc69a73 0x331666288ae978f) (w 0x34ee07180f30f1d 0x2e2584c21b1611 0x204269ec441036e 0x17d444e4d3f856a)) (q (w 0x14ec0a24d418d06 0x114407b89dd0916 0x2264448830f0246 0x22bc44684a50946) (w 0x1b5c4578cef0dae 0x1b5e008878e8a77 0x8bc677c75f1401 0x204459e82b51166))))))) (q (q (q (q (q (q (w 0x1dc039805b10f2 0x6f40e081bf00d2 0x17ec4fa422f8242 0x105c12d862b002e) (w 0x2a1c362891f1a2a 0x6ec37a850f167a 0x350e005853b114a 0x2e446a2cc6b115d)) (q (w 0x4840a380f71122 0x2e4629d8881045e 0x65c0db8d3f06e1 0x50c07b8c109a7f) (w 0x28044db876d1a7e 0x4840e081bf068e 0x8be29d8881045e 0x247c20b8bfb189d))) (q (q (w 0x2cf46a186c5172a 0x8bc45986f50a1e 0xc6c18c88af10f2 0x6ec00581211722) (w 0x116436b422f914a 0x229459e8b49082e 0x152420880108daf 0x1b5c08b81390f1e)) (q (w 0x1b1436784e109a2 0x229437a850f0d76 0x2cf62da84648daf 0x350444884dd0f39) (w 0x22325c8c7010d0a 0x2e443528bfb8b72 0x1c1c3f58b3d1156 0x22cc5008765136e)))) (q (q (q (w 0x22bc43c86950dae 0x7040df831b0632 0x8bc69d853b1102 0x313e5fd88788daf) (w 0x328269fc4dd1421 0x227445081e90bea 0x22342c885ad0b42 0x143c5ca4c4f989e)) (q (w 0x280465d88b3067a 0x350634a81c1037e 0x35046a1c9b714f9 0x34ec3808b91189e) (w 0x14ec4408695045e 0xb9c13b879e9723 0x2e5415089f505da 0x6ec37a850f0d8a))) (q (q (w 0x16cc44641bb914a 0x28044db87eb0d4a 0x7040df81bb1166 0x1a1429d88810d2a) (w 0x2e444558d3f1122 0x351436b822f1a76 0x284c44641bb8dae 0x6ec698422f8b22)) (q (w 0xba236bcc6b115e 0x1b5c446479f8cfe 0x22cc6778b3c8daf 0x6fc38086f51156) (w 0x145c5204a138382 0x125c45988551122 0x1cec4db8a010e82 0x1e3a3a0c1c1037e))))) (q (q (q (q (w 0x12bc00880170036 0x15242a5841d07fe 0x6dc2208d3d0176 0x1a415382b51022) (w 0x2cf45ec8ba31156 0x2fec50988a50e82 0xc6c18c88af10f2 0x22040dd88950dae)) (q (w 0x7b455541bb8a76 0x6ec69c889887ff 0x1d0668588af0daf 0x1b42408cd39115d) (w 0xc6c6814a138bd2 0x6ec44c8d39115e 0x22cc69688aa9483 0x7040df86f10dfa))) (q (q (w 0x14ec4408811167b 0x29043a081bb1132 0x1d0660185768a77 0x284407b85cb11e1) (w 0x22544488b390d5e 0xc644468499093e 0x6ec44c853b10f2 0x22320ddc6d7115e)) (q (w 0x172c357453b8862 0x20461fc839e8daf 0x1b645778cd51141 0x290624b88ae91e3) (w 0x2e4622884df13b9 0x16245ecc417076d 0x186630c8adc97f7 0x1aba56ec3170d59)))) (q (q (q (w 0x9e43024c03862a 0x34dc44e4c4f8802 0xdb45d14cd5911a 0x1da43a28cbb19df) (w 0x22cc3b08a7a9977 0x6fc35986bb0eaa 0x6ec43e81c30382 0x1d9438384649a07)) (q (w 0x34b6697888c88cb 0x6f40e0816b05c1 0x34be0dd887d0d1a 0x29ea698c31718d5) (w 0x20c269cc7c70ed2 0x70417080dd14b6 0x6ec43e868d037a 0xcf457f885481bb))) (q (q (w 0x29ec53c8acb1166 0x340c06e8757136e 0x226437f8d311102 0x1a3422481bf0926) (w 0x112652081bb10fa 0xb82520c6ff0d51 0x1d843b187590cb6 0x7040df8a01068e)) (q (w 0x2bfe0dd887d037a 0x5ac57f8ae51101 0x1aa437888b309e6 0x1f1a57fca411132) (w 0x1a2c11782e10e3a 0x172c2e2889d1142 0x6ec43e81bd0382 0x23c444e422f95fe)))))) (q (q (q (q (q (w 0x2734170865b0d16 0x2e8c39e873b0eb2 0x5ac1178879056e 0x1ab445988ab09e6) (w 0xc5c44c8d1718fe 0x21f40de81c11a62 0x8be57f85910376 0x1ab2478cd2d15fd)) (q (w 0x1f1c38e82e102d6 0x22843458b55063a 0x172c2e2888d113a 0x21f40de81c1037e) (w 0x32ea0b5caff0376 0x2bfc11788810b22 0x1b3265dc16b10f2 0x5ac43c8b3d0cee))) (q (q (w 0x15742f4822f1102 0x6f40e18cbb0f76 0x21f43458aff0b22 0x348c4594d038376) (w 0x21f43568a7b027a 0x40c2c88b3d0376 0x27c0e081bf05ee 0x26dc17b810b10aa)) (q (w 0xb843c78757002e 0x3d407284e709aa 0xf3423a847101aa 0x1eec2af83851a06) (w 0x22940e081bf1976 0x112444881c3037a 0x8bc440816b10f2 0x21f43458aff0b22)))) (q (q (q (w 0x23c444e422f8376 0x33140b58879045e 0x8be207854a82d7 0x1aaa224c2d71649) (w 0x30ba3c7c6f70b82 0x21e454d873d178e 0x16442de85c5113a 0x19640dd887d037e)) (q (w 0x1a4c457878f1156 0x1a7445086991166 0x1a4c45786af02d6 0x1a4c457831702d6) (w 0x5ae0b586a11102 0x34da30cc5c10c31 0x1bf435446598b62 0x29e242ac5cd0f1f))) (q (q (w 0x1eec3b4874519de 0x223445086590d3e 0x171c2e08881113a 0x1ab435483170b22) (w 0x215443c868d037e 0x196637e81bb10fa 0xc5c2bc869f1101 0x1ee4119855f077a)) (q (w 0x1d5c3ad8a490e0e 0x1a2c0e181bd037e 0x20c20e1c1bb10fa 0xb8419b80d5144a) (w 0x2234450868b0386 0x16442e385c1113a 0x70437e86ad0d52 0x11440dd887d037a))))) (q (q (q (q (w 0x5ac44a86591122 0x6f442a8878837b 0x7062db888c837b 0x70e0dd833710f9) (w 0x225422883cd1062 0x7045d1465982d6 0x1c1c0de88ab056e 0x2b3c43c41c18eb6)) (q (w 0x172c66a488d8382 0x1964448868d0b22 0x21e444681bb10fa 0x7063ad87b90382) (w 0x70432c8d2f1121 0x21e42328a7a911b 0x6fc18b8a8b1102 0x6f445581bb10fa))) (q (q (w 0x19020ddc88d0b22 0x17a43ef88990a76 0x1aec617874501ba 0x6ec15b88b31746) (w 0x22ac54586ad10f2 0x70432c8891037a 0x1aa206ec88d0b22 0x304206ec0dd111a)) (q (w 0x22540e18831135e 0x37606e88af02d6 0x195a0b5c041073d 0x28820ddc5fb087a) (w 0x138459d41bd89d2 0x6dc2208548837f 0x70e2288b5c8383 0x1a92232c4e11459)))) (q (q (q (w 0x2bc4577453b8b36 0xdee1bd85508cb3 0x2dea2a8c0f7121d 0x16545f848318df6) (w 0x21f61f98d1890f3 0x2ed23fcc4d50ff1 0x167c5cb48818d36 0x22462c98bc4911b)) (q (w 0x20f244ac6a111e5 0x4c644483d8d16 0x227635d8c529133 0x2dfa3fdc3d90ff5) (w 0x17643e548a181ee 0x229634d8bce8f97 0xec2455c19d18bd 0x1a2c40043b18b36))) (q (q (w 0x221e34788869003 0x3012457c5991539 0x1a5c44848b38b32 0x23c622a8c0c9123) (w 0x1d0244ec6f11139 0x1a2c2af47418d2e 0x285a479c54f03ae 0x313c0be490f89ca)) (q (w 0x1d7257fc6d3153b 0xa0419180bf00a2 0x29e417b823105c2 0xb2c3b487450e3a) (w 0x1d7606e82030d3e 0x1d143ae82670461 0x1c7c11842678406 0x1a7c2cc8bdb051a)))))))) (q (q (q (q (q (q (q (w 0x1c3a146c8b30406 0xbdc0148051017e 0x1edc4db82e10abe 0x1a2c39e873b0eb2) (w 0x153c17780030596 0x80c2cc81d70d3e 0x84170405181ba 0xc165871d04ce)) (q (w 0x18cc2f8426785de 0x1eec2af855d07d2 0x144119823104ce 0x1a2c3a787090f92) (w 0xa342a782030b32 0x22cc2ed81d70596 0x113c339405181ba 0xfa43a4428d8d72))) (q (q (w 0x1c142258394889f 0x113c35c828d0ce6 0xfa4319826900a2 0x1eec2af855d077a) (w 0xbbc001868b04ce 0x8c445985db0812 0x16642bc82330096 0x3742a7869f0406)) (q (w 0x1d2c2f686168097 0xa3606e87cf0bb6 0x1b120eec1dd05c1 0xc5435543958dea) (w 0x340d48162877b 0x2da40fa817b02fa 0x1af426c86ce82f7 0x17c61fc86d2889f)))) (q (q (q (w 0x22120b5c3f702d5 0x17341de46178dfa 0xb843bd855e877b 0x28c42bb46338d16) (w 0xa0614182810ce7 0xa0e02085670741 0x1aae349869d1315 0x153c35cc3a70ae9)) (q (w 0x1c264be8bee8e0b 0x1eba38fc6bb0d01 0x4023a4c121022e 0x156a3aec0130016) (w 0x307417b477b8bd6 0x5823e4c6a116aa 0x6560c98195034e 0x5123e7c0f318f5))) (q (q (w 0xb9a442c11701c6 0x1a544844a3181ee 0x16b44a24b258d1e 0x23e259dcb7112fe) (w 0x25a259ec6930d2a 0x2cf659e89070d42 0x24e25bdc6070549 0x25125bfc49b094a)) (q (w 0x15125cbc4370866 0x1bc4362422f845e 0x2ed627286d09747 0x9fe13f82890c7d) (w 0x43a5e2c7b71001 0x2f1e17a82f3009e 0x24b6075892d11e1 0x2f3e0308065091d))))) (q (q (q (q (w 0x2f6e02b805b091d 0x1b7a4edc9db0d49 0x17b450d4ae795ce 0x3742af855d07d2) (w 0x1ad427d86d887d3 0x10fc21d80108db3 0x53e06e814e97df 0x1c2a389c0dd0e25)) (q (w 0x374387470b81ba 0x1d3e06e874e8e1f 0x1d2a3a8c0dd0ea1 0x37438b474b81ba) (w 0x286e06e8a1a8e2f 0x942157c0dd055d 0x3745f1425181ba 0x199e3338aac81bb))) (q (q (w 0x251a556c5cb1805 0x26bc4244be3893e 0x286c1c4855a97e3 0x303637e8956980b) (w 0x24c21dec6fd0779 0x612608c0e101da 0x14a2026c183009a 0x123420a8185895e)) (q (w 0x314e24c8946989f 0xc1a62fc70f0e9d 0x16fc2c449b99372 0x2b3a63dc553042a) (w 0x127c49f4c898b8a 0x24f2662c9511977 0x33be4a78cd5893e 0x9c613b82710ca1)))) (q (q (q (w 0x153c30485930e81 0x1d2c39c82089a07 0x34662188ae68413 0x1b7a691c4310c7d) (w 0x5c3f24d2d89e6 0x34be4b9801b0022 0x122a389c713079d 0x17c269bc459024e)) (q (w 0x75c17045f187ee 0x263269ec2cb1a77 0x5f26a0c68f0d22 0xc3c5a24d4584f2) (w 0x4845ed81429a8f 0x352e0918ad09a93 0x353648f83b9091d 0x162a6a7c30d1521))) (q (q (w 0x2d0a6a8c217076a 0x150a6a9c0f3061e 0x252a6aac3fd07ea 0x355e4d889390946) (w 0x1c4a6acc4a31285 0x179c3664713870e 0x7ec2c74d5b8bc2 0x357e06a8a0a9abb)) (q (w 0x2cca6b0c1d7046d 0x325c1738ccd0cfe 0x48c1834d6381ee 0x524061814a9acb) (w 0x35a63af82349acf 0x1dfa6b5c20314f1 0x35b66b381490242 0x35be0048451124d)))))) (q (q (q (q (q (w 0x1425cfcb9f0af5 0x1a5c6b5834f04de 0x157439d8a49136e 0x153c0eb873d0f6e) (w 0x35ce1188d718b32 0x21326bac0f50295 0x315c2b54d779a02 0x178412b8c578ada)) (q (w 0x47c1db42578bca 0x18402e81949af3 0x11444f941958026 0x244608189109af7) (w 0x221a587c061161d 0x3940a34d7d8332 0x12744a14d7f822e 0x360e09181489b03))) (q (q (w 0x3616031805f14fd 0x13cc085819d1889 0xb441878a30988b 0x25f44fb856c9b0f) (w 0x17942f0826104ba 0x1fac3b489a893ef 0x2ed442649a98fee 0x362e2288cce9b13)) (q (w 0x363626e84511981 0xc226c7ca4f0915 0x35da6c8c3130236 0x35de2f085e7066e) (w 0x364e4cc85230ddd 0x178c2f3850f0ddd 0xd1c6c988709b2b 0x178c2f3833d068a)))) (q (q (q (w 0x9ac137855c9b27 0x3dc64a877e9b2f 0x35dc4744c959afe 0x366609683089aff) (w 0x366e19883350ea1 0x80c0eb868b1ae5 0x2f5c5004d738b32 0x1fdc3b486970406)) (q (w 0x23ca5ebc7eb1492 0x12944a14d9d8716 0x368624c89649b3f 0x1a926d1c0e10efd) (w 0x36644814da58d06 0xcf41a6834710e2 0x369e08e848e9b33 0x1a9432f865b0ec5))) (q (q (w 0x36ae2778da99352 0x31ce2468c730285 0xd8a6c0cd811329 0x9742878d951a96) (w 0x32da6cacceb04c2 0x88e112822300ca 0xee204ac0650129 0x1ef45a34dad80ca)) (q (w 0x35cc4be4daf9506 0x233412b88e9056e 0xc5c18e831b1206 0x264437889990d5e) (w 0x25cc64f89870dfa 0x17942f186a90dfe 0x123c0328b0a84af 0xb722f1cd8f0916))))) (q (q (q (q (w 0x16c0058443192a 0x47424688991996 0x35bc4d786810a52 0x259424f895508a2) (w 0x179c37f89730932 0x17941ef83db04c2 0x233435689430b8a 0x512221cd1704ae)) (q (w 0x31fc4c84b0b81e2 0x17b42f58a1a992b 0x2e6432086b71997 0x1dcc4e687db13f2) (w 0xdc4308860f0eda 0x175c34d8d930dc2 0xb446bf45d7924a 0x16444be85d71206))) (q (q (w 0x10c422182b704ae 0x1a0468b8999192a 0x25942f285e708a2 0x250c24f89550932) (w 0x18246cc8d188baf 0x175c2de89870446 0x89c12b859104ba 0x266464a8443056e)) (q (w 0x259424f89551a2e 0x21c2111c9430932 0x13bc27c848b023a 0x25544b284510446) (w 0x26644a1849f0932 0x2c7c6d142239a2e 0x65c08e8c8b028a 0x67443881a3104e)))) (q (q (q (w 0x368411181a1109a 0x28cc4fc42239286 0x88c63589728887 0x47458f891e8447) (w 0x10ac32045d7835a 0x88c3538d5a924b 0xd1c626422384ae 0x25f602f83b884af)) (q (w 0xaba4c3c9f71199 0xe4c2af42af8e1e 0xd045fb439383b2 0x17842f38bb493ef) (w 0x3256100870a989b 0xadc3204d6f8e96 0x364e308874a9aff 0x19026ccc7170e6d))) (q (q (w 0x366410543e587ca 0xd2c1a0874e8417 0x368e3eb89ba9b43 0x1dfa6c0c2231b01) (w 0xda40d68b11161e 0x1a0418389ab08b2 0x179c6c089650246 0x1b542f2826104ba)) (q (w 0x35322f2c2d1061e 0x123c0b08d85001a 0x4740d685110322 0x31341ef83db1152) (w 0x58612e826106ca 0x1fc18c87cf1ad9 0xadc41388cd036e 0x9761118995147e))))))) (q (q (q (q (q (q (w 0x356c12e87011321 0x584438819906e2 0x1a1435287f70eee 0x36044b28d3f12aa) (w 0x1b542f28903068e 0x213411189950d1e 0xcdc6c44161989a 0x58447485e10bce)) (q (w 0xd423c416192e6 0x98607d8ab884bb 0x26521b2c1fb0af5 0x36544aa82231ab2) (w 0x5844cc8d8112ca 0x16b44c3416192e6 0x164411189950b72 0x25520b0c1611286))) (q (q (w 0x26544a184a31aee 0x5860b088e90446 0x2bbc1edc6690aed 0x3d40a343df8c12) (w 0x26546cf81608bc3 0x80438741618446 0x179634a8da48447 0x75c2a782670465)) (q (w 0x179e0d1883a84cf 0x1d3a3bfc0df0e15 0x18fa413c75303a6 0x2e52202c40b080a) (w 0x1e8c266484d8dea 0x1c0448744cd8e9a 0x1e8e31b898e8e9b 0x26aa438c2bb0c81)))) (q (q (q (w 0xc3c53148a9861e 0x1632474c0ef119b 0xc3c18349039856 0xea40ff8a1a921f) (w 0x25563ff874a9287 0x2fb24b2c21f0b15 0x9c11b49738042 0xb4448740218042)) (q (w 0x6b40db880e804f 0xd4635b8350921f 0x326235bc6110dbd 0x73c3984987869e) (w 0x19a398c1d70596 0xaac3a54991812e 0xfac2f942b18562 0x25b42728846932b))) (q (q (w 0x24ec272883e9333 0x30ae272883897db 0xcfe19f83490e95 0x1bba626c4e5105d) (w 0x20ba64cc193083e 0xfac1f24d59835a 0xf9620284a9099a 0x356e0e481c70605)) (q (w 0x23aa6b6c2030af5 0x15aa6bbc8e10e02 0x1c044824d818cea 0x16ec2b54d8591f6) (w 0x2e9e0838ba69b13 0x98a6c4c5531b11 0x5843fe426382c2 0x1fc60b087f08ffb))))) (q (q (q (q (w 0xd62514c1611451 0x584361435982c2 0x2d4e0b08b528d87 0x5a008c1610021) (w 0x58400d401782c2 0x24560b089148037 0x306a609c1611825 0x58460c4c1b82c2)) (q (w 0x33e60b08cf89833 0x2fba4fdc16113f5 0x9b40f0416182c2 0x9b600887e683c3) (w 0x1f72094c1290611 0xae25f7c0110036 0x5c3f14d958c12 0x9b26cfc0110036))) (q (q (w 0x1e4a136c01b002e 0x15726d8c0110036 0xd841314db38a9e 0x2a1e1698a869b6b) (w 0x46404f8d130325 0xcc419a874e813f 0x36e62a7855e9b6f 0x28e651c8d591089)) (q (w 0x35660d381ab1019 0x356441781b1101d 0x289e51388349b77 0x288a6dec6f50a89) (w 0x3b43f24a23823e 0xb0c1314dbf81c2 0x7a46a74dc1857e 0xd741ab82629a9f)))) (q (q (q (w 0x2256165889486af 0x4400d80170039 0x14742928d2e9b87 0x371627289fc8a3b) (w 0x20326e3c2d919a5 0x36c26e4c1b3036e 0x5c5f74db1802e 0x372e264885297df)) (q (w 0x37360e685e90ab9 0x4a26e7c0c30fcd 0xcbc13141298426 0x83c03b82489ba3) (w 0xe361c687129ba7 0x26ea389c6110db5 0x2c1463d4dd58cd2 0x1454136490d921a))) (q (q (w 0x184431c4dd78a16 0x35c06f8c5e9bb3 0x17242fa8d8098bf 0x1dc3d04d8198de) (w 0xb8413581de9bb7 0x46c0d6814483bf 0x2fee5fd858a84d7 0x2c142c44ddd8b8a)) (q (w 0x378637889de9bbf 0x251a52dc6ff14b5 0x7945554de3892e 0x44c08c89309bcb) (w 0x37a630e85889bcf 0x37ae21d843f1115 0x24c26f6c4410a95 0x1c046374def80ee)))))) (q (q (q (q (q (w 0x1f5e30487d69be3 0x37ce2fa85c90ad9 0xe7a149c2930325 0x12544a343f787ee) (w 0x1f726fbc4971beb 0x1ddc3ef4df98226 0x22743028c2e9bf7 0x37fe30385889bfb)) (q (w 0x2042700c7d514a1 0x20462b7856d007e 0x380e17a866d0db5 0x98a702c769139a) (w 0xb9c17682d303c6 0x38266fd83709c0f 0x236a705c66907d1 0x1da46724e0d892a))) (q (q (w 0x384631183949c1f 0x384e26884e104d9 0x224270ac2ad1bb1 0x6cc4274e17874e) (w 0x386e23e8aee9c33 0x38760c98d2b0ddd 0x1eba6fcc1191bf1 0xdfa70fc1190226)) (q (w 0xd741854e219606 0x389621e854a9c47 0x389e08a811f0f41 0x18fa714caf11919) (w 0xaec1b84437886e 0x13844454e2b8346 0xd346464e2d89a2 0x38c630089f49c5f)))) (q (q (q (w 0x25ba719cb051955 0x133271ac8ff1a62 0x37cc4564e378856 0x1f6c31d4df3838a) (w 0x38e6524804a8c77 0x20f2398c1d50e61 0xd1c6b54e3b8bd2 0x107c53f4e3d8ed2)) (q (w 0x38e271fc6270836 0x15743dd87b50e8a 0x38e6165854f03ae 0x1aec375841b1729) (w 0xdd61ba838c8dd7 0x1b0a1c6ca3b1001 0xd865ca83611c62 0x1ae2361cb691531))) (q (q (w 0x1a3400346b98d3a 0x200635e86ce800f 0x1b74308860f1c15 0x162a1a8c3510dbe) (w 0x2d9445f4a9980c2 0x1f0c1c9804a96d3 0x1d843b287b70e0e 0xb2c0eb854f0d12)) (q (w 0x1d8e3598762972b 0x382e52489cd07bd 0x1e82718cddf0b15 0x390600d8011002e) (w 0x1b4c721c5fd04c5 0x1b3c33a86bf0fa6 0x112622482629c8b 0x1664723cb951ad5))))) (q (q (q (q (w 0x16646d94e49868e 0x33e63218cf89b67 0x33e2038c1a300e1 0xd6c6da45fd8bfa) (w 0x1afc3e9826286b7 0x16ec6504cf98cea 0x38f44058c8c9943 0x18ae3158aae9b6b)) (q (w 0xb123cdc79b1971 0x38f605d80b3052a 0x392e18b811b0291 0x29e2726c70f1b6d) (w 0xd0c0fe8a9b0ebe 0x2d8e18b8b628ebf 0x1b4430083570891 0x17fc27586ca8893))) (q (q (w 0x1b2c33a8c569c9f 0xf9e1f387ca9ca3 0x3932729c1b30a95 0x1bac3154107820e) (w 0x395635986ce8c57 0x335a711c21b1c45 0x360068e57873e 0x36da72cc6010da5)) (q (w 0x1ffc19f4e5b855a 0x8dc19a80490692 0x1ddc3a283711536 0xcfe2d581d7056e) (w 0x50a1a4c0ed1549 0x12e40b147ff9822 0x34425d845c8973 0xb5c540832f08bb)))) (q (q (q (w 0x12ee1d9858a865f 0x354a499c0f11265 0xc4c5114a8185a2 0x2a9608d8df89447) (w 0x23ca29cc6f50a71 0x1a6436c48f38b32 0x6ee38081ba8db3 0x15525d3c6a1174d)) (q (w 0x72c6f945558d36 0x37613480dc9aa7 0x1c120eec68b03b9 0x166c5a747058d3a) (w 0x36762d88d9c9be7 0x35b26b5c69f1ad5 0x1a241c94d6d8d3e 0x37e661a8e068727))) (q (q (w 0x26a22fec6470bf9 0x14442eb49a98d36 0x2a1e1688a868baf 0x38fa04fc013013d) (w 0x17646654e078c46 0x382e34b8e0a9997 0x36ba140c2050501 0x1a5c1ef4daf8b32)) (q (w 0x38e62cc8e3887bf 0x12a3cdc5930f35 0xddc4a1404b83ae 0x250e34d8db486ef) (w 0xfa21f2cba107c9 0x19fc23943e997a6 0x36d607e84e905ce 0x35c2382c5970e09)))))))))) (q (q (q (q (q (q (w 0xf6404f4d718d16 0x38fe0708ab6813f 0xa025cac5991729 0x1a2c71c42818d3e) (w 0xd8628b83609c73 0x1d04405866f1525 0x1f62549c609191a 0x161a72ec5e90cba)) (q (w 0x16944c44e5f881a 0x10ec6d84e618b6e 0x1b4c35f8e429cc7 0x188432a4e438d9e) (w 0x39962808e2e8cab 0x3992574c49315d1 0x39024e3c9c70e32 0x8bc52d81bf0d7a))) (q (q (w 0xcdc41f8bed0366 0x125457486ff11b6 0x31ac5744e678926 0x271a733ce670636) (w 0x30742bc49c7868e 0x27d2735c2f31cd3 0x167c1184bb99772 0x2b439287729cdb)) (q (w 0x55e0ab81908e4b 0x1f042aa84811121 0x64640588050ed2 0x11fc2ba8c1d0aa9) (w 0x164c0c88c8d08fa 0x6461a3854f0c12 0x36da733ce671be9 0x88e3af8a9b0446)))) (q (q (q (w 0x5ea737c0790285 0x1b4c5f086bf04ee 0xd1c4a1417b889e 0x250e30886e0889f) (w 0x5ee272817b0d9d 0x2a740be86c31769 0x5ee0bd870109ca 0x156a149c29314fd)) (q (w 0x1f6c3b246c39996 0x2f861ed89ba94ff 0xd1c309860318c5 0x39c637e8c228c07) (w 0x231a739c889117d 0x39ce4448e730b5a 0x2da65b28c9d16d1 0x399a64ec3f1073d))) (q (q (w 0x16544c64e67892e 0x165449f4e759306 0x16844bd4e778b5a 0x243273bce77127a) (w 0x40c2aa490d8542 0x25142cd893e9cf3 0x37619880dc9cf7 0x39f645b85b111c5)) (q (w 0xe363ac87b70719 0xcd46d089430e9d 0x2f124a1ce5b0662 0x6fc3844bc58eb2) (w 0x126024820c9cff 0xcd414287170e6e 0x139c6d8420d8662 0x1264470473789aa))))) (q (q (q (q (w 0x3a422a8a249d03 0x3a1601e84789d07 0xc1a743c39d1566 0x25e2744c1c9038e) (w 0xdc2745c7010de6 0x13844854e5b9cb6 0xe5c2b84e8d89a2 0x139c4454e8f8bfe)) (q (w 0x139c6e14e9189aa 0x2aca749c4e909aa 0x210274ac55303d6 0x31ea74bc4dd09ca) (w 0xce43a7490d921a 0x10ac1f74c7b8666 0x336a1c4c5eb0712 0x3a455b43ef86de))) (q (q (w 0x336e3458d3a956f 0x4362aa810d14f5 0x103422281610741 0x24645124d3b87e2) (w 0x6c1be491989d2 0xe741cb83e1002e 0x6c1c084769d33 0xf8400b80111832)) (q (w 0x3a7637f89209d37 0x1e0c4a285ab1279 0x3a7e2298e988f07 0x9b20adc15b0035) (w 0x2ca750c4d509ce 0x2e22751c03b006a 0x1ce40864b898746 0x17bc6c9410d8e96)))) (q (q (q (w 0xac421586410c7e 0x7f453c42b18f1a 0x10742a145ef86a6 0xe740b08e9b157e) (w 0x114c23c83990076 0xec0be473988e6 0xadc15d88128f1b 0x364c5a888ce9b27)) (q (w 0xc4c08a8dc69d4b 0x17542b18bb49b8f 0x6cc0a187a11662 0x19ec33b8c6d107e) (w 0x20fa753cb5d08aa 0x31b475380351486 0x163c20f80669d4f 0x3d43f24ea98766))) (q (q (w 0x31843684eab81ca 0x3304667890d1d5b 0x334c52783090cf2 0xb1a486c21509ba) (w 0xcdc00e42c795e6 0x37be03e8dee99a7 0x3912757c3371089 0x391638084dd0b86)) (q (w 0x333a758c43d17dd 0xf84759c38106fa 0x10f400b80110036 0x13742a5822f0ff2) (w 0x1d4430a4eb58e02 0x3ade1d08cce8c2b 0x152c367887d0cee 0x1bfc07a813d0b7a)))))) (q (w 0x3a746358a4109ba 0x1cc03081429d73 0x2a741d9808f15ee 0x34043f28d2f1a8a) (w 0x33b433b803b07f6 0x5f41e68e8308f2 0x211407884e902ee 0x75dce71066e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,122060220784775),(3,1032478869355378396349382189109),(4,122060220833927),(6,574473397570472581673432449171),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,10920940892388331790341),(19,100617462005910),(22,126033025614159698469126149),(27,66800826099900788803485832),(36,10847144912193109417993),(37,7261835529744121302002566739337220),(38,86441664369572614550798343),(40,886396201694690895436865437737),(56,79792683087193140900184068),(69,8117490718327281188997),(74,118211594215559),(79,8191286701821508419719),(82,4503205020737253030085446568378502),(87,67103094448298091678449812),(101,123709354033309),(103,118211795853460),(110,4132561606655321972782),(131,2150150839503218125311801078890500),(134,421971238626584764285434790324817099063336),(148,7010591510957722427527),(166,628946084066479763374172848263),(167,2150128559605231334346751075393563),(169,120960709206173),(171,67103463518288104782012566),(173,75566055071188231870718099),(174,125908377288837),(176,1013429776952729733),(181,121510263562405),(182,117112082899092),(185,14094316844858177691710),(189,68917073568110934525976724),(194,9371954918371362455710),(195,15348159470078624301064),(198,1121523314164293729),(200,314472437459593308336185335861),(202,67103426624814251550957703),(221,1085495068646285488),(222,118211795460244),(223,140752589529248),(224,1153054010859307153),(225,123709488275604),(238,11363649242107861958661),(239,6247705149970195509013553187291140),(240,10773389486384832880644),(248,810742502202318980),(249,1026919682631073957),(250,1026915284316102788),(251,1026919682362613892),(252,1026919682631049348),(260,262460819745340580137078677510),(261,262474118076930293647676858374),(262,32040297639335176773623817),(270,118211594469511),(272,819750800968704134),(273,402913930839503727278540288091906344370180),(274,1035923583082487942),(279,1153045214430617760),(296,3910970980995202121756),(299,314468205850073573737623715848),(302,990909025943101573),(304,1031445275242373253),(305,102266259734690),(307,4828598669015099560052797649971023293461110822),(309,1013411083510341780),(310,981897982156111924),(312,8892402627796626940069),(313,137454054793377),(319,13577312602188096593959),(320,108210298305266000844955695),(321,128106796458149),(323,11437512780695877312527),(326,980486596373007170792585642030),(327,130870278536229392593764366),(329,628940642055373859503874424974),(331,1144046262788145329),(335,549707643026093256057979797638),(343,262463237744567271133242507268),(344,4416048466056957611287766147088211074752135209),(348,13577312605488242360361),(355,9372026958370261155984),(366,837769598330101906),(376,1396149973036613654),(380,6715317457704702353462),(381,128150822743997068924469279),(400,1441205210763886623),(405,9445746397715132317841),(406,71637304344289428509073540),(407,75566202618122521378513079),(413,125358017388709),(415,71946757446617903923062780908655607839),(420,990879889489010821),(424,2341919588871502902098812046483449289775921500833964130335),(427,860288145685758111),(428,1148522920622260386),(429,1148522919883980959),(432,9445881509553452105887),(434,108205022599515166275854406),(435,139650796011678),(437,140204444491960),(441,67),(442,262470492295739760873408970758),(443,17614360255194815450199064448174727207),(444,1121520017173348560),(445,224307217989731),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,129661463572743782413180940),(454,1032519372133498307855394349076),(457,107598235323386772274356229),(458,140203706294494),(463,116561924366468),(464,125358017388676),(466,108203214796074095909396553),(469,12027664488512367419398),(470,12027736550504854511622),(472,115466288296764196480933943),(475,117661570228358),(476,126457663250566),(478,136905372393641),(480,911158025127196106314228301833),(486,14295908509),(487,15053020595190753755202),(489,923326993851793540),(491,932334193106534532),(493,108203399286036679835312166),(494,986377388634980484),(495,945894393560867997995703713830),(496,119860593524899),(498,7464206540028306724690322772066332),(499,32946918338681888840368172),(500,3969690555134157295794631275832246199942234148),(503,111230399767436786257231905),(507,121510263562372),(511,1044961022799421613),(514,13577312602189103489072),(516,13208332683068297371689),(539,111225344864159682556985361),(545,38387896201690914952183840),(548,619039238763254721802210107549),(551,38387564200847577012674601),(558,117661972979867),(562,140753663434957),(577,136905372737705),(598,126035018123768025208995866),(604,1004404982089474194),(605,8560329705973861367943),(606,120410952949917),(614,262472305979671133941301526556),(632,122408425186410819356295234),(654,9408848406517640323168),(659,1017933926403367090),(664,1441221706256875551),(668,140203907621071),(669,13872496543863466238055),(680,99515802632276),(682,1396185707164639254),(703,131407277514886),(705,3449161),(747,8523409190179820552351),(752,959367885767114885),(753,569519521387192253015926259862),(754,1693419987324936247),(755,1441205211233591313),(759,93696437024583479422476329),(760,17181548741),(761,1639370194458083372),(766,9408924975409833369762),(769,4685936917164583174191),(770,1080994217999302828),(778,277332120402588641210264829996),(779,16712081637),(780,1148554810352263394),(788,1144046262788341966),(789,9445881515601101832366),(790,1144046262788145326),(791,1144045712428294318),(793,257522057164172478927826354196),(797,128452537793670347789828144),(804,17181712603),(805,107603142224867673034735684),(807,77380144848956864486310063),(810,77380144830929271837294767),(812,13245334269153927553118),(819,1720444882952634419),(825,7261870196599025378302320429162534),(853,136354877857879),(859,14093884491595489198127),(860,108202919607636519910301769),(865,3969690555134157295794631275832247299990831150),(866,140754603065566),(867,2576158201926000357332444216991775),(875,136904567095465),(876,1720444884026613847),(879,1720444884026638398),(880,4685968442362444513312),(885,140754602811582),(886,77380661420845722727334094),(898,13208364209366677250121),(899,3481897),(900,1026940575633997924),(901,1787965337157812228),(902,1026919676791791668),(903,1823994134176776196),(904,3318039),(905,115457101795695841719599151),(906,7748447747163028619411),(907,1769972931565568044),(908,3137847),(909,1148544913002610895),(910,3547445),(911,140202900865202),(912,3318025),(913,16711950517),(914,97019248719316160239206408),(915,3514641),(916,1144013821154672724),(917,3383583),(918,3547423),(919,3318049),(920,421971238626495623837783361260723659489286),(921,3252517),(923,995412629463040040),(924,68010194880070014773371013),(927,3449129),(928,314470019275912684102266372134),(930,3547433),(931,128452426897000134244352014),(932,1144032512986611838),(933,1783483730447679532),(934,132506520920221),(935,1819512527466643500),(936,1842030525603495980),(937,14942340130748496445506),(938,126035018231867610875183154),(940,3416373),(942,954862087519248519),(943,35667481097686021503836201),(945,75864781077185156463607846),(947,8302039248048467902494),(948,3547447),(949,14094316844858177667134),(955,3547457),(956,12064648055249806393410),(957,881448370989392170525762625604),(958,3318087),(959,119989023840511190087385094),(960,16711950555),(961,131956697014313),(962,3481929),(963,16711950505),(964,127243944051482240049889330),(965,12950091770787864870978),(966,8117454689530262225029),(967,16712081640),(968,80273342496875),(969,756685010740740136),(970,1026900988382969956),(972,138003474981012),(973,287236245327382478658266857508),(974,1153051261744619668),(975,950360688592978068),(976,80273342496840),(977,111230030337156604477898832),(979,954843394345042004),(982,3514721),(983,1143994578694602878),(985,1080944183911415920),(987,3416421),(988,3481957),(990,2941225),(992,3449191),(993,3481959),(996,255046176679795867854066466838),(997,32946918338680239438708780),(999,828761847977091205),(1000,963850593599782998),(1001,8892375605650314944687),(1003,886403456061535570322036416582),(1004,2393604140929220610521119093817382),(1005,3481969),(1006,819735405523927094),(1008,124826092412252981700476978),(1009,1035908187637710950),(1010,1008886589873487968),(1011,810728206269186100),(1012,100067639189659),(1015,3449209),(1016,8523251547150365327510),(1020,140753663385813),(1021,557135889458790364289495687303),(1022,4422080338314117699579800034803847),(1023,74959304481358209885454456),(1024,17181671643),(1032,8560320698774942154901),(1036,1117020816129425449),(1043,17614319690372888063741565640026431525),(1048,1148550411231920335),(1053,1441185968370745361),(1054,107598382910851808959569961),(1062,140202833854654),(1066,16712081577),(1067,711649014467035166),(1071,16711983273),(1072,118207634505758),(1080,13577312604388730732561),(1084,13208413752811003355174),(1086,140751784255693),(1088,14093884489946423025695),(1090,968375087102427283),(1091,38387859407305048609521695),(1092,125352446599209),(1093,1117012568181407864),(1094,108203546837467422882455593),(1096,13208440776058035019846),(1098,1396163716932083743),(1100,126458266828947),(1102,17114800333),(1104,8117526758669507674244),(1106,14094708658021262041135),(1108,104465887043734),(1109,572017632325533727),(1111,287233222680611878381157646344),(1113,13208364209366676987945),(1118,887309742778802308),(1126,12282405012),(1132,1116993323036344440),(1140,12282405021),(1144,125358621237395),(1145,13134545706772720951337),(1153,945856316234855744563084771390),(1157,981901280825409620),(1158,5152326320370149347160445525762198),(1159,123705862897680),(1160,15975560476251551883314),(1162,1148541615004549255),(1164,140751783829652),(1165,9371954918370355814558),(1166,140752254050452),(1167,8523395679379461947524),(1168,140752589594772),(1169,1085495068914892964),(1170,111225344855152481960271920),(1171,8486502191235264528518),(1172,138001058799764),(1173,11437661434118532382758),(1174,959367887847760019),(1176,1116972980930379896),(1177,86321663098964),(1178,959359089606967336),(1185,122106193763037307189239840),(1194,262474118076966323544475885574),(1202,8560329705973257527431),(1209,10920940888539839766533),(1214,126457663250575),(1219,14093884494344268242999),(1224,59847953106111429574983815),(1226,1639370194458222636),(1228,1026942217787015196),(1232,14228070497),(1233,123159665344633),(1234,1117014217917923356),(1235,9224489059319030939701),(1236,13909417040410885677094),(1237,855785096552554646),(1238,140754199961781),(1239,14430150813),(1240,14228070487),(1241,108313439240333),(1242,1148536116574019782),(1243,3383607),(1244,71939646596753318401589398),(1245,14093884496544566927422),(1246,125358553636981),(1247,1153061708313116883),(1248,1035926876180766772),(1249,1860056471401062422),(1250,11437512784544503603222),(1251,38387564200843728721977375),(1252,140203572076757),(1253,140202162667679),(1254,3383679),(1255,954846142989500446),(1256,140204444582108),(1257,1067452075250319412),(1258,1067469667436363860),(1259,1013411081899655304),(1260,108203214782563847118823494),(1261,1724945185656176744),(1262,120960574963893),(1263,17181958364),(1264,140204444549304),(1265,101712879058984),(1266,17114800360),(1267,824256599484973119),(1268,1693419988264484963),(1269,2548021),(1270,194067963445280),(1271,15827743316089871400992),(1272,14130642861308592652320),(1273,123709488251039),(1274,17181958380),(1275,1720444884563640379),(1276,1720444884831944759),(1277,1062970470016843938),(1278,17114603740),(1279,2629943),(1280,1396185707164614694),(1281,828750302903599237),(1282,833251701023899676),(1283,81919253839900),(1284,1044961022799618212),(1285,11363739315200122454036),(1286,81919254003764),(1287,3137905),(1288,120960709206197),(1289,16779018349),(1290,1116974629257904180),(1291,140753663467740),(1292,1143996227424780340),(1293,262470492037476332793191841836),(1294,6789226075724801294471),(1295,101167217746067),(1296,120960709206164),(1297,104465886945415),(1298,117112082505876),(1299,756693250768879644),(1300,105015844151461),(1301,101712006660136),(1302,140753663393997),(1303,140753663271069),(1304,117110337872050),(1305,210560637861920),(1306,118210789007510),(1307,1126032413833306332),(1308,88517128732700),(1309,17181671533),(1310,3088705),(1311,299617157098894247123516391441),(1312,16712007905),(1313,1013396237888684168),(1314,10469572661),(1315,1013428126947205270),(1316,3383655),(1317,107900983300638041969311782),(1318,14093884494344268505150),(1319,950360688727212182),(1320,13577312605488242302993),(1321,1153045214564843725),(1322,828762947891413043),(1323,17114603733),(1324,1008908029410410536),(1325,137455665422493),(1326,954855486489436200),(1327,83021986971678),(1328,101166009729078),(1329,101167352160404),(1330,116560312934452),(1331,101165002137609),(1332,10921224649951651635208),(1333,136904768413877),(1334,1121512867863625780),(1335,136901613240372),(1336,1121512867863625782),(1337,116560447152182),(1338,116559507628072),(1339,14227873879),(1340,11437512784544503603238),(1341,1396185707164639270),(1342,1855549574849921128),(1343,3023159),(1344,125906363785349),(1345,89464348029142593159110694),(1346,89464680070535919931039782),(1347,9445881505702208757918),(1348,124259512500402),(1349,17181909161),(1350,10920981455571303841800),(1351,1026920776303419446),(1352,101167352160420),(1353,2576158207669025284389225705693222),(1354,1157562008733728868),(1355,141303955308656),(1356,8560329705973257265287),(1357,10920981453922841731110),(1358,72544293960510360868069524),(1359,136901480063109),(1360,8855473082259450224692),(1361,79172421296209),(1362,87421308928054),(1363,136901480063140),(1364,1121500773102297238),(1365,1044961022799356068),(1366,136904567087273),(1367,140754603065534),(1368,11437512780696078565398),(1369,8560320698775009263749),(1370,89464237222577360865640456),(1371,8117526747124434444435),(1372,1031445275242299525),(1373,1126024165952250003),(1374,594278926303732229409510375560),(1375,7674566190327676371077),(1376,131951865233461),(1377,576949881706115761722038304918),(1378,140754200363177),(1379,828749752678097032),(1380,101165137297441),(1381,11437512780696078565407),(1382,1720444884831887391),(1383,16712007849),(1384,122060220833942),(1385,124258908332187),(1386,936835043887792261),(1387,113260906021007),(1388,16712007861),(1389,2287643989510319243286),(1390,17181909175),(1391,1153058409375260853),(1392,118211795779732),(1393,8302025743298712887456),(1394,16712007863),(1395,314470926191642825358326612016),(1396,15033098325),(1397,1121500773102272671),(1398,139650191056927),(1399,14093884496544566927454),(1400,3137895),(1401,139650795937950),(1402,1044962122512515238),(1403,1121523316177813670),(1404,1013428127752904902),(1405,123709756727494),(1406,118210789040275),(1407,77380107919433319824203924),(1408,70126147164364328817426564),(1409,896317493198864519),(1410,1144046262788087982),(1411,8117346605888185802900),(1412,8781695141208258961583),(1413,959367886438375574),(1414,15200626083974682902576),(1415,101166278246535),(1416,828761849185173637),(1417,17181917293),(1418,9445818456959444705440),(1419,9445746393866908729503),(1420,9445818456958974943392),(1421,9445818456958303469725),(1422,9445746396066401747101),(1423,101165808402565),(1424,136904701681848),(1425,101167217803421),(1426,139650191532151),(1427,107601666485341776270606372),(1428,118211594543254),(1429,126451958226985),(1430,140754267545829),(1431,8855473099851636269140),(1432,1044962122310688903),(1433,117112082825397),(1434,124806919266468),(1435,1022418282630906004),(1436,118211795779765),(1437,131956697145449),(1438,136353804632183),(1439,1085494519158849702),(1440,8523224525002509566087),(1441,8449437547608159715461),(1442,828762948898250902),(1443,108203214782563847118823462),(1444,1148541614467727510),(1445,963870386419851397),(1446,828762946816958503),(1447,111225861386506744800010288),(1448,131951059410985),(1449,77075810226509984157679766),(1450,13208332683068834390054),(1451,15839494267),(1452,118211594469559),(1453,314470925933343368481358725158),(1454,123709354033300),(1455,1071984270167023814),(1456,959382179284066437),(1457,1121496923267915924),(1458,131949516365865),(1459,1130533264211607716),(1460,131952670613609),(1461,14093884496545103724606),(1462,7859141737249454235781),(1463,1144039658134380649),(1464,125352446664809),(1465,1026920778719633462),(1466,1026937271394050132),(1467,8855464092651978825812),(1468,9445818456959444811983),(1469,7010555477762455486575),(1470,7859263343234412232836),(1471,14362288225),(1472,100066161918015),(1473,125356406153333),(1474,1026919679208005684),(1475,140753327792285),(1476,945862058632354777422507860030),(1477,1720444882952609847),(1478,6493974569610130817105),(1479,101167217918085),(1480,1013428127954018461),(1481,1080994217999302821),(1482,93997782959226897801060393),(1483,131947905556497),(1484,14093884494344469831742),(1485,111225344864159682825683021),(1486,138003139313814),(1487,7261652348470038079608838326902822),(1488,1657386792460812336),(1489,140204444598494),(1490,968373436358566035),(1491,1396163717401862163),(1492,13909313432329279275016),(1493,1117018059497611305),(1494,1153061706769350815),(1495,1080994217999442092),(1496,10921089541962830520356),(1497,1616862088905768998),(1498,137454793007261),(1499,117112082702493),(1500,140754603163853),(1501,990909030104211589),(1502,9150589481488032718968),(1503,74961333861926786544353400),(1504,11437535333329435811878),(1505,1144034165945630846),(1506,126034501659974902867107860),(1507,6288235307460345300722147330867218),(1508,13023973324872827199510),(1509,968387732626989206),(1510,14093884496544902029359),(1511,122060220457095),(1512,140203907727582),(1513,13134604256868827963428),(1514,140203907596478),(1515,113945944440104512735600681),(1516,131406002446470),(1517,122060220211335),(1518,11437841578103627202598),(1519,107598678076773038438522948),(1520,63477898215840277688793395428265017382),(1521,136347495702613),(1522,1720444884563615838),(1523,1720444884764835899),(1524,140754267373677),(1525,108312969494662),(1526,121502477910044),(1527,981897982156128310),(1528,1035946126090223644),(1529,7932955736241568268447),(1530,118207567093831),(1531,14093884494345342009403),(1532,136905372770487),(1533,8560329705974331129990),(1534,17114734812),(1535,981902380337037398),(1536,31434358922440823179313160),(1537,136904768413865),(1538,266401423530833523479219857332663364526229284976967724),(1539,31133566412661804285370376),(1540,122060219670551),(1541,1026937827122905220),(1542,1157562007659872340),(1543,140753663467707),(1544,1116979029250982008),(1545,9445858998149767872674),(1546,140204444623032),(1547,628948804001783746175322800278),(1548,1026940575633998021),(1549,8412697199442405212308),(1550,2941239),(1551,14093884496544365264951),(1552,124826276879681621751947302),(1553,140754200436967),(1554,140204444623079),(1555,140204444623080),(1556,122060489285782),(1557,1013431424407486492),(1558,77380439965332999029563540),(1559,17114800364),(1560,50476490170927667558481928),(1561,140204444467390),(1562,12349513891),(1563,70126220933327874010955926),(1564,1040449725516660871),(1565,108202698242201285109932073),(1566,1080983771162443888),(1567,63476206507170135196876932),(1568,70126220951332925597876358),(1569,15436906723),(1570,4685909891718528237599),(1571,31132127499066211769253910),(1572,31131869213120133549252630),(1573,959382182505652371),(1574,1013431422796677148),(1575,628941248031114869486241693846),(1576,9445881515601102094542),(1577,136347495702615),(1578,1396198901773951014),(1579,71335183677961894102401192),(1580,8117490718327281189009),(1581,1153061708514369741),(1582,4685968442361504858143),(1583,2150145887743171664255145149112326),(1584,130307430326404),(1585,1396172513025081391),(1586,140202431144134),(1587,131407076188294),(1588,14966907031),(1589,16711950520),(1590,123709353918612),(1591,1153058959735431388),(1592,77380661420841873899577478),(1593,69521167673662054836912276),(1594,8486515702034146181257),(1595,828762948696703111),(1596,122060220809399),(1597,222108462727197),(1598,828750302903672965),(1599,16712081592),(1600,968382783885336742),(1601,126458804101254),(1602,8486470663288355209350),(1603,1035946125889290374),(1604,16711999657),(1605,101165741252743),(1606,14093884491596093440062),(1607,14093884491596093464607),(1608,101167217688709),(1609,828762947891413139),(1610,119988322814690197361541124),(1611,101165808386183),(1612,631424986090556572836222460054),(1613,8892375604550803300525),(1614,116562259910788),(1615,9187550532977523703905),(1616,1085497268072390820),(1617,1153058409979617464),(1618,1121526065091354820),(1619,118211795796118),(1620,136905372770488),(1621,1121527164602982497),(1622,8265136760400524206236),(1623,14130714927699797540944),(1624,120960709206212),(1625,140753327890645),(1626,13245334269154263154750),(1627,968391031162069127),(1628,107598678099293235598630948),(1629,126450683093077),(1630,1126026915805282482),(1631,132507057561732),(1632,120960574963845),(1633,118209647952019),(1634,126458065109089),(1635,1616862093469212710),(1636,828761847976992819),(1637,279807395833728110513388732462),(1638,887310293809660038),(1639,123709354033348),(1640,10920940888539705516040),(1641,702641815212294197),(1642,125351037247573),(1643,70126147164355531113824388),(1644,9445746397716004937877),(1645,11363649242107862130708),(1646,136905372770524),(1647,136901345820820),(1648,120960574455955),(1649,86871083065377),(1650,1396180210076278806),(1651,123709756727450),(1652,981889732597473426),(1653,140202162692255),(1654,120410818699412),(1655,125358553464929),(1656,8302034746649542385821),(1657,1080990362527146057),(1658,123709488226439),(1659,87970997665813),(1660,75868987556423628141985954),(1661,136905372737720),(1662,132506520920284),(1663,140754200355045),(1664,137454792908957),(1665,38387564200851427920691238),(1666,137454323204301),(1667,136901345820805),(1668,990879889489051781),(1669,17181909173),(1670,138003609215111),(1671,1013427027905642644),(1672,122060220809351),(1673,4503234731599910820776388678795406),(1674,122060489285767),(1675,17114800312),(1676,2576145827361938038853907807453232),(1677,136905372795064),(1678,1013427028241260740),(1679,959367887847833764),(1680,117110337888437),(1681,111225344864159682557190192),(1682,108314244595845),(1683,968375087236456583),(1684,122060220711095),(1685,131957436235919),(1686,14093884489946423287870),(1687,1008926177124515936),(1688,16711950519),(1689,1148541614467629239),(1690,881448370657337264749968695332),(1691,122060220588179),(1692,1616862088905793574),(1693,72543961905605138991079621),(1694,93091568209845349559640084),(1695,123709488275637),(1696,139653412757623),(1697,1400686012485501032),(1698,8744747577974843482260),(1699,100617462079638),(1700,999917325514866823),(1701,122060220833975),(1702,67103316016394208050987140),(1703,125906363785385),(1704,8560329705974398263431),(1705,125905424113776),(1706,1067476821644779680),(1707,14363033721),(1708,88521356574736),(1709,104465954168995),(1710,1071983720075411495),(1711,11363865452273706901540),(1712,89464348029142593159110664),(1713,117110337872032),(1714,968375087236792486),(1715,101165808377992),(1716,11474343214599618478088),(1717,11437445230550093045801),(1718,108202919607636518030991401),(1719,17613609726801645310645872814238875652),(1720,89767428043307229095829545),(1721,38387195256937462955900969),(1722,959367886438203525),(1723,1157524067797696564),(1724,963883583311110295),(1725,123709488275615),(1726,38387859407305048609513501),(1727,13577312604388730732585),(1728,9445818459158333653161),(1729,968375087236645000),(1730,1157525167309324342),(1731,14295687349),(1732,1085497268072390852),(1733,123709488275652),(1734,123709488275589),(1735,8191322743814277611670),(1736,855784545857093791),(1737,92368641335345),(1738,111225861386504545709457449),(1739,13134604255219359170605),(1740,1328620168083259436),(1741,224857241853998),(1742,107598198429891477224464425),(1743,1035947774888738918),(1744,1819524075560099884),(1745,63477898215840277688793395428265082942),(1746,1693419988264484965),(1747,122060220711071),(1748,314473344338429959794820833318),(1749,552159645380695914853813379110),(1750,126457663250599),(1751,292187098531873319065309487142),(1752,981897982156013608),(1753,107598678076772488547999780),(1754,117110337872029),(1755,222108462784558),(1756,107598678058758090038738980),(1757,88512699531280),(1758,1148541614937571488),(1759,1008892638194090080),(1760,1085469776657326242),(1761,981897982155915292),(1762,17114603677),(1763,127005875314835),(1764,123705862881296),(1765,9371648620262064889941),(1766,107603142445550652047007842),(1767,6641507992001781465140),(1768,75564874290398735776366746),(1769,6789194548878142374023),(1770,14093884491596093481022),(1771,8302039248048468779060),(1772,111225861386506744799559727),(1773,761188610569437256),(1774,75264155684703894810968198),(1775,628946084066479763372562038950),(1776,17114800348),(1777,136345281011784),(1778,1044961022799356073),(1779,1116980128896811128),(1780,8892375605650314879142),(1781,9150598490336890331256),(1782,9445818456959310102673),(1783,1116985626119446648),(1784,1126032413363544284),(1785,111225861422538290866479152),(1786,136347495620693),(1787,16643711061),(1788,828761848916811924),(1789,3023169),(1790,1148554810285129900),(1791,1044962122310926447),(1792,15200626083974682845201),(1793,945879886451055143739527192598),(1794,1072180900298019008480486547478),(1795,72241841050081336164081814),(1796,202864056467488),(1797,124826276857169123925016614),(1798,98961885667380),(1799,1950122964242849814),(1800,1148544913673797839),(1801,1013431426019131444),(1802,13577375657532561621039),(1803,108203546837467422882717769),(1804,1080987616432488476),(1805,115457101795693092269645895),(1806,5172633491494854327299237135769750),(1807,1144001726661034110),(1808,60150848751903525773131908),(1809,8523220018653901873302),(1810,9445818456959310471328),(1811,100615448461384),(1812,13245334264205454065726),(1813,1441214009675595793),(1814,1117016417478754424),(1815,14093884491596093440031),(1816,76775645027646455489609894),(1817,628948804444721803116825395297),(1818,1121522757898338358),(1819,18777495613592522170709033767429226524),(1820,32644797613767974375989252),(1821,107603142170822826023886889),(1822,594274089346039146732810502280),(1823,990879889623326867),(1824,119860593524808),(1825,1153054010523369634),(1826,72846304040970488017920162),(1827,2393581855892634949342602126073897),(1828,314472437090649410864499040297),(1829,1121496923267915912),(1830,32038969428721473016610820),(1831,1153058958929928349),(1832,633896635297792659343919120552),(1833,1153045214430625949),(1834,17181671547),(1835,574473397570472581673432449156),(1836,140752858087597),(1837,122113314206249756928679968),(1838,4807223265279966923562076994928678),(1839,8781695141208057848015),(1840,1080990361453142057),(1841,68010121075103512023670824),(1842,14093884491596093382687),(1843,712789),(1844,93998336375069806460190758),(1845,2393581855892524201324165458182182),(1846,89464680079540369936924708),(1847,720658413684662405),(1848,16712081639),(1849,125355600846953),(1850,9371981942711529709673),(1851,126459139006569),(1852,1396198906136027189),(1853,1080990362527146056),(1854,8412526037910505988148),(1855,77379665184063655488258148),(1856,1008905278416560180),(1857,14295474323),(1858,990909029164556421),(1859,8560320698775479427205),(1860,101167352012950),(1861,141303418437728),(1862,1013431426421997652),(1863,1031448573777649828),(1864,1117014217918627960),(1865,121510330744860),(1866,8560329707623531487365),(1867,123709889871900),(1868,1031444175731146949),(1869,68916889267328125742186644),(1870,136904298897556),(1871,1031441426817859781),(1872,995412629463138356),(1873,7674732831760427630725),(1874,131952670801969),(1875,41210936219633576547188438714443956252),(1876,69823804943402543954854023),(1877,1008923424519667808),(1878,1126025265933754500),(1879,123155772080181),(1880,72846082648514208632062006),(1881,8301994188960168984708),(1882,132506252386464),(1883,8412728724639796789380),(1884,136904701649109),(1885,75264155675696145195860021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2750126,get4 s2750126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2750126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fc74b822f1215 0x26943674ebd866e 0x114c23849a5866e 0x3b0607287b29d7f) (w 0x1f0c66d80d90095 0x1d843b287590e0e 0xcdc41c40d98596 0x94c12a83629d87)) (q (w 0x330463084709d8b 0x25cc66d46cb8d96 0x36cc3dd87450e3a 0x1a2c2cc81d71c72) (w 0x2c4c4b9c2030596 0x2d543de8ab49627 0x360435e8e988f7b 0x1af461e4ab598de))) (q (q (w 0x72c30c88a29b03 0x3b1e2738bc28c33 0x17a423b83851079 0x127449d44778cee) (w 0x32cc23b86ce9d93 0x1edc26e838d01aa 0x3b2e33b847088ef 0x2522766c1b71d69)) (q (w 0x80c5aa4ecf893a 0x3b4e07b89209da3 0x16c40ec838f0abd 0x13542738d2e83b3) (w 0x37043278262871f 0x17d433a86bf1bca 0x17ec74d464f8b92 0x25226e0c7f90f3a)))) (q (q (q (w 0x12743fc8e4118b6 0x13744188ece9bcb 0x19fc5b683a09063 0x277407b831918da) (w 0x330475b4b6d89ba 0x193c55a4e9b89ba 0x2ad66c086ce8c9f 0x39ea6c0c3b30b1d)) (q (w 0x10442c34cf399e6 0x3ade3758d2e9cf7 0x333a76ac6771d35 0x1b1c42c4ed78cee) (w 0x1b1e3508e3911a6 0x80c76887c305f5 0x1b1c45b885b11de 0x25cc46d42fb874e))) (q (q (w 0x212217dc2fb117e 0xbec47286c7866e 0x31842a0801f09de 0x111c21c85390bd2) (w 0x2d746e0879d18da 0x3ad40d681b3027a 0xbee7388c6b09ba 0x3ad456e81b31d85)) (q (w 0x38e619b88469b83 0x342c4718eb50366 0x1b3c43e8ed49db3 0x171c5204edb89ba) (w 0x30b626e8c2c9dbb 0x32cc36785631dad 0x24fa76bca4109ba 0x398673089450b3e))))) (q (q (q (q (w 0x233c45f859d1191 0x144c7084edf9cc2 0x1d1410182669c23 0x3b8624d8ec884cf) (w 0xd0c771c2a906e1 0x1bc6684c7b98f6 0x36cc114887899a3 0xd2c77142298d06)) (q (w 0x37cc304822890f3 0x1fac52487ed0f6e 0x2fa2114c7f30fb6 0x3b2c3674be98d66) (w 0x2bbc5f48df29b67 0x1fcc3ed87eb139a 0x17a42e98e5097d3 0x394635185731be6))) (q (q (w 0x153c0ff86d907d1 0x1cc0a04ecb8c12 0x13a454e8d009dc7 0x182c1d489d8953b) (w 0x3b0607a8ec08753 0x43636f82890219 0x3b9623c88bd028d 0x1e8e2ec85db0f45)) (q (w 0x8e01180250ac1 0x961fa83f10ad5 0xfd641f85b3109d 0x15864c685a11291) (w 0x3b9e47285a111b5 0x17d4774c7011965 0x3bb624e88f49dd7 0xe82777c49d117d)))) (q (q (q (w 0x24846d985fb01ea 0x32ce38084dd1966 0x3bc677084dd19fa 0x252272ace551599) (w 0x277c1d483311d96 0x236c49e8a9b03ae 0x13741b9849d128a 0x1fb43db87f70e8a)) (q (w 0x1a943f589cd1492 0x2da477786931706 0x3b847698ee11de2 0x13fc13283e69d97) (w 0x39446f982b90db2 0x27f44a4860917d2 0x1fac3f989cd0fb6 0x236c15b86870d4a))) (q (q (w 0xdcc24e88bf128a 0x155c26e8b690d26 0x3b4c7658ee11de2 0x27dc1bb42659dc2) (w 0x17ac44885770db2 0x8a452489cd0bda 0x153c30486a50fd6 0x250449e89490d06)) (q (w 0x1a4c24e88bf128a 0x99437a8ef116d2 0x19ec66742299dc2 0x6dc2a143778ad6) (w 0x142c74c837687cf 0x108c0d685430a2a 0x37cc15c88630bd2 0x1fcc4e687db1cca)))))) (q (q (q (q (q (w 0x182415b84dd0fd6 0x273470d857486ef 0x197432d86091492 0x1f545098df289ff) (w 0x236c4ee867709fe 0x1a4c1bb86a50d0e 0x25144a482b709ba 0x1bd4114849d117e)) (q (w 0x3bc42e98b6904ca 0x24fa114cee10d46 0x8a61148265893a 0xdde47a8e171209) (w 0x21cc43b8e1710c5 0x142e4188de489ff 0xd1c28548318e02 0x383c405450b8e02))) (q (q (w 0x270c3f58e550d4a 0x20c443185010216 0x1c0475a81ad0a16 0x142e24e84dd0d26) (w 0x155423f8c8d1289 0x1fdc3f58769139a 0x127434986870d4a 0x42c4e14b69868e)) (q (w 0x11f46464be98a02 0x27344a2847d9122 0x1a94667c7eb1492 0xd1c24e86930d06) (w 0x142c52b8949127a 0x3952285c49d1dc2 0x1fac4e6870109ba 0x1a4c49e86830d4a)))) (q (q (q (w 0x3ad40d6849d10c6 0x3b3a418cee11062 0x1e826f2cee114ae 0x5140fd80e516aa) (w 0x36441898a23163e 0x13fc1bb81ad0236 0x292419e834d0daa 0x1a0c34986a50fd6)) (q (w 0x1a9424e8cce86ef 0xdde349868306ee 0xddc27fc49d1279 0x29244e6847c86ef) (w 0x20c41bb8de488fb 0x39dc77082290a16 0x13743278df086ef 0x142e38086311aa6))) (q (q (w 0x39407a8ddb13ad 0xc4c431826b0236 0x2da44a288f51cca 0x1fac4e68de5093a) (w 0x142c34386930d4a 0x193e11483771dc2 0x33cc2d0850b1275 0x1ae66ea86b89063)) (q (w 0x7a44ee83190f3d 0x1ae2506c8db141a 0x1ae63048a49139a 0x193c733849d1419) (w 0x3b8426e849b1062 0x8a6132822906ee 0xdde4b685ad1275 0x19dc1c28a131079))))) (q (q (q (q (w 0x1edc26e8b5d18da 0x20c60788a448c9f 0x22fc49e88db0c9e 0x1a4c35287ed093a) (w 0x3b82509cee11706 0x2f9c0864a2394ae 0x29ec1a3833508fe 0x250446d89490aaa)) (q (w 0x8a42b98a23093a 0x1fac3b489cd044e 0x2e0c34986a50fee 0x6cc41f410d9426) (w 0x1f407a814b066e 0x3914189890d1c4e 0x127444788db11ea 0x284c77082291446))) (q (q (w 0x2cc40a1410d821a 0x3dc02082ea88ff 0x31b475689dd0cfe 0x13744ee867701ee) (w 0xbaa086cee1021a 0x2a72486c6d11726 0x17ec5b64a138cee 0x2772511c4dd146e)) (q (w 0x288e26e8a230cee 0x3ad40d9849d1489 0x43459d8ee1170a 0x39cc59d8ee11446) (w 0x15a4175410d821a 0x3a9a511c6d10ad3 0xe0464b831f1c4e 0x6cc13084731d06)))) (q (q (q (w 0x236c19b883f01e2 0x43411486a319fa 0x12744478ee109ba 0x19fc5118c6c84c3) (w 0x9844ee80f70cee 0x98677084dd021a 0xe0474c82170975 0x2d74636845508a6)) (q (w 0x20c42df8e950aa6 0x399c24e888f141a 0x8a40868ee109ba 0x314c4bb410d84c2) (w 0x236a130c10d0453 0x24fc49e88bf1626 0x20c635482608977 0x25244a284f3089d))) (q (q (w 0x24fc49d88bf11b6 0x25e40c88974941b 0x12644b7896d11c2 0x8a437886fd141a) (w 0x64608686a11062 0x23ec350c49911e9 0x6441308ae51063 0x283624c88c48323)) (q (w 0x12644b78b1312d9 0x283474086bb0dfa 0x173c37e86bb0976 0x3b42511c1910ba2) (w 0x25b44bc82031a72 0x3a04506849912de 0x13cc3b14a0d9446 0x12ec10182cb068e))))))) (q (q (q (q (q (q (w 0x24ec45f88db1292 0x1bf45118a0d127e 0x20c40c885d10b9e 0x17442e786fd15ba) (w 0xbec6e041918322 0x43446888c70977 0x1bc0c345d18e02 0x20ac0eb8477056a)) (q (w 0x3b620c3c7011302 0x17442d281870976 0x1c040868eb5036e 0x3a6c1e8852a830f) (w 0x15042a58677035a 0x137476d86490d9e 0x23cc1e282b888ef 0x1d143db87d5046e))) (q (q (w 0x385c3e387bf1492 0x266c0eb8609056e 0x1bfc4c088d1133e 0x43423d8a5708ee) (w 0x61e0c881871dbe 0x29042e782fb1c69 0x61c4c5897b0dfe 0x61e0c8852d021a)) (q (w 0x1bfc52084bb0b9d 0x4340c38947127a 0xbec53741878322 0x1bfc6358a410b9e) (w 0x6440c388ed11c6 0x342c1304187821a 0x1bf41144191830e 0x9820c8c10d0322)))) (q (q (q (w 0x61c0c885cf15b2 0x64476981868323 0x36845ab86da830f 0x10942f485ed0ea6) (w 0xae431c86d90856 0x29243e187d5100e 0x267c15b86091c2e 0x1aac4c58edf1336)) (q (w 0x264c4a3898111a2 0x1bfc38086f5125e 0x4340c884dd030e 0x12419a8d98830f) (w 0xdc411b8a830682 0x1ddc43c874503ae 0xd1c6c389068093 0x39c41304191933e))) (q (q (w 0x68c40642fb830e 0x3c448c43c58342 0xcdc24c883e8977 0x174624c88da8a57) (w 0x98468584bb0a56 0x342c19b88e08d57 0x98435584bb108a 0xc2408d88688977)) (q (w 0x1b661e68eae8d57 0x2bac43447638cfe 0xd423dfc33d069a 0x1eec4058351949a) (w 0x28e402485011063 0x1efc75d8337032e 0x23840eb868b0ec6 0x245c2b982ef1b0e))))) (q (q (q (q (w 0x1a644b685b112e2 0x231415b86f112f2 0x3aec503814a8093 0x8dc0cb819900d2) (w 0x2fa43b6873b06e2 0xcea3b1c3471cce 0x337c33f8b3302da 0x1d8a19dc0f705da)) (q (w 0x3aec19b8a3903ae 0x12447d833b11c2 0x16c43788979030e 0x25d415b893b12da) (w 0x98425d88c505f6 0x1d8e5f4876c8093 0x3aec0cb8a3906e2 0x238447d8347066e))) (q (q (w 0x61c024831b062e 0x25d415b86f112f2 0x98425d88c505f6 0x1efe24c87a08093) (w 0x246646983471171 0x19fc68083f91219 0x3f45db84790cee 0x12644a440fd89d2)) (q (w 0xcee18d833a921b 0x122506c3170289 0x14d43704a238932 0x23d4303834715ce) (w 0x1e0c3538317193e 0xadc378894909e6 0x28de1e6867b128a 0x52c64b80350f41)))) (q (q (q (w 0x311419f8830949b 0x65c0d38863069a 0x3a0c23c8a37149a 0xdcc2b984e901e2) (w 0x24f434581d71282 0x252427986990f06 0x29144a282b70de2 0xcec51188bf11b6)) (q (w 0x61c17d84bb0092 0x3ae40c3404984c2 0x269447642fb8092 0x11ec23b8ed30d76) (w 0xcee08682fb0092 0x1ce44508de708fd 0x6640cf88751056 0x22c40cb817b10a2))) (q (q (w 0x13744ee867b01ee 0xd459888a082f7 0x150a19fc9dd0cf6 0x270c62084ef1a76) (w 0xcfc0a181030232 0x1db45f48875035a 0x114c483817b06e2 0x361c0c88c6d0cf6)) (q (w 0x13740c380f713ba 0x1bd44cf85d51162 0xcec380899b056e 0x12408682fb11a2) (w 0x236439c882a82f7 0x155411b890700de 0x137432787610e7a 0x40c0eb89470b62)))))) (q (q (q (q (q (w 0x64619b8850830f 0x4340c3833f81e2 0x50c39e8bb0830f 0x16c40c3833f0c9e) (w 0x75c15b810d128e 0x61c0d98190830f 0x266c4cf817b11da 0x234419d87010dea)) (q (w 0x43402482fb1302 0x263c21887a28093 0x61e18b8d1682f7 0xcee4a084a512e1) (w 0x250223bc1231692 0x11fe22889530946 0x61c4c9447788ee 0x265c4b1890108ee))) (q (q (w 0x12ee6d6830888ef 0x212a327c4a51281 0x18123d1c1b3066e 0x22742b282770bfa) (w 0x159656f8aa7185e 0x1e422fec4510911 0x16844a048319a4e 0x17762ee85db0aee)) (q (w 0x5ee2c8817b1281 0x363c19e84ef0dbd 0x160424749a58612 0x1b7c4dd84ef130a) (w 0x36b22c0c5db0bbe 0x122c2468521031a 0xd34182886f0cfe 0x27344d28581067a)))) (q (q (q (w 0x2b944c7817b0faa 0x176c6988c7f12e2 0x5220bdc3170246 0x16060918b1f1062) (w 0x1fbc35285b91281 0x122c2778be5100a 0x1a1c23f88318d1e 0x48c1878a2b11ce)) (q (w 0x11fe480817b1326 0x254c25087a312e1 0x20c422c84510b02 0x5ec4c981230d0e) (w 0x330c64887909063 0x175c1b44791864e 0x87c3c8864f12e2 0x20143e085dd130a))) (q (q (w 0xc1c19e81fb0db6 0x229c1688d471356 0x48c36a85db0bbe 0x17760bd89930d1e) (w 0x193e6e387a30b01 0x16043c8c45918e9 0x193c3d181230292 0x239c41888cb0676)) (q (w 0x11fc0bd89930bba 0x186c5af417b9202 0x258c0bd84768677 0x11de27b853682f7) (w 0x35ba23fc5d111bd 0x181c37044f783fa 0x17762db8d228b03 0x15dc0e6854d0ad9))))) (q (q (q (q (w 0x193e38387c30462 0xc1a3d1c1230615 0x84c3ae883185a2 0x123429083b890df) (w 0xcdc42048a78916 0x21bc2a888dd130b 0x392c0d38315028e 0x12644a5486f8236)) (q (w 0xc1c11f8c029447 0x1dc3d382d91457 0xc5408d886f00fa 0xb6408a8a2a90df) (w 0xc5403e80770f4e 0x161c03282209457 0x1bd462842218b12 0x29366fd8d7e946f))) (q (q (w 0x2a0e0e481cb0d01 0x237a032c0650615 0x2d5646e8aa79cce 0x1b6a5abc38b17bd) (w 0x16bc4af4b5f87b6 0x242a5b4c8c312d2 0x163a5b6cbff1cce 0xee25c9c4890cf6)) (q (w 0x362a5d8c40d002e 0x5c00d83e106fa 0xf8621f81611216 0x14a2195c50d0655) (w 0x12d6247848d096a 0x13d627a860f0dbd 0x21324c7cba1131d 0x3a6468e484d8a1e)))) (q (q (q (w 0x1acc0b9848a9743 0x19fc0b641738cee 0x2f7e33f8488976f 0x2f961bf83810911) (w 0x1232611c7031845 0x6fc33b8135187e 0x6cc52d822f15fe 0x1bfc19b801d09ca)) (q (w 0x23e473388f694b7 0x1fbc67286a495ff 0x30fe3b68771136e 0x17ce3a887cd0be5) (w 0x22a25cdc42d1735 0x1c0c4d648a98236 0x2fe416287fc935b 0x2bcc0dc83d1081e))) (q (q (w 0x115c0c58529182e 0x349c1098b0f0dc6 0x3bc2a88bcf012a 0xc1c5a28aa90d5a) (w 0x298c18b82d10246 0x25669883171296 0x25345fcc499126d 0x237204ac0951a62)) (q (w 0x2612622c095066e 0xc5c183821f1266 0x15ba629c09511ba 0x30e44a54c758b7a) (w 0x19fc698894d0932 0x3114420893318a6 0x345c4ad4c53926e 0x2102667c3171923)))))))) (q (q (q (q (q (q (q (w 0x47c4998c45988a 0x69c420493398a6 0x1dcc2988865066e 0x51403482370e0e) (w 0x16444998317028e 0x253415b8ccf03ae 0x23042de894f1a62 0x255c04a88dd0b8a)) (q (w 0x48c51145c58b82 0x24dc698894d0b8a 0x1fc415089b88b8b 0x2b923f8c2530436) (w 0xc5c63f45c58b8a 0x26e63818adc9267 0x210415d81b11039 0x13e41a683371a32))) (q (q (w 0x256c2c88937165e 0x25446e8d171806 0x52449989570b8a 0x3112511c3171456) (w 0x524511894d0366 0x252a511c3171456 0x13bc28085e38bc6 0xadc62e4a2b9126)) (q (w 0x34c44a6819d1807 0x61c4ad8b2f1456 0x171418b8a231182 0x24da511c93312ae) (w 0x10b42f94a2b9a32 0x8c415c8639039e 0x382c6d7873b0faa 0xd041a5830903f6)))) (q (q (q (w 0x167c4a98a2b067a 0x178a0e7c2b70d2e 0x2cbc0e784ef09e6 0x34c468b894d12b6) (w 0x25446e83171126 0x24cc4ab85c512a2 0x288c432886f1182 0x73e5fc894a812b)) (q (w 0x253204ac0950246 0x162a04ac0951a62 0x9b22e2c1c70396 0x2d522f1c51f0a32) (w 0x335a437c8df021a 0x127c44d4a238b8e 0x114452d88931457 0x1aec4f28a830b7a))) (q (q (w 0x1f9c3d088a30c32 0x3c00a8d170636 0x15fc24746198032 0x2794291811d1746) (w 0x2c4c2e3889e8aff 0x1bc42bf83630c56 0x97c12c86bb13ca 0xc6c3f3831d0f26)) (q (w 0x3c68b83170fba 0x18642b98019002a 0x1f7418b8a608aff 0x48c00a800f0032) (w 0x5400780190fba 0x298618d8c348c33 0xba46358a2b0aa1 0x71400a81c90636))))) (q (q (q (q (w 0x26bc24f88929457 0x224e44d83371066 0x1e8451587e718d6 0x2a0e00c800f002a) (w 0x1f9c2ab8a5b1125 0x6400a800f1456 0x71c7198af69127 0x29fc15c4c3584b2)) (q (w 0x30d43f186091ad6 0x5400780190862 0x22b42db88b5068e 0x8d41e0857a94ff) (w 0x1d9438387c30fb6 0x1f8c30482031ad6 0x29fc44d86ff19fe 0x16dc15b8893113e))) (q (q (w 0x22d41a3869b115a 0x1e4c30c8a2b0fce 0x6400a800f063a 0x19dc1e688328783) (w 0x35ac58987a701b2 0x171c3f187951c92 0xf0437e878f1ce2 0x1f9c541831d0f26)) (q (w 0x186434d83471456 0x643d0857f116a 0x3b421e0c015001e 0x226a2bfcd6b183a) (w 0x21ec24186198932 0xda2419c3470afe 0xc5c6ad8e89154a 0x5400780190fba)))) (q (q (q (w 0x223a449c25f04b2 0x225c45a88931066 0x5453087e70782 0x1e9a419c019001e) (w 0x305418e8e6705f6 0x155c1e088971066 0x20ce00c800f002a 0x162c2c4861b076d)) (q (w 0x71c41988a30b82 0x5445883c10396 0x1aa438186189067 0x5400780190f42) (w 0x225c419889f0b8e 0x226a30cc8b10782 0x225c18e8c6b0f7e 0x3c00a88b10782))) (q (q (w 0x202c5f047bf8032 0x167c3b287690f86 0x1efc3c982031ad6 0x1b543048893068e) (w 0x3c00a8a610fce 0x1a7430c88ad0032 0x1efe45883c1112e 0x295c1b184990a39)) (q (w 0x2e8c3d3862b1d1e 0x15ec3038e670de2 0x2a6c44f87a1074e 0x35ac3b287070f86) (w 0x97c12c81cb038a 0xf0444b869d0ae6 0x1f9c17787bf0f5e 0x167c10188b114c2)))))) (q (q (q (q (q (w 0x22b400a800f0032 0x1bc4315425f8c32 0x186412c825f067a 0x22c43df87af0ae6) (w 0x97e00a800f0032 0x97c43d86f11515 0x5400c87bf0f5e 0x223a12fc8b1001e)) (q (w 0x2b7437c889b0932 0x1efc3d7825f0fba 0x5445883c1112e 0x377212fc019001e) (w 0xd8e0e581c7002a 0x16f457b89e51bbd 0xd8c73387a705f6 0x225c30c825f1146))) (q (q (w 0x72c0e388b10782 0x54007801904b2 0x97e2fa8ca084b3 0x2fea17dc9db0db5) (w 0xd8e0e581c7002a 0x14121e0c3370fcd 0x143c1ca46198f16 0x1e2e21f85428c57)) (q (w 0x3c00c849d0f41 0x12323dfc259002a 0x11440918d4b1906 0x21ee4d78cd29067) (w 0x5400c800f0f4e 0x5400780190fa2 0x21fc2a882ea911f 0x540e281c9111e)))) (q (q (q (w 0x223e25187a08393 0x72400a800f0032 0x15c200ac2590f7e 0x1bcc59641c98bfe) (w 0x35c3bf42598d76 0xa7c20c818e8eff 0x10341dc418f891e 0x72c0e28a08853f)) (q (w 0x1efe7048d228397 0x22aa1a7c34f17ed 0x137c23c48938c12 0x227e1f985449137) (w 0x1512451c6c10dd9 0x291a456c507099e 0x223c49849db823a 0x28ae00a8be4911f))) (q (q (w 0x1fac35285b31c81 0x291e34d86851386 0x113c52d85bd0fc5 0xc6c18e87e70f26) (w 0x222c63586ff0d52 0x40c09187dd148e 0xf4c1eb83dd0c62 0x541be8d8b0f4e)) (q (w 0xdfc515848d09de 0x2f92227c0150702 0x113c3d787e38a1e 0xdfc246444f802a) (w 0x67452f80150702 0xf5c1ee844f1a5e 0x113e23d801507a6 0x34ba3f1c0150fc5))))) (q (q (q (q (w 0xf4c1eb87e3093e 0xf5c720801507ba 0x1f8e00a83dd07a6 0x26bc59c83c10039) (w 0x541be87e30f4e 0x291c6c587a68783 0xf4c1eb837d07ba 0x1f8e1e087af002a)) (q (w 0xdc415b87870f25 0x1f8c44589c30eda 0x47409185290fba 0xe041bf848d0206) (w 0xf4c1e087af089e 0x13bc00a83dd07ae 0x1232227c01517ca 0x1ebc227834d14be))) (q (q (w 0x541c0837f0782 0xa7431643c188f6 0x2cca227c58b0b0e 0x1f8e00a838106fa) (w 0x2ffc3f184950f4d 0xf741e983d70782 0x15c23f1c7a1002a 0x1e822b8cd45160e)) (q (w 0xf5c1e08bff092a 0x28ae00a83dd07a6 0x291e1e0849917fd 0x28ac3d380151d65) (w 0x28ac5238d2e9457 0x541ee83d307ae 0x12744984a2b8f42 0x14540d6809e948f)))) (q (q (q (w 0x14562868d10813f 0x192252dc5071a21 0x1adc3a74a618dea 0x5741c14a7f9b42) (w 0x19ec2458d11022e 0x38c07987d082bb 0x45408f87d09507 0x1e403987d0954b)) (q (w 0x1dc03e87d0960f 0x5b4141847497c3 0x18ca5fdc2ed0507 0x252260ac9090596) (w 0x30d64b58c1d892a 0x29243f989e90af1 0x1aba4f4c73b0e0e 0xc6c518867f17f6))) (q (q (w 0x2436486896a988b 0x23bc4ad8a191889 0x317624c896a98a7 0x267a19dc3af0675) (w 0x159c0fb4c5398a6 0x80c5584ccf8082 0x334e0208e849563 0x15aa209c4130161)) (q (w 0x11444864cd78bee 0x34e607a804108ea 0x105423884af1d8d 0x1abc2468ad1199e) (w 0x34e4486874908a2 0x2e1c429490d85be 0xb7c0f88277066e 0x34ee15b8e6c999f))))))) (q (q (q (q (q (q (w 0x13a407881a702f9 0x2b2c43b833710a6 0x167c118873b136e 0x80c34f899d056e) (w 0x18c454b4d5391a6 0x30a26a9cd531ab7 0x356c3164d6f8a36 0x214a6adc3171c0e)) (q (w 0x356c0d38d91866e 0x16dc3df4d5b9956 0x2bb454b8d99856e 0x387c6ad4da1833a) (w 0x181c4a48da110ee 0x333c6a9898d1956 0x7dc0f8825304ea 0x242446982df039a))) (q (q (w 0x243669c890d062e 0x1bfc26e8cd3199d 0x2422486c90d12f2 0x24344cf4ccf9a62) (w 0x214c4d78c5c921b 0x1e1c4bc8949066e 0x256c629890d133e 0x10401e8474921b)) (q (w 0x3b3c4b54c5388a2 0x154c6a888d29a73 0x25242c885610b72 0x1a1c69f88ee8ac3) (w 0x3a6468e8bc29aa7 0x3476228850d0a0e 0x158446981eb0f5d 0x2c922b0c9490b72)))) (q (q (q (w 0x354c68e86a51a96 0x2b426a9c4a512f2 0x12944bc81171a3a 0x25222b0c9490ac2) (w 0x24344ad85611aa6 0x354e25289788ac3 0x15826adcd4b1a3a 0x242450587590fda)) (q (w 0x256c06a8a191ab6 0x15864a4890d039a 0x1043a48d1d0915 0x256c228856108ea) (w 0x347625289488ac3 0x15862b08979121a 0x123425784151d31 0x12226adc451123e))) (q (q (w 0x123a6d0c5870836 0x31026d7c4170836 0xebc57c4a999532 0xb7c50c8c0a95f3) (w 0x256c2b0845103ee 0x302a0fbc95b18a6 0x18ca6e0c04108a2 0x7ec50c831314aa)) (q (w 0x114424683a30af2 0x256c0fb8dc101aa 0x157c3da8a491a82 0xe140e6898d0a9e) (w 0x24342b089830d06 0x158450c8dc083ef 0x153c60a455f92b6 0x260c0e6898d03ee))))) (q (q (q (q (w 0x15846e080d5070a 0x1eba0fbc55f12b6 0x114424683b501ca 0x157c73a81f68abf) (w 0x24342b08dc10082 0x153c31941f792b6 0x1043a481f68abf 0x94c317827083ef)) (q (w 0x15866c58d5284e3 0x2522317c4db1c49 0x256c48681f70ac2 0x1586259816283ef) (w 0x34e252ac4551895 0x1a920fbc90d03ee 0x69c71f490d9752 0x30563818ca29753))) (q (q (w 0x38da2afc1d70abd 0x141c6144c4b884a 0x10e438185409947 0x31d62a98c749a73) (w 0x25226a9c51b1d31 0x2a5c3564dc1893e 0x34744cf4a978c62 0x3c44294a97952e)) (q (w 0x135e26b84729b8f 0x153c47982031495 0xf344294a4b8b32 0x376e4778dd5866e) (w 0x25ac4cf84510636 0x256c4a48499094a 0x226a54bca971b82 0x31c1bf489b81e2)))) (q (q (q (w 0x14446a6403d807a 0x11cc01a8b7c9a9b 0x137c44d8c970296 0x66c41d4b7d8366) (w 0x377e08b848c9bbb 0x12bc20783f304d9 0x343e1cb8d0e9bcb 0x151421c84cf04d9)) (q (w 0x6b43178dd70a92 0x10f43b34dd78e06 0x384a3b3c5450a96 0x5fc0d687670872) (w 0x1d9c58b8aa68ecf 0x1d9e0d68dd711ba 0x2a9e21f843b04d9 0x228a562c5cb1589))) (q (q (w 0x3b5c5aa48a387b2 0x152414f848e9baf 0x1b4a6f9c50d000a 0x3826709826d0bfe) (w 0x150409c840d091d 0x95a707c50d045e 0x6dc477881500de 0x36bc6f9862b032e)) (q (w 0x23ac15b88db11ca 0xbc40378d689be7 0x216c1958345102a 0x37cc081811d0272) (w 0x1ab46eb86491c12 0x171c47588db056e 0x2b1445b82030b22 0x33fc4728add11aa)))))) (q (q (q (q (q (w 0x138c0454ac58d52 0x2b1637f8ac48117 0x31026b4c0ed0285 0x32d44594dd7876e) (w 0x1245aa4cb58d2e 0x110a704c8df1be7 0x6dc2778815056a 0x278c2a58541032e)) (q (w 0x23bc1a386b30d46 0x235435686cf0d76 0xf2a221c6ff1a62 0x27342c181fb1712) (w 0x1bc3b687711802 0x2d4440a8ddd0336 0x108c21e8aa70b9e 0x164446d870d0886))) (q (q (w 0x363446e86a313c6 0x290433b89f310b6 0x1aec477869b068e 0x383c324826d0d9e) (w 0x1bfc356831d1c12 0x110e69888d5158a 0xe8c1d78c0711c9 0x205424782b500de)) (q (w 0x1c3628681b70272 0x1bc42d8aed1861 0x276c3158b93033e 0x10442e78b51102a) (w 0x152458c832b081a 0x20dc28688db0e1a 0x137470984e516aa 0x235418e89e30886)))) (q (q (q (w 0x1a8c37f8d310d5a 0x29042c88ac511c6 0x1c3670688dc8887 0x1bc60389b911a9) (w 0x170447289c111b6 0x120c45b8ac511c6 0x270637c89de9373 0x2a9c2a54b8991de)) (q (w 0x136c5aa4aa7836e 0x143c289826d1712 0x1c325c4c8ef0a12 0x1434709470d89ba) (w 0x37b2386c70d11be 0x28b41364c31836e 0x2d54324850d1bdb 0x1aa2704c70d0dfe))) (q (q (w 0x4f451088df1372 0x205415a8e091d6a 0x1ab44f1870d1862 0x9b24dcc6a30dfe) (w 0x8bc367887d0d7a 0x1c34490813d0a96 0x209a704c6ff0d5a 0x27e44c383510d6a)) (q (w 0x184430789cd0f6e 0x3774370876d0ede 0x216c1f188150336 0x1434288826d154e) (w 0x23745aa86890c92 0x23ac15b85ab1c12 0x278c1a3869b1372 0x1bfc69886ad11aa))))) (q (q (q (q (w 0x235c2778b890e1a 0x2b1447186a311ce 0x19dc09c848a8e1b 0x15145aa86cf0d5a) (w 0x116457c48d78e1a 0x1435485cf0fce 0x235c7098b551516 0x110e3868443158a)) (q (w 0x1c3426e8cd91241 0x1f9a221c6ad0886 0x11ec6f948d7822e 0x239e2218483158a) (w 0x1cec24789b718a9 0x80c60382350746 0x39f40378c2311ca 0xd1447388df11b6))) (q (q (w 0x20543568a6f056a 0x1d9c0e088b710b6 0x2b1447184430906 0x48446b44438e1a) (w 0x278c4468a6e8e1b 0x1bfc22147678d46 0x2384386847e911b 0x126446f447f911a)) (q (w 0x2382473c3af11af 0x26e646d898791ae 0x2afc3b685e71029 0x379420e83451386) (w 0x122442d88ef09de 0x239c4dc811d136a 0x135401d826d11b6 0x2384660847502da)))) (q (q (q (w 0x322445b8103111a 0x1abc09c8a6f08fe 0x2a645ec8c9e91cf 0x2b94473867b08a2) (w 0x2c644888d11c2 0x2b8446b447f88fe 0x239e44688e111b6 0x261e46d888d130d)) (q (w 0x26e61d784d51835 0x684553cbc90a6d 0x23bc1aa83cd106e 0x13bc2578c1b136a) (w 0x235442d89b90912 0x11ac4c38123023a 0x16f408184bf11ce 0x236c2e088eb0862))) (q (q (w 0x11fe44688e108fe 0x236c23f8a2111ad 0x60a23fc88d11c2 0xd1c681414f829e) (w 0xd1c6638cb48b83 0x278c10186090ece 0x11c23b3ca6f0d46 0x146474c826d09ce)) (q (w 0x11443788c330dd6 0xdc42f48a4c91af 0x216c218819d13ea 0xadc4468ceb11c2) (w 0x22dc46d88d7067a 0x16442e385cb11d6 0x9b246bc6f10d52 0x190c26a8ba30a3e))))))))) (q (q (q (q (q (q (q (q (w 0x37f444e89f50d9e 0x1aec18b8ceb1d8a 0x235c37886ad0d52 0x9b427386ca8c87) (w 0x190c61986eb0a32 0x1bc435d845111ae 0x110a321ca65130e 0x190c47044438de2)) (q (w 0x47442d44438886 0xe8c51a830a8c87 0x15de2bb857503f6 0x80c34d8bc11969) (w 0x1b2e45987c70ed2 0x1a5c1a382031525 0xadc68c48b38b3e 0x13e43218ad091af))) (q (q (w 0x3304386464389de 0x14dc1d184bf091a 0x20243e087ad1122 0x6843218c8d100a) (w 0x26bc2e5883711c6 0x110c4778451159e 0x236c42a88eb0862 0x229a473c5d111be)) (q (w 0x216c18a812d0252 0xcf41a3834d11aa 0x110c477845111ce 0x29942b985d111be) (w 0x4ac0928be48253 0x322447248a7923e 0x153c73441298252 0x80c47183bf05e2)))) (q (q (q (w 0x23941ce85370b4a 0x2b8425f869b1792 0x330446a8aed08fe 0x1c34091885b01ea) (w 0x22dc46d8103023a 0x114441b81a10252 0x23bc2e888df0c86 0x2a8446b447f8886)) (q (w 0xf541d0861711d6 0x14b442d8529069a 0x23942d2844311de 0x20de46d8129116e) (w 0x1aba46bc6fd0be1 0x235c47585cf0ece 0x146c1368e9911c6 0x1f9c1da88e5106e))) (q (q (w 0x28842388cc101ca 0x2b442468b291d42 0x4a4228864308fe 0x174446f844311de) (w 0x26bc532412994ca 0x4a62e888df0252 0x110e3b487c10ce5 0x4a6094888d11c1)) (q (w 0x32da23fc12d15a1 0xb3427b45d1876a 0x202c22188048c87 0x221a221c69b0db6) (w 0x129446d47678336 0x34a446c8e1106f 0x2e8413640d385b6 0x122c25b868091af))))) (q (q (q (q (w 0x1a02063c0c3018e 0x11d42588d5b019a 0x154c22880c708e6 0x3a642fb8d88819b) (w 0x1f9c066833b04da 0x22dc4758d511d2a 0x3b9c2dc85b30aa6 0x2e142c8887f11b6)) (q (w 0x11cc6608dce84db 0x235c2678ca314b6 0x123223ac45115f2 0x12c63f383b50e1a) (w 0x274a23ac4751119 0x122a25bc6310aae 0x129447045e38bc6 0x1bc40a84410bef))) (q (q (w 0x73413889e90466 0x23542b68c570406 0x123c6a5815d0746 0x11d4472869104da) (w 0x1c342f184b7116e 0x236c2288397073a 0x8ce283888c82bb 0xee20aece9902ba)) (q (w 0x2ca2138cc651a2a 0xe74228815d0e1a 0x236c28585f682bb 0x4b4248415d82ba) (w 0x124625188da872f 0x103425bc9bf1369 0xd1c60f450b8822 0x1f9e08e8c288bc7)))) (q (q (q (w 0x182452489cd1b45 0x1b4432286ce902b 0x235e2878a3690ff 0x2f4246fc3d11235) (w 0xcea30fc61f0a3e 0x20dc476433b8b76 0x19246f648e38252 0x238c4708d771c26)) (q (w 0x49c18348e38c62 0x3d45b048e785b2 0x97607a825c9237 0x17da476c12911d9) (w 0x236c476870d1b1a 0x11445a4888c8e1b 0x8cc74c488d8e1a 0x11447508b8308e2))) (q (q (w 0x22dc2e4815c8467 0x15e42ba82031542 0x239432e868f04da 0x17da0aecb8308ea) (w 0x15e646d8b831be2 0x201c2bc83b111d5 0x57452487c30fd6 0x352c24788d50746)) (q (w 0x11c474c86bd0466 0x23bc38684511d42 0x2e0c23a88e5111a 0x5742288b2882bb) (w 0x3c4521415d8e1a 0x114459488e28467 0x2fd471744758e1a 0xd3453e89cd102a)))))) (q (q (q (q (q (w 0x35ec258885b11ca 0x23846c68b5d01ca 0x57423a88eb106e 0x114444688ef0d1e) (w 0x11ca0aec26d0e1a 0x574476426d830a 0x2b44061837e82bb 0xf7a004c5fd0012)) (q (w 0x316a1efcc8d169a 0x2451044758de6 0x179a004c4511982 0x19a43ec44b1868e) (w 0x1a7c1a386090886 0x2e40d880908af3 0xa843164091816a 0x6cc076808a8bef))) (q (q (w 0xec1fd839e8117 0x38bc5788890873f 0x47c08a87a68e1b 0x18e40fd8dfe8fb3) (w 0x181c6ae4837846a 0x216e15b82b9046a 0x15545e380bf05c1 0xd1c16587650eb6)) (q (w 0xd945f9488d8d36 0x122c247867f0746 0x116c2934365825a 0xb9c17f871488b7) (w 0xa8418542ff85a2 0x162a150c21b1612 0x1164009855317b2 0xb4417e82e68a4f)))) (q (q (q (w 0x19dc2a9832e85fb 0x1622197c45908aa 0x32419782fd0a4e 0x49c1db42fd8aa6) (w 0x16241858417065f 0x1a0419480130b16 0x149e2a982d105fa 0x30c4d582e31021)) (q (w 0xca429382ff01d6 0x154c17e868115a6 0x3ac40842fd85a2 0x86c13181ed05d6) (w 0xbf400c82d10aa6 0x15b42fc85f681d7 0x1a0413182e30dca 0x324150830b060e))) (q (q (w 0xbf400c82d10186 0x3ac2c4858b082e 0x7b417540c38aa6 0x98c19782a08193) (w 0x162420b80c30192 0x6417e80eb0b16 0x6616885530026 0x30e0f7881105d5)) (q (w 0x33e443f83f70ad5 0xecc150862d0bea 0x87c2c5858900c6 0x3ae2a983ff05a2) (w 0x3ac3d38e670fa1 0xb442a980c30032 0x30e061837e81d7 0x16242c381c7043e))))) (q (q (q (q (w 0x71e00c82d10aa6 0x18941ac845d1ba1 0xffc075871f0d76 0x540e382d10aa6) (w 0x3a6466b801681d7 0xc2c194868108a6 0xb442c283b700c6 0x154c3e98c9b04c6)) (q (w 0x71e30d80eb06c6 0xb8e2b78ab306f9 0x1e843228adf148d 0x87c17181ef0fa2) (w 0x154c00c81c70b16 0x2fac2b580eb06c6 0x71c2c5821f05c6 0x3ac1b180190aa6))) (q (q (w 0xdfc0f782e2838f 0x154c2c48587043e 0xbf607583630032 0x7bc17fca2b0f65) (w 0x11b42b7432985c6 0xd6434081ed0192 0xa841858b050dca 0xca410f858b00c6)) (q (w 0xd8c00c82d10aa6 0xbf40e382fd01d6 0xb8c5f58b388193 0x542a980c90032) (w 0x71e1da896481d7 0xdf401f8beb05d5 0x191456f888e8543 0x7bc1e087a70f66)))) (q (q (q (w 0x1714150856f0ad6 0x3ac00c82d10b0e 0xa862a980c9038e 0x3ac00c82d10185) (w 0x3241508553038e 0x7140e58b008033 0x71c0758019001e 0x2512007c5530192)) (q (w 0x115c54440198946 0x441cd81c88187 0x355c4ac40c983de 0x72627386d081d7) (w 0x72e4618a8d12cd 0x2d02150c22912d1 0xb4418782e3823e 0xbf454082fe85fb))) (q (q (w 0x22fa007c00f0b76 0x38c00742fd8946 0x3e417f400f919a 0x399c46140e781ce) (w 0x66c43440f99182 0x3a642b543299042 0x25647338968865f 0xcbc1968c7486c7)) (q (w 0xcb62de85531d32 0xe6e07280f507ad 0xede26784db1b61 0x97a1fbc2d71451) (w 0x5ae2fa8d8902d6 0x19b432d8d431401 0x46477143ff8d1e 0xb9c16a8a2a8233))))))) (q (q (q (q (q (q (w 0x58222ec2ed03de 0x137474641619946 0xe3e26e838e8a4f 0x1472114cee10451) (w 0x48c552451d8a2e 0x11fe288847e8adf 0x1f9a01ec1c50079 0x6c41a441c58a36)) (q (w 0x161637f8c2c8693 0x296a2c3c6ff1dad 0x11646ef458b88ae 0xd3e34d834e8b8b) (w 0xea2285c51f0a15 0x1a245ab43a98d3a 0x159637885648c4b 0x17ca1f0c43b07c1))) (q (q (w 0x1a2469a45f38bb2 0x1a061d78da08c8b 0x12da34ec69f1495 0x176c30a44b78a3e) (w 0x12e165804a8c2b 0x30fa35cc59d0d71 0x16642af46e58d2a 0x1c5634b88148abf)) (q (w 0x392238fc69f1c8d 0x2ca463947b38d3e 0x1f9e34f8a928fa7 0x99a01fc03f0f19) (w 0x16dc15842678b32 0xd465e983508563 0x2ec05982950151 0x162414882208153)))) (q (q (q (w 0x541ac42218ca2 0xa5621c84208523 0xd6641f85a11091 0x1f72210c01105fd) (w 0x10e61bf838116b2 0x1e364af8e67129d 0x24ea40ac4e502f9 0x4843f2487f8946)) (q (w 0xc8c17a488f822e 0xd1c2214325864a 0x235639188da916f 0x344246dc50f1b79) (w 0x3a467048e18a1e 0x7a464e822081d3 0x3624650855303de 0x67c41d41ef8b76))) (q (q (w 0x144444f8b168443 0x52402d8d4c9077 0x4744ed81ad163e 0x238e21f8d9e913f) (w 0x6d458e832b0a96 0x399c078895091d7 0x139437f88eb12c2 0x152c58e83e091d7)) (q (w 0x25421f0c1b509ca 0x23be1328961135e 0x262c4b2c4a3127d 0x258458e89878dfe) (w 0x238a4dcc1b51cce 0x261c2a548e38876 0x6d427289b911c6 0x10ec286854291c7))))) (q (q (q (q (w 0x1bfc477898a930f 0x24721f0c8e307c2 0x4344c586ff11d6 0x238c4a883e112c2) (w 0x17c41d043e189ca 0x1bfc07d8db30b0e 0x2544132898b09ca 0x262c74e89611cce)) (q (w 0x2584733826512a2 0x8bc0df8d9e81f7 0x238e32484e50366 0x343449348eb8dfe) (w 0x1d9a477c67707a2 0x33cc4d789510d0a 0xaec475898b01f6 0xf8441287011312))) (q (q (w 0x249e47186f5131a 0x1a1c4a88b9111c9 0x23ac4c580fb0d0a 0x367c20689da91cb) (w 0x21b40d484bd0a86 0x12f607d84e5124e 0x12f428685071b3d 0x33cc44344bd81f6)) (q (w 0x3ec288886d0336 0x263447288eb1316 0x1c044c482bb0dea 0xf861f0882511c6) (w 0x362c471c4a312a1 0x21b467883f1127e 0x3ec25e83e1124e 0xb1207dc8eb1316)))) (q (q (q (w 0x55a1f0c25504b6 0x342c0944157834e 0x12f628585488253 0xfce2a283f30a91) (w 0x380a0c4c18906cd 0x1f1c3e18769100e 0x244440548e5868e 0x19ac22385e3091a)) (q (w 0x3582223c3470ce2 0x4f42a545b18b62 0x216e3ed885a8ce3 0xadc2bc85e90c9d) (w 0x167c30482030d36 0x193e30486ca8af3 0x2baa475c59f169d 0xad4600491185b2))) (q (q (w 0x246c33f8b10924f 0x197c32e8e6a9237 0x80c34a8bd70d4a 0x3cc0718e208cbb) (w 0x6ac08c49b985a2 0x1a9451e8ddc8233 0x25824dfc3450d2a 0x57443749d3801e)) (q (w 0x576476849111ba 0x309a248c6a718e1 0x1434694486f8b8e 0x39ba476c3af11bb) (w 0x302417849e381da 0xd1c10185a317ae 0x28fa4f4c7f70ed2 0x28a634a83450336)))))) (q (q (q (q (q (w 0x229c18f807d1ad1 0x25f251ac5d7023a 0x1a444e9497d8832 0x2c524e9c969167a) (w 0xffc22145138a26 0x88a1ffc3470406 0x1cfc17a8021017e 0x1dbc3b889b7178a)) (q (w 0x1a6c2d582b70eda 0x1c251bc2cb068e 0x35fc10080230862 0x1ee43ed8231046e) (w 0xdc4298888d0e0e 0x1a2c2d58913146e 0x36dc388872103ae 0x1d7c4b18347056e))) (q (q (w 0x2fc66d40238d36 0x202c3b4871d05ea 0x17743078ccb1732 0x1c84198822300e2) (w 0x1d7c1a382cb1b6e 0x8c410082370d36 0x1c60eb85ab056e 0x845e389eb03b9)) (q (w 0x1c1c3ed80710002 0x16ac489819d111a 0x36dc38881d70d16 0x258c1a382b70596) (w 0x86011869b0ebe 0x183c4e68b991995 0x841b886e10eda 0x36dc01185eb09e2)))) (q (q (q (w 0x244c4b1875f0662 0x861a3869b056e 0x8e2a985bb1935 0xc7a038c70114a5) (w 0x7760a1814500fe 0x2e2111c4a31279 0x302a05cc43b0ff6 0x30e417f423188aa)) (q (w 0x16ee3eb8aee89e3 0x2d746c680e505fd 0x48461c472188a2 0x1fee494815c8faf) (w 0x190a09bc1371235 0xc3c68f4643859e 0x44c17f488d85a2 0x24a63be83aa9237))) (q (q (w 0x27ae17380e305fd 0x1d1a51ec5191145 0xa1c30982050502 0x22943a3428186a6) (w 0xd4c1438613040a 0xd4e7338956850f 0x14646144747821a 0x290e6668ae0914b)) (q (w 0x291e097812705fd 0x1a4e349869112c1 0x292e4b5849712b5 0x293642184971081) (w 0x2572132c26512c1 0x13fc4af4a539d92 0x296e18e8b2089ff 0x29961da8a991871))))) (q (q (q (q (w 0x2fbc74c8a550659 0x1a0444187dd019a 0x16f452d845114ca 0x314c55940cd8aa6) (w 0x3362de8553019a 0x29ca3eeca7311f5 0x33fc37f88fb08be 0x33435088f89107)) (q (w 0x1bfc47d888311ee 0x94c62b40cd99fe 0x5ac50b48838c5a 0x116e22d801a82d7) (w 0x33606685bd15c9 0x12250bce6712b9 0x296e0668a559912 0x12de31183af096d))) (q (q (w 0x23e453ec9af1d85 0x152a52dca6f14b6 0x2fbc2708a89887e 0x1b4a546c1b70656) (w 0x3b0c2f48a9389ca 0x8dc39e87b7107a 0x1e04546881700de 0x23d454787dd03ae)) (q (w 0x296c47b85ab0d4e 0x322445c8905056e 0x20f606688fd14de 0x20f435486ff0fb9) (w 0x23dc73388f914b6 0x1f74635883d94b6 0xcdc0ae4a5b88be 0x26bc41c8bfb151b)))) (q (q (q (w 0x48408b843901ea 0x114441e86af002a 0x10e2547ca5b11ee 0x2a862288c0b01ca) (w 0x2a8469280f515c1 0x2a8622880cd1872 0x296c47b8015151e 0x126447c4a5b907a)) (q (w 0x31ac47a88fb14b6 0x3c45be483d907a 0x2a3e24a88be94b7 0x150a531ca6302b9) (w 0x586288812d02c2 0x210a552c43f1b61 0x20f255fc8411cce 0x12644a24ac59a62))) (q (q (w 0x2b4e5628acf92ea 0x2a82278ca4709e1 0x127c4ab8aa18246 0x2b4c4b38975002a) (w 0x255a569c83d158a 0x2b4c4a24adf893e 0x2bc624f894495a7 0x2a8641e80151541)) (q (w 0x291c27882d91585 0x20f418b8ad2948f 0x2b4e24c895e9587 0x230a580c3171079) (w 0x8da582c8bf0932 0x1cf41b88a9b041a 0xadc2d581d70ede 0x2c262f48c2e841b)))))))) (q (q (q (q (q (q (w 0xc2433f818d0919 0x22fa575c12315d6 0x2a8404a8b15893e 0x2c86580883d1912) (w 0x2d062e2818d11cd 0x13c4515821f149d 0x1eac3a2885a9693 0x2a8c03485370f62)) (q (w 0x5c40d880ed0086 0x181436884bf09da 0x2bcc60b88df03e6 0x13bc35683050dc6) (w 0x123c2be867f08ae 0x634572848d173a 0x2c7c0cb8d250f06 0x1b42021cb411692))) (q (q (w 0x14a457984af0c0a 0xebc35686e311be 0x32041848d8f0cf2 0x32245508043060e) (w 0x5fc5618ac5107a 0x48c59080cd1602 0x6342474043907a 0x2baa0b8c1231b1e)) (q (w 0x218a0b8c1710316 0x2d2458f8171093e 0x48c5508b41012a 0x20f45618b010086) (w 0x2d2422c8a468087 0x399c024809482e3 0x299c2d8418d9272 0x7ce15b873d041a)))) (q (q (q (w 0x34043db83851c75 0x13a433b81f308f2 0xcdc42183cd01e2 0x15cc04a804902f6) (w 0x2c04021818d0f06 0x20f456180cd1912 0x45403c8a2a83e7 0x6c4506814b192e)) (q (w 0x7cc569420d81e2 0x322441e8043031a 0x10c0c6849f019a 0x6360668c89107a) (w 0x32240c680431609 0x7ce24f8938831b 0x2ba404a457d9296 0x6340ae8d210afa))) (q (q (w 0x2b1441e8b010086 0xb8c54f89ea8087 0x1244a6418d85a2 0x1cfc2d842e39cce) (w 0x20841b8806f0ee2 0x211451c81b1069a 0xadc58f8197066e 0x48c572897902e2)) (q (w 0x399c4ae893b1a2e 0x6340ae88c512da 0x2a84024895c82e3 0x20f45618171129a) (w 0x10c56280cd1912 0x572021c83d062e 0x2b640ae40cd94d6 0x10e738804282e3))))) (q (q (q (q (w 0x63626c84eb1215 0x2f0a302c49f12f1 0x13940d98e0f037e 0x364463586ff0f02) (w 0x30d424f89790f57 0x322446947b19292 0x1ec4391815c907b 0x18ca302c9490c0a)) (q (w 0xe02319c2cb03ae 0x1ca2391c67b1662 0x18144ad8ddb0c0a 0x1ca6302895b08da) (w 0x50c4f180730701 0x1ca45108c5c8f63 0x2524302895b12f2 0x31ac37f86708e53))) (q (q (w 0x141c74c8c1907e2 0x1ca445a800915f2 0x19c6302895b08da 0x290242dc2270091) (w 0x19c44b5885b0b7a 0x20f4302895b0e52 0x18144ad87291d3a 0x14dc1a289ec8ce3)) (q (w 0x17f408e84ef10ee 0x214c1d78b290342 0x10c426a84e91836 0x11bc23584bf1292) (w 0x10c302895b0ce2 0x306a394c99d056e 0x25e2267c4cf15f2 0x11ac23784cf0e52)))) (q (q (q (w 0x20f4302895b0ce2 0x11be52a896a88d7 0x11ae302895b08d6 0x154c2de86c90ad9) (w 0x19c430281f708d6 0x133e18d815c88d7 0x214c394c3370251 0x256c338846b09d2)) (q (w 0x2a5c4bc446b8c0a 0x11ae2358c230ce3 0x3d43a48c390f5d 0x11ac2288ae101ca) (w 0x256c237860512b6 0x18140fb846b18ea 0x11be48d814488d7 0x1552302c523114d))) (q (q (w 0x13bc08186df0e32 0x1d261a38489091a 0x29ec08181fb186d 0x48417f47af8aaa) (w 0x216e50b894c907b 0xc17a864305e1 0x183c361464385de 0x2e2c33486b50c22)) (q (w 0xbbc00189f90dbe 0x1dbc3db876d139a 0x10c1a3846a8d87 0x399c0248864916b) (w 0x143c28b88671237 0x1be467f83451866 0x257228bc33d0086 0x33fc5d682e385c6)))))) (q (q (q (q (q (w 0x10c1a28869067a 0x1bc464488b50a2e 0x3b1475b4517916a 0x1b3c44e8dfd09b2) (w 0xbbc0bf8337108a 0x22d637886bb0086 0x13645d186231a5d 0xcdc44e88450a3a)) (q (w 0x1bc445a88690d9e 0xc6c0ae8c250d76 0x16f44f2451d9a2e 0x50a28ec51d116b) (w 0x2adc1e6801f0e46 0x40c43480f109d2 0x29ec44a884509ee 0xcdc19883350aaa))) (q (q (w 0x2e9c4a68ad902ba 0x25c417780031cce 0x17a441b47238086 0x8b411585530ada) (w 0x336c170896d039a 0x26bc4a6868d0efe 0x17bc422804f0e96 0xcc419a855514f6)) (q (w 0x2b640ae82cb066e 0xbbc001872312ba 0x1d143b4869b12e2 0x65c40387db0e3a) (w 0x202c3bb82b706e2 0x1a467b422b8086 0x15542d88cdb0206 0x884410422d8596)))) (q (q (q (w 0x3bc3f1884500e6 0x65c0a48145163e 0x15b618d82b706e2 0x40c4478cc905e9) (w 0x57418d88850ada 0xdc40cb869b045a 0x25b4171822d856e 0x1c7411585bd1276)) (q (w 0x202c3bb87690e8a 0x122115c8c50086 0x225451c42e38b7a 0x57419b80430e46) (w 0x18c54c456d95b2 0xec04783810f62 0xdc40cb817d1a8a 0xfe42b689b70eda))) (q (q (w 0x11e433b867b1a02 0x3c427480e9079a 0x2b640ae8337108a 0xbbc733894d05c6) (w 0x38f2047c043118a 0x158412a83e10826 0x136427581751a5e 0x37744108349010e)) (q (w 0x474447811710d2 0xdc40cb81350276 0x21e4628975056e 0xd42d88ca512d9) (w 0x20840a186c900de 0x278c0768d091276 0x1141d683ca8277 0x24ec04085b7070e))))) (q (q (q (q (w 0x23142b98821085e 0xf2a0bac06912ea 0xe1c21585c50746 0x1cc49d83c10b6e) (w 0x25d4462806902ea 0x19ec0a6417592ba 0x36fc0a6cc39076a 0x1df450d81750286)) (q (w 0x29fc35a86110c1e 0x247c27786dd0dbe 0x26bc4a680870276 0xcdc1988335108a) (w 0x2b6435486af02ba 0x1a6c4b882ef0006 0x11ac047895d0456 0x65c3b287850e0e))) (q (q (w 0xadc4db876d06e2 0x10c4628e7112ea 0x286c665892482eb 0x1ad4308860f1b2e) (w 0x1b7436f865b0cd2 0x1a6c17780031716 0x1b3c1fe86cc85c7 0xebc33b86a71a5e)) (q (w 0x247c247848b163e 0x21c0a543e19852 0x2084422807901da 0x223c4348ddd0332) (w 0xb8c27783e1023a 0x16442de893b12da 0x1db41b8819702ea 0x1d944db87b70fb6)))) (w 0x8ac02189710ec2 0x25d415b808f12ba 0x21e23588c51ce2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1491011),(2,122060220784775),(3,1032478869355378396349382189109),(4,999920077985456290),(6,574473397570472581673432449171),(7,127008962437301),(8,119860593524869),(10,163),(11,119860593524871),(12,131949516423253),(13,119860593524883),(14,702641815212294172),(16,4340750126107317040627146213990441),(17,1085494519158710445),(18,1044961022799651021),(19,100617462005910),(22,126033025614159698469126149),(27,66800826099900788803485832),(30,896314743211597958),(31,990900230655549573),(33,16711999542),(36,125358621130839),(37,886454532439467932373360123908),(38,86441664369572614550798343),(40,886396201694690895436865437737),(50,7342659925882862485639),(56,1085491220154286285),(67,6308458335539782150698650223509566),(69,123708816728197),(71,41376907160071868541590193963385995312),(72,515044718053547153251739172996),(74,136903426236500),(79,1013423726283423879),(82,4503205020737253030085446568378502),(84,515045321926098099812703469702),(87,67103094448298091678449812),(92,4564054720894298257203219592708231),(97,124259512541362),(99,8338914727846705537171),(100,8449626719135353708677),(101,123709354033309),(102,136904768413748),(103,118211795853460),(105,7748474768760792842387),(108,93997782959210404992327709),(110,4132561606655321972782),(115,1080963426908545158),(116,120960574529683),(117,136353804877908),(124,117661972627496),(125,126458937974886),(126,1080989269190156445),(131,2150150839503218125311801078890500),(134,14295179351),(140,828749752543879303),(148,17181909044),(155,7859141737247642034309),(157,27040646275339338627130795286819016388985540182057),(166,628946084066479761724368142471),(167,26125523834744543262775689672621798926481331822614),(169,120960709206173),(171,8191340761509711290518),(173,75566055071188231870718099),(174,1474612),(176,557139516531424126707732455557),(181,1153054011262017748),(182,117112082899092),(184,16712007732),(185,115461677007078480159907902),(189,7181353014),(194,9371954918371362455710),(195,17114800311),(196,1144019320927690903),(198,995412079707136084),(199,549710363109187388973622886534),(200,136349911810101),(202,67103426624814251550957703),(221,1085495068646285488),(222,118211795460244),(223,140752589529248),(224,1153054010859307153),(225,123709488275604),(226,14698602655),(227,8560329705974398378119),(228,137454792909005),(229,732933046702085125956226564104),(231,117661972045908),(236,107598678045244540498288645),(238,74960116241685743033024657),(239,6247705149970195509013553187291140),(240,10773389486384832880644),(247,596759038729724023150413791413),(248,810742502202318980),(249,117654254436437),(250,1026915284316102788),(251,139649050722388),(252,1026919682631049348),(260,262460819745340580137078677510),(261,262474118076930293647676858374),(262,75263491412749013681840241),(270,118211594469511),(272,1441185968370720785),(273,125352446558293),(274,1035923583082487942),(276,16644833367),(277,63641841190190160875785093846286467134),(278,1961826289985422267477585389424147764496788091964288852009),(279,1153045214430617760),(280,1026937822962147460),(281,1013427024684040328),(296,3910970980995202121756),(299,314468205850073573737623715848),(300,17114734821),(302,120960574365829),(303,132506655170724),(304,136354475974743),(305,102266259734690),(306,126458199482470),(307,8783169758512061568340150718996521),(309,1013411083510341780),(310,628941248031078837940175224980),(312,9408875427566655824078),(313,137454054793377),(319,13577312602188096593959),(320,70622499146272975151635090492348579887),(321,1049455825259896980),(323,8620969961438410985317472563249199),(326,980486596373007170792585642030),(327,130870278536229392593764366),(328,140200551833772),(329,628940642055373859503874424974),(330,72846562295392469364818062),(331,1144046262788145329),(335,126457864577158),(336,136354475982968),(343,262463237744567271133242507268),(344,539068416266718458408634578121970246172713),(348,13577312605488242360361),(355,9372026958370261155984),(366,837769598330101906),(369,34897455412975031088795235401356447498789563326512),(376,1396149973036613654),(380,6715317457704702353462),(381,314473646680628390387004538942),(382,92367097602088),(383,131951194325124),(400,1441205210763886623),(402,1396180759630766102),(404,1008893187614048289),(405,9445746393866841620625),(406,41376907172466382389112919395623305348),(407,71335183677961896652873934),(413,1085494519158989007),(415,1117009815576444981),(420,120956816334981),(423,1720444884026351671),(424,34897321296803696484846055595743661010020081106975),(425,131955623329879),(427,860288145685758111),(428,1035913684323213340),(429,1148522919883980959),(432,9445881509553452105887),(433,136353804877944),(434,59487456038678643604649163526769541223),(435,139650796011678),(437,140204444491960),(441,67),(442,262470492295739760873408970758),(443,1026943868463816800),(444,1121520017173348560),(445,224307217989731),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,124804368744580),(452,129661463572743782413180940),(454,1032519372133498307855394349076),(455,121510330744928),(457,107598235323386772274356229),(458,140203706294494),(459,8191322758108935544991),(461,959380530956247174),(463,14228693133),(464,125358017388676),(466,108203214796074095909396553),(468,108203030288100962368938063),(469,12027664488512367419398),(470,12027736550504854511622),(472,115466288296764196480933943),(475,8302030245798761267240),(476,126457663250566),(478,136905372393641),(480,968354193227153521),(482,85771571437601),(486,14295908509),(487,15053020595190753755202),(489,923326993851793540),(491,932334193106534532),(493,108203399286036679835312166),(494,986377388634980484),(495,63477898356985088577031112086896042078),(496,41376947742239163570406612416060375136),(498,7464206540028306724690322772066332),(499,1013431976714698897),(500,3969690555134157295794631275832246199942234148),(503,111230399767436786257231905),(505,1153045214564819104),(506,1080949680596918300),(507,860288146155643045),(511,38387859380283454536474665),(514,13577312602189103489072),(516,13208332683068297371689),(528,8855419053362740609158),(539,111225344864159682556985361),(540,7932829615108083712054),(545,314473646274736963220564008998),(547,64987068286961538367643703),(548,619039238763254721802210107549),(551,76775645027646455489872070),(557,8338856175002692501651),(558,8449437547606146334833),(562,140753663434957),(565,139654688727166),(567,72542338299360237084262532),(570,140203907522765),(571,106389051208812818512216095),(574,124826276857168574034927678),(575,1013428127954034847),(577,136905372737705),(584,631424987086797864001653383302),(598,126035018123768025208995866),(600,11806488217656794357777),(602,76775054655261157344133270),(603,1153061707843297487),(604,1004404982089474194),(605,69520835582720337681768598),(606,77380661308245835431665824),(614,262472305979671133941301526556),(615,16711622708),(619,986405430476644500),(632,72544072541029185182908548),(634,14093884491595690663998),(635,2150098843603716459575852614696964),(639,125358687854692),(645,1153061706769506511),(649,9445881516150522241184),(650,1013428127752904839),(651,136904700592191),(654,1148554809681117280),(659,123709890871380),(661,85768417239093),(664,1441221706256875551),(668,140203907621071),(669,13872496543863466238055),(680,99515802632276),(682,1396185707164639254),(687,31133566403653505653219348),(690,1148554806459539618),(692,8744788123567038808212),(695,100615448461398),(696,567044850418962585529831628948),(699,59487313999912299240833095701996822626),(700,1052319159539291687197358874665),(702,117661972045910),(703,255046176679795871702692831273),(704,8818115676067049373728),(705,3449161),(706,1121522216397873300),(707,136904567431381),(709,123709756727431),(728,89464237222577361335427080),(733,7748766872050815147554488925798470),(736,38387564200851427920633894),(738,14430027923),(744,1040449725718257799),(747,8523409190179820552351),(750,111225344864155832655675433),(752,959367885767114885),(753,1720444884832075831),(754,1693419987324936247),(755,1441205211233591313),(759,93696437024583479422476329),(760,17181548741),(761,4021840609816753848364),(763,1144046262788145343),(766,122060220833990),(769,4685936917164583174191),(770,9408879927314166833284),(778,33854018585804027250196524),(779,16712081637),(780,2150173131189928875084353894891550),(783,140203907539151),(786,107598382910852910686052425),(788,1144046262788341966),(789,140203706294487),(790,1144046262788145326),(791,9445818456958840709280),(793,257522057164172480027539349524),(797,128452537793670347789828144),(801,6287839163020111044943508718927876),(802,107598235323386772274618404),(804,17181712603),(805,107603142224867673034735684),(807,38387564200851425773150249),(810,77380144830929271837294767),(812,13245334269153927553118),(814,314473343821916608937186484265),(819,1720444882952634419),(824,139654151798910),(825,7261870196599025378302320429162534),(832,8560329705974398599375),(841,126458199482487),(846,31133566412668951580811305),(848,100062068400182),(853,67706856489930191304130590),(859,14093884491595489198127),(860,124826276857168573095288894),(865,53337849484125658268399119221005991991),(866,140754603065566),(867,126454307012661),(869,38387453520386983515840553),(875,136904567095465),(876,1008923428612997173),(879,1720444884026638398),(880,4685968442362444513312),(882,11843354688055209811990),(885,140754602811582),(886,77380661420845722727334094),(898,13208364209366677250121),(899,3481897),(900,1026940575633997924),(901,1787965337157812228),(902,38387564200851427920756767),(903,1823994134176776196),(904,3318039),(905,115457101795695841719599151),(906,124826276857169123924820030),(907,1769972931565568044),(908,3137847),(909,1148544913002610895),(910,3547445),(911,257522661737839316826474324009),(912,1080987620057194630),(914,97019248719316160239206408),(915,3514641),(916,17181909021),(917,3383583),(918,3547423),(919,3318049),(920,421971238626495623837783361260723659489286),(921,3252517),(923,995412629463040040),(924,68010194880070014773371013),(927,3449129),(928,314470019275912684102266372134),(930,3547433),(931,131949516423255),(932,64987511328579828742283317),(933,1783483730447679532),(934,132506520920221),(935,1819512527466643500),(936,1842030525603495980),(937,14942340130748496445506),(938,126035018231867610875183154),(940,3416373),(942,954862087519248519),(943,35667481097686021503836201),(945,1445725305213214751),(947,38387859407305048609513489),(948,3547447),(949,14094316844858177667134),(955,3547457),(956,12064648055249806393410),(957,881448370989392170525762625604),(958,3318087),(959,14647097636781151133702),(960,16711950555),(961,131956697014313),(963,16711950505),(964,127243944051482240049889330),(965,8302034753246612160657),(966,125358688600164),(967,16712081640),(968,8486515702030119624841),(969,756685010740740136),(970,1026900988382969956),(972,138003474981012),(973,287236245327382478658266857508),(974,1153051261744619668),(975,950360688592978068),(976,80273342496840),(977,968378385771675814),(979,954843394345042004),(981,9372067509461155037237),(982,3514721),(983,6288121451133903653367543031586869),(984,522459663977790119690865098897),(985,38387195256953955764576297),(987,3416421),(988,3481957),(990,255046176679795866753950859272),(991,279807698175895001061283725344),(992,3449191),(993,3481959),(996,255046176679795867854066466838),(997,32946918338680239438708780),(999,828761847977091205),(1000,963850593599782998),(1001,8486470663285737963668),(1003,127008023134343),(1004,954863736451006548),(1005,3481969),(1006,123159530881078),(1008,124826092412252981700476978),(1009,815231805896556657),(1010,1008886589873487968),(1011,314470925970277392872976605222),(1012,100067639189659),(1015,3449209),(1016,8560329682882506645654),(1020,140753663385813),(1021,138001058529332),(1022,4422080338314117699579800034803847),(1023,74959304481358209885454456),(1024,17181671643),(1032,8560320698774942154901),(1034,1013397887625887884),(1036,1117020816129425449),(1043,17614319690372888063741565640026431525),(1048,828762948898177174),(1049,1035946126090887302),(1053,9445746393866707402911),(1054,1080982118203539588),(1062,140202833797310),(1066,16712081577),(1067,711649014467035166),(1069,123159665344608),(1071,16711983273),(1072,118207634505758),(1079,140204444623077),(1080,13577312604388730732561),(1084,1441221702901375008),(1085,7933059298689079607349),(1086,140751784255693),(1087,123153423269973),(1088,14093884489946423025695),(1089,42207857236282629327687354801838260392),(1090,968375087102427283),(1091,38387859407305048609521695),(1092,125352446599209),(1093,1117012568181407864),(1094,117110270763172),(1095,1008924524165496928),(1096,13208440776058035019846),(1097,4685981958111477760031),(1098,1396163716932083743),(1100,126458266828947),(1101,123709353918621),(1102,17114800333),(1103,8302003220351229903007),(1104,8117526758669507674244),(1105,9445881515601102094555),(1106,140202431144086),(1107,8523395679379462021252),(1108,104465887043743),(1109,572017632325533727),(1110,9445746396066402181280),(1111,287233222680611878381157646344),(1113,4685981958111276490793),(1114,140204444541157),(1115,38387896273771601955577894),(1118,887309742778802308),(1126,12282405012),(1130,136904297742388),(1131,9408920467961378693326),(1132,1116993323036344440),(1133,1148541614803312800),(1134,1013428127551504567),(1135,1144037465621373086),(1136,1148541614467727495),(1137,1035944470648766537),(1138,13245334266954702577686),(1139,968375087236694163),(1140,12282405021),(1141,111225861386506744732450857),(1142,1040455223410811063),(1143,1130529965207118029),(1144,125358621237395),(1145,13134545706772720951337),(1153,945856316234855744563084771390),(1157,981901280825409620),(1158,299617157098853683939135225864),(1159,123705862897680),(1160,1121500773102117011),(1162,1148541615004549255),(1164,1144014372185038888),(1165,1026913084621119518),(1166,140752254050452),(1167,8523395679379461947524),(1168,140752589594772),(1169,1085495068914892964),(1171,31434358890913976117501960),(1172,14942250052158476574726),(1173,11437661434118532382758),(1174,959367887847760019),(1176,1116972980930379896),(1177,16712081591),(1178,959359089606967336),(1185,122106193763037307189239840),(1194,262474118076966323544475885574),(1202,126451958202453),(1209,3984960646211910934569),(1214,15436669071),(1218,116558702215221),(1219,8302025743298712567953),(1223,1657456611449176112),(1224,59847953106111429574983815),(1226,1639370194458222636),(1228,1026942217787015196),(1232,14228070497),(1233,123159665344633),(1234,945851176566060885467527635054),(1235,9224489059319030939701),(1236,13909417040410885677094),(1237,855785096552554646),(1238,1121528813467394229),(1239,14430150813),(1240,14228070487),(1241,108313439240333),(1242,1148536116574019782),(1243,3383607),(1244,7342632904285299687573),(1245,14093884496544566927422),(1246,125358553636981),(1247,36574286156372233718849553),(1248,140204444491996),(1249,1860056471401062422),(1250,11437512784544503603222),(1251,38387564200843728721977375),(1252,140203572076757),(1253,140202162667679),(1254,3383679),(1255,954846142989500446),(1256,140204444582108),(1257,9150616502534497296470),(1258,1067469667436363860),(1259,1013411081899655304),(1260,108203214782563847118823494),(1261,123709488152735),(1262,120960574963893),(1263,17181958364),(1264,140204444549304),(1265,720662262109577349),(1266,17114800360),(1267,824256599484973119),(1268,933473892936837314568285249577),(1271,15827743316089871400992),(1272,14130642861308592652320),(1273,123709488251039),(1274,17181958380),(1275,1720444884563640379),(1276,1720444884831944759),(1277,1062970470016843938),(1278,17114603740),(1279,2629943),(1280,1396185707164614694),(1281,828750302903599237),(1282,833251701023899676),(1283,81919253839900),(1284,1044961022799618212),(1285,11363739315200122454036),(1286,1121496923267842196),(1287,3137905),(1288,120960709206197),(1289,72543961851558091883258004),(1290,1116974629257904180),(1292,1143996227424780340),(1293,262470492037476332793191841836),(1294,6789226075724801294471),(1295,101167217746067),(1296,120960709206164),(1297,616566985794377865346520776836),(1298,117112082505876),(1299,756693250768879644),(1300,36574286196931569339588625),(1302,140753663393997),(1303,140753663271069),(1304,117110337872050),(1305,210560637861920),(1306,337598494008041116387044492097518935728285),(1307,53337849476696506949199280185945792553),(1308,88517128732700),(1309,17181671533),(1310,9445881515601102069975),(1311,299617157098894247123516391441),(1312,16712007905),(1313,7933059319582954782854),(1314,10469572661),(1316,3383655),(1317,1144031967324389497),(1318,963886878959804444),(1319,950360688727212182),(1320,13577312605488242302993),(1321,123159664599136),(1323,17114603733),(1324,1008908029410410536),(1325,1013427026496077981),(1326,954855486489436200),(1327,83021986971678),(1328,17114603739),(1329,101167351889972),(1330,574474002033395903085571014791),(1332,10921224649951651635208),(1334,1121512867863625780),(1335,136901613240372),(1336,1121512867863625782),(1337,116560447152182),(1338,116559507628072),(1339,14227873879),(1340,11437512784544503603238),(1341,1396185707164639270),(1342,968391030087270453),(1344,125906363785349),(1345,963869836059918422),(1346,89464680070535919931039782),(1347,9445881505702208757918),(1348,9445746396615486472337),(1349,17181909161),(1350,1474589),(1351,92364815900712),(1352,101167352160420),(1353,140753327890589),(1354,1157562008733728868),(1355,139654150996065),(1356,70126220951332925597876375),(1357,10920981453922841731110),(1358,75566719190007527771447444),(1361,79172421296209),(1362,68010121075104611535298600),(1363,2576106208444534829790038247866390),(1364,1121500773102297238),(1365,1044961022799356068),(1366,136904567087273),(1367,140754603065534),(1368,93696104915636158239940630),(1369,8560320698775009263749),(1370,9445813950609964499056),(1371,8117526747124434444435),(1372,1031445275242299525),(1373,1126024165952250003),(1374,594278926303732229409510375560),(1375,117661972529180),(1376,131951865233461),(1379,828749752678097032),(1380,101165137297441),(1381,11437512780696078565407),(1382,1720444884831887391),(1383,131956428636247),(1384,122060220833942),(1386,936835043887792261),(1387,113260906021007),(1388,16712007861),(1389,2287643989510319243286),(1390,17181909175),(1391,1080980466318450761),(1392,118211795779732),(1393,8302025743298712887456),(1394,16712007863),(1395,314470926191642825358326612016),(1396,15033098325),(1398,139650191056927),(1399,14093884496544566927454),(1400,131948912320597),(1401,139650795937950),(1402,1044962122512515238),(1403,1121523316177813670),(1404,1040455223410835663),(1405,123709756727494),(1406,118210789040275),(1407,117661972742198),(1409,896317493198864519),(1411,963850594338021462),(1412,17114800237),(1413,959367886438375574),(1414,15200626083974682902576),(1415,101166278246535),(1416,828761849185173637),(1417,77380476291299412604788777),(1418,92365486989352),(1419,9445746393866908729503),(1420,9445818456958974943392),(1421,9445818456958303469725),(1422,9445746396066401747101),(1423,101165808402565),(1425,101167217803421),(1426,139650191532151),(1427,107601666485341776270606372),(1428,118211594543254),(1429,126451958226985),(1430,140754267545829),(1431,8855473099851636269140),(1433,117112082825397),(1434,124806919266468),(1435,1022418282630906004),(1436,118211795779765),(1437,131956697145449),(1438,136353804632183),(1439,1085494519158849702),(1441,8449437547608159715461),(1442,828762948898250902),(1443,108203214782563847118823462),(1445,963870386419851397),(1448,131951059410985),(1449,77075810226509984157679766),(1453,314470925933343368481358725158),(1454,123709354033300),(1455,7748766872050815134043690043424806),(1457,1121496923267915924),(1458,131949516365865),(1459,1130533264211607716),(1460,9150611998933997396054),(1461,14093884496545103724606),(1462,981902380739707084),(1463,1144039658134380649),(1464,125352446664809),(1465,1026920778719633462),(1466,1026937271394050132),(1467,8855464092651978825812),(1468,9445818456959444811983),(1469,7010555477762455486575),(1470,8301994201055870820500),(1471,14362288225),(1472,100066161918015),(1475,140753327792285),(1477,1720444882952609847),(1478,6493974569610130817105),(1479,101167217918085),(1480,1013428127954018461),(1481,8781690632659889864870),(1482,93997782959226897801060393),(1483,131947905556497),(1484,14093884494344469831742),(1485,111225344864159682825822285),(1486,138003139313814),(1487,7261652348470038079608838326902822),(1489,140204444598494),(1490,968373436358566035),(1492,120956950651027),(1493,1117018059497611305),(1495,1080994217999442092),(1496,1035947775090065607),(1497,1616862088905768998),(1498,137454793007261),(1499,117111747141780),(1500,140754603163853),(1501,990909030104211589),(1502,9150589481488032718968),(1503,74961333861926786544353400),(1509,968387732626989206),(1510,14093884496544902029359),(1511,122060220457095),(1513,13134604256868827963428),(1514,140203907596478),(1517,122060220211335),(1518,11437841578103627202598),(1519,122060220711091),(1520,963863238788849750),(1521,136347495702613),(1523,1720444884764835899),(1524,1860056470931300383),(1525,108312969494662),(1526,121502477910044),(1528,1035946126090223644),(1529,7932955736241568268447),(1530,118207567093831),(1531,14093884494345342009403),(1532,116554742816852),(1534,17114734812),(1535,981902380337037398),(1536,31434358922440823179313160),(1537,38387564232372773464571935),(1538,266401423530833523479219857332663364526229284976967724),(1539,31133566412661804285370376),(1541,1026937827122905220),(1542,1157562007659872340),(1543,140753663467707),(1544,1116979029250982008),(1545,9445858998149767872674),(1546,1121528813736173752),(1548,1026940575633998021),(1549,8412697199442405212308),(1550,139646433157205),(1552,124826276879681621751947302),(1555,140204444623080),(1556,122060489285782),(1557,1013431424407486492),(1559,17114800364),(1560,1153054010859290769),(1561,140204444467390),(1562,139652339056725),(1564,1040449725516660871),(1565,108202698242201285109932073),(1566,1080983771162443888),(1568,70126220951332925597876358),(1569,15436906723),(1570,136903493329044),(1571,31132127499066211769253910),(1572,31131869213120133549252630),(1573,2292174757518618429041629762961436),(1574,1013431422796677148),(1575,628941248031114869486241693846),(1576,9445881515601102094542),(1579,71335183677961894102401192),(1580,8117490718327281189009),(1583,2150145887743171664255145149112326),(1584,130307430326404),(1585,1396172513025081391),(1586,140202431144134),(1587,131407076188294),(1588,14966907031),(1589,16711950520),(1590,123709353918612),(1591,1153058959735431388),(1595,828762948696703111),(1596,122060220809399),(1597,122113314174696520581120029),(1598,828750302903672965),(1599,16712081592),(1600,968382783885336742),(1601,126458804101254),(1602,8486470663288355209350),(1603,1035946125889290374),(1604,16711999657),(1605,101165741252743),(1606,14093884491596093440062),(1607,14093884491596093464607),(1608,1121512867796861012),(1609,828762947891413139),(1610,119988322814690197361541124),(1611,101165808386183),(1612,631424986090556572836222460054),(1616,1085497268072390820),(1617,123709756727446),(1619,118211795796118),(1620,136905372770488),(1621,1121527164602982497),(1622,8265136760400524206236),(1623,14130714927699797540944),(1624,120960709206212),(1625,132506453811413),(1627,968391031162069127),(1628,107598678099293235598630948),(1629,126450683093077),(1630,1126026915805282482),(1631,132507057561732),(1632,120960574963845),(1633,118209647952019),(1634,126458065109089),(1637,279807395833728110513388732462),(1639,1144051209650290742),(1640,10920940906132227260433),(1641,120960574595205),(1642,125351037247573),(1645,11363649242107862130708),(1646,136905372770524),(1647,136901345820820),(1649,86871083065377),(1650,1396180210076278806),(1651,123709756727450),(1652,981889732597473426),(1653,140202162692255),(1654,120410818699412),(1655,125358553464929),(1657,131956831363177),(1658,123709488226439),(1661,136905372737720),(1662,132506520920284),(1663,140754200355045),(1664,137454792908957),(1666,137454323204301),(1667,136901345820805),(1668,990879889489051781),(1669,17181909173),(1670,138003609215111),(1671,1031448024021835924),(1672,122060220809351),(1673,4503234731599910820776388678795406),(1674,122060489285767),(1675,17114800312),(1676,2576145827361938038853907807453232),(1677,136905372795064),(1678,139646433435745),(1679,959367887847833764),(1681,111225344864159682557190192),(1682,108314244595845),(1683,968375087236456583),(1684,122060220711095),(1685,131957436235919),(1686,14093884489946423287870),(1687,1008926177124515936),(1688,16711950519),(1689,1148541614467629239),(1691,122060220588179),(1692,9187564039927511089359),(1693,10920981455021548027940),(1694,93091568209845349559640084),(1695,123709488275637),(1696,139653412757623),(1697,1400686012485501032),(1699,100617462079638),(1700,999917325514866823),(1701,122060220833975),(1703,125906363785385),(1705,69219231389185426411004063),(1706,1067476821644779680),(1707,14363033721),(1708,88521356574736),(1711,11363865452273706901540),(1713,117110337872032),(1714,968375087236792486),(1715,101165808377992),(1717,11437445230550093045801),(1718,108202919607636518030991401),(1719,120410952949910),(1720,89767428043307229095829545),(1721,38387195256937462955900969),(1722,959367886438203525),(1724,963883583311110295),(1726,38387859407305048609513501),(1727,13577312604388730732585),(1728,8781690634858375987335),(1729,968375087236645000),(1730,1157525167309324342),(1731,14295687349),(1732,1085497268072390852),(1733,123709488275652),(1734,123709488275589),(1735,8191322743814277611670),(1736,139648446742581),(1737,92368641335345),(1738,111225861386504545709457449),(1739,13134604255219359170605),(1740,34156213124698790477242400),(1741,224857241853998),(1742,107598198429891477224464425),(1743,1035947774888738918),(1746,1693419988264484965),(1747,122060220711071),(1748,314473344338429959794820833318),(1749,552159645380695914853813379110),(1750,126457663250599),(1751,131406069620886),(1752,981897982156013608),(1753,140752254050500),(1754,117110337872029),(1755,222108462784558),(1756,107598678058758090038738980),(1757,88512699531280),(1759,1008892638194090080),(1760,139646433239125),(1761,981897982155915292),(1762,17114603677),(1763,1144031413340717084),(1764,123705862881296),(1765,9371648620262064889941),(1766,107603142445550652047007842),(1769,6789194548878142374023),(1770,1144031417434357813),(1771,574474002033391397286920388742),(1772,111225861386506744799559727),(1774,1441185968370737169),(1776,17114800348),(1777,136345281011784),(1779,1116980128896811128),(1780,8892375605650314879142),(1781,9150598490336890331256),(1783,1116985626119446648),(1786,136347495620693),(1787,16643711061),(1788,828761848916811924),(1789,3023169),(1792,15200626083974682845201),(1794,1072180900298019008480486547478),(1795,72241841050081336164081814),(1797,124826276857169123925016614),(1799,9445746396616157946041),(1800,140203236532431),(1802,13577375657532561621039),(1804,1080987616432488476),(1806,5172633491494854327299237135769750),(1808,60150848751903525773131908),(1809,8523220018653901873302),(1810,9445818456959310471328),(1812,13245334264205454065726),(1813,1441214009675595793),(1814,1117016417478754424),(1815,14093884491596093440031),(1816,76775645027646455489609894),(1818,1121522757898338358),(1820,125354795368501),(1824,119860593524808),(1825,1153054010523369634),(1829,1121496923267915912),(1830,32038969428721473016610820),(1831,1153058958929928349),(1833,1153045214430625949),(1835,574473397570472581673432449156),(1836,140752858087597),(1837,122113314206249756928679968),(1838,4807223265279966923562076994928678),(1839,8781695141208057848015),(1840,131956831232041),(1841,68010121075103512023670824),(1842,14093884491596093382687),(1843,712789),(1847,720658413684662405),(1848,16712081639),(1851,126459139006569),(1852,1396198906136027189),(1853,8560329705973995921606),(1855,77379665184063655488258148),(1857,14295474323),(1859,8560320698775479427205),(1861,141303418437728),(1864,1117014217918627960),(1865,121510330744860),(1867,123709889871900),(1868,1031444175731146949),(1869,1026944424394506444),(1870,136904298897556),(1871,1031441426817859781),(1873,7674732831760427630725),(1874,131952670801969),(1876,69823804943402543954854023),(1877,1008923424519667808),(1879,123155772080181),(1880,72846082648514208632062006),(1882,132506252386464),(1886,77379554472070714216841269),(1887,120960977641668),(1888,1080981018557595760),(1889,100066027552821),(1890,105015575683230),(1894,132506252386449),(1895,139646433435735),(1898,1130528865896800460),(1901,1153046864033652945),(1902,136905372770529),(1903,131956831748201),(1904,15033376855),(1906,544757999374687866886466633860),(1908,132506990682325),(1909,132506520920277),(1910,100063679012918),(1911,92367097618472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2750126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbd40ae82c91a0d 0x40c44781758aaa 0x80462f43fd8d36 0xcd4542875f19b6) (w 0xbbc00182cb0662 0x341c0ae4413856e 0x1dc43ac873f0826 0x19fc4a683710ede)) (q (w 0x247c2458ad1032e 0xadc021897107c2 0x30121f0c5bd12da 0x1c7411645619b2e) (w 0x15843dd87770e8a 0x1ad4308860f1996 0x1b7436f865b0cd2 0x25b41f084ef1716))) (q (q (w 0xc2c885bd1276 0xff434d897105de 0x53448f422d8086 0x65c0a1813b1b7e) (w 0x1dbc11b837100d2 0x336c3ad87590e0e 0x25d415b85ab03ae 0x57416586a91ce2)) (q (w 0x247a09dc04315b2 0x13bc2ff8c290022 0x181c12986df18ae 0x2bdc2c48e31075e) (w 0x1dfc09d896d0aa6 0x7ec10089af129a 0x29ec2f788450e96 0x57419b8331066a)))) (q (q (q (w 0x21c1fe822d15b2 0xc115808f12ba 0x11ac34d897105de 0x39c44ba82b70086) (w 0x54644851d118a 0x138436740878a2e 0x122c1d786770022 0x2b02047c91f091e)) (q (w 0x23c09c854509ca 0xcdc70c81be811f 0x5361178ab48277 0x399c4b3850d011d) (w 0x134426e8c3d12ae 0x2b02047c13b029a 0x2102047c08f0366 0x20d20a6c3370826))) (q (q (w 0x263c71c814d066e 0x1dcc3ac873f0fb6 0x3a741b8876f0ee2 0x6dc0d9813d1b26) (w 0x3b6c2a5414d832e 0x6fc6d8422b89ba 0x1e0450284e5045e 0x8b637f86a3066e)) (q (w 0x1d1438e84131cfd 0x1af42ed89f91016 0x108c3678ae70d66 0x8bc2a2854b09de) (w 0x28da1f0c2b70d36 0x31343668ddd0bd2 0xcac4ed8677101a 0x370c55f83af15f2))))) (q (q (q (q (w 0x139471c83371096 0xc1f084d109c2 0x3a5c40043e185de 0xf841fec3371d7a) (w 0x23c0a6822b045a 0x39c4635846b0d36 0x4a4520859119fe 0x2db2047c0430dfe)) (q (w 0x4400b801b0782 0x277c0a6c4e109ba 0x8b65308e110dfe 0x2984116813b1879) (w 0x39c4094808f1c22 0x20f448f408f8dfe 0x145c00a808e8277 0xdf2043c0871912))) (q (q (w 0x32c466080e50fae 0x572047c4511442 0x45c48f422d9486 0x4745e5413b8276) (w 0x218c24f886487c3 0x145e0088e568827 0x1a0474c80c706f9 0x32c45108e8714ca)) (q (w 0x322402182ef08a2 0x135a063c5bd0aa6 0x126404344d788a6 0x322c3e7846e8a3b) (w 0x325c1e0446f8356 0xc6c44280ef0f9e 0x15b657889568ac3 0x1242353c49f010d)))) (q (q (q (w 0x124663285191a2a 0x124425b889d0e11 0x2a5468b89e50d76 0x253a36ec8b50daa) (w 0x257c391ce670092 0x322436e88b50f0b 0x2bdc703886a8dbb 0xbcc17a81fb0206)) (q (w 0x1da44e686db0cda 0x36643ef87d5032e 0x1a6c17785b71a46 0xadc4558417068e) (w 0x10c36e846b010e 0x229c49c48378c0e 0x2c0cb86e109e6 0x16f454c8c411c0e))) (q (q (w 0x20dc49e88630aa6 0x5417782b71156 0x11ac02183471912 0x106c30380870dba) (w 0x123c4614837882e 0x154c2de8a990932 0xbbc41b88c7117e 0x106c04380431912)) (q (w 0x9d4555441b882e 0xa9c5a880b50122 0x13cc1f089668123 0x21cc70381970dc2) (w 0x16400580911156 0x16f457b8a991882 0x106c467897f0aa6 0x186c20f84170822)))))) (q (q (q (q (q (w 0xd1c64482ef0c0e 0x21c36e846b0086 0x11444a7409187a2 0x270c0818b29093e) (w 0x21ac27c85310eda 0x1c8c4af83af07c2 0x24f4738897f056e 0x32240488cab118e)) (q (w 0x21c36e846b0086 0x9d6353893c8123 0x9d44a784e7011d 0x3224384872312be) (w 0xcba13ac091002a 0x154c00a80c70d92 0x220a063ccff0b7a 0x242c2ff832f9ce2))) (q (q (w 0x1b746448ad9018e 0x32ac2de85530122 0x21a063c08704ea 0x2b6419641cf839e) (w 0x375c0058017039e 0x322402182ef018e 0x9d42de85530122 0x154c56c832e818f)) (q (w 0x32242ff81cf8b7a 0x145c0438cab0dba 0x16f4063845f15b2 0x322404882750aa6) (w 0x23c24f894e8123 0x40c61484af127a 0x13e4298876d1386 0x10c00a81c510d6)))) (q (q (q (w 0x24404386dd08d6 0x231c738897f056e 0x31e64487851912 0x114c12d82dd1979) (w 0x39c435e8e570c5a 0xf541ec804305de 0x1b7456c85bd0aa6 0x2c00980871956)) (q (w 0x31c2a985bd1bae 0xbbc644809107b2 0x3416e42758086 0x18b4364825b011e) (w 0x5473881cf0186 0x2441ea83d90dba 0xbbc0438cab0aa6 0x16f456c8c890086))) (q (q (w 0x36063827519fe 0x17a400884eb13a1 0x1bc42ad8491096e 0x198c4f28d170d76) (w 0xb2c2aa82f508d6 0x2460218ce5001a 0x31e23584f90d85 0xf0404881290de2)) (q (w 0x40c090811719ca 0x10c1a2800d010e 0x1dbc3db876d136e 0x19fc61c80808123) (w 0x51c17381b10066 0x73e18d8b23028a 0x9d6452889d002d 0x9d41e0889d0035))))) (q (q (q (q (w 0x1b0c23588a50a3e 0x10c00a813b09de 0xb76006868b1ce2 0x229444e84b70021) (w 0xb74063832d8de2 0x2440e7815d0d16 0x21c1a2819d06e2 0x104c00680431912)) (q (w 0xadc53a4091810e 0x24664480870122 0x31e45f838b1181 0x35fc2ac83c7046d) (w 0x11aa16ec2b70862 0xcbe04384f91bc2 0x13ac37884b71c81 0x13e4197846b09b2))) (q (q (w 0x34f40ae432f810e 0x119c55181b10ac2 0x5721e3c6890a6e 0xf1a209c1b10ac2) (w 0xb7449b832f08c6 0x1d6439f87db0f5a 0x1dbc3b887730eea 0x21c1a2819d06e2)) (q (w 0x3406382b70086 0xe2c43140c79912 0x3404880c710ca 0x1e0c2d488be8123) (w 0x342ab8c890122 0x1a9c4ab40919ce2 0x39c404880c7928a 0x31e73880c68123)))) (q (q (q (w 0x13d42f78b991435 0x30bc235869b068e 0x2f4c6bf85e90bd6 0x1edc4db89cd0fbe) (w 0x1cec3a283350662 0xadc0eb85b10e7a 0x1a2c02182ef0006 0x342d480870862)) (q (w 0xb76644808714ba 0x2804235832d0c09 0x336c06b80df09ee 0x1cf439d8759136e) (w 0x75c11b83350662 0x22fc49b8783056e 0xb2c06382dd1282 0x73c0a1815d00d2))) (q (q (w 0xc048811d034e 0x10c644801505de 0x246738800d0aae 0x35fc06bc3331995) (w 0x1dcc4e687db1732 0xdc4308860f0eda 0x127c42081a11b32 0x1bc4235869b068e)) (q (w 0x10c17780030252 0x342d480870862 0x127c42040df856e 0x21c06f8337039f) (w 0x322452e8091018e 0x1e455140df810e 0x30e427787e30a6e 0xb9c33f82d50916))))))) (q (q (q (q (q (q (w 0x1eb417a8103028e 0xdc43b68775136e 0x1bc4235869b068e 0xcdc0ae81290636) (w 0x322445f82b70086 0x20fc26481a1018e 0x37c49b80870122 0xb2c66f815c8123)) (q (w 0x24602180910592 0xdc429881a1105d 0xa9c05a8ea4818f 0xd1c4e1876d018e) (w 0x40c277840f083a 0xf8459485fd08d6 0x306401a83af0e36 0xf34605803b09aa))) (q (q (w 0x1144570808f019e 0x322400a80870122 0x39c400685570086 0x11443eb8ec0811f) (w 0x39c4043894515be 0x10b44134091811e 0x196c33486410aba 0x2e644fc8b8b1996)) (q (w 0x183c4e687b70fb6 0x1dbc3b985db0c22 0xc1b886e10eda 0xd1c34d82b705de) (w 0x33e0e7883e818f 0x1e0c04380c70342 0x244738800d0aae 0xcdc06740df8086)))) (q (q (q (w 0x13bc09d80f302ba 0x21c047801501be 0x19a41f440df9ce2 0x1ee45cc84f513f2) (w 0x13bc3ab875b139a 0x75c198875f19b6 0x57409d82cb0d16 0xd1c06f80ef01da)) (q (w 0x5417780030d36 0x21c04780d50086 0x39c400685570f06 0x9d41e040df8122) (w 0x345c09a80e101da 0xcdc06786f1096e 0x37c23586f10252 0x29d40438091011e))) (q (q (w 0xbfa048c0871912 0x114407a80e50fae 0x23e738808f0122 0x3c407b8a8d1085) (w 0x252a048c5570092 0x13cc2be40cf893e 0x4a4378846b018e 0x1e0c02181a1066e)) (q (w 0x155c644808f01f2 0x37e0438e71001a 0x11ac277834705c5 0x63455e89d10526) (w 0x17a404b89910766 0x1bc0d38641103a 0x24dc48d89cf0862 0x1a42be8e67112a))))) (q (q (q (q (w 0x2a6c11b8bd303f6 0x273438387b90fb6 0x336c3ab875b136e 0xbfc165868b03ae) (w 0x3bc07080ed02ba 0xbbc15b80df157e 0x3e43c180d50a5a 0x23c02180870122)) (q (w 0x39c400685571912 0x25c1a98966812f 0x39c40068c890122 0x147449b4091811e) (w 0x23c043857d1cce 0xcdc2748842812f 0x57206fc129123a 0x1bc42358021188a))) (q (q (w 0x124461896701be 0x39c40478091012e 0x155c0218c89010e 0xa8c05b400d801a) (w 0x15a2010c2970c5a 0x1e7a021c67f08da 0x21e5dd80ff19a6 0x23e00d80170841)) (q (w 0x23a048c1b51511 0x6d40488b1d0656 0x20a204bc4e50123 0x12bc04740df972e) (w 0x1aec378889d0d9e 0x1364275808e831b 0x1354273808e839f 0x82c13e8e3084eb)))) (q (q (q (w 0x116a149c57303f6 0x137c074429785b6 0x17b40ed879a81d3 0x80c69d41db8566) (w 0x202c3b4817485b7 0x246442c87931102 0x48c08e81171172 0x233c46286970c12)) (q (w 0x1bc437e86ff11a6 0x18c081800d1192 0x20d45128a7482eb 0x10346d842dd866e) (w 0x121c324854907e6 0xc6e0ba86ad0272 0x4d418d82dd1189 0x5d435684850252))) (q (q (w 0x5d66608792826b 0xb761db8e9908e1 0xc6e00685091145 0x32c2196cd6302b9) (w 0xd4e13a832f9d32 0x147c4da84170d89 0xede25288be8767 0x32621e0cb8f02b9)) (q (w 0xd9442c43c78a4a 0x1fdc70287ea87d3 0x5721f9c69b068e 0xbf4468440d9722) (w 0x108637c8d0a8837 0x3892216c4a311a1 0x116e58c8db109c2 0x1c2233c50d1a71)))))) (q (q (q (q (q (w 0x3a646c44071887a 0xb9c0ae446b8bea 0x3be077815c85cf 0x39ba236caa902b9) (w 0x146413844858356 0x1bdc685427187b2 0x14846d8448782ba 0xb5616a815c8923)) (q (w 0x18fa26cc31718ed 0xc7a26fc611179a 0x974669814b05d6 0x19fc07a822709ba) (w 0x46c52f80f516ba 0x13f443381ad0d46 0xd4636425d89f6 0x1b42275c0f50286))) (q (q (w 0x19dc3d889b304f2 0x2ea41e6889b02fa 0x9e626e81ad01e2 0xf5c5ae80d1015d) (w 0x13742a1809f0736 0x3dc54640af835a 0xe6e1f88c6d01a3 0x2ffc12e84eb015d)) (q (w 0x225c25388430736 0x6b427784dd0a86 0x2be27d84fd10ce 0x225c057825d04f1) (w 0x2be27d84fd10ce 0x5720f1c1e302b9 0xba40ae425d85ca 0xb964d5815c84f3)))) (q (q (q (w 0x572174c31102b9 0xbac0ae40f781ee 0xbb6176815c85d7 0x572080c2df0201) (w 0x3cc0ae40e381c6 0x3fe07f815c81e7 0x572188c31902b9 0xc340ae41e783ce)) (q (w 0xc3e187815c861b 0x572168c2d102b9 0x7a40ae42d385a6 0x7b60f6815c83d3) (w 0x7c218cc2df063d 0xb7c0fc41f185be 0xc7e4ee815c83f3 0x1fa21cdca9102b9))) (q (q (w 0x2ccc0ae44eb85be 0x13ee59c815c89ef 0x57228bcb5302b9 0x2c440ae451d968a) (w 0x14c65a1815c8a4b 0x5722a4cb3502b9 0x2e940ae4559966e 0x1576450815c8ab7)) (q (w 0x5722b0c8f102b9 0x34fc0ae45699986 0x15462a8815c8afb 0x5722decd1f02b9) (w 0x22140ae46059422 0x1a9e3e7815c8cc7 0x1d72361c92d02b9 0x351c0ae46c585be))))) (q (q (q (q (w 0x1c26540815c8dbb 0x57239ec8e902b9 0x2a1c0ae4027804e 0x1d7650f815c8eb7) (w 0x5723afcd4f02b9 0x36d40ae47759646 0x1e16466815c8f07 0x5723c9cdf902b9)) (q (w 0x22a40ae45658aca 0x1ee616f8a228f37 0x5723e7c9ad02b9 0x28c40ae40fd81fa) (w 0x1fa66c3815c8fc7 0x572064c0c902b9 0x11740ae40e781ce 0x3e007815c88bb))) (q (q (w 0x5720f7c1ef02b9 0x1e7c0ae48279062 0x20c64dc815c8f3f 0x57241bc88d02b9) (w 0x2a0c0ae483d93a6 0x220616f8a349097 0x5720eec2df03b9 0x8c0ae4137826e)) (q (w 0xb7e237815c8047 0x572021c04302b9 0x10840ae4087810e 0x2564006895082bb) (w 0x11be51088c08843 0x892441c6c5192d 0x5241838b0f047e 0x4347338864910b)))) (q (q (q (w 0x225615b8c46911b 0x22862108e6712c1 0x8a20afc4b302bd 0x19841ed44b396fa) (w 0xb9618782e487b7 0xadc1b88337067a 0x228e07a8ab88cc3 0x30ea452c0150871)) (q (w 0xd0c08348a98756 0x15fc3e4804700da 0x11e16582030f7a 0x36415a8dc91d79) (w 0x41e1018a7b1ae6 0x256c4e885390a4d 0x25cc2f48649020e 0x23043808edd129e))) (q (q (w 0x256409489590906 0xc4417641078e02 0x1464374434381e6 0x32fc6c544838d82) (w 0x163a293cee91b1a 0x1444440457f8bee 0x4e413c45f7801a 0x4a2360cbdf091e)) (q (w 0x6dc35347bd8e06 0x12f628784bc8f93 0x5140a480e1160d 0x86410d8c869103) (w 0xbda10dc67f0602 0x152a180c2010212 0xf4a455cb191c5a 0x94245ac0ed01c2)))))))) (q (q (q (q (q (q (q (w 0x1a6c3b48555064a 0x193e1a3864e919b 0x25aa474cb7f12d1 0xb2413c48f19b8a) (w 0x242e53d8a01099e 0x210a48dc3371085 0x25cc2f483371526 0x24b669888f8924b)) (q (w 0x258446186ff124a 0x25a43c3895f001a 0x1b2c3048966924b 0x1ab400689610e06) (w 0x257c1a387871186 0x24b4267836b12d6 0xf6a365c969124a 0x110c492c66d1766))) (q (q (w 0x25ac304892d868e 0x30541b589671cc2 0x258456e88f90406 0x1f0c1ed436b801a) (w 0x29ec30487650886 0x139448d4443868e 0x167c221896b1382 0x230c1018edd12ce)) (q (w 0xdac267800d12c2 0xdae4618add11f2 0xdaa45bc203116d 0x217c4b486cb0dfe) (w 0x25721b5c9690d96 0x219a0f9c36b03e6 0x3d43e846cb868a 0x6ac6458d670296)))) (q (q (q (w 0x68c3df485f80fe 0x40c440498f8576 0xcd442188cd0362 0x219c64783371016) (w 0x8144c7881f10be 0xdac4ae89630886 0x345c4b58609068e 0x21544b3859d063a)) (q (w 0x23364b4800d12c2 0x104422983d10ff9 0x7a41528c0b0c52 0x2d2c6e9820f0132) (w 0x94c42f82bd0262 0x3dc3618be1028e 0x297c0f383428263 0x62409881b902fe))) (q (q (w 0x1e4c5f0814b028e 0x23343c180f70d86 0x2154177836b001a 0xc740f98d171296) (w 0x246a098c93912d2 0x219c08d8a4f079a 0x27345a38c8f03f6 0x257452887d51492)) (q (w 0x182434b89390b2e 0x259c006896112d6 0xc7468b8aad12be 0x4c447c8969077a) (w 0x83448d418986d6 0xef44b38189103e 0x25a418e813111f2 0x24e41b5895d019e))))) (q (q (q (q (w 0x212c2b78a1c819f 0x33c53182d101e6 0x25a418e813111f2 0x12c4610876c819f) (w 0x80c34b836b12ba 0x344b080cf1186 0x1bf4094413192d2 0x22cc19b89670313)) (q (w 0x4c440f81b11086 0x25a4006896106aa 0x257427c80cf1186 0x24cc47c413186d6) (w 0x300a098c9690262 0x182406788c309f2 0x25744b4800d12c2 0x4c44b381f386d6))) (q (q (w 0xb341464131832e 0xbcc16d8d7f03c2 0x1cfc3ed87351ad6 0x1dcc385870f136e) (w 0x1834305876d0ee2 0xdc4036806b020a 0xd146008adb0f7e 0xadc2cf869f0406)) (q (w 0x2b7447c406b8862 0x25ac378891300d6 0x25744b4800d12c2 0x259c06788c306d6) (w 0x1ae09881971272 0x171c0f0cb1312bd 0x4a456e8c2711f2 0x33c461800d12c2)))) (q (q (q (w 0x1ac4b486f10d76 0x133a035c13112d6 0x69c4218969066e 0x173a098c06b10ce) (w 0x4c4006817118fe 0x210c19b80cf12d2 0x83e0358867034e 0x1ac43381a71235)) (q (w 0x23e42b2896a851b 0x72c15c82030c12 0x1dc43b9873f0fb6 0x230c0068961112e) (w 0xe6c47c42a592ce 0x8dc0e581cd0406 0xa2c2f941cb9186 0x2b4055864107da))) (q (q (w 0x1d0c3a287270fbe 0x179c19c83230396 0xad40068961054a 0x32a414689671186) (w 0x1bc219820f0aae 0x25a400689610b4a 0x33c461836b12ba 0x207c0d38843032e)) (q (w 0x4c403588670356 0x29a4184406b9272 0x46c3ef833d0e8a 0x182443382b9131e) (w 0xc5c006896103e6 0x33c461806f12d2 0x2ae1b5895d0866 0x2ac056cc7f12cd)))))) (q (q (q (q (q (w 0x2ae49c8969062e 0x1f42098c93312d1 0x5040768157032a 0xb5c583884309de) (w 0x2444184866107be 0x1ddc52489cd060a 0x46c3ef87d5067a 0x182443382b90f7e)) (q (w 0x4c44b381f30862 0x258449c80ab103e 0x230c1b5895d001a 0x25a418b80cf00d6) (w 0x2ac15b80ac8157 0x25a418b80cf1186 0x219c08d88808157 0x68c0ce8843103e))) (q (q (w 0xdac4ae80ab0342 0x2ae4b4831700d6 0xc5c0558d1712d5 0xf1c0c640ab92d2) (w 0xcf443381031c3a 0x1da453c8acb05ee 0x257449c85dd0fbe 0x80c34f806b06d6)) (q (w 0x23e4165800d12c2 0x25a44b586bb0156 0x33c4618967056e 0x10c45848640815b) (w 0x35ac3b287db1272 0x2b43038aaf067a 0x344b08967056e 0x33c461836b12ba)))) (q (q (q (w 0x25ac37880ab11f2 0x21bc0f040ad92d2 0x25ac35d86f1015a 0x230c4b4800d12c2) (w 0x2b605588f9019e 0x336c47980290095 0x185c4af40298596 0x1edc38387c30052)) (q (w 0x1d843b289670eb2 0x80c0568a7b0886 0x344b080ab11f2 0x12e06788c312d2) (w 0x258402585a51271 0x33c4618969001a 0x1ac196894a8097 0x12c24f8969099e))) (q (q (w 0x12e49c836b12ba 0x12a035c0ef05cd 0x2d744ae40ab96fe 0x3dc173867f16fe) (w 0xb5417340ad8096 0x12c0568d56819f 0x257c5b48da4815b 0x137452941318d46)) (q (w 0x18e031806482af 0x19641a83370af9 0x19603284510195 0x1960328eef1185) (w 0x19603283b71189 0x1cda065c51b0921 0x5d20cacbfd0c3e 0x148409581250e6e))))) (q (q (q (q (w 0x49622885fd091a 0x348c40982a70169 0x224452487d514a2 0x3446485970c12) (w 0x233c37e86d2816b 0xfc41fc88c7016a 0x11c402d83fb1d32 0x231446987370772)) (q (w 0x148c28d85210196 0xe8c45f84510a22 0x2344006812512fa 0x4d424540b580ca) (w 0x23442288125016a 0x1ca441a40b580ca 0x234437e81bd0197 0x27c4717412580ca))) (q (q (w 0x12fc46784310257 0x13e449a8a21024a 0x234400688c9033a 0x22fc05a885900ca) (w 0x114449a8b5c824b 0x5d61d98352826b 0x1bc413889e50b9e 0x231409288d3032a)) (q (w 0x2344228800d026a 0x366c07b412580ca 0x12fc4ca846f0f9a 0xab415985370c6e) (w 0x232c0ce87bf0862 0x3b7c1a688bf08be 0x1eb440387db0c12 0x23244678e2f1012)))) (q (q (q (w 0x49468884ef001a 0x216403288d108a2 0x145416e4135816a 0x155c09a88c50f02) (w 0x49403288d108a2 0x1c341d1821c826b 0x23244678135118e 0x13bc05a8859001a)) (q (w 0x19446881251a22 0x484594413588a2 0x34442968529037b 0x2d436a8451024a) (w 0x19446886fd0ff2 0x4f422d40b5826a 0x1fe460580b5118a 0x1bf43c78c7f0b8e))) (q (q (w 0x1944688451026a 0x173a05ac1250016 0x9c44f2851f06a6 0x344405a88d3032a) (w 0x2344228800d024a 0x171c02440b580ca 0x2312092c6fd0d52 0x22fc02484990b0e)) (q (w 0x19446880b51186 0x2d634b853a80cb 0x2fcc104833505a1 0xcf448c834700a6) (w 0x16ec0fd828510b2 0x382c5f38e2f0dbe 0x2d43f58a49139a 0x230446586850b36))))))) (q (q (q (q (q (q (w 0x182434b86d500ca 0x1a5c5248576816b 0x4b419e8aef0cd2 0x1b7c48c8e2f10b2) (w 0x4d646186d50c12 0xdb423489950c71 0xcd40ef82e10056 0x3545138a0c8057)) (q (w 0x1d2c3e687330056 0x1f5419b83350ea2 0x11b409a87570f2e 0xcf41a58919025a) (w 0x2164336865b0cd6 0x38bc57786df13ee 0x182434b86d51196 0x399c46180b511a2))) (q (q (w 0x822015c0651182 0x2c54462405380a6 0x230c05a88d11a62 0x4b603288c11cce) (w 0x4d6159826f0c71 0x104a0cacd23117d 0x13243e688351b36 0xdbc31a8537132a)) (q (w 0x23147158813032a 0x232c2f486d30dfe 0x230473388c30aae 0x22fa0cac13500ca) (w 0x6dc2a541cb8862 0x364c0e588c50dfe 0x65431b86390846 0x24643f382050eee)))) (q (q (q (w 0x1f6c40487ad0daa 0x230c05a88d1100e 0x202c09688b90c12 0x1944608e670056) (w 0x15cc3188edf0aae 0xac66e88ce8057 0xedc67e88c4816b 0xac46780b511a2)) (q (w 0xedc6f088d08057 0x36c205ac02b11a6 0x150428586ed11de 0x4b62878edd147a) (w 0x65603282fd1181 0x231401589fd11a5 0xd2c35b402b816a 0x2324006841a816b))) (q (q (w 0xae03288c10056 0x340e5c19511a1 0x7ce0328a5c83c3 0x826032842d1181) (w 0x83e57d858b0771 0x1c5419e83651231 0x182434b86d51492 0x204c0d7878a843b)) (q (w 0x36c410e87d514a2 0x101c2818859041e 0x18242ce84ef0806 0x261c552421d9192) (w 0x14140d784a70a86 0x231423d84ef10b2 0x1e047318540835f 0x13f450d83e30dfe))))) (q (q (q (q (w 0x9a438b87a5035e 0x294431f86371026 0x231427788bb1196 0x1acc37f86ce835f) (w 0x273430486970db6 0xfa448c42698faa 0x2924134833d069a 0x182434b86d50faa)) (q (w 0x204c21183e684d3 0x8741348a51035e 0x13bc0f988c50412 0x2324304859d0056) (w 0x83c6d841af83c2 0x204c1bc843f0876 0x1f6c25188d114a2 0x1944608bf7100e))) (q (q (w 0x2324304859d0d2e 0x127c46242098682 0x1944608209043b 0xe8c6d3420989de) (w 0xab469187d50e2a 0x9be304859d0696 0xa1626f827f07b5 0x13bc27c826f10b1)) (q (w 0x1a5c142426f9192 0x1fac4e68a490c12 0x204a142c7f30fb6 0x13bc211843507ce) (w 0x8240d7826f118a 0x18fa145c02b03c2 0x128c4688269055a 0x6bc13788c50516)))) (q (q (q (w 0x23042ce86090412 0x232401584ef00ca 0x23bc5d8402b83c2 0x6be33b84890a82) (w 0xac4678cdd0859 0xae45f80651182 0x4b20f9c1f3117d 0xac46981e10df2)) (q (w 0x22fc21681f3118a 0x19407c80651182 0x19454788c08057 0x1bfc39440f99186) (w 0xf64107412d906a 0x4b421641e1801a 0x4b645f80651182 0xae09684e50055))) (q (q (w 0x4b653c804f1389 0x230445f802b0439 0x10c4625402b80ca 0x342e78a408413) (w 0x654468802b0c62 0x19445f88c1043a 0x19a432586d0832b 0x2c6c6d8420f8d66)) (q (w 0x65446787031632 0x6cc0f988c503c2 0x7cc46284a311a2 0x3e403288c1117e) (w 0x31446568de081f3 0x65600686f1147a 0x173c24f8a411189 0x194460802b117e)))))) (q (q (q (q (q (w 0x3e4065402b801a 0x22fc10e802b0e06 0x532015c0651182 0xac0e5406589a2) (w 0x339c27580c28057 0x222c0068d9e8197 0x399c083842081f3 0x72e283888a829b)) (q (w 0xc7a0f9c4111cbd 0x87618887e30cfe 0x3ad2134c6f51241 0x3ad4509426f835a) (w 0x6cc27280f108e6 0x355c3c383628517 0x1b3c2f88ed4851b 0x2142152c4dd1b66))) (q (q (w 0x210a16dc3370516 0xb6c24e83370516 0x87416dc2a50dfe 0x379a10ec28d09ba) (w 0xa360d681dd0e72 0x173c26789e112b5 0x255c2b980470c9e 0x1c8c4a9842106c6)) (q (w 0xdac7338049029a 0x87401582ef0006 0x207a024cd57008f 0xadc15a89671d9a) (w 0x6b43658370829b 0xe2430c42dd832e 0x210c0cc816902ce 0xa2c1b880af080a)))) (q (q (q (w 0x1bd44b5834705c6 0x32cc4b382dd0456 0x1edc4e687db029a 0x1fac3fa87f30eee) (w 0x258c09887f70fda 0xbbc0018049021a 0x16e427f86950a5a 0x11e023821d0056)) (q (w 0x17d43ce83371429 0x214426e8e67008e 0xd8c3808eb50366 0x1fa2024c22908f6) (w 0x21440248907066e 0xd8c1148eb50366 0xcfc3f4404988f6 0x2be483847b06c6))) (q (q (w 0x26ca098c60914a1 0x6cc0be88d90f62 0x269c42888a30c02 0x22c43f4833705b6) (w 0x19dc26e8479120e 0x8a40578b5d08aa 0x262a057c47b06c6 0x21d40308e31138e)) (q (w 0xa343d8809b0172 0x5dc18c89b31bde 0x214425981b302fa 0x18042b18043066e) (w 0x267c177899b0da2 0x19ec33b847914ae 0x137445188b10702 0x114c687888b08aa))))) (q (q (q (q (w 0x11ec1b1822916ba 0x8a405780470092 0xcfc50a404988f6 0x11ec1b18e670092) (w 0x18632c88908093 0x26e3668baf0d9d 0xac03d80751261 0x1ee15382b70162)) (q (w 0x1112057c04912d1 0x26ea058c3d907aa 0x182452489cd07b6 0x5360188ae08173) (w 0x249a0b3c75f0055 0x165c312416980de 0x8ae17c88f6843b 0x23e2145cc3512b5))) (q (q (w 0x207a146c8f7092e 0x12a16dc81d1cce 0xf6427642dd8d46 0x63461942e187a2) (w 0x1b6a0c6c6f10dd6 0x10d443842e3995e 0xbe6251896885ef 0x24e217ec4dd17f9)) (q (w 0xcb647c8323808e 0x355c4b4433f9dd6 0x23e21a0ceeb05ba 0xbea1a1c0ad061e) (w 0x195c32985910c0e 0x1fa40d9891a85f7 0xd0402388f91d6a 0xd9602589391aae)))) (q (q (q (w 0x3aa42c782a3014d 0x7a401540a780ce 0x222459f8b2a83d3 0xb9e33f82e68547) (w 0xdae07182d504f1 0x20fa06fcaa301bd 0x33a1b6c9370992 0x1a9c41540cf81c6)) (q (w 0xde609186dc86df 0xe2608b81211261 0x12321d9cc670ddd 0x4840a3805b05ce) (w 0xede05c87d485cf 0x18241a382030572 0xf1e36b802a877b 0x325c0a5803305fd))) (q (q (w 0xf6e16485bc87ab 0xaa1f3c09512b1 0x45c44c407780ee 0x129447a43e9801a) (w 0x936126802a87db 0xfc627384d5002d 0xfee091830f0a2d 0x101e2a784091151)) (q (w 0x1026290851b1a5d 0x199c2f1840b0c29 0x16cc4c5440b8cda 0xdbc498441b8b3a) (w 0x22f444d87d886df 0x10b608a811f003a 0x207c41584971039 0x1f940d0801c8867))))))))) (q (q (q (q (q (q (q (q (w 0x6840ce882e88a7 0x2194251886288b7 0x11be077814488d3 0x38c00e819910ad) (w 0x125c433449181e6 0x1e440744a790ca 0x12ce4178857033e 0x66c00e80791019)) (q (w 0x52c08a84b30332 0x760cb8145192e 0x124408f8b0f060d 0xc3c0cb82d1003a) (w 0xb4402c8306803b 0x524187801d0236 0x7408d830f032e 0x212c24b888a8923))) (q (q (w 0xf5c45283dd0f9e 0x38c2a883d305fe 0x9ac00a82ef01e6 0x76187801d0922) (w 0x74077830f04d5 0x3bc1878ac884d7 0x66c1b74491803a 0xbfa1b7c19710ea)) (q (w 0xc3c16887cf0a4a 0x15bc24b842c8967 0x10cc0cd84a6885b 0xdbc2168079026e) (w 0x48c08f81150966 0x5418781970922 0x52c135801d02ca 0xc3c0cb801d01de)))) (q (q (q (w 0x1f940ce8856803b 0x9ae6718328826f 0x47c08a81370d4e 0x7418781970236) (w 0x4de0cf88448237 0xcc3ba83c51042 0x65c079814100f2 0xca608d801d061e)) (q (w 0x65c08d830f0289 0x10b6645845286df 0x67c410836f01c6 0xc3c434873d108a) (w 0xf120cfc329003a 0x3bc071845b085a 0x2b24194801d061e 0x67e187811b033e))) (q (q (w 0x6640ce846f1089 0xc3c00e811b033e 0x1c04232401d832e 0x67e35d8bb88237) (w 0xca647c810d15fd 0x23e28c851f011d 0x278a1b7cb670da1 0x541be43c58362)) (q (w 0x222c42a812486fb 0xbfc43d87d1021a 0x541e983dd07ae 0x541c0837d09ee) (w 0x49425187a6824b 0x1a7c495442d8f42 0x80c3ca82cb172a 0xac3dc8439091a))))) (q (q (q (q (w 0xdfc1be83831516 0x1bf407c87a70702 0x2db4216888b05fe 0xf5c1e983dd024a) (w 0x62417f40f9802a 0x1be418d40f981f2 0xc6e13288a0824b 0x1022024c49d0091)) (q (w 0x3444c437f8a22 0xf4e0068e348707 0xea21eec69b0bdd 0x1a544e243a98b26) (w 0x10ce00686ec8813 0x83221cc30f1061 0x5409d420d862e 0x4b634a812c8277))) (q (q (w 0xd82151c2a316c9 0x1a6c47243618dea 0x76e34581da88a7 0x1ec21ffc5a307fd) (w 0x1a5c2dd44658362 0x83e32d820e88df 0xa1a140c6970501 0x199422342878d3e)) (q (w 0xc7618e802a888f 0x173401544918d62 0xb06160802a894f 0xaa161c2c30055) (w 0x172c01541e383c6 0x137e2e4802a8967 0xaa275c5bf0055 0xc5401544f78b86)))) (q (q (q (w 0x916122802a862b 0xaa15fc2bf0055 0x91c01542bd857a 0x8e611c802a848f) (w 0xaa03fc07f0055 0x1d4015407d80fa 0x79e0f3802a80eb 0xaa189c3130055)) (q (w 0x8fc015430d861a 0x8f611e802a847f 0xaa108c2110055 0x8540154217842e) (w 0x7960f2802a842b 0xaa0f5c1eb0055 0x90c015423b8476 0x906120802a8487))) (q (q (w 0xaa109c2130055 0x92401543118622 0x93e127802a8493 0x892015c24b0055) (w 0x89c0fa4225844e 0x7c611381f083eb 0x1752125c2270589 0x89c2e942c5844e)) (q (w 0x145611385ce8a0b 0xc62040c2270101 0x1a3c17d4227844e 0x41416682ae85f7) (w 0xabe1a282f105e6 0x3e621680f91261 0x1022166c31d0d5d 0x239c07c431986aa)))))) (q (q (q (q (q (w 0x3592216c31300fa 0x84c07c45178626 0xb0c15f82628a37 0x20243e2846e857f) (w 0x35ac4ff83208587 0x11da292c345056e 0x324c07c4477884e 0xc4c03e8077047e)) (q (w 0x72e28681ca847f 0xbd61a3869b05e9 0x6c00b801101f1 0x6e2d989388023) (w 0x15605d8055016d 0x3e201cc03903e1 0x2de6b38149023e 0x24da29bc07701f1))) (q (q (w 0x38407c453b821a 0x13bc1d1846e8aa3 0x84c097830888df 0x329c59484ba8acb) (w 0x1dc11944bb88a2 0xbbc20482270206 0x128c42045778d46 0x1fc0a44587907e)) (q (w 0x51469385508b17 0x2c7c2a8c1230292 0x23dc4d788388b2f 0x16ee47a84a3066e) (w 0x10222dece7b0a85 0xc6447d45bf8206 0x1a3c6a181030246 0x45407c43198d0e)))) (q (q (q (w 0x5640694115823e 0x47e07884d681a7 0xc440acc1e705d9 0x170e10a851689af) (w 0x24ec25189af1299 0x2e8a2e4cee112ba 0x172e28f89b5082e 0x345a2e6c6e30d59)) (q (w 0x173418445cf863a 0x31e418b848d1b5a 0x393a246c00d0246 0x2a6c4b686bb0de2) (w 0x80c6b587650e0e 0x30022e6c00d12de 0x104c410826b00de 0x23ec1a282030b9a))) (q (q (w 0x34bc2e782b7091a 0x24ec4b7859d0b96 0x272c434800d04e2 0x174e3e180288b97) (w 0x1d943ac87b70e0e 0x1aa42538d6b0ec2 0x1756006896f068a 0x48c246cb290919)) (q (w 0x21bc4b685d511f6 0x172c4ba84870dee 0x22ba2e5c9cb10d2 0x23ec0eb869d0786) (w 0x1bdc6138add094e 0xf0e006896f090e 0x1ab435485150639 0xf0c37885d5801a))))) (q (q (q (q (w 0x24ec4b686890716 0x25dc2e58451129a 0x2f3c11243c38b92 0xc14259835f0dc6) (w 0xc5c56e8ae5060e 0x25da1afc00d0246 0x12cc16645dd8de2 0x10cc6d786e8859b)) (q (w 0x20822f3c523023a 0x3e4037841f15aa 0x142c00282350dd2 0x1d9469787070a3e) (w 0x21a41a28acb0b9a 0x80c2ee81290bce 0x23ec34f82cd056e 0x21bc4ba859d06be))) (q (q (w 0x172c33b867f0786 0x25bc49d83e904e2 0xf0e2e48977001a 0x2ba44a684e91bc1) (w 0x17244bb83c312ba 0x107e114895c8787 0x11ca2e4c3c31d5d 0x1c6c3eb838f1d56)) (q (w 0x48c25d45cb88a2 0x115426c80f88977 0x11440ba44558cfe 0x13662678d1682eb) (w 0x40c15b8c4911f5 0x147c59489751a96 0x172c4b7838f0c3e 0x33ac30288690332)))) (q (q (q (w 0x25dc529884508a2 0x172e1e185c909b2 0x25322e6c87f12ed 0x172e2e585dd90fe) (w 0x181c3378bdd0ddd 0x26dc5248d6d1876 0x13622f7c2030d3e 0x13662e589770b92)) (q (w 0x17342e5c6f70921 0x129c2e645f189b2 0x17322f8c4d90be2 0x17c442d8523032a) (w 0x107a0cac3c308be 0x21a40ca894d19d6 0x6e20cac4d90b9e 0x107e0a3814500fe))) (q (q (w 0x148e4bb8a591a2d 0x8b22f0c07d0bc1 0x34420f8121066e 0x148c770895d02fe) (w 0xf0c422819509b2 0x3442e4831081a3 0x129c2e540d189b2 0xc4468b85cc832b)) (q (w 0x13641e18845066e 0x329a068c0d1129a 0x7ac55943c3990a 0x2e7a0f5c4eb0aa6) (w 0xf7c4d284ef03f6 0xf7e3048a49139a 0x107e247897d0325 0xafa26cceab0295))))))) (q (q (q (q (q (q (w 0xc4c28b824f05ae 0xd346ee88208a2f 0x211451c81b10a47 0x25e40a483370b93) (w 0x17244bc45cb81a2 0x3c475745c981a2 0x17c622886d88b9b 0x182e49d84a3129a)) (q (w 0x51c306c0f70bb9 0x11ca30cc30f0c2b 0x352c59481850b9a 0x34430c85dd08a2) (w 0x17362e685dc88e7 0x5b230cc3371471 0x352c3f4837f0b9a 0x24ec251894d08a2))) (q (q (w 0xdfe529812308e6 0xe3a239c5f114a5 0x294c30284511652 0x2fd438a438f88e6) (w 0x17722e6c9cd191a 0xe7427d438f871e 0x25e418c85dd073b 0x474434888f01a2)) (q (w 0x7ac4b7431994a6 0x128c2dc85a1129a 0xe3c44783191276 0xe3e1bb831994a6) (w 0x50c0a4822701e5 0x19bc0e98b268bbb 0x155417a864309f6 0x12bc60c4625868e)))) (q (q (q (w 0x1b6427d86050732 0x1894081848b1652 0x1fdc3b4868312e2 0x1a3c6d287ed0f6e) (w 0x7c068897912da 0x24ec251894d08a2 0xcd4144820a8733 0x26a436f8b8b025a)) (q (w 0x122c2f084ef0622 0x27343fb8769068e 0xf6a144c4510fd6 0x155417a81e70622) (w 0x25341cc82890206 0x25c42b9893b0946 0xe3c6d287f70ed2 0x25b4347837f11f6))) (q (q (w 0xa2606889790632 0x3aba1ccc0f309ad 0x41472643db9b7e 0xf6c0a18619095f) (w 0x155409682810206 0xd1c4b889170596 0x29243fb87690fe6 0xdfc47d8da50fd6)) (q (w 0x25e418c896d0d1e 0x13bc4d4428181a2 0xa041cc820313d2 0x2c00f828912de) (w 0x23ec1c78da5068e 0xc644b6868f06fe 0x1b42140c0d112f2 0x7d412a827702be))))) (q (q (q (q (w 0x88441081ab05d6 0xb540a185c902ca 0x1fdc3bb856901c6 0xd1c140888f02e6) (w 0xe3c6d287eb139a 0x25b4347837f11f6 0x57e06889790632 0x80c20381d9055d)) (q (w 0x3aa425a41d98a9e 0xed4500867b03f6 0x7644b7840b0fae 0xadc41081ab10d2) (w 0x88419c83330efa 0x172463d887906e2 0xd1c4b88917032e 0x1da43bb847b0d06))) (q (q (w 0x29243f687b70fee 0xe3c6d287eb139a 0x25b4347837f11f6 0x223c06889790632) (w 0x50a0ecc0450502 0x57c3f281d90c1a 0x172a0afc281111e 0x1ddc351815f044e)) (q (w 0xdfc1c78da50fee 0x25e418c896d0d1e 0x57e140888f01a2 0x57c30583110c29) (w 0x57e5298281111e 0x12420ecc0f30a61 0x16742d289750dfa 0x24ec2c8800d12de)))) (q (q (q (w 0x2da140c15f12ee 0x1edc2e940b79aea 0x1d843b28d710eb2 0x4a42e38d6b12da) (w 0x2b7447d83470f1e 0x25bc06889790dfa 0x1cec11a4129801a 0x80c1de80b90792)) (q (w 0x17ca144c2b7068e 0xce443c83330856 0x65c2e4863f11d6 0xf7c0a4876d0faa) (w 0xadc30486970246 0x2b9428a8557062e 0x24ec4ba828911f6 0x4a4068897912de))) (q (q (w 0x57c4bb800d0502 0x211419b8836855f 0x208411b820d039a 0x1f5431f8a510792) (w 0x23ec15b86090e76 0x25e4006896f0512 0x7ec355420d81a2 0xc662bd8e65067a)) (q (w 0x83452489cd0e2a 0xabc4ae885b074e 0x182414488fb062e 0x1a5c49d812912ea) (w 0x3444bc800d12de 0xabe0af89770502 0x25b447d84b315c9 0x182435c8705068e)))))) (q (q (q (q (q (w 0x344b780d112f2 0x40c17a437f9492 0xd1c2f185cd0cda 0xe8c0fd8c8111f6) (w 0xb344b689d9168e 0x29244e6837f12ba 0x25e43048697136e 0xdfe006896f01a2)) (q (w 0x253407b84510505 0x7346dc86450d16 0x7ec31f82a70492 0x27645a383bb077e) (w 0x3444bc86090d2e 0x25b42a78a590d5e 0x25dc006896f059a 0x332c10e438f82be))) (q (q (w 0x2b44434894d0a06 0x1ad427781ab18c6 0x178c36f81490cda 0x245c1a384530206) (w 0x201c4fb87c70ed2 0x25bc34b86090f86 0x25e40af8977001a 0xcdc079421d81a2)) (q (w 0x6c4109884501f2 0x48c0a38149134a 0x1f0c403821d11f6 0xb341f4896d071e) (w 0x1f5452888210f6a 0x18241578a5906fe 0x344b780d112f2 0x876140815f12ee)))) (q (q (q (w 0xe3e64581ab09b1 0x2b940f489c711f5 0x25b40fd84b3049a 0x14041a6870d16b6) (w 0x216c1d3838f10d2 0x2944410821d12ba 0x25e4304837f0faa 0xa04006896f01a2)) (q (w 0x57c1578a5912ee 0x1bf42538490843b 0x25d410e893a8503 0x57c4bb82af0502) (w 0x87620a8dac82bf 0xa0a0acc0f302b1 0x33407b883708aa 0x13bc7148890819b))) (q (q (w 0xa0e6538ad10746 0x1db2157ca330db5 0x11441e1437f8b9a 0xe6602d8ca6871f) (w 0xe6201ac0350299 0x223c1c1414d80ae 0x57c01a814d0fca 0xe0e10a842c829b)) (q (w 0xe6675584730f09 0x40c42285c91615 0x1ddc3b48409066e 0x1a1c11386a50fee) (w 0xe6447d83470d1e 0x25dc2dc80d112f2 0x3a621ccc93b029a 0x302c2b48ced1652))))) (q (q (q (q (w 0x13ec01a87e5111e 0x3aac228815f0732 0xb540f48278806b 0x11cc1ccc3110ac2) (w 0xd40af807d0fca 0xd60a689771d56 0xad412b83cd026d 0x1dc03982a31042)) (q (w 0x30e44b7805900d2 0x5344bb805708a2 0x57c02d8cb711f6 0xd60688979006a) (w 0x22cc02bc12912e9 0x344b780d112f2 0x23ec18b8d268253 0x24ec25189770252))) (q (q (w 0x57c5ed84ef00ee 0x892094c035129a 0x4de18283090436 0x7ec6408c831b1d) (w 0x65c09b833d1802 0x340918317028a 0x1cec4db890a826f 0x4dc47d8203046a)) (q (w 0x1f441085a5056a 0x3e403c80330062 0x25dc00683e912de 0x3444bc893b0946) (w 0xd44a6815f00d2 0xa6411240358252 0xb6409388e7060a 0x273418c86b8824f)))) (q (q (q (w 0x25741d386991492 0x3444bc8609006a 0x33638480cc8253 0x1bf44ba81290419) (w 0x24ec2d28add062e 0x25dc006896f10b6 0x15a094c03514a6 0x169409488fb0512)) (q (w 0x25dc006896f1276 0xd4068897914a6 0x2534755823080af 0x1dc03e87e515d2) (w 0x15c01a895d02be 0x29641e341298aae 0x4a44b68a530452 0x15e02b803512ba))) (q (q (w 0xc2418383f7049d 0x4de21587ca8253 0x1f4121836b01f1 0x13ac57a414d80ee) (w 0x129c68d415f842a 0x4a6094824c841b 0x86e2cf82030885 0x3e457e821d1a6d)) (q (w 0x87603b807d085a 0x84627b82111bd1 0x19ca04dcec50135 0x29243fb87690406) (w 0x134400842318fd6 0x14345bc424389c2 0x93e21c8784849b 0x276c5c9829b0141)))))))) (q (q (q (q (q (q (w 0xebc14a81c1000a 0x90c4ef40a18a1a 0x7c2144c4b704af 0xa5672c81f18082) (w 0xa662fa800f03dd 0x42151c62f0021 0x22b415143199632 0x17e465042a39632)) (q (w 0x1f407c41e583ca 0x268406843a780ee 0xc4c11f8148877b 0xb6616c83a6847f) (w 0x146a1dfc0e314c5 0xefc531802701e6 0x1d412440278622 0x4bc41340758426))) (q (q (w 0x9a097c30d0426 0x6b404d40278246 0x1aec46b884d097a 0x360a186c6f50137) (w 0x10442a343c38626 0x1bd446b862b09ca 0x3ec42443c98a1e 0x27f419b8bec87b7)) (q (w 0xfde1de84a30a5a 0x36bc0f481330d81 0x18ac18684bd082e 0x143c01386f511ae) (w 0x101e18880ac804f 0xfdc25180271271 0x20721fbc3bd092e 0xcf40cb81b5147e)))) (q (q (q (w 0xcdc420884d0792 0x1a444ab8cf30d0e 0xfdc1de802712a2 0x1c400840279aae) (w 0x277c29c8242836b 0x102e271801087ef 0x11a20ac4a311e9 0x1bec1fb442d8682)) (q (w 0x10da013c3bd004e 0x128406843f78576 0xe461c8877a886f 0x93e00a824f1a65) (w 0x4a222ac5190021 0x85409183130706 0x71e2758553038e 0x21ca144c6f50511))) (q (q (w 0xa240134383868a 0x363a013cd57077a 0x11ce28781230626 0xe9a253c43d0021) (w 0x170a089c14b0226 0x120c00844b785a2 0x120e30f86f3033e 0x95a268c6f504ad)) (q (w 0x23d212bc6f51c22 0x253226bc4a3049e 0xa9c5c644d99342 0x17ba270c6390c6e) (w 0x122c24786770746 0xc2c14e82248a03 0x140214ec0630dde 0xf6a28dcab10206))))) (q (q (q (q (w 0xa6c11243db866e 0x1bd425e88d68537 0xadc1b88197097b 0x19dc33f829d067a) (w 0x23d463c8d330246 0x10dc251850f004e 0x1a4435287f70eee 0x24fc01385b50d0a)) (q (w 0x146c1ed429d8946 0x1a943fb87eb0ed2 0x1a142da829d0d2a 0x251421b850f004e) (w 0x316214ecd570946 0x12bc204451b8362 0xc04565834503fa 0x12be34a82cb0ed2))) (q (q (w 0x89c41c8c7d102d 0x151e19b85868a63 0xa7621b82890539 0x158615b8a3b0c71) (w 0x12e214ec29d1aad 0x10da16ac2d305aa 0x12f226bc29d09ae 0x16d44df457b84ae)) (q (w 0x15ee2bd84368b87 0x181c19e82311049 0x95c315884d0b86 0x16d426b86950d4a) (w 0x15ec0db8685004e 0xcf442645c3886e 0x15ec4878a390442 0x1a943fb87770b86)))) (q (q (q (w 0x16d434284d70d2a 0x135e01384370a5a 0x123a2bdc5491021 0x93c21b45c3875e) (w 0xe0c178424f853a 0x143c2808103023a 0x1fdc3f587690406 0x1a144c485a30d4a)) (q (w 0x474242429d8d2a 0x241412b829c8707 0x9c21b84d7049e 0x11343f0424f9aae) (w 0x93c26c429d859e 0x18ac6d784d0886f 0x23dc242c123089b 0x27d226bc437049e))) (q (q (w 0x8c410186a51cba 0xadc303833d12a2 0x1bd4315884d04ae 0x1a5412789570b6a) (w 0x9e21b802709ae 0x93c01389b11295 0x17602e829a804f 0x1152118c12305c9)) (q (w 0x1bcc5ea861f033e 0x14e432481b4849f 0x102a0dac50f0df6 0x6d46ab425789a6) (w 0x8b214dc027077a 0xeca172c0f705ce 0xece22885fd1a22 0x139c23883f90391)))))) (q (q (q (q (q (w 0x40c19e8408877b 0xef4047848b0766 0xece35d829b08a2 0x421fcc3130975) (w 0x187c5fe840989aa 0x3444116440b88ea 0x8b622880f70622 0xa6c2fe84170729)) (q (w 0x1fdc3b483b2872b 0x20cc34888f50d4a 0x344467984a5127e 0xece343829b08a2) (w 0x122468883950771 0xecc068829b08a2 0xe54116829a872b 0x1c6c13a8cc0845b))) (q (q (w 0x8b41cac4510276 0x100c008422d8536 0xa6c205822c8767 0x24fc0818c46845b) (w 0x26bc5c0845b0916 0x23d42288ceb072a 0x12942058945056e 0xa6c6a5822d0536)) (q (w 0x102c39040d181a2 0xa6c068845111c2 0xa6c35d83bc81a3 0x3d607a80f8845b) (w 0xe5622880f702d9 0x4414d84510459 0x346068851f0a32 0x29120b6c16d0021)))) (q (q (q (w 0x372c4ad422d935e 0x145c47383a68773 0x7e2201c4f7042a 0x2fc0ef41f989be) (w 0x178c0bd41df8e16 0x3652205c5df0bb6 0x36744c144378862 0x199a22ac949131a)) (q (w 0xdba164c2c913ce 0x19d41cf85710072 0x392a01cc6d102fa 0xdbe1f481a7074e) (w 0xe7e7158dfb07ed 0x251c4a483151a2d 0x9fc0294315893e 0x1c3419887d501be))) (q (q (w 0xd341ef81b10e82 0x8fc0ed854f09f2 0x24f443186970c12 0x48c1b7893f15ca) (w 0xc4c4a3800d059a 0x11ec177817b062a 0x37e24f8945093e 0xc740edc11d0291)) (q (w 0x76a11fc1a700fe 0xc741f483a7034e 0x251c2e7894883b7 0x83c3c4427f893e) (w 0x17cc105854f041f 0xbd453d8637009e 0x1da43db87db055a 0x200c402880715ce))))) (q (q (w 0x1d4c27a860f1016 0x14bc19a83311286 0x12fc23184610a66 0xb2c26384c10d1a) (w 0x218a027c69b068e 0x68c0ce881b047e 0xc47a8941009e 0x127c06f827f128e)) (q (w 0x286a027c49f128a 0x200419a8a2f0766 0x54721827d0662 0x13c1408be281bf) (w 0x8fe00a8402809f 0x1e3a13fc6790da1 0xb344bd43158b22 0xdbe006859d0b52)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1491011),(2,122060220784775),(3,1032478869355378396349382189109),(4,999920077985456290),(6,2040039),(7,127008962437172),(8,14631420108),(10,163),(11,119860593524871),(12,131949516423253),(13,963836848294928470),(14,12281348129),(16,628946084324630586615332479116),(17,1085494519158644788),(18,1044961022799651021),(19,140203840405625),(20,7261984144513478249273217291558953),(21,8560081975006121230376),(22,126033025614159698469126149),(26,15034146912),(27,66800826099900788803485832),(28,4787215709498529143171574535725097),(30,896314743211597958),(31,990900230655549573),(33,8744788132365145251892),(35,1026944424460492855),(36,16643711049),(37,14362280022),(38,86441664369572614550798343),(39,4361106814229056698661481029738536),(40,886396201694690895436865437737),(41,262464748901864310168371920935),(42,7674638256168252833927),(43,1835104),(46,126455045546025),(48,38387896287281850947977286),(49,896320791733747847),(50,123709890871409),(53,101167016419380),(56,132506252460237),(58,55617340003327623834951720),(59,9195020328),(61,5030433766649328198130347639971889),(62,9195003944),(63,9731907624),(64,648593671881523241),(67,990909028358987828),(69,123708816728197),(71,1148549861341847756),(72,77380107905922524633079953),(74,136903426236500),(75,9445813953359347163281),(77,633902377990588242012545933494),(79,1013423726283423879),(80,77380144857963515193516239),(82,4503205020737253030085446568378502),(83,4685796227189245961423899331723399),(84,515045321926098099812703469702),(85,14362091606),(86,117660092907572),(87,136353804124233),(88,131956093886608),(90,1720444884227964975),(91,959367887981904008),(92,124826276857169123924754470),(97,124259512541362),(99,2576145825548438628967520579952672),(100,8449626719135353315380),(101,8338941751643828830261),(102,1121522215592321076),(103,12349235252),(104,17114521721),(105,7748474770410060284051),(107,279807395833728110513388634141),(108,93997782959210404992327709),(110,4132561606655321972782),(111,5192893612130476015697790740480053),(113,10000425012),(115,1080950232232017972),(116,123709353599123),(117,136353804877908),(119,10537312308),(121,10000310324),(122,117107988775046),(123,14295408692),(124,9798992004),(125,126458937974886),(126,1080989269189959732),(127,117107988668468),(128,7822122130718134927413),(131,72846082621443675687387191),(134,14295179351),(137,6789122482486803333160),(138,12282159236),(140,828749752543879303),(141,16175079629),(143,14698586269),(146,1148554810285105371),(147,69521167556555819269013545),(148,70124486763717618589302824),(149,2576145825246059586599376893771807),(150,11437526295343385714695),(151,968374534258720808),(152,111225861386504545709400081),(154,1657386792662138925),(155,2292182186367669239939420161327148),(157,1080990919061856388),(166,1049439877441421352),(167,26125523834744543262775689672621798926481331822614),(169,120960709206173),(171,995413179688231008),(172,101163995660328),(173,75566055071188231870718099),(174,140204444491828),(175,1040457421293019176),(176,557139516531424126707732455557),(179,125906362728488),(180,31434764813860839572635665),(181,1153054011262017748),(182,981901830849675412),(184,16712007732),(185,115461677007078480159907902),(186,77380661375803678334312661),(189,7181353014),(194,9371954918371362455710),(195,17114800311),(196,16712081460),(198,140204444614846),(199,549710363109187388973622886534),(200,136349911810101),(202,140204444622888),(207,17181958349),(215,633901168695811224612172939479),(218,140203907621079),(221,1085495068646285488),(222,118211594543239),(223,140752589529248),(224,1153054010859307153),(225,123709488275604),(226,14698602655),(227,1040457422433869864),(228,137454792909005),(229,9150598493086072537208),(231,131956228079773),(236,1031425481684066356),(237,1121514515386834984),(238,74960116151608252793233461),(239,4427117198303550143053236998074961426319982596),(240,136904298946775),(241,95118829191208),(242,1085494519158644776),(243,90718635196456),(244,125905154768936),(245,1040457422299242536),(246,125905692565556),(247,596759038729724023150413791284),(248,887303695665373225),(249,1044962122311278799),(250,1026915284114505769),(251,139649050722388),(252,72846377589229610902921256),(260,279806488844215496011892146204),(261,262474118076930293647676858374),(262,136905372401704),(263,573094661003095102943992047851573210546226),(264,1085494518957334568),(265,100616522227752),(266,127005875298344),(267,127004801294376),(269,4685981958108659228713),(270,1035946124077244456),(272,1441185968370720785),(273,125352446558293),(274,1035923583015108649),(275,1116994424627699753),(276,16644833367),(277,7822239228153448603702),(278,118211794763829),(279,1153045214430617760),(280,118210252169268),(281,1013427024684040328),(284,101716705206312),(285,101716033871912),(286,128105521143848),(287,8892371093251775979560),(288,101715899654184),(289,15101305038),(290,101716704960552),(291,128105521225768),(292,6789194543930004275240),(293,1080961229026328617),(294,9445818456959310553295),(295,140203907539134),(296,3910970980995202121756),(299,123709890871453),(300,17114734821),(302,101167016476724),(303,132506655170724),(304,136354475974743),(305,102266259734690),(306,126458199482470),(307,8783169758512061568340150718996521),(308,140202833780884),(309,123155906691105),(310,628941248031078837940175224980),(311,132506252386463),(312,140203169374423),(313,137454054793377),(314,131956228137166),(316,828760198978109492),(319,15839494323),(320,16712081448),(321,532378597727203238605038067774),(322,113945944480637461352546351),(323,1052364497245899770231578312751),(324,140203236532439),(325,139652339761278),(326,963886880704634934),(327,130870278536229392593764366),(328,140200551833772),(329,345766766337638051008532878608395730739206),(330,77379702055022257146077225),(331,1017926779175133331),(332,8892402627248280731700),(333,17114497145),(334,1022575349041176426090508771347),(335,126457864577158),(336,136354475982968),(337,9445818456958974992544),(338,140752791019733),(343,38387896309803694757904416),(344,539068416266718458408634578121970246172713),(348,13577312605488242360361),(350,97318524297256),(351,1085469776657268776),(352,97318390079528),(353,129359748680723983330164806),(354,1117024664621449257),(355,9372026958370261155984),(356,115459168029208073919512627),(358,16711983144),(360,12282388532),(361,12550823988),(362,1004401133798776884),(364,100617327550504),(365,117661972430864),(366,16711860310),(367,8855265905133128654900),(368,1008927826794635420),(369,2576168112700828914875934930763838),(370,118211795681332),(371,968375084887629876),(372,136901614297140),(373,97867541938228),(374,101166076821556),(376,1396149973036613654),(378,1396185707164614678),(379,13577312604388730675217),(380,1117010361104113737),(381,42540184510202357164639385862770950206),(382,140203907621077),(383,131951194325124),(384,93696104699460626541699079),(390,77077876473541264194330806),(391,12416639028),(392,12415565864),(393,12416639016),(394,16712081513),(396,77380144799409572540940448),(397,126458200227942),(398,16711622696),(399,120960574963764),(400,1441205210763886623),(401,1026944424460599351),(402,1396180759630766102),(404,117659958976566),(405,9445746393866841620625),(406,1026944424461385814),(407,8449599697538193727694),(413,1085494519158989007),(415,8892344071106202091606),(416,1085493419378917462),(417,117653515976756),(420,120956816334981),(423,1720444884026351671),(424,34897321296803696484846055595743661010020081106975),(425,8855468599556450197710),(427,860288145685758111),(428,1035913684323213340),(429,1148522919883980959),(431,9408960999807597863090),(432,1148543814161678495),(433,136353804877944),(434,132506252394582),(435,139650796011678),(437,101166076813364),(438,954848889419833416),(439,1121458436669251624),(441,67),(442,262470492295739760873408970758),(443,1026943868463816800),(444,118209782341684),(445,224307217989731),(446,108311694327940),(447,794822490518613664198306881598),(448,950348591616016516),(449,968361340992364677),(452,1117010915222388856),(454,1032519372133498307855394349076),(455,1035946126090616966),(456,881448370989392170525762691149),(457,107598235323386772274356229),(458,118211795853364),(459,8191322758108935544991),(460,959348094355800104),(461,101167352021044),(462,1031442526463107124),(463,4169459613798484131857),(464,125358017388676),(466,108203214796074095909396553),(467,9799016488),(468,13208377720165559361615),(469,12027664488512367419398),(470,12027736550504854511622),(472,115466288296764196480933943),(475,111528092841408203002986534),(476,9371900838335818244189),(478,137453249380557),(479,101167351881780),(480,101167016222772),(481,968374535937130536),(482,86321730297989),(483,136904567095336),(484,77077876473539614255349917),(486,14295908509),(487,15053020595190753755202),(489,136896043548726),(490,8855265908432468869266),(491,932334193106534532),(493,126458937524277),(494,11437553313092724973609),(495,68625756456078315395662742737931534439),(496,118211393142943),(498,7464206540028306724690322772066332),(499,116560514449492),(500,16711868563),(502,100063679094838),(503,111230399767436786257231905),(504,121510330744967),(505,1697926885889466390),(506,1080949680596918300),(507,13577312605488242499601),(508,8486470664937018941480),(509,9408807852128613974068),(510,9445746392214419439669),(511,4686017990757190131753),(514,13577312602189103489072),(515,117653515960360),(516,121510330745036),(517,210015244607574),(518,1013428127953821748),(521,9187446908948635852852),(522,100063678996534),(525,1117019159009239113),(527,69521425950588288814538902),(528,116556286443604),(534,8892344071097678372919),(537,77380661420850671200747726),(539,911162256478245238453016535081),(540,896316942033526836),(545,38387564205356124442370086),(547,7932991734247697571895),(548,619039238763254721802210107549),(550,140202833797270),(551,76775645027646455489872070),(553,1616862092596797462),(554,881490083247265448577141743657),(557,86871888371745),(558,8449437529463264780340),(562,63776814436899185663033489),(563,9187564039927376830671),(564,116558836736030),(565,8892371100950639321294),(566,1121500773102043188),(567,945894397103030182360946376807),(569,9408852905717811953704),(571,106389641527147772424486943),(574,124826276857168574034927678),(575,1013428127954034847),(577,140203907727575),(578,140202833797303),(579,140204444622900),(582,9408960992110680924310),(584,140754200363048),(595,1085491219885859022),(598,126035018123768025208995866),(599,8782582971909649793328207500664836),(600,11806488217656794357777),(601,136904835899432),(602,76775054655261157344133270),(603,1040449723703918632),(604,1004404982089474194),(606,9408920467961378693280),(614,262472305979671133941301526556),(615,16711622708),(616,17114603726),(620,123159530381396),(623,132506789388328),(624,7464322918785112699623181562773608),(629,128108608659496),(632,72544072541029185182908548),(635,132506789404712),(637,118211795779636),(639,125358687854692),(642,1117024664621465641),(645,1153061706769506511),(649,9445881516150522241184),(650,1080992019110461481),(653,990904628500660369),(654,828762948495392820),(657,96722330359103527628120095),(658,34155954870271862334890015),(659,132506252402901),(661,85768417239093),(664,5030488240241854005291275016962064),(667,80273543823400),(669,66526292639816),(675,116558702518325),(676,124806919127092),(680,7932928714642596012164),(682,1396185707164639254),(684,1022418281489924148),(685,968361341596360756),(686,8117526748222268145716),(687,31133566403653505653219348),(688,111230621128365671174701097),(690,7932955736791659372584),(692,118207835955252),(694,131955623329889),(695,100615448461398),(699,51512148906244687048482777042868690997),(700,1052319159539291687197358874665),(701,70126147101298538186973236),(702,123709488275508),(703,628946084029563746231822835878),(704,8818115676067049373728),(705,3449161),(706,1121522216397873300),(707,116558702518300),(709,828750302433910824),(715,7932928714642596012182),(728,89464237222577361335427080),(733,968373983563399221),(734,4706091024657948227022560811335840),(735,11437661435768269627445),(736,38387564200851427920633894),(737,1040453574143369366),(738,14430027923),(742,1022603457747123634779745738814),(743,17114800168),(744,1040449725718257799),(746,140754200428772),(747,8523409190179820552351),(750,74960116151608251987828777),(752,959367885767090216),(753,1720444884832075831),(754,1693419987324936247),(755,77380661420850671200690335),(760,1008924528325951541),(761,4021840609816753848364),(763,4685793756447692437855779306053685),(766,122060220833990),(769,4685936917164583174191),(770,120960709206068),(779,16712081637),(780,88517128921118),(783,140203907539151),(789,140203706294487),(790,1144046262788145326),(793,257522057164172480027539349524),(797,128452537793670347789828144),(801,6287839163020111044943508718927876),(804,17181712603),(807,4685981958111746252841),(810,77380144830929271837294767),(814,314473343821916608937186484265),(817,968375085693034548),(824,139654151798910),(832,8560329705974398599375),(841,126458199482487),(848,100062068400182),(864,67103315980366511281963060),(866,954848892909838389),(867,126454307012661),(879,1720444884026638398),(880,4685968442362444513312),(882,11843354688055209811990),(885,140754602811582),(899,3481897),(900,125906363392052),(901,1787965337157812228),(902,38387564200851427920756767),(904,3318039),(905,115457101795695841719599151),(906,124826276857169123924820030),(908,3137847),(909,1148544913002610895),(910,3547445),(911,257522661737839316826474324009),(912,1080987620057194630),(914,97019248719316160239206408),(917,3383583),(918,3547423),(919,3318049),(920,421971238626495623837783361260723659489286),(921,3252517),(926,12282208308),(927,3449129),(930,3547433),(931,131949516423255),(932,64987511328579828742283317),(933,1783483730447679532),(934,132506520920221),(935,1819512527466643500),(936,1842030525603495980),(938,126035018231867610875183154),(940,3416373),(941,9445881505702074368052),(942,101165607051316),(945,1445725305213214751),(947,38387859407305048609513489),(948,3547447),(949,14094316844858177667134),(954,101166076895284),(955,3547457),(956,12064648055249806393410),(958,3318087),(959,14647097636781151133702),(960,16711950555),(962,12282134580),(966,125358688600164),(967,16712081640),(968,8486515702030119624841),(972,138003474981012),(973,104465886863412),(974,1153051261744619668),(975,950360687451996212),(976,80273342496840),(977,968378385771675814),(981,9372067509461155037237),(983,6288121451133903653367543031586869),(985,38387195256953955764576297),(987,3416421),(990,136905372737588),(992,3449191),(993,3481959),(996,1013411080959991860),(997,32946918338680239438708780),(1001,8486470663285737963668),(1003,127008023134343),(1005,3481969),(1006,123159530881078),(1009,117110337847348),(1012,14295687220),(1015,3449209),(1016,8560329682882506645654),(1021,138001058529332),(1022,4422080338314117699579800034803847),(1023,74959304481358209885454456),(1034,1013397887625887884),(1036,1117020816129425449),(1043,828762947891413044),(1049,1035946126090887302),(1051,117110270623796),(1053,9445746393866707402911),(1054,9150616502530336276532),(1072,118207634505758),(1079,140204444623077),(1086,140751784255693),(1089,7822248237555686367285),(1090,576949578330841125005674414230),(1091,38387859407305048609521695),(1092,125352446599209),(1093,1117012568181407864),(1094,86869539479582),(1096,13208440776058035019846),(1097,4685981958111477760031),(1098,34155954712645874571542550),(1101,123709353918621),(1102,17114800333),(1103,8302003220351229903007),(1105,125908847075461),(1107,8523395679379462021252),(1109,633900262407274879412805566584),(1111,287233222680611878381157646344),(1113,4685981958111276490793),(1114,923326994590113926),(1115,38387896273771601955577897),(1130,136904297742388),(1133,1148541614803312800),(1134,1013428127551504567),(1135,1144037465621373086),(1137,1035944470648766537),(1139,968375087236694163),(1140,136353803935830),(1141,111225861386506744732450857),(1142,1040455223410811063),(1144,1013427574439657558),(1153,945856316234855744563084771390),(1158,299617157098853683939135225864),(1162,1148541615004549255),(1165,117658213859381),(1166,140752254050452),(1167,8523395679379461947524),(1169,1085495068914892964),(1170,38387933167259749374681126),(1172,14942250052158476574726),(1174,4685968447862754172966),(1177,16712081591),(1185,122106193763037307189239840),(1194,262474118076966323544475885574),(1202,126451958202453),(1209,3984960646211910934569),(1214,15436669071),(1218,116558702215221),(1219,8302025743298712567953),(1228,1026942217787015196),(1232,14228070497),(1233,123159665344633),(1239,14430150813),(1240,14228070487),(1243,3383607),(1246,125358553636981),(1247,36574286156372233718849553),(1252,140203572076757),(1253,140202162667679),(1254,3383679),(1258,1067469667436363860),(1259,1013411081899655304),(1261,123709488152735),(1268,933473892936837314568285249577),(1271,15827743316089871400992),(1273,123709488251039),(1274,17181958380),(1275,1720444884563640379),(1276,1720444884831944759),(1277,1062970470016843938),(1278,17114603740),(1280,1396185707164614694),(1281,828750302903599237),(1282,833251701023899676),(1283,81919253839900),(1284,1044961022799618212),(1285,11363739315200122454036),(1287,3137905),(1290,1116974629257904180),(1292,1143996227424780340),(1293,262470492037476332793191841836),(1296,120960709206164),(1300,36574286196931569339588625),(1302,140753663393997),(1308,88517128732700),(1311,299617157098894247123516391441),(1314,10469572661),(1316,3383655),(1317,1144031967324389497),(1318,963886878959804444),(1320,13577312605488242302993),(1321,123159664599136),(1323,17114603733),(1325,1013427026496077981),(1328,17114603739),(1329,101167351889972),(1334,1121512867863625780),(1335,136901613240372),(1336,1121512867863625782),(1337,116560447152182),(1339,14227873879),(1341,1396185707164639270),(1342,968391030087270453),(1355,139654150996065),(1357,10920981453922841731110),(1358,75566719190007527771447444),(1361,79172421296209),(1363,2576106208444534829790038247866390),(1371,8117526747124434444435),(1373,1126024165952250003),(1375,117661972529180),(1376,131951865233461),(1379,828749752678097032),(1381,11437512780696078565407),(1382,1720444884831887391),(1383,131956428636247),(1384,122060220833942),(1386,936835043887792261),(1387,113260906021007),(1390,17181909175),(1391,1080980466318450761),(1393,8302025743298712887456),(1394,16712007863),(1395,314470926191642825358326612016),(1398,139650191056927),(1400,131948912320597),(1401,139650795937950),(1404,1040455223410835663),(1407,117661972742198),(1409,896317493198864519),(1414,15200626083974682902576),(1415,101166278246535),(1417,77380476291299412604788777),(1419,9445746393866908729503),(1420,9445818456958974943392),(1423,101165808402565),(1426,139650191532151),(1428,118211594543254),(1429,126451958226985),(1430,140754267545829),(1431,8855473099851636269140),(1437,131956697145449),(1438,136353804632183),(1448,131951059410985),(1454,123709354033300),(1455,7748766872050815134043690043424806),(1457,1121496923267915924),(1458,131949516365865),(1461,14093884496545103724606),(1463,1144039658134380649),(1464,125352446664809),(1465,1026920778719633462),(1466,1026937271394050132),(1467,8855464092651978825812),(1469,7010555477762455486575),(1471,14362288225),(1472,100066161918015),(1475,140753327792285),(1481,8781690632659889864870),(1485,111225344864159682825822285),(1486,138003139313814),(1489,140204444598494),(1493,1117018059497611305),(1496,1035947775090065607),(1498,137454793007261),(1499,117111747141780),(1502,9150589481488032718968),(1503,74961333861926786544353400),(1511,122060220457095),(1517,122060220211335),(1519,122060220711091),(1521,136347495702613),(1523,1720444884764835899),(1524,1860056470931300383),(1525,108312969494662),(1526,121502477910044),(1528,1035946126090223644),(1529,7932955736241568268447),(1532,116554742816852),(1534,17114734812),(1539,31133566412661804285370376),(1541,1026937827122905220),(1542,1157562007659872340),(1543,140753663467707),(1544,1116979029250982008),(1545,9445858998149767872674),(1546,1121528813736173752),(1549,8412697199442405212308),(1550,139646433157205),(1557,1013431424407486492),(1559,17114800364),(1560,1153054010859290769),(1564,1040449725516660871),(1565,108202698242201285109932073),(1569,15436906723),(1571,31132127499066211769253910),(1575,628941248031114869486241693846),(1584,130307430326404),(1588,14966907031),(1589,16711950520),(1590,123709353918612),(1591,1153058959735431388),(1596,122060220809399),(1598,828750302903672965),(1600,968382783885336742),(1605,101165741252743),(1606,14093884491596093440062),(1607,14093884491596093464607),(1608,1121512867796861012),(1610,119988322814690197361541124),(1611,101165808386183),(1617,123709756727446),(1619,118211795796118),(1624,120960709206212),(1628,107598678099293235598630948),(1629,126450683093077),(1632,120960574963845),(1634,126458065109089),(1639,1144051209650290742),(1640,10920940906132227260433),(1642,125351037247573),(1645,11363649242107862130708),(1650,1396180210076278806),(1651,123709756727450),(1652,981889732597473426),(1653,140202162692255),(1655,125358553464929),(1657,131956831363177),(1658,123709488226439),(1661,136905372737720),(1662,132506520920284),(1664,137454792908957),(1666,137454323204301),(1668,990879889489051781),(1670,138003609215111),(1671,1031448024021835924),(1673,4503234731599910820776388678795406),(1675,17114800312),(1676,2576145827361938038853907807453232),(1678,139646433435745),(1682,108314244595845),(1684,122060220711095),(1685,131957436235919),(1686,14093884489946423287870),(1688,16711950519),(1691,122060220588179),(1692,9187564039927511089359),(1696,139653412757623),(1700,999917325514866823),(1701,122060220833975),(1705,69219231389185426411004063),(1706,1067476821644779680),(1707,14363033721),(1708,88521356574736),(1711,11363865452273706901540),(1717,11437445230550093045801),(1719,120410952949910),(1721,38387195256937462955900969),(1724,963883583311110295),(1726,38387859407305048609513501),(1728,8781690634858375987335),(1730,1157525167309324342),(1732,1085497268072390852),(1733,123709488275652),(1736,139648446742581),(1739,13134604255219359170605),(1740,34156213124698790477242400),(1741,224857241853998),(1742,107598198429891477224464425),(1746,1693419988264484965),(1748,314473344338429959794820833318),(1749,552159645380695914853813379110),(1750,126457663250599),(1755,222108462784558),(1757,88512699531280),(1759,1008892638194090080),(1760,139646433239125),(1763,1144031413340717084),(1764,123705862881296),(1766,107603142445550652047007842),(1770,1144031417434357813),(1772,111225861386506744799559727),(1774,1441185968370737169),(1776,17114800348),(1777,136345281011784),(1781,9150598490336890331256),(1786,136347495620693),(1787,16643711061),(1792,15200626083974682845201),(1799,9445746396616157946041),(1800,140203236532431),(1802,13577375657532561621039),(1808,60150848751903525773131908),(1809,8523220018653901873302),(1815,14093884491596093440031),(1816,76775645027646455489609894),(1820,125354795368501),(1825,1153054010523369634),(1831,1153058958929928349),(1833,1153045214430625949),(1837,122113314206249756928679968),(1840,131956831232041),(1842,14093884491596093382687),(1843,712789),(1851,126459139006569),(1852,1396198906136027189),(1857,14295474323),(1861,141303418437728),(1864,1117014217918627960),(1865,121510330744860),(1867,123709889871900),(1869,1026944424394506444),(1870,136904298897556),(1871,1031441426817859781),(1873,7674732831760427630725),(1879,123155772080181),(1880,72846082648514208632062006),(1887,120960977641668),(1889,100066027552821),(1895,139646433435735),(1902,136905372770529),(1906,544757999374687866886466633860),(1910,100063679012918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2750126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc2c982cd1279 0xc540068af106de 0x2562027c04f17c6 0xa0418ac04f135e) (w 0xece6f0895a86df 0xeec3db8447041d 0x153c40188050746 0x323c165868b0e1a)) (q (w 0xb3443288f7129e 0x255c29781db07ce 0xecc34b800d165e 0x108425f831506de) (w 0x76e4d7804f126e 0x10844ab859d126d 0x13c1b781db135e 0xdb20edc191009f))) (q (q (w 0x83e0278985093e 0xcf41a383f91071 0x211c07c81210506 0x3442482cd01ca) (w 0xa0419b8853109e 0x11445108cc11bc2 0x12fc02781db041e 0x98c16b8304809f)) (q (w 0x21220edc01506ae 0x3c4423420f81e2 0x23e437808e862b 0x6421abc5211aa5) (w 0x2f8c1b7c959135e 0x288419b820e8777 0xc5c2cb420f801a 0x111e24f84208807)))) (q (q (q (w 0x3425f893f041e 0x25447b420f8776 0xecc231c21b08c3 0x12fc06a8a2112ae) (w 0x11d610783bb009e 0xecc5108de11b8d 0x19b403043b382ca 0x118c4ab44898abe)) (q (w 0x118e25f83b3135e 0x3428a8ae511f9 0x12ee19b882e8917 0x1224449848b06ae) (w 0x2427782b70436 0x329c1d18cb1070a 0x288407280f90242 0x5425f84511982))) (q (q (w 0x12fc6f08d911582 0x13c23a8463130a 0x100a004c20f0776 0x69c43144638246) (w 0x19fc246447588c6 0x37021afc12306be 0x37846e044899a2e 0x11d447a448b897e)) (q (w 0x86c15b8893093e 0x20fa23acaf10916 0x242648475093e 0x2610783bb009e) (w 0x25cc6b983eb01b9 0x9f41d986ad14e2 0x28843188c0d1c86 0x37600a84bf01aa))))) (q (q (q (q (w 0x19d449181f10ad5 0x253c4ea85c718de 0x3034721825301ba 0x18c425f80d51442) (w 0x80c53d40dd802a 0xe3447b876103e3 0x16640a98c0d012a 0x37425f83b30c62)) (q (w 0x13c1dd820f0012 0x54c30b894e81bb 0x241dd84bf01ba 0x1e3c2e38e3881bb) (w 0x3543198ec282a7 0x16646588a21070a 0x1bf456e89850a9e 0x13c25f80dd02a6))) (q (q (w 0x376004820f0776 0x94e22f87b314e5 0x3354129899701bd 0x37843c78add0b8e) (w 0x131c26084bf0dfa 0x1ecc11540df86e6 0x1bf41dc815315ba 0x37422f80df1bc2)) (q (w 0x13c1dd820f0012 0x3ec4b74009897e 0x3760f084a6809f 0x37e23387031ca6) (w 0x150428581af0865 0x3ee37c81250a1e 0xd1c4db8e790b99 0x6be1f584cc82a7)))) (q (q (q (w 0x28e40d8876d0a45 0x48c18b846307be 0x59434b821b11f6 0x2401a420f8b3e) (w 0x94e2ff80108457 0x6cc70781bf0021 0x8ac37f878118d6 0x4c093422b897e)) (q (w 0x10fc0084127801a 0x3407d427d8876 0xe1608d801081f7 0x3721c6c78108ce) (w 0x143c07d85411a72 0x86c41c40dd8df2 0x12fc1c640fb909e 0xcdc07d438d806a))) (q (q (w 0x1b1c1c680351a62 0xd406e8d91001a 0xc7463540dd897e 0x8ac01a80dd071b) (w 0xf9471740358012 0x1b4206ec2b70b3e 0x2ed2115cc790cee 0x8ac2fb829f1a1a)) (q (w 0x2b8c65180111aaa 0x14444ed811d0a86 0x72a115c0150366 0x1c044558545087a) (w 0x244bb81b3053f 0x1521d9c035097e 0x304412a825b0496 0x5e40be80c50972)))))) (q (q (q (q (q (w 0xecc25f822b0366 0x72c04485071bd6 0x31601a800912ee 0x1ad42f9854f000d) (w 0x1f5410484e10896 0x180c0a98ae71006 0x262c20d86091c5e 0x1a6c2c68331128e)) (q (w 0x8e402f83350596 0x2a448382a7048e 0x5241e180bb0166 0x26bc4ac80c500fe) (w 0x264c6f580890042 0x13bc0d98165125e 0xd341f185070a1a 0x266c287899f10ea))) (q (q (w 0x72c04583890766 0x244bb84bf0456 0x19dc5da4007806a 0x2f42ff84f10043) (w 0x1c4454d81111302 0xcd4198894312aa 0x27e40c1804d120e 0x11ec26686b50956)) (q (w 0xf8c0b2892f1326 0x183c30881cb0116 0x262c3b8873f0e56 0x66c15d86e10c12) (w 0x20ac6ee876d139a 0x8ac43a834d000e 0x13bc1d9899b097e 0x244bb850f133e)))) (q (q (q (w 0xc4c2a8404d806a 0x27e435a84cc8153 0x1b843b6860f139a 0x134054890706e2) (w 0x1c415819b0576 0x267c1f1808b069a 0x264c277850f0396 0x21d40d98165125e)) (q (w 0x12fc00489770456 0x1e01a83b31336 0x86c4c58c7d0275 0x115c63c8227120e) (w 0x1364cd81b31bd6 0x2c7a05ec8ed0889 0x2f411389071cf2 0x3744c5813b0116))) (q (q (w 0x1dcc4db89cd0fb6 0x1344158ddd0eda 0x21d40b2892f069a 0x150c1d9899b0456) (w 0xd44bb81b3000e 0x267a026c4bf0012 0x6cc02680bd91b6 0x12fc004803512ee)) (q (w 0x5bc03d8b0c809b 0x77402f860902a6 0x3e44c5841b091e 0x241c4cd813b0712) (w 0x339c1e1815b0692 0x10fc03f89470d7a 0x150c21189871bd6 0x2c7c054405f8366))))) (q (q (q (q (w 0x6ba03dc3130246 0x38bc31e84a90a06 0x22c22240a98c12 0x2b8c054898b0276) (w 0x1f6c2aa8103091e 0x1db43b989b7139a 0x20ac0cd82bb06e2 0x24bc4c9834d00be)) (q (w 0x266c115887502ca 0x1c2a184230766 0x13403d8907097e 0xd400489770366) (w 0x25dc25f81b3017a 0x42003c009006a 0x1c040388649049a 0x1360db858a8013))) (q (q (w 0x1e01a80070321 0xd634b860905c5 0x2a6283850d065d 0x5f40a5802f0711) (w 0x3a445fe40bd828a 0x17418540c58c3e 0x1764be83970cfe 0xe0206ec01504c5)) (q (w 0x541eb4111802a 0x5be00a8c1282b7 0x27ea0c1c015123d 0x542eb41af802a) (w 0x8e600a83608413 0x3b92123c0150891 0x547214263802a 0xcbe00a88a685c7)))) (q (q (q (w 0x38821adc01506b5 0x5444f4361802a 0xe5e00a84388703 0x15721d9c01508c9) (w 0x5445a43b9802a 0xf8e00a8a5a87af 0xfea1f2c0150bed 0x5415f43eb802a)) (q (w 0x13740548008802b 0x17602e8192857f 0x1f521fdc0e5074d 0xb2c66d441b87be) (w 0xf7c3ea83f68867 0x18fa1efc6970c12 0x106e30486970836 0xed40a3803d0491))) (q (q (w 0xc1c64083a7058e 0x13423988e70612 0x48c18982150412 0x6b4689805c807b) (w 0x25f469b81231946 0xc4c11f405d9a52 0x28630d80a0847f 0x4ae0ce84f90255)) (q (w 0x5240a280e1074d 0xc261dd8976858f 0xeee3e984590765 0x42608481050e15) (w 0xb0415e85e9035d 0x14f404480bb09c2 0x1fc02f80910396 0x1f542728a511056))))))) (q (q (q (q (q (q (w 0x1ec483860902a6 0x16740c883090366 0x2464a3898b1336 0x6cc04883c9133d) (w 0xa7a048c1910612 0x6440d980bb89ca 0x2461848091053f 0x8ae0c884e50455)) (q (w 0x24c14742c18612 0x17cc059880b03fe 0x367409f80891c5e 0x25642a8888b09de) (w 0x34241dd89870a86 0x108c21584e5135e 0x23ac15c83311056 0x1ed43ea81351bba))) (q (q (w 0x21d41a685cd0eda 0x241c0918ca30582 0x6cc4cf86090436 0x262c2d283090322) (w 0x2444cd82b7128e 0x64418481b30792 0x64418481b30176 0x24e27c8aa68123)) (q (w 0x16f205dcbe312ed 0x1ffa147c3af0a1a 0x28241c482c70482 0x113c44583b50116) (w 0x154c27580cb051e 0x13940d9807b1302 0xb0604882890322 0x30440be802f0295)))) (q (q (q (w 0x6cc28680050276 0x30440108c38805f 0x22c2ff8389028a 0x89c065802f1116) (w 0x64427281b305de 0x8604889810aa6 0xa3c208823d1725 0x1434017867b0a86)) (q (w 0x8f60d98af9075e 0x163c05380990c59 0xed410b80670cf6 0x19e608813f1872) (w 0x10d406e8b7b15cd 0x23422c80d30576 0x91411d882b0146 0x7740be83a700ee))) (q (q (w 0x60c27780670286 0x328c163888b0116 0x267c43a8907068a 0x6cc03d828906ce) (w 0x266c4a382c10b52 0xc2411584e5047a 0x150a033c1910122 0x72c445805f0162)) (q (w 0x8f403383890116 0x2442728289133e 0x17e18481910366 0x6444768227005d) (w 0x1534227402f8122 0x3546088633076a 0xb1405e80910322 0x8411385570716))))) (q (q (q (q (w 0x16dc1b781b305de 0x244144899b128e 0x17c0c884e5005e 0x15fc3d140218612) (w 0xed410f867f0cf6 0x19e0708c1109e2 0x6cc4c085ff0071 0x22c033836f08be)) (q (w 0x241c0918ca31116 0x17c272802f0042 0x64404883090512 0x1dcc6ee882a8073) (w 0xe42d887070a36 0x22c033814300d2 0x241c0918ca31116 0x267c1a6802f0042))) (q (q (w 0x6cc4a384e50512 0x8ac43a80910322 0x266c02f82b70612 0xd6a010c309053e) (w 0xd1c01a402f8c02 0x17642ef817b132e 0x17e4fb80528073 0x2242033c6f102e9)) (q (w 0xa0c1d1810308a6 0x182422883470e92 0x2a426d801080f7 0x34363408b8a1a) (w 0x2461aa8092811b 0xe8c0cb89ef0585 0x211a049cca70292 0x24a03dc33700f6)))) (q (q (q (w 0x2172049cad109de 0x474091812b00f6 0x11446ea407b8126 0x2b04218807a8127) (w 0x11441e6808d0126 0xfa41d382cd000e 0x8418e86af0b22 0x3424f895080f7)) (q (w 0x2184076882e811b 0x36ec0a58149023a 0x18241a38337073e 0x2340958a730127) (w 0x10c41f483a7063a 0x28c24f80948147 0x29e24f895a8147 0x1abc2c880070146))) (q (q (w 0x1ec56f8021063a 0x127c230407b80ae 0x842e7807a8147 0x24a203dc021071a) (w 0x67472d870d084e 0x1db410384f90256 0xd1c0a984430126 0x2912049c59308f6)) (q (w 0xf0c1ef881b0362 0x24ec04988f50246 0xe9c18e894918d6 0x24f42c9894107d2) (w 0x3449f8945059a 0x1c18e807b1a2e 0x6f40ad407b8042 0x341e686c68127)))))) (q (q (q (q (q (w 0x86c6ea40a988a2 0x2b42054c4510152 0x29244e68ca708de 0x10dc42e87d5023a) (w 0x3448488ff0256 0x158c36840b18862 0xd4c13a86791d7e 0x329c59485151606)) (q (w 0x48c18b883315ca 0x398422880a90162 0x86c05340a9801a 0x2a405180a9011a) (w 0x25e41078eae811b 0x236006808d12de 0x276c58b883b1761 0x2a600683da814f))) (q (q (w 0x82053c1ad014d 0x1ec054821b0f56 0x14b41e940a98042 0x2f61bf83708163) (w 0x1582069c1970272 0x5d63ea83371856 0x13bc2a284e51d85 0x34c0ba89cd191a)) (q (w 0x1bfc053885d069a 0x7840068c6b1a62 0x347308609056e 0x5d60458d4a81a7) (w 0x2a405880d3199d 0x1c010807b011a 0x213c4d78ade800f 0x20a2046c975066e)))) (q (q (q (w 0xcdc6ee884f012e 0x78437f80a710e6 0x28044db876d068e 0xb2c00689890406) (w 0x25e010899d00f6 0x23404b8d311209 0x13b2003c021000e 0x18ec3b2408d913a)) (q (w 0x25bc4108d6b086a 0x30bc13585e91b32 0xbfc3038d2b15aa 0x142c0028ba3067a) (w 0x393c0e7808f0dd6 0x17546f08067011a 0xfa435d86f10bce 0xadc00682711cc2))) (q (q (w 0xc5c03387dc800b 0x9c468b86f10baa 0x1132002c005001a 0x1be435684bd0272) (w 0x160068005011b 0x1bc42ea806715bd 0x144ba800d04e2 0xd7c28a8ae4800b)) (q (w 0x2340024067801a 0x1ec010800d000e 0x322c58f87a0800b 0x224c55188630356) (w 0x1c698893a800f 0x23d409183170836 0x39841f489490436 0x251415b800d127e))))) (q (q (q (q (w 0x19dc37885e6800f 0x24fc29288631396 0x19c47a8945001a 0x19c046893a80cf) (w 0x3403d8005000e 0x67406340058042 0x2ca460d400789f2 0x1bf41f88a2c80cf)) (q (w 0x11441c78b29002e 0x1ee0e2811d001a 0x1c1c3e1802919dd 0x1d843b287590f6e) (w 0x29cc1a38cc51ad6 0x171c54b800d011b 0x24cc3c7807b0502 0x1f0c028884680f7))) (q (q (w 0x1d9419a8331066e 0x1b1c76183471ad6 0x80c06c8aca80a3 0x21dc4c188530d3e) (w 0x171c028898d1212 0x1bf41e6878f15ba 0x1ec1408451001a 0x260c576871e80a3)) (q (w 0x26344ad890910ee 0x2b742c885c7011a 0xa0400686fd0f1e 0x19a028c05100f6) (w 0xa8c67d8139027a 0x11440f08edd0e06 0x13c36340678be2 0x37a046c00d00f7)))) (q (q (q (w 0xa44b68e3909ca 0x1d643db87070f86 0xd1c6b587610eca 0x90a047c78f0b8e) (w 0x30c404bc1b70656 0x1d1466888170153 0x23f40eb8d9d0f76 0x23c47d88f511ee)) (q (w 0x2b742c885c7011a 0x14403386fd0f1e 0x2c7c07c408d8502 0x48c18b84031106) (w 0x99c4168909036e 0x75c3a28a4919a2 0x11544c187bb0f6a 0x25e42d2868d1dba))) (q (q (w 0x26344cb894912b6 0x1441408067011a 0x42028c3e9001a 0x9c437b861f033e) (w 0x840028051001a 0x8542758588800b 0x14b415040218aa6 0x1cc03c811080a3)) (q (w 0xc1c16c812880cf 0x1e618984f7042a 0x2ba046c0e501e9 0x2562047c947000a) (w 0x3a41d340af892a 0x13741b140b18466 0x208424c881a81a7 0x14ac02b40d9903e)))))))) (q (q (q (q (q (q (q (w 0x376206fc0050096 0x2da072c7cb0556 0x31aa03fc1b700fe 0x21f448a40b7940a) (w 0x3ec2a5854510a6 0x2124698813d011a 0x3a7463586ff001a 0x399c55f8e97016e)) (q (w 0x37c04780051086 0x126449f40b7866e 0x3d6006896f01bf 0x3641fb8a0f1cc9) (w 0x6c4304859110c6 0x52c4a486af034e 0xc7407883a71a2e 0x2dc16e80f51d06))) (q (q (w 0x3660028057011e 0xd1c17a87191a59 0x36207ac6090596 0x15c04782dd0932) (w 0x69c5b140d9800a 0x23c00680de81f7 0x3c407d40df80ae 0x86c44988f510c6)) (q (w 0x37c02b82b7016e 0x1404782dd01b2 0x3c4378891c81b3 0x2dc06c84e91292) (w 0x23c16e8499011e 0xa2a06cc00500ae 0x3418d80f51a2e 0x1416e8e6708c2)))) (q (q (q (w 0xb1a06fc08f063a 0x40c0858865034e 0x118405b831d01be 0x23c00282dd1cce) (w 0x1e34017818c81bf 0x1aec37889f51626 0x86c292828b10ca 0xc6c4a6846101be)) (q (w 0xb74733800d01b2 0xb745678005011e 0x3a72017c005011e 0x11c49b40d981e2) (w 0x118437f84910966 0x4472785d481bf 0x86c14581250d76 0x11840d9822f01be))) (q (q (w 0x13c37f80d912ae 0x399c017852d09ca 0x23c006800505ba 0x3449f402f816e) (w 0x2e1a06cc08f016f 0xbc2fa808f0dfa 0x2c4a06fc93d107e 0xa9207ac8f50d76)) (q (w 0x23c01787031dba 0x8bc25340fb80ae 0x151428487031ca6 0x144c12b81b30e06) (w 0x23a085c7030366 0x37a088c02f0502 0x1c1c3e18029066e 0x1d843b287590f6e))))) (q (q (q (q (w 0x126408880d91ad6 0x2a5c1a380050096 0x2fe40254029805e 0x24cc47a40d9800a) (w 0x12c01784990052 0xa604780d9000a 0x3ec57f810712a1 0x15c3818add001a)) (q (w 0x23c01780050052 0xa6002804b1cce 0x65443780f51279 0x126405b86f715ba) (w 0xbc01480050096 0xbf402b40d9811e 0x37e017802901b2 0x36402b810b1309))) (q (q (w 0x37c047802f0052 0x16002804b1cce 0x82a014c4a500ad 0x2684002402f825a) (w 0x3660868842811f 0x32c01281f30021 0x265a012c55309d6 0x177c2ed817b0bc6)) (q (w 0x3960728a1a81bf 0x3d647c80d11211 0x3ee4c680d112c1 0x42083c70102d5) (w 0x34443b410b8a0e 0x3444bc411190ce 0x5cc1de412592ba 0xd1c00282bf1d36)))) (q (q (q (w 0xcec235413d88a2 0x362412182948297 0x1c0419d825f0bea 0x636273840882d7) (w 0x29ea027c04f1091 0xbe0028347005e 0x6464b380d11339 0x1ebc0fd84ef1205)) (q (w 0x1fdc3b4834714f6 0x24da0cac7eb139a 0xa2a0d5c9391cce 0xd2c5af41bd8536) (w 0x168c348861303fe 0x24f43a68944838b 0x14ec49c41cf907e 0x24e4068894883bb))) (q (q (w 0x214c068884283e7 0x81e14d895a83ff 0x82e49c85ad12bd 0x39dc0028b3b047e) (w 0x35e403c420f800a 0x57c0e3841712ce 0x25944a840798042 0x48c6518175042f)) (q (w 0x83c03c896f12c2 0x2dc40024079800a 0x33cc0e38938841f 0x1e431885b3041e) (w 0xd9402b4079800a 0xa9c0cb8580838f 0x6ec277854b0c9a 0x44004843d0bf6)))))) (q (q (q (q (q (w 0x19241a380a10486 0x2dcc59d85910e02 0x82c0688b6f00f2 0x39dc0028377000a) (w 0x71c4b341bb800a 0x3e468782968417 0x114406e87d7011a 0x84419d81eb03ca)) (q (w 0x128c00241e58aa6 0x256a108c8f711ea 0x87e0f9821b8946 0x7ac09d85070115) (w 0x22c25189568117 0x79408341eb928a 0x1624303834e820f 0x29ec09681fb0526))) (q (q (w 0x41c0f541e5866a 0x6ec1058057000a 0x24fc15f88e2820f 0x41c4b789611312) (w 0x12083c0050376 0xb1a00dc1070036 0x28241eb81430482 0x113c00883b518d2)) (q (w 0x945f68543051e 0xcdc1fa81b30196 0x24ec06885530b22 0x6c00285b30c62) (w 0x6e0838079041e 0x14083863119e5 0x128c47b401b8036 0x1f5c04681c2804b)))) (q (q (q (w 0x9447a407988a2 0x32e002823f004b 0x40c1d78ca30709 0x1e40658555032a) (w 0x1a943fb876909ee 0x34411f8b250d0e 0x2841c240cb800a 0x32c7458649020f)) (q (w 0x644ab40cb8036 0x1419b884f135e 0x32e03d820b0196 0x1f4501419580ae) (w 0x1f618982c70ade 0xcdc42181bb8366 0x7ae02b832d00ae 0x18c401e85bb0009))) (q (q (w 0x83e0f5807b032a 0x12115c5470009 0x2d4017422f88d2 0xf1409d84ef0662) (w 0xbe2aa81030c62 0x2d640d84a31039 0xf941178a29005e 0x1e419a822b0366)) (q (w 0x2734205803d041e 0x1a943fb87eb0ed2 0x18c400d868700f6 0x1434781eb032a) (w 0x11443eb8720805f 0x18c407d81f30436 0x654017800501a2 0x1fc2017c05703d6))))) (q (q (q (q (w 0x57c71886271af2 0x13ac18982150042 0x2c46ab40218aa6 0xcdc17a88430206) (w 0x1a3c35287f70ed2 0xb2c00d80050d0e 0x258436a802111f2 0x8601780cb0c62)) (q (w 0x27247088a6104a5 0x2584010896b0536 0x842010c02f000a 0x79201ec08b007a) (w 0x2734205803d068e 0x1a943fb87eb0ed2 0x1434780d10d0e 0xbc00d855309d6))) (q (q (w 0x1ec01080cb0c62 0x3ec045821e8037 0x18c401080d10036 0x15c01780050196) (w 0x86002810d0037 0x12017c10d0009 0x8400d803d9362 0x5141fd81488043)) (q (w 0x22e5bf800480f7 0x2dfa058c4a503e5 0x15cc01084a5045a 0x268401040cb800a) (w 0x8600280cb0ae6 0x25ac0458a5712b9 0x191c01540cb805e 0x2a743678d01002a)))) (q (q (q (w 0x153c0e687550d66 0x77c50581550aae 0x2fc0608177074e 0x43c0d38ab70002) (w 0x1a4c1b9868710ce 0x1fb4165802112c2 0xd1c09685550e3a 0x32c53d81fb000a)) (q (w 0x13a407887f70ed2 0xdf2000c733005e 0xf8c44d8e830aee 0x42400f808b12ba) (w 0x36dc3a587110002 0xcd42aa80d90662 0x258c1b98347066e 0x27343fb8769050e))) (q (q (w 0x1fcc06582cb0fd6 0x258449c85a10d4a 0x843498687005e 0x4c440f4001800a) (w 0x25740e3807f12ce 0x1a943f987db0116 0xc4c06586930d0e 0x24e42d080010652)) (q (w 0x14010802f12c2 0x5625080568003 0x4015cd570009 0xbe0688d1c8003) (w 0x114400280d11ba9 0x4f4427407f8002 0x40c3f589cd135e 0x17c43fb87690aaa))))))) (q (q (q (q (q (q (w 0x1a943f5833702a6 0x840688d410d0e 0x423d801b000a 0x12944d7883e817f) (w 0x3060008005066e 0x403f80bf14f9 0x2fe047807f8182 0x3064ab870107f9)) (q (w 0x2c6432484a70a95 0x30425189450e02 0x54c2c381b309ca 0x6c03f87eb00ae) (w 0x1a9423d8337017e 0x40688d410d0e 0x3ac2060c0050042 0x3614324854b049a))) (q (q (w 0xa12065c8fb120a 0x13bc02985430846 0x1c5405c833513ee 0x6cc06586091c5e) (w 0xcdc1a6883909ca 0x1fac4e6840b0036 0x3446a086870d4a 0x23ec002847b0042)) (q (w 0x192405340538002 0x107c19e85cd1b0a 0x217408e81ad0a22 0x1fac06088fb00a6) (w 0x3446a086870d4a 0x2fc00d80050042 0x7ca029c00108f6 0x1fc10f40bf8946)))) (q (q (q (w 0x423d805301a2 0x26bc1ac4053800a 0x401080051342 0x26bc4d0407f866e) (w 0x1fe03f80528183 0x16842ca81cf1275 0x11ec03f801b0b36 0xcdc00280530002)) (q (w 0xaf42b3807480a7 0x3c41b483a10372 0x4a416b88df08e2 0x2c0c0c5818504c6) (w 0x1784594821d0426 0x20cc1fc8d4b194e 0x14b44d0845100f6 0xc4c00280d10042))) (q (q (w 0x1d600080530246 0x9240948af303f1 0xa9c109856512ea 0x20840768dbf147e) (w 0x6c40a38887069a 0x1f40cb821d0366 0x3446a0847b0d0e 0x48c18980050042)) (q (w 0x5fc03a800100a6 0xcdc293858680f7 0xe9a03ec001000a 0x14c09180210f22) (w 0x1f4757407f8002 0x213a03ec07500f6 0xcdc443880d0576 0x65c03e80050d0e))))) (q (q (q (q (w 0xc4c026807f0786 0x3abc00080530246 0x15a03dc07500f6 0x18641e1407d80ea) (w 0x4029807d00fe 0x49203dc07b00ea 0x11ec00280750376 0x7fa03ec0530002)) (q (w 0x1ec03e807f866e 0x1ee000800508f6 0x6c2d081bb1275 0x423d800500ea) (w 0xd62000c07b00a6 0x1ec0108005066e 0x7c442440018002 0x44200dc0011072))) (q (q (w 0x864cb80f5095e 0x14e081855507d9 0x1da40f8833717e1 0x434386a50fee) (w 0x34459283ed000a 0x9b203ac08f000a 0x34425883371ab2 0x23422887f70eee)) (q (w 0x1400086870d4a 0x2b44594814507da 0x2c9422887d7011a 0x1da4029800501a2) (w 0x34459286a50fee 0x1a8c11380050d0e 0x268403a80050002 0x1423d80b1000a)))) (q (q (q (w 0x129441f405380ae 0x344294811f066e 0x62c0314075800a 0x329c6a587d3176e) (w 0x2ca46b78011071e 0x11c2031c12308a2 0xcdc18a83571d26 0x1d403180d519b6)) (q (w 0x1c740008dad0592 0x2ca465387eb139a 0x352c277812308a2 0x35bc0b640638fee) (w 0x18c2e8808d04da 0x1a1c34786a501a2 0x11445948d4b000a 0x15c04780530246))) (q (q (w 0x344017897880a7 0xda2017c053000a 0xc1c18286bf0432 0x1d9a029c27f0da2) (w 0x1554298885d056a 0x1400086870d46 0x1da407c801f0042 0x1fdc0818117023a)) (q (w 0x89c3528145192e 0xdcc34386a3164a 0x14068847b0002 0x8601781b302ca) (w 0x6cc4c3851b0021 0x96c20081ae80c7 0x352425c801704aa 0x18c040801319ea)))))) (q (q (q (q (q (w 0x1394684817d02ee 0x6cc0a18ca30002 0x4e01780210246 0x3e40d984e51a11) (w 0x276c288805b1a6e 0x8409181430026 0x205a009c02f0366 0x1fdc1b984af0ece)) (q (w 0x4343868f0d4a 0x8dc0ea8469000a 0x5c0df870116a2 0x1a40398bdb0a0e) (w 0x6cc35182270292 0x1d140908cf501e2 0x273407c847b0816 0x1a3c35287f70fd6))) (q (q (w 0x3b400280010d0e 0x86017801301c2 0x2d4407887670169 0x328c00b81bf0e02) (w 0x3e40d98cf50242 0x434380e101da 0x140788469000a 0x58c12a824a80b7)) (q (w 0x2cc02a81790132 0x1c0402d827d0112 0x4fc00b84e3037e 0x401085511946) (w 0x4840178cf50366 0x4c07080ed01f2 0x1423d80be8043 0x14068802112b6)))) (q (q (q (w 0x2ed2010c01301e2 0x328c68680171aaa 0x33d409080210a22 0x4c07080ed01f2) (w 0x512009c02f0366 0x12bc6e481d51abe 0xcdc1a688391bba 0x1fdc38e877706e6)) (q (w 0x4343868f0d4a 0x16fc41c4021800a 0x12ec19b834d0042 0x1fdc3b486a3044e) (w 0x1a943f589cd0816 0x1400086870d1e 0x140e185868043 0x5d463081c880ab))) (q (q (w 0x33d436280171b16 0x5e0918ca30016 0x5cc00b808d0b0d 0x15409187eb139a) (w 0x1a3c3528337069a 0x4c01080050d0e 0x4c25d847b005e 0x4c002847b00fe)) (q (w 0x82419b801a802f 0x5c00986a3044e 0x1a943fb8769005e 0x1400086870d1e) (w 0x23b471180a48037 0x19c0c7805d19d2 0x6b400081431a92 0x19fc08e8ca31a6e))))) (q (q (q (q (w 0x2b5a010c51118f2 0x33a40c98bf30832 0x90a02acd37031e 0x58413e8037013a) (w 0x1b14080803100aa 0x31e4651867f0042 0x4c00d847f1a6e 0x14440d6811d13b6)) (q (w 0x4c03f802f002e 0x56a009c00508f6 0x2c7c1c08bdb01c2 0x47428889d7028a) (w 0xcdc060883e802f 0x400285b91276 0x2cac0b588888037 0x4002801b16ca))) (q (q (w 0xebc1f040138026 0x1408688668037 0x4c04540218026 0xbc1f18a52805f) (w 0x14009833701b2 0x1400086a3044e 0x1400989a3005f 0xde009820a8063)) (q (w 0xbc018852d1362 0x10a40724055800a 0x1acc35a83ef085e 0xdec257829d034a) (w 0x282c21981d50e62 0x13943a5872f0efe 0x2afc1988d9b1b6e 0xadc19b820106e2)))) (q (q (q (w 0xcd40f88a7b068e 0x1fac1b989631296 0x1fcc3ed871d0eee 0x292c1ee852d00aa) (w 0xbc146829b0062 0x2cf435287f70ed2 0x434380130d46 0x12740ee4031800a)) (q (w 0xbc01e803080ab 0x4c5bf8056805f 0x91c27f4031800a 0x243401081d706ba) (w 0x4343868f0ece 0x23c40178013000a 0x207c03480590616 0x15bc07c83b30466))) (q (q (w 0xf343cc803f0cfe 0x6cc078889b01d2 0xadc4a584dd005e 0x14b401b80010026) (w 0x3a7c5ae40218062 0x8448d402f98da 0x117c01540218026 0x434010c0130042)) (q (w 0x4c0ee402b800a 0x8424b89368063 0x8424e802b000a 0x16e40184021800a) (w 0x117c00080050042 0x600980051aae 0x137c18885591245 0x36a2002c00103d2))))))))) (q (q (q (q (q (q (q (q (w 0xe8c1f0886309f2 0x24fc1a382030cba 0x2c94302818d11ea 0x2cac252800101a2) (w 0x140688a970027 0x181426a80f70296 0xe6404940058002 0x41ce845101ee)) (q (w 0x15f400280568043 0x171407c40058002 0x3472015c7d7075e 0xffa018c0d10026) (w 0x25e44ba896f0c12 0x15f4002803111f6 0x18140c6802b0042 0x40688451073a))) (q (q (w 0x1600080f70f0a 0xeda010c0010311 0x212421b83470406 0x398441f884f1072) (w 0x426782e48063 0xdc1c48b28806f 0x18141ce818d000a 0xa2002c00108a2)) (q (w 0x774056830f067e 0x4002810d08be 0x40218d00807b 0x9940fd8d80807f) (w 0x26dc303860905e6 0x197c32d876d055e 0x6641a38d7d06e2 0x10c4fe896a8087)))) (q (q (q (w 0xfc421809f10ce 0x11e41dc867b005e 0x55c18f88a30f32 0x259c15b8b7f00ae) (w 0x16e41878329007a 0x77441e8407015a 0x3dc22f86a3021a 0x251a017c001000a)) (q (w 0xf60008311078e 0x12644bb84dd063d 0xc443cf803d059a 0xf600080f703d2) (w 0xfe0008189128d 0x14b411440438932 0x2514459893e80b7 0x33202ec4f30932))) (q (q (w 0x3402e86a10002 0xf601e804300b6 0x133c68b81f705d9 0x3dc22f803d00a2) (w 0x251a01ec0010096 0xf402b85850092 0xbc000804b01ee 0x40c2e64005800a)) (q (w 0x18241a387eb07e6 0xd1c3048d98805f 0x10e0008406807b 0x24fa024c609116d) (w 0x24e2028c1f30af2 0x441f893b081a 0x176000834280b7 0x2352031c0010fd1))))) (q (q (q (q (w 0x36ac4f440678002 0x1a61a385a30406 0x142039c1a11091 0x144d040518a0a) (w 0x1262cf804880eb 0x124101859f1249 0x2f8c4ac407b8c12 0x248a03ac00500ea)) (q (w 0x40f484df0a92 0x15b430b807480fb 0x15ec176407f800a 0x108401e82cc8103) (w 0x24dc64886a3000a 0x46422e403d800a 0x674503881d10ca 0x29b401e81a10346))) (q (q (w 0x1d403f8001000a 0x40028080807b 0xd1c10180b88103 0x3bc0d383d48113) (w 0x1db40448cba8117 0xb3473082b706e2 0x1fc318800d068e 0x1dd2047c075007a)) (q (w 0x1222045c0010116 0xf403a808f099e 0x104c135408f8002 0x24e000852d08b6) (w 0x24c045803110a5 0x133c1668d1707d2 0x1fc3188075001a 0x399c02580010342)))) (q (q (q (w 0x23c01e80750d46 0x1dd407783d48063 0xc4539403d8002 0x399c16e4031800a) (w 0x4188807c80eb 0x20743728ddc80fb 0x123c0e084690206 0x24dc24e842d13b6)) (q (w 0x197427783a30e02 0x1f410185a31b52 0xc44a68207068e 0x305203fc69f000a) (w 0x22e000800514da 0x303c06e861d0531 0x401180050e02 0x24e0028936811f))) (q (q (w 0x256403f808f12a1 0x144ab894d0116 0x412e407f8062 0x26600082788117) (w 0xbb204ec00105d5 0x4071409f8002 0x2b600080f2814b 0xb42059c00101fd)) (q (w 0x416940b58002 0x32e00081ec8183 0x2852066c001140d 0x41cd40d58002) (w 0x386000846c81b3 0x5c2071c00114dd 0x427d40e58002 0x3b6000851c81d3)))))) (q (q (q (q (q (w 0x1fea078c0010ab5 0x412840f38002 0x3fe00083c081f7 0x1812080c0010ad1) (w 0x4331410f8002 0x45e00087088223 0x298a08cc0010e79 0x43ad411f8002)) (q (w 0x4b600087748253 0x2862098c0010eb9 0x43cd413d8002 0x3f600080fc827f) (w 0x3220a1c0010fc5 0x400740c98002 0x51e00081ee801f 0xe5a0a5c001104d))) (q (q (w 0x441b41538002 0x8e000802282ab 0xc3a0abc0010af9 0x4174415b8002) (w 0x576000815c82bf 0xb7a0b0c001099d 0x407741638002 0x3de00080f681df)) (q (w 0x39a043c001010d 0x43e440e78002 0x5ae00086c082cb 0x1ef2035c00100d5) (w 0x40f4416d8002 0x5d6000831082e3 0xb9a067c001019d 0x40f341798002)))) (q (q (q (w 0x76000801c82ff 0x78a0c2c00107d5 0x424341898002 0x64e0008378831f) (w 0x5320cac00106d5 0x40b3414d8002 0x566000815882cf 0x4ba0cec001077d)) (q (w 0x40ec412f8002 0x69600082e48347 0x12da0d7c0010729 0x411841b18002) (w 0x600082d48377 0x6fe0b881750101 0x1f40e0c0191335 0x1a920e4c07f059a))) (q (q (w 0x1a7c34285a300d2 0x6dc22088aa839f 0x2e720eac7010042 0x19bc61d8b2d0746) (w 0x292417882f30206 0x1bc11a873b136e 0x16940ea882b056a 0x15c38081cf128e)) (q (w 0x84101869f068e 0xc403f8e67038e 0x58463541d78392 0x259c0e7899b03b3) (w 0xc40e481d712ea 0x267a0e4c07f1cce 0x399c0108259017e 0x266a0e7c1c900fe))))) (q (q (q (q (w 0x25d40c8899d02ba 0xc473381c9039e 0xc402b41c980fe 0x209404b8cfc839f) (w 0x2cac053886d137e 0x23e3808649011e 0x8c0a3861d01b9 0x1a140474023800a)) (q (w 0x303c76e80231316 0x17d403e87010682 0x1fc0e481cf1cce 0x5d427580808047) (w 0x42c09d407d82e2 0x20607783490a36 0x4742888d090275 0x261c040408f8366))) (q (q (w 0x21cc6ee88290103 0x23e27281b3011e 0x2dac00886b31a09 0x25e12184ef0a0e) (w 0x7c085c1090c85 0x340e041478276 0x1fc0e480231312 0x241c00280248047)) (q (w 0x23ec4828edd00ff 0x4da011c0230062 0x18e435a8135080a 0x22cc02487d50572) (w 0x16dc15b80890c12 0x2f9c0c083248093 0x13440e40898d36 0x1f6c6728a510206)))) (q (q (q (w 0xec440588070ed2 0x2cbc49b802f0d4a 0x1a6c318895119e6 0xd1c0118175039e) (w 0x1f400282cd12b2 0x33cc01786a4826f 0x1a1434d80230c62 0x1f409b8965026e)) (q (w 0x4840d180f8826f 0x15d41d1848f17be 0x323436d84ef0cd2 0x70652489cd0c12) (w 0x20ac0b283890099 0x7043ea8a510393 0x6fc0ca89470b22 0x18240b88175059a))) (q (q (w 0x1f41c6898b0046 0x73c34d8137068e 0x254459783fe80fb 0x1fcc2518050826f) (w 0x1409b86850d4a 0x1a8c23d869b0c62 0x14603e80230b6a 0x262a033c067128d)) (q (w 0x124033413783b2 0x73c01180030aae 0x1440e7813700fa 0xcbc6b780c880a3) (w 0x154c08e85110036 0x2fb4040881a826f 0x218c6be8a29107e 0x1ddc1b88197026e))))))) (q (q (q (q (q (q (w 0x24dc34286a50fee 0x73c34d8031000a 0x16d415b83470c62 0x1c920b8c07d0046) (w 0x1bc21a8ddd0336 0x20440e4195856e 0x6cc0be8083032a 0x18c406685871d2e)) (q (w 0x170c06440cd8946 0x27e465184ef0276 0x1db437289cd0206 0x6646be83710cb6) (w 0x18c42a98005019a 0x3262da82b7068e 0xd1c1f981810dbd 0x73a066c7eb139a))) (q (q (w 0x5c403e80230192 0x4dc23440c980a2 0x3240e78051000a 0x654040882a8193) (w 0x3bc27288150106 0x20e00686310366 0x10ac1c3806d0795 0xc041e78109075a)) (q (w 0x1a6c33686b505ea 0x13bc0a341718b6e 0x1d2c3be817113f2 0x1a6c318874f0ea2) (w 0x51e1a3857308f6 0x74403680850059 0x414084837501b6 0x1ad417a83010562)))) (q (q (q (w 0x26dc3b7869b0cda 0xdc43b987db0eda 0xb615b83470332 0xbd417882cf1929) (w 0x4ec158801f0212 0xb44fc84ef09fa 0x27344db8631028e 0x1f6c3b885830eda)) (q (w 0xd1c0cc83710ee6 0x183c15c402d856e 0x2802036c5b7084a 0x1a6c0fe87130cda) (w 0x2164e689b7068e 0x1b404283330059 0xdc43b687730fb6 0x21d404188510332))) (q (q (w 0x25644c98947026e 0x3400180050192 0xadc1a381cf00a2 0x12b2028c07d0046) (w 0x13f4262844b02a2 0x58400b407d8d6a 0x125c02140178352 0x73c03380510126)) (q (w 0x1d603a83628193 0x14404984971271 0x1403d84208127 0x14404980c900ea) (w 0x355a03dc023000a 0x24e0578051000a 0x1ec02880050086 0xbe44a54043859a))))) (q (q (q (q (w 0x24c03d8051000a 0xc6a049c07b000a 0x3400185570092 0x14403d80430126) (w 0x2562021c0050046 0x4944bb4049840e 0x10c0f9894680a3 0x25a414d896a80f7)) (q (w 0x10c6f180488127 0x344a057c07b000a 0x125405740c992fa 0xd140cc8370815f) (w 0x2060db808081b7 0x122082c0ad0705 0x1ec00280430946 0xe2409c81a280f7))) (q (q (w 0x8e422684bd0252 0x18c42b9850f0dea 0x267c011803100ae 0xa244c541098086) (w 0x15c03d899f0212 0x10c04980310086 0x10c02480af000a 0x7640e74043800a)) (q (w 0x125403340438086 0xb3420a890680f7 0x2be021800511ee 0x35f409a81c501f5) (w 0x27dc30485b5056e 0x139404041098c12 0x27343ed810911fe 0x1fcc41c88171492)))) (q (q (q (w 0x1a946be87670fd6 0x24044838b250d0a 0x242431882b711f6 0x4240718c6a8213) (w 0x41409d40e391f6 0x1fe021807e820b 0xfa400b80c9083d 0x6b403f800d03c2)) (q (w 0x217428889db023a 0x23ec00288f701c6 0x10c47a85b70062 0x241a00bc0af0046) (w 0x1400b802702ba 0x10c47d80230c62 0x17c05c40178062 0x8e4e686090e2a))) (q (q (w 0x10c002801715fd 0x12d2013c167002f 0x32c0ed805305c2 0x64c07c836101b2) (w 0x56c08c856f033a 0x5c23d80b5022e 0x5ba018c259000a 0x6740c98361173a)) (q (w 0x2d408b815b0ade 0x1c04607801708f6 0x155c4ea80310087 0x2562018c00512ae) (w 0xcf405e405389b2 0x7408b856f0376 0x167c15b801708f6 0xc4024805f804e)))))) (q (q (q (q (q (w 0x5c007800512a2 0xc600b8005012a 0x36203fc11f002d 0x5401840af8196) (w 0x25dc5f18030817b 0x9644cf40bd817a 0x1acc17d40c99336 0x34a467a80968197)) (q (w 0x6741b0833d01f2 0x2d408b815b0376 0x1a943f589cd002e 0x1a1402189890b46) (w 0xc400b800f1a82 0x25e36a8027017a 0x2f404b80431335 0x11ec0218190812f))) (q (q (w 0x25c0648097017a 0xdc419e81ba8087 0x16d435287f70eee 0x3c04bcd410d0a) (w 0xadc0188017003a 0x262a05ec6d5004e 0x5c00780bd00be 0xa6c04b405f8086)) (q (w 0x5c00e800f000a 0x9c02182b70062 0x56c05781848087 0x10c02f899f002e) (w 0x56c1b08d288087 0x17e00b80b5022e 0xf64125840f0ff9 0x123c02c81b907a2)))) (q (q (q (w 0x22140a584b515e6 0x6ec0c9815301f2 0x127c2e38944812f 0xc400b805715ca) (w 0x14fc44240318086 0x45c08a819300be 0x2b9400b800f016a 0x9c093805f8d5a)) (q (w 0x10c018801702be 0x45408c80968063 0x3c05a8ae5022e 0x57c03f8027024e) (w 0xc43188017030e 0x5245e7818b0086 0x52c076822500b2 0x3c013812301c2))) (q (q (w 0x17c00b804302be 0x9c021815f024e 0x268c1f3400f802e 0xbbc02e80050926) (w 0x1ec0078057002e 0x6f403a40278d46 0xbbc007805c8063 0x140754043802e)) (q (w 0x3e0218e67001e 0x5c00780050129 0x14013800e800b 0x2c1c740058086) (w 0x1407b84511816 0x3e1f689068017 0x3a00bc4230122 0x5ba007c2a7188e))))) (q (q (q (q (w 0x188406e40278caa 0x9c364865104f6 0x27433c80c1001e 0x12fc36a8aed002e) (w 0x3e00285731032 0x21d42ca80690bc9 0x40c007886b10ba 0x302c020803b0016)) (q (w 0x43c0748175031a 0x15cc228845b01ee 0x302a005c0050d2e 0x1407b845102b2) (w 0x262c014893e801f 0xa46d488f4802f 0xfc0b4882a804f 0x163c2c881fb004e))) (q (q (w 0x13bc30d81750d02 0x2ca409c841d1d46 0x103c228802b01d2 0x43c0c683af0bfa) (w 0x9c33e809c804f 0x17143eb8beb01ee 0x6341d7845101d2 0x9e36a8aed021e)) (q (w 0xae347869b120d 0x12944314027804e 0x116c00b802710ea 0x2e0d289af0016) (w 0x2c4cd80291289 0x2e02980570156 0x5d40c6801b0025 0x34946054013821e)))) (q (q (q (w 0x114407b80e9023a 0x502009c013000a 0x3bc0d3817f0a6e 0x5d408e812d01e2) (w 0x9e00989a0802f 0x6bc08e8bbd15a1 0x2c055802712b2 0x18c4d0400b80ae)) (q (w 0x2cc0bf8098804f 0x9c03189588077 0x3a005c0570016 0x313c568400f82ea) (w 0x9e36a810f08a2 0x23d45c086e50641 0x4c013810310c6 0x2c00782b71756))) (q (q (w 0x2efa009c4a5000a 0x2eac0038875023a 0x241c22881af001e 0x2c00980051302) (w 0x1c4d08958800f 0x3e2003c05711d2 0x18c003400f8242 0x254415b81b08027)) (q (w 0x1fac3bb80b906e2 0x2ddc4a78da50fee 0xcf4347801d0c62 0x48c18381fb0376) (w 0x256400280b502b6 0x2e003800b0026 0x1c00580631295 0x1a005c015000f)))))))) (q (q (q (q (q (w 0x1e005897717c6 0x27c193818901b9 0x56407c80a50202 0x47c0a9848e8017) (w 0x5fc04f401382b6 0x23200ac0e701f2 0xb72013c3070426 0x5e201bc007006e)) (q (w 0x14677403f81de 0x83401f80148083 0x1c16e831d0262 0xfe08e8ac6802b) (w 0x200c1d5807d0ef1 0x13e423b8c8f0e1a 0xfdc40d803f10c6 0x1ea43da87d50722))) (q (q (w 0x153c02281210b9a 0x68434486090b26 0x10c0ac80f88087 0xdb449b8041068e) (w 0xfa400a883f006e 0xc7416e80e5029a 0x64c0054043800e 0x23d4005c12f0376)) (q (w 0x15b41b989410086 0xb7418e820d006e 0xccc50d4043800e 0x201415987c1074a) (w 0x17046468d19040a 0x18242c9854f0d2e 0x11626584c3068e 0xfc2e68e011039)))) (q (q (q (w 0x4aa01fc609023a 0xfc43284f9008a 0xd1c21885931082 0x5340518373093e) (w 0xc74106856d01ca 0x164c02184310072 0xc7410686d50ada 0x1c16e80370082)) (q (w 0xdc0068cc5002a 0x251200ac057000e 0x8428a40378042 0x54002800d01ca) (w 0x14540724007800e 0x80c4964015801a 0x8a400340218c12 0xfe53b80068073))) (q (q (w 0xda020c0051279 0xde01c80070932 0x241a021c15f023d 0x1d1c4cd40458652) (w 0x16633f8c0a80a7 0x17600284ff1301 0x1ed465c81cd013d 0x3449f80f708fa)) (q (w 0x218a02fc499063a 0x20fc03ac163029e 0x14d415989411546 0xea431c8b9b0902) (w 0x13cc3048061006a 0x385418e84990c62 0x126400680f7127e 0x1f6c002863101fa))))) (q (q (q (q (w 0x2014403872d0f82 0x17c32d89f91016 0xd1c177800309e6 0x120403a881a806b) (w 0x1cb43e083a91122 0x1f54405880507ee 0x170423e8c8d040a 0xc31884f30c12)) (q (w 0x6841a3849905de 0x3407b883f127e 0xc7431880fd0932 0x17642f585ed000a) (w 0x10405b8593006a 0x1c01b80390932 0x193c03980c68007 0x3f402080030b56))) (q (q (w 0x18c400384f30932 0x1401c800d006e 0x3dc02186a08007 0xfc01c80070006) (w 0x9c08f400380ae 0x88c4a74007816a 0x257c002800302ae 0x5b44c04027800a)) (q (w 0x14001897f004e 0x54c46e8242804f 0x56c0c9811f05c6 0x17201ac0030e02) (w 0xc013847b03b2 0xde0898144804f 0x71a01cc15712cd 0xc296803902ae)))) (q (q (q (w 0x2400081768073 0x3bc09881b3007a 0x5d4272801700d6 0x4467a80f88003) (w 0x5e08d8159019e 0x5d44ab87010c92 0x19240ba8016807b 0x2c7c29b40178e02)) (q (w 0x6b408e81110292 0x5c00c403f82ea 0x6601c8003007a 0xf638086490631) (w 0x41c38080a91049 0x10638086491bba 0x10408380a710d9 0x1fdc3bb87010c92))) (q (q (w 0x19a43b540418d4a 0x1a3c00f83930276 0x42c3a5401f8b5e 0x35f419c83330552) (w 0x1a943fb8769068e 0x144408240438d1e 0x20a400f804310e6 0x23c42789570442)) (q (w 0xc03480411312 0x1edc3fb8777068e 0x1a943f589cd0fda 0x1a3c01386830b5e) (w 0x1a943f589cd01be 0xdcc36a80190b5e 0xe401386830d1e 0x66001852d0416))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123709487816744),(1,1835135),(2,229),(3,959367887981821992),(4,1085491220154384599),(5,118209849516072),(6,2040039),(7,118207634620548),(8,14631420108),(9,122060220588182),(10,136905305653289),(11,132506252402728),(12,572023680646430775),(13,127008023109791),(14,1499169),(16,4685981958661636284457),(17,4605276766547374628054011181810652855889395752),(18,116560447348790),(19,8523743332),(20,15033376841),(21,136351656697975),(22,1416186773462248073627955612304347741468908541204819599389),(23,113949191170649776886439991),(24,117661972283477),(26,132505581052031),(27,828750303037915176),(29,959367887646138408),(30,1085491219684491424),(31,123709487833128),(34,136353804632118),(35,1026944424460492855),(36,136353669955668),(37,14362280022),(38,1013411081295634472),(39,126450683084828),(40,1117015861346697302),(41,136355548889175),(42,117655865057364),(43,1835104),(44,1026937825042530436),(45,959319502960001052),(49,1745079),(50,123709890871409),(51,15100477512),(54,13577375657530615210025),(56,132506252460237),(59,9195020328),(60,127008694264021),(62,15385156564659925671965),(64,72544072586070681162326161),(65,38386022452811939114803733983385690143),(66,15237582624162864029737),(67,120960574750853),(68,945879886451068626500392853535),(69,12349489316),(70,14295408774),(73,1117010369560166486),(77,633902377990588242012545933494),(78,11946721428),(79,12349374612),(80,9445818460258180980943),(86,1220741),(88,69277353517142),(90,1499315),(93,136354475212885),(95,69277353427029),(97,124259512541362),(98,9408956502805040504952),(101,42540387346686257735747030336429523006),(102,13909417049206508757023),(103,1507475),(104,17114521721),(105,1117016417478819960),(106,136349442048084),(107,279807395833728110513388634141),(108,12349530276),(109,1441182120549802013),(111,210023767433302),(113,42207350034880194365474715789076799519),(121,16845832340),(122,819724409534857270),(123,1745045),(124,9798992004),(125,477413449425846300),(127,12349489285),(134,14295179351),(135,14765711573),(136,118209849327763),(138,12282159236),(140,1499293),(141,16175079629),(143,12349530260),(148,1153061707239022750),(157,1080990919061856388),(158,139647976980564),(159,12752183455),(161,14295695538),(165,101167352037526),(169,13356163221),(170,14295687332),(171,15101255893),(172,12349120552),(173,1515703),(174,17114800353),(175,16711622839),(178,123707407343749),(181,8191322751509583896724),(182,16712081633),(185,115461677007078480159907902),(186,1515560),(189,7181353014),(193,1040453574142902404),(196,11611185192),(199,17114800369),(200,1080933187922559062),(206,12349530259),(207,17181958349),(210,14430150840),(213,14363033672),(218,140203907621079),(225,123709488275604),(228,74961702819315261137813520),(229,9150598493086072537208),(234,1085491219684008056),(236,2040033),(238,117655865032776),(249,69277353427016),(250,1026915284114505769),(251,139649050722388),(261,117655261151318),(265,100616522227752),(266,127005875298344),(267,126458065264742),(272,1441185968370720785),(289,15101305038),(295,140203907539134),(304,136354475974743),(308,140202833780884),(311,132506252386463),(313,137454054793377),(314,131956228137166),(324,140203236532439),(328,140200551833772),(333,17114497145),(365,117661972430864),(378,1396185707164614678),(379,13577312604388730675217),(382,140203907621077),(390,77077876473541264194330806),(393,12416639016),(398,16711622696),(401,1026944424460599351),(404,117659958976566),(424,34897321296803696484846055595743661010020081106975),(433,136353804877944),(441,67),(452,1117010915222388856),(454,16711950376),(503,111230399767436786257231905),(505,1697926885889466390),(506,1080949680596918300),(528,116556286443604),(547,954829098546110537),(557,86871888371745),(564,116558836736030),(577,140203907727575),(578,140202833797303),(616,17114603726),(650,1080992019110461481),(743,17114800168),(750,74960116151608251987828777),(783,140203907539151),(789,140203706294487),(824,139654151798910),(909,1148544913002610895),(945,1445725305213214751),(948,3547447),(955,3547457),(974,1153051261744619668),(987,3416421),(1005,3481969),(1015,3449209),(1091,38387859407305048609521695),(1094,86869539479582),(1098,34155954712645874571542550),(1111,287233222680611878381157646344),(1228,1026942217787015196),(1239,14430150813),(1246,125358553636981),(1247,36574286156372233718849553),(1254,3383679),(1273,123709488251039),(1300,36574286196931569339588625),(1311,299617157098894247123516391441),(1318,963886878959804444),(1320,13577312605488242302993),(1323,17114603733),(1355,139654150996065),(1373,1126024165952250003),(1382,1720444884831887391),(1407,117661972742198),(1415,101166278246535),(1428,118211594543254),(1464,125352446664809),(1465,1026920778719633462),(1466,1026937271394050132),(1471,14362288225),(1486,138003139313814),(1493,1117018059497611305),(1524,1860056470931300383),(1539,31133566412661804285370376),(1550,139646433157205),(1560,1153054010859290769),(1569,15436906723),(1584,130307430326404),(1589,16711950520),(1590,123709353918612),(1653,140202162692255),(1707,14363033721),(1726,38387859407305048609513501),(1739,13134604255219359170605),(1746,1693419988264484965),(1764,123705862881296),(1766,107603142445550652047007842),(1774,1441185968370737169),(1786,136347495620693),(1787,16643711061),(1843,712789),(1895,139646433435735),(1910,100063679012918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2750126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x241200fc0170005 0x7e0ba801f0016 0x205c0db811b0079 0x1fdc3bb834d1bba) (w 0xc01a868f0d4a 0x6b4038803c8073 0xd401c885d0a22 0x2c3c07c40398006)) (q (w 0x52c5ce80ad04e6 0x47c0ce81530026 0x2414091815b0027 0x16bc34180030072) (w 0x32c3664039804e 0x7a020c0030e02 0x14b410580190072 0x5c4cd40198006))) (q (q (w 0x4cc2474017871a 0x301c0e683a302d6 0xf4050898b115e 0x1c0400480710486) (w 0x55c0b689590d12 0x2408d81ca8013 0xad44a3838b00de 0x5b40ea89591056)) (q (w 0xd4483800302ae 0xc00b81d91336 0x544cd4009804e 0x64004804a802f) (w 0x661c481828013 0x1a943f58be91119 0x2434c80270d06 0x1b346e680d8803f)))) (q (q (q (w 0x2b3435986690e02 0x7c776806310ca 0x1fb43db8003092e 0x1a0c35287eb139a) (w 0x7e0048699004e 0xd60d680f7006d 0x355a01bc47b00a9 0xc23d801f006a)) (q (w 0x2dd201ac00902ea 0xd40028497021a 0x21c63040358012 0x1c040698c6d0f3a) (w 0xc00280f702ea 0x37dc004403988f6 0xd4004803912b2 0x241c0238946806b))) (q (q (w 0x11ec02381aa8073 0xf60028003021a 0x11040fa82770081 0xa9c16d80ff0116) (w 0x11ec00183710442 0x1a6435287f70eee 0x4fa020c005021a 0x7c5268041067a)) (q (w 0x2d40ad801d0232 0x11ec086803d0652 0x2401386830b5e 0x1d8c483401d806a) (w 0x20ac031834d1bba 0xd8c1378c3110ea 0x11ec001870101a6 0x5b400e80350012))))) (q (q (q (q (w 0x11c57f401d8006 0x14c004401f800a 0x2600181d9003a 0x26f4352401d8042) (w 0x40c0264021800a 0x28fc01783f3103e 0x182400186831b4a 0x16a013c0090b26)) (q (w 0x142968157008e 0x26fc0408822805f 0x26044cc8847137a 0x18c4001852d12be) (w 0xd600280091756 0xd44337818105e9 0x22407d81d31b2e 0x1edc4e680850bb6))) (q (q (w 0x1fb43f580cd0ed2 0x1a0c6d288870fee 0xf600482b7069a 0x214403380830095) (w 0x13c0178035007a 0xdcc001852d003a 0x140048bab069a 0x55c07188f6806b)) (q (w 0x1b545d5803511f2 0xac00480030a5a 0x44234035800a 0x24e201ec00512be) (w 0x3c026401f803e 0x3724406811102ca 0x21441fa86831452 0x18c4017801f0002)))) (q (q (q (w 0xc01e81750012 0x23e40008838803f 0x60018035003e 0x3a00fc0050645) (w 0x208c0b2804d019e 0x26044de8b71147e 0xc0ba834d0012 0x1ddc06d400f800a)) (q (w 0xbe52882bb0fbe 0x182401380670392 0x5d40cc834d0012 0x9cc09d40278006) (w 0x1340b98149104a 0x56407c812100ee 0x28fc3f589cd019e 0x2431886831b4a))) (q (q (w 0xd60018175069a 0x1f43ed80d705ed 0x1844307876f0ee6 0x2415d802f01b6) (w 0xd421080670392 0x3c0ba8373004e 0x664001801f02ae 0x169c2d48066804f)) (q (w 0x240ab800f004e 0x3e001801f0332 0x1fac19c82ad0045 0x1a0c6d280351afa) (w 0x23f447c890716e6 0xac004800f02f6 0x3e0028199069a 0x262c033806d0059)))))) (q (q (q (q (q (w 0xc0ab80210842 0x1f6c3b887ef06e6 0x2145d5801d0ee6 0xadc1b883330eda) (w 0x140cc8009069a 0x241a011c003003e 0x37c01188fd1b4a 0x1db43b889cd0fde)) (q (w 0x3c5d582b706e2 0x1b541a680010332 0x6002802b0012 0x219c43a815708d1) (w 0x272000c0010006 0x2b42ee867f0066 0x108c1f7400f93e6 0x85c00d80650a86))) (q (q (w 0x27343ed837102e6 0x1fdc3f587f30eee 0x6b428883470042 0x2415b811d02ae) (w 0xc00f803f003a 0x262c00780188037 0x4745d5801d0036 0xac00481ad007e)) (q (w 0x14001801f0a22 0x55c01240018002 0xc00088f9120e 0xc09180128003) (w 0x18c6ab400982b6 0x2402580010012 0x600181d90002 0x260008497006d)))) (q (q (q (w 0x24000847b0071 0xc0ec80050006 0x399c4ac8063001f 0x1a000c0090002) (w 0xc4c05a803b022a 0x57c6358002800f 0x267a000c00f0002 0x4025899b018a)) (q (w 0x2605880568007 0x4f40e1400f8002 0x117c0078a5712d6 0x694025400f8002) (w 0x984007c175001e 0x43406a899f04d2 0x3e000845f001e 0x5d40a1815900b1))) (q (q (w 0x399c05f4013800a 0x66000800f0092 0x1b9c00881290185 0x93c379861f033e) (w 0xc3402840118906 0x310c0088947093e 0x4002899f0ae6 0x4401f80ba8023)) (q (w 0x1240188e670032 0x24a007c001001e 0x418980070016 0x3e40798aba8017) (w 0x1c24b80488023 0x1e000800f0016 0x362005c08d0021 0x84c18182910312))))) (q (q (q (q (w 0xc4c05a803b0016 0x12424280ba8017 0x267c2b98c430016 0x140008007001e) (w 0x3c4cf800b0126 0x400385731886 0x2c0248df5000a 0x310c0078007133e)) (q (w 0x1e00280010ae6 0x2600080790011 0x263400480bf0091 0x26000896b000e) (w 0x2600480011d9d 0x23e40f9801f0051 0x2e000800901a2 0x24005810d0535))) (q (q (w 0x2e07b80128013 0x240038947088e 0x3c1448050801f 0x25a4003898b133e) (w 0x251c24a80010012 0x1c004800b0842 0xc4c0ac81148013 0x2d44c58215060e)) (q (w 0x1c00c80090626 0x127c1c68978800f 0x12c4a481a512b6 0x4003831d0d46) (w 0x7dc09e809e8013 0x30740008007063a 0x1c2e780010012 0x260008948800f)))) (q (q (q (w 0x44bc8a971339 0x3e24d89468017 0x251c008c00103e5 0x4c00780568027) (w 0x3c0c78944801f 0x3440ee400b8016 0x2c004c0670012 0x3e00086708017)) (q (w 0xa009c0290015 0x4c0c780570932 0x122001c00f0016 0xc000895b031e) (w 0x140c880168007 0x2c24c8001000e 0x25aa001c00312ea 0x267a007c00102ae))) (q (q (w 0x256c007849d02da 0x3e00080030016 0xbf4000815d0091 0x552007c003001e) (w 0x4e000895b03ee 0x3437c85150d51 0x642006c007000a 0x2674006899b093a)) (q (w 0x4001800b001e 0x15c24d80108007 0x1400a89468017 0xc318800b000e) (w 0xa44cf40098012 0x2dfa005c0010012 0x40c44a400d81a2 0x1c6c59483451316))))))) (q (q (q (q (w 0x33ac22d827510ea 0x25a422889af021e 0x360038631001a 0x400680f5120d) (w 0xc02b800b0932 0xc31880150012 0x2e0318007000a 0x18c400580150091)) (q (w 0x400280070006 0x1402380448017 0x124005800902ae 0x295c00940098002) (w 0x400580490012 0x1400a80068013 0xe00480030c62 0x125c0f9400988be))) (q (q (w 0x128c0018001133e 0x2e0018001133e 0x24005829b128d 0x2c14d80ba801b) (w 0x26a007c0090006 0x1bd431584d10c46 0x46002800b001e 0x4400581b5001d)) (q (w 0x2e007800b090a 0x3400584950125 0xe00080090006 0x25e2004c001152d) (w 0x54000800902da 0x600280070006 0x6000818f0005 0x1c00080150005)))) (w 0xa 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h32 h44 h64 h76 h100 h122 h123 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2750126 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,(R u1 Z5 1),(R u1 Z5 1)⟩,Z944,(R u101 Z1941 101),(R u126 Z2797 126)⟩,⟨⟨(R Z190 u100 100),Z3985,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1131 21),(R u44 Z2179 44),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z510,Z4059,Z510,Z510⟩,Z1381,Z2401,(R u126 Z3304 126)⟩,⟨⟨Z731,Z4145,Z731,Z731⟩,(R u101 (R u65 Z1703 65) 101),Z2630,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3909,(R u1 Z37 1),(R u1 Z37 1)⟩,Z983,Z2009,Z2842⟩,⟨⟨(R Z347 u69 69),Z4003,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1170 85),(R u44 Z2235 44),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z547 76),Z4090,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1447,Z2426,Z3357⟩,⟨(R u32 Z793 32),(R Z1761 u100 100),Z2655,Z3735⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3950,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,Z2057,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z421 1),Z4023,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1220,Z2330,(R u121 Z3143 121)⟩,⟨⟨(R u76 Z612 76),(R Z4108 u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,(R u32 Z1557 32),(R Z2482 u108 108),Z3512⟩,⟨(R u21 (R u1 Z847 1) 21),Z1825,Z2678,Z3787⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3968,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1073 85),(R u44 Z2118 44),(R u57 Z2919 57)⟩,⟨⟨(R u76 Z486 76),Z4041,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1312 u28 28),(R u126 Z2369 126),(R Z3236 u64 64)⟩,⟨⟨(R Z669 u69 69),Z4126,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1599,Z2567,Z3574⟩,⟨Z908,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2736 85) 101),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3885,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z957,(R u37 Z1970 37),Z2811⟩,⟨⟨Z288,Z3991,Z288,Z288⟩,(R u21 Z1142 21),(R (R Z2217 u108 108) u123 123),(R u57 Z2954 57)⟩,⟨⟨Z529,Z4064,Z529,Z529⟩,(R Z1392 u123 123),Z2411,Z3319⟩,⟨⟨Z756,Z4150,Z756,Z756⟩,Z1724,(R Z2642 u123 123),Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3914,(R u1 Z44 1),(R u1 Z44 1)⟩,Z990,Z2021,Z2853⟩,⟨⟨(R Z352 u69 69),Z4008,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u32 Z1187 32),(R u37 Z2278 37),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z555,Z4094,Z555,Z555⟩,(R u85 Z1488 85),Z2432,Z3428⟩,⟨Z807,Z1782,Z2659,Z3758⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3954,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1036,(R u57 Z2067 57),Z2897⟩,⟨⟨(R u65 Z441 65),Z4027,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1235,Z2342,(R u126 Z3198 126)⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4113 u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,(R u32 Z1561 32),(R Z2486 u108 108),Z3519⟩,⟨(R u85 (R u65 Z873 65) 85),(R u44 Z1836 44),Z2686,Z3810⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,(R u21 Z1080 21),Z2142,(R u57 Z2923 57)⟩,⟨⟨Z492,Z4045,Z492,Z492⟩,(R Z1338 u122 122),(R u126 Z2374 126),(R Z3258 u123 123)⟩,⟨⟨(R u30 Z687 30),Z4130,(R u30 Z687 30),(R u30 Z687 30)⟩,(R Z1603 u96 96),Z2586,Z3579⟩,⟨Z924,(R u37 Z1911 37),Z2753,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3898,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u101 Z1987 101),Z2815⟩,⟨⟨(R Z298 u69 69),Z3995,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1156 85),(R Z2222 u123 123),(R u57 Z3001 57)⟩,⟨⟨(R Z536 u12 12),Z4082,(R Z536 u12 12),(R Z536 u12 12)⟩,Z1424,Z2415,Z3326⟩,⟨⟨Z773,Z4155,Z773,Z773⟩,Z1729,Z2647,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3941,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1011 u28 28),Z2028,Z2859⟩,⟨⟨Z400,Z4012,Z400,Z400⟩,Z1195,(R u101 Z2310 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z564,Z4098,Z564,Z564⟩,(R u32 (R u30 Z1501 30) 32),(R u44 Z2442 44),Z3488⟩,⟨(R u76 Z814 76),Z1809,Z2663,Z3764⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u121 Z2093 121),Z2908⟩,⟨⟨(R u65 Z450 65),Z4031,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1265 121),(R u126 Z2358 126),(R u126 (R (R Z3209 u94 94) u122 122) 126)⟩,⟨⟨Z622,Z4117,Z622,Z622⟩,Z1569,Z2511,Z3525⟩,⟨Z895,(R u101 Z1889 101),(R Z2697 u100 100),Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3976,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u85 Z1103 85),(R (R Z2164 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z498 76),Z4051,(R u76 Z498 76),(R u76 Z498 76)⟩,(R Z1362 u28 28),Z2385,(R u126 Z3291 126)⟩,⟨⟨Z712,Z4135,Z712,Z712⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2592 u122 122),Z3616⟩,⟨Z930,(R u101 Z1932 101),(R Z2777 u62 62),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3904,(R u65 Z31 65),(R u65 Z31 65)⟩,Z979,(R u101 Z1997 101),Z2837⟩,⟨⟨Z332,Z3999,Z332,Z332⟩,(R u85 Z1166 85),(R u44 Z2228 44),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z543 76),Z4086,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u76 Z1434 76),Z2420,Z3333⟩,⟨⟨(R u32 Z780 32),Z4161,(R u32 Z780 32),(R u32 Z780 32)⟩,Z1756,Z2651,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3945,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,Z2045,(R Z2881 u64 64)⟩,⟨⟨Z404,Z4018,Z404,Z404⟩,Z1201,(R u101 Z2317 101),(R u57 Z3124 57)⟩,⟨⟨(R u76 Z597 76),(R Z4104 u100 100),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u32 (R u30 Z1514 30) 32),Z2464,Z3501⟩,⟨(R Z827 u96 96),(R Z1814 u100 100),Z2667,Z3780⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1065 85),(R u121 Z2106 121),(R u57 Z2914 57)⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u121 Z1277 121),(R u126 Z2365 126),(R Z3232 u64 64)⟩,⟨⟨Z650,Z4121,Z650,Z650⟩,Z1592,Z2560,Z3564⟩,⟨Z899,(R u101 Z1895 101),(R u37 (R u21 Z2710 21) 37),Z3828⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3981,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1112 85),(R (R Z2169 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z502,Z4055,Z502,Z502⟩,(R Z1366 u28 28),Z2392,Z3296⟩,⟨⟨(R Z721 u94 94),Z4140,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u37 (R u1 Z1677 1) 37),Z2618,Z3620⟩,⟨Z934,(R u101 Z1937 101),Z2792,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,Z945,Z1958,Z2798⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,(R u21 Z1133 21),Z2196,(R u57 Z2948 57)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,(R Z1389 u123 123),Z2402,Z3307⟩,⟨⟨Z747,Z4147,Z747,Z747⟩,(R u101 (R u65 Z1704 65) 101),Z2636,Z3654⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3910,(R u1 Z38 1),(R u1 Z38 1)⟩,Z984,Z2011,Z2849⟩,⟨⟨(R Z348 u69 69),Z4004,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1171 85),(R u44 Z2237 44),Z3052⟩,⟨⟨(R u76 Z548 76),Z4091,(R u76 Z548 76),(R u76 Z548 76)⟩,(R u30 (R u21 Z1449 21) 30),Z2427,Z3384⟩,⟨(R u32 Z797 32),Z1765,Z2656,Z3746⟩⟩,⟨⟨⟨Z87,Z3951,Z87,Z87⟩,Z1031,(R Z2058 u100 100),Z2886⟩,⟨⟨(R u65 Z434 65),Z4024,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1221,Z2333,(R u121 Z3144 121)⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4109 u100 100),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,(R u32 Z1558 32),(R Z2483 u108 108),Z3514⟩,⟨(R u21 (R u1 Z849 1) 21),(R u44 Z1827 44),Z2680,Z3789⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3969 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z2128 44),(R u57 Z2920 57)⟩,⟨⟨(R u76 Z488 76),Z4042,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1328,Z2370,Z3247⟩,⟨⟨(R Z670 u69 69),Z4127,(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1600 u96 96),Z2579,Z3575⟩,⟨Z920,Z1905,(R u101 (R u85 Z2742 85) 101),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R u65 Z19 65),(R u65 Z19 65)⟩,Z959,(R u37 Z1972 37),Z2812⟩,⟨⟨Z291,Z3992,Z291,Z291⟩,(R u21 Z1143 21),(R (R Z2219 u108 108) u123 123),(R u57 Z2955 57)⟩,⟨⟨Z531,(R Z4079 u100 100),Z531,Z531⟩,(R Z1393 u123 123),Z2412,Z3321⟩,⟨⟨Z760,Z4151,Z760,Z760⟩,Z1726,(R Z2644 u123 123),Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,Z992,Z2023,Z2855⟩,⟨⟨Z378,Z4009,Z378,Z378⟩,Z1189,(R u37 Z2285 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,(R u85 Z1490 85),Z2434,Z3460⟩,⟨(R u76 Z808 76),Z1787,Z2660,Z3761⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3955,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1038,(R u57 Z2070 57),Z2902⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1239 57),Z2344,(R u126 (R Z3205 u122 122) 126)⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4114,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,(R u32 Z1562 32),(R Z2487 u108 108),Z3521⟩,⟨(R u85 (R u65 Z875 65) 85),Z1841,Z2688,Z3816⟩⟩,⟨⟨⟨Z151,Z3973,Z151,Z151⟩,(R u30 (R u21 Z1081 21) 30),Z2148,(R u57 Z2924 57)⟩,⟨⟨Z495,Z4046,Z495,Z495⟩,(R (R Z1339 u94 94) u122 122),(R u126 Z2375 126),(R Z3259 u123 123)⟩,⟨⟨(R u30 Z688 30),Z4132,(R u30 Z688 30),(R u30 Z688 30)⟩,(R Z1604 u96 96),(R Z2588 u122 122),Z3602⟩,⟨Z925,(R u37 Z1913 37),Z2765,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3900,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u101 Z1988 101),Z2824⟩,⟨⟨Z300,Z3996,Z300,Z300⟩,(R u85 Z1157 85),(R u44 Z2224 44),(R u57 Z3002 57)⟩,⟨⟨(R u76 Z539 76),Z4083,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u76 Z1428 76),Z2416,Z3327⟩,⟨⟨Z775,Z4156,Z775,Z775⟩,Z1732,Z2648,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1013 u28 28),Z2029,Z2863⟩,⟨⟨Z401,Z4015,Z401,Z401⟩,(R u32 Z1197 32),(R u101 Z2311 101),Z3105⟩,⟨⟨(R u76 Z592 76),Z4101,(R u76 Z592 76),(R u76 Z592 76)⟩,(R u32 (R u30 Z1503 30) 32),(R u44 Z2446 44),Z3491⟩,⟨(R u76 Z816 76),Z1810,Z2664,Z3774⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u121 Z2096 121),Z2909⟩,⟨⟨Z455,Z4033,Z455,Z455⟩,(R u121 Z1268 121),Z2359,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z645,Z4118,Z645,Z645⟩,Z1571,(R u121 Z2516 121),Z3540⟩,⟨Z896,(R u101 Z1890 101),(R Z2698 u100 100),Z3825⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3977,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1105 85),(R (R Z2166 u108 108) u122 122),(R u57 Z2929 57)⟩,⟨⟨(R u76 Z499 76),Z4052,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1363 u28 28),Z2388,(R u126 Z3292 126)⟩,⟨⟨Z715,Z4136,Z715,Z715⟩,Z1659,Z2594,Z3617⟩,⟨Z931,(R u101 Z1933 101),(R Z2778 u62 62),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3906 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u101 Z1998 101),Z2838⟩,⟨⟨Z333,Z4000,Z333,Z333⟩,(R u85 Z1167 85),(R u44 Z2229 44),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z544 76),Z4087,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u76 Z1436 76),Z2421,Z3337⟩,⟨⟨(R u32 Z785 32),Z4162,(R u32 Z785 32),(R u32 Z785 32)⟩,Z1757,Z2652,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3947,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1023,Z2046,Z2882⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R u32 Z1202 32),(R u101 Z2320 101),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨(R u76 Z599 76),(R Z4105 u100 100),(R u76 Z599 76),(R u76 Z599 76)⟩,(R (R u30 Z1525 30) u62 62),Z2465,Z3508⟩,⟨Z830,(R u44 Z1820 44),Z2674,Z3783⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u121 Z2109 121),(R u57 Z2915 57)⟩,⟨⟨Z477,(R Z4038 u100 100),Z477,Z477⟩,(R u121 Z1280 121),Z2366,(R Z3233 u64 64)⟩,⟨⟨Z651,Z4123,Z651,Z651⟩,Z1595,Z2562,Z3568⟩,⟨Z901,(R u101 Z1896 101),(R u37 (R u21 Z2716 21) 37),Z3829⟩⟩,⟨⟨⟨Z179,Z3982,Z179,Z179⟩,(R Z1128 u94 94),Z2170,(R u121 Z2942 121)⟩,⟨⟨Z503,Z4056,Z503,Z503⟩,Z1367,Z2394,Z3298⟩,⟨⟨(R Z722 u94 94),Z4141,(R Z722 u94 94),(R Z722 u94 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2619,Z3632⟩,⟨Z936,(R u101 Z1938 101),(R u126 Z2793 126),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,Z954,(R u37 Z1960 37),Z2802⟩,⟨⟨Z264,Z3989,Z264,Z264⟩,(R u21 Z1140 21),Z2211,(R u57 Z2949 57)⟩,⟨⟨Z524,Z4061,Z524,Z524⟩,(R Z1390 u123 123),Z2404,Z3317⟩,⟨⟨Z748,Z4148,Z748,Z748⟩,Z1712,Z2639,Z3656⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3911,(R u1 Z39 1),(R u1 Z39 1)⟩,Z985,Z2017,Z2850⟩,⟨⟨(R Z349 u69 69),Z4006,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1180,(R u44 Z2240 44),(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R u30 (R u21 Z1452 21) 30),Z2428,Z3395⟩,⟨(R Z799 u12 12),Z1771,Z2657,Z3752⟩⟩,⟨⟨⟨Z88,Z3952,Z88,Z88⟩,Z1032,(R Z2060 u100 100),Z2887⟩,⟨⟨(R u65 Z437 65),Z4025,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u96 96),Z2336,(R u121 Z3150 121)⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4110 u100 100),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,(R u32 Z1559 32),(R Z2484 u108 108),Z3515⟩,⟨(R u85 (R u65 Z862 65) 85),Z1831,Z2682,Z3791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3970,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1076,(R u44 Z2130 44),(R u57 Z2921 57)⟩,⟨⟨(R u76 Z489 76),Z4043,(R u76 Z489 76),(R u76 Z489 76)⟩,(R (R Z1336 u94 94) u122 122),(R u126 Z2371 126),Z3252⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,(R Z1601 u96 96),Z2580,Z3577⟩,⟨Z922,(R u37 Z1907 37),(R u101 (R u85 Z2745 85) 101),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3896,(R u65 Z21 65),(R u65 Z21 65)⟩,Z962,(R u101 Z1985 101),Z2813⟩,⟨⟨Z293,(R Z3993 u100 100),Z293,Z293⟩,(R u21 Z1144 21),(R (R Z2220 u108 108) u123 123),(R u57 Z2956 57)⟩,⟨⟨Z532,(R Z4080 u100 100),Z532,Z532⟩,Z1422,Z2413,Z3322⟩,⟨⟨Z771,Z4153,Z771,Z771⟩,Z1727,(R Z2645 u123 123),Z3665⟩⟩,⟨⟨⟨Z61,Z3917,Z61,Z61⟩,Z993,Z2025,Z2856⟩,⟨⟨Z379,Z4010,Z379,Z379⟩,(R u32 Z1191 32),Z2299,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z557,Z4096,Z557,Z557⟩,(R u85 Z1493 85),Z2435,Z3467⟩,⟨(R u76 Z810 76),Z1791,Z2661,Z3762⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3956,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1039,(R u57 Z2074 57),Z2906⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u57 Z1248 57),(R Z2353 u62 62),(R u126 (R (R Z3206 u94 94) u122 122) 126)⟩,⟨⟨Z618,Z4115,Z618,Z618⟩,(R u32 Z1563 32),Z2488,Z3522⟩,⟨Z883,(R u37 Z1878 37),Z2691,Z3817⟩⟩,⟨⟨⟨Z157,Z3974,Z157,Z157⟩,(R u21 Z1083 21),Z2152,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z496 76),Z4047,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R Z1340 u94 94) u122 122),Z2377,(R Z3260 u123 123)⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,(R u32 (R u30 Z1608 30) 32),(R Z2589 u122 122),Z3614⟩,⟨Z927,(R u37 Z1915 37),Z2766,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3901,(R u65 Z26 65),(R u65 Z26 65)⟩,Z971,(R u101 Z1995 101),Z2829⟩,⟨⟨(R Z323 u5 5),Z3997,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1158 85),(R u44 Z2225 44),(R u57 Z3003 57)⟩,⟨⟨(R u76 Z541 76),Z4084,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1429,Z2417,Z3328⟩,⟨⟨Z776,Z4157,Z776,Z776⟩,Z1734,Z2649,Z3677⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3943,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1014 u28 28),Z2030,Z2875⟩,⟨⟨Z402,Z4016,Z402,Z402⟩,(R u32 Z1199 32),(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z594 76),Z4102,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u32 (R u30 Z1511 30) 32),(R u44 Z2453 44),Z3495⟩,⟨Z818,Z1811,Z2665,Z3775⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3961,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u121 Z2100 121),Z2910⟩,⟨⟨Z459,Z4034,Z459,Z459⟩,(R u121 Z1271 121),(R u126 Z2361 126),Z3211⟩,⟨⟨Z647,Z4119,Z647,Z647⟩,Z1572,Z2537,Z3543⟩,⟨Z897,(R u101 Z1891 101),(R Z2699 u100 100),Z3826⟩⟩,⟨⟨⟨Z173,Z3978,Z173,Z173⟩,(R u85 Z1108 85),(R (R Z2167 u108 108) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z500 76),(R Z4053 u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1364 u28 28),Z2390,(R u126 Z3293 126)⟩,⟨⟨(R Z718 u94 94),Z4137,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2615,Z3618⟩,⟨Z932,(R u101 Z1934 101),(R u126 Z2790 126),Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3907,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,(R u101 Z1999 101),Z2839⟩,⟨⟨Z335,Z4001,Z335,Z335⟩,(R u85 Z1168 85),(R u44 Z2231 44),(R u57 Z3013 57)⟩,⟨⟨(R u76 Z545 76),Z4088,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u76 Z1440 76),Z2424,Z3339⟩,⟨⟨(R u32 Z787 32),Z4164,(R u32 Z787 32),(R u32 Z787 32)⟩,Z1758,Z2653,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3948,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1024,Z2051,(R Z2883 u64 64)⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,Z1214,Z2325,(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨(R u76 Z603 76),(R Z4106 u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,Z1553,Z2469,Z3509⟩,⟨(R u21 (R u1 Z836 1) 21),Z1822,Z2675,Z3784⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),Z2112,(R u57 Z2916 57)⟩,⟨⟨Z478,Z4039,Z478,Z478⟩,Z1282,(R u126 Z2367 126),(R Z3234 u64 64)⟩,⟨⟨(R Z666 u69 69),Z4124,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1596,Z2563,Z3570⟩,⟨Z903,(R u101 Z1898 101),(R u37 (R u21 Z2719 21) 37),Z3830⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3983,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1129,(R u44 Z2175 44),(R u121 Z2943 121)⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,Z1372,Z2398,(R u126 Z3301 126)⟩,⟨⟨(R Z723 u94 94),Z4143,(R Z723 u94 94),(R Z723 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),Z2624,Z3645⟩,⟨Z941,(R u101 Z1939 101),(R u126 Z2794 126),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,Z956,(R u37 Z1969 37),Z2806⟩,⟨⟨Z284,Z3990,Z284,Z284⟩,(R u21 Z1141 21),Z2214,(R u57 Z2950 57)⟩,⟨⟨Z528,Z4062,Z528,Z528⟩,(R Z1391 u123 123),Z2409,Z3318⟩,⟨⟨Z754,Z4149,Z754,Z754⟩,Z1723,(R Z2641 u123 123),Z3660⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3913,(R u1 Z43 1),(R u1 Z43 1)⟩,Z989,Z2019,Z2851⟩,⟨⟨(R Z350 u69 69),Z4007,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1182,Z2276,Z3096⟩,⟨⟨Z554,Z4093,Z554,Z554⟩,(R u85 Z1487 85),Z2429,Z3397⟩,⟨(R u76 Z804 76),Z1773,Z2658,Z3756⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3953,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1033,Z2064,Z2896⟩,⟨⟨(R u65 Z440 65),Z4026,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1232 u96 96),Z2340,(R u126 Z3187 126)⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4111 u100 100),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,(R u32 Z1560 32),Z2485,Z3517⟩,⟨(R u85 (R u65 Z868 65) 85),(R u44 Z1833 44),Z2684,Z3792⟩⟩,⟨⟨⟨Z139,Z3971,Z139,Z139⟩,(R u30 (R u21 Z1078 21) 30),(R u44 Z2132 44),(R u57 Z2922 57)⟩,⟨⟨Z491,Z4044,Z491,Z491⟩,(R (R Z1337 u94 94) u122 122),(R u126 Z2372 126),Z3257⟩,⟨⟨(R u30 Z685 30),Z4129,(R u30 Z685 30),(R u30 Z685 30)⟩,(R Z1602 u96 96),Z2583,Z3578⟩,⟨Z923,(R u37 Z1908 37),(R u101 (R u85 Z2746 85) 101),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3897,(R u65 Z22 65),(R u65 Z22 65)⟩,Z968,(R u101 Z1986 101),Z2814⟩,⟨⟨(R Z296 u69 69),(R Z3994 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1154,(R (R Z2221 u108 108) u123 123),(R u57 Z3000 57)⟩,⟨⟨(R Z534 u12 12),Z4081,(R Z534 u12 12),(R Z534 u12 12)⟩,(R u76 Z1423 76),Z2414,Z3325⟩,⟨⟨Z772,Z4154,Z772,Z772⟩,Z1728,(R Z2646 u123 123),Z3666⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3940,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1010 u28 28),Z2027,Z2858⟩,⟨⟨Z386,Z4011,Z386,Z386⟩,(R u32 Z1193 32),(R u101 Z2304 101),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z558,Z4097,Z558,Z558⟩,(R Z1496 u94 94),(R u44 Z2436 44),Z3473⟩,⟨Z812,Z1808,Z2662,Z3763⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1040,(R u57 Z2083 57),Z2907⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u57 Z1251 57),Z2356,(R u126 (R (R Z3207 u94 94) u122 122) 126)⟩,⟨⟨Z621,Z4116,Z621,Z621⟩,Z1566,(R u57 Z2490 57),Z3524⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R Z2696 u100 100),Z3821⟩⟩,⟨⟨⟨Z160,Z3975,Z160,Z160⟩,(R u30 (R u21 Z1085 21) 30),Z2161,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z497 76),Z4049,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1341,Z2382,(R Z3263 u123 123)⟩,⟨⟨Z702,Z4134,Z702,Z702⟩,(R u32 (R u30 Z1620 30) 32),(R Z2591 u122 122),Z3615⟩,⟨Z929,Z1931,Z2769,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3902,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R u101 Z1996 101),Z2830⟩,⟨⟨Z331,Z3998,Z331,Z331⟩,(R u85 Z1159 85),(R u44 Z2226 44),(R u57 Z3010 57)⟩,⟨⟨(R u76 Z542 76),Z4085,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u76 Z1430 76),Z2418,Z3330⟩,⟨⟨Z777,Z4160,Z777,Z777⟩,Z1755,Z2650,Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3944,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1015 u28 28),Z2031,(R Z2880 u64 64)⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,(R u32 Z1200 32),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z596 76),(R Z4103 u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u32 (R u30 Z1512 30) 32),(R Z2459 u64 64),Z3500⟩,⟨(R u76 Z821 76),(R Z1813 u100 100),Z2666,Z3776⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1064 85),(R u121 Z2102 121),Z2911⟩,⟨⟨Z469,Z4036,Z469,Z469⟩,(R u121 Z1274 121),Z2362,Z3231⟩,⟨⟨Z648,Z4120,Z648,Z648⟩,Z1591,Z2541,Z3563⟩,⟨Z898,(R u101 Z1894 101),Z2700,Z3827⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3980,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1109 85),(R Z2168 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R u76 Z501 76),Z4054,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1365 u28 28),Z2391,Z3295⟩,⟨⟨(R Z720 u94 94),Z4138,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2616,Z3619⟩,⟨Z933,(R u101 Z1936 101),Z2791,Z3864⟩⟩⟩,⟨⟨⟨⟨Z35,Z3908,Z35,Z35⟩,Z982,(R u101 Z2000 101),Z2840⟩,⟨⟨Z344,Z4002,Z344,Z344⟩,(R u85 Z1169 85),(R u44 Z2234 44),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z546 76),Z4089,(R u76 Z546 76),(R u76 Z546 76)⟩,(R Z1442 u96 96),Z2425,Z3341⟩,⟨⟨(R u32 Z791 32),Z4166,(R u32 Z791 32),(R u32 Z791 32)⟩,(R Z1760 u100 100),Z2654,Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3949 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1025,Z2052,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4022 u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1215,Z2329,(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨(R u76 Z605 76),(R Z4107 u100 100),(R u76 Z605 76),(R u76 Z605 76)⟩,(R u32 Z1556 32),Z2471,Z3510⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 Z1823 44),Z2677,Z3786⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3967,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1069 85),Z2117,(R u57 Z2918 57)⟩,⟨⟨Z479,Z4040,Z479,Z479⟩,Z1288,Z2368,(R Z3235 u64 64)⟩,⟨⟨(R Z668 u69 69),Z4125,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1597,Z2565,Z3572⟩,⟨Z906,(R u101 Z1901 101),(R u37 (R u21 Z2720 21) 37),Z3832⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3984,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u21 Z1130 21),(R u44 Z2177 44),(R u121 Z2944 121)⟩,⟨⟨Z505,Z4058,Z505,Z505⟩,Z1375,Z2399,(R u126 Z3302 126)⟩,⟨⟨Z724,Z4144,Z724,Z724⟩,(R u101 (R u65 Z1698 65) 101),Z2626,Z3649⟩,⟨Z943,(R u101 Z1940 101),(R u126 Z2796 126),Z3880⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
