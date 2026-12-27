import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2698015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457321) (lf 57349) (lf 57349)) (node (lf 34636696838159) (lf 15033417824) (lf 34636696838159) (lf 34636696838159)) (lf 103916399665309) (lf 52232909938719)) (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412526037914533249156) (lf 7822338331541218279556) (lf 66527500509225)) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (lf 11879686309) (lf 15906513101) (lf 111830139851395718072385586)) (node (node (lf 100615985488007) (lf 16912769148) (lf 100615985488007) (lf 100615985488007)) (lf 11363716799950764670996) (lf 14295908500) (lf 1040481))) (node (node (node (lf 4630585349) (lf 3506485) (lf 4630585349) (lf 4630585349)) (lf 2214846493) (lf 4228243487) (lf 15101313232)) (node (node (lf 7379454317793767399556) (lf 3211615) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 100616656707719) (lf 127007083520135) (lf 1941739)) (node (node (lf 46732801122309) (lf 138548129792016) (lf 46732801122309) (lf 46732801122309)) (lf 4228243471) (lf 14966972615) (lf 7852564565)) (node (node (lf 88520954929301) (lf 125356405981236) (lf 88520954929301) (lf 88520954929301)) (lf 11437512784544503578646) (lf 1108007568553951430) (lf 3522821))) (node (node (node (lf 7231862348606289805445) (lf 3440961) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 123705863938201) (lf 499745) (lf 107598678058756990325784612)) (node (node (lf 43432789811215) (lf 3457383) (lf 43432789811215) (lf 43432789811215)) (lf 10920940892388331929608) (lf 128106595147973) (lf 13503584176538450182222)) (node (node (lf 117110136283269) (lf 10469531676) (lf 117110136283269) (lf 117110136283269)) (lf 3288719377) (lf 114912724066449) (lf 16577650871)) (node (node (lf 120407194837147) (lf 15436636262) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 66526426865689) (lf 3293463))) (node (node (node (lf 13355901063) (lf 3457353) (lf 13355901063) (lf 13355901063)) (lf 55528894308389) (lf 55530236715013) (lf 9076870068535266394310)) (node (node (lf 82209907429036952849055752) (lf 3252619) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 876603) (lf 1679555) (lf 1071986469257216176)) (node (node (lf 47830836371463) (lf 10604183582) (lf 47830836371463) (lf 47830836371463)) (lf 3959840787) (lf 14698586323) (lf 114852565098911132447113276)) (node (node (lf 85835946946058649289785356) (lf 117661971955796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 12685107355) (lf 68725718605909) (lf 3522847)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 88521357615255) (lf 15301853284) (lf 88521357615255) (lf 88521357615255)) (lf 139100905971885) (lf 105785658228184424664121374)) (node (node (lf 110511187370119) (lf 3424599) (lf 110511187370119) (lf 110511187370119)) (lf 56628003282983) (lf 47834058006599) (lf 15638257865)) (node (node (lf 29138736029715) (lf 3506559) (lf 29138736029715) (lf 29138736029715)) (lf 11611185293) (lf 1062963875027648652) (lf 2023603)) (node (node (lf 6715326495144419672198) (lf 109962437656616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103915996881045) (lf 1761367) (lf 991329))) (node (node (node (lf 4630814725) (lf 3473719) (lf 4630814725) (lf 4630814725)) (lf 18143888220177) (lf 69823216705591) (lf 123709957996704)) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127005875364007) (lf 7896134315035445444742) (lf 1941613)) (node (node (lf 99516339626131) (lf 109961363914776) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 14966972559) (lf 8523817079)) (node (node (lf 720660063086346376) (lf 13087719478) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015777091751) (lf 1108007568553853078) (lf 3211529))) (node (node (node (lf 4764803079) (lf 3547567) (lf 4764803079) (lf 4764803079)) (lf 303139) (lf 581699) (lf 1062977070778040484)) (node (node (lf 113809185431687) (lf 3195245) (lf 113809185431687) (lf 113809185431687)) (lf 101716168319113) (lf 8560226109437932765320) (lf 16040911023)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (lf 11879702697) (lf 15101206729) (lf 8389615675)) (node (node (lf 981886983952629915) (lf 16913031292) (lf 981886983952629915) (lf 981886983952629915)) (lf 101716906541208) (lf 1794139) (lf 3490073))) (node (node (node (lf 22541666164743) (lf 3195211) (lf 22541666164743) (lf 22541666164743)) (lf 88253503491431971867082756) (lf 97926681079912863791333380) (lf 9076870068535266164902)) (node (node (lf 7674638256168252850316) (lf 3449251) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1532079) (lf 1794243) (lf 974965)) (node (node (lf 87421443301523) (lf 12080930868) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 14698569875) (lf 16980590780)) (node (node (lf 88521223397525) (lf 138552693194836) (lf 88521223397525) (lf 88521223397525)) (lf 12550824091) (lf 68725718556749) (lf 3260709)))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 1204359) (lf 1204359)) (node (lf 8191075032088930599054) (lf 1925240) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1135011022429847708) (lf 123710025162911)) (node (node (lf 92919001325701) (lf 3359067) (lf 92919001325701) (lf 92919001325701)) (lf 56628540203047) (lf 56629748359175) (lf 15638241449)) (node (node (lf 15944596496389) (lf 10939924496) (lf 15944596496389) (lf 15944596496389)) (lf 15906218125) (lf 7449747535) (lf 1859795)) (node (node (lf 18143619768341) (lf 11275165736) (lf 18143619768341) (lf 18143619768341)) (lf 846776247694688404) (lf 103366625961301253300994070) (lf 3227907))) (node (node (node (lf 11074084997) (lf 3391803) (lf 11074084997) (lf 11074084997)) (lf 2214797329) (lf 105015911309471) (lf 106993846205060452603936802)) (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 1646665) (lf 15906676909)) (node (node (lf 99516339658901) (lf 10201423896) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 12396644407632502292552) (lf 8523800679)) (node (node (lf 828750302635262088) (lf 12214689846) (lf 828750302635262088) (lf 828750302635262088)) (lf 7010591510958326464662) (lf 66526426882133) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3342661) (lf 4765048839) (lf 4765048839)) (lf 1351843) (lf 1630403) (lf 1892455)) (node (node (lf 113811198697607) (lf 3244399) (lf 113811198697607) (lf 113811198697607)) (lf 8560081976655523119240) (lf 647245) (lf 16040960233)) (node (node (lf 47830836387863) (lf 10470015004) (lf 47830836387863) (lf 47830836387863)) (lf 11879653521) (lf 1728595) (lf 114248139091603012690067514)) (node (node (lf 33537051025429) (lf 117661166649416) (lf 33537051025429) (lf 33537051025429)) (lf 4228341811) (lf 6376087635) (lf 3375389))) (node (node (node (lf 22541666164741) (lf 3342667) (lf 22541666164741) (lf 22541666164741)) (lf 125905692598437) (lf 125908377215173) (lf 57731273498697)) (node (node (lf 3422740499) (lf 3162491) (lf 3422740499) (lf 3422740499)) (lf 3288703013) (lf 6241787981) (lf 974947)) (node (node (lf 100615985504407) (lf 14362632278) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834773) (lf 51132995510293) (lf 8523735135)) (node (node (lf 103914654638221) (lf 15772336214) (lf 103914654638221) (lf 103914654638221)) (lf 4094124085) (lf 105181121517887267174711324) (lf 3211559)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1925246) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8523341883) (lf 1843297)) (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (lf 88859811120685952352403462) (lf 118211393167559) (lf 893035)) (node (node (lf 46730922074117) (lf 117657408552976) (lf 46730922074117) (lf 46730922074117)) (lf 7449485359) (lf 7449862223) (lf 8389599349)) (node (node (lf 10330573015638421454868) (lf 13087703092) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 30239992635415) (lf 103367511432038389123694614) (lf 3318163))) (node (node (node (lf 13221601413) (lf 3211583) (lf 13221601413) (lf 13221601413)) (lf 123705863954589) (lf 516157) (lf 55531981545509)) (node (node (lf 918828892453732493) (lf 3539301) (lf 918828892453732493) (lf 918828892453732493)) (lf 57727649128487) (lf 99135754527523827993837576) (lf 139104127590573)) (node (node (lf 117110136316053) (lf 86871887822876) (lf 117110136316053) (lf 117110136316053)) (lf 8781505959783715618958) (lf 15101206735) (lf 7986798647)) (node (node (lf 10404369013426501156891) (lf 14228676692) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9076653869361651826838) (lf 66526426882073) (lf 3178773))) (node (node (node (lf 10134610055) (lf 3260743) (lf 10134610055) (lf 10134610055)) (lf 1351717) (lf 46734412161093) (lf 108203214755541699262988326)) (node (node (lf 927837191354310790) (lf 3482023) (lf 927837191354310790) (lf 927837191354310790)) (lf 385069) (lf 876623) (lf 15906709713)) (node (node (lf 30238650327059) (lf 109961766567966) (lf 30238650327059) (lf 30238650327059)) (lf 3959857203) (lf 6107619411) (lf 2072701)) (node (node (lf 51131384602653) (lf 13422649416) (lf 51131384602653) (lf 51131384602653)) (lf 8254873627) (lf 14967070931) (lf 3359007))) (node (node (node (lf 40133852274697) (lf 3375445) (lf 40133852274697) (lf 40133852274697)) (lf 125906229502117) (lf 117111747289221) (lf 57731273269289)) (node (node (lf 12013707411) (lf 3309947) (lf 12013707411) (lf 12013707411)) (lf 3020201997) (lf 5167947789) (lf 1007667)) (node (node (lf 118209782161559) (lf 1335403) (lf 118209782161559) (lf 118209782161559)) (lf 11363716799950764785700) (lf 102762974708232082422267924) (lf 8523849849)) (node (node (lf 846763051944411276) (lf 125359358771296) (lf 846763051944411276) (lf 846763051944411276)) (lf 4094074909) (lf 69825498701911) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3522857) (lf 155653) (lf 155653)) (node (lf 86441664369572614550798358) (lf 15301697636) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 139100906021045) (lf 69825364418639)) (node (node (lf 84122371432583) (lf 3539285) (lf 84122371432583) (lf 84122371432583)) (lf 8412526040113556504708) (lf 8412634141899923931268) (lf 15638257893)) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685025453) (lf 15906480325) (lf 2056439)) (node (node (lf 118208171532423) (lf 1032227) (lf 118208171532423) (lf 118208171532423)) (lf 103916265447589) (lf 117112082825364) (lf 8389599329))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (lf 18144022437905) (lf 8523341871) (lf 123709957996704)) (node (node (lf 15944059559941) (lf 3277151) (lf 15944059559941) (lf 15944059559941)) (lf 127005875314855) (lf 127008023109831) (lf 1958123)) (node (node (lf 83417800140907063963435012) (lf 9664708624) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7449600047) (lf 16040714439) (lf 7852564533)) (node (node (lf 88520954929289) (lf 12080472116) (lf 88520954929289) (lf 88520954929289)) (lf 11437512780695877238806) (lf 999917328870719638) (lf 3547567))) (node (node (node (lf 1105927) (lf 3473729) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 401441) (lf 107598678076773038304034852)) (node (node (lf 9961593105863934074886) (lf 3506535) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 10920940892388331913224) (lf 128107132035271) (lf 13503516619794991923246)) (node (node (lf 6641530511650192507012) (lf 13087506460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288703017) (lf 15101206733) (lf 13872496543863466164312)) (node (node (lf 120407194820755) (lf 983107) (lf 120407194820755) (lf 120407194820755)) (lf 101716973658265) (lf 66526963769417) (lf 3375385))) (node (node (node (lf 13356032135) (lf 3490121) (lf 13356032135) (lf 13356032135)) (lf 55528088969221) (lf 55531042086981) (lf 9076870068535266394278)) (node (node (lf 97317584773257) (lf 3375481) (lf 97317584773257) (lf 97317584773257)) (lf 10994736881380318609442) (lf 1794253) (lf 130857723101360)) (node (node (lf 47832447049751) (lf 138549069316126) (lf 47832447049751) (lf 47832447049751)) (lf 92484965266054652776169490) (lf 14295916691) (lf 139105067180221)) (node (node (lf 85837127663781805736280084) (lf 125358553464916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 16845873339) (lf 51133398294557) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 88521357615247) (lf 15436021862) (lf 88521357615247) (lf 88521357615247)) (lf 139100905971869) (lf 123710025195735)) (node (node (lf 110512261111943) (lf 3473751) (lf 110512261111943) (lf 110512261111943)) (lf 30239321546759) (lf 56630151028807) (lf 15638257833)) (node (node (lf 46730922074131) (lf 83572547584016) (lf 46730922074131) (lf 46730922074131)) (lf 15906218149) (lf 1695823) (lf 2056419)) (node (node (lf 7895918115861830975622) (lf 117659019165736) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163571364) (lf 48934106488855) (lf 3162371))) (node (node (node (lf 78582687194285503361908741) (lf 3506487) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2214830105) (lf 34638307647519) (lf 15101198496)) (node (node (lf 9887797121271134789636) (lf 3162467) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 127005338427527) (lf 8486430125394151096454) (lf 13429788191944845393964)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 8781650092566125265038) (lf 8121147495)) (node (node (lf 828750302635278484) (lf 109963377180726) (lf 828750302635278484) (lf 828750302635278484)) (lf 101717107859607) (lf 9076798001593970114710) (lf 3326217))) (node (node (node (lf 2617368583) (lf 3178821) (lf 2617368583) (lf 2617368583)) (lf 319523) (lf 680003) (lf 1044961022799544484)) (node (node (lf 96217938927759) (lf 3309933) (lf 96217938927759) (lf 96217938927759)) (lf 128104447385737) (lf 1044945627757707400) (lf 16040714415)) (node (node (lf 30238247673875) (lf 125354795368476) (lf 30238247673875) (lf 30238247673875)) (lf 11879702673) (lf 123709085524113) (lf 8523833435)) (node (node (lf 981886983818403986) (lf 1032259) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 6376104027) (lf 3522841))) (node (node (node (lf 40133852209159) (lf 3244363) (lf 40133852209159) (lf 40133852209159)) (lf 88255274378863047984037892) (lf 117111747322053) (lf 9076870067985174806694)) (node (node (lf 7674638256168252850312) (lf 3473785) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1532067) (lf 1053962173398220994) (lf 958563)) (node (node (lf 100615582834835) (lf 12215148598) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 8043744303020015894674) (lf 139105000063164)) (node (node (lf 103914654638235) (lf 14228111444) (lf 103914654638235) (lf 103914654638235)) (lf 16845856923) (lf 51132995575837) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 1335431) (lf 1335431)) (node (lf 8191210140627843104918) (lf 16912449643) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 123710025097375)) (node (node (lf 110511187370117) (lf 3391835) (lf 110511187370117) (lf 110511187370117)) (lf 56628540137479) (lf 56630687948871) (lf 128108474212521)) (node (node (lf 29139004497941) (lf 13087408144) (lf 29139004497941) (lf 29139004497941)) (lf 1433647) (lf 6375989319) (lf 1859763)) (node (node (lf 13745439023113) (lf 11275272232) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163456660) (lf 103367511432038939215151126) (lf 3252619))) (node (node (node (lf 13221568645) (lf 3244349) (lf 13221568645) (lf 13221568645)) (lf 6509830169) (lf 105015642808479) (lf 15504023779)) (node (node (lf 112710479126669) (lf 3391845) (lf 112710479126669) (lf 112710479126669)) (lf 1384489) (lf 40136939708425) (lf 16980484301)) (node (node (lf 117108525703317) (lf 10201530392) (lf 117108525703317) (lf 117108525703317)) (lf 12819226767) (lf 12396644407632502292496) (lf 8523800663)) (node (node (lf 17044376608787) (lf 12214796342) (lf 17044376608787) (lf 17044376608787)) (lf 9076653869361651925158) (lf 48934106603545) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (lf 1368227) (lf 1728707) (lf 56631493189671)) (node (node (lf 113811198828687) (lf 3285391) (lf 113811198828687) (lf 113811198828687)) (lf 8560118005452542083208) (lf 745549) (lf 16040960209)) (node (node (lf 30238247673863) (lf 10940039198) (lf 30238247673863) (lf 30238247673863)) (lf 797232803100295312) (lf 5839167571) (lf 16980599003)) (node (node (lf 51129237069845) (lf 123158724870216) (lf 51129237069845) (lf 51129237069845)) (lf 4228341787) (lf 8255168603) (lf 3391773))) (node (node (node (lf 40133852209157) (lf 3178833) (lf 40133852209157) (lf 40133852209157)) (lf 99517145063557) (lf 117111478853765) (lf 57731273498665)) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4094042157) (lf 7315529805) (lf 974931)) (node (node (lf 118208171548823) (lf 15033720928) (lf 118208171548823) (lf 118208171548823)) (lf 29140480991253) (lf 102762974726248130400632900) (lf 8523735103)) (node (node (lf 720662262378037388) (lf 14362280022) (lf 720662262378037388) (lf 720662262378037388)) (lf 4094124061) (lf 1826911) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 16912449656) (lf 1318945) (lf 1318945)) (lf 4228309039) (lf 6510338141)) (node (node (lf 110512261177481) (lf 3293533) (lf 110512261177481) (lf 110512261177481)) (lf 100617059377319) (lf 127007486189767) (lf 909419)) (node (node (lf 46732801155093) (lf 123154966773776) (lf 46732801155093) (lf 46732801155093)) (lf 4228243495) (lf 7449731087) (lf 8121131109)) (node (node (lf 10330573011789929414664) (lf 109963242962996) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 34638307581975) (lf 122609976631495) (lf 3326211))) (node (node (node (lf 11074183301) (lf 3350935) (lf 11074183301) (lf 11074183301)) (lf 88521357598865) (lf 4228259873) (lf 57731139018789)) (node (node (lf 918828892453707908) (lf 3359079) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786647049) (lf 99135754527527676485877768) (lf 1957999)) (node (node (lf 99516339626117) (lf 10940022812) (lf 99516339626117) (lf 99516339626117)) (lf 1450033) (lf 14027448465) (lf 7986667575)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653868811560468630) (lf 53332287332377) (lf 3211543))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (lf 29140078370853) (lf 55530505183301) (lf 108203214782563847118569510)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 483373) (lf 876635) (lf 15906513073)) (node (node (lf 47830836371475) (lf 116558836432926) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 5839151123) (lf 68727732019293)) (node (node (lf 51129237020685) (lf 13422755912) (lf 51129237020685) (lf 51129237020685)) (lf 94905178124558541550665754) (lf 14698569883) (lf 3408159))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 40134926016521) (lf 40134926016521)) (lf 125906229436549) (lf 125907840311429) (lf 66527500738633)) (node (node (lf 14161191059) (lf 3342715) (lf 14161191059) (lf 14161191059)) (lf 7315234853) (lf 7315628109) (lf 811091)) (node (node (lf 100615985488019) (lf 1925283) (lf 100615985488019) (lf 100615985488019)) (lf 11363716799950764785684) (lf 102762974726246480931749908) (lf 8523849825)) (node (node (lf 846764701413179532) (lf 15033262176) (lf 846764701413179532) (lf 846764701413179532)) (lf 4094009373) (lf 53332690001951) (lf 3375401))))) (node (node (node (node (node (lf 155655) (lf 3162411) (lf 155655) (lf 155655)) (node (lf 86441664369572614550798350) (lf 15301804132) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 139100906021021) (lf 52232641437727)) (node (node (lf 110510650499207) (lf 3359063) (lf 110510650499207) (lf 110510650499207)) (lf 1368103) (lf 8412670172895966150788) (lf 128108608659657)) (node (node (lf 1220629) (lf 3408255) (lf 1220629) (lf 1220629)) (lf 15906250925) (lf 13758931085) (lf 2023651)) (node (node (lf 118209782210711) (lf 1335422) (lf 118209782210711) (lf 118209782210711)) (lf 103916265447573) (lf 117112082825364) (lf 1024121))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (lf 2214846489) (lf 8523341855) (lf 15101313184)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (lf 127004935774343) (lf 118211393151111) (lf 1925347)) (node (node (lf 99516071190675) (lf 10939990040) (lf 99516071190675) (lf 99516071190675)) (lf 91277957943850287122137102) (lf 13893165199) (lf 7852433461)) (node (node (lf 101715631349909) (lf 12080578612) (lf 101715631349909) (lf 101715631349909)) (lf 11437512784544503480342) (lf 1108007568553951382) (lf 3383707))) (node (node (node (lf 1543577607) (lf 3506497) (lf 1543577607) (lf 1543577607)) (lf 123705863905425) (lf 1441185969645944864) (lf 128108474179749)) (node (node (lf 87420906365063) (lf 3539303) (lf 87420906365063) (lf 87420906365063)) (lf 101716705222823) (lf 1044949476249747652) (lf 13503584176538449985582)) (node (node (lf 7822122132367603810436) (lf 109961632350236) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 26941055115281) (lf 123709085556881) (lf 2056315)) (node (node (lf 120409073901723) (lf 1597560) (lf 120409073901723) (lf 120409073901723)) (lf 101717040857256) (lf 66526963769369) (lf 3408153))) (node (node (node (lf 7305658333200028598407) (lf 3539273) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 55528894341157) (lf 55531042021381) (lf 8781695141208057757862)) (node (node (lf 7674566190327676371080) (lf 3408249) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433773) (lf 1695939) (lf 130857454665904)) (node (node (lf 47832446984199) (lf 10604232734) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 14698602707) (lf 16980590828)) (node (node (lf 85837127663781805736280076) (lf 15772319828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12819325083) (lf 53332555767885) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 105014166282395) (lf 15436071014) (lf 105014166282395) (lf 105014166282395)) (lf 139100905906333) (lf 123710025195679)) (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (lf 56628540153895) (lf 56630687899719) (lf 128108608430249)) (node (node (lf 46731190509587) (lf 85771570872336) (lf 46731190509587) (lf 46731190509587)) (lf 12684992653) (lf 5436465223) (lf 2056403)) (node (node (lf 7896026205551422750854) (lf 123156577386536) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 846777897163571348) (lf 52232641372183) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (lf 53328528777241) (lf 69823216672799) (lf 1859683)) (node (node (lf 86321394720901) (lf 3309923) (lf 86321394720901) (lf 86321394720901)) (lf 127005875298439) (lf 8486466154191170060422) (lf 16980484325)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (lf 12819226791) (lf 1712209) (lf 8121147479)) (node (node (lf 828746454143238280) (lf 117659958689846) (lf 828746454143238280) (lf 828746454143238280)) (lf 100617327796375) (lf 53332287348821) (lf 3244301))) (node (node (node (lf 2617434119) (lf 3227973) (lf 2617434119) (lf 2617434119)) (lf 417827) (lf 811075) (lf 1062975421309026468)) (node (node (lf 113811198713999) (lf 3342701) (lf 113811198713999) (lf 113811198713999)) (lf 6789194545579406164104) (lf 1044949476249747592) (lf 131407143362735)) (node (node (lf 47830433718291) (lf 10469965852) (lf 47830433718291) (lf 47830433718291)) (lf 11879686313) (lf 14027399313) (lf 8523833403)) (node (node (lf 981886983952621714) (lf 1597566) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094124083) (lf 8255152219) (lf 3244315))) (node (node (node (lf 40134925950983) (lf 3260747) (lf 40134925950983) (lf 40134925950983)) (lf 88255274414894044026257412) (lf 125907840344261) (lf 1908841)) (node (node (lf 1543675923) (lf 3506553) (lf 1543675923) (lf 1543675923)) (lf 1053944579064430754) (lf 1679437) (lf 958547)) (node (node (lf 118207768879251) (lf 1597603) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 1744981) (lf 16980476092)) (node (node (lf 103914386186381) (lf 123159664394326) (lf 103914386186381) (lf 103914386186381)) (lf 9224227824150620029082) (lf 68725718556701) (lf 3326245)))) (node (node (node (node (lf 1597575) (lf 3277107) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104910) (lf 16913358972) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 4228341815) (lf 122610245099679)) (node (node (lf 110512261111941) (lf 3178845) (lf 110512261111941) (lf 110512261111941)) (lf 88858040197222780681601030) (lf 56630687883271) (lf 15638012073)) (node (node (lf 46731190542357) (lf 109960827043856) (lf 46731190542357) (lf 46731190542357)) (lf 3288719399) (lf 7449731143) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 138549740404776) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1499191) (lf 103367511405016791359471638) (lf 3260675))) (node (node (node (lf 10000375941) (lf 3309885) (lf 10000375941) (lf 10000375941)) (lf 88521357631641) (lf 105015844126878) (lf 8634112179769926238370)) (node (node (lf 774704907479523460) (lf 3457381) (lf 774704907479523460) (lf 774704907479523460)) (lf 26940786663461) (lf 99135754527527676485877828) (lf 16980484269)) (node (node (lf 99516071190661) (lf 138548666662936) (lf 99516071190661) (lf 99516071190661)) (lf 16040583343) (lf 123709085573321) (lf 8523800631)) (node (node (lf 32437673631771) (lf 138550679928886) (lf 32437673631771) (lf 32437673631771)) (lf 9076653869361651925142) (lf 66526426882121) (lf 3522833))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (lf 1466531) (lf 1859779) (lf 108203214782563847118798918)) (node (node (lf 927837190414786694) (lf 3309935) (lf 927837190414786694) (lf 927837190414786694)) (lf 8560118009301034123400) (lf 876621) (lf 16040960177)) (node (node (lf 47830433718279) (lf 92369580261406) (lf 47830433718279) (lf 47830433718279)) (lf 1466419) (lf 6107603027) (lf 16980598971)) (node (node (lf 51131384569883) (lf 125357748158536) (lf 51131384569883) (lf 51131384569883)) (lf 8254906427) (lf 8255135771) (lf 3440925))) (node (node (node (lf 40134925950981) (lf 3211601) (lf 40134925950981) (lf 40134925950981)) (lf 125906229469349) (lf 125907571875973) (lf 66527500755017)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 6241755205) (lf 974899)) (node (node (lf 100615582834823) (lf 15302156388) (lf 100615582834823) (lf 100615582834823)) (lf 33538661720085) (lf 102762089264516544363790356) (lf 8523604031)) (node (node (lf 846764701413228692) (lf 138552827412566) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860061) (lf 53332690034775) (lf 3260711)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 18144022470681) (lf 1032312) (lf 18144022470681) (lf 18144022470681)) (lf 4228309023) (lf 53332690051105)) (node (node (lf 110512261243017) (lf 3342685) (lf 110512261243017) (lf 110512261243017)) (lf 96218610196615) (lf 127008023060679) (lf 876643)) (node (node (lf 46731190509573) (lf 9664552976) (lf 46731190509573) (lf 46731190509573)) (lf 3154436111) (lf 14027448519) (lf 8121131093)) (node (node (lf 10330573015638421454856) (lf 117659824472116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437260579116744491030) (lf 122609976533143) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3375425) (lf 13221666949) (lf 13221666949)) (lf 123705863954585) (lf 516145) (lf 107598678076773038304280644)) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (lf 10920940892388331929636) (lf 99135754527527676485861384) (lf 69826438291535)) (node (node (lf 117108525670533) (lf 92369446043676) (lf 117108525670533) (lf 117108525670533)) (lf 3288719401) (lf 123709085556937) (lf 16577781975)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 101717107974313) (lf 66526426865737) (lf 3227927))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (lf 55528357437477) (lf 55531042054213) (lf 135805726941383)) (node (node (lf 26939175837705) (lf 3391859) (lf 26939175837705) (lf 26939175837705)) (lf 876589) (lf 12175328519692063703106) (lf 130857723298000)) (node (node (lf 47832446984211) (lf 117658348077086) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 6107586579) (lf 8389369917)) (node (node (lf 51131384569877) (lf 138551887888456) (lf 51131384569877) (lf 51131384569877)) (lf 12819341499) (lf 1126021967331868826) (lf 3440927))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 40134926082057) (lf 40134926082057)) (lf 6641602578041397330052) (lf 125908377182341) (lf 66527500738601)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 7315496973) (lf 811059)) (node (node (lf 118208171532435) (lf 983075) (lf 118208171532435) (lf 118208171532435)) (lf 11363716796102272647188) (lf 102762974726248130400518164) (lf 1040509)) (node (node (lf 1302559) (lf 15033368672) (lf 1302559) (lf 1302559)) (lf 33538661785629) (lf 69825498701855) (lf 3408169))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195179) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550765582) (lf 138553766936676) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 103915996946589) (lf 69825364418591)) (node (node (lf 92919001325703) (lf 3408215) (lf 92919001325703) (lf 92919001325703)) (lf 30239724216359) (lf 1630279) (lf 128108608659625)) (node (node (lf 15944596496403) (lf 3441023) (lf 15944596496403) (lf 15944596496403)) (lf 12684992677) (lf 15906480269) (lf 2023635)) (node (node (lf 118209782145159) (lf 13087604776) (lf 118209782145159) (lf 118209782145159)) (lf 101716973625493) (lf 14295793812) (lf 1024097))) (node (node (node (lf 4630683653) (lf 3408183) (lf 4630683653) (lf 4630683653)) (lf 2214846481) (lf 34638576148511) (lf 123709957996704)) (node (node (lf 42333143965709) (lf 3342687) (lf 42333143965709) (lf 42333143965709)) (lf 100617059360903) (lf 127008023044231) (lf 2056427)) (node (node (lf 117108257235091) (lf 13087473688) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 16040845519) (lf 2023543)) (node (node (lf 6789122479188201341064) (lf 12080627764) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 93696104730988573316399126) (lf 1108003719927611542) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3522881) (lf 2617319431) (lf 2617319431)) (lf 725166411895472272) (lf 565315) (lf 1062977070778040516)) (node (node (lf 96216999387271) (lf 3178861) (lf 96216999387271) (lf 96216999387271)) (lf 128105521160359) (lf 936859236700815496) (lf 16040911055)) (node (node (lf 7822230220957683957892) (lf 116558702215196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3288670225) (lf 14027432081) (lf 8389615707)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717040758936) (lf 66526426767385) (lf 3473689))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 55528894275589) (lf 97926090784102505085681668) (lf 9076843046387410583718)) (node (node (lf 7674638247921714299016) (lf 3424633) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532077) (lf 1794255) (lf 129757943038128)) (node (node (lf 84022336846697872777953286) (lf 11275624488) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550840499) (lf 14430134419) (lf 139105000063164)) (node (node (lf 85837127663781805736230924) (lf 14228062292) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 16845889723) (lf 53332555767837) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 105014032031887) (lf 983147) (lf 105014032031887) (lf 105014032031887)) (lf 851282596235411612) (lf 123710025162959)) (node (node (lf 110510650499205) (lf 3539287) (lf 110510650499205) (lf 110510650499205)) (lf 56627600613383) (lf 47833655336967) (lf 15638241481)) (node (node (lf 46732801122323) (lf 86871082516496) (lf 46732801122323) (lf 46732801122323)) (lf 15906349229) (lf 6376005711) (lf 2056371)) (node (node (lf 1253401) (lf 126455112319016) (lf 1253401) (lf 1253401)) (lf 828761849185206420) (lf 103367511432038939215151174) (lf 3195139))) (node (node (node (lf 10000343173) (lf 3359035) (lf 10000343173) (lf 10000343173)) (lf 2214830097) (lf 96114251522628260181950494) (lf 6913040483)) (node (node (lf 112709673787525) (lf 3342691) (lf 112709673787525) (lf 112709673787525)) (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 15906676941)) (node (node (lf 86321931657349) (lf 125354526933016) (lf 86321931657349) (lf 86321931657349)) (lf 11745419407) (lf 53331750412361) (lf 8121147447)) (node (node (lf 828750302635278472) (lf 125356540198966) (lf 828750302635278472) (lf 828750302635278472)) (lf 135801968320663) (lf 48934106603593) (lf 3293455))) (node (node (node (lf 4764917767) (lf 3293509) (lf 4764917767) (lf 4764917767)) (lf 811043) (lf 1614019) (lf 1062977070777794724)) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (lf 8560118009301034123428) (lf 1044949476249731208) (lf 1076488969238724782)) (node (node (lf 30238650343447) (lf 138548935098396) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 15101206673) (lf 8255135803)) (node (node (lf 1286173) (lf 116561655005256) (lf 1286173) (lf 1286173)) (lf 8254890043) (lf 6241869851) (lf 3326235))) (node (node (node (lf 13745036271621) (lf 3293515) (lf 13745036271621) (lf 13745036271621)) (lf 99517413531813) (lf 112713432342661) (lf 66527500755045)) (node (node (lf 3422724115) (lf 3539321) (lf 3422724115) (lf 3422724115)) (lf 1417261) (lf 5436448837) (lf 958515)) (node (node (lf 87421443301511) (lf 14228414548) (lf 87421443301511) (lf 87421443301511)) (lf 1482805) (lf 51133264076869) (lf 8523833455)) (node (node (lf 103914654638229) (lf 125358687682646) (lf 103914654638229) (lf 103914654638229)) (lf 1548349) (lf 105181121531399715726917660) (lf 3162407)))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 1335443) (lf 1335443)) (node (lf 8191210140627843072142) (lf 1032299) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 4228341791) (lf 1004422578034032798)) (node (node (lf 92919001391241) (lf 3195229) (lf 92919001391241) (lf 92919001391241)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 1049465172316979368)) (node (node (lf 29138736029701) (lf 116557896908816) (lf 29138736029701) (lf 29138736029701)) (lf 4228259887) (lf 5302181903) (lf 1126035161941164210)) (node (node (lf 84628054144109948558278664) (lf 11275321384) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 34638307680279) (lf 103367511432038939215052822) (lf 3293443))) (node (node (node (lf 11074117765) (lf 3162431) (lf 11074117765) (lf 11074117765)) (lf 88521357631633) (lf 4228358177) (lf 1876069)) (node (node (lf 918828891648401540) (lf 3506533) (lf 918828891648401540) (lf 918828891648401540)) (lf 22542605918217) (lf 99135164195684672269221896) (lf 139104127590605)) (node (node (lf 117108257235077) (lf 10201579544) (lf 117108257235077) (lf 117108257235077)) (lf 16040452239) (lf 14027448521) (lf 7986798679)) (node (node (lf 50029859676187) (lf 12214845494) (lf 50029859676187) (lf 50029859676187)) (lf 9076626847213796245654) (lf 48934106505241) (lf 3490067))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (lf 1859747) (lf 1613893) (lf 108203214782563847118798886)) (node (node (lf 927837191354318991) (lf 3342703) (lf 927837191354318991) (lf 927837191354318991)) (lf 8560118009301034107016) (lf 745551) (lf 16040730801)) (node (node (lf 47832447000599) (lf 13087522846) (lf 47832447000599) (lf 47832447000599)) (lf 3691421747) (lf 5704933395) (lf 16846119099)) (node (node (lf 51129505521685) (lf 126457259802696) (lf 51129505521685) (lf 51129505521685)) (lf 3959840795) (lf 104576584825608357357961242) (lf 3522845))) (node (node (node (lf 22541666230281) (lf 3342673) (lf 22541666230281) (lf 22541666230281)) (lf 125905424130181) (lf 125908377247941) (lf 66527500754985)) (node (node (lf 10403094675) (lf 3244411) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 7315497029) (lf 1007715)) (node (node (lf 118207768879239) (lf 15436374118) (lf 118207768879239) (lf 118207768879239)) (lf 11363464594523139899412) (lf 102762974726248130400632852) (lf 115457101795695841518534718)) (node (node (lf 846764701413228684) (lf 14362329174) (lf 846764701413228684) (lf 846764701413228684)) (lf 4094074925) (lf 53332690001999) (lf 3309863)))) (node (node (node (node (lf 1409359877) (lf 3473717) (lf 1409359877) (lf 1409359877)) (node (lf 18144022470673) (lf 16912466044) (lf 18144022470673) (lf 18144022470673)) (lf 8523341879) (lf 123710025113761)) (node (node (lf 7379454317793767399558) (lf 3162463) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 127005338443943) (lf 118210990497927) (lf 1007723)) (node (node (lf 46732801187861) (lf 9664659472) (lf 46732801187861) (lf 46732801187861)) (lf 7449468967) (lf 14966989007) (lf 8121131061)) (node (node (lf 10330573015638421438472) (lf 123157382692916) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512784544503578662) (lf 135804653068439) (lf 3416479))) (node (node (node (lf 13221798021) (lf 3408193) (lf 13221798021) (lf 13221798021)) (lf 123705863954577) (lf 499761) (lf 107598678076773038304280612)) (node (node (lf 25840603766799) (lf 3424615) (lf 25840603766799) (lf 25840603766799)) (lf 10920940888539839889416) (lf 114912455614661) (lf 69826438291503)) (node (node (lf 117110136348821) (lf 98966515908636) (lf 117110136348821) (lf 117110136348821)) (lf 26941189333009) (lf 14027432137) (lf 16577781943)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 48933972287513) (lf 3277079))) (node (node (node (lf 11208417415) (lf 3408201) (lf 11208417415) (lf 11208417415)) (lf 29139809902597) (lf 46734143692805) (lf 131407143297191)) (node (node (lf 82209907429036952849072140) (lf 3539315) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 483375) (lf 1695949) (lf 130857723297968)) (node (node (lf 30238650327047) (lf 10604077086) (lf 30238650327047) (lf 30238650327047)) (lf 3691405331) (lf 14430150867) (lf 68726792364093)) (node (node (lf 51131384569869) (lf 13422805064) (lf 51131384569869) (lf 51131384569869)) (lf 12685107379) (lf 53332555817045) (lf 3490079))) (node (node (node (lf 79791760533807327459983364) (lf 3473749) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412490009117514285188) (lf 8412670172896167502018) (lf 57731139051561)) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (lf 90673421238059478307602444) (lf 14027432133) (lf 679987)) (node (node (lf 118209782145171) (lf 1335416) (lf 118209782145171) (lf 118209782145171)) (lf 93091568025196665124454420) (lf 14295908548) (lf 1040505)) (node (node (lf 34636696870935) (lf 138553498501216) (lf 34636696870935) (lf 34636696870935)) (lf 95509714816837451367415836) (lf 69825364451415) (lf 3424553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163a3a8c69f0ea1 0xee2510c4930bee 0xed21d8c3b10e12 0x154c2c943b986ca) (w 0x289647f88b29447 0x16462cb86f30b21 0x165e3e187a5110a 0x46c1bd4a27833a)) (q (w 0x28ae1ab87251453 0x2174516c9031109 0x28c64818824945f 0x6641d08a338f86) (w 0x23f251ac11b06ae 0x1c4c33148fd91fe 0x16cc0cc4a378e12 0x3240734a3982ae))) (q (q (w 0x120a064c4eb0176 0x15fc2c086ad007a 0x28ee2b087530eca 0x7a60f480f7038d) (w 0x7cc0fd83e10399 0x28fe51687c2947b 0x16dc0ce8a418b26 0x1bfc2c94a4380f2)) (q (w 0x1c342c04a458dea 0xe82524c765148f 0x15da525c16306ae 0x2402526c5530b5e) (w 0xb241c649019206 0x1c1c2d44a4f8722 0x183c24c85a38b46 0xfe4089837a8b53)))) (q (q (q (w 0x1fd2528c6ff0dda 0x1c0c3b247f591a6 0x295611e81ae94a7 0x1f4a52bc62f0ca9) (w 0x4e42c047d391fe 0x2214481887894b3 0x154c2c7857514b7 0x297e47f883e94bb)) (q (w 0x15e2530c5490c41 0x16c4531c58f14b6 0x1c02532c5530e3a 0x264a46dc7a511b6) (w 0x8f44b04a678786 0x2076474881c94d3 0x29ae46088d91115 0x21ea536ca311031))) (q (q (w 0x297c40d4a6f91fe 0x29c61bb8a5f888a 0xf662ea83d90375 0x21f22eac49d0b4d) (w 0x79c2bd87d511d2 0x1f56235857e8af7 0x168a43eca671349 0x1cb45324a73893e)) (q (w 0x29d6481883c94cb 0x20f23ddc7bb02cd 0x20741c04a779462 0x29c422286ef1082) (w 0xc8418e839e903b 0x29c611a82108643 0x18aa53cc825073d 0xd5c1be4a7b8a92))))) (q (q (q (q (w 0xe04377837694fb 0x269409c89e686ef 0x29fe356876c8703 0x27aa3ccc7990f81) (w 0x21ba3e0c9a70272 0xb8c26e880d114a 0x2a0e24f801a9503 0x15d62ba86ed0af9)) (q (w 0x15f6171879d101d 0xb4a407c55f0b01 0xa841d84a8580c6 0x2a2637e8640950f) (w 0x2872545c40b0ed1 0x1d541764a8d8e66 0x1ef647087bc951f 0x6a548c8ff1035))) (q (q (w 0x26ca4e2c97f138a 0x1acc3b64a938782 0x2a5e4548820952b 0x2a6e1be8a999102) (w 0x1c941ab8a9d8af2 0x22d446c887e953f 0x2a8e32085791543 0xe32552c36d0035)) (q (w 0xa6c1d84aa78816 0x220645488809553 0xb4a541c4511505 0x1db2555c25104a6) (w 0x23a44734aad8d52 0x29bc47248e79082 0x29ce3058a72955f 0x22ea558c6110b45)))) (q (q (q (w 0x1ab436e48bb9206 0x2ad63a985dc9567 0x15e255bc355076d 0x20341714ab98dfe) (w 0x2aee29186ce901b 0x1cfc2508aa5076d 0xd343734aa58546 0x1e7c4134abd8d6a)) (q (w 0x29f41ab881b0742 0x6a55fc72f0e3e 0xeda4a9c95312ae 0xd9455349578e82) (w 0x5d40b5801a954f 0x6a2560c9cd136e 0x107c1cf4ac38132 0x2b1e47f87fc958b))) (q (q (w 0x2b2e15e8ac99036 0x1ffe3ff88e91081 0x20b42cc87a3111d 0x2b3e238864a959b) (w 0x242a568c7570e2d 0x23843c8490b80f6 0x2b56003880915a7 0x2b5e201840905d9)) (q (w 0x13740038ad310d5 0x2b66470886a95a7 0x217a56dc365071d 0x177256ec87b11fe) (w 0xd5c1cf4adf8382 0x101420682ec95c3 0x1e6e3ce879a95c7 0x18f23cec3690205)))))) (q (q (q (q (q (w 0x22cc2b98ae58df6 0xbb23cfc79f10f6 0xe3c1c68431060e 0x1c5a459c3650772) (w 0x22a44464ae786d6 0x2a9a575c82b15d3 0x98415e4aed8252 0x2bc61b582ec95df)) (q (w 0x15e2579c13b154d 0x1d4c38b4af58df6 0x98433f864095ef 0x154c39d858e95f3) (w 0x2bf6575859095f7 0xaba525c73b1495 0xe8a57fc327058a 0x22a44314b0195d6))) (q (q (w 0x1f2e3d187ca90c7 0x15ca581c1490339 0x1e440034b0588ba 0x1e9453c47918f26) (w 0x29e63e2819e8f27 0x12e2563cac710f5 0x6fc1094b078cfe 0x2b462b28ad09613)) (q (w 0x2682583c07d160d 0xed2585c99b08ba 0x2bc612982a915e2 0x200a586c3650715) (w 0x1e8c41648038f46 0x2c3e14f82ec905b 0x208a588c11b14f9 0x2b5417147a38f46)))) (q (q (q (w 0x2b5613c8b0c9047 0xe7a404c80905c5 0xa8c4d54b138dfa 0x21ac26e4b159312) (w 0x101c20082ec90d7 0x2a2c38783908803 0x23fc3e24b178816 0x2c660cf881b9036)) (q (w 0x1ff258dca2510bd 0xc1c1c64b1d944a 0x1c9408d837c963f 0x2b1639a8ac49643) (w 0x1f1c430c8d910c1 0x2b7656e85789647 0x1f12592c6b90c91 0x1e2c0034b2794de))) (q (q (w 0x2364400478b8f1a 0x28e451f85948f1b 0x20062a9873b02ae 0x2c82580cb010b29) (w 0x2c9c0cc4b298f46 0x54c0ce4b2b8aee 0x1cec20e83a4965b 0x2bfe1298afe965f)) (q (w 0xe761d286f50739 0x192a1d2ca751109 0x45c0cf4a7588fa 0x1e9441283a2822f) (w 0x1f2454b837a8f4b 0x2c8c0ce48258dd2 0x2c8e1a780e8952f 0x2c0204bc09701d5))))) (q (q (q (q (w 0x157c2d24b018e76 0xfac1f487169663 0xfae19780d487d3 0x1652599c09d0361) (w 0x2bac2ca4b358292 0x104259bc73b074e 0xd4404b4411860e 0x29b6536837a812f)) (q (w 0x2ce632585030c91 0x22c259dc8030579 0x1bf431f4b3d9206 0x140436f4b3f86fa) (w 0xcbc06c45018dca 0x20062d988009683 0x1dda5a1c07d0581 0x16425a2c6550dee))) (q (q (w 0x2d1e2db848d0c0e 0x2d262ca86fb0ca9 0xe2a5a5c0f50289 0xc143b3870f0602) (w 0x2d3e2f68576969b 0x2d460da81b71501 0x2d4e17282e70869 0x62e00580090315)) (q (w 0x16825aac60f0b41 0x169a5abc5650c16 0x2d663a0817f0ace 0x15da5adc17f1389) (w 0x245252dca2314b6 0x258a48ac07d00ee 0x1c842bc4b5d82a2 0x2d8647f88bc96bf)))) (q (q (q (w 0x2d8e0308063076d 0x2c3407a803b1389 0x2a025b2c365071a 0x19625b3c6bd0d7e) (w 0x28bc25c4b698df6 0x2dae3198662945f 0xe3a5b6c055035d 0x2dbe09a81b10062)) (q (w 0x20a43bb86f9074d 0x230447488d9120e 0x230c32c43a7917e 0x2cdc44686fd1152) (w 0x18aa446c7370b2a 0xe9c32b49078a7a 0x2dc60db85d6966f 0x18f25b9c8a9116d))) (q (q (w 0x1aa43b34b759542 0x224448187d096ef 0x15640db8b7103c6 0x1f4646c88c08ab3) (w 0x18a243dcb6110f5 0x184431448c18a72 0x14e4307862896c3 0x2de6305862496e3)) (q (w 0x6aa45ac8d91169 0x10425bdc1af005e 0x10461c7838d07ba 0x1da45bec70f0719) (w 0x190a5bfc579020a 0xe3412c870f16ee 0xaa41d94b778726 0x2da65b485949703))))))) (q (q (q (q (q (q (w 0xfb25c1ca2d11c5 0x115c3204b85837e 0x6fe0df81f4970f 0x275a557caaf0aed) (w 0x1d9a4ebc6810cee 0x2cf44424b898d5a 0x123422e85950c82 0x1c4c1c54b3d8c5e)) (q (w 0x2e36389838e9717 0x2d423cdc79b000d 0x87c0f181e7014a 0x87e1468a0a83c7) (w 0x12f25c7c60b0b45 0xab41db4b9180f6 0x2e5606582169727 0x28725cbc3dd0869))) (q (q (w 0x9ec1c74b998efa 0x15cc0e982029737 0x23a443c87dd0af2 0x164c44288891206) (w 0x1c842a985af08ba 0xee419683b68fbb 0x1d54176832d86ca 0x18bc32b48858e06)) (q (w 0x2e7639f83b89113 0xee61dc832d172d 0x63258fcb1f071d 0x16620c6c00b0012) (w 0x2b7425c4b9795d2 0x2e7e1f1871695bb 0x85a423c849108d 0x2e8621983b1065e)))) (q (q (q (w 0x12345d1c62f0cb1 0xcb445983b8974b 0x2e921dcc365071a 0x1a2426648b38e6e) (w 0x2dcc3e44ba58a92 0x2e9e2db89da96e7 0x22fa5d4c5af1445 0x154c5a748bf91d2)) (q (w 0x191a474c7190b62 0x18925a7c6af08da 0x18cc3304bab8be6 0x296e2a98a5a975b) (w 0x163a5d7c0330b05 0x21243f04bb1891a 0x2a363968a8c8fc3 0x21325d2c4a11749))) (q (q (w 0x2b6623484dd15b2 0x1d945d9c70b0c99 0x277422e8a06976b 0xdc184827e940f) (w 0x2d0602d8b40976f 0x2eda1f5c05b07d5 0x1a8c3674bb784a2 0x12be22884ae8d9f)) (q (w 0x18d2255c4510955 0x1144254463588aa 0x11fe227847e8953 0x12122b5c4530ad5) (w 0x113c2404485889e 0x120e22784828903 0xac2157c253055d 0x114425642b184a6))))) (q (q (q (q (w 0x9fe128827e895b 0xa0213ec25104f9 0x944141428184a2 0x2aee3518aba8507) (w 0xa52355c6990d55 0x92c14c42958496 0x92e12582968533 0x11a2126c24d06c5)) (q (w 0x112424b4297888e 0x9a6124826886c7 0x119a234c69b0d89 0x1a6c3604467888e) (w 0x1b0634d86c2892f 0x9aa318c69d0c61 0x924136426b8492 0x9b638f8a7c8493))) (q (q (w 0x2c42361c9851581 0x19c445946c58e4a 0x288639b8a209167 0x2d1a53ec72315f1) (w 0x58c5974ac182a2 0x2c462048b4c95f3 0xe9a578c73f15e1 0x13a451d43a78e6a)) (q (w 0x2a962288aa49477 0x1562597c7311689 0x1a6c5b345598c02 0x2cde39c8b36968b) (w 0x2cf2064c0150191 0x1e5c0034b3d8e6e 0x1e3e3c780068f2f 0xaa003c795000d)))) (q (q (q (w 0x1edc079402b8f42 0x1e5640282e281e7 0xb8a3d0c80705c5 0x204417f42e39016) (w 0xc96409832485ff 0x9323dbc8150499 0x20bc1ed424d902e 0xf6e41883da900b)) (q (w 0x1372403c86709b9 0x21b426e480b90d2 0x204e43784dc9023 0x175a26ec87109b9) (w 0x224c2eb48159122 0x205e45786308baf 0x18c2417c8ad0c61 0x237438046319156))) (q (q (w 0x1c0646f87009063 0x1d42433c8fb0ea1 0x23dc3a8486991f2 0x1d46478875090db) (w 0x20123ecc9030fb1 0x240c40a48059206 0xbfe47f82fe902b 0x175a1edc8ff07b5)) (q (w 0x23fc41845d791fe 0x1ece46c87b29063 0x1f7a3e4c8a90f91 0x22a407947df9152) (w 0x1f5e42487d681e7 0xaa3dac8490f69 0x2124192402b9092 0x20de4798836864b)))))) (q (q (q (q (q (w 0x214a3f7c8f30fdd 0x23cc44f484991e6 0x1e56479879490a7 0x18c2403c8f3100d) (w 0x23cc3a8463191e6 0x1f9647a87e48ea3 0x2322437c8f5112d 0x23d43c7487191ea)) (q (w 0x1e8647a87a08f1f 0x1f9a405c8f51015 0x23843f947e791c2 0x2136470884c8fe7) (w 0x1fa242bc8e110ad 0x234c42c47e991a6 0x1e469800690b3 0x2042171c8d305c5))) (q (q (w 0x22943d7481191a6 0x213e452884e8f5f 0x1e5a448c8a51135 0x22944094797914a) (w 0x1ec641d87b09027 0x1f3a3f6c83b0fd9 0x20ec3fc47cf9076 0x1eae41d87aa8ff3)) (q (w 0x6a272c4e50035 0x113c00d445388a6 0x1146228801a889f 0x6a22ac4550035) (w 0x13a400d44e189c2 0x20ee4c3801a89d3 0x6a449c9b90035 0x273400d48979392)))) (q (q (q (w 0x227e4dd801a9137 0x6a452c9a90035 0x249c00d48a99382 0x22b64df801a9157) (w 0x6a457c9990035 0x250c00d48c99226 0x6600c84ea8037 0x13aa469c96d09d5)) (q (w 0x54275400f801e 0x13ae4bd88d2802b 0x115231ac2570c69 0x93c40b445584ae) (w 0x20be127882e902f 0x20ea127c24f0c61 0x25bc449463192ce 0x224e4c088969077))) (q (q (w 0x227a44bc9851135 0x25ac452489b92e2 0x22964bb88a8913f 0x22b2454c9251155) (w 0x25a445748ab92e6 0x22be48888c8915b 0xec200dc93b0035 0x138c51d48c995e2)) (q (w 0x32600480c891a7 0x2cfa46cc6711679 0x29dc22248dd84c2 0x190a46fc41d1496) (w 0x2a241bc48e184c2 0x2245d248f184c2 0x158c239845291e7 0x208a47ac5810b0e))))) (q (q (q (q (w 0xdec12f835b06b2 0xc413f48f786ee 0x23c247cc38f163e 0x23c63918a91144a) (w 0x3c00a80191389 0x289431f48fb9422 0x152423a84ce91ff 0x5ac22749038d1e)) (q (w 0x5ac4e2491182ea 0x58c1d0491382ea 0x1cfc3334927883a 0xe824a1c2a31277) (w 0xd342074969905a 0x1db43b286e70eaa 0x160a4b5c6910d5a 0x1a54266496d88ae))) (q (q (w 0x16d44e7496f8a92 0x1c6c4f149738b62 0x13dc54049778e3a 0x18fc320869905ea) (w 0x156c247879092f7 0x204a4c3c5930b22 0x277a4ccc6050c02 0x26da4d4ca0908ba)) (q (w 0xe3a4dcc425083a 0x26fe1b289bb84e6 0x27064ef867b1411 0x27264f1867b139d) (w 0x1e144e6c77f143d 0x1cb42d88a2293c7 0x28ee29c86209423 0x26ae4ac841d1355)))) (q (q (q (w 0x268638d871f1341 0x1c8423280a30af5 0x237e1fc88de8147 0x10741ab8a6d1495) (w 0x207c45a863e94db 0x2bc601d838a9513 0x2b4a59ec84b08cd 0x15d259fc5570aaa)) (q (w 0x2c9c2ba4b47822a 0x4545b3c19f169b 0x2ae41bd4ba58bce 0x2a3a5dcca9114de) (w 0xc163b68769060a 0x2a3e144828f1045 0xe3401d830b04fd 0x1db43b4870f0716))) (q (q (w 0x2ef638685a69777 0x2b7a5dfc28d1111 0x18563a986150aca 0x52c5e0c35f0741) (w 0x2f0e14c82bc8297 0x2ea5e2c7550ed1 0xfc2414bc78a0a 0x2f2e14686589793)) (q (w 0x12f25e6c1070f2d 0xe8a5e7c07d08ba 0x5444b4bd18516 0x225a5e9ca19001e) (w 0x4142c04bd5830e 0x2d6e0c38b5a97af 0x2f6622584470ae5 0xe4c1c88365078d)))))))) (q (q (q (q (q (q (q (w 0x201c46386aa97b7 0x2f7e17a8bdd8d32 0x1aaa439c80710e5 0x1e6c4284be185ea) (w 0x2f8e223802708ce 0x2b5a5f2c69d0c7d 0x1a8e12986a30662 0x19625f3c6fd0cb1)) (q (w 0xc544444be9809e 0x4640cf43198632 0x22d44754beb80e2 0x18bc3a1863f11d7) (w 0x2cfa5f6c71b0e56 0x2f642bb857508c6 0x2fbe28c865497b3 0x23ba5f4c04d17d1))) (q (q (w 0x18bc31e4bf18f96 0x13d427d864297e7 0x42c08385f097eb 0x21ac40887911132) (w 0xe4438787688be3 0x2fe637e863c97ef 0x18f25f1c57117c5 0x18bc5f444fb89f6)) (q (w 0xfcc0f04bfb8e56 0x2e8e3958ba297fb 0x12ea5ffc6a90ec9 0x1a645f24c0180fa) (w 0x300e01f844e97cb 0x2cb2602c07d033d 0x1c41614b2d80d2 0x218c4764c0784c6)))) (q (q (q (w 0x300e1288c029813 0x792605c1850775 0x9643214c0d8152 0x13bc279879e981f) (w 0x1a6434e863c89e7 0x30460a783a28f3f 0x21aa609c01908a1 0xd0c4064c1590ae)) (q (w 0xaa43314c17867a 0x5444d4c198d92 0x27c64f88019001e 0x169a60dc0d901cd) (w 0x30763a0849f030e 0x1daa60fc5550ae5 0x1e0450e4c218eaa 0x87a612c7891847))) (q (q (w 0x1ce45df421f8cd6 0x1f1c43084bc984f 0x190458e82be9853 0x23ea58ec62f051a) (w 0x145432c4c2b8ea6 0x1ce43178673177e 0xcc41764bbf851a 0x1c2c3aa86670cc2)) (q (w 0x30b63b687690d6a 0x1a24617c49d0999 0x30ce54a88fa9863 0x19a261ac12d0b01) (w 0x1ad43b34c378d92 0x300a61cc2ed15ae 0x3c2414c3b802a 0x30fe41688c4987b))))) (q (q (q (q (w 0x28ce0ce8a330739 0x1fea620ca6f0af1 0x1ffc22247938f26 0x286400c8bd28fff) (w 0x310e2af857e97a7 0xe3a622c3850ed1 0x129c2d34c478e1e 0x126424f8c129893)) (q (w 0x2f2e39c8bca9827 0x1142625c34b01d1 0x1a9431a4c4d825a 0x133401984c48c6b) (w 0x313e24284c48d4b 0x131a578caf10719 0x23e047846f0a82 0x150624f81870b45))) (q (q (w 0x3a2628c56708a5 0x2e02629c34b0196 0x1f2c5814b818866 0x210645f88409607) (w 0xe8245fc4870999 0x120a62ac14f083a 0x121c25b4c578a06 0x22dc4408572896f)) (q (w 0x106c148839e98b3 0x143432a42918e72 0x9641c745118a22 0x9a617d826898b7) (w 0x12a262ec71d14b5 0x317e03085210b3a 0x2ea630c47104fd 0x3a607480eb005a)))) (q (q (q (w 0x184c631c5350c51 0x84419980d498cb 0x356273860d0426 0x6c2633c0bd01d5) (w 0x2652634c093026a 0x1dfc4cb49958f0a 0x1c5a636c99318d7 0x1ab43b24c6f8ad6)) (q (w 0x2e4e39f8b9298e3 0x12e2639c51d0951 0x1b9a63ac48d08ba 0x3c3184c778d5e) (w 0x31e604681b08c63 0x18c600c80150c61 0x263a63dc1631421 0x9fa63ec9890cea))) (q (q (w 0x6c2322c03f0c8a 0x318263fc1ab00a6 0x2e343254c6188e6 0x1e2c4258296971b) (w 0x320e58f827e9903 0x321635882790c91 0x2c12643ca2d1751 0x18cc3244b058e42)) (q (w 0x322e2af85a69913 0x161a646c7371445 0x11745a34c6198c2 0x323e14283b0968f) (w 0x1e6a648c2fb17b9 0x13744c3814d02aa 0x29ac32a4c9390d6 0x11745514c958b22)))))) (q (q (q (q (q (w 0x3266238857e992f 0x2d22630cc61071d 0x1b9a5a4ca2d1176 0x7541014c9b8a92) (w 0x32765ba857883ab 0x2d1a56ac40715a9 0x15243144b478b7e 0x172c2e88576993f)) (q (w 0x328e0ab85949943 0x32962bf803d0b01 0x662116c22d1749 0x9043124b4d969a) (w 0x329e0898198974b 0x189a654c2330331 0x86c3124cab8a5a 0x32be11e8624995b))) (q (q (w 0x161a658ca9906f5 0x272a09ec13d08e6 0x153c3134cb38efe 0x32de24d8660996b) (w 0xdea65cc6110c49 0x23ac3204cbb823e 0x1cf42d348eb8e86 0x32fe04e81ac997b)) (q (w 0x313a2eac73d0ba9 0x15243598c4f8d4a 0x25a44474cc19936 0x330e59d88b892d3) (w 0x2b0a662c7a31171 0x454400423b8476 0x331e2a7862a9587 0x33261ab814f0741)))) (q (q (q (w 0x3322665c8610971 0x8fc3144cc9885a 0x168403085a4999b 0x129625285a2999f) (w 0x192a668c6ad0c91 0x8e43124cd38902 0x335e20f83a099ab 0x33663b383830c91)) (q (w 0x120a66dc5f30c41 0x67266ec6ad0d66 0x157c3ea4cdf80f2 0x338e099858099c3) (w 0x333a672c70d0ed1 0x1da2673c7030e1a 0xd5c1bd4ce983d6 0x14f423684c699d7))) (q (q (w 0xda42b3810299db 0x52677c16d024a 0x1d0a539c5a914e6 0x1ab46104cf18cfa) (w 0x33c63978cf099e7 0x129630781770949 0x29ca481c0931205 0x2240bb849f19da)) (q (w 0x1c742d8874294e7 0x33d6319864a99db 0x2ad267bc22b0331 0x32c42bc4ab58c16) (w 0x33e638687649963 0x292a67dc5350c41 0x292e2168163159a 0x84a566ccb31385))))) (q (q (q (q (w 0x159c2ea4cfd8826 0x33fe09881aa8bab 0x29fa680c09d11f1 0x339c2ee4d038816) (w 0x341e36586de9a0b 0x18f2684c2b30d2d 0x342e22684470cde 0x310a686c139101d)) (q (w 0x15942d24d0f88e2 0x344e19586ce9a23 0xb4a68ac549099d 0x2240d74d178546) (w 0x23943a14d1982ea 0x1d0c5c185949a37 0x3476396844b0892 0xeea655c5f31955))) (q (q (w 0xdcc4184d1f8e82 0x348e15183b69a43 0x6b2692c139071d 0x2cc2693c033007a) (w 0xd1c2224d298e82 0x9d4092838e9a57 0x34be04e81ae9a5b 0x346a680cd010359)) (q (w 0xef41c64d1b944a 0xef413a8ada9a63 0x1a9428184849a67 0x46c51c4d35898a) (w 0x34e652283a29a6f 0x5400780191075 0x4d441d49e593ca 0x129c6284d3b824a)))) (q (q (q (w 0x314639e85a30b4a 0xe8c20a80ed1045 0xe2a69ec39f0522 0x1b7a69fc27506ce) (w 0x1db457186c90692 0xa7c1a482d49a83 0x351639f83b29a87 0x198c332873d0951)) (q (w 0x2b9e39f8ae69a8f 0xc1c6a4c03f04f9 0xc9c1694d4b8c8e 0xc7c14a4d4d85ae) (w 0x250a6a7c6550cb2 0x1ba41d04d518c66 0x2b8c61046e98dde 0x4843cd4c2185da))) (q (q (w 0x159455a4d53821e 0xf961f281ca956b 0x355629a853d0029 0xe826abc71f0e85) (w 0x28c40ab873b148a 0xf741764d59945a 0x329e10e8ca69ab7 0x3542108c3e50421)) (q (w 0x2f4413543e58d0e 0x20243cb87e702ca 0x1442ca426b901a 0x238c4168a2d0746) (w 0xd8a3f3c16511de 0x204c4344bd18a1a 0x6645f887429aa3 0x23662a988d89abb))))))) (q (q (q (q (q (q (w 0x12344598a6b0b21 0x358618182cc9abf 0x26ea6b1c1790b4d 0x8846ae49bb8282) (w 0xef409a89be9acb 0x25f63bf897c937f 0xb4a5f8cbf1033d 0x133a017c273005e)) (q (w 0xaa45b5454d8a9a 0x153c12280ea96d7 0x20a43e886569acf 0x331e1228cc69ad3) (w 0xf1a6b5c2791649 0x3dc1f64d6d8566 0x35c628184809adf 0x351a61bc29f186d))) (q (q (w 0x12a26a3c6650a3a 0x69a6b9c6630a46 0x2ab26bac175010e 0x2740d44d7787de) (w 0x339667285808353 0x20c228fc51f0c55 0x1cfc5b54d798e96 0x17560b685d496d7)) (q (w 0x1b9a6bdc03f0901 0x260a6bec6b30a86 0x1134417497d92fa 0x205e2268816905f) (w 0x34ea127c44d049d 0x19bc5d149838272 0x2fee3378bfa9747 0x33b25c0c73f1701)))) (q (q (q (w 0x1c6c6784ced8e5a 0x34ee3458d4299e3 0x34b2685c71b1a15 0x1a2c61b4d2d8786) (w 0x350e1e08d74986f 0x249a116c5bb0459 0x1c8c47045bb8e76 0x237e11088de91c3)) (q (w 0x328a493c66f17d9 0x16bc46c4bed8e76 0x2ee63928bb891b3 0x13ca5e7c67f179d) (w 0x1cb462e44f38e42 0x2d2639b8b4898bb 0x23723f3c73b0fcd 0x47405148dd8e46))) (q (q (w 0x2c763398b1c8147 0x3182651c73b1a71 0x1a2c6a04c61963e 0x27c00480a09a73) (w 0x19943828668813f 0x19961b48d2c8143 0x30d2334c673184d 0x1c8446c47058ac6)) (q (w 0x2f3e2df8bce91b3 0x3172279c4f109e5 0x22c4e24c278b62 0x179426e408b9326) (w 0x1c8c3204c358bbe 0x2f3262ec62f04c2 0x30ea5e6c97d0222 0x291c5454c3b8032))))) (q (q (q (q (w 0x275c63e4a47827e 0x2454485892893af 0x19bc68d8c5c9217 0x34842bc4c7d8e56) (w 0x3b45f488229a37 0xdf41bc83170796 0x1e8c57083a3057a 0x1ce41ab882d1006)) (q (w 0xde218bc97d051a 0x1e8c18b82bd05e6 0xbce14683571006 0xc6419187930579) (w 0x19a414687390ce6 0x2fa40768796862f 0xdf432083a3004e 0x1fec5488a251462))) (q (q (w 0x2b341ab87230ffa 0x19cc13087390c5e 0xdf2191c97d051a 0xd5c3d182f3003e) (w 0x155c38042f3959a 0x2f843cb84670e8e 0x25ec01084b309ee 0xbcc45c86410c7e)) (q (w 0xc8c15f82bd0092 0x20343ca884f118e 0x19645df8acd0e46 0x18bc39c828d0ce6) (w 0x1a6c1308357062e 0x1c0218bc97d0cd2 0x1c02191c74f0aba 0x21343a48467167e)))) (q (q (q (w 0x25f427b886b17ba 0x1e2c2aa8b3c8797 0xf2c3a783230e02 0x12cc27b82f5062e) (w 0xbcc45c86410c7e 0x1a6c5df8acd0e46 0xafc02482bd0cd2 0x1ce414686730cb2)) (q (w 0x11a2179c97d0c5e 0x99c1be42f591a2 0xc8e4be8c80862f 0xf2e35a834f0dcd) (w 0x7ec00582390399 0x119e5db827f03f2 0x1c5a2aec7531515 0x21ec45947018c6a))) (q (q (w 0x1e56281876c8f27 0x208e5188a2d1945 0x2c142bc8d531869 0x1652426c97d0e4a) (w 0x12342db855b029a 0x3314320455b8e6e 0x288a59ec72306fa 0x195a51fc199147e)) (q (w 0x1cdc5054b139626 0x123432a4be98e5a 0x66a651c62f1903 0x10243b64d2182ae) (w 0xa841694d2d8d6a 0x5b444b4d41810e 0x19f44cb4d7582ee 0x4400481469aff)))))) (q (q (q (q (q (w 0x5342498ad2828f 0x2b4e4be8c8d0b1e 0x360640588a10c11 0x16526c1c9cb142e) (w 0x31326c2c737091a 0xd7c1d14c4d8282 0x1ee40914d8782ba 0x6aa091c97d0f16)) (q (w 0xbc412447b98786 0x31e609a8c7885e3 0x55c678882311c5 0x2e0c67648238b72) (w 0x3492508ca111707 0x1612641c1391906 0x17ec4fb4d898906 0x17e44b245fb8bfa))) (q (q (w 0x26da2fdc5fb12ba 0x26b22fec7290e5e 0x27ca4d6c72d0e5e 0x26b64d689b30e76) (w 0x1aaa6c5c29d0599 0x147c31242fb85f6 0x5740b281228a3f 0x150c3134d8d82ae)) (q (w 0x1e8c51288dc9b1f 0x46c6ab88ef11ca 0xd946984d918b82 0xccc1868d5a9a63) (w 0x84c53881f303ea 0x14c02b85a283e7 0x1cf424e8b56861b 0x10b40b1839c94e3)))) (q (q (q (w 0x356e42d836296af 0x672514c3591451 0x2d426c9c151044a 0x25f40f14b5192fa) (w 0x2d164be8b4483c7 0x2a3a47bc97d11ed 0x25f44bd4a8f92fa 0x1e2e4be878a92f7)) (q (w 0x1e3a003c97d000d 0x25f459f478f92fa 0x1e6e4be879a967f 0x1e5a3c8c97d0f21) (w 0x25f4406479792fa 0x15f64be857c901b 0x1e82404c97d1011 0x25f417147a192fa))) (q (q (w 0x261e4be898685c7 0x2a025ecc97d17b1 0x25f460b4a8192fa 0x2f8e4be8be2982f) (w 0x324a2f8c97d0be1 0x25f469e4c9392fa 0x354e4be8d529a7b 0xb52135c97d04d5)) (q (w 0x92a4bec0870542 0x20326cac7970fee 0x1fdc14a4d978f2e 0x5842c94d998f2e) (w 0xa8c34386629b37 0x13dc3554d9d8c66 0x1c8c3178c5d0c7e 0xa6c1db4d9f84c2))))) (q (q (q (q (w 0x1dac61087030e1e 0xedc14d82ec8ed7 0x3086381870f0eaa 0xec01b81cd03f1) (w 0x1e2c3d341cd8016 0x2f642e68d5083f3 0x325a3d3ca6f1062 0x55c51f48318c5e)) (q (w 0x325e08a8bd98e76 0x3546359853f0db9 0x12d26d0c79b09b9 0x195a297c52f0912) (w 0x20b445d83a30dfa 0x16926d1c8ef11c6 0x36962b3874102fe 0x1d0a6d3c26106f9))) (q (q (w 0xc4167472f8e5e 0x1c3c3b24da985aa 0x171c2df89e69b57 0x1ca43958a0c9b5b) (w 0x2841298b0e9b5f 0x36c61df832c961f 0x36ce08085db0395 0x288a694c1791a51)) (q (w 0x12ac2d14db58b66 0x354c40b4db798a2 0x1eea6dcc48d091e 0x54451f47bb8f1e) (w 0xba42074dbb844a 0xef45864dbd85ca 0xa9425386669b7f 0x3b409142a58e7a)))) (q (q (q (w 0x17dc2fa886a8247 0x4d41df8b9a9b83 0x2e618880b89b87 0xc4639283f91975) (w 0x25cc4e885bd13c1 0x32ee22c8da092e7 0x23a42b9811d021a 0x12242a987190b6a)) (q (w 0x1cfc6914dc5891e 0x11cc09b85869a47 0x37261de89ba9b8f 0x36726e5c1410b09) (w 0x15c2544d9d8e7e 0x373e13082c29b9b 0xd8a6e8c5b90e85 0x23ba6e9c86b10ae))) (q (q (w 0xeda59dccf11676 0xa345704dd582f2 0x37663e5819a9baf 0xb02411c28d1045) (w 0x330c31f4ddb851a 0x20843e48ca69987 0x356e3cd8d5a9bbb 0x2fb26efc03d0901)) (q (w 0x1d926f0c3a30dfe 0x191a350c6a10d4e 0x69a353c6491a92 0x17c5b64d49825e) (w 0xf407b845096db 0xd941df8c829bc7 0x37962af8ca49907 0x379e04e817114a9))))))))) (q (q (q (q (q (q (q (q (w 0x37a61e081710761 0x1e6a5c3cb870b09 0x16341ce4deb82b6 0x1a8450a4ded9746) (w 0xeea350ca190efa 0x117462e4a15886a 0x7e60fc807e9433 0x2da624a816516d1)) (q (w 0x20b445d8be7073d 0xa346f6882297cf 0x238c45d88ef105a 0x3176384838a9047) (w 0xaf26f6c07d0585 0x18c2554def951e 0x37ce5168d849be3 0x18f26fac25906ed))) (q (q (w 0x120c2bf4df7916a 0x16fc08d8bb89bf3 0x18f458d84b49bf7 0x98439183789637) (w 0x17602e84aa9bfb 0xb526ffc03b04f9 0x302425d4e0180ce 0x1904134863c9813)) (q (w 0x11742f08c1e84d3 0x9741a182c29c07 0x21ce43985329c0b 0x2fec2c681571a9d) (w 0x66a5fdc62f0e56 0x1902703c14d0216 0x2e8a704c26308ca 0x188a147c28f092a)))) (q (q (q (w 0xa2c3c84e0b8a96 0x5543cd4e0d9012 0x1842544e0f829a 0x1240238de09c23) (w 0x1443cd404782ae 0x6e61e981b89bc3 0xf4e21184191019 0x23da211c4351a3d)) (q (w 0x195a709c37704b6 0x1ec25d4e158dee 0x35260488d489c2f 0xb325b4c29316d1) (w 0x203270cc28504b2 0x5540cd4e1b84ba 0x1441604e1d80d2 0x38861b180491c3f))) (q (q (w 0x28442c7804f0245 0x28b42d885530e5a 0x388e5668ced11c6 0x1cb411281511ab9) (w 0x389e19185729c4b 0x383c3cd84950b29 0xa5c2e58c1e9c53 0x2052715c85109ba)) (q (w 0x18f446d8be307ae 0x18bc56986ab0e9e 0x42c08c8e29119a 0x15ca5f1c553145a) (w 0x2a3a27dc46309f6 0x64c70282c117c6 0x42c08c8a2d191a 0x111410d862697c7))))) (q (q (q (q (w 0x211c12683d1079a 0x14640c88b489c5b 0xf3c43584450926 0x21b62e9886d07aa) (w 0x236c50085491c59 0x12c45f185f310da 0x23bc40188470e5a 0x289431784fb06de)) (q (w 0x154c2d888e514de 0x4643c887970e3a 0x33b447188bb051e 0x42c3c2877f141a) (w 0xb843db88da90db 0x1c43687b78d3e 0xdbc2a9872d0e3a 0xa3c317810b0232))) (q (q (w 0x283467688e31176 0x1454234486d8efe 0x249c15a88891746 0xc6446688d717c2) (w 0x1aa4205876c8633 0x14566858941138e 0x1cb4714877f0631 0x22ec5168515138f)) (q (w 0x42c08c811511c6 0x29bc512862f09f6 0x154c2d88ced11ca 0x184c5e94ba38e3a) (w 0x342e2058a9512ca 0x1dfc2a4862713c6 0x86c4a88a011c5b 0x9341e883cd088a)))) (q (q (q (w 0x17bc2e485cd11b6 0x1cb47148797113a 0x1dfc317836f145a 0x182442988949c5f) (w 0x165465085130bde 0x1dfc717814d1b6a 0x28b447788470e5a 0x13d42238e2511c6)) (q (w 0x154c2bc84650aee 0x16c467688e514de 0x173446d4e2f8e3a 0x2f9415b88889c63) (w 0xa3c7174e338d36 0x38be67688e31176 0x2fbe569849317dd 0x9745a24e3589ba))) (q (q (w 0x38d271bc889057a 0x53470780070f6e 0x38bc11585e31aba 0x1cb4317828f0f0a) (w 0xdbc47188bb145a 0x11942bb84f5088e 0x239453785530af2 0x38be38e85b119da)) (q (w 0x38bc71ac77f1419 0x2a5430986309c5f 0x8e4205855d0c4a 0x8c404046318d42) (w 0x38be7178c6a9c73 0x32842898bdf124d 0x381c6da85950576 0x1f2c39689c7029a)))))) (q (q (q (q (q (w 0x238c45d8a2d11de 0x11942bb84f5088e 0x239453785530af2 0x271e38e85b119da) (w 0x1e443db8bef10d5 0x22ec5168553000e 0x1d6c1b088da97bf 0xaec289892712f6)) (q (w 0x5347038db50b2a 0xa3c4e385e117be 0x23bc3e5872d0c5e 0x238c45d8a2d144a) (w 0x11942bb84f5088e 0x239453785530af2 0xcf438e85b119da 0x204444c85ee86c3))) (q (q (w 0x38bc1b08e348eb7 0x22742f749c786de 0x16542c78e0f1942 0x13d422388e3145a) (w 0x29bc2a985770af2 0x8fc4914bef91ca 0x38be3bf862512ca 0x1dc717854d1235)) (q (w 0x2fbc2f9822b033e 0x1cb426584870b1e 0x238c51688ef0f96 0x154c2bc84571c4a) (w 0x16c467688e514de 0x17ba2a6c6890e3a 0x38ee710891b89ae 0x8ac42d889d17de)))) (q (q (q (w 0x19c0cd819f1c1e 0x200c3e5872d0a9a 0x15e427a844711de 0x154c2d8871d0aee) (w 0x194467688e514de 0x15e4232845d0f0a 0x33b44728a6f0aa6 0x38ea2a6c71d0b62)) (q (w 0x280271dc85b113a 0x121c2c785f31c5e 0x110c0cf80670996 0x38f6344872d0efe) (w 0x38fe2f784d706c5 0x383c115885b113a 0x19c0cd819f02aa 0x38f2720c4870996))) (q (q (w 0x238c51688ef0f96 0x154c2bc84571c4a 0x16c467688e514de 0x2fba71ec3470e3a) (w 0x8ac42d889d1c7e 0x66c0cf81551c1e 0x13d422388ef0f96 0x29bc2a985770af2)) (q (w 0x38f42a64e3f91ca 0x342c4a2454d938e 0x8ac2e4877f0c4a 0x381c0cf8bdf0436) (w 0x1f2c471836f0e5a 0x13d42238e2511de 0x16c438e85770af2 0x33b44728a6f0aa6))))) (q (q (q (q (w 0x8fc31549c793a6 0x245648a854f1a17 0x18dc3c28a07138e 0x274c712895908ca) (w 0x29bc2a9857908ba 0x18bc38e85b111ca 0x33b447188bb051e 0x274c48a8e3e938f)) (q (w 0x2564232872d0f0a 0x154c2bc845d1c4a 0x16c467688e514de 0x15362a689c70e3a) (w 0xb845f282b71c6d 0x214c40383630c12 0x17ba170c5131092 0xb8444a88538f0a))) (q (q (w 0x289447788030e5a 0x111c71288e31176 0x15e422e857709ea 0x29bc65087890aa6) (w 0x1c742d88ced11ca 0x2f9460a42e180d2 0xb841b082bb06c6 0x15dc27a8447144a)) (q (w 0x32842a9857908ba 0x16c467688e514de 0xb8603485130e3a 0x2f7a1b0c7890a99) (w 0x178c6ae814d02aa 0x111c471872d0456 0x1c742bb857909ea 0x239453785530b62)))) (q (q (q (w 0x18c44ca454d99da 0x153449e8e2512aa 0x154c2bc84650c5e 0x16c467688e514de) (w 0x26341b0836f0e3a 0x180c4cb463186c2 0x163c7078ca109ba 0x111c22b8e410b2a)) (q (w 0x154c2bb857909ea 0x263c4c486891322 0x23bc3e5872d0f0a 0x239453788e3145a) (w 0x18c438e85b119da 0x154c2bc846508ba 0x16c467688e514de 0xd863c483610e3a))) (q (q (w 0x21b44a88b17140d 0xd8408a81050c6e 0x278a318c77f0f0a 0x964318486d962e) (w 0x93416d86ab124e 0x172c2e9857311b6 0x1944477880317c6 0x136c71488cd0f2e)) (q (w 0x4543c2851517be 0x46445d828f0216 0x29bc51284fb06c2 0x1c741b7862f11ca) (w 0x33b44718a2d0b62 0x31d228ac5530e5a 0x1e145d1463180fa 0x218c31883610a2a))))))) (q (q (q (q (q (q (w 0x14562d88ced11da 0x1e6c2ca80691c3d 0xffc22246319c1e 0xb0414c82df0636) (w 0xc6e0c881931c0a 0x24562ca851306c5 0x20cc3f8831b1b6a 0x216c08a87910f1e)) (q (w 0x154c08c810b0c62 0x16542898e20927b 0x24f24aac5531b6a 0x216c4aa81550f0a) (w 0x16c42a9872d0c62 0x28b44778803108e 0x42c08c8ced11c6 0x190412c886c927b))) (q (q (w 0x1c74223844d1282 0x41467688e5144a 0xc6c5d4444d822a 0x20cc3f885e10b96) (w 0x12243c8878f09ba 0x13cc3cf8b07091e 0x24f45e7845d160a 0x1cb438e844d0c62)) (q (w 0x211c1b785b10aa6 0x289453788ef1006 0x218c4718a2d11ca 0x46408a8ced11da) (w 0x2c5c4a8431b8216 0x9643bf844d943e 0x200c5088193057e 0x4540828ced11de)))) (q (q (q (w 0x21b634e87b69067 0x64c15f82590899 0x20cc3bf8915020a 0x1e3c42d87f10532) (w 0x16c42a9872d0f36 0x238c51688ef1006 0x42c08c811519da 0x110c0ce444d867a)) (q (w 0x16c4226815500d2 0xc6c67688ef0f96 0x21dc299444d8f0a 0x2c1c24784890f36) (w 0x11345e7845d09e6 0x23b443188e50b62 0xd1c085811919da 0x17cc717444d8636))) (q (q (w 0x34744de858f02a2 0xc6c1a3844d0892 0x16c42a9872d0e3a 0xc6e67688e3145a) (w 0x13cc3cf85cb0be1 0x2f3c22e8b05091e 0x23945128a6f0aa6 0x144c08c88ed10c6)) (q (w 0xd8428a831a889b 0x380c1b1431b8f12 0xd863cd885b09ba 0x15ca18dc31b18d5) (w 0x1e6c61a84dd08c6 0x361c34d8da08a2b 0x202a2f8c28d0cd2 0x361c42a82b717ca))))) (q (q (q (q (w 0x11c2f88d5b06c6 0x328427a845d08ca 0x1c742bb85791a42 0x29bc47787cb105a) (w 0x2b3445d88e5144a 0x16c42a98bed0a26 0x238c51681571b6a 0xbd2419c72d19da)) (q (w 0x19a43c8841b083e 0x238c45d828f1046 0x13cc3cf836085eb 0x356c5e7845d089a) (w 0x218c4728a2514de 0x42c08c851311da 0xe7421d82c086c3 0xd84596828b00d2))) (q (q (w 0x20cc08c810b05ea 0x200c3e5882d0e3a 0x2fb42898acd11de 0x55c6da85b10aa6) (w 0x1cb467688e3145a 0x93217ac31b18d6 0xc5414c431b87a2 0x201a1b0c2bf0586)) (q (w 0x17bc5f788950a26 0x15dc2bc84f51942 0xf464728a6f0aa6 0x17dc6ae8e0f1869) (w 0x1c742bb872d0c3a 0x239453785530b62 0x1a40cd443b99da 0xd8a226ce0f0f36)))) (q (q (q (w 0x113442a8595000a 0x13ce26e880b1c1e 0x1654411c051057d 0x3ca48ac15500d2) (w 0xd7c11482230372 0x1eac3cd80810296 0x119402384dd0f9e 0x348465084f508ba)) (q (w 0x1c742bb85791472 0x16c42a98bed0a26 0x20639681571b6a 0x6e612482db0499) (w 0x1fac2e6836111b6 0x1f42448c930fe2 0xc8c3c78797102e 0x5540a681571c1e))) (q (q (w 0x13d4516858f0892 0x8a66818a088447 0x2fac3e7c4430585 0xc8c49ec0210052) (w 0x88a4a0c449091a 0x5340ab800710da 0x28b42c7844902aa 0x250627a89408447)) (q (w 0x15e44a0893d0445 0x1f2c1b7871d0aee 0x239453788ef1006 0x154c39685b10b1e) (w 0x53467688e3145a 0xa624a0ca1102aa 0xbc412482c105b2 0x10bc222495586c2)))))) (q (q (q (q (q (w 0x92416d82d905ee 0x8a44a8442f85e2 0x263e3c28a1e9313 0x4543bf89919312) (w 0xc8a4a0c2f51282 0x5540a68223091a 0x13d4516858f0892 0x300428784dc8447)) (q (w 0x383c003832310da 0x16340a68157088e 0x200c01487ce932b 0x13d44ca8beb0042) (w 0x218c2bc8ca11c3a 0xdbc17a88e311da 0x15dc47787cb0e5a 0x29bc2a985b10e3a))) (q (q (w 0x1f3e4a08ced11ca 0x24724dec44317d5 0x2b644ec89fb1c16 0x1c403b821b0c3a) (w 0x66c6ae851300fa 0x111c27a87cf0b2a 0x1c742bb85791942 0xbd42d885530e5a)) (q (w 0x239453788ef0f96 0x17cc67688e3145a 0x370442947cf9282 0x1e2c44a8791022a) (w 0x154c471800710da 0x464085871d0e5a 0x172c1b7815702aa 0x1dfc304485399da)))) (q (q (q (w 0x214c26885e5123b 0x22840a889410b96 0x1f3c08c810b0f1e 0xd1c29945e582aa) (w 0x17fc600842f0586 0x26546e0832309ae 0x20e43c8858d02a2 0x1fac003886d10ea)) (q (w 0x55c0aa878f0f2e 0x54448e483986de 0x1e240aa878f1142 0x15cc41c84d109a6) (w 0x154c396871d0bca 0x211c47182f50b62 0x239453788ef1006 0x250467688ed10c6))) (q (q (w 0x64c0c8810b0232 0x24520c8ccb30f9e 0x1fb4318879b05e2 0x1c12489148327) (w 0x28b416e886d0fd2 0x29fc20589508bcb 0x1fc43f589548c63 0x123c3f4c78f0f2e)) (q (w 0x134c715807d091a 0x29bc2f2877f0c12 0x229c2ca851311ca 0x42c38e8d1d0326) (w 0x200c4718a2d0232 0x154c2d88ced11de 0x316c16145e58e5a 0x236c1aa835d182e))))) (q (q (q (q (w 0x123424788170f2e 0x134c2e98e2b00fa 0xf1c3bf860909b6 0x4140c785e5072a) (w 0x229c4a085950a26 0x42c0c88d1d0326 0x238c51687cf0232 0xdbc17a88ef1006)) (q (w 0x33b44728a6f0e5a 0x6462d8871d0aa6 0xa346ed82f1057d 0x64e3cb8d5b0fd6) (w 0x287a0c8c7890321 0x4544c845d39312 0x1f3c17a81910c0e 0x188c4fd41919282))) (q (q (w 0xafc17882c085eb 0x6460c88c6a8bcb 0x188e01084b30645 0x144c01084b315b1) (w 0x67a3e7c5950336 0x1f2c21d861d0042 0x154c2bc857711de 0x16c467688e514de)) (q (w 0x32843e7443b8e3a 0x15dc2bc84f51b6a 0xfdc6cf461d8aa6 0x1dfc4d3826106ee) (w 0x11242f784d71ab6 0x9843af83769073 0x1e1441c475f9b22 0x55451287a308ba)))) (q (q (q (w 0x1c742bb857909ea 0x233444e88e514de 0x1cb42c78449089a 0x5344718a2d0aa6) (w 0x33b447787cb1422 0x2832429c1cf0b62 0x2ed2453c3b70e7e 0x26bc4da89158d5a)) (q (w 0x2d0c142877f114e 0x236c1aa8359182e 0x5242f784db0b9a 0x73c226889d08ae) (w 0x9643cb882f0f96 0x1fc4191848d06c2 0x5540a686230f1e 0x13d4516858f0892))) (q (q (w 0x15e42bb822302ae 0x23bc40188e514de 0x16c45088ced11c6 0x1e1438e872d0aa6) (w 0x38cc26e422390a6 0x22ec4728a251ab6 0xdda429c44911c6 0x1dfc4d3826107f2)) (q (w 0x13d451287a31072 0x233444e81550aee 0x1cb42c78449089a 0x28440a688e3145a) (w 0x15e422e88ef0f96 0x33b44728a6f0aa6 0x24fa226c71d0b62 0x1cb422688e90ebe)))))))) (q (q (q (q (q (q (q (w 0x1c742bb88ef0f46 0x239453785530b62 0x2542226c22319da 0x229e11588398efe) (w 0x88c2268623033e 0x5540a688ef0f96 0x1cb42c784491422 0x15e427a88e3145a)) (q (w 0x154c2d8871d0aee 0x24f467688e514de 0x16c42a9871d0af2 0x29bc47788030f96) (w 0x269a111cced11ca 0x247608d844d8efe 0x63c0c883c90446 0x22b600c88ac8447))) (q (q (w 0x153249ec4db0bdd 0xf4430184f30c5e 0x1f2c39689a3134e 0x32844718a2d11de) (w 0x11742bb84f5088e 0x239453785530af2 0x20cc38e85b119da 0x1a641fc83d089e7)) (q (w 0x1cb46c8826106ee 0x15e422388ef0f46 0x29bc2a985b10e3a 0x13ce2798ced11ca) (w 0x28b44d189950f9d 0x67a2a6c4471c3a 0xc8c5f7807d0456 0x1f2c70e814d0b1a)))) (q (q (q (w 0x15e427a844711de 0x239453785530aee 0x1a741ad88da8d33 0x66c30e86230d3e) (w 0x153434c86238b2a 0x238c516872d09e6 0x1f2c70e88ed10c6 0x13d42238ca111de)) (q (w 0x16c438e85770af2 0x33b44728a6f0aa6 0x137430189a689e7 0x66a34cc9a31c1e) (w 0x20cc34c859505c2 0x1e8c3e5872d0ebe 0x32844718a2d11de 0x15dc2bc84f5088e))) (q (q (w 0x23a42a985b10e3a 0x2394537822309e6 0x1372170c19119da 0x14b4287821b05ea) (w 0xc8c03e8c01033e 0x17cc0a6858d1c1e 0x153431184471c3a 0x111c6508e1d145a)) (q (w 0x154c2bb857909ea 0x16c4396871d05c2 0x239453788ef0f96 0x33b4476886311c6) (w 0x2472111c2230322 0x26f20c8c2230322 0x15e401482c30f96 0x239453785530232))))) (q (q (q (q (w 0x23bc401871d0b62 0x1e240c8807119da 0xfdc132837680e3 0x88e0388c6a8323) (w 0x29ea170c0491c71 0x4c458b42f5847a 0x964279c94513ba 0x1aac10d892714f6)) (q (w 0xc6416d83cd088a 0x1e6c465831b049a 0x18bc46d80f10f2e 0x38b44ef431b9176) (w 0x356c0ad88390482 0x13c27a8acd0636 0x24dc3968a2d0b1e 0x29ec279431b9402))) (q (q (w 0xffc222821b1402 0x305c15e825904ba 0xa3446d839706ba 0x1e5c6ad88350c5e) (w 0x13c566831b02ba 0x24dc3968a2d0b1e 0x355400788ac8637 0x90428f862b120e)) (q (w 0xc6c4cf8b0b127e 0x17342f185e1126e 0x154c38e84d70b92 0x238c50882230b62) (w 0x33b44778803108e 0x1a8422e84650c6e 0x1dfc11189368637 0x86c15a844487ff)))) (q (q (q (w 0x1aac53d8889124e 0xf5450089df08d2 0x1e9c16d82df07e6 0xd8c2f7862f11b6) (w 0x225446388cf01e2 0x201c405879b10ae 0x2b3439684dd10d6 0x238c45d88ef108e)) (q (w 0x1194027857709ea 0x2394537857908ba 0x1c742d8855319da 0x36c456b8bba87ab) (w 0x28344c283bf0e7e 0x1312279c6a1136e 0x33fa2a6c6890a92 0x26dc4a8823d077e))) (q (q (w 0x1e2c0ad862392ca 0x1a660a485ef112a 0x28440a484f3143d 0xbd44b2475f8c6e) (w 0x31ec31b87a79352 0xffc1ea84930ebe 0x29bc2bb85790636 0x28443bf871d11ca)) (q (w 0x33b44718a2d0b1e 0x28042a9872d0b62 0xc6e3bf89a70efe 0x115c4d4854d1419) (w 0x1e1418d43d58c6e 0x1edc2f88d5a8637 0x1a7446d80f1000e 0xc6c34f84d909b6)))))) (q (q (q (q (q (w 0x20b4566846508ba 0x15e427a88bb11de 0x1c744728a6f0aee 0x238c516858f009e) (w 0x154c39685b119da 0x1fcc4aa431b9422 0x1d7e403886b0fc6 0x1ede356868f0dcd)) (q (w 0x2a9a3e7c77f126d 0x1792419c131077e 0x255241ac8db0732 0x93c40b87e30ff2) (w 0x2b642f18622849f 0x2f0a311c4f50926 0x8bc3a8842f05be 0x1fc46d8699068e))) (q (q (w 0xd8c4aa882f09ae 0x3c40a485530c46 0x5740ad89a7109e 0x20dc566804f0646) (w 0x1fb442588490fde 0x13d414b88510f56 0x17343af42df9402 0x1fa4078824f11b6)) (q (w 0x1fac2e68834849f 0x1e6c3cb84dd102e 0x12cc246824f02ba 0x2b342a982df0912) (w 0x174a127c04f09ea 0x105c10242df8bc6 0x59c061822116a2 0x22543de87b10bde)))) (q (q (q (w 0x201c43584dd1502 0x6d4102442f959a 0x17bc0b38221082e 0x1fdc43787a10f32) (w 0x145c24983610fe2 0xc5402782df085e 0xb0c1a18347057e 0x28342a689de85bf)) (q (w 0x269c16f828d1402 0x117c0108029057e 0x284438e824f0006 0x23bc3f08803108e) (w 0x163c24384f508ae 0x16c467688e3145a 0x93e3bf85530e5a 0xb7e22f84891b41))) (q (q (w 0x15dc2bc8785049d 0x33b438e88e514de 0xc6c3e785530b62 0x1dfc50b424f8446) (w 0x26da127c24f062b 0x93a18dc9511066 0x1a84442424f8f12 0x188e1568666885f)) (q (w 0x1db45fb86a9181d 0x178c2f58da08d33 0x941614751823a 0xefc4da475f803e) (w 0xc6c49b4799926a 0x122443984bc8f43 0x1ef63d089e28f63 0x305c16080df00fd))))) (q (q (q (q (w 0x81421084170532 0x143428b84890926 0x1ea43f8886d0ea2 0x1eec3c78797000e) (w 0x4740eb81db03a6 0x3b4566871d0f7a 0x23bc3da87e11006 0x238c516858f009e)) (q (w 0x154c39685b119da 0x102c34c407f9422 0x277a0e9c9510452 0x17a42f087b10476) (w 0x285c50f892312ca 0x1a7c34e88da83b7 0x74c0ed89368453 0x388c00f875f068e))) (q (q (w 0x15c40828acd0e3a 0x23bc4018a110292 0x23b443188e5144a 0x154c39685b10b1e) (w 0x238c516807f18f6 0x29ec4ef401f99da 0x25943a8823d0912 0x205a0edca01142e)) (q (w 0x1d44404825d0926 0x21a411482bd11b6 0x105420d83970736 0x7740eb8553088a) (w 0x1e443cd85ed0bc6 0x13c076811d0f2e 0x31ec0ed893683af 0x28b42c7804f01da)))) (q (q (q (w 0x33b447185530b62 0x7c3968acd1422 0x93c111877f00fe 0x1fe19f8808803f) (w 0xda41cf81cb19f9 0x9641c8835506ce 0xfdc1bb41cb857a 0x11743f441db84b6)) (q (w 0xbf435541dd804e 0x98446e83770477 0x23846bb88f085fb 0x12cc2468360867f) (w 0x115c48a8a0886cf 0xb7c2f0839b943e 0x13d412c82610646 0x1d7417e83228a2f))) (q (q (w 0x1fc428b837706ce 0x2b343cd878f119a 0x289447787a31006 0x29bc2bb857909ea) (w 0x163c027871d11ca 0x16c467688e3145a 0xbf650885530e5a 0x1d7450f8a7f1411)) (q (w 0xdf41bd826107de 0x10fc161451786b6 0xbf412f802106ee 0x29bc2bb85790a2e) (w 0x1e8c2a985b111ca 0x1c7467688ef1006 0xbf63bf824f142e 0x10840fc82270889))))))) (q (q (q (q (q (q (w 0x1e4460b88090582 0x201228bcacd0f2e 0x20bc3298517082e 0x17342e788db1b72) (w 0x2b3408787970aa6 0xdcc12d82610242 0x31c4504437586ea 0x173e46d8745143e)) (q (w 0x154c396871d1b72 0x2a3c28b45e18f0a 0x29ec4ea4517959a 0x24bc4a5824113f2) (w 0x90428f45e993f2 0x24dc500895117a6 0x194e2f48c710ea6 0x277434cc24114f5))) (q (q (w 0x194c4ff8935129e 0xdd42f784ed0bc2 0x1cb438e826106e6 0x200c42388e3023e) (w 0x4843dd8ced11de 0x13c6a9889d021e 0x26da1b9c785159a 0x31c43818755142a)) (q (w 0xa641898a1f1412 0xd6460b82bd050a 0x219a1bac78506aa 0xde446d83f10b9a) (w 0x1c742468db906ea 0x200c47185530e5a 0x354c67688ef0f46 0x4843c787f10f2e)))) (q (q (q (w 0x26da1bac785021e 0x17a463887030776 0x89c2228413143e 0xb0c15e81f9050a) (w 0xd541ac8371182e 0x2b343cb8803108e 0x134471d45e18f0a 0xfc415e8a8f1ab6)) (q (w 0x17841bc843f07ee 0x48408f871d06ea 0x23bc3d18803021e 0x7f45668d5319da) (w 0x8ec47843758f0a 0xdcc1ba8bf50c86 0x239451281490e3a 0x43c09087bb19da))) (q (q (w 0x2b340278d53119a 0x24f211dc7850ae2 0x47c3c2823b09aa 0x2b340278d53113a) (w 0x1fe1a2807e8477 0x15cc12c87850735 0x33b44728a6f0476 0xd162d8871d0aa6)) (q (w 0xdc460b82ff0a2d 0xbfe566879706b2 0x10fc1fb83f11bdd 0x13e46ad82ff06f2) (w 0xd9c19184d109ee 0x1e8c4018847068a 0x1e3c3f887bb11de 0x2b340878121009e))))) (q (q (q (q (w 0x2394537823b0ae6 0x16c438e855319da 0x7fc2eb42ff942e 0x89c249844510a6) (w 0xaf416c81f90532 0x18fc60b86ab0586 0x1be437e835906e2 0x1eec4778803108e)) (q (w 0x1e3c3f888cd0f2e 0x9845f28acd009e 0x37a1a2c8e5144a 0x20240fc8bd1063a) (w 0xb0c15e8d9f0156 0x10fc22083f707e2 0x118c5f2834506f2 0x1e1417f826108ba))) (q (q (w 0x1ed43d18803023e 0x233442d8a2511de 0x13c3c887ad1aa6 0x15cc5668121021e) (w 0x238c516858f0476 0x23945378a110e5a 0x16c438e855319da 0x8ee0fc83608157)) (q (w 0xbf43bf82230155 0x1dfc00f89a68157 0x11140ff81e4803f 0xbc41fd82f903ff) (w 0x2a3a17fc2210492 0x80422283fb07e6 0xb0c15e81f901be 0x79206fc221159a)))) (q (q (q (w 0x37c21f8c17036a 0x134427784f91ab6 0x21b417f83670646 0x1c11087f10fd6) (w 0x48c3dd878f0f2e 0x1c7400f8573004e 0x3b40558223159a 0x1f5c401884705fa)) (q (w 0x239453788ef0f6a 0x238c516858f009e 0x154c39685b119da 0x108440440df9422) (w 0x7e41604201882e 0x202410280bf063a 0x88422283f303a2 0x2fe56687910402))) (q (q (w 0x305c1a381b51819 0x2c1423180bf087e 0x1eb4436801f0ae6 0x1e443cb80070442) (w 0x9412e81230f76 0x2ac1118acd0e3a 0x200c42382fd01da 0x29bc47787d70fc2)) (q (w 0x28b42c7804f11ca 0x1cb42d88ced11c6 0x9606f8a110aa6 0x7fa100c0ab003d) (w 0x2fc0fc83fb014a 0x8840768acd0586 0xd1c18c823a817f 0x1e6c3c787f1017e)))))) (q (q (q (q (q (w 0x9c23181230f76 0x2f941008573160a 0x163c02780df004a 0x29bc5128a2d1176) (w 0x211c40187e10fae 0x23bc47288e301da 0x1c743c28ced1422 0x2b342d885530e5a)) (q (w 0x2ac17e877f0446 0x123425981dc804b 0x1d241fa87608157 0x37e268891a817f) (w 0x13d416f882f1c61 0x9b42bb857904c2 0x154c1ab82290b62 0x48e246871d0e5a))) (q (q (w 0x13c457082b70979 0x173443385ef082a 0x154c1308db911b6 0x7762b8889d06ae) (w 0xfc415e82871011 0xd5c1bc843f07ee 0xa1c190832483ff 0x1d3c1358c170836)) (q (w 0x15cc46d845905be 0x125c09181dd1b72 0x20b42d88489091a 0x23b443188e514de) (w 0x1cb42a988e30452 0x1e6c46b87970e3a 0x33b447787a30622 0x48e12d826106ae)))) (q (q (q (w 0x15dc2bc84f50645 0x8061468d3c83bb 0x356c26880df1c4d 0x96c09181dd0402) (w 0x1e1418881ff04c2 0x1e8c401882d0b62 0x8a44728a6f11de 0x154c67688e306ae)) (q (w 0x22743c8871d0e5a 0xf3c43341238f36 0x2b3409141ff8b9a 0x9b2091c16502ba) (w 0x1e8c091812104be 0x173a091cced11de 0x15cc25982c10732 0x92417882dd0ea2))) (q (q (w 0x16c42a9872d0e3a 0x29bc477880311c6 0x12243f58ced11ca 0x5940ae8797105e) (w 0x8a43a84205891a 0xaf425983990ae6 0xf6446d423b8586 0xafc054839903ca)) (q (w 0x7c2b984b308b2 0x58c21f83470886 0x1e443e687ad0fae 0x8ec2468797105e) (w 0x93c7118489040a 0x28b42c7877f0246 0x23bc40188e514de 0x33b4471815d02ca))))) (q (q (q (w 0x88c56680251422 0x1c7439685530b62 0x1c74102823b0686 0x239453788ef1006) (w 0x1dfc091824f1c46 0x5741118acd02ca 0x28b42c784891422 0x16c40128ced11c6)) (q (w 0x3712102c5530e5a 0xe6411488db0e8e 0x17b42b984b30bca 0x200c38e882f040a) (w 0x388c4728a6f11de 0x1fac3bf8123049e 0x88c566815d0f2e 0x163c2468a1102ca))) (w 0x9467688e3145a 0x8162a9872d0b62 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(15,27916242340565821042537862619705278505),(18,3407744426338601201478374013714473),(21,130868728892618215167950853),(23,70124486754712069675851909),(35,6937351642939786918192336760545287),(46,1035941177416278159),(56,50779349004302458756079641),(63,14610298719827592028177),(64,2630018293968935261291329570106953346507667367636290969620),(69,7416248718502241697832),(71,923348437818286213),(75,7674606730971398152334),(79,900812294652559497),(80,1071984270166769830),(81,2048751176628746425861783922286597),(85,221502996871613774200054076928503370997282859030560774),(92,1067465272343003277),(95,114852565071885135562367005),(100,38884340957047103400135936313234882695),(106,557139212270719285252192338054),(111,12839492374438441771036),(116,515044718053547161499015979150),(121,129660319644891343849947155),(139,84628054238689389224984581),(145,171522419611197542002707832227221528190999),(158,117111478526085),(163,954862087519248519),(165,11437512784544503373843),(197,963857191877664901),(198,963870386419851397),(200,1387164214124453908),(201,221502997016559089918075834167429225614762821153767428),(212,7416352313939464470676),(220,8194816467083355486296141260275716),(223,6936818032816711508116),(229,127541468730322048357383180965591913017770878172395232154119118886),(230,65893393982529255817584773),(233,7221164271269227214669440300384284),(234,5801001907481576369783034735730710),(235,1391938901921186851339993475769584556140780850237096497460344208416789),(237,1387137825308483604),(238,3791284591385592259339281184908107224923029508),(241,3166850113202627131669033295454382120826470417),(244,837758051981418645),(249,38884421972781735581290032291088875668),(252,178283313818643190094904737796),(255,15053110685878018875453),(256,3456776136663793465656812243666799677413572612),(258,228689857253925110105284256918288250249220),(264,4503234731599910820776388678795406),(271,4990062090268625231845125685321767),(273,6198651001501764984857),(276,15237542093418975084594),(278,3579051193653321211912),(292,10773348927599370608644),(293,10847144907794660253702),(294,14905230450026009223186),(295,3407744426338527382975780057587732),(308,59156568563266547544185103954687098884),(310,11363739315200122454036),(318,810742502202318980),(319,1026915284316102788),(320,1026919682362613892),(321,1026919682631049348),(327,108203325431501441642864647),(328,1396172513025081391),(330,10846928735012546469894),(331,11953940561512800755716),(332,10847144912193109417990),(338,8560329705974398263431),(343,819750800968704134),(344,1035923583082487942),(367,144294679154210597108698960016868626284550),(368,653654104027051669067353104388),(369,1806001728584532012),(376,10773348927599706152964),(377,59488956659663841706005026728650768388),(378,123708548309145),(381,1639378441399271461),(386,9335106446975810519202),(390,122060220211335),(392,1387155418031472669),(394,991339),(395,93091568209844249846513669),(397,9334867736950682861596),(401,247610980104290664207699984388),(406,9076626847213997645974),(415,1032549596496473782450599141417),(432,6004321182859828938078344638955526),(433,12027736546106405347334),(443,1387141674136010772),(448,689132664657707060),(462,1396149973036613654),(466,2810177),(467,888879335660382870523494055958),(472,855785096552431766),(476,609137228278080628430688403604),(485,1139538263033618577),(488,2311096074221579425601458267853854043257228189877634498564),(489,1819524075560099884),(490,68009382831485714980053061),(493,126035017979635242799349786),(498,1040457421293019305),(500,1108009767241474203),(501,113260906021007),(511,6198790622437203173461),(512,8633927506343123763357),(520,76169374120719644240347284),(529,532370438695635665843268075670),(535,626473526762809314453939830934),(541,20106723629185687782493006037950603284),(550,12080586804),(551,887298196832829572),(552,896305396087570564),(553,950348591616016516),(554,124804368744580),(563,37887561961829607508515083702670434452),(564,1648386740299874350),(575,1026937276964864197),(576,954875284611965060),(577,1026932878649892996),(578,1026937276964839556),(594,1013428127551135879),(596,963883583378350214),(597,1035941177416278150),(598,1035945575462789254),(599,1035945575865442438),(603,99139259408901681300668424),(622,15053020595190753755202),(624,923326993851793540),(626,932334193106534532),(628,986377388634980484),(629,119860593524899),(633,5132014185091878883367959957127222),(637,59157542118927522824365464420080042061),(640,130857454641328),(648,108203214755541699263078479),(650,254428802095511214764128601694493235713263091882967044),(655,15101190304),(663,812120101421584155593287475268),(672,999917328266616967),(678,1040455222471213252),(684,2474681780119004701627357191184404),(685,12618036865012607426579),(686,139102919237789),(693,981902380739747986),(698,12544200349672429617172),(701,19275672131039408277628379748389519372),(702,1842030525603495980),(712,12617996333166656798742),(715,10367493556174091501590),(721,122060220711062),(724,1013428127551529110),(733,1396163716932059167),(745,815220810108928028),(746,1040449724912705683),(754,6004316231099598000573751083728900),(760,267915722026312647370910082562787217868614371035365380),(765,117658348167263),(766,12214804599),(778,1139531116677685405),(782,255945842735248666623579901934277183267507189724659732),(785,74357498236005667501957255),(792,1139536611953852444),(794,15436906723),(802,1049447026616762533),(818,1031423831812808851),(820,13208364209366676987945),(844,123708548292761),(848,235),(849,1139542110049312935),(850,1044949476249747589),(851,71335183677961894102401192),(853,1639378441399271468),(864,1648378493358686254),(865,689133764974985270),(866,11363577185613537116185),(871,131407076245678),(884,1396180210076278806),(896,9224480048822248685746),(898,14295670931),(919,13872496542763149099063),(936,2150165700526935801809428260470790),(941,2515281263158786803703400460992540),(949,344404972296414748369787932532221817364630),(965,1751936540138848260),(966,3481897),(967,1769950938648330244),(968,1787965337157812228),(969,12581143384562709635110),(970,139101979844796),(971,1823994134176776196),(972,9297992278594801811480),(973,1842008532686258180),(974,7748447747163028619411),(975,13134604256868827963460),(976,9334867722102443835416),(977,3547445),(978,15237542059880044871702),(979,68917073441987050181533726),(981,3350793),(983,3318031),(985,3481873),(987,1139536613766406320),(988,6678482550991082406036),(989,163424406791147737239764647940),(992,689132665060360244),(996,3514649),(997,3547417),(999,10201538584),(1000,3481959),(1001,3416349),(1002,117112082899145),(1003,3547421),(1004,3383583),(1006,160630060596891669320068071977207424327702),(1007,3514655),(1008,3547423),(1010,3219749),(1011,113944505517494023846510599),(1014,3350821),(1017,3252519),(1018,3285287),(1023,1337603178216423456),(1024,26297272838392927807021076),(1025,3547433),(1027,14352044320389790793794),(1028,1783483730447679532),(1029,14499618272979467206722),(1030,1819512527466643500),(1031,14430150804),(1032,14794766178158820032578),(1033,14942340130748496445506),(1034,124826092304153396034289690),(1037,2531609),(1038,18740564052032768300023828),(1041,89464347894028006462652423),(1042,10367606130769331109908),(1046,3547447),(1047,222108194734179),(1048,19275915564526236647572706930163220500),(1049,1139511323186667673),(1053,954843394345042004),(1056,2941249),(1059,3547457),(1060,3187015),(1062,31058091870267404045425355146334599523536998932486),(1063,3318085),(1068,3285319),(1072,3481929),(1073,3514697),(1075,15053110685878018850874),(1077,14610298737421724516418),(1080,3219821),(1081,262472305868950137102397882384),(1085,2941269),(1086,833250051756556328),(1088,3514709),(1092,108203214782563847118823462),(1094,17282053251296826546188019068156821526),(1096,3318109),(1097,1134987379439861884),(1099,80273342496894),(1101,963850593599782998),(1103,819735405523927094),(1106,1035908187637710950),(1107,85770027409433),(1108,684627416702812184),(1109,1008886589873487968),(1111,657604719426961424),(1113,13208332683068834390054),(1114,3481957),(1117,3383655),(1119,1044949476249239623),(1120,123709957988512),(1124,70730683699002957085638806),(1129,139102919499976),(1132,31133566489239492302766102),(1133,124826092412252981700476978),(1134,881506399244266231986032812052),(1135,3209981195945246973981),(1136,107598382910851808959569961),(1139,3088705),(1141,2454463750953809617551515592458276),(1144,126034354072493372836585513),(1145,1040455222470844551),(1146,959377232421355654),(1147,419247152002633912475140212974033521770502),(1148,68915560935102388437680265),(1149,119860593524856),(1150,3416445),(1151,126034796825896133218549796),(1152,3383679),(1153,1031448023216103557),(1155,123708817088672),(1157,900803498021822473),(1160,7268841412844082880644),(1161,824242854582845560),(1171,4464598511229095051300),(1181,8560329705973257527462),(1185,8560329705973257527465),(1193,711649014467035166),(1194,3300910509964962717898521519793856967237222404),(1195,7932928714643804045462),(1204,12654997893409333985302),(1205,9335083939972991230108),(1206,117112082432069),(1207,1013420430365892744),(1209,963886881912594521),(1211,125358553636981),(1213,3969690553638714945877731433676775144420655140),(1214,70124486763723117422649479),(1217,815235655193903188),(1219,65969876167093161339265914265216925700),(1223,16912466041),(1228,122407650373614628820762655),(1232,125356406153333),(1236,1026930674659663941),(1237,900819991636017215),(1238,14362787959),(1244,12214329375),(1245,7859141737249454235781),(1247,824258248953766021),(1248,1026930674659958889),(1250,80273342496888),(1252,8412670170691841892436),(1254,16912449657),(1259,1035937876733272169),(1265,2064505),(1266,981901280825409620),(1272,981902380337037398),(1288,4464580491881843695638),(1292,881444743842984925567394422825),(1296,103366958043227526810714191),(1297,103367511432038939215175702),(1298,3416421),(1299,232759326963731751916120752136),(1300,93091568137790504703533081),(1301,11363577188362450542617),(1302,3383639),(1303,103669226351078687398985736),(1304,3383607),(1305,217896187293743957622208512008),(1306,2393542236369772647757286555721750),(1307,1071984270166614182),(1308,84628017489329074735357972),(1309,15101313231),(1310,65892360838755939798630540),(1311,2393557092557860909331686183059476),(1312,84931392682915844300881942),(1313,2393557092255444932944096265420817),(1314,12617996333166656643094),(1315,139102516584605),(1316,139104060350612),(1317,2576158201926000357332444216991775),(1318,102762974726247580644745236),(1319,6936791021115222950025),(1320,1387154318519672857),(1321,16980566252),(1322,8301863582922177691784),(1323,108203214782563847118823494),(1324,117112082702489),(1325,2393611563733162676467502080507924),(1326,2393557093766823631470802110021652),(1327,1391646373744869408),(1328,15101313225),(1329,19608465930100859682899665421626540052),(1330,36573474423088291454156820),(1331,833265447134494760),(1332,1013398437113036830),(1333,2941271),(1334,35062058772539289297477652),(1335,3416405),(1336,1040455223679312073),(1337,70730610069669692843434119),(1338,8560320698775009263749),(1339,2629943),(1340,15348087403687419478024),(1341,15101141152),(1342,107598124629397786098835497),(1343,16980418748),(1345,7933005284632488460420),(1346,70125040170545079710187655),(1347,7010591510957722353799),(1348,93393799696301145501483044),(1349,139104999612573),(1350,974935),(1351,2150190453584585897409895756611588),(1352,3416373),(1353,833258850064728118),(1354,16980222140),(1355,12138353934861957513224),(1356,2793781),(1357,12581201904967103053844),(1358,2352977417163207235219136799080468),(1359,217903139613466042355362856980),(1360,2924885),(1361,19275915559573569796066474858350149652),(1362,4685734330490177342700902465847428),(1363,9334881264245931221140),(1364,7010591510958125162646),(1365,1044936279962443912),(1366,16980082797),(1367,113945538557683450266664980),(1368,1013428126947205270),(1369,1139541563179573456),(1370,1139534415481462938),(1371,9076626847212990808115),(1372,102762974708232081482604564),(1373,131407076188334),(1374,1139538263033618601),(1375,36572293687334791498874900),(1376,103367843513964111937658905),(1377,26297272838392927807053849),(1378,1396185707164614694),(1379,2793769),(1380,2531625),(1381,11400556238304780271652),(1382,67),(1383,8560320698775009566884),(1384,9076816018191838306482),(1385,2096542207671053905721006649448592403062715895584928088068),(1386,8449437548707872874653),(1387,9335106447525834768546),(1388,2150183033198643116711202311913476),(1389,828762948898160788),(1390,19275915527383199544317861489042161672),(1391,9224371956382669463709),(1392,11437512784544503603238),(1393,9335106447525364908189),(1394,107598678076773038304157764),(1395,9224412492627606724791),(1396,3514711),(1397,2810167),(1398,9334881264245931221139),(1399,89464348029142593159110694),(1400,846777897163571333),(1401,9334881264245931221125),(1402,102762974757773327792111636),(1403,9335160511064878760114),(1404,1396163716931960863),(1405,103366625961301253502320695),(1406,11474298200596664598550),(1407,833265998501306502),(1408,217903744076384856869003640854),(1409,15975560459756863954952),(1410,102762421323925919114084425),(1411,812119194395110487953636663321),(1412,67102393593621030745907350),(1414,846777897297813668),(1415,589330189420618157237992784041),(1416,1139511872942645421),(1417,7261870196599025378302320429162534),(1418,8523296573793340145704),(1419,1139510222534189204),(1420,11400484171913575432200),(1421,19275996696640531701773554442528407620),(1422,287233222680611878381157646344),(1423,828761849185280148),(1424,11363577184513824161817),(1425,7674624745369370738828),(1426,9335097462319832473764),(1427,2793753),(1428,15975263202941212065817),(1429,2352987321590326626475598363672596),(1430,84628054247701536751951879),(1431,7748766872050519959116362566647870),(1432,1108007568553975958),(1433,7416419872882147139732),(1434,103368729025234195102449734),(1435,21103725755664602793293956060455157782),(1436,1044961022799618212),(1437,2454429084098647300345526502080548),(1438,257522057164172478927826354196),(1439,262468981064678267941168398340),(1440,113260906135695),(1441,89464347903039054343880729),(1442,314470321470415540720478142508),(1443,102762421323924269040902169),(1444,1022571721747150195846537592854),(1445,7822122132367738052740),(1446,227807566732794247322431307796),(1447,1044961022799618249),(1448,2150128559605231334346751075393563),(1449,12819210398),(1450,9076811512392852299974),(1451,11437553330685045162015),(1452,118210789040275),(1453,968374535333118072),(1454,9297870650066298150935),(1455,102762421305909871135719444),(1456,1013428127618302111),(1457,9076694401758298259591),(1458,56826302747964944071835768),(1459,227807566732794247322431291400),(1460,7261949424761318277199185171636231),(1461,8781695141208258961583),(1462,828754151395762311),(1463,6789217068524942598277),(1464,123709488226464),(1465,2924825),(1466,103065206253218178899132484),(1467,59155777727579552254229880347520966724),(1468,123709756727456),(1469,828750302635278469),(1470,1130506872912519316),(1471,56497321736009720508278135644446408772),(1472,8523224525002509770911),(1473,1544801199621595221),(1474,75564874335441879278280861),(1475,7221065244830796531410916342513700),(1476,139105000005820),(1477,1022420481855627428),(1478,70126147029240945290018964),(1479,1013430327111630998),(1480,812120101089506725772176728081),(1481,8523224525002509566087),(1482,67102393539577835217404049),(1483,129661648008656573673553942),(1484,1024120),(1485,8449437547608159715461),(1486,8523251547150365401238),(1487,9076816013242291151026),(1488,67102172214685994126139542),(1490,123709957578905),(1491,900785902145167385),(1493,15100805215),(1494,9076870068535266418886),(1495,959382179284066437),(1496,846786653983331405525146026057),(1497,1130533264211607716),(1498,1139540463466348708),(1499,125355601207437),(1500,126033763704625420093005844),(1501,9335079425378516115624),(1502,1130538760830238870),(1503,13208332683068297371689),(1504,11437512784544503349267),(1506,16980082875),(1507,887303695062114436),(1508,1026932878649893029),(1509,108202698242201285109932073),(1510,14942159953224739758086),(1511,99135643833552435346219033),(1513,119860593524862),(1514,7932924193449842868350),(1515,14295908373),(1516,232759326963799318555384815636),(1517,6936791015617329299604),(1518,37480722203628425615786028),(1519,1391855794901880760644471231527439391342803314363532880884645738102788),(1520,1639378441399271473),(1522,13134604256868827963428),(1523,8783305932520772082984367411355686),(1524,15436013655),(1526,103366404595866019574505497),(1528,13909241365938074451976),(1529,107598678076773038438522948),(1530,107598678058756989990314020),(1531,1139514071965794452),(1532,107598678076773038304034867),(1533,487333201014058060041471658415940423589911),(1534,85835910052570501870682124),(1535,16980590701),(1537,108312969494662),(1538,84628054328766330044620820),(1539,89464348029139843910148101),(1540,113945095817806883876028424),(1541,74356870862035935812698271),(1544,93696104699460626340372505),(1545,579421832775745762476176982148),(1547,1819512527466668073),(1548,9076843046387410460847),(1549,4219251282054889266484086431613062),(1550,968389382095954055),(1551,102762974726249779869425732),(1552,5132071146352543551684886922543254),(1553,983137),(1554,97),(1555,36573474445607390108893204),(1556,84930876147055783683063816),(1557,1139548708260118648),(1558,626472017450429907409703501986),(1559,8560329699926614810760),(1560,1040449725382860936),(1561,1139530566318129272),(1562,123314344747336099095494722),(1563,1108012515215138985),(1564,76473782516606729610182818),(1565,8634058124478226407589),(1566,70730573144651400432124101),(1567,2941239),(1568,126034796735813694035361812),(1569,14430150852),(1570,1139548157094830229),(1571,1130504673687797908),(1572,9076838533990616055943),(1573,7674633752568625479820),(1574,7859209291242790887558),(1575,70126110207823587592184006),(1576,8523395679379461947524),(1577,7674633752569565028492),(1578,11437512780695877181465),(1579,1067478469435760772),(1580,107900909459610304393134148),(1581,828761849185075237),(1582,1112492474403037348),(1583,122608969900183),(1584,64382716314358483978092692),(1585,1013431975842226336),(1586,1013423729102028959),(1587,7674638256168252801039),(1588,7416419879479216906373),(1590,1376296),(1591,619044376919506660841263349906),(1592,16980590821),(1593,963885232645791878),(1595,1044961021591658672),(1596,6789217058628868120709),(1598,299616552156315041901262053417),(1599,828750302635262087),(1600,886400735498763035597200875593),(1601,68916630855267512113897604),(1602,1044961022799421613),(1603,124825944730198057176080406),(1604,1062977070912282788),(1605,1108003720128938134),(1606,103366958029716727928627222),(1607,855785096552300583),(1608,37480722203628425615786021),(1610,19608344260406572436277187413438677014),(1611,232759326963799318555384848409),(1612,125908377288905),(1613,1062977070509400240),(1614,19275996696640531701773557191911440404),(1615,123709957939360),(1616,102762974739760578751537172),(1617,886400735498763035597402202185),(1618,14295908485),(1619,84628054238688839737745430),(1620,10330613578821393367060),(1621,123705796321361),(1622,15101313057),(1623,123709957595289),(1624,2352977417163207235222985291218964),(1626,123709957603473),(1627,74357719601440902302261449),(1628,123709487841439),(1629,17614096571487847391846150224063021060),(1630,1040449725517054102),(1631,7416419872881677353108),(1632,626467785988668791680526762160),(1633,2353026940507877404979661744947236),(1634,2924853),(1635,15100747921),(1636,93696437024583479422345241),(1637,128452205653178585480462344),(1638,1013431975908991121),(1639,1108007568553951367),(1640,1139538264443338916),(1641,574473397570472581674774593668),(1642,123709957595293),(1643,11437553347727475490838),(1644,626473226450036497236083810485),(1645,15101198431),(1646,1139541011276013700),(1647,84628054328761381772509201),(1648,118211795853513),(1649,117112082505881),(1650,139102516641940),(1651,138003609215111),(1652,1139548155484020891),(1653,11363716799950899027988),(1654,1693419987324821589),(1655,968373436022988947),(1656,13872496534515737878569),(1657,139103590383803),(1658,1044962122512498852),(1659,10330573013989154013204),(1660,16980476115),(1661,123709957988553),(1664,564561413225786108994502443156),(1665,139103590326429),(1666,8191340775257029165191),(1667,1062977069301235887),(1668,1049465172316979241),(1669,123709018071185),(1670,118211795656857),(1671,125908511531209),(1672,1108007568822427798),(1673,131407076245681),(1674,1044958822098567304),(1675,70126220762173494038659208),(1676,7416419880578728534151),(1677,4650168178185767948605416452004964240816775205),(1679,7932955736241568268438),(1680,84628054391824420939399176),(1681,8523224525002509721750),(1682,7859141737249454194841),(1683,887310291930628229),(1684,999917329071923353),(1685,11806195463339110563857),(1686,16980025517),(1687,7416419872882147139734),(1688,846777347407683732),(1689,1031424932129874068),(1690,71637415128354257066598598),(1691,84628017489329076144701465),(1692,76473266007797403948957853),(1693,1040432680737775752),(1694,3456776136663793465656812243666798028146130948),(1695,8449455565305607004329),(1696,70124486763719268796407943),(1697,6752269527285920596103),(1698,8523251547150365376678),(1699,589329584920792349826102902918),(1700,55616823422432118175875205),(1701,584377824689863841435209760933),(1702,8560118008751278293128),(1703,59488916131983744046680402108340305926),(1704,1139541563179376841),(1705,15089819494550180372486),(1707,13872496543862660726837),(1708,124825059259460919809728537),(1709,252563344724350999821138575364),(1710,2454463750953809558968432324689940),(1711,255046176938117856474140295190),(1712,57128534157826009028919432),(1713,9076766473646994022553),(1714,20106967047813607907064896203457216532),(1715,8301827550826086908040),(1716,93998336402091954316001318),(1717,9335097462319832539309),(1718,101717040627753),(1719,75564874335441879278198931),(1720,1067469673342738564),(1721,4990047236500344315685013342699654),(1722,968358042658701438),(1723,16979435581),(1724,1032480380512733986576573022258),(1725,954875284611965093),(1726,1139538264174731440),(1727,756674014751826021),(1728,2555846082366163931527589801771038),(1729,38084705520614419095715870),(1730,103366958002694580072947734),(1731,11437512798288398827539),(1732,68916630976877348584063108),(1733,55617081744409742328004743),(1734,215421516141055859897210675204),(1735,123709957972128),(1737,10330573045875393896456),(1738,252559716987521837668862312452),(1739,262463237744553761983627837444),(1740,163424407381515613988601249796),(1741,846786653651262990050518097927),(1742,1071983720276615337),(1743,7383678546517717019819654160678953),(1744,262470492037476332790507159556),(1745,933442456991607486040481513494),(1746,122060220588179),(1747,93091568209844249846685716),(1748,8560118009301034123397),(1749,16980476083),(1750,116554205831193),(1751,15436030071),(1752,9076622342514455814294),(1753,116010960257179),(1754,103367511432038389324652566),(1755,549710364806472495737670254724),(1757,292182262275129505533585989652),(1758,103915929854108),(1759,846777347407683748),(1761,8449433044008532385925),(1763,117111478493317),(1764,7859137233649826865285),(1765,959382182505652357),(1766,963883583378350217),(1767,89464348029142593159110664),(1768,113643491687329514818035737),(1769,2150187984958800258232302042628102),(1770,74356870835014338048475289),(1771,93696104915640006664953897),(1772,15975276698345052209160),(1773,89464348038150891925479432),(1774,93392766430894901254365206),(1775,954875284611965077),(1776,15089756444154457636868),(1777,7342691439533838475398),(1778,14430150789),(1779,68009493773203470409785497),(1780,7010586999661312336025),(1781,123615875086319277955923972),(1782,89464347903039054343864345),(1784,1035941177416278183),(1785,124825391300854247923982358),(1786,1387199398966370324),(1787,128452648465125391567962180),(1788,8412674679794598215812),(1789,126033652970117782307250201),(1790,11363649245956354228265),(1791,810742502202318997),(1792,8560118009301034123273),(1794,10920940921525658525704),(1796,881448370657337264749968433157),(1797,1013431975439237265),(1798,17613609726801645310645872814238875652),(1799,15089828501747556081668),(1800,963883583378350231),(1801,51177630859696522518938014278855327750),(1802,108203399286036679835312166),(1803,812120101089506725772310945809),(1804,6789194545577391874085),(1805,122105418945716624359235621),(1808,6612798422729536300421297610293289),(1809,20106683039604657009802977272479784964),(1810,299616552193149982701286268948),(1812,556758779173054506858215528194726961496068),(1813,37272083036530407170863817060828954498457099845636),(1818,15436030054),(1824,115196970545578391426604752897448230804456177200441853323822399492)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2698015,get4 s2698015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2698015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1174582879f0ea1 0x2b3438e8489040a 0x2894537816502ba 0x93c1118e2311ca) (w 0x238c516858f0246 0x154c39685b119da 0x816012877f1422 0x134419181d70ae5)) (q (w 0x92415e828d1ab6 0x5743cb87eb0aa6 0x8bc0f2423b82ca 0x134c0c981bb03f2) (w 0x75c2b9832309a2 0x16c42a9872d0e3a 0x200c423816311c6 0x239453788ef0fae))) (q (q (w 0x5743c887cd19da 0xbdc17c8acd02ca 0x163c711823b05b6 0x23945378553145a) (w 0x238c47788471006 0x16c45668a1119da 0x236a0f2c71d0e5a 0x356c41784d710ce)) (q (w 0x79415e828d0732 0x211c38e823b05b6 0x239453788ef1006 0x33b44718a2d0b1e) (w 0x388c2a9872d0b62 0x2b340ae87970f36 0x7a0f2ca1102ca 0x238c516858f0246)))) (q (q (q (w 0x154c39685b119da 0x15cc3bf80251422 0x7e40c984d10646 0x200c38e81e5068e) (w 0x93c4728a6f11de 0x238c516858f0246 0x154c39685b119da 0x88c566815d0efe)) (q (w 0x8140128a1102ca 0x1d842348e1483cb 0xaf412482f705b2 0x2fc14681f900fe) (w 0x135427b8d5b0326 0x17b42b9832309a2 0x23bc401871d03ca 0x22ec47288fd14de))) (q (q (w 0x163c091824f1c46 0x16c467688e3145a 0x1e443bf85530e5a 0x1e5c3f5879b11ae) (w 0x5941118acd02ba 0x1fe10280251422 0x205405fc1d10889 0x80411786f9072e)) (q (w 0x7e412e875109ba 0x376c59d869b09f6 0x356c14686690c5e 0x2b343cd88bb0e3a) (w 0x124c24383d48327 0x154c39685b10b1e 0x1fc0c981d19402 0x5944168a25040a))))) (q (q (q (q (w 0x200c0eb857302ba 0x93c71188ef108e 0x238c516858f0246 0x88c566877f1422) (w 0x33b44728a6f0e5a 0x16c438e8553004a 0x356c23486688327 0x190a0ebc79b11ae)) (q (w 0xd741cf82b503a2 0x134426c8be1182e 0x1c7421e833d03ae 0x239451288ef105a) (w 0x238c516858f1176 0x154c39685b119da 0x1fc10288cd0f2e 0x2b340b2879b0326))) (q (q (w 0x1dfc0128a1102ba 0x7c2b9407f8f0a 0x48c127807f004e 0x1cb44718a2d0b1e) (w 0x2394537877f1422 0x1c742a9802519da 0x385a00fc7890b62 0x189c49089dd0a5a)) (q (w 0x2ed2012ccb514f6 0x1ab453f83ef1bea 0x115c50f8a0900ff 0x16c42a9871d0af2) (w 0x239453788ef0f46 0x123c16f412399da 0x5846a9419388b2 0x11640c984dd0b2a)))) (q (q (q (w 0x1814300810f0aa6 0x14e43a98bd283a3 0x9046c786270eca 0x7963c48a0083af) (w 0x28244a886ad03ae 0x48c08f8937143e 0x48e00f85f30446 0x232c2fb889101bd)) (q (w 0x2fd43558bdd07f2 0x237465081db06ee 0x7e613085530aee 0xcfa102c0491045) (w 0x11415f423b944a 0x8ec34c89a88493 0x134124423b8c6e 0x1454102c2050b2a))) (q (q (w 0x8ec50085f70bea 0x43c49b8a1f12a2 0x2f940fc811f0242 0x1cb438e812304c2) (w 0x88c56685b10aa6 0x23bc3d18803003e 0x28b44728a2514de 0x48e3bf8ced11c6)) (q (w 0xdda0fcc06d0975 0x1e6a11dc25b07fa 0x172c2f7424986b6 0x1e14091424f97ea) (w 0x18140b385948247 0x1c26e87bf0a26 0x48456685531aa6 0x1b425c4007821e)))))) (q (q (q (q (q (w 0xa3432d425b891e 0x3614259895484bf 0xa5c3cd80f10b2a 0x17bc22181e084d7) (w 0x2b3416188111132 0x9341eb83cd0c36 0xc01480210046 0x1fac3fb884b04d6)) (q (w 0x1cb4409880709ba 0x1f5c4018a2d159a 0x15e427a8ca111de 0x33b44728a6f0aee) (w 0xe2a985b10e3a 0xa401087f506c1 0x3c40b387bb0f7e 0x146430285950caa))) (q (q (w 0x2b3439680030a26 0x200c45d8a2d0dfa 0x2394537857911de 0x1c742d8855319da) (w 0x3c63f581b88007 0xa5c289850f03f1 0x814078884f1026 0x13d400180050002)) (q (w 0x218c2bb85791942 0x2394476880314de 0x1cb438e8ced11de 0x28b456685b10aa6) (w 0xe091801f0446 0x181c217817112bd 0x1ab450b84090eca 0x26c41df897914fe)))) (q (q (q (w 0x280c4988a1301e3 0x48c00f82231346 0x6e64718cec82cf 0x3ca001c1670006) (w 0x2ff2079c1b302b6 0xa241a18c1716a2 0x8c1b082bf0586 0x3cc3cd80290042)) (q (w 0x1fdc45086090442 0x204c40584dd0eb6 0xefc217402389ea 0x31c449b8985136e) (w 0x52450480f39a5a 0x144c2ca89a7143e 0x1dfc566872d0046 0x200c47681230446))) (q (q (w 0x8a451688ef0fae 0x3284396800311c6 0x29bc2bb8579003e 0x16c438e8ced11ca) (w 0x213c3f540238aa6 0x13425d85e5052e 0x144c2878595008a 0x1342ca40458002)) (q (w 0x1fac247806d0bca 0x4022881315b2 0x328427a80230003 0x8a443185770af2) (w 0x23b44018a6f145a 0x33b447788e511c6 0x16c42a9872d0e3a 0xc091801f159a))))) (q (q (q (q (w 0x29bc30d85768007 0x154c38e8ced11ca 0xe00f80030b62 0xbc42ca84951c41) (w 0x1d44102825b02c2 0x1fac42a810d023a 0x154c409880b0eb6 0x3c450140238ae2)) (q (w 0x174c2f580231262 0x200c30285cb159a 0x23b443188e3145a 0x16c467688ef134e) (w 0x5c407940238e5a 0x282449b89b712ca 0x3682011c9a70046 0x630086050002))) (q (q (w 0x2804022ca6113bd 0x174c086800108b2 0x285c0138acd0aa6 0x148c36e40018be6) (w 0x1cb400089a6809b 0x238c51688ef1006 0x8c2b988ed10c6 0x33b44728a6f143e)) (q (w 0x62d8871d0aa6 0x154c3dd80ab0b29 0x277c1028027159a 0x8f456d8c9f04b2) (w 0x26dc5008965077e 0x4340828553126e 0x15cc00089a70ba6 0x154c396871d0046)))) (q (q (q (w 0x23bc40185f30b62 0x238c51688e514de 0x812000ca1f19da 0x8f464f402384b2) (w 0x3c638586468157 0x2079c10d0ea1 0x316c10240018efe 0x7c111800082cf)) (q (w 0x63c480030246 0xa341af82df1ba5 0x181457c85bb0b2a 0x285c001c55302c6) (w 0x20b43968af90516 0x32844718a2d11de 0x1c742bb857909ea 0x239453785530b62))) (q (q (w 0x191a0fcc60719da 0x18cc356824d8d06 0x97c135ca09141a 0x360c144c5130a32) (w 0xb660ae8bc0856f 0x22ec396877f056d 0xafa15bc45711c6 0x361c3cd80290042)) (q (w 0x13d465082b6857f 0x16c438e85770af2 0x33b44728a6f0aa6 0x9215bcacd03f2) (w 0x218c2f98d810a26 0x258c11e8a1311da 0xadc49a877f13fe 0x15e465084f503f2))))))) (q (q (q (q (q (q (w 0x16c42a9871d0aee 0x33b44728a6f159a 0x9c0c98d5a804b 0x15cc07985d283f3) (w 0xa344d38a1703f2 0x107457c82d90516 0x23bc4168acd0e3a 0x58c2ca88e514de)) (q (w 0x33b44718a2d0b62 0x181c01285530e5a 0x17920fcc6010c0a 0xb6e14582b78092) (w 0x59414582b70b29 0x9f215bc7e50f1e 0x48c22642dd8d72 0x2124146836285bf))) (q (q (w 0x1fb442582db057e 0x134c26d8e2b052e 0xa5c6c2826a852f 0x154c396871d0b1a) (w 0x200c4168acd0b62 0x28b44728a6f11de 0x9c22b8ced11c6 0x72c0658ad6852f)) (q (w 0x248c2098343042e 0x1bf403d839f0402 0x41414686590bca 0x8f413586a1130a) (w 0x1f8c49b8a0112ca 0x36343c58323039e 0x16540a480ed02ca 0x136c26985c9052e)))) (q (q (q (w 0x2b342d885530e5a 0x48c00f85f30446 0x28b44778803105a 0x115c67688e31176) (w 0x11641b141cb804e 0x1654114828d1b02 0x140ae80ef1b0e 0x228445182b710b2)) (q (w 0x1cb438e81cb0c12 0x7c56685b10aa6 0x23bc401882d0246 0x9c67688e3145a) (w 0x22ec39684570512 0x7e40128ced11c6 0x88c00f81230002 0x17ac2e9400585be))) (q (q (w 0x3be2e585131b06 0x228415b811d03a5 0x289447788030c12 0x165407685cb020a) (w 0x2394537857301de 0x16c456681f90e3a 0x1cb467688e3145a 0x277a012c0250aa6)) (q (w 0x24dc500896505ea 0x3bc012850f096a 0x154c38e80050ae6 0x218c4728a6f0b62) (w 0x40fc8ced11da 0xb7c111801f0246 0x932000c77f143e 0x1a8417640058c66))))) (q (q (q (q (w 0x32635080c8804b 0x2b8a076c6a11191 0x1a8420040ef8d42 0x7e63508ad68397) (w 0x3a100c6a10771 0x1a84182400f8d42 0x5635080148447 0x30b200cc6a10031)) (q (w 0x1a8461c424d8d42 0xa263508c3c84d7 0x29ca14bc6a11825 0x1a8469c42b78d42) (w 0x7ce35081f2857f 0x1daa16dc6a11875 0x1a8458742df8d42 0xbc63508c2085db))) (q (q (w 0x217bc1810761 0x615987850f12 0xa3c27d8e090be1 0x1c742a9862f177e) (w 0x23bc4168acd0e5a 0x22ec4728a2514de 0x42d88cf111c6 0xefc0b88d00851f)) (q (w 0x24dc4db896506ca 0x8c3c842fd93be 0xd941df810d071e 0x21ac49b89b70f42) (w 0x1cb417e86050c02 0x18dc00f8071159a 0x238c51688ef1006 0x11942bb8105160a)))) (q (q (q (w 0x2394537857308c6 0x1c742a982b319da 0x269c4c780010b62 0x8e3bf82b30246) (w 0xbf62438549098d 0x165452b814909e5 0xacc39685130a32 0x17ac6c042ff8c6e)) (q (w 0xc162e58acd0f42 0x154c082816701e5 0x200c56685b10e5a 0x33b44718a2d11de) (w 0xbf617e859482cf 0xacc68088f90292 0x1e440ad82fc8633 0x4d444b80430112))) (q (q (w 0x21ac4ef8319024a 0x15e422b846508ba 0xc1418d85eb02ce 0x26dc1b283bf05fe) (w 0x1c742a9898f1402 0x18dc56685b10e5a 0x28b44728a6f0002 0x172c67688e31176)) (q (w 0x7c3c48023126e 0x48c4d382b300e2 0x2be2011c77f0566 0xa3c6c08dd30516) (w 0x1e24477882d159a 0x15cc2318b050046 0x154c67688e514de 0x144c00085b10e3a)))))) (q (q (q (q (q (w 0x228a0b3c2b3003e 0x182420d841505c6 0x1bf46c685bb0742 0x13ec131825d0af2) (w 0x154c3ad8bf508c6 0x48c2d8872d0e3a 0x20b43c28001159a 0x23945128a6f11de)) (q (w 0x172c011878919da 0x24da147c2b3003e 0x386a171c2b300e2 0x14d45e942fd8f2e) (w 0x5445242ff8a7a 0x277a182c00f0032 0x17cc055c9650156 0x23945378b05003e))) (q (q (w 0x16c42a982b319da 0xb8e0f282e30002 0x58c30081670b29 0x16c4396855305c6) (w 0x33b44718a2d003e 0x15e20b3c0230566 0xa2c2f587510006 0x107457c828f05b2)) (q (w 0x1cb438e85530c0a 0x23bc4168acd0b62 0x238c51688e514de 0x59c2e5802319da) (w 0x74a001c2b3003e 0x1c744a881310f4e 0x280449b88e5144a 0xc0388ced0f12)))) (q (q (q (w 0xacc0008637131e 0x1e9c25a80aa8047 0x17ac6c085130a1e 0x218c56685b10046) (w 0x1e24500893711da 0x59c2e580030c6e 0x7c2f9800119da 0x48c4d382b300e2)) (q (w 0x1dfc50b877f0566 0x46c5578d568003 0x1c744d389370007 0x27434a8d14803f) (w 0x6b42438b348047 0x2e32038c09d12de 0x225a091c2750d22 0xe4c1b4816f04e6))) (q (q (w 0x18fa0b3c38d0f72 0x84410b428f8c5e 0x1652067c16f019e 0x674108c79b0092) (w 0x154c119810b1c1e 0xffa171c5b10e5a 0x364a18cc3bf077a 0x154c08581510422)) (q (w 0x1652108c5b10e5a 0x58c57c82d91bc2 0xc766c084dd083a 0x33d2190c09b0991) (w 0x2744b743238d0e 0xcf618981f8864b 0x121c264870f149d 0x1a542a4840b1516))))) (q (q (q (q (w 0x28044ef895117da 0x45422b8789136e 0x15dc2b98b05020a 0x23944718a6f145a) (w 0x1c742a9893719da 0xcfe1ff89e30b62 0xd1634886ad0c9d 0x2394537857308ae)) (q (w 0x154c497827519da 0xffc4f185b10e3a 0x36144ef4363867e 0x106c34987f70496) (w 0xe841d1864b0f2e 0xe441aa87130fce 0x25440ab82750816 0x20b456689b71412))) (q (q (w 0x115c4718a2d11de 0x41401381150216 0x239453785770ae6 0x154c19f836319da) (w 0x42d8872d0e3a 0x2542013c3ff13c6 0xcfe0828115154e 0x33b44728a6f0aee)) (q (w 0x154c0138319126e 0x9e4f185b10e3a 0x265a1b1c48f0b29 0x8f459943678002) (w 0xdce04e8a5486e3 0x52450089a912ca 0x154c28986050b2a 0x28b41e185b10e5a)))) (q (q (q (w 0xdd631b8ced11c6 0x95612a8251071d 0x28044d4837112c9 0xdd418e860106e3) (w 0x23bc471882d145a 0x154c08289b719da 0x1e2456685b10e5a 0x118c23283670786)) (q (w 0x33b21bac0270c6e 0x15dc1cbca6f11ca 0x1c742a983750733 0x18bc32043758b62) (w 0xdd41cb85728737 0xdd62d8871d0aa6 0x282214ec29d05a5 0x115c4cb83c30246))) (q (q (w 0x29bc2bb8573020a 0x154c1ba8ced11ca 0x9c00085b10e3a 0x15cc68089a88247) (w 0x190403889a886eb 0x21e443f8a2d116a 0x964504862f06ea 0x1c742a9838f1a66)) (q (w 0x283450085b10e5a 0x1c61b283191a46 0x1b0c03881050731 0xe543c48367137e) (w 0x1c742a980270246 0x1cb400f40278b62 0x48e2a985b1004e 0x2aa1b3c16506c5)))))))) (q (q (q (q (q (q (q (w 0x280453785f3160a 0x282435681d686eb 0x25443c48a0106ea 0x269c1ab811f0b76) (w 0x29bc2bb8123136e 0x33b447788e5105a 0x17cc2d8871d0aa6 0x6aa091c02713c6)) (q (w 0xf042fd8171046a 0x2440de889683af 0x25940b881a703e6 0x350c59989df03a2) (w 0x25440eb8a010482 0x15dc2b98105023e 0x23944718a6f145a 0x7c4d383c119da))) (q (q (w 0x48c4cb89cb130a 0x1c742a98589004e 0x17cc00085b10e5a 0x9e08c82e2803f) (w 0xb4a091c61b003d 0xc8a0e8c2750d26 0x117c2bc41d784ea 0x172c38e831d01e6)) (q (w 0x154c39685b106ce 0x9c21d42e38bd6 0x389408c8210804f 0x16c438e84dd1b02) (w 0x2a1a108c01f0b96 0xd34012437582ea 0x55c30e43978692 0x16c4396871d0102)))) (q (q (q (w 0x67c22083768103 0xe661e880210052 0x35921dcc151194d 0xd8a1e6c72d02a2) (w 0x117c124436382c2 0xd8c003857906f6 0x16c4396871d0aa6 0x1e566860509ba)) (q (w 0x92124c2751b7d 0x2b541e7c4330862 0x295c1428a090762 0x5246918a0d0cb6) (w 0x1464302859512ca 0xf461b289850a26 0x121c1eac3e51419 0x1e440ad85951b0a))) (q (q (w 0x12c44e5845f1352 0x154c39685b106c6 0x17dc0138c3487af 0x238c51688ef0f96) (w 0x13d42bc402799da 0x2a9c1e881050eb6 0x1cb438e8553039e 0x265c00f85cb0b62)) (q (w 0x1e1450f89cb0002 0xcf412443d18632 0x2fec32d8a09052a 0x348c3c78a0d0fe2) (w 0x5240aa814d0042 0x35740cf85130a32 0x45411582110af2 0xc641e889510bd6))))) (q (q (q (q (w 0x1cb438e855306ca 0x261400089970b62 0x1f2c4db8785143e 0x28b44728a6f11de) (w 0x9c67688e31176 0xcf600f89cb126e 0x1f2c3c2872d0731 0x272c01388ef0f46)) (q (w 0x154c08d8579003e 0x16c467688e514de 0x37405443998e3a 0x104c0f0844505f2) (w 0x1eb43e683bb0376 0x28343c8873f0546 0x67c1bb86550042 0xfe41aa86fd06b2))) (q (q (w 0x5341cc83110456 0x14642ca814902aa 0x15e427a82110a26 0xcf44d3811b1c4a) (w 0x29bc51688bb004e 0x211c3e587a30fae 0x33b447788e511c6 0x1cb438e8553126e)) (q (w 0x265c00f85cb0b62 0x9e4db89cb0002 0x3cc65f836313bd 0x16c43968553020a) (w 0xccc06b40a99396 0x19626380650a6a 0x353c31781d11411 0xa841ba8065090e)))) (q (q (q (w 0x32fc09288970086 0x115c1eb89df013a 0x238c53788bb0af2 0x1cb438e855311ca) (w 0x348c5068a010b62 0x265c1b283c10d86 0x1964b289b70002 0x26a4640887b0af1)) (q (w 0x18bc2348a6113be 0x31c40fc8a090626 0x2a469682f10ed2 0x16c4396871d0aa6) (w 0x348c50689850be6 0xd941e089bf0d86 0x18144db8001132e 0x8f44b2899911aa))) (q (q (w 0xc6c2f581231402 0x7c0138785143e 0x277a06bcb831396 0x29bc705857907ae) (w 0x1c742a988e500ca 0x26dc00089970b62 0x33b40fe87f31402 0x17cc4358d810152)) (q (w 0x17ac09189cb0b96 0x26fc361801f0636 0x9c1e08785143e 0x35c4db8001132e) (w 0x37a421981f880cb 0x196c50482850492 0x6e2054c98514ae 0x18144b280a91176)))))) (q (q (q (q (q (w 0x283439685130a32 0xf044df86c31a46 0x26dc000899706ca 0x2a45c180648153) (w 0x1963c28a1f004e 0x17ac1fc80070089 0x8f4120896512a2 0x28040c785cb0be6)) (q (w 0x29bc47787a30246 0x33b44718a2d11ca 0x7c0138065134e 0x9e5d58a00800f) (w 0x269a003c0070246 0x15c408a811b03a6 0x28945168081020a 0x23b441687cb14de))) (q (q (w 0x33b447788e511c6 0x7c000871d126e 0x1c3c28a1f1396 0x2a6243832480cb) (w 0xb8c2ca80d793be 0x238c4168a6f145a 0x58c67688ef11ca 0x9044b289510c0a)) (q (w 0x16c43968553047a 0x272c0008997003e 0x48c5008065000e 0x277a003c123004e) (w 0xa00fca0106e6 0xa456940038e3a 0x1960ab8a10804f 0x1e6c31c81ff11b5)))) (q (q (q (w 0x6e619581f88247 0x14fc6a887670dce 0xc5c09141bb8d66 0x48e2bc837d06f6) (w 0x7ca0e8c3070ed9 0x1a5437241d3837a 0xa40ee41e18a92 0x15e42bb837d0246)) (q (w 0xfdc13283788053 0x7fe1b68d228247 0x92c406841515c1 0xb8e0108ad28423) (w 0x15dc0cf84f50bc6 0x8e44a881150af2 0x1cb438e85530436 0xb7a17cc9cb0b62))) (q (q (w 0x96413789270d52 0x102c124838b1412 0xd946918a0d130a 0x178c171819e85bf) (w 0x13d416f89510456 0x287c19f85790aee 0xd946918a0d0f0a 0x1c742a989a70632)) (q (w 0x44cb85b10e5a 0x52403289b71396 0x1f2c0038a1102aa 0x28b44728a6f11de) (w 0x248a16fcced11c6 0x282411886930642 0x115c0108465033e 0x12341ea89a88043))))) (q (q (q (q (w 0x2f4a171c4870962 0x3bc3098317952a 0x64440683130c4e 0xbfc01081dd0f2e) (w 0x26144a8875b0b92 0x186450f84f5090e 0xb8c014835913be 0x265c03289b70af2)) (q (w 0x1c740a6811b0002 0x79417c858f0926 0x16c400189cb0f0a 0x1e8c16f85530e5a) (w 0x238c516815112ca 0x23bc3e588e514de 0x24dc508815519da 0x9c1bb4021800e))) (q (q (w 0x272c01083f90bc6 0x1e8c0038a1102aa 0x13d44718a2d11de 0x46c2bc872d0006) (w 0x2394537855305be 0x1c742d8893719da 0x28242328e408043 0x8450683e50d1a)) (q (w 0x79430c82e313be 0x1e142bc84f508ae 0x121c16f811b0006 0x1f2c5378a2d0b1e) (w 0x33b447788e511c6 0x154c49b8065136e 0x1c2d8872d0e3a 0xe4e58001132e)))) (q (q (q (w 0x7a010c3651a45 0xc00089970f12 0x28440b189650292 0x75c1b8401f800e) (w 0x1c743c4857308ae 0x23945378a1102c6 0x41400f848d141a 0x44cb80030786)) (q (w 0x33b44718a2d0b1e 0x1c2a9872d0b62 0x102c11a8166804f 0x122401380f312a2) (w 0x28b44b2858f003e 0x2844471816502c6 0x16c4396855319da 0xc1e189cb000e))) (q (q (w 0x287c0828001132e 0x1e2403840278f0a 0x26dc4df86c3020a 0x9c0018001132e) (w 0x28b45d889de8053 0x15c432088b1197e 0x84506862f0052 0xe3c50486c304b2)) (q (w 0x26dc1b28d33137e 0x1c742a98105004e 0xf0c00385b10e5a 0x9e00089970006) (w 0x265c00183c3003d 0x75c506401f8002 0x7c258848d1352 0x28b42bc858f08ae))))))) (q (q (q (q (q (q (w 0x33b447288e314de 0x16c4396871d0aa6 0x9c0008997000e 0x163c24680d6803f) (w 0x21e40108a2d141a 0x309c2bb8a010292 0x1cb438e85530f12 0xc1e180070b62)) (q (w 0x26dc0138001132e 0x26fc3614029803e 0x1964db8001132e 0x1e0c2f3831b143d) (w 0x2a6054858e80e3 0x277c2d8872d0aa6 0x1c45008001132e 0xa40038003003e))) (q (q (w 0x3ce22b802281af 0x35c4438a6f0af2 0x16c438e855313be 0x28040138001132e) (w 0xc00f802900e2 0x9d41a289e28053 0x123453284571352 0x8450680290962)) (q (w 0x9c00f89b700ca 0x44cb80070786 0x6a44cb401f8006 0x8d408281490002) (w 0x1c508816312ca 0x269c08f89510006 0x6fc0124027803e 0x844189802981de)))) (q (q (q (w 0x1ad43568a090246 0xd5c4c28997057e 0x12343c28a1f141a 0x259411a802713be) (w 0xc000871d02c6 0x41447787a3105a 0x1fc43cb811f12a2 0x163c02781210f1e)) (q (w 0x16c467688e3145a 0x1c50885530e5a 0x7c4d3810f1396 0x28340ff8896804f) (w 0x350c0d3848d0122 0x280465f824113be 0x9c4db87890782 0x265c082811f12a2))) (q (q (w 0x28440a480030002 0x33b44718a2d0b1e 0x1cb42d8801f134e 0x250a013c0070aa6) (w 0x1a34027cd230e26 0x1e241928a0080cb 0x121c0018001132e 0x33b44718a2d0b1e)) (q (w 0x1c2a9872d0b62 0x964325400393be 0x26dc343863304da 0x123417189a9141a) (w 0x15e422b80030962 0x29bc516858f004e 0x23bc47288e30f46 0x265c00f89a719da))))) (q (q (q (q (w 0x1cb438e8553000e 0xbda000c0010b62 0xf3c55440038542 0x3802003c40903f2) (w 0x7e0cb829b0692 0x69a013c0670599 0x74a038c08702de 0xc7c12540d782d2)) (q (w 0x6fe39f8db082cf 0x34c20e9c45f1975 0xf3c6f441d783f2 0x7e419482cc83bb) (w 0x29bc31784fa8423 0x2c240124235944a 0x28bc2c742df879e 0x1a2c02742e3891a))) (q (q (w 0x1a4435680f0809f 0x2a9403240f198e2 0x6a612081a880cb 0x59e57081670eed) (w 0x618a877f0001 0xbde0b8823d0355 0xbe60c0817b1389 0xc566c28a6b1165)) (q (w 0x24ca18ccd730ccd 0x24da18dc94d022a 0x131a190c951022a 0x1d6a199c53d08de) (w 0x358462e433d89ea 0xe24108433f84de 0x118c053857a8423 0x5d40a240a78bd6)))) (q (q (q (w 0x10421b1c0f50012 0xb521b8c38d03f2 0x3d41d843999b9a 0xb3c16983290116) (w 0x34cc1598693005e 0x9240fc829b04ea 0x25fc50d8a0513b6 0xf461388b24805f)) (q (w 0x5a60b4816f1389 0x28e20b7c6c90cc5 0xf562a98579164e 0x5a21ebc6951a99) (w 0x276c499823d18d2 0x1d4c3098c3282d3 0x23ec0fc8a9487b3 0x25c309860d0196))) (q (q (w 0x25e4bf8cb50a9e 0x5a64ed816906e5 0x18921b9c61311f5 0x102c54583d987b2) (w 0x1d6a1f9c2391436 0x386418a43f588c6 0x154c69d8a0b11b2 0x31cc37243158692)) (q (w 0x236450586c905da 0x4941c782590596 0x24404389c506d2 0x7e42018349062a) (w 0xff64ed897f0b12 0x1da21ffc6131181 0x29ec69683fd07b2 0x362c4e243d9847a)))))) (q (q (q (q (q (w 0x69c09281350712 0x3560e180d48803 0xe3c47d82cb1af9 0x27141b4812501aa) (w 0xd242008091010e 0x286c11e897f03f2 0x1d4c35988fa81ab 0xffc06a87690eda)) (q (w 0x5a206ac23d1436 0x25c06a4169831e 0x2caa04bc23d1436 0x24cc4a6831b0456) (w 0x78435182d481ab 0xff41a4809d0d2a 0x18720e1c97f03f2 0x20ac53787c915d2))) (q (q (w 0x2444e243fd904e 0x1922200c071034e 0x92208c6ad0d22 0x2c9401244178d72) (w 0xc9434a8a848843 0x138c30b4431813a 0x152431084850a42 0x108221dc023064a)) (q (w 0xc9c0fc8d3f1716 0x1a4c16bc2d305ae 0xa72210c275013a 0xf422780250116) (w 0xe2c3258b2506d2 0xacc69f83931716 0x22e349827512fe 0x288426e8b690f35)))) (q (q (q (w 0x2a845bf429d8e76 0x190221ec72116ee 0xb5a21fc72118b2 0xe8216bc2751556) (w 0x1c8464e444397f2 0x125e41383a088bf 0x6640cd82e117d9 0xb860ab87c915d2)) (q (w 0xf52259cdd9111d 0x2df225ec1150456 0x35c2264ca8b0816 0x13463258649007a) (w 0x134e24a82931119 0x1e6c170882b0295 0x28b445d829c89ab 0x135e5ba8572853b))) (q (q (w 0x9447d86cb03c1 0x1d543a986b3072e 0x2af44bf87690eda 0xe7226cc6950a92) (w 0xb8426a80511056 0x1d6c3d5822b1586 0x118c232857109ba 0x1460ab85b30aa6)) (q (w 0x672170c1c111f5 0x242459744d59852 0x163c4458ae90fa2 0x136e24986030d7a) (w 0x276c3a881d308bd 0x70c011815b02c2 0x1acc50284850c5e 0x1da43b28c710d52))))) (q (q (q (q (w 0x25c6968961085e 0x2fa45058a1d09b6 0x253448985e30042 0x2e6450d8833137e) (w 0x44bf85530ada 0x45cc44ef877a 0x18bc22e843e89e7 0x34cc1c78a0504b2)) (q (w 0x297227ac3bd06ca 0x9243038a0508ba 0xcfc0ee821112c2 0xdd41508087076e) (w 0x13d40828125138a 0xd944bf8553091a 0x26fc48980211416 0x10ea108c001077a))) (q (q (w 0xbc4ed81690c6e 0x26fc5468a1d0422 0xef427784f31436 0x15b44d9893313fa) (w 0x84656680010b12 0x2714554812503ad 0x13cc50d89bf1226 0x8441de841306ea)) (q (w 0x44d9897f1266 0x524029831483af 0x10bc50289db004a 0x340c4e284d90eaa) (w 0x2bcc576840b1516 0x84669683bd12fe 0x65c5058df30f85 0xb3416780670d16)))) (q (q (q (w 0x18b439f816e8493 0x20c455182cb1416 0x9d4502845d062a 0xe5c14d824904b2) (w 0x25fc2a9840303f2 0x10ba18ac3bd0002 0x2bc43b4814501ea 0xcfe1de83651a62)) (q (w 0x5240a8800712c1 0x28121bac3bd12fe 0xc54124872104ea 0x100c1cb83bd0aa6) (w 0xdd44bf81f90536 0x23fc3e242498002 0x1aa450581970c5e 0x326c364825900ce))) (q (q (w 0x1a540f082cf05aa 0x92401789db0e42 0x7e41cb829b06ea 0xc6c115833f0806) (w 0x15b46968211129a 0x286c1de897f031e 0x26cc4fe84f30002 0x10ea017c1d70002)) (q (w 0x2e6450d89bf0842 0x27f44ed83bd02d2 0x16bc4d9897f1266 0x16242b6802f0b66) (w 0x4611402f8002 0x70a017c02f03af 0x29bc5bf81c38812 0x25843038a23110e))))))))) (q (q (q (q (q (q (q (q (w 0x846390855307b2 0x5240b1809712c1 0x92622e80978422 0xc560008a1b0e76) (w 0x1044048808708a9 0x9d4332869105ae 0x281418a8a1c85af 0xc560008a1b05ae)) (q (w 0x41428f821b07a9 0x157454a843d11f6 0x117425e894d0816 0xcfe00085530e42) (w 0x10441ecc70b18e1 0x2814277c275087b 0x276c18a8933067e 0x136218ac0011436))) (q (q (w 0x28144b081630386 0x12c400082d702d2 0x178c30180508387 0x25341158c97097a) (w 0x27f4566873b07e6 0xcfe20f87211266 0x154c19f83f301a9 0x1c84499815713fa)) (q (w 0x286c20584d8867f 0x1443ba831c89eb 0x12f42f185eb08ca 0x1cec2a9872101aa) (w 0x2b0c2898157159a 0x1f0c5168a31192e 0x2534115831b1472 0xe5c64d40519266)))) (q (q (q (w 0x281404586ad0806 0x1a540e184f500a2 0x25fc15983150962 0x22e0008a1b13fa) (w 0x35621d818d1a4d 0x276c01182d702d2 0x22c2d985af1266 0x27f41ca85890ada)) (q (w 0x12f2045c0011436 0x2534390805108ba 0x15bc0f140519266 0xbc279808a831b) (w 0x181c521891e8117 0x147c4b0821b0486 0x157454a88fb07e6 0x276c50d89330816))) (q (q (w 0x282c31984108387 0x2004502848d04ea 0x253418d80510456 0x1cec15985530386) (w 0x24cc0ab85b313fa 0x70e50e89db1436 0x28c422b86e90979 0x28143e18275068a)) (q (w 0xc6c028822b1472 0xacc20f84f5129a 0x24cc0ab85b313fa 0x14650e81c31436) (w 0xacc045887d09e6 0x46118001005e 0xbc00089a4805f 0x221c5378d1a8117))))) (q (q (q (q (w 0x1c942a98d8511b2 0x70e317845d0b5e 0xdb44be8da91389 0x5c40ee8d23069a) (w 0xe620eec2a312fe 0xdac51b8523072e 0x78e1518d23009e 0x163a18ac267153d)) (q (w 0x1474257431d890e 0x10021a2c4cb099e 0x271206bc97f01ae 0x14f447d4399837a) (w 0x180c0e944018a6a 0x11d468b8344897b 0xf04489817504ee 0x25321a2c09d0d26))) (q (q (w 0x6a6082811f0352 0xa1415188b31415 0x13de5b1845089e7 0x286a27cc36d1389) (w 0x287400084fb8efa 0x1c94658450f8002 0x14562468cca8a27 0x189c0e0853911f5)) (q (w 0x9046c7897f03e6 0x145e21983ba83e7 0x23ec28cc5430c55 0x15be312860d0c26) (w 0x286a29fc53f0dcd 0x8940cc45719732 0x104e20984448af7 0x28d22c6ca910621)))) (q (q (q (w 0xb3a2e4c225083a 0x36822e5c25104a6 0x348a2e6c4950926 0x209a27ccd4909f2) (w 0x115c531458d8b1a 0x178c2bb45cf890e 0x15e41fa85768ba7 0x1c945488a6f0622)) (q (w 0xc56232831487eb 0x35a2ebc9691445 0x2874303896102e2 0x35e12085f30782) (w 0x17864b086071439 0x3614505868b03ba 0x11742bc8879145a 0x17961e0855313b6))) (q (q (w 0xf042f28de70bc1 0x2a8c37e837e8bc3 0xfd424b437f8e4a 0x154c30185ff083e) (w 0x2e944a643f586ae 0x125e499808b023e 0x179600089fd0be6 0x24cc04587250bc1)) (q (w 0x17862f2800113fa 0x26cc4d683f51439 0x22c2c485e50bc2 0x44e1850f0eb2) (w 0x17860f9896087eb 0x253406b89b302c6 0x17cc0008105023e 0x2a641bf40d78292)))))) (q (q (q (q (q (w 0x1e6c23282670af2 0x18140b0815b09ba 0x25841fc80a70c02 0x91411e894d123e) (w 0x1c942a9821b0482 0x35c31280011386 0x24cc04589fd07ea 0x2c0206bc5f30002)) (q (w 0x2872149c293092a 0x35e00080d70bf2 0x27f21bfc35719ad 0x282a1fac001092e) (w 0xb8e03384f905c6 0x317c6d486d50141 0x13e434582bf1226 0x1dbc0e1449592fe))) (q (q (w 0x282c317848d192a 0x2ccc4ed84f3092a 0xdfc4d98a931a86 0x223c445882d0fa2) (w 0x4145468a1d1446 0x47c4a682410a1e 0xfd400089fd0116 0x70e00080d71266)) (q (w 0x115c22e802313b5 0x221c537857907eb 0x42a98a8d1446 0x276a24bc08b0e4a) (w 0x345a27cc9fd120e 0x70c24b45e58d1a 0x44fe80d71266 0x350c17181a68387)))) (q (q (q (w 0x35e444342e38782 0x123426d8afb09ba 0x1acc15f8a0b0c5e 0x7cc30688fb09da) (w 0x5944b08d5307fe 0x26cc1ab8163083e 0x154c5468a1d05c6 0x35c4bf89c30e4a)) (q (w 0x2534120850f020a 0x6a44ed845d023e 0x24cc4fe81c30292 0x282a24bc0010116) (w 0x163c243848d009e 0x11742bc8879145a 0x2a2027ca8d0aa6 0x154c2bc8879145a))) (q (q (w 0x3cc546808b0e4a 0x1c941e0804f13b6 0x2a600081490116 0xa4422f86f702cd) (w 0x1db440687f10d52 0x20b4480878f0f2e 0x99413383ef07e2 0x2a7c289888310f2)) (q (w 0x107c1ab87250af2 0x319430688fa81e7 0x276c27c8cd502cf 0x8f44e180f308ba) (w 0x144a079c9fd1266 0x3cc4a683f907ea 0x58c0b2815d12c2 0x287405489b306ae))))) (q (q (q (q (w 0x22c1598553151a 0x27f406b89330a1e 0x75c24b81c30002 0x35e22b80f08153) (w 0x150c61540f38af2 0x189c0e1c3ff18e2 0x181c4b08001140a 0x75e00085f3143a)) (q (w 0x28740eb860714d1 0x24cc05489fd0002 0x24ca0ebc0010a1e 0x10f2132c9fd195e) (w 0x26cc133c91304ee 0xb8a148c0011266 0x25344ed824101ae 0x154c082811f0352))) (q (q (w 0x3cc39980011366 0x1ccc511888714de 0xa4450e87250aa6 0x35e000893313fa) (w 0x1d9421e827105e1 0x44bf81a98d5a 0x26cc54980d70292 0x287206bc0011266)) (q (w 0xd5c39d85d7083e 0x1b9c3aa839684e3 0x1a4435681c318e2 0x13e40b3429192fe) (w 0x24cc11e89db04ca 0x8f4148416793fa 0x27f4138816312c2 0x28140eb80d71266)))) (q (q (q (w 0x4287808b0152 0x35e0ec81d48153 0x450e87810151 0x75611c856e8153) (w 0x36ea0ebc00113fa 0x28740ecc7330c0e 0x46c0eb826592c2 0x75e000808b0152)) (q (w 0xf4c2be83410889 0x2a4442281911452 0x46c39287c50f92 0x383a138c22b07f2) (w 0x9c40cc819f00de 0x154c05384dd1026 0x8ac1fc811b0e4a 0x1892171c5ff0c06))) (q (q (w 0xb8c48f8341847e 0xb8e4a689c30be6 0xfd639f82a30775 0x11746fd807914f1) (w 0x125e11583f90236 0x383c138806f022d 0xfe405384dd1026 0x154c392811b0456)) (q (w 0x1c1c1f583ba80df 0xdac1f085dd0432 0xf3c3a98769081e 0xd241fa86ce822f) (w 0x1acc6a88d7d1b56 0x183408b42718d2a 0x2af41e7827111f6 0x45e4bf85490d2a))))))) (q (q (q (q (q (q (w 0x374138c3d30889 0x1f5c0cf819103ce 0x1e5c42387cb0f46 0x1c942bb80a31106) (w 0x28e11583f90236 0x178c08b850b00dd 0x247c24b89db0146 0x5340aa856f047e)) (q (w 0x28741718a3f0292 0x143c1b78553151a 0x22c4fe811b1386 0x40eb894d0456) (w 0x46c00082650152 0x9206ec08b0152 0x1c4c1b5811782de 0x64639f83cf0776))) (q (q (w 0x44d9878101b9 0xb6a06ec001143a 0x3c43a985390a86 0x79e638843d12d6) (w 0x27f42878a0506de 0x404580dd03ae 0x335206ec0011846 0x28aa0ebc9fd0be6)) (q (w 0x175c21b888f0f46 0x1cec08d8bd91b6a 0x34da1f5c15706ae 0xd5c11583111036) (w 0x17240eb896087eb 0x25341f581570e76 0xfdc51541d787ea 0x105420d8a910afa)))) (q (q (q (w 0x28d459587c5186a 0xfd61198ca90bee 0x1cec0ab83eb03ae 0x270c392855301ba) (w 0x22c054811b0002 0x1f1419e8c408117 0x15ea054c1991656 0x47c4a840dd82a2)) (q (w 0x1c942a983f4867b 0xfac08d8acd0e76 0x94420843eb82ae 0xa4e0b2829287eb) (w 0x1c94130845d1539 0x104654d857687ef 0xfde1fb86fd1545 0xff454882610d89))) (q (q (w 0x12cc51143fd904e 0x98422e83f6882b 0x111c0e943f78e4a 0x181c21685d683a7) (w 0x1e8c11d88f68837 0xd5c1fe83a28477 0x23721fec1570e4a 0x1db43d18a250d52)) (q (w 0x154c2c9888f110e 0x1e8c1bb44378e66 0x288c1f7888f087b 0x10de1308733086e) (w 0x111e1bb8d7711b9 0x117a1fec11b07f9 0x1cdc640445f88ba 0x12ce36380a0892f))))) (q (q (q (q (w 0x29bc362863b0af1 0x288c44788870f46 0x46c392855302ae 0x15ee36386e48a1f) (w 0xb864b083ff05c1 0x271220dc1630835 0xd5c20d457d855a 0x191c16e864a8b93)) (q (w 0x175e04489c485bb 0x179e23a827b0c95 0x259c33e8cd112e9 0x17a6336825104ae) (w 0xb5404e81a303c5 0x28222e5c5cb0546 0x9dc19145ed9afe 0x3824179432388ea))) (q (q (w 0x20a4512878d0fa2 0x9843178721104e 0x59c4b042f386ae 0x289455688dc88eb) (w 0xa341fe45ef9522 0x1bac6b483a287fb 0x1cdc1fe45f18dde 0x17d62a487b687fb)) (q (w 0x23ba2fbc6c903c1 0x2204040443d887a 0x28c451682290f92 0xd5c51588191042) (w 0x20638e872d0aa6 0x202114c67f07ed 0x12ca040c11b159a 0xf746a243f78936)))) (q (q (q (w 0xdda259c39707be 0x221c3d18bb90c76 0x14dc2bd45f9911e 0x15ee35986e68a6f) (w 0xbc638583d105e1 0x1d4c47d849b0499 0x1da4126c70312fe 0x2f4a2fdc76d0d66)) (q (w 0x1ad401246018d8e 0x1d5460c876d0c0b 0x276a304c7690e16 0x1a244ed45fb8bf6) (w 0xb8a2fdc5fb0c37 0x39042c785f319aa 0x2874546878113fa 0x258422b846508c6))) (q (q (w 0x220406e85790aee 0x20644108a2d0f92 0x1d642a9811b06ee 0x283c390861b0ca2) (w 0x359a30ec2611386 0x14dc48f80d90132 0x88440e833b068e 0x25346de8425023e)) (q (w 0x59c34c88f312c2 0x26941f7861b13fa 0x187450e87811266 0x28141f789a504c2) (w 0x60425440d98bf6 0xaa41ff80a10322 0x276a2fdc0ef0472 0x24c2eb40d981b2)))))) (q (q (q (q (q (w 0x186e3638cb68baf 0xa3a30ec6b317a5 0x1b2c36e428f8ce6 0x2a3c60b8cc28c73) (w 0x2c841f8835b0f2e 0x22e43d1837703b6 0x11943b686a9051e 0x81431787251546)) (q (w 0x17bc3fe8261110e 0x15620edc6730aa6 0x56c2e685e30e96 0xfe411084370b1e) (w 0x1a644b0894d0c0e 0x118c0ed893302ce 0x17bc551888708ca 0x276c4e18a0f0aa6))) (q (q (w 0x18bc33982610e4a 0x1a644a641db93fa 0x46c08f8933040b 0x1e044fe81db07e3) (w 0xf3c64741db93b6 0x367c5f082ef057a 0x9840a48e0f119a 0x17cc65644378ce6)) (q (w 0x258421b8c8d0332 0x1d640c781d90792 0x118c232897f1386 0x19cc31785531546) (w 0x26943928261051e 0x247c1a3881c886f 0x258410d8245084a 0x10dc499816714f6)))) (q (q (q (w 0x28b43c688b50f92 0xddc40c881f1042 0x27f41f7826113b6 0x2fa450e81db0f02) (w 0x269450280d91416 0x28743c089fd07e2 0xa720edc9db134a 0x104423188190bbe)) (q (w 0x154c18a8a9f06fa 0x48a14ec3570e4a 0x48469e83431596 0x16ec4b08167053a) (w 0xa3417982931b0e 0x76c4d983fd06ae 0x2fa439282610ce6 0x270c4d28a051416))) (q (q (w 0x3662a980d9141e 0x48e35383010c91 0x1ab44fe85f507b2 0x308c0edc9db0d1e) (w 0x29b44b040d981b2 0x36606c89928527 0x14b435484871635 0xbce60c8024853b)) (q (w 0x188218ac70b0eaa 0x1b242fd437d8c26 0x12f21ecc0ef081a 0x154c2ca858f02aa) (w 0x21320c9c1930e66 0x218c440852f04b6 0xfc622e867f0aa6 0xfbc33f8aad0c85))))) (q (q (q (q (w 0x22dc53e86fd06f2 0x270c1f8882108ba 0xfc61308725141e 0x221c05086070639) (w 0x1b2450e8a8d12c2 0x3bc1ec88f10552 0x18244bf858907de 0x19aa18ec73f12fe)) (q (w 0x23ec01285210552 0x1c2c3a987550c4e 0x1da435a86d90da2 0x1cfc4bf8a950eda) (w 0x163c24486c087b3 0xf4c3a685f30eee 0x247c1a18c17196a 0xd8414c807b15de))) (q (q (w 0x354c3cb88d70fee 0x217c443890504b6 0xc4c50e8a8d0ffa 0x283c1f780ef11e2) (w 0x98433f897f1386 0x904087812108ba 0x47c4a683f113fa 0x154c114811b1266)) (q (w 0x12c418e83d9072a 0x27f4120845d0cfe 0x24cc08f894d07e2 0x19442a982290236) (w 0x1b0420f8776821f 0x1bdc50e824f01be 0x29f4582889d11ae 0x96c45a88811aa6)))) (q (q (q (w 0x217c482881f1042 0x3bc47883790626 0x25fc4e1875907de 0x1174130867f0e4a) (w 0x154c114811f129a 0xb82090c3570ca2 0x238445c882d0b76 0x2a543b681f50d52)) (q (w 0x26cc4d683570242 0x117433f8589021e 0xfc44fe8241020a 0x46c499811f129a) (w 0x12d2087c5530452 0x28b4431858f1956 0x123450c88b1116e 0x9040878a0b17d2))) (q (q (w 0x24cc4a683f113fa 0x1174114811b023e 0x27f2087c5530cfe 0x29fc50241219846) (w 0x180c3ad4229821e 0x22042c78a4d1942 0x1fc40c8821145a 0x1d642a9845708b2)) (q (w 0x384a127c6190e4a 0x2b74441806d0f46 0x1c942a9824f0af2 0xffc28488fa80db) (w 0x2c01b8a3d0386 0x1d4c3568bb504fa 0x181c2f041c398e2 0x36142c781490be6)))))))) (q (q (q (q (w 0x37c299424f891a 0x1ec2788877113a 0x96c25c84b51aa6 0x222c53788610ae6) (w 0x70c22b824f110e 0x41408d89330482 0x1a0c505848d00da 0x2a3438586a70cda)) (q (w 0x3bc6388313143a 0x1d642a981cf081a 0x1c944bf89c3141e 0x18640878a050d5a) (w 0x264c090822907de 0x3222036c0d9134a 0x1d454740df8d06 0xd6c1ac865915ba))) (q (q (w 0x144c24688bd0dfa 0x115c505866d1772 0xc1c5da80df0c92 0x1c2c3aa840f05de) (w 0x270c507855318e2 0x43c50286ad0e4a 0x253408f822907de 0x264c0368a8d134a)) (q (w 0x2a241bc406d81b2 0x18fa06cc3ef0d52 0x14d41be410f97fe 0x301c56385788387) (w 0x1d5420b422988ca 0x5540348414849f 0x96e575859280d3 0x3bc3b4824f0ed9)))) (q (q (q (w 0xa6639b8bb0849f 0x145a170c3dd081d 0x744592431d8552 0x147c61541d18d72) (w 0x24cc12084f90ed2 0x1cfc18e435993fa 0x4042ed856a863b 0x4061b58ae707da)) (q (w 0x2e21adc039178d 0xd946e440b98a0e 0xdae1b28dc286c3 0xfda010c3bd0041) (w 0xf046a043798d12 0xf6638f872e86fb 0x2d8216cc73b05b1 0xf046f343f18472))) (q (q (w 0xdfe39a837e87ef 0x33aa1fac25707e9 0x1cfc60c43fd8e3e 0x1056344861a8823) (w 0x31f220bc44b167d 0x1cdc65144378e36 0x116633b8dda8897 0x356a231c7391bad)) (q (w 0x1ce412f44498892 0x12f63908e0884bf 0x10821b3c73b06cd 0xf0c16b44218786) (w 0x13c62d98bd885af 0x33a27cc5b91c49 0xcf8022 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,7010591510957722427527),(2,129757876101316),(3,5131917626676062516850938336239766),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,381154802295745347662319581886537137307668),(16,1040432131384615062),(17,1013420430231675033),(18,102266259734690),(19,6789194545579406163977),(20,626450254497965287935378170004),(21,130868728892618215167950853),(23,54710128814497624928985140),(34,123709957324872),(35,6937351642939786918192336760545287),(38,1062977069368598727),(39,16809309577546854609011579624477371674669066297364),(40,30077211508227991827609950931250749495),(46,1035941177416278159),(50,571989053461507392895953584260),(52,2393557092557860909336633985368071),(54,76471199675162544740950101),(55,95042366040462097386270242211936384547347801047228433),(56,55616823422433217687486599),(63,11364333886018043682836),(64,299607786779855383458530787353),(69,6235476935654840655957),(71,923348437818286213),(75,12706233296111102537539411450694690826738653539817479794622519),(79,900812294652559497),(80,1071984270166769830),(81,95042366040464819645165037469169295308799316773183494),(83,19275854672725841474703588600423022609),(84,760204599458244136334894705425686746518645923602438995988),(85,8302034716407670308894),(92,130302598054029),(95,96716353181625850207100949),(100,4422080338314117699579800034803847),(103,549711271537550549223010934919),(106,310374907510237931951428815075167926730905),(107,708130115659372115451963482134),(108,4807399052462981910728430068318244),(110,10330573045875393896468),(111,129757876101284),(116,515044718053547161499015979150),(118,8523251547150365327510),(119,1139514621251829917),(120,139103590449321),(121,6896645732118685041461539466002452),(128,5071174397523272421231499501068471),(135,881489781753175892616410841124),(139,609136625549358421578226122914),(144,1835128),(145,71335183677961894102442152),(158,117111478526085),(163,954862087519248519),(165,11437512784544503373843),(179,716138317892616216),(180,557128634944605947087968731208),(183,9076843046387410395302),(197,963857191877664901),(198,212523713521858119062874945332025236183443566644854801),(200,574474000446782233771974582422),(201,3813600310005228972860255372315883764902469650),(212,76473007528174002367643798),(220,9335128965523971645602),(221,76473782507609977058140322),(223,8523220020303169265814),(225,123708951306399),(229,851279847053607069),(230,65893393982529255817584773),(232,1139538264443338925),(233,262470492295739760873408970758),(234,123705729720440),(235,297134626895180833949380681753),(236,38386641791581348083998740),(237,76473007510151354232078408),(238,574474000483725263164360827000),(240,1071980419862626473),(241,4706091021030248259817858454012054),(242,15033417849),(243,9335083949318840066204),(244,837758051981418645),(249,557140118928181500327643742328),(252,1139514621721690274),(255,8523224525001905586323),(256,74355727132377067843403924),(258,1013420427345592348),(264,1551053869154187321476978936842475125906430098069799862294),(271,4990062090268625231845125685321767),(273,1139514071697440930),(276,157908300264001924061785656121460829356037),(278,3579051193653321211912),(282,8458052038247732569181269674049613),(285,589388335463103144206827516688267554750470),(292,12706233296111102537539411450694690826738653539817479794663479),(293,10847144907794660253702),(294,626473528533912930958500659320),(295,1139536611484385437),(298,101167217795220),(301,93998336330025563111178262),(303,108202919607636518030991401),(306,47756997489720144362151956),(307,76473007523662705085046904),(308,59156568563266547544185103954687098884),(309,9335178503470605254818),(310,11363739315200122454036),(312,1000352270494106841723766669344),(318,810742502202318980),(319,1026915284316102788),(320,1026919682362613892),(321,1026919682631049348),(324,8412697195593711812805),(327,107598678076772488547999780),(328,76473007712813889904435320),(329,391225324468805077000601903124),(330,10846928735012546469894),(331,65894390187793823386845316),(332,103366958029716727928602697),(334,39382618891470494255621747568169001028),(338,8560329705974398263431),(343,819750800968704134),(344,1035923583082487942),(347,8449622213886123122823),(351,9335115477814028288157),(363,1139536611954204825),(364,1396163717401862163),(365,981897982156251301),(366,626467786025566774630070681732),(367,4503148070659668846165739286274198),(368,860291444757594268),(369,20554139896566406359029383045714682983098505142297),(374,71939646596761015184359593),(376,5132071145749740853353853136158870),(377,609136625549358421578964369570),(378,123708548309145),(379,8301863596116719902868),(380,824246153117728888),(381,1639378441399271461),(382,17614319630945720442027993338986151940),(383,1013429776953188478),(386,1035947774888738918),(390,122060220211335),(392,1387155418031472669),(394,626473529050426283464194359458),(395,1139530566318129278),(396,609136625549358436973267959942),(397,702645112807268373),(398,8523220018653901873302),(400,702645113209921557),(401,1040457421494231173),(402,1013420430365892761),(406,9076626847213997645974),(409,8301958181607116439685),(414,702630816807034901),(415,1109645763397877188359887353643941553429796846278604677160),(416,123709957595281),(418,567041222940468917846695665784),(428,76471494773528128729448472),(429,108313439338637),(432,959367338091946117),(433,7822243731756700311687),(435,103366404595866019775832071),(437,1031424932129742981),(440,472948712273240629038416101524),(441,8302039255746660786296),(442,5131917626373757220900847606767639),(443,1387141674136010772),(444,127007486189734),(446,8560113501852780404871),(447,1396185707164639254),(448,689132664657707060),(459,102266461036706),(460,5866771765802279403640),(461,107598678058758090038738980),(462,1396149973036613654),(466,2810177),(467,888879335660382870523494055958),(472,855785096552431766),(476,84628054391823321830498329),(485,1139538263033618577),(486,2454458795566284658288937383698452),(487,860288145685758111),(488,9335097462319832473769),(489,1819524075560099884),(490,2352977417767780825491991947321364),(491,7416419876181286092936),(492,13872496536165005320245),(493,126035017979635242799349786),(498,1040457421293019305),(500,1108009767241474203),(501,262472608026645089909498880025),(504,1013428127618293917),(505,8301850072123563802744),(506,139103590228131),(507,8301940157311056339097),(510,11363739317949035880468),(511,123708950970527),(512,1013429776953188472),(520,1044962122311065775),(521,1441256888145936416),(522,1108012517094449353),(523,32039670540121858879045636),(525,314472436537184038258429280287),(528,76473007604734096521314457),(529,532370438695635665843268075670),(535,626473526762809314453939830934),(536,68009493773195773492797575),(539,36573806527533662142373929),(541,4624946527335612951970036034248836),(542,1697890048424574996),(543,2109620692289786548737523050905636),(545,484613600473864605426766289019245269803030),(547,7221300466432589933459888379559956),(548,30830486416546749686530052),(549,108202919607636520111628361),(550,12080586804),(551,887298196832829572),(552,896305396087570564),(553,950348591616016516),(554,124804368744580),(556,89464975227449398050234376),(559,2190757759251544668354817846485012),(561,11437445230550093045801),(563,37887561961829607508515083702670434452),(564,1648386740299874350),(570,540484736674676760),(575,1026937276964864197),(576,954875284611965060),(577,1026932878649892996),(578,1026937276964839556),(586,23112570679930438406856850308466186739431456686200),(587,108202919607636519910301769),(594,1013428127551135879),(596,963883583378350214),(597,1035941177416278150),(598,1035945575462789254),(599,1035945575865442438),(601,571985426684048553406945869986),(603,99139259408901681300668424),(606,107598235323386772274356229),(612,1139511872942481556),(616,70126147164364328548991125),(617,2109625641027444646747068654862343),(618,2109588500407897874208609993408520),(619,19275996696640531701791573239889805380),(620,9335065921726727921784),(621,2576158204948905229210321284620350),(622,15053020595190753755202),(624,923326993851793540),(626,932334193106534532),(628,986377388634980484),(629,119860593524899),(631,139103590326441),(632,28412966877248818111520788),(633,886420382720331310141591445577),(634,68009493759684974140686456),(635,609126650177158998776142250116),(636,36574286156389825233756180),(637,16912474232),(640,130857454641328),(647,19608242840928193490152244789146722329),(648,108203214755541699263078479),(649,217903139613466045104142041108),(650,1052280469264308857807829499912),(652,15101173920),(655,15101190304),(667,1044962121036144816),(671,1062977069167222960),(672,999917328266616967),(678,1040455222471213252),(685,12618036865012607426579),(686,139102919237789),(693,981902380739747986),(695,123705796845688),(696,2064504),(698,12544200349672429617172),(701,1139538263033880752),(702,8523220012604641542264),(710,1400666216913584157),(712,12617996333166656798742),(715,10367493556174091501590),(721,122060220711062),(724,1013428127551529110),(733,1396163716932059167),(740,314472436537184038258429304863),(741,4706091021029657959500051830284441),(743,33068542322030613306058537814301753364),(745,841834288920531196094565294100),(746,1040449724912705683),(747,905307647540011128),(754,69822882502625414171885704),(755,8560320698774204096645),(756,1139503075641204841),(758,1026913082473914473),(760,292189214410325599985441488918),(762,1139536614907257008),(763,8523409182482702393513),(764,849258604979174418986444431380),(766,12214804599),(768,1076487319165960318),(770,1139541010336301218),(772,76473634933671680160489634),(778,1139531116677685405),(782,1139541012484046974),(785,74357498236005667501957255),(792,1139536611953852444),(794,15436906723),(796,1062977069368598703),(802,1049447026616762533),(844,123708548292761),(849,1139542110049312935),(850,1044949476249747589),(853,1639378441399271468),(864,1648378493358686254),(865,689133764974985270),(871,131407076245678),(884,1396180210076278806),(896,9224480048822248685746),(898,14295670931),(965,1751936540138848260),(966,3481897),(967,1769950938648330244),(968,1787965337157812228),(969,12581143384562709635110),(970,139101979844796),(971,1823994134176776196),(972,9297992278594801811480),(974,7748447747163028619411),(975,13134604256868827963460),(977,3547445),(978,15237542059880044871702),(983,3318031),(985,3481873),(992,689132665060360244),(996,3514649),(997,3547417),(999,10201538584),(1000,3481959),(1001,3416349),(1002,117112082899145),(1004,3383583),(1006,160630060596891669320068071977207424327702),(1007,3514655),(1008,3547423),(1017,3252519),(1023,1337603178216423456),(1025,3547433),(1028,1783483730447679532),(1029,14499618272979467206722),(1031,14430150804),(1033,14942340130748496445506),(1038,18740564052032768300023828),(1042,10367606130769331109908),(1046,3547447),(1049,1139511323186667673),(1053,954843394345042004),(1056,2941249),(1059,3547457),(1072,3481929),(1073,3514697),(1077,14610298737421724516418),(1080,3219821),(1081,262472305868950137102397882384),(1086,833250051756556328),(1088,3514709),(1092,108203214782563847118823462),(1094,17282053251296826546188019068156821526),(1097,1134987379439861884),(1099,80273342496894),(1101,963850593599782998),(1103,819735405523927094),(1107,85770027409433),(1108,684627416702812184),(1109,1008886589873487968),(1111,657604719426961424),(1113,13208332683068834390054),(1114,3481957),(1117,3383655),(1119,1044949476249239623),(1120,123709957988512),(1129,139102919499976),(1135,3209981195945246973981),(1136,107598382910851808959569961),(1139,3088705),(1141,2454463750953809617551515592458276),(1144,126034354072493372836585513),(1145,1040455222470844551),(1146,959377232421355654),(1148,68915560935102388437680265),(1149,119860593524856),(1152,3383679),(1153,1031448023216103557),(1155,123708817088672),(1157,900803498021822473),(1160,7268841412844082880644),(1161,824242854582845560),(1181,8560329705973257527462),(1185,8560329705973257527465),(1193,711649014467035166),(1195,7932928714643804045462),(1206,117112082432069),(1207,1013420430365892744),(1209,963886881912594521),(1211,125358553636981),(1213,3969690553638714945877731433676775144420655140),(1217,815235655193903188),(1219,65969876167093161339265914265216925700),(1232,125356406153333),(1236,1026930674659663941),(1237,900819991636017215),(1244,12214329375),(1245,7859141737249454235781),(1247,824258248953766021),(1248,1026930674659958889),(1250,80273342496888),(1252,8412670170691841892436),(1254,16912449657),(1259,1035937876733272169),(1265,2064505),(1266,981901280825409620),(1272,981902380337037398),(1298,3416421),(1299,232759326963731751916120752136),(1302,3383639),(1304,3383607),(1305,217896187293743957622208512008),(1306,2393542236369772647757286555721750),(1308,84628017489329074735357972),(1309,15101313231),(1311,2393557092557860909331686183059476),(1312,84931392682915844300881942),(1314,12617996333166656643094),(1315,139102516584605),(1316,139104060350612),(1317,2576158201926000357332444216991775),(1320,1387154318519672857),(1321,16980566252),(1323,108203214782563847118823494),(1324,117112082702489),(1325,2393611563733162676467502080507924),(1327,1391646373744869408),(1328,15101313225),(1331,833265447134494760),(1334,35062058772539289297477652),(1335,3416405),(1336,1040455223679312073),(1338,8560320698775009263749),(1339,2629943),(1341,15101141152),(1343,16980418748),(1345,7933005284632488460420),(1349,139104999612573),(1350,974935),(1352,3416373),(1353,833258850064728118),(1354,16980222140),(1355,12138353934861957513224),(1361,19275915559573569796066474858350149652),(1364,7010591510958125162646),(1366,16980082797),(1368,1013428126947205270),(1369,1139541563179573456),(1370,1139534415481462938),(1371,9076626847212990808115),(1372,102762974708232081482604564),(1373,131407076188334),(1374,1139538263033618601),(1375,36572293687334791498874900),(1376,103367843513964111937658905),(1378,1396185707164614694),(1380,2531625),(1382,67),(1383,8560320698775009566884),(1384,9076816018191838306482),(1391,9224371956382669463709),(1394,107598678076773038304157764),(1395,9224412492627606724791),(1396,3514711),(1400,846777897163571333),(1402,102762974757773327792111636),(1403,9335160511064878760114),(1405,103366625961301253502320695),(1406,11474298200596664598550),(1407,833265998501306502),(1409,15975560459756863954952),(1411,812119194395110487953636663321),(1414,846777897297813668),(1416,1139511872942645421),(1417,7261870196599025378302320429162534),(1418,8523296573793340145704),(1419,1139510222534189204),(1420,11400484171913575432200),(1421,19275996696640531701773554442528407620),(1422,287233222680611878381157646344),(1423,828761849185280148),(1425,7674624745369370738828),(1428,15975263202941212065817),(1429,2352987321590326626475598363672596),(1430,84628054247701536751951879),(1432,1108007568553975958),(1433,7416419872882147139732),(1435,21103725755664602793293956060455157782),(1436,1044961022799618212),(1438,257522057164172478927826354196),(1440,113260906135695),(1441,89464347903039054343880729),(1442,314470321470415540720478142508),(1443,102762421323924269040902169),(1444,1022571721747150195846537592854),(1445,7822122132367738052740),(1446,227807566732794247322431307796),(1447,1044961022799618249),(1448,2150128559605231334346751075393563),(1449,12819210398),(1450,9076811512392852299974),(1451,11437553330685045162015),(1452,118210789040275),(1453,968374535333118072),(1454,9297870650066298150935),(1455,102762421305909871135719444),(1458,56826302747964944071835768),(1459,227807566732794247322431291400),(1461,8781695141208258961583),(1462,828754151395762311),(1463,6789217068524942598277),(1464,123709488226464),(1465,2924825),(1468,123709756727456),(1469,828750302635278469),(1472,8523224525002509770911),(1474,75564874335441879278280861),(1475,7221065244830796531410916342513700),(1476,139105000005820),(1479,1013430327111630998),(1480,812120101089506725772176728081),(1481,8523224525002509566087),(1482,67102393539577835217404049),(1483,129661648008656573673553942),(1484,1024120),(1485,8449437547608159715461),(1486,8523251547150365401238),(1487,9076816013242291151026),(1488,67102172214685994126139542),(1491,900785902145167385),(1494,9076870068535266418886),(1495,959382179284066437),(1497,1130533264211607716),(1498,1139540463466348708),(1499,125355601207437),(1501,9335079425378516115624),(1502,1130538760830238870),(1506,16980082875),(1508,1026932878649893029),(1509,108202698242201285109932073),(1510,14942159953224739758086),(1511,99135643833552435346219033),(1513,119860593524862),(1514,7932924193449842868350),(1515,14295908373),(1517,6936791015617329299604),(1519,1391855794901880760644471231527439391342803314363532880884645738102788),(1523,8783305932520772082984367411355686),(1524,15436013655),(1528,13909241365938074451976),(1529,107598678076773038438522948),(1531,1139514071965794452),(1537,108312969494662),(1538,84628054328766330044620820),(1540,113945095817806883876028424),(1541,74356870862035935812698271),(1544,93696104699460626340372505),(1549,4219251282054889266484086431613062),(1550,968389382095954055),(1551,102762974726249779869425732),(1553,983137),(1554,97),(1559,8560329699926614810760),(1560,1040449725382860936),(1563,1108012515215138985),(1567,2941239),(1569,14430150852),(1570,1139548157094830229),(1571,1130504673687797908),(1572,9076838533990616055943),(1573,7674633752568625479820),(1574,7859209291242790887558),(1575,70126110207823587592184006),(1576,8523395679379461947524),(1577,7674633752569565028492),(1578,11437512780695877181465),(1579,1067478469435760772),(1584,64382716314358483978092692),(1585,1013431975842226336),(1587,7674638256168252801039),(1590,1376296),(1591,619044376919506660841263349906),(1592,16980590821),(1595,1044961021591658672),(1596,6789217058628868120709),(1599,828750302635262087),(1601,68916630855267512113897604),(1602,1044961022799421613),(1603,124825944730198057176080406),(1605,1108003720128938134),(1608,37480722203628425615786021),(1610,19608344260406572436277187413438677014),(1612,125908377288905),(1618,14295908485),(1626,123709957603473),(1628,123709487841439),(1630,1040449725517054102),(1631,7416419872881677353108),(1632,626467785988668791680526762160),(1633,2353026940507877404979661744947236),(1634,2924853),(1635,15100747921),(1636,93696437024583479422345241),(1638,1013431975908991121),(1639,1108007568553951367),(1640,1139538264443338916),(1641,574473397570472581674774593668),(1642,123709957595293),(1644,626473226450036497236083810485),(1645,15101198431),(1646,1139541011276013700),(1647,84628054328761381772509201),(1648,118211795853513),(1649,117112082505881),(1650,139102516641940),(1651,138003609215111),(1652,1139548155484020891),(1655,968373436022988947),(1656,13872496534515737878569),(1657,139103590383803),(1659,10330573013989154013204),(1660,16980476115),(1661,123709957988553),(1664,564561413225786108994502443156),(1665,139103590326429),(1666,8191340775257029165191),(1667,1062977069301235887),(1668,1049465172316979241),(1669,123709018071185),(1670,118211795656857),(1671,125908511531209),(1672,1108007568822427798),(1673,131407076245681),(1674,1044958822098567304),(1676,7416419880578728534151),(1679,7932955736241568268438),(1680,84628054391824420939399176),(1682,7859141737249454194841),(1683,887310291930628229),(1684,999917329071923353),(1685,11806195463339110563857),(1686,16980025517),(1687,7416419872882147139734),(1688,846777347407683732),(1690,71637415128354257066598598),(1693,1040432680737775752),(1697,6752269527285920596103),(1698,8523251547150365376678),(1699,589329584920792349826102902918),(1701,584377824689863841435209760933),(1703,59488916131983744046680402108340305926),(1704,1139541563179376841),(1708,124825059259460919809728537),(1710,2454463750953809558968432324689940),(1711,255046176938117856474140295190),(1713,9076766473646994022553),(1717,9335097462319832539309),(1718,101717040627753),(1719,75564874335441879278198931),(1722,968358042658701438),(1725,954875284611965093),(1726,1139538264174731440),(1732,68916630976877348584063108),(1735,123709957972128),(1737,10330573045875393896456),(1738,252559716987521837668862312452),(1739,262463237744553761983627837444),(1740,163424407381515613988601249796),(1741,846786653651262990050518097927),(1742,1071983720276615337),(1744,262470492037476332790507159556),(1745,933442456991607486040481513494),(1746,122060220588179),(1747,93091568209844249846685716),(1748,8560118009301034123397),(1749,16980476083),(1750,116554205831193),(1751,15436030071),(1752,9076622342514455814294),(1753,116010960257179),(1755,549710364806472495737670254724),(1757,292182262275129505533585989652),(1758,103915929854108),(1763,117111478493317),(1765,959382182505652357),(1766,963883583378350217),(1767,89464348029142593159110664),(1768,113643491687329514818035737),(1770,74356870835014338048475289),(1774,93392766430894901254365206),(1775,954875284611965077),(1777,7342691439533838475398),(1778,14430150789),(1781,123615875086319277955923972),(1782,89464347903039054343864345),(1784,1035941177416278183),(1787,128452648465125391567962180),(1788,8412674679794598215812),(1789,126033652970117782307250201),(1790,11363649245956354228265),(1791,810742502202318997),(1794,10920940921525658525704),(1798,17613609726801645310645872814238875652),(1799,15089828501747556081668),(1800,963883583378350231),(1812,556758779173054506858215528194726961496068),(1818,15436030054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2698015 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x134a0b4c3c302d1 0x1cc426d416582ca 0x106e39d841a89a7 0x17c226dc7330b91) (w 0x95410045078e72 0x145e2fa8cc08403 0x28fa297c7371929 0x1c8455145338b66)) (q (w 0x15ce2d98dba8ab3 0xf32023c73b008d 0x9541b843cd8226 0xdc62d983d484ab) (w 0x78a1eac72109ad 0x1cdc71441e38d16 0x112e338844a89af 0xf32067c4e7019d))) (q (q (w 0x1f469043cd8b72 0x173622e8b5e8b93 0x176e22b84870989 0x177e2a987930b99) (w 0x18822f0c6ad19b1 0xa1c17e45ef8c1a 0x1d3456284bd0ab2 0x177a17ec6f90dee)) (q (w 0x1d5430245df851a 0x17c607787690eda 0x17ee1188079033d 0x22f41ce858b0cb1) (w 0x2812302c737104e 0x8ac299832305c6 0x6444a6814905f2 0x28740ec896103aa)))) (q (q (q (w 0x152455e897f151a 0x26cc151808b0cda 0x24cc2d98a0f03ae 0x1ba30dc1210c32) (w 0x8fc48f80a30bc6 0x5340aa84930ade 0xb8c2fc85330b1e 0x283c04589c30aa6)) (q (w 0xfe41158be91416 0x7644b081d5129a 0x269449985b300da 0x1bc0f38a0480df) (w 0x4840ec896103aa 0x287449985b300da 0x24cc2d9806d0c36 0x1c3c1dd406f934a))) (q (q (w 0x18341b940a38e06 0x14cc0a4819086e7 0xb8c2a783cb0456 0x17ec0ea891f129a) (w 0x220c50587cb0546 0x25fc2a985cd0ce2 0x24cc2d9808b0cda 0xb8e50e8a8d141e)) (q (w 0xb8c50281d503cd 0x16cc03689a50242 0x1be03789db1266 0x16cc50783eb03ad) (w 0x16cc037826483ab 0x269449981d51366 0x19c40ee8a0a80df 0x31c20eac3c10cda))))) (q (q (q (q (w 0x276c0ea8a0505e2 0xf040b8812107ee 0x22c336806f12fe 0x1ba0eaca0f00da) (w 0x7da0ebc12105ea 0x32d40e0812f016e 0xdcc47d86b503e6 0xdfc54a876d0292)) (q (w 0xfe441683ff129a 0x1734289888307de 0x8f40eb89db08ba 0x26cc1ab812100de) (w 0x28742a989a503aa 0x2dc1488a04816f 0x1b4090806f047a 0x4be3c089fc816f))) (q (q (w 0x154c19285cf0045 0x21e40a48c8683ab 0x2a342a985cd009e 0x13c0ea89da809f) (w 0x1c944d98a930242 0x2a34036806f134a 0x2dc4b08a1d0c0e 0x78c2918e1083af)) (q (w 0x3ca0eecd9d07ca 0x282c14c888714de 0x16240ea89db03ba 0x2a34392897f0aa6) (w 0x1bc54989b30c0e 0x136c0eb8a0500da 0x269405b8961143a 0x404012406f8242)))) (q (q (q (w 0x35ac0fc8315079e 0xd94319873f063a 0x3ce5058683016f 0xfca027c721009d) (w 0x19c45f41d78eb2 0x1f2c516819f0b1e 0xc520eec88310f2 0x35440dd84af0cba)) (q (w 0x345426288fb00ae 0x15e422b8d2d0386 0x25fc2a9858903ba 0x6ee2a485ef00de) (w 0x241c0eec3730c51 0x8d42e98bde83e7 0x8a43e287c314de 0x18bc03b8347033e))) (q (q (w 0x1a2411f8a0b123e 0x25340dd81f30cda 0x14cc4b0814d03ae 0x154c4c981d900d2) (w 0x2874037836f1386 0x4842a489b3151a 0x512034c9330e42 0x34c4578826b1ade)) (q (w 0x5241ba842f1552 0xef4499836512fe 0x1f2c00f81f88377 0x154c2c9888f09b2) (w 0x1a5403783bd12fe 0x6ec1e78960803f 0x13d455e801f02a2 0x15b43ac80690d2a)))))) (q (q (q (q (q (w 0x26cc546806f12fe 0x7e49981210a92 0x8ac4b081d71299 0x9c2034c933044a) (w 0x211407081df014a 0x67c3e387c90f66 0x247c2988077068e 0x202c409823f10ea)) (q (w 0x270c50785eb0c4e 0x3864c980a58c32 0x67c03b8ccd123d 0x3842bb88830f96) (w 0x152425885531326 0x180c2f989330e42 0x25840eb894d0bfe 0x2874034801f0c0e))) (q (q (w 0xbe2070c06f0242 0x1c14d83491b52 0x1e1de897f03f2 0x2aa407b83ed04d5) (w 0x2bc45b28145085e 0xf3c00180071a62 0x3841de8695157a 0x7c303896103ae)) (q (w 0x28744bf856d00d2 0x152403789b306ca 0x176c2bc40038242 0x20fc5168a6f0b1e) (w 0x247c1a38445107a 0x29ec5dd824507de 0x264c2a4806f0aa6 0x13b417d401f83aa)))) (q (q (q (w 0x115c24283d5087e 0x1e2c04488c7098e 0x163c25e89c5090e 0x28b445a8125026a) (w 0x58443c887f1a02 0x296c2bb814902b6 0x18dc4e185530ada 0x12f46f540e18e42)) (q (w 0x28b45128d9b0b26 0xd1c222883d107e 0x137412283ef123e 0x17ac2f18a7b1776) (w 0x282c31784d301c2 0x264c00f866d0d12 0x181c212822103aa 0x20cc0b3894d12c2))) (q (q (w 0x1c84001818f077e 0x283c2a987590c6e 0xd945468a1d1386 0x12c430c806f1366) (w 0x35aa001c1210a92 0x33cc5c480250e16 0x1a3c36e832b03f2 0x281400fc5f50d5a)) (q (w 0x25fc2a4800301c3 0x264a001c12100de 0x1c57840f7980a 0x181c010896105f2) (w 0x19b4338804f1416 0x2874507808b077a 0x3da027c06f06ca 0x15f20a2c93300d2))))) (q (q (q (q (w 0x8041db8af1024a 0x282c0df873f03f2 0x25fc2c982990292 0x56e1df8365151a) (w 0x8f45d081f91775 0x17cc303896102e2 0x13c0a283bf02b6 0x220c43c87cb145a)) (q (w 0x25fc2a986370b9a 0x4844d98a1d00de 0x3ca027c00313b6 0x16242c982990292) (w 0x3ce4bf85530ada 0x19e42ad81930971 0x2da0adc07d091a 0x37c13d868305f2))) (q (q (w 0x3cc2ff815b1416 0x1f1c4b08a2d10c2 0x264c0a281d90f86 0x270c507856d0b12) (w 0x2a3450e806f12fe 0xc4ed81211366 0x24cc0278a050d5a 0xe2c13c842e8007)) (q (w 0x31c205bc3651712 0x2dc20480f3885e 0xc1df836b1226 0x25fc0278a0509de) (w 0xb7a001c9b300de 0x13c2027c3cf172a 0x1e044fe806f00d2 0x5160018933143a)))) (q (q (q (w 0xcfc05480a51655 0x154c3ac854900d2 0x12c403789c3141e 0x1e044fe81d912c2) (w 0x17cc001893302ae 0x28740a285ff0c06 0x152400f40a58e42 0x1e044fe806f12fe)) (q (w 0x7e0528a05143a 0x111428d834316a1 0x81c06b8777050e 0x1f844848b570406) (w 0x2ba42f58847105a 0x164c52d86f9111e 0x181c11081630836 0x1a644a6816712c2))) (q (q (w 0x154c4c98c2313fa 0x107c54689c3141e 0x63c2588a1d0006 0x2582052c721003e) (w 0x28740ea81690c0e 0x29409784b1151a 0x1c8400f8a1d00de 0x14f429a800e803f)) (q (w 0x2a60fc8222814b 0x15242fa86dd0656 0x1ab461189fd01af 0x1bc00f8a050d1e) (w 0x64c1b8401f92fe 0x28c451686e90296 0x55c2ff8a390f86 0x283c499814500d2))))))) (q (q (q (q (q (q (w 0x107c546806f1386 0x7c4ed8a1d0006 0x1b240fc40698242 0x12042a187950dba) (w 0x18cc06f864704f6 0x21e20a2c6ad0d06 0x247a0a5c88317ce 0x56e296854f1722)) (q (w 0x202437183130151 0x12f412e86a90f22 0x1bf41ae864108be 0x22d44bf89c3141e) (w 0x21fc430867f02b6 0x1aaa054c45d0b9a 0xac702864309fa 0x21c43c7807504c6))) (q (q (w 0xe7a015c67f1006 0x1aec360831f0152 0x1bc57d87770912 0xbf44808121151a) (w 0xac4678a0f0cfe 0xb6443c8a2d06ce 0xc50e841f105a 0x1734441887f116a)) (q (w 0x7c4ed845d0aa6 0x189a015c7591386 0x17cc3038961047a 0x56c50e80690056) (w 0x173443f88610cfe 0x276c090845d0aa6 0x276c00185df003e 0x299c04b402b803e)))) (q (q (q (w 0x1d6422e802b1326 0xc5468a1d00de 0x1a4090801f13b6 0x15dc2f181d28057) (w 0x22340a5815d0af2 0x19e4146816509a6 0x264c4a68a0b091a 0x281416b8d03028a)) (q (w 0x283c2a9856d0056 0x107c546806f12fe 0x7c4ed8a1d0006 0x1962015c0690242) (w 0x19e4146839f187e 0x5144c98a0b091a 0x1bac3908a0505ae 0x15b4034802b0dde))) (q (q (w 0x107c546806f12fe 0x7c4ed8a1d0006 0x92450240038242 0x2aca00fc75905ae) (w 0x55c23a402b8d1e 0x1e943e1406982c6 0xd1c663891e80df 0x2814130881d00eb)) (q (w 0xfe411081db084a 0x1a640b3894d12c2 0x27f44c989db1266 0x16bc2d685b3134a) (w 0x63204bca1d0006 0x289452b863d0d7a 0x20f441f88bb0fa6 0x111405383130d52))))) (q (q (q (q (w 0x10bc1f781f90eca 0x247c1a38d2d1776 0x282c122862f0ce6 0x4d44e288f31a32) (w 0x18dc3908d01024a 0x264c4bf89c3141e 0xd9434c894d0442 0x1b72053c425077e)) (q (w 0x1ab42fa80b70372 0x29c054ca050d1e 0x59c4d98961077e 0x25fc2a9854900d2) (w 0x16b44fe85b31266 0x2a3450e85af13b6 0x25c001858b0292 0x2641228c6680d3))) (q (q (w 0xd1c3ec891f040e 0xddc40e88190676 0xfe40ed8a0504c2 0x8842a48993134a) (w 0x276c4998699129a 0x16b44fe816712c2 0x25e00185af0b66 0x1214281842f0ec9)) (q (w 0x271404484c71a5a 0x34042438125026a 0x15244bf856d014e 0x22631b83bf06ca) (w 0x121c22283a50b31 0x247c26383470133 0xe3c1f78245007e 0x24c09a8af116de)))) (q (q (q (w 0x29e1df83651326 0x29c48980890151 0x2a344bf8553077e 0x1a644a682210a92) (w 0x109404b89db1266 0x27f40b389610c0e 0xc2d785b30b5a 0xaba044c069143a)) (q (w 0x1a241bc8537064e 0x34d41f780988153 0x185c3a987650ed2 0x23cc34480a90c42) (w 0x2a342a9856d0b12 0x1a644a682210a92 0x181c21289db1266 0x16b44fe816712c2))) (q (q (w 0x287400185af0b66 0x365a04cc08900d2 0x97402481b50366 0xaf416086590406) (w 0x12f43c687d10fbe 0x2894414882b0d7e 0x19cc3028b57166e 0x264505828d0c5e)) (q (w 0x2a344c989c3141e 0x1a644a6822100d2 0x109430389db1266 0x16b44fe816712c2) (w 0x287400185af0b66 0x38431b80891366 0x181c212809700ea 0x25fc2a4816712c2)))))) (q (q (q (q (q (w 0x16b44fe85b31266 0x264c00185af13b6 0x2532024c069143a 0x1a61f783f906b2) (w 0x16b44ed8a7b13f9 0x31ba044c0030b5e 0xebc01284e70eaa 0xf5c31a84af075a)) (q (w 0x2469385e505a6 0x10ec55e803f0016 0x1a544b785490046 0x29b44d98a93013a) (w 0x224120894d07f2 0x15b42c4816712c2 0x1242d689fd12fe 0x16cc49985af13b6))) (q (q (w 0x18dc4d287250006 0x25e1fc894c8113 0x2661e083451a5d 0x1c940b380690525) (w 0x22450280991366 0x16b42d789db0092 0x162400185b31266 0xc8c0324069934a)) (q (w 0x1ab402684ae80cb 0x194349896f0a92 0x2a4c1a28cbf028e 0x25341fc8a6d1366) (w 0x1a411e824112c2 0x26943928089140a 0x27f44bf856d0b12 0x276c024809d0b5a)))) (q (q (q (w 0xc2d989330b5e 0x19606a8022809b 0x276c21083c302d2 0x1342c4856d0b5e) (w 0x16b44fe85b31266 0x1a6024897f0006 0x5a403489bf0875 0x15b42c4804d0842)) (q (w 0x27f42d9893312fe 0xc2d789db0b5a 0xa3c50540038092 0x1d5418584668093) (w 0x102c2ae876d17ee 0x96c5ab404d9516 0x1a639d860702c6 0x2264a2811f1335))) (q (q (w 0x276a04cc33d134d 0x16bc499824114f6 0x47c08d894d00da 0x1b60908003134a) (w 0x48400181050099 0x524053404d80da 0xe3c58f8d0104fe 0x1112053c3bf06ca)) (q (w 0x211c40480a987f6 0xa2c143888f0f22 0x58c034835d0b26 0x109405389b30836) (w 0x1d44b086070442 0x154c4ed81670a92 0x283c0908619020a 0xc6c03689931386))))) (q (q (q (q (w 0x2534086811d022a 0x2a3450e8003009a 0x38611e856e81ab 0xefc1b288f90359) (w 0x1f740a481631366 0x25843038221084a 0x48408280d501c2 0xc6c4a6806d140a)) (q (w 0x2a3450e8003009a 0x88421280a681ab 0x80a053c6071366 0x28c43ef883d017e) (w 0x112205fc2211056 0x247c10385990182 0x20f412287d9145a 0x20241fd844514f6))) (q (q (w 0xa34143835d0f22 0x2fc5ab85bb0516 0x270c507822100ea 0x58c30389db1326) (w 0x2a340538075885a 0x276c0828549143a 0x16bc30c816712c2 0x1b4090855301aa)) (q (w 0x43408e81150636 0x136001804d129a 0x2692053c23903b9 0x24cc18d811b1a06) (w 0x48205fc04d0006 0x2da060c0bf01c2 0x244c1df832b03f2 0x240c2a489b30dba)))) (q (q (q (w 0x276c03a868f0bea 0x340c4a686ad12fe 0x3ca03aca8d143a 0xd941b58b1f1226) (w 0x1a205bc97f077e 0x282c05b89b3051a 0x287403a84b1028a 0x340c4a6811d021a)) (q (w 0xc08285530ada 0x1344c9897f0242 0x1b40608961017e 0x474086807480d3) (w 0xc2a98d03129a 0x258405f804d0242 0x1a42d7806d0182 0x1a63e58cde809b))) (q (q (w 0x7e41cb829b05a9 0x2582036cd310806 0x2a4c09084db01c2 0xc08d8933009a) (w 0x1b6c3134075943a 0xa8c48984951b52 0x9044bf82bf03c6 0x281413381a8816f)) (q (w 0x350c05b8a0b0ce2 0x2ccc4ed866d12fe 0x1b2417640b78482 0xafc35a802905d2) (w 0x281425486711416 0x25fc14883ff00e2 0x90459989db0cda 0x258426d8a1c8053)))))))) (q (q (q (q (q (q (q (w 0x162405b89b30052 0x253403a8a0f0116 0x4140268121023e 0x2694001811b1266) (w 0xef402889b28053 0x134159875914ce 0xa40908619141e 0xc08284c880a3)) (q (w 0x192038c0510052 0x276c0b4809d00da 0x82032c2d712fe 0x7c10889b30292) (w 0x282c22e8a1d151a 0x48402880650ce2 0x16242b681050cda 0xb5c5028a0f0116))) (q (q (w 0xc038831b009a 0x47c102401f8052 0x27f4159800310fa 0x24cc2d789db0b5a) (w 0x86026801f0b66 0x2694017866d00c9 0x2ccc120894d023e 0x24cc4fe89db0042)) (q (w 0x7c2d985ad0b5e 0xc082804d141e 0x794001c56d0b12 0x86001877f003f) (w 0xc000877f0bd9 0x35ac18a85e08053 0x2832017c73f0c66 0x275a026c9970cee)))) (q (q (q (w 0xa4356802f01ae 0xf24000866d0bd2 0xbe0108003078e 0x1a044ef85f503c9) (w 0x43368123132e 0x14635686330006 0xa401783bf0efe 0x10545e9402f8006)) (q (w 0x1202032c7030ea6 0x1b84036c4bf09fe 0x5bc33082ab15fe 0x1c0c3aa80250d92) (w 0xf146b583831712 0x37c323803f005e 0x17a4336856d0c66 0xa435680030002))) (q (q (w 0xbc3bf804c805f 0xa2017c0030002 0x1a044e9405180a2 0x1943b24071931a) (w 0x144323814508da 0x19b42b6804d0c66 0x1ab400180010bd2 0x37a014c0210052)) (q (w 0xa2026c6331a96 0x24da014c0030efe 0x269c04c811b0d32 0x1f2c220819880a3) (w 0x1772032c88f0bf2 0x1c442378bd3038a 0x30dc33384cb004a 0x164c2ca85f3090e))))) (q (q (q (q (w 0x24dc44b809500ca 0xde40a4817b0302 0xa8c0c883f7062a 0x16c439685530e7e) (w 0xa42a48abd130a 0x19600180010cda 0x1d60ea850f126d 0x20421c84411469)) (q (w 0x17cc055893702ae 0x7f403289b700ea 0xacc2d8871d0e5a 0xc000867b0052) (w 0x7542b9893680cb 0x144032896519b6 0x28244e089a70a92 0xa438e80010e5a))) (q (q (w 0x7e00f80030b62 0x146504866f1419 0x1dfc0018001003e 0x1ab415f401f8006) (w 0xa401081e707ea 0x93c0f34065803e 0xfd44ef85f50692 0x1940108a0d0cea)) (q (w 0xc0008029003e 0x9200fc0030efe 0x17da032c1f9178a 0x152455e80650692) (w 0xc000866d1382 0x2614010801f0052 0x402880030efe 0xe001877f0006)))) (q (q (q (w 0x1b2469d8dcd05d9 0x13bc001402185d2 0x1da2001c029003e 0x544520401f8e16) (w 0x2894223402981ba 0x66203ac2611522 0x165c0cc40819482 0x2ae01d85868117)) (q (w 0x1a142388acf05ba 0x13453f40b78c66 0x1fda026c6830d5a 0x1b2437240bf8f5e) (w 0x248c2a58d0a8183 0x356500896513be 0x35e35b84770c99 0x23ea06ec3290049))) (q (q (w 0x3ce38687530faa 0x329426785610801 0x250a04ac473012a 0x302086c45508a2) (w 0x3062f883510a9e 0x1f5208ec4ff0905 0x369a090c6b319f2 0x2dc50281238e46)) (q (w 0x1f242e480b793b6 0xd5c413882b1522 0x5164c9800313ce 0x2da0a3c37f1439) (w 0x209c0a28a910b6e 0x279c1ab8157028e 0x202205bc9930006 0x37340504145930e)))))) (q (q (q (q (q (w 0x230436d86d305a2 0x2e9a0a3c68b0c4e 0x90c65a414b8b72 0x5400c844e82b7) (w 0x57623e847709d6 0xa2400c84530b09 0x5962758015001e 0x59e035848f144d)) (q (w 0x5a63a9856115bd 0x3020bdc23119bd 0x1e44cb89230d16 0x7fa060c98500fa) (w 0x3920c6c3c102d6 0x3c08640e5818a 0x234c2a184eb002a 0x1a2c53d862b0a3e))) (q (q (w 0x12cc2e5410d831a 0xa8c1e0810d0c12 0x15fa086c73f0d16 0x13ac0c6c453089e) (w 0x150c00a800f0032 0x29ec315851f11a6 0x23c4082896c8323 0x2b241bb419380ea)) (q (w 0x6e62b0857e8353 0xa43e28a9114a1 0xdea014c1130772 0x28b42c98a450dda) (w 0x6643e287c31522 0xdec2a88bd68377 0x2e1a0dfca450b26 0x16ea0eac5510df6)))) (q (q (q (w 0x75e1ab816315fa 0x1d0a0ecc1051ab9 0x276a0edc5071b46 0x3220eec91f00f2) (w 0xc0c37141df80ae 0x1bd441241e38d6a 0x1da20ddc1bb0332 0x28c1aa8dab01b2)) (q (w 0x12ea06cc7230776 0x1d4c0ae41e5952e 0x3662078cc7101e2 0x289c04580730212) (w 0x234c5e9408b82ce 0x18ac53d851f0a86 0x161422b88e08213 0x43a0b3c70d0d52))) (q (q (w 0x64c6fe870d0dfa 0x1da2087c261144a 0x43c1f7876d02ce 0x43e5128075020a) (w 0x43a0b3c70d0afd 0x64e47788e50f46 0x4144708cc506ed 0x1d942c084570d52)) (q (w 0x9843a985610372 0x24940c98dd08373 0x1d0a0f3c5e912ea 0x41403f41f39812) (w 0x37fc2c2407f8b0a 0x1dfc50041ff8c9a 0x3094108c9fd040b 0x6440d285808453))))) (q (q (q (q (w 0x6e450442358792 0x9262f683ef132e 0x5400780190319 0xec43838234831b) (w 0x18bc661828501b2 0x237c50689b70d86 0x248c37283470d12 0x36f4170895106a6)) (q (w 0x9142938dc712ca 0x24dc4ef823d0482 0x16e42da81090c42 0x14e439681930e86) (w 0x28242f6899704c2 0x1acc35a8249031a 0x78a06cc9a10d52 0x103c5e9818d8a4e))) (q (q (w 0x904235854914c2 0x4242bf893713be 0x64c3a185b90b6a 0x17b438687550ea6) (w 0x1cb43b289971412 0x9040c841099342 0xbac4b3840f03ce 0x1cb408486b501b2)) (q (w 0x1134114877f1342 0x17c07a845481b3 0xf7c0768d4515ce 0x29b420782e11366) (w 0x17bc08281ef12c2 0x152453d8581194a 0x19fc33989db1416 0x8a42b082350372)))) (q (q (q (w 0x2694391899307de 0x43a084c6b50ec6 0x34aa087c7231522 0x86c4b0891f084a) (w 0x6e60c880e1048a 0x52420a814b0331 0x2dc4d980ed0e7e 0xa3c31f8a0b0c5a)) (q (w 0x8ac1bb881f116a 0xfbc170894d0226 0x264c4d282610e46 0x19c0a58d92816f) (w 0x247c12180eb14f6 0x81c19d8347017a 0x10941128151088a 0x2dc05389610c0e))) (q (q (w 0x1f6c0dc83c91266 0xfbc087883f0f8a 0x2de29c89a51326 0x133419380e306a5) (w 0x29ec1bc849b0a6e 0x19fc33989db1416 0x23ec29c80b70cda 0x1aa435986b50212)) (q (w 0x1a5a05bc9930452 0xcec37186e70d92 0x264c4ed807d0586 0x23ec2a180f301d7) (w 0x2922076c7650ea6 0x14e40758a7b03de 0x25fc207802501da 0x1ff43b2875504c2))))))) (q (q (q (q (q (q (w 0x43c41f81b91266 0x264c50e89a5140a 0x52c07b40eb87de 0x63407940ed93b6) (w 0x8ac076854914c2 0x3ac206894d0226 0x20fc3e281b91266 0x26944c983ef021e)) (q (w 0x3ae3b28a1d140a 0x276c505841501e5 0x1c2c075867f0ce6 0x287405b87650e06) (w 0x8a406c8993140a 0x22e41fc823a816f 0x225c47089510086 0x414093845719c6))) (q (q (w 0x16042bf8ca5126e 0x64c18987430b72 0x285c50485ed004a 0x269c4e58997130a) (w 0x6e206cc77f1342 0x12204bcce3012e 0x3b440f8415116a 0xfe4089822b06ee)) (q (w 0x1264c982610e46 0x276c0a5807d1b25 0x247c03b819481d7 0x29ec2c08243020a) (w 0x2584112815101d6 0x24cc024894d014e 0x264c41f87c5012e 0x9344ed40498a72)))) (q (q (q (w 0xa3c336867f1416 0x9840248a25021e 0x281450e88fb0e46 0x1d4c06c8993134a) (w 0x1ad4381870d0eaa 0x7c54686a90d66 0x8a405b876d0ed2 0x248c12281908093)) (q (w 0x12e403e807b126e 0x1e8c431807f08ae 0x16d43a188ef11da 0x28344ef871f091a) (w 0x1344eb89a7132e 0x1dfc638870d1932 0x111453b846280ff 0xecc21282271366))) (q (q (w 0xd2c1948961123e 0x1b8c053833b064e 0x57423b86cb0a72 0xfbc20781ff004a) (w 0x25e4d2899312fe 0x14e40f185270c41 0x25c18380d711f6 0x8d403f8a1d1416)) (q (w 0x1c2c38687550ea6 0x1346d58a8d0e06 0x1243568c7114fe 0x86c0ec40498452) (w 0x202026ca7b0b02 0x110a03fc607043a 0x211c41e88b91462 0xd1c0b1841d088a))))) (q (q (q (q (w 0x17b449189650e36 0x115c1f786a91412 0x292410d8245047a 0x4e40c8858719ca) (w 0x1dfc4cb89370e5a 0x3492040c2290092 0x25e1df8c83007e 0x29642c38715136e)) (q (w 0x2043bf89370272 0x1c5402640818092 0x67403e89df18c2 0x357447781050f96) (w 0x2544115871b19e2 0xf1c4cb8a090bda 0x1cb4523839502ae 0x112026c5b9031e))) (q (q (w 0x6742c9807d0be6 0x34c3098218808b 0x25941e7861d014f 0x1d94022814902a2) (w 0x1c342a885611b66 0x352022c2e9130a 0x13e40cf807d00ee 0x28b40228581020a)) (q (w 0x1d0c47788e30f96 0x25444db822b00ca 0x1c6c4cb89850bda 0x34b4523804d1412) (w 0xec2022c5b90e5a 0x112026c0a3188a 0x8a461280810efe 0xa1410f40458092)))) (q (q (q (w 0x26ca040c163073a 0x18842908081012e 0x20f429c86cb1462 0x287421281b911f6) (w 0x1c442b083ef0d66 0x161c4b087070e2a 0x38452c8ce51492 0x25fc03289930272)) (q (w 0xad44bd40819a5a 0x31845e4838e812f 0x29242c387150d66 0xae404b40b78b02) (w 0x17fc22286fd06ba 0xe841ce86e90c06 0x28945188d59108a 0x33dc3e287c30f92))) (q (q (w 0x25e20f81570456 0xd2c04280c701cd 0xd6c3ea8373048e 0x39a06ac5490afe) (w 0x34406bc34b010a 0x2ec1b988fb048e 0x1c342b087650d66 0x152453d8a6101aa)) (q (w 0x5044e280970296 0xfbc05b8105025a 0x270c1e389b31776 0x1941898a051326) (w 0x25344998d2d12fe 0x20450e8a8d148e 0x38140da8808812f 0x28b43c68203130e)))))) (q (q (q (q (q (w 0x3ac3e187c70fb2 0x270c303842502a2 0x1f433f822b141e 0x10640a240b793b6) (w 0x247c1a384450eea 0x1e34422823f1c0a 0x1f1c3e48627145a 0x13540ce852d0f86)) (q (w 0x1f433f8a0f1386 0xad437681d481a3 0xf4c3b884450532 0x22ec70288b30896) (w 0x211c4018a25145a 0x2c1c432885f10ba 0xc743cb8a0b091a 0x3440a4814d02aa))) (q (q (w 0xfbc05b896106e6 0x120c00e803f17b6 0x8ac1898a0f1386 0x281433f845706ca) (w 0x24cc4c989db00fa 0x19c1ad80e6803b 0x161c12385290676 0x29ec53084451b26)) (q (w 0x223c05b88470f96 0x54403f85930222 0x8ac4b08607084a 0x34629c894d1266) (w 0x12b402083831701 0xbe40c080b9013e 0x29c11f852b003a 0xf3c1ff80d314c2)))) (q (q (q (w 0x264c2c480d106e6 0x2a34189894d140a 0x25c1b28081143a 0xba45238db30aa2) (w 0x1b2c29c876907de 0x1c343b286b311f6 0x25fc03285810ac2 0x1241148d2d008a)) (q (w 0x91c29480d6803b 0x188447a81c306b6 0x740a585870a3e 0x1d9435988fb0a72) (w 0x291c2c0870d0ac2 0x24cc696897f00ca 0x11402482290102 0x98c2308640803b))) (q (q (w 0x27e4ed80b70cfe 0x2de53d80d514c1 0x1fc37686fb013d 0xbe4026407f82a2) (w 0x1fa026c97f079e 0x3b43e28a250296 0x32203fc22b1326 0xd2c04287650d66)) (q (w 0x2dc123870d0ac2 0x258403f854914f6 0x5044e282a7009a 0x25c00e8105025a) (w 0x2044998a8d143a 0x28144a680650626 0x34b4523804512fe 0x219200ec0490452))))) (q (q (q (q (w 0xf1c25c80a31606 0x2834022c38f091a 0xc9c19486830c8a 0x14e436586e30dba) (w 0x24dc2c2845702ba 0x1c3464c89df14b2 0x283422b8514809b 0x67c06f8bb50f8e)) (q (w 0x1f402681050712 0x1942dc822b0d02 0x265c4c2893713be 0x1ab46d58d2d0c62) (w 0x326452c8a7f0ea6 0x743bf8c710e1a 0x282a026c2290092 0x19b43418645008a))) (q (q (w 0x1b8c36e83270652 0x115c0ae85390d96 0x276c03e814b0b0a 0x296449989931932) (w 0x19b428a40458e1a 0x19243e38a0b08ae 0xe2407680df176a 0x52c03e8045020a)) (q (w 0x24cc4ed80650456 0x1344bf8993129a 0x1c343a98a591932 0x31c453f8dab0e16) (w 0x8a4696801d0d5a 0x9200ec049148e 0x1d541e883971a0e 0x11634886ad0e16)))) (q (q (q (w 0x12602885f71381 0x1362dc85b51251 0x234c52486b302c9 0x23944e0874280ff) (w 0x1fc08283fd1522 0x2684469831707de 0x75c4b240818e5a 0x17cc17a8325090e)) (q (w 0x206040893714c2 0x15841fc8bd714d9 0x11ac5e9895112ca 0x644120823d0046) (w 0x2042da89df126e 0x1882011c9a71342 0x2f4c30b80818a86 0x2160c8823d11a6))) (q (q (w 0x26dc086837d095d 0xc946e38abd0506 0x24dc04285490d2a 0x2f4a011c5890046) (w 0x1e46c940858242 0x3042468a0c812f 0x27e6c989510b22 0x18344b283cd02a2)) (q (w 0x28b447787cb0be6 0x1cb42dc874311c6 0x259404b89228183 0xf8420781c102b6) (w 0x1da435a80c10bba 0x269c3a985610eca 0x16e43a188ef0f96 0x112c50640978e5a))))))))) (q (q (q (q (q (q (q (q (w 0x35f4371868b0d76 0x1d943aa83970183 0x25c5e986b30a86 0x27043a188e31176) (w 0x26843968a0913be 0x6ea04bc0230b72 0x25941f7810502a2 0x15842f787690b02)) (q (w 0x17cc4d380850ea6 0x152453d8a610436 0x261401185b9012e 0x2c0968d888047) (w 0x4e403f4085838e 0x18bc6ca83a280ff 0x161422b863d0dfa 0x4140888107008e))) (q (q (w 0x20b40ab8d5d033a 0x239451288ef0f96 0x1cb43a188e3145a 0x9c0cf40478e36) (w 0x120c2c281050712 0x26dc1b083bd0536 0x1d943b486a9008e 0xacc27187530ac2)) (q (w 0x25444e583490626 0x1d0c47787cb148e 0x1cb44ef85b51382 0x302013ca090e36) (w 0x9c5e986b30a86 0x8ac3a188e31176 0x1c6c2da807f126e 0x28244ef89c112a2)))) (q (q (q (w 0x1941a48a470e5a 0x41427c40279a5a 0x29642c08965126e 0x1242b085ef0e36) (w 0x1a546be8bd31412 0x1941a480270a92 0x8e01189851a5a 0x1142013c73f186d)) (q (w 0x160409381a50862 0x371c30b82830ac2 0x8a023c23d064a 0x1fcc46840238efe) (w 0x22cc6a7831f08d2 0x2834317848d0896 0x58c0b089b7021a 0x1e8c51688bb037e))) (q (q (w 0x16d43a188ef11c6 0x27044d385f307f2 0x2544504898513be 0x8f4120862112ca) (w 0x1cb415985890322 0x1264d085390a16 0x25940a88029013d 0x248a03fc5f30c26)) (q (w 0x364c4a8807902b6 0x1d0c47787cb079a 0x44c2fd40978e5a 0x8e411f89511246) (w 0x1fc460809712ca 0x23bc47187cb145a 0x277c4e089a70e86 0x13449b89a10e5a))))) (q (q (q (q (w 0x26ec24140498092 0x4e41e185870e2a 0x77c256407f94b2 0x17444c340978a56) (w 0x23444058e0f09ae 0x116c23488cf11ae 0x18f42ad8a5708c2 0x238c5128a2d1176)) (q (w 0x18bc246874311ca 0x277c49b8a0d0e36 0x1a2c5048a171396 0x1b8c37286a90cda) (w 0x19418983490d96 0x34b429c850b0e5a 0x12403f8985009a 0x3bc123404989be))) (q (q (w 0xd241a88223009b 0x14844c281e1064a 0x29ec53081c30a4e 0x32946fc40498092) (w 0x6dc0d98da0813f 0x80c230845b0096 0x28943b9863d040e 0x221c6af852f0fc2)) (q (w 0x2b040a8821d111e 0x306246862f0c0e 0x8e011877f0091 0x234c30b808111f5) (w 0x234c30b404981c2 0x28c4d940c98b12 0xcc4297814902ae 0x1b3c317848d066a)))) (q (q (q (w 0x1aec336868b1416 0x1d541cb86e30dce 0xdcc35985430eca 0x28144bf85f30192) (w 0x124499814b13b6 0x9c4d940a38b12 0x121c2468d591416 0x1e46c98a270f86)) (q (w 0x25342f8815b123e 0x181c21281510052 0x103a013c97f044a 0x1d943b483e10d6a) (w 0x3263a985610bba 0x2af40f1868b0d9d 0x1d946de8755004a 0x23ec35985430eda))) (q (q (w 0x23ea064c97f0192 0x3240b482391b1e 0x2694051802712c2 0x52c50e8a8d13b6) (w 0x9e2c480491266 0x1fdc03c8bcd032d 0x31540748295123e 0x81c37780bd0096)) (q (w 0x20b43e587e10182 0x357c297888f0d7a 0x282c317848d1582 0x270c159866d0d16) (w 0x10944a6822b141e 0x123429740bd82a2 0x8a401180a28193 0x2142ee40a3803a)))))) (q (q (q (q (q (w 0x21647d87530ac2 0x1aec505862f0191 0x35f4371866d0d16 0x54404286b30a86) (w 0x276c50289610c0e 0xd241748a470296 0x216696897f00ca 0x1e44d9815703c9)) (q (w 0x153c36c891f000e 0x107c51940c98a5a 0xa1414d89b302ae 0x83448f833900f2) (w 0x282a068c23f0416 0x356243848d05da 0x282c0108383028d 0x3245198671050a))) (q (q (w 0x26cc06a8157083e 0x1b6448f800700f2 0x16240688627196a 0xd24174814b13b6) (w 0x86696897f00ca 0x247c0ab80691189 0x26cc3178671092e 0x189c0038a0b047e)) (q (w 0x1aec36986d10d92 0x17743b287690042 0x52c4ed87530ac2 0x8ac696897f00ca) (w 0x2d2003ca47129a 0x12e422b85091b96 0x125c03c88c310c6 0x282c48f862f091a)))) (q (q (q (w 0x1a2c38686bb047e 0x1d9437186270cda 0x23ec35985431afa 0xd240518085000e) (w 0x9c5238d2d00ca 0x287402489330296 0x28144bf858913b6 0x1e00e82290046)) (q (w 0x441a8809b1835 0x11c6de8143048e 0x2712010c1ef0a92 0x19452c812d016e) (w 0x16040f780bb0042 0x1acc47d83730ac2 0x3cc04a8abd0eca 0x29ec26c869514c2))) (q (q (w 0x25fc2c480070a92 0x1e00e82290046 0x13cc0a48b971185 0x26cc54983b3076a) (w 0x282c46f848d0043 0x9e37286610676 0x282c2468a4b0041 0x1ad417080270d16)) (q (w 0x154438887650ed2 0x2534383870d0e2a 0x28140c88241013e 0x22a010c9a513b6) (w 0x282c2468d5f03ae 0xc4c1a486e50d16 0x894014894d0be2 0x84499814b02a2))))) (q (q (q (q (w 0x184c293852112c2 0x28144e182b30be6 0x26944ed853909be 0x18844bf8a1d151a) (w 0x8a401180070a72 0x2fc6a74021803a 0x3154103804b0186 0x20b43f087d101b6)) (q (w 0x1bbc447888b048e 0x30456080bd1abe 0x184c4b0842502a2 0x283c4e182b30be6) (w 0x8ac29c850b09be 0x2fa43368933129a 0x1a2c505848d0c5e 0x137c0668096804f))) (q (q (w 0x1dc45a4402989ce 0x55c0ce8a270f86 0x18405383cf1366 0x34c068852b095a) (w 0xa448f824700f2 0x123450e80271182 0x19b434586a91416 0x8ac0a586e50dc6)) (q (w 0x24cc18983490d96 0x34b403f8065129a 0x16244ed8021148e 0x740118a0512fe) (w 0x8a4003853909be 0xd241a8804c8043 0x149c29081e1064a 0x29ec26c8a610386)))) (q (q (q (w 0x8c4bf80070042 0x3c2003c229003a 0x1c1fa8c71008a 0x3d40a14007803a) (w 0x86386809e803b 0x8e4f3877f13d5 0x192003c003000e 0xd2c01240279a5a)) (q (w 0x1160b387688053 0x11e506867513bd 0x9a024c7c1126d 0x1562025c2eb05d2) (w 0x19fc22e8b3d0dfe 0x1dfc507406584c2 0x1fe5f8874280d3 0x2eb2042c45d0f3d))) (q (q (w 0x1a450b408b8d8e 0x2561438e0c80d3 0x1d0a04bc1790775 0x26e38f83f9087a) (w 0x198c3308063055d 0x1c0c3848b8480c7 0x29e39a8cc88147 0x3f41f081eb038d)) (q (w 0x2ee3b480b78412 0x279c05ec54911a5 0x18bc3548b1a817f 0x282c390845d0ce2) (w 0x1cf42438a050eca 0x34442d18dad18e2 0x2ad4530820913b6 0x2fc2b6800313e6))))))) (q (q (q (q (q (q (w 0x188429687531266 0x7ca05fc625047a 0x34442d18727090e 0x25dc4e48ab50412) (w 0x245c4f080791b5a 0x234c4e78c711256 0x2fc003852d0ea6 0x1884312823d047e)) (q (w 0x27da060c6210a92 0x19ec03f40c38e52 0x25cc4f7811500f2 0x1c744a4892d13a2) (w 0xce400980248193 0x168c39e8df10956 0x2462066c4e71a22 0x1b4c06680c30192))) (q (q (w 0x82c5308c710db6 0x1c0e28209041a 0x86c11c823d017e 0x189411f80bd0182) (w 0x1d943b4830f0c42 0x31c406440c38ea6 0x24644fb87290a92 0x1c3a980c3156a)) (q (w 0x86c11c823d017e 0x189411f80bd0182 0xbac0e340bd8c42 0x152c1238624817f) (w 0x4425540c18c42 0xf8405b81c70b46 0x270404d40c38ed2 0x1dfc4a88099134e)))) (q (q (q (w 0x22455f899a8133 0x262044c9ab162a 0x96404485bd0bfa 0x18c6a380410566) (w 0x2e436c86d309d2 0x1db417582e90096 0x6840d181c7003e 0x52407e80b702f2)) (q (w 0x30c39e8d11199e 0x90405e8565156a 0x18941228c7108fe 0x138c3a984e70c42) (w 0x27da020ca610ada 0xc02080898efe 0x46c394807e8083 0x26744fb80790cf6))) (q (q (w 0x246449689d113de 0x33a455a40798e3a 0x1e204cc7530c4a 0x2a2c04c89730006) (w 0x2f4312821b048e 0x31c40208a610ada 0x106310854f0ea6 0x1e62e085bd1251)) (q (w 0x30c39e80bb1a21 0x2f4312875309ce 0x27cc04cc099156a 0x18842a480410006) (w 0xd5c2c6837e8083 0x1c4f040b79366 0x17741f081e88173 0x2e43a985610b02))))) (q (q (q (q (w 0x18943a980990ed2 0x18842a48041017a 0x26600b80be8083 0x33ea05cc4990b41) (w 0x26a42bc40bb8c1e 0x17046d689da817b 0x11745f940bf8ada 0x2e630780b88187)) (q (w 0x15046d286a508a5 0x1d0429a84990172 0x1aa457240c98c1e 0x29bc512876d0af2) (w 0x251410e8958819b 0x23bc3e5819b00fa 0x318a068c7431aba 0xa5c2a640d38c1e))) (q (q (w 0x640078305089e 0x1d046b140d5802a 0x27c400189e481af 0x147400a84aa81b3) (w 0x106305804081b7 0x2ef2070c5c11ab9 0x3ae3b280e98e06 0x113a076c5c10e85)) (q (w 0x203a077c18702fe 0x114c2d040f1827e 0x1df444940f388a2 0x3f63bf889681ef) (w 0xd1c03d87ff0585 0x19437d85cc820f 0x94c12b86668213 0x25c439e849d021b)))) (q (q (q (w 0x44635680de821f 0xc62090c77f1309 0x51612b82530026 0x51e288848b0969) (w 0x1932090c12112fd 0x19dc3a1414b8d6e 0x9443478ace829b 0x94459c415184ae)) (q (w 0x46c084415584ae 0x2ab431e41098b7e 0x5860b98ab082af 0x42e08581190f2d) (w 0x33e309823d019d 0x333a08cc60f199d 0x1c50d41638c16 0x49409a889a82cb))) (q (q (w 0x5ac0ba889a82cf 0xc4408f8ab882d3 0x2cf20c0ca6f1522 0x22a0c6c9b706ae) (w 0xfc05541918946 0x64e35786468157 0x65e0be8183112d 0x66601f803b0b05)) (q (w 0x44c136814f1bb9 0x18cc15289968337 0x277c33680470d02 0x1c9c6248dae808f) (w 0x182c0ae857e833b 0x225a0d0c55f0c1e 0x1a04023899704ee 0x343c4f5404793be)))))) (q (q (q (q (q (w 0x6ce53f89e2834b 0x36da0dbca1d0712 0x7400885a30a3a 0x189431081ef0286) (w 0x28020dcc9850342 0x6cc0dc81bb984a 0x28744f581b70076 0x170c04d41b3834a)) (q (w 0x67469481a11402 0x31c44f1409b8abe 0x170c50081a119ce 0x9b454888e507b2) (w 0x225c4a8809b136e 0x35d43e08133008e 0x41401d81b3024e 0x277c50e825913d6))) (q (q (w 0x27ac2af8581034a 0x11e0bf8bd48077 0x26e39e84a316a9 0x277c08285c701a1) (w 0x157c3ea858101e2 0x29c46fc40d18292 0x24dc2fe80d117a6 0x35d40cb80470502)) (q (w 0x3094500809b0156 0x17b4504871b0abe 0x341444b40ab932e 0x160407880f5038e) (w 0x6960cb855f0c16 0x16403b80e71245 0x225c58e82ff061a 0x15fc07a84570906)))) (q (q (q (w 0x24dc504855f0b02 0x183c02389b71aea 0xc0406881a517a6 0xa0413f893705ce) (w 0x1c6c12c8d75032e 0x265c2f68bb71412 0x6640558daf141a 0x2c72023c1bb0abe)) (q (w 0x1d044ef89b700fa 0x31442d2849f141a 0x1fa02cc9850b46 0x277c03bc07d0b8e) (w 0x259416d821d0faa 0x16430786110c16 0x4b44a88897033a 0x9640828049027e))) (q (q (w 0x265c504871b0abe 0xa041b784570bda 0x30945008c43007e 0x27ac01d8a1d008e) (w 0x11e4f5855f0b02 0x28346d7862f11d5 0xa8c21140598e36 0xb94173819b136e)) (q (w 0x269c141893712a2 0x3134093812b01f2 0x1cf42d384a7112e 0xfc2af8259130a) (w 0x162055c965101e 0x964055805980a2 0xa5a055c4571412 0x277c500846b0c16))))) (q (q (q (q (w 0x3464c285c70b8a 0x1241e08ab71679 0x196414280d1126e 0x1d042d385a5090e) (w 0x203c082803f0abe 0x22ec6d789eb008e 0x283431786411162 0x282438d845704b2)) (q (w 0xb6a07cca1d0076 0x11ac24f85a9171e 0x171444b89df1402 0x269c024812d0b8e) (w 0x27ac50e880f007e 0x3e4317818c8093 0x115c5048259141a 0x27ac01d880f020a))) (q (q (w 0x49c49b40498092 0x169c25380d1112e 0x157c4c2873d18a2 0x344028804881a3) (w 0x203c01f80ab0093 0x27ac50e803b008e 0x16602c8a088157 0x27ac01d8049101d)) (q (w 0x6ea024ca1d007e 0x12402c8c510c22 0x115c12c89850156 0x12650e803b007e) (w 0x92c337862f1679 0x202451887f31822 0x109c215881905de 0x2afc13683570506)))) (q (q (q (w 0x280202cc25906de 0x171c2e289df12de 0x414504871b1aba 0x1b5c05040ab901e) (w 0x270402882d5099a 0x254410e80ab0cda 0x1644d3813f070e 0x10c030805f00a6)) (q (w 0x17f449b8965112e 0x35d40cb80f5136e 0x414024814901de 0x261422b803f101e) (w 0x282450e89eb142e 0x310c02382b30076 0x1c4f1403b93d6 0xee50e803b13ee))) (q (q (w 0x15e41f786fb02ad 0x1c945378a251bf6 0x11e3058d108087 0x161a024c49d0a99) (w 0x18446db40598266 0xa5c24c800e8157 0x3be23b858681a3 0x15ea07cc07d0459)) (q (w 0x5f407941338a8e 0x2cc2079cc510306 0x12e209fc741030a 0xd7404a41578922) (w 0x54c145806e812b 0x1be37986ff165a 0x16aa0bec73d0321 0x1e420c1c1850e82)))))))) (q (q (q (w 0x26920c6c07300d6 0x121c32a4191889a 0x5f6341817c8333 0xeda0cdc4a71979) (w 0x6763a0836d02fe 0x17720d2c137175d 0x12020d9c57f1bc6 0x20ea01cc0390a0a)) (q (w 0x3720dbc17502d6 0x188a06ec3dd0606 0x1e720dcc73f0942 0x6ee1b2838d0756) (w 0xaa45b583350775 0x2d3c25441bf8e7e 0x24ec29181c18032 0x15a42b380110c66))) (q (w 0xf741d4838c8387 0x105400c41c586ca 0x19242818481038f 0x4045ce83830c96) (w 0x1c3400586330e7e 0x15a407f85670ac6 0x17 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,16979255381),(2,129757876101316),(3,2072663),(5,4706091025564125938766137196454035),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,6641530511650326749316),(15,16980402364),(16,1130528865091420360),(17,1736788),(18,102266259734690),(19,139100369043618),(20,837766849014022289),(21,1139541562978074825),(23,1139512421825306709),(28,116561655931021),(29,11073994836),(32,139103322202327),(33,567633026969112744288603105815046717120532),(34,139102516707516),(35,1108009218089869462),(36,1040455223410761924),(37,16980074677),(38,626454788043575819639310188688),(39,4503148070054836992469201363058833),(40,1035953267077488745),(44,117111142981785),(46,1035941177416278159),(49,609138438975003871658447847592),(50,250093509865237177021342490644),(52,107),(54,954878033323925636),(55,26599430438758599270539271),(56,8265042157314450989152),(58,126039851215756278637076500),(59,2454463750953809491419386186244116),(60,900803496478711893),(63,2454463750953809558968432324673544),(64,15101313229),(66,107598678072269438676803657),(68,14362288214),(69,9076843046387611984070),(71,923348437818286213),(74,2150098842696874520912291057254404),(75,74356870862035935812698265),(76,89620802142363),(77,1040455223410835663),(79,1026937827123364040),(80,1071984270166769830),(81,9113547359708362563741),(82,1013429776953188485),(83,11437553313092724842521),(84,11806195456742309232669),(85,4564074537305577696359785356640388),(91,55010810805939037760888854),(92,9076811512392852299977),(93,123709488226505),(94,6896583826350422160251393971732500),(95,109957136162841),(96,8302034742798097547416),(97,881448370804924730888380129353),(100,70125999540869394259697826),(102,69291141195418981205177688557993099284),(103,8301967165713808564359),(104,8043748802220925706402),(105,1013428127551529120),(106,557138912068617926376649146470),(107,968389381894627481),(108,9335034403677772824780),(109,8486484173537817460935),(110,105016045478050),(111,129757876101284),(112,2454463750953809545457633442578452),(114,62870046294216368882516103),(116,138003139313814),(117,1139540462526840982),(118,113643491687329514818019353),(119,125908377247892),(120,118211795656861),(121,74357461301979073706451076),(123,1134987379439861887),(124,29319587400947447055491097),(126,80273342496889),(128,5071174397523272421231499501068471),(131,257513593355233567821487407121),(132,102762421292392473237463065),(133,14942245541958624911366),(134,1108013067185733795),(135,1044962120633180246),(136,139103724937380),(139,609136625549358421578226122914),(140,9076811512392852299911),(142,1026935627428962436),(144,163),(145,11363649242107862130708),(151,15033426040),(153,1139538262832316561),(158,117111478526085),(159,999917329071923359),(162,9076843046386605293731),(163,59489605733910268203474826212166672452),(165,9335083949870273822884),(166,113643491687329514750935081),(168,125908377215139),(170,127558718431395),(171,812120101642945076780481970183),(173,123709957578897),(174,1031444175731146949),(176,1013428126947205273),(177,9076811514592211124359),(178,8322482263),(179,7896021699202881994838),(180,7896030706402270937174),(183,9076843046387410395302),(189,10330573038178409824273),(190,127008962699471),(192,126034796735813693095714845),(193,8191322758108935544991),(197,963857191877664901),(198,14647043593583743614985),(200,1474612),(201,1044961022799618244),(203,968361341193584766),(204,108206203191135883687157858),(205,1040449725516660871),(206,968375087236694163),(208,1031448024693006549),(210,959382179619610757),(212,1337602078234935316),(217,5071152112486908197570549644435590),(219,7822243730107432730708),(220,8560329705973458854023),(221,519991642765705177358650212499),(223,70126220964835477874401430),(224,4706086072897532795047935143469190),(225,591805464999376622273154039955),(226,7047498509904829014164),(227,74357461319995124302291091),(229,851279847053607069),(230,65893393982529255817584773),(232,1139538264443338925),(233,262470492295739760873408970758),(237,2454463749140420897131271312162838),(238,900799098364567561),(241,1139541561568633005),(252,1139514621721690274),(256,9076626847213997441172),(258,15033376864),(264,1835104),(276,224),(278,3579051193653321211912),(295,1139536611484385437),(298,57732997103667068974366868),(303,108202919607636518030991401),(308,59156568563266547544185103954687098884),(309,9335178503470605254818),(318,810742502202318980),(319,1026915284316102788),(334,39382618891470494255621747568169001028),(344,1035923583082487942),(347,8449622213886123122823),(368,860291444757594268),(377,609136625549358421578964369570),(379,8301863596116719902868),(380,824246153117728888),(394,626473529050426283464194359458),(397,702645112807268373),(400,702645113209921557),(406,9076626847213997645974),(409,8301958181607116439685),(414,702630816807034901),(416,123709957595281),(433,7822243731756700311687),(437,1031424932129742981),(441,1013432525396369528),(443,1387141674136010772),(448,689132664657707060),(460,5866771765802279403640),(461,107598678058758090038738980),(462,1396149973036613654),(467,888879335660382870523494055958),(472,855785096552431766),(487,860288145685758111),(493,126035017979635242799349786),(498,1040457421293019305),(500,1108009767241474203),(504,1013428127618293917),(511,123708950970527),(520,1044962122311065775),(521,1441256888145936416),(523,32039670540121858879045636),(535,626473526762809314453939830934),(539,36573806527533662142373929),(551,887298196832829572),(552,896305396087570564),(553,950348591616016516),(556,89464975227449398050234376),(576,954875284611965060),(594,1013428127551135879),(596,963883583378350214),(597,1035941177416278150),(603,99139259408901681300668424),(606,107598235323386772274356229),(616,70126147164364328548991125),(624,923326993851793540),(626,932334193106534532),(628,986377388634980484),(629,119860593524899),(635,609126650177158998776142250116),(637,16912474232),(640,130857454641328),(651,76473118393301974413525168),(652,15101173920),(671,1062977069167222960),(686,139102919237789),(693,981902380739747986),(696,2064504),(698,12544200349672429617172),(721,122060220711062),(724,1013428127551529110),(742,102762421305909871135760404),(746,1040449724912705683),(747,905307647540011128),(755,8560320698774204096645),(760,139099899183261),(762,1139536614907257008),(765,10330573038178409807889),(768,1076487319165960318),(778,1139531116677685405),(782,1139541012484046974),(785,74357498236005667501957255),(794,15436906723),(796,1062977069368598703),(844,123708548292761),(849,1139542110049312935),(850,1044949476249747589),(871,131407076245678),(896,9224480048822248685746),(898,14295670931),(965,1751936540138848260),(966,3481897),(968,1787965337157812228),(970,139101979844796),(972,9297992278594801811480),(996,3514649),(997,3547417),(999,10201538584),(1002,117112082899145),(1025,3547433),(1028,1783483730447679532),(1031,14430150804),(1038,18740564052032768300023828),(1046,3547447),(1053,954843394345042004),(1056,2941249),(1059,3547457),(1072,3481929),(1073,3514697),(1077,14610298737421724516418),(1081,262472305868950137102397882384),(1088,3514709),(1092,108203214782563847118823462),(1097,1134987379439861884),(1099,80273342496894),(1101,963850593599782998),(1103,819735405523927094),(1107,85770027409433),(1108,684627416702812184),(1109,1008886589873487968),(1111,657604719426961424),(1117,3383655),(1120,123709957988512),(1129,139102919499976),(1139,3088705),(1145,1040455222470844551),(1149,119860593524856),(1153,1031448023216103557),(1155,123708817088672),(1157,900803498021822473),(1160,7268841412844082880644),(1181,8560329705973257527462),(1193,711649014467035166),(1195,7932928714643804045462),(1209,963886881912594521),(1217,815235655193903188),(1236,1026930674659663941),(1244,12214329375),(1248,1026930674659958889),(1250,80273342496888),(1254,16912449657),(1265,2064505),(1298,3416421),(1302,3383639),(1304,3383607),(1305,217896187293743957622208512008),(1309,15101313231),(1315,139102516584605),(1321,16980566252),(1327,1391646373744869408),(1328,15101313225),(1335,3416405),(1336,1040455223679312073),(1338,8560320698775009263749),(1341,15101141152),(1343,16980418748),(1345,7933005284632488460420),(1349,139104999612573),(1350,974935),(1352,3416373),(1354,16980222140),(1369,1139541563179573456),(1373,131407076188334),(1378,1396185707164614694),(1382,67),(1384,9076816018191838306482),(1400,846777897163571333),(1402,102762974757773327792111636),(1403,9335160511064878760114),(1411,812119194395110487953636663321),(1414,846777897297813668),(1416,1139511872942645421),(1417,7261870196599025378302320429162534),(1419,1139510222534189204),(1420,11400484171913575432200),(1425,7674624745369370738828),(1428,15975263202941212065817),(1440,113260906135695),(1441,89464347903039054343880729),(1442,314470321470415540720478142508),(1443,102762421323924269040902169),(1445,7822122132367738052740),(1446,227807566732794247322431307796),(1449,12819210398),(1452,118210789040275),(1453,968374535333118072),(1454,9297870650066298150935),(1459,227807566732794247322431291400),(1461,8781695141208258961583),(1462,828754151395762311),(1463,6789217068524942598277),(1464,123709488226464),(1465,2924825),(1468,123709756727456),(1469,828750302635278469),(1472,8523224525002509770911),(1476,139105000005820),(1479,1013430327111630998),(1481,8523224525002509566087),(1484,1024120),(1485,8449437547608159715461),(1486,8523251547150365401238),(1487,9076816013242291151026),(1497,1130533264211607716),(1509,108202698242201285109932073),(1511,99135643833552435346219033),(1513,119860593524862),(1537,108312969494662),(1538,84628054328766330044620820),(1541,74356870862035935812698271),(1550,968389382095954055),(1551,102762974726249779869425732),(1554,97),(1559,8560329699926614810760),(1560,1040449725382860936),(1569,14430150852),(1571,1130504673687797908),(1573,7674633752568625479820),(1575,70126110207823587592184006),(1577,7674633752569565028492),(1578,11437512780695877181465),(1579,1067478469435760772),(1590,1376296),(1592,16980590821),(1595,1044961021591658672),(1596,6789217058628868120709),(1599,828750302635262087),(1602,1044961022799421613),(1605,1108003720128938134),(1608,37480722203628425615786021),(1618,14295908485),(1628,123709487841439),(1635,15100747921),(1640,1139538264443338916),(1641,574473397570472581674774593668),(1642,123709957595293),(1646,1139541011276013700),(1648,118211795853513),(1651,138003609215111),(1655,968373436022988947),(1656,13872496534515737878569),(1657,139103590383803),(1659,10330573013989154013204),(1665,139103590326429),(1668,1049465172316979241),(1670,118211795656857),(1672,1108007568822427798),(1673,131407076245681),(1676,7416419880578728534151),(1679,7932955736241568268438),(1690,71637415128354257066598598),(1717,9335097462319832539309),(1718,101717040627753),(1722,968358042658701438),(1725,954875284611965093),(1726,1139538264174731440),(1735,123709957972128),(1749,16980476083),(1750,116554205831193),(1751,15436030071),(1752,9076622342514455814294),(1758,103915929854108),(1763,117111478493317),(1767,89464348029142593159110664),(1770,74356870835014338048475289),(1775,954875284611965077),(1778,14430150789),(1782,89464347903039054343864345),(1784,1035941177416278183),(1787,128452648465125391567962180),(1789,126033652970117782307250201),(1818,15436030054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2698015 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c0e281c30cc5 0x2e319873f01f6 0xeec291817f0381 0x1d5c008893b0cc6) (w 0xd94005871707ce 0x71a07dc73f0c66 0x134432586490a06 0x4b407a8b9d070e)) (q (w 0x1d5c1f380fb0376 0x2c38b83e907c6 0x2e1b286330e7e 0x9207dc6b10c91) (w 0x5c31982a9190a 0xe1c07d40ff8016 0x3d40df83b7004a 0x3fc005801706ca))) (q (q (w 0xe4207dc73f0c66 0x6ee13c8649061e 0x7064fe877b1439 0x3fc07d81bb022d) (w 0x18cc39f80170016 0x13445cd400b86ca 0x22aa07dc27b0bce 0x3fe44988970ef6)) (q (w 0x238c3c180710e85 0x1c638c8595145a 0x25244f6890b0459 0x45e4c5892d13c2) (w 0x2a340e0897300e1 0x70e4e68a1a80e3 0x1c5c2a8811700e2 0x3c01281cb0eae)))) (q (q (q (w 0x1b4c36a839101ce 0x115c23d80330d62 0x192c32484d10072 0x2d0407f827b0bce) (w 0x199c330808b055a 0x104400583650e7e 0xce1df83bd0c66 0xe44012856b173d)) (q (w 0x12a426886b109ce 0x2413d85e70c92 0x22e3bc89f68073 0xf9c38b855100e2) (w 0x6e415683bb086a 0xcc01c80ff00c2 0x104400583650e7e 0xef40e181c10c66))) (q (q (w 0x3400980fe8067 0x199c02f8b9280e3 0x1cfc07d84f701fe 0x2c03883650c66) (w 0x2c038803300bf 0x7e418a87688067 0xab449d8061037e 0x18cc6b583650e7e)) (q (w 0x20ec017889a822f 0xbe1de800b022e 0x13440df81f90721 0xbc13d85e70316) (w 0x62e1df83650c66 0x191a0e2c2510221 0x3ec08b86ad089e 0xd9431981c50316))))) (q (q (q (q (w 0x2d743cc40fb8016 0x265c34089de822f 0x27aa0c5c7790002 0x45c0e0818b0ef2) (w 0x27d43c389ec822f 0xef41ca81b9022e 0x274407c89ec8383 0x25244c5892d13c2)) (q (w 0x115c1c881cb022e 0x9ec2f3864b09a2 0x5240df81c101fe 0x17c01983bd077e) (w 0xd94319839500e2 0x27d2019c0fb0016 0x225a038c9f30116 0x22e44989c50ef2))) (q (q (w 0x1df44f5818b1439 0x22c2f380710386 0x121c33383e5055a 0x2c319873f0066) (w 0x1dec4fe403381f6 0x179c44b40718efe 0x434089df0372 0x27dc4cb89eb143a)) (q (w 0x2c31983bd00e2 0x260202fc75900be 0xc540804071838a 0x1cfc5c081f9004a) (w 0x18cc6b583cf06ca 0x1b34254893a81f3 0xe440fc82a916d6 0x2413d85e709a2)))) (q (q (q (w 0xd9431980f9005e 0x17c03881c30013 0xe4228402f8066 0x19845b58253055a) (w 0xd94319873f0cc6 0x2407d40338016 0x13440dc844e8013 0x9e40dd864b007a)) (q (w 0xe600583650c66 0x120432386d30c41 0x1c5c2b585d909c6 0x1841dd802f07ce) (w 0x1cfc0dc82ad1276 0xcc00583650c66 0x94004800b0116 0x176431040098072))) (q (q (w 0x1b1c3698717001e 0x11ec1c8802f07c6 0x179c325864909a2 0x1cfc012800904f6) (w 0xe401983650c66 0x11442f384a88013 0x1b340df893b00c2 0xd9431980090552)) (q (w 0x25fa004c0330016 0xbe4c280710ef2 0x5440a240098012 0x5740c980148067) (w 0xeec1f387170ac2 0xd9432f84a900c2 0x18cc2088c85004a 0x1b1c39f80090066)))))) (q (q (q (q (q (w 0x9ec07b803a807b 0x29d4227405f855a 0x1ab402f40618c96 0x199c15680610ada) (w 0xcc319800b007a 0x300c323873f0012 0xf433382ad00c2 0x24019800b0c66)) (q (w 0x9ec030403d8e7e 0x198c33082ad08a2 0x24019800b0c66 0x1b4c262405f8e7e) (w 0x179c23884510c8e 0xcc02f803d0372 0x2c319873f0012 0x198407b86008013))) (q (q (w 0x114427084e9062a 0x2c030827b04f2 0xd94004855f0e2e 0xbe017873f0c66) (w 0xce39f84a70c45 0x113c23d86c7001d 0x180435680f6807b 0x192c323827b09c2)) (q (w 0xe40128ad1007a 0x199c330810d0552 0xbc00583650e7e 0xf631980090066) (w 0x11ec0078ad105e5 0xe4228827b0c96 0xbc00583650e7e 0xf425186330066)))) (q (q (q (w 0x554669400b8012 0x1274005800d04a2 0x24019802f007a 0x159457b40098c66) (w 0x3c23d814a8017 0x10241c8402f84f6 0x1a0c004403384f2 0xe630885aa8013)) (q (w 0xf64f3800313e5 0x114422786890995 0x42c2ab85cc80bf 0x1cc3f187eb0f16) (w 0x5e40b4406180d6 0x1c6308813e80d7 0x25a042c7210109 0x15940b1408b8e82))) (q (q (w 0x3de3a08c0a812f 0x30a07cc72b0299 0x1c7407640c38e42 0x3ce39e80f281db) (w 0x13a07dc7030629 0x13ac06a404f846e 0x3fe39c81da81ab 0x10a070c71d01c1)) (q (w 0xc4f140438236 0x198c19380628203 0x11b406a40638dc2 0x1944024817d14e2) (w 0x114c06b889e8093 0x16f43a140d588a2 0x1b403140d78e3a 0x1cf4330827b04ea))))) (q (q (q (q (w 0x1a0c00280df0c66 0x6bc02b80aa80c7 0x5cc0b0823d16f6 0x2ae2a78c4a80db) (w 0x28ea06fce351415 0x14f4255410b8c1e 0x137c3108ce70b42 0x55a086c70d0e06)) (q (w 0x51c4358417031a 0x16fc37985550aae 0x4fe33f8dce822f 0x2ca20a2c23d1971) (w 0x42403288830dfa 0x1962df811b04c2 0x2dba084c1011435 0x74a0a5c1a50e2a))) (q (q (w 0x15d42bb85550aae 0x5461b28956829b 0x1bc28684bd082d 0x17345e78b070df6) (w 0x17ac5378a2510c2 0x67c5b387c50f8e 0x1f422e867f0456 0x55623c858680df)) (q (w 0x2c8a014c34f0051 0x1bec13441578162 0x67c2e6807300c2 0x149402e40618456) (w 0x58627580d080bb 0xd5c1fc8a5f06f5 0x46400a4163823e 0x1a0c6424097812e)))) (q (q (q (w 0x10a41ed41198c66 0x314a0b4c74d06ba 0x32c11b821503da 0x5f60bb819a82e7) (w 0x2520a5c1a30295 0x4244f4409586be 0x17044f5418b93ea 0x4044a3418d926e)) (q (w 0x14c1d841939292 0x1cac070419b80aa 0x11c06840e18cee 0x6963a0817f16b2) (w 0x2e4275860b14c1 0x1a2408741b98abe 0x6ee1358190821f 0x1f120dfc5450c55))) (q (q (w 0x336390819f019a 0x48a0e0c61119a9 0x2541ce41239632 0x1a9204acacd0742) (w 0x45403740a5814a 0x6fe12181be80df 0x2920e2caf10321 0x3c40c841c794e2)) (q (w 0x4c6098819081e3 0x5520e9c3690321 0x101c0c84137826e 0x756137819082ab) (w 0x6420ebc38b0321 0xe340c841d9871e 0x4e609c819083b7 0x6420efc3910321))))))) (q (q (q (q (q (q (w 0xdbc0a141e18726 0x4ee09d81908287 0x642094c1290321 0x4b40c84125824a) (w 0x4d609a8190825b 0x6420f2c3850321 0xf0c0c841418282 0x7a6139819083cf)) (q (w 0x6420f5c3bd0321 0xd940c841ed877e 0x7fe201819083e7 0xf22101c2750321) (w 0xdbc13e420786de 0x82e1c481908413 0x642106c40b0321 0x2c340c842158812))) (q (q (w 0x72e0e581908433 0x64210ecb110321 0x8040c841f983f2 0x87e19681908403) (w 0x642111c7050321 0x2a2c0c8422d8d46 0x8de6778190846b 0x64211dcd0d0321)) (q (w 0x340c0c8423d9306 0x9262ae81908487 0x642125cc790321 0x36c40c8424d948e) (w 0x94e1b5819084a3 0x64212bc36f1b79 0x2c5c0c8425b885e 0x95612a819084cb)))) (q (q (q (w 0x642133c36f05c1 0x9c0c8404b8096 0x761b7801c804f 0x642017c02f0321) (w 0x240c840338066 0x18e03181908013 0x6420a8c1510321 0x59c0c84269988e)) (q (w 0x52e0a5819082cf 0x301208cc1190321 0x6920c8c9db017e 0x6962af80170faa) (w 0x371c007860b0181 0x1d0405c8071027a 0x22a2038cce10abe 0x113a06ac12101aa))) (q (q (w 0x1d040388c430372 0x33840d2855f183a 0x5c0d9801880e3 0x740a185a90b46) (w 0x33842af8703194a 0x11c0b085a6803b 0x25e05c80970312 0x264275860b0bb9)) (q (w 0x1c0c0c4844f0b52 0x2e3c00a4099812e 0x30205cc49f0b52 0x15fc04c80b90b3e) (w 0x1c42af8097194a 0x74688409999c2 0x3d42d480190c16 0x4667080110446))))) (q (q (q (q (w 0x26400ec61114c1 0x5dc05c40118022 0x49c090857f089e 0x266670855f1b8e) (w 0x338405c859f14c1 0x30607e89c48173 0x44095813d0172 0x15241f840b98132)) (q (w 0x4409580b9012e 0x3384038855f0132 0x363a008c55f0b02 0x1bf45e540718472) (w 0x27a204cc8bb073e 0x25a05cc0070f0a 0x25e384871503a6 0x1db46f28cdd1885))) (q (q (w 0xc08440f58022 0x4260c9894c8007 0x76a095c08913e5 0x1c044413d83a6) (w 0x58600389f28287 0x7ea0c4c11b0bf5 0x36a056c0ad0276 0x1c342d08621021a)) (q (w 0x130c28480d081b7 0x4ee106876c821b 0x186390811500c1 0x104069890717a5) (w 0x64e30588fa81a7 0x2164ec80851405 0x1c0c307809b01b5 0x2fc49940db8e1a)))) (q (q (q (w 0x50c01e407980f2 0x1cc2f581168287 0x22040cf8b470b9a 0x22dc3e588bb10c6) (w 0x18bc33888b91162 0x82039c11508ba 0x8602287690f2a 0x29ea022c6710185)) (q (w 0x80c63640c3848a 0x4940e981d8822f 0x17e087805e834b 0x247a087c1250279) (w 0x5e4128413d8496 0x5b40bb89c48367 0x3fe14680fe82db 0x31b2000c6770001))) (q (q (w 0x6a409f4087810e 0x175402f413f84c2 0x3141cc405f8b12 0x243a0d4c2170426) (w 0x27120dcc22f0442 0x1640db413d827a 0x5ac0ba801b1222 0x6c110895280b3)) (q (w 0x25720dbc135024a 0x243a0fdc95b0202 0x24e44a9822f011a 0x6c046890c8407) (w 0x5ac1018221044e 0x86c0d58c7f0362 0x20c0dc81088037 0xd8c5b681af02a2)))))) (q (q (q (q (q (w 0x86c00d8139036e 0x40448b401b83da 0x8bc0d7c919123e 0x10cc12a81390212) (w 0x1b40f980830336 0x33c090821b1a32 0x4aa041c1ed0036 0xf427d41098202)) (q (w 0xe02084c109143a 0x4e408489e10172 0x34640368083034e 0x4840f6821b019e) (w 0x23ea036c01b02e2 0x35427481670202 0x49411e84e109ca 0x63c0908395026a))) (q (q (w 0x7b400d806d05ee 0x4c40f682f68037 0x86c0d5406d8036 0x20e00d813103da) (w 0x86c4b082270279 0x1ac08080588173 0x6bc11381fa80b3 0x2e402c808d0296)) (q (w 0x20c0bc817502d6 0x6c0e7812103da 0x6c09881b100da 0x309410881ed0436) (w 0x16611287cf0037 0x16602c877f12c9 0x24ca02ac05501c9 0x24ca036c961044a)))) (q (q (q (w 0x229c041c94d0456 0x6c04187cf0036 0x2e63e78932811b 0x1ad409d40cf8036) (w 0x1144308818281ab 0x3c06c8019002a 0x1c343a986b3049a 0x86c11a813b07fe)) (q (w 0x18440ad40d9811a 0x4c00388af12e2 0x23406c8017001a 0x2b2006c0cf0462) (w 0x4e0d4804f02aa 0x72c05680551389 0x4c1b980b318a6 0x4e2a781f30776))) (q (q (w 0x2c40ab820f03ed 0x153c21983cf0396 0x2cc6298024802f 0x4c1b981570146) (w 0x271417c81a9018a 0x4e00b854f015a 0x32c05580b306e5 0x13e2a781cb02e6)) (q (w 0x4c0de812903e9 0x278c48f8017009e 0x33c118808d0436 0x8cc1088121001a) (w 0x164036400d819e 0xaa006c01b001a 0x444ef40138a92 0x17140c685c71402))))) (q (q (q (q (w 0x29bc05e4017831e 0x1bcc6d787c50012 0x277c03e8077033e 0x1aec0cc401b8e3a) (w 0x18bc35986e301d6 0x30c42d48a0d17a6 0x34c02082470052 0x30945048a010a92)) (q (w 0xae0ff820d031e 0x145a027c69518d9 0x1c940c040558022 0x2362df818880b3) (w 0x31b2051c4c10219 0x75463640ab869a 0x2c63488c6c815b 0x31b2059c68b18d9))) (q (q (w 0xd2463640bd86a2 0x32e1628c6c818b 0x31b204ec09d18d9 0x7a463640918122) (w 0x3661e08c6c819f 0x31b2072c1eb18d9 0xa6c6364101858e 0x43614f8c6c8213)) (q (w 0x31b2094c2a318d9 0xb2463641318596 0x52e1508c6c827b 0x31b20aac1e718d9) (w 0xb346364157859e 0x5c616a8c6c82cf 0x9fa0b9c2b30561 0xacc10441758566)))) (q (q (q (w 0x62615983528303 0x10a0ccc2b3040d 0x16fc03040438b7e 0x4f40ce80c080c3) (w 0x152461740318062 0x1d0406c8dd4827b 0x2ac062802481b3 0x27402784cc8337)) (q (w 0x64e3078192813b 0x6400a800f0181 0xc2401b8180801f 0x150c357864d0a12) (w 0x6609480d8802b 0x4d609a80cf03c1 0x14e02980571915 0x24409881a50181))) (q (q (w 0x3740ab4057810e 0x51c64840878766 0x24631780450736 0x36bc09181111411) (w 0x1a0438f80770dea 0x4340b7412380fa 0x13c29f41318166 0x1b8c05986ce828f)) (q (w 0x5be3c4820482af 0x23bc416828d1625 0x35ea0d2c8e31176 0x66c3238cd11afa) (w 0x29fc63883e30e16 0x69e05886ad0242 0x65c12341a982de 0x93c2d480a5013a)))))))) (q (q (q (q (q (q (q (w 0x2f406286cf1576 0x17d406980411566 0x2c40d485490092 0x1c044812102de) (w 0xd1c22c409d8efe 0xe44b241a980f6 0x97c4dc8149090e 0x1b8c35d81a501fe)) (q (w 0x26dc0d489230052 0x1dfc00380890242 0x23bc401868102de 0x22a01cc8e31176) (w 0x248c6f883470826 0x18ac66385a70436 0x46c09d40ff82f2 0x25920d2c9370642))) (q (q (w 0x86c11286270c22 0x3fc49b81a500ee 0x2245e985430072 0x211c6d78681000e) (w 0x5bc50680f911de 0x1c743bf89df0b7a 0x36c01ccdab14a6 0xfbc1f1870d0ea6)) (q (w 0x2240b78a7f18e2 0x18a03bc6ad000e 0x3ec0c081f90d92 0x74401f8a7f18e2) (w 0x1a0c3198111000a 0x1c044812100ee 0x274356877f13d6 0x35d4071824680ef)))) (q (q (q (w 0x16a426680a5032e 0xcac3678abb049e 0x17d406980411566 0x1dc2a480490d1e) (w 0x1c044812102de 0x178c60f40498efe 0x289445d88630122 0x239447188ed14de)) (q (w 0x18ac120895101ae 0x1045e984ed0a86 0x1c044875902de 0x28342de871d1396) (w 0x4ea03bcdaf0efe 0x18402289510d52 0x1f2c5378a250086 0x272c07688ef11ca))) (q (q (w 0x1866d7877f141a 0x18449b810b00ed 0x1dfc003808902de 0xe429c863880c3) (w 0x1d941f7800b0e1a 0x1aa4529876d1b56 0x12c4728a25008a 0x342421b80f9004e)) (q (w 0x5bc506863500c2 0x1c7400380890242 0x16f44e089a91412 0x26e2005c77f13be) (w 0x16441f84450032 0x9044b281ff12a2 0x184419d819b0436 0x35f41f7862b1b56))))) (q (q (q (q (w 0x2a542a186b30102 0x4840b7804117a6 0x2cc3bf80070112 0x21fc3548df68033) (w 0x153c05e85cd0dce 0x3b449186f10de6 0x10c3e288e50bf6 0x1c743bf816f0236)) (q (w 0xa7437240398b7a 0x314050862d0dbe 0x2cc08686c90262 0x24dc085801880b3) (w 0x2cc02c80270072 0x1c743bf812102de 0x1c044873d0b7a 0xe619e813e8033))) (q (q (w 0x26e467888e70889 0x374193808b136e 0xe401386c90dc6 0x184410d824112ca) (w 0x2041f7862b1b56 0xd1c54a85430d66 0x1044918bd300f6 0x1c0448121198e)) (q (w 0xe60b785bd0efe 0x18609d82490c39 0x8ac037801b136d 0x19403089510642) (w 0x16f450b8039126e 0x64085877f13be 0x277c003808902de 0x26a44e0800b0efe)))) (q (q (q (w 0x1b3a005c77f1412 0x13c0a386dd018a 0x78c0c486e28033 0x2104222401b8d9e) (w 0x121c4db89b91796 0xdc134833303da 0xd1c05a8035005a 0x35d4075402d9246)) (q (w 0xb4284846f1506 0x95c0e482370eca 0x30c00d82e505d2 0x34c10d81210d32) (w 0x29843088965141a 0x1acc00c8a9507de 0x152405d804117a6 0x1d445d802a805b))) (q (q (w 0x2394471814900ce 0x69407680e100fe 0x640168937031a 0x18445e98a950d66) (w 0x1c740908a610176 0x34c10d80410a92 0x1c04489eb0016 0x18bc0288daf02de)) (q (w 0x1dfc0248a09141a 0x18440d1804c8033 0x1b7404080eb0d92 0x1b9c62780e30eda) (w 0x1a2424e813d1a6a 0x2c2a480d30032 0x5bc3bf89eb0092 0x2e00380890242)))))) (q (q (q (q (q (w 0x1b743718d090335 0x74401f81808033 0x1a0c3198111000a 0x39a002c6ad034e) (w 0x88c12380c100a6 0xcdc12b832b0476 0x7bc3aa80190d9e 0x141452987650c22)) (q (w 0x315c08e80810a32 0x3d4085815d013e 0x44407855f0242 0x2c0208c431bca) (w 0xae0b780070112 0x157c0be812701f9 0x1b240918026805b 0x4cc00b86e30166))) (q (q (w 0xb412389370052 0x4843bf89df0076 0x1d5404f81050ada 0x7bc10d8c570eca) (w 0x184440780210c56 0x26c0ae811d0c42 0x44020855f0056 0x2240058c431bca)) (q (w 0x1b9a003c16f000e 0x2e05886b10156 0x5e48182b70181 0x1c4405a80150015) (w 0x1abc2bf85090272 0x4dc663815d01de 0x2e28c82410a86 0x3a003c00713c5)))) (q (q (q (w 0x2dc400740158a32 0x2dc45bc80148043 0xa60568218802b 0xae0b581250401) (w 0x3940a5818702a1 0x39410a8028805b 0xd622e80428053 0x2cc062810d02e1)) (q (w 0xe62ce808e806f 0xee02d832f02e5 0x30201fc0b118ed 0x10e2af812702fa) (w 0x40406586cf0a01 0x1d0468f83b50212 0x540f780f48093 0x279c27d804d901e))) (q (q (w 0x14650e8c2513fa 0x37ec502846d13b5 0x207422b883f04c2 0x7c41a38509088a) (w 0x6fc1f7862b123e 0x109454a86b30a86 0x42c4b0806d11f6 0x24cc08d81c10082)) (q (w 0x1c4460800e80b7 0x232030c6110472 0x28144ed80350f8a 0x35f401f81470cda) (w 0x6fc202891f0336 0x23ec54a86b30a86 0x16c09080410216 0x14461289fd1266))))) (q (q (q (q (w 0x194502403589f6 0xd450e403f93b6 0x18942a18192806b 0xd412080518c56) (w 0x99a01acc2513fa 0xfc4f3405b96a6 0x5cc6f2808f000a 0xecc0c3859d16b6)) (q (w 0x1acc6d58a53076a 0xaec22240058326 0x1f2441e8377032a 0x209c4158a311522) (w 0x144d980a7029e 0x10940cc8051048e 0x258454a805b04ae 0x64c50e83f90106))) (q (q (w 0x253449981130ae2 0x55c6be40058c22 0x140288247017a 0x150c3598a9504ae) (w 0x183c30881930ae2 0x104085800e800b 0x142b8803f8102 0x1661289fd006a)) (q (w 0x10c3aa86cf0031 0x203c6f2800b0eca 0x182c30789e70022 0x64c35980510c3e) (w 0x2812005c121007e 0x207412c82610222 0x6648f83470036 0x26cc371833b02c5)))) (q (q (q (w 0x6e39280490d9e 0x197c0b180d91365 0x2cc37386dd0676 0x1acc6d580eb0036) (w 0x5e405b401b8e4a 0x47c00c40438292 0x16c00580430036 0x1acc54a842504ae)) (q (w 0x86c122861f12c2 0x14430786110326 0xd44a683f9007e 0x13ec61289fd000a) (w 0xec68f4005943a 0x2e02e81830e2a 0x662d48047001d 0x7e200dc1210049))) (q (q (w 0x4840dd40258242 0xee09080d0806b 0xf3a021c12104b5 0x4842f840478242) (w 0x9e09080268093 0x3ca02dc1210191 0x48427b405d8242 0x19e09080a280cb)) (q (w 0x66a037c1211505 0x48404340718242 0x1de0d0803e80eb 0x1046be803b00a9) (w 0x1fe24e81c680ab 0x1e42005c00b042d 0x2a043c15f02b2 0x5944f9400b830a))))))) (q (q (q (q (q (q (w 0x3342002cb99000a 0x3a044cc710e16 0x1c002408b8a8e 0x18630a8060800b) (w 0x3da005c6110015 0x1d0400c408d808e 0x16c689408f830a 0x24c2ea80c080b7)) (q (w 0x24c03f805e8127 0x1dc4fe405f91e6 0x1de0e18007184a 0x1408b80b10111) (w 0x286c03b816080ff 0x7fc6794077800e 0x1df403b4089800a 0x28429684b680ef))) (q (q (w 0x26651880988127 0x1dc04dc0071439 0x1bc0bb85a680ef 0x1dc011409d8182) (w 0x28e00281d68143 0x76a052c00503b1 0x140ef40a7800a 0x2b600281248157)) (q (w 0x792058c0050259 0x140a040b3800a 0x2de00281d2816b 0x82a05dc00503e5) (w 0x1410640bd800a 0x32600282148187 0x92065c0050439 0x1410f4025800a)))) (q (q (q (w 0xd6002803481a3 0x8d2069c0050459 0x140e240d7800a 0x36e002823681b3) (w 0x92206ec0050485 0x1412940e1800a 0x10e002804281db 0x802077c00504c9)) (q (w 0x1402540f3800a 0x9e00280268097 0xba078c00501e1 0x14019402f800a) (w 0x2600280088067 0x462031c00500c5 0x140f640f7800a 0x25e002809681f3))) (q (q (w 0x43a07dc00502a9 0x1409d40fd800a 0x35600280d481ff 0x32067c005019d) (w 0x14072400d800a 0x40600281b281cb 0x4d202bc00500ad 0x140154109800a)) (q (w 0xa600280288057 0x70a002c0050059 0x3740e1402d80fe 0x2b4019801a80ff) (w 0x5c044832b016e 0x5e10885f50026 0x2f2c5c4848701d1 0x11140a486fd07de))))) (q (q (q (q (w 0x22ec421839d073e 0xb043fd878d1462 0x331c48f834700f6 0x276c4b086790442) (w 0x8440a28007129a 0xa3439c841f002e 0x284001812b00fe 0x2e401681c3184a)) (q (w 0x1ce404c40178136 0x1c5cc407b851a 0x1b2400d4017802e 0x18e03b80f700c6) (w 0x1ab4095808901be 0x2843be81c30006 0xe0038017143a 0xb200bc0870129))) (q (q (w 0x6a016c09b0efa 0x4c2fa80cb0656 0x17ac5a2401b8112 0x5341a186570bc6) (w 0xb0437786fd06ba 0x1e340a98ac50916 0x29bc51888bb00f6 0x1f143e187c71466)) (q (w 0x276c0c8807d0cf2 0xc6c041801b00f2 0x283c50d80dd129a 0x1dc146800713ce) (w 0x1cd40c78d6d159a 0x224031401b883e 0x1c5058a1b0d5a 0xb43be809b0036)))) (q (q (q (w 0xe04d80030452 0x1df403b803d0315 0x1c50e8003000e 0xc00389b28007) (w 0x6e0da81688007 0x40403280e90069 0x3b407c806b0056 0xc3a085890176)) (q (w 0x1c097402b8112 0x2e023800a807b 0x4c2fa868f00b5 0xeea009c0030012) (w 0xcd4365802f16b6 0x9c385875301a6 0x1d0405d8c7114fe 0x247c2a786e30006))) (q (q (w 0xb4356833b068e 0x11e6ef8bb2805f 0x96454a8b890156 0xbc2228ded07de) (w 0x1ab405d8077084a 0x2450589db0cf2 0x1f2442287c70f1a 0x24cc06e831b0322)) (q (w 0x3400980a10056 0x2a017c02d0006 0x29fc48f80c9047e 0xc0168009068e) (w 0xd454a80468017 0x23417280c90066 0x2d0c6f6828504b2 0x1e3401789610016)))))) (q (q (q (q (q (w 0x276c0c886790f8e 0x4c18d80891266 0x286c06e86ad0056 0x2ec03b80071416) (w 0x284001800d0012 0x1df404d802d0452 0x39c29d808a8017 0x1c0058a1c8027)) (q (w 0x28340008a1c8017 0x8c01680030012 0x50c0c5400180ee 0xe3be800b00ee) (w 0x2c00180010255 0x2c405a80c08003 0x2d406780a48007 0x2c40bf80f28013))) (q (q (w 0x39400280090182 0x12f2004c7410176 0x242005c46515ea 0x8e45d88610ce2) (w 0xae02a804b00e1 0xb600080071409 0xbe3a08101004d 0xce07781cd02e9)) (q (w 0x30201ac68900bd 0x42407e800f094a 0x3e02080fb152a 0x90454a80410041) (w 0x5c40440218186 0x2f40b681ac802f 0x15c0698167019e 0x187c3598d7d0dc6)))) (q (q (q (w 0x314028803f0326 0x3e07d800f004a 0x175c03d84870665 0x1c3406d883d013a) (w 0x1d9452981c9088a 0x2a54359804b07de 0xd4505803f0326 0x247c1a380410042)) (q (w 0x6c00b4047998e 0x98c41e883f1462 0xc4c083844504ba 0x64c54a802707de) (w 0xd1c02389db007e 0x283c48f894d044e 0x1cd401e8cc70042 0x282a00bc1fd083e))) (q (q (w 0x19fc33989db006a 0xbc4b089b3002e 0xf40e1800f028a 0x24cc3be8acd005a) (w 0x23a007c00713e6 0x4a438040178102 0x159c0bf819d0086 0x1401480d90182)) (q (w 0x405d874101ca 0x1844652805c8037 0x13c01540218abe 0x294c02980128053) (w 0xc12380c5018e 0x234c0128c570a0a 0x310c4078015013e 0x157c07880f51bca))))) (q (q (q (q (w 0x5ea015c0010052 0x282c48f804516e6 0x1aa40c9813102b6 0x2a54024801f0e06) (w 0x276c06180d701fe 0x315200fca1b0052 0x29bc51885cd0dfe 0xc6c67b87c50f86)) (q (w 0x279c6d6801f129a 0x63c0fe814f0056 0x7e50d802913b6 0x1844014834103b9) (w 0xbe308803e8057 0x286c00f803592c2 0x2a540c98a60807f 0x2d2c2d140438186))) (q (q (w 0x25c01d80a701b2 0x1040088a950326 0x2222008ca1b0086 0x1b8c14686bb074e) (w 0x64c34486b31416 0xd2c53080550be6 0x10c1238011004a 0xe542a48d6d0c56)) (q (w 0x4601e8a1b0e6a 0x35b406c81750145 0x30c06a80d70e1e 0x4a01dc001072a) (w 0x294c02980c70696 0x315c2828003048e 0x203c00a809f004a 0x157c07a8de51886)))) (q (q (q (w 0x2a2001c0010082 0x2c04280950686 0x29bc5128a31108a 0x33dc3e287c30f92) (w 0x1c8405f894d022a 0x53c008800313ce 0xfc01d81fd044a 0x63c50d8735083e)) (q (w 0x2582005c001007a 0xd1c4394011803a 0x12e45e784450a1a 0x21141f785e30bd6) (w 0x1f240668b6710c2 0x64403e845d0f8e 0x276c4a6831b0106 0xd2009c18f141e))) (q (q (w 0x286c007802d0016 0x8a005c03d000e 0x178c2f5873100e6 0x2d3450587c30f8e) (w 0x11740a4805919ee 0x3444a687210636 0x9406189e71b5a 0x3400d80e50012)) (q (w 0x270c4ed89b30e82 0x286c0c7802d0052 0x2bc0374009807a 0x2cc02a810300ce) (w 0x3441a581c90b36 0x1acc013804b01d6 0x10400c8a950102 0x64a006c7410176))))))))) (q (q (q (q (w 0x345ad8a610072 0x15243158043048e 0x184400b400d9436 0xca006c9b3001a) (w 0x117403e80cd020a 0x12c4ed806d00f2 0x30c06a80e113ce 0x6000818f009a)) (q (w 0x279c6d684250025 0x18644e189db12c2 0x4001802d007a 0x340048a1b005a) (w 0x286c017803d031e 0x3c0058069007a 0x38c09e4001800e 0x19cc0fe82471416))) (q (q (w 0x4402a80430c56 0x286c33685490052 0x43404986e48007 0x218401380c50d92) (w 0xc6c22e819f0f8e 0xac4f38dad0106 0x282c4b0802100c2 0x276c33f8671003e)) (q (w 0x286c0c787350006 0x1d2001c03d0cda 0x9401b81290062 0x6c07280051416) (w 0x2ec3a0867f0ce2 0xc00689b313b6 0x286c4f980010cda 0x3c0c7802d007a)))) (q (w 0x592000c77d000e 0x26c00080070efa 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h108 h110 h120 h122 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2698015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3512,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z741,(R Z4140 u127 127),Z741,Z741⟩,Z1532,Z2395⟩,⟨⟨Z164,Z3713,Z164,Z164⟩,Z933,Z1760,Z2667⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1103 85),(R u101 Z1934 101),(R u57 Z2929 57)⟩,⟨⟨Z555,Z4014,Z555,Z555⟩,(R Z1314 u28 28),(R (R (R Z2166 u108 108) u110 110) u122 122),(R u64 (R u32 Z3274 32) 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3569,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z780 32),(R u32 Z1561 32),(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨Z193,Z3752,Z193,Z193⟩,Z970,Z1801,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z479,Z3916,Z479,Z479⟩,(R u21 Z1143 21),(R u101 Z1995 101),(R u57 Z2954 57)⟩,⟨⟨Z592,Z4042,Z592,Z592⟩,(R Z1364 u28 28),(R Z2217 u108 108),Z3338⟩⟩,⟨⟨⟨Z87,Z3616,Z87,Z87⟩,Z816,(R u64 (R u32 Z1622 32) 64),Z2565⟩,⟨⟨Z309,Z3789,Z309,Z309⟩,(R Z1014 u28 28),Z1847,(R Z2827 u56 56)⟩,⟨⟨Z505,Z3947,Z505,Z505⟩,(R u32 Z1190 32),Z2050,(R u121 Z3041 121)⟩,⟨⟨Z648,Z4090,Z648,Z648⟩,Z1428,Z2239,Z3428⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R u65 Z129 65),(R u65 Z129 65)⟩,Z898,Z1728,Z2641⟩,⟨⟨Z379,Z3854,Z379,Z379⟩,(R u21 Z1057 21),(R u101 Z1890 101),(R u120 Z2908 120)⟩,⟨⟨Z530,(R Z3978 u124 124),Z530,Z530⟩,(R u57 Z1254 57),(R u121 Z2096 121),Z3183⟩,⟨⟨Z692,Z4114,Z692,Z692⟩,(R u85 Z1481 85),Z2335,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z751,(R Z4147 u127 127),Z751,Z751⟩,Z1544,Z2406⟩,⟨⟨Z176,Z3719,Z176,Z176⟩,Z943,Z1770,(R u120 Z2679 120)⟩,⟨⟨Z462,Z3885,Z462,Z462⟩,(R u85 Z1108 85),(R Z1957 u110 110),(R u121 Z2938 121)⟩,⟨⟨Z559,Z4022,Z559,Z559⟩,Z1331,Z2170,(R u64 (R u32 Z3283 32) 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3577,(R u1 Z45 1),(R u1 Z45 1)⟩,Z788,Z1566,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨(R Z270 u5 5),Z3763,(R Z270 u5 5),(R Z270 u5 5)⟩,Z980,Z1813,Z2753⟩,⟨⟨Z491,Z3928,Z491,Z491⟩,(R u85 Z1157 85),(R u101 Z1999 101),(R u57 Z3000 57)⟩,⟨⟨(R Z613 u108 108),Z4052,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1372,(R Z2221 u108 108),Z3352⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3620,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z333,Z3811,Z333,Z333⟩,Z1029,Z1867,(R u120 Z2839 120)⟩,⟨⟨Z512,Z3951,Z512,Z512⟩,(R u120 Z1215 120),(R u120 Z2054 120),(R u57 Z3112 57)⟩,⟨⟨(R Z668 u69 69),Z4100,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1446 u96 96) u124 124),Z2276,Z3437⟩⟩,⟨⟨⟨Z149,Z3663,Z149,Z149⟩,Z904,Z1735,Z2645⟩,⟨⟨Z403,Z3861,Z403,Z403⟩,(R u85 Z1066 85),(R u101 Z1898 101),(R u57 Z2914 57)⟩,⟨⟨Z539,Z3984,Z539,Z539⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z698,Z4122,Z698,Z698⟩,(R u85 Z1490 85),Z2346,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z772,(R Z4157 u124 124),Z772,Z772⟩,(R Z1550 u96 96),Z2415⟩,⟨⟨Z181,Z3733,Z181,Z181⟩,Z954,Z1775,(R u120 Z2686 120)⟩,⟨⟨Z470,Z3899,Z470,Z470⟩,(R u85 Z1112 85),(R u37 Z1961 37),(R u121 Z2942 121)⟩,⟨⟨Z566,Z4028,Z566,Z566⟩,(R Z1339 u122 122),Z2192,Z3321⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z794 32),Z1591,Z2511⟩,⟨⟨Z287,Z3775,Z287,Z287⟩,Z985,Z1818,(R u120 Z2792 120)⟩,⟨⟨Z497,Z3934,Z497,Z497⟩,(R u85 Z1168 85),(R Z2032 u56 56),(R u57 Z3010 57)⟩,⟨⟨(R Z617 u108 108),Z4059,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1388,Z2226,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2594⟩,⟨⟨Z345,Z3821,Z345,Z345⟩,Z1038,(R u37 Z1873 37),(R u120 Z2886 120)⟩,⟨⟨Z519,(R Z3960 u127 127),Z519,Z519⟩,(R u120 Z1227 120),Z2064,Z3129⟩,⟨⟨Z677,Z4104,Z677,Z677⟩,(R u21 Z1458 21),(R u37 Z2287 37),Z3451⟩⟩,⟨⟨⟨Z155,Z3670,Z155,Z155⟩,Z922,Z1752,Z2650⟩,⟨⟨(R u1 Z420 1),Z3865,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1077 21),(R u37 Z1907 37),(R u57 Z2920 57)⟩,⟨⟨Z544,Z3998,Z544,Z544⟩,Z1294,Z2135,(R u64 Z3219 64)⟩,⟨⟨Z711,Z4128,Z711,Z711⟩,(R u32 Z1501 32),Z2354,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z776,(R Z4161 u127 127),Z776,Z776⟩,(R u32 Z1557 32),Z2435⟩,⟨⟨Z185,Z3746,Z185,Z185⟩,Z962,Z1796,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z474,Z3908,Z474,Z474⟩,(R u21 Z1133 21),(R u37 Z1972 37),(R u57 Z2947 57)⟩,⟨⟨(R Z588 u28 28),Z4037,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1355,Z2196,Z3326⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3608,(R u65 Z68 65),(R u65 Z68 65)⟩,Z807,(R u64 (R u32 Z1610 32) 64),Z2551⟩,⟨⟨(R Z297 u69 69),Z3783,(R Z297 u69 69),(R Z297 u69 69)⟩,Z996,Z1842,Z2797⟩,⟨⟨Z501,Z3940,Z501,Z501⟩,Z1180,(R u120 Z2045 120),(R u57 Z3014 57)⟩,⟨⟨(R Z642 u5 5),Z4082,(R Z642 u5 5),(R Z642 u5 5)⟩,Z1392,Z2233,Z3412⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3647,(R u65 Z125 65),(R u65 Z125 65)⟩,Z883,Z1723,Z2618⟩,⟨⟨(R Z352 u69 69),Z3830,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1044 21),(R u37 Z1880 37),(R u120 Z2897 120)⟩,⟨⟨Z524,Z3969,Z524,Z524⟩,(R u57 Z1242 57),(R u57 Z2076 57),Z3158⟩,⟨⟨Z687,Z4108,Z687,Z687⟩,(R u21 Z1467 21),(R u101 Z2313 101),Z3460⟩⟩,⟨⟨⟨Z159,Z3707,Z159,Z159⟩,Z927,Z1756,Z2657⟩,⟨⟨(R u65 Z440 65),Z3871,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u21 Z1082 21),(R u37 Z1912 37),(R u57 Z2925 57)⟩,⟨⟨Z548,Z4007,Z548,Z548⟩,(R Z1310 u28 28),Z2141,(R u64 Z3265 64)⟩,⟨⟨(R Z722 u110 110),Z4133,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u32 Z1512 32),Z2388,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3515,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z747,Z4142,Z747,Z747⟩,Z1533,Z2399⟩,⟨⟨Z172,Z3715,Z172,Z172⟩,Z934,Z1761,(R u120 Z2674 120)⟩,⟨⟨Z455,Z3881,Z455,Z455⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u121 Z2935 121)⟩,⟨⟨Z556,(R Z4015 u127 127),Z556,Z556⟩,Z1325,(R (R Z2167 u108 108) u122 122),(R u64 Z3276 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,Z782,(R u32 Z1562 32),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z258,Z3754,Z258,Z258⟩,Z971,Z1808,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z480,(R Z3917 u127 127),Z480,Z480⟩,(R u21 Z1144 21),(R u101 Z1996 101),(R u57 Z2955 57)⟩,⟨⟨Z596,Z4044,Z596,Z596⟩,(R Z1365 u28 28),(R Z2218 u108 108),Z3339⟩⟩,⟨⟨⟨Z88,Z3617,Z88,Z88⟩,Z818,(R u64 (R u32 Z1626 32) 64),Z2567⟩,⟨⟨(R Z323 u5 5),Z3791,(R Z323 u5 5),(R Z323 u5 5)⟩,(R Z1015 u28 28),Z1850,(R Z2829 u56 56)⟩,⟨⟨Z506,Z3948,Z506,Z506⟩,(R u32 Z1193 32),(R u120 Z2051 120),(R Z3076 u28 28)⟩,⟨⟨Z657,(R Z4097 u124 124),Z657,Z657⟩,Z1434,Z2240,Z3432⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R u65 Z130 65),(R u65 Z130 65)⟩,Z899,Z1729,Z2642⟩,⟨⟨Z396,Z3858,Z396,Z396⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z531,Z3979,Z531,Z531⟩,Z1256,(R u121 Z2100 121),Z3193⟩,⟨⟨Z694,Z4116,Z694,Z694⟩,(R u85 Z1482 85),Z2336,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z752,(R Z4151 u124 124),Z752,Z752⟩,Z1545,Z2409⟩,⟨⟨Z177,Z3721,Z177,Z177⟩,Z944,Z1771,(R u120 Z2680 120)⟩,⟨⟨Z463,Z3895,Z463,Z463⟩,(R u85 Z1109 85),Z1958,(R u121 Z2939 121)⟩,⟨⟨Z560,Z4024,Z560,Z560⟩,(R Z1336 u122 122),Z2179,Z3317⟩⟩,⟨⟨⟨Z61,Z3578,Z61,Z61⟩,(R u32 Z789 32),Z1570,(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨(R Z272 u5 5),Z3765,(R Z272 u5 5),(R Z272 u5 5)⟩,Z981,Z1814,(R Z2777 u56 56)⟩,⟨⟨Z492,Z3929,Z492,Z492⟩,(R u85 Z1159 85),Z2009,(R u57 Z3001 57)⟩,⟨⟨(R Z614 u108 108),Z4053,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1375,Z2222,Z3359⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z334,Z3816,Z334,Z334⟩,Z1031,(R Z1868 u108 108),(R u120 Z2842 120)⟩,⟨⟨Z515,Z3953,Z515,Z515⟩,(R u120 Z1218 120),Z2055,(R u57 Z3117 57)⟩,⟨⟨(R Z669 u69 69),(R Z4101 u127 127),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1449 21),(R u37 Z2278 37),Z3439⟩⟩,⟨⟨⟨Z150,Z3665,Z150,Z150⟩,Z906,Z1749,Z2646⟩,⟨⟨Z404,Z3862,Z404,Z404⟩,(R u85 Z1069 85),(R u101 (R Z1904 u69 69) 101),(R u57 Z2916 57)⟩,⟨⟨Z541,Z3986,Z541,Z541⟩,(R u121 Z1274 121),Z2112,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z700,(R Z4123 u127 127),Z700,Z700⟩,(R u85 Z1493 85),Z2347,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z773,Z4158,Z773,Z773⟩,Z1553,Z2417⟩,⟨⟨Z182,Z3735,Z182,Z182⟩,Z956,Z1782,Z2689⟩,⟨⟨Z471,Z3905,Z471,Z471⟩,Z1129,(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨⟨Z567,(R Z4031 u124 124),Z567,Z567⟩,(R Z1340 u122 122),Z2193,Z3322⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3601,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z796 32),Z1596,(R u121 Z2516 121)⟩,⟨⟨Z288,Z3776,Z288,Z288⟩,Z989,Z1822,(R u120 Z2793 120)⟩,⟨⟨Z498,(R Z3937 u124 124),Z498,Z498⟩,(R u85 Z1169 85),(R Z2035 u56 56),(R u57 Z3011 57)⟩,⟨⟨Z619,(R Z4062 u124 124),Z619,Z619⟩,Z1389,Z2227,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2610⟩,⟨⟨Z346,Z3823,Z346,Z346⟩,Z1039,(R u37 Z1875 37),(R u120 Z2888 120)⟩,⟨⟨Z520,Z3962,Z520,Z520⟩,(R Z1229 u96 96),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨⟨Z678,Z4105,Z678,Z678⟩,(R u21 Z1461 21),(R u37 Z2290 37),Z3452⟩⟩,⟨⟨⟨Z156,Z3689,Z156,Z156⟩,Z923,Z1753,Z2651⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R u57 Z2921 57)⟩,⟨⟨Z545,Z4000,Z545,Z545⟩,Z1296,Z2138,(R u64 Z3220 64)⟩,⟨⟨(R Z719 u110 110),(R Z4130 u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,(R u32 Z1503 32),Z2382,Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z777,(R Z4165 u124 124),Z777,Z777⟩,(R u32 Z1558 32),(R u64 Z2438 64)⟩,⟨⟨Z186,Z3747,Z186,Z186⟩,Z967,Z1797,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z475,Z3909,Z475,Z475⟩,(R u21 Z1140 21),(R u37 Z1974 37),(R u57 Z2948 57)⟩,⟨⟨(R Z589 u28 28),Z4038,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1358,Z2207,Z3327⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,(R u65 Z69 65),(R u65 Z69 65)⟩,Z808,(R u32 Z1614 32),Z2557⟩,⟨⟨(R Z298 u69 69),Z3784,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1001,Z1843,Z2806⟩,⟨⟨Z502,Z3942,Z502,Z502⟩,Z1182,(R u120 Z2047 120),(R u57 Z3015 57)⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1393,Z2236,Z3424⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,Z894,Z1724,Z2619⟩,⟨⟨Z353,Z3833,Z353,Z353⟩,(R u21 Z1046 21),(R u37 Z1885 37),(R u120 Z2901 120)⟩,⟨⟨Z525,Z3970,Z525,Z525⟩,(R u57 Z1245 57),(R u57 Z2080 57),Z3166⟩,⟨⟨Z689,(R Z4111 u124 124),Z689,Z689⟩,Z1470,(R u101 Z2320 101),Z3462⟩⟩,⟨⟨⟨Z160,Z3708,Z160,Z160⟩,Z929,Z1757,Z2661⟩,⟨⟨(R u65 Z441 65),Z3872,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1083 21),(R u37 Z1913 37),(R u57 Z2926 57)⟩,⟨⟨Z550,Z4008,Z550,Z550⟩,(R Z1311 u28 28),Z2142,(R u64 Z3267 64)⟩,⟨⟨(R Z723 u110 110),Z4135,(R Z723 u110 110),(R Z723 u110 110)⟩,(R u32 Z1514 32),Z2389,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3517,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z748,(R Z4145 u124 124),Z748,Z748⟩,Z1536,Z2400⟩,⟨⟨Z174,Z3716,Z174,Z174⟩,Z936,Z1763,Z2676⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u121 Z2936 121)⟩,⟨⟨Z557,(R Z4016 u127 127),Z557,Z557⟩,Z1326,(R (R Z2168 u110 110) u122 122),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z783 32),(R u32 Z1563 32),(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,Z972,Z1809,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z488,Z3921,Z488,Z488⟩,Z1154,(R u101 Z1997 101),(R u57 Z2956 57)⟩,⟨⟨Z603,(R Z4047 u124 124),Z603,Z603⟩,(R Z1366 u28 28),(R Z2219 u108 108),Z3341⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3618,(R u1 Z90 1),(R u1 Z90 1)⟩,Z821,(R u32 (R Z1627 u28 28) 32),Z2583⟩,⟨⟨Z331,Z3792,Z331,Z331⟩,Z1020,(R Z1865 u108 108),(R Z2830 u56 56)⟩,⟨⟨Z507,Z3949,Z507,Z507⟩,Z1194,Z2052,Z3105⟩,⟨⟨Z660,(R Z4098 u124 124),Z660,Z660⟩,(R (R Z1442 u96 96) u124 124),Z2242,Z3433⟩⟩,⟨⟨⟨Z139,Z3660,Z139,Z139⟩,Z901,Z1732,Z2643⟩,⟨⟨Z401,Z3859,Z401,Z401⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z532,(R Z3980 u127 127),Z532,Z532⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z695,Z4119,Z695,Z695⟩,(R u85 Z1487 85),Z2340,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z753,(R Z4153 u127 127),Z753,Z753⟩,Z1546,Z2412⟩,⟨⟨Z178,Z3722,Z178,Z178⟩,Z945,Z1773,Z2683⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,(R u85 Z1110 85),(R u37 Z1959 37),(R u121 Z2940 121)⟩,⟨⟨Z564,Z4025,Z564,Z564⟩,(R Z1337 u122 122),Z2188,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,Z790,Z1572,Z2488⟩,⟨⟨Z284,Z3773,Z284,Z284⟩,Z982,Z1815,(R u120 Z2790 120)⟩,⟨⟨Z495,Z3930,Z495,Z495⟩,(R u85 Z1166 85),Z2011,(R u57 Z3002 57)⟩,⟨⟨(R Z615 u108 108),Z4055,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1381,Z2224,Z3375⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122)⟩,⟨⟨Z336,Z3817,Z336,Z336⟩,Z1036,(R Z1869 u108 108),Z2851⟩,⟨⟨Z516,(R Z3958 u124 124),Z516,Z516⟩,(R u120 Z1221 120),(R u120 Z2056 120),(R u57 Z3118 57)⟩,⟨⟨(R Z670 u69 69),(R Z4102 u127 127),(R Z670 u69 69),(R Z670 u69 69)⟩,(R u21 Z1452 21),(R u37 Z2284 37),Z3445⟩⟩,⟨⟨⟨Z151,Z3666,Z151,Z151⟩,Z908,Z1750,Z2647⟩,⟨⟨(R u1 Z408 1),Z3863,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 (R Z1075 u69 69) 85),Z1905,(R u57 Z2917 57)⟩,⟨⟨Z542,Z3992,Z542,Z542⟩,(R u121 Z1277 121),Z2117,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z705,Z4124,Z705,Z705⟩,Z1496,Z2348,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3559,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z774,Z4159,Z774,Z774⟩,(R u32 Z1554 32),Z2421⟩,⟨⟨Z183,Z3742,Z183,Z183⟩,Z957,Z1785,(R u120 Z2692 120)⟩,⟨⟨Z472,Z3906,Z472,Z472⟩,(R u21 Z1130 21),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨⟨(R Z586 u28 28),Z4032,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1341,Z2194,Z3323⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3603,(R u65 Z66 65),(R u65 Z66 65)⟩,Z804,(R (R Z1603 u96 96) u127 127),Z2537⟩,⟨⟨(R Z294 u69 69),Z3780,(R Z294 u69 69),(R Z294 u69 69)⟩,Z990,Z1839,(R u120 Z2794 120)⟩,⟨⟨Z499,Z3938,Z499,Z499⟩,(R u85 Z1170 85),Z2042,(R u57 Z3012 57)⟩,⟨⟨Z621,Z4063,Z621,Z621⟩,Z1390,Z2231,Z3399⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),Z2615⟩,⟨⟨(R Z349 u69 69),Z3824,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1040,(R u37 Z1876 37),(R u120 Z2889 120)⟩,⟨⟨Z521,Z3963,Z521,Z521⟩,Z1235,(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨⟨Z681,Z4106,Z681,Z681⟩,(R u21 Z1462 21),(R u37 Z2296 37),Z3454⟩⟩,⟨⟨⟨Z157,Z3690,Z157,Z157⟩,Z924,Z1754,Z2655⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1080 21),(R u37 Z1910 37),(R u57 Z2922 57)⟩,⟨⟨Z546,Z4002,Z546,Z546⟩,Z1305,Z2139,(R u64 Z3221 64)⟩,⟨⟨(R Z720 u110 110),Z4131,(R Z720 u110 110),(R Z720 u110 110)⟩,Z1510,Z2383,Z3503⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z778,(R (R Z4166 u124 124) u127 127),Z778,Z778⟩,(R u32 Z1559 32),Z2439⟩,⟨⟨Z187,Z3749,Z187,Z187⟩,Z968,Z1799,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z477,Z3912,Z477,Z477⟩,(R u21 Z1141 21),(R u101 Z1985 101),(R u57 Z2949 57)⟩,⟨⟨(R Z590 u28 28),Z4040,(R Z590 u28 28),(R Z590 u28 28)⟩,(R Z1362 u28 28),Z2214,Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R u65 Z70 65),(R u65 Z70 65)⟩,Z810,(R u64 (R u32 Z1615 32) 64),Z2562⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,(R Z1011 u28 28),Z1844,Z2823⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,(R u32 Z1187 32),Z2048,(R u121 Z3039 121)⟩,⟨⟨Z645,Z4085,Z645,Z645⟩,Z1422,Z2237,Z3425⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,Z896,Z1726,Z2637⟩,⟨⟨Z365,Z3835,Z365,Z365⟩,(R u21 Z1048 21),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z528,Z3971,Z528,Z528⟩,(R u57 Z1248 57),(R u57 Z2083 57),(R u64 Z3174 64)⟩,⟨⟨Z690,Z4112,Z690,Z690⟩,(R u85 Z1475 85),(R Z2325 u110 110),Z3463⟩⟩,⟨⟨⟨Z161,Z3710,Z161,Z161⟩,Z930,Z1758,Z2662⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1085 21),(R u37 Z1915 37),(R u57 Z2927 57)⟩,⟨⟨Z551,(R Z4011 u124 124),Z551,Z551⟩,(R Z1312 u28 28),Z2143,(R u64 (R u32 Z3268 32) 64)⟩,⟨⟨Z724,(R Z4138 u124 124),Z724,Z724⟩,Z1517,Z2392,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3519,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z749,Z4146,Z749,Z749⟩,Z1543,Z2401⟩,⟨⟨Z175,Z3718,Z175,Z175⟩,Z941,Z1765,Z2677⟩,⟨⟨Z460,Z3883,Z460,Z460⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z558,Z4021,Z558,Z558⟩,Z1328,(R (R (R Z2169 u108 108) u110 110) u122 122),(R u64 (R u32 Z3280 32) 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3574,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u32 Z785 32),Z1565,(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z262,Z3757,Z262,Z262⟩,Z979,Z1811,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z489,Z3927,Z489,Z489⟩,(R u85 Z1156 85),(R u101 Z1998 101),Z2999⟩,⟨⟨Z612,(R Z4049 u127 127),Z612,Z612⟩,Z1367,(R Z2220 u108 108),Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z824 u96 96),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z332,Z3810,Z332,Z332⟩,Z1024,(R Z1866 u108 108),(R u120 Z2838 120)⟩,⟨⟨Z510,Z3950,Z510,Z510⟩,(R u32 Z1199 32),(R u120 Z2053 120),(R u57 Z3111 57)⟩,⟨⟨(R Z665 u69 69),Z4099,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1445 u96 96) u124 124),Z2243,Z3436⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z903,Z1734,Z2644⟩,⟨⟨Z402,Z3860,Z402,Z402⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z533,Z3982,Z533,Z533⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z697,(R Z4121 u124 124),Z697,Z697⟩,(R u85 Z1488 85),Z2342,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z764,(R Z4156 u124 124),Z764,Z764⟩,(R Z1547 u96 96),Z2413⟩,⟨⟨Z180,Z3724,Z180,Z180⟩,Z946,Z1774,(R u120 Z2685 120)⟩,⟨⟨Z469,Z3897,Z469,Z469⟩,(R u85 Z1111 85),(R u37 Z1960 37),(R u121 Z2941 121)⟩,⟨⟨Z565,Z4027,Z565,Z565⟩,(R Z1338 u122 122),Z2191,Z3319⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u32 Z791 32),Z1579,(R u57 Z2490 57)⟩,⟨⟨Z286,Z3774,Z286,Z286⟩,Z983,Z1817,(R u120 Z2791 120)⟩,⟨⟨Z496,Z3932,Z496,Z496⟩,(R u85 Z1167 85),Z2016,(R u57 Z3003 57)⟩,⟨⟨(R Z616 u108 108),Z4057,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1387,Z2225,Z3388⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3639,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,Z1037,(R Z1870 u108 108),(R Z2858 u127 127)⟩,⟨⟨Z518,Z3959,Z518,Z518⟩,(R u120 Z1224 120),(R u120 Z2057 120),(R u57 Z3124 57)⟩,⟨⟨Z671,Z4103,Z671,Z671⟩,(R u21 Z1456 21),(R u37 Z2285 37),Z3449⟩⟩,⟨⟨⟨Z152,Z3668,Z152,Z152⟩,Z920,Z1751,Z2649⟩,⟨⟨(R u1 Z414 1),Z3864,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1076,(R u37 Z1906 37),(R u57 Z2918 57)⟩,⟨⟨Z543,Z3996,Z543,Z543⟩,Z1288,Z2128,(R u64 Z3213 64)⟩,⟨⟨Z709,Z4125,Z709,Z709⟩,Z1500,Z2353,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,(R Z4160 u127 127),Z775,Z775⟩,(R u32 Z1556 32),(R Z2434 u127 127)⟩,⟨⟨Z184,Z3743,Z184,Z184⟩,Z959,Z1788,(R Z2697 u124 124)⟩,⟨⟨Z473,Z3907,Z473,Z473⟩,(R u21 Z1131 21),(R u37 Z1971 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z587,(R Z4033 u127 127),Z587,Z587⟩,Z1353,Z2195,Z3325⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3606,(R u65 Z67 65),(R u65 Z67 65)⟩,Z805,(R u32 Z1609 32),Z2541⟩,⟨⟨(R Z296 u69 69),Z3782,(R Z296 u69 69),(R Z296 u69 69)⟩,Z992,Z1840,Z2796⟩,⟨⟨Z500,(R Z3939 u127 127),Z500,Z500⟩,(R u85 Z1171 85),(R u120 Z2043 120),(R u57 Z3013 57)⟩,⟨⟨Z622,(R Z4064 u127 127),Z622,Z622⟩,Z1391,Z2232,Z3408⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 (R u65 Z875 65) 85),Z1712,Z2616⟩,⟨⟨(R Z350 u69 69),Z3825,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1041,(R u37 Z1879 37),(R u120 Z2895 120)⟩,⟨⟨Z522,Z3968,Z522,Z522⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨Z684,Z4107,Z684,Z684⟩,(R u21 Z1464 21),Z2299,Z3458⟩⟩,⟨⟨⟨Z158,Z3696,Z158,Z158⟩,Z925,Z1755,Z2656⟩,⟨⟨(R u65 Z437 65),Z3869,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1081 21),(R u37 Z1911 37),(R u57 Z2923 57)⟩,⟨⟨Z547,Z4004,Z547,Z547⟩,(R Z1309 u28 28),Z2140,Z3237⟩,⟨⟨(R Z721 u110 110),(R Z4132 u127 127),(R Z721 u110 110),(R Z721 u110 110)⟩,(R u32 Z1511 32),Z2387,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3568,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z779,(R Z4167 u127 127),Z779,Z779⟩,(R u32 Z1560 32),Z2470⟩,⟨⟨Z192,Z3750,Z192,Z192⟩,Z969,Z1800,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z478,(R Z3915 u124 124),Z478,Z478⟩,(R u21 Z1142 21),(R u101 Z1986 101),(R u57 Z2950 57)⟩,⟨⟨(R Z591 u28 28),Z4041,(R Z591 u28 28),(R Z591 u28 28)⟩,(R Z1363 u28 28),Z2215,Z3331⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,(R u65 Z71 65),(R u65 Z71 65)⟩,Z812,(R u64 (R u32 Z1621 32) 64),Z2563⟩,⟨⟨Z308,Z3787,Z308,Z308⟩,(R Z1013 u28 28),Z1845,Z2824⟩,⟨⟨Z504,Z3944,Z504,Z504⟩,Z1188,(R u120 Z2049 120),(R u121 Z3040 121)⟩,⟨⟨Z647,Z4086,Z647,Z647⟩,Z1423,Z2238,Z3427⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3653,(R u65 Z128 65),(R u65 Z128 65)⟩,Z897,Z1727,Z2639⟩,⟨⟨Z377,Z3841,Z377,Z377⟩,(R u21 Z1050 21),(R u101 Z1889 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z529,Z3975,Z529,Z529⟩,(R u57 Z1251 57),(R u121 Z2093 121),Z3178⟩,⟨⟨Z691,(R Z4113 u127 127),Z691,Z691⟩,(R u85 Z1478 85),Z2330,Z3465⟩⟩,⟨⟨⟨Z163,Z3712,Z163,Z163⟩,Z932,Z1759,Z2663⟩,⟨⟨(R u65 Z447 65),Z3875,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1102,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨Z554,(R Z4012 u124 124),Z554,Z554⟩,Z1313,(R (R (R Z2164 u108 108) u110 110) u122 122),(R u64 (R u32 Z3271 32) 64)⟩,⟨⟨Z736,Z4139,Z736,Z736⟩,Z1525,Z2394,Z3510⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
