import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2752871 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 15302418532) (lf 548869) (lf 548869)) (lf 125905692598437) (lf 1794253) (lf 3187075)) (node (lf 86321394720901) (lf 16040452263) (lf 117112082825364) (lf 3227973)) (node (lf 47830433718279) (lf 855784546461073558) (lf 107598678076773038304280612) (lf 15033565200)) (node (lf 51131384569883) (lf 1728707) (lf 1957999) (lf 13422362659))) (node (node (node (lf 4630618117) (lf 16913072200) (lf 4630618117) (lf 4630618117)) (lf 88858040197222780681601030) (lf 15906480269) (lf 3490067)) (node (lf 82814444134824463330082835) (lf 1466419) (lf 48934106603593) (lf 3490127)) (node (lf 118208171532435) (lf 4094124083) (lf 108203214755541699262988326) (lf 125354526933016)) (node (lf 86441664369572614550798358) (lf 125907571875973) (lf 958547) (lf 2031779))) (node (node (node (lf 4765048839) (lf 15302656100) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 5436416017) (lf 3375401)) (node (lf 46731190542357) (lf 11363716799950764785700) (lf 52232909938719) (lf 3211615)) (node (lf 10330320810210796666888) (lf 33538661785629) (lf 57731273269289) (lf 117658213859356)) (node (lf 2214846489) (lf 127008023060679) (lf 1859763) (lf 100067638165556))) (node (node (node (lf 40133852274697) (lf 2064632) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 14295916691) (lf 3506485)) (node (lf 117110136316053) (lf 11437260579116744491030) (lf 14966972575) (lf 3391859)) (node (lf 1269787) (lf 12819325087) (lf 1049465172316979368) (lf 15033679902)) (node (lf 417827) (lf 99135754527527676485877768) (lf 16980599003) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 1053962173398220994) (lf 3293443)) (node (lf 25840603766799) (lf 3288719401) (lf 48934106488855) (lf 3342663)) (node (lf 47832446984211) (lf 101717107875993) (lf 130307766132933) (lf 86871619387416)) (node (lf 88521223397525) (lf 55530505183301) (lf 16040714415) (lf 14362001443))) (node (node (node (lf 11074084997) (lf 126458065109076) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 100949364644900102929432590) (lf 3490073)) (node (lf 14161191059) (lf 3959873587) (lf 1794139) (lf 3473749)) (node (lf 118209782210711) (lf 12685107379) (lf 128108608413863) (lf 16644243480)) (node (lf 105014166282395) (lf 8412634141899923931268) (lf 974931) (lf 100066832859176))) (node (node (node (lf 11208351879) (lf 2031840) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 114912724066449) (lf 3506473)) (node (lf 46732801187861) (lf 11363716799950764670996) (lf 15101321435) (lf 3391845)) (node (lf 10330573015638421454856) (lf 139100905971869) (lf 7047028777) (lf 10469859356)) (node (lf 88521357631641) (lf 118211393151111) (lf 7852564533) (lf 116560312827956))) (node (node (lf 92919001325703) (lf 11611185293) (lf 1744981) (lf 3473719)) (node (lf 117110136283269) (lf 11437512784544503480342) (lf 123709957996704) (lf 3219847)) (node (lf 87421711769747) (lf 860289795624386718) (lf 1941739) (lf 16644292638)) (node (lf 1466531) (lf 128106595147913) (lf 16980590828) (lf 12214689846)))) (node (node (node (node (lf 1204359) (lf 2064579) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 7315529805) (lf 3482023)) (node (lf 96216999387271) (lf 3288670225) (lf 103367511432038939215151126) (lf 3490121)) (node (lf 87421443301523) (lf 136901614280873) (lf 1062977070778040484) (lf 98966247473176)) (node (lf 720662262378037388) (lf 55531042021381) (lf 7449976881) (lf 15301640227))) (node (node (node (lf 11074183301) (lf 16913170516) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 14966972615) (lf 3522845)) (node (lf 7748434236364146507923) (lf 12148170899) (lf 14967070875) (lf 3408215)) (node (lf 7896026205551489900690) (lf 16845856923) (lf 1071984270166769830) (lf 10940022812)) (node (lf 8191075032088930599054) (lf 56630687899719) (lf 811091) (lf 116559507521576))) (node (node (node (lf 7305658333200028598407) (lf 16644866148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532077) (lf 1728595) (lf 3244331)) (node (lf 117108257235091) (lf 103915996881045) (lf 123710025162911) (lf 3408231)) (node (lf 101715631349911) (lf 1135011022027194524) (lf 136904835915977) (lf 10940039198)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 7986667575) (lf 126455917625396))) (node (node (lf 92919001325701) (lf 1433647) (lf 102762974726248130400632900) (lf 3375425)) (node (lf 1237015) (lf 105015777091735) (lf 15101198496) (lf 10939924496)) (node (lf 837756402579759250) (lf 1441185969645944864) (lf 1941613) (lf 12080021539)) (node (lf 55528357437477) (lf 936859236700815496) (lf 16980476092) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (lf 56628540153895) (lf 15906513101) (lf 3211535)) (node (lf 7674638247921714299016) (lf 97318524493969) (lf 122060220809414) (lf 3244363)) (node (lf 118208171548823) (lf 1116994424628740264) (lf 1892455) (lf 109961363914776)) (node (lf 18144022454295) (lf 117111747322053) (lf 860209) (lf 1925155))) (node (node (node (lf 2617319431) (lf 14362173526) (lf 2617319431) (lf 2617319431)) (lf 10920940892388331929636) (lf 16040714383) (lf 3522847)) (node (lf 29139004465171) (lf 1482805) (lf 51133398294557) (lf 3539287)) (node (lf 18143619768329) (lf 4094124061) (lf 57731273498697) (lf 10469531676)) (node (lf 18144022470681) (lf 98531217785703672605851654) (lf 2056419) (lf 126455112319016))) (node (node (node (lf 40134925950983) (lf 2031723) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 6107619411) (lf 3375413)) (node (lf 86321931657349) (lf 846776247694688404) (lf 14967070935) (lf 3285391)) (node (lf 828750302635278484) (lf 4228309039) (lf 136904835899561) (lf 10603749406)) (node (lf 725166411895472272) (lf 99135754527527676485877828) (lf 16712007864) (lf 12214362166))) (node (node (lf 110512261243017) (lf 12819243183) (lf 102762974726246480931749908) (lf 3506497)) (node (lf 17044108140551) (lf 855785096552530086) (lf 1876069) (lf 9664225296)) (node (lf 981886983952621714) (lf 680003) (lf 139104127590573) (lf 548899)) (node (lf 55528894341157) (lf 647235) (lf 16779034814) (lf 14362894422))))) (node (node (node (node (node (lf 548871) (lf 15435874371) (lf 548871) (lf 548871)) (lf 99517145063557) (lf 1695939) (lf 3195139)) (node (lf 95117487743109) (lf 16040583343) (lf 117112082825364) (lf 3260741)) (node (lf 47832447000599) (lf 101717107974313) (lf 107598678058756990325784612) (lf 16644177936)) (node (lf 51131384602653) (lf 1859779) (lf 7449927727) (lf 13423108168))) (node (node (node (lf 2483200005) (lf 117661971955796) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 1062963875027648652) (lf 3375385)) (node (lf 10134659219) (lf 3691421747) (lf 48934106603545) (lf 3375445)) (node (lf 118209782145171) (lf 8254906427) (lf 108203214782563847118569510) (lf 126454038577176)) (node (lf 86441664369572614550798350) (lf 125908377247941) (lf 958515) (lf 2064419))) (node (node (node (lf 10134560903) (lf 15436873830) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123428) (lf 123709085573321) (lf 3408169)) (node (lf 46730922074117) (lf 11363716799950764785684) (lf 52232641437727) (lf 3318163)) (node (lf 84628054144109948558278664) (lf 139100906021045) (lf 7047258185) (lf 15033663516)) (node (lf 2214846481) (lf 118210990497927) (lf 1728691) (lf 12080144436))) (node (node (lf 40134926016521) (lf 12685025453) (lf 14698602707) (lf 3522869)) (node (lf 99516339626117) (lf 11437512784544503578662) (lf 8265145767599913156766) (lf 3252619)) (node (lf 17044376608787) (lf 12819292335) (lf 893035) (lf 125354929586206)) (node (lf 811043) (lf 99135754527527676485861384) (lf 16980598971) (lf 15033876534)))) (node (node (node (node (lf 1204357) (lf 2031683) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 1679437) (lf 3326211)) (node (lf 43432789811215) (lf 3288703017) (lf 52232641470535) (lf 3375433)) (node (lf 47830836371463) (lf 136901614297257) (lf 130307766132901) (lf 10200834072)) (node (lf 103914654638235) (lf 55531042054213) (lf 1076488969238724782) (lf 14362632278))) (node (node (node (lf 13221568645) (lf 14227955796) (lf 13221568645) (lf 13221568645)) (lf 100616656707719) (lf 14027448519) (lf 3522841)) (node (lf 10403111059) (lf 3691405331) (lf 6376104027) (lf 3490133)) (node (lf 118209782145159) (lf 12685107355) (lf 1071984270166999238) (lf 16912678936)) (node (lf 122606352326811) (lf 8412670172895966150788) (lf 974899) (lf 11274838056))) (node (node (node (lf 11208417415) (lf 2064608) (lf 11208417415) (lf 11208417415)) (lf 10994736881380318609442) (lf 123709085556881) (lf 3522857)) (node (lf 46732801122309) (lf 103916265447603) (lf 123710025195679) (lf 3457381)) (node (lf 10330573015638421438472) (lf 139100905906333) (lf 136904835916005) (lf 16644276252)) (node (lf 123705863954589) (lf 127008023044231) (lf 7852433461) (lf 117659824472116))) (node (node (lf 110512261111943) (lf 15906218149) (lf 51133264076869) (lf 3506487)) (node (lf 6641530511650192507012) (lf 93696104730988573316399126) (lf 15101313184) (lf 3416479)) (node (lf 120407194837147) (lf 4228358177) (lf 1958123) (lf 16912728094)) (node (lf 1859747) (lf 128107132035269) (lf 139105000063164) (lf 16644489270)))) (node (node (node (node (lf 1335431) (lf 116561655005256) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 6241755205) (lf 3514795)) (node (lf 927837191354310790) (lf 401449) (lf 103367511405016791359471638) (lf 3539273)) (node (lf 100615582834835) (lf 136901614280857) (lf 1044961022799544484) (lf 100065759117336)) (node (lf 846763051944411276) (lf 97926090784102505085681668) (lf 909393) (lf 15302156388))) (node (node (node (lf 13221666949) (lf 15034138710) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 16040714439) (lf 3359007)) (node (lf 1220629) (lf 12550856883) (lf 14698569883) (lf 3424599)) (node (lf 7896026205551489900678) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 92369446043676)) (node (lf 8191210140627843072142) (lf 47833655336967) (lf 811059) (lf 117659019165736))) (node (node (node (lf 1122313) (lf 16913301604) (lf 1122313) (lf 1122313)) (lf 1433763) (lf 5839167571) (lf 3309867)) (node (lf 99516339626131) (lf 846777897163571364) (lf 15101321423) (lf 3457383)) (node (lf 101715631349909) (lf 1564735) (lf 136904835915945) (lf 92369580261406)) (node (lf 123705863938201) (lf 1646665) (lf 2040040) (lf 12080472116))) (node (node (lf 110511187370117) (lf 4228259887) (lf 102762089264516544363790356) (lf 3408193)) (node (lf 17044108140563) (lf 101717107859607) (lf 6913040483) (lf 92368640737296)) (node (lf 981871590655615122) (lf 1597507) (lf 7315693645) (lf 12080930868)) (node (lf 29139809902597) (lf 1044945627757707400) (lf 16040845503) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613383) (lf 14027432077) (lf 3457297)) (node (lf 7674638256168252833928) (lf 97318390276241) (lf 122060220809366) (lf 3260747)) (node (lf 100615582834823) (lf 1116994424494424216) (lf 57731273252903) (lf 116558433779736)) (node (lf 34636831121431) (lf 125907840344261) (lf 13577299093589848621104) (lf 1335403))) (node (node (node (lf 2617368583) (lf 15772336214) (lf 2617368583) (lf 2617368583)) (lf 10920940888539839889416) (lf 1712209) (lf 3309861)) (node (lf 46731190509587) (lf 29140480991253) (lf 51132995575837) (lf 3178845)) (node (lf 18143619751945) (lf 4094074925) (lf 57731273498665) (lf 13087506460)) (node (lf 18144022470673) (lf 118211393167559) (lf 2056403) (lf 11275165736))) (node (node (node (lf 22541666164741) (lf 2031851) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 5839151123) (lf 3391797)) (node (lf 117108525703317) (lf 846777897163456660) (lf 14967070879) (lf 3457393)) (node (lf 828746454143238280) (lf 4228309023) (lf 128108474212521) (lf 109961766567966)) (node (lf 1335331) (lf 99135164195684672269221896) (lf 16712007864) (lf 13087719478))) (node (node (lf 7379454317793297612932) (lf 16040468655) (lf 102762974726248130400518164) (lf 3522881)) (node (lf 30238650343447) (lf 855785096552530070) (lf 55531981545509) (lf 13087408144)) (node (lf 1286173) (lf 811075) (lf 139104127393965) (lf 1597475)) (node (lf 55528894275589) (lf 12175328519692063703106) (lf 15973728446) (lf 1835075))))) (node (node (node (node (node (lf 548883) (lf 15436636262) (lf 548883) (lf 548883)) (lf 125906229469349) (lf 1794255) (lf 3227907)) (node (lf 112710479126669) (lf 16040452239) (lf 14295793812) (lf 3211591)) (node (lf 30238650327059) (lf 101717107974297) (lf 107598678076773038304034852) (lf 16912613392)) (node (lf 85837127663781805736280084) (lf 1613893) (lf 16040911055) (lf 14227767331))) (node (node (node (lf 4630814725) (lf 15034122324) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 5436465223) (lf 3408153)) (node (lf 10403094675) (lf 3959857203) (lf 48934106505241) (lf 3391829)) (node (lf 100615985488007) (lf 94905178124558541550665754) (lf 128108608643271) (lf 10201423896)) (node (lf 86441664369572614550765582) (lf 125908377182341) (lf 1007735) (lf 2064547))) (node (node (node (lf 11208302727) (lf 1835115) (lf 11208302727) (lf 11208302727)) (lf 8560118005452542083208) (lf 123709085573265) (lf 3424553)) (node (lf 46732801155093) (lf 11363716796102272647188) (lf 1576312102422429726) (lf 3514795)) (node (lf 10330573015638421454868) (lf 139100906021021) (lf 7047258153) (lf 125354795368476)) (node (lf 2214830105) (lf 127007083520135) (lf 137454121795762) (lf 13087703092))) (node (node (lf 40134926082057) (lf 15906250925) (lf 14430134419) (lf 3359031)) (node (lf 117108525670533) (lf 11437512784544503578646) (lf 123710025113761) (lf 3449251)) (node (lf 32437673631771) (lf 12819292319) (lf 909419) (lf 126454441230366)) (node (lf 1351843) (lf 110514274869385) (lf 2056411) (lf 125356540198966)))) (node (node (node (node (lf 1335429) (lf 2031811) (lf 1335429) (lf 1335429)) (lf 8412490009117514285188) (lf 5436448837) (lf 3350935)) (node (lf 9961593105863934074886) (lf 3288703017) (lf 103367511432038939215151174) (lf 3408201)) (node (lf 47832447049751) (lf 136901614297241) (lf 130307497435301) (lf 10939990040)) (node (lf 88521223348365) (lf 46734143692805) (lf 909421) (lf 1835043))) (node (node (node (lf 10000375941) (lf 15772319828) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 14966989007) (lf 3440925)) (node (lf 14161207443) (lf 12282405043) (lf 6241869851) (lf 3539285)) (node (lf 6715326495144419672198) (lf 12819325083) (lf 1071984270166999206) (lf 86871887822876)) (node (lf 105014166282391) (lf 1630279) (lf 1007715) (lf 13087604776))) (node (node (node (lf 13355901063) (lf 126459138850916) (lf 13355901063) (lf 13355901063)) (lf 1433773) (lf 123709085524113) (lf 3162411)) (node (lf 86321931657363) (lf 101716973740181) (lf 123710025162959) (lf 3539301)) (node (lf 88520954929301) (lf 851282596235411612) (lf 128108608659657) (lf 16912711708)) (node (lf 123705863954585) (lf 7896134315035445444742) (lf 7986798679) (lf 15033860148))) (node (node (lf 84122371432581) (lf 15906349229) (lf 48933972254741) (lf 3522871)) (node (lf 7822122132367603810436) (lf 105015777091763) (lf 123709957996704) (lf 3383707)) (node (lf 120407060603027) (lf 516145) (lf 1925347) (lf 11274616867)) (node (lf 1351717) (lf 128106595131529) (lf 16980590780) (lf 16912924726)))) (node (node (node (node (lf 1597575) (lf 117661166649416) (lf 1597575) (lf 1597575)) (lf 56628003282983) (lf 7315628109) (lf 3547567)) (node (lf 82209907429036952849055752) (lf 3288670225) (lf 103367511432038939215052822) (lf 3162443)) (node (lf 118207768879251) (lf 136901614182553) (lf 1062975421309026468) (lf 10201096216)) (node (lf 846764701413179532) (lf 97926681079912863791333380) (lf 893009) (lf 15435874339))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 16040845519) (lf 3440927)) (node (lf 29138736029715) (lf 12282388627) (lf 16846119067) (lf 3473751)) (node (lf 7896026205551422750854) (lf 1548349) (lf 1908841) (lf 98966515908636)) (node (lf 8191210140077751713934) (lf 56630687948871) (lf 679987) (lf 15033761832))) (node (node (node (lf 22541129293831) (lf 16644882534) (lf 22541129293831) (lf 22541129293831)) (lf 1532079) (lf 6107603027) (lf 3326251)) (node (lf 117108525670547) (lf 846777897163571348) (lf 123710025097375) (lf 3506535)) (node (lf 101715094446217) (lf 4228341815) (lf 128108608430249) (lf 98966650126366)) (node (lf 123705863938193) (lf 40136939708425) (lf 16712007864) (lf 16644472884))) (node (node (lf 110512261111941) (lf 7449468967) (lf 102762974726248130400632852) (lf 3440961)) (node (lf 30238247673875) (lf 105015642841239) (lf 15504023779) (lf 98965710602256)) (node (lf 981886983952629915) (lf 565315) (lf 7315693613) (lf 12214255651)) (node (lf 55528894308389) (lf 1044949476249747592) (lf 16779165918) (lf 14228676692)))) (node (node (node (node (lf 1409359877) (lf 13422649416) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 15906480325) (lf 3358995)) (node (lf 1204243) (lf 97318457409704) (lf 118211594469526) (lf 3293515)) (node (lf 118207768879239) (lf 1531963) (lf 108203214782563847118798918) (lf 117657945423896)) (node (lf 52229017165847) (lf 125908377215173) (lf 974965) (lf 1925283))) (node (node (node (lf 2617434119) (lf 16644751446) (lf 2617434119) (lf 2617434119)) (lf 10920940892388331929608) (lf 5436465225) (lf 3227943)) (node (lf 46732801122323) (lf 33538661720085) (lf 1567303803656044572) (lf 3277149)) (node (lf 48929945329673) (lf 4094074909) (lf 7047274569) (lf 109961632350236)) (node (lf 2214846493) (lf 127007486189767) (lf 2056371) (lf 16644374568))) (node (node (node (lf 40134925950981) (lf 2064491) (lf 40134925950981) (lf 40134925950981)) (lf 4094042157) (lf 14430150867) (lf 3424565)) (node (lf 99516071190661) (lf 1499191) (lf 14967038159) (lf 3482023)) (node (lf 828750302635278472) (lf 4228243487) (lf 136904835670185) (lf 116558836432926)) (node (lf 303139) (lf 99135754491495030974873608) (lf 2056315) (lf 109963377180726))) (node (node (lf 24740957921293) (lf 12819226791) (lf 14295908548) (lf 3547567)) (node (lf 47830836387863) (lf 828762948696850582) (lf 64328208785445) (lf 109960827043856)) (node (lf 33537051025429) (lf 1614019) (lf 1067481769849749676) (lf 1335363)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 137454927200446) (lf 1835203))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876611) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 1794243) (lf 3252619)) (node (lf 112710479093893) (lf 1450033) (lf 1761367) (lf 3227975)) (node (lf 47830836371475) (lf 136901614297269) (lf 130307766132963) (lf 85772107743256)) (node (lf 85837127663781805736230924) (lf 46734412161093) (lf 16040911023) (lf 14228414548))) (node (node (node (lf 10000343173) (lf 125358553464916) (lf 10000343173) (lf 10000343173)) (lf 96218610196615) (lf 6375989319) (lf 3473689)) (node (lf 12013707411) (lf 3557187603) (lf 48933972287513) (lf 3424597)) (node (lf 118208171532423) (lf 12819341499) (lf 131407277777095) (lf 15771828248)) (node (lf 88521357615255) (lf 7822338331541218279556) (lf 974947) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 1925344) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123400) (lf 123709085556937) (lf 3457321)) (node (lf 46731190509573) (lf 93091568025196665124454420) (lf 123710025195735) (lf 3375461)) (node (lf 10330573011789929414664) (lf 139100905971885) (lf 57731139051561) (lf 126454307012636)) (node (lf 2214797329) (lf 127008023109831) (lf 7852564565) (lf 109963242962996))) (node (node (lf 110510650499207) (lf 12684992677) (lf 8043744303020015894674) (lf 3408183)) (node (lf 117110136348821) (lf 11437512780695877238806) (lf 15101313232) (lf 3187075)) (node (lf 50029859676187) (lf 12819226783) (lf 876643) (lf 10604077086)) (node (lf 1368227) (lf 128107132035271) (lf 2056379) (lf 126456051843126)))) (node (node (node (node (lf 1597573) (lf 2064451) (lf 1597573) (lf 1597573)) (lf 8412526040113556504708) (lf 6241787981) (lf 3416479)) (node (lf 87420906365063) (lf 401453) (lf 103366625961301253300994070) (lf 3457353)) (node (lf 47832446984199) (lf 101716973658265) (lf 1062977070778040516) (lf 92369177608216)) (node (lf 103914654638229) (lf 55531042086981) (lf 7449976913) (lf 1835171))) (node (node (node (lf 11074117765) (lf 16644735060) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 16040730831) (lf 3490077)) (node (lf 14161240211) (lf 12550840499) (lf 6376087635) (lf 3359063)) (node (lf 7895918115861830975622) (lf 12550824091) (lf 1044962122311188646) (lf 10469269532)) (node (lf 122606218076311) (lf 47834058006599) (lf 1007667) (lf 109962437656616))) (node (node (node (lf 13356032135) (lf 15301697636) (lf 13356032135) (lf 13356032135)) (lf 1417379) (lf 941365585509941392) (lf 3195179)) (node (lf 99516071190675) (lf 103916265447573) (lf 15101321431) (lf 3359079)) (node (lf 101715094462613) (lf 1135011022429913244) (lf 128108608659625) (lf 10603487262)) (node (lf 123705863954577) (lf 8486430125394151096454) (lf 7986798647) (lf 125356405981236))) (node (node (lf 110510650499205) (lf 15906218125) (lf 64327403610133) (lf 3359035)) (node (lf 7822230220957683957892) (lf 101717107957911) (lf 123709957996704) (lf 83572547584016)) (node (lf 120409073901723) (lf 499745) (lf 2056427) (lf 11275624488)) (node (lf 29140078370853) (lf 1044949476249747652) (lf 139105000063164) (lf 13422362691)))) (node (node (node (node (lf 1335443) (lf 15034024008) (lf 1335443) (lf 1335443)) (lf 30239321546759) (lf 14027432133) (lf 3383707)) (node (lf 7674566190327676371080) (lf 401425) (lf 103367511432038389123694614) (lf 3195211)) (node (lf 87421443301511) (lf 833265998702641304) (lf 1062977070777794724) (lf 13087473688)) (node (lf 1302559) (lf 97926681115943859833552900) (lf 892977) (lf 15436374118))) (node (node (node (lf 1105927) (lf 126458199326806) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 14966972559) (lf 3490079)) (node (lf 46730922074131) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 3490135)) (node (lf 1253401) (lf 4094124085) (lf 7047274597) (lf 100066027552796)) (node (lf 1318945) (lf 56630687883271) (lf 111830139851395718072385586) (lf 125355600674856))) (node (node (node (lf 22541666164743) (lf 16913317990) (lf 22541666164743) (lf 22541666164743)) (lf 1532067) (lf 5704933395) (lf 3440941)) (node (lf 117110136283283) (lf 828761849185206420) (lf 15101321375) (lf 3539303)) (node (lf 720660063086346376) (lf 4228341791) (lf 136904835899593) (lf 100066161770526)) (node (lf 123705863905425) (lf 57729259986953) (lf 2039992) (lf 16912908340))) (node (node (lf 110512261177481) (lf 11879702695) (lf 102762974708232082422267924) (lf 3473729)) (node (lf 47830433718291) (lf 105015642742935) (lf 8634112179769926238370) (lf 100065222246416)) (node (lf 981886983818403986) (lf 581699) (lf 139104127590605) (lf 12215148598)) (node (lf 55528088969221) (lf 1044949476249731208) (lf 16779165886) (lf 14362001475)))) (node (node (node (node (lf 4630585349) (lf 16644636744) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 13758931085) (lf 3391763)) (node (lf 1543675923) (lf 97318457409680) (lf 122060220711062) (lf 3342667)) (node (lf 100615985488019) (lf 4228358203) (lf 108203214782563847118798886) (lf 15033630744)) (node (lf 52231030431767) (lf 117111478853765) (lf 958563) (lf 2031651))) (node (node (node (lf 4764917767) (lf 16913186902) (lf 4764917767) (lf 4764917767)) (lf 10920940892388331913224) (lf 5436448841) (lf 3309863)) (node (lf 29139004497941) (lf 11363464594523139899412) (lf 1826911) (lf 3342685)) (node (lf 48930482233353) (lf 4094009373) (lf 7047274537) (lf 116558702215196)) (node (lf 18144022437905) (lf 113812943986823) (lf 1859795) (lf 16912810024))) (node (node (node (lf 22541666230281) (lf 2064619) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 14698586323) (lf 3473717)) (node (lf 117108257235077) (lf 34638307680295) (lf 14967038111) (lf 3359091)) (node (lf 828750302635262088) (lf 12819325111) (lf 1117020816129425576) (lf 117658348077086)) (node (lf 319523) (lf 99135754527523827993837576) (lf 2072827) (lf 116560447045686))) (node (node (lf 42333143965709) (lf 11745419407) (lf 14295908500) (lf 3178821)) (node (lf 30238247673863) (lf 855785096552431766) (lf 107598678076773038304280644) (lf 117657408552976)) (node (lf 51129237069845) (lf 1630403) (lf 1135037413930401964) (lf 1597603)) (node (lf 99517413531813) (lf 1679555) (lf 3162371) (lf 15301640259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1242431c2ad05f5 0x1bac364486588a6 0x12542d4848e90cf 0x188c30b86af091f) (w 0x31416144958292 0x1262434c2a30b96 0x1bb4357486b89ba 0xb9a437c68b10db)) (q (w 0x1b4c33585210b66 0x1ad435b86110c26 0xec42a08219091e 0x1bb433246118ba2) (w 0xb94439c62310e3 0x21d606282a3028a 0x21de08184a30289 0x5c243cc5bb0be9))) (q (q (w 0x5e20c4c189014a 0x6440ca887b8656 0x21fe436862290fb 0x12940a488818922) (w 0x16d4248488380c2 0x16ec23f48858b56 0xa8c17248878bd2 0x177c2f44889821a)) (q (w 0x114c25084749117 0x223e08c849a911b 0x1744250810d0925 0xeec24f489188a6) (w 0xe7c2404893899a 0x2fc161489581d2 0x225e2da85a1067a 0x57244cc88b0fad)))) (q (q (q (w 0x13cc28e415d839a 0x2276070847e9137 0x1a8a44fc55d0bb5 0x19ca450c6af0dda) (w 0x177c2f648a38dd6 0x185c36f85b6914b 0xc3c18987bc8dbf 0x177c1a385ec914f)) (q (w 0x22ae2a885d29153 0x210c456c8171092 0x1976372865c915f 0x205c3da889f1091) (w 0x1b4c36e86b49163 0x22d643886589167 0x1a9245bc5b10a05 0x155c39448b98dd6))) (q (q (w 0x196a45dc7190e42 0x22f61b888a39146 0x196c16248bf857e 0xf0424e48c18c1e) (w 0x18b437286a69187 0x11f2316c18708f2 0xc543ea46a78732 0x17aa462c8a70f4e)) (q (w 0xf0c24f48c78bbe 0x227a465c4df1193 0x21c433848cd8622 0x19d432e82c8919f) (w 0x22fe45f83710b46 0xafe16485a3057d 0x1a72164c6130c5d 0x92c1fd86530d86))))) (q (q (q (q (w 0x11cc2d0847a8c27 0x11ee19a85ec88e7 0x18be125860d0ca9 0x140a32ac45d08fd) (w 0xd242f6469d8b66 0x223e26f888e91a3 0x234e1f9841707e9 0x196a46ac26104b1)) (q (w 0x203400d48d78dd6 0xc543f5480d8f42 0x1b1433048d98612 0xb1446ec6ab11b7) (w 0x1b7435448df88ee 0x140c23b88e18d96 0x23961e1849c91c7 0x962473c5df11a1))) (q (q (w 0x1b1435548e986be 0x23ae2e588de8d57 0x1d82476c3110ba9 0x912477c1d30392) (w 0x17c2478c1e503ce 0x73427548f38ae2 0x23de37686ce91eb 0x178425b48f98d8e)) (q (w 0x23f62da847691f7 0x13ba329c6530495 0x212247fc1cd09ae 0xa7a480c7b5062a) (w 0x91c122836304c2 0x14a42e9429f85fe 0x1c6c18987c88a53 0x1c4418387129207)))) (q (q (q (w 0xc3418987c0920b 0x1bac3214905920a 0xb0411c89078cb6 0x24260fa82930a8a) (w 0x19b424b86150d71 0x24362ef85f49217 0x1812377c0630ddd 0x1c328890f8dc6)) (q (w 0x144c135857e9223 0xd1c12c457f8a1e 0x191637286449227 0x1a62489c3431225) (w 0x243e1fd8007121e 0xb5a48ac6e30d31 0x15dc2874917855a 0x246e2bb85109233))) (q (q (w 0x96248ec2a305c5 0x140a48fc3450696 0x1834305492183ea 0x183615880b08c17) (w 0x11c4491c5b109fd 0x183e30786a50d92 0x19ac364c6c50d6d 0x249e0fa8238924b)) (q (w 0xacc12c49298a8a 0x24b62f085c49257 0x24be0fa85470a05 0x24c622985d10919) (w 0x2222499c925091d 0x179c12c48898ba2 0x24de49282e6926b 0x18aa348c6c50d21)))))) (q (q (q (q (q (w 0xe2c238462b8c2a 0x24ee06087349273 0x18163038605000d 0x181e032854707bd) (w 0x24f63e3838b0f9d 0x24fe3f2838b0fb9 0x192a4a0c2ad05a5 0x1854336464b8c2a)) (q (w 0x250e11482588cdb 0x92a30ac6150cc5 0xc1c48b46639222 0x1946328824a9223) (w 0x1b6a34cc69907f5 0x150c1ec46db8dba 0x16f416c49458716 0x18924a3c34911a2))) (q (q (w 0x24a232dc65b0dd6 0x30439e49498526 0x253643386429297 0xb524a7c03105a9) (w 0x314162426784ce 0x1b7434749518b96 0x24ea4a9c6270d1f 0xc1c4a0493b818a)) (q (w 0x255e183886292ab 0x18924acc5790a21 0x257623b895b9172 0x17fe30085ff000d) (w 0x191a300c3070bb1 0x257e31386478dba 0x40c43b887f0925 0x124a4b0c4530ba2)))) (q (q (q (w 0x18544a84963926e 0x24d62b7893492cb 0x259e23a895b0289 0x25a60ee81e112a1) (w 0xba24b5c0ff0291 0x17da4b6c5d106b6 0x16ac170496f8bbe 0xba61a982e185d2)) (q (w 0xd324b8c0fd0ead 0x1994173497384da 0x236c16146178c2e 0x52246dc59d0c52) (w 0xe94242495392a6 0x25de059848292eb 0x2c606a81690161 0x1902036c06d012d))) (q (q (w 0x199633289798dda 0x258a4bdc2910e09 0xc542ed49638ba2 0x25fe1ad891c92fb) (w 0x17124c0c45d0935 0x1b24c1c331065e 0x1e40af406d8102 0xbac4928492930b)) (q (w 0x9441a842eb8ba2 0x128c3e5434f869e 0xb0a1a8c7110f92 0x128c4184987916a) (w 0xa4c2a4823c9313 0x26361c284849317 0x263e06081c512c1 0x12024c8c64b0471))))) (q (q (q (q (w 0x128c4c7499388ba 0x265637686c6931f 0xb144cbc5b30a01 0x8f44af814a9333) (w 0x25824cdc0650a92 0x19411e49618946 0x14724cfc549133b 0x1cda4d0c4930b62)) (q (w 0x59c30949a38182 0x256c0a149a582ca 0x152c27a852e8287 0x2c004812e934f) (w 0x3040a18476825f 0x253c4aa41438372 0x131c24c494f855a 0x22dc23b49a988c6))) (q (q (w 0x11d245bc5c70716 0x1bf24d5c8651142 0x17e237ec06500be 0x171c23b49ad89ae) (w 0x26c62ab85d8935f 0x26ce29188b30925 0x944157820d05a5 0x26de37586d0936b)) (q (w 0x13e026804f05f9 0xf7a4dcc5b10a41 0x13d429649bb90de 0x26fe2a885d8937b) (w 0x128444688a10925 0x223622985cd0762 0x16cc36286d50a41 0x173424982eb0d6e)))) (q (q (q (w 0x1ade22384f085d7 0x17aa450c8e109fd 0x1b7436948e18ae2 0x1a964db86a48da7) (w 0x114c49e84a108ed 0x25e436749b787a6 0x22604489a48d9f 0x1b2a4bcc5810be9)) (q (w 0x16f416a46cb8dba 0x26e64dc84929383 0x124c28189950d5d 0x265627983b10716) (w 0x14ba46ac27911a9 0x170416949c3808e 0x271622083e28b83 0x1a4e3c41909e1))) (q (q (w 0x1f44d2460b8c16 0x6160dd8185030e 0x127a0c3c4c7093d 0xec417549a5899e) (w 0x23a61b188e89393 0x682105c20b05ad 0x18d423b847102fe 0x1acc37686e50d46)) (q (w 0x12841c584910d5e 0xbe20bfc5c708a6 0x177c1b185f70502 0x218c13e82fc8c6b) (w 0x18d412c427d855a 0x147a1a3c3470686 0x99c16b46af89e6 0x1ace267849a84cf))))))) (q (q (q (q (q (q (w 0x218a33dc67d0cf5 0x13cc29046e591d2 0x6f40bf48638762 0x218e2e688629397) (w 0x207a1a3c2ad068d 0x4409849cd894a 0x12c17c41318266 0x273e25088648267)) (q (w 0x12324d5c4531355 0x19f431c49d18762 0x274e28485e88c73 0x275624983ad07e1) (w 0x177417283530bf1 0x245434045af8b5e 0x1fb2340c39507f6 0x17e248ac76b021a))) (q (q (w 0x275e49a825906c2 0x2766410838b10a5 0x4d615682b10269 0x79401782690419) (w 0x9a60f482b6805f 0x162a15bc37f07a1 0xdfc1e743d18ad6 0x13de1c184f6879f)) (q (w 0x119a1e6c37f0799 0xdf41d544678702 0xe9e1be83a68757 0x8ca1d4c37d0751) (w 0x79c11a423383ce 0x15ae2b4857c846b 0x83a106c1e50419 0x79446a420f83ca)))) (q (q (q (w 0x8860ef82208afb 0xe5a111c1df0445 0xdd41ca439786ea 0xee61bb83b8872b) (w 0x7f21c9c3750725 0x49c46541fd83ba 0x232e183894e8b17 0x218a036c1d100d9)) (q (w 0x172449741d18a72 0x2356086896c90c7 0x26ca497c2571369 0x16942d7494f8b9a) (w 0x16be2e689948b4b 0x1a304c609000d 0x187405040078c06 0x187630f80a08c07))) (q (q (w 0x92a050c6210141 0x193c125461f8c9a 0x97e32b825e8497 0xfea192c66f0649) (w 0x1a5c1fd46218d2a 0x193e34d83fa8c9b 0x10a21fdc69f07f5 0x1b842db44298d42)) (q (w 0x18ce37686328b6f 0xc92301c6ed0c05 0x1bac30e43258dda 0x16de37585b68c3b) (w 0x18a230dc6dd0c35 0x1b1431b46298d8a 0x28636280a08c6f 0x18c2214c6c50851))))) (q (q (q (q (w 0x1b9c30f46318cfa 0x188637386208c3f 0x92a003c6e9000d 0x1ba4326424b8dd2) (w 0x18f6371863c8c9b 0x1a0a32bc6e30d0d 0x1b64327466f8db2 0x182636186088c9f)) (q (w 0x6a201c4030035 0xdf400d43818702 0x19f63bd801a86fb 0x6a1b9c3730035) (w 0xe0c00d437f86fe 0xffe1ff801a8707 0x6a203c4070035 0x200400d46838f5a))) (q (q (w 0x1a563f8801a8d0f 0x6a34bc7f50035 0x1fe400d469b9022 0x1a863ed801a8d3f) (w 0x6a361c8050035 0x1ff400d46c58e2e 0x1b763e2801a8db3 0x6a370c6fb0035)) (q (w 0x64204401b8e76 0x1b8e3bf84088033 0x1022007c00f0811 0x1e743714015802a) (w 0x13de0f584f68813 0xdca33ec1db0cf9 0x7ac1c143738efa 0x1a0e3b786828707)))) (q (q (q (w 0x1a52343c7930d0d 0x1e1c34b46958f06 0x1a6e3d2869a8d2f 0x1a8234fc78b0d3d) (w 0x1e5c36146a18eee 0x1b1638686c48d87 0x1b7236cc78f0db1 0x1bc437046dd8ee6)) (q (w 0x6e398801a8dc3 0x16ba371c5c91211 0x7d44cc45af8a72 0x1ba646783708dcf) (w 0x1412375c35b1112 0x1a7416046ed83ea 0xe7c1c0469d83ea 0x1bc623f848508c2))) (q (q (w 0x198a37dc33d0e99 0x7cc38bc2a7054a 0x83239dc2bf0586 0xa616b82670052) (w 0x172446b88670d39 0x5400c880c8d3b 0x14023bdc85b001e 0x44c406477f90ce)) (q (w 0x434172479d8236 0x8b429747ad86b6 0x1f6e33682e48f8b 0x1fc626484d30029) (w 0x15ac3fac26d0bd9 0x121420e85bb0ff3 0xbea3fec88708fe 0xec43e8480191d2)))))) (q (q (q (q (q (w 0xa0c1b448058f8e 0x20462ef890d0bf2 0x123c22d83b30c09 0x1fe42f4485b8922) (w 0x1d6c1ad87dc8ff3 0x11f420e87f8919f 0x25b644585df1213 0x180e15381630c05)) (q (w 0x22c0d080890349 0xcf43754089834a 0xa8c4c388888dd7 0x1b2c280499586b6) (w 0xc416949998cbe 0xe4a4d9c92f055e 0x115448743938cfe 0x256c239445588ae))) (q (q (w 0x23f416144578296 0x198a47ec8d71172 0x17e2487c2150436 0x26cc16a49b58bbe) (w 0x86435749b3855e 0x77c0ee823893b7 0x277e15582e493bb 0x151442840f581ea)) (q (w 0x278e26f89b493c3 0xdec3ff88f309fd 0x3cc0a249e586ea 0x178c2f640f3816e) (w 0x27a610c852093cf 0x27ae06b80e906e5 0x14024f6c3bb10d5 0xe2c1f149ef83e2)))) (q (q (q (w 0x3e40a449f180ca 0x14043c840f980ae 0x27d60ee81e313e7 0x682464c1271191) (w 0x49c47249f78c72 0x27e61b289b491cb 0x27ee1bb83750c0d 0x52a01fc03f0a41)) (q (w 0xfa4fec05b0186 0x16f42f6403d807a 0x105427f403f85b2 0x28062b885e893ff) (w 0x25aa501c03506f9 0x16c11f496b80ae 0x11744614a0583ee 0x281e31481449187))) (q (q (w 0x28260a5895f047d 0x183a501c1e51405 0x1f62208c40d0822 0x1e003824b0426) (w 0x183e2b1856709fd 0xc02505c0fb05cd 0x641bf4a0d8422 0x3c00a869e941f)) (q (w 0x26241dc83b0032 0x4ac24e40938126 0x18ac0a44a118786 0x276e2e789da9427) (w 0xf8a50ac6cf0479 0x127a50bc6270d1e 0xc1c2eb4a19875a 0x287606b847e9437))))) (q (q (q (q (w 0xc1c4a088cb0419 0x191c1b6823c943f 0x27f4302436d8c4e 0x1b5a079c0f901e6) (w 0x27f617180f98cda 0x21ce0a4887305c1 0x502510c4df0eb1 0x522511c66b0c52)) (q (w 0x289611e895f92be 0x283e1dd83c3141d 0x2252513c0d706fd 0xabc16c489588ba) (w 0x234c1d583f29453 0x7a449684089457 0x8ca1c1c38306fe 0x8ce297852b0502))) (q (q (w 0xfba140c56d09ed 0xf422b6c3f50056 0x26d4486892d8506 0x238619a88e0945b) (w 0x28be1e1812b093d 0xfc2518c4650701 0xd1c50f4a338756 0x9ac4aa4a1f860e)) (q (w 0x177c1a38a1f0bd6 0xd6c1724a1f860e 0x10741d44a3581f6 0x3ec1ad81a4946f) (w 0xd6410e82e29473 0xf643f74a3b8b9e 0x126251ec37706ea 0xd6c1704a3f89b2)))) (q (q (q (w 0x14a42964a4181f6 0x10cc1e745298a56 0x2b42334a438a4e 0x291622184ee815b) (w 0xf442fb4a4789aa 0x1cc06e815e9493 0x292e23385c482bf 0x270a526ca430be9)) (q (w 0x15c427f49c3808a 0x126c21883ce949f 0x832528c465093a 0x24e2529c2d704ce) (w 0xd9c2fc49398b8e 0x295e22e849c94ab 0x4ce156813312ad 0x29662ef83470bd9))) (q (q (w 0x147252dc54b0ba9 0x148252ec48f1166 0x117423e48b39166 0x29861c588e294bf) (w 0x2712531c39d08f9 0x23dc4d04a6580c2 0x9ec2fd49a190da 0x29a60c081a094cf)) (q (w 0x295a450c8a108ed 0x14dc2804a6b8256 0x12bc23a4a6d89e6 0x78417144af8956) (w 0x40c2494a6f83be 0x52403086f894e3 0x29d60db81d514e7 0x1fca53bc4f50b89)))))))) (q (q (q (q (q (q (q (w 0x13ac3fd4a7988fe 0x4b40d384b114f7 0x29f625984b10936 0x29f424d815114f5) (w 0x126c05584b10966 0x11fa53ec4b10966 0x174a53fc47d0066 0x74c2754a818aae)) (q (w 0x29f653e85d69507 0x2a162ae8553079d 0x1eaa543c0bf0289 0x2a26188814900ca) (w 0xf6a4f5c9eb08fd 0x1941edc4ed0876 0x2a243d581b71517 0x2a361ba83770622))) (q (q (w 0x2a2e1ba83771515 0xf6e1ba837707b5 0x84410285590489 0x168c2e389630ffe) (w 0xf6c029813b08ee 0xdd40db8a8b0f56 0x1a3c35888b90206 0xde42528a710d6a)) (q (w 0x28d21edc5d106ee 0xdcc10182d70542 0x1ce40b5816d0eb2 0x1943d581450182) (w 0x5b625989eb0fe6 0xddc1ef85350ba9 0x2cc4b04a8b86ea 0x2a341ed8a8b02da)))) (q (q (q (w 0x12c425989eb0fe6 0x1ae4315866d0206 0x129453886b50d1e 0x1fec2e8837706f2) (w 0x2cc0628a7882db 0x5140db84ea87b7 0x1fec0b687c307b6 0x129453886b90c56)) (q (w 0x12cc1bc83770fde 0x1fdc08185d10962 0x11340e386f882db 0x174a1edc1b709d2) (w 0x203a4f5c47d07d6 0xd6c43a87c311a2 0x30439c816b0eb2 0x27ac3f984a312c2))) (q (q (w 0x174425984b506ee 0x139c25883db0206 0x1fdc0b687fb0962 0xf6e0a984ea82db) (w 0x1ce437c82910dd5 0x7340e981d70eb2 0x13ac3e187ab036e 0x175c3fd8313062a)) (q (w 0x5b438a87f70962 0x29c20b6c7d914fa 0x17441bc83770946 0x237646e82c293d7) (w 0x29f62fd82850365 0x2a2e072839f0909 0x1ce2546c0fb0eb1 0x5b44054a8f867a))))) (q (q (q (q (w 0x16141de852a82db 0xc3c10282da8a57 0x27de4fb86b89523 0x21f2549c45d111d) (w 0x7340b94087810e 0x27dc24b417383a6 0xdca4fbc37906ee 0xb0a1b9c019001e)) (q (w 0xddc4f44a958192 0x143424149e986f6 0x12061ce84808a1b 0x17b23edc7db0d71) (w 0x2a5e2ef81770656 0x5e41b389ad0ff5 0x2a5c2f6832b123e 0x2a5e404877d0bbe))) (q (q (w 0x248254cc315113d 0x1b32490c37b06ea 0xcd445249919322 0x177c1b389ac9537) (w 0x2a5e0b68a96953b 0x1b3254fc44509dd 0x2a8e1628aa18c2a 0x2582552c4331219)) (q (w 0x3ec1724aa78182 0x6a44da4aa98546 0x2ac05281590356 0xd34136888a8357) (w 0xcac0b481ab0626 0x125c25f8a7a8357 0xa8c3d6866b0d92 0x4341a4818b0f86)))) (q (q (q (w 0x17440d5875902ea 0x6ae195837906ee 0x7d41498643047d 0x29442a587ff0d3a) (w 0x14c1ba853507d2 0x55c18a87ab0ba6 0xd240c587c302b2 0x2bc24e80a5066a)) (q (w 0x65c51043e98156 0x126c555c17514f7 0x1fdc1f480ab015e 0x6ae452832b0356) (w 0x21a40d086370cc1 0x1f0c1ad80fb0382 0x2aac0b483490eb2 0x126c25f86550fe6))) (q (q (w 0x2ac05780a502c2 0x1ce20b4c32b066a 0x21a43e18349131e 0xddc4f586b90c2a) (w 0x1fdc53c83e9866a 0x1c5405780a502d2 0x1f6454b88a50356 0x27da057c80b02da)) (q (w 0x15044f4416986b6 0xcb42fc416d8b9e 0x14d42e941ab8662 0x1f0c10c897e8c6f) (w 0x173c18a83130f56 0x22242e8890a931f 0x1d643fb835b021a 0xde41bb84d7099e)))))) (q (q (q (q (q (w 0x2bc407490b897e 0x27ae2a585d2815f 0xde41bb8103092d 0x29e62e9880a93ef) (w 0x1b7c28e85dd12f1 0xdec1bc837711ee 0x24840fa8aa292f3 0x27a410c8a14952f)) (q (w 0x14d42a588030526 0x2a8e0e784ee942b 0x126a555c46302f1 0x5e2556c499009a) (w 0x154447284f71306 0x2ab425880110aae 0x2abe26787fa91cb 0x5dc1d184f71305))) (q (q (w 0x5432a80db08fa 0x47424e83cb0792 0x117455684b10022 0x260c53d81789563) (w 0x2ab4258801109ee 0x13de40480af08ba 0x15643d580651429 0x23943f787d909ee)) (q (w 0x2bc558871508ba 0x10742b544f79012 0xcc42f7847d11cb 0x6bc0bc82510656) (w 0x13dc1e5854b093a 0x4422e8aad0962 0x1f0a0d7c80f015e 0x51c49080b305b2)))) (q (q (q (w 0x1a4c346862b10ce 0x129c03284f787be 0xddc078811d0e2a 0x13da4c1c5c706ea) (w 0xddc253806501f6 0x24ba27bc5c706ea 0x6dc0d1492f8626 0x14c031808d02ae)) (q (w 0x1c11f82130c32 0xcec149897f06b6 0x4403877907f2 0xb043ec80050006) (w 0x19b432586390c2a 0x7d454b86cd0166 0x24bc3e182a310c6 0x8344c184f70e2a))) (q (q (w 0x94418e832f0656 0xdec1ba875902f2 0x2400881610fb2 0x154c3d58535015e) (w 0x1ffc2e385510fde 0x60d787f30a96 0x2001c1ed128d 0x832000c4bf14f6)) (q (w 0x49c4c1817904a2 0x44556849f0b86 0x163ff87ab0012 0x127c002812710f5) (w 0x2bc1e580110002 0x152c2a985510fde 0x629a81af0fe6 0x425984b11559))))) (q (q (q (q (w 0xcac2f54001815e 0x5dc1a485ee800b 0x15c42dd8463000a 0x248427f8aad0f86) (w 0xdec1ba87ff0b8e 0x163d585350022 0x1c52003c3c9093d 0x10ec0b98a3d094e)) (q (w 0x1fbc00884e709d6 0x155c3fd8aad08c6 0x175a002c535000a 0x2882046ca21131e) (w 0x86404687151482 0x19b44338691000a 0x27a436b86d10daa 0x175a002c5350f56))) (q (q (w 0x219c4f2408d862a 0x5dc28e834b0da2 0xa0c202858104b2 0x26d40d58a2d0bea) (w 0x20243be83770bbe 0x171c557880306f6 0x200c00285590ffe 0x203c0d787f30002)) (q (w 0x2bc00887d90a6a 0x1622e8aac8003 0x52000c0010ba5 0x127424f842d08c6) (w 0x11402583f511a6 0x2ab40d58aaa808b 0x1fec4d284cf024e 0x42e788030796)))) (q (q (q (w 0x605780110fb2 0x5dc0d1c1cb09d5 0x13aa0d7c1ab0022 0x6bc25a85f90352) (w 0x17e42c38368835f 0x6bc0bc84b50bea 0x6be05780110356 0x4342e881b702d1)) (q (w 0xd6c0e181a082d3 0x5a4278844b0df2 0x43424b86b90c72 0x12fc26b87f10eb2) (w 0x5841bc880906ee 0x2bc3ec81af0ba2 0x6be3fd80010fee 0x12941ef886f14e1))) (q (q (w 0x1eac38a854900ca 0xde41bb83110626 0x11da18ec5d106ea 0xdd41bc85cb018a) (w 0xf262ac85d4865f 0x221c24285090ba5 0x29ca259c7fd07f3 0xf6227bc1b7039e)) (q (w 0x13c430cc43b0a7a 0x1ad4315868f09ee 0x40c2528a710d72 0x17441ba837906ee) (w 0x73426b84ea89ef 0x13de27b87150ef3 0x954198832d1491 0x13c4258842d02f2))))))) (q (q (q (q (q (q (w 0x139a196c01109d6 0x101420084b1089e 0x5a20b9c17303ae 0x5863ac8161097e) (w 0x1a3c0b0861909cd 0x1c542528a710d6a 0xf4c27b832d02e6 0x441ba837906ee)) (q (w 0x1fdc40187fb0ba2 0x17d449685f882d3 0x110c00a84b502e7 0xcb40b084e7088e) (w 0x5a43f787fb1012 0x291c0b941618fee 0x177c4da81a9065b 0x1fbc0b0880f09ae))) (q (q (w 0x405787fb02d2 0x1a9a000c1af0fb2 0x36c23f40af88ba 0x202a0b4c45d02c3) (w 0x16ec55640018002 0x6be4e385f08353 0x29d2198c4d11191 0x512258c1cb151a)) (q (w 0x12d61ba837912ba 0x139a27bc39d0909 0x118423f4619899e 0x202400a8372900f) (w 0x1e08e800686e7 0x512404c4f50a25 0x131c47d486f838a 0x3c4029815690f7)))) (q (q (q (w 0x23260db86b6910f 0xdca469c8dd08ed 0x12da46ec4c7099a 0x139a490c4c90bca) (w 0x235c161492d9216 0x10b421785fa925f 0x257626787f6928f 0x260e23e85bb0bd1)) (q (w 0x23ea4c7c4170832 0x23ee4c7837308be 0x175a4f2c44309cd 0x242c3e14a158626) (w 0x1f6a510c4e7142a 0x1f6251ec9f70206 0x24b43ec490b9216 0x17441ad8a3c925b))) (q (q (w 0x133c26b87f70eb2 0x28f65108715097e 0x1be4466805f0f55 0x1ce425881d50fde) (w 0xddc2518aa7092a 0x175a258c1b70206 0x12141cc87ef1512 0x200a39cc1450166)) (q (w 0x174c455853513d2 0x12943f788cd0f56 0x6dc25887f30e72 0x1ad431586d309e2) (w 0x1c544fb81030d72 0x28f42d5895d1442 0x24b43e184e7097e 0x27a2258c80b0fb2))))) (q (q (q (q (w 0x237427347398b9e 0x15443f7831d0fee 0x23dc29a87391006 0x13c40e98316919b) (w 0x1b3430a82c1151e 0xa8c43185c903ea 0x1fbc3ff88cd0f86 0x1ce440185510a96)) (q (w 0x1f641bd8375046e 0x14d447b84b11016 0x242c2e789788e73 0x200c3ff82a30b92) (w 0xc442a985590f86 0x1f642eb87390f56 0x202c2e985351016 0x233626b8aa28e73))) (q (q (w 0x17c52086f90eb2 0xa4c36b823d0cda 0x1c543d5821913d2 0x242e2e783130622) (w 0xc5c4bf88ff0eb1 0x1b5c33687c30fb2 0x173c11b821913d2 0x29e429a85d71216)) (q (w 0x1f6440587390c82 0x24b62ef87f89217 0x242c3d58559101e 0x242e4058a790962) (w 0x28740e7812d0935 0x1fcc37c800508ba 0x13bc1ee84a70882 0x1c5446e806513f6)))) (q (q (q (w 0x175c18e83130fee 0x1ffc3d588630f86 0x15442a585530fde 0x29e429a890b1006) (w 0xddc39c868b0d8e 0x202c3ec837b06ea 0x118c556431d8962 0x14cc2dc87f886f7)) (q (w 0x5b41088803134e 0x1a2c32588f7047a 0xa5403183dd0d26 0x10bc21587ef0df2) (w 0xddc1b98443088a 0x113a0b6c43b06ea 0xfa42ab871503ae 0x1fcc13687f70ad6))) (q (q (w 0x23ec2f685e908c6 0x5b420285e1096e 0x1f642e9853509d6 0x202c407831d0002) (w 0x10b426483728003 0x5ca000c31d0002 0x1784407416d880a 0x13242e9855302da)) (q (w 0x5b600087ab1016 0x1a2a1f4c5530bb1 0x172403083dd12f2 0xc543e187150546) (w 0x14d41ba83770622 0x200c2e785590ffe 0x1be42e985d70aa6 0x110c21684450fde)))))) (q (q (q (q (q (w 0x202c3ec816d06e6 0x43d5831d0876 0x203c20c888a8003 0x63fd831d0002) (w 0x14ba0b6c8d70581 0x15441e08233008a 0x51a18ec4f5008b 0xf3c24c437392b6)) (q (w 0x118c26c849a87bb 0x14ce231849a8963 0x13fa37cc22d0489 0xaec2db47399402) (w 0x1fde18685d68fb3 0xbf2401c80b0002 0xcc0ad4863845a 0x21b424648dd8056))) (q (q (w 0x81406782d691f7 0x242e2c0896e819f 0xc02111c63d0445 0x81448b463d86ca) (w 0xd2416c49178606 0x20fc250883092bb 0x173442649799042 0x31443b484d906a)) (q (w 0x3c00c869693d3 0x28c234bc82d002a 0x20b624f849b0796 0xb9c1aa809f0cc5) (w 0xb4a4fbc2e31476 0x8824fdc205055e 0x9d628e852104ea 0x25523e2c4f50f89)))) (q (q (q (w 0x177c1a385eb0a16 0x1674172450b8c02 0x6436246018b46 0x1b16393800f002a) (w 0x183623080d70c19 0x26b2393c46310f5 0x111c00a487b8b76 0x23a44b749558886)) (q (w 0x174444282e49403 0x287643688710206 0x17a4136832704b1 0x6e45434a218bda) (w 0x1c5e38b82c28373 0x1f12518c463147d 0x10e41e847c58a9e 0x10941dc4a3b850a))) (q (q (w 0x1e2426f85fa947b 0x1d3c1a981030b02 0x290453782e70d5e 0x2774320887111ee) (w 0x14d42a887950526 0x277251fc1e103be 0xec414985210d9e 0x77c29a854b0f2a)) (q (w 0x1b244e74a4983c6 0x1744444810d0cd6 0x16be22985ae94e7 0x232c16a80a30cf9) (w 0x4cc17c82251226 0xab43cc81db12ae 0x7fc50f4133860e 0xd8c48982d311d2))))) (q (q (q (q (w 0xc1c15681db0f32 0x19f410488e88cfb 0x76c1b1891305a6 0x19f618382ad0f32) (w 0xc1c3cc81db0a15 0x4cc3cc81db143e 0x1482099c7a30cfa 0x78c0ef85cd0762)) (q (w 0x19f61c585028a17 0x27d2465c1e303ba 0x9124abc8670ae2 0x26f253ac203004e) (w 0x1604486422f845e 0x4cc3cf49bd897e 0x29e602f814a8267 0x26d253dc5d70f3d))) (q (q (w 0x2a261a98a87899e 0x2a3633486d30a3d 0x29ee53d83130f3d 0x1e7a547c6370f3d) (w 0x173c51f4a978ba6 0x15442ab87950f22 0x29ec3858a970f3e 0x27ca51fc1330eea)) (q (w 0x29bc2b885790b3a 0x244c4eb8353118e 0x1d3c26b8a9d136a 0x78c3cc81db1482) (w 0x1904438864310ce 0x28fc3c080650476 0x1c2c0ee81df151e 0x4ce099877514f6)))) (q (q (q (w 0x1db40edc3110bad 0x242a099c79f0266 0x8244ac49f386a6 0x147c4f98a6e947f) (w 0x4ce099878c93e7 0x278a240c45d0901 0x282c537874f06a6 0x40c3c481e103be)) (q (w 0x282e0f081df05ce 0xe9a537c29313b9 0x14d45374a7b883a 0x190a547c6470ba6) (w 0x4cc3d1477f8efe 0x23e647c88ca8267 0x23ca54bc30b0bb1 0x9bc2b54aa3866a))) (q (q (w 0x1a141dc4aab8842 0x1e0446587908d0b 0x1e0447c850a9197 0x15642ae87950f22) (w 0x1dc42e585350aa6 0x142e18585d50266 0xb0247cca490f01 0x172c0ee81e108f6)) (q (w 0x1d3a524c1330ee2 0x24744bf8353135a 0x177c524865910e2 0x1e8c099877103be) (w 0x2a3c32f474f8f1a 0x1fdc38589690f1b 0x1d3c3ba850b0eda 0x142e09987710f3e))))))))) (q (q (q (q (q (q (q (q (w 0x1d3e2f785bb0905 0x23e24b4c0b31319 0x190a47cc5d30aae 0x252405988c19182) (w 0x7740f081df0ffa 0x4cc3b887910b92 0x142c3c287a311f2 0x15c41c2874e91f3)) (q (w 0x27d428180b3066a 0x185443382c50582 0x17240e886d70da2 0x154c3c087910f2a) (w 0x7840ef855d0ab2 0x4cc3b881e303ba 0x14d43d1850b0f0a 0x23e43b6450b8ba6))) (q (q (w 0x234385450b8a16 0x23e603c81568e9f 0x13c2285c50b0f3d 0x255c463442d885a) (w 0x252419a87a30c86 0x154c3c8876d0dc6 0x7840ef85350a96 0x1e7c2ce81330ee2)) (q (w 0x175428585cd0f2a 0x27ac3c849578f3e 0x1dc40f081df0dc6 0x1db42e687950266) (w 0x17443ba89570616 0x177c23d850b0f3e 0x2cc23f450b8f46 0x255e285878908ba)))) (q (q (q (w 0x7744ab8a9b057d 0x255e09987710f46 0x255c32f864714dd 0xc7417989a692af) (w 0x1e043ca88c30782 0x152429f85d90f22 0x8dc4ab85350a8a 0xbce28587890f32)) (q (w 0x177c333847b02d9 0x1dd42e787a31416 0x7740f085d70616 0x1e442e485530f2a) (w 0xbcc3b685d30ab2 0x1d3c0b6c1330ee2 0x5b43fb870a85e7 0x16744f98774863b))) (q (q (w 0x152c160831d0f2a 0x1e4443888f70cbe 0x277437186410c8e 0xbcc3b68293067a) (w 0x7840ef81610e5e 0x4cc3b881e303ba 0x1c2c285878908ba 0x174c3d1853502da)) (q (w 0x15642ae88ca82db 0x5b43c285cb0a6a 0x1db42e981330ee2 0x4ce32f86cb0f1a) (w 0x5b43c285df1491 0x4ce3cf87a30266 0x14820b6c4cf09d5 0x200c38a41dd9432))))) (q (q (q (q (w 0x33a0f0c32f03bf 0x2e430140cf861e 0x78e2e887ac8173 0x1baa179c5c90dd9) (w 0x70451c431d837a 0xf060088a50865f 0x16ba285c5d114e1 0x172c47e459d8942)) (q (w 0x17662a389f08b5f 0x2962208c5c70821 0x12d40ef4603860e 0x19062e689a0896b) (w 0x33a373c5c90dcd 0x14ec4ed40cf8562 0x16762e3859c8dd7 0x10422ecc4a70bb1))) (q (q (w 0xcc5154411881e 0x1dc38146ed87e6 0x1ac406470b8f7a 0x1724281406b8f7a) (w 0x143238ac4f303ea 0x17b42f8803f0b76 0x120a286c0e70692 0x17c42dd826b11ca)) (q (w 0x39c1a488d1007e 0x1bf4377871881cf 0x1bf63ec84768ddf 0x1cbe2f88aab0329) (w 0xc7c04f803d0cc5 0x8e416282c104e6 0x192c30a891d05ce 0x8642e782a30cda)))) (q (q (q (w 0x97416042738266 0x192c30a82730472 0xb1212ec2190546 0xa8c30a825d003a) (w 0x140212ec2dd0002 0x172412e86cd0b22 0x8ec11c86eb0aca 0x97627982190a76)) (q (w 0x65400581cb02f1 0xbe017820d0326 0x7420bcc5e111a1 0x10742f841938d4a) (w 0x51c43f850a84e7 0x159608180650762 0x124a2c8c44d09e1 0xec4252845b01ee))) (q (q (w 0x2a84281445b8b9a 0x2192331c5c9058a 0x2152352c14510fe 0xec428e474f8b9a) (w 0x51a3b6c4f30a3b 0x2407747718206 0x1b0426247758022 0xec424944c58c9a)) (q (w 0x15cc27f464d8b9a 0xe262d885a10712 0x1b0623f80e9144d 0x1e0608482ab05cd) (w 0x17f2298c5870a61 0x174441e45fd8b0e 0x89c12047858fd6 0x10b621684ea8f13)))))) (q (q (q (q (q (w 0x1e3622184d309d9 0x127a3c8c8670dcd 0x28ca3cac043008e 0x6c23ccc00900ce) (w 0x130424841b1839e 0x1a241dc479f81fa 0x112c222800e8f47 0x1fe42bc85e8888b)) (q (w 0x3f40e081488f5b 0x61609981848fb3 0x243a39dc1330e75 0x4cc2ff48038266) (w 0x115609984548bff 0x1812305c1330c15 0x4cc30446058266 0x194e09986528c13))) (q (q (w 0x18ba044c1330111 0x4cc328462f8266 0x187e099861e8ca3 0x216a125c1330495) (w 0x4cc309485b8266 0x3ce09980f28c27 0x1c5a461c13313ed 0x36440641338266)) (q (w 0x18fc11040cd819a 0x27e04f803d0c12 0x13d4116854f0a59 0x20d40fa87b28443) (w 0x7f4304863a8e2f 0x18ee2798a6083fb 0x232e2e881030d49 0x5436c48fd8182)))) (q (q (q (w 0x211e4238019001e 0x147a487c60b07f5 0x19b447b82e70b66 0x1194091849a92af) (w 0x26860fa82c4931b 0x6524edc5bd0bd1 0x250a4eec26f04da 0xc1413e494383ce)) (q (w 0x27c6251886484fb 0x1a924f9c42b089d 0xd32352c1c101fa 0x25024fac24d04aa) (w 0x89449549f78606 0xc2c495c2ff05f6 0x374182820a9417 0x172c19e8a948417))) (q (q (w 0x289e1c3890e9433 0x28ce1cf80df0909 0xe7c242802707e1 0x174408182e49473) (w 0x7d411f4a498546 0x1a6432b83b894a3 0x195e08682ea8773 0x247252cc6650479)) (q (w 0x3ec1704a618432 0x3140a34a6f8432 0x9a613485c494e3 0xf72547c62b028d) (w 0x147254ac00508ba 0x2644280451d8b66 0x8fc48382c09323 0x241e2e481f50546))))) (q (q (q (q (w 0xdfa3d1c60b0f45 0x29fa555c033014a 0xa9c4014aaf88ba 0x182c3444ab1854a) (w 0x2ace1c587148d13 0x26e61db810f1371 0x8fa55ac3651359 0x200c11c4ab780ca)) (q (w 0x249c36786ae9573 0xa3e14786128d9f 0x11f255dc86d0c99 0x15cc3094abd8752) (w 0x15bc2f446138aea 0x22d416045698ad2 0x7d42e482c08adf 0x7d42e4856e916b))) (q (q (w 0x15a62b4885e8adf 0x16ba42fc38b08ed 0x148255fc0c50716 0xa2c11f4ac19006) (w 0x47c058428b83e2 0x51a058c461056a 0x140a15ac0f7016e 0x1b7a561c1f70722)) (q (w 0x113427442ab8556 0x194410b8604958b 0x3dc080860a958f 0x16e02d86049593) (w 0x1cea565c0410c15 0x25d2566c2bf03de 0x87c4dc497581ca 0x28361508a0c9373)))) (q (q (q (w 0x1822567c02b074d 0x7c43294ad1842e 0x2b5626b89f895a7 0x124a344c6891479) (w 0x182e564860b076e 0x6cc024827f0469 0x1260e5863d06ca 0x6ce3a388e710ad)) (q (w 0x8d61c789ff08e1 0x12f2024c4d70091 0x18f213fc64f0d7a 0x17c11f463d8422) (w 0x7c1ea86808c9f 0x12bc2498147084e 0x11d423b841313e2 0x2b543e643d588a6))) (q (q (w 0x1f044ffc7550fae 0x7d419e82be947b 0x2b5e07e8a3c9593 0x7e619d81f9057d) (w 0x1c4438388e70e55 0x1f7456a875a95b3 0x1b1626486c495b7 0x2b761c683af121d)) (q (w 0x8fa4f7c9ef0ca5 0xafa00ec01d0046 0x1a72011c1ef0676 0x1d8a56fc2f31546) (w 0x2b863f2884115aa 0x188433783af0729 0x104c25e86bb0d7a 0xa341448650872b))))))) (q (q (q (q (q (q (w 0xcec19b8ab88513 0xd5c1ae8650851b 0x66c0cc83248c43 0x5f60be83708333) (w 0x66e17183230dbd 0xc8e1c383b315b9 0x2b7a192c1cd0e59 0x14c11e438790ce)) (q (w 0x7bc1a082be8ca3 0x12f625584bc8cdf 0x2860b181070141 0x2432083c5b90a1d) (w 0x4244ef41638b0e 0x9662b482588213 0x15fa287c569123d 0x15a42be457f8ad2))) (q (q (w 0x16e62b488e88afb 0x275a35dc5691225 0x15a41a346bd8ad2 0x1b962b486e4868f) (w 0x3a400c5691001 0x15a400a400f8ad2 0x662b48018802b 0x287a3f8c5690fe1)) (q (w 0x15a430148e98ad2 0x244e2b48a0e8c07 0x11248fc5691441 0x15a450040458ad2) (w 0x25562b4895493af 0x282a222c5690889 0x15a44a149df8ad2 0x15a62b4892a9287)))) (q (q (q (w 0x1b7a0cdc2a90335 0x3c36e42df85be 0x24ae1ac86528dbf 0x139c2f484470ad5) (w 0x1a82500c5df1152 0x1312505c00f0032 0x6434d4a0f8976 0x110c4aa800f143f)) (q (w 0x18245694a21888e 0x6400a86c29573 0x10643fc4ad3801e 0x6400a86de95bb) (w 0x2b8e44487e295bf 0x2b9600780190d05 0x2042573c4f30a01 0x3143894ae9855e))) (q (q (w 0x3143aa4aeb8f82 0xf413a4aed8e12 0x4245658492807b 0xfec1ad810d11aa) (w 0x153c4044275898a 0x3c00a8a1e9013 0xcdc19d8652943f 0x1c7c06287cc9597)) (q (w 0x2bc62c3891e95df 0x1aea579c90d136a 0x15d4463865304e2 0x1c3457946538ae2) (w 0xecc2494af58bbe 0x7a40f282d695ef 0x2bee1b389b495f3 0x2a4416b86bb15d2))))) (q (q (q (q (w 0x912548c20515f2 0xd9c53e4ae9844e 0x17ae2bc85ea94fb 0x24ec38380c90e21) (w 0x1f3c06287209277 0x17f61b385fc95fb 0x2bda57fca7d0d79 0xc943a14af7821e)) (q (w 0x22a457f432591de 0x202610288089603 0x56a581c3471149 0x143c4524b0580f2) (w 0x17e41b1891e960f 0xafa585c5df1613 0x3f40dc436f86de 0x2c3e1b18b06961b))) (q (q (w 0x1efc3d48ad50ea5 0x27de10289f69623 0xadc21884330be9 0x25bc21a84e28863) (w 0x16e42b44b13936a 0x268e4d187128ad3 0xfdc0268555056d 0x2c5626984e507e2)) (q (w 0x211a58bc6bb0bd9 0x1b9258cc4db09c2 0x7345804b1b9152 0x12e41914b0189ae) (w 0x2c7654d82c28647 0x2c1a58fca7d160d 0xf444864b2182c6 0xfc42aa844309ca)))) (q (q (q (w 0x27744454b2387e6 0x2b9600a8ae493bb 0x7f2505c0151415 0x289a0fec0250676) (w 0x9e41204a27871a 0x1e40ae4b258d76 0x22e4279823482bb 0x135456f423590ce)) (q (w 0x3f43914b278996 0x2cae13582589653 0x15a247cc1d311f1 0x30439449dd93ba) (w 0x98c2dc4b2d8e96 0x1c7a131c2f90482 0x1b92597c7430182 0x3043844b318f3a))) (q (q (w 0x104c13f4b338e5a 0x2c961688b24966b 0x12ec1c7807f0c59 0x1ac05182fe80ff) (w 0x29d4121824504f2 0x81448b82370ab6 0x207c4fb86bb044a 0x8963d0886110a2)) (q (w 0x2032121c20112b1 0x91a088c111022e 0x8dc14382970e16 0xa1e1b98476822f) (w 0x114c23b895b10ed 0x18b6459850a85ff 0x1ca40e6815f0221 0x44640f815d103e)))))) (q (q (q (q (q (w 0x1fe42f4841909d9 0x20320aec5df09ae 0x4dc088415f8f12 0x2cb40e289668223) (w 0x1dea3c4c7290e96 0x139c42444db89b6 0x18a436483d49167 0x245e333866b1172)) (q (w 0x13243bd857713b5 0x81416b8a9109a6 0x9045928a6693ef 0x1aec2bb82270fe2) (w 0x177c10288a50bd2 0x299e2bc8258844f 0x25ba53ac95904b1 0x90413c827b84f6))) (q (q (w 0xb5c35d81350096 0x1e8424382db160a 0x170453a404b80f2 0x92413b86bb13f6) (w 0x1e42ad8241848a 0x2bec35d4249840a 0xa140da427785b6 0x9640358ae884f3)) (q (w 0x2564158803306fa 0xb6c2e082d30a26 0x8143d0823713f6 0x161c29442858ab6) (w 0xeac1fb42b18aa6 0xb5e51583fd0856 0x13fc25f88fb0d8d 0x17a41fe857102e6)))) (q (q (q (w 0x9dc40845c18ff2 0x9de16d834315f2 0x90216dc58f07b1 0x2282120c20511e2) (w 0x2a3c35c48a18b8e 0x3040e282fe91e3 0x23441a489c091f7 0x27ee2e388fa9383)) (q (w 0x12e4438886d04e9 0x25844b38623076a 0x114c0e288771196 0x29ea53ac1030ba2) (w 0xce28985110066 0xe3e1c784151141 0x8762c1821d0a3d 0x142a20ac5c70e71))) (q (q (w 0x285c0a445119376 0x135c54e86bc8a27 0x1ce634783e08a3f 0x2c0a4ddcabb0c45) (w 0x1fac43083030f42 0x2a60548466942f 0x285a53dc55911d9 0xe4413a4a1783b6)) (q (w 0x1e2447d84b90976 0x42e884530b8e 0x2a9c213810305ba 0x188c436887111fa) (w 0x1d2c0e28b2d10ee 0x7340ae42758e52 0x1fe420c88b2951f 0x12fc459c5df0bd2))))) (q (q (q (q (w 0x1da41ad81bd02fe 0x23443a585d1151e 0x2a4642888490bbe 0x2a440868a8f0ed1) (w 0x1a41134a919092 0x33c4fb80dd101a 0x21243d082dd1522 0xa5c33d837080d3)) (q (w 0x75c43287030d72 0x22cc19a86b7097e 0x4342e888a50ff2 0x4443b481bd06b6) (w 0x21242ef88d10e96 0x1e84034881f0492 0x153c019406990c2 0x207c1d8885509ea))) (q (q (w 0x17ec13c8768819f 0x2941b8835306b6 0x1d403582970146 0x90419a86bb0e16) (w 0x9dc067855b050a 0x19e413a8851040a 0x258443b84bf0c52 0x1ca459681c511fa)) (q (w 0xb7411b846900d2 0x177c468874b0f42 0x11ac0c2406990c2 0x69427f808b014b) (w 0x1ac431c863110ce 0x215424b84f30d72 0x1c0c2aa83ad0166 0x75c1fb83f1160a)))) (q (q (q (w 0x107425f8b1504e2 0x15c420584470d6e 0x1fe445983350d76 0x114c24388a50bd2) (w 0x177c468874b0002 0x2124088876900f2 0x207c12488510b8e 0x128c39487a10942)) (q (w 0x1da4086835b037a 0x128c25087290222 0x177c468874b00d2 0x218442485d105ba) (w 0x134c3bd4069942e 0xd4c4da40cf8992 0xa3a06ec7890c02 0x28d413883710552))) (q (q (w 0x131419a86bb06b6 0x37425c84bb114a 0x188c31488710cf2 0x258443b84bf084e) (w 0x1d2c59681c51196 0x40c43085df11a2 0x1a446287290946 0x42e8823708a6)) (q (w 0x1a63d08a1705ba 0x13fa06ec4e109b5 0x76c03441858b2a 0xb9213ac7d7044f) (w 0x1ad433686d30a3a 0x9de2e8864d0d72 0x1f6213cc5d70fa9 0x75414c809b00a6)))))))) (q (q (q (q (q (q (q (w 0x220c50e86f50c46 0x20440e0835b097e 0x2a7420c84210eaa 0xd1428787f90bd2) (w 0x40c47d87350bda 0x23143e087110ba2 0x24f425082790616 0x1dcc11b84530f8e)) (q (w 0x1f543e687cf0b8e 0x15742e942798bbe 0x9e63ea8279050b 0x24341a9858104ed) (w 0x15642e94277936a 0x9d413c87d5051f 0x22e437e4275844e 0x114c326859d0d62))) (q (q (w 0x13cc1c584a10b96 0x11dc15d850284f3 0x172c45c88670b6e 0x11ae4ca87ea8577) (w 0xfcc1fb842b056d 0x110c223877a89b7 0x18a435583d489c3 0xf5632c866110da)) (q (w 0x136a28ec10310d2 0x46c10383a10df2 0x1e42ad83090f3a 0x32447c874a8237) (w 0x74442a44db8166 0xdfa2adc211045a 0x49434d404f809e 0xd6c539411f823e)))) (q (q (q (w 0x16763368a48824b 0x1dea2dbc5cb11a5 0xe2c1ea46318992 0x172c22988690b6e) (w 0x40c15185d1018a 0x1bf60e0814487ab 0x281a385c38b0b6d 0xdc2441c0fd0382)) (q (w 0x12fc44248d386a6 0x24f62ac8a9691f3 0x27de2e685d10fcd 0x2246448892503c5) (w 0x281e430808d0e55 0x147250bc4d70345 0xcb228ec0c50b96 0x28d60e5832d89ae))) (q (q (w 0x2282548c30b07d1 0x13cc1d8876d05b6 0x1a3c54888570b9a 0x11dc35186a911ee) (w 0x227c42989d91042 0xb6e229830b127a 0xbfc356836b0b39 0x114c1c583d508ee)) (q (w 0x21d22cec0c50b96 0x12f244fc1c106b6 0xbfc46586bf0826 0xd641b5862f12ce) (w 0xcec19b89171492 0x20841ea859d067a 0x1fb42e88103050a 0x281c062880f05b6))))) (q (q (q (q (w 0x218413a85cb08a6 0xcee147872085b7 0x12f61db83b5121d 0x1c622cec42f02e5) (w 0x1afe18a862f850a 0x128c4bc8a990e55 0x121c234886105b6 0x78c492886485b7)) (q (w 0x245e2bb877a921f 0x11d424980250729 0x1b2450c82c508ee 0x199c33588d71172) (w 0xa8c2e5845305ca 0xa6c14c8258804b 0x1f6e3ed88648537 0x172c16181fd12a1))) (q (q (w 0x1e8458541fd818a 0xd8c2ef891e940f 0x238c2d982c69533 0x23d43b442c78b96) (w 0x2ba6541874a9577 0x1ca457dc2750192 0xb6a592c849097e 0x2cde25f8a07940e)) (q (w 0x1d2c19e89951575 0x2c9459b87eb1506 0x12fc39482750b96 0x68c3a54a839092) (w 0x87c1db89629577 0x1ca457d8848843f 0x44c043879c95f7 0x74c3d0830913ba)))) (q (q (q (w 0x1e14151890e810f 0x1da43bd80870fd6 0x2bec26b84d30992 0x121c05980c90e96) (w 0x2a0c39482db04ea 0x1adc40f40879092 0x1c43ce41139092 0x17c44ed886304c6)) (q (w 0x238c45081ed0ae2 0x21942ad85a70e9e 0x11dc351886d11ee 0xc243d084530716) (w 0x1d3c2aa86f88ab7 0x21b4163886503da 0x11dc35686a30c2a 0xada163c5cb08a6))) (q (q (w 0xfc458285550eea 0xb1c1c28b1507ee 0x111c0e9874b067a 0x156c40f811300f2) (w 0x281c26984c90ef6 0xae424384690612 0x21c16d82750b96 0x21e3948a831092)) (q (w 0x1da450c84d715d1 0x1f6c35c835b0c2a 0x1fac3c282a310ca 0x1ca413a8487010e) (w 0x1dea043c8491506 0x1dea163ca470996 0x222c26984c90af6 0x1e8418485691616)))))) (q (q (q (q (q (w 0x3c442487290613 0x1da22adc2db010e 0x156c3f5810d0ef2 0x21e04388490e52) (w 0x25ba1aac3551255 0x231a2adc58706ce 0xbd417b857904c6 0x1c410389b50b72)) (q (w 0x1e843f588d90f3a 0x109c5074071897e 0x1aac24984af08ea 0x286432c866110da) (w 0x65c0d182078e96 0x212440585cb08a6 0x1c415185d1097e 0x13041ad802490c7))) (q (q (w 0x218c3b440258ba2 0x21444058071004a 0x26d4126891e80e3 0x12fc3d085df0ad2) (w 0x1ca446c87eb10c7 0x2c1c103490f85b6 0x943b481cd14fa 0x1c448785d10546)) (q (w 0x9d42e58453164a 0x21c39487a11016 0x9625f884905b6 0x1fac46c80f110c5) (w 0x212447a872880e3 0x1c40868769040f 0xb6c39484bf004a 0x134c2648916804b)))) (q (q (q (w 0x1e842ef8b0b0bd2 0x2aea038c7eb1092 0x18543b48a1909ae 0x21943ed86b906b6) (w 0x218e15185d101e2 0x73426b8b1f0e95 0xd6c30a87691432 0x1e8443287db0d72)) (q (w 0xb1a487c2a30ba2 0x73440f82070226 0x16da103c8490e52 0x9b457f42c7870a) (w 0x177c26b88a50bd2 0x243c0868769039a 0x9d4012807110c6 0x21c42887290f42))) (q (q (w 0x29a2012c84905b6 0x295428740718306 0x21e2ef87a10bda 0x3720c1c579118d) (w 0x177c04385e90aee 0x212456a82da810f 0x13042618b3481bb 0x16dc4428b1c8b6f)) (q (w 0x235c45c886d08ee 0x5144b386250c46 0x3743b480fd0382 0xb6c2e5845302f6) (w 0x9d401280c51016 0x243e25f8b0890c7 0x235c4368a19110a 0x6e431286230bbe))))) (q (q (q (q (w 0x1d2c06e876901fa 0x943d082db10c6 0x17a206ec7eb04ea 0x41e2bb839b020e) (w 0x68a0dcc4271669 0x21a2431c849097e 0x1f6c1b586b90c2a 0x174406288cb13e2)) (q (w 0x27a21b5c1030546 0xa8c0e28a190cb6 0x227c43187688cb7 0x1d2c1b581030ba2) (w 0x9406e88638cb6 0xc2c2eb402584ea 0x21a63fb87e681bb 0xf64238843f04fd))) (q (q (w 0x174a1ecc6a30d16 0x71459a443f8aa6 0x22e40a281e108ee 0x223435c86b10c56) (w 0x7862e584530c9a 0x1774238c8670829 0x114c32682790d62 0x9e6279838b0b9a)) (q (w 0x219c15d85dd0829 0x226c2c1809e8577 0x9e415d86d103a2 0x1734229838b09e6) (w 0x226a04fc0cb0762 0x1a3436889450b1e 0xe2c27988a10576 0x1f9c2ef8af283a3)))) (q (q (q (w 0x18fc01e44158eee 0x3dc08086090da2 0x13cc13c81fb0576 0x172c229863b0716) (w 0xf61d885cd018a 0x3f426084c303c1 0x3f437e40f7818a 0x7f4256861c83c3)) (q (w 0xe341c583b3072a 0x21b450c8477091e 0x189431188d71172 0x78425a89670b56) (w 0x114c07e81c10d4a 0x1f9a0fec0c50b96 0x175c2e9830b0aa6 0x1f9404f81d084f3))) (q (q (w 0x37438983150792 0x173411b845303be 0x1f9204fc2790762 0x374000803d051e) (w 0x9d411b8279013e 0x1f7201ec2db004a 0x9401e80dd050a 0x24342c48172807b)) (q (w 0x24ec3868b06813f 0x1c2425f812484f3 0x2bbc13c8a9d02c6 0x10fc39143958572) (w 0x26f43b643c9811a 0xaec35886d11262 0x174422984f30716 0x2a7457644ad8762))))))) (q (q (q (q (q (q (w 0x22440468aef04f2 0x12d615182b90762 0xb1a2c7c6bf0bad 0x8043838517067a) (w 0x1af458385590af2 0x1c7c3908a9d09ae 0x224404687090e1a 0x163c1d884ad096a)) (q (w 0xb6c15184530792 0x80613a803d004a 0x11d425781b90a15 0x19ac45c86c908ee) (w 0x26d41a98a490cce 0x3141b5865b097e 0xf416e80010402 0xb6c13a85cb08a6))) (q (q (w 0x13cc1c582ba807b 0x80647b825c8373 0x87a163c9370921 0xe2c46f410f821e) (w 0x210210fc5cb03ea 0x1f7216dc84314b6 0x27121e4c7e71156 0x155c3f244ad80c6)) (q (w 0x192c10044b58fba 0x7d428086cd0d8e 0x145e2b8820189e6 0x26d20cdc8710335) (w 0x163e2ef85f7086a 0x87e10f85b311c5 0x87a2eec8f110c9 0x87e2e581f50716)))) (q (q (q (w 0x289a30ec8f10c99 0xdcc4db463b86ea 0x1f043e3810300ca 0x1f1a1b9c5c709f2) (w 0x15963e887c10aca 0x8644d585a3058d 0x1b9a163c4530206 0x1ab435486150d96)) (q (w 0x1a2e337873a8c7f 0x1a3615f8aa30dcd 0xd9c35d81830d79 0xe2c4504183936a) (w 0x14b237ec84f0d7f 0x1b4c12e47078b0e 0x22360fa86690c8e 0x1b9a450c2070ed1))) (q (q (w 0x1b9e46b886711e6 0x168c2cf8a8d05cd 0x237e02983f08b3f 0x11d435689570d45) (w 0x5434a459f8b3e 0x1f3a478c019001e 0xb74000884f0a3a 0x87e2a3821e8a3b)) (q (w 0x1c1a0dac0f10369 0x2462479c2591286 0x2234530439b8736 0x246629d8ae6922f) (w 0x17a432f85710d96 0x172c0fa892b857e 0x22fa49bc5df1263 0x1b9c312494586a6))))) (q (q (q (q (w 0x2b02373c0c503c2 0x255e2d982a7054a 0x2b92434c8690e45 0x15d446149c58bc2) (w 0x145e28b87e29187 0x27764eb85870a1d 0xa8c0fa87e50f26 0xcd41a582c3057e)) (q (w 0xcd449b884293d3 0x281e4568841114a 0x5c0f481eb1495 0x1fdc28b85e8941f) (w 0x15144218aef0bbe 0x210450388ad0b96 0x22b62c389d68a2f 0x177c2f6834b13b9))) (q (q (w 0x15c44cc82c093bb 0x15c431f4999866a 0xafc19a8545118e 0x18fe356861503ea) (w 0x864100810f1185 0x27dc39b82a3111a 0x151445587f70e8e 0x43e39e87450e92)) (q (w 0x1d6c3ee88711111 0x161c4eb8659119e 0x2c1c1a589e9153a 0x22364558783114a) (w 0x177c45283351261 0x1d940e98b289187 0x135c43686b710ca 0x5cc32c881b097e)))) (q (q (q (w 0xcd41fe82bf1262 0x22342ef88a50ff2 0x1d92503c1f50b96 0x21a456a86611106) (w 0x17442e689f7058a 0x22340fa8a070b56 0x1a9439048838b96 0x1adc0b981d3097e)) (q (w 0x285c3fc876307fa 0x220c40c884d0bbe 0x145c2e58487111a 0x166c0508688909b) (w 0xe42d985a7091a 0x140425f85810eb6 0x25bc4d68949047e 0x191c36586db136a))) (q (q (w 0x197c330891f10da 0xe444fa85710cb2 0x11dc2f685e9057e 0x7d431f85df067a) (w 0x206439e82930a8a 0x146445587830fde 0x25ba01cc5cb08a6 0xd4c1fe80a187a2)) (q (w 0x229445f87f913ea 0x1d1c19e81c50bbe 0xe414981f51186 0x247c4d687648a03) (w 0x1e5c43485df132a 0x229419a89f5126e 0x140601c85cb0a02 0x27d41fe891f0141)))))) (q (q (q (q (q (w 0x1e4c2ef88a50ff2 0x145c42680390a02 0x17a44e387f88073 0x1c642ef81d30a03) (w 0x1adc3fc463f9156 0x1c8c2ef81d30d13 0xa8418047ef9036 0x21941b182c101e2)) (q (w 0x844575861510da 0x8044c886cd0d8e 0xa4c2a284f314da 0x172c0fa88a5066a) (w 0x12fc2f485710b9a 0x177c3fc83fd02e6 0x1adc0e982791176 0x177c2e987f90ac2))) (q (q (w 0xe4062863f0fde 0x43c49d45178a2e 0x32406581df0a2e 0x172c2298039018a) (w 0x12fc352870e8073 0x1ee427381d30b9a 0x22ac3a984190d6e 0x177c50b85e90ff2)) (q (w 0xfec1c8860a821f 0x2e411a82bb10da 0x189431184c10986 0x2c440f086a501fa) (w 0x1eec2e584530cb6 0xaee2e684f30f56 0x1d4c196c1cd0659 0x1c3c3fb87a9132a)))) (q (q (q (w 0x14dc2e585df0576 0xaee19e88ab0f72 0xfee22184d509cd 0x1ed408782bb0e65) (w 0x1fe2087c7b70f5e 0x74c35b842d138a 0x32438787330f6a 0xe43d7810f018a)) (q (w 0x17c0e38a088073 0x2524332891c821f 0x299a15dc3590426 0x2c644fc43598bc6) (w 0x26d41b38b0689ab 0x26c43c1875b0e7a 0x40c18b84bf113e 0xb742e8836b0cb6))) (q (q (w 0x23e44da4517826e 0x26d2305c5b90586 0x15e4305463f897e 0x21b42f685e9066a) (w 0x3f4312862311ae 0x1f7456d85df03c2 0x145c5408783102e 0x147c3ad45178b96)) (q (w 0x17a419a8579132a 0x1fdc2ef87dd0bda 0x2a043c188170e32 0x145e01c85cb0a2e) (w 0x23c228fc5770bd1 0x147c21684eb0992 0x22ec40b873d03a6 0x13e42ef85d30aae))))) (q (q (q (q (w 0x145c06480c50072 0x40402b85dc8073 0x8ce1d682328203 0x145e51e86a51209) (w 0xd4c1ad89ad0ea9 0x235449284908c17 0xcb43aa87ab821a 0x145c16e8219062e)) (q (w 0x175c2ef87a708a6 0x1f3445587d10b9a 0x26d4141891e8a2f 0x21a625f884d921a) (w 0x177c3e387730a2e 0x17c50945178072 0x75424886f50d72 0x1d5435b80fd0382))) (q (q (w 0x1c4449d8a350ff2 0x173454085df08a6 0x1eaa441c8ab0fa2 0xcb448287550432) (w 0x177c2298883026e 0x22ac3e885cd0bae 0x229419388108f57 0x24ec0e687f71107)) (q (w 0xa0c2218b0709de 0x12fc48689b502e6 0x145c3e688ab0f56 0x1e9c3e387730bbe) (w 0x156c28740398072 0x16ac49745178bda 0x26543f247ab8c4a 0x161c19a876313ae)))) (q (q (w 0x2c1c2f6824d153a 0xc8a446c7930bbe 0x259c0a184950172 0x1940f080fd0c46) (w 0x1fdc5708721037a 0x213c3ff85cb05ba 0x247a05cc453043e 0x1d8c0a1c9ad153a)) (q (w 0xcf405c87e5132a 0x21043c9888d0e8a 0x114c10f85df0b96 0xd4c57140b993d6) (w 0x199c4b789d70ec2 0xd2c34e85870ab6 0xe2c45283350a1e 0x191c8410f1e)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,1139510222064353317),(2,122060220833927),(3,999917328669024391),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,10920940892388331790341),(17,1387137825308483604),(18,74959636293042663672438869),(20,68915560935102388437680265),(23,37887561961829607508515083702670434452),(25,70126147164364328548991125),(28,626472922152257949422269931592),(30,6235476935654840655957),(31,1139514071965794452),(34,75264155684704446714396840),(36,569520426900938313425690534038),(37,344406965469079004395566971630473067003991),(39,60150848751903525773131908),(45,119988322751631005075972102),(52,614072969614363113974894600244),(53,9150490364358582894632),(54,7674552683927042113669),(56,708130115659372115451963482134),(63,19275854672725841474703588600423022609),(67,1139547060535812253),(68,3189150858733424164177580376726053472253952017),(70,16711491737),(73,4219251282054889266484086431613062),(79,1139548160115065007),(80,1139537163387912366),(82,212523713521858119062874945332025236183443566644854801),(84,981902380739747989),(86,981902380739747991),(87,118211795853513),(88,959367336615452819),(92,344407132230827908301978900975968101670932),(102,1116979029519540358),(103,136354543165644),(110,16711606441),(115,1139536064345972893),(121,8052809885671217246535492279984153),(122,11437512784544503373843),(123,17614360267574518480399199117794074649),(124,2941239),(128,2393557092557860909336633985368071),(131,1139538264443166921),(132,11437512798288868728851),(135,257518126310462717474587705361),(136,614086268352119002818116001864),(137,136353200472136),(139,74961961010681901577715761),(141,614087478384833341559663698071),(143,1135007722082852996),(146,28412966877258715259904031),(151,963857191877664901),(152,963870386419859607),(153,419247152002633912475140212974032112369668),(154,7896021713497137275014),(161,1139548159779029151),(174,1139536065151107231),(175,5030493196839264469748070004883588),(176,117112082505881),(177,139103724880047),(180,118211795460249),(182,15101255840),(185,137454390329550),(188,139102919237789),(190,96716353181625850207100949),(191,160630060596891669320068071977207424327702),(193,9335083947669639676063),(194,107598678058756990325891140),(195,1013430327111630998),(196,837758051981418645),(201,12581143384562709635110),(204,1022575346901097381969671741463),(205,1022574140041488761575365337126),(209,123709957595293),(212,138003609215111),(213,14899699867),(215,1139534414541717664),(216,68010268423848631332905102),(217,126455984734236),(218,8191210140077751648279),(220,567633027253073910914024390960517946613813),(232,2821204898173363793842592984102049084036522004),(237,16711590057),(238,7261652348470038079605539724869670),(239,548888),(240,10330573045875393896468),(241,1396163716932059167),(252,1387164214124453908),(254,17614177708556622760074125600295739417),(256,287234733948724512386548408361),(259,136350112743448),(261,8449433044008532385925),(262,1026915284316102788),(263,1026919682631049348),(270,108203214755541699262865455),(271,250090487439994165207266304020),(272,1071983720276615337),(273,14647174191377277050886),(274,74960190042184382900109384),(275,54710128814497624928985140),(279,8781695141208258961583),(281,70126220951324128565051463),(282,8458052038247732569181269674049613),(288,76473118411300978417803400),(289,9335097462319832473769),(292,626466878297995236099029745817),(293,1769972931565568044),(300,102266259734690),(302,886454532439467932373360123940),(303,126941195826498353548787724),(305,3833831032339546779526326211854472),(307,828761849185280148),(308,75566202600093828680941714),(313,139101979844796),(314,6235476935654773530676),(315,42041338319152636409650003676756369430),(316,76471199702201734489374741),(317,139100973047983),(318,824258249356419222),(319,32039965719552235623956508),(320,15436906723),(322,16711753897),(323,2352977417163207235203741757112328),(324,1783483730447704105),(325,10920940921525658525704),(326,3300654586388159899675400504979053442463055876),(327,16711983273),(333,837766848812695697),(335,574459795568388251079484244104),(341,1022575349041176426090307444755),(344,1121523315976298665),(346,84628054391840913613807624),(347,1035945575865442438),(349,4353886495197945520169),(351,1387141674136010772),(355,160630392903902995856640128872193718427668),(356,3514653),(363,70126110207823037634510980),(365,1121519464866431076),(367,8376937259345317282531799124598823),(368,1396149973036613654),(372,1396220891536605206),(373,17282053251296826546188019068156821526),(377,107598382910851808959569961),(383,2352977417767780825491991947321364),(388,76473708689096388052721814),(398,3209981195945246973981),(401,344404141407312048695121641674371544555561),(402,88520953937948),(406,9224407988477619331225),(407,10551960978765486694414),(408,1013428127148531847),(413,1121489226149167128),(419,9334903782793958301858),(423,138551150149788),(424,7896161325634938413108),(426,1819512527802261548),(428,9335183035111000359074),(437,28413003779760659003514905),(438,10367538578423382589448),(439,1387137824704438292),(441,272256137124738696751622718507296487579668),(445,122060489285767),(446,887298196832829572),(447,896305396087570564),(448,950348591616016516),(449,626461136084909589234153734276),(451,126039851215756279643807785),(452,13134550210373355151433),(455,2109620692289823442225670470082580),(457,14315051745353585434628),(458,42041520979676477232058337393845141525),(459,11953940565911115702276),(461,9335097462319832735945),(467,954875284611965060),(468,1026932878649892996),(469,1026937276964839556),(476,2150187984958800258232302042628102),(480,1035946125218201747),(484,1121496369619075126),(486,963883583378350214),(487,1035941177416278150),(488,131407076245678),(490,17614056011622515865817634935279099929),(492,308305598454081702166077222069752083640008491408048156),(493,1013431974365438101),(494,69521425950599287018160262),(500,136904701313193),(508,1139547610292068500),(509,123708951306399),(511,923326993851793540),(513,932334193106534532),(515,986377388634980484),(516,119860593524899),(520,126034354072504369630814285),(522,1139532763730067510),(532,129661352860747545828704270),(534,15101190304),(536,1126026365042745478),(543,16711999657),(546,1013429776952729733),(554,262468981064678267941168398340),(555,227807566732794247322431291400),(557,12618036865012607426579),(563,981902380739747986),(565,614073269890377553234517811220),(568,1032518466545938241309106675780),(569,12544200349672429617172),(573,16980590653),(576,1031442526463664276),(583,12617996333166656798742),(586,232759326963731751916120752136),(598,99135754527523827859398673),(599,102762974739760578751537172),(600,14698602646),(601,139104932765844),(602,9187527987482803634230),(606,2150190460839210870385628521054212),(610,32040039506528530462162974),(618,1139533864718753951),(621,5030594715478050810527864846721045),(624,1117016417277452489),(635,125908377215124),(640,1139548159980871840),(645,103366404595866019574505497),(646,1139536614101786781),(647,1139514621251829917),(648,17281749012675380203244990994883747848),(649,2109588500407897874208609993408520),(651,9335178528208341688477),(654,37886649005782835342293739202515755033),(655,139105000005837),(660,1121527164670107874),(661,1044962122311262409),(664,1044962120431952038),(665,122060489285782),(685,139103724495007),(690,313093011959002242161452122385523985817620),(692,6789226072426266509462),(693,130307430383788),(694,1044949476249747589),(695,11474329710398611537961),(702,105015844151461),(703,9298203974172413624516),(709,118210990170247),(711,16980238526),(712,123708548317329),(718,1126031313919000785),(719,1315893708236805239475180465573992019863453716),(722,1396237938530377750),(727,126033763704625420093005844),(731,262472003748202714536652038172),(732,105015642783906),(736,189339914621275190728648963085123711515773982132977732),(748,99135643833552435346219033),(750,2393557092557860909327837691019272),(757,1139548160047677613),(766,1126026915335233695),(767,1751936540138848260),(768,1396180210076278806),(769,1139547607204798626),(770,1787965337157812228),(771,812119194395110487953636663321),(772,1823994134176776196),(773,9224385445731208978484),(774,959366236768223379),(775,13134604256868827963460),(776,255044061096568090691153240086),(777,269902968825080357342314709038),(778,3547445),(779,15237542059880044871702),(780,15101255888),(781,3481873),(782,2089306092920198452017740214599688),(783,1751958533056086060),(784,1783483730783207455),(788,3514649),(789,3547417),(790,160630559239959010684460686724348699263001),(791,1121489226148937752),(792,1117016417612972236),(793,3383583),(794,1139511873076871343),(795,2039913),(796,3547423),(797,262470492295739760873408970758),(798,824256599015211047),(799,16980099167),(800,1022571721747150195846537592854),(802,3449129),(803,3481897),(805,3547433),(806,103366958002694580072947734),(807,89464347790445215033270289),(808,10921089541962830520358),(809,1000332022979128885166782324794),(810,14430150804),(811,17282053251296826546188019068156821535),(813,3210116305033915244569),(814,3449141),(817,257522057164172478927826354196),(818,2548009),(822,3547447),(823,11363433064927097757716),(829,3547457),(830,881448370657337264749968695332),(832,2150183033198643116711202311913476),(833,756685010740740136),(834,14462706763836066160646),(835,1026900988382969956),(836,9335178526563302449312),(837,419247152002633912475140212972383449022470),(838,7221300466432589933459888379559956),(839,3481929),(840,3514697),(842,900800198816596040),(843,981901280825409620),(844,14610298737421724516418),(845,138548264091780),(846,126034354072493372836585513),(847,963850593599782998),(848,819735405523927094),(850,292182262275129505533585989652),(851,117112082899145),(853,3514709),(855,108203214782563847118823462),(857,123709488251030),(859,123708817088672),(861,1139514621721690274),(862,999894786331918495),(863,2190757759251544668354817846485012),(864,7859258840735571787910),(865,1035908187637710950),(866,8302039249149590962200),(868,3514711),(869,3481957),(871,2393596711475411687838498813190182),(873,3481959),(876,123155101302916),(877,3481969),(878,810728206269186100),(879,65894058146388948185825332),(880,657604719426961424),(881,3726512548007385571366),(882,6789226077374270161046),(883,344396994291511359815235860918685216792601),(884,1400653572999610400),(885,13208364209366676987945),(886,70126110207819738898407560),(887,900803498021822473),(888,959377232421355654),(892,70126220762173494038659208),(893,138548934582325),(894,37885188645057900852503848657112080404),(899,1044962122311000230),(901,2048741273108432201381774658781204),(906,107598235332395619655786537),(907,8412679160296561352741),(915,1139534415481462938),(919,9335079425376905306260),(924,128452205653182433972502536),(925,419247152002633912475140212974033521770502),(935,136354877857879),(950,886400735498763035597402202185),(952,84628054391824420939399176),(954,954862087519248519),(956,15100797081),(957,136354073264332),(959,89767022237457257977364516),(960,11437512798288398827539),(962,136353804632183),(964,5030423864941332508145246035132438),(966,123708951306400),(968,1032535084037082625523725967380),(970,122060220211335),(972,564564738657337360201624461447),(974,1116993323170717828),(975,846786653540582525608260788249),(977,252563344724350999821138575364),(981,10367606161556126474260),(982,139104999801005),(994,1040457421293019305),(1004,10330573045875393896456),(1005,2393557092557860909348180870971414),(1015,626467181525758954122724835352),(1016,123710025072775),(1018,139105000071341),(1019,16711606425),(1020,139104999997644),(1022,139103523479700),(1024,6789226075725002719382),(1025,2150190453584585897409895756611588),(1026,8486403092793753395252),(1027,14295400595),(1028,1040457421158785193),(1030,136349240836228),(1032,1139532763999158430),(1046,8523395679379461947524),(1053,981902380337037398),(1059,123159933731020),(1062,139104999948450),(1069,65969876167093161339265914265216925700),(1071,841834289289466077568756686868),(1073,74956647834923882229702681),(1074,103367511432038939215175702),(1075,3416421),(1076,139104999456863),(1077,118211594543302),(1078,3383639),(1079,10330573013989154013204),(1080,3383607),(1081,217896187293743957622208512008),(1082,2393542236369772647757286555721750),(1083,84628017489329074735357972),(1084,15973728467),(1085,123709219651743),(1086,65892360838755939798630540),(1087,2810137),(1088,84931392682915844300881942),(1089,1139532764334702750),(1090,12617996333166656643094),(1091,720660062951104521),(1092,11437373172956055117855),(1093,2072812),(1095,118211594150041),(1096,26297272851911974570049567),(1097,1013428127551529110),(1098,968391031363379333),(1099,1387154318519672857),(1100,15839166516),(1101,108203214782563847118823494),(1102,117112082702489),(1103,292180448775575486367304720406),(1104,136344273928216),(1105,2629941),(1106,2072764),(1107,101716973527080),(1108,16980025517),(1109,16711999689),(1110,9335092933428015104162),(1111,15033221192),(1112,123157650931752),(1113,139104865779934),(1114,11363649245956354228265),(1115,7221379649562506678158902086107156),(1116,3416405),(1117,1049422282772512792),(1118,1391646373744869408),(1119,18740564052032768300023828),(1120,10957888426480662511636),(1121,76468358574814774633504788),(1122,101715093651496),(1123,16980476092),(1124,123708817088545),(1125,232759326963799318555384815636),(1126,123709018071185),(1127,900819991636017215),(1128,139104999612573),(1129,1441256888145936416),(1130,1396163716931960863),(1131,3416373),(1132,101716168220726),(1133,10367606130769331109908),(1134,887310291930628229),(1135,936859236700815369),(1136,139104999022653),(1137,19275915559573569796066474858350149652),(1138,130307430326444),(1139,16980025501),(1140,76473745596095335159365794),(1141,217903139613466041255649902612),(1142,136904768397481),(1143,88521223381022),(1145,70126220951326327857029282),(1146,123709957595289),(1147,3383655),(1149,287228688692356057799315398681),(1150,232759326963799318555384848409),(1151,123709018071193),(1152,123157718704168),(1153,9187433413538822389784),(1154,1121498015665127448),(1155,257522055762161382530610438152),(1156,9335178531511306199250),(1157,16980099183),(1158,16980492510),(1159,1139548156960456799),(1160,1121496924677243028),(1161,65894390187793823386845316),(1162,1135007172259405847),(1163,35667112162808395737767977),(1164,107598678076772488547999780),(1165,9335097462319832735908),(1167,1139548157497426082),(1168,123709756686490),(1169,107598678076773038304157764),(1171,89464348029142593159110694),(1172,10920927384338698674214),(1173,42041906256332100078764733578814455828),(1174,16980410572),(1176,5132068630877081787614651948015636),(1177,11474298200596664598550),(1178,138000387637410),(1180,102762421323925919114084425),(1181,810733705034899477),(1182,136904567087273),(1183,8412616117598292582454),(1184,846777897297813668),(1185,1040433780048076967),(1186,57728421734604559184298004),(1187,14027448510),(1188,1333121018595975206),(1189,7379400237759766667285),(1190,2924841),(1191,2231322579062941979623303044972566),(1192,11363577184513824161817),(1193,12138353934861957513224),(1194,1013429776953188487),(1195,3991994021428548795075370103158827757202644996),(1196,9335097462319832473764),(1197,2793753),(1198,9334867750697129189524),(1199,10957762314144546209800),(1200,26297272838392927807021076),(1201,217903744076384856869003640854),(1202,15975263202941212065817),(1203,2352987321590326626475598363672596),(1204,14294753301),(1205,84628054247701536751951879),(1206,139103523479762),(1207,16980492478),(1208,6715326459403781218327),(1209,1067457028019355804),(1210,125908376854661),(1211,117112082825237),(1212,1135024768070254681),(1213,138548129177641),(1214,136904768299161),(1215,11437512780696078565407),(1216,122060220833942),(1217,139104060350660),(1218,7416419872882147139732),(1219,11474397264393022095380),(1220,1135023660303310873),(1221,1333105624627855368),(1222,122060220588179),(1223,139102516814029),(1224,2353026940507877404979661744947236),(1225,118211795779732),(1226,35062058772539289297477652),(1227,107598678076773038303895588),(1228,4807399052462981910728430068318244),(1229,217899511581506994918392012820),(1230,89464347903039054343880729),(1231,10920801280799883444249),(1232,93091568209844249846685716),(1233,6715317487940734992405),(1234,123709488152726),(1235,1121523316177813670),(1236,123709756727494),(1237,2393611563733162676467502080507924),(1238,137454054523039),(1239,102762421305909871135719444),(1240,136904567234744),(1241,8412562077158187901096),(1242,16980361406),(1243,6896583820305423996690734640431124),(1244,7261949424761318277199185171636231),(1245,84930839253571485158678550),(1246,16979451999),(1247,136904701452472),(1248,1139511872942481556),(1249,1044962122310688903),(1252,17282053251296826546201529867038933014),(1253,19608161693956502602547372067463077910),(1254,1117002664724062233),(1255,103367511432038389325045782),(1256,846786653983331405525146026057),(1257,1139548160316448965),(1258,56828716058713851290015781383639285782),(1259,1139541559890772130),(1260,1135032463845400645),(1261,16980476083),(1262,1139537711599992989),(1263,75262642858011976906588310),(1264,136354743525417),(1265,139102650876063),(1266,123709957988553),(1267,16980082875),(1268,51180409859346198874553940120661467156),(1269,16711999717),(1270,118211594543305),(1271,549955457943075926825608593813626308378665),(1272,103367511432038389324652566),(1273,941364485729869968),(1274,103915929854108),(1275,126456051982423),(1277,250090487513794649552341671961),(1278,13245293703768039637030),(1279,100617393963038),(1280,9335079445722031530165),(1281,108312969494662),(1282,89464348029139843910148101),(1284,2109588490735310581555671108583432),(1285,981897982156128310),(1286,855784544581083175),(1287,1126019767973085347),(1288,968389382095954055),(1290,16711590041),(1291,15100797085),(1292,1387155418031472669),(1293,16711606453),(1294,124825059259460919809728537),(1295,138553096519884),(1296,1135030815786934473),(1297,11474018942780788867080),(1298,2109588490735310590562870363340808),(1299,2150158272886700121074969509773318),(1300,846779546430898324),(1301,70126110207819738898301060),(1302,139103657771214),(1303,999917328266616967),(1304,14698602694),(1305,117111478493317),(1307,1067478469435760772),(1308,959381083329708165),(1309,16040902799),(1311,9335097462319832539309),(1312,1396146123605008409),(1313,1076488417469587590),(1314,1013431975842226336),(1315,1013423729102028959),(1316,11437373172956055117849),(1318,9224421497627167219846),(1319,107603142224867673034735684),(1320,89464348029142593159110664),(1321,68915560935102388437680260),(1323,118211795796118),(1324,11474343214599618478088),(1325,136904701681848),(1326,19608344260406572436277187413438677014),(1327,14430150852),(1328,93696104915640006664953897),(1329,125908377288905),(1330,99135754527523827859267601),(1333,968391031162069127),(1334,13134604257418516668452),(1335,93695551328666361425813529),(1336,84628054382816122173046792),(1337,232759024658503399257558917151),(1338,10597068950355526724163605748173414534968709906436),(1339,1126026915805282482),(1340,84628054184646193696636945),(1341,136904567070889),(1343,14295908485),(1344,16711983305),(1346,9187528000683587739782),(1347,139103322169534),(1348,139103322169407),(1349,117111478526085),(1351,1139536065151099033),(1352,136904701305001),(1353,118211795476633),(1354,8486502191235465855176),(1355,136904768413865),(1356,139101040205986),(1357,2072637),(1358,139103321841823),(1359,1013431975841890449),(1360,2924853),(1362,139103120777415),(1363,26297272838392927807053849),(1364,93696104730988573517668377),(1365,7342691439533838475398),(1366,122060220809351),(1367,14430150789),(1368,2150190453584401461496005454520324),(1369,881444743842984925567394422825),(1370,137454054465695),(1371,89464347903039054343864345),(1372,17614319630945720442027993338986151940),(1374,8412674679794598215812),(1375,1032472521387962221729939890201),(1377,881448370657337264749968433157),(1378,1013431975439237265),(1379,17613609726801645310645872814238875652),(1380,11363649242107258052628),(1381,1819512527668027438),(1382,51177630859696522518938014278855327750),(1383,954875284611965065),(1384,122406174453919455710953476),(1385,1035947774888738918),(1386,139103321907359),(1387,6641219709393323630615),(1388,83566373601304),(1390,1139548160584876241),(1391,981897982156111924),(1392,1139536056761630750),(1394,981897982156013608),(1396,1117016417545429020),(1397,6715425574331791884309),(1398,6641539518845151330325),(1399,1008905282778734613),(1400,9335178532611018973346),(1401,1139548160182173858),(1402,1139537714217156632),(1403,846786653429897554816993255431),(1404,101167217795220),(1406,8412526029114077519893),(1408,76472859940699068265865366),(1409,1139511873076895906),(1410,7416419872881677353108),(1411,139099899183261),(1414,84628054391823321830498329),(1415,1139515721367437469),(1416,1013402278759301150),(1417,9335061427474694389918),(1419,1139548156826337442),(1421,9334881264245931262102),(1422,11364333823886040121364),(1424,1139537714217238685),(1425,5132006763497379267471860011638920),(1427,8302039248048468779060),(1429,1067455377946484898),(1430,1116978479696093205),(1431,1008892088639201301),(1432,614073876825574466371124928644),(1433,5829873772402676318229)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752871,get4 s2752871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc38688ad04f1 0x22360e984f08fff 0x1ffc446839515d5 0x17a43fc834b0832) (w 0x3142ef83230bda 0x273c19288868647 0x190c35881e3047e 0x1744151869d0cce)) (q (w 0xe2c4528737066a 0x24ec3a287f703ea 0x27ac06480b30646 0x2e614985490172) (w 0x247a192c793123d 0x87c06483230e62 0x27ac2ef8453064a 0x12fc48689b50b0e))) (q (q (w 0x17c205cc5490172 0xc8e28785ed06b2 0xad439d83371005 0xa4c0328101133e) (w 0x1854011864b0c56 0x22e423b838d0d72 0xec42e6848d0d62 0x1942080c4530b96)) (q (w 0x86c11e42b58c96 0x9c419a873b00b2 0x185401183230bda 0x1662e586b90c96) (w 0x16419bc8690919 0x211442185cd0762 0x177c42087fb0f1e 0x174a1acc453043e)))) (q (q (q (w 0x2b543a843958ac2 0xdac2e687770d4a 0x782328c70d0f2e 0x1eae2e586a50f56) (w 0x1d643b381010ec9 0x16424641018f56 0x1c9439185cd0762 0x9c454e810103be)) (q (w 0x15242298651160e 0x177c2f683350526 0x6423382688203 0x10b440885070992) (w 0x1fdc0e985d3142e 0x147c2f683450bd2 0x283c58342698bbe 0x26d40b98283080a))) (q (q (w 0x9a408084bf121a 0x15241498359072a 0x177c1e9848708d2 0x28641c689568203) (w 0x18542d786d30046 0xcf435c86b10d6a 0x15242e683b1066e 0x1e3c42287431086)) (q (w 0x8e2ef84530ff6 0x247a050c58f0141 0x247a19bc5df0ca2 0x1ddc48f43598f2e) (w 0x123435c866d14c2 0x1fdc4fb83590762 0x114c0508353066e 0x2742011c0230bbe))))) (q (q (q (q (w 0x27d445243378b9a 0xc9c1a640238046 0x177c45287ad06b3 0x26d40b983fd071b) (w 0x177c0808023097e 0x298458787e28047 0xf62080c78f06a6 0x15c42cd843d144e)) (q (w 0x12a429185e90436 0x163c4b788470b02 0x1b6c420851f0202 0x21b433681b90da6) (w 0x114c35c86b10d6a 0x152442285df0b96 0x4061d885cd0526 0x24340b98589160d))) (q (q (w 0x210c0808337097e 0x3242ef84530f1e 0x40606281df017a 0x77e4da858f0d89) (w 0xd4c2dc8a7315d5 0x6e457e851f03be 0xd2c22983370d62 0x31438685df0bda)) (q (w 0x12fc04f41b98b9a 0x152454e8aed0372 0x3142ef82790e46 0x9a41ca409f8202) (w 0x121c2348101013e 0x243204fc02307a6 0x40626b88ff0b3a 0x1cdc15188910e5a)))) (q (q (q (w 0x1d0c3a387f70762 0x8c064809f1276 0x1ea2011c0b90bbe 0xcd43a989d7132a) (w 0x17b41268a9d0b0e 0x27e2ef876f160e 0x7f405cc4bf15e5 0x1dbc3dd865b1622)) (q (w 0x1ed404f87330bbe 0xa8c38541b98b96 0x1fdc4f587a90f6e 0x1ccc19e81b90e1e) (w 0x1ed42e58453013e 0x3de07b81fc813f 0x9a454e870f0ea6 0x1eec2438469160e))) (q (q (w 0x2c420dcc7b50ede 0x1ed43dd865b01ee 0x2654080875281ef 0x3dc38787f70f52) (w 0x1edc0dc8733067a 0x17341d8853d03a2 0x172c229809f0f72 0x27e01185df0f6a)) (q (w 0x140207bcadd0bd1 0x1c3c39981d304d2 0x177c04f80c50192 0x121c23480230f6a) (w 0x9642bd85f08047 0xa8c50c409f8a1e 0x13e42e389b68373 0xdcc0f089fe83a3)))))) (q (q (q (q (q (w 0x187416e8ad683bf 0x1f441e980650aca 0x434080875483fb 0x2414305821905d6) (w 0x7f438882798bae 0x15241e987d1100a 0x184a0fec7cd0bbe 0x84c26086bf0986)) (q (w 0x23544e785b30552 0x5743aa810d03c6 0x175c0eb89050ba2 0x77c25687110dea) (w 0x19b4315886d0d1e 0x74435686a30d52 0xf4c22984f90716 0x1f342a487c30fa6))) (q (q (w 0x7444f587ce83a3 0x8c3d3845303fa 0x287431141d18072 0x275c3ec83530f82) (w 0x161c3aa84bf12de 0x2c1c1268a9d02c6 0x1dcc388893b00ca 0x1ac42d9847083bf)) (q (w 0x17441c589cf0fb6 0x1d5408680b903fb 0x175c482860b151e 0x15243b981df026e) (w 0x17020efc4f90bbe 0x1f4440285cd09e6 0x13e42e3838b03be 0x177c2a483d308a6)))) (q (q (q (w 0x3f44dd87d883bf 0x1945838a9d0eaa 0x1dcc22987111276 0xdcc09b827886e7) (w 0x1f3c4f587d1100a 0x177c0e887cd03be 0x1e9c2a483d308a6 0x8ba011c0390046)) (q (w 0xcd423580398b0e 0x177c3d085ed0646 0xd74111862083a3 0x21421141df86b6) (w 0x2b5443187ea8447 0x27a2117c849040e 0x784373862511ae 0x18c213cc4f90b96))) (q (q (w 0x74c27581130f1a 0x207c13c83738e52 0x9e611787691092 0x111c1fb852707e1) (w 0x163c4b784c90ef6 0x6f44a243d9936a 0x11dc029838507b2 0x198432386ab047e)) (q (w 0x1d2c19e82bf0cbe 0x114c0fa854504f2 0x212440f82930b96 0xe3213cc22f0ed2) (w 0x1dec26489b503a2 0x13d42a681070a56 0x172c3de827910a2 0x8bc3b48849103e))))) (q (q (q (q (w 0x259a083c0230faa 0x114c07e86a50b6e 0x9e631884ea83a3 0x21640bd81d106e5) (w 0x5ee424881f1016 0x5ec3a5833d1261 0x1d3c11787690bbe 0x114c2e584f311c6)) (q (w 0x7460fa88550a7e 0x6dc0e185910e05 0x253a0e1c849103e 0x86c1db810b0b02) (w 0x18543f58acd13ae 0x9c419a86ad132a 0xc8c2f687ad08ee 0x2164229851f02f6))) (q (q (w 0x177c2e587a11016 0x8bc3b481c30a7e 0x27d448f80a082f7 0x744428817b0bda) (w 0x41c42a874f0386 0x1f543d0822f0ed2 0x41e01185df0f7a 0x18c20bdc2bd0519)) (q (w 0x746275842d0226 0x1d2c424828d83a6 0x41c06280c90e52 0x282a083c0230faa) (w 0x134c26489d7132a 0x9340b185870ed2 0x1e84583851f010e 0x163c31842bd8bbe)))) (q (q (q (w 0x15dc48f83738bf2 0x1e8445285e913ea 0x212415e838d8bbe 0x87c42885cb1536) (w 0x114c08387d50f7a 0x228c56642bd8046 0x67c085819d06e2 0x9c432683370ed2)) (q (w 0x21645838059010e 0x21442e587a11016 0xe342ef8453043e 0xaf442a8a9b1092) (w 0x87c42885490526 0x114c08387d50f7a 0x1e844ee40598046 0x67e064874b033b))) (q (q (w 0x135c25f81250ed1 0x67c3f588491642 0x3243a581070f42 0x49601187d500b2) (w 0x222c559857710a1 0xcdc3bd86b110ce 0x26d42c784bf0992 0x2294424834b0b72)) (q (w 0x1d2c2a487a108a6 0x5620cfc8550192 0x258c3b480f10392 0xc6415182191122) (w 0x21541d8819f0fd6 0x41c3de8453024a 0x1d2c06287290166 0x8c3ea80590192))))))) (q (q (q (q (q (q (w 0x496156820a820f 0xe220acc53b0e29 0x17443c0419f8a86 0x4262e881088393) (w 0x1152105c1d71589 0x11643cf421f86f2 0xc662e6876c857b 0x1e8a19bc5cf14c1)) (q (w 0x171c561438986ee 0x10f62e88af6876f 0x872124c30f0491 0x2b5426a421d8b9e) (w 0x11ae25188fc88ab 0x1a02238c4a31195 0x17444dc437586ea 0xee61bb83b88953))) (q (q (w 0x892256c4a7157d 0xc3c08842258606 0xc3e1bb84bc8223 0x297225ec0fb113d) (w 0x171c47144d58b9a 0x143e25186a48a0f 0xbfa291c53b0d9d 0x14ec10042ff8946)) (q (w 0x1596252861c8403 0x9722cdc5d10fb5 0x6ec044425d83ea 0x7600e817a8113) (w 0xc62073c50d01cd 0x1724100417b8a72 0x80650d80228377 0xc6635d84bf02c5)))) (q (q (q (w 0x177c0e280b908d5 0x11ac50a871888d7 0x23443ee87830e7a 0x2292286c5df1156) (w 0x22ac3d745398d76 0x16be03287708b3b 0x1d0c38f838b13f5 0xa1a2dbc7e31082)) (q (w 0x171c03284d712e2 0x1f9449f8713082a 0x217a20ac3d308a6 0x58c1a983250c02) (w 0x12fc45c8871136a 0x16bc2ee86250c46 0x177c22980650206 0x4340fe43258ba2))) (q (q (w 0x12fc26b870906b6 0x10541928af50e42 0x177c28c88e70b6e 0xe2c4d741fd8a92) (w 0x27ac50a81fc864b 0x234439941fd8a1a 0x1c3a2dbc8fb082b 0x171c2db8613942a)) (q (w 0x1eda2dbc5df0716 0x7f43d485b713d6 0x7f601182010a1a 0x2ae2286c4bf08e1) (w 0x40c2b245b7876e 0x143c3ab461d80ca 0x2a0450084bf09ae 0xae448287dd0fc6))))) (q (q (q (q (w 0x21c4174462193ee 0xba625f8623136a 0x114c16389bd0b3d 0x29d2163c2190206) (w 0x23443a188fb0722 0x13cc29d82c7071e 0x21142ef84530b8e 0x12fc0c18810858f)) (q (w 0xd0c3a181c508e2 0xb1c42085ed11a2 0x27dc00088430f1e 0x12fc50042c78bbe) (w 0x6cc54081c508e2 0x2324238438f9036 0x177c50084bf0ff2 0x11c425f88108b3f))) (q (q (w 0x1cf435d81c5153a 0x22941a1859f0f06 0x11c2318c5df11a2 0x1cf40e2887705d2) (w 0xe3c10c86311502 0x177c08182c711a2 0x8742db42c78c42 0x1b2c0e482390952)) (q (w 0x192c43688f70336 0x1ab435186a90cda 0x13cc2e3821908a6 0x27418782ea8337) (w 0x1c24233835b021a 0xb2c26484d70b8a 0x12ec1c888a51402 0x66c23a84770972)))) (q (q (q (w 0x1c8429f85c70526 0x1c7c56c8a810502 0x1c6439187250432 0x121c2348621058e) (w 0x27dc00082b908a6 0x167a0cdc5d70bbe 0x1ea438787b51502 0x7f4100819b0f5e)) (q (w 0x66e0118a150046 0x3f43ab81430fc5 0x177c22980650aca 0x24142eb41438eee) (w 0x50e15c87e70286 0x18742ee879710d1 0x27dc22980650206 0x1c8a0e4c1430bbe))) (q (q (w 0x64c192421d942a 0x2854390419388a6 0x60e26b81828473 0x1c22163c35b0cad) (w 0x2854386871f0306 0x15040c98239058e 0x72410e82190762 0x10520a1c4530286)) (q (w 0x184c2ef8961038a 0x50c3dc87a90762 0x8c0fe82010336 0x64e0d78a0a8287) (w 0xee20cdc4ab04fd 0x207401e41c98826 0x8061b3891e83fb 0x177c25f8761136a)))))) (q (q (q (q (q (w 0x1f343c7836b097a 0x15740fe421d8ba2 0x2a7458341fd8a6a 0x7f60fe85d284ff) (w 0x18dc01e42c78286 0x1bf2174c7e90597 0xbae01e85630ace 0xc2c2ea893d0a6a)) (q (w 0xf2174c45305d2 0x142c1eb83678c1e 0x1a8c354886d0d96 0xe2c2e38325050e) (w 0x1472143c10308a6 0xf521b5c5d11536 0xe3e16e800108f6 0x247c0e2850d1369))) (q (q (w 0x13d41588b070e6a 0xe3c3b9853d0fa2 0xa1c1b585df007a 0x9fc3a4428785d2) (w 0x1f4c25e865b0ece 0x174410e82870f36 0x14d41b3421d85d2 0xa1e427803c84ff)) (q (w 0x1aa4365827f0ba5 0x114c1c585c7064a 0xcea13fc2c70286 0xb1c10e85d5062a) (w 0xa1a10ec27f0286 0x9fc10e85350ab2 0x1840a5421d8286 0x1564175427f838e)))) (q (q (q (w 0x87447684530a6a 0x25220a1c143058e 0x86415181f51182 0xc3454087e31082) (w 0x1c7c10ec5d70b96 0x1ed440b88af0f9a 0x229419a892a850f 0x1c8c163c5df03ea)) (q (w 0xd4438787191156 0x128c250848708d2 0xb1c1e442e98b8e 0xbae3fb87a90f82) (w 0x1d94149831d0e8d 0xcee3dc87d10fde 0x1d4c1a8ca9b1329 0x1a221b3c5c71186))) (q (q (w 0x21c43388371036e 0x864149833511aa 0x1e9c30588a50eaa 0x177c196833b06ce) (w 0x171c17584f91156 0x78c3bc875a8677 0xa8c162865910e2 0xcec3d787c703ea)) (q (w 0x12842e382e905d6 0x22ec2e942e98946 0x1d8c2e5835085d7 0x22ac2ab832d0f9e) (w 0xd4c19b433b8bbe 0x19643ad8871135a 0x206c19e8a19132a 0xa8c13489eb0e7a))))) (q (q (q (q (w 0x1ebc3e388190b96 0x174c25a85df0676 0xa1c17482eb0fee 0x128c250848708d2) (w 0x191c12e42878286 0x19c41b8425d91ee 0x23540de86e885d3 0x1aec54e870906b6)) (q (w 0x2b6414988a5066a 0x1c4c10c870d0572 0x1c7c45587231436 0xd4624485208677) (w 0x173433386d105c2 0x128419d871886cf 0x128c38781430946 0xa1c50a82870286))) (q (q (w 0x128c250862e850f 0x23414381430677 0xa1e4248143850e 0x9b43d585b90c7d) (w 0x1fac45285e9066a 0x177c11788630ed2 0x1ca425183d30f42 0xc021b5c1430faa)) (q (w 0x2b54143438f8b7a 0x128c0a1886287ab 0x2124583838c87af 0x193442888550072) (w 0x188c45c886d064a 0x1da407e81e10c4a 0x14d43d0845307aa 0x21642518059004a)))) (q (q (q (w 0xf5c3f5836b103e 0xe60a187d50e52 0x943ea8543045d 0x8be0a1885900b2) (w 0x8bc42880870719 0x166a117c143050e 0xdae151835b021a 0xf621eac04d0ad1)) (q (w 0x16e410783d7806a 0x8b437c824704c2 0x1e8427c853710aa 0x46c184420f8a6a) (w 0x236403c820f10a2 0xf541e6411b8fd6 0x8843e282430b0a 0x150c42a885109ea))) (q (q (w 0x236408d881f0a7a 0x46e29a87a10fd6 0xdac19e84bf15d1 0x1da4143811b132a) (w 0xe411785cb004a 0x216424387d500b2 0x246c56740398286 0x13d410288090482)) (q (w 0x83e07c852080b3 0x88608681031141 0x50c3f58ad51091 0xb4c13585ee845f) (w 0xc1413e86e50d76 0x8bc3b480fd0e52 0x50c3d087eb055a 0x90607885df0072)))))))) (q (q (q (q (q (q (q (w 0xd84157816f0665 0xe6c35d82590ef6 0x13d42fe852b147e 0x5be2ef87a10a9a) (w 0x9060a182210481 0x229445488ad0d75 0x1e84394850f0e9e 0x2caa121c0390286)) (q (w 0xd1c16988c71366 0x90c13ec3050c6a 0xab40a187a109f2 0x82437242878072) (w 0x4941a3879d05a6 0x21441218209860a 0xab40a187a1050e 0x8bc3b4890f0072))) (q (q (w 0x50c2ef87a10fd6 0x5be0b78854845f 0x1c44d542438432 0x70c038c3710c02) (w 0x21bc103876906b6 0x19ec336862b0c72 0xa4c22984910d72 0x8bc2e882410f7a)) (q (w 0xe42ef88d10e96 0x104c26242878286 0x114c17f8789095e 0x109c09b880b10b2) (w 0x189445c81c5154e 0x2142157c74b10de 0x168c2e382e70486 0x21bc3118871055e)))) (q (q (q (w 0x1ef440f8197040e 0x1d2c11785d10482 0x50c01c85df11a2 0x1e22121c287097e) (w 0x29bc10b82ff0392 0x188c43888d50c02 0x114c39481e1154e 0x7261ad874b10b2)) (q (w 0xb4e01c84f91401 0x864109824b0d09 0x124c19c833f042e 0x19b4436837111aa) (w 0x174435686a30cf6 0x186c33b424b86b6 0x8400f8371012a 0xdd419a843b0e06))) (q (q (w 0x12ec45284e70416 0x207c169847508ee 0x13040e4835b097e 0xa1c26181c30496) (w 0x23443a582430ed2 0x8bc01c88490bbe 0x21643de82930482 0xdc200fc4530286)) (q (w 0x21c433880219536 0x70c00f8601012b 0x8bc121876906b6 0x50c3de82930482) (w 0x1aec0ff8940803f 0x8b417c83630b72 0xc0c112853710aa 0x1faa0e4c7a1055a))))) (q (q (q (q (w 0x216401281c90442 0x188a105c1430072 0x45c1b842258c2e 0x68410889ab0302) (w 0xd6c0e188d50b8e 0x229c124876910a2 0x18e44378729040e 0x1ae433d866d0c56)) (q (w 0x207c3d084530922 0x1e143f58535046e 0x121c42c80250392 0x23443a5801f0416) (w 0x45e0a180390bbe 0xb9c428851b02dd 0x188c2d185c710e2 0x71443782af12c2))) (q (q (w 0x1fac40f8197040e 0x216401281c90f0a 0x1d2c00f820b090e 0x50c01c85df11a2) (w 0xdc20b7c117097e 0x229433c83350b32 0xd6c39481e10c52 0x216401281c90fd6)) (q (w 0x1da40e18039003e 0x22ca0b7c14302de 0x5bc0c0c7a10492 0x207c00f8117097e) (w 0x2c6a00fc0390286 0x1da407e8729060a 0x50c3d0884915aa 0x212208bc0f10072)))) (q (q (q (w 0x40c3b487291602 0x3c408b87eb021a 0x45e01c81430f42 0x1da41ad81bd00e1) (w 0x22e419288510306 0x1ac433d866d0c72 0x1e8422984910d72 0x1ef408b8293003e)) (q (w 0x23443a5822f0ba2 0x50c01c88490bbe 0x1874235885480e3 0x1ef400f87a108a6) (w 0x177c468874b045e 0x2a3a0b7c1430072 0x11da0e4c7a10306 0x424300843d0c76))) (q (q (w 0x19cc438886d1172 0x130c01084530ce2 0x1da41ad81bd0982 0x1c40b787290392) (w 0x8bc42488d10e96 0x21643de8293022e 0x7c2ef80390286 0x23cc1a18a288043)) (q (w 0x81427a89590066 0x150c29e885110aa 0xf4c01080250a6a 0x1e8442c8469003e) (w 0xfda00fc0390286 0x2152010c5e9083a 0x150c29e885100b2 0x97a019c3d30a6a)))))) (q (q (q (q (q (w 0xd042ba807d0cba 0xe60fa82950cde 0x13ac06684c912a9 0xcf43a5872f09e2) (w 0xd4c1b94059866a 0x70c1498059117e 0x177c40f87290226 0x13e442482070ed2)) (q (w 0x2940ac405983ea 0x1d3c29d889b076a 0x1c6405885910aa 0x24a411f805503bd) (w 0x1c428c85450072 0x1b2c16485f70b02 0xd4c1ae88f70c8e 0x22fc32c865f0cc2))) (q (q (w 0xcf4148807f057e 0x74c0eb874b0e06 0x21642298059036e 0x81c3b485df0e52) (w 0x7c25084a31092 0x50c3de81f50b96 0x15621682788073 0x214202cc1d11091)) (q (w 0x74c3ea8039071a 0x128c39484a100b2 0xe60a1801f1092 0xee2038c2ad04f9) (w 0x125c0d281670116 0x21540b184bf0342 0x21b446a82170432 0xdc4338863310e2)))) (q (q (q (w 0x229419a86bb00fe 0x1fac3c2810d06b6 0x121c27c85c700e2 0x1da43d0885908a6) (w 0x74c3a581b7040e 0x1640eb87030522 0x212425187290942 0xe40a187bd003e)) (q (w 0x1e84156820880fb 0x13d42a68706814b 0x2354108821910aa 0x3361b8867110e2) (w 0xd6c45283350d76 0x1f442880a50fd6 0x75c38182910072 0x81c3b48059036e))) (q (q (w 0x128c39487a10f7a 0x7c250881f1092 0x16e41eb40398286 0x91c14f82610f3a) (w 0x1e842aa822d0df2 0xbdc122407d80f2 0x56c2728a030bf2 0x10c437683f507e6)) (q (w 0x29603c800b0012 0x1e74218822b053d 0x75c03c80a51456 0x23741268b22814b) (w 0x98a089c0790ad2 0x2c8c17b82f51406 0x44c45289f50142 0x1e400580090862))))) (q (q (q (q (w 0x121c3d0807d0bbe 0xcf44ca87eb11b2 0x81c3b481d30e96 0x1640eb87d50b96) (w 0x2124250881f0072 0x50c00f84a30e52 0x23dc1a880888227 0x22c21441178c66)) (q (w 0x22408586050d32 0x1abc36b86d50c72 0x7ec2c68595061e 0x11e428184ff0972) (w 0x12fc08b86a30d8e 0xe141f5821109ce 0x28459182fd06a6 0x96c218809d014e))) (q (q (w 0x15a43ba80ef049a 0x294089879d160a 0x114c428807f09e6 0x177c03c880b10b2) (w 0x1c0c234811b036e 0x1e8403e874f10aa 0x26543f588d9090e 0x1da40e9874b067a)) (q (w 0x75c3ea85cb040e 0x128440f803900b2 0x7c25187291092 0x1640e9838d0286) (w 0x212425187290942 0x1dea03ec143003e 0x134c26484e50042 0xae411385350302)))) (q (q (q (w 0x1e42ef805900fa 0x1ca4424881f0072 0x216400f84a30942 0xd401f401f8286) (w 0x258a010c4690756 0x40c2e8862d0b66 0x1f6251871e8073 0xaec4a48ad11595)) (q (w 0x226250881680ff 0x22e38680c10e61 0xab409282671661 0x2cba04ec7a1060a) (w 0x4344e540a591ce 0x7c50a80a4814f 0x14a2052c1071092 0x3be27a854b0b0a))) (q (q (w 0x8640ac894d1291 0x1f342ab87e31082 0x2242e988af0fee 0x1284236807d142a) (w 0x7c42487b5014a 0x178c135802e814b 0xd240bc85f1007e 0x252c38c402f91a2)) (q (w 0x1c3c0608732807f 0x8642a089c88217 0x1bac4de84908227 0x19a433586d30d92) (w 0x26b459941178ba2 0x45c17088d506a6 0x40c3a287470432 0x46e2ef84530182))))))) (q (q (q (q (q (q (w 0x1bac1f882b50dad 0x10cc21783fd0042 0x24340b986bb0b02 0x22ac2ef84d7153a) (w 0x8610c85d30a6a 0x2ccc086811711a9 0x1c8c10c82930042 0x114c455811b0472)) (q (w 0x177c468808b0166 0x177c54e8b168043 0xcd433c8370822f 0x7043ec85ed0c52) (w 0xa4c08b8b3306b6 0x177c468808b00ca 0x2ccc1ad80a6822f 0x2b6457a84bf09ae))) (q (q (w 0x234415c81170472 0x1702053c5d10bbe 0x151c1c584f30762 0x46c11c87230b8e) (w 0x1744010803f014e 0x22c08588e91346 0x177c4688453142a 0x14a42c385388043)) (q (w 0x1c8a053c4f50a96 0x44c05381b30182 0x60c599835b021a 0x22c08589a3007e) (w 0x2a042ef88d108a6 0x8c50d8a150042 0x1f1a010c0a5003e 0x237a011c73d0192)))) (q (q (q (w 0x173444d823f075a 0x16041498447083a 0x1fe439186430da2 0x22ac0fa869d13ae) (w 0x1c643908711062e 0x14d42eb870d0e1e 0xcd42ef85e90ba6 0x2232053c8a50696)) (q (w 0x177c2f480a715ba 0x2841938368814f 0xcb4452811793ea 0x24ec01187f71156) (w 0x128c05285df014e 0x7c010846d0942 0x231c4338a4e814f 0x2a741a986bb06ce))) (q (q (w 0x46e2ef84f3135a 0x1b4c27f858d0dd5 0x23541b3866910ce 0x14ec08d8b3306b6) (w 0x22ac39184f30432 0x22c085803f0e42 0x286c0178a150e26 0x128c05280b3014e)) (q (w 0x84236846f0942 0x9a4011403f803e 0x11a424382eb1502 0x128425180a5003e) (w 0x8e01f84f90042 0x8c50a84f905d5 0x8425184a1007e 0x128414687288043))))) (q (q (q (q (w 0x324062874b020e 0x84052801f0faa 0x7c059802e8047 0xe2201fc023014a) (w 0x124c10b82190986 0x21c443688d50922 0x29e19a83710ce2 0x1da40db88a506b6)) (q (w 0x2a3c052410b80b2 0x8400f803f165a 0x17b418c88548237 0x4341ad811302fe) (w 0x114c08d8769037a 0x1fac2ef874b10a2 0x1e8401180710f0a 0x121c00f803f165a))) (q (q (w 0x42a08dc0210f7a 0xa4c08d82070442 0x121c03887eb0f0a 0x8c3de87a108a6) (w 0x2ec06380c1165a 0x7c010803f0e96 0x46e0be81a08217 0xaa4304865309fd)) (q (w 0x23540f182170b66 0x19c4339887110ce 0x22941ad833506e2 0x202c42c80710fd6) (w 0x81c3b488510f42 0x6f43de829313c2 0x128423682070ed2 0x8c42885c70216)))) (q (q (q (w 0x2ec06380c1165a 0x7c010803f0e96 0x31447387d4807f 0x8400f8729165a) (w 0x81c250810680e3 0x41e03881370042 0x41c01081c90149 0x29c452410780e2)) (q (w 0x29e3b4835b021a 0x1ae433d86390235 0x215405c81bd139e 0x2ec0de80a70226) (w 0x1d2c086835b018e 0x27446887eb0f0a 0x2cc22984870bbe 0x1c401f87a1003e))) (q (q (w 0xa4c01181070ed2 0x332053c0210f7a 0xcd435d829106b6 0x6dc0eb88a50e06) (w 0x1e8404e80590fd6 0x29c250881f0ed2 0x2cc03881070046 0x843de80a5003e)) (q (w 0x2bbc00f4021807e 0x1f4c2a182748047 0xf4c0fe403f8042 0xfc57e40718042) (w 0x7c06280710f8e 0x1fc400c86de807f 0x20442bb84d30992 0xc8c12a8899153a)))))) (q (q (q (q (q (w 0x9d429a8a97007e 0x8406287d30ee6 0x8e00f893b0046 0x8c01087250595) (w 0x8404680210676 0x2124011c02103b6 0x324146874a807f 0x7c0628729007e)) (q (w 0x95447940718046 0x147c19184f50f5a 0x150c29e885110aa 0x14d43d080710bbe) (w 0x1d2c42c8021004a 0x1f54011801f0192 0x239c59640718046 0x8411b801f114e))) (q (q (w 0x270204ec0710046 0x274038801f0166 0x91c2be827a814b 0xb541a186bb1286) (w 0x215402680a7826a 0x80c0ff85371456 0x1e4124804b10a2 0xcc40f8111160a)) (q (w 0x1c404e80a5165a 0x121c0128535007e 0x8400f80b308d2 0x9601187a110b2) (w 0x231426d815100b1 0x207c4248237003e 0x9425187290942 0xada019c0210046)))) (q (q (q (w 0xb5c515804d014e 0x12c29a820303fe 0x3243ea80690492 0x2c140e981cd0e96) (w 0x207c03c8033130a 0x128c25087291092 0x8c42c87a1004a 0x121c00f80b30042)) (q (w 0x132c275401f88d2 0x1aec4f382588043 0x78407e88808047 0x235c433868c804b) (w 0x7ec099403383ea 0xfe2e481f9057e 0x20ba025c8d70f21 0x8457240599156))) (q (q (w 0x13c42168753131e 0x2c9a010c1b70382 0x13c42758755131e 0x145a034c1b70382) (w 0x16743de40718bbe 0x27622f877a80f3 0x1212052c0d5100d 0x278401940318062)) (q (w 0x1fd444540a790a2 0x3940ca40b98bbe 0x109c1c440818102 0x1ce431340bb8926) (w 0x31e13f80610882 0x29fc1fb845f09c1 0x276a03ac39f00ea 0x3362de85c31212))))) (q (q (q (q (w 0x1a6206acacb007d 0x124442d8459033e 0x177c26b8af2820f 0x153c0ae87688217) (w 0x42c3b441118aa6 0x4442e981138f42 0x4460a281b703c2 0x21c40f1843f0225)) (q (w 0xa8c08181110c46 0x12442d08b1c8223 0x2682089c9b5097e 0xd4c089411b8b92) (w 0x235c438886d1492 0x40c2e886250c46 0x154c18b41138546 0x5400c837c824b))) (q (q (w 0x4ce1d283a30812 0x118422f840906fd 0xef41e2839f0732 0x15441fa83f708fe) (w 0x270c0f38380826b 0xf942df84610a5e 0x4d423f84850056 0x13dc3fe402b8aa2)) (q (w 0x1d0c3c78070826b 0xff420084e280e3 0x56e195834c8287 0x1bca0b3c1431021) (w 0x25ca0b7c293052e 0xc042f685e90566 0x37c36c4179871e 0x23c04b417d81a2)))) (q (q (q (w 0x5fe4cb88b4812f 0x60634e8969057d 0x65645a8a0d1251 0x22220cfc2a31169) (w 0x2cc3fe41a58ade 0x148c2c689908367 0x70e27981f50b92 0x225a0e4c45f08f9)) (q (w 0x2c34012862511ae 0x54c17d4025817e 0x22142d082c283a3 0x188c46b886d0922) (w 0x78a0efc1450c4a 0x436151810d1266 0x79e2e985090391 0x27d41598a770141))) (q (q (w 0x12120fdc5df069a 0x9441b441fd8a12 0xd6445241ff849a 0x5142d588da8407) (w 0x3ac24141df83be 0x6400780150702 0x8162bb81330812 0x11f2100c5df0401)) (q (w 0x81e2f48a7f146e 0xa8c0dd88e11169 0x276c4cc85ec8413 0x1724180838f0542) (w 0x8864a983e08417 0x8640dd85970385 0xb9c2d8820e844f 0x16d413b420f92c6))))))))) (q (q (q (q (q (q (q (q (w 0x18442a0820f097e 0x8ae1d885d10432 0x8be0a4836d10e5 0xe601c85b5041d) (w 0x160417080f90dd5 0x8644da890d06a6 0x1354100890a8473 0x90e2dd847c8483)) (q (w 0x2af2122caa1057d 0xec426a424794fe 0xe608180388493 0x11f2125c0e10ff9) (w 0x86401c424d8702 0x22740b0815a84a3 0x56e452845f1242 0xe610c83b10071))) (q (q (w 0x251c43c889d06b1 0x10b427381d3085e 0x6cc4ca416189a6 0x229419a84d70ed2) (w 0x204212ac8510b92 0x97e45281cb068a 0x13b412f83590bf1 0x229405c87d504aa)) (q (w 0xb7442485df01ee 0x16cc30489ee84ab 0x424502803b02ca 0x68430082e511aa) (w 0x21c44338645065e 0x19c433986750c66 0x7142e8829306e2 0x57a01dc35b0206)))) (q (q (q (w 0xb3c16880770532 0x1adc3fe81d901d2 0x92c07385df0ff2 0x1de3d088a50d76) (w 0x287431181b310dd 0xec3de8077139a 0x4c40ba835b0c1a 0x121c25f84d70ed2)) (q (w 0xcd42b888591016 0x177c3fc840110a2 0x9c41a182dd1116 0x1d2c3d088a50d76) (w 0x92c394810301ce 0x177c07b825509ce 0x5340e840779092 0x3dc06687fd09e2))) (q (q (w 0x84449441098bbe 0xca405382f90c86 0x21443a5834d017e 0x25da053c2930faa) (w 0x215431a82c70b86 0x29c0ce8345013e 0x107445287bd0636 0x2e43d085b91116)) (q (w 0x1f5439488510b92 0x29e05180ea813f 0x8b40bc87fd025e 0x16e424389f50142) (w 0x9220a6c0b90f42 0x4d20afc81f139a 0x13cc0af86b7031e 0x1604452819d10aa))))) (q (q (q (q (w 0x16e42fc84bf13ae 0x3f42ef80b90f42 0x27a0afcad50ed2 0x177c3fc88a5029a) (w 0x1e842dc810915aa 0xb3c3fe409f8172 0x57c04f8347029b 0x1fac2dc81090e52)) (q (w 0x1e843fc885100ee 0x212405c88a50bbe 0x56c0b0877a80ef 0x190204fc0b9114a) (w 0x75402a41098b02 0x19c41b882970e06 0xd6c0e081e310e2 0xa8c1c680870ed2))) (q (q (w 0x1ca445283350faa 0x222c03b8577013e 0x279404e40559092 0x60c408408794c6) (w 0x1e8416e80550686 0x1dc2bb80cf114a 0x26d202ac8491116 0x33c02a87eb0b72)) (q (w 0x222c3d080770aee 0x1aa02ac8490172 0x1a9c1fb807508c2 0x10742a187bd103e) (w 0x1fe407b885113c2 0x2bcc42a406b8a6a 0x33c043881f0a7a 0x222c02a806b0aee)))) (q (q (q (w 0x1563d088490bbe 0x2922035c44709cd 0x188c3ec4075930e 0x18c3804077943a) (w 0x190c3b0823f012e 0x17240fa8033132a 0x2cc0be815502a6 0x28542eb87fd0f9a)) (q (w 0xa4c2ef80f71082 0x50c48640878f6a 0x1f3401185870ab6 0x40c1158843120e) (w 0x21c38f84a500ca 0x2e4420878f090e 0x229419a888b0842 0x5fa043c7b50526))) (q (q (w 0x8fc32188d710ce 0x1f3403285c903ea 0x1f8c3fb86030e3e 0x1e3c3da8293010e) (w 0xcd444585711082 0x9040a14087914a 0x13cc1d88173097e 0x177c1fe84870a32)) (q (w 0x2fc0898144813b 0x59a04fc103038a 0x1c63a18071068a 0x1c4188809f0f99) (w 0x40c04e884307d2 0x22943c7848705ba 0x3c404e4071894a 0x16e454889df1086)))))) (q (q (q (q (q (w 0x1c7c25280710fc6 0x24b405c8087011a 0x210440b878f00aa 0x21e2e6825080e3) (w 0x15dc0f3858f108d 0x177c3c785e90402 0x36c0fe85e8813b 0x2743b0831d0e86)) (q (w 0x177c3fb85d30fc6 0xc5c11582da813b 0x12943da82dd0206 0xec4421409f8e3e) (w 0x7040fd849513ba 0x1d8425f845f01fa 0x16e422a89b51626 0x17b42f480b90aee))) (q (q (w 0x12942ef878f090e 0x1c7c032809f0fc6 0xa4c27c87cd013a 0x161c011409d8f6a) (w 0x152c27a852d147e 0x8bc11582111086 0x71425280650206 0x286c3a1871f0fc6)) (q (w 0x1ed404e80e7142a 0x15403888170f1e 0x8e02a8071051e 0x1c63da82270f99) (w 0x2762ef814d0bd9 0x27e438833505d1 0x1734038809d0bad 0x8c42088ab1086)))) (q (q (q (w 0x2a8401f407180aa 0xcd42b880b314da 0x17242f685e90ffa 0x70c10a821b0bbe) (w 0x286c3e681f50526 0x1fec3da80710fc6 0x22ac42185cd108a 0xa1402a80231082)) (q (w 0x8c54080550046 0x8e02a863700aa 0x175c0a985df0a01 0x16ec123403f8ffa) (w 0x17b451b824280e3 0xb3c074809d8be2 0x44e148831c819f 0x1184180812f01d5))) (q (q (w 0x277408582110b72 0x24a4097c0b912da 0x1c4401982930c86 0x2cc387870d062e) (w 0x158406687fd007e 0x8c2eb85d3090e 0x12fc0ef414380aa 0x16e423d80fd136a)) (q (w 0x12942ef80b91622 0x8c3b780790042 0x1bbc11f402185ba 0x9c04940798526) (w 0x27d4075829d0012 0xff427881cf03aa 0x1fe407b826d0842 0x16ec23085ed0bd2))))) (q (q (q (q (w 0x1e2013c7fd12da 0x840fa80330c86 0x4bc4cd4021826e 0x1f1c0348293094a) (w 0x9c01087730f4e 0x158406687fd0166 0x121c0a18137062e 0x15401185d70ba6)) (q (w 0x1a606787fc8043 0x8602a85d70042 0x277407b81d909e1 0xb7457081970bbe) (w 0xfc0678317004e 0x843c985610ffa 0x15401185d70ba6 0x3dc4c780708043))) (q (q (w 0x135c0c78116804f 0x9c27384f1114a 0x37418885530ffa 0x8c2eb85d30042) (w 0x135c08b402180aa 0x36c0a984eb114a 0xfe44f585d70fee 0xfe02a80230042)) (q (w 0x1c62f089d30391 0x17c42f685090485 0x4cc10289828127 0x542048380819b) (w 0x2944ba85bb0a3e 0x33609980cd08fa 0x134c273842f1219 0xfc2e98071019a)))) (q (q (q (w 0xfe02a80230042 0xfa097c0930ba5 0x841fc812f059e 0x15431b80550bae) (w 0x1fe41f582428043 0x28201fc6b709e2 0x2e40c7835913ea 0x174c01f88ab114a)) (q (w 0x15401180210ffa 0x10dc04c81d88287 0x139c1be801507f6 0xfb4127826504de) (w 0x1a9c23e856b07d6 0x17c42f685bb0bc2 0x39c06b82cf01d2 0x174c01f81530286))) (q (q (w 0x8c01087fd0bae 0x1540108a8100aa 0x8e00f88250043 0xfe010801f105d) (w 0x175a02ac2a30349 0x9c425f803b1206 0xd0c35d873f1022 0xd6c02a87c911a2)) (q (w 0x17a43ae83350ae2 0x20ac3f9810b0bda 0x7c2ef82dd0f0e 0x8c01f83950042) (w 0x204c41387b10a8e 0xe201dc01f0042 0x1f6201cc4a50ba2 0x2b54324875d0c52))))))) (q (q (q (q (q (q (w 0x151c0fa8293047e 0x1c6c03284a5104e 0x8c01d87df0fee 0x7c3d88813007e) (w 0x23a43e440558042 0x1e1c01d87df00aa 0xee01f801f0042 0x24344da8589123d)) (q (w 0x1e1c08684bf02e6 0x156010801f0bbe 0x160452480f902f5 0x135c4d6890d06a6) (w 0xec42ef80550eba 0x39e010801f1052 0x12fc31181091219 0x3f42e68025161a))) (q (q (w 0x160425f84d4804b 0xd2c1fe89d702e6 0x9439f88a50ff2 0x1f7c56a875d01fa) (w 0x20a41d884f301ce 0x177c41385430f0e 0x432012c021003e 0x58c29884bf075a)) (q (w 0x1d7439f8b070452 0x1f7c088810b017e 0x1c6c01285531522 0x7c0108787011a) (w 0x1294046871a804b 0x9600f8021004a 0x8401281db0f91 0x8c01f803b003e)))) (q (q (q (w 0x9600f80211026 0x1d7201dc5410071 0x9a439f831d0202 0x1c6c2eb83131206) (w 0x8c01284870072 0xa4c4098549007e 0x8400f85df0f62 0x164c32040398a32)) (q (w 0x1f6407e86230442 0x1d7425280650382 0x1f7c3fb8ad50e36 0xfc01183b10072) (w 0x7c3d888130a92 0x132434b40398042 0x17a448f8577136a 0x13d407785290b0e))) (q (q (w 0x177c01c88290a96 0x7c0108787007e 0x225a01cc023004a 0x160439f86410cb2) (w 0x2a7448682770646 0x14f402a875d09ae 0x40c3c385190762 0x15644be871b094a)) (q (w 0x29ec3e4893d0fbe 0x20bc40980250072 0xfe010801f0046 0xac405f83230e7d) (w 0xfc41484f50222 0x25f438d84a50f0e 0x1f2449e87df0ab2 0x8c01c882f14f6))))) (q (q (q (q (w 0x8400f8813004a 0xd6c04a88d4804b 0x8e40e284d70eba 0x240c46881030e7e) (w 0x175c14982270f92 0x14ec01185d10bbe 0x8400f87b10432 0x9441780591052)) (q (w 0x8e00f8021104e 0x82c17780ad0b89 0x17a4200826d0b72 0x8442ef88a50ff2) (w 0x1f240fa82930386 0x175c2e6853b09e6 0x16441482811436 0x209c01187df105e))) (q (q (w 0x1ec40128787090e 0x20ba011c021003e 0x8400f80231502 0xa144174023804a) (w 0x8c0128021003e 0xddc1bc848c8043 0x9612185ec8047 0x41a01cc5ff0cfd)) (q (w 0x80443d403f875e 0xfdc02383ee80ab 0x56c0998484808f 0x222c2bc88a502c2) (w 0x4cc204824c80b3 0x56c06880df002a 0x15dc452805902c2 0x193a02cc88b0af2)))) (q (q (q (w 0xfc24740ad852a 0x37e35b892c807f 0x15aa073c5df0411 0x133c24c40ef84e6) (w 0x176c17885f881f3 0x16d42834101899e 0x7d42a3838b0cc6 0x42622e8498820f)) (q (w 0x1412085c213158d 0x62c0b841118a8a 0x17b40d380ab0656 0x1004202844e8287) (w 0x53453180f6829b 0x50c299414d8bc2 0x50e27585e10e4e 0x536417845f0299))) (q (q (w 0x53400f81431079 0x53627581cf09ce 0x10142278a8101ed 0x139c0a685e10802) (w 0x13aa0a6c4eb039e 0x556273844d03b2 0x15ac0adc9eb02e5 0x20f42f685e904da)) (q (w 0x178420084050286 0x84411415f803e 0x12dc195818882c3 0x5842f0845f08fe) (w 0x13ac2f081430bda 0x1f2a0a1c15f029a 0x12620a6c7c9003e 0x1494140415f8776)))))) (q (q (q (q (q (w 0x57e266815e82cb 0x28bc4c6856d0701 0x133422183bb02be 0x11dc2b8892282cf) (w 0x5d645c88670be2 0x297a0bcc4cd1489 0x5400c840906fa 0x5ee22584450d2e)) (q (w 0x50a0bec4cd153d 0x240964143898e 0x60e2e1849882ff 0x6261bf83810931) (w 0x16ec0a783830939 0x17b4216872f035e 0xcd419e801b03a6 0x149c43c418b8d36))) (q (q (w 0x3c44d286b3099e 0x199c33e85a705ca 0x1b2c2a1838b0d3a 0xa8c0fa82c10cbe) (w 0x65e34d8a890b92 0x5f40cb817b09e1 0x241c03186e103ae 0x50c2e985610316)) (q (w 0x1a8434182930d36 0x150c1e9830d062a 0x7c3ef417b8d0e 0xa8c03a418b8fc2) (w 0x21b444b864c80eb 0x21bc312862311ae 0xc920cbc4a5017e 0x1f2a0cec1070b62)))) (q (q (q (w 0x235c07341a18042 0x1a1c49386430f4a 0x14fc14985d30aae 0x1b7435086c30432) (w 0xc4c1868683008a 0x3400b81eb062a 0x1e3a022c5d70026 0x1e5c2e9854b02f6)) (q (w 0xc4c36e80450d2a 0x5c00680130bae 0x2434521849e81cf 0x5ee2e984df0232) (w 0x94c0bd83690141 0x175c186804504ae 0x1e9407385190026 0x1e2c01087a4808b))) (q (q (w 0x1c343d0804501cf 0x5ee267890c808b 0x1df419e80c90d15 0x137424f41a58f36) (w 0x70e2678a2c8367 0x6720e8c42b079d 0x25743b9419d818a 0x7a405980c50116)) (q (w 0x197a045c13703ca 0x2820edc65904ba 0x6720efc25306a6 0x5ec3d2419d894e) (w 0x1e3c2e985511486 0x6b40ae41e38026 0x133c4d282f11022 0x27ac12b85d7150e))))) (q (q (q (q (w 0x39c3c781e30f4a 0x107c20b809a81cf 0x7cc558409b874e 0xd340c7842c82bb) (w 0x24c03883f9019a 0x24e18385d30ac2 0x1a41fc82cf025d 0x13c40c7809c80d3)) (q (w 0x2763fe802701d6 0x2741478093062d 0x5c12783d300d2 0x11409b8257001a) (w 0x1e3c3d285d701ce 0x17c4077802480d3 0xd340c780de804b 0x2a043fe8025059e))) (q (q (w 0x95c12780690f06 0x963c787a50bae 0x22c07382c70d85 0x1e1c2e587a5008a) (w 0x3400986dd004a 0x3400b8687002e 0xd3445240698026 0x12f43a884d10346)) (q (w 0x1a8434a85cf094e 0x1a43b7830b0aba 0x1b0c0228257049e 0x1a7c2e985d701ce) (w 0x1e3c0128787003e 0x3400986dd0f4a 0x235c0d24069802e 0x52c10a821b0c4a)))) (q (q (q (w 0x39c36181c51336 0x129c36e85cb0116 0x156434180650526 0x1a5401287870ba6) (w 0x343d280691502 0x24e02280170026 0x102204ec8a50f49 0x10b427885150832)) (q (w 0x79400681d50136 0x235c39d409b83d6 0x10431281ef042a 0x31c13f810f1336) (w 0xcd404d86e1038e 0xa4c0498731013a 0x1a0c14e807b094e 0x1a454085590d2a))) (q (q (w 0x94c12786dd0b96 0x1b0c09b879b0efa 0x50c022808b01ce 0x7c34f85d30a6a) (w 0x5c00680250f0e 0x1063d2878f0026 0x772034c7a511ce 0x1d4407885b309a2)) (q (w 0x23dc52082e105c6 0xcd41b8867110e2 0x6c07681c505b2 0x77c10c829300d2) (w 0xc4435086830b9e 0x174c29a80411436 0x943c3801f0d3e 0x39c36187a50bae)))))))) (q (q (q (q (q (w 0x7a400b8045026e 0x1e3c0f28013001a 0x3400b8013101a 0x4e0e38a78801b) (w 0x341c0837f01f1 0x101c1ff8403108e 0x15c02d4017801a 0x8ec15382a50512)) (q (w 0x6e0fa811b124e 0x1a6a012c06514e1 0x100c00b883b0042 0x5e006840707fe) (w 0x114c2d7895b0649 0x133455640418942 0x1a62638aac80b7 0x5a03dc02110c1))) (q (q (w 0x255400c808b801e 0x10b427884c9088e 0x19c04b409389d6 0x26e4af823e812f) (w 0x83a018c0350061 0x2762e882190762 0x3362198435093d 0x14ca06fc40d072d)) (q (w 0x36c24240e7898e 0x3be1ad888881b7 0x17d417885271349 0x17ea097c4cf0bf2) (w 0x1acc07c8a4305e2 0x22ac09785bb0352 0x1f5a097c5d7099e 0x3341e841a38bbe)))) (q (q (q (w 0x17e42fa836305e2 0x133c2eb812f0346 0x63407541a38ba6 0x12142308153005a) (w 0x3a016c42308fa 0x25f20c6c9130776 0x1640a641a58ab2 0x15dc44c40598fae)) (q (w 0x5ea0eec7d715be 0x18c52c41df819a 0x5f41ad86f505c2 0x3c408c81510eaa) (w 0x1640a181dd03be 0x1f1c3eb82930bae 0x1e9c10c85350aae 0x1f443fb87c1034a))) (q (q (w 0x55a02cc5d313d6 0x106444c40d981b2 0x1f5c3fe814c82af 0x1640ab84f102a6) (w 0x133c2698adf0bae 0x54424d41578992 0x53407b85d70b76 0x55c27384eb00b2)) (q (w 0xf6c25940598fae 0x175c02c81570fae 0xc5c0d187cc80b3 0x55c02c87cc82af) (w 0x55e2eb85d30ab2 0x2a4c0b481ff0405 0x6963eb85d7061a 0x177c18b8285040d))))) (w 0x55c22e87d70bae 0x1a5834a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,1139510222064353317),(2,122060220833927),(3,999917328669024391),(6,163),(7,119860593524869),(9,10330573020586223763473),(10,119860593524871),(11,9798992004),(12,119860593524883),(13,419277059632633168917235535453195574910996),(14,402911936814960925253344788205450859552786),(15,16979255381),(16,2072663),(17,12618104422856315822147),(18,693273021504119760228584726550),(19,1139536064346202312),(20,68915560935102388437680265),(21,9187518997333227937940),(22,584372081517362849107280298145),(23,76472970819332340091953300),(24,14295539845),(25,126039851215756278637076500),(28,1463706163987136516),(29,3800421132487614603289),(30,6235476935654840655957),(31,3969998171224661886349172890817037147043971076),(32,250090185208498719256916205588),(34,1335320),(35,1044949476249731207),(36,569520426900938313425690534038),(37,126034501659974902867107860),(39,60150848751903525773131908),(42,1139534414944157855),(44,1121520014354227252),(45,1013428127752904839),(52,1013430327111729287),(53,123709957972169),(54,7674552683927042113669),(56,1139538814199095509),(58,287228385538451353318900047892),(59,232759326963695735763888185352),(60,89467890033738357926076452),(61,2031703),(62,1008889885388103765),(63,402913930697514470074300352252784219930628),(64,7859159740101682143365),(67,257522661258232982507327135769),(68,1008916273667170389),(69,981897982155833478),(70,16711491737),(73,15101141152),(74,1400758576494280736),(75,62871558931741709610090631),(77,2109588490735310581555671108599816),(78,2109625641027444606210823382442006),(79,1400723392122191904),(80,139103657509038),(82,14295474323),(83,6641530511650326749316),(84,981902380739747989),(86,10920940888539705581585),(87,118211795853513),(88,959367336615452819),(92,2072749),(93,3813588059175507233231130902045238543733800964),(99,31435318265738588806348817),(102,131406069620886),(103,76472970765299591065018517),(106,8194856082979735404881305390972934),(108,5903665252851260653701),(109,117111142981785),(110,16711606441),(111,11953940565911451246596),(115,123709756727446),(119,1396163716932083743),(121,8052809885671217246535492279984153),(122,11437512784544503373843),(123,139104999997649),(124,123709488251078),(128,75567051249421853813825687),(131,250093509865237177021342490644),(132,122060220833990),(133,2150098843603716459575852614696964),(134,28413003779752412666306591),(135,257518126310462717474587705361),(136,107598678076771386821779492),(137,26296165957179614920155153),(139,76473044444179598905950364),(141,11363649242107862130708),(143,1135007722082852996),(146,75264229494182245739954328),(151,9187528014429228294327),(152,963870386419859607),(153,1031444175731146949),(154,139102516748436),(161,139103322202327),(166,1139528367697461300),(170,8302034742798097547416),(171,1121522215726514228),(172,13134545706772720951337),(173,1126036811410030798),(174,2150190453584401461496005454520357),(175,1013428127752904905),(176,139102583947348),(177,139103724880047),(178,128108407316679),(179,70125999540869394259697826),(180,118211795460249),(182,15101255840),(183,11275468849),(185,137454390329550),(186,69291141195418981205177688557993099284),(188,1013428127551529120),(189,139104194666711),(190,1013428127551193233),(191,6715326495144419672197),(192,8458527440166083633178228056989732),(193,122060220711091),(194,107598678058756990325891140),(195,1013430327111630998),(196,8191322731717166416004),(197,1139528367697477686),(198,8043748802220925706402),(201,626465669999464003016945041462),(202,51181281901434470820412052617719840809),(203,31133049917337438513209366),(204,1022575346901097381969671741463),(205,32040039520039329344274460),(206,102762421292392473237463065),(207,11363649245956488470569),(208,139102583685172),(209,9187491976833297449012),(210,75263565330334097438310452),(212,138003609215111),(213,14899699867),(215,1139534414541717664),(216,68010268423848631332905102),(217,118211393142934),(218,8191210140077751648279),(220,1387155418165714973),(221,3984960646211910934569),(225,1139537164663185614),(228,14698586308),(232,1035942826683719814),(237,11400551763843150684201),(240,10330573045875393896468),(252,1387164214124453908),(255,105015575683230),(257,1139515721166192796),(259,9335178526562497216712),(262,1026915284316102788),(270,5050874649201033389165185950097428),(271,32039670540121858879045636),(272,2109588500407897883215809248149512),(273,8707800064226497896593),(274,10367601624420723245078),(281,70126220951324128565051463),(282,8458052038247732569181269674049613),(284,76472748908920312988770326),(290,1607818055877165076),(291,1026937827123364040),(300,102266259734690),(307,828761849185280148),(313,139101979844796),(319,10330573038178409807889),(320,15436906723),(322,16711753897),(325,10920940921525658525704),(333,837766848812695697),(341,1022575349041176426090307444755),(350,103367511418528140332621849),(351,1387141674136010772),(367,8376937259345317282531799124598823),(368,1396149973036613654),(377,107598382910851808959569961),(398,3209981195945246973981),(402,102762421305909871135760404),(408,1013428127148531847),(411,11437445230550093045801),(419,9334903782793958301858),(423,138551150149788),(426,1819512527802261548),(428,860291444757594268),(439,1387137824704438292),(445,122060489285767),(446,887298196832829572),(447,896305396087570564),(451,126039851215756279643807785),(455,1130507972356915350),(457,14315051745353585434628),(458,1121522766354907304),(467,954875284611965060),(468,1026932878649892996),(469,1026937276964839556),(475,107598235323386772274356229),(480,1035946125218201747),(484,1121496369619075126),(487,1035941177416278150),(488,131407076245678),(494,69521425950599287018160262),(500,136904701313193),(509,123708951306399),(516,119860593524899),(520,126034354072504369630814285),(534,15101190304),(543,16711999657),(555,227807566732794247322431291400),(557,12618036865012607426579),(569,12544200349672429617172),(573,16980590653),(576,1031442526463664276),(598,126034243319974085320417305),(600,14698602646),(601,139104932765844),(606,35666558688424741988196377),(635,125908377215124),(640,1139548159980871840),(643,2109620692289638961272484285153300),(645,103366404595866019574505497),(648,17281749012675380203244990994883747848),(649,2109588500407897874208609993408520),(655,139105000005837),(657,292187098531873319065309487142),(665,122060489285782),(668,139100369043618),(694,1044949476249747589),(703,9298203974172413624516),(709,118210990170247),(711,16980238526),(712,123708548317329),(722,1396237938530377750),(732,105015642783906),(748,99135643833552435346219033),(757,1139548160047677613),(771,812119194395110487953636663321),(772,1823994134176776196),(778,3547445),(780,15101255888),(783,1751958533056086060),(788,3514649),(789,3547417),(798,824256599015211047),(803,3481897),(805,3547433),(806,103366958002694580072947734),(810,14430150804),(818,2548009),(829,3547457),(830,881448370657337264749968695332),(839,3481929),(840,3514697),(844,14610298737421724516418),(845,138548264091780),(846,126034354072493372836585513),(851,117112082899145),(857,123709488251030),(861,1139514621721690274),(862,999894786331918495),(864,7859258840735571787910),(868,3514711),(869,3481957),(873,3481959),(876,123155101302916),(881,3726512548007385571366),(885,13208364209366676987945),(887,900803498021822473),(888,959377232421355654),(893,138548934582325),(907,8412679160296561352741),(956,15100797081),(959,89767022237457257977364516),(970,122060220211335),(972,564564738657337360201624461447),(1004,10330573045875393896456),(1016,123710025072775),(1019,16711606425),(1022,139103523479700),(1024,6789226075725002719382),(1046,8523395679379461947524),(1053,981902380337037398),(1059,123159933731020),(1062,139104999948450),(1074,103367511432038939215175702),(1075,3416421),(1077,118211594543302),(1078,3383639),(1079,10330573013989154013204),(1080,3383607),(1082,2393542236369772647757286555721750),(1084,15973728467),(1086,65892360838755939798630540),(1087,2810137),(1089,1139532764334702750),(1090,12617996333166656643094),(1093,2072812),(1094,123709018054809),(1095,118211594150041),(1097,1013428127551529110),(1098,968391031363379333),(1106,2072764),(1109,16711999689),(1111,15033221192),(1112,123157650931752),(1114,11363649245956354228265),(1115,7221379649562506678158902086107156),(1116,3416405),(1118,1391646373744869408),(1119,18740564052032768300023828),(1123,16980476092),(1126,123709018071185),(1127,900819991636017215),(1129,1441256888145936416),(1131,3416373),(1138,130307430326444),(1139,16980025501),(1140,76473745596095335159365794),(1141,217903139613466041255649902612),(1143,88521223381022),(1146,123709957595289),(1149,287228688692356057799315398681),(1152,123157718704168),(1154,1121498015665127448),(1155,257522055762161382530610438152),(1156,9335178531511306199250),(1158,16980492510),(1160,1121496924677243028),(1162,1135007172259405847),(1163,35667112162808395737767977),(1164,107598678076772488547999780),(1168,123709756686490),(1178,138000387637410),(1180,102762421323925919114084425),(1183,8412616117598292582454),(1186,57728421734604559184298004),(1188,1333121018595975206),(1192,11363577184513824161817),(1194,1013429776953188487),(1202,15975263202941212065817),(1205,84628054247701536751951879),(1206,139103523479762),(1212,1135024768070254681),(1213,138548129177641),(1215,11437512780696078565407),(1216,122060220833942),(1220,1135023660303310873),(1221,1333105624627855368),(1222,122060220588179),(1224,2353026940507877404979661744947236),(1225,118211795779732),(1229,217899511581506994918392012820),(1230,89464347903039054343880729),(1231,10920801280799883444249),(1233,6715317487940734992405),(1234,123709488152726),(1235,1121523316177813670),(1236,123709756727494),(1238,137454054523039),(1240,136904567234744),(1242,16980361406),(1247,136904701452472),(1258,56828716058713851290015781383639285782),(1260,1135032463845400645),(1265,139102650876063),(1269,16711999717),(1270,118211594543305),(1272,103367511432038389324652566),(1273,941364485729869968),(1274,103915929854108),(1275,126456051982423),(1278,13245293703768039637030),(1282,89464348029139843910148101),(1284,2109588490735310581555671108583432),(1285,981897982156128310),(1288,968389382095954055),(1290,16711590041),(1291,15100797085),(1292,1387155418031472669),(1293,16711606453),(1295,138553096519884),(1296,1135030815786934473),(1297,11474018942780788867080),(1298,2109588490735310590562870363340808),(1302,139103657771214),(1304,14698602694),(1305,117111478493317),(1307,1067478469435760772),(1308,959381083329708165),(1309,16040902799),(1312,1396146123605008409),(1313,1076488417469587590),(1315,1013423729102028959),(1318,9224421497627167219846),(1320,89464348029142593159110664),(1321,68915560935102388437680260),(1323,118211795796118),(1325,136904701681848),(1327,14430150852),(1330,99135754527523827859267601),(1333,968391031162069127),(1334,13134604257418516668452),(1335,93695551328666361425813529),(1337,232759024658503399257558917151),(1343,14295908485),(1344,16711983305),(1346,9187528000683587739782),(1347,139103322169534),(1349,117111478526085),(1353,118211795476633),(1354,8486502191235465855176),(1356,139101040205986),(1358,139103321841823),(1360,2924853),(1362,139103120777415),(1364,93696104730988573517668377),(1365,7342691439533838475398),(1366,122060220809351),(1367,14430150789),(1368,2150190453584401461496005454520324),(1370,137454054465695),(1371,89464347903039054343864345),(1380,11363649242107258052628),(1385,1035947774888738918),(1391,981897982156111924),(1399,1008905282778734613),(1400,9335178532611018973346),(1404,101167217795220),(1409,1139511873076895906),(1411,139099899183261),(1419,1139548156826337442),(1431,1008892088639201301)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752871 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc42e281650939 0x174c2ef81a505da 0x55c22e87d70bae 0x2b7c057820682cb) (w 0x5944da858f09b2 0x1f5c2ef845d02ae 0x13ba0abc7d70342 0x3340ff8165835a)) (q (w 0x2c1c5168203085e 0x68c18b82830aa6 0x133c2eb817b0ba6 0x55c0a6877300b2) (w 0x1f3202cc7cd0fae 0x55c0a68059150e 0x4840c440598fae 0x3aa090c82d024e))) (q (q (w 0x29c23f40eb8012 0x12640e884ee824f 0x144a0a6c4cd00b6 0x3e20abc441037e) (w 0x6262dd81a91486 0x2812094c1291301 0x8920d0c1f70efe 0x16d44b580ff042e)) (q (w 0x16ec2fc40ff8b52 0x28c41bd83ce8347 0x10ac43c886a834b 0x113446641bf885e) (w 0x7761e5849c83a3 0x144c080a306fd 0x4407540058212 0x11f455584b681d7)))) (q (q (q (w 0x78e2f2817283bf 0x19520f2c5df1099 0x1622e8a7f000a 0x139c27581d513e5) (w 0xc5439541e78be6 0x119409641e98f7e 0x7ae2678499134a 0x287a04bc449012d)) (q (w 0x7f652381fb8996 0x8061ae83570c3d 0x20fa101c1d50b21 0x132c0d84205863a) (w 0x1ec41e416b82d6 0x81e26781e48363 0x5ec54385df15e1 0xab413388008413))) (q (q (w 0x34c07180168417 0x1c6c00f871c81a7 0x1ec400f87b281c7 0x1bbc149823c841f) (w 0x20bc00f883c8427 0x4be09785d2842f 0x4a2112c3cf0939 0x118c034412989a2)) (q (w 0x6fe26e81be80d3 0x92113c5c70cf9 0x171c11a4025894e 0x8ae25188fa8453) (w 0x43a105caf90415 0x173c48b410f8522 0x8be2528510845b 0x55a04ec5410139))))) (q (q (q (q (w 0x45c1a7415780c2 0x8e011803e822f 0xfe39580c50fad 0x13a211ac4c9143d) (w 0x342dc41fd83fa 0x20d400f88268477 0xc8418f82e48483 0x21604280968487)) (q (w 0xfa204bca150f8d 0xaf434c42498622 0x3ce31486c901e6 0x2292125c021106d) (w 0x92c0b6824d831e 0x64405583c0849f 0x64626884e510fa 0x16ec0c881a907b9))) (q (q (w 0x106420d84470bd2 0x92a0c8c3fd0286 0x6fc56942518c32 0x92c0a182510322) (w 0x111c1e74191849e 0xff427381a90932 0x37c1ef424b8b76 0x285402c40df87c2)) (q (w 0x1d3422e8204849f 0x105c4bd80db08fa 0x10b411a40db8896 0x44c41f420589d6) (w 0x13943a689810e0a 0x8140e9815103ae 0x1fdc3f6876b01b6 0xc4c3eb813703d2)))) (q (q (q (w 0x157418b40db8bae 0x4dc16e85d30bae 0x264c41841138572 0x2c05184ad0752) (w 0x6b4172812d0cce 0x17ec1fe814d06a6 0x2ab40788a43150a 0xa8c16e86b30932)) (q (w 0x15644298137099e 0x174c2a988570b9e 0x6dc0a2414d9042 0x129c27780f10c4a) (w 0x10bc06680c5095a 0x117443c81731062 0x1564429814d0b76 0x174c2eb83170aa6))) (q (q (w 0x133c15c882105ba 0x6dc43a414d826e 0x3342e784ef01e2 0x154c1e88857085e) (w 0xd4c1418317094e 0x17e42e985d71062 0xb742dd845d10f2 0x81609b84cf0572)) (q (w 0x6dc2e7835310e9 0x10cc27788570bf6 0x8d6267842b078e 0x31c38281d509d5) (w 0xf3c4f588530a86 0x1bec06284a7046a 0x1acc0788aad029a 0x20841028499075a)))))) (q (q (q (q (q (w 0x1441840c7899e 0x31e26787a5018e 0x175c0a880db09dd 0x53626789811526) (w 0x235c339829706e1 0x1c1437d835b1432 0x7340eb874d0ed6 0x20c40b681b703a6)) (q (w 0x536151872b029a 0x402063c113018d 0x9640f381ff07ce 0x6ac055828302e2) (w 0x24842fa85f9034e 0x14cc4d484630bca 0x139c0df87a5143e 0x149c2e940ab899e))) (q (q (w 0x44e2fa810182e6 0x14d407889d902ad 0x92c2e986b313d6 0x129c22587050b76) (w 0x20843d280051062 0x55e26784e7088e 0x127c2a180f10a25 0x56c089885313b2)) (q (w 0x1dac253806102ae 0x6dc0e981cb0e56 0x10ec3d280051062 0x1c142238821037e) (w 0x133c27380ab0896 0xc4410682d901da 0x31c004832700b2 0x1fb409681ff06d2)))) (q (q (q (w 0x1cac14181ad05e2 0x21e40a885f902b6 0x60c2eb85bb08ca 0x133c084849f01f2) (w 0x17d41fe8100818f 0x3b61fe80c7099e 0x93c0a687f70fd9 0x288427340f98e56)) (q (w 0x1daa080c4cf0802 0x290c2fd81ad02ae 0x6a42e986b30202 0xff406380ed0b76) (w 0x13aa063c0f9099e 0x13aa055c4cf0156 0x2ae26780ab018e 0x1f640ea80610e09))) (q (q (w 0x19ac25f862909d6 0x1dac1ad8aa9021a 0xec40cb874d142e 0x20842a984a510ae) (w 0xc443eb82850ba6 0x20fc2e881e90206 0x175c18587ed0156 0x129403b40618f7e)) (q (w 0xc7203bc35b00ca 0x31e3a681d712f6 0x20c406d888d09e2 0x1dc395824f14e6) (w 0x18426b876b06b6 0x151c5284077897e 0x3e603b84ea81db 0x171c49c822b0335))))) (q (q (q (q (w 0x203c42e885313b2 0x40622984a507a6 0x4044d382111315 0x27c428583ad075e) (w 0x19408185d108a6 0x22e401d8857094a 0x191c311886d0c4a 0x114416f410d8c4e)) (q (w 0x11f41b884fd09f6 0xa4c28980790426 0x214c21d844b082e 0x174c4f584e70a6a) (w 0x17442d2810d1062 0x215c205807707a6 0x191c31188710076 0x52431486790c4e))) (q (q (w 0x40c25280f9036e 0x436030872b00ca 0x71c276844b0e09 0x13ec1554113836e) (w 0x42c011848b09fa 0x88428980790426 0x112c149828b140a 0x139c29a88530876)) (q (w 0x90c2d285d313d6 0x219c438886d0c8e 0x52431286230c4e 0x129442b810d0226) (w 0x1cac081803b00ca 0x1744030880f10ba 0x8e50a807707a6 0xe9c11780090465)))) (q (q (q (w 0x215a03cc57f070a 0x219c113410d93d6 0x42c14581f10c86 0xb9417085b30552) (w 0x104408041138a8e 0x8bc2ec8865075e 0x114c2e8810300ca 0xe2c2a384f90942)) (q (w 0x19a434786671172 0x1bea080c66b0d92 0x93c275869d03a6 0x1dc33381010e56) (w 0x4061c580610a8e 0x3bc0a6c7790ed5 0x24d20a8c101049e 0x17e42fd825b0b0e))) (q (q (w 0xecc304835306aa 0x30c05b88570226 0xec0328041045e 0x4040a8872b0206) (w 0x203c42e85470716 0x1dc2e880610f4a 0x152403c404188a6 0x152c52d83170046)) (q (w 0xec032885709ea 0xb740308237026e 0x214c229846907a6 0x23d448a40798082) (w 0x27ac1518857013a 0x214c03c872b049e 0xb7403084a10082 0x36c278404180ee))))))) (q (q (q (q (q (q (w 0x74c06340798ef2 0x1de43f6876b00f2 0x20fc12780610fee 0x32c03f40798156) (w 0x214c08d88b5017a 0x208446b86471502 0x3bc02086670cd2 0xc343f685d10546)) (q (w 0x184407885d0bae 0x20c4055883f049e 0x36203cc14d00f2 0x117c510407380e6) (w 0x42a015c02b08fe 0xa4c2a28a050516 0x2ac07c883e80ff 0x2740498820813b))) (q (q (w 0xb94154807e813b 0x161450f407f81ea 0xd4c2fc85fb0bca 0x191c429899f00fe) (w 0x188c31389eb10e2 0x8c0a488570526 0x40c03b84a50076 0x175c41f83170ba2)) (q (w 0x203c42e80650156 0x1e43958061046e 0x8e04e81b705ba 0x26b403585e5143d) (w 0xd6c3b584d707f6 0xe6450f403b86a6 0x139c1f884d30992 0x17c1d68705089a)))) (q (q (q (w 0x1b4c11e852100a6 0xec17086690c8e 0x214c42b84f30432 0x174c54088ab0a6a) (w 0x8c41080610526 0x1e439581030ba2 0xee055883e8047 0x8a407940238046)) (q (w 0xd6c53786670cd6 0x21c1da84530382 0x71c512406b8946 0x1dac0e8870500be) (w 0x40c251821900d6 0x14d442b89f710a6 0x174c4558a81107e 0x1cac407885d0156))) (q (q (w 0x8c41882dd00f2 0xb82035c0610526 0xea03bc99f0cca 0x20c403588210082) (w 0x21fc01240238046 0x122012c4530c9a 0x2592020cab50b7a 0x67408386ad0b66)) (q (w 0x12625380c503ea 0x190c45c8867116d 0x1ae2538547156e 0x12403fca1b00b1) (w 0x18441080230fda 0x21e42980790e56 0x2760118a1b0fd9 0xe14179859507c5))))) (q (q (q (q (w 0x19244338691090a 0x2743eb80ed0c86 0x1e439580650526 0x208403088530a8e) (w 0x21e05980871062 0x10b43b5844b03f5 0x70438284f109d6 0x7d4504810f036e)) (q (w 0x1cac0328a1b0fae 0x184429854700f2 0x21c01187ed1042 0xea043c0610526) (w 0x1cac4108087094a 0x8444cd408780f2 0x1d341c780bf038a 0x47c50b8ab506ca))) (q (q (w 0x18401187ed0526 0x2084252809d0fae 0x6d205bc0790e56 0x215c0cb81771476) (w 0x1d342f285e70bf6 0x2ad426b836513d6 0x208403c872b142e 0x2c01187ed010e)) (q (w 0x2de04e87d7016e 0x116c10d803901bd 0x26744f588570762 0x7cc43686470d1e) (w 0x1f6404d86230c4e 0x2dc3b580fd0382 0x1cac032880f094a 0x20842a484f900f2)))) (q (q (q (w 0x11a403080870526 0xe601d809d0fae 0xfc01dc3070415 0x27ac020409d8166) (w 0x1fb40438061046e 0x7bc0ae40418046 0x1f5c42b88d71432 0x52c50d89eb0c4a)) (q (w 0x1d340e28a091336 0x1524032880f10ba 0x215a05bc4a70526 0x188c43689eb0c9a) (w 0x1043b580fd0fb2 0x184032809d016e 0x129c01187ed010e 0x114c03c872b1042))) (q (q (w 0xe441880ab107e 0x1f5c012810c8083 0x20fc02080f11436 0xe441884a70156) (w 0x208403c872b00c2 0x9601187ed010e 0x141a01cc4a303c1 0xdba020c8eb0b66)) (q (w 0x8fc504864311ae 0x1041c283f700a6 0x15140fa84530946 0x88c0fe40878526) (w 0x1041c2804b0ae2 0x1134030854503ea 0x4e44ea409d804a 0x190c358823f00a6)))))) (q (q (q (q (q (w 0x7043a6876b013a 0x1041c281b7038a 0x215c2e6829308a6 0x1c1422680870aa2) (w 0x128c0fa8545021e 0x9403080790e56 0xe40e8876a80a7 0x9403c872b0c4a)) (q (w 0x2ac42c185228073 0xe446b81f901aa 0xe4442e82a70c12 0x215c2e684530082) (w 0x1c1422680870aa2 0x15c012880f021e 0x151414980531412 0x1e439584a303ea))) (q (q (w 0x235c01c404180c2 0x43c382804112a2 0x7d403c872b0946 0xe641f80610a8a) (w 0x1060fe80850d35 0x1d340db80b11516 0x78443781450ed6 0x8c3f680790e56)) (q (w 0x2ea029c025089a 0xa9c4428ab100ae 0x281411f85ab0b6a 0x191c08d81f90036) (w 0x188c31388d710da 0x203c42e80530c4a 0x43c382829307a6 0x7d403c872b0a8a)))) (q (q (q (w 0x10200dc061004a 0x1d3419a80b10102 0x1840fa8ac9057e 0x9422680230fda) (w 0x18f44a44041839e 0x1dac020865f0c8e 0x1c1400d80f101fa 0x151403c872b021e)) (q (w 0x18401187ed03ea 0x1060e880248037 0x15d42b982010725 0x17240fa815914da) (w 0x14c5508ac880a7 0x215c3a686fb117e 0x1043b588ab0406 0x281411f8705027e))) (q (q (w 0x1cac42e8643015a 0x7d42a283d300f2 0x10603080250526 0x24c273802d0fe1) (w 0x72434d8a210bae 0x140c1c28a8b014a 0x2b242b885b30e9a 0x235c433804b0236)) (q (w 0xae441f801b0082 0x172403081f50a8a 0x6e01280391062 0x1bec0e08053117d) (w 0x22ac101876b10ae 0x2b45028705156a 0xb1432f86470d96 0xa4c00d82a10b7a))))) (q (q (q (q (w 0x15140fa85c90072 0x1e4395806110ba 0x941e980230fda 0x6c54088528037) (w 0x8c3f6807f004a 0xd41f8401b8156 0xc1c15689110052 0x20c2014c56d0aae)) (q (w 0x9403c803f1472 0x18411b80290036 0x2cc01280230fda 0x262404d40298036) (w 0x1cac03081ed0062 0x2a2c3a6402d80f2 0x1f5c01f80bf1062 0x6c01280790e56))) (q (q (w 0x24440e3802c8063 0x1c144bd805f0062 0x1e43958029089a 0x2cc01280230fda) (w 0x20fc030853f0036 0x26c452940298156 0x1c12016c307055a 0x1b3432580ad0406)) (q (w 0x214c1c281f502b2 0x20c43a684f7090a 0xb43eb803f017e 0x1cac11b80f10052) (w 0x9401187ed00f2 0x18429f801b0166 0x65409d88d28053 0x192c30a823f003a)))) (q (q (q (w 0x7d40ac86cd0cf6 0x12141498853070a 0xfc05a883109ee 0x1cac407885d0fae) (w 0x9401187ed00f2 0x18429f801b0166 0x1fb4014803b003b 0xa600d80b30046)) (q (w 0x20c2016c307137d 0x1e4016803f0056 0x2cc01280230fda 0x29434d40258036) (w 0x2fc418804d0e9a 0x1f5c01f8031003a 0xa400d80790e56 0x1fb450d802510ae))) (q (q (w 0x212c430801b8046 0x8e30480d4803b 0x17d2012c01b1095 0xefc1fa4029819a) (w 0x10941db821e8057 0x176430385b101fe 0x22e4433868f064a 0x115c31286270976)) (q (w 0xe2c2a381c50296 0x6bc41d402d80ca 0x34c047816b085a 0x1d043af8349005e) (w 0x7140e080f10dfe 0x52c0a38013036e 0x20cc03284a7046e 0x18ac27c80490f96)))))))) (q (q (q (q (q (q (q (w 0xbc3a04013907e 0x20fc00980b30182 0x1243e58833046e 0xbc419401389f2) (w 0x31406087cb0e82 0xc627c82370166 0x7dc212840f043d 0x1764303832508e6)) (q (w 0xa4c34986ad00d6 0xbc06980370026 0x8dc41c80490f96 0xc4253838b09f2) (w 0x286c41e4013907e 0x4c3a0802d0fc2 0x20e441f80311066 0x4e02487cb094e))) (q (q (w 0x78a018c0590fa9 0x10240c64035880a 0x1324269883a806f 0x4e00988228073) (w 0xee034805b0029 0x5a01fc45d048d 0x34400b404183ba 0x12e22e847f155e)) (q (w 0x1360958123002d 0x9ca029c0211065 0x12cc01f8a5f059e 0x22ac01083170fc2) (w 0x1fb409b89eb087e 0x15e01087ec807f 0x12e22e81dd0095 0x1f84025814f0ca9)))) (q (q (q (w 0xfe01f871300ae 0x5f4505844b09e1 0xe1c321404b83ae 0x12c37b8063047e) (w 0x24fc3f181f50286 0x151428c85510792 0x1fb4149803f0fbe 0x4dc482843f0f52)) (q (w 0x12e2e989eb0fca 0x2adc05980031345 0x1a4c315864b04fe 0x129c2a28a650fda) (w 0xa4c38980490062 0x17642d881848007 0x22e4433868f08ee 0x7140a586250c4e))) (q (q (w 0x151401787371346 0xc425380650b8e 0x1ea43f287130092 0x52c0ba862480af) (w 0x5f40c940598b8e 0x2cc1678059036e 0x1942a2814300ae 0xc37b8031094e)) (q (w 0x1f943d487130092 0x24fc3f187e10fda 0x1f7c4f5843f0fba 0x22ac3f0804b007e) (w 0x12e15c83168007 0xc02bc01f0039 0xe2eb803f0fbe 0xfe39f801f0e81))))) (q (q (q (q (w 0x38c41180491029 0x4bc02cc20f106a 0x27ac47480310042 0xc3fb843f001a) (w 0x2ada02dc01b1156 0x205401982930c86 0x1ecc41a871d0e2e 0x14d40598031025e)) (q (w 0x174c25980211436 0x6c3fb88ab00b6 0xce21f800313d6 0x16e0fa88d70301) (w 0x29453f804d0081 0x17e010872a8083 0x92020c45d0081 0x16c32140618042))) (q (q (w 0x22bc0248ab7104a 0x7d438f85450a32 0x22ba02dc0310526 0x1d0c02088250092) (w 0x84419805b067a 0xc1c38f80311096 0x21043da85d7061a 0x146421f80030066)) (q (w 0x8440a400393d6 0x10626f81208067 0x175c4f580cf062d 0xc16e88ab0966) (w 0x16e21f872b0093 0xc5c26781630a71 0x38c21f82dd0bae 0x1cac001804500b6)))) (q (q (q (w 0x1843af405b8e3e 0x92034c4cf09ae 0xc1ad8069136a 0x278c029406b86a6) (w 0xd6c3b08353004a 0x22d2029c06b0006 0x1ae0de833d117a 0xb940cc81050215)) (q (w 0x4442d385ad0aea 0x5a4412838b044e 0x1b2c339883306e2 0x235c010805d10e2) (w 0x1b8c48386590cbe 0x211416e8001116a 0x1d0c0fa85c90a8a 0x11ec14982a300d6))) (q (q (w 0x210401285df0006 0x127c0048a4c8003 0x20cc08c84df0082 0x22bc00087610042) (w 0x942ef85d31156 0xc4c01887b50a32 0x16c02289eb0bae 0x13c2000c43f00a6)) (q (w 0xc7441a4041804e 0x5bc107803f00d6 0x75c0a984b300d2 0x3dc26784f1111a) (w 0xa8c4f585d703ca 0x942ef8003049e 0x421f8053008a 0x184419400180b6)))))) (q (q (q (q (q (w 0x4dc024802480a7 0x12601882490002 0xb202dc0150115 0x239c012402d8182) (w 0x129c422802d0e86 0x42a588410006 0x22ac3da8825102e 0xb601882490092)) (q (w 0xbe0e2802f007d 0x205401fc2070049 0x3401f405d801a 0x4e0098834807f) (w 0x4a02dc01900b5 0x152c000805d007e 0xb402488ab00c2 0xb601f802c8027))) (q (q (w 0x4c016820f0039 0x174c01882490092 0x7942bb80388027 0x175a016c78b1116) (w 0xc16e85d3024a 0x4c15c8001026e 0xf400f89788003 0x157440e853508d2)) (q (w 0x9340204003890e 0x6a009c0250ffa 0xd4c46784d7136a 0x1cf405f833d00ea) (w 0xc4401885c90026 0x204c04685d70e32 0x1f742ac88190006 0xe2e9855d01ba)))) (q (q (q (w 0x133c2fc81890bf5 0x6fc0b280cc8027 0xe626781c302f6 0x205400980010036) (w 0xf62e9855d0006 0x4c01e88830049 0x3740018815099e 0xc2001c5d30aba)) (q (w 0x255401540138622 0x77c23f402b80b6 0x132401a403d8bc2 0x4cc52f40358002) (w 0x1374552886a8093 0x1a6267800480bb 0x7aa035c76f040d 0x1efa03ac1d90f32))) (q (q (w 0x843df406b80d6 0x1ae3da806b0f66 0x1e620284d90349 0xc2040c3130061) (w 0x3840184085860e 0x22e16c8030810f 0xc2047c0d70061 0x3a4018409b859e)) (q (w 0x2961568030813b 0xc2055c2cd0061 0x1aec01840ad8692 0x2de1a380308163) (w 0xc205dc8950061 0xae44fa40bd8d82 0x30615c8aee817f 0xd62061c2b9022d))))) (q (q (q (q (w 0x2c0c01840c78572 0x33658b80308197 0x49a053c2b9014d 0xae407540cf8572) (w 0xbe017803081a7 0xc641780011051 0x1c4a06ac4b30e55 0x224c07882f10472)) (q (w 0x38c54384cf0386 0x1c8406a801b0bae 0xc54087230e1e 0x3561e987290002) (w 0x5e42198b0700e9 0x5ec14183fd0886 0x1d654381c30072 0x224a06bc00d0316))) (q (q (w 0x36654381c305e2 0x704149847b117d 0x7d400f80c50ebe 0xc10785df02c2) (w 0x84062882281b7 0x24643668615057e 0x2fc0c8888b0ae2 0xd4c05088a5066a)) (q (w 0x9042e481f501b6 0x1fc55a80d9041e 0xf4c0018a810002 0x1d7a062c5df0bae) (w 0x29ba06cc75d003e 0x441b8293012a 0xbc010809586b6 0x364001820f0096)))) (q (q (q (w 0x27f4375402f8966 0x20da06cc5cf0432 0x364018c031003e 0x1604135808b0542) (w 0x2c44868353118e 0x2a7426b89ad0d7a 0x83c120804b005e 0x175c0018001001a)) (q (w 0x1d400d85df0966 0x6c25980c501ae 0x341e980011502 0x30c058401b81aa) (w 0xfc41d58509118e 0x7ac00487950056 0xff401c8143099e 0x2c1c0e184330886))) (q (q (w 0x2a1c0bd8283001a 0xe8414d855e8057 0x1bc04183f10132 0x59c1af85b903b2) (w 0x224c583802b009a 0x28ec22181790866 0xa0c10481c30072 0x3410b8a8702f6)) (q (w 0x6e00d8861026a 0x2632017c45d13d9 0x131c0aa4039899e 0x4a45458a33001e) (w 0x5c057845d02be 0x3e01c845d1422 0x127201cca7f014d 0xec09680e7006e))))))) (q (q (q (q (q (q (w 0x61c00a403782be 0xda00ac3c31126 0x3e057800f08ba 0x28c44980e70031) (w 0x29fc00b4019815e 0x64007833108ba 0xdf408e8014801f 0x28cc068804508fa)) (q (w 0x3c057845d026e 0x1f82007c45d08fe 0x17c441f40158fee 0x76c0cf4019866a) (w 0x540dd85710032 0x20d400088370f66 0x20f4127883d011a 0x54016883e802b))) (q (q (w 0x8441e40159066 0x2ec04780168033 0x21406540378902 0x11602e80488077) (w 0x2a640c780bf0141 0x894005817e8093 0x4c2eb400b8012 0x30a026c0190097)) (q (w 0x139c45284d7031e 0x9e25980270082 0xf4c010883d0002 0x792020c2dd009a) (w 0x1c7425e875f09ae 0xc42e780151046 0x8400682170002 0x1c72018c04d0082)))) (q (q (q (w 0x7c2538041802a 0x4013804a803f 0x208c1e982dd107a 0x7e0108031003e) (w 0x8441e80010729 0x17b200fc01f07a6 0x9e2ef80a1017e 0x162018c78b0075)) (q (w 0x20cc00a871d018a 0x124280404b8062 0x1e2c02584b3114a 0x177c01888330002) (w 0x252018c833005a 0x79426b875f0382 0x1ac00a871d0f16 0x171200ac0310fc2))) (q (q (w 0x5441940318152 0xf4c0018832802b 0xb400f4003802a 0x175c18587e11066) (w 0xe0018815002a 0x5600081150781 0x632016c9090bd1 0xf0c22e80af007a)) (q (w 0x1d840e0871e807b 0x12e05688a48093 0x13626c84dd00b5 0x2a5202cc0210005) (w 0x4050405b8002 0x1d6000817280bb 0x176c041c31500d5 0x2362ac806a8117))))) (q (q (q (q (w 0x1aa04ac55d00d5 0x4c03540998616 0x1ae11b85608027 0xb12050c2370abd) (w 0x212a053c0b5054e 0x13744358433121a 0x2b604185d68153 0x210401285df0a3d)) (q (w 0xcdc33486471292 0x2d600088430432 0x1fdc3f1835b049e 0x1e40548847015a) (w 0x2a644787610002 0x20a05dc7f70fc5 0x42eb85d300d6 0x22a062c8490187))) (q (q (w 0xa403a408b811a 0x1c02014c4df0232 0x5c031843900da 0x6fc003823d0bea) (w 0x19a4423864709ba 0x1d841ad897f016a 0xa4c10c824f0052 0x1fdc3f185cf0116)) (q (w 0x2a42dd80c50a7a 0x210c40b801500f2 0x5a003c8490002 0x212200ac07308ca) (w 0x46400a40299502 0x1d84477888f0b16 0x175c1168080802b 0x2ec000884306b6)))) (q (q (q (w 0x5442480291082 0x5404188b0802b 0x1e424800707a6 0x8a014c0950ba5) (w 0x185411f80a7027a 0x1b3410d82150c96 0x15c40d08a6d1322 0x7d42e480251116)) (q (w 0x1fec540884109e6 0x4421853f108a 0x1c38f82931092 0x8c02580248047) (w 0x6cc42340239092 0x18e258878f031a 0x8e42480230051 0x39423e8509146d))) (q (q (w 0x942e9847f1116 0x205c253882508ba 0x2124003871f0046 0x8e02c8024800f) (w 0x1e424800700a5 0x2122036c5d31091 0x117402240738176 0x21040388059008b)) (q (w 0xa8c10c80250dc6 0x4421833d00e6 0x1c3a1806d1092 0x1b4127884880db) (w 0x1c6000884880db 0x1ce3a180c90439 0x1d8444784df0345 0x21c419b897f06a6)))))) (q (q (q (q (q (w 0x173c10c81b90cb2 0x20cc2eb830d0fc6 0x1c3a180730112 0x1c4421806d104a) (w 0x1b6424824f1092 0x1b442489010bad 0x28c4353884680db 0x2f2017c02f08ba)) (q (w 0x11743c7802f0786 0xf0c0218a56805f 0x137c00580ce8087 0x117452b810910d6) (w 0x34c1e7400b8002 0x12038c3fd08fe 0x1c4423800589ba 0x403c845d0f1e))) (q (q (w 0x48c53f86d880e3 0x1c452b800b0256 0xd6c537407388ba 0x188c53588710fc6) (w 0x27405181410db2 0x137c3b0847f0166 0x117452b810901e2 0x290203ac0011086)) (q (w 0x20610c80fb1446 0x1f8c04280a5009d 0x11fc3b080b30102 0x16c008800909be) (w 0x210c22e878f079e 0x440b806500ea 0x7143c78073000a 0x175a002c71f0e86)))) (q (q (q (w 0x2642eb40098026 0x24038800b0023 0x1b40038849000a 0x18c01c8654800b) (w 0x14017845d015e 0x2122002c06d000e 0x16002800980a6 0x22941ad809f1481)) (q (w 0x79426f800b8ec2 0x212c3a181c50f1e 0x4c3f182930432 0x20cc00385d7010a) (w 0x2124000884300fa 0x1b438f8005104a 0x7d44a2805c805f 0x2a044528841017e))) (q (q (w 0x1d0c19e82931096 0x1d0c0e288170052 0xbc4128b2f0e3e 0x1441284a71092) (w 0x16003806d0e3e 0x792003c0611091 0xbe2678029801a 0x2bc026803d0211)) (q (w 0x340344039801a 0x3426f81e4807b 0x9c2bd80c6809f 0x222c0f288a5009a) (w 0x132013c00d0002 0x342ef81e50a3e 0x11742ef802d009b 0x14e0c88842805b))))) (q (q (q (q (w 0x209202dc08d0ba5 0x94006802d040e 0x7d41228a6c805b 0x1342b883351082) (w 0x14c2e5888b114a 0x12f202ec0c10002 0x443f140618b9e 0x174027876100c2)) (q (w 0x1400080530e3e 0x13400a80c2800b 0xbc0168005015a 0x9c0124005804a) (w 0xa44304005800a 0x14008c849099e 0x5600680b0800b 0x1bc2013c00d016d))) (q (q (w 0x3402a402d801a 0xee006803a805f 0x2122006c00d0199 0x1ac2e9404d807a) (w 0x11603c8044809f 0x162029c0050361 0x14c0128053000a 0xe001883e800b)) (q (w 0xfca029c005049d 0xdc1e185570086 0x11201bc005073a 0x7402680370002) (w 0x664308019006f 0xdc00c8059004a 0xde002807e8033 0x5a001c0570005)))) (q (q (q (w 0x23a021c06700de 0x1404d4045800a 0x156002809c809b 0x5202bc0050155) (w 0x140134015800a 0xee002803a804f 0x25a006c0050019 0x140434059800a)) (q (w 0x4e002801280bb 0x175a002c0050095 0x16440f40138026 0xc10b404b8e32) (w 0x4441e4059803a 0x16e02d801180f6 0x205a030c0530021 0xa4c1ad80771502))) (q (q (w 0x4400088430432 0x18438f80fb00b6 0x137c014884a80b7 0x4401f805b0ec2) (w 0x1faa02dc0110046 0x18e02d87e3007e 0x16c03180230fd5 0x8ec00a85ea80b7)) (q (w 0x177c4248a8706c6 0x16c01b805b10c2 0x6402c882e802b 0xec4184059802a) (w 0xc00c805900b6 0x5a00ac01500b2 0x5e016804500aa 0x6600a801f1029))))))))) (q (q (q (q (w 0x1c6a009c0130021 0x13a00fc82f00a6 0x4c00a802d8002 0x12c01c801c8077) (w 0x11a004c8250012 0x177c05c80f711ca 0x11e00a888b002e 0x743fe805d00bd)) (q (w 0x12c0078041002a 0x212a004c01f0012 0x1c40b88330072 0xf140218050800f) (w 0x76409882310122 0x24c017800d0142 0x5c2ef8047008a 0x7400d896d000a))) (q (q (w 0x4dc00a8013001e 0x62002c00f0046 0x20843ee803d0042 0x1340134005800a) (w 0x4dc00e801b114a 0x160048007000a 0x14410803d0065 0x1e4128005800e)) (q (w 0xa0401585df0061 0xdc02b8831002a 0x1c00d80350bae 0x1441788130002) (w 0x2122002c009026e 0x5400283d3005a 0xf441e40078026 0x1e03d882f000e)))) (q (w 0x1c00283d30075 0x137c024800a800b 0xa4c10c80250052 0x44000871f1086) (w 0xdc00980610fc6 0xc008803f0022 0x50022 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h64 h108 h110 h120 h122 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u56 (R u32 Z3279 32) 56) 64)
  have u60 := (R u64 (R u56 (R u32 Z3282 32) 56) 64)
  have u48 := (R u64 (R u56 (R u32 Z3284 32) 56) 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752871 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4088,(R u1 Z7 1),(R u1 Z7 1)⟩,Z922,(R u101 Z1891 101),Z3318⟩,⟨Z284,(R u85 Z1168 85),(R (R Z2167 u108 108) u122 122),Z3635⟩,⟨Z521,(R Z1393 u123 123),Z2563,(R Z3909 u48 48)⟩,⟨Z681,(R u101 (R u65 Z1703 65) 101),Z2806,Z3993⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4112 u62 62),(R u1 Z42 1),(R u1 Z42 1)⟩,Z957,(R u101 Z1941 101),Z3408⟩,⟨Z429,Z1235,Z2225,Z3686⟩,⟨Z551,(R u21 Z1452 21),Z2618,Z3932⟩,⟨Z747,Z1754,(R u57 Z2917 57),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4133 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,(R u56 Z2030 56),Z3508⟩,⟨Z472,(R Z1310 u28 28),Z2395,Z3752⟩,⟨(R Z586 u28 28),Z1517,Z2657,Z3951⟩,⟨(R u32 Z783 32),Z1799,(R u121 Z2943 121),Z4034⟩⟩,⟨⟨⟨Z159,(R (R Z4165 u60 60) u62 62),Z159,Z159⟩,(R u85 Z1103 85),(R u121 Z2100 121),Z3569⟩,⟨Z501,(R Z1362 u28 28),(R u127 Z2428 127),Z3835⟩,⟨Z618,(R u127 Z1595 127),(R Z2696 u120 120),(R Z3972 u48 48)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1843,(R u121 Z3137 121),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,(R u101 (R Z1904 u69 69) 101),Z3325⟩,⟨Z308,(R u56 Z1189 56),Z2179,Z3651⟩,⟨Z528,Z1428,Z2579,Z3919⟩,⟨Z698,Z1724,(R u127 Z2852 127),Z3997⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R u65 Z64 65),(R u65 Z64 65)⟩,Z969,Z1983,Z3437⟩,⟨(R u65 Z441 65),(R u57 Z1248 57),Z2276,Z3712⟩,⟨Z557,(R u85 Z1478 85),Z2630,(R Z3937 u60 60)⟩,⟨Z753,Z1761,(R u57 Z2921 57),Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4138 u48 48) u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,Z2050,Z3514⟩,⟨Z478,(R Z1314 u28 28),(R u127 Z2411 127),Z3776⟩,⟨(R Z590 u28 28),Z1545,(R u56 Z2666 56),Z3955⟩,⟨Z804,Z1809,(R u57 Z2955 57),Z4039⟩⟩,⟨⟨Z175,(R u85 Z1108 85),Z2117,Z3577⟩,⟨Z505,(R Z1366 u28 28),(R (R Z2483 u108 108) u110 110),Z3868⟩,⟨Z645,(R Z1600 u96 96),(R u101 (R u85 Z2736 85) 101),(R Z3978 u60 60)⟩,⟨(R u85 (R u65 Z873 65) 85),Z1854,(R (R (R Z3205 u110 110) u122 122) u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4100 u62 62),(R u65 Z25 65),(R u65 Z25 65)⟩,Z936,(R u37 Z1908 37),Z3335⟩,⟨Z332,(R u32 Z1199 32),Z2193,Z3658⟩,⟨Z539,Z1435,(R Z2589 u122 122),Z3923⟩,⟨(R Z719 u110 110),Z1732,(R u56 Z2863 56),Z4001⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4122 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,(R u101 Z1995 101),Z3458⟩,⟨Z455,(R u121 Z1271 121),(R u101 Z2317 101),Z3718⟩,⟨Z561,(R u85 Z1493 85),(R Z2645 u123 123),Z3942⟩,⟨Z772,Z1773,(R u57 Z2926 57),Z4023⟩⟩,⟨⟨⟨Z139,(R Z4145 u60 60),Z139,Z139⟩,(R u85 Z1062 85),Z2064,Z3521⟩,⟨Z489,Z1331,Z2415,Z3786⟩,⟨Z597,(R Z1552 u96 96),Z2681,Z3962⟩,⟨Z814,Z1817,(R u57 Z3015 57),Z4043⟩⟩,⟨⟨Z181,Z1129,Z2138,Z3614⟩,⟨Z512,Z1373,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3899⟩,⟨(R Z665 u69 69),(R u32 (R Z1627 u28 28) 32),Z2753,Z3983⟩,⟨Z896,(R Z1866 u108 108),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,Z945,(R u101 Z1934 101),Z3384⟩,⟨Z402,Z1214,(R (R Z2217 u108 108) u123 123),Z3665⟩,⟨Z545,(R Z1442 u96 96),Z2594,Z3928⟩,⟨Z725,Z1749,(R u64 (R u56 Z2877 56) 64),Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4127,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1011 u28 28),(R u101 Z2000 101),Z3467⟩,⟨Z465,Z1288,Z2336,Z3724⟩,⟨Z570,(R u32 Z1503 32),Z2650,Z3947⟩,⟨Z778,Z1788,(R u121 Z2939 121),Z4027⟩⟩,⟨⟨⟨Z151,(R Z4156 u60 60),Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),(R u57 Z2076 57),Z3563⟩,⟨Z496,(R Z1339 u122 122),(R u127 Z2420 127),Z3823⟩,⟨(R Z614 u108 108),(R u32 Z1558 32),Z2688,Z3967⟩,⟨(R Z824 u96 96),Z1839,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4051⟩⟩,⟨⟨Z187,(R u85 Z1157 85),Z2142,Z3618⟩,⟨Z517,(R Z1389 u123 123),Z2541,Z3904⟩,⟨(R Z670 u69 69),(R u37 (R u1 Z1677 1) 37),Z2797,Z3989⟩,⟨Z901,(R u37 Z1878 37),(R (R u127 (R Z3260 u123 123) 127) u128 128),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4089,(R u1 Z11 1),(R u1 Z11 1)⟩,Z923,(R u101 Z1894 101),Z3319⟩,⟨Z285,(R u85 Z1170 85),(R (R Z2168 u110 110) u122 122),Z3637⟩,⟨Z522,Z1422,Z2565,(R Z3915 u60 60)⟩,⟨Z687,(R u101 (R u65 Z1704 65) 101),(R u56 Z2813 56),Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4114,(R u1 Z43 1),(R u1 Z43 1)⟩,Z962,(R Z1957 u110 110),Z3432⟩,⟨(R u65 Z434 65),(R u57 Z1239 57),Z2227,Z3707⟩,⟨Z554,(R u21 Z1462 21),Z2619,Z3933⟩,⟨Z748,Z1755,(R u57 Z2918 57),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4134 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1037,Z2042,Z3509⟩,⟨Z474,(R Z1311 u28 28),Z2400,Z3756⟩,⟨Z587,Z1533,(R u56 Z2659 56),(R Z3952 u48 48)⟩,⟨(R u32 Z785 32),Z1800,(R u121 Z2944 121),Z4036⟩⟩,⟨⟨Z160,(R u85 Z1104 85),(R u121 Z2102 121),Z3570⟩,⟨Z502,(R Z1363 u28 28),Z2430,Z3854⟩,⟨Z619,(R u127 Z1597 127),(R u37 (R u21 Z2710 21) 37),Z3973⟩,⟨(R u21 (R u1 Z849 1) 21),Z1844,(R u121 Z3138 121),(R Z4056 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4097 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,Z1905,Z3327⟩,⟨Z309,(R u32 Z1193 32),Z2181,Z3652⟩,⟨Z530,Z1429,Z2580,Z3920⟩,⟨Z700,Z1726,(R Z2855 u120 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,Z970,(R u101 Z1985 101),Z3439⟩,⟨(R u65 Z443 65),(R u57 Z1251 57),(R u37 Z2278 37),Z3713⟩,⟨Z558,(R u85 Z1481 85),(R Z2641 u123 123),(R Z3938 u62 62)⟩,⟨Z754,Z1763,(R u57 Z2922 57),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4139 u48 48) u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2052,Z3515⟩,⟨Z479,Z1315,Z2412,Z3780⟩,⟨(R Z591 u28 28),Z1546,Z2675,(R Z3958 u60 60)⟩,⟨Z807,Z1811,(R u57 Z2956 57),Z4040⟩⟩,⟨⟨Z177,(R u85 Z1109 85),Z2128,Z3578⟩,⟨Z506,Z1367,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3875⟩,⟨Z648,(R u32 Z1609 32),(R u101 (R u85 Z2742 85) 101),(R Z3979 u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1856,(R (R Z3206 u122 122) u128 128),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,Z941,(R u37 Z1910 37),Z3337⟩,⟨(R Z352 u69 69),(R u56 (R u32 Z1200 32) 56),Z2194,Z3660⟩,⟨Z541,Z1436,(R Z2591 u122 122),Z3924⟩,⟨(R Z722 u110 110),Z1734,(R u64 (R u56 Z2867 56) 64),Z4002⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,Z983,(R u101 Z1996 101),Z3460⟩,⟨Z459,(R u121 Z1274 121),(R u101 Z2320 101),Z3719⟩,⟨Z563,Z1496,(R Z2646 u123 123),Z3943⟩,⟨Z775,Z1774,(R u57 Z2927 57),Z4024⟩⟩,⟨⟨⟨Z141,(R Z4146 u62 62),Z141,Z141⟩,(R u85 Z1065 85),(R u57 Z2067 57),Z3524⟩,⟨Z491,(R Z1336 u122 122),(R u127 Z2416 127),Z3789⟩,⟨Z603,Z1553,Z2682,Z3963⟩,⟨Z816,Z1818,(R (R (R (R Z3099 u108 108) u122 122) u123 123) u128 128),Z4044⟩⟩,⟨⟨Z182,(R u21 Z1131 21),Z2139,Z3615⟩,⟨Z513,Z1375,(R u57 Z2490 57),Z3900⟩,⟨(R Z666 u69 69),Z1659,(R u56 Z2765 56),Z3984⟩,⟨Z897,(R Z1868 u108 108),(R u127 Z3257 127),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z946,(R u101 Z1935 101),Z3395⟩,⟨Z405,Z1220,(R (R Z2219 u108 108) u123 123),Z3666⟩,⟨Z546,(R Z1446 u96 96),Z2604,Z3929⟩,⟨Z730,Z1750,(R u56 Z2882 56),Z4007⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1013 u28 28),Z2011,Z3495⟩,⟨Z466,Z1296,Z2347,Z3742⟩,⟨Z576,(R u32 Z1511 32),Z2651,Z3948⟩,⟨Z779,Z1796,(R u121 Z2940 121),Z4028⟩⟩,⟨⟨⟨Z155,(R Z4157 u60 60),Z155,Z155⟩,Z1076,(R u57 Z2080 57),Z3564⟩,⟨Z498,(R Z1340 u122 122),(R u127 Z2424 127),Z3829⟩,⟨(R Z615 u108 108),(R u32 Z1559 32),Z2689,Z3969⟩,⟨Z830,Z1840,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4052⟩⟩,⟨⟨Z191,(R u85 Z1159 85),Z2143,Z3619⟩,⟨Z518,(R Z1390 u123 123),Z2551,Z3905⟩,⟨Z671,(R u37 (R u1 Z1678 1) 37),Z2799,Z3990⟩,⟨Z903,(R u37 (R Z1888 u5 5) 37),(R (R u127 (R Z3262 u123 123) 127) u128 128),(R Z4085 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4090,(R u1 Z16 1),(R u1 Z16 1)⟩,Z924,(R u101 Z1895 101),Z3321⟩,⟨Z288,(R u85 Z1171 85),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3644⟩,⟨Z524,Z1423,Z2567,(R Z3916 u62 62)⟩,⟨Z694,Z1712,(R u127 Z2849 127),Z3995⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4115 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,(R u37 Z1959 37),Z3433⟩,⟨(R u65 Z437 65),(R u57 Z1242 57),Z2232,Z3708⟩,⟨Z555,Z1470,Z2623,Z3934⟩,⟨Z749,Z1758,(R u57 Z2919 57),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4135 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1039,Z2046,Z3510⟩,⟨Z475,(R Z1312 u28 28),(R (R Z2406 u48 48) u63 63),Z3763⟩,⟨(R Z588 u28 28),Z1536,(R u56 Z2660 56),Z3953⟩,⟨(R u32 Z789 32),Z1801,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4037⟩⟩,⟨⟨Z161,(R u85 Z1106 85),(R u121 Z2106 121),Z3572⟩,⟨Z503,(R Z1364 u28 28),Z2470,Z3861⟩,⟨Z621,(R u127 Z1598 127),(R u37 (R u21 Z2716 21) 37),Z3974⟩,⟨(R u85 (R u65 Z862 65) 85),Z1848,(R u127 (R u121 Z3143 121) 127),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4098 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z932,(R u37 Z1906 37),Z3328⟩,⟨(R Z323 u5 5),(R u56 Z1195 56),Z2191,Z3653⟩,⟨Z531,Z1430,Z2586,Z3921⟩,⟨Z708,Z1727,(R u64 (R u56 Z2861 56) 64),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R u65 Z66 65),(R u65 Z66 65)⟩,Z971,(R u101 Z1986 101),Z3454⟩,⟨(R u65 Z447 65),(R u121 Z1265 121),(R u37 Z2285 37),Z3715⟩,⟨Z559,(R u85 Z1487 85),(R Z2642 u123 123),Z3940⟩,⟨Z756,Z1765,(R u57 Z2923 57),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4141,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1060 85),Z2055,Z3517⟩,⟨Z486,Z1317,Z2413,Z3783⟩,⟨Z592,(R Z1547 u96 96),Z2676,(R Z3959 u62 62)⟩,⟨Z810,Z1813,(R u57 Z3013 57),(R Z4041 u48 48)⟩⟩,⟨⟨Z178,(R u85 Z1111 85),Z2132,Z3579⟩,⟨Z507,Z1368,(R (R Z2485 u110 110) u128 128),Z3881⟩,⟨Z651,(R u64 (R u32 Z1615 32) 64),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z883,Z1860,(R (R (R Z3207 u110 110) u122 122) u128 128),(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4104,(R u65 Z27 65),(R u65 Z27 65)⟩,Z943,(R u37 Z1913 37),Z3339⟩,⟨Z379,(R u56 Z1201 56),Z2195,Z3661⟩,⟨Z542,Z1440,(R Z2592 u122 122),Z3926⟩,⟨(R Z723 u110 110),Z1735,(R u64 (R u56 Z2873 56) 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4125,(R u65 Z71 65),(R u65 Z71 65)⟩,Z985,(R u101 Z1998 101),Z3463⟩,⟨Z462,(R u121 Z1277 121),(R u101 Z2322 101),Z3721⟩,⟨Z564,Z1500,Z2647,Z3944⟩,⟨Z776,Z1782,(R u57 Z2928 57),(R Z4025 u48 48)⟩⟩,⟨⟨⟨Z147,(R Z4151 u60 60),Z147,Z147⟩,(R u85 Z1066 85),(R u57 Z2070 57),Z3525⟩,⟨Z492,(R Z1337 u122 122),Z2417,Z3791⟩,⟨Z605,(R u32 Z1554 32),Z2683,Z3964⟩,⟨Z818,Z1822,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨Z183,(R u21 Z1142 21),Z2140,Z3616⟩,⟨Z515,Z1379,(R u121 Z2516 121),Z3901⟩,⟨(R Z668 u69 69),(R u37 (R u1 Z1666 1) 37),(R u56 Z2766 56),Z3985⟩,⟨Z898,(R Z1869 u108 108),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u101 Z1937 101),Z3401⟩,⟨Z406,(R (R Z1230 u96 96) u120 120),(R (R Z2220 u108 108) u123 123),Z3668⟩,⟨Z547,Z1447,Z2615,Z3930⟩,⟨Z731,Z1752,(R u57 Z2914 57),Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4130 u60 60),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1014 u28 28),(R u56 Z2017 56),Z3501⟩,⟨Z469,Z1305,(R (R Z2353 u48 48) u62 62),Z3746⟩,⟨Z580,(R u32 Z1512 32),(R u56 Z2653 56),Z3949⟩,⟨(R u32 Z780 32),Z1797,(R u121 Z2941 121),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z157,(R Z4158 u62 62),Z157,Z157⟩,(R u21 Z1078 21),(R u121 Z2093 121),Z3566⟩,⟨Z499,Z1341,(R u127 Z2425 127),Z3830⟩,⟨(R Z616 u108 108),(R u32 Z1561 32),Z2693,Z3970⟩,⟨(R u21 (R u1 Z836 1) 21),Z1841,Z3105,Z4053⟩⟩,⟨⟨Z261,(R u85 Z1166 85),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3620⟩,⟨Z519,(R Z1391 u123 123),Z2561,Z3906⟩,⟨Z677,(R u101 (R u65 Z1692 65) 101),(R Z2802 u120 120),Z3991⟩,⟨Z906,(R u101 Z1889 101),(R u127 (R Z3263 u123 123) 127),(R Z4086 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R u101 Z1898 101),Z3322⟩,⟨Z291,Z1182,Z2170,Z3645⟩,⟨Z525,Z1424,Z2568,Z3918⟩,⟨Z697,Z1723,(R u127 Z2850 127),Z3996⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4116,(R u65 Z63 65),(R u65 Z63 65)⟩,Z968,(R u37 Z1969 37),Z3436⟩,⟨(R u65 Z440 65),(R u57 Z1245 57),Z2238,Z3710⟩,⟨Z556,(R u85 Z1475 85),Z2626,Z3935⟩,⟨Z751,Z1760,(R u57 Z2920 57),Z4017⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4136 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1040,Z2048,Z3512⟩,⟨Z477,Z1313,Z2409,Z3775⟩,⟨(R Z589 u28 28),Z1544,Z2663,Z3954⟩,⟨(R u32 Z794 32),Z1808,(R u57 Z2954 57),Z4038⟩⟩,⟨⟨Z174,(R u85 Z1107 85),Z2112,Z3574⟩,⟨Z504,(R Z1365 u28 28),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3866⟩,⟨Z622,(R u127 Z1599 127),(R u37 (R u21 Z2719 21) 37),Z3975⟩,⟨(R u85 (R u65 Z868 65) 85),Z1850,(R u127 (R u121 Z3144 121) 127),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4099 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z934,(R u37 Z1907 37),Z3331⟩,⟨Z331,(R u56 (R u32 Z1197 32) 56),Z2192,Z3656⟩,⟨Z532,Z1434,(R Z2588 u122 122),Z3922⟩,⟨Z709,Z1729,(R u56 Z2862 56),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4121 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u101 Z1987 101),Z3456⟩,⟨(R u65 Z450 65),(R u121 Z1268 121),(R u37 Z2287 37),Z3716⟩,⟨Z560,(R u85 Z1490 85),(R Z2644 u123 123),Z3941⟩,⟨Z763,Z1770,(R u57 Z2925 57),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1061 85),(R Z2060 u120 120),Z3519⟩,⟨Z488,Z1326,(R u127 Z2414 127),Z3784⟩,⟨Z594,(R Z1549 u96 96),Z2677,Z3961⟩,⟨Z812,Z1814,(R u57 Z3014 57),Z4042⟩⟩,⟨⟨Z180,(R u85 Z1112 85),Z2133,Z3589⟩,⟨Z510,Z1370,(R (R Z2486 u108 108) u128 128),Z3895⟩,⟨Z660,(R u64 (R u32 Z1622 32) 64),(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨Z894,(R Z1865 u108 108),(R (R Z3209 u110 110) u122 122),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4105 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,Z944,(R u101 Z1932 101),Z3341⟩,⟨Z401,(R u56 (R u32 Z1202 32) 56),Z2196,Z3663⟩,⟨Z543,(R Z1441 u96 96),(R Z2593 u122 122),Z3927⟩,⟨Z724,Z1737,(R u64 (R u56 Z2874 56) 64),Z4004⟩⟩,⟨⟨⟨Z88,Z4126,Z88,Z88⟩,Z989,(R u101 Z1999 101),Z3465⟩,⟨Z463,Z1282,(R Z2325 u110 110),Z3722⟩,⟨Z565,(R u32 Z1501 32),(R u56 Z2648 56),Z3945⟩,⟨Z777,Z1785,(R u57 Z2929 57),Z4026⟩⟩,⟨⟨⟨Z149,(R Z4152 u62 62),Z149,Z149⟩,(R u85 Z1069 85),(R u57 Z2074 57),Z3530⟩,⟨Z495,(R Z1338 u122 122),(R u127 Z2418 127),Z3792⟩,⟨(R Z613 u108 108),(R u32 Z1556 32),Z2687,Z3965⟩,⟨Z821,Z1828,(R (R (R (R Z3101 u108 108) u122 122) u123 123) u128 128),(R Z4048 u62 62)⟩⟩,⟨⟨Z186,(R u85 Z1156 85),Z2141,Z3617⟩,⟨Z516,Z1384,Z2537,Z3902⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1672 1) 37),Z2796,Z3986⟩,⟨Z899,(R Z1870 u108 108),(R (R u127 (R Z3259 u123 123) 127) u128 128),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4111 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R u101 Z1938 101),Z3403⟩,⟨(R u1 Z408 1),(R (R Z1232 u96 96) u120 120),(R (R Z2221 u108 108) u123 123),Z3670⟩,⟨Z550,(R u21 Z1449 21),Z2616,(R Z3931 u48 48)⟩,⟨Z743,Z1753,(R u57 Z2916 57),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4131 u62 62),(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1015 u28 28),(R u56 Z2023 56),Z3505⟩,⟨Z471,(R Z1309 u28 28),Z2382,Z3749⟩,⟨Z583,(R u32 Z1514 32),(R u56 Z2654 56),Z3950⟩,⟨Z782,Z1798,(R u121 Z2942 121),(R Z4032 u62 62)⟩⟩,⟨⟨⟨Z158,(R Z4159 u62 62),Z158,Z158⟩,Z1102,(R u121 Z2096 121),Z3568⟩,⟨Z500,Z1352,(R u127 Z2427 127),Z3833⟩,⟨(R Z617 u108 108),(R u127 Z1592 127),(R Z2695 u120 120),Z3971⟩,⟨(R u21 (R u1 Z842 1) 21),Z1842,(R u127 (R u121 Z3132 121) 127),Z4054⟩⟩,⟨⟨Z262,(R u85 Z1167 85),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3632⟩,⟨Z520,(R Z1392 u123 123),Z2562,Z3908⟩,⟨Z678,(R u101 (R u65 Z1698 65) 101),(R Z2803 u120 120),Z3992⟩,⟨Z920,(R u101 Z1890 101),Z3317,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
