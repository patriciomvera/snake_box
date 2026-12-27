import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2728312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 10773348923201055662084) (lf 17248559295) (lf 130307497500845)) (node (node (lf 1171471) (lf 125356540198966) (lf 1171471) (lf 1171471)) (lf 486415151055273996) (lf 14027448463) (lf 16980582645)) (node (lf 17044108140551) (lf 837769598330101906) (lf 68725718605853) (lf 9408965512754617893054)) (node (lf 1302559) (lf 12953542837) (lf 15504023779) (lf 3244337))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 56628540153895) (lf 1468220762757849094) (lf 140203773452463)) (node (node (lf 114910844559501) (lf 1884262) (lf 114910844559501) (lf 114910844559501)) (lf 4228243471) (lf 123709085556881) (lf 17114783927)) (node (lf 87421443301511) (lf 34638307680279) (lf 16980353229) (lf 17249018081)) (node (lf 18144022470681) (lf 864793395117523100) (lf 1892455) (lf 3293511))) (node (node (node (lf 13355786375) (lf 98966650126366) (lf 13355786375) (lf 13355786375)) (lf 819750800968704134) (lf 1794255) (lf 1153051262549885104)) (node (node (lf 12013707411) (lf 136354743648356) (lf 12013707411) (lf 12013707411)) (lf 35737416622097) (lf 1810629) (lf 16980599003)) (node (lf 18143619768329) (lf 9076653868811560468630) (lf 69825364418639) (lf 3326217)) (node (lf 35736342700049) (lf 34638307647519) (lf 8781695141208057757862) (lf 3195229))) (node (node (node (lf 84122371432583) (lf 125355600674856) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123428) (lf 14832738445) (lf 2023651)) (node (lf 99516339626131) (lf 11879686289) (lf 2040033) (lf 9445872513900345131228)) (node (lf 120407060603027) (lf 106115288604825) (lf 9371954918371161194702) (lf 3227941)) (node (lf 123705863938193) (lf 105015911309471) (lf 15638241449) (lf 3309935)))) (node (node (node (node (lf 1106053) (lf 85772107743256) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 17248559281) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 139650191573046) (lf 113809185431687) (lf 113809185431687)) (lf 1417381) (lf 16040845519) (lf 16980549861)) (node (lf 47830433718279) (lf 63775231590436) (lf 68725718491165) (lf 141304359002305)) (node (lf 88521357582479) (lf 16980074677) (lf 4280131071041755430980) (lf 3227955))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (lf 10846928735012546469894) (lf 118211393151111) (lf 16040927409)) (node (node (lf 7674638256168252850316) (lf 123159664394326) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 1728595) (lf 9372063017957162926262)) (node (lf 118209782161559) (lf 30239925518358) (lf 1826911) (lf 3187075)) (node (lf 18144022437905) (lf 35738356244535) (lf 56631493189671) (lf 3244363))) (node (node (node (lf 11208417415) (lf 117658348077086) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 6241787981) (lf 1007715)) (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 47834326425623) (lf 16846119099)) (node (lf 17593863946248) (lf 136901614297269) (lf 123710025195679) (lf 3178773)) (node (lf 88521357631641) (lf 96111964126363120197550110) (lf 1908841) (lf 3342685))) (node (node (node (lf 92918464454789) (lf 105565196386356) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 6376005711) (lf 2056403)) (node (lf 10537345173) (lf 1466419) (lf 6376104027) (lf 69826438225983)) (node (lf 981886983952629915) (lf 9150449853405433594008) (lf 53332690051153) (lf 3211559)) (node (lf 123708011454609) (lf 140200551833775) (lf 1941613) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 125906229436549) (lf 178125984538628) (lf 1648386740299874350)) (node (node (lf 96217938911367) (lf 125357211287616) (lf 96217938911367) (lf 96217938911367)) (lf 1433647) (lf 1712209) (lf 16443547829)) (node (lf 47830836371463) (lf 12416622771) (lf 123709890977949) (lf 17249067201)) (node (lf 122606218076311) (lf 16980123829) (lf 130307766132933) (lf 3326271))) (node (node (node (lf 2617319431) (lf 117658213859356) (lf 2617319431) (lf 2617319431)) (lf 96218610196615) (lf 126457663250566) (lf 15906513073)) (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 1761491) (lf 2056315)) (node (lf 100615985488007) (lf 101717107859607) (lf 53332690001999) (lf 3260675)) (node (lf 53328528793617) (lf 35738356211743) (lf 468430992672604198) (lf 3178833))) (node (node (node (lf 1122313) (lf 136350046027806) (lf 1122313) (lf 1122313)) (lf 468400752277372964) (lf 7315628109) (lf 811059)) (node (lf 15944596496389) (lf 97318524493969) (lf 47834259308566) (lf 563017031416119388)) (node (lf 12416393365) (lf 101717107875993) (lf 140202833862815) (lf 3293461)) (node (lf 88521357598865) (lf 106115691405471) (lf 66527500738601) (lf 3195245))) (node (node (node (lf 756688309476966532) (lf 126455917625396) (lf 756688309476966532) (lf 756688309476966532)) (lf 1433773) (lf 7449731143) (lf 1728691)) (node (lf 99516339626117) (lf 3959873587) (lf 16846135515) (lf 69826371108926)) (node (lf 51129237069845) (lf 4228341811) (lf 436900847076114464) (lf 3162411)) (node (lf 29140078370853) (lf 9371810785588751483038) (lf 1639378441399271468) (lf 85771570872336)))) (node (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 125358017388676) (lf 17114718415)) (node (node (lf 927837190414786694) (lf 139650862661696) (lf 927837190414786694) (lf 927837190414786694)) (lf 7449485359) (lf 15101206735) (lf 16712130775)) (node (lf 84023517546408279781031942) (lf 12416622741) (lf 15101305037) (lf 141304224751809)) (node (lf 8191210140627843104910) (lf 12148121757) (lf 8707908163813707907236) (lf 3227973))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 745551) (lf 1153052362330144944)) (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 8781505959783715618958) (lf 14430134419) (lf 8523833435)) (node (lf 7895918115861830975622) (lf 9076653869361651925158) (lf 53332689936415) (lf 3350935)) (node (lf 53328528777241) (lf 69823350956063) (lf 127008828350631) (lf 3293521))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 101716705222823) (lf 15906513101) (lf 2056437)) (node (lf 10182728842672787832836) (lf 11879702673) (lf 1843415) (lf 68727262249052)) (node (lf 10404368998033204142098) (lf 106115288703129) (lf 140202699579599) (lf 3326231)) (node (lf 123708011454623) (lf 140200686117047) (lf 16712016103) (lf 3162479))) (node (node (node (lf 95118293082253) (lf 105565330604086) (lf 95118293082253) (lf 95118293082253)) (lf 1417261) (lf 4058707078566841466894) (lf 8121131061)) (node (lf 1237015) (lf 12550840499) (lf 9224371956933029675162) (lf 9445881521099734106302)) (node (lf 10537361549) (lf 1532083) (lf 17248821471) (lf 3309867)) (node (lf 55528088969221) (lf 4362584096) (lf 16980484301) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 136349106503696) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 12953526449) (lf 1135037413527748780)) (node (node (lf 9961593105864873598982) (lf 126456051843126) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686309) (lf 14966972615) (lf 16712114405)) (node (lf 30238650343447) (lf 1482805) (lf 68725987057741) (lf 141304359002361)) (node (lf 52231030448159) (lf 12953542813) (lf 15436906723) (lf 3260721))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 56627600613383) (lf 1468229558850871302) (lf 140203773255855)) (node (node (lf 6493974569610265067656) (lf 2031736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449600047) (lf 14027432081) (lf 16577781975)) (node (lf 100615985504407) (lf 34638307581975) (lf 14832738461) (lf 17249018049)) (node (lf 18144022470673) (lf 1135012671697289372) (lf 61029942616135) (lf 3342663))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 1035923583082487942) (lf 14631420108) (lf 1007733)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 35737416605737) (lf 1098999269451923604) (lf 16980598971)) (node (lf 18143619751945) (lf 106115288719541) (lf 69825364418591) (lf 3178765)) (node (lf 53328528744465) (lf 69823216672815) (lf 9076843046387410583718) (lf 3244381))) (node (node (node (lf 92918464454791) (lf 126455112319016) (lf 92918464454791) (lf 92918464454791)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 2023635)) (node (lf 10537312403) (lf 12953460905) (lf 1843353) (lf 2089087)) (node (lf 120407194820755) (lf 136902151184553) (lf 8265145767599913156766) (lf 3309861)) (node (lf 123708011454621) (lf 140200551866551) (lf 136904835899561) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 86871619387416) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 17248559265) (lf 61029808201775)) (node (node (lf 96217938927759) (lf 1572928) (lf 96217938927759) (lf 96217938927759)) (lf 15906218149) (lf 14966972559) (lf 2072821)) (node (lf 47832447000599) (lf 63775231590420) (lf 12839366271999406604316) (lf 17249067257)) (node (lf 122606352326807) (lf 16980074653) (lf 4280131071041755430948) (lf 3211583))) (node (node (node (lf 7231862348606289805445) (lf 100066027552796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10847144907794660253702) (lf 127008023044231) (lf 16040730801)) (node (node (lf 7674638256168252850312) (lf 125358687682646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040468655) (lf 6107619411) (lf 2039929)) (node (lf 100615985488019) (lf 34088551759894) (lf 53332690034775) (lf 3195139)) (node (lf 35736342749209) (lf 35738356244511) (lf 61029808136231) (lf 3260747))) (node (node (node (lf 13355901063) (lf 123155906297886) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 7315529805) (lf 1007699)) (node (node (lf 15944596496403) (lf 139653412798566) (lf 15944596496403) (lf 15944596496403)) (lf 11215841098488869093392) (lf 52232641372183) (lf 1144052860663316666)) (node (lf 17593863929864) (lf 106115288719529) (lf 140202833862871) (lf 3195157)) (node (lf 88521357631633) (lf 96114251527134608856825886) (lf 66527500755045) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 1474612) (lf 92919001325701) (lf 92919001325701)) (lf 483373) (lf 7449747535) (lf 2056371)) (node (lf 99516071190661) (lf 3691421747) (lf 6241869907) (lf 69827176546398)) (node (lf 981886983818403986) (lf 9150418326558640242840) (lf 53332690051105) (lf 3227943)) (node (lf 7084274890716363292816) (lf 140200551833759) (lf 68726792429645) (lf 3277179)))) (node (node (node (node (lf 1409359877) (lf 105563317338136) (lf 1409359877) (lf 1409359877)) (lf 810742502202318980) (lf 15369609413) (lf 17114718439)) (node (node (lf 113811198697607) (lf 126456722931776) (lf 113811198697607) (lf 113811198697607)) (lf 3288719399) (lf 53331750412305) (lf 2007221)) (node (lf 47832447049751) (lf 101716973740181) (lf 16980353243) (lf 141304358772929)) (node (lf 122606218043535) (lf 12953428125) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (lf 127005338443943) (lf 126458200121478) (lf 17248886993)) (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 1794259) (lf 8523849851)) (node (lf 118208171532423) (lf 105015642742935) (lf 69825498701911) (lf 3293443)) (node (lf 53330676293663) (lf 69823350956087) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 13745036271623) (lf 138549069316126) (lf 13745036271623) (lf 13745036271623)) (lf 468396903785332744) (lf 6241755149) (lf 679987)) (node (lf 29139004497941) (lf 11879702697) (lf 51682885550102) (lf 68727664967788)) (node (lf 10805780617) (lf 136901614297257) (lf 140202699612375) (lf 3211543)) (node (lf 106113677910169) (lf 140200686117051) (lf 15638257893) (lf 3244397))) (node (node (node (lf 1155085) (lf 136351522422836) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 5302181903) (lf 9224480056518695862450)) (node (lf 10537312389) (lf 3691405331) (lf 14832853147) (lf 141304358985967)) (node (lf 51129505521685) (lf 4228341787) (lf 53332622934048) (lf 3195179)) (node (lf 55528357437477) (lf 1581121) (lf 16980484325) (lf 86871082516496)))) (node (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 30239724216359) (lf 1630279) (lf 17114718383)) (node (node (lf 1187857) (lf 1753174) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 123709085573265) (lf 16712130743)) (node (lf 87421443301523) (lf 12148056213) (lf 16980386013) (lf 17249050849)) (node (lf 8191210140627843072142) (lf 16980025517) (lf 9003056068993060733092) (lf 3260741))) (node (node (node (lf 4765048839) (lf 138548935098396) (lf 4765048839) (lf 4765048839)) (lf 127005875364007) (lf 181425459019852) (lf 1071986469257216176)) (node (node (lf 5570224147) (lf 138553498501216) (lf 5570224147) (lf 5570224147)) (lf 1450033) (lf 14698569875) (lf 8523833403)) (node (lf 7896026205551422750854) (lf 9076653869361651925142) (lf 69825498701855) (lf 3178761)) (node (lf 35736342732817) (lf 34638576148511) (lf 131407143297191) (lf 3162451))) (node (node (node (lf 22541666230281) (lf 105564391079976) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 15906480325) (lf 2007267)) (node (lf 10182836931262867980292) (lf 106114751766697) (lf 2040023) (lf 141304224768221)) (node (lf 87421711769747) (lf 136902151184565) (lf 122609976598687) (lf 3244315)) (node (lf 88521223381137) (lf 106115691307167) (lf 15638257833) (lf 3211631))) (node (node (node (lf 112710479126669) (lf 1490998) (lf 112710479126669) (lf 112710479126669)) (lf 3288703013) (lf 14027448519) (lf 8389566565)) (node (lf 17044108140563) (lf 12148170899) (lf 1810525) (lf 9445881521099733975230)) (node (lf 10805813397) (lf 1532059) (lf 9445746397716005126304) (lf 3326251)) (node (lf 55528894341157) (lf 35738289045536) (lf 16980484269) (lf 1179664))))) (node (node (node (node (node (lf 155655) (lf 138548129792016) (lf 155655) (lf 155655)) (lf 95119098552453) (lf 17248559289) (lf 1957999)) (node (node (lf 87420906365063) (lf 136351656640566) (lf 87420906365063) (lf 87420906365063)) (lf 1450157) (lf 16040714439) (lf 2040053)) (node (lf 47830836387863) (lf 29140480991253) (lf 53332555702301) (lf 17249067261)) (node (lf 52231030431767) (lf 16980123835) (lf 1876069) (lf 3326257))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 13221601413) (lf 13221601413)) (lf 56628540203047) (lf 1468229559387742214) (lf 17248936173)) (node (node (lf 7674566190327676371080) (lf 2064508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4058562945784431820814) (lf 15101206673) (lf 16577781943)) (node (lf 100615582834823) (lf 34088551858214) (lf 16980353181) (lf 17248821441)) (node (lf 35736342749213) (lf 1135009372759752860) (lf 57731273252903) (lf 3162443))) (node (node (node (lf 11208351879) (lf 105563719991326) (lf 11208351879) (lf 11208351879)) (lf 1035927981531652230) (lf 1679437) (lf 958547)) (node (node (lf 14161207443) (lf 139653278580836) (lf 14161207443) (lf 14161207443)) (lf 26941055115281) (lf 1761367) (lf 17114816731)) (node (lf 17593863946260) (lf 101717107974313) (lf 105785658223678075989245982) (lf 3260685)) (node (lf 53330676293657) (lf 69823216672799) (lf 9076870068535266164902) (lf 3277149))) (node (node (node (lf 92919001325703) (lf 139649252048936) (lf 92919001325703) (lf 92919001325703)) (lf 8560118005452542083208) (lf 1695823) (lf 2023603)) (node (lf 12147925139) (lf 11879653521) (lf 2039961) (lf 69827243663423)) (node (lf 120409073901723) (lf 7084382990303170461848) (lf 9371950412022486253726) (lf 3326245)) (node (lf 106113677861009) (lf 140200551866527) (lf 16712016041) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 92369177608216) (lf 1204359) (lf 1204359)) (lf 125905424130181) (lf 9445602264933327044768) (lf 69826438094895)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 1417357) (lf 16040714383) (lf 16980549813)) (node (lf 47830836371475) (lf 522446697188851732) (lf 12839492372788972978204) (lf 141304358969537)) (node (lf 122606352326799) (lf 12953493677) (lf 4280113054993776934948) (lf 3244351))) (node (node (node (lf 1105927) (lf 105563585773596) (lf 1105927) (lf 1105927)) (lf 10847144912193109417990) (lf 126458200178887) (lf 15906709713)) (node (node (lf 7674638256168252833928) (lf 126458199326806) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226791) (lf 5839151123) (lf 17249018041)) (node (lf 118208171532435) (lf 101717107957927) (lf 69825498701915) (lf 3227907)) (node (lf 53328528793625) (lf 69823350956091) (lf 495453140528414790) (lf 3293515))) (node (node (node (lf 13356032135) (lf 125354929586206) (lf 13356032135) (lf 13356032135)) (lf 26940786663433) (lf 6241755205) (lf 1007667)) (node (node (lf 29138736029715) (lf 139654620758136) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681342992) (lf 51682885648454) (lf 2072701)) (node (lf 10805780631) (lf 106115288719513) (lf 140202833862863) (lf 3227925)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 123157382692916) (lf 92919001391241) (lf 92919001391241)) (lf 483375) (lf 5436465167) (lf 1859795)) (node (lf 10268876933) (lf 3959857203) (lf 8255152219) (lf 69827176546366)) (node (lf 981886983952621714) (lf 9150449853405433495704) (lf 53332555735073) (lf 3309863)) (node (lf 8265006124671490523280) (lf 140200551768223) (lf 68726792429613) (lf 3309947)))) (node (node (node (node (lf 2483101701) (lf 1245208) (lf 2483101701) (lf 2483101701)) (lf 1026915284316102788) (lf 13758931077) (lf 16040911055)) (node (node (lf 113811198828687) (lf 136352327729216) (lf 113811198828687) (lf 113811198828687)) (lf 4228259887) (lf 53331750395921) (lf 17114800375)) (node (lf 47832446984199) (lf 12148170917) (lf 14832853149) (lf 17249050873)) (node (lf 7010483411371519295630) (lf 16980123821) (lf 9003074085041039229124) (lf 3178821))) (node (node (node (lf 1543626759) (lf 125354795368476) (lf 1543626759) (lf 1543626759)) (lf 100616656707719) (lf 647245) (lf 17248886961)) (node (node (lf 3422724115) (lf 125359358771296) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 1728659) (lf 8389615707)) (node (lf 118209782210711) (lf 135801968320663) (lf 53332690001951) (lf 3318163)) (node (lf 18143888220177) (lf 35738356146207) (lf 131407277777063) (lf 3244369))) (node (node (node (lf 22541666164743) (lf 139648580960286) (lf 22541666164743) (lf 22541666164743)) (lf 468400752277372936) (lf 14027432133) (lf 549502932790951986)) (node (lf 29138736029701) (lf 106114751783057) (lf 14430036119) (lf 68727664967772)) (node (lf 12416393353) (lf 136901614297241) (lf 122610245099679) (lf 3277079)) (node (lf 106113677910161) (lf 106115691372719) (lf 136904835916005) (lf 3309933))) (node (node (node (lf 9887797121271134789636) (lf 138550545711156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1532079) (lf 7449862223) (lf 8389599349)) (node (lf 12147990677) (lf 11289668611578937106450) (lf 14967070875) (lf 141304358953199)) (node (lf 51129237020685) (lf 549473243359494170) (lf 53332622835744) (lf 3244331)) (node (lf 29139809902597) (lf 35738356162593) (lf 15906676941) (lf 92368640737296)))) (node (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (lf 56628003282983) (lf 56630687948871) (lf 16040714415)) (node (node (lf 44533509398537) (lf 1835104) (lf 44533509398537) (lf 44533509398537)) (lf 3154436111) (lf 14027448465) (lf 17114783975)) (node (lf 100615582834835) (lf 9002839869819446395028) (lf 15101304989) (lf 17249050817)) (node (lf 8191210140077751713934) (lf 16980025501) (lf 9003074083391570215076) (lf 3342661))) (node (node (node (lf 10134560903) (lf 139648446742556) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 1695949) (lf 1153052362329948336)) (node (node (lf 3025491222364862709779) (lf 139653010145376) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622121) (lf 1810643) (lf 13946306041455445753914)) (node (lf 1253401) (lf 9076626847213796245654) (lf 69825364451415) (lf 3211529)) (node (lf 53328528777233) (lf 69823216705591) (lf 9076870068535266394310) (lf 3227987))) (node (node (node (lf 9739988966106397196292) (lf 1376296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 128104447385737) (lf 13758931085) (lf 2007219)) (node (lf 99516071190675) (lf 11879686313) (lf 1761433) (lf 17249050861)) (node (lf 102815008792731) (lf 101716973658265) (lf 140202699579551) (lf 3178789)) (node (lf 106113677893785) (lf 140200686117039) (lf 136904835915945) (lf 3244399))) (node (node (node (lf 112710479093893) (lf 117659958689846) (lf 112710479093893) (lf 112710479093893)) (lf 7315267629) (lf 14966989007) (lf 8389566517)) (node (lf 30238247673875) (lf 12550856883) (lf 68725987057755) (lf 9445881521099197104318)) (node (lf 10537312397) (lf 2056379) (lf 1859683) (lf 3178801)) (node (lf 55528894275589) (lf 4362469408) (lf 15906480301) (lf 117657408552976))))) (node (node (node (node (node (lf 141838207991812) (lf 139647641436176) (lf 141838207991812) (lf 141838207991812)) (lf 125905692598437) (lf 12953460897) (lf 69826438291535)) (node (node (lf 96216999387271) (lf 138550679928886) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 13893165199) (lf 16712114357)) (node (lf 30238247673863) (lf 29140413874196) (lf 68725987057693) (lf 141304359002337)) (node (lf 3468132018089646800910) (lf 12550840477) (lf 59930162520101) (lf 3162419))) (node (node (node (lf 11074183301) (lf 92369446043676) (lf 11074183301) (lf 11074183301)) (lf 56628540137479) (lf 127008023109831) (lf 16040960209)) (node (node (lf 7674638247921714299016) (lf 2080894) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 1008921229322190992) (lf 16577650871)) (node (lf 118207768879239) (lf 34088551858198) (lf 9298167940976811278492) (lf 3162371)) (node (lf 53328528793629) (lf 1564735) (lf 61029808365639) (lf 3195211))) (node (node (node (lf 13355835527) (lf 1294366) (lf 13355835527) (lf 13355835527)) (lf 1384489) (lf 5436448837) (lf 958515)) (node (node (lf 7748434236364146507923) (lf 136354877866086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416605713) (lf 52232641470535) (lf 17114816699)) (node (lf 13745371906056) (lf 101717107974297) (lf 140202833862875) (lf 3211535)) (node (lf 53330676293649) (lf 69823216607263) (lf 9076870067985174806694) (lf 3293533))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 5436465223) (lf 2056419)) (node (lf 86321931657349) (lf 12953460881) (lf 136354475983000) (lf 69827243532351)) (node (lf 837756402579759250) (lf 9150449853405433594024) (lf 1843297) (lf 3162407)) (node (lf 123708011454617) (lf 105015642808479) (lf 1117020816129425576) (lf 3187075)))) (node (node (node (node (lf 9798992004) (lf 98966247473176) (lf 9798992004) (lf 9798992004)) (lf 125906229502117) (lf 1613893) (lf 1648378493358686254)) (node (node (lf 113811198713999) (lf 123158187999296) (lf 113811198713999) (lf 113811198713999)) (lf 1941677) (lf 8781650092566125265038) (lf 2007269)) (node (lf 47832446984211) (lf 63775231475732) (lf 15101305051) (lf 17249067233)) (node (lf 87421577519247) (lf 12953493661) (lf 4280131071041755185188) (lf 3277119))) (node (node (node (lf 1543577607) (lf 1277980) (lf 1543577607) (lf 1543577607)) (lf 100617059377319) (lf 117661570228358) (lf 15906709681)) (node (node (lf 1204243) (lf 136353804124246) (lf 1204243) (lf 1204243)) (lf 11745419407) (lf 1522266157846519826) (lf 9445854497302812360888)) (node (lf 118209782145171) (lf 105015777091751) (lf 53332690034719) (lf 3252619)) (node (lf 35736342749201) (lf 35738356211759) (lf 495453140528414758) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 126454441230366) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786647049) (lf 7315497029) (lf 811091)) (node (node (lf 29139004465171) (lf 139654889193596) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 51682885648406) (lf 68727732019293)) (node (lf 10268893321) (lf 136902151184567) (lf 123710025097375) (lf 3277077)) (node (lf 123705863954589) (lf 106115691405495) (lf 66527500754985) (lf 3178861))) (node (node (node (lf 684626317392527492) (lf 125356405981236) (lf 684626317392527492) (lf 684626317392527492)) (lf 163831125229612) (lf 6375989319) (lf 1859763)) (node (lf 12147957909) (lf 3557187603) (lf 14967087323) (lf 69827176415294)) (node (lf 1286173) (lf 9150449853405299277976) (lf 53332622934096) (lf 3326247)) (node (lf 1351717) (lf 7084410014100092207262) (lf 1639370194458083372) (lf 83572547584016)))) (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 1026919682631049348) (lf 15369543813) (lf 16040911023)) (node (node (lf 927828394321764486) (lf 138551351017536) (lf 927828394321764486) (lf 927828394321764486)) (lf 3288719375) (lf 1513254010252525584) (lf 16712130791)) (node (lf 84022336846697872777953286) (lf 12416622757) (lf 139103053766813) (lf 141304224751841)) (node (lf 8191210140627843104918) (lf 16980123805) (lf 9003074085041039229092) (lf 3195205))) (node (node (node (lf 2617434119) (lf 126454307012636) (lf 2617434119) (lf 2617434119)) (lf 127005875314855) (lf 745549) (lf 1153052362330144976)) (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 16040452239) (lf 14698602707) (lf 8389615675)) (node (lf 118209782145159) (lf 7010591510958326464662) (lf 69825498701903) (lf 3326211)) (node (lf 35736342732825) (lf 69823350956079) (lf 128108608413863) (lf 3260753))) (node (node (node (lf 13745036271621) (lf 98967321215016) (lf 13745036271621) (lf 13745036271621)) (lf 468400752277356552) (lf 14832771277) (lf 2023669)) (node (lf 29139004465157) (lf 12953460911) (lf 9076798001593970114710) (lf 68727664902236)) (node (lf 6789122479188201341064) (lf 106115288703145) (lf 140202699612319) (lf 3293463)) (node (lf 123705863954577) (lf 106115691372703) (lf 128108608659625) (lf 3342701))) (node (node (node (lf 86321394720901) (lf 139650057355316) (lf 86321394720901) (lf 86321394720901)) (lf 12483674284) (lf 7449731087) (lf 8121131109)) (node (lf 12147925125) (lf 12282405043) (lf 16846119067) (lf 9445881521099734106334)) (node (lf 86322065875085) (lf 1564859) (lf 53332488618016) (lf 3260715)) (node (lf 55528894308389) (lf 4362584112) (lf 15906676909) (lf 100065222246416)))) (node (node (node (node (lf 11074084997) (lf 136349643374616) (lf 11074084997) (lf 11074084997)) (lf 30239321546759) (lf 56630687883271) (lf 140203773452495)) (node (node (lf 2951623176328392572936) (lf 1867876) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 7449468967) (lf 15101206733) (lf 17114783959)) (node (lf 118207768879251) (lf 1499191) (lf 123709890863261) (lf 141304224555201)) (node (lf 1318945) (lf 16979959965) (lf 9003074085041038983332) (lf 3227975))) (node (node (node (lf 11208302727) (lf 92369580261406) (lf 11208302727) (lf 11208302727)) (lf 127005875298439) (lf 1794253) (lf 1153052362061512880)) (node (node (lf 10134659219) (lf 126459138850916) (lf 10134659219) (lf 10134659219)) (lf 26941189333009) (lf 1728709) (lf 17114833147)) (node (lf 18143619768341) (lf 9076653869361651826838) (lf 52232909938719) (lf 3227913)) (node (lf 53330676293661) (lf 69823216705567) (lf 9076870068535266394278) (lf 3178845))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 6789194545579406164104) (lf 15906611405) (lf 2056439)) (node (lf 10268876947) (lf 12953460909) (lf 16711868569) (lf 16980484317)) (node (lf 120407194837147) (lf 136901614280873) (lf 140202699514015) (lf 3195173)) (node (lf 106113677893777) (lf 140200686117023) (lf 16712016101) (lf 3285391))) (node (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 16040730831) (lf 7852564533)) (node (lf 47830433718291) (lf 12282388627) (lf 53332555816989) (lf 9445881518900173848766)) (node (lf 8117288054694580748428) (lf 16845889723) (lf 6913040483) (lf 3211569)) (node (lf 10773132750418941878276) (lf 12953575585) (lf 139104127590573) (lf 123154966773776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x234620e85310999 0xcde19b8665067d 0x1bba19fc2f70675 0x23561e288d38d66) (w 0xf4e1e983dd04ed 0x134a46bc64b0ddd 0x14ec46a48d98a6a 0x166432d859e91b7)) (q (w 0xf0c10d83248b33 0x1d743ba820104de 0x1c9c39687290e5e 0x19bc2df459f800e) (w 0x22405348dd8cca 0x5b2044c44300fe 0xc9a0b6c17f06f6 0x194c26748df8c9a))) (q (q (w 0x238e175832691c3 0x1afc37048e58226 0x1acc36a48e78d16 0x46c090800e91d3) (w 0x23b6069830a91d7 0x2362477c6530c8a 0x197c37048d9820a 0xf441ed827691e3)) (q (w 0xf6e2bf85ac87a3 0x2054479c4e51145 0x22442f988e691eb 0x1e9a47bc8971132) (w 0xe4441048f98fd2 0x9da47ec81311f7 0x138c44e48ff87da 0x240e1ef86fa9203)))) (q (q (q (w 0xcea482c3eb066d 0x21e2483c6a107d6 0x2162484c85b06a2 0x2426484834d06c2) (w 0x2044406834b1025 0x1a9c19d490b9212 0x243e32586ea921b 0xecc3774911899a)) (q (w 0x24560ee88249227 0x9da48bc753022d 0x3bc41449198406 0xb6e16d82769237) (w 0xa76150829d0649 0xc1a150c2eb0619 0x21aa183c30f0c8e 0x1cd43ab430f81de))) (q (q (w 0x1de43e687ac8e6b 0x9da3abc26f0876 0xe141ca891d8c36 0x2486072800e923f) (w 0x11ce23984771221 0x103223bc3a70675 0x1dea488c1d307be 0xcea3bdc26f0e72)) (q (w 0x8d419b49238d42 0x1632493c3d7124b 0x19e415049298ca2 0x246e074891a8543) (w 0x215e42b835110cd 0x215c1ae834710b1 0x1d6639c875890af 0xa0c13b492b822e))))) (q (q (q (q (w 0x137e26f889a8507 0x9da496c22f066d 0x1ae4377492f87c6 0x1de63bc826e9263) (w 0x1032499c65d0dc1 0xb74320493585c6 0x235c26749378bf6 0x49c08f800e9273)) (q (w 0x47c4758848823f 0x49e353833c823f 0x1b5249dc4271135 0x24fe33e893d8a0e) (w 0xff24a0c0f71241 0x18ea4a1c2bb033e 0xecc19249458c06 0x13d627a8560928f))) (q (q (w 0x25260cd81950906 0xc22364c6c90ce5 0x194c185494b8cfa 0x253e0d9880a929b) (w 0x183c21d88f90fb5 0xfea4a9c3b712a3 0x255e0d989558772 0x1cb24acc6bf0ded)) (q (w 0x1c3ba895b8fca 0xe241cd827692bb 0x1c4ad87a892bf 0xedc307495b8876) (w 0x1acc46986eb12c3 0x246648c831c92c7 0x1ea24b2c2eb0611 0x19242c549678fca)))) (q (q (q (w 0x25ae17b831c92d3 0x13e24b6c5330999 0x9da28bc15f0a2e 0xbac192496f85f2) (w 0xe2c1cf827692e3 0x1cde39c873692e7 0x1e9239cc2fb018d 0x1d421d87430fce)) (q (w 0xf84144827692eb 0x25de17b833f063a 0x9424bcc2fd0ce5 0xbf413b497b83ee) (w 0x25fe1d9897092fb 0x18e423d85fd0885 0xa1c31b49818c7e 0x7141fc42878c7e))) (q (q (w 0xa9c12c82408c6f 0x261634286ae9307 0xa9c4c3c6c704ed 0x120c31f82870dee) (w 0x1a5c26d842f08f6 0x26262dd85b7009a 0x14cc4c5c10b09a5 0x263e23d863e931b)) (q (w 0x9041538991885e 0xff24c9c04d069e 0x16dc23d863f0576 0x714026842f0b76) (w 0x16dc2dd89931116 0x264c12c89909327 0x136c2db85bb009a 0xe4c1e84993902a)))))) (q (q (q (q (q (w 0x265e0e6840d132b 0x26124ccc0f90291 0x264e2db86971326 0x1a4cdc4910aed) (w 0x1652396c72f0e5a 0x1164301472f8d06 0x65a4cec6390c7e 0x16c0a4499f82ba)) (q (w 0x268e25b86c89343 0x5124d2c77b0fc5 0x113c36849a781f2 0x26ae4be833a9353) (w 0x8cc13b49ad8476 0x26c61d386ec935f 0x25aa4aec95d04dd 0x1dd4137496b8692))) (q (q (w 0x26ce32485888eeb 0x9da3d4c7a90875 0xe1c13b49b58702 0xdf448c49b78732) (w 0x1b0c4bc49198cd6 0xa9c12c82770482 0x13e24bcc63f050e 0x1b142ab89b982be)) (q (w 0x26f61a4833e9377 0x20b22ffc5ff0b2d 0x1bba4dfc1c50372 0x1c9c00349c18c9a) (w 0x6e42b947278e52 0x270e1ec86f88e53 0x26f24e2c0f909a5 0x1c024e3c0f9074e)))) (q (q (q (w 0x15ca4e4c6c50aae 0x41c0a449cb8a52 0x273e0648144939b 0x210a4e8c6bf0df1) (w 0x136c21749d3820a 0x275e026893b13ab 0x275c4ecc4c51321 0x16dc2dd804d054e)) (q (w 0xdec14783a093af 0x19cc25e86e112e6 0x183c1d689a4897b 0x269637586ef0546) (w 0x16ec2db804d13b1 0x229c4aa884693b7 0x25e433484bd033a 0xcbc4e8832d0662))) (q (q (w 0x120c0e282bb0482 0x1314217848708f6 0xd2440a85b9009a 0x1abc02689d70482) (w 0x1a5c2dd86810b6e 0x10ba196c88b13b6 0x9644ec433188f6 0x1abc2dd804d065a)) (q (w 0x96634085b70d2e 0x964196c4db1135 0x12f6175832884b3 0xd3c4c184db1321) (w 0x13434b86af04b2 0x96634085bb0b6e 0x25b426989c711ad 0x1c5412c49558a66))))) (q (q (q (q (w 0x130c010800e84b3 0xc74134867105f6 0x25e64a08203050a 0x8244c1c4b5001d) (w 0x25bc4a0831d0ce6 0x11044db852712f2 0x246426d842f087a 0x16dc34b823306be)) (q (w 0x1344a086870b72 0x134432983289233 0x1b2c35686fe92df 0x110412c85bb0d2e) (w 0x1ab6026842f0906 0x25144bcc4170b35 0x19cc25a8991801e 0x1a5c18883170d5a))) (q (q (w 0x1a1c2dc85bb0b6e 0xab413a827104b2 0x10bc23d843d054e 0xbec4c84311809a) (w 0x11ec21e8941063a 0x2512356c687085e 0x19cc25a800f0422 0x1a1c217847b087a)) (q (w 0xa9c18886ad062a 0x16ec2dc825904e2 0x16e634b804d0b6e 0x1b2a356c65309a1) (w 0xc4435785b90e16 0x96434385b70d2e 0x134217844104ea 0x2554453431189b6)))) (q (q (q (w 0xdf41bb87011136 0x136c217848304ee 0xc44120896b0512 0x1a5c20d89411232) (w 0x9642dd804d0ace 0x14cc2b943118d0e 0x16e606a814a8b6f 0x2a248cc04d085d)) (q (w 0x193436a495580f2 0x211a4e3c30b1323 0xb8405449d7820a 0x276e391888a93b3) (w 0x130a12cc2591149 0x14cc45349dd8192 0x229a49dc93b13bf 0x1b5435989e18e16))) (q (q (w 0x19ca4f1c2590cfa 0x258a4f2c4b505fe 0x10ec3d387e90fb6 0x11942d088a71276) (w 0x278c28184fd0e16 0x56c063425984b2 0xbfc4b1c0e31277 0x96443549e3896a)) (q (w 0x1c0212cc9db0622 0x9644c9431187ca 0x29212cc04d13aa 0x139412c499380ce) (w 0x279e38a863e84b3 0x125a4f4c7191115 0x15ca4f5c7cd0f72 0x23e43e549ed834e))))))) (q (q (q (q (q (q (w 0x264a2a2c5450876 0x1b1c18847cb80ee 0x26615780988623 0x133247cc2c907f9) (w 0xe344da49938c96 0x27be14483a2936b 0x1aba4c4c989114d 0xff24f8c6870692)) (q (w 0x27844c449f3836e 0x150c1dc86ee9313 0x27d6328858a93c3 0x116431c49f7861a) (w 0x193c2d644598c7e 0xb544da49f989a2 0x22c05549fb881a 0x17542c085c293fb))) (q (q (w 0x2409c49ff8d2e 0x4bc0074a018016 0x281602d87fa9407 0x281e1c1839304ed) (w 0xcf23cbc7e90f2d 0x1d5a504c04b009a 0x16c2505c6070c12 0x13cc0b54a0d8c9e)) (q (w 0x284616b840c941f 0x284e20683d5140d 0x284c50ac2d7140d 0xa9c0928242942f) (w 0x171a50cc3390676 0xce250dc6050836 0x16d61ec86f90b6a 0x27be18e837713dd)))) (q (q (q (w 0x26d41e882a70819 0x22c15c4a1d871a 0x28741e882d5143f 0xce250ec38d136a) (w 0x19d44744a218476 0x283650684d09447 0x289635083d90671 0xa0a513c5cf1141)) (q (w 0x199c37c42838552 0x28ae34e85c71453 0x28b632d866f0639 0x26d239bc737000d) (w 0x195c4e14a2f85ae 0x8fc19e49c38cb2 0x10341ea89b49463 0x28d6045819a9467))) (q (q (w 0x24ba51bc37707e1 0x9d41d1492f87d2 0x1a44108831c9473 0x1be415883389477) (w 0x28f635086bf07d2 0xbdc19f82ad0679 0x29062bf85ae947f 0x28da521c6a51441)) (q (w 0xc7251bc33f147e 0x2409d4a458512 0x24bc19f413b8016 0x29262bf85b0948f) (w 0x28da525c6b313c1 0x291a4bbca3f12ee 0x1a8419f4a378d42 0x28f44af4a4787b2))))) (q (q (q (q (w 0x261c37c4a3d85ee 0x7641e8840c949b 0x29460248338949f 0x294e1ca838504ed) (w 0xe9613882750749 0x16f252ac66b0df1 0xf5c19b4a578b02 0x296e35986ec94b3)) (q (w 0x1bfc37d861b130d 0x10ec4b3879894bb 0xbdc091890692cf 0xc4447f8a5c94bf) (w 0x28ca530c69d0c26 0x199c2ce4a33945e 0xf9437d4a638dc2 0x1bfa532c98704ee))) (q (q (w 0x234a37ec6fd0cbe 0x11404c46ff8a86 0x26f634d89bc8133 0x27c24b5c68712d5) (w 0xd0c52349f18d36 0x297e1a38a5e948f 0x17fa493c131124d 0x76c3e545ff8d12)) (q (w 0x25e634789788f97 0x26b2531c68914c5 0x150423949ad8d4a 0x27b628389ec88e7) (w 0x28722dac6a10b69 0x1ccc0034a1d83aa 0x1cae39580068e67 0x9ba003c731000d)))) (q (q (q (w 0x1dcc13747318ee2 0x9be3bb826e8ee3 0xbd23b9c78905e9 0x1e9421d42f58f0e) (w 0x1e1e3d3843a8eef 0x10ea3c4c7ab0875 0x1ebc21d47a58f5a 0x1e9e3de84ae8877)) (q (w 0x1af2257c7bb095d 0x1fb435e47ab8fd6 0x1d9e3f387668d7b 0x1cc23d6c7e70fb1) (w 0x1f9c17a47318fce 0x1dde3f3877685eb 0x1d2a257c7e7095d 0x1fa43af474b8fd2))) (q (q (w 0x1ebe3f487c08ebf 0x1caa3ddc7e90fa1 0x1fa43b8472b8fd2 0x1e1e3f487868ee3) (w 0x1d3239fc7e50e7d 0x1f943b0474d8fca 0x1dae3f2876a8ec3 0x1e7a3ccc7e50f31)) (q (w 0x1f943b9479f8fca 0x1e9e3f287a68ee7 0x1d123cdc7df0f35 0x1f7c3c147458fbe) (w 0x1ede3ef87b68f07 0x9ba003c7df000d 0x1f7c3c4426f8fbe 0x1d463e687508f13)))))) (q (q (q (q (q (w 0x1ee23d0c7cd0f41 0x1f343e347b98f9a 0x1cce3e687328f7b 0x1e423d2c7cd0f49) (w 0x1e4c3b247918f26 0x1dbe3c9876e8ecb 0x1e123a0c7930e81 0xd2c49347858f26)) (q (w 0x1f064d683368f27 0x27da044c0090111 0x24a418447c783ee 0x174444f47cd83ee) (w 0xbbc176895c8fa3 0xc1c18581f50fb3 0x1f3633f87cc8fbf 0x1f96092811d001d))) (q (q (w 0x1f9e1d88113064d 0x8dc3f4c6a50b85 0x151c2a684428fd7 0x249e1e288e48fdb) (w 0x19ac3638a450745 0x26b6175830a9253 0xfe24fbc92f1245 0x113c3ab4a678772)) (q (w 0x162c2c6827d14d3 0x1bec15a83ee94d7 0xc72536c6bf12b2 0x1a3417b8a6f8412) (w 0x24a632c892894e3 0x29ce33a86771185 0x29d642383b110f5 0x29de33b867910dd)))) (q (q (q (w 0x103253cc3dd0819 0x294c16a8a7b87aa 0x29fe20784c294fb 0x1ac42e386050dd9) (w 0x1afc37d4a818cce 0x2a1607e872c9507 0x52a498c52d1261 0x8845204a8781a2)) (q (w 0x2a2e29785729513 0x145a546c0fd12b5 0x145e3608555096e 0xbec25c812d018d) (w 0x1d5225cc0e102b6 0xc9a547c119000e 0x2a4e07e8a9185e6 0xd0c09a83d70675))) (q (q (w 0x1dd254ac6a705ee 0x14b42b94a978436 0x2a6e34f8a829533 0xc9a54ec0fb0289) (w 0xf7c54d4a9f8ca6 0x1d3a550c7090aba 0x13fc54c4007800e 0x2a8e22e807e9533)) (q (w 0x16242c581f90821 0xa420c4aa58cee 0x3f40658144954f 0x2a9e22d8aa69553) (w 0xc92555c0cb0e65 0x87c1944aad8c9a 0x2ac63848a82955f 0x20aa559c3430675))))) (q (q (q (q (w 0x2ad60dc89bf152a 0x52255bc3bf0ddd 0x2a1255cc0550202 0x2aee1948a85820e) (w 0xc8417980db028d 0x1d3412981f91576 0x2af608183268643 0x6e40d68ab51049)) (q (w 0xf2c137878e956b 0x2b062bf822c957f 0x1512561c0250831 0x2b1651186d50d6a) (w 0x1c02563c6b70da9 0x4dc5014ac98d3e 0xa5414c86ec9407 0xa5414c86f09597))) (q (q (w 0x2b3e080895a959b 0x1540a4803704a5 0x17c43dd877e95a3 0x9f42258ad3859a) (w 0x1ddc3e785f095ab 0x2b6613e844b15af 0x222a56dc05904a5 0xe744df4add838a)) (q (w 0x9f456b4adf8722 0xa4c5568aca95af 0x183c3754aad852a 0x2b8e324857f15c3) (w 0xb34572c7310ef9 0x2ba600d858e95cf 0x1ec256fcadf1149 0xc92575c4970eee)))) (q (q (q (w 0x16242c786510492 0x17c613e85f095db 0x2bbe20887370f39 0xf9c50f4af18036) (w 0x2bce3828958943f 0x220c44486a30c26 0x2bde1f58a8295eb 0x2be60a4824d0651)) (q (w 0x163c57dc01b0295 0x41c39581f900b2 0x2a943288af901fa 0x1ecc3cb87bb0be2) (w 0x110a57ec677092e 0x19cc45086c1084e 0x162426b857d0afe 0x111422386a705ee))) (q (q (w 0x21ec56c84b1026a 0x1a3433b884715d6 0x4643ac843a95ff 0x8ec4af475995a2) (w 0x11a42948afe9603 0x2bb257fc52d0a76 0x2bac56c83b3088e 0x11a457f86771116)) (q (w 0xb244454aff8a5a 0x19cc30985829607 0x1a7c382895905ee 0x229c43d84b10d7e) (w 0x1dcc3ba4b058d1a 0x2c044654b0786e2 0x2c26158895e9603 0x2c0c57f85291609)))))))) (q (q (q (q (q (q (q (w 0x1bec1d38aec9617 0x1afc34f84470896 0x19dc4538afd0e0a 0xe445818aff1616) (w 0x15dc2b984690a52 0x183c3764adf95be 0xf641c68a5c95db 0x19442d84aff8e22)) (q (w 0x2b3e56785449617 0x222a56fcadf1149 0x714586cab5071e 0xa54149832a961f) (w 0x9f45638ae69623 0xa4c4c883249627 0x2c4e36c8b13052a 0x7140e18b0f0cee))) (q (q (w 0x2c5e2bf8654962b 0x17b436c4b198c1e 0x2b1633b8ac49637 0x14bc5754b1d88d2) (w 0x2c762bb8469163a 0x17ac22389b30da1 0x2c542bb8b1d163f 0x161c32a4b1d8cee)) (q (w 0x1e00380da9643 0x7e41298ac10b19 0x2bc43d28acf0eda 0x2b1429781030202) (w 0xafc0a581490162 0x288c58f8b1d00b6 0x2b7c58a857708d2 0x714589452f8cee)))) (q (q (q (w 0x14bc2b98b0f0386 0x221a297c67715be 0xe42d84ac195ea 0xa641498a40958b) (w 0x2b7e2bf858a959f 0x11d42d64af58cee 0x16457d4b1388de 0x524058873695f7)) (q (w 0x2c5612781f90296 0x162a562c0371589 0x2c44127865115aa 0x214a58ec14915f2) (w 0x111c2084b238aba 0x2c9622585f0888f 0x18fa591cb23119d 0x15fc2c44b278c26))) (q (q (w 0x2ba60fc8ae89653 0x1f5c3938b1515b5 0x257c44b4adb8f9e 0x1e5c2234b2b936a) (w 0x10e421b8496965b 0x2cbe1c88878886f 0x141406d4b31910e 0xb343bf874b0f0e)) (q (w 0x5240a582910162 0x9ec12781f91656 0x11442c7474b8606 0x32c2864b33889a) (w 0x1e2439687c5166b 0xf243764b378f52 0x2b2c166860f04d6 0x19243c787850fc2))))) (q (q (q (q (w 0x162c3c4843b0f4a 0x1d2c5998ad715ea 0x14dc274856b0cee 0x114c0ba89748e97) (w 0x7e45478035013e 0x2ccc3ac47858162 0x5240a580b10f0a 0x14dc3a5805b058a)) (q (w 0x15ac2b484e90a76 0x2dc257474b8cee 0x10e4286475989d6 0x19542bf860f086a) (w 0x1e163d681470eb2 0xcfc1a1839d112d 0xe9c1b8878501f2 0x1aec3d786ef0dd6))) (q (q (w 0xb34573877f0efa 0x2b34353827b049e 0x1ebe13e8ad28f0b 0xce409a83431089) (w 0x25d617b86a70682 0x1dfc1b980bd0e55 0x104205ec2cd15ce 0xf243c583738f2e)) (q (w 0x50c0a080bd04d6 0x864129805900aa 0x193c37783a712ea 0x162c2c786510c92) (w 0x2ad43c28b330f5e 0x2b340dc81ad0386 0x2c1c2358b18817b 0x1eb43ac86ef0dd6)))) (q (q (q (w 0x52c3be86bb0162 0x93c1668ae70292 0x50e566830304f6 0x11ac3078b2d0fb5) (w 0x163c3248afb0dd6 0x2b540a18af50b16 0x50e2ba8acd0cee 0x2cac51f83431605)) (q (w 0x16c0a480f90d4e 0x41c07e872a8f0b 0xb340a4877f12eb 0x2ad613d824f03f2) (w 0x194457d8a8d15f1 0x2ccc56b858b0b1e 0x5d403a4a8d95a2 0x1d0c041809f08a6))) (q (q (w 0x3f439587270e8e 0x2ad40a4814b020e 0x2a3413d824f03f2 0x15a4274853b0a6e) (w 0xc8419540838ad6 0xb343c08249049e 0xb343bf897504f6 0x1f6a0bac27b03f2)) (q (w 0x1042190c60f06e6 0x10e428687c50f36 0x9340a38ae90642 0xc8c12943218652) (w 0x1bbc37583210282 0x162c2c786510c92 0x5d459987af15ea 0x2ab433b81b90386)))))) (q (q (q (q (q (w 0x1f74235860e8283 0x192457d872d0dd6 0x162c2c78ad101fa 0x2b5455a8b1d15ea) (w 0x2a920bacaad0cee 0x1e743f18b2515c6 0x11241248b1515b6 0x2a3419189308643)) (q (w 0x2cc2190c32104a6 0x19dc1818141017a 0x20a05ec52f0ad6 0x20e33b874b155a) (w 0x5062ba81750285 0xc820a1c7851661 0x52c0588143020e 0x50402d84930292))) (q (q (w 0x19dc0418acd0aea 0x2b5a041c0bd0a5e 0x1d3c06d40bd88a2 0xeb43ab826f0a0a) (w 0x5240a580b107f2 0x714181824f03f2 0x14dc27482c3057a 0xeb43ed8aec8283)) (q (w 0x2bd432487570f0e 0x50433b8b330b16 0x14bc2748537017a 0x50604182c3057a) (w 0x17c40a1c77b0fad 0xc8627f80da82eb 0x11ac55286490dd5 0x1d3c3ce83210eae)))) (q (q (q (w 0xeb40ba826f0ef6 0x5240a580b107f2 0xaf4181824f03f2 0x7142ba84490586) (w 0x2f41d689308643 0x19244d2437382ea 0x19dc1b9858b15ea 0x19240ba858a86e7)) (q (w 0x11ac37886eb075a 0xc84224867706e6 0x71429781410aea 0x20e04182c3057a) (w 0xeb40a0c6bb0ddd 0x1c1438e88988643 0x2cdc54e873686e7 0x114e27485450876))) (q (q (w 0xbc43bf89750651 0x11e22a2cae7059a 0x1c444674425884a 0x1bf23a1c373112e) (w 0x232459187478c26 0x1f0c286474b919e 0x2bc420880cb0f32 0x1e161c8888a8f03)) (q (w 0x2bc42c647af914a 0x2be40a2865105e6 0x22923e1cb3315a2 0x15fc5624897960a) (w 0x1d2c1f5885292eb 0x1c14444474b919e 0xd043828b00951b 0xe9c54686a705ee))))) (q (q (q (q (w 0x12c42614a8d87f2 0x2b042ae8842953b 0x2c244e84aa59112 0xfe41d383411602) (w 0x2a94353874b05ee 0x2ad607c8a8f12ea 0x25d45468b23112d 0x225e05880f9151e)) (q (w 0x1dd4546c3ab07f1 0x2ad255ccab90e5a 0xaf40418ab9112e 0x52c05881f90586) (w 0x1ebc0e2824f0292 0x114e5998452912f 0x1eec20885f10b1d 0x1e5e24b87b30f2e))) (q (q (w 0x2ccc56884530aea 0x1eee0a480590cee 0x1f5456d87bd1669 0x10e43c0858f0be2) (w 0x51402c824d0f76 0x19dc5998ad10292 0x1e5e59987968f03 0x1da42f88af50459)) (q (w 0x2c439b872b0fae 0x15d23ddc2530296 0x229a229c4530f2e 0x2ad645287978e0a) (w 0x2a6c569c3a707f1 0x2b0455a874b114e 0x14a429c846f1492 0x2ae655c8a8e9537)))) (q (q (q (w 0xe9c4e88b090681 0x2ad43a588a707f2 0x3ec55286a705ee 0x15d42338a491572) (w 0x1eec12684531536 0x19dc5998ad10586 0xb2415e878101f2 0x1d9c1164453838a)) (q (w 0x16342f8857f0f9e 0x16457d82530b1e 0x225c5688b3308a6 0x714041852f0cee) (w 0x1dd2229c7af057a 0x1cb41fc874b8752 0x7e40a480fd020e 0x1d9e16182bd049e))) (q (q (w 0x1f5c2f88aef0b1d 0x15d23ddcb330e6e 0x143421c84e915fa 0x3442f887d50f7a) (w 0x16457d814b0b1e 0x2ccc3c080fd0f76 0x19dc229876715a2 0xb240e280830a5e)) (q (w 0x2ec0a340838f5e 0x161c32a84af0eb2 0x1df457383710da6 0x70c2b582cd11a6) (w 0x1acc56584fd0cee 0x124c570445384f6 0x1d4166809f0ad2 0x1d3c3d687450f06))))))) (q (q (q (q (q (q (w 0x36c01a89750e92 0x5240a580b1000e 0x9ec12781f908a6 0x1acc56585070a06) (w 0x4641df88d288a7 0x1e1c3b887350a6e 0x15fc11687690eda 0x2bec574858d04fa)) (q (w 0x5240a580b1000e 0x1acc565867704a6 0x11ac375456995a2 0x1b4a2c7c5370aea) (w 0xef446945f18bda 0x70c2b58b0d15ce 0x2bb23acc6b31596 0x5242b482210646))) (q (q (w 0x1f6c166805b04a6 0x163c3bb87870efa 0x140c18184530eb2 0x17c4565850709fa) (w 0xfe2229c6770d66 0x163c3ab8569875a 0x140c22981c50eb3 0x1acc2f88acb09fa)) (q (w 0x109421d44538cee 0x2a4c08387370f46 0xa6414b8b11159e 0x15ac5878545052a) (w 0x13f428181c30ada 0xa5e0fc824904f6 0x27e04f84930eed 0x1b4a212c6cf1641)))) (q (q (q (w 0xbdc55945459366 0x104421285448adb 0x27c166826d05ea 0x1e6c3a2878300ea) (w 0x1d3c0838035095e 0x2c406d80070e92 0xc0c14b81490296 0x141c33b84fd0a06)) (q (w 0xd60fc824f04f6 0x20bc450823b136d 0x1d643d82f70682 0xfe42a283710849) (w 0x1e6c28184110e62 0x36c3a4874f095e 0xaf40a4814b0162 0x93c0fc8035038a))) (q (q (w 0x19dc27e830304f6 0x2c400340358a0e 0x36e0e28ab8813f 0x1d6453869f00e9) (w 0x1d2136c029001d 0xfe203ac3f9074e 0xa5e3b8878b079a 0xa5c35b8b1700e9)) (q (w 0x36c05d80b901f6 0x71456886770a0e 0xeac08c40bb81f2 0x1da43b687710e6a) (w 0x16342bf822d07f2 0xc02c8afb04a6 0x71456886770176 0x211c09a80748007))))) (q (q (q (q (w 0x11b40c340758a0e 0x2a343ab85390aea 0x1d435b8b168177 0x2cc43d80bb052e) (w 0x16400380b7016a 0xc0c0018149028a 0x19dc28384fd0a06 0xc92001c1c515a2)) (q (w 0x1de412686510752 0x2bbc399814b0b1a 0x3f416182bd013e 0x94c19183f880eb) (w 0xc3e1807500b2 0x71415e82c315a2 0x19dc22985030606 0x14bc04180350a0e))) (q (q (w 0xd61c7882e8007 0x17c203ac5071116 0x1d204fc5ed12d2 0x227c29780830006) (w 0x20e11d83408007 0x94a059c0551399 0x9f436c40b58032 0x36e30987008177)) (q (w 0x3f60fc805904ad 0xc72126c00307f9 0x1d43d742978d26 0x3d42614075849a) (w 0xd456e424d8962 0x1d603a82cd8372 0x222a17ac3a70ddd 0xd021b8c00307fa)))) (q (q (q (w 0x2aa43964425826a 0x125c3da845390f6 0x15cc234805500b6 0x114c54b446d8aee) (w 0x95401b81f310f6 0x2b1c236814904ae 0x15dc07e8677163e 0x1a9c57f88a688a7)) (q (w 0x14a445284531446 0xc01a83910ae6 0x240a001c37100ea 0xd646788531646) (w 0xfea001c2cd0005 0x40c1944075876a 0xdc630c8958859b 0x114e046849d0151))) (q (q (w 0x123a236c6051361 0x23424e8615084e 0x149440244af8ab6 0xc44f452f8fe2) (w 0x1e943ea85ee8007 0x1b3e3f1860e8a8b 0xe44d87d10005 0x1d1615e82c30ef1)) (q (w 0x16fa3a7c3b707f5 0x2bfa3b3c6170476 0xc45147818d42 0xf363c783cc8007) (w 0x135a3c1c6670e01 0x864129479b8962 0x1ebe19087568f5b 0x1ed638883d314b9)))))) (q (q (q (q (q (w 0xb7c16b83d31499 0xbc419347bb8e22 0x201630286ea8f87 0x1712001c4db0005) (w 0x14ec2b948978c2e 0x1bdc33385be9207 0x26c62ec870b0c26 0x26ce37b86670b79)) (q (w 0x17644d8861304b2 0xfb452e49b18e16 0x14dc29687a8939b 0x229c2ae8846949b) (w 0x241e09a89069527 0x26d254bc4fb0ae5 0x75450e89fb056a 0x2a6e24a8576943b))) (q (q (w 0x9da552c5070ae5 0xf4a16fc2df05ae 0x19ac18e4aa98736 0x211c50e87fa9567) (w 0x2ae616c80a8956b 0x239a560c6b30dd5 0x2a2568c5f90a42 0x1be256ac2d90116)) (q (w 0x288256dc61b07da 0xc44d4a2187ce 0x2b7604280a28007 0xd24570c7031479) (w 0xb06160807495c7 0xc9a574cacf07f5 0x1062576c1030762 0x2c4c2ba4aef88b6)))) (q (q (q (w 0x2bee028826295f3 0x2bf61d782250649 0x1ccc54282270651 0x16b257fc7790eea) (w 0x2be4580c46b08ce 0x2c0e03b800e95f3 0xce2582c2c707f9 0x141c4174b07845e)) (q (w 0x7fe13f81fe9613 0x16fa586c64b0da9 0x1a5437185bd1312 0x1f3e3e785ee9313) (w 0x2a4055801d00fd 0x1fe35089d0803b 0x1b82587c71b0dc1 0xb7c53d4b138be6))) (q (q (w 0x28c258ac38514a6 0x184c3dd4a318d4a 0x17d43204b178d3a 0x2c7648f89d09633) (w 0xcda58fc53b13d9 0x1c244e84b218472 0x2c5638e8b14964b 0x852595c7111221)) (q (w 0x165a596c31d148a 0x1aba598c5f7041e 0x17643574b358d2e 0x9642df4b398d2e) (w 0x14d42ba42598b7a 0x16042cb4b3b8366 0x2cfe2ef86ae967b 0x16043974b418e16))))) (q (q (q (q (w 0xa9c0514b438baa 0x4c40074b458116 0x27fa5a4c12b168f 0x29444de49ff847e) (w 0x2cfa528c2f70d36 0x2aa458e4b3f8e2a 0x188452a8a249553 0x1241214b4b8476)) (q (w 0x17542c08258969b 0x11cc23c4b4f8d2e 0x17cc4788b3e88e7 0x1a5454144798d06) (w 0x2d46153824291e3 0x5fa53ec1e914f9 0x15ca0c8c18b0322 0xff25a9c4fd0a56))) (q (q (w 0x42c26840bb8176 0x2d5e0dc857696ab 0x6e45acc0d30289 0x2d760e2814496b7) (w 0x66a5afc61b0df9 0x2d8e37e8b61856e 0x1c6c5b2c4a50af5 0x1a7430986f696cf)) (q (w 0x2dae2a686fc96d3 0x154437e4b6d8c32 0x18642af86fc96df 0x2dce35f8ada96e3) (w 0x55a5bac2eb1579 0x23c25bbc1d100da 0x1a0c5a048f18e06 0x2de635989129683)))) (q (q (q (w 0x165a5bdc13309ad 0x14cc5bc4b7d8be6 0xbac33e830a96ff 0x1941b082669703) (w 0x10a621484d69707 0x15ca5c2c4910add 0x1a245894b87835a 0x2e260db83f89627)) (q (w 0x2e2e1d881ab07f1 0xfda5c6c2e30c81 0x1b1427c4b8f8766 0x11fc37e4b918a8e) (w 0x12cc5c84b9388fa 0xbac1d98326972b 0x128c03d80ac972f 0x1a1c1ad86ae9733))) (q (q (w 0xbac33c88ec9737 0x2dce3828b72973b 0xfe25cfc61d0c71 0x14d42b94ba1837e) (w 0x2e965c9863c9747 0xd0259fc683167d 0x1c143704ba78d4e 0x2ea634486bf0be6)) (q (w 0x1aba5d5c29f0c21 0x239a5d6c6810e2a 0xcf25d7c51b0e0e 0x3bc14b4bb1846e) (w 0x2ece174830a852f 0x2eb2533c1a514cd 0x1a4418e4bb58bb2 0x37418e4bb785ee))))))))) (q (q (q (q (q (q (q (q (w 0xdc25dcc6910416 0x1dac11643718a9a 0x31e0b080c6845b 0x58635083eb0681) (w 0x26da5ddc8e10651 0x1ec0bf4bbd85b2 0xb3c16d4bbf8a3e 0x185c169863885b7)) (q (w 0xb4c1334bc192e6 0x1a9419c4bc38466 0x2f1e34e85bc978b 0x16fc2e086a3085d) (w 0x1144274843a9793 0x184c34e85c49797 0xef41e18756979b 0x2f460148212979f))) (q (q (w 0x199c2cb872f0512 0x2f4e38a85f30dc2 0x8a25eac39d1059 0x2f5e2d685b1053e) (w 0xc725ecc5810fd5 0x1a1417b834901ea 0x253e0e2894e97b7 0x1ce625a80e50e71)) (q (w 0xc9a03fc92f00fd 0x9da5eec10b11c2 0x2f7e370828f06ee 0x30606083130601) (w 0xc2a189c1a116b1 0x1acc49e47d98fb2 0x1806300859c97c3 0x8025ecc5d717b1)))) (q (q (q (w 0x1ccc3b08115155e 0x1b625f1c7790eea 0x13425f2c30904fe 0x2f9e08a83290076) (w 0x24e25f4c4670845 0x24e25f5c3b30a66 0x2c1a5f6c5430772 0x13ec5114bef87aa)) (q (w 0x2fc634980ef0986 0x29be34980f714dd 0x2fb2223c967088d 0x14a42674967820a) (w 0x2fce3cf87dc97db 0x52a487c90f099d 0x1a744e84bf580b6 0x2420c4bf78c26))) (q (q (w 0x181429486fc97f3 0x2ff638586ae97f7 0x19a426b4bff8bca 0x14cc3754c018e02) (w 0x1c345cd4c038d66 0x225e11988969737 0x2f262e0847b1791 0x2842602c1b50295)) (q (w 0x301e1c689b507a6 0x10ba49ac3d91269 0x134a604c5bf090a 0x184c4c44c0b827e) (w 0x303e2608b42981b 0x1432608c6690985 0x7142b94c138892 0x25b260bc533182b))))) (q (q (q (q (w 0x30662c784670c96 0x243a60dc4910ae9 0x3e433784d31436 0x14cc35283370672) (w 0x1abc32d8988983b 0x262638585d90c26 0x303260fc1c507f9 0x127c3204c0d8bb2)) (q (w 0xd245284c218bf2 0x2fde3828bf694a3 0x26225cdc6951735 0xd1453849898d3a) (w 0x936349824c94e3 0x2902524c5cb1491 0x172c4ba4c238b96 0x26c634e89b092eb))) (q (q (w 0x288212cc69704b1 0x1c5423c4a218d4a 0x2f0e2ed8bc288f3 0x2ee25dfc1e1177d) (w 0x176c44b4bb986ba 0x24a635f8928912f 0xb0257ac5cb15e9 0x19f45f042c1835e)) (q (w 0x23de3a188f697c3 0x2c32519c3431465 0x1c4460346458c8a 0x2d2e3528b4a961b) (w 0x2f4a53ec71f14f9 0x19fc3e34bd38d06 0x2a0632f8a808f8f 0x36a04fc27b013d)))) (q (q (q (w 0x1c4455440db8d3a 0x2c763848b1c9553 0x17125e0c5db1781 0x2d022e0c5c10cc2) (w 0xbec5dc45c58d2a 0x2a262e68a889683 0x2d2a5dcc6791359 0x177c5e94b4b87d2)) (q (w 0x27e33d809e97a7 0x301e2e785d1117d 0x1632612c1f70541 0x309e2bf81f70cfe) (w 0x2172068c0d11555 0x281440a4aab944e 0x30ae2e58c269853 0x1042616c6790615))) (q (q (w 0x104200bc017089e 0xc32617c7a90f32 0x1541294c3183fa 0x1c1c4ac4c338446) (w 0x2d963878b64986b 0x30de34d83530d5d 0x2eb261cc2210651 0x1ee43ea4c3b8bca)) (q (w 0x12b407f84d0987b 0x31062f28c36987f 0x3a57bc6a115ed 0x42c0a34c4380ca) (w 0x1afc3508672988b 0x31260188228988f 0xca2625c0ff099d 0x2eea626c10f05e6)))))) (q (q (q (q (q (w 0x141c4814c4f8216 0x229441788a7108e 0xac4628c6f91207 0x101c205825f136a) (w 0x1ac0cf81d307fe 0xe3c1c8866b0cca 0x314e1ac8a6f0412 0x22ba62ac2db0819)) (q (w 0x141c51185730a66 0x288c4014c57905e 0x20bc62b8507037a 0x91456a88a7114a) (w 0x9a438885db0c66 0x2462a840904be 0x4ec1c783910412 0x315e2838a228c67))) (q (q (w 0x4ec1e882f90c65 0x18ce1c68a6f05ee 0x13cc4da82af0331 0x130c230852709de) (w 0x102412f8633004a 0xbe4338869318aa 0x29bc17b813b07a2 0x8241c68391071e)) (q (w 0x139444e8c5302ae 0xd64077806b09ba 0x102629384c28277 0x3c02482e304bd) (w 0x1186349831d05f6 0x13c4293c4190985 0x1a4c58686cb087e 0x1aa2278c3810722)))) (q (q (q (w 0x176c2788673161a 0x14d445944f18d26 0x14cc42a46338a76 0x13c2319c6331092) (w 0xe0416d4315862a 0x160c5e189b489e3 0x1242788b83062a 0x11840a684dd024a)) (q (w 0xd6409d84e5029e 0x69c481431581de 0xe444178847161a 0x3c08d8461871e) (w 0xd6409d814d062a 0x3c0908460862b 0x4ec1ac8315096a 0xb6c12f4315829a))) (q (q (w 0x2d04105800f0092 0x4ec1ac814f062a 0x8c44da43158702 0x1940ab840704be) (w 0x2d041058407801e 0xc5409d835901de 0xc7417d840688c3 0x4ec1ac80ef0d26)) (q (w 0xe3c1c88c50880f 0x16cc242842c89e3 0x2e0c27882b7009e 0x198c334800f0462) (w 0x1874216804e89e3 0x13bc293404f856e 0x240a216c563087e 0xae4049842d0dfa))))) (q (q (q (q (w 0xe3c1c88693009e 0x13c40078bc30462 0x4ec16d89b509ba 0x74c0cf84610702) (w 0xd640ab840b07fe 0x149a027c0ef062a 0x1ce40b4843f09e6 0x74c0278093896a)) (q (w 0xd64077869302ae 0xc541c783810276 0x1a4c049404f88c2 0x5a620c84088127) (w 0x102637a86f30ce5 0x1c4431d856116c1 0x103422f84570817 0x102a216c43d06b2))) (q (q (w 0x10b4261845b08aa 0xf442068169087a 0x12d439c809302c6 0x54c12e8065001e) (w 0x101c4da82db009e 0xe041c7831508c2 0x3bc349838d0722 0x13e26e813b06b2)) (q (w 0x2292049c6210e01 0xf1449c40ef91a6 0x227209dc1130a86 0x6f4412404f809e) (w 0x6c43f841538fe6 0x25620a9c153034e 0x147c2bd41638e06 0x7045824169893e)))) (q (q (q (w 0x1ae429e86ea84bb 0x4142a1890e862b 0x41429f84ce880f 0x10b646f86ec8817) (w 0x1d5a22fc7a30845 0x110a230c53d0a82 0x2bda277c4a10936 0x19b426144f18e0e)) (q (w 0x6ac0a444f38cb6 0x11242b9451f820a 0x1244320453f8aea 0x139440b45b38576) (w 0xb1c24b466d89b6 0x1aa63c387570f66 0x8aa365c7151881 0x220a379c7330eda))) (q (q (w 0x1f1237ac8810b96 0x1e2660987878f12 0x1ece1dc81b307f1 0x1f162ba853f0d51) (w 0x2044410869b1759 0x2d8646e833c9207 0x160411b85d70b7d 0x1cee393873a9707)) (q (w 0x1ccc3b14c5180be 0x1dac1144c538402 0x1a540b14c598eea 0x1b2e34086ca82c7) (w 0xfe41fe83a90e89 0x31760df8aa498b7 0x317e19486510b5d 0x318611283c312e1))))))) (q (q (q (q (q (q (w 0x318e133801f04c1 0x1b82499c66b1265 0x319635f89d10cae 0x28fa633c9af0b81) (w 0x1efc2854c69868e 0x646294c6b8eee 0x21da629c3090616 0x1b5432686b30616)) (q (w 0x245e395891698db 0x31be13882750741 0x31c6298852b0f51 0xcdc4fb822f12f9) (w 0x3ac1a38a3a92fb 0x31d6497870098e7 0x29ba5d8c6a51761 0x42c1934a6f868a))) (q (q (w 0x4142674c7785d6 0x1a945c14c798a86 0x31ee29988d29707 0x16fa63ec041085d) (w 0x175c2cb4c7f8ba6 0x1ea43cf84228baf 0x2dee2158b7a9903 0x522641c22112e1)) (q (w 0x1a5437c4c858352 0x884627470d8e1a 0xce45a6833a990f 0x322602d8254969b) (w 0x1be2645c6e90655 0x106c2e04c8d8d3a 0x117e39b845e991f 0x2712648c6b30da1)))) (q (q (q (w 0x171c4e2c3410836 0x194c5aa4c938d4a 0x325e0858c958652 0x2f462cb8bd10b29) (w 0x133a64cc4ad0ca9 0x1a745924c9b821e 0x327628e857a964b 0x2d5264fc9c10649)) (q (w 0xcda54fc10b153e 0xcaa650c3510246 0x197419c4ca38996 0x8845858946994b) (w 0xe9c07c8340994f 0x17639d805c9953 0x1cee20f81151419 0xcaa506c1c507f5))) (q (q (w 0x328c64f4cab8442 0x328e11083b3194e 0x282a656c6b30da5 0x7bc1834caf89fa) (w 0x7dc33f83089963 0x32d602384309967 0x2bfa65bc3a718ed 0x32ee06a8cb9819a)) (q (w 0x1622013c0270425 0x256a0ffc58d03fe 0xbb41844cbd819a 0x14dc30386ea997f) (w 0x330e4ba87329983 0x12d417f812b12c5 0x88c20f8a4892c7 0x331614f877a8447))))) (q (q (q (q (w 0x331e0a580590e65 0x33263ba821f0e59 0x332e07f81090e6d 0x1b4a666c0590e59) (w 0xd1419f4ccf8d6e 0x3346025842e867f 0x1032394c5070e51 0xc464a4cd38696)) (q (w 0x1da266ac10b0066 0x1de266bc22b0ee2 0x334a66cc3b7075a 0x8641954cd387ae) (w 0x3376252863c99b7 0x1f9a66fc6490b5d 0x338629a811311c2 0x2a6a671c52b0ead))) (q (q (w 0x14ac21d4a9b8a06 0x1cee113873a99cb 0x16be14d82a30b5d 0xfdc4b882490611) (w 0xb04249875699cf 0x33a60fb89648583 0x51a675c2ff1275 0x952676c0550212)) (q (w 0x33be21180330076 0x512278c55109e1 0x33ce0d58cf1820a 0x134267ac1150e6d) (w 0x33de6658737083e 0x66c02282af0485 0x33e60e7816107d6 0x20ac41e81611049)))) (q (q (q (w 0x2924238861099f7 0x33fe276865499fb 0x2b0267cc55119f1 0x15042668d0188e2) (w 0x34162a88b649a07 0xfac683c70f0df9 0x342e1f58bf69a13 0x22625eac39117a9)) (q (w 0x223c43c884509e2 0x343e01d82529a1b 0xcaa688c5a90ca9 0x34562168d138b56) (w 0xc1a68bc39314b9 0x297c4254d1983f6 0x21ec52f88469a37 0x346e68d887e9a3b))) (q (q (w 0x203a116c22d0ee9 0x8fc2e148fb91f6 0x1ac417a833a9a3f 0xf5413b4d218cbe) (w 0x349619d8d23879e 0x95a05ac0130169 0x1dd2693c0130032 0x7c418342bf857e)) (q (w 0x2ade35d8ab69a53 0xc1a695c6b90875 0x7c42cf4d2d83ee 0x2f1a2cfc1f705d6) (w 0x34be2e986130b02 0x21e2698c6a10681 0xafa699c82b072e 0xed43ba42bf858a)))))) (q (q (q (q (q (w 0x1b7c2ce42c58756 0x19343684d358d12 0x34e602282429a6f 0x34ee2f98cb114c5) (w 0x94a687c0331a1d 0x343c2688037005e 0x1c6c38e888e9a1f 0x1a841ec8ab09a7b)) (q (w 0x21e457b88449563 0x35063098c8c9a7f 0x1a742c0861318fd 0x1a841ec86fa98ff) (w 0x346e68d88189a87 0x219c43486bf1a85 0x199c2ca4d4590ee 0x21a43848d449a8f))) (q (q (w 0x188461a4d4590ee 0x174c2ca4c358d3a 0x2a460878a909a93 0x35226a5c2210845) (w 0x2c448b4d498b02 0x21b468d88bc9a9b 0x353e09883369a37 0x20ac4128a5f1079)) (q (w 0x354e1d787789aa3 0x287a43acd4510e9 0x287e11d82d90c2e 0x18fa6a2c2e319a5) (w 0xe341e94d558c0a 0x81c2fb85969aaf 0x17dc2cc4d598bc2 0x25f26adc5e1040e)))) (q (q (q (w 0x29726aec12307d6 0xb6a6afc6a1125e 0x21044888d61870a 0x31526b1c3610e12) (w 0x1c241ca838507a6 0x24560e989149acb 0xe1452982db14f5 0x359e1f68b5e94f7)) (q (w 0x2b145eb4d6992be 0xae03b802a958b 0x1b546b5c64d0611 0x35be0e087f09adb) (w 0x16326b8c7051ad1 0xfb45414d738afe 0x2d8e1f68b629aeb 0x24e34e83ed0125))) (q (q (w 0x26da583c92f160d 0x6bc3f74d7787d2 0x25cc16880a2835f 0x35e603b817f031e) (w 0x5226bdc08b0145 0x4944924d7d80a6 0xb4c16e8276924b 0xc4e08283129aff)) (q (w 0x36060e781e31089 0x210a3aec75d0401 0x6840a24d8383b2 0xf8413b4d85820a) (w 0x358466943e187ce 0x23ee47d881299a7 0x2a0c4e884890ac5 0x25f6497897c9ac3))))) (q (q (q (q (w 0x361e2ab855f0885 0x257c6bf861b0c79 0x17e437084570712 0x35c222bc68d0d7e) (w 0x1c1422b868d9b0e 0xa1e143892e88af 0x202407080f1001d 0x3c60fd830881c3)) (q (w 0x18e26c4c2ff1761 0x362e2ed861305ba 0x36365d8866f0fd5 0x2a446c7c29b0455) (w 0x17a42c54d91989a 0x365611b8bc49b27 0x3a6c1cd8310fd 0x2d2419b4d978256))) (q (q (w 0x29c44af822f07ce 0x366611a8d4e94e3 0x334e38f81d919a5 0xe541c282db149d) (w 0x8c4032825e9b37 0x99c2f082169b3b 0x1a946344d9f84be 0x368e1f3892c9b43)) (q (w 0xc226d2c6270b81 0x12642bd4da784fe 0x285a6d5c71b1b53 0x267c13b4dad8e4a) (w 0x2b2c1fb499f87c2 0x36362ed8d8c9b5f 0x17842f986891a8d 0x85c1304d479626)))) (q (q (q (w 0xe5c4174db198c6 0x36d644588a51b67 0x284e50982cf140d 0x30262ee8c090b85) (w 0xbdc5228d2512ed 0x2fbe5f789b49a4b 0x2fba6dbc95f13dd 0x31f41334bef85ee)) (q (w 0x121413b82dd1b73 0x177446e87eb056a 0xcf417e866f066e 0x9e43ab4dbb8d36) (w 0x2cd62ee8b349b7b 0x33422ffc2070bfd 0x185c2df4dbf8c2a 0x370e08581449b83))) (q (q (w 0x36aa6e2c54f0885 0x187431e4dc78a9e 0x257c36f82d31b93 0x37362ab84429b97) (w 0x165a6e7c71b1625 0x257a6e8c5f30bc2 0x374e1328269054e 0xc744af86651ae9)) (q (w 0x19941c4839114da 0x82c6e94d75863a 0x375620e84d29ba7 0x21a26ebc009042d) (w 0x1bb26ecc829072e 0xc43794ddb853e 0x27364e68a649bbb 0x310a6efc1e31425)))))))) (q (q (q (q (q (q (q (w 0x2d042f08dd300d6 0x2ffe34a8bfe9683 0x23742428d7f1b71 0x8dc5d88d8d05fa) (w 0x310e1db8dae9763 0x37526d7c6050b81 0x56c0074db98a82 0x302611b8c089ba7)) (q (w 0x16c26f0c1c7092d 0xa9c1224de38062 0x379e0a185ee9bcb 0xd026f4c72d0589) (w 0xd2c6ef4deb87ce 0x302634d8c089bbf 0x37b62f18683186d 0x1aba6f7c15f02fd))) (q (q (w 0x178e2f18df18d06 0x256e20f841d12b5 0x36ba6f9c22712b9 0x1ccc66c4daf8836) (w 0x37de21785c69beb 0x27426a9c3a91aa5 0x37e634e862107da 0xe541c283d118a9)) (q (w 0x15c6654c5583a6 0x37f602b85b89bf7 0xbf46ffcdc104ed 0x1a941f083410cde) (w 0x380e00a83069c03 0x1b447580e71af1 0x35e644b897281cf 0x167a702c1cb0145)))) (q (q (q (w 0x11ec2bd459f83ea 0x11c2174e078906 0x382e31487ba9c13 0x1afc37c84891505) (w 0x26860e189a09c1b 0x1f7a5fac1c317e9 0x1a245be4e0f9a52 0x384617e8bc496fb)) (q (w 0x2c92709c2db04cd 0x294c1ca83d30c42 0x385601e806e964b 0x4146c14e1798c6) (w 0x8bc6d84d838216 0xa447074db18696 0x165c1448bd09c33 0x17cc70ec5811c37))) (q (q (w 0x362e2fd8d8a9c3f 0x228a710c3e504ed 0xa1431c4e238bb2 0xb644fe4e258bf6) (w 0x3804098842e93fb 0x73c11d8dc70b82 0x1a945b04e2792e6 0x38a6153863896c3)) (q (w 0xe7c715c61b00fd 0x173456f4e2d92e6 0x38a61588e2895bf 0x17cc34486611c35) (w 0x6dc4194e1b8bbe 0x38c610c8dae9c5f 0x9da1f2c3e511fd 0x23fe33386c30ece))))) (q (q (q (q (w 0x25cc1cf86171c4d 0x38ce1f0819a9c4f 0x25ca59ec5d31679 0x170271ac07f0c42) (w 0x188403f432f865e 0x38e61f087c09c6f 0xc2271dc4930ae9 0x1540a44e3d8b3e)) (q (w 0x39066fc89729c7f 0x37aa721c3770741 0xa242ce4deb8476 0x391e03d84629c8b) (w 0x37aa724c1f10611 0xadc6fb4deb8d4a 0x2a8a15bc0950122 0xbdc5374aa3804a))) (q (q (w 0x31ce17b8c7294df 0x2bc2492c3511249 0x1c1c1b84df7889a 0x309e2e68c2686e3) (w 0x3242610c71b1841 0x75c6824c918cea 0x37463448dd09a0b 0x5d23b3c6a50ecd)) (q (w 0x19f436a417584fa 0x102e255840a9c97 0x31d2618c67f1861 0x19fc0784c758d42) (w 0x2fbe1ab8bee81e3 0x36b26aec3511ab9 0x1c4449a4dad83c6 0x284e1a58a12926b)))) (q (q (q (w 0x1b62726c67d0da5 0xd8462a4e4f8cfa 0x29ee1a58a7a98ab 0x38b25a0c35d1681) (w 0x19f45f24e2d8e0a 0x39461a28a3c97cb 0x1b5215bc2af056d 0x19ac6904e538cea)) (q (w 0x345e1ef8d169a43 0x2ec26c8c0051b21 0x72c0734bb18bb6 0x24d61a5893481cf) (w 0x366a538c34514e1 0x1c4468b4d9b8e3e 0x2ed634b8bb49a2f 0x30d65418c3517bd))) (q (q (w 0x39560338061001d 0x320a72bc20b1ba1 0x19ac1a04e59874e 0x15246e24e5b8cbe) (w 0x1c145b189729b8b 0x39766b3897296c7 0x2f645d8848519a1 0x28d44cf4bd99706)) (q (w 0x2fcc307499f87c2 0x2fce2a88d70946b 0x33463828df912bd 0x51251ec3471479) (w 0x57c0cb4df9836e 0x39861a68b149cbf 0x398e0df81c51011 0x1a544238b7312bd)))))) (q (q (q (q (q (w 0x2f7c154863e9ccb 0x39a61bb83ee9ccf 0x2132735c7d110b9 0x218a736c83f0ba2) (w 0x218660388610b96 0x301e42f85cf116d 0x25b464f8e310de1 0x39c61d98e6f8a66)) (q (w 0xcea739c65f1b81 0x24ba73ac6610cde 0x362e3828bf71b16 0x39de46285cb1195) (w 0x18141a083a70de1 0x3e42e185c10cde 0x1a944b684cf0836 0x17cc5e04e798a66))) (q (q (w 0x168c2664e7b8e36 0x232c71688369cfb 0x3a062e588a09cff 0x31f46334e83913e) (w 0x2f0e13a86171786 0x24ba742c54108bd 0x1c145fb86131c4a 0x2174696889e9d0f)) (q (w 0x163c4a94e8990d6 0x22724a9c8d70dd6 0x3a364518e8b89c2 0x1ffc4198a1f12e5) (w 0xbbc1864a1f9096 0x1ccc6948cd89d1f 0x16402a8e8f141a 0x3a4e07f81449d23)))) (q (q (q (w 0x51249dc4b51275 0x7f43ec4e958212 0x3a5e33f8d19060e 0x1e945f484eb0999) (w 0x4242674be98f42 0x1e945f484eb1d33 0x3a6e66c83f897d3 0x390274ec525105d)) (q (w 0x303c5e94e9f8e06 0x387a607ce890be6 0x303c4514e1f8ba6 0x144c2908442981f) (w 0x3a8630b863e9d13 0x93e1fe824f060d 0x294a751c28f11cd 0x2342214e199c32))) (q (q (w 0x3a9e60c85749d4b 0x3a8a754c2e90681 0x2da44978529152e 0x139a54bc6bf17ee) (w 0x3ab63558eab898a 0x8ec7544eaf8ace 0xe54529830b1a46 0x8ec13b4ea98d4a)) (q (w 0x3ace7578c0e9d63 0x222a3a7c2bd0e9d 0x11da75ac14b049e 0x146c14783f91266) (w 0x216c41f885f1c72 0xdbc07c81051d6a 0x22f223bc6ab0d4a 0x34f275ac71b0e0a))))) (q (q (q (q (w 0x93e23b814b049e 0x11dc127871b10bd 0x21ec4358c0f1d66 0xaf43ec424f828a) (w 0x7d419d83a707ee 0x34a4185830705d2 0x224223bc6790d4a 0x1a2c23b8d2d1c3e)) (q (w 0x38e223bc6ab06de 0x33b423b4eb7873e 0x20a223bcc0f01f2 0x21040db8e39073e) (w 0x3e4082847710d2 0x93c60786ab06de 0x3ae6679888a88ef 0xbbc4708e8509a1))) (q (q (w 0x13c4453830b0ca6 0x211c44e86790b42 0x1646768eb31d72 0x11de6078477028e) (w 0x1344742c46f08bd 0x3ae632982ef11c2 0x11dc4354ebb8616 0x63c27780a488ef)) (q (w 0x3cc028817f02be 0x3e45a4814700ee 0x20fc3fa88271d6e 0x33cc0e081b70a36) (w 0x3acc23b885b10be 0x67c60786ab06de 0x66a0c7c87b049e 0x10442c6424f811a)))) (q (q (q (w 0x11f405544778ca2 0x3aa2277c08d0336 0x3aa633c87f581f2 0x3aa40a380591d75) (w 0x21ac67685a10cf2 0x3aa60c78c0f10ba 0x219c67686791c31 0x303c0c78ea910b2)) (q (w 0x177461b418f902a 0x8dc1a98dba981f 0x302402587ea986f 0xa2c10b4c098bba) (w 0xf3210bc26118c6 0x2b4c1a043cd84de 0xc2c17489a71b77 0x23042c08dd09d53))) (q (q (w 0x22540e28ea90cfe 0x8dc352868b181e 0x9da6e8c30703de 0x2f141bb8eb38552) (w 0x98460482850cde 0x8dc2ee8353186e 0x8dc3528ea89813 0x16042eb4c37838a)) (q (w 0x225461b867f1182 0x7bc6e886dd1812 0x63c34584c5060e 0x175c36588b88baf) (w 0x1b2c43945d7831e 0x175e43d818f0bae 0x1a2c4518717181d 0x1b7427088848dbb))))))) (q (q (q (q (q (q (w 0x294a2ebc18f0bae 0xb8c5ec83951b62 0x1b7626285db0696 0x1c5e1b187191669) (w 0x1a2c2eb86dd110a 0x32a41fc45d7831e 0x2bea36ec1b71bf2 0x1c661fe814b0576)) (q (w 0x1c640e281c1143d 0xc1c17481ef0dba 0x8dc35286790616 0x24dc4d38e0090e7) (w 0x71429985750922 0x8dc439886d10ee 0x39e249bc1811b16 0x223c44c8679129a))) (q (q (w 0x33cc439494d90d2 0x21040e28cf090e7 0x253449b887310da 0x1c6249bc2371b16) (w 0x2ecc36e47199962 0x192c2558952929b 0x714299853f1cf2 0x1c14439886d10ee)) (q (w 0x175c49b82370b42 0x23744e24873831e 0x1bac1d386050b82 0x14cc73c864b11ae) (w 0x8dc1b989538d4a 0x175c49b8873111e 0x8dc38c4373831e 0x21ce3338bde8e33)))) (q (q (q (w 0x16fc3f5848518f9 0xfdc15d826310e6 0x1a941a08deb074e 0x18ac2e047eb846e) (w 0x14a420d82630af6 0x51c47084d100a2 0x2e0c426462b8ca6 0xfdc56582b51d2e)) (q (w 0xe9c1bb885507e2 0x3e408483410fd6 0xba432681ef0c56 0x33cc262830b060e) (w 0x1c6c35282370a36 0xfc633c8719033e 0x1b84412828f1c69 0xfc435f870709e2))) (q (q (w 0x19e4679894d0a36 0xfc643582370d4a 0x38041a0846d1c49 0x67c315446d8d4a) (w 0x7bc23680f9028a 0xc2c18382e90c9a 0x60468682370e36 0x11b633c851b0ace)) (q (w 0x13c64b98ea31c6d 0x134a315c51b0e0e 0x101c2a18605191e 0xc4c416862b1132) (w 0x21a42368845020a 0x63c11b85d707e2 0x3a5a1b9c68b06e6 0x176c0c743f1876e))))) (q (q (q (q (w 0x1fd40a2437386e6 0x11b653d819f0cf2 0x366c2368cf11081 0x1c7c53d819f0696) (w 0x11b638e846c8c57 0x11b4436895310ed 0x176c592862b046e 0x63e2eb818f06e6)) (q (w 0x30d21b9c5211b0d 0x1afc34e87070aa2 0x20540c7887a88db 0x8dc2ed8952831f) (w 0x18ae176830a8baf 0xe9c2e3866f1789 0x243c46b841b0c0a 0x1c6635284cf09a6))) (q (q (w 0x10b43028c8f153d 0x1fae0858cdb0216 0x243a3fac4ad0de5 0x21ce4c68bbb1c62) (w 0x24de0c78bb910d5 0x2e5a4a6c4e11129 0xf0c3fa49c58216 0x42c5ee8bbb099e)) (q (w 0x2bee6d7890e8feb 0x1384428846d1199 0x25343458cf30a36 0x212c74f88bc88db) (w 0x37e45ae88331172 0xff24a6c10b19e6 0x63a5c1c30704f6 0x11b44a64bb3938a)))) (q (q (q (w 0x11b60c789371766 0x21ce299810b10e5 0x2cd2236c46d1115 0x1a2c38f88a306c6) (w 0x6e41cb88388e3f 0x1c7c45c810b028a 0x24dc345846d0e2e 0x228a236c86b031e)) (q (w 0x63c18f8365176a 0x3a32236c46d126e 0x36ca38fc567126e 0x22740a289378372) (w 0x1c7c236818f0216 0x11b62ed8e70831f 0x39ba0c7c18f1029 0x134a38fc53311ae))) (q (q (w 0x454194894d8076 0x8cc4b9882a966b 0x31f42e04bb3846e 0x36ac318862704c6) (w 0x3082313c5db0af6 0x16fc30a84431afe 0x197c33386c30d82 0x375c21746318bb6)) (q (w 0x15ec6d28dab0c4e 0x389c42346278bb6 0x13142ed887b105e 0x2f6628d854301a6) (w 0x220441a8e271099 0x2f665ec818e9813 0x380431f81310661 0x25cc1cf82d30c2e)))))) (q (q (q (q (q (w 0x8dc35285db1af2 0x21fc41983319096 0x34c262854317b2 0x20146494bd9831e) (w 0xbd4333866b0d62 0x2bec26942f58d62 0x1b842fd8e0101f2 0x20b44b3882505ea)) (q (w 0x152422142f59056 0xe7c0e78dc70c4e 0x146c31886e10bf2 0x18c626288470d16) (w 0x134c302841b18cd 0xe2c3188105080e 0xbd473d85db073e 0x34c28d85db1766))) (q (q (w 0xcc217ac68b031e 0x21fc419888f12ce 0x63c06984c505ea 0x1b0422142f597b2) (w 0x18c671388588663 0xc2432885d10b15 0x18b4604863103ee 0x15ec19886e10bd2)) (q (w 0x1a2c0e781691b8e 0x2d9a318c6790a36 0xb2412b480583c2 0x21143f981f71852) (w 0x18c441f8e6d109a 0x146c402868b1c3e 0x24cc31688dc8c63 0x8ec30b8a210af6)))) (q (q (q (w 0x22144288973039e 0x14a42a1882f0c62 0xdbc0c780d3098a 0x3e438c4afb8a36) (w 0x25cc71c8b678476 0x110a5ecc39f10b2 0x11740c84c098826 0x19a41988d210986)) (q (w 0x103c3e643318d16 0x19a419884c31102 0x1f4422185f90dc2 0x1a2c2a7854917b2) (w 0x131431888470a36 0x387c0c780d30192 0x8ec4b943318d16 0x259c43c871908bb))) (q (q (w 0x228c1988631820a 0x34c1b78afb105e 0x266471c4331831e 0x287c138805b0382) (w 0x223c4b3884b12e6 0xcc443f885f1066 0x63c06982f506de 0xcc611b895285eb)) (q (w 0x2ecc2f982d3042d 0x20ac1b48bc112e6 0x34c2ed83310bb6 0x3ada10bc2f5031e) (w 0x21121b4c71901f2 0x30741b483a70c6e 0x18c443d853308ba 0x85c1b78533105e))))) (q (q (q (q (w 0x85e17a818f01a6 0x85e10b871b1139 0x117a17ac5671d55 0x243c238814900aa) (w 0xbd410b436989a6 0x85e0c780d31b66 0x21aa22ec1f704a5 0x42471f4217842e)) (q (w 0x26e2370c0d10c63 0x266629286c10966 0x2f0429482710c4d 0x134c73d8d8112e6) (w 0x21cc01d888f1a7a 0x131412385db0de6 0x149410c810b0b42 0x216c10f8e3c8c4f))) (q (q (w 0xf0c1de882d0c4e 0x31dc5cb89270652 0x87e175810b0cf2 0x2252313c10b17d5) (w 0x354066821f172e 0x63c435810b01a6 0x7c45f14217842e 0x34c6d9421f83ee)) (q (w 0x85e10b818f112b 0x42c5dd894d0fe9 0x85e10b886a8feb 0x149441583311065) (w 0x106400489d4924f 0x17cc4f384f308f6 0x25361698dc10bf2 0x25cc5e08d790c2e)))) (q (q (q (w 0x1c546208bb31056 0x1a5c06484e1124e 0x1a042ee818f01a6 0x3a2c10b45dd842e) (w 0x8ec4b9882e924f 0x17641b280d312a6 0x63c10b8927176a 0xd3c69945dd8bba)) (q (w 0x85c2ee83f3176a 0x25322eec18f01a6 0x1a5c5e08d790466 0x14944b986170bb2) (w 0xe5c1b249278e2a 0x249c416494d924e 0xd9238bc6810e2e 0x2ed45cb87171b66))) (q (q (w 0x63c06982170192 0x85e2ee810b063e 0xff41fc83ad0e89 0x85e10b886a8bbb) (w 0x13c210fc2eb043d 0x151c22144f18a4a 0x1c5e5b483710bf2 0x249e35f869d175e)) (q (w 0x254e75a883d1066 0x212c44782eb15d9 0x13c4720839710fe 0x249c45349d5917a) (w 0x63c069895313aa 0x274a493c2171d6a 0x119c59b49538216 0x249e17a892693a7)))))))))) (q (q (q (q (q (w 0x2ed24eac217114d 0x1764743494d929a 0x287e2af816293cf 0x158a576ce8917bd) (w 0x20ba57dc43d087e 0x3244ea89e7129a 0x63e493818f01a6 0x2da456d837317bd)) (q (w 0x1a7435f870517ee 0x85c43b868b124f 0x1c1c38b49d5831e 0x21dc34e86bf175e) (w 0x21a2383c18f042e 0x21b40d68b2507f2 0xe9c4ea88410e0e 0x85c0c7887717ee))) (q (q (w 0x1c1e1bd83a0842f 0x106401280210149 0x1c5e25584ce8833 0x85c40a49d58a7a) (w 0x1c9c3a480d893cf 0x2ecc00c83089767 0x2f662568c9a9783 0x2ecc6a684ad099d)) (q (w 0x8646d7896c97c7 0x14cc4a388d70de2 0x86c4b849478766 0x1aac47a4c1d8786) (w 0x286e50d84cc9843 0x30d61a8811d1b11 0x1bc261bc90113cd 0x130a50dc8d71436)))) (q (q (q (w 0x45455745918b22 0x1f340648a7e955f 0x1b3a53fc68b1a5a 0x348c3e046cf8ef6) (w 0x294c5b387c0991f 0x3ae23e0c3ff072a 0x6c4f08d0f1a9a 0x1f343268653060e)) (q (w 0x2d9e2e88cb303ee 0x32ca344c6891679 0xf6458e4b3d85d6 0x35c6184c938d42) (w 0xc1c1778af09937 0x88c22783091963 0x19e461581f715ea 0x33c60698dc299b7))) (q (q (w 0x178474486190c71 0x2d6a686cba90be6 0xbac61c4d218216 0x122c6ce80969873) (w 0x186c15c81ef0dfa 0x8641d38a530612 0x44c1758bbb11ca 0xd846b281e505c6)) (q (w 0x155c48f86fc812f 0xf7c5b88ad10886 0x247e28984428917 0x13e475181650741) (w 0x1bec22186630a26 0x361c6b3897316e2 0x158a0b2c6bf15a2 0x1bf428986df174a))))) (q (q (q (q (w 0x34ce0e98e608dbf 0xce26a6c5d31c39 0x24b26bcc6630ce2 0x33c4444834b134e) (w 0x20f41e880d30372 0x208c1cb839514a6 0x4247074d8198aa 0x19e4069814501a6)) (q (w 0x19e404b88469b13 0x186c37e852910f6 0x5344be83d314a6 0xbd41ca83611aca) (w 0x15c40b88186812f 0x213a0a6c1a70226 0x5c6426883f1856 0x22020a6c14d1771))) (q (q (w 0x61e44189091856 0x2cd45ec814d1765 0x5c40c382eb1772 0x2bbc05180110102) (w 0x544261840f1546 0x129c0f2840d02aa 0x179c31f84911726 0x319433185291752)) (q (w 0x186c58e86fd0dbe 0xe1452983d305be 0xfcc2b384c5072a 0x324c568813d072e) (w 0x2c9404b82f50d16 0x25e0858c388103 0x20f414881b91b11 0x66a0a6c39714a6)))) (q (q (q (w 0x22c277819509ea 0xe841bc8c4682a3 0x12cc5d48ea30b06 0xe4443541558a26) (w 0x61e20d84d282e3 0x22217ac10b1341 0x2bbc26140898082 0xe8400580e309df)) (q (w 0x239c33983790602 0x110c28984b31d46 0xd945da85c50b06 0x2b4434a86bf0d16) (w 0x2fdc0aa8d6089eb 0x38b46378aed0d16 0x13942b384c509ea 0x55634586bf0d2a))) (q (q (w 0x160c1d083790ce5 0x144c2598ba91d46 0x1afc3458bf71ac2 0x15c66378e6909eb) (w 0xc04261800b15dd 0x5ec05140c18182 0x319c4a68c7d02fa 0x12cc06086730b06)) (q (w 0x18fc2b182b3094e 0x186c1698a6d13a2 0xe7c1c58ba911ce 0x2ffc2b8852512e6) (w 0x13140aa85e51882 0x1a5456884e50ace 0x60c68b0d7e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,8412530502476195242009),(3,1918587496001439842308),(11,178128199131145),(14,515044718053547161499015979150),(19,810742502202318997),(21,59243416400319521383055493),(26,5192920855881567952567665219829790),(39,1008912431551160473),(46,885524789128048197636),(58,292760367212527647),(63,9445881522748464226476),(64,42540468506038859509253306305812815925),(65,74357461157846294518423702),(68,4422080338314966267830386014953607),(73,9408965504507206557855),(75,3800421122591875735577),(76,113260906021007),(79,563007134804353069),(89,247720521641435143),(90,468396903785209861),(93,4612208486566060204064),(94,4575283473772683313201),(96,42540468506039162220476710706572173399),(99,66196437058138960729112723),(104,1823973793681547270),(109,1148555359436914878),(112,6678405983748827086872),(115,626464157034196879280077725841),(119,138546988695614),(120,55528894382125),(126,3837377657284981891077),(143,689133764974657566),(147,7932928714643804045462),(157,69824827285535),(160,69825297104955),(161,200664764760108),(166,42208120793683743629336742582420840473),(168,345764107516461582118808967110381446242440),(169,711654512695975969),(176,9408663734191356371094),(177,1148557009912447198),(178,77380661434330130645680287),(180,9445746397714998100125),(182,544759509646406076895413289100),(184,16980123700),(186,4575283464424686755886),(195,109407715909654),(199,76473081297118850762317849),(200,67405731727066671241920652),(215,5608458752490387791896),(255,5922750837791199965689772211765252),(267,9335092931777203462169),(271,1764713253186938012756388855562244),(273,4464575992130506661895),(278,30829748465705265861550086),(294,990910128676315293),(295,67103020796430335752716433),(300,9187550532977523703905),(302,35737148006417),(310,108312969494662),(311,220455974060076),(321,105015844151461),(323,77380661366798127675728055),(331,828761849185206425),(334,30239925592079),(336,544965795038658580),(347,74357461319992923332534415),(351,1783457341564592145),(352,1967616585244835444633674426081297),(354,1783461190794838047),(358,247725469846462489),(365,106115355779241),(367,12953534641),(378,3579060193706555678737),(387,3557064724),(391,10268876852),(392,9408947493956987871391),(393,391842306719981593),(394,69826371084375),(400,69825297129531),(406,2039894),(407,71939646596761015520010423),(408,70126220757662195010773079),(411,855785096552431766),(415,9076653868811761819798),(436,21103563471624134987736432544797835268),(440,1148557009711014095),(441,1148557008167477407),(466,138550546129052),(486,38083487868852574695555102),(488,106115691282591),(489,140200686117036),(493,495453140528439366),(496,105015642783903),(498,140200551743647),(504,38387121307835979578638342),(515,572017631654305817),(516,77682892848727232232439986),(517,50033617788953),(524,68916446482411162749247630),(530,74356870862035935812698271),(532,74357129229057803783684231),(534,572017629976780822),(539,184724061036560),(541,224306412503116),(547,3320778767723590623236),(553,7637744768021773295756),(555,1148557005348479135),(556,1153052362061488304),(558,3837377660033761067016),(559,3763487110841554223108),(560,38386900045993434027507756),(566,571979379951634296806367043639),(569,38387453479846891496267846),(571,802220208143072915059514834948),(572,1139547610292125880),(581,1153061709319512223),(599,1040449725315408017),(604,968373436358566035),(606,30240126844950),(623,16711360598),(631,73753219780124993398145156),(632,9445881522747994464413),(633,124809335308436),(634,348491518001465394710887400892457641296028),(651,1139531116677685405),(655,391848903789715464),(659,73752887702697371646460036),(663,995374690807808016),(671,53332622811168),(674,4021840617514677665836),(692,69823350923296),(694,9076667383459068944534),(711,572024229395554336),(712,73753219802647940008919188),(716,1062977070777794724),(719,314454301432251563378183651334),(727,468430992672546863),(729,1153051262548844593),(730,5192928283521324121560996096958642),(731,572010485164728352),(732,238708374114467845),(736,1071984270166769830),(738,140204444524728),(747,8523220013702877814871),(750,1819524072808456224),(753,9445854497301805334697),(760,563017031416061997),(767,9335097462319832473769),(768,73752924623204367514050724),(787,4685909891719199383577),(789,63775634268180),(792,391835709717291015),(793,1144031963700273247),(795,53330676531225),(802,8389361747),(822,16710811672),(836,1139540463600836772),(838,1148557006892081311),(852,222853690697250030531020988462),(854,47833453846550),(862,14905536733288342437946),(868,74357940935341590908985522),(869,139104932520105),(871,4095636594410358423596),(878,609121814252442988049930067988),(880,122406949154115208255578133),(889,30829305680793252013326340),(890,8486529194685113376822),(894,1153061708313116862),(895,572025877991768095),(899,864790096045637787),(902,9408965514403885097150),(907,51683154124822),(908,571983915489803958286568579094),(911,70126220505421030774784055),(915,213856219611140),(916,563003286043729945),(917,216055242866692),(918,218254266122244),(919,9187541525778134745284),(920,213858904293420),(921,222652312633348),(922,3318039),(923,224851335888900),(924,99516138307731),(925,468430991934283783),(927,3252489),(928,3350793),(929,141295700901952),(930,1819489987478298665),(931,1153061707843354814),(933,14610114074992051601452),(934,3252501),(935,571992889958408224),(936,3318037),(939,3320765255823988736044),(940,2576168106353119658525710400978976),(942,14315123785353289572356),(943,3219749),(944,3252517),(946,3350821),(947,1044962122311065775),(949,3252519),(951,3350823),(952,216057927548972),(953,14646976032994075500562),(954,217707194990636),(955,213861052039244),(956,222105241501740),(957,224854020571180),(960,1148539963723669685),(961,9408947493957323702462),(962,16980025408),(963,191870819483724),(964,37480131907819716311875612),(968,3350847),(969,869295344739147911),(971,17249050750),(972,3252549),(973,1108007568553853078),(975,3252551),(976,3318087),(978,222657145061452),(979,1787978535861379090),(980,217709342736460),(981,14757962780698666025018),(982,752158315127275528),(983,314465183056012789434441646124),(985,69825498456095),(986,1148553159809441964),(987,3285329),(988,3318097),(989,1148553160883183793),(990,3318109),(992,5132021616359482485417891783753815),(993,34088820334614),(994,1967626491485306608785084436037664),(995,3984965149811403989012),(997,7674552683927042113669),(998,468429891147571241),(999,1747456585514975276),(1000,125352446599209),(1004,35060804330885832736030724),(1007,35060804330885834145431558),(1010,100615582834820),(1011,391848905400533023),(1012,8560329705973257527462),(1013,70126220505415531538866201),(1014,140202833862860),(1018,314467601055266492132563820548),(1026,9335065933273747398801),(1067,833250047327371304),(1072,1035953269896061033),(1081,70126220505421030774726681),(1082,67102024384000181699788852),(1098,1139516812153790485),(1099,1108012515215138985),(1128,463924093772251215),(1129,69827377741886),(1130,572025878461472799),(1131,69825297276990),(1132,436896997308620825),(1133,572025878662799391),(1134,1071984270166614182),(1135,67624126308374),(1136,51682885394454),(1137,34088551882774),(1138,391847256133115935),(1139,1153061709319864540),(1140,69827377922140),(1141,87421443301508),(1142,522446697188794393),(1143,45633289560089),(1144,1148557009912316094),(1145,1253496),(1146,983064),(1147,8117432152838212714560),(1148,35736879628305),(1149,684615317376630808),(1150,815235103759794200),(1151,76473819464163364680687788),(1152,1253472),(1153,75264192389006769999233048),(1154,9408668240539762811030),(1155,9408807852679108116639),(1157,833201119059836952),(1158,7932955736791659724950),(1159,572017632124526614),(1160,77380661164109754017243289),(1161,572024229194113079),(1162,869283249036443676),(1163,16321605477540953080250372),(1164,117661570228391),(1165,84122639171612),(1166,140203773083820),(1167,139103053660364),(1168,99515802632324),(1169,9408695262688423854230),(1170,855784545856987271),(1171,1148557009576845471),(1172,77078282130749907755303060),(1173,123614657439076978249580550),(1174,7010591510958125162646),(1175,140200551833772),(1176,69825498669118),(1177,1153060608667254963),(1178,1148524020133863584),(1179,1139516815106646041),(1180,572008835561537558),(1181,6567757048903082606739),(1182,563017031416029213),(1183,563017030140600349),(1184,12147925126),(1185,11879587905),(1186,623993719446414914264226988204),(1187,574473998380409084107232305202),(1188,5152286701149998147341654684778638),(1189,68723033915428),(1191,711652310518341665),(1192,4095636601008770613294),(1193,819741999438700567),(1194,62870636653085369849487502),(1195,572010483352469535),(1196,9445881522749001547998),(1197,31133160660864922755940356),(1198,2140029502323630850052),(1199,16980025518),(1200,110621398467688930677891135),(1201,100615985537171),(1202,63775365832740),(1203,572004985794191385),(1204,4538421519069932724260),(1205,1121496924677243028),(1206,572010484829143110),(1207,391851654179504150),(1208,34088551882790),(1209,16979968157),(1210,544992186538844167),(1211,5152341179578412069757485218709652),(1212,1044961022799282309),(1213,3837377660034230853670),(1214,9408668240540165546134),(1215,571992890495377446),(1216,77380034150470326601253037),(1217,14161068164),(1218,1153058410315186360),(1219,140204578291884),(1220,140204444541112),(1221,423386198426705945),(1222,4685909891719534927897),(1223,9445804950007846592688),(1224,68727262117939),(1225,67626274054214),(1226,106115691176093),(1227,9445602261634255151261),(1228,1139532766213562525),(1229,114905475416096),(1230,77380550686333686760472748),(1231,549700692145356836058130727057),(1232,436871705521209361),(1233,74357940935341591244529842),(1234,38387896237737305700835372),(1235,83015275585556),(1236,4612235521359776161861),(1237,74355948497810652302508182),(1238,63775365832724),(1239,1040433780048076967),(1240,1148554809681100897),(1241,633902378211985201893505482950),(1242,12953493678),(1243,12148129949),(1244,75566055071195379098968221),(1245,9408830389920510238877),(1246,1121500773102297238),(1247,864776896871931929),(1248,69825297104947),(1249,9445881518350417797303),(1250,4685864843627626668057),(1251,563013731270172692),(1252,9408947493956786569375),(1253,122602056810528),(1254,9445881518899099697311),(1255,81915763957782),(1256,9445881522749001547966),(1257,20604920421613026258798950774044934148),(1258,69825095983126),(1259,86867257270295),(1260,7674624745369370738828),(1261,17249017920),(1262,1098999269451923477),(1263,139644487065687),(1264,572024228724351007),(1265,824246153520529555),(1266,9224480056518695641235),(1267,1139537711398584407),(1268,141304224751680),(1269,1824002384541089808),(1270,563003286043746333),(1271,5111771392894879038909064716451988),(1272,1153058409375260853),(1273,35737349365785),(1274,4280131071041755045924),(1275,9408668240540568223894),(1276,4058752127208035762198),(1277,77378373754333815486283921),(1278,7674633752569565028488),(1279,9187519006128649724039),(1280,963857191877664901),(1281,118209782145156),(1282,79167588868105),(1283,12953436317),(1284,9076694401758298259591),(1285,38387490413869084560539692),(1286,436884902143983641),(1287,995397782700515474),(1288,9445602264933327036576),(1289,9445602261084029583517),(1290,12953460893),(1291,9445602261634724921501),(1292,4990042272347147856988088550359193),(1293,609136323133165828765366542398),(1294,9445602261634590695569),(1295,9408979025202767323295),(1296,8523224525002509770911),(1297,69827377963100),(1298,9408708773487305965734),(1299,126451958226985),(1300,9445881518900173889726),(1301,77380661366797577248817318),(1302,1022418282630906004),(1303,12953493681),(1304,8523224525002509566087),(1305,1153027619761332384),(1306,1472738107891236910),(1307,9408668240540769550486),(1308,1135012670959091868),(1309,8449437547608159715461),(1310,9445881522744773222553),(1311,9076626847213997645974),(1312,495453140528439334),(1313,8523251547150365376687),(1314,9002839869819446468756),(1315,1148524020133961878),(1316,544992186539229222),(1317,572025877991792671),(1318,1783495277937418316),(1319,77379554359465331444252831),(1320,1121500773102297223),(1321,16980123822),(1322,9445881518900173586611),(1323,9076870068535266418886),(1324,7121271975399778410646),(1325,69827377872958),(1326,9445881518899099844780),(1327,1148518522441425049),(1328,9445881510652762488991),(1329,77380587570812985120686244),(1330,77380661402821424854696095),(1331,69823350693917),(1332,32946549349750620708782124),(1333,19275915559573569869821912760382242852),(1335,100617462030469),(1336,9334876759545986932884),(1337,138553766912117),(1338,100066161860671),(1339,125356406153333),(1340,77380661164109754017374368),(1341,9445872482560169549984),(1342,9335065917328413089937),(1343,76472675603830830633754665),(1344,9261305965378909757502),(1345,9445881522749001416894),(1346,1787959290313760772),(1347,144131132672245765),(1348,495452590638030889),(1349,436899747496984607),(1350,35738087587871),(1351,25993897505195122300600324),(1352,47832917008403),(1353,122609975935006),(1354,968380035039142047),(1355,77380661434351570651979808),(1356,572010485097168925),(1357,563003284902903825),(1358,1098999269787467924),(1359,391851654649405465),(1360,1148557007630377119),(1361,108313439338637),(1362,563003286043754525),(1363,130307430326437),(1364,1148557009710751925),(1365,126455112474729),(1366,69822679752751),(1367,391843407506776071),(1368,1148557008100139191),(1369,9261364504478491115668),(1370,9445602261634589638672),(1371,69825297080351),(1372,7674633752568625479820),(1373,14646962519995230396420),(1374,279253416822431769),(1375,38083524784860919274766366),(1376,69827377872990),(1377,125358017388685),(1378,727940178971584252433408524311),(1379,68727262117947),(1380,9408965508355497582782),(1381,69827176046639),(1382,69825296998447),(1383,468430992873758767),(1384,140754603188429),(1385,12818325536),(1386,7674633752569565028492),(1387,4575283472122610548785),(1388,4575283472122811891761),(1389,9445881521099733590175),(1390,53198639737299335484866695),(1391,4280131070491999150116),(1392,9408979025199143248053),(1393,1148557009911996597),(1394,167679415926828),(1395,2361444477154332344336),(1396,31435871794158843363450912),(1397,405368501919383568),(1399,130307430326404),(1400,342311506240749574),(1401,1148557009711120606),(1402,544994935452770340),(1403,9445881522747390484639),(1404,3837386691975785865248),(1405,1008928926440464542),(1406,463906499438460975),(1407,2089231806845254059076751080964100),(1408,468430992672694351),(1409,707145415577936006),(1410,35737148063761),(1411,631423775762676315618001911977),(1412,85770296369245),(1413,468430990793400358),(1414,1148524020201070752),(1415,9335178535360133865692),(1416,30239858483222),(1417,1153060609606852828),(1418,1139516820946346144),(1419,140203236270257),(1420,9445777926760882086064),(1421,563013731874471981),(1423,572025878662602781),(1424,7010591510958125006983),(1425,9298163434072474353694),(1426,140204712976577),(1427,9445881511203122577584),(1428,4280131071041889673284),(1429,9408708773486836048025),(1430,604183654732200676539210301572),(1431,1139510773430091830),(1432,9003056068993060610221),(1433,4280113054993441464356),(1434,423386197420032007),(1435,2515249074903823188992562502352900),(1436,1153058410180960440),(1437,436896997979987999),(1438,55529028624425),(1439,1139547611433050296),(1440,1139536611954204825),(1441,1121526065091354820),(1442,52896666541324006669254792),(1443,824246153117843588),(1444,100615985488004),(1445,77380661335251488196714671),(1446,609136019573626447386241253544),(1447,1121527164602982497),(1448,1035925232349929606),(1449,563003285842878496),(1450,391858252256043033),(1451,436899746758762521),(1452,238708374383042582),(1453,436878302859436054),(1454,436884899660742676),(1455,1153061707239112879),(1456,71939646596753318401589398),(1457,77078356052820995798704278),(1458,9408852909568585629841),(1459,21103948857217877935658312657050869784),(1460,1153061709118496990),(1461,9445881514501254799550),(1462,1153061707440578750),(1463,9445881514501254660255),(1464,1153061706232479903),(1465,1148557009710604447),(1466,279253417023758361),(1467,55616823417926319323906193),(1468,572025878461554743),(1469,74357461301979076927676551),(1470,1139538264443338916),(1471,4686035998007800373303),(1472,68723168157716),(1473,292763115857379348),(1474,114905475432540),(1475,436900847075713049),(1476,35738288889881),(1477,35737819144217),(1478,9445795942808658911401),(1479,69823350890544),(1480,9408852908469007302810),(1481,1153061706366836926),(1482,1148541614803345562),(1483,571992890495377430),(1484,7563957791726800871560),(1485,1148554809747972277),(1486,544965795038601241),(1487,9445795942808591663279),(1488,53330676531229),(1489,436899747228549151),(1490,77380661366800326631866544),(1491,7932955736241568268438),(1492,140204712960220),(1493,1648386740299874343),(1494,1139547611433074872),(1495,140204713017569),(1496,8523359633541422194838),(1497,1033125766064871882756),(1499,8449437548707872800916),(1500,66524144902164),(1501,423386197419933718),(1502,99517681868945),(1503,8301958157414907936913),(1504,287218109226118638969232179206),(1505,574474001590633498625774551209),(1506,8523251547150365376678),(1507,9408911461862038323398),(1508,71939646596776409890603142),(1509,1837528577726980174),(1510,1148545463832068262),(1511,38386715538020300621275180),(1512,604186074354943536044875022504),(1513,9335174023513095176360),(1514,139100368142364),(1515,727940178971584252433408524294),(1516,51682885427219),(1517,1121496924677243037),(1518,423386197889835033),(1519,77380587633871626241040558),(1520,572025878662783005),(1521,1906761920631698171574775615373316),(1522,563000534513369133),(1523,391858251249369095),(1524,8214628457660128986473914811645977),(1525,4685909891719199383574),(1526,122601385639958),(1527,1107991623487627433),(1528,63475837468680579533742201),(1529,1148557008301367455),(1530,436871705521192977),(1531,140204712976574),(1532,125358017388679),(1533,1153061705090981983),(1534,9408961009155393257656),(1535,1148554810553204905),(1536,631423777755100336306609701014),(1537,572025879535558743),(1538,130618134431408136),(1539,8486511172590022500448),(1540,125908712800453),(1541,3468379737510098706453),(1542,140204444541154),(1543,9445854496202427916457),(1544,1130537661654139028),(1545,12839492372788973019164),(1546,436900847075991577),(1547,4685909894469454929945),(1548,4685909891720273322016),(1549,114905475432480),(1550,571987392802971689),(1551,53330676416537),(1552,2039832),(1553,544996034964398118),(1554,4464566959640202780692),(1555,463926291520200745),(1556,83572547723273),(1557,4464575992129231691817),(1558,66524010659860),(1559,405366852517666820),(1560,454892702778163205),(1561,3837386660635610390535),(1562,1040432130579177619),(1563,1139537711398125655),(1564,463901001746030614),(1565,1139547611432681641),(1566,2990417),(1567,47833453633555),(1568,1153058410180567209),(1569,69827176177711),(1570,391843405828882440),(1571,77078356151936474907336882),(1572,10846928735012546469897),(1573,423386199231766547),(1574,47832447107091),(1575,423386197419933721),(1576,1475820599486753849348),(1577,287232314215278665492485783558),(1578,9445872482559229943961),(1579,572025880273756189),(1580,17531416839961858464342022),(1581,1819489987276906528),(1582,563003286044024861),(1583,4058752127205888016406),(1584,572013781216305199),(1585,8560118009301034123397),(1588,9076622342514455814294),(1589,3542193746400837730332),(1590,9371756706104641028116),(1592,1783478785128718412),(1593,1031424932129742981),(1594,9408965508355497320620),(1595,391847256133115929),(1596,572004986935042073),(1597,572025878663061566),(1598,117661570228361),(1599,140203236565158),(1600,3763541157889266212870),(1601,463904850171043881),(1602,139625333820366856),(1603,3800452665381587591193),(1604,3837138962656239230993),(1605,4685972946511357853718),(1606,9445881521099197178046),(1607,8523265057949247438998),(1608,572025880273846364),(1609,140204712665271),(1610,3210048751038498021398),(1611,391851654179504153),(1612,4501528025423814213651),(1613,454892702778236933),(1614,9445746397715199426717),(1615,572008833883758630),(1616,7010586999661312336025),(1617,38387232159450402621153321),(1618,9076901570639759335590),(1619,38387232159441056772317225),(1620,9076622340864583655447),(1621,463904850170945558),(1622,69827377922156),(1623,2576175538225075449395465706487852),(1624,2804215876718621392902),(1625,55528894382121),(1626,126457663250575),(1627,860235361274994713),(1628,17114986961677228093904426061900455940),(1629,2089231806845364757556692634509333),(1630,222852783928994738480156295172),(1631,63775634268196),(1632,572024229798355023),(1633,122408203811973330150506500),(1634,1842033274382549031),(1635,122405252013124181435760646),(1636,143617668984422448746939432964),(1637,1842020078028251140),(1638,14646899455855209553926),(1639,68727262249019),(1640,1148557008704020639),(1641,9335065917328345866399),(1642,391843405828792327),(1643,30829748429675369062522886),(1644,1819524072808636460),(1645,4464575992130506760233),(1646,9445804952208077619345),(1647,554003234286264358),(1648,436896996973273119),(1649,240189082819664412155060797484),(1650,15052980065543490486348),(1651,35061247124807245332103209),(1652,522473085803601961),(1653,63475357754257671850197139),(1654,391835709247488007),(1655,98531291680769657035685929),(1656,3209981195944173215769),(1657,391848903789715476),(1658,15089828495700107870212),(1659,123616465476733266517180420),(1660,5172583969358076896419974768468118),(1661,440756830163169145189180882972),(1662,906210194384828244073138995238),(1663,4280086028997496553522),(1664,572025878461669447),(1665,572025877991931983),(1666,1148541614802854033),(1667,1148548761964495038),(1668,9408911458013143294111),(1669,1148557008704037023),(1670,9445881522747860189353),(1671,3837314625581896466439),(1672,36876517606787136805552167),(1673,4095641094161963606038),(1674,4685936904520669257750),(1675,9408947485158948462749),(1676,55528894341140),(1677,67704494910301063121977368),(1678,1148517421049888798),(1679,74357498236005667501957255),(1680,3579060193707361017881),(1681,106115691372716),(1682,628947897897719350262158770324),(1683,468400752277233669),(1684,29140078370836),(1685,1837538475210555468),(1686,55528894308372),(1687,140203236565190),(1688,9408695262138332397718),(1689,1139516820879040665),(1690,9335083949871347564708),(1691,563013732344234035),(1692,1035923583082487951),(1693,77380587539282838314983444),(1694,141304223498304),(1695,633902378470167539329960165406),(1696,1153061709118496958),(1697,9445881521098123124919),(1698,9445602261084029583519),(1699,9445872502353862099113),(1700,1099008066954502340),(1701,98530332310453589293457414),(1702,9003074084491283038376),(1703,7010591510957521100935),(1704,54709649410832983379918876),(1705,1819489987813892140),(1706,1153049061915754607),(1707,140200686117045),(1708,1099004218327802025),(1709,125907236135081),(1710,9408663730893022814361),(1711,1153061707239055532),(1713,631425891714888518797667762206),(1715,1153061707238989983),(1716,9445881522747390468255),(1717,67627750170660),(1718,563013731270172708),(1719,5756032705080064180249),(1720,1148557008100040863),(1721,4280113056093489889316),(1722,42540468506037651653461975082846158996),(1723,1148522920622334109),(1724,950363987329343654),(1725,53199193144132843315757192),(1726,144128933447737351),(1727,12483698857),(1728,42540448223612632242123972017757282357),(1729,58337386136381010359820311),(1730,391830211957825556),(1731,140202699489439),(1732,299607785599200704648345526297),(1733,1148557008704037033),(1734,8523287575947384266902),(1735,10847144917140509089798),(1736,10847144930335655264275),(1737,8744279165676485885988),(1738,8523251547150365376681),(1739,824246153117745284),(1740,7010591510957722427527),(1743,455616342612931225477283119236),(1744,8523220020303169265814),(1745,6789226074075533926550),(1747,522477483715870765),(1748,9445746397716005118112),(1749,9335065933273747808416),(1750,1013416031379972253),(1753,16980123676),(1754,8322023452),(1755,4949383369999090273135759551856788),(1756,572013783364001814),(1757,74355690216362675144237088),(1758,6382978816356022435886),(1759,1076487318897483927),(1760,9076843046387410395302),(1761,391843406298685460),(1762,123710025072799),(1763,9335065932173363380383),(1764,9445795929614452129967),(1765,77380587503247444965499049),(1766,1148540514352070815),(1767,1139548160047980764),(1769,716158662817661060),(1770,463922444504784918),(1772,1139509666066628636),(1773,572024227046481959),(1774,30829305680793252013350916),(1775,9445746381770603176093),(1776,101553347880813606199631905),(1777,3837386691973973352455),(1778,1035927981732978822),(1779,4021840609816753848364),(1780,19647369056666438735020036),(1781,8523220018653901873302),(1782,1153058409173934249),(1783,66499000473372251483439244),(1784,9445854497302007029944),(1785,255033179546521786635035754500),(1786,38385793133245025526792196),(1787,418872699906048006),(1788,292749920375586836),(1789,15089828479207433445385),(1790,238708374114541573),(1791,74357498236005666696560806),(1792,70126220757663846895968406),(1793,29138400387077),(1794,53198602834803988945272968),(1795,9445746396615621009568),(1796,117661570228367),(1797,1148553160547639473),(1798,9445881522749001294014),(1800,8523251548799699968166),(1801,70124818818631641123307656),(1802,684630166153011332),(1803,4705974643180616368518633853419657),(1804,76471679056284443771830278),(1805,9335174033409303806120),(1807,9335151506615073931432),(1808,1148522920018280607),(1809,15638257784),(1812,1153051262549614759),(1813,9445881522744773173420),(1814,140204712583325),(1815,8264843959344669401113),(1817,67102135271650004401569934),(1821,436900846203306001),(1822,2576153239284330117043579387002886),(1824,9445881522747994267805),(1825,864796143896592540),(1826,9003074083391570215085),(1827,71334740861516989099909265),(1828,522446697188925481),(1829,68727664771125),(1830,68727664902197),(1831,68726725247029),(1832,9445881522744773222569),(1833,68727665008732),(1834,84122438606985),(1835,1139536614974202025),(1836,860244157368016937),(1837,1130507972356915350),(1838,9445881522747390288029),(1839,67103463518288104782012566),(1840,1139516820879048857),(1841,702645111263600673),(1842,1148557009911980062),(1843,5192923331761572839956158395056319),(1845,125355600846953),(1849,9261310487124505911462),(1850,1022421581367271574),(1851,9371981942711529709673),(1854,4095650118955552137298),(1855,9335088429825098825756),(1856,126451958227045),(1857,126459139006569),(1858,3763563672035219521540),(1860,16980353230),(1861,2039904),(1862,983136),(1863,522446696249196563),(1864,172882718169330300498908718328622868496393),(1865,391830761445163027),(1866,391830761445163015),(1867,454892702509727750),(1868,423386199231766535),(1869,1819524072808480800),(1870,16980353052),(1872,9445777927860393476271),(1873,1153061709319733421),(1874,981896879624298639),(1875,4685909895568966672416),(1877,136354475475031),(1878,123155503849559),(1879,83571004678231),(1880,1040433780786299047),(1881,105015844151468),(1882,141304223744096),(1883,76473081315150296534720662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728312,get4 s2728312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5562fd82850c79 0x213a180cc8310b9 0xc04449838b99c2 0x18fc43d85d90bca) (w 0x38b41d383ef0552 0x38341bb81550742 0x18640b1847d0d2a 0x25cc27a40c18182)) (q (w 0x552154c9d10c36 0x2dc46e6430188fa 0x1afc3458bdf11e2 0xfbe34a8b7315a2) (w 0x287a27acb710885 0xfbc28984430c32 0xfb45ef43ef95a2 0x1a6c43d45638d7e))) (q (q (w 0x1b7e06983068ae3 0x217441788f183ee 0xe5c610889f1213 0x18e423f8442929b) (w 0x14842018a1f8c82 0x177c70d8b3f0a26 0x25364a68bd30be6 0x19fc1a082e90611)) (q (w 0x2bb6069814a94db 0x11e4397c4c10e5d 0x34c5ae44798be6 0x351c3608c08963b) (w 0x1b045894b3f9626 0x2d0c30a84c11812 0x2aa25b9c5f3169e 0x33847324aa98d2a)))) (q (q (q (w 0x21ea554caa91116 0x11e2554caa915c6 0x364c58744798cc2 0x29fc65986690ca2) (w 0x29fe0fb851b0d16 0x29dc3e88ae3913e 0x293c189883e976b 0x209c1ca838505be)) (q (w 0x2f4e271880d072e 0x20d2632c5d114fd 0x319440d884d0626 0xe5c27182df149e) (w 0x228c53b8385072a 0x32469d4bd397a6 0x18f2632c68b0986 0x12646d58c678912))) (q (q (w 0x167401384c298df 0x18f430e8a52804f 0x16761c282df0932 0xe1452982df1b91) (w 0x34ee49782a8870b 0x1a8403f830112b1 0x151c5b4407f8c32 0x1bf42f38e668603)) (q (w 0xdc42a686190d3a 0x351e24c851b0d16 0x146c6b0cba9114d 0xe9c2948bdc9acb) (w 0x366e2af8d669b27 0x59c00580e509dd 0x351c22184b31722 0x1afc5688baf17e6))))) (q (q (q (q (w 0x1a2c27188230712 0x257a277c51b073a 0x208c4088d9d9c56 0x35d26d2c39b09c6) (w 0x12cc2a384c3154e 0x146c3458d470886 0x2a9e5d78ad10d7e 0x351c0b38b950885)) (q (w 0x1afc28d839d17e6 0xe2455380e515a2 0x229c1c4c13d06da 0xdb45534b95863e) (w 0xe241cd8d9c86db 0x2e7c13b4389914e 0x199c36185ff1afe 0x20522ffc5e10be6))) (q (q (w 0x138c175830b112a 0x367a553c86b14ee 0x8bc4968a011c2a 0xd2c6698a7d1a46) (w 0x21ea53ec27105c6 0x138c5298a7d154e 0x138c40a4a7d898a 0x186c65b86fc954f)) (q (w 0x151c5c8837b04ee 0x3a8c43584430966 0x21ea5cfc51b15a2 0x2e441bd83a11c5a) (w 0x110c28d8ea30966 0x149a5d7c8a715a2 0x2e440b3800b01ca 0x2b445f984430966)))) (q (q (q (w 0x257c13a839d0d16 0x1f72005c8a70a36 0x2fe426141678ed6 0x390c247817b0866) (w 0x1bf46d58bdf0566 0x3a8c2a686630d3a 0x1a2c35f83710c32 0x229c24c843d0a36)) (q (w 0x224219417b898a 0x36ac0f582b3091e 0x10f42a68bf30dfa 0x257c30e84990882) (w 0x18fc2ed88a70736 0x13144af82d30c3a 0x5ec1ce84e30932 0x2b0c0bf40898a36))) (q (q (w 0x17ec1d0417b8986 0x12cc27c8b0f06f6 0x7ae28d868b0d82 0x325a159c5ff167d) (w 0x30c0b543718442 0x21da220c19b0332 0x6dc57645278722 0x17fe59288a08bf7)) (q (w 0x21742ff8cdb113d 0x38822ffc88b02e2 0x2fea561cb711b36 0x336c42e4aed874e) (w 0x32cc4314b25913e 0x2fce659883e90c7 0x2fcc2af8e890ac5 0x1a2c4318b6917ee)))))) (q (q (q (q (q (w 0x361c5b44bf38d7e 0x1f9c5f988bf109a 0x2fce56886bf05d6 0x311c259807f0885) (w 0x160c431888305d2 0x2a5a431cad10d16 0x217c42c883f0366 0x1d14687873297f3)) (q (w 0x194c17682ef0036 0x7dc65987cd060e 0x342c5fc4bfb8ba2 0xe9c1fb8bfb10b2) (w 0x2c945f9886317ee 0x6fc41a48598bfe 0x22fc4408a9709e2 0x2c945f98859116a))) (q (q (w 0x361c6b444f18bfe 0x211c431c86b10b3 0x21c245fcce115a2 0x249c54bcad10d1a) (w 0x35545204927908e 0x2b7c1fe82490576 0x124427d88e70bd2 0x14d40d98b3b0ae6)) (q (w 0x217442385cb0cee 0x2c9630d895e91cf 0x16842f3886311cd 0x13c4355889d15a2) (w 0x2c9431f48638bfe 0xaec5fb85e710e2 0x12441fc83fd074e 0x249c35581b31676)))) (q (q (q (w 0x13c444e868b10c6 0x28f427348638bfe 0x22fc431888110de 0x1314278889d0bfe) (w 0x33a442e44f18d56 0x32cc42e45ff8cf2 0x794730486385d6 0x34b4693841090df)) (q (w 0x2be43bb80bd0f2a 0x20bc0d38a990ae6 0x1b34423888b072e 0x2bd422785cb0afe) (w 0x21744538c2b03ee 0x208a05ec4c50c66 0x22644448d33029a 0x2be45fa8aea829b))) (q (q (w 0x6e40698a990aea 0x34cc1cb8815105e 0x534299887b1116 0x2bd422785cb0afe) (w 0x2f442e8c2b03ee 0xd343e08e60817b 0x228443d888b13ce 0x13143198303114e)) (q (w 0x34cc4f3414d817a 0xc0c450887b1116 0x218c44e814d017a 0x2b6205ec89f09e2) (w 0x2cec4ab893115f2 0x2bd442383b90366 0x15fc2e5885d03ee 0x1e560788c58829b))))) (q (q (q (q (w 0x2fec1fe47c18ca6 0x3345f14863837e 0x218c6968af10036 0x30ac1118af5089e) (w 0x5340c0885d03ee 0x53636688a70a66 0x22844f3813d16cd 0x17fc0a688a710ba)) (q (w 0x227405e830309e2 0xb6400e40bd913e 0x1e14435414d84e2 0x15da431c0bd0bff) (w 0x1d141fe45058a0a 0x306454c87a5117f 0x20bc0df853f0aea 0x229c1ce85330642))) (q (q (w 0x2f4278885d10d6 0x1cda05ec89d10c6 0x3a5421d8aeb00ae 0x2a64069814b1d26) (w 0x13c629985750a7e 0x2da4449848b109d 0x122c04048638d7e 0xf1408989388103)) (q (w 0x20f457b882a8227 0x1494744883d0abe 0x249e6cd895e91cf 0x28f643386a11a75) (w 0x308a56cc1b31745 0x28d42114af78492 0x25b42d5829f08e2 0x235c37889c1064a)))) (q (q (q (w 0x14cc5f583b3022a 0x5d41828af4864b 0x220251ac3fd1d2e 0x21341548ce10d42) (w 0x331a592c3f3098a 0xda25b3c0d11d26 0x1400082230212 0x88e19088bf16ce)) (q (w 0xeb43748af714d5 0x15fc33b83fd07f2 0xda6111853d0a82 0xe9c69a86610df5) (w 0x218c1848c8303de 0x130433c853505d6 0x34fa431c5290d7e 0x14a435588630102))) (q (q (w 0xe1422148638a6a 0x144c2f988631132 0x2102431cd610a42 0x218c43488770916) (w 0x15cc2bb85350922 0x202245cd6109f6 0x218e44580818d56 0x6f4403849d0709)) (q (w 0x218c44c883d0886 0x148428985250be6 0x21a2245c48b1ac2 0x122e3c2848b02e2) (w 0x2abc5ec83bd1c79 0x11040a948bf85d6 0x127423e8575033e 0xe5c1c284910902))))))) (q (q (q (q (q (q (w 0x17cc6328c091116 0xe9c36086c30cd2 0x14cc58986b10dde 0x167a220c5ff0916) (w 0x22fc1848aaf0282 0x3a220a0c2eb17b2 0x721c2c5f3070a 0x65200ec0a9051a)) (q (w 0xe84721828d86f6 0x21e4091801d05c2 0x211404683030282 0x6f40d388130ff2) (w 0xe144168443137e 0x144c29285330cf2 0x257a2cfc19f0a42 0x1fe4422808d029a))) (q (q (w 0x20b422181bd034e 0x12442cf838510d2 0x14842b9856f033e 0x110427d85250a26) (w 0x2f421c2c48b0a66 0x2c4c33383950722 0xe1442e44418be6 0xaec31e4385817a)) (q (w 0x122e2ba83fd0922 0x1fcc3f788eb0335 0x1206240847d093a 0x1fbc3fb88eb0681) (w 0x25cc15382d90fe6 0x12040aa863d0742 0x122c0cf81c5038e 0x1bac48983a70c0a)))) (q (q (q (w 0x229c29986ef0f66 0xc0c63284171812 0x17cc4998ba907e6 0x1b0c35886690cbe) (w 0x130a0aacb130d82 0xc6e3458a630636 0x257a0aac15510d5 0x209440488eb18d2)) (q (w 0x122c0e281bf1056 0x278437589130c0a 0xe7418d84170a66 0x19a43588d6102aa) (w 0x5562f98b130cbe 0x20fc0df8ad316e1 0x14944328e89104e 0x36240e888228903))) (q (q (w 0x20f442a8807003a 0x18f42218619091a 0xaec15e82c90922 0x122e56c83fd0aee) (w 0x20dc4738e5916e1 0x149441e8e89104a 0x167c0df848a8b3f 0x17cc3458e1f0902)) (q (w 0xc0c29085130a4a 0x12060aa84fb15b2 0xe8472181230519 0x740a082e11056) (w 0x2024297808d0606 0x71c4138e89104a 0x15cc248819f037e 0x12042998c170ade))))) (q (q (q (q (w 0xfcc366867915b2 0x554290852509f6 0xaec1d38ba4803b 0x110c30c83fd07f2) (w 0x257a0a0c5f310ee 0x266c31e428d8c3a 0x110c14683fd0576 0x144c27d85f30282)) (q (w 0x5060aa801d0a42 0x20a474489271049 0x14940d981bf107a 0x50600e81550282) (w 0x257c04a849d0299 0x20a474488250a5e 0x67c0d981bf038e 0x149427d86cd0b6e))) (q (q (w 0x55400e81410a42 0x7644e80bd070a 0x2eca04acbd51bb1 0x2340cc40bd97b2) (w 0x55629388988283 0xa360f2834d0819 0x2f121c2c12314b1 0x88462f43a1847e)) (q (w 0x336460c89ea8903 0xb241fc85750a7e 0x122e29983fd0586 0x10da293c3a71501) (w 0x1c74445459f9bfa 0x1432361c567003a 0x32c43e6450d8f0e 0x55a3c3c1f71966)))) (q (q (q (w 0x164665482780c2 0x22fe5ec8cf490cb 0x1cdc45f88e11669 0x16454348bf97b2) (w 0x24ce02c85b8924f 0x130a4cdc7310f7d 0x2ac20c80611306 0x2b54045807b00ee)) (q (w 0x1494074897305b2 0x1a2c41e8855100e 0x260e24e84428833 0x71c40384190946) (w 0x201e59d8575033e 0x5ea4dfc39d105d 0x67c21f84b302be 0x2cec2ba880710aa))) (q (q (w 0x20f407485250d16 0x201e1ce886a82f7 0x15ba0a6c08b0299 0x3a9a4f5c5731bc2) (w 0xb0c1fe4a598a66 0x1bac151860e94c7 0x2a0632588d70c1f 0x133426780391901)) (q (w 0x2bde016800e950f 0x2d9e29584ff0ae5 0x2e8e2b387050039 0x2e8c42e848b114d) (w 0xb640a8448b8d86 0xf8472a81509747 0x9c416c812313c6 0x1fec192897310f6)))))) (q (q (q (q (q (w 0x1314453882f108e 0x71c0df81b3033e 0x7438286c30916 0x71440a49e38ace) (w 0x122e361848b13c6 0x229c040c71d0101 0x278e0d388548d87 0x211a5d2c6c302e1)) (q (w 0x2f5638e8bd198aa 0x1c745d2811317a1 0x278c41e4ba58916 0x15bc0b98bb893c7) (w 0xc2406b847697a3 0x1d5c3cc81fb060e 0x227c6da8a990f52 0x294c5ea8291156e))) (q (q (w 0xfcc3668ea70a7e 0x69c5d9447794ee 0x2c400c8039122e 0x24e41858309099a) (w 0x10341d389c111ae 0x4f43618477033e 0x159c0278a7706c2 0x122c171871d174a)) (q (w 0x122c2b3804f10d6 0x245e1e386f088ef 0x20dc412856317ed 0x33844454563907a) (w 0x9ec1d4895c97ab 0xff41fc8019052a 0xbac33c8bb90612 0xbac59a888b17d7)))) (q (q (q (w 0x1a344354bf397b2 0x211c453868d95a2 0x1e5c23b8bf317aa 0xa445e08e9697e7) (w 0x21340df882512e6 0x390c0b24bc1908a 0xc2400c8bb302de 0x19e41818ea31772)) (q (w 0x124420c4bf985d6 0x22640df81c702f6 0xe74412417b833e 0x211442081bf0833) (w 0x2f0474e8bf897f7 0x2f061758679027a 0x222c67081bf02f6 0x2cd45f98bd908ee))) (q (q (w 0x1a345fd417b85d6 0x1e5c0bd8bd5114e 0x222a0bdc47717e6 0x5ee0bd8477064a) (w 0x2fdc15486a11105 0x2f562b384c515a6 0x215442186a10551 0x20941f4897297e7)) (q (w 0x2fee382884317e6 0x361c41580e716c5 0x3a8c073cd5d0fee 0x1c1459247f791ce) (w 0x220a473c567118a 0x1622592c88917ee 0x4443278e9715e2 0x119c26984cd021a))))) (q (q (q (q (w 0xeac0ba88e70d52 0x19e418186cd0302 0xa545b3853f0aea 0x222c1fc83a707fa) (w 0x1c145f9410d88ee 0x7f4223411190aa 0x2be456b8af50b12 0x3a8a223c6790afe)) (q (w 0x22044628d5d0e0a 0x1c14751897c8b13 0x328409182371196 0x16242238b2506a2) (w 0xfe41d3810d0222 0x13143668b6707fa 0x5ec445848b0ace 0x14fc2ba830308ee))) (q (q (w 0x1dda086c57309f6 0x24ba088c57f15f2 0x231447387051d46 0x4443df44479102) (w 0x248c45341119826 0xba443d835115a6 0x13b4267865501f2 0x1b342bf81110956)) (q (w 0x14fc2b986790916 0x1c145ea41118aea 0x9f44fa48c59112 0x1cc41fe80f103f6) (w 0x1efc33c83b50756 0x15d43668c1307f2 0x15cc27d8181088e 0x11dc445810d0606)))) (q (q (q (w 0x363473f48e782f6 0x133407c841b1247 0xd4447384ab099e 0x6042238111118a) (w 0x11dc0bd888b0916 0x4342b984fb0606 0x16262c4884c888f 0x1432426cbfb10a9)) (q (w 0x158c0e480e70926 0x1b343828ad11d46 0x15d445384fb0d16 0x248a073c53f0ae6) (w 0x3e420d887b06a2 0x39c25584cf099a 0x111c2c48111109a 0x13142b984fb021a))) (q (q (w 0x5ec445848b0ace 0x1fda073c30308ee 0x2134453870515a2 0x67c0d981bf038e) (w 0x159c262830301ce 0x11dc0bd888b0916 0x1c147518a3c81cf 0x394443d410d90ee)) (q (w 0x1a32088c8a70e0a 0x44443b810d0e0a 0x159c262857309f6 0x44668e886a821b) (w 0x39c08681b3114e 0x5ec23b848b1116 0xee4498850c81cf 0x15cc753888b14ce)))))))) (q (q (q (q (q (q (q (w 0xa54354410d8a7e 0x111e54c83fd07f2 0x1dc43db8b05086d 0x269221bc7530eaa) (w 0x2e45c186550b4e 0xe421b81170162 0xc5426784cd076e 0x143425586b91262)) (q (w 0x4344458321088e 0x15d4753813d0cf2 0x1aa205cc53f0ae6 0xee44ab8931159a) (w 0x1aa41fe410d956e 0x2a64435895f0522 0xc842ba853f1d4e 0x5ec36680b91116))) (q (q (w 0x24b208bc0e708ee 0x133c1d3882b01f2 0x12ac498839d12be 0x215c08b850d10d6) (w 0x3a9c2b9853f0172 0x11dc24582470d9a 0x2dda05cc0e702f6 0x48c3fd882f01d2)) (q (w 0x71c423887b06a2 0x222c073c1b3037e 0x11dc245817b0172 0xd440918b768173) (w 0x45e43d87fb108e 0x2ee20bdc71d1719 0x5ec445443781ae 0x1244223c5e10be6)))) (q (q (q (w 0x122c05c857508ef 0x2ea419288a68b13 0x15cc27d85890d1b 0x2f4443445898172) (w 0x2d042238ba50922 0x16240df80b90916 0x122c34684468b13 0x15cc24884fb088f)) (q (w 0xb9468646a98aea 0x229c3cb8ba90a5e 0x2e9444581c7064a 0x1624354848b0d9a) (w 0x2b4c492452f8172 0x162607680df001e 0x15cc27d8a671ac1 0x1e9466c88a68d53))) (q (q (w 0x45c24982c71752 0x16241fe83f90d52 0x21ec23b853f09fe 0x15d42b984fb0a5e) (w 0x432163c48b0172 0x15d45d488a71d4e 0x4362b984fb0a7e 0x211c0918da312e5)) (q (w 0xb1c417810d821a 0x15d443d835108ee 0x2e629780b90916 0x1e4c07680df001d) (w 0x21ec4458847022e 0x222c6d981a7037a 0x122c29780b901ce 0x2cfc27d85768173))))) (q (q (q (q (w 0x5ec31c849108fe 0x17cc2f0871d05c6 0x13c6b1887681bf 0x266438384f8809f) (w 0x2dc454184430cc6 0x2b4475183f9074e 0xc0c1f986bf0e0a 0x390c2608d5a81db)) (q (w 0x2264422852502ca 0x122c36688f70e86 0xc0c2c285350a66 0x15dc2d983fc822f) (w 0x17cc5d4870509f6 0x69e1d4877082cb 0x14a438280811a7d 0x2ac442242c78a6a))) (q (q (w 0x1c2462a44779086 0x6fc4b988368983 0x1c145b48d671126 0x199c2e344f98d7e) (w 0x2e429a88468a5f 0x16ce361888a8b13 0x2112331c0b90a66 0x198c02788691ae2)) (q (w 0x14cc294848b0ace 0x13d2027c0b90a6a 0x1c1456883f9074e 0x2e429480ed0a26) (w 0x227a076c589009e 0x19543d5826f01e2 0x2a4426883a90b52 0x2f04256810f189a)))) (q (q (q (w 0x19e429585330d9a 0x13e457e873b037e 0xfcc29a8705108e 0xbac05c852901da) (w 0x3a745d4410f809e 0x13c07681bf021e 0x43e6b8886a809f 0x2e429a8529108e)) (q (w 0x2e429988a7009e 0x11dc260888a809f 0x39c076811084df 0x14d4294848b04de) (w 0x14cc453804f0172 0x1d0c431404f8172 0x1cda05cc6e30d9a 0x2cda076c0d5019a))) (q (q (w 0x14fc269846709fe 0x1412088c5750ae6 0x17c0888c71092a 0x32c396872b0e7a) (w 0x335404a81118026 0x91c36681450292 0x6e404a426f8216 0x1b3405c88fb04de)) (q (w 0x257204ac04f0916 0xebc1d4827b0e76 0xfe4184881d019e 0xff421b8cf11772) (w 0x9be1758679037e 0x207439d8bd917d5 0x13c04a830313ce 0x14a43828e5c886f)))))) (q (q (q (q (q (w 0x202c404843708ef 0xc0c4f3826f19c2 0x304a21bc04f012a 0x15d42b984cf0956) (w 0x27e42638d10892b 0x14c429586bd0c22 0x1ccc3ed87bf092a 0x3354379872b0e4e)) (q (w 0x35406683af0752 0x2d7463b81490652 0x91c36684370216 0xbac33c86e30916) (w 0x25418189e704de 0x1c145fc4437809e 0x207439d894f07e6 0x10dc0e288090a4a))) (q (q (w 0x25418189e704de 0x202423b8bd9009e 0x9bc21b81c5129e 0x13c04a830313ce) (w 0x1c14568885884df 0x254670880b086f 0x11de137804f101e 0x15d4628809d07f9)) (q (w 0x44204ec01317b2 0x52424582470d9a 0x106620c8840892b 0x359c22b89731051) (w 0x338424a84190e0a 0x52466a809d0a52 0x9bc23b810b16ba 0x2762458247012a)))) (q (q (q (w 0x6fc407839d1011 0x254137809d038a 0x326c40d4095809e 0x2a6421d88bf01be) (w 0x14cc29f8ea70916 0xbac02780951046 0x13342d38654813b 0x143425584ed062a)) (q (w 0xbac4f3881d013a 0x3a9c36683030cf2 0x208c299853f0ae6 0x203a04ec04f012a) (w 0x13c409809d0722 0x14fc25589d2813b 0x134c26785750ae6 0x9be1cb883c81bf))) (q (q (w 0x37c29988990222 0x5140a48cd50026 0x91c366809d0216 0x205204ec0950916) (w 0x1d0c6c040df809e 0x122c36684199132 0x117c06a8bb888af 0x11de01d84710b56)) (q (w 0x11dc487841910a9 0x134c5ec848b0d9a 0x59c11544198216 0x243c23885ab1502) (w 0x122c123841902aa 0x134c01d84cf035a 0x1e843b641558216 0x2eec14d815482cf))))) (q (q (q (q (w 0x274085809517ba 0x9bc44c415581be 0x37c0dc81550a66 0x207204ec095013a) (w 0x1bc426685ab08da 0x14cc1d98c9f11ae 0x27404a848b1046 0x189c4534155809e)) (q (w 0x25404e81550457 0x2760cf8b14812b 0xd141cd8b0712bd 0x16b20aac6a105ee) (w 0x3142137c64f098e 0x5140a484ad01aa 0x11b6269841f099e 0x2e44338c9310d1))) (q (q (w 0x35459b4477812a 0x15cc26781450956 0x10743c444958a7e 0x1306189840b11b2) (w 0x1e3c39587b70b3d 0x195417683c90f16 0xa8c2d3810901fe 0x24c418a84cf099a)) (q (w 0x13c43c484ab09da 0x19e442384571d4e 0x15d42b9853f0982 0x25406f84770d9a) (w 0x279c450447790d6 0x21ea23bc477009e 0x373415444c1812a 0x18dc1d38a831c1a)))) (q (q (q (w 0x159c262870515a2 0xaa635080df07e6 0x134c24980330929 0x11b62ba846d0292) (w 0x52c575805712b5 0x125620e80d316ce 0x12ac4778af90f11 0xaa426044c78c9e)) (q (w 0x1a27ac4770553 0x4c0198111095a 0x5240a284cf09a6 0x17842f9863a8223) (w 0x195415d8a35113e 0xedc30285a707fa 0x229c1908931062a 0x132408486790922))) (q (q (w 0x3fc24a878909da 0x15d429f824708da 0x122c2b986cd083a 0x1b3426384cd01be) (w 0x37c2b985750a7e 0x11b623b84f510d6 0x1e2449889610629 0x29645f484f10fc2)) (q (w 0x11b443884f51196 0x11dc2ba85730a7e 0x13c4f380df0d9a 0xb1e04a82c6809f) (w 0x21d416384570c65 0x14a404a84c50d9a 0xaa6154804f0a66 0x13e15489df009d))))))) (q (q (q (q (q (q (w 0x13a154c155165d 0x24b44af42c78f0a 0x115e1a28637074e 0xb1c08880f90982) (w 0x37c24582470d9a 0x2482088c04f0606 0x22645378a710f26 0xaa615486331112)) (q (w 0x14d44218437009d 0x13c0aa8111012a 0x2d2422b41558916 0x554319888914de) (w 0x131408885330552 0x13c06f80950916 0x222c1a5809c809f 0x37c02781c50916))) (q (q (w 0x2040b8404f8982 0x2763618876812b 0x21ec06fc113108d 0x205438e848b18aa) (w 0x4464458095013a 0x21a2089c0950139 0x44429981130b66 0x42c20c8bba8223)) (q (w 0x18fc30283148227 0x14fc27884910a1a 0x14cc75385750ae6 0xb8c38e88a710d6) (w 0x13c2e4848b0d9a 0x226204ac0950222 0x2e463b8113078a 0x21e42e58891022e)))) (q (q (q (w 0x85c04a88691126 0x2560278111027a 0x13c2e481651d05 0x306c31f40b9812a) (w 0xe9c29483fb0576 0x2e43098bf716d2 0x25402785c90e0a 0xc9437a40b98d7e)) (q (w 0x21ea088c5a11cee 0x15cc24884fb088e 0x25408889df0aea 0x232a088c0b9009e) (w 0x229a089c883064a 0x13c2e482eb128e 0x44405c811310f6 0xecc38f4117812a))) (q (q (w 0x219c43b887102ab 0x25402785c9022e 0x205204ac1110172 0x16842458e831682) (w 0x14cc06f40b9809e 0x446741804e81bf 0x372c30c847d12b1 0x395c5d48e890cc2)) (q (w 0x168424581110e0a 0x2e41158784822f 0x2e643d8095022e 0xe2a08bc7850129) (w 0x211a0b2c705152e 0x594668821799c2 0x55445341658606 0x594089804f0b92))))) (q (q (q (q (w 0x21ec08b80b9012a 0x2eec2d284d2812b 0x27462a80de8173 0x222c40a871d0102) (w 0x222a040c48b10d6 0x2040dc809d9b66 0x20643d80950f0a 0x6fc41785250d19)) (q (w 0x20402780951d06 0x714073881081bf 0x254040848b01be 0x39041b9856281bf) (w 0x251c453870509f2 0x1a2c435884705d6 0x6fc1f9804f0b92 0x20443d85a10366))) (q (q (w 0x6fc4df80df012a 0x129a040c0950102 0x18e423f8b3f0a42 0xb8c38e817b10de) (w 0x159c088888b0be6 0x20402785c90916 0x37e35584e6812b 0x44e2558e7d0629)) (q (w 0x159c262809501bd 0x318c171888a812b 0x17245d88125001e 0x45e1a88c35046e) (w 0x5564af82d31d41 0x279c1c883311131 0x13c2e484c5022e 0x122c04080951b16)))) (q (q (q (w 0x2ea403f8e88812b 0x44c3e2407f8e0a 0x22841fe8acd0642 0x229c29981bf14b2) (w 0x20bc073810c8227 0x14cc1a8831f0226 0x254088807f114e 0x139c027848b0102)) (q (w 0x1fe2b386ab098a 0x13c2e48331114d 0x122c040807f1b16 0x1fe701814a809f) (w 0x20670983cf1c21 0x203440d8a7f101d 0x23f204aca7709c6 0x74366809509c6))) (q (q (w 0x21aa04ac04f1a7a 0x13c69e801d17a6 0x25409e86ab06d6 0x29fc434409590c2) (w 0x29dc04a885b1122 0x21840278d3d003a 0x39e24c8442812b 0x21b204ac7850129)) (q (w 0x217c43f88b519d2 0x21ac571885c821b 0x21840278a77021a 0x446027889c821b) (w 0x328c1d98b89106d 0x6dc1b488808227 0x217408988831056 0x1aac27188150712)))))) (q (q (q (q (q (w 0x44438d839d07e6 0x257c148810d10c2 0x3ad204ac095021a 0x301c43f8d3d1946) (w 0x13c45b801d10be 0x43640a84e3003b 0x44e4498c3910d1 0x7640138dc71811)) (q (w 0x21744238113072a 0x199c09d810d0216 0x17cc58786690d82 0x2546b2851b0d16) (w 0x3024013410d803a 0x21e4089c3950b3a 0x1b04333871b021a 0x1a2c2f98b0f0cd2))) (q (q (w 0x1e1400e851b012a 0x15ec24f8442821b 0x244c15d852918de 0xecc1fc819f171e) (w 0x2c3c36086b10e36 0x21ec28d868b0be6 0x43400e80951aca 0x2564808818803b)) (q (w 0x1d140688e930e65 0x6dc1fc83fd075a 0x21745da886a821b 0x1a2c08941178222) (w 0x19a433385f30e36 0x222c28d8dcf0d82 0x44e3c28111022e 0x75c1fe82c90ff5)))) (q (q (q (w 0x30244238dc7033e 0x59628d8dcf0d82 0x21740b28e45004d 0x199c33486b113c2) (w 0x45c2f98dcf1aca 0x44c088851b0d16 0x45e5538110804f 0x257c0db829106d1)) (q (w 0xe24450889f105e 0xfcc355885d022e 0x9c38d839d0226 0x18f20bdcaab0222) (w 0xf8472d861d054e 0xe6c41f8b4912be 0x105c604849902ca 0x1ac4360831b13c2))) (q (q (w 0x17cc6e78d650cd2 0x74089802702f6 0x76088871b0a36 0x26ea013c1d70af5) (w 0x6dc11141138966 0x5ee098834082cb 0x21fc425813b1179 0x5c41818a7c83af)) (q (w 0x88e4458111003a 0x19543b482ef0e55 0x8a62d786e70452 0x2a115c04f1201) (w 0x7aa005c71b0112 0x4f475641eb9332 0xecc68a8a9e8553 0x19343ca42c78216))))) (q (q (q (q (w 0x29041ed86eb083e 0x1f0218ac3b7075a 0x16ac26984cd12ea 0xc960668e928637) (w 0x8a462c80d51a31 0x29041ed826f083e 0xedc1d6857f0dd2 0x25d407f895c8453)) (q (w 0x270449c860901e2 0x30c2137c6f10642 0x9be4e0826f01aa 0xc0c38d8b9f114d) (w 0xaa438d83f30112 0xc8608b8223003a 0xfcc190800b10d5 0x88c08b801d0552))) (q (q (w 0xc840058bae8643 0xaa438d83f30112 0x2e00e8223022e 0x238425680f11be9) (w 0x113c51a4089899e 0x7ec09f858d15ea 0x1ccc32a8cd91d2e 0x107c04480ff0992)) (q (w 0xc54372831b0b62 0xeb42bf8677058e 0x3541f84089876e 0xb1c11480890002) (w 0x20143f940018cee 0x7ac2214089904a 0x36ac2bd8089093e 0x14a41fc819f0382)))) (q (q (q (w 0x1c6c28d83f304de 0x45c4830312ce 0x365c49640018d9a 0xd14537895f1b32) (w 0x211c1f0887b108e 0x4435839b10f6 0x2c4b382c7048e 0x7408b82230552)) (q (w 0x134a000ce83113e 0x312a005c109083e 0xacc6e74089895a 0x74088871b0a36) (w 0x1ba426940018002 0x760858a9f13f2 0x32720f5c0011141 0x6840a442238a9e))) (q (q (w 0x16f448c85be8453 0x13c61b81ea84df 0xaa61d987ea809f 0x208a159c785009d) (w 0x44438d86ab172a 0x20540db882e858f 0xc6e1d983f9062b 0x1aac18f836d058e)) (q (w 0x44438d839d0456 0xb1e15983f3009e 0x1c6c35583891b49 0x6242bd43218222) (w 0xd0415c880b0326 0x1fba198c3a70772 0x6940dd880b029a 0x18bc19883f9033e))))))))) (q (q (q (q (q (q (q (q (w 0x202438d85f90c5a 0x18fc4a1857a8663 0x2421784990906 0x170458784f315de) (w 0x1a2c26288ff0ece 0x185c352871b0a36 0x64c15c40098476 0x5944128deb07ce)) (q (w 0x5964b3823b0a52 0xd0415c8189108d 0x6260cf83f9074e 0x6242bd8165113d) (w 0x2c3c316862f10ba 0x8ec30b86a50e36 0xaec15c416592ce 0x6dc1f382b707fa))) (q (q (w 0x8ec352882f108e 0x259c00481650cce 0x13144af8617022e 0xbdc0f5839b0d16) (w 0xb1c1f9832110f6 0x44428d839d0566 0xe242774009809e 0xc6c088871b0d56)) (q (w 0xfcc027839d0456 0xc6450441178566 0x8fc17b86a50b82 0x2c3a0b2c95f0c2e) (w 0xcc41d08a090a4e 0x8fc17b86a50632 0x3c0b2895f0c2e 0x1b74510882482cb)))) (q (q (q (w 0xbdc35280c90632 0x594679895f0476 0xfcc08b832110f6 0x32407280f70566) (w 0x7ac345839d0012 0x444115804f0a36 0x45e11f817a8013 0x98a0b2c27512bd)) (q (w 0x17045e18c7d062e 0x5546bf86170932 0x5944d785db12be 0x7ac262871b0736) (w 0x26004804f0222 0x39ca0aac0b11765 0x373c2e985f31c52 0x13c4af871b0b02))) (q (q (w 0x44428d800903d6 0x13e4f488a28013 0x228a088c00911e5 0x2cf443541658012) (w 0x222a0bdc89f10ba 0x2402788a3129a 0xfbc060404f90d6 0x62657282ca8183)) (q (w 0x52407c87ad14d9 0x7dc3d9884707ce 0x20bc4b981c50b9a 0x4c458141938bf6) (w 0x22c0a880a30256 0x1ecc42383e70396 0x34c417897305b2 0x3a6a0a8c8a7113a))))) (q (q (q (q (w 0x3a4474782c30e66 0x14402c8c2902a2 0x19fc0fb84c50326 0x71400488a30d36) (w 0x18c444e88a7102a 0x2445183f30182 0x21ec44e8815038a 0x227c42e88a102f6)) (q (w 0x228c38a804f0222 0x228a027c86b0012 0x44600480c189c2 0x6e40a4404f809e) (w 0x5ee51f895e82a3 0x15d429f8db915d5 0x3e40a8805b1532 0x21ec1a4869b02f6))) (q (q (w 0x2aa445385330c4e 0x20bc0dc885d0f0a 0x228c2728815073a 0x2284027889d0012) (w 0x21cc43d404f8222 0x13944f389f1102a 0x227438a804f0bb2 0x2aa4453415182ca)) (q (w 0x13944f38151113a 0x1fc2027c04f02ca 0x13a0a8c1bf038e 0x13e00488a309c2) (w 0x5ee35d83bd0ddd 0x1d9c2de898104ed 0x323433386c50d8e 0xf643888613162e)))) (q (q (q (w 0x7ae07b8a3a8327 0x512115c61514ad 0x2dca0c2c183030a 0x8bc50342b38e2a) (w 0x86e10d8cc8856f 0x2c04234864f0999 0xb663928d44858f 0x185426a8a09085d)) (q (w 0xc5e2df85c3067a 0x33406a821b1575 0x894520431985d6 0xe345178a4e8637) (w 0xcc608181448643 0x24b21b4c4d91135 0xecc1fc436d8696 0x7040d587f286e7))) (q (q (w 0x21140d487f88713 0x1341a0438b8712 0xe8632b8ca4873b 0xda21e7c5471a85) (w 0x24b452941118222 0x18f21f7c34b07fe 0x3ac42e343f1890a 0x30a442e43ff8b02)) (q (w 0x10de02d8c848833 0x1b62223c6471a6d 0x44a22bc6d70c86 0x135421941138a2a) (w 0x187c2138bc68867 0x524009814488db 0x89c20f8c968027 0x11fe54d843a88ef)))))) (q (q (q (q (q (w 0x121605d8ac70ee9 0x31fa245c1e90155 0x289a026cd2f009a 0x2a9224ac5c90b82) (w 0x2f45f144c1837a 0x8445168978898f 0x135627e843a8993 0x52401880330b61)) (q (w 0x2c441fd44ed92ea 0x13c63918a3289df 0x9dc4c383790b69 0xf645a5840d050a) (w 0x103417e82de86f3 0x4e227ccb4d09eb 0x70447c44ff817e 0xb660ec82d88a0b))) (q (q (w 0x37c2286c6750611 0x1e7c3ba451b8bbe 0x17cc34445278842 0x16262288c6a8ac7) (w 0x30022cec3b30859 0x66c34f8487091a 0x186421884d6891b 0x1a7c37d86fd0cd2)) (q (w 0x10c623d84308b3f 0x3a622d2c3a70c6d 0x142c39984ab0a7a 0x1ef406a80d3019a) (w 0x16ce703842e8b4f 0x39122dac135133d 0x1934729428f851e 0x180c34785908bf3)))) (q (q (q (w 0x13422c8c63f0c7a 0xf741d145fb8c96 0x28921eec37704e2 0xbdc1a18a470092) (w 0x18b6066872a8c23 0x16be2bf85af15d1 0x18be5488c77000d 0x23e2321c9911965)) (q (w 0x141c41e4647838e 0x8ae213822a8cc7 0x1a6c1a787230a35 0x1a362fa85948d13) (w 0xb5450346a98bbe 0x1ae606686f285ab 0x1af629185150885 0x2362360c27d07f9))) (q (q (w 0x2f2c36946c392b6 0x134467b846f1ada 0x194c17788e101aa 0x19d418483070c9a) (w 0x1b7667285728daf 0x134a372cbc90c7d 0x19d44b241838306 0xb2c1d48ae48dcf)) (q (w 0x4246be82ca8dd3 0x1de43b887330efe 0x1bc61fe83f9052a 0x302237ac1bb07f9) (w 0x105c01546fd8aaa 0x17d42f086408057 0x1a5451482588c83 0x1c26178821a8e0f))))) (q (q (q (q (w 0x281a38dc55d1a2d 0x267238fc1dd14f2 0x1cae50383930c2e 0x294a39dca15132d) (w 0x1a8c115473d85ae 0x30242fa8d488457 0x4d435384d68e87 0x34bc026842e8e8b)) (q (w 0x1d5635087b48ea7 0x1bb23c2c71116d1 0x237c37747898766 0x15d21e2c3c50206) (w 0xf123c7c53b035a 0x1a7c57943c58a76 0x8aa3c9c6190ab2 0x183c377422b8ba6))) (q (q (w 0x16d60e585b48c1f 0x1a9c17f812f0679 0xb9c3928cdc8f2b 0x1eae29d8b868f2f) (w 0x18da3d6c5151371 0x14546f747b78766 0x1ef633a8cac8a2b 0x1efe34784171539)) (q (w 0x118a3a3c7110e8d 0x2b423e0cc090bea 0xad44ac47c58e0a 0xad635f86fb17be) (w 0x31d235fc68b0e0a 0x13b44ae47eb923a 0x18b23f8c57f159e 0x119c163462d81aa)))) (q (q (q (w 0xddc1428eb2858f 0x35400a82a0850b 0x2640ca43778b72 0x26617e815d0682) (w 0x25120aec419028d 0x225c5e1843d08f6 0x179426d89b705a6 0x2b1220cc69706be)) (q (w 0x16e626984cd0c9e 0x1fde07d81011bd1 0x1fe607d81010e59 0x20161da83ab0e61) (w 0x19ca25dc4bb0d91 0x160435284b506fa 0x9da1bec69105ee 0x1a442c0823b1662))) (q (q (w 0x1a4459844b586fa 0xdf425a8dff0d93 0x110a1bec5810d4a 0x19cc2598c090d1a) (w 0x10bc025834106fe 0x9dc34882f70b76 0x1a942c087670d92 0x25e4007437f8c2a)) (q (w 0x10bc108800e885f 0x170c217c23f0423 0x1a942c0837d06fe 0x160421785be86ff) (w 0xdfe1bf86a506fa 0x8462c0837d0421 0xdf6352842b1a3d 0x174c2c0837f0422))))))) (q (q (q (q (q (q (w 0x45e35281168423 0xdfe348820f0c01 0x2092215c0091135 0x494518442f8356) (w 0x170e09b8a30896b 0xbdc52289f712ed 0x1c042bc86f88c03 0x13a44a845799cb6)) (q (w 0x1bbc376829908ea 0x1acc726845107ee 0xa0a346c67511d2 0xb2437a428385fa) (w 0xa5422587568ddb 0x2b1c1fe83f90db2 0xc44b746ef8176 0x59c6c746f58066))) (q (q (w 0x34c60241678846 0x203e0908826901b 0x206e5248bab07b5 0x18ba40ec1e116c9) (w 0x370c19580130076 0xca2317c10b153e 0x1b4a413c3271b1e 0x2b021fbc3f704fa)) (q (w 0x2414c8d30546 0x12c21940018b42 0xdb61ea836c8867 0xf3a1eac0f70991) (w 0x19f466743cf8d8a 0x1aa634186a88993 0x1eb2212c6a70849 0x1a840c947ad8966)))) (q (q (q (w 0x12362af848c8327 0x39221ffc6a507fd 0x3cc015483f8cfa 0x59e01d81668057) (w 0x1102420c1cb133d 0x1c9419044418e3a 0x213633e8d6c8643 0x13ba42bc0cd1d1d)) (q (w 0x19ec32144ef875e 0x57609e815c8c87 0x13b218bc6a5062d 0x172c3f844ed8b96) (w 0xb8c1a582608fe3 0x1c3c362830090b3 0x216e2f487bc8603 0x21ec42fc21110d5))) (q (q (w 0x10ec29e860e90c3 0x2592431cd2b0fc6 0x219e33a87bd04fe 0x1b52434c2711471) (w 0x162a436c6b509d2 0x348c19c486f84f6 0x19f447643438686 0x143c28c844290e3)) (q (w 0x21d61a78a1690e7 0x340243bc4a51571 0x5cc511488188de 0x11ac2348ac09113) (w 0x105c279859a88d7 0x9da448c68f041a 0x225e33782fd1ab2 0x397a000c0011075))))) (q (q (q (q (w 0x98244cc5570392 0xd5c105838105b6 0x22d62d5890e85b7 0x76085801d0a66) (w 0xc5a16dc5e105b5 0x184c3834317846e 0x155c37d48bf8e16 0x11c15c48c58d8a)) (q (w 0x8f62e9823d0b82 0x25922e0c02f0de9 0x1c4459346f58cf2 0x203e0e8880e91af) (w 0x49a46fc6591565 0x1494126412785ee 0x19dc2e58b2891cf 0x20611b808091db))) (q (q (w 0x21960a288650295 0x20a2477c5ed0f79 0x33143f148f78a66 0x1ab6356832691f3) (w 0x17c247dc5030f49 0xecc5d048fd8cf6 0x243e36087bc91ff 0x225a489c07913b1)) (q (w 0xe9c46948978cba 0x247672d87009233 0x1c02490c50716ad 0x15da2ddc4d70b76) (w 0x86448e46ef8dde 0x1a842d685b10c0a 0x248e009895a923b 0x140c2b7844b0da1)))) (q (q (q (w 0x41404489228da3 0x248e29a81ad11b2 0x134a492c07b0151 0x1ac436a492d820a) (w 0x1cc24a1cd431273 0x22044a84731875e 0x2e400e8bba928b 0x2e601f8244803b)) (q (w 0x313a122c4ab1289 0x32d24a2c10b1916 0x28bc2064947890e 0xd64586494d8e46) (w 0xeec65c495790d6 0x25862a68da892b3 0x26a24b7c9b510d5 0x24452444d889a))) (q (q (w 0x25de2438e0892eb 0x30ba4bec0b5000d 0x174c364401b8036 0x5e456a49918b02) (w 0x5e604581cb0332 0x1d2a4cbc6131a11 0x1d4406c8a91075e 0x6410087630ec2)) (q (w 0x131e59a84c68e97 0xb5650382d51af5 0x5223a8c219189d 0x2e140544763838a) (w 0x267e21588a29333 0x21aa4d4c3c11bb9 0xbcc38449299252 0xbdc1a3829685e7)))))) (q (q (q (q (q (w 0x14cc6818a868e13 0x234c65484ce935f 0x1082274c4e909d6 0x236c45249b98f42) (w 0x229c2708391113a 0x25341e88847161a 0x13c443d835b071a 0x2c7c45344f190d6)) (q (w 0xf645a6494d908e 0xf5c1ec894c9377 0x20bc1d288a509f2 0x21d46208b151672) (w 0x1c8c181834f0d36 0xcb42998c4e89f3 0x13e443d88a10442 0x21d642e84f10d0a))) (q (q (w 0x226a395c4030e55 0x1614395494d98f6 0x24fc41786cd0e46 0x26fe3558e230d66) (w 0x227c5a78617140d 0x20bc43a8b39137e 0x1a1439186b3127e 0x1b14221487589e2)) (q (w 0x17dc1e9870d1726 0x1eec31c863f08b2 0x1c362ef86950e46 0x281c3ddc871105d) (w 0x227c386861b05d6 0x229c34284f910f6 0x21ec42e8875167a 0x1c36278868509f2)))) (q (q (q (w 0x229c1d386991299 0x17945ff840d0d5e 0x1c8c386836305c6 0x348441746af8d0a) (w 0x30ec34c83971136 0x148450f469986c6 0x110439e85f30a26 0xcb4391804f0bbe)) (q (w 0x1abc45286990883 0x13c434284f910f6 0x2172278ce8b1842 0x1a1462044f991e2) (w 0x34c3918b8110f6 0x1b2c4d6887a8a43 0x19fc0698521114a 0x2c4c2f9872e8a43))) (q (q (w 0x19841758871114a 0x37b42f1887b0cbe 0xd8c2f28521113e 0x235445345218e46) (w 0x31045ff863310f6 0xe5c452868509b6 0x78c0e6889d108e 0x1c8c1b18521105e)) (q (w 0x1fec08289a0872f 0x24240e681df108e 0x25c43d8689113e 0x2ce444e889b1142) (w 0x1c8c34284e109b6 0x1486278839710ba 0x178e17581e30f75 0xcb232fc2eb10e1))))) (q (q (q (q (w 0x20bc0ef87fb05ea 0x21ec2f1889d0cbe 0xe5c42e8521069e 0x1a0422042f589e2) (w 0xbd445284f1072e 0x267217ac4e5102a 0x4ec42343978c0a 0x1ca44174441839a)) (q (w 0x14cc1c888a50882 0x2292220c4e1113a 0x3104417804f154a 0x110443d838f0d12) (w 0x67c270889d0a66 0x110640a87230d0e 0x280409c80e51659 0x148617b8a470c22))) (q (q (w 0x14d42908c8710f5 0x217459c88a1108e 0x2ffc270889d0b8a 0x11042628815114e) (w 0x1c8c34384e509e2 0x148617a886b06b6 0x15b415c875110f5 0x186c294818b031a)) (q (w 0xf7c1c689b50f6a 0x1a545cd8e0b0a42 0x21ac40a8441114e 0xcb427284f105ea) (w 0x234c3688bce8317 0x63635988670cf2 0x18241128aad0549 0x2e0214ec3c3053a)))) (q (q (q (w 0x12ac368895b01aa 0x133c04484d30c96 0x134a152c10b0cf2 0x14bc38042f59102) (w 0xca414d8df28883 0x17e2278c2eb11c6 0x3142290c8710a0e 0x248c22f452f802a)) (q (w 0x15d429f84670066 0x52429a8b5311b2 0x1d1222fc1ad0026 0x11443e7456d8ab6) (w 0x34a43de81f70e4e 0x34c36f8ced18da 0x32622f1c67510d6 0xbbc2f145f985de))) (q (q (w 0x7d42f1c86b10e2 0xf419b46118dbe 0x1e04435465f807e 0x122e173848a8cff) (w 0x205442e8c290291 0x1abe47787568d33 0x288c4698501077e 0xa4445385431b72)) (q (w 0x21ac5f789b50d42 0xb8c320889f0626 0x205441781050d32 0x67c0f381e303d2) (w 0x111408888a50e4a 0x30b2320c8a1093e 0x224269895b01aa 0x2054082840b11c2)))))))) (q (q (q (q (q (q (w 0x15ec271886b0a52 0x1c9445086411466 0x146424f84451136 0x27743e34641908e) (w 0x32342f48aef0cd2 0x227c3e889c30c7a 0x1d4c3098b1710ba 0x21ac2b283d9126a)) (q (w 0x10f43928a330af6 0x19a628c849f087e 0x20604082371c2d 0xd2c17185db1762) (w 0x7a440a81050d32 0x1904334819f03ce 0x281a334c89b108e 0x171c16f80470572))) (q (q (w 0x45c11f80990cde 0x20bc4b1800f0262 0xf5c3fd8c29101a 0x1a9440a8a3310d6) (w 0x1b2e42d87968133 0x18fc31e85f50bcd 0x20bc2f3cdad0806 0x1fec6148099101a)) (q (w 0x229c56086050d96 0x21ac2948551102a 0x2174519857b09c6 0x1c9433482d903b2) (w 0x127c21e8111114a 0x18142f340998a32 0x229c2f18ac1105e 0x138c2948551102a)))) (q (q (q (w 0x76442e8a330af6 0x2294392864105b2 0x146424f889b0222 0x179e0c580990022) (w 0x20bc03e885b08c5 0x14642a888a70bc6 0x9da03ec4150022 0x18f4363823b0bfa)) (q (w 0x184c58b8c8d0af2 0x1c942b28a0107b2 0x1a9424f843f087a 0xb6403e885c887f) (w 0x15ec2718815087e 0x44445287251466 0x26428c849f1136 0x2ec203ec5e70316))) (q (q (w 0x41421fc6990696 0x7a440a88471402 0x1f40cf81e703b2 0x226c0c580990bce) (w 0x7a40cf843e80fb 0x20540ec8847020a 0x25ba04cc89b03ce 0x1aba21fc36d0626)) (q (w 0x36e41df85090a02 0xb6c44f88d31446 0xcd414888a70a86 0x22845f789b50d42) (w 0xb6c5ac886a85b7 0x4444528699087e 0x20216dc815020a 0x2641a582e30bb6))))) (q (q (q (q (w 0x211c08282db0d32 0x7640f48815105e 0x226c0cf81e703c6 0x21641448d228103) (w 0xb8c2ed8237081a 0xc4c42340998696 0x13d45e241d987ae 0x21ac6d6882f03b2)) (q (w 0x266a0ecc7251466 0x2ccc274850b197e 0x227c51181f711de 0x125451583ff114e) (w 0x159c1a080430b66 0x79e352889b0cea 0x19bc2e380470b65 0xa4430b82b903ce))) (q (q (w 0x147450383930706 0x21ac08888a5105e 0x26442e86a51466 0x226c40a81d90806) (w 0xba461641d98e4a 0xa2627c889e83cf 0x174c2df8dbf0fd1 0x79c1a082890b02)) (q (w 0x28cc43581d901a6 0x205439280990d4a 0x211c37f88a683b3 0x79e1d383d707b2) (w 0x281c144c611105d 0x8ec04c885d114e 0x21ac40a81e703b2 0x229444d87251466)))) (q (q (q (w 0x110a04cc0810222 0x76639283cf16da 0x324261802502fd 0x3e4098815d001e) (w 0x1eb40af8659032e 0x30a4406882f12c6 0x21742bd84a50ff6 0x28cc43582d90a92)) (q (w 0x9625988150e4a 0x2b9c3ba8ccd04a9 0x377c42e8437107e 0x134c41785a30b56) (w 0x20a404488e10016 0x150c1898ab7080e 0x229439283f3020a 0x1264111415d8222))) (q (q (w 0x1c9428e80250886 0x211c16c885d0512 0x229c04c88a102ba 0x229440a81e703b2) (w 0x28cc435889b0222 0x2404392807d0102 0x133a012c4d90ace 0x300c26986d1048a)) (q (w 0x48c44d863311ee 0xe4c64780f90252 0x19d42d08be1105e 0x229c3598025113a) (w 0x1f61a68b15114a 0xe3c040cc57105d 0x229c03e809990d6 0x22741a68b15114a)))))) (q (q (q (q (q (w 0x64a03ec711004a 0x288c453415d86f2 0x20bc283815d0327 0x2c54452807d142e) (w 0x1f61a68025113a 0x22920aec4dd133d 0x74c423815d163e 0x13020aec1dd105e)) (q (w 0x2fdc3a388a50a52 0x20bc0ae88a707b2 0x1f40f287fb03ba 0x1f6012889d0316) (w 0x229444d853513d9 0x211c44e84dd133e 0x5760ee882f03a6 0x2c341c78081114d))) (q (q (w 0x2c54452889d10d6 0x1a844dd4081869a 0x5bc5f083a5114e 0x256a0ecc303114a) (w 0x18cc26984cf095a 0x4a409180111136 0x15120f3c0f90fca 0x954129827b03ee)) (q (w 0x55c19b80510432 0x288c28184fd03ce 0x1acc66087bd10ba 0x229c4508aab0102) (w 0x1f40ae8b15114a 0x9444e834d0316 0x1c4420080e90447 0x2040ec882f142e)))) (q (q (q (w 0xd340c5815d162a 0x76603e8025113a 0xf5c469853b108d 0x3a41118245874e) (w 0x2044538be1105e 0x62c0ae8b15114a 0x206012889d069a 0x2041ec87110819)) (q (w 0xd340ec82fd05be 0x2060c5802502ba 0x20bc0f3836d140d 0x288c281850709fa) (w 0x229449a88a1114e 0x574040834d162a 0x9444e818b00fa 0x2061c7886a80fb))) (q (q (w 0x5761ec8245114d 0x348c0ae83951149 0x19e470c885c82bb 0x7641f78a7a83b3) (w 0x5140a580f9005e 0x21ac44a89370e3a 0x76644e88150722 0x95c65f87f9057d)) (q (w 0x39ac61481f71342 0x1fec40a867510ba 0x14e471d41e7913e 0x524111c7f90f52) (w 0x77c42387fb1852 0x140c40a819f039a 0x2174283882f09fa 0x94e3478a9c848b))))) (q (w 0xdb2144cc290295 0x281c144885d134e 0x7644528507105e 0x205444e87fb0386) (w 0x84014825e8513 0x35e426184e71406 0xd2c15b836d0742 0x2185ae))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5755942663878540451868),(1,8412530502476195242009),(3,1918587496001439842308),(4,16979533911),(5,463922444504342535),(9,17593863946245),(11,178128199131145),(13,405366852517666837),(14,314467903397433403022699077654),(16,337597330832060948489369295473225814442132),(18,123708011634809),(19,77379554490089513994674321),(21,8449347462419258081413),(26,5192920855881567952567665219829790),(38,140203236565127),(39,139103523110999),(46,885524789128048197636),(58,292760367212527647),(62,106115154255993),(63,238708374114566149),(64,12953296948),(65,74357461157846294518423702),(68,51682885181459),(73,9408965504507206557855),(74,15033171992),(75,3800421122591875735577),(76,7121015238332160679988),(78,16979066908),(79,563007134804353069),(89,247720521641435143),(90,468396903785209861),(92,1035927981531652233),(93,4612208486566060204064),(94,232759023551496071958751133700),(96,1843320),(99,66196437058138960729112723),(104,1823973793681547270),(109,1148555359436914878),(111,123159664853113),(112,6678405983748827086872),(115,123709689569484),(118,1842001386330562566),(119,138546988695614),(120,55528894382125),(126,3837377657284981891077),(134,314463066513324601120487686148),(135,1148557008099860532),(136,2072801),(137,140202430685341),(139,8523251546600273862791),(143,689133764974657566),(147,7932928714644005372054),(157,69824827285535),(160,67103020796430335752749201),(161,200664764760108),(166,62871669679760696973426833),(168,702640713217089569),(169,711654512695975969),(170,1033125767164584837124),(174,106115691372641),(176,9408663734191356371094),(177,1148557009912447198),(178,16980574295),(179,3763487110844574400551),(180,9445746397714998100125),(182,544759509646406076895413289100),(184,16980123700),(186,4575283464424686755886),(188,67103057689926729509085329),(189,69825297080375),(193,3210048755436209037334),(194,427876601297051668),(195,109407715909654),(196,2140043014223769698320),(197,2040001),(198,2576175541247168623990706113273909),(199,76473081297118850762317849),(200,67405731727066671241920652),(201,139646366326876),(211,14499433610549794291756),(215,5608458752490387791896),(235,9371954895827145326679),(236,9335061413728718356601),(243,37886405701060813742882461887999762436),(245,1031425481885761669),(255,5922750837791199965689772211765252),(264,127008962437301),(267,711622073277489207),(269,17531453724441157293981700),(271,1764713253186938012756388855562244),(273,1967616583732054703496370835300356),(276,139627533044989960),(277,127008962699471),(278,30829748465705265861550086),(286,71939609694261269792940167),(290,477895635989116808140222603268),(294,990910128676315293),(295,67103020796430335752716433),(297,1031445275376910484),(300,9187550532977523703905),(302,35737148006417),(310,108312969494662),(311,74357719601440902302318798),(321,860288146155643045),(322,1564849),(323,77380661366798127675728055),(324,554655475022839726306501566484),(326,77378373754333265394868369),(327,1099004218327990445),(331,828761849185206425),(334,572013781216280623),(336,544965795038658580),(338,2535600813079384811833130320568345),(340,70126220505415531740192793),(345,1139547610426417249),(346,77380661434359821083853020),(352,1967616585244835444633674426081297),(354,1783461190794838047),(355,468430991934496847),(358,247725469846462489),(362,58336574470668106882711688),(367,12953534641),(377,2029371555881054167044),(378,4686035996358533046294),(384,140203236532443),(387,3557064724),(391,10268876852),(392,9408947493956987871391),(393,391842306719981593),(394,85772108046369),(395,70126220951325229083672745),(396,982941922646356913473246666773),(397,4058752127208975163439),(400,1013416031379955871),(402,391842306787057683),(406,2039894),(407,71939646596761015520010423),(408,247715573772001300),(411,855785096552431766),(415,9076653868811761819798),(417,74356059173770395689255078),(436,1843286),(440,3800421130838347161625),(441,69823350890528),(443,4464359792956422692869),(446,8560329705974398378119),(447,8449626711987857039533),(450,7121271975399778410649),(452,711647910324084761),(453,864777999537676313),(459,77380550659309886483300463),(462,74356280566225577106915463),(482,572010482681241625),(486,38083487868852574695555102),(488,106115691282591),(489,140200686117036),(490,1044961019980849285),(493,495453140528439366),(494,1148556456263803036),(496,105015642783903),(498,140200551743647),(504,9445795929614452318384),(507,4612235521357964099629),(515,572017631654305817),(516,77682892848727232232439986),(517,50033617788953),(524,5111783786199394755964329182699677),(530,7932955736241568268447),(532,74357129229057803783684231),(533,16980295801),(534,572017629976780822),(535,5829873724570430832665),(536,126457864577158),(537,15436669079),(539,184664628830322705),(541,224306412503116),(544,631423777755140872551546732710),(547,68726725247027),(550,563017031415865413),(553,7637744768021773295756),(555,8389492828),(556,1153052362061488304),(558,3837377660033761067016),(559,37782510923137673051947026),(560,38386900045993434027507756),(565,69827377635407),(566,9408884439714182652111),(569,38387453479846891496267846),(571,463918594066161671),(572,9335174033409505534136),(575,123315045723609250320875537),(576,4058752127205888040982),(578,119688268350334854356123680),(581,8301971688004395319432),(582,77076954032733892203765910),(599,1040449725315408017),(602,8523224525002509590663),(604,968373436358566035),(605,74357940935341589365407891),(606,30240126844950),(608,563003286043729937),(611,1906761920934667505250779770560516),(612,68726724976693),(618,15053106167432971141196),(623,16711360598),(630,36573806527539157284364295),(631,292764215503224854),(632,255033179546553311831286497284),(633,124809335308436),(639,7895918115861831000198),(642,35736879570961),(646,563016477431971876),(650,8080394567646874599564),(651,1139531116677685405),(653,1153058410315161784),(655,391848903789715464),(656,4612231007312170688537),(659,25994783133577488414113798),(663,1475906168979655303174),(671,53332622811168),(674,4021840617514677665836),(689,139103724937380),(692,69823350923296),(694,7933045821429597528223),(696,16712130614),(708,4021822604766240948252),(711,572024229395554336),(712,42540407621663385522357847935390417044),(716,1062977070777794724),(718,572017630178107414),(719,633902377621617324592161013894),(722,105009870544921),(723,8214690355266556165292223898001429),(727,3837386693622905561120),(730,67103315912816914783772817),(731,572010485164728352),(732,727940178971566247381821734952),(733,42374213577181429352227435052864430230),(736,47832446869511),(737,8523364137141049639047),(738,140204444524728),(747,8523220013702877814871),(750,1819524072808456224),(760,563017031416061997),(764,4501528025423814238227),(765,67625804152854),(767,16979066932),(768,609140250887782074883392061588),(775,13503588686185123004494),(787,4685909891719199383577),(789,63775634268180),(790,1769943792292634630),(791,3210012722241076428825),(792,391835709717291015),(793,1144031963700273247),(795,53330676531225),(801,563005484932964393),(802,8389361747),(803,53330676359185),(815,855785096552194183),(817,9371648620263943970909),(822,16710811672),(831,1148539963723669556),(836,136904567169207),(838,38388007003774538052255797),(852,1121522216464916676),(854,391851654649405462),(860,2068937015120757474300021983723524),(862,14832746653),(863,1148557009710989532),(864,59927746158624),(865,2089328376747784434528494993686532),(868,1044961022799421613),(871,4095636594410358423596),(872,4612235521360111845453),(875,309521583627809532748539043862),(878,123314012683421475182051360),(880,122406949154115208255578133),(882,633897239760711477156027613318),(883,563016477566214180),(884,160951247718120915927900160016),(886,35736879603729),(887,309520072249196623919476908064),(888,1764730585253850304371336180547588),(889,30829305680793252013326340),(890,66524144902180),(894,8449613206687204286623),(895,572025877991768095),(899,633902378322665666335762530401),(900,100617461989529),(907,51683154124822),(908,571983915489803958286568579094),(909,9408947481310657765533),(911,77380661164109754017226905),(916,563003286043729945),(917,633901471001080129458791719069),(918,218254266122244),(920,14351859657960319279148),(921,222652312633348),(922,3318039),(923,224851335888900),(924,99516138307731),(925,1153027619828261021),(927,3252489),(928,3350793),(929,9003051565392896573645),(930,8191322758108935544991),(931,1148544913472233662),(933,16617114677895795567237251366784270357),(934,3252501),(935,571992889958408224),(937,1148544913942167758),(938,1148539963723669676),(939,3320765255823988736044),(940,2576168106353119658525710400978976),(942,14315123785353289572356),(943,3219749),(944,3252517),(945,436884899660742664),(946,3350821),(947,1044962122311065775),(949,3252519),(951,3350823),(952,216057927548972),(953,14646976032994075500562),(954,217707194990636),(955,213861052039244),(956,222105241501740),(957,224854020571180),(960,1148539963723669685),(961,9408947493957323702462),(962,1148555359436914881),(963,3837377672678950117382),(964,572024230267854903),(967,572010484358963225),(968,3350847),(969,140204712845519),(970,968375087236694163),(972,3252549),(973,1108007568553853078),(975,3252551),(976,3318087),(978,222657145061452),(979,1787978535861379090),(980,217709342736460),(981,572010485164269593),(983,314465183056012789434441646124),(985,69825498456095),(986,1148553159809441964),(987,572010483352526873),(988,3318097),(990,69827377963116),(991,1031445275376517253),(992,69219120722229034256801932),(993,34088820334614),(994,17114833101),(997,7674552683927042113669),(998,468429891147571241),(1000,125352446599209),(1004,35060804330885832736030724),(1007,35060804330885834145431558),(1010,100615582834820),(1011,391848905400533023),(1013,9408965499556988379308),(1014,140202833862860),(1016,20106662774517447867734071207283277828),(1018,314467601055266492132563820548),(1019,19647369056666439204921348),(1020,1787946096174227460),(1026,1751935993403244575),(1027,16979828788),(1031,6789117975588439728263),(1037,906210194384796718875747663942),(1038,9408852909568585605265),(1043,88859811125191751070040070),(1044,69827377741871),(1055,562979093835259945),(1056,67102135271649454511538321),(1062,68725651185700),(1067,522446696249237523),(1071,127008962437172),(1072,127008961380404),(1073,15053115177380602298444),(1074,15089828488004130512916),(1075,4686036011199792324653),(1076,138551351435420),(1078,68727262142555),(1079,35062833733974060490432557),(1081,15101305038),(1083,8301823051074750234764),(1088,69827377619015),(1092,4686036011198315733013),(1096,8560320695473521459333),(1098,1139516812153790485),(1099,1031424931995697321),(1100,77077101530108245583274134),(1114,38387195225429858958237718),(1119,9408961001457939103841),(1122,9445881518898898518175),(1128,463924093772251215),(1129,69827377741886),(1131,9408884439712974512304),(1133,572025878662799391),(1134,1071984270166614182),(1135,1130504673687797908),(1136,51682885394454),(1137,34088551882774),(1138,391847256133115935),(1139,1139528916379541661),(1140,69827377922140),(1141,87421443301508),(1142,544994935452770372),(1143,572025880273788973),(1145,1253496),(1146,983064),(1147,572025878663061551),(1148,1652882090032988199),(1149,14942425702990713929806),(1150,68727664844845),(1151,572010483352526877),(1152,1253472),(1153,75264192389006769999233048),(1154,9408668240539762811030),(1155,9408807852679108116639),(1157,833201119059836952),(1158,7932955736791659724950),(1159,4686036011200463347744),(1160,77380661164109754017243289),(1161,7674624745370176069774),(1162,869283249036443676),(1163,572017632124198943),(1164,105011884302430),(1165,84122639171612),(1166,5172564151739347282571593406758982),(1167,139103053660364),(1168,563003285104205849),(1170,62871706577752443885592718),(1171,184665178854596613),(1172,77078282130749906077515828),(1173,123614657439076978249580550),(1174,423386198426509337),(1175,140200551833772),(1176,69825498669118),(1177,238713322386694149),(1178,1148524020133863584),(1180,137997098844252),(1181,6567757048903082606739),(1182,563017031416029213),(1184,12147925126),(1185,633902377326338797427066044508),(1186,4685972942113311342617),(1187,15436669071),(1188,5152286701149998147341654684778638),(1189,68723033915428),(1191,711652310518341665),(1192,4095636601008770613294),(1193,819741999438700567),(1194,62870636653085369849487502),(1195,1148524018590228532),(1196,140206803957557218117685623181800013733892),(1197,31133160660864922755940356),(1198,2140029502323630850052),(1199,16980025518),(1200,9445881507354093674656),(1201,100615985537171),(1202,63775365832740),(1203,572004985794191385),(1204,4538421519069932724260),(1205,1121496924677243028),(1206,572010484829143110),(1207,12953436212),(1208,34088551882790),(1209,16979968157),(1210,8322490455),(1211,14362927247),(1212,1044961022799282309),(1213,3837377660034230853670),(1214,257507245719818253582884552710),(1215,571992890495377446),(1216,77380034150470326601253037),(1217,119860794851473),(1218,1153058410315186360),(1219,140204578291884),(1220,140204444541112),(1221,423386198426705945),(1222,4685909891719534927897),(1223,9445804950007846592688),(1224,127008962420909),(1225,67626274054214),(1226,106115691176093),(1227,9408879932815751700639),(1228,435803256211433811426660827228),(1230,77380550686333686760472748),(1233,74357940935341591244529842),(1234,38387896237737305700835372),(1236,2068961776641626276041733942878212),(1237,74355948497810652302508182),(1239,314474552673922236670552981580),(1240,1148554809681100897),(1241,633902378211985201893505482950),(1243,12148129949),(1244,1824005133320118278),(1246,1121500773102297238),(1248,69825297104947),(1250,4685864843627626668057),(1251,563013731270172692),(1252,9408947493956786569375),(1253,122602056810528),(1254,9445881518899099697311),(1255,81915763957782),(1256,9445881522749001547966),(1258,69825095983126),(1259,86867257270295),(1261,17249017920),(1265,9371657643955940237345),(1266,9224480056518695641235),(1267,1139537711398584407),(1269,101553347939368098071150657),(1271,5111771392894879038909064716451988),(1272,1153058409375260853),(1273,35737349365785),(1275,9408668240540568223894),(1277,77378373754333815486283921),(1278,7674633752569565028488),(1279,9187519006128649724039),(1280,963857191877664901),(1281,118209782145156),(1282,79167588868105),(1283,12953436317),(1285,38387490413869084560539692),(1286,436884902143983641),(1287,995397782700515474),(1288,9445602264933327036576),(1289,9445602261084029583517),(1290,12953460893),(1291,9445602261634724921501),(1292,4990042272347147856988088550359193),(1293,609136323133165828765366542398),(1294,9445602261634590695569),(1296,8523224525002509770911),(1297,69827377963100),(1299,126451958226985),(1301,77380661366797577248817318),(1302,1022418282630906004),(1307,9408668240540769550486),(1313,8523251547150365376687),(1314,9002839869819446468756),(1316,544992186539229222),(1317,572025877991792671),(1318,1783495277937418316),(1320,1121500773102297223),(1322,9445881518900173586611),(1324,572010484829118496),(1325,69827377872958),(1326,9445881518899099844780),(1327,1148518522441425049),(1328,9445881510652762488991),(1329,35737148137504),(1330,77380661402821424854696095),(1332,32946549349750620708782124),(1333,19275915559573569869821912760382242852),(1337,138553766912117),(1338,100066161860671),(1344,13503588675189469765710),(1345,9445881522749001416894),(1346,1787959290313760772),(1348,495452590638030889),(1349,436899747496984607),(1350,35738087587871),(1351,25993897505195122300600324),(1353,122609975935006),(1354,968380035039142047),(1357,563003284902903825),(1358,1098999269787467924),(1359,391851654649405465),(1360,1148557007630377119),(1361,108313439338637),(1362,563003286043754525),(1363,1843224),(1365,126455112474729),(1367,391843407506776071),(1370,9445602261634589638672),(1371,69825297080351),(1374,279253416822431769),(1375,38083524784860919274766366),(1376,69827377872990),(1377,1153061706232332447),(1379,68727262117947),(1380,9408965508355497582782),(1381,69827176046639),(1386,7674633752569565028492),(1388,436899747228819487),(1389,9445881521099733590175),(1390,53198639737299335484866695),(1391,4280131070491999150116),(1392,9408979025199143248053),(1395,2361444477154332344336),(1397,405368501919383568),(1398,1153061699789250623),(1402,544994935452770340),(1403,9798975495),(1404,3837386691975785865248),(1405,1008928926440464542),(1406,463906499438460975),(1407,2089231806845254059076751080964100),(1408,468430992672694351),(1410,35737148063761),(1412,85770296369245),(1413,468430990793400358),(1414,1148524020201070752),(1417,1153060609606852828),(1419,140203236270257),(1420,9445777926760882086064),(1421,563013731874471981),(1422,3578961113414436593686),(1424,7010591510958125006983),(1425,9298163434072474353694),(1429,9408708773486836048025),(1430,604183654732200676539210301572),(1434,423386197420032007),(1436,1153058410180960440),(1437,436896997979987999),(1438,55529028624425),(1441,1121526065091354820),(1442,52896666541324006669254792),(1443,824246153117843588),(1444,100615985488004),(1448,1035925232349929606),(1449,563003285842878496),(1450,391858252256043033),(1453,436878302859436054),(1454,436884899660742676),(1455,1153061707239112879),(1456,71939646596753318401589398),(1461,9445881514501254799550),(1462,1153061707440578750),(1463,9445881514501254660255),(1464,1153061706232479903),(1466,279253417023758361),(1468,572025878461554743),(1469,74357461301979076927676551),(1470,1139538264443338916),(1471,4686035998007800373303),(1472,68723168157716),(1473,292763115857379348),(1476,35738288889881),(1477,35737819144217),(1480,9408852908469007302810),(1481,1153061706366836926),(1483,571992890495377430),(1484,7563957791726800871560),(1486,544965795038601241),(1488,53330676531229),(1489,42207532655818064186526380050776989832),(1491,7932955736241568268438),(1492,140204712960220),(1494,1139547611433074872),(1497,1033125766064871882756),(1499,8449437548707872800916),(1500,66524144902164),(1502,99517681868945),(1503,8301958157414907936913),(1506,8523251547150365376678),(1510,1148545463832068262),(1511,38386715538020300621275180),(1515,727940178971584252433408524294),(1516,51682885427219),(1517,1121496924677243037),(1520,572025878662783005),(1522,563000534513369133),(1523,391858251249369095),(1526,122601385639958),(1528,63475837468680579533742201),(1530,436871705521192977),(1534,9408961009155393257656),(1537,572025879535558743),(1540,125908712800453),(1541,3468379737510098706453),(1542,140204444541154),(1543,9445854496202427916457),(1544,1130537661654139028),(1546,436900847075991577),(1550,571987392802971689),(1551,53330676416537),(1552,2039832),(1553,544996034964398118),(1554,4464566959640202780692),(1555,463926291520200745),(1556,83572547723273),(1561,3837386660635610390535),(1564,463901001746030614),(1565,1139547611432681641),(1566,2990417),(1567,47833453633555),(1569,69827176177711),(1570,391843405828882440),(1572,10846928735012546469897),(1574,47832447107091),(1575,423386197419933721),(1576,1475820599486753849348),(1577,287232314215278665492485783558),(1579,572025880273756189),(1581,1819489987276906528),(1582,563003286044024861),(1583,4058752127205888016406),(1584,572013781216305199),(1587,9445795937860856701104),(1588,9076622342514455814294),(1592,1783478785128718412),(1593,1031424932129742981),(1594,9408965508355497320620),(1595,391847256133115929),(1596,572004986935042073),(1597,572025878663061566),(1599,140203236565158),(1604,3837138962656239230993),(1606,9445881521099197178046),(1608,572025880273846364),(1610,3210048751038498021398),(1619,38387232159441056772317225),(1621,463904850170945558),(1623,2576175538225075449395465706487852),(1625,55528894382121),(1629,2089231806845364757556692634509333),(1630,222852783928994738480156295172),(1631,63775634268196),(1632,572024229798355023),(1633,122408203811973330150506500),(1637,1842020078028251140),(1642,391843405828792327),(1643,30829748429675369062522886),(1644,1819524072808636460),(1647,554003234286264358),(1648,436896996973273119),(1649,240189082819664412155060797484),(1651,35061247124807245332103209),(1653,63475357754257671850197139),(1654,391835709247488007),(1655,98531291680769657035685929),(1657,391848903789715476),(1659,123616465476733266517180420),(1660,5172583969358076896419974768468118),(1661,440756830163169145189180882972),(1662,906210194384828244073138995238),(1663,4280086028997496553522),(1665,572025877991931983),(1666,1148541614802854033),(1667,1148548761964495038),(1671,3837314625581896466439),(1673,4095641094161963606038),(1677,67704494910301063121977368),(1682,628947897897719350262158770324),(1686,55528894308372),(1687,140203236565190),(1688,9408695262138332397718),(1692,1035923583082487951),(1696,1153061709118496958),(1697,9445881521098123124919),(1701,98530332310453589293457414),(1702,9003074084491283038376),(1703,7010591510957521100935),(1704,54709649410832983379918876),(1705,1819489987813892140),(1707,140200686117045),(1711,1153061707239055532),(1717,67627750170660),(1719,5756032705080064180249),(1721,4280113056093489889316),(1723,1148522920622334109),(1725,53199193144132843315757192),(1726,144128933447737351),(1729,58337386136381010359820311),(1730,391830211957825556),(1731,140202699489439),(1736,10847144930335655264275),(1737,1004407726102994969),(1738,8523251547150365376681),(1744,8523220020303169265814),(1747,522477483715870765),(1755,4949383369999090273135759551856788),(1757,74355690216362675144237088),(1758,6382978816356022435886),(1760,9076843046387410395302),(1761,391843406298685460),(1762,123710025072799),(1769,716158662817661060),(1770,463922444504784918),(1773,572024227046481959),(1777,3837386691973973352455),(1778,1035927981732978822),(1779,4021840609816753848364),(1787,418872699906048006),(1788,292749920375586836),(1789,15089828479207433445385),(1792,70126220757663846895968406),(1794,53198602834803988945272968),(1814,140204712583325),(1815,8264843959344669401113),(1817,67102135271650004401569934),(1827,71334740861516989099909265),(1829,68727664771125),(1830,68727664902197),(1831,68726725247029),(1833,68727665008732),(1834,84122438606985),(1837,1130507972356915350),(1839,67103463518288104782012566),(1841,702645111263600673),(1845,125355600846953),(1850,1022421581367271574),(1856,126451958227045),(1857,126459139006569),(1858,3763563672035219521540),(1860,16980353230),(1861,2039904),(1862,983136),(1865,391830761445163027),(1869,1819524072808480800),(1874,981896879624298639),(1877,136354475475031),(1879,83571004678231),(1883,76473081315150296534720662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x217444f8e6b0f99 0x2a3c4b18af6856f 0x524111831f108e 0x70c20782b7082e) (w 0x229c52685748447 0x104456d84930f32 0x79c15b88470036 0x88c54e86590d1e)) (q (w 0x140c27d84c50d4e 0x70c283882f09fa 0x33406a80c90ff6 0x139c42e8c29102a) (w 0x57414480c90042 0x141c4178a0709f6 0x8644e81d9114a 0x79e24e861d0b21))) (q (q (w 0x21e11c80870571 0x1512063c2ff018d 0x20fc35987bd1982 0x186c17488a1114e) (w 0x8e40438ba70c2e 0x79c60480c7001e 0x104c27384bf1406 0x103c15b8585082e)) (q (w 0x13f428184fb02ba 0x217450382d70726 0x20bc01081df1426 0x1f40ec88a50a0e) (w 0x31e012889d0316 0x15412b809f15cd 0x39ac0fb8787197e 0x79e42e8675113e)))) (q (q (q (w 0x13ec0638a9d09cd 0x77c50981e70d1e 0x281c14880210136 0x20542818507105e) (w 0x764452889d07e6 0x26e0c5802500fa 0x7d40f8802d12b9 0xc1c00782ef05da)) (q (w 0x32407180f30616 0x77c509885d0136 0x19d450382910042 0x7644528507105e) (w 0x9444e818b00fa 0x17bc17681428043 0x26e33a87bd0616 0x31e29b860d1581))) (q (q (w 0x1ef4071c27f060d 0x1cb406387a88287 0xc1c17781fd0fb2 0x21720efc6750616) (w 0xb9c17187fb17ea 0x26c063854483cf 0x15ac375409b8286 0x365445084ed1416)) (q (w 0x77c0fb885d0696 0xba432882ed0136 0x50c3de830b060e 0x13f4281867502ba) (w 0x8438888a70d66 0x9444e81d9114a 0xae204dc07d102a 0x281c0458605045e))))) (q (q (q (q (w 0x15ac42387fb1582 0x141c41781ad0386 0x13b42998a80818f 0x161c18286550f4e) (w 0x13b445041df819a 0xc2417486511b2a 0x280c48641df83be 0xc2444882e909ce)) (q (w 0x151444f827f0bc2 0x13ec33a87bd03be 0x1f843d4834b0192 0x163c21d87370f4a) (w 0x1acc0ae82e3018e 0x13f40108711114e 0x764452889d0a06 0x33406a818b004a))) (q (q (w 0x31e03e88150136 0x1efc44f8e6b08b9 0xdc4238963001e 0x18c40a4889b0202) (w 0x10ec39b802d00aa 0x110a0efc85d0b1e 0x2b5428a84530946 0x88e1738077140e)) (q (w 0x88c0078087140d 0x2b044b182e70c0a 0x70c2b588470ff6 0x31c12281df035a) (w 0x26c06480d5019a 0x8438888a70d66 0x140c28384fd105e 0x764452815d09f6)))) (q (q (q (w 0x1f440a8025113a 0xae430d81928043 0x57450382390122 0x14a43aa4087908e) (w 0x288c048c573114e 0x88c3fd81c30726 0x20544b18087001e 0x7340ec88a5113a)) (q (w 0x1f40128847142a 0x1eac04840878042 0x24650381ad04e2 0x2054012889d010e) (w 0x2052043c02100fa 0x14a44cc40918122 0x4c40ca819b02ee 0x3cc3fd800f010a))) (q (q (w 0x7340f38bf512c6 0x5740648091108e 0x1f440a8025113a 0x21e043885d0042) (w 0x24d44a1819f1395 0x20bc04381930e22 0x19d440a80210a42 0x227403e81d9114a)) (q (w 0x272c3c04021804a 0x1ca4299889a810f 0x141c3d58847152a 0x6e42838087114e) (w 0x84435838f105e 0x1f440a81d9114a 0x17ba010c025113a 0x1f62258497187a)))))) (q (q (q (q (q (w 0x117c0a280b7099d 0x22b2043c105035a 0x2445440918012 0x31e00488aa8137) (w 0x5e57a80171ae5 0xf220aec503195d 0x32f20bbc7710f16 0x225c18b419381aa)) (q (w 0x16042ea876706a6 0x6e634182111a9a 0x3a0ecc4bb0885 0x17d413b81d9082e) (w 0x1a0c34b81b90bee 0x160412c86150ece 0x12c6dd41b98baa 0x1a5c0dc823f13fe))) (q (q (w 0x1acc72641b9838a 0x6e45a185e9114e 0x8444358581181a 0x165c0f7894a8373) (w 0xba417e82770bee 0x17542c087670372 0x6e6108886b0d06 0x19b42728c031045)) (q (w 0x175412c86050372 0x6e64528581181a 0x76618580cd18a5 0x222c43d82b30371) (w 0x397a0dcc87b0d12 0x193472641df8aae 0x6e60dc8e8a83cf 0x290a108c1e70615)))) (q (q (q (w 0xcbc383422387d2 0xe001886a847f 0x1062122c3d71a9d 0x197418b42598c2e) (w 0x21ec1a98c0f0cb6 0x279c44d42898bb2 0x27c426d8291914a 0x1a1459c83550bb2)) (q (w 0xfac45f42b790f6 0xafe43d8e8b0bb2 0x23f465f858f0d9d 0x7143a781f71806) (w 0xb5e435867d0d66 0x6e42d0888b113e 0xd3c15b832d1842 0x21ec4f886851672))) (q (q (w 0x217215bc5d91d16 0xa2645382b70512 0xa2614482bf108d 0x17643098187047d) (w 0x14d43428b3910f6 0x3084144832d020a 0x222a0c3c8a71d16 0xd3c14481870f66)) (q (w 0x21ec74586851672 0x2cb45108a00830f 0xbdc07a89b70c02 0xa2623886ce847f) (w 0x229215bc9db030d 0xb660c382bf8e2a 0xcb443d85d71d15 0xb6c16b885c85b7))))) (q (q (q (q (w 0x1684181889f1842 0xcb415b8e8b0372 0x80c12c42d785b2 0x6e411f8bdb136e) (w 0xd240c387230e2a 0x139434b868710f6 0x131415b8c5d105e 0xb641968e8b0a66)) (q (w 0x1c2c45382d710d6 0x14ac38b4187830e 0x1bcc01881488373 0x42c63b83af0652) (w 0x35406682eb038a 0x16840c382471116 0x222c0c3810b16ba 0x21ac1af89888063))) (q (q (w 0x9661d483f8847f 0xc64538031047d 0x229c01883631311 0x8fe6c880d88063) (w 0xade19382f30655 0x339a16bc61f16d5 0x4ec42242d985d6 0xbce6ab89fa85b7)) (q (w 0xc5e33d89691c99 0x66604583ed0331 0xcbe4458b7f1149 0x136c4528b7f1135) (w 0x30ec4538e8b030e 0x21ac34b835f1312 0x13e159804e866b 0x229c45f8d931361)))) (q (q (q (w 0x136c44d804f065e 0x17646108e8b030e 0x13e0c5888b066a 0x13c181818f0659) (w 0x222a0c7cc21027a 0x3a1426742b38316 0x63e0c788a4865f 0x2f3219aca8511c5)) (q (w 0x2dfc159434f8432 0x63e0c3818f065a 0xd5633e8da70da5 0x20fc5c083190ee9) (w 0x63c745431985d6 0xc4745418f914e 0x1b8c0c5898906ca 0x13c181832d031e))) (q (q (w 0x61c18f8c21027a 0x13e1af886a8063 0xdcc47481730615 0x35ba0b9c67d05d6) (w 0xea43984187836e 0xd6e1ad886a831f 0x1cb462985eb0f51 0x1ad406780d717ce)) (q (w 0x394c5dc84570c96 0xd7e33a82eb17ca 0x264a1b1c5310add 0xd961af8e5308ce) (w 0x1de2127c55f049d 0x1964608436d81a2 0x28c020843086f3 0x1064a3807912aa))))))) (q (q (q (q (q (q (w 0x110a1c1c90f19b1 0x1dc54e84150a2a 0x21a1c7c1cb0d7a 0x3d443540878a6a) (w 0xe462ae89cc81eb 0x21aa1cac67d138d 0xbec43543a1937a 0xe960e2814a85f7)) (q (w 0xd521e7c4fd0ae5 0x17ac36c43ef8ca6 0x10063858b7087ff 0x2312201c68f0e85) (w 0xd64435440f87d6 0x6dc0698b8286b3 0x393413d8d6a882b 0x106633c86c107fa))) (q (q (w 0x21aa1ccc39910d5 0xc7443542038406 0xd261a4886a863b 0x21aa1c0c38110d5) (w 0x374435438d871a 0x396072886a81bb 0x21aa075c0eb10d5 0x1a4c43540f781ee)) (q (w 0x1176348886a887f 0x21aa1abc35710d5 0x824435435d86ba 0xd161a2886a8413) (w 0x21aa1a3c34710d5 0xbe443542f785ee 0xe1e1c3886a85f3 0x21aa105c20b10d5)))) (q (q (q (w 0xc0c1b7420f841e 0xdae181836a86df 0x84a1b3c30306cd 0xe6c43542138606) (w 0x117e4db886a8737 0x21aa233c96b10d5 0x297c435449593e2 0x12ce522886a893f)) (q (w 0x21aa25dc9ef10d5 0x28dc43544bf92be 0x13a64fd886a8987 0x21aa27aca2d10d5) (w 0x93443544b98972 0x13e64a0886a849b 0x21aa280ca1d10d5 0x2ad4435453794a2))) (q (q (w 0x1596586886a8a73 0x21aa2bccbf110d5 0x1ce44354297852e 0x16465db886a8af7) (w 0x21aa2d1cbdb10d5 0x31a443545b3977a 0x1756639886a8b8f 0x21aa19fc33f10d5)) (q (w 0x38443545d79a4a 0x17666d0886a81c3 0x21aa2f1cdb710d5 0x354443545e79aee) (w 0xf561ea886a8bd3 0x21aa190c32110d5 0x1804435460d95c2 0xdfe1bf886a8c03))))) (q (q (q (q (w 0x21aa308c6c910d5 0xd0c43541eb83d6 0x49e093886a8687 0x21aa30ac8df10d5) (w 0x1c24435461d91ce 0xa4618182908c83 0x21aa181c99110d5 0x22240a442f385e6)) (q (w 0xd7e283835e8cb3 0xd7c29883650add 0xbe4339435f8a0e 0x1a7c3cd43658d8e) (w 0x151c288881c8cb7 0x1cb40688e928a23 0xeb466c87750c62 0x2e84531874f124e))) (q (q (w 0x19f4108465d837e 0x5a60e781688423 0x19a6110894518bd 0x255a336c27d10dd) (w 0x154c37b467383ca 0x1ef2341c69f0d8a 0x7c60f8825104fa 0x4fc396853f0f51)) (q (w 0x44444e425181aa 0x1a4642f80028d0f 0x199632b86650639 0x17ba0dec1bd1535) (w 0x1b54726869388a2 0xba418e46978cfa 0x137e26f88ae8d33 0x18e2357c18f0eb9)))) (q (q (q (w 0x2ee231cc9d1050a 0x24ea26fc4df0192 0x3c08f86b585f6 0x1a4a08fc849061e) (w 0x9ac65f84c903ee 0x1b062838e528d27 0xe72362c5070729 0x83c2cc439d8096)) (q (w 0x22d43fa46c98bee 0x14cc0858c4f131a 0x173c33446cb81aa 0x19843c146698216) (w 0x18361a4860c8cc3 0x2db21c1c38307f1 0x42c1e446d58e1e 0x218c2558791099e))) (q (q (w 0x1dc22943c992a2 0x124c16544538b66 0x201414a877d0eae 0xfe429f83cf151a) (w 0x14fe59d841907fa 0x140c27e827d0eb1 0x39340e28c4307fa 0x9f633a86b311d2)) (q (w 0x2ada36cc52d079d 0x129401346df8a76 0x2b2c1498cde804f 0x25c401b88e28527) (w 0x1bde3268be4806f 0x69a1b0c36110b9 0x209c4718769075e 0x1617580050162)))))) (q (q (q (q (q (w 0x1584007847d0f95 0x6540cd815f02b6 0x69e1dd88e48163 0xf0e1e18ddb12e1) (w 0x24cc23ec7330bb9 0xe3e079838e8e0f 0x11ac303854108e5 0x8e41f38ba688e7)) (q (w 0x1640a54239826e 0x1c3661987068e13 0x2a6c36c87a50705 0x137444d4383838e) (w 0x9a6134885c8e2f 0x217238ec6150df1 0xbec18e420b8416 0x27f422f472381ba))) (q (q (w 0x1cbe58485728e4f 0x129a0ebc1d70e2d 0x116431f84a79726 0x25bc1e986730c36) (w 0xe0416f84e3071a 0x129e57d84a68c7f 0x180c2c986650e39 0x2d7c57d84a70c7a)) (q (w 0x25bc1e986730c36 0x5c41c68717098a 0xd64488863f09c6 0x1ffa253c38105be) (w 0x54c42588330346 0x20f44f18aa482a7 0x75c1d3863311a6 0x13141ac850109d2)))) (q (q (q (w 0x5c445280810e2e 0x68e0f284a709c6 0x74c4b783d11421 0x15ca0e9c38d06b2) (w 0x18cc63d81e58cc6 0x229438b8901098a 0x74c0a984a702e2 0xe9c04084e30346)) (q (w 0xe041ac82df081a 0x245409d882a85bf 0x229404085b70a0e 0x18cc0f2871702e2) (w 0x22940408717098a 0x129c16f81d702e2 0x138c0d181d302a6 0x26445241538102))) (q (q (w 0x54a04cc8f302e2 0x26445341538e22 0x23cc010890102a6 0x19442e4099861e) (w 0x54e283845680cb 0x263a0d1c26510b9 0x34bc3098753162e 0x1e120e9c5d30e22)) (q (w 0x110c2ac846d0cce 0x7965cc844283af 0x16fc20d82191929 0xd3a132c10b0b7a) (w 0x2a7c19582df8836 0x42c1328661074e 0x3a132c69d0c26 0x7dc18b40dd81ba))))) (q (q (q (q (w 0xd3e23a86ce862f 0x19344e083598f12 0x105414a87d88703 0x5141fe802f07f2) (w 0xf4606986790296 0xdc0aac01902a9 0x117a236c8e3082b 0xd1417b8339045e)) (q (w 0x1dc03380a288eb 0x49408e82af001e 0x130c23a8a190672 0xbdc1cc845f125e) (w 0x127c3f983470d42 0x11d6371831f0bd2 0x117c03b801f1689 0x3840958467001e))) (q (q (w 0xd2429b83a10672 0x3861f586a105ee 0x22c15384a30151 0x93c221807b08be) (w 0xbdc1a080a983be 0x6420efc3eb0d42 0x139a0c8c55f0d7a 0x398c07081df026a)) (q (w 0x71c23a894f0fde 0x67c2b381bf0366 0x77e250892481c3 0x31d21d0c4a50155) (w 0x1fb413882ab09ee 0x128422f817f02da 0x3d428e800d0142 0x1ec3f6881c8143)))) (q (q (q (w 0x14741d080a1014a 0x205407089008143 0xcfc0458d38814b 0x33ec2a883eb0336) (w 0xbdc18f8187104a 0x6ac35086e3033e 0x110a070c0a5036e 0x341c2a3854d03be)) (q (w 0x2d441f482af0562 0x179c698416d8486 0x33e41c4819f02da 0x5b605282f701c2) (w 0xd0401f80450141 0x33e41c4816d0bce 0x294350819f05ee 0x179c19f416d81c2))) (q (q (w 0x38635080e102da 0x212c1f580a902c1 0xbdc07088330ffe 0x6ac0e281c1033e) (w 0x110a054c0a5036e 0x1c3c36a8169118a 0x38635083eb0aa2 0x58605281c5113a)) (q (w 0x23c3118433091d 0x110c22f854d0936 0x30c0628bbf1722 0x23e500800f09fe) (w 0x23c021803d0141 0x5841c484d90a3a 0x4f40e280a9113a 0x2992021c19f014a)))))))) (q (q (q (q (q (q (q (w 0x23e2a886a10e1e 0x143c221816b0281 0x662050c2730a32 0x23a062c275141e) (w 0xfac2a880c50142 0x61c412812b1a0a 0x6dc054889d0086 0x67c05281c50356)) (q (w 0x23e2a889968087 0x88c22f40a18086 0x2a617b80a5868e 0x12402585e71455) (w 0x184c38780a90272 0x202a024c0a10086 0x110c5df838b035e 0x188468385470a9a))) (q (q (w 0x47406185e708be 0x10c1f98049017e 0x69440540498142 0x10bc404404b836e) (w 0x124271804b8096 0x188468340498142 0x12c1cc892f08be 0x28402481290a96)) (q (w 0x6ac40c40498086 0x4d4050c94f1096 0xc427340a98252 0x29402480a90086) (w 0x2092052c04305ee 0x20ca054c1bf0366 0x127c0548d1b034a 0x124371831f027a)))) (q (q (q (w 0x38bc40c40a9814a 0x29405480bf9cc6 0x23c05f40498092 0x117a025c0430096) (w 0x1a8417b85e70106 0x12e02580430092 0xd1c350843f0c01 0x1261f980490096)) (q (w 0x12d402480eb01b9 0xbdc021804b068e 0xcf432b84b28087 0xbdc32f803f07c2) (w 0x6cc27288b88093 0x1394428404b89c6 0x3ba025c1230096 0x22a404d85430772))) (q (q (w 0x4a402181b3117a 0x15e2041c4e30096 0x133c254864104da 0x21243198009114a) (w 0x12c04188551096 0x4a40918125023a 0x12e271804301f2 0x5443ff81bb1065)) (q (w 0x7c33285c708be 0x67c075815700ce 0x20e02584e3068e 0x23e342869b0bad) (w 0x20ba04dc1bf1235 0x95a052c901037e 0x21745558c7b07ea 0x144030806d023e))))) (q (q (q (q (w 0x55c0e380830ff6 0x67c26e8807114a 0x176432081ef114e 0x10c02580a508be) (w 0x20e480809b068e 0x1241f3808b0161 0x117c04188511006 0x55c0e384e309ba)) (q (w 0x240404d808f033e 0x29402183470096 0x10c0d9889c8087 0x12640a804389c6) (w 0x1ffa025c8470356 0x2062041c7ef038a 0x1fea047c1c1038e 0x1134476409b8382))) (q (q (w 0xc52052c6750bd6 0xf9c22f40438086 0x21dc03d8dc48153 0x129422f81790116) (w 0x2140ca40a98152 0x67c0548042810b 0x10c04d80488087 0x12c02481c5113a)) (q (w 0x126004887c8087 0xf3a025cc270005 0x1b643d7409b90da 0x1a8420740a98b1e) (w 0x20e04780828163 0x33aa047c70f12c1 0x129424540c38256 0x37633e8cbe818b)))) (q (q (q (w 0xd0a075c43d0805 0x185c11e40ef85ee 0x49634f8390823f 0xa4a095c6090635) (w 0x3cc0c841398532 0x5462e5881a8283 0x310a0b0c69d0b75 0x75416a416d8d66)) (q (w 0x61e382863882f3 0x12a0c8c41d08e5 0x7d410f404b8b0a 0x666202872a832b) (w 0x21720d2c57f09d9 0xb7442e41af8bca 0x77e102885c8377 0x2172101c20310b9))) (q (q (w 0xb8c42e4205859e 0x88e2f0885c843f 0x217211ec5db10b9 0xd2c42e425786a6) (w 0x9ce1ab885c84db 0x2172149c2e510b9 0xb4442e429985a6 0x1b6036885c8557)) (q (w 0x2172035c06b10b9 0x18c42e406980d2 0x826104885c80c7 0x2172167c35110b9) (w 0x8bc42e42d1868a 0x8c6118885c845f 0x2172119c23310b9 0x81c42e4237846e)))))) (q (q (q (q (q (w 0x836106885c840f 0x217212dc25b10b9 0xd7442e4235846a 0x13e027885c85a7) (w 0x2172130c26110b9 0x99c42e425f84be 0x98e131885c84cf 0x90a120c2470481)) (q (w 0x91c10a4243848e 0x84e1238212842b 0xdba038c24700e1 0x91c1b542d5848e) (w 0x91e123836685bb 0x166a171c4fd1515 0x84a172c45d0416 0xa2e2cd85950516))) (q (q (w 0x229a18ac21f04cd 0x79c286431b8d42 0xcfe09e84e683cf 0xd063508a550671) (w 0x2eca1a1c3610e3d 0x2de05b86450a0e 0xb92120c2ad0481 0x9b419b42ad8446)) (q (w 0x281a1a2c3d7046e 0x4d41eb8337045e 0x9b4206434b84da 0xd4e12e8e9a86a3) (w 0x194c68741c18382 0x5da1abc3090f0e 0x1a545fe435d8286 0xdae318870686cf)))) (q (q (q (w 0xdbe1ef87470b3d 0xe020c4cacb0311 0xc9c19582f1053e 0x11a443686ee85e3) (w 0x11c41e443818aee 0x300c4c686d102f6 0x14cc5bf8c7b11ee 0xbc21c4c13b0d66)) (q (w 0x1acc1d9878911fa 0x51c00a830c85e3 0x8f4131414781aa 0x3a1c5c293046e) (w 0x96e00f825b0f2a 0xf4218ac26d0629 0x3a03fc0d300fe 0xcdc4f28391846a))) (q (q (w 0x1a1412b869b1cea 0x1fe0db807e8743 0x6ee0dd829904ed 0xf462fa84130b31) (w 0x42c5aa85a90979 0x275c40a43f58c9e 0xe9c3378a1a8807 0x1c6407c8337067a)) (q (w 0x802202c6a5046e 0xbb406e830b0032 0xd42176c75f0ee2 0xd3450b435187b2) (w 0x103e1048640881b 0x175a217c20d12f1 0x68a219c43f068e 0x99a21ec2691bca))))) (q (q (q (q (w 0xa0e19b833d0506 0x1642226c22f04ed 0x7dc1ab44678416 0x8dc11e826686af) (w 0x11ce2e8897a88d3 0x11be268846f099d 0x1be223acb0b0611 0x379a245c6290c6a)) (q (w 0x1924369448f88a2 0x127e0d78bac8937 0x68a250c06315b9 0x6bc1b341a38506) (w 0xedc3048a5a86cf 0x17b40fd858a894f 0x14cc00544a98cfa 0xfc623d83f0896b))) (q (q (w 0x1c6a23dcc6709ad 0x8bc07744c38d3e 0x9a2077c38d12de 0x8c401f82770406) (w 0x5ac023819c807f 0x231409986c70cb6 0xd459183df0986 0x3634f800d10a6)) (q (w 0xd6604852304a5 0x3e44298b2306dd 0xdbe1018260808f 0xd0630d822f0681) (w 0x37021f8c3f108f5 0xcc223dc23d0466 0xa41094331835a 0x88c10585988053)))) (q (q (q (w 0x133e60485f50427 0x29241ed88f902a1 0xbce0f482f282a3 0x39a01fc03f04c1) (w 0x8f410f88d708b2 0x1b92073c6130602 0x8f430b8233023e 0x47e10f8a070b02)) (q (w 0x3a103c2070b2d 0x19603283db80d6 0x77e14181df0721 0xc72141c2ff00c9) (w 0x4dc09342ff8412 0x1d5a093c2d1046a 0x1041f2413795f2 0x13b61d883f889d3))) (q (q (w 0x13de10087610fa5 0x4941f286251591 0xb9410986c90cce 0x33fa092c2230aba) (w 0xf6c134421389d6 0x117c1c38299007e 0xb4c22e87230446 0x330c278403f8416)) (q (w 0xfe41d48d530d5e 0x1a5a172c6e70832 0x2a8440543db89ee 0xd0450343e59042) (w 0x242c408880907b2 0x97a1a0c71107e6 0x40402f44eb8432 0x52c1838145002a))))))) (q (q (q (q (q (q (w 0x3124019847489e3 0x1fe43f881490402 0x13c406680d50e66 0x1de439f87610ed6) (w 0xa5433c83ab058a 0x18ac6f382108067 0x1d8410081e688eb 0x106454682c51bce)) (q (w 0x1adc1ed80dc83cf 0x11d406a81e7079a 0xbb43bf82cb1536 0x19e460f83f9052a) (w 0x110a0f3c1c50832 0x7460e88899049e 0x93e20c856b17c9 0xb2a176c5eb1c9d))) (q (q (w 0x93c26344758efa 0x1b9c00c82eb0e96 0x10845eb424f9702 0x542210c57f034a) (w 0x9741d48d531372 0x19b437444c78c6e 0x16bc60f83f9098e 0x7142bf8af9034a)) (q (w 0x13c628186ee898f 0xa16199828504bd 0xcce0a28dfb0295 0xbac55e89590661) (w 0x1940dd846889ef 0x2d845e2811d07c6 0x8f411b88dd059e 0x1a0c0eb44ff8c26)))) (q (q (q (w 0x26ca0ebc6130e22 0x199c04945018d3a 0x99a049c69d08f6 0x8ce11e82990466) (w 0x184c11e845903ad 0x1d220ebc21f0e22 0x6406c846d031e 0x7ec002c00501b3)) (q (w 0x52406689a8831f 0x2dd408182cd0026 0x7ee17581ad0662 0x298428081bb1301) (w 0x184c34e85510622 0x99e3878301047a 0xf8c49781bb06dd 0xbdc1688237178a))) (q (q (w 0x2240034299847a 0xcc615782428603 0x5821b7c24b0541 0xfe20b0c9050ce2) (w 0x1643968b83058a 0x5140a580fb0202 0x19ac0b040fb835a 0x9da0b0c907026a)) (q (w 0xf043ba436586ca 0x268a15bc2b70776 0x15439643bb85f2 0x17602e825487c7) (w 0xa32022c0450661 0x134120425587b2 0xbac41f404d98fe 0xb141f181488483))))) (q (q (q (q (w 0x1643fb428d8fee 0x2be2162c14b028a 0xcc63ab8de70936 0x1614198843509e1) (w 0xb8c1d584c50006 0xa32198c3b5038a 0xb14146c933019a 0x19d40d98a630662)) (q (w 0xebc1d48318858b 0x74609181d08663 0x19e229806703c9 0x10a20f2c46d0dcd) (w 0x7945c043e38266 0x10a627c860083cb 0x1f143c9891f0d7d 0x374c0bf446d8d3e))) (q (q (w 0x148c03d806300d2 0x20520bfc2931732 0x141c1c0449b89ba 0x1ec250438198ba) (w 0x12861c78443001e 0xddc06682e51141 0x714452887b1702 0x1c04489898689e3)) (q (w 0x186424e808d0572 0x12f422183a70432 0x4fc149817f11c6 0x44c172819f0106) (w 0x20cc06480cd01aa 0x2e2c5ce8b811096 0x13c445b887f1176 0x126c09e869f08da)))) (q (q (q (w 0x49620b81248573 0x98a172c46d1149 0x211a278c20b0446 0x1282280c87b1716) (w 0x131c44f44a18396 0x110c26784c79d06 0x133e08984c50dc6 0xf8c0078125098d)) (q (w 0x1b8c41784b9099e 0x21ec258869f098a 0x71433a83810a02 0xae424d82e51142) (w 0x2d6c1f24125913a 0x2e7441742b99076 0x6fe0df838087cb 0x12f41d382190881))) (q (q (w 0x109c26b80f911c6 0xe06258869f0c3e 0x6fa092c1251115 0xf0427b44278cf2) (w 0x20540d68b7506ee 0x13741bbc8a1108e 0x1a7c3da827910f6 0x3402382b88883)) (q (w 0x20ba006c7110dc6 0x1ac400680478d82 0x13741ef84c30df6 0x1c4423684410302) (w 0x36092889d0d3e 0x137442381fb1029 0x3444e85a110f6 0x109c0028b8083f7)))))) (q (q (q (q (q (w 0x20b2002c8130dce 0xae608989c90b4a 0x3241d3837901b5 0x2e0431b852308aa) (w 0x17f444583e50c76 0x1429082b90886 0x1684172887b0702 0x6ec26e81d7047a)) (q (w 0x1a7c188827704f2 0x340fd80930c26 0x3654284bc800b 0x1ed2002c0051139) (w 0x1a7c09280db871a 0x13b44454125800a 0x21ec24d8847035a 0x7ee44e812503ae))) (q (q (w 0x29cc0df845f105d 0x1a7c18882770606 0x222c23680930c26 0x4940eb81fb114a) (w 0x1644e846d000a 0x1484049ca07105d 0x11b445284dd102a 0x1a7c3da8271113a)) (q (w 0x396c2178a02824b 0x186c11787eb0cc2 0x1efa0fdc22304ea 0x15f42d6427181e6) (w 0x1c0417e86050812 0x357c0fd898704ee 0x1a3c258869f125e 0x16140f3881483f7)))) (q (q (q (w 0x2a6c09b42b98dc6 0x227c0198a8d0afe 0xae44508847102a 0xfe414a84190136) (w 0x19e418f80a107fa 0xce00282e509ba 0xd046a185071271 0x19e418f88130e22)) (q (w 0x9ac2a284c8826f 0x20bc1c987b484d7 0x4dc290888b0573 0x137434f82e50066) (w 0x81a019c89d000a 0x1a3c11181fb0bee 0x24742be857f1186 0x106c1f5846d1192))) (q (q (w 0x7ee25881350e8a 0xf6c2c3891d1141 0x18ac35b84c90032 0xa5420c83cd01ba) (w 0xc7c37183fd07f2 0x67c1f581810cf2 0x222c261882e8303 0x13740c081370a42)) (q (w 0x1d144a3819b0836 0x7ec09a83eb0962 0xce0028033113a 0x222a09bc71106a1) (w 0xe9c40a889d0c6e 0x75c11b85bf0cc2 0xcc309823d0303 0xce00284dd0d3e))))) (q (q (q (q (w 0x49440a81e71115 0x1b8c452889d1d02 0x1418f84dd08da 0x184c0c041258066) (w 0x1a7c01985c9024a 0xbfa019c00509ba 0x4bc0a2800f0192 0x49c16882f701f2)) (q (w 0x60621f8428824b 0x4bc00780f705fd 0xbdc16881270302 0x14019867f087e) (w 0xb62002c4d90d3e 0x1443d888b0662 0xe4c41740338cf2 0x148415c8032825f))) (q (q (w 0xce34f82e50936 0x72c020c0410e89 0xb143fd88470b6a 0x307c31b82bb0592) (w 0x20542588a271142 0xa320c0c82f09ba 0x307c31b80fb0586 0x58442340fb838a)) (q (w 0x60431b80fb074e 0xb5440a888b0a42 0x1401984dd0d56 0x1484097403385ca) (w 0xb9401987b5102a 0xce44e84dd0d3e 0x110c2c0837f06c9 0x12344a3808b1812)))) (q (q (q (w 0x12c434f84d70336 0x114c1c7408b887e 0x22a097c1cb087e 0x2dec09984d709d2) (w 0x16cc0e5812f001e 0x44c25c84b10d3e 0x4be32387fa8117 0x14040df882f0116)) (q (w 0x205400186751116 0xb9401984dd098a 0xcc34f80db000a 0x19d40df81808117) (w 0x131426e88150d22 0x19fc4454005800a 0xcc172808b000a 0xce0818228800b))) (q (q (w 0x1626c80051139 0x2e62045cc0904a5 0x40412840db83b6 0x6b40a58149019a) (w 0x40e3e288a48203 0x142ac85530886 0xed440284748267 0x106416083fd07f2)) (q (w 0x15d408182e3151a 0x154c22184450a52 0x143718a930ab2 0x3ec44541619116) (w 0x1424d86e31526 0x88c58c40fb82c2 0x1db43cf842082c3 0x12a43d287a906ee))))))))) (q (q (q (q (q (q (q (q (w 0x58444f857f15f2 0x75c45288a105c6 0x12443e28711043e 0x157429484c50aea) (w 0x15642a98443088a 0x2a4c07d849b027a 0x24a0b0c0050dc6 0x229422c85210c36)) (q (w 0x17243e28711043e 0x15642a9844302c2 0x24e07d849b000a 0x17d4045817d08c5) (w 0x15642a984431812 0x6946fb4161800a 0xf4c646404b8096 0x18f422d85fd06f2))) (q (q (w 0x3244508613162e 0x7dc18388570096 0x14844178161113e 0x13ec24887110266) (w 0x14a426285730aea 0x142ac85530886 0x24c07d849b0cf2 0x1b8c0d68a928097)) (q (w 0x49c09284288127 0x1a7c445850105a2 0x24c025843f0aba 0x20ba07dc0050936) (w 0x3ec2b985070102 0x110c29487c5114a 0x24c02585590aa6 0x40a07dc0050936)))) (q (q (q (w 0x13ec126882f0e52 0x302422185290ae6 0x12c26280fb0006 0x15642a9849b0126) (w 0x142a5889d000a 0x15a41c18188800b 0x2e6475280aa8097 0x24e5cc89830396)) (q (w 0x1445340ab8526 0x244c2ad8e3281f7 0x72c09a849d011a 0x282c48b87568207) (w 0x19e41d982d8824b 0x20fc6598de68267 0x9e417e844c82c3 0x2aa0bec33b066e))) (q (q (w 0x40c25040ab8396 0x228a0c0c9630526 0x5f466c418989b6 0xf844d5417d874e) (w 0x7ee613889e83af 0x1652103c55b0df9 0x2c4c3338b7d0052 0x8a6110897e8053)) (q (w 0x1a042ef85f30051 0x83413140298e2a 0x155402085b4849b 0x3a020c1cb096e) (w 0x5a4221406380c6 0x5a60e7808f0e1e 0x65a0e7c2ab1af5 0x734096815b132a))))) (q (q (q (q (w 0x1dc0348178825b 0x5e63518b7a82b7 0x60634585170301 0x2e9a01ac0350885) (w 0x251c3a28671008a 0x97a0cbc19b008b 0x1c441a1419b8562 0x174c3b38a0684a3)) (q (w 0x4d40cb42538b02 0x97e4c38c74832f 0x2e613080b904d1 0x155402082e11081) (w 0x98e26c889c8083 0x35f2146c5f915fd 0x17c450542ab8386 0x19f43598c030dbe))) (q (q (w 0x147408981688563 0x23a42c486d282d3 0x8dc70042b98d66 0xb0e02b87328583) (w 0x3340fb85cd0e19 0x256c26942c5838a 0xb964bb894885c3 0x952128c21f04a1)) (q (w 0x1940ab425585ce 0xbfe167840485fb 0x8dc19e82830345 0x68e16786a5047a) (w 0x48c0e4896305f9 0x2e8a141c0e9059e 0x88c126431187ce 0xcc63828a82849b)))) (q (q (q (w 0xd063ab86b71279 0x2b1a032c11d00c9 0x6e44ad411d89fa 0xbac085898d028e) (w 0x256a1a1c5330112 0xd46281856b0112 0x1a403b85150155 0xd960c4889a8157)) (q (w 0x110c60484f30d51 0x1c2c05883eb0802 0x76299801c86ef 0x75a1bcc2b31145) (w 0xa4c134831103be 0x18e034806283af 0x27141bc406983ae 0x361c19841d786ca))) (q (q (w 0x1f1463b83a714ea 0xde44538695114a 0x77e0eb83651146 0x14a42988dbd14b9) (w 0x11144ad898b0527 0x29d420081130886 0x9645a983a7075e 0x228441781c507f2)) (q (w 0x35406980cd113a 0xc445386951702 0x77c1bc83651146 0x186448f41d783ae) (w 0x1a543428163056a 0x75c43d41638f8a 0x33417041d78182 0x95c4c241df81aa)))))) (q (q (q (q (q (w 0x228c0d781d70d36 0xde41b9887a83af 0x7144e2887e856b 0x75c3908379056a) (w 0x1c2c45388a306ca 0x75a15ac8a303ae 0xe8215fc8a3057e 0xcec399866b0022)) (q (w 0xc4450417d82fa 0xf3c0ef8b5c85c3 0x77e29985b70a06 0x3e407f810902f9) (w 0xb8412b869b03be 0x18dc1d388a3056a 0x22741b28379057e 0x5f645181d70e42))) (q (q (w 0x1a45a480f30155 0x2fc050808312c6 0x4f40c4817d033e 0x1c843858379035e) (w 0xad412b869b03ae 0x75c38588a71146 0x189c43d40699146 0x110c60486a88107)) (q (w 0x2ae17088a28143 0x2fe45385c5113d 0x1a41b2809710f5 0xe7c01440f38156) (w 0x1f7a014c8a30a4a 0xa4417417d82da 0x11f2014c069113e 0x77c49980ff0212)))) (q (q (q (w 0xb146964189838a 0xde432e80ab0052 0x624452836500d2 0xde41b280ab00d2) (w 0x1f0422140299d1a 0x1b5430c82868157 0xa601488a68313 0x1e1a0ebc0d30d89)) (q (w 0xddc44f85cd0c62 0x1af422282e10192 0x229403481d7105e 0xfac20084430f8a) (w 0x3cc014870b0162 0xd941bc81c51146 0x104405581fa83bf 0x28143ce84a300f6))) (q (q (w 0x1af40ef83a510ca 0x229449981d7105e 0x100422184450f8a 0x1a41b283eb0162) (w 0x1c2c1bc81c505c2 0x2c645180f30052 0x24cc5a985030d85 0x20bc71688a50ae6)) (q (w 0x100c29a8b1d064a 0x1a409e80b1108e 0x7141b280f305c2 0x3a34451802906f2) (w 0x1a623c851a8053 0x2ee2014c02911e9 0x32058c0290d96 0x1d6a006c77519ae))))) (q (q (q (q (w 0x14b44718159150a 0x1aec0bd83bd06ea 0x34c4b28019078a 0x19e4175830b019a) (w 0x4d41a240f38052 0x5ee079831882b3 0x20c2048c0911191 0xcd20ebc83b0012)) (q (w 0x2b1c5f28775157e 0x77e17580290cf2 0x2092099c1330051 0x56641b882b02b2) (w 0x22c20fdc22f0671 0xf7c5b741118222 0x1fc01442578e26 0x234c1a78a5a80ff))) (q (q (w 0x169c3ea428782ee 0x19e4264869308a2 0x19bc2e142b58052 0xc54130825b06fa) (w 0x8dc11e821f04da 0x3ae075844284b7 0x9b646780051161 0x2542096c12d001d)) (q (w 0x234c27e846b0546 0x1eac3c786d11582 0xa433c86b30a76 0xafe47780288547) (w 0xb163ee8a4d0c1d 0xa2c10381790259 0x174c34786bd04e2 0x5e6258822b0b02)))) (q (q (q (w 0x2b1a145c7250e75 0xa433c84c90b12 0x212400288548623 0x47e08f8198862b) (w 0x32ea031c0630715 0xf1c52d419985d6 0xedc50643198c12 0x3ec01441398272)) (q (w 0x1260248886864b 0x18aa071c0e30421 0xc9a198c0290cf2 0xbac1de80dd082a) (w 0x2e0420a8964864f 0x19e41d98b9702e6 0xfbc4b641738052 0xa6c52d43358d66))) (q (q (w 0xa45658473053e 0xf9c590429f8d66 0x14941388973001e 0x624026427192c6) (w 0x1d4c2e9849905ae 0xbc0a5404d8e1e 0x4444544189828a 0x1d60d580748223)) (q (w 0x27216bcbb90051 0x21ea04ec2d701a6 0x21f212dc88b04b6 0x27412d888d0042) (w 0x96e45288a10052 0xb0207dc0fb1135 0x20bc4238135073e 0x226c11e88a510f6))))))) (q (q (q (q (q (q (w 0x1fc3db87b31142 0xd16131889a8677 0x226a12dc25b0676 0x96e12d833b864a) (w 0x1314148c2910121 0x222a12dc02904b6 0xd9643d834f8042 0x10920acc1591059)) (q (w 0x7bc2b1437587c2 0xa461282a1113e 0x96c450888b112a 0xa400288a70266) (w 0x84014413384b6 0x3ada150c13310f6 0x98c3d98847026a 0x222c03f882f10f6))) (q (q (w 0x96c35582a105aa 0x229c45080290266 0x4ce4528029000a 0x42c25e836f1889) (w 0x2241b5425b8052 0xa42131c533038a 0x21ea099c0290266 0xa4445809d0042)) (q (w 0x7141b988a6813b 0xc2a148c029000a 0x1cd408c82a185de 0x2e0c0a281890ef2) (w 0x71401486790662 0x81c1f1800e8233 0xdae2588c090f7e 0x227c0d2873306a5)))) (q (q (q (w 0x145c54e87fb06d6 0x1a9c29280c30302 0x1a2c43d882f108e 0x324014807f0962) (w 0x4e408c80cd01aa 0x1ecc14884c5038a 0x15c1508a8e8187 0x20bc42381810ff6)) (q (w 0x1314014867910f6 0xbe0a2814b005e 0xbc064836b1539 0x1a9c292851712c6) (w 0x21ec41788471d06 0x168403f87b30186 0x1a2c14881c50052 0x144538133013a))) (q (q (w 0x10ac014402f8052 0xea40cc402f805e 0xff41fc896504f6 0x2bf40e286791772) (w 0x22ca061c02905d6 0x12400481d71c5a 0x1c3208cc07f0186 0xa42e7867910ae)) (q (w 0x211c09a82708273 0x7dc43d882f113e 0xb5403f87b30272 0x8a40e286ab07e6) (w 0xa4017809d0266 0x4e4131889a8273 0x462017c02f013a 0x2740178029064a))))) (q (q (q (q (w 0x24088402f8266 0x62407f82c2813b 0x1a1a088c1450296 0x337c375402f805e) (w 0x229208cc609043a 0x2ee443d402f805e 0x222c290882f0696 0x4ce44d88470052)) (q (w 0xba09cc1591061 0x155409641338266 0x5fc257844302b6 0xb408382ab0ff6) (w 0x20bc423800d039a 0x148444d88a11116 0x1acc1e180f310ce 0x354064802f0052))) (q (q (w 0xd2c43d400d8266 0xb644d888b108e 0xa4290800d0272 0x3601782a3005e) (w 0xa433c862b06b9 0x22046058a58820f 0x4741e4412d8a66 0x1b44083812d12a2)) (q (w 0x14cc47b8c0311a6 0x19e400680870162 0x9f4014802f0d66 0x20c2006c029005e) (w 0xcea058c83d000a 0x3abc014400d801a 0x6645c0400d801a 0x3cc43382eb053a)))) (q (q (q (w 0x3ce01480fb0052 0x2bac0a1805301d9 0x140c09281010876 0x14ec3c786df05c6) (w 0x20bc01681ad0f56 0xa466080f30a42 0x3ec017800d0d66 0x9f4014402d8052)) (q (w 0xa4017802d01f6 0x10ec27e8a22805b 0x1b441a1810701da 0x14cc13e808711a6) (w 0x1acc25a8cc111ee 0x370a029c0290cf2 0x14c42b585030326 0x51c0dc82a503be))) (q (q (w 0x89411382eb0cf2 0x21c014810b097a 0x140c26a40f380a6 0x15ac1a884d2823b) (w 0xb1c2ba41338372 0x19445eb41398a62 0x542ba830d0996 0xccc66587b1092e)) (q (w 0x13f408e87770ede 0x514084814b0a06 0x50e01481390cf2 0x5403e84470619) (w 0x56014867900ae 0x54665847f18a1 0x14ac2658151002b 0x4e40a185730aee)))))) (q (q (q (q (q (w 0x4240a5862b00a6 0xa433c814501fe 0x5662a282108287 0xc320adc4fd0a06) (w 0x15d432984930a5e 0xa433c853111a2 0x15dc295801482ff 0x50c2e5815b0ae6)) (q (w 0x42407f817f01e6 0x56014814b028a 0xa433c88e1028d 0x5640fe83068287) (w 0x13f4281811d0e6e 0x16b430587708297 0x23442dc864f0ed2 0x2c044814b083a))) (q (q (w 0x19e431580f30ad6 0x5601480e3002a 0xe52079cb0106c5 0x23440ac4015802a) (w 0xe54329850309fa 0x38c00a85cb0616 0xaaa00ac0290cf2 0x52e06a80ed1996)) (q (w 0x2a6c0a5811d0db9 0x193c6f181488297 0x256c0768cf71996 0x35428184fd023a) (w 0x115a0acc139019a 0x15dc2958aeb0896 0x4e40a581590ae6 0xd54100415b802a)))) (q (q (q (w 0x332c2fd86530dae 0x4744ad876519ee 0x1f20bfc0290a06 0x15dc426845704fe) (w 0x19e40a5809b02fe 0x172c00a80cd01aa 0x7620a5c02902b6 0x2c329864b06aa)) (q (w 0x172c0a5853111a2 0x52e014867902b6 0xc142fd841f03b1 0xa433c86d71ca6) (w 0x115c2f5895a82b7 0x33406a815b02a2 0x5460148679158e 0x5420bfc6f71c95))) (q (q (w 0x56c2e5857f01e6 0x4fc0dc813302fe 0x14c00a80d50296 0x34016802f0052) (w 0x5642e581e6802b 0x2b1c01480c3038a 0x30c14a83cd0c56 0x18dc60f8419010e)) (q (w 0xb40298015038a 0xbc0148679001a 0x1cb200ac345001b 0x9443d402d81fe) (w 0x3ce44e80c39116 0xa2a099c0291772 0x20bc11e8725023e 0x2274450888b108e))))) (q (q (q (q (w 0x34c3668c77074e 0x3401780f30266 0xa3208fc029002a 0x318443383bd028e) (w 0xbac63b810b07ea 0x4ce35980290cf2 0x4cc0a5c0f30051 0x142c21a83108267)) (q (w 0x3b43c587c90796 0x77c10982d70c5a 0x51c25e8227044a 0x31dc08583f5173a) (w 0x52c014867905d6 0xbc00a811f0266 0x107c30740ed801a 0x1de444087e30e66))) (q (q (w 0x24b40a183550ef6 0x194c25683bf078e 0x1acc63c86ff0a86 0x60c0a4411f820a) (w 0xee0828cd50076 0x4ce01486b91771 0x6140d4808918a1 0x2d7a0a1cdc3188a)) (q (w 0xd54503864b17da 0x229c392882f0332 0x31dc1d382eb1116 0xec0998143113a) (w 0x69c16681470782 0x47c0a582eb18ee 0x3b400a81050626 0x3401780290cf2)))) (q (q (q (w 0x133408484228077 0x10e429e84ab13aa 0x227c1068b4681db 0x9e415f80630582) (w 0x258c0e08cd90ff6 0x21ec11e868d0b4e 0x292c4508847105e 0x288c3de8451138a)) (q (w 0x3b428540638052 0x38c3bd87a30f92 0x11440b680630662 0x1fc0148a230f7a) (w 0x2a3420c86f080c7 0x33406a80290356 0x229c1338846819b 0x41606680d59142))) (q (q (w 0x22740828cf301a9 0xbc006803b00c6 0x4fc20c8cd880c7 0x169c29e89d511a6) (w 0x64433c80d30572 0xa451187bd08a2 0x14f400587d8820b 0x7f43ab80290cf2)) (q (w 0xcc407183071bce 0x1ef42288191094e 0x2e08280291446 0x20bc082c55102d1) (w 0x34c06688a7108e 0x20bc070887a819b 0x33cc03f88a7108e 0x2c44e80cd1702)))))))) (q (q (q (q (q (q (q (w 0xbc01d800d00c6 0x16c080400b802a 0x24c4534400d95d6 0x5dc6608c2715be) (w 0xa7c15f80dd050e 0xa4359867903ee 0x13f4235800c802b 0x1eac29d878f0a06)) (q (w 0x22c0648106801b 0x155446981190d7a 0x289c0cb85290ab6 0x5444f81791142) (w 0x21ec1eb81cd0052 0x20bc44d88471116 0xa444e827d0a42 0xee60e817a802b))) (q (q (w 0x227401d800d0029 0x56005802f06d2 0x38c014867902f9 0x340c15c405b99da) (w 0x58409f865313aa 0x16c06140638bba 0x18a02dc02904b6 0x5b415a84510b4e)) (q (w 0x1acc33c88e91c9a 0xa2a031c0d30052 0x18c445802505ba 0x1aac02d80d3105e) (w 0x2c00a80290ace 0x3ca02dc847005e 0x159c02d89670276 0x3b202dc029002a)))) (q (q (q (w 0x1b4416289510f3e 0x300c2998053025a 0xa4359867911ee 0xec00688d3020e) (w 0x227447b853304c6 0x2c017801500b6 0x5601480fb001b 0xc5c321845106ad)) (q (w 0xee01486790ba2 0xbe017800b002a 0x23c221807b0155 0x12940f085110a3a) (w 0x141403f87fb105e 0x13445080970186 0x2c453802f113e 0xa40068015098a))) (q (q (w 0x131406f80288017 0x2e40a80150016 0x138c005400d9202 0x2c27f88a6802b) (w 0x13638b800a805f 0x21ea017c02f10f5 0x2c017853305fe 0x14fa029c04d001a)) (q (w 0x93a02dc1b30a6a 0x3384005813d06be 0xd7c5c0818f0052 0x34005813d0dce) (w 0x2445280638052 0x3ec02980290b42 0x554185407b8052 0x4f401486790612))))) (q (q (q (q (w 0x23fc01b807f8016 0xecc175800d11c6 0xcea01bc07b00a6 0x8fa029c02912ea) (w 0x1fa03dc74d0ed6 0x2f203fc2eb022a 0x64005813d166a 0x19e4175830b0612)) (q (w 0x140c563408b8052 0x22c29a8c710796 0x1fc47184bd0536 0xc2c00c807b0f1a) (w 0x2c09e86790612 0x34014835f05d6 0x1ee01b888a8033 0x168401b80190675))) (q (q (w 0x22a00cc02f00a6 0xbe014853306be 0x240068019114a 0x14e43d80198052) (w 0x14c0d1806508d1 0xdc00c890b043e 0x1c5c03d800b027a 0x18c44940198016)) (q (w 0x47417640378032 0x14c4295877b0f4a 0x79404583a91aa6 0x4f457e824f01e2) (w 0xa41af82eb0016 0x222a01bc0371116 0x229417580370fce 0x3600680290012)))) (q (q (q (w 0x20ba00cc0191141 0x2c1af88a704a2 0xa400488a50052 0x3ec0058901001a) (w 0x16c423400d8052 0x109c43d882f0506 0x3444580290016 0x24452800b1202)) (q (w 0x3443d40378052 0x211c29a8aa4801b 0x4dc0cf882f00a7 0x2c1b082511656) (w 0x3448088a7043e 0x24452800b006e 0x3601480fb0052 0x21ea01bcb7f10f5))) (q (q (w 0x2c0068901005e 0xbe0148009114a 0x6fc4238283105d 0xa433c888b0f66) (w 0xbc00689010016 0x9343f2405b8016 0xac419b889f029e 0x211c50384fd045e)) (q (w 0x1b4441782831446 0x1acc63d83a717c2 0x642998679043e 0x2404014800b059e) (w 0x2c017800d00b6 0x226c0148009114a 0x6626e800a801b 0x10ac452400d801a)))))) (q (q (q (q (q (w 0x16e0148019005f 0x2c09e81731119 0x2dfc44540638032 0x18e02d806300cb) (w 0x2bc72a802b001d 0x203c21380b101b2 0xc543fe88ab03de 0xec43238b3d12ca)) (q (w 0x223426f82d91702 0x64005813d0cf2 0xae00680290482 0x2dc1248cef09a1) (w 0x1e842988c39097a 0x354c045815503ea 0xb645c0850d084e 0x2abc120800b027a))) (q (q (w 0xa4006867905d6 0x91c031802b1116 0xa4355805b001a 0xe4495811c8057) (w 0xbbc470896d1a06 0x1b441d681610ca6 0x31ec2998a230f7a 0x19e43d988f70d66)) (q (w 0xa4006800b027a 0x2404015887a8073 0xc9c315402b8016 0xa4005813d0cf2) (w 0x134c440818c80c7 0x1cb405a83230372 0x18c5ec87751702 0x30745f08c7b0a66)))) (q (q (q (w 0x341758aaf0482 0x1fc61c40638052 0x6400681d31142 0x3459e88a7113e) (w 0x172031c04d00c6 0x25c42f78295037a 0x65439b821b0fae 0x1bd406780d7158e)) (q (w 0x2cf45dc850702a6 0x904005813d00c6 0x19e4175804d155e 0x2c4808029001a) (w 0xae43d805b0056 0x1dc1f08085001d 0x258c0af851500f2 0x2104279828e80bb))) (q (q (w 0x391a031c5611812 0x148c25185f50826 0x4bc480407983a2 0x228203dc00d0016) (w 0x2bac23282c70ea6 0x6cc56c844916a6 0x229c32380191676 0x134015831f0072)) (q (w 0xfac03c4085801a 0xe44538085108e 0x2c026802b063e 0x1a3c35e80628073) (w 0x244c12f405d80ba 0x127411d8483090e 0x184c3a98c7f1a5e 0x240401c805a80c7))))) (q (q (q (q (w 0x227a01cc00b00f6 0x13400680798076 0xe6417805b0072 0x254419a85ab03e1) (w 0x1b7c1718a590eae 0x1b4460188f70362 0x1acc00686790a66 0x151203dc029009a)) (q (w 0x288c0c881f109fa 0xe1445082190f7a 0x1b4403d884704a6 0x1c4445386b30a66) (w 0x1fec1a681dd081a 0x3433c802b1116 0x2c2c28029009a 0x2c480805b0072))) (q (q (w 0x194c2d589ae80f7 0x379c0b0833503e2 0x1acc3688c0311ee 0x19e43de804d0a66) (w 0x172042c029001a 0x9ac42384650246 0x1b4427e8085077e 0x1acc63d85331446)) (q (w 0x222c2068711114e 0x6448086790056 0x16140748029009a 0x16c03d800b03b6) (w 0x1e445240398072 0xa40268009001a 0x5600a882f0072 0x2433c81bf1149)))) (q (q (q (w 0xe6014804d002a 0x15bc40082c700f9 0x1bec6a085290982 0x1a8438883d904aa) (w 0x5fc45386b11116 0x54c5f086c10076 0xac005805b0a0e 0xa40268015001a)) (q (w 0x5600589010072 0xae01480190855 0x106c23283350d9d 0x21ec35285bd04de) (w 0x172400c88db156e 0x14cc51385810b9e 0x134601860511ee 0xa400a802b114a))) (q (q (w 0x22c43d4039801a 0x22940268be10a66 0xb942de403b8056 0x72401d86a50246) (w 0x20bc1d38039108e 0x300c5f088d30c0a 0x172400c86e30a66 0xac452804d0ace)) (q (w 0xa40058a270b02 0x12f201cc015001a 0x76c031887b00fe 0x109c323882f0ff6) (w 0x74c63f888b0432 0x645138039114e 0x5401588a5009a 0x1f44005800d0052))))))) (w 0x24040068029002a 0xb8016 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5755942663878540451868),(1,8412152194057900466201),(2,17114521721),(3,1918587496001439842308),(4,16979533911),(5,53),(9,17593863946245),(11,802221719743082816760656986121),(13,405366852517666837),(14,38387195238940656766492694),(16,12953510009),(18,123708011634809),(19,9445746397716004724881),(22,14647106621438404116484),(23,14362312825),(24,2040039),(25,247715023881969672),(26,8449590688689067106452),(27,6715186868708939849793),(31,1031410636598706216),(32,569518614692823025249540030609),(33,100609676443681),(34,4665503919204100297630403827720233),(35,702630269534806113),(36,963870384137904182),(37,172884214058024461204248386799918320517152),(39,136901613223976),(41,5829734130577792303133),(50,7084121750183130882103),(51,4422001096852792162627135766306868),(52,9445872513349783953592),(53,84121834528808),(54,84122371432488),(56,684622468900487209),(58,292760367212519449),(64,12953296948),(65,6715186853315105792025),(67,563003285573984281),(68,51682885181459),(72,1035945570361876582),(73,65892951143574597874622600),(74,15033171992),(76,12953264180),(77,563013731606028320),(78,1139528361791397984),(79,563007134804353069),(80,1121522216465023182),(82,4612235524109293625421),(84,21104030036372685446239567487525290016),(89,247720521641435143),(92,574473698252265859756737200168),(93,4612208486566060204064),(95,136901546721380),(96,1843320),(98,1013416028762390664),(99,1139536064412590180),(104,1823973793681547270),(106,1013379192236343326),(109,7563957790077264994440),(112,1148541612319826077),(114,10000425012),(115,9445881510652963987496),(117,127008962724046),(119,1107991623486570536),(121,66526896455734),(122,10537312308),(123,10000310324),(125,8456708182),(126,3837377657284981891077),(129,7933032297433958424721),(130,140202833338525),(134,314463066513324601120487686148),(135,1148557008099860532),(136,14942254530466181971985),(137,140202430685341),(139,8523251546600273862791),(142,1837537373954220110),(146,2576121063724932458377539727228959),(147,968374534258720808),(149,4685941425715099918383),(151,79171347292201),(156,3837386691425358962720),(157,69824827285535),(160,77077248964448146896814213),(166,62871669679760696973426833),(174,314474553005990655443782287404),(177,1153061709319971038),(178,16980574295),(179,3763487110844574400551),(184,16980123700),(186,4575283464424686755886),(195,9408979023553500119272),(197,2040001),(200,572025879065714767),(203,569519521387219274613153587241),(205,72240106916522970995294248),(210,4464575992126815543303),(215,16712015912),(221,12483698728),(223,563013731605815325),(231,52896408282395678191190056),(233,1148544913942167745),(245,1031425481684066356),(253,74355948497810652570968104),(255,5922750837791199965689772211765252),(257,95118829191208),(258,106114751782952),(259,1031446924644360351),(260,90718635196456),(261,125905154768936),(263,125905692565556),(266,1026915284114505769),(267,711622073277489207),(271,12953460776),(273,15638241320),(277,127008962699471),(278,30829748465705265861550086),(279,100617059360808),(280,96218475716648),(281,1040432680737505320),(282,100616522227752),(283,127005875298344),(284,7932924208295196221575),(286,15638257704),(289,1035923583015108649),(290,7121271975399778410631),(299,1148548761964257439),(300,35738087776288),(302,35737148006417),(304,8560118009300832780328),(306,77077581330136376671658009),(308,8560118009300698333224),(310,1134976383652405334),(313,106115287646248),(322,57732997112666570104045608),(324,4095636590562067726380),(329,348491517859349839813140188056225189412910),(331,828760198978150452),(332,1148544910853832744),(340,70126220505415531740192793),(342,1031448572635545640),(345,2039872),(347,119685685481877322019815428),(360,101717106917416),(361,101715093651496),(365,7084261362870419718199),(367,1148545463831027751),(368,2039910),(376,38388006918205595376345110),(377,77380661308229890432180276),(378,4686035996358533046294),(379,12282388532),(380,12550823988),(381,12013690932),(382,55616491349509745386078248),(384,232759023440815608066249637892),(385,127008962355252),(391,10268876852),(396,572025879065387039),(397,16577388670),(398,9002839868169239298100),(400,1013416031379775540),(406,2039894),(407,252566065176379990021716885508),(411,855785096552431766),(415,136354475982873),(416,2535588431865344902127763677610013),(418,786518),(419,101717107744820),(420,136901614297140),(423,12281913408),(428,2576168107864461350941290377101356),(429,136902151184436),(434,8120696886),(435,1148554810553204776),(436,1843286),(438,17531121683041232512786438),(440,3800421130838347161625),(442,7932924208294994952351),(449,38388007003771790145626129),(451,12550643764),(452,314474553190453592580847755289),(454,12953428020),(456,824250550828695592),(459,77380550659309886483300463),(460,11611119668),(461,16979959860),(462,9076694405056833142919),(477,74357940935341591244529716),(488,127558718431396),(490,1044961019980455988),(494,1148556456263803036),(496,105015642783903),(497,74357129229057803783757959),(504,5192905996368712438710847963267222),(507,4612235521357964099629),(511,563013731874472013),(512,1148554808070226079),(513,86871619854359),(515,572017631654305817),(517,50033617788953),(519,824242853374230568),(533,16980295801),(534,572017629976780822),(536,126457864577158),(537,76775866167856072209104948),(539,184664628830322705),(542,574473698252265853157117050920),(543,2007092),(558,16443547700),(559,11678228532),(560,38386900045993434027507756),(563,8449437548705657290792),(564,8523224525002375233576),(567,47834259382294),(571,463918594066161671),(573,1108012517094187048),(576,4058752127205888040982),(578,119688268350334854356123680),(581,9408965512754282086577),(583,4021840619162602684460),(586,1153058409375260724),(589,1761304),(591,1139547611432681512),(595,572025879065534511),(601,9002839868169843277876),(604,968361341596360756),(605,5111771392894879038907413972549684),(607,16979968052),(629,6789194542828612812839),(631,292764215503224854),(632,8449401510561984184360),(634,1022418281489924148),(636,10000318516),(640,100066161860633),(642,35736879570961),(655,391848903789715464),(659,25994783133577488414113798),(667,1121500773101920308),(668,9445602261625932595216),(690,1148524020200898612),(692,69823350923296),(694,7933045821429597528223),(696,16712130614),(701,84672462872628),(718,572017630178107414),(721,1121496923536334900),(727,3837386693622905561120),(729,97317316337716),(736,47832446869511),(746,1031424930250530868),(747,628947897897719350260078379060),(748,8523220017003157962804),(753,4949383369999090259622760438464564),(767,16979066932),(768,609140250887782074881311670324),(774,1148557009911996468),(776,1044961022799355956),(778,1130504672546816052),(782,1139528916379344948),(791,3210012722241076428825),(792,391835709717291015),(800,100616321048628),(803,53330676359185),(812,314474553374592230958364270600),(814,38386973832963680410771481),(818,1112490274037334068),(820,38387859348748908074704921),(822,4280113054993776779309),(835,2072672),(836,136904567169207),(844,9002839860471583375411),(854,391851654649405462),(858,5866771763054439981108),(872,4612235521360111845453),(874,140202833731774),(880,122406949154115208255578133),(886,35736879603729),(887,309520072249196623919476908064),(889,30829305680793252013326340),(900,184665178586120197),(907,1253462),(915,62870046294222966287826996),(918,218254266122244),(919,702630267856863264),(921,222652312633348),(923,224851335888900),(927,3252489),(928,3350793),(930,8191322758108935544991),(931,1148544913472233662),(935,571992889958408224),(939,3320765255823988736044),(944,3252517),(945,436884899660742664),(952,216057927548972),(953,14646976032994075500562),(954,217707194990636),(956,222105241501740),(957,224854020571180),(964,572024230267854903),(975,3252551),(980,217709342736460),(985,69825498456095),(987,572010483352526873),(988,3318097),(990,69827377963116),(993,34088820334614),(994,17114833101),(1000,125352446599209),(1010,100615582834820),(1027,16979828788),(1044,69827377741871),(1071,127008962437172),(1072,127008961380404),(1076,138551351435420),(1081,15101305038),(1088,69827377619015),(1122,9445881518898898518175),(1129,69827377741886),(1133,572025878662799391),(1141,87421443301508),(1143,572025880273788973),(1145,1253496),(1146,983064),(1147,572025878663061551),(1149,14942425702990713929806),(1150,68727664844845),(1152,1253472),(1153,75264192389006769999233048),(1164,105011884302430),(1168,563003285104205849),(1171,184665178854596613),(1172,77078282130749906077515828),(1174,423386198426509337),(1175,140200551833772),(1186,4685972942113311342617),(1187,15436669071),(1193,819741999438700567),(1201,100615985537171),(1203,572004985794191385),(1207,12953436212),(1210,8322490455),(1214,257507245719818253582884552710),(1217,119860794851473),(1230,77380550686333686760472748),(1234,38387896237737305700835372),(1255,81915763957782),(1258,69825095983126),(1266,9224480056518695641235),(1269,101553347939368098071150657),(1273,35737349365785),(1275,9408668240540568223894),(1280,963857191877664901),(1281,118209782145156),(1282,79167588868105),(1286,436884902143983641),(1297,69827377963100),(1299,126451958226985),(1317,572025877991792671),(1329,35737148137504),(1333,19275915559573569869821912760382242852),(1337,138553766912117),(1338,100066161860671),(1348,495452590638030889),(1350,35738087587871),(1357,563003284902903825),(1358,1098999269787467924),(1359,391851654649405465),(1361,108313439338637),(1363,1843224),(1371,69825297080351),(1376,69827377872990),(1377,1153061706232332447),(1389,9445881521099733590175),(1398,1153061699789250623),(1402,544994935452770340),(1404,3837386691975785865248),(1410,35737148063761),(1421,563013731874471981),(1443,824246153117843588),(1444,100615985488004),(1449,563003285842878496),(1450,391858252256043033),(1454,436884899660742676),(1455,1153061707239112879),(1468,572025878461554743),(1471,4686035998007800373303),(1476,35738288889881),(1488,53330676531229),(1492,140204712960220),(1506,8523251547150365376678),(1511,38386715538020300621275180),(1537,572025879535558743),(1540,125908712800453),(1546,436900847075991577),(1552,2039832),(1553,544996034964398118),(1567,47833453633555),(1570,391843405828882440),(1574,47832447107091),(1575,423386197419933721),(1576,1475820599486753849348),(1579,572025880273756189),(1581,1819489987276906528),(1582,563003286044024861),(1597,572025878663061566),(1604,3837138962656239230993),(1608,572025880273846364),(1619,38387232159441056772317225),(1621,463904850170945558),(1632,572024229798355023),(1642,391843405828792327),(1644,1819524072808636460),(1648,436896996973273119),(1649,240189082819664412155060797484),(1657,391848903789715476),(1662,906210194384828244073138995238),(1666,1148541614802854033),(1673,4095641094161963606038),(1701,98530332310453589293457414),(1711,1153061707239055532),(1729,58337386136381010359820311),(1730,391830211957825556),(1761,391843406298685460),(1770,463922444504784918),(1788,292749920375586836),(1794,53198602834803988945272968),(1857,126459139006569),(1860,16980353230),(1861,2039904),(1877,136354475475031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x201a006c1290865 0x137401740158016 0x2c1dd401991e6 0x11ec1568c0904ee) (w 0x1a8c2c083030456 0xd2014c00b08ba 0x4d442f81030082 0x2c040402b8016)) (q (w 0xd600c8814805f 0x136444e87b70bfd 0x229400480fb006a 0x39400740398016) (w 0xb44093846703d6 0x21ec01dc00b05ee 0x106452842b0072 0xa9c55180a703d9))) (q (q (w 0x3c03882430972 0x65c022839d0862 0x12c420b82070e8a 0xdd41f081350d4e) (w 0x2792022c00b05ee 0x15f40b583f10db6 0x16c40ce8275054e 0x124420d89470486)) (q (w 0x15dc2b6855b07c6 0x2a7427d85131d12 0xdd410c80450c3a 0x12c422e839b07c2) (w 0x17cc51382f70d4e 0x12fa022c00b026a 0x39407b800f0472 0x10c3d98847008a)))) (q (q (q (w 0x2407d83650042 0x21ec17b88a1113a 0xe400c886109b2 0x10ac00588a50082) (w 0x2c0b84019914a 0x6600c88a28073 0x1224744404189b6 0x177c5d48163030e)) (q (w 0x11638186950be6 0x222c026c0831139 0x1a424a835b00b7 0x2c27087150bbe) (w 0x64020889b006a 0x1144534041914a 0x6600c88a50082 0x88c01f86110745))) (q (q (w 0x2c35a403f8016 0x222c5bf80188083 0x11640a87171202 0x17600580991029) (w 0x18e2a7854901d5 0xfa022c05d0089 0x82c27a829705f2 0x264366830f05a6)) (q (w 0x260a01fc00b0032 0x3c030872701b6 0x16cc03388eb0082 0x2c08981c9061e) (w 0x6fc417812f00c3 0x222c67088470cea 0x229c00580190132 0x2404022803f01f6))))) (q (q (q (q (w 0x53201fc8151146 0x2484037849103aa 0x2e4134882f0462 0x87c04083d504c2) (w 0xf4409e801904e6 0x116005820b0446 0x28340e283f70095 0x3304022888b0766)) (q (w 0x1acc46d88a1108e 0x226c07d889d0052 0xa600c8675063e 0x12e17d80e50639) (w 0xe22014c029007d 0x22740858675003a 0xe1c0dd401d8032 0x86400584f1105e))) (q (q (w 0x14466a8007189a 0x6fc5ae81490026 0x42c00c8675038a 0x222c005803f0052) (w 0x21c022884680cf 0xc7c03388a703a6 0xa400e84c50032 0x32434c401d807e)) (q (w 0x14410c8c450652 0x88c10f826904c2 0x9cc085820b08ba 0x7444e40298016) (w 0x2282022c369003b 0xaa4356832b0b56 0x42c35983b30f12 0x1de412e8c5080cf)))) (q (q (q (w 0x13bc0658cd50e66 0x37e40a4801304b2 0x229c082882f036e 0xa4445850100ce) (w 0x64085831f0446 0x6ac1d8862e8053 0xfc014804480d3 0x8140cd401d803a)) (q (w 0x19944b783dd0df2 0x52406480510c2a 0x20bc3fd81b51b86 0x1c4c139802f05e6) (w 0x2c08588a71116 0x116005804a8053 0x149a00ec01d1145 0x329c3a785691102))) (q (q (w 0x298c51380fb1142 0xd645bc404b8166 0x3ec359874f0ad2 0x6402585a114c6) (w 0x12c0e283448097 0x352a025c03f003a 0x12b46268c3f08de 0x1be085879f0e5a)) (q (w 0x4c3188a630eea 0x1c608584ef04b2 0x19a403385d31141 0x211c4178105114e) (w 0x6ac0e28019113a 0xfc0258071036e 0xbc023404b803a 0x1acc44584d9113a)))))) (q (q (q (q (q (w 0x12c44d80fb0032 0x19e32c8c44808f 0x23443940718216 0x14450280c5004e) (w 0xbc41780670e4a 0x211c1c4889d00c6 0x42c33a888b1142 0x9e09d86690032)) (q (w 0x72031c5091921 0xfc023804b004e 0x12045768c4e804f 0x289c45082211956) (w 0x229c44581d30e22 0x12c00e810b098a 0x76013803f008e 0x228a013c00b12f9))) (q (q (w 0x190440a401d803a 0xfe005820b10f6 0xd1c44d86a70c01 0xc3c04c85d50fca) (w 0x2c22e887b102a 0x1a9c187800c808f 0x74023400d8016 0x12e00e887a808f)) (q (w 0x229c66c88fb0ddd 0x298c09c809b07f2 0x289c107804313ee 0x17543f283471142) (w 0x217c04c86411116 0x2c00c867505ee 0x12c04a803f102a 0x765538047003a)))) (q (q (q (w 0xcdc44583a71711 0x36144238131048a 0x3d4064889b105e 0x3c01d823508ce) (w 0xb440f5845d008a 0xee005820b05ee 0xac66083830ff5 0x222c35987b3108e)) (q (w 0x226c45080fb068a 0x3d4040885f0032 0xd12015c04b0016 0x84417888b037e) (w 0x12c01580190cea 0x84262833e8043 0x1ef2015c567003a 0x1d3c2b48a23091e))) (q (q (w 0x640218a630b0a 0x4c180403f8016 0x211c201852919e6 0x229c070870f1abe) (w 0x5bc09e889d007e 0x2c02186310732 0x74025803b0056 0x2c040888b0042)) (q (w 0x19d40df882e8057 0xdb2022c019007f 0x211c023ccf3151a 0x229c36a88731a0a) (w 0xe9c15e87fb021a 0x2e244f986ed124e 0x298c318882f113a 0x2c01d8043008a))))) (q (q (q (q (w 0x74025802b069e 0x2c1cc401d8042 0x7600e88a28043 0x282015c89b09b6) (w 0x117c5618adb0cce 0x7438581130042 0x308400e40218016 0x13c2c280be8077)) (q (w 0xac026800b003a 0x11600e84e10076 0x132025c10b1955 0xac00e803b09c2) (w 0x42c53a832a80cf 0xa4c60a40798442 0x10044628443088a 0x20bc1d383af0a0e))) (q (q (w 0x96403c80210096 0x6474581c516a6 0xec453870b0d2a 0x74015804500ce) (w 0x8643d801d05c2 0x8601082b30039 0x292c4238963168d 0x1cbc00580f50c02)) (q (w 0x10c2c280bf0a66 0x7ac34484db1136 0x8434d834905ee 0x2c22e8019003a) (w 0x7200cc01d0566 0x10f200cc0191d16 0xc7200ec00f00d6 0x2c1c640218016)))) (q (q (q (w 0xee00580f48057 0x3da022c00b01c9 0x2c21f404b8016 0x1ee00582f680cf) (w 0x12ca03ec00b12dd 0x2c25d407f8016 0x20e00584be8103 0x1dca042c00b1251)) (q (w 0x2c1cd408b8016 0x1e0058006811b 0x117a001c00b0005 0x2c29b408f8016) (w 0x26e0058538812f 0x15ea050c00b0ac9 0x2c2d140a78016 0x2be00585b28157))) (q (q (w 0x43a058c00b0bad 0x2c2ec40b58016 0x2e600585e2816f 0x180205ec00b0c19) (w 0x2c0ff40bf8016 0x31600584f88187 0x1902066c00b0c29 0x2c1a340cf8016)) (q (w 0x35e005834881a7 0xc8206cc00b061d 0x2c33240db8016 0x13e005804e81bb) (w 0xb4a04cc00b0131 0x2c13940df8016 0x396005820881c7 0xb42021c00b0085))))))) (q (q (q (q (q (q (w 0x2c10140eb8016 0x3be00580ee81db 0x103a078c00b024d 0x2c14c40f58016) (w 0x3de07180da8017 0x90a080c6871149 0x1ecc423410390d2 0x42624d889a820f)) (q (w 0x21ea087c019113d 0x227444581090f6e 0x1b8c00688148213 0x3c406280be822b) (w 0x19c08a800301d6 0x41c00c81350d4e 0x12c0728020820f 0x11405f404b80ce))) (q (q (w 0x3c40258a03001e 0x41c084404581d6 0x1ec02240f19136 0x2272022c6a700ce) (w 0xc40940f181e2 0x223c446800d008a 0x64371810901e2 0x3401c88a4801b)) (q (w 0x3c6017882e8073 0x2274006803918ae 0x594006c32d1146 0x8cc0474039914a) (w 0xe4032800c820f 0x25d4479881e80cb 0x1ee44f54109801a 0x23bc3688cd902ba)))) (q (q (q (w 0x234c56083ad0c0e 0x43c33a86b30a66 0x1f9405b88a0822b 0x2de43d80f5011e) (w 0x1ec11b80811789 0x36405b882b106e 0x14cc62e86cd00ce 0x222c08a881501be)) (q (w 0x8bc48c8336816f 0xe4208ac0df0a66 0x2e41bd8337014e 0x1f9408a8277011e) (w 0x19c06c80f500fe 0x221440f807b01be 0x1940068109016e 0x8bc1f3833680cb))) (q (q (w 0x8bc04140a781d6 0x4f4755800c8107 0x2de610806580ca 0x2dc006831f00b5) (w 0x6bc272890280b7 0x1a6c02640b7809e 0x13c452849f1116 0x19402d80b7001a)) (q (w 0x8bc48c8338809b 0x2de299808f10f6 0x15c405b807b10f5 0x317441740b7809e) (w 0x222c29980b70173 0x16c0268065001a 0x23dc53180a8809b 0x14cc33a86b30da2))))) (q (q (q (q (w 0x16c021803680b7 0x13444588f5001a 0x16c00640658072 0x14cc0ae857280b7) (w 0x134c008802c8153 0x45c238800f0c62 0x300c05488c7134a 0x221403d81c511fa)) (q (w 0x1acc29988c116fe 0x1dd44b1801910a2 0xe9c1dc83ad10a2 0x2dfc44288fd18f6) (w 0x14cc4608c5d1072 0x16c41480190d66 0x222c0068533038a 0x4601c804d00ca))) (q (q (w 0x42016c07f0429 0x197441740399842 0x3401c88a5002a 0x2e200ac88b009a) (w 0x38143fd405b8a66 0xe9c19c82a7055e 0x2804011801f0a0a 0x1fc058821507f2)) (q (w 0x16c01d80ab011e 0xdc03d869b01ae 0x1b8c01c813d038a 0x1a14026800d098a) (w 0x222c00c80150022 0x3404c8eaa8023 0x36008818b0022 0x6446080c71185)))) (q (q (q (w 0x1ab468982f08023 0x5608583b30b3a 0x3f432a84ab14d5 0x7e399808b03f2) (w 0x12b461f846f0845 0x1c2201bc63101fe 0x3444e4027804e 0x2cc009806e801b)) (q (w 0x2d1c05340398216 0x1ec025808f12c6 0x16e26c800c809b 0x19644580f7108d) (w 0x11a202dc05b1135 0x5241fd80510576 0xe9c19e80f90086 0x3ac35282370672))) (q (q (w 0x138c00640a780f6 0x210c52580488153 0x2a440a40b1898a 0xbc42d58a9e8153) (w 0x2c42ce83b3128a 0x2c602d8953021e 0x214a059c2db10f1 0x2cc4b380b10012)) (q (w 0x8f415440b180b6 0xcac54f85ab0122 0x12408583b3085a 0x5402d4049898a) (w 0x2ce43d8015821e 0x222c075805b0092 0x5a05bc0a901c6 0x44416540b983de)))))) (q (q (q (q (q (w 0x1dc43bc877f01a2 0xfe41fe83ad0cda 0x15fc087867700b6 0x172c02185af034a) (w 0x13400040c7821e 0x29c4238091018e 0x16c4b384c50092 0x22404586548003)) (q (w 0x1d5c23087750956 0x15fc05284a70322 0x15a435988fd002a 0x2284087867700b6) (w 0x40598043014e 0x159c04e88a48003 0x2f3c3e14049898a 0x136087812b0eae))) (q (q (w 0x150c18c8ab70ead 0x644477804d1086 0x43c4ea86b3014a 0x8cc03e404d80b6) (w 0x2094427807100a2 0xe5a045c02f0276 0x210c4418407047a 0x254c366804d0116)) (q (w 0x34392802b00b6 0x13600c80b1043e 0x101c427861700f9 0x17242e5899d0c0a) (w 0x1c9410f802b009a 0x43c02d800d0162 0x492015c0190d9a 0x1362a1840b156e)))) (q (q (q (w 0x3402680251089 0x2940c888ef00b6 0x9602d810f0d66 0x24b455b88290511) (w 0x13602d8543080e 0x211442786a501dd 0x1f4477804c80fb 0x4015810f004a)) (q (w 0x9406d888a804b 0x2dc0248001001a 0x228c054805b001a 0x964ba805a8003) (w 0x6442308089003d 0x19dc2e8857f014a 0x1dd402d86b3021e 0x249c086401f8ef2))) (q (q (w 0x9c396402b8c62 0x1dd411687a3006e 0x7c013c6310ef6 0x18c43a785690056) (w 0x174435988fd0086 0x21ec00a805b021e 0x401280a9002a 0x7e017888a802b)) (q (w 0xae40a80991115 0xaa01bc5eb00c5 0x7c416402b802a 0x150417a401f81e2) (w 0x15402c806f0f52 0x275400f8071006e 0x3cc02d810f0216 0x94015800d0ace))))) (q (q (q (q (w 0x64518001002a 0x5600c802d0041 0x600684e10001 0xc404b81030671) (w 0x3634d80d700f6 0x7e40b80051045 0x960008cfd1845 0x7a015c00101f5)) (q (w 0x155c05a401f8002 0x1c140468ac30886 0x25d4015402d8f8a 0xac45140319146) (w 0x13f45828756806f 0x15cc05d8ce28093 0x16bc57c8a9b0092 0x172c33d857f04b2))) (q (q (w 0x1dc4754049838e 0x1fec03681cf02ae 0x211c0e4808f0092 0x37c271809519c2) (w 0x43c01d8031102a 0x2a9c04a404d806e 0xc4026803f00ab 0x138c04a404d90f6)) (q (w 0x1cfc08e848480b3 0x4c024805f0e82 0x71457c85af0292 0x11dc085867b0afe) (w 0x41444e40498b96 0x1a40248847114e 0xdb2024c00102de 0x37e42d782590cda)))) (q (q (q (w 0x19ec2bf81b713e6 0x11dc024882f0b96 0xc4026887b0216 0xbf2018c037021e) (w 0xde0e480e90082 0xd02020c5311ba9 0xffc283867b1636 0xc445140498cf6)) (q (w 0x3c04289e48063 0xc6c05f400f818a 0x12c40a80d90fca 0x4075807b00ce) (w 0x16e01883f3009b 0x20c350892f0671 0x1ec13688b3011a 0x31202fc00101d6))) (q (q (w 0x1ec19e80bf046a 0x233c350806701d6 0xeac0ba40638002 0x16341fc83fd089e) (w 0x32401081ef15ea 0x3e45a48145108e 0x16bc02f800900c6 0x442bf85cb0cee)) (q (w 0x114033805b0086 0x1ec075804b07e6 0xfa40fd40118062 0x8635080eb00f6) (w 0x3a022c001114d 0x202007c6a100ce 0xcf419c80f9139e 0x84047800f046a)))))))) (q (q (q (q (q (q (w 0x4436680450d42 0x160c1f980670096 0x10c075807b0b42 0x4600c805b0062) (w 0xf449780ed0509 0x3c11a833d0672 0x3ac03d804b011e 0x2334007c0210d42)) (q (w 0x16842c180310022 0x4600c800107e6 0xba424584eb0651 0x12c00e80cd01ba) (w 0xfb407c806b01ca 0xdc47581210236 0x36406f884f011e 0x53c01b8846803b))) (q (q (w 0x4400e80df020e 0x20bc022802b19c2 0x7643d881500b2 0x7453981bf00a9) (w 0x640158009114a 0x31342378166803b 0x170400384ad187e 0x2d740a480130c5e)) (q (w 0x2d52003c10b038a 0x1bcc1948653065e 0x13bc00980cb0b82 0x860db8df90292) (w 0x14a462782df09a5 0xc6085823d04ca 0x2274034800101a9 0x740158011000e)))) (q (q (q (w 0xac008810b0042 0x1e451887b003a 0x42c1800f1195 0x4402680a70032) (w 0x112003c00707e6 0x1c342804f06ce 0x6c3b080c2800f 0x1046e180130f52)) (q (w 0x15fc08581c31536 0x6e003888a8023 0x26c74180111141 0x21ec0438b530062) (w 0x22940cf805d113e 0x6c07187110142 0x1444d800914e6 0x464518019008a))) (q (q (w 0x1cdc014879d0171 0x361402b85c10196 0x3a0c450882f0ff6 0x7a46c180650292) (w 0x21ec073819f03c6 0x28402e889d113e 0x4400d80e30e22 0x1444d800914e6)) (q (w 0x640008007008a 0x3bc00740079146 0x1c350800b0b06 0x6c0c58019008a) (w 0x226c00288a2800f 0x1c323888a8017 0x33840308846801f 0x2c007888b0ff6))))) (q (q (q (q (w 0x7c40f400b902a 0x4601f888a801f 0x23d200dc3af1741 0xd400580950022) (w 0x21ec02e8095008a 0x4a444d400b9842 0x26406c80d3017e 0x3e00786a100ce)) (q (w 0xabc3fd81db0145 0xaec1648011011e 0x8c04c804307fa 0x36403380d3002a) (w 0x222c00380cf00f6 0x3c04a8009114a 0xce404c80bf029e 0x364033807f125e))) (q (q (w 0x34c03d80450d42 0x308440a88f50016 0xb246444009954e 0x1cc140400b800e) (w 0x2b42f681f3013e 0x316c3708df8801f 0x17442d780248023 0x92c00b401d800e)) (q (w 0x1e7400385d1003a 0x16bc3b8877b0fb6 0xaf403a40178cee 0x147c5468017004e) (w 0x5e003800914c6 0x4f4355800509cd 0x85a002c0450012 0x640038003005a)))) (q (q (q (w 0x72c0578092803b 0xc0858762803f 0x7a010c019000e 0x6c024401f8226) (w 0x14400f882f0a0e 0x22945a980790042 0x2c20e87fb003a 0x173443d822106e2)) (q (w 0xacc00181c5113e 0x228c170889d0012 0x640038045000a 0x8c0a08a008017) (w 0x5405f83e916be 0x19c055803b011e 0x35c03d870b0d2a 0xfac0294015800e))) (q (q (w 0x229400a800d105e 0xc262800b017a 0x228c0c582b3038a 0x2409e889d000a) (w 0xe00c8007008a 0x1600385d1002d 0x11a005c019106a 0x18c400589f3057a)) (q (w 0x2e003800914c6 0x16005816f0009 0x41441781b70021 0x21ec07d85010216) (w 0x240608001000e 0x3a005c003008a 0x14415b84a505ce 0xcc01c80130ff6)))))) (q (q (q (w 0x42c44f81a1086e 0x2282006c019000e 0xf7c3a386051512 0x1c44f855104ae) (w 0x7a43fd400f8032 0x3c4238437001a 0x3ec3e8882f0216 0x222c08088a3005e)) (q (w 0x2443d800b0566 0x1c0018567008a 0x1fea004c0010032 0x1b5437688731a0a) (w 0x211c07083eb105e 0x3ec0798043000a 0x2418f84e11146 0x1140018567113e))) (q (w 0x8019000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h81 h94 h100 h108 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u106 := (R (R (R Z4103 u36 36) u42 42) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u120 := (R (R (R Z4110 u36 36) u56 56) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2728312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z906 u17 17),(R u94 Z1636 94),Z2798⟩,⟨⟨Z300,Z4057,Z300,Z300⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1988 101),(R u121 Z2973 121)⟩,⟨Z517,(R Z1282 u81 81),Z2339,Z3263⟩,⟨Z724,(R u94 Z1527 94),(R u121 Z2516 121),Z3547⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R (R Z1787 u33 33) u36 36),Z2850⟩,⟨⟨Z395,(R (R Z4107 u36 36) u100 100),Z395,Z395⟩,(R u21 Z1143 21),Z2052,(R u121 Z3038 121)⟩,⟨Z543,Z1353,(R u106 Z2372 106),(R u120 Z3307 120)⟩,⟨Z778,(R u94 Z1547 94),Z2594,Z3649⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3964,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z983 u81 81),(R u101 Z1895 101),(R u120 Z2911 120)⟩,⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1190,(R u108 (R u106 Z2154 106) 108),(R u121 Z3137 121)⟩,⟨Z570,Z1393,Z2399,Z3359⟩,⟨Z794,Z1570,Z2643,Z3743⟩⟩,⟨⟨⟨Z172,Z4026,Z172,Z172⟩,Z1037,(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨Z491,(R u120 Z1224 120),(R u108 (R u106 Z2261 106) 108),Z3205⟩,⟨Z651,Z1437,Z2429,Z3491⟩,⟨Z818,Z1591,(R u120 Z2686 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3918,(R u65 Z19 65),(R u65 Z19 65)⟩,Z923,(R u94 Z1647 94),Z2824⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1998 101),(R u121 Z2977 121)⟩,⟨Z521,(R (R (R Z1310 u28 28) u30 30) u154 154),Z2349,Z3294⟩,⟨Z755,(R u94 Z1533 94),(R Z2562 u178 178),Z3557⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3944,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z957 u17 17),Z1809,(R u120 Z2892 120)⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,(R u85 Z1157 85),Z2064,Z3050⟩,⟨Z548,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2382,Z3318⟩,⟨Z782,Z1554,Z2610,Z3665⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3971,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,(R u37 Z1907 37),(R u57 Z2923 57)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,Z1199,Z2185,(R u121 Z3150 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1424,Z2412,Z3412⟩,⟨Z804,Z1574,Z2647,Z3749⟩⟩,⟨⟨⟨Z179,Z4035,Z179,Z179⟩,Z1041,(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R u106 Z498 106),Z1235,(R u37 Z2278 37),Z3231⟩,⟨(R Z668 u69 69),Z1443,Z2437,Z3500⟩,⟨Z823,Z1597,Z2753,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,Z929,(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z343,Z4071,Z343,Z343⟩,Z1129,Z2011,(R u121 Z2981 121)⟩,⟨Z530,(R u94 Z1315 94),Z2359,(R u120 Z3299 120)⟩,⟨Z763,(R u94 Z1539 94),Z2579,Z3612⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3951,(R u1 Z91 1),(R u1 Z91 1)⟩,Z968,(R (R Z1814 u97 97) u100 100),(R u120 Z2901 120)⟩,⟨⟨(R u1 Z408 1),Z4131,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u121 (R u106 Z2093 106) 121),Z3105⟩,⟨Z555,Z1375,Z2387,Z3323⟩,⟨Z786,Z1559,(R (R Z2618 u59 59) u179 179),Z3689⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨Z470,Z1214,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3179 u64 64) u190 190)⟩,⟨(R u108 Z607 108),Z1428,Z2418,Z3418⟩,⟨Z808,Z1582,Z2662,Z3811⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4043,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1060 85),(R u37 Z1970 37),(R u121 Z2944 121)⟩,⟨Z502,(R u57 Z1248 57),(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z678,(R u21 Z1458 21),(R (R Z2457 u44 44) u176 176),Z3517⟩,⟨Z894,Z1603,(R (R Z2777 u53 53) u56 56),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z936,(R (R Z1761 u97 97) u100 100),(R u120 Z2840 120)⟩,⟨⟨(R Z349 u69 69),Z4078,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1133 21),(R u120 Z2045 120),(R u121 Z3028 121)⟩,⟨Z538,(R u94 Z1326 94),(R u106 Z2366 106),Z3303⟩,⟨Z774,(R u94 Z1543 94),Z2590,Z3635⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,Z979,(R u37 Z1879 37),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z420 1),Z4138,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1180,(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨Z560,Z1389,Z2391,Z3328⟩,⟨Z790,Z1563,Z2636,Z3694⟩⟩,⟨⟨⟨Z155,Z4018,Z155,Z155⟩,Z1020,(R u101 Z1934 101),(R u121 Z2931 121)⟩,⟨(R Z481 u42 42),(R u120 Z1218 120),(R u108 (R u106 Z2250 106) 108),(R (R (R Z3184 u30 30) u64 64) u190 190)⟩,⟨(R Z640 u5 5),Z1432,Z2425,Z3430⟩,⟨Z813,Z1586,(R u120 Z2678 120),Z3818⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,Z1076,(R Z1983 u167 167),(R u57 Z2950 57)⟩,⟨Z512,(R u121 Z1268 121),Z2325,Z3259⟩,⟨(R u94 Z705 94),(R u94 (R u85 Z1478 85) 94),(R u108 Z2467 108),Z3524⟩,⟨Z899,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2793 120),Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,(R u94 Z1643 94),(R Z2804 u117 117)⟩,⟨⟨(R Z326 u5 5),Z4058,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1103 85),(R u101 Z1995 101),(R u121 Z2974 121)⟩,⟨Z518,Z1288,Z2343,Z3291⟩,⟨Z734,(R u94 Z1529 94),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3548⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,(R u65 Z67 65),(R u65 Z67 65)⟩,Z946,(R (R Z1788 u33 33) u36 36),Z2852⟩,⟨⟨Z400,(R (R Z4111 u36 36) u100 100),Z400,Z400⟩,(R u21 Z1144 21),(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨Z544,Z1358,(R u106 Z2373 106),(R u120 Z3308 120)⟩,⟨Z779,(R u94 Z1550 94),Z2600,Z3651⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3965,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z985 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2915 57)⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1193,(R u106 Z2168 106),(R u121 Z3138 121)⟩,⟨Z576,Z1421,Z2401,Z3372⟩,⟨Z795,Z1571,Z2644,Z3745⟩⟩,⟨⟨⟨Z173,Z4027,Z173,Z173⟩,Z1038,Z1957,(R u121 Z2937 121)⟩,⟨(R u106 Z492 106),(R u120 Z1226 120),(R u108 (R u106 Z2262 106) 108),Z3211⟩,⟨Z657,Z1438,Z2430,Z3495⟩,⟨Z819,Z1592,Z2688,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3919,(R u65 Z21 65),(R u65 Z21 65)⟩,Z924,(R u94 Z1648 94),Z2825⟩,⟨⟨Z334,(R (R Z4067 u36 36) u100 100),Z334,Z334⟩,(R u85 Z1109 85),(R u101 Z1999 101),(R u121 (R u106 Z2978 106) 121)⟩,⟨Z522,(R (R (R Z1311 u28 28) u30 30) u154 154),(R Z2351 u42 42),(R u120 Z3295 120)⟩,⟨Z757,(R u94 Z1536 94),(R Z2563 u178 178),Z3608⟩⟩,⟨⟨⟨Z87,Z3945,Z87,Z87⟩,(R Z959 u17 17),Z1811,(R u120 Z2895 120)⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,(R u85 Z1159 85),(R u57 Z2076 57),Z3052⟩,⟨Z550,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2383,Z3319⟩,⟨Z783,Z1556,Z2613,Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3972,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z460,Z4153,Z460,Z460⟩,(R Z1205 u56 56),Z2188,(R Z3155 u117 117)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1425,Z2414,Z3413⟩,⟨Z805,Z1577,Z2649,Z3752⟩⟩,⟨⟨⟨Z181,(R (R Z4038 u36 36) u100 100),Z181,Z181⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨Z499,(R u57 Z1239 57),(R u37 Z2281 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z669 u69 69),Z1444,Z2439,Z3501⟩,⟨Z824,Z1598,Z2770,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3925,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z930 u81 81),(R u106 Z1755 106),(R u120 Z2837 120)⟩,⟨⟨Z345,Z4072,Z345,Z345⟩,(R u21 Z1130 21),Z2020,(R u121 (R u106 Z2982 106) 121)⟩,⟨Z531,Z1317,(R u106 Z2361 106),Z3300⟩,⟨Z768,(R u94 Z1540 94),Z2580,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3952,(R u1 Z92 1),(R u1 Z92 1)⟩,Z969,(R (R Z1815 u97 97) u100 100),(R u120 Z2902 120)⟩,⟨⟨(R u1 Z411 1),Z4132,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z3106 57)⟩,⟨Z556,Z1384,Z2388,Z3325⟩,⟨Z787,Z1560,Z2626,Z3690⟩⟩,⟨⟨⟨Z146,Z3979,Z146,Z146⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1914 37),(R u57 Z2928 57)⟩,⟨Z471,(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3180 u30 30) u64 64) u190 190)⟩,⟨(R u108 Z609 108),Z1429,Z2420,Z3424⟩,⟨Z809,Z1583,(R u120 Z2674 120),Z3813⟩⟩,⟨⟨⟨Z247,Z4047,Z247,Z247⟩,(R u85 Z1062 85),(R u37 Z1971 37),(R u121 Z2945 121)⟩,⟨(R u106 Z503 106),(R u57 Z1251 57),(R u101 Z2311 101),Z3239⟩,⟨Z684,(R u21 Z1461 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨Z896,Z1606,(R u120 Z2790 120),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z941,Z1765,(R u120 Z2841 120)⟩,⟨⟨Z353,(R (R Z4104 u36 36) u100 100),Z353,Z353⟩,(R u21 Z1140 21),Z2046,(R u121 Z3029 121)⟩,⟨Z539,(R u94 Z1331 94),(R u106 Z2367 106),(R u120 Z3304 120)⟩,⟨Z775,(R u94 Z1544 94),Z2591,Z3637⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3959,(R u1 Z104 1),(R u1 Z104 1)⟩,Z980,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1182,(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨Z564,Z1390,Z2392,Z3351⟩,⟨Z791,Z1565,Z2639,Z3697⟩⟩,⟨⟨⟨Z158,Z4019,Z158,Z158⟩,Z1029,(R u101 Z1937 101),(R u121 Z2932 121)⟩,⟨(R Z484 u42 42),Z1219,(R u108 (R u106 Z2252 106) 108),Z3187⟩,⟨Z645,Z1433,Z2426,Z3445⟩,⟨Z814,Z1587,(R u120 Z2680 120),Z3820⟩⟩,⟨⟨⟨Z288,(R (R Z4053 u36 36) u100 100),Z288,Z288⟩,(R u21 Z1077 21),(R u101 Z1985 101),(R u57 Z2951 57)⟩,⟨Z513,(R u121 Z1271 121),Z2329,Z3260⟩,⟨(R u94 Z709 94),(R u94 (R u85 Z1481 85) 94),Z2485,Z3525⟩,⟨Z901,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2794 120),(R (R Z3906 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3916,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R u94 Z1645 94),Z2806⟩,⟨⟨Z331,Z4062,Z331,Z331⟩,(R u94 (R u85 Z1104 85) 94),(R u101 Z1996 101),(R u121 (R u106 Z2975 106) 121)⟩,⟨Z519,Z1296,Z2344,(R u120 Z3292 120)⟩,⟨Z743,(R u94 Z1530 94),Z2541,Z3551⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3940,(R u65 Z68 65),(R u65 Z68 65)⟩,Z954,(R (R Z1789 u33 33) u36 36),(R u120 Z2887 120)⟩,⟨⟨Z401,(R (R Z4112 u36 36) u100 100),Z401,Z401⟩,(R Z1154 u151 151),(R u120 Z2057 120),(R u121 Z3040 121)⟩,⟨Z546,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2374 106),(R u120 Z3310 120)⟩,⟨Z780,(R u94 Z1551 94),Z2604,Z3661⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3966,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z988 u81 81),Z1905,(R u57 Z2917 57)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1194,Z2170,(R u121 Z3143 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1422,Z2408,Z3376⟩,⟨Z796,Z1572,Z2645,Z3746⟩⟩,⟨⟨⟨Z175,Z4033,Z175,Z175⟩,Z1039,Z1958,(R u121 Z2938 121)⟩,⟨(R u106 Z495 106),(R u120 Z1227 120),(R u108 (R u106 Z2265 106) 108),Z3226⟩,⟨Z660,Z1441,Z2434,Z3496⟩,⟨Z820,Z1595,(R u120 Z2691 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,Z1657,Z2826⟩,⟨⟨Z335,Z4069,Z335,Z335⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z2000 101),(R u121 Z2979 121)⟩,⟨Z525,(R (R Z1312 u28 28) u154 154),(R Z2354 u42 42),Z3297⟩,⟨Z759,(R u94 Z1537 94),(R Z2565 u178 178),Z3609⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R Z962 u17 17),(R (R Z1812 u97 97) u100 100),(R u120 Z2897 120)⟩,⟨⟨Z405,Z4126,Z405,Z405⟩,(R u85 Z1166 85),(R u57 Z2080 57),(R u108 Z3097 108)⟩,⟨Z551,Z1369,Z2385,Z3321⟩,⟨Z784,Z1557,(R (R Z2615 u59 59) u179 179),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3973,(R u65 Z130 65),(R u65 Z130 65)⟩,Z995,(R u37 Z1910 37),(R u57 Z2925 57)⟩,⟨⟨Z462,Z4166,Z462,Z462⟩,(R Z1206 u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3158⟩,⟨(R u108 Z598 108),Z1426,Z2416,Z3415⟩,⟨Z806,Z1579,Z2651,Z3756⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u21 Z1050 21),(R u37 Z1962 37),(R u121 Z2942 121)⟩,⟨(R u106 Z500 106),(R u57 Z1242 57),(R u37 Z2284 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z670 u69 69),Z1445,Z2450,Z3505⟩,⟨Z829,Z1599,Z2771,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z3928 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z932 u81 81),(R u106 Z1756 106),(R u120 Z2838 120)⟩,⟨⟨Z346,Z4076,Z346,Z346⟩,(R u21 Z1131 21),Z2026,(R u121 Z3026 121)⟩,⟨Z532,(R u94 Z1319 94),(R u106 Z2362 106),(R u120 Z3301 120)⟩,⟨Z771,(R u94 Z1541 94),Z2588,Z3632⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3953,(R u1 Z99 1),(R u1 Z99 1)⟩,Z970,(R u37 Z1873 37),(R u120 Z2903 120)⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1170 85),(R u121 (R u106 Z2100 106) 121),(R u57 Z3111 57)⟩,⟨Z557,Z1387,Z2389,Z3326⟩,⟨Z788,Z1561,Z2627,Z3691⟩⟩,⟨⟨⟨Z149,Z3980,Z149,Z149⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨Z473,Z1216,(R u108 Z2205 108),(R (R (R Z3181 u30 30) u64 64) u190 190)⟩,⟨(R u108 Z611 108),Z1430,Z2421,Z3427⟩,⟨Z811,Z1584,Z2675,Z3816⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4048,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R u57 Z2947 57)⟩,⟨(R u106 Z504 106),(R Z1256 u17 17),(R u101 Z2317 101),Z3242⟩,⟨Z689,(R (R Z1470 u30 30) u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨Z897,Z1614,(R u120 Z2791 120),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3933,(R u65 Z62 65),(R u65 Z62 65)⟩,Z943,Z1782,(R u120 Z2842 120)⟩,⟨⟨Z372,(R (R Z4105 u36 36) u100 100),Z372,Z372⟩,(R u21 Z1141 21),(R u120 Z2047 120),(R u121 Z3036 121)⟩,⟨Z541,Z1338,(R u106 Z2368 106),(R u120 Z3305 120)⟩,⟨Z776,(R u94 Z1545 94),Z2592,Z3641⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3960,(R u65 Z116 65),(R u65 Z116 65)⟩,Z981,(R u101 Z1889 101),(R u120 Z2909 120)⟩,⟨⟨(R Z429 u137 137),Z4140,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1187,(R u108 (R u106 Z2144 106) 108),(R Z3129 u53 53)⟩,⟨Z565,Z1391,Z2394,Z3352⟩,⟨Z792,Z1566,Z2641,Z3701⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4022 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,Z1031,(R u101 Z1938 101),(R u121 Z2934 121)⟩,⟨Z488,(R u120 Z1221 120),(R u108 (R u106 Z2253 106) 108),(R u94 Z3199 94)⟩,⟨Z647,Z1434,Z2427,Z3488⟩,⟨Z815,Z1588,Z2682,Z3821⟩⟩,⟨⟨⟨Z291,Z4055,Z291,Z291⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u57 Z2953 57)⟩,⟨Z515,(R u121 Z1274 121),Z2332,Z3261⟩,⟨(R u94 Z714 94),(R u94 (R u85 Z1482 85) 94),Z2488,Z3545⟩,⟨Z903,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2795 120),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3917,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z922,(R u94 Z1646 94),Z2823⟩,⟨⟨Z332,Z4063,Z332,Z332⟩,(R u85 Z1106 85),(R u101 Z1997 101),(R u121 Z2976 121)⟩,⟨Z520,(R (R (R Z1309 u28 28) u30 30) u154 154),Z2345,Z3293⟩,⟨(R Z746 u143 143),(R u94 Z1532 94),Z2548,Z3553⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z956,Z1808,(R u120 Z2888 120)⟩,⟨⟨Z402,(R (R Z4113 u36 36) u100 100),Z402,Z402⟩,(R u85 Z1156 85),(R Z2059 u100 100),(R u121 Z3041 121)⟩,⟨Z547,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2379,Z3317⟩,⟨Z781,Z1553,Z2606,Z3663⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3969 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z989,(R u37 Z1906 37),(R u57 Z2918 57)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,Z1196,Z2181,(R u121 Z3144 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1423,Z2411,Z3384⟩,⟨Z797,Z1573,Z2646,Z3747⟩⟩,⟨⟨⟨Z178,Z4034,Z178,Z178⟩,Z1040,(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨Z496,(R u120 Z1228 120),(R u108 (R Z2274 u100 100) 108),Z3227⟩,⟨(R Z665 u69 69),Z1442,Z2435,Z3498⟩,⟨Z822,Z1596,(R Z2697 u100 100),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3923,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z927,Z1712,(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z336,Z4070,Z336,Z336⟩,(R u94 (R u85 Z1111 85) 94),Z2009,(R u121 (R u106 Z2980 106) 121)⟩,⟨Z528,(R (R (R Z1314 u28 28) u30 30) u154 154),(R u106 Z2356 106),(R u120 Z3298 120)⟩,⟨Z761,(R u94 Z1538 94),(R Z2567 u178 178),Z3610⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3949 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,Z967,(R (R Z1813 u97 97) u100 100),(R u120 Z2898 120)⟩,⟨⟨Z406,Z4130,Z406,Z406⟩,(R u85 Z1167 85),(R (R Z2086 u33 33) u42 42),Z3100⟩,⟨Z554,Z1372,Z2386,Z3322⟩,⟨Z785,Z1558,(R (R Z2616 u59 59) u179 179),Z3670⟩⟩,⟨⟨⟨Z139,Z3974,Z139,Z139⟩,Z1001,(R u37 Z1911 37),(R u57 Z2926 57)⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,Z1213,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3166⟩,⟨(R u108 Z600 108),Z1427,Z2417,Z3417⟩,⟨Z807,Z1580,Z2656,Z3810⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4042,(R Z189 u100 100),(R Z189 u100 100)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1969 37),(R u121 Z2943 121)⟩,⟨(R u106 Z501 106),(R u57 Z1245 57),(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z671,Z1446,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨Z883,Z1600,(R (R Z2776 u53 53) u56 56),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3930,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z934 u81 81),(R u106 Z1758 106),(R u120 Z2839 120)⟩,⟨⟨(R Z348 u69 69),Z4077,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1132 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3027 121)⟩,⟨Z533,(R u94 Z1325 94),Z2365,Z3302⟩,⟨Z773,(R u94 Z1542 94),Z2589,Z3633⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3954,(R u1 Z102 1),(R u1 Z102 1)⟩,Z971,(R u37 Z1875 37),(R u120 Z2906 120)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨Z558,Z1388,Z2390,Z3327⟩,⟨Z789,Z1562,Z2630,Z3692⟩⟩,⟨⟨⟨Z152,Z4017,Z152,Z152⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1933 101),(R u121 Z2930 121)⟩,⟨Z476,(R u120 Z1217 120),Z2222,(R (R (R Z3182 u30 30) u64 64) u190 190)⟩,⟨Z612,Z1431,Z2424,Z3428⟩,⟨Z812,Z1585,Z2677,Z3817⟩⟩,⟨⟨⟨Z284,Z4049,Z284,Z284⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1974 37),(R u57 Z2948 57)⟩,⟨(R u106 Z505 106),(R u121 Z1265 121),(R u101 Z2322 101),Z3258⟩,⟨Z702,(R u94 (R u85 Z1475 85) 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨Z898,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2792 120),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3937,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,Z1785,Z2849⟩,⟨⟨(R Z375 u136 136),(R (R Z4106 u36 36) u100 100),(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R u121 Z3037 121)⟩,⟨Z542,Z1341,Z2370,Z3306⟩,⟨Z777,(R u94 Z1546 94),Z2593,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3963,(R u65 Z117 65),(R u65 Z117 65)⟩,Z982,(R u101 Z1891 101),(R u120 Z2910 120)⟩,⟨⟨(R u65 Z434 65),Z4141,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1188,(R u108 (R u106 Z2145 106) 108),(R u121 Z3132 121)⟩,⟨Z566,Z1392,Z2395,Z3353⟩,⟨Z793,Z1569,Z2642,Z3742⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4025,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1036,(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨(R u106 Z489 106),(R u120 Z1223 120),(R u108 Z2259 108),(R u94 Z3204 94)⟩,⟨Z648,Z1435,Z2428,Z3489⟩,⟨Z817,Z1589,(R u120 Z2684 120),Z3823⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4056,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1987 101),(R u57 Z2955 57)⟩,⟨Z516,(R u121 Z1277 121),Z2333,Z3262⟩,⟨Z719,(R u85 Z1488 85),(R u57 Z2490 57),Z3546⟩,⟨(R Z904 u17 17),(R u94 Z1635 94),Z2797,Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
