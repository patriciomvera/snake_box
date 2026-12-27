import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2728370 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10469269532) (lf 286725) (lf 286725)) (lf 88521223381137) (lf 140200686117047) (lf 136904835915945)) (node (node (lf 11342651529) (lf 105564391079976) (lf 11342651529) (lf 11342651529)) (lf 101716168335525) (lf 14027382981) (lf 1024121)) (node (node (lf 117108525670533) (lf 16912449603) (lf 117108525670533) (lf 117108525670533)) (lf 106114751783057) (lf 15101206673) (lf 3326217)) (node (lf 981886983952629915) (lf 101716973658265) (lf 140202833862863) (lf 3359079))) (node (node (node (lf 9463472261) (lf 10940039198) (lf 9463472261) (lf 9463472261)) (lf 319523) (lf 1581121) (lf 2056427)) (node (node (lf 96216999387271) (lf 123157382692916) (lf 96216999387271) (lf 96216999387271)) (lf 1925293) (lf 1925327) (lf 9372063017957162926262)) (node (node (lf 87421443301523) (lf 14362173526) (lf 87421443301523) (lf 87421443301523)) (lf 12148170899) (lf 52232775720983) (lf 3522857)) (node (lf 1302559) (lf 16845873339) (lf 12986944728738600452128) (lf 3187075))) (node (node (node (lf 4764917767) (lf 11275624488) (lf 4764917767) (lf 4764917767)) (lf 125906229502117) (lf 1597507) (lf 13503584176538449985582)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11611185293) (lf 7449731143) (lf 16980590828)) (node (node (lf 6715326495144419672198) (lf 138553766936676) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1499191) (lf 9076798001593970114710) (lf 3506487)) (node (lf 8191210140627843072142) (lf 139101174472891) (lf 130307497435301) (lf 105562780467216))) (node (node (node (lf 9739988966106397196292) (lf 15033720928) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127004935774343) (lf 8412670172895966150788) (lf 130857723297968)) (node (node (lf 15944596496389) (lf 139650862661696) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 1513254010252525584) (lf 1148553160883421374)) (node (lf 720660063086346376) (lf 9076626847213796245654) (lf 1826911) (lf 3342667)) (node (lf 53328528777233) (lf 1564735) (lf 9076870068535266394278) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 100066027552796) (lf 1204357) (lf 1204357)) (lf 123708011454621) (lf 105015911309471) (lf 15638241449)) (node (node (lf 112709673787525) (lf 125355600674856) (lf 112709673787525) (lf 112709673787525)) (lf 128105521160357) (lf 127557309087940) (lf 1024053)) (node (node (lf 7822122132367603810436) (lf 14363033686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318390276241) (lf 14698602707) (lf 3424537)) (node (lf 51129505521685) (lf 136902151184553) (lf 122610245099679) (lf 3211631))) (node (node (node (lf 11074117765) (lf 105563719991326) (lf 11074117765) (lf 11074117765)) (lf 1859747) (lf 1441187619047604256) (lf 15906676909)) (node (node (lf 113811198713999) (lf 15772057652) (lf 113811198713999) (lf 113811198713999)) (lf 1532067) (lf 6241787981) (lf 16712122552)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 1482805) (lf 1540282755513507862) (lf 3309867)) (node (lf 122606352326811) (lf 16845856923) (lf 123709957996704) (lf 3383707))) (node (node (node (lf 13355786375) (lf 12215148598) (lf 13355786375) (lf 13355786375)) (lf 8412526037914533249156) (lf 1728707) (lf 17114718415)) (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 15906218125) (lf 14966989007) (lf 16980476092)) (node (node (lf 10330320810210796666888) (lf 138553901154406) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427993604118) (lf 66526963769369) (lf 3440961)) (node (lf 35736342749213) (lf 106115557138605) (lf 1062975421309026468) (lf 123154966773776))) (node (node (node (lf 9731907719) (lf 15436374118) (lf 9731907719) (lf 9731907719)) (lf 6715398561535624495238) (lf 12027664488512300269574) (lf 129757943038128)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 15101206735) (lf 3195139)) (node (lf 828750302635262088) (lf 101717107974313) (lf 69825498701911) (lf 3424599)) (node (lf 53330676293657) (lf 35738356211743) (lf 9076870067985174806694) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 14228357148) (lf 1335431) (lf 1335431)) (lf 123708011454609) (lf 140200551833775) (lf 2040041)) (node (node (lf 112710479093893) (lf 138549740404776) (lf 112710479093893) (lf 112710479093893)) (lf 8560081976655523119240) (lf 127557309087880) (lf 16712130775)) (node (node (lf 30238650343447) (lf 1736811) (lf 30238650343447) (lf 30238650343447)) (lf 11879686289) (lf 117112149942421) (lf 3522845)) (node (lf 86322065875085) (lf 9150449853405433594024) (lf 140202699579551) (lf 3482023))) (node (node (node (lf 13221798021) (lf 117658348077086) (lf 13221798021) (lf 13221798021)) (lf 55528088969221) (lf 106115557171361) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 105565330604086) (lf 927837191354310790) (lf 927837191354310790)) (lf 3288703013) (lf 15906480325) (lf 16980599003)) (node (node (lf 118209782161559) (lf 15772418144) (lf 118209782161559) (lf 118209782161559)) (lf 103916265447573) (lf 122609976631495) (lf 3375413)) (node (lf 122606218076311) (lf 35738222026781) (lf 15101198496) (lf 3539327))) (node (node (node (lf 11208417415) (lf 1597475) (lf 11208417415) (lf 11208417415)) (lf 56627600613383) (lf 15369609413) (lf 140203773452463)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 13893165199) (lf 210015244501054)) (node (node (lf 10330573015638421438472) (lf 16912449643) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 101717107859607) (lf 14967070875) (lf 3227975)) (node (lf 53328528793625) (lf 139101174472877) (lf 61029808136231) (lf 136349106503696))) (node (node (node (lf 84122371432581) (lf 16643981347) (lf 84122371432581) (lf 84122371432581)) (lf 26940786663433) (lf 13893165191) (lf 2023603)) (node (node (lf 117110136283283) (lf 15302418532) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 1712333) (lf 3293443)) (node (lf 87421711769747) (lf 106115288719513) (lf 69825364451415) (lf 3277149)) (node (lf 106113677910173) (lf 69823216705567) (lf 66527500754985) (lf 125354526933016)))) (node (node (node (node (lf 873787397950718084) (lf 136349911810076) (lf 873787397950718084) (lf 873787397950718084)) (lf 8265006124671624773776) (lf 9371810785588751548574) (lf 909419)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 385059) (lf 1679555) (lf 17114783927)) (node (node (lf 47832447000599) (lf 17047388286) (lf 47832447000599) (lf 47832447000599)) (lf 12953460881) (lf 117112082825364) (lf 3227943)) (node (lf 720662262378037388) (lf 4228358203) (lf 9371954918371161129118) (lf 3449251))) (node (node (node (lf 2617319431) (lf 136350046027806) (lf 2617319431) (lf 2617319431)) (lf 99517145063557) (lf 869299194305118368) (lf 1957999)) (node (node (lf 97317584773257) (lf 117659958689846) (lf 97317584773257) (lf 97317584773257)) (lf 12685025453) (lf 5436465223) (lf 16846119099)) (node (node (lf 100615985488007) (lf 126459138850916) (lf 100615985488007) (lf 100615985488007)) (lf 846777897163571348) (lf 999917328870719638) (lf 3359031)) (node (lf 7010483411371519295630) (lf 35738221912093) (lf 13134568226422339960868) (lf 9663963152))) (node (node (node (lf 22541666164743) (lf 1736867) (lf 22541666164743) (lf 22541666164743)) (lf 96218610196615) (lf 15369543813) (lf 16040960209)) (node (node (lf 7748434236364146507923) (lf 12885778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702695) (lf 8781650092566125265038) (lf 1148555360443678942)) (node (node (lf 88520954912905) (lf 138555109113976) (lf 88520954912905) (lf 88520954912905)) (lf 135801968320663) (lf 53332555816989) (lf 3195211)) (node (lf 18143888220177) (lf 139100905971869) (lf 13208364209916567142438) (lf 86871619387416))) (node (node (node (lf 11342520453) (lf 17046683683) (lf 11342520453) (lf 11342520453)) (lf 10920940888539839889416) (lf 127008023109831) (lf 1859795)) (node (node (lf 99516071190661) (lf 1925187) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 14027432081) (lf 3547567)) (node (lf 102815008776339) (lf 136901614297241) (lf 123710025195679) (lf 3490145)) (node (lf 123705863954585) (lf 106115691405471) (lf 128108608659625) (lf 136349643374616))))) (node (node (node (node (node (lf 286727) (lf 10940022812) (lf 286727) (lf 286727)) (lf 106113677893785) (lf 106115691307167) (lf 15638257833)) (node (node (lf 6198790635083801870468) (lf 11274838056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 101716705222821) (lf 15637995717) (lf 991333)) (node (node (lf 117110136348821) (lf 16913031292) (lf 117110136348821) (lf 117110136348821)) (lf 12953460911) (lf 14430150867) (lf 3277077)) (node (lf 981886983818403986) (lf 136901614280873) (lf 123710025097375) (lf 3424615))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 1351843) (lf 11806208975238779502624) (lf 1941613)) (node (node (lf 113809185431687) (lf 125356405981236) (lf 113809185431687) (lf 113809185431687)) (lf 1433763) (lf 1794243) (lf 2039929)) (node (node (lf 100615582834835) (lf 15772336214) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 48934106488855) (lf 3162411)) (node (lf 86441664369572614550798358) (lf 12819325083) (lf 12986944728738332016672) (lf 3219847))) (node (node (node (lf 4765048839) (lf 12080021539) (lf 4765048839) (lf 4765048839)) (lf 125906229436549) (lf 581699) (lf 17114718439)) (node (node (lf 7674638256168252850312) (lf 15772074038) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218149) (lf 7449862223) (lf 139105000063164)) (node (node (lf 7895918115861830975622) (lf 139653278580836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396149973036613654) (lf 66526963769431) (lf 3522871)) (node (lf 1318945) (lf 103916399665309) (lf 1062977070778040516) (lf 9664225296))) (node (node (node (lf 9740061023700435124228) (lf 15301640227) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 100617059360903) (lf 1630279) (lf 1071986469257216176)) (node (node (lf 29139004497941) (lf 1736771) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 15101206735) (lf 9408965512754617893054)) (node (lf 828750302635278484) (lf 9076653869361651826838) (lf 53332690034775) (lf 3178833)) (node (lf 53330676293661) (lf 35738356244535) (lf 8781695141208057757862) (lf 100065759117336)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (lf 106113677861009) (lf 140200551866551) (lf 16712016101)) (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 101716705222793) (lf 114362498449544) (lf 827445)) (node (node (lf 1237015) (lf 15034122336) (lf 1237015) (lf 1237015)) (lf 11879686313) (lf 14430134419) (lf 3473689)) (node (lf 51131384569877) (lf 136902151184537) (lf 140202699612319) (lf 3244399))) (node (node (node (lf 13221601413) (lf 10603749406) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 1441187618913386528) (lf 16980484301)) (node (node (lf 927828394321764486) (lf 136351522422836) (lf 927828394321764486) (lf 927828394321764486)) (lf 1925307) (lf 14027432133) (lf 136905708339384)) (node (node (lf 118208171548823) (lf 125359358771296) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674136010772) (lf 1540279456911376406) (lf 3178801)) (node (lf 122606352326807) (lf 9224227824150620029082) (lf 15101313184) (lf 3441023))) (node (node (node (lf 10134610055) (lf 12885426211) (lf 10134610055) (lf 10134610055)) (lf 8412526040113556504708) (lf 1859779) (lf 17114718383)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488437388) (lf 16040730831) (lf 2089087)) (node (node (lf 10330573015638421454868) (lf 139653412798566) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1396149973036613654) (lf 6376104027) (lf 3506497)) (node (lf 53328528793629) (lf 106115557138589) (lf 1062977070777794724) (lf 125353990062096))) (node (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 8486285992611741450374) (lf 12027736546106338197510) (lf 2056439)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 16040452239) (lf 123709085573265) (lf 3227907)) (node (lf 1269787) (lf 101717107974297) (lf 53332690001951) (lf 3473751)) (node (lf 53330676293649) (lf 69823350956087) (lf 1908841) (lf 14228324376)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 7084274890716363292816) (lf 140200551833759) (lf 16712016041)) (node (node (lf 112711552966797) (lf 139649252048936) (lf 112711552966797) (lf 112711552966797)) (lf 8560118005452542083208) (lf 127557309071496) (lf 16712130743)) (node (node (lf 47830836387863) (lf 1925332) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 14295908548) (lf 3490079)) (node (lf 103914386186381) (lf 9150449853405433594008) (lf 140202699514015) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 123155906297886) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274414894044026257412) (lf 106115557105825) (lf 139104127590573)) (node (node (lf 26939175854089) (lf 12214362166) (lf 26939175854089) (lf 26939175854089)) (lf 4094042157) (lf 13758931085) (lf 16980598971)) (node (node (lf 100615985488019) (lf 136354475212896) (lf 100615985488019) (lf 100615985488019)) (lf 101716973625493) (lf 122609976533143) (lf 3391797)) (node (lf 122606218076303) (lf 35738221977645) (lf 15504023779) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 1335363) (lf 13355901063) (lf 13355901063)) (lf 88858040197222780681601030) (lf 13758931077) (lf 140203773255855)) (node (node (lf 14161207443) (lf 123158187999296) (lf 14161207443) (lf 14161207443)) (lf 3288719375) (lf 16040845519) (lf 1720444884026638398)) (node (node (lf 88520954929289) (lf 16913358972) (lf 88520954929289) (lf 88520954929289)) (lf 135802102669463) (lf 14698569883) (lf 3293511)) (node (lf 35736342749201) (lf 139101174472861) (lf 1612349146718330950) (lf 138548129792016))) (node (node (node (lf 9731907717) (lf 16644333688) (lf 9731907717) (lf 9731907717)) (lf 57727649128487) (lf 15503909063) (lf 2056419)) (node (node (lf 86321931657349) (lf 15435874371) (lf 86321931657349) (lf 86321931657349)) (lf 35737416605737) (lf 14027432081) (lf 3326211)) (node (lf 102815008792731) (lf 136902151184567) (lf 69825364418591) (lf 3318163)) (node (lf 123705863954589) (lf 69823216672815) (lf 66527500738601) (lf 126454038577176)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 8265006124671490523280) (lf 9371810785588751483038) (lf 1941739)) (node (node (lf 25840603766799) (lf 13087703092) (lf 25840603766799) (lf 25840603766799)) (lf 10994736881380318609442) (lf 1794253) (lf 16577781975)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 14295793812) (lf 3375401)) (node (lf 846764701413228692) (lf 12819341499) (lf 9371950412022486253726) (lf 3473785))) (node (node (node (lf 4764803079) (lf 138549069316126) (lf 4764803079) (lf 4764803079)) (lf 125906229469349) (lf 869299194305052832) (lf 69826438291535)) (node (node (lf 6493974569610265067656) (lf 123157516910646) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879686285) (lf 6376005711) (lf 9372081034554964132026)) (node (node (lf 118208171532423) (lf 15301697636) (lf 118208171532423) (lf 118208171532423)) (lf 828761849185206420) (lf 1108007568553951382) (lf 3408183)) (node (lf 8191075032088930599054) (lf 68723839311901) (lf 130307766132933) (lf 10939924496))) (node (node (node (lf 13745036271621) (lf 14362001443) (lf 13745036271621) (lf 13745036271621)) (lf 127005338443943) (lf 125908377247941) (lf 16040960177)) (node (node (lf 1220629) (lf 15772155968) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 1712209) (lf 1148555360443678910)) (node (node (lf 101715631349909) (lf 139654620758136) (lf 101715631349909) (lf 101715631349909)) (lf 7010591510958326464662) (lf 53332555702301) (lf 3244363)) (node (lf 35736342732825) (lf 139100905906333) (lf 1612349146650951718) (lf 10200834072))) (node (node (node (lf 92919001391241) (lf 17046986878) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929608) (lf 118211393151111) (lf 1859763)) (node (node (lf 117108257235077) (lf 1597547) (lf 117108257235077) (lf 117108257235077)) (lf 106114751783081) (lf 1843409) (lf 3383707)) (node (lf 120409073901723) (lf 106115288703145) (lf 123710025162959) (lf 3514795)) (node (lf 106113677910161) (lf 140200686117051) (lf 1908967) (lf 138548666662936))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938201) (lf 140200686117039) (lf 16712016101)) (node (node (lf 1155085) (lf 14228455464) (lf 1155085) (lf 1155085)) (lf 97318121808009) (lf 13356277897) (lf 991285)) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (lf 11879702673) (lf 14698586323) (lf 3375385)) (node (lf 981886983952621714) (lf 136901614280857) (lf 140202833862815) (lf 3457383))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 1368227) (lf 1441187619047702576) (lf 16980484325)) (node (node (lf 96217938927759) (lf 126455917625396) (lf 96217938927759) (lf 96217938927759)) (lf 1532079) (lf 1053962173398220994) (lf 206716307046488)) (node (node (lf 118207768879251) (lf 136353804124246) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 52232641372183) (lf 3195179)) (node (lf 86441664369572614550765582) (lf 16845889723) (lf 12986944727638820388896) (lf 3416479))) (node (node (node (lf 10134560903) (lf 12080930868) (lf 10134560903) (lf 10134560903)) (lf 6641602578041397330052) (lf 1614019) (lf 16040911055)) (node (node (lf 7674638256168252833928) (lf 136351656640566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12684992653) (lf 7449731087) (lf 16980590780)) (node (node (lf 7896026205551422750854) (lf 15435915366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 170428463505446) (lf 53332287348761) (lf 3350935)) (node (lf 18144022470681) (lf 139100906021045) (lf 1062977070778040484) (lf 13087408144))) (node (node (node (lf 84122371432583) (lf 15302156388) (lf 84122371432583) (lf 84122371432583)) (lf 127005875364007) (lf 56630687948871) (lf 130857723101360)) (node (node (lf 29138736029701) (lf 1736899) (lf 29138736029701) (lf 29138736029701)) (lf 16040452263) (lf 1712335) (lf 3162371)) (node (lf 828746454143238280) (lf 9076653868811560468630) (lf 69825498701915) (lf 3211601)) (node (lf 35736342700049) (lf 69823350956091) (lf 9076843046387410583718) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 140200551866527) (lf 136904835899561)) (node (node (lf 112710479126669) (lf 11275165736) (lf 112710479126669) (lf 112710479126669)) (lf 6789194545579406164104) (lf 1044949476048404616) (lf 17114800375)) (node (node (lf 30238247673875) (lf 15302557796) (lf 30238247673875) (lf 30238247673875)) (lf 106114751766673) (lf 14698569875) (lf 3490073)) (node (lf 85837127663781805736280076) (lf 136901614182553) (lf 140202699579599) (lf 3285391))) (node (node (node (lf 11074183301) (lf 13087522846) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 106115691421873) (lf 16980484269)) (node (node (lf 927837190414786694) (lf 138550545711156) (lf 927837190414786694) (lf 927837190414786694)) (lf 1053944579064430754) (lf 15906513101) (lf 16712007864)) (node (node (lf 100615582834823) (lf 126458870415456) (lf 100615582834823) (lf 100615582834823)) (lf 103915996995733) (lf 12617996333166656798742) (lf 3244337)) (node (lf 122608365609119) (lf 1548349) (lf 123709957996704) (lf 3473791))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (lf 1368103) (lf 1613893) (lf 16040714415)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 1433647) (lf 14966972615) (lf 210015244632158)) (node (node (lf 10330573011789929414664) (lf 16643981419) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 105015777091751) (lf 14967070931) (lf 3522881)) (node (lf 18144022437905) (lf 139101174472885) (lf 1892455) (lf 126453501706256))) (node (node (node (lf 10268778631) (lf 1335403) (lf 10268778631) (lf 10268778631)) (lf 8486322024707295297670) (lf 14430101703) (lf 2023651)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715618958) (lf 14027448465) (lf 3252619)) (node (lf 32437673631771) (lf 136901614297269) (lf 69825498701903) (lf 3490135)) (node (lf 88521357631641) (lf 69823350956079) (lf 66527500755045) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 8264866511433774596240) (lf 140200551768223) (lf 1908905)) (node (node (lf 918828892453732493) (lf 100067638165556) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 17114783975)) (node (node (lf 30238247673863) (lf 16644735096) (lf 30238247673863) (lf 30238247673863)) (lf 12953460905) (lf 14295908500) (lf 3522847)) (node (lf 103914654638229) (lf 9150449853405433495704) (lf 9371954918371161194702) (lf 3375481))) (node (node (node (lf 1006706695) (lf 125354929586206) (lf 1006706695) (lf 1006706695)) (lf 99517413531813) (lf 7121298999747529801888) (lf 130307497500845)) (node (node (lf 44533509398537) (lf 13087719478) (lf 44533509398537) (lf 44533509398537)) (lf 4094009381) (lf 15906480269) (lf 17114816731)) (node (node (lf 118208171532435) (lf 138553498501216) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 135804653068439) (lf 3506485)) (node (lf 122608365592731) (lf 35738221977629) (lf 8634112179769926238370) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 1597603) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 15369674949) (lf 9372022478413690945710)) (node (node (lf 12013756563) (lf 125357211287616) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 14966972559) (lf 1720444884026638398)) (node (node (lf 101715631349911) (lf 17046683755) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 16846119067) (lf 3342663)) (node (lf 53328528793617) (lf 103915996946589) (lf 1612349146718330918) (lf 139647641436176))) (node (node (node (lf 92919001325701) (lf 16912449571) (lf 92919001325701) (lf 92919001325701)) (lf 57727112241161) (lf 14430036103) (lf 2056403)) (node (node (lf 99516339658901) (lf 15436636262) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 15101206733) (lf 3350935)) (node (lf 120407194837147) (lf 101717107875993) (lf 123710025195735) (lf 3375457)) (node (lf 88521357598865) (lf 69823216672799) (lf 15638257893) (lf 10201423896)))) (node (node (node (node (lf 1409359877) (lf 139648446742556) (lf 1409359877) (lf 1409359877)) (lf 1335331) (lf 9371810785588483047582) (lf 1958123)) (node (node (lf 43432789811215) (lf 14228553780) (lf 43432789811215) (lf 43432789811215)) (lf 1433773) (lf 1695939) (lf 16577781943)) (node (node (lf 47832447049751) (lf 125358687682646) (lf 47832447049751) (lf 47832447049751)) (lf 12282405043) (lf 1761367) (lf 3424553)) (node (lf 846764701413228684) (lf 12685107379) (lf 1843297) (lf 3506553))) (node (node (node (lf 4764852231) (lf 139648580960286) (lf 4764852231) (lf 4764852231)) (lf 125905424130181) (lf 869299194036617376) (lf 69826438291503)) (node (node (lf 7674566190327676371080) (lf 125356540198966) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906250925) (lf 7449747535) (lf 2072701)) (node (node (lf 118209782210711) (lf 15772450916) (lf 118209782210711) (lf 118209782210711)) (lf 846776247694688404) (lf 1108003719927611542) (lf 3424567)) (node (lf 8191210140627843104918) (lf 106115557187765) (lf 130307766132901) (lf 98965710602256))) (node (node (node (lf 22541666164741) (lf 14362632278) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707719) (lf 117111747289221) (lf 15906709681)) (node (node (lf 15944596496403) (lf 136352327729216) (lf 15944596496403) (lf 15944596496403)) (lf 11879702671) (lf 53331750412305) (lf 1148555360443547838)) (node (node (lf 101715094446217) (lf 139654889193596) (lf 101715094446217) (lf 101715094446217)) (lf 9076653869361651925158) (lf 68725987057693) (lf 3260747)) (node (lf 53328528777241) (lf 7084401006900703232156) (lf 128108608413863) (lf 10939990040))) (node (node (node (lf 10268844169) (lf 98967321215016) (lf 10268844169) (lf 10268844169)) (lf 10920940892388331913224) (lf 127008023044231) (lf 1728691)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 15101206673) (lf 3178761)) (node (lf 837756402579759250) (lf 106115288703129) (lf 140202833862871) (lf 3539297)) (node (lf 123705863954577) (lf 106115691372719) (lf 15638257833) (lf 139648178307096))))) (node (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 123705863938193) (lf 140200686117023) (lf 1908965)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 101716168319113) (lf 15638077639) (lf 1024101)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751766697) (lf 14295916691) (lf 3408153)) (node (lf 1286173) (lf 106115288604825) (lf 140202699612375) (lf 3539303))) (node (node (node (lf 13221568645) (lf 100066161770526) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 1441187619047702560) (lf 15906676941)) (node (node (lf 113810124972175) (lf 12080472116) (lf 113810124972175) (lf 113810124972175)) (lf 1925295) (lf 1679437) (lf 16712122600)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 6863008549520194945170) (lf 1540282755513507910) (lf 3244331)) (node (lf 88521357615255) (lf 12550824091) (lf 15101313232) (lf 3359103))) (node (node (node (lf 11208302727) (lf 12214255651) (lf 11208302727) (lf 11208302727)) (lf 8412490009117514285188) (lf 1630403) (lf 16040911023)) (node (node (lf 1812111379) (lf 138550679928886) (lf 1812111379) (lf 1812111379)) (lf 15906349229) (lf 14027448519) (lf 139105000063164)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 170428463505430) (lf 66526426882073) (lf 3375425)) (node (lf 18144022470673) (lf 139100906021021) (lf 1044961022799544484) (lf 14228258832))) (node (node (node (lf 92918464454791) (lf 15435874339) (lf 92918464454791) (lf 92918464454791)) (lf 127005875298439) (lf 56630687883271) (lf 130857454665904)) (node (node (lf 10182836931262867980292) (lf 14362001475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12819226767) (lf 14027448465) (lf 3187075)) (node (lf 828750302635278472) (lf 106115288719541) (lf 53332690001999) (lf 3359063)) (node (lf 53328528744465) (lf 35738356211759) (lf 9076870068535266164902) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 123708011454617) (lf 105015642808479) (lf 15638241449)) (node (node (lf 112711552868493) (lf 136350717116456) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034123428) (lf 127556637982856) (lf 16712130791)) (node (node (lf 47830433718291) (lf 15436775526) (lf 47830433718291) (lf 47830433718291)) (lf 12953460909) (lf 8043744303020015894674) (lf 3522841)) (node (lf 103914654638235) (lf 7084382990303170461848) (lf 122609976598687) (lf 3342703))) (node (node (node (lf 13221666949) (lf 14228373534) (lf 13221666949) (lf 13221666949)) (lf 55528894308389) (lf 106115691421857) (lf 15906480301)) (node (node (lf 927837191354318991) (lf 139650057355316) (lf 927837191354318991) (lf 927837191354318991)) (lf 1417261) (lf 14027432077) (lf 17114833147)) (node (node (lf 118207768879239) (lf 15033262176) (lf 118207768879239) (lf 118207768879239)) (lf 103916265447589) (lf 1540282755446259734) (lf 3326257)) (node (lf 87421577519247) (lf 35738222026805) (lf 123709957996704) (lf 3506559))) (node (node (node (lf 13355835527) (lf 548899) (lf 13355835527) (lf 13355835527)) (lf 56628540153895) (lf 14295867589) (lf 140203773452495)) (node (node (lf 14161191059) (lf 14228652096) (lf 14161191059) (lf 14161191059)) (lf 3288719399) (lf 16040714439) (lf 210015244632126)) (node (node (lf 10330573015638421454856) (lf 16644923512) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105015777091735) (lf 16846151899) (lf 3547567)) (node (lf 35736342749209) (lf 106115557073053) (lf 61029942616103) (lf 15771762704))) (node (node (node (lf 11342520455) (lf 1925283) (lf 11342520455) (lf 11342520455)) (lf 1384489) (lf 15503843527) (lf 2023635)) (node (node (lf 117108525670547) (lf 15301640259) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 15101206733) (lf 3260675)) (node (lf 50029859676187) (lf 106115288719529) (lf 69825498701855) (lf 3539287)) (node (lf 88521357631633) (lf 69823350956063) (lf 57731273498665) (lf 123155503644696)))) (node (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 8265006124671624773784) (lf 7084410014100092207262) (lf 16712016041)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118009301034107016) (lf 1695949) (lf 17114783959)) (node (node (lf 47830433718279) (lf 16913170556) (lf 47830433718279) (lf 47830433718279)) (lf 11879653521) (lf 117112082825364) (lf 3178789)) (node (lf 6936696433977169445004) (lf 9150449853405299277976) (lf 8265145767599913156766) (lf 3424633))) (node (node (node (lf 1543577607) (lf 126454441230366) (lf 1543577607) (lf 1543577607)) (lf 125905692598437) (lf 869299194305118384) (lf 9298226494919463764140)) (node (node (lf 114910844559501) (lf 14228570166) (lf 114910844559501) (lf 114910844559501)) (lf 11879686309) (lf 1062963875027648652) (lf 17114816699)) (node (node (lf 118209782145171) (lf 139653010145376) (lf 118209782145171) (lf 118209782145171)) (lf 846777897163571364) (lf 1108007568553951430) (lf 3522869)) (node (lf 122608365592719) (lf 68723839311925) (lf 1876069) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 1736739) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 14295801989) (lf 16040960233)) (node (node (lf 14161240211) (lf 126456722931776) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 16040714383) (lf 140203773386943)) (node (node (lf 101715094462601) (lf 17047576702) (lf 101715094462601) (lf 101715094462601)) (lf 135802505322663) (lf 1126021967331868826) (lf 3162443)) (node (lf 53330676293663) (lf 139100905971885) (lf 1612345848116068390) (lf 85772107743256))) (node (node (node (lf 10268778629) (lf 16912769148) (lf 10268778629) (lf 10268778629)) (lf 10920940892388331929636) (lf 15503777927) (lf 2056371)) (node (node (lf 117108525703317) (lf 876611) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 123709085556881) (lf 3449251)) (node (lf 120409073885339) (lf 136901614297257) (lf 140202833862875) (lf 3440993)) (node (lf 106113677910169) (lf 106115691405495) (lf 15638257893) (lf 15771828248)))) (node (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (lf 303139) (lf 9371806279240076607646) (lf 1925347)) (node (node (lf 87420906365063) (lf 117659824472116) (lf 87420906365063) (lf 87420906365063)) (lf 1532077) (lf 1794255) (lf 16577650871)) (node (node (lf 47832446984199) (lf 126458199326806) (lf 47832446984199) (lf 47832446984199)) (lf 12550840499) (lf 52232775721031) (lf 3457321)) (node (lf 846764701413179532) (lf 12685107355) (lf 12986944728738600517664) (lf 3539321))) (node (node (node (lf 2617434119) (lf 11274616867) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 869298094524989600) (lf 13503516619794991923246)) (node (node (lf 7674638247921714299016) (lf 126456051843126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12684992677) (lf 6375989319) (lf 139105067180221)) (node (node (lf 118209782145159) (lf 136354743648356) (lf 118209782145159) (lf 118209782145159)) (lf 846777897163456660) (lf 1108007568553853078) (lf 3473719)) (node (lf 8191210140627843104910) (lf 106115557187741) (lf 128108474179749) (lf 100065222246416))) (node (node (node (lf 22541666230281) (lf 15033172003) (lf 22541666230281) (lf 22541666230281)) (lf 127005875314855) (lf 125908377182341) (lf 130857723298000)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 16040468655) (lf 53331750395921) (lf 1148555359906676926)) (node (lf 6789122479188201341064) (lf 9076653869361651925142) (lf 12839492372788972978204) (lf 3293515)) (node (lf 35736342732817) (lf 9298023808194401632412) (lf 9076870068535266394310) (lf 92369177608216))) (node (node (node (lf 11342585993) (lf 100066832859176) (lf 11342585993) (lf 11342585993)) (lf 97318121824421) (lf 8486466157489704943750) (lf 1126035161941164210)) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (lf 11879702697) (lf 1712273) (lf 3211529)) (node (lf 981871590655615122) (lf 136902151184565) (lf 123710025162911) (lf 3391845)) (node (lf 123708011454623) (lf 106115691372703) (lf 16712016103) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x257e0e483e9084d 0x258648485431215 0xd6e1ad867106c5 0x3fc11f83d5067d) (w 0x258e18e835e86c7 0x259607f8239067d 0x65a4b3c3f50da1 0xab24b4c2bf0582)) (q (w 0x1dfa1fdc3fb080a 0x1d9c296477f8f4a 0x25ae0a787050df6 0xf2c4b6c37d0671) (w 0x25c63d4876692df 0x1c144b9c7a90e71 0x52c4bbc34712eb 0x25ee2b7896692f3))) (q (q (w 0x129404b80a3017d 0x19bc33a86d88147 0x67c1cf818492fb 0x25c4382497f8332) (w 0x1b424c1c5291303 0x1bde3b486f70f56 0x26162c185790949 0x1b044c3c6750a29)) (q (w 0x262e08e83469313 0x1e9a4c6c6af0d81 0x3b40cb498f8f52 0x19bc29f499182e2) (w 0x15ec23685398a72 0x41422b85168a7f 0x22024cac6751327 0x228a4cbc8dd071a)))) (q (q (q (w 0x24324ccc8ad0c4a 0x1b024cdc9170c4a 0x7e40b3499d8cd6 0xe041be8880933f) (w 0xfe420182ac9343 0x268e0fb816687f3 0x269622a823b0b95 0x14524d3c6af0d89)) (q (w 0x7fc46e49a981fa 0x265a4d5c9331072 0x26324cbc6ad0716 0x26be46a89ad8c4a) (w 0x269a4d8c4fb0b4d 0x1ea43ba49b3879a 0x1a3c35549b58f4e 0x223a4dcc5ff136f))) (q (q (w 0x168a4ddc381070a 0x1e443b549bd8a86 0x185c35649bf8f0a 0x1a64209835e9383) (w 0x271622a848e9387 0x271e22a86250b85 0x272644083751161 0x27241b8838710fd)) (q (w 0x272e23985e49393 0x1d2c3bcc77b0ef1 0x273e239853c939b 0x26843ef837b0fc9) (w 0x274e227851293a3 0x26ec43e838d1155 0x275635786c29377 0x8d411d893d0559))))) (q (q (q (q (w 0x11d429c49d78446 0x276e1f586d093b3 0x1d1a4eec3831381 0x13ec24849df8f52) (w 0x278e4b9874693c3 0x20424f2c6110d59 0xce24f3c80701fa 0xe1c41149e98ce2)) (q (w 0x113c28d49eb9052 0x27be18a843e93db 0x24a24f8c4fb0b61 0x1aaa4f9c68d0d22) (w 0x27de30b89f58d26 0x27e645580fd1229 0x1b0a4fdc6250d91 0xe1c43e49fd8cee))) (q (q (w 0x24624d0c9a1112e 0x1d7a4ffc8af01fa 0xa6c24a87290ee6 0x280e34886a89403) (w 0x1aa2502c25d06c1 0xc8419c4a078d26 0x1aaa505c0f11413 0xc5421b4a0d8c2e)) (q (w 0x284623a8018941f 0x1b12509c235067d 0x101c21e4a15879a 0x140c28a440783ee) (w 0x286634c835e942f 0xd6a50dc0550525 0x10da50ec3ff04ba 0x287e1e6823507f6)))) (q (q (q (w 0xab2510c3d90d89 0x26d44b34a238d66 0x3dc44e45a18b42 0x279e4f38a2581ea) (w 0x289e43e83751129 0x289c1c0836b10fd 0x123c2558490944f 0x28ae15b82ac9453)) (q (w 0x62399c7a50e65 0x1b223d2c87311fe 0x11d429e48ff8c56 0x28be3578a20945b) (w 0xce2518c3250031 0x95c1ad4a3387b2 0x28de20582ac946b 0x10a43d3c9df0f4d))) (q (q (w 0xcf433e851893bf 0x225a51cc23b08aa 0x284251dc8a1041e 0x83c4684a11888e) (w 0xc5414b4a3d9236 0x88c1128292947f 0x1e5e3cc87969483 0x7e42d54a438e92)) (q (w 0x291e3d48780948b 0xd82524c6250cbd 0x1982525c66f0cfa 0x1a641b04a4d8c4a) (w 0x1ca6394829a949f 0xa52528c68d0d51 0x1952529c60304c2 0x12c432f4a55899e)))))) (q (q (q (q (q (w 0x11dc518836094af 0xa42518c25f0d3a 0xc2c3344a598476 0x19ac3624a5b8c5a) (w 0x1bec3b3852894bb 0x5a252fc7750ecf 0x62530c20301ea 0xd82416c821105a)) (q (w 0x89c4248a638d3e 0xc745194a65844a 0x299e18a82949467 0x278c2134a698c2a) (w 0x1bec39c834894d7 0x1ce603e81608df7 0x22721a1c9e30685 0x1f8a536c7eb070a))) (q (q (w 0x2252537c7e106da 0x29be5378379070a 0xd12538c3eb0689 0x5a2539c3eb14d6) (w 0x1e643a44a7581e6 0x15442ca471d8e3a 0x14bc37c876e8b2b 0x11542e34a778e86)) (q (w 0x29ee0eb87d894f3 0x1eac3b4c7990ed1 0x75c1f7842894fb 0x2a0635786d894ff) (w 0x1cf63d587990e79 0x1baa541c6d1068a 0x2a1600287270f26 0x2a1e1e283d70559)))) (q (q (q (w 0x149a544c31d0675 0x18c42e14a8b8ad2 0x2a3e04680bc951b 0xf1e1e383db0559) (w 0x1bca4dac9b50da1 0xc8406c46f38dea 0x102415f82ac8deb 0xc744b1833b0672)) (q (w 0x2a4e191867e9523 0x1d043b6c77b0ed9 0x28260768a08952b 0x2a0a54bc3230559) (w 0xfd45414a9987d6 0xaf432f4a9b8ade 0x2a542964a9d8cce 0x197c54e8636953f))) (q (q (w 0x2a8e34786a69543 0xd22552c6b70559 0x1be43874aa7952a 0x1bb437580048e1f) (w 0xb8416c84368dd7 0x199c25686368ddb 0x5cc0de4aa98cc2 0x2ab602f814e9557)) (q (w 0xd7a557c10b0295 0x2ac61128265152e 0x1c82559c31d066d 0x1be43a147218df2) (w 0x1be637c87368e87 0x2aca39bca850535 0x1c9c14d4a858482 0x1d6e3ad84948e4f))))) (q (q (q (q (w 0xab255ac3bd0559 0x155a55bc3d50786 0x1ad42c58ab982ea 0x2af601683389577) (w 0x2aca55fc2bf0671 0xdb44b14ac186da 0x2b1631985c49587 0x202a563c1110695)) (q (w 0x12564c1e903ba 0x2b1a372c6e70dca 0x1e4438f46e787ea 0x14aa385c70b0e3f) (w 0x2b3608c8acb954e 0x2a92567c10b0a59 0xeec2134aa58c42 0x2b4e08a814e95a3))) (q (q (w 0x1c2256ac1750949 0xfa41a547098f32 0x2b6635786da95af 0x1c5a56dc113104d) (w 0x117c2e347178f42 0x2b7e0b8819a95bb 0x302570c08b0181 0x117c28d4ae38622)) (q (w 0x2b9e345894095cb 0x2ba628383250cfd 0x3bc575c17101b1 0x1ea63d4871a95db) (w 0x1ab2577c07b0185 0xe343554af1871a 0x2bd6281853a95e7 0x2bde1d483a70cfd)))) (q (q (q (w 0x2b257cc2e30175 0x2040b440ad85c6 0x2bf617b842a95f7 0x2ad257fc3850d55) (w 0xafc1ef4ab58792 0x2bbe18b8aee9603 0x2b521a1c3430851 0x26140e081bd09a2)) (q (w 0x15fc2d44ad5888e 0x2c1628185169607 0x2c1e2b983ef0da1 0x2c2633384ad0cc1) (w 0x50a585c2e30161 0x2ad2586c0150022 0x2c3e21e84390602 0x19c436185bd066d))) (q (q (w 0x16f635686a90cd6 0xcda588c0c90211 0xaf43618677056e 0x2c5605280c29627) (w 0x280258bc4fd0915 0x106a0b7c16d02de 0x50a58cc29d053e 0x67a58dc009000e)) (q (w 0x19441564b1d8116 0xc7455e8ac0963f 0x8cc38b8722957b 0x15d429b42338536) (w 0x142c29e47178a12 0x1e92590c69f026e 0x2c960288b23826e 0x2c9e1e689531569))))))) (q (q (q (q (q (q (w 0xefe1df83cf0559 0xa7c18f8247066d 0x14c02a8360879f 0x2cae01882469653) (w 0x9aa596c5b30bc1 0x11c0b34b2f85c2 0xd7c5948b2e9663 0x2cbe098853d06c2)) (q (w 0x3e40b480250675 0x259e2b989669667 0x1e0c3cc87ab0da9 0x2cde181843c966b) (w 0x10f421f83fd077d 0x2cee27785b09673 0x209259acb350ba9 0x261644d88a9130a))) (q (q (w 0x16ba3c2c7910f09 0x4c4532479189d2 0x15ec2d74b2f965e 0x1ea43c04b3d89d2) (w 0xb64096826a8f03 0x1ea61ae835f044a 0x5ba53ac07714e9 0xe6c580409b8136)) (q (w 0xbb20b7c33b0672 0xc3c1564b01814a 0x10e421f83f707fa 0x2d06132835c967f) (w 0xeaa5a1c9710f29 0x10041ae4b4582e6 0xc340614b478d32 0x9419f4b498422)))) (q (q (q (w 0x1a0448b4b4b8046 0xd540288268969b 0x18943614b4f85c2 0x28ae16d8a2a96a3) (w 0x10fc19c833f063e 0x2d5607e851696a7 0x1a542f486730db5 0x2d6633d833696af)) (q (w 0x2d525adc67b0675 0x13ec3334b5d8a06 0x12d404b4b5f8c0e 0x1bce3798004896b) (w 0x14e25b0c24f128d 0x11c1b04b638aea 0x2d9e133836096cb 0x30a5b4c0a50381))) (q (q (w 0xe6c20d4b6b813e 0x28de2088a3696db 0xcea5b7c2a507bd 0xb941ae4b718486) (w 0x1abc20886db16e7 0xb841b04b758d32 0xab45bbc31d12c6 0x2d025bcc66b0d66)) (q (w 0x1a744b14b7b8d3a 0x258c5bb8b6c96fb 0x2afe55f833a96db 0x2dfe00480070289) (w 0x7023a6c74f0e99 0x2e06207835b05c6 0x67a5c1ca3712c5 0x29f42944b858052))))) (q (q (q (q (w 0x2a445b64a7d960e 0x2e1e18e833916ee 0x258a5c1c6991705 0x13625c4c4010d32) (w 0x2dd45434b8b814e 0x2a9436d4b75863a 0x145c22a8246971b 0x17ec2484b8f8676)) (q (w 0x13405d4b9189f6 0xfe421e4b93808e 0x1c0844b9583fe 0x1e643c14b97801e) (w 0x189c22885c28f07 0xf441e082ac8f33 0x2e6416f8ad89733 0x2e762d985de9737))) (q (q (w 0xd6a5cfc0270a2d 0x1d3c38a4ba187fe 0x2e8e23b8b908e2b 0x1b8436e864b1549) (w 0x1894595833a974b 0x146c4c4867d0c5a 0x277a595c0fd1352 0x270a4efcb0707de)) (q (w 0x10fa5d3c31d0252 0x17225d4c3c9061e 0x1b725d5c6c10ce6 0x2eb655282ad081a) (w 0x2d4c33b861b0d85 0x2d4e1e684390672 0x1b7e36f866b0dc1 0x1b8618e83210289)))) (q (q (q (w 0x91a5d7c5730da1 0x2c2a5d8c0290582 0x1340564b0b809a 0x2d3e1128b4e815b) (w 0xc9a5d8c2231761 0x188435d4327844e 0x195630e86548d77 0x16d223fc44708fd)) (q (w 0x112428745b58896 0x118622284608a1f 0x9b2134c22504d1 0x894135426d844a) (w 0x18de30d863684d7 0x912123c223048d 0x88c12442458446 0x92e111824a8493))) (q (q (w 0x2b0a52ac61d14a9 0x1a443534ac38d26 0x2ed634886aa9767 0x2e9a5c4c3671711) (w 0x88c5154ba786d6 0x25be07a896e9457 0x952129c22104a5 0x110c23442558442)) (q (w 0x11ae221846a88d3 0x18fa320c6190c81 0x4e450e463f8c32 0x29861be8a60943b) (w 0x2af2529c06f14a5 0x1a8c4cb4abd86da 0x27de1bb89f6932f 0x2c4a56bc11d15ad)))))) (q (q (q (q (q (w 0x1a745584b1387ae 0x2b560f98ad49563 0x28c21e7c2a9079d 0x88c50f4a31888e) (w 0x2a465bb8a90943f 0x28a597c341165d 0x1bc400240a38026 0x1ba637480048de3)) (q (w 0xa6a002c6ef0009 0x1c9414d46ef8e46 0x1c8e3ab84948537 0x1252392c7590929) (w 0x1d7c24a47578eba 0x12563b084948eb3 0x1c4a386c77b0e19 0x1d3c38847138ef6))) (q (q (w 0x1bbe3d086ee8e23 0x1ba2391c7a10e45 0x1e8c14d46e98f46 0x1c963d187248537) (w 0x1d4238cc7930e31 0x1e34002474f8f26 0x1d463c68756800b 0x1bc23a9c7730ea5)) (q (w 0x1dcc3ac46f18ee6 0x1c063a287008eaf 0x62397c7450e5d 0x112400c449d893a) (w 0x111622280188893 0x623a2c8510031 0x110400c475991f6 0x111e22380188883)))) (q (q (q (w 0x62225c44b0031 0x128c00c44998932 0x1d7647880188947 0x623afc8e50031) (w 0x240c00c4761919a 0x1dee48380188ee7 0x623c6c8e90031 0x23d400c4793916a)) (q (w 0x1e8e3f480188f43 0x623f4c8ed0031 0x1f1400c48519136 0x6640780188f8b) (w 0x129200bc0170949 0x34252480f90aa 0x4e00984a4801b 0x16d2252c86f101d))) (q (q (w 0x8743a245b58452 0x1d6643687588e8b 0x112a220c8530881 0xdbc50e444b8452) (w 0x1d76432875c901f 0x1d8242ac8590ebd 0x21dc3b94761909a 0x1dee43d877a8ee7)) (q (w 0x1e4a3c6c85d0f19 0x21a43d047939092 0x1e8e3ee87a28f43 0x21423f4c8610fd1) (w 0x1eec3e24851908a 0x6640180188f77 0x2e6a3e2cab106b5 0xdec50f442d885a))))) (q (q (q (q (w 0x226e34f8b2e90df 0x1122051c0070145 0x192445ac013001a 0x108a466c50712fa) (w 0x22d2211c98b13c6 0x186c31588cd0b02 0x14544c485070a0a 0x23360368ba2916b)) (q (w 0x146c28384570891 0x115424948e58a2a 0x23b627d88e98c0e 0xcec55f8025048d) (w 0x4c00b87a491e3 0x111247ac94f001a 0x262a47dc12d0246 0x1a742f2490387d2))) (q (q (w 0xd1a50ec25f120f 0x2ac63d88a1f8e86 0x2cbe08e83f512ce 0x171418f862907bd) (w 0x8ec5ad833f0676 0x16040094b9b8c12 0xb1c3624bb78aee 0xa4c15b824a9773)) (q (w 0x2eee130860314a6 0xce25dec3f51315 0x19dc35b8abf07be 0x8ec190833a977f) (w 0x286651b8a189783 0x12425e1ca43084d 0x24325e2c4fb0c2a 0x190c3304bc78d06)))) (q (q (q (w 0xba420b4bc98bfa 0x2f2e3578a810dba 0xc745e6c2390675 0x292c12e8448979f) (w 0x2f4634189409497 0x13a42d34bd38d02 0x11125ebc58117ab 0x146c4d48bd98a0e)) (q (w 0x1a0c34288a297b7 0x68c04d81a497bb 0x178204dc1a5013a 0x10f204ec64304be) (w 0x10b65cc842d080a 0x10e25efc3fd0879 0x2e4c1b0442d885a 0x2f8e34f813f17c3))) (q (q (w 0x2f9616d82e70175 0xc7c5f3c02d066d 0xb6c15683cf879e 0x2d4c21f84391626) (w 0xcfc5d8819e96a7 0x1b1415e8a2297d3 0x1abc36e42bd8d92 0x2d4e1e68b529447)) (q (w 0xce401682c3048d 0x1b243628677066e 0xc7c1e7833897d7 0xc3418082ac879f) (w 0xc362b286d08603 0x14f25f6c0ed10a9 0x3840a84bef8cea 0x2fce12785d497e3)))))))) (q (q (q (q (q (q (q (w 0x1acc5fac31f1689 0x9da5fbc43b0602 0x3625fcc221043e 0xc842858bfb826a) (w 0x1bca5fec0ed02e2 0xffc1af4bff822a 0x1a7c18e8367027a 0x15962b2859e9803)) (q (w 0x300e34b85911445 0x23d2602c3671565 0x1acc3624c078b0e 0x1600287029813) (w 0x91a2b2c5590ac9 0x12cc04b4703856e 0x303608185149817 0x3740a54c0f8a06))) (q (q (w 0x93c2eb4c11821a 0x3c408284409827 0x163c2c488f4982b 0x306606e86f0982f) (w 0x3400980170ec1 0x34009877a9837 0x1cc0624c1d92ae 0x1a45b54c1f810e)) (q (w 0x27c04580ba96d7 0x235460088bc9843 0xfc61f886d09803 0x2762611c111068d) (w 0x3c43d28c258276 0x140c289851508ae 0x53c0708bfe984f 0x20e25ffc1511822)))) (q (q (q (w 0x1c540d14c298ade 0x30b64c786d09857 0x28b2617c0db0a29 0x163c29c4a2d8276) (w 0x307c5b587a49863 0x30a6614895a9867 0x4d609a813b0f49 0x1b4a591c13f1645)) (q (w 0xfe2168c2d105aa 0xc741ca4c358116 0x4a61bc33f067a 0x1bbc395447b88f6) (w 0x138439187629873 0x1a6c23985368e47 0xc741b383388ec7 0x2c062078b009877))) (q (q (w 0xd2261ec4131445 0x1c3c3a1814f04e2 0x30fe379875484e3 0x89430e82e5150d) (w 0x1a7c09e8af49883 0x10dc1e48ba49887 0x1dca622c3670802 0x1252623c13f026e)) (q (w 0x87c13c472f8e5e 0x140734c498442 0x39e1158c36800b 0x174a020c0410bad) (w 0x206a25fc4bf0986 0x30ea261c3cd0796 0xfc0204c37879a 0x106387879e807f))))) (q (q (q (q (w 0x199a396c6eb0e59 0xf345594c4b8c86 0x3742af4c4d86ce 0x1d6c3a886eb0ee2) (w 0x314631683f8989f 0x314e19e86770d89 0x1b4262ac6190d99 0x1043524c5787ca)) (q (w 0x316627f86628083 0x1b3262dc4730bbd 0x31762b685a3097a 0x111262fc0550a71) (w 0x303c40b4c618062 0x1a0c2ae890d18c7 0x319e078875c98cb 0x14f44c9851508ea))) (q (q (w 0x31ae0858c698a06 0x52a636c8bd0d3e 0x31b4637c503185e 0x1524352879f0e1e) (w 0x31c6316824698db 0x109c37883b10e51 0x250c0a883eb00ba 0x31a428a869701b6)) (q (w 0x140c47788631276 0x31bc08a810d0216 0x1d343878c0f102e 0xbc417986a50f3e) (w 0x1745ff4c738a92 0x4543ad84950dd6 0x1de46378c1118ba 0x1e543ce870f131e)))) (q (q (q (w 0x15642ad86a50f3e 0x269c6078943102e 0x31b463988d5079a 0x23bc431893b0a92) (w 0x2b4e02c8ad29823 0x30464a08c111219 0xf643648c5117ed 0x205c46a88350f96)) (q (w 0x7740f481d103ce 0x31944a08c110386 0x2fde341893d10ca 0x1d72608caf51219) (w 0x140c09f81371326 0x243434f8c1118cb 0x93c00f827898db 0x1a6c02e893902a2))) (q (q (w 0x42c0868c110de2 0x9c456988ef10c6 0x1c84431893b0e52 0xec46314c738e1e) (w 0x22f463983e3084e 0xbc40f4890d18da 0x1a943cf874d05e6 0x1de42cf85610a92)) (q (w 0x15240f486a50f3a 0x2e242b7894298db 0x1e743bc8c650b3e 0x300441a85490d4a) (w 0x1502600c8d5117a 0x1d7449c847d0d36 0x205c13c8bfd049e 0x1740a88bff003e)))))) (q (q (q (q (q (w 0x23bc43186f30036 0x20d4086810b15a6 0x11a42eb401b8222 0x304434d8939049e) (w 0x140c085801b0eaa 0x12ec2b08ad3121a 0x1de42cf85a504e2 0x1e743878721148e)) (q (w 0x1524352879f0f2a 0x6e636890d1802 0x3400b80130eb9 0x6c0ee8c62803f) (w 0x6e3418bf7121a 0x1dca138c6430dc5 0x1040a544bb820a 0x1c7c3cd86a48eab))) (q (q (w 0xf3443b8b2695a7 0x1a5c32185e6964f 0x9f406d80e697ef 0xf8436840e782a2) (w 0x30061118c6097ff 0x290e2158a430d49 0x14e2608c13d06c9 0x39a630c10b0ac2)) (q (w 0x9bc0a3870f0e42 0x306e46d8c1a81cf 0x2a02631c1110691 0x18b44ea4c658c92) (w 0xab2639c3d718db 0x13b40604c75879e 0x31ac6374c77814e 0x31be387890d18d7)))) (q (q (q (w 0x7a434b86a50f3e 0x5c2234c798a92 0x1a0c63c88d498f7 0x9dc15a823298f3) (w 0x39c1b2805d049a 0x20d434f831d027a 0xfac1f783ed117a 0xf841cc8c791286)) (q (w 0x1e7c3a687210852 0x7a452186a5075a 0x6c2a4832911aa 0x6e34188631276) (w 0xf34362866b18dd 0x1a943cf86811282 0x2dac3ae40e78a92 0x2ff418c84ff183e))) (q (q (w 0x205c119c8350f96 0x70c0ee81d103ce 0x6e341801b01ce 0x1142d184db0921) (w 0x32422287770ac2 0x1c244c985150a6e 0x140c6358c690a26 0x17ac2a4890d10ca)) (q (w 0x17c449c84730d36 0x19a2073c01b0be6 0x235215ac43b18a2 0x7440f388170466) (w 0x39c0e181dd03d2 0x2a1a00dc01b0be6 0xbcc39440e78c96 0x9942f0423385e2))))) (q (q (q (q (w 0xc3c5d243998c8e 0x2dae34c8401188a 0x5c00680130f19 0x19f428a4c1f9246) (w 0xd9c1ff8436988b 0x31a6341891c98a3 0x19e42ef401b8036 0x17ec23986430a82)) (q (w 0x10a438e827a98d7 0x2d3c33986e28e3b 0x190c5fb8c6b0bbe 0x14ea5a7c4730d36) (w 0x2e3a5fbc69f1646 0x264c19080f1157e 0x1a5c09d8c28971f 0x1e9423a85370a72))) (q (q (w 0x15845fb8395171e 0x2fde281899310e6 0x1a7c23a813f0a79 0x31ae07885149853) (w 0x140c4c98c290f4a 0x31e6343893e98df 0x39c4d34c7d8036 0x21cc6398a3715b2)) (q (w 0x39e34f8959129e 0x31d263fcc571401 0x18ac3604c75950e 0x2a042c3858d11ea) (w 0x1abc6398c750c96 0x25644a788730d2e 0x2452073c0e7072a 0x69263ac8c518de)))) (q (q (q (w 0x1d0404c8c818e26 0x85c08886e70186 0x23741f581471072 0x4d460b8538842f) (w 0x85c2fd8b609907 0x1f4427f80690922 0x85e46e82ef05ee 0x1d1c5b0c973068d)) (q (w 0x85c643c429190b 0x11d464188390222 0xe541f58b8f0f4a 0x264c60689d3118a) (w 0x24542818bf718de 0x237463e80e712b6 0x21cc137859d028e 0x2e92073c01b124a))) (q (q (w 0x1e0413d421787f6 0xc0c1fd8b8c8f03 0x40c61d4b8d861e 0x17ec5a74bf78796) (w 0x31be3438958969f 0x253c2b0821718e6 0x25f429b421790e6 0x2fcc2eb863908c6)) (q (w 0x256c34b821698fb 0x7ec21d4217924a 0x2452644c3191907 0x7ec15a4c27984e) (w 0x20e215ac31909fe 0x85c2b78c8b984e 0x6c492893f0ac2 0x8c478421781ce))))))) (q (q (q (q (q (q (w 0x23d422984f10916 0x161c2c68533164a 0xd9c5b58b89168e 0x175a592c873063a) (w 0x93c2f78bf30982 0x323e3a18c62991b 0x1a5c647878718f9 0x2d3c4a3824f0bde)) (q (w 0x2c225a7cc8b04de 0x1e1a63ec5fb0c86 0x18ac6374c8b991e 0x322c5f986390cca) (w 0x31f44a385ef049e 0x13c402f87d10632 0x190c5c68c7c9917 0x1c144b98c6298fb))) (q (q (w 0x113c28b4c63849e 0x36c48a8503191f 0x31f44a38c630292 0x20e447a81111916) (w 0x2d3c2c385910b1a 0x256c34b8b25118a 0x24fc4a7887304de 0x1646073801b124a)) (q (w 0x1e923b1c5030ec5 0x18b407886b10146 0x253c36485150d8a 0x25641e689d3181a) (w 0x24fc28189930d0e 0x1f4427f831900ae 0x18e436640a380be 0x24940518914964b)))) (q (q (q (w 0x2452051c01b01ce 0x39e2f789470ec6 0x2d3e0a789750dcd 0x2d3a631c65b0d85) (w 0x30fc2344b4f8222 0x68c118803d018e 0x9e42eb8149034a 0x1c7c3c2870d0e26)) (q (w 0x2cd439f87410c76 0x4444a3824f0dce 0x245441c876307ea 0x249447e8871184e) (w 0x24fc63a80a301ce 0x164410b801b124a 0x39e23984908147 0x13c447a47638bf6))) (q (q (w 0x1cf44bd4c2789ca 0x305a63ec6e7187f 0x20e2645c50313a6 0x251c1278c8b18fa) (w 0x17c3e884ff0ec6 0x1d8e492891500ae 0x1ec43878c2f0291 0x42c09a883912f6)) (q (w 0x264c34d84730a7a 0xf439b41358a06 0x8c411680dd02da 0x175c0a481a3034a) (w 0x1e14386871304f2 0x1cfc3a0863d0e3e 0xfd408886e7166a 0x303460b88191072))))) (q (q (q (q (w 0x251c2f7824f13a6 0x24542818763026a 0x85c2c880a318ea 0x24fc47e894d10e2) (w 0x30ca051c01b124a 0x1f445fe831909fe 0x79c40c88dd1072 0x70c0ee81e903a2)) (q (w 0x6e00d89250146 0x91a051c6b30d85 0x4d61b68ab3157a 0x1b0a10bc6470bcd) (w 0x8b61568a870c5a 0x8c631c82ef0ccd 0x2b0c5b68b190269 0x16460098c00826b))) (q (q (w 0xd2a31ec7430f0d 0x307239bc14f12ea 0x167a3b1c957002e 0x1e042eb4975939a) (w 0x5223c0c5ef049e 0x53a4e6c7410e1a 0x167a385c27b0e16 0xc0c1564abd8aba)) (q (w 0x88c19b430f861e 0x31cc1fd4b6d844e 0x30761878436982f 0x30ce08181050031) (w 0x31d6236847518f5 0x31ee19e8bb1032d 0x111a645c3050181 0x140c4c94c9181e2)))) (q (q (q (w 0x30ce0788c329927 0x9a25b0c3eb16c1 0x9a62f285df05ca 0x325603484ff0921) (w 0x122264bc61f0b69 0x122264cc491004e 0xfac6434c9b88c2 0x327630886aa990f)) (q (w 0x145a64fc24f0685 0x2f9c19c4ca181e2 0x114c279848a97cf 0x1844353445380e6) (w 0x6c652c6911947 0x32a62858448994f 0x2a82655c37f0d51 0x2340cf4cad8c92))) (q (q (w 0x32c6315898c995f 0x32ce18280a50181 0x32d632584150db5 0xce25a0c40f1681) (w 0x1a9a65bc103156e 0x1a1c48e4cb98d1a 0x32ee6538927194e 0x19bc36283310a29)) (q (w 0x32f635386ad0cd6 0x32ec653801b1212 0x307200dc01b0c22 0x31c419b4c1d879e) (w 0x19ac33886c317ce 0x4441f483469977 0x12fe25f85a2997f 0x174a61ccc3905f1)))))) (q (q (q (q (q (w 0x12fc660c4bd0972 0x30c01080c0897f 0x330e17a842a8043 0x272662c25706b9) (w 0x3440c2409d8bfa 0x33263bc879c998f 0x1e42665c455048d 0x134423f4ccd8b06)) (q (w 0x1064152841c999f 0x1076266847e8833 0x334603b80f902d1 0x1b02669c69915b1) (w 0x1a642164cd58c4a 0xc3c5ef442d8802 0x2cfe59f83c11732 0x2e325b3c69d16cd))) (q (q (w 0x5925c6c6950c86 0x167a66bc361008e 0x196c4ea4cd994be 0x2b643258b99086e) (w 0x3376131835a99b7 0x112266fc07102d1 0x182c3554ce180da 0x3396093816699c7)) (q (w 0x339e5d483fb0871 0x16fe01885bf048d 0x33a60b1804502d1 0x171a665c4571995) (w 0x2afc1234ceb96b6 0x1462677c33b19db 0x9042e24cf18a0a 0x16cc2e24cf38c52)))) (q (q (q (w 0x33de2d985c299eb 0x33e605282d90175 0x14f25b9c2e916e5 0x332c28d4cfb8a06) (w 0x336e60b8cda99fb 0x167a67fc3d3134d 0x26746714d01936a 0x26fc2eb4d038c4a)) (q (w 0x34162818512937f 0x16fa683c68d1445 0xa405d45bf957e 0x342e22a85129a13) (w 0x28aa686ccfd0675 0xb641354d0f87ee 0x343e6878ab29a23 0x2a12689c4fb0cd1))) (q (q (w 0x6c40cc4a8587aa 0x13ec2d741b18356 0x345e11083449a2b 0x27ba68cc1190a55) (w 0x25cc3ca4d1b86f6 0x347e2d9867e9a3b 0x238a690c4570a25 0xc846004d238a2a)) (q (w 0x20aa692c33f0672 0x52a693c80d02ea 0x7a40a54d2981c6 0x7440ee8d269a57) (w 0x34b606584409a4f 0x34be2a98d210a2a 0x34c62b483eb0ded 0x1b7a697cd2f11c5))))) (q (q (q (q (w 0xbac0e04d338c96 0x3ec6964d358dbe 0x34de07c84409a5b 0x40469cc4570a35) (w 0x34f634288989a77 0x23ba69fc45511dd 0x1b043128d418d06 0x35162a889b09a87)) (q (w 0x23f26a3c5010b59 0x1a541384d498d02 0xcf412188ee84e3 0x352e34288990d06) (w 0x23e44298d330459 0x11bc2ef4d4d8d5e 0x35463578d429a9f 0xfac48286811202))) (q (q (w 0xc7c19081829aa7 0x355e1d689a69aab 0x356634a86430db1 0x356e35785f111e6) (w 0x35761cf83d90305 0x110c54585690ded 0x24126b0c5431abf 0x354c6b08d519aa2)) (q (w 0x24026a9c8b31196 0x354e6a98d638d02 0x3502615cc2b0edd 0x140c6b2c51708aa) (w 0x354c47388e31a5a 0x2444bf4d5391d6 0x8140fc817e9acf 0x110c615852e9ad3)))) (q (q (q (w 0x35266a489009857 0x35a406588e511c5 0x13a400b4d6990a6 0x58c04083909ad7) (w 0x11045ed80d102c2 0x34b428d885308ae 0x34bc6a98d690d46 0x160436f439191c6)) (q (w 0x11026b4c6491aa7 0x13a46b6c017001a 0xe7c1e581829adf 0x35ce33e8b549ae3) (w 0x35c46bac3391a4a 0x23ba6bbc37d1a5a 0x7dc0b14d798476 0xce44b7839f0302))) (q (q (w 0xdf46bb80d101aa 0x16cc134496f9a5a 0x23bc6bbc69b08e6 0x17ac2f885f311e6) (w 0x115428b4d7b9106 0x35fe16182449afb 0x5926c0c3d30d91 0x1a6c4e74d838102)) (q (w 0x36162218c12939f 0x35ba6c3c3d30d89 0x32c69b4d6f89ea 0x22644b788e29a6f) (w 0xe4669783910d0a 0x25be11d837b067d 0x238a6c4c2750d49 0x90c22080d71aca))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c47788e3182a 0x110422f85189acb 0x359419e867d0642 0x23bc47183cd182a) (w 0x359634086831202 0x123a6c5c9cf11e5 0x164c36f4d8d88e6 0x326464d4d8f8c92)) (q (w 0x344c27d862b1937 0x364e1e886c29b23 0x11026cac39f0d89 0x34f26cbc0cb0202) (w 0x30344714d659aca 0x10546a64d9981ae 0x1abc47c8853045a 0x18ac6b54d4d8b0a))) (q (q (w 0x14ec33586c10b4e 0x1dba6b5c8f90afe 0x346450fc119143e 0x35ac4738d9b8a8e) (w 0x5e46a6890507d6 0x5e606880d70886 0x6041cf83a90d89 0x36643f388b302f2)) (q (w 0x35944658d630722 0x8ec6a041799a5e 0xeb419c833d072a 0x353646586a3084e) (w 0x172a6a8c3eb1aa1 0x35ec11d862508aa 0x346435288e70bd6 0x1d1c3a489710f2e)))) (q (q (q (w 0x23bc4718d511a9a 0x5e447585490d06 0x110c6cc880d03b6 0x232c45983910fce) (w 0x3540658d631aca 0x140c69040d59a7a 0x352c6ae889882f3 0x8e41ca4d4b8d0a)) (q (w 0x352a6a6c339067a 0x20346cb8d430cee 0x30546a64d4b8882 0x60c1d3839f1a7a) (w 0x238c3518d2f030e 0xe446b280d50882 0x358c06a88e31a96 0x36540c140d59a5e))) (q (q (w 0x60c6cb88e48723 0x348433a86c5073e 0x34e26a5c44110a6 0x182c3534d4d81f6) (w 0x28361c68a0c9aa3 0x238a6aec6af1969 0x16ba6a5cd2f1a96 0x26040a54d6589d6)) (q (w 0x14f26b5cd191303 0x26042954d9988da 0x367e50b88e29b3b 0x32e26d0c3850671) (w 0x35c6914da38c22 0x26042974d238196 0x36961bf83389303 0x14bc3b787431315))))) (q (q (q (q (w 0x36a62ff8aa29b4f 0x15146b54dab91e6 0x35ae08c844303ba 0x23ba691cd231a95) (w 0x115c01982430d0e 0x214c28a80d70892 0x464387814f00ae 0x1dbc388818d010a)) (q (w 0x239c22185451a32 0x1a2444c8c15142e 0x774480855d02d6 0x3692042c80d11d6) (w 0xeb41dd88cb1aaa 0x1a2444c8c15010a 0x2262042c80d1202 0xe7c6d0818d8d12))) (q (q (w 0x145433e80d70306 0x240404287e71a5a 0x1c461c2818c810b 0x185c4798d851105) (w 0x365c69c4d2d8bd6 0x23f469180850882 0x34e64598d2f01aa 0x365c69c80d70a29)) (q (w 0x23f469788b3010a 0x109a042cd2301aa 0xbdc2144d39990a 0x21604288e29a97) (w 0x1b726aac8f91add 0x1ab21d4c3a90746 0x4746d34d6f8716 0x15f441588e707d2)))) (q (q (q (w 0x365e2b084430b0a 0xe7c1ef82050b55 0x1aa43388da1157e 0x108434488991a6e) (w 0x348c48080850e22 0x1ab269bc0d511fa 0x1eac3c189b91a5a 0x348c480871113b6)) (q (w 0x158445980d511fa 0x29444824d2d9a6e 0x348c48087111a5a 0x2792388c0d511fa) (w 0x1c444658d2d8716 0x632388c0d511fa 0x276c69bc8cb06fe 0x6323d6c7850f5a))) (q (q (w 0x1eb46c288830706 0x36ac30886ad0ac2 0x14ba0c6cd550b4e 0x34bc0c647ad8232) (w 0x22cc04280d511fa 0x1eb20c6cd231202 0xfd461147ad8886 0x1a9c34888e69b4b)) (q (w 0xdfc4f24da78f5a 0x1ebc4ed88cb1b57 0x1a2444c8da70eda 0x169a3d7c5eb0ac2) (w 0x24040c687af1aaa 0x1c443f38d2f1a46 0x35447e88b3010a 0x63665c8904810b)))))) (q (q (q (q (q (w 0x184406a88fd010a 0x16ba042c0d511fa 0x14c29d40d583fa 0x2bdc0c247118a6e) (w 0x182c2ff8a2d0b6a 0x1a443888551001e 0x21447c88e30a06 0x68c38987408b6b)) (q (w 0x17fe0888cbf07d2 0x4a2dac5b51765 0x18942e247af8992 0x34be028853c9a47) (w 0x82461583e91195 0x16aa615c11d0386 0xcbc2e24d5583e6 0x36b627a80129b4f))) (q (q (w 0x16ac2d885510992 0x1544615817e9b5f 0x26c4415816b0ac2 0x23ac00788f91b5e) (w 0x6a42d34c2b91ce 0x23ac61584fb0b62 0x6a645980850b6a 0x15146af83eb1a6d)) (q (w 0xfac1278a829857 0xe3446588831a6f 0x15a461587e70716 0x240430886ad031a) (w 0x15141278acc831b 0xe2c1c487e71106 0x15146af4acd8886 0x36be22a85c29abf)))) (q (q (q (w 0x36142f789c711dd 0x29c439f88e30f0a 0x1f9c1c68883049e 0x2b3446583eb1abe) (w 0x1a9c336868d120a 0x151468c4acd8d5a 0x18445664d5f8886 0x22cc2da88e7031a)) (q (w 0x6360d48da911e6 0x35820d4c7430689 0x115458245b587d6 0x36c62c780129ac3) (w 0x60a6d9c50313a5 0x14526dac6b30aaa 0x238c2818db781ee 0x15446d8817e9b73))) (q (q (w 0x3c23a8db30a72 0x36ee1fc84349b63 0x140c0978db71b61 0x36f627284929b63) (w 0x36c647c8db111c5 0x2126dfc6750d89 0x196c21d4db19b62 0x3c2a883908cb7)) (q (w 0x154c28a43918d5e 0x24141c883a89b83 0x232c5aa85b50cde 0xcf4361837d0b82) (w 0x60c1d3839f0672 0x1a04480800f1b6a 0x3f46e0868311de 0x28821d3c6851132))))) (q (q (q (q (w 0x22641d38db70cea 0x238c34086851202 0x23f40428db111ce 0x1a921d3c8b3031a) (w 0xf344b743a98f2a 0x1a04341890111de 0x29a402a8c9492df 0x36c6037837b0c2a)) (q (w 0x17ac23a89c511dd 0x357c35288e70d06 0x1dd43bb89710f2e 0x15424847778a92) (w 0x168c26d861514d2 0x36c43e181e70eee 0x1dde2a4837b00de 0x25c43ca8d891595))) (q (q (w 0x110c08c8d5f12d6 0x341447347978a92 0x30d421d47978f2e 0x5cc18080690176) (w 0x35c440687c3013e 0x349c0ee81e71056 0x23e442981c303a2 0x350422a8797001e)) (q (w 0x3092180c7771106 0xc0469e47778b1e 0x36d450a43018fce 0x22646b18c0f001e) (w 0x36c4b7496b8d0a 0x20346ad8d6b1106 0x240444c8cff0d4a 0x1a0434289050f2a)))) (q (q (q (w 0x239c6af856912e2 0xc042b0854912d6 0x3522180c8e30fce 0x11d42a0496b831a) (w 0x61409d86750cd6 0x25be2aa800f0d66 0x1d3421383ad11fd 0x163c4ed80130f62)) (q (w 0x24141f5896f0ac2 0x1acc3578555030a 0x232c0f4800f11f2 0x350c3f388fd0602) (w 0x23f445983a712d6 0x29e24b7c085031a 0xe44511823b0cda 0x28bc1f085eb1106))) (q (q (w 0xd1c0a786a504ea 0xd2447788e31132 0x24143a1870f0f2a 0x1dbc4b886830d0a) (w 0x239c08c8d5f0b6a 0x232c0f4896b12de 0xe9c3f385490602 0x22cc0c688fd010a)) (q (w 0xe7c6a281828603 0x366a1c8cdb50d8a 0x3c1c8439f8886 0xc0447580850723) (w 0x16d60ff85aa874f 0x16c42d584b10f5d 0x145428d86750d82 0x81447180f71b82))))))) (q (q (q (q (q (q (w 0x23ac1d3808511f2 0x28bc48247af8602 0xe7c34283eb1132 0x25ae4fd8d40873f) (w 0x1f9c1cf88cb07a6 0x63447e83a70f5e 0x12b423d439f9166 0x15fc09d85ad0a82)) (q (w 0x19d43598555030a 0x1b24362800f0cd6 0x61647c820907a6 0x5fe2a8857f02fd) (w 0x36d42da8d9502f9 0x6160c2800f02fe 0xe9e33586750e21 0xe9c2d5818f0d89))) (q (q (w 0x23ac1cf88e70722 0x17fa0c7c0850602 0x15fc4158391839e 0x614465818f0ac2) (w 0x22cc042816b0fce 0xe7c473830111d6 0x3c6dc817e82d7 0x239c0b5812f13b2)) (q (w 0xc044758085073e 0x257c4f18902810b 0x5fe2bf8c2482d7 0x2160c680851a91) (w 0xfa40c2c1cf084d 0x63e18a8668831b 0x122428380490891 0x11546858a79004a)))) (q (q (q (w 0x238c42984fb11da 0xe7e2818d0a8603 0x3f423dc4550a35 0x19e468588e28bff) (w 0xc066a086070602 0x273a3d7c5070a29 0x1acc187496f8a06 0x27660098d6c938b)) (q (w 0x2762051c6250145 0xe040b449d991f2 0x35f24f1c08101fa 0x15ec4ec4c358a0e) (w 0xfac2124d278aea 0x15dc35a85569a83 0x111a6a2c5051a87 0x11bc2444d498e22))) (q (q (w 0x47453b8bbc9ab7 0x2ef633a86c094ef 0x12ac2568d638a26 0x35ae0fc859a8957) (w 0x166c501815b1b3d 0x83c0fc88cb1b2e 0x126c24b85a70b62 0x35c630986a69adb)) (q (w 0x287c3d64d898d22 0x280c6c4838e943f 0x24141f58a1f11ce 0x1f9c19484211b2e) (w 0x1584459830111fa 0x308c02f89cc9b13 0x44450183891106 0x273450f88e6939b))))) (q (q (q (q (w 0x10c44d349cd8ac2 0x27341fa890514a2 0x1f0c415880d01c6 0x232c10881ff0412) (w 0x169c2d881c31b12 0xc0447e8d6d0fce 0x1a2448047c39166 0x361447947c38f86)) (q (w 0x19bc3538da90bd6 0x277422788830a26 0x1eb43b5878511c6 0x239a3b5cd6d0fce) (w 0x169c2b0876b194a 0x23f445987c31132 0xfac1a343018602 0x3562c280d48ed7))) (q (q (w 0x1eb64828a771055 0x158422185770af2 0x160c2c087ac8f87 0x158422187c313b2) (w 0xc042d38d2711ce 0x3ac22043019166 0xc0627d83008f5b 0x1eb23e1c50b139d)) (q (w 0x20447847ad81f6 0x19bc3388d7d101b 0x2bfc1c280fd02ca 0x357c29787e70216) (w 0x276c47187ab0ed2 0x226465c89050ad2 0xc0447584430d12 0x22cc65288e70c22)))) (q (q (q (w 0x2b3434788f2939b 0xc0447588b30d4e 0x240465288e70c22 0x1ab24e6c9cd143f) (w 0xc0447588b31856 0x241465288e70c22 0x1f9a50fca1f1b46 0x27344658a1f1ade)) (q (w 0x23406249cd8c22 0xf644fd4a1f89f2 0x2b36272866694ef 0x2bfe33484cb0cc1) (w 0x25ae4e6896b11f9 0x24044b583cd1a79 0x1a0446589cd11fa 0x30e24b5c9cd11fa))) (q (q (w 0x238a427c8f7109e 0x35e419e48f79926 0x1a941d686831af6 0x22cc3a38795031a) (w 0x23ac4e688fd0a92 0x25cc65f4c238602 0xc845fd882b1846 0x21460a88f70882)) (q (w 0x238c281896b1166 0x15841d385568883 0x136c27285a313b2 0x18540378a290922) (w 0xc04475808508ea 0x15843cb40858a06 0x238c4598455184a 0x25ac0f489cd11fa)))))) (q (q (q (q (q (w 0x220a1d3c30111d6 0x23bc41583a7010a 0x1e743bc8683197e 0x273447e85491166) (w 0xc04475896b03d2 0x2164b9844111c6 0x362a1d3c5eb1349 0x4ec1d388830be2)) (q (w 0x2404477882b0c4a 0x1a943408683197e 0x15244598973010a 0x23ac4e688fd12d6) (w 0x110447185030602 0x23cc22a8cf6810b 0x18941d388830be2 0x1a0c2f5890111de))) (q (q (w 0x2143ca86a50d02 0x23ac4e688fd0a92 0x2962042c8e30602 0x9d4543888305fe) (w 0x53c3528b5100ae 0x1e54357824d0c0e 0x2b2c48088ef0e1e 0x1a0c3b78971120a)) (q (w 0x357c08c8d310d02 0x214c221808511ce 0x23f42a488b311f2 0x23ac4b581e9139a) (w 0x273447e8d3d0602 0xc0622a8488810b 0x109a1d3c64d0cc1 0x1324245444183c6)))) (q (q (q (w 0x1dbe097853900da 0x238a3cbc56b0b3d 0x23f2415c8ef0bfe 0x23de4e688b38d0a) (w 0x2143f386831055 0x23dc44c89cd11fa 0x20ae07e8a16810b 0x34f247bc5090a75)) (q (w 0x19e42e1496b86d6 0x171c6bf85c2939b 0x124a52cc67913b3 0x22cc44c4bfb89f6) (w 0x214459c36b06f2 0x308e0758c34982b 0x30ae096806d02cd 0x238c44c80fd0a35))) (q (q (w 0x27d447e4c398d0a 0x30e60428c151872 0x30e265fc12d19ad 0x281c0424c398c0e) (w 0x23bc34188fd19af 0x22ce04288b31872 0x17cc479825f1105 0x124a61cc0850bda)) (q (w 0x97c1b04cf78102 0x357e07e833a9a4f 0x2e1c6b6c66f1351 0x23ec0b18b83041e) (w 0x3f46af8abf0062 0xc7445988f910a6 0x34f44718d79810a 0x5924b5c08512d6))))) (q (q (q (q (w 0x30a424287ad182a 0x1a7c09885030a7a 0x23ac2a188e711c6 0x1eb6459808512d6) (w 0x335a4b5c49b0b31 0x1eb460ac8fd06f2 0x1a1c69f47ad810a 0xdac6bc4cd79166)) (q (w 0x239a6bccd3d010a 0x24145c38a8b0d3e 0xdac07e8abf1706 0x23ac3428899063a) (w 0x1a943ca89711af2 0x21447c88530886 0x30da3d6c4210f5a 0x232c69e889981fa))) (q (q (w 0x21466b89010f5a 0x1a4c1bc86a88f5b 0x2143d68c149197 0x19ec51885e48f5b) (w 0x17cc1b088f31106 0x115c4778c390bda 0x214c35588fd08aa 0x1eb42f588b3010a)) (q (w 0x23cc2f68d3e91cf 0x239c349869d11fa 0x239e3d688b3010a 0x23f444185f31a7d) (w 0x1eb4473837906ea 0x23ea3d6c8b3010a 0x21442987ad08ae 0x3a419d47ad9166)))) (q (q (q (w 0x2040b348538476 0x203640681649107 0x31923d6c7ad11c5 0x104c1b248b38b02) (w 0xda419c48e78d32 0xda411d8a8891d7 0x23e6039848a91e7 0x122464c84b108c1)) (q (w 0x125c2748cac982b 0x3400b885489d3 0x2fd261cc9130026 0x2a9455b8bf5881a) (w 0x31961888305055a 0x32b607480f910a9 0x14e429d847d1951 0x2340cc447d8d36))) (q (q (w 0x8ec18f83369953 0x191c17f866099af 0xa5269ec6c9078e 0xd7269fc25b05fe) (w 0x12423f4d798d3a 0x35ee2448493099e 0x179a6bfc69d1525 0x9126c2c6430d2a)) (q (w 0x170c15f8d898062 0x19cc6cac5c51b17 0x365e31289fb0d82 0xa4a6cdc3d91015) (w 0xcd46cfc29705b2 0xb5c1294db1950e 0x2872129c5d30bae 0x139c5c54db58b66)))))))) (q (q (q (q (q (q (q (w 0x7ac0eb87b69717 0x29ee0f48a7a9b73 0x3400980170f45 0xe8c0c14dc18fee) (w 0xe8e2718dac8307 0xd1a669ca3719a5 0x370e4b98dad8232 0x1b04163839b0559)) (q (w 0x150c2cf4dc58d8a 0x34a60e28d289b8f 0x372601680230519 0x2ae02581af0155) (w 0x36d231ac6350b91 0x15a42944db58bf2 0x373611d88629b97 0x373e3a3898f160d))) (q (q (w 0x29f62b9854714f9 0x2dc26e8c36d140d 0x4b4091874501f2 0x3c442b4dd3863a) (w 0x375e07e88569bab 0x33126ecc2b90519 0x1a044384ddb87fa 0x377e0828bcc9bbb)) (q (w 0x218a502c13f1409 0x21c43038de18d06 0x215a6f2cdd11bc7 0x48c3a24b2b9656) (w 0xc744064de7825a 0x37a66eb88f306d2 0x37a46f380f91799 0x215a5e6c369063a)))) (q (q (q (w 0x3e43a24de79bbe 0x379c3a24de981d2 0xd8412e8dd51bcf 0xa4a6eac369063a) (w 0x21e26f5c2390046 0x343c51b884b14fa 0xa5440f8335046a 0x11409c885b0526)) (q (w 0xd546f58745027e 0x3744438886b043a 0x2f343ed83691bca 0x379a687c0c90216) (w 0x324687835d00a2 0x343e1b4831d1baa 0x207c53e83151095 0x1d140228139052a))) (q (q (w 0x42c06483591bd6 0x1a6443c83691bca 0x1f6c687869f10b6 0xd666e88871179a) (w 0x21d25e6c23b1bc1 0x21ac10e8a870d02 0xc7419b8dd110e2 0xb6c1474d0f86d2)) (q (w 0x343c12b835b1bab 0xd661ac83691bca 0xd6253ec11314f9 0xd666e88871179a) (w 0x21c41ac88f31bc1 0x3440a143599ba2 0x374c6f048f384ba 0x2cb61328b2c979b))))) (q (q (q (q (w 0x1e2a687c0f10e89 0xe7c431474f8e9e 0x3744438868310ae 0x215c6b088628f17) (w 0x271c42b4dd38d06 0x37946f3c68110ea 0x219c2f988630b66 0x21c41ac883f0be2)) (q (w 0x8340614ded9ba2 0x375c0b24def8a02 0x1e7c390827900ae 0x8846e888710d4a) (w 0xd6441f8ded043e 0x18944314dd786d6 0xdac5e68dd69be3 0x19a25e6cdd110e2))) (q (q (w 0x2fe41778de509fe 0x2f343ed805f0f72 0x1a943cf872104f2 0x20fc6f6821f0442) (w 0x2f366e8887106b2 0x21d26ebc5690d99 0x379634086831be2 0x2f366e88871179a)) (q (w 0x3f46f6cabf1a19 0x151c3ed885706d6 0x21c418e878b10b6 0xd665e683591ba2) (w 0x17cc4338d7710c5 0x1e2e2f5883f0be2 0xf8434b857d1445 0x8845388d1710f2)))) (q (q (q (w 0x35de4158856979b 0x207a6f8c67d0675 0x267e085811d133e 0x37ce10e86151655) (w 0x58a595c21d1655 0x207c03581f91bd2 0x211c085811d133e 0x16e46e6499f86b2)) (q (w 0x19f422686231abe 0x3f428a851b1312 0xd2439d877f10ae 0xd64423821f0442) (w 0x35dc42d8b2b133e 0x2a1c6f48d24889b 0x20469f88cd0926 0x8742f6886709f6))) (q (q (w 0x37cc4f2887110d6 0x2046d845b9889a 0x18942e28b5b16b2 0x218c11d886b043a) (w 0x16e66f985b90c47 0x170c3238a871a49 0x2334312865f1bd2 0x219c43184fb0b66)) (q (w 0x16e441f85f10be6 0x21ac10e8df3089a 0x2912226c9e510e2 0x21e440f85b98b0a) (w 0x1c6c4b98a7115ae 0x14042d8473b8442 0x1ee44cfc20d0eff 0x1cee39d8bf905ee)))))) (q (q (q (q (q (w 0x90432380a30559 0x18942e2865f065e 0x219c43184fb0b66 0x1cec2f585f10be6) (w 0xdf4438883f1096 0x216c22683850702 0x211c435821d1aee 0x46442d444d86b2)) (q (w 0x1cee1108bcd0692 0x219c3a2806f1745 0x17cc2f680f1107e 0x140c64988630a2a) (w 0x15842944a45873e 0x46427d85a71657 0x291442d8b5b8a8e 0x1f6c39d87410eda))) (q (q (w 0x215c1ac8847089a 0x216c1cf8de0948b 0x215c52286a50a8e 0x1f6c39d89730f2a) (w 0x11361ac8847089a 0x285433a8d0b1bc1 0x113642b844d1096 0x21c439dccbd10ad)) (q (w 0x18444384a45889a 0xd22226ca45089a 0x9045624a458232 0x1cee308873a979b) (w 0x378a6d8c1f70871 0x320c3dc4dcd8e76 0x9e45fc805f05de 0x884352879f0e42)))) (q (q (q (w 0x19d45164c83843e 0x189443386c30d36 0x329c641878b0be2 0x212c1e6837b107e) (w 0xd6442383e107d6 0x217c42d87db0a92 0x1e2e39d8871089a 0x324c6be8c251a1d)) (q (w 0x215c43185610a06 0x1d0c3d886830da2 0xd64423878b1a2e 0x1e2e39d887110b6) (w 0x8843c58a9b103d 0x113442f8359108e 0x374c19886c48f17 0x216c3c588790d5e))) (q (q (w 0x29e23c5c73b10e2 0x14641978a9b8cf2 0x7740a580db0d8a 0x218c22a8a2f1002) (w 0x217c2a4868310ae 0x1d043868dcd089a 0x1f6c3c581190692 0xd64423873b10e2)) (q (w 0x21e2400c6af0442 0x1d043b688011b96 0x15243c581190692 0x113442f82210fb6) (w 0xd64423873b10e2 0x218c2d98de68f17 0x17c42f988671003 0x3782641c6a50bd6))))) (q (q (q (q (w 0x216c42b8b5d08aa 0x25cc3ca8c830a86 0x2b62653c44d10be 0x182687c6430d2a) (w 0x190417b878f0e02 0x175c232827917f2 0x219c030c5f10baa 0x1e543908a471a1e)) (q (w 0x216c2a18c830f3e 0xfa443c881f1806 0x329c68b8a7107c2 0xe041be883f1096) (w 0x4110878b028e 0x217c14c821f0006 0x211c39d8871089a 0x884030470186b2))) (q (q (w 0xa6410f80030002 0x1e54523879f0e42 0x26f40f587b88003 0x197a001c4db09fe) (w 0x149430a80031bca 0x8842ea85d70c72 0x1e743bc8795148e 0x17ac2f686228007)) (q (w 0x1f6c000883f0006 0x207c601885b0232 0x1c04226885f07d2 0x1d0c1a483e110f2) (w 0x211c39d88710f3e 0x3072000c22106b2 0xf3421b8b51062a 0xe380886b043a)))) (q (q (q (w 0x20fc43189a510ad 0x320c2f585ed1bca 0x216c2a180618d4a 0xfa4000881f1806) (w 0x211c1f080031096 0x21c4226885f06b2 0x643c86af0e76 0x152442d8d770fb5)) (q (w 0x113442f82998a86 0x18468e8d168a4b 0x1cec43885250002 0x2002000c359108e) (w 0x188e35285eb0d06 0xf8468b89730f2a 0x149400088671a1e 0x211c39d887110f2))) (q (q (w 0x4943a2400186b2 0x215c4b78c93025e 0x150c2a4885b0fb6 0x217c39d88710c46) (w 0x8845384525889a 0xc4e284368c47 0xf34380886b043a 0xc1f08d168007)) (q (w 0x1e7c3a186231096 0x41ac88470a4a 0x1e5414c8060843b 0xf8468b806192e6) (w 0x217c1ac88470006 0x219c39d8871089a 0x1843114003843a 0x87443380031096))))))) (q (q (q (q (q (q (w 0x217c1ac88470002 0x639d8871089a 0x280a001c5b318b5 0x182c5d94061870a) (w 0x29e41998d7c843b 0x278214cc5ef10c6 0x175c624846300ae 0x19bc34788670532)) (q (w 0x20fc42b86a70cda 0x1cfc3c2871f0706 0xe143ed81190692 0x211c4f28ca510b6) (w 0xa66308822106b2 0x357a226c2211489 0x2a62292c6ab0ce2 0x32e443c86238ad2))) (q (q (w 0x216c1ac88470442 0xa6442f8611194a 0xa646d5884a8533 0x85e12d82168533) (w 0x36ea1acc507171d 0xfec59b470183ee 0x1c7e6738ba9156a 0x443a82991bb9)) (q (w 0x434488428003 0x1cee0e887968533 0x17923a2c6491599 0x1aaa3c5c26108ee) (w 0x1f6a3c7c69306ee 0x29c4226884b1ade 0x36c195873112e6 0x14544238879075a)))) (q (q (q (w 0x19bc349868d0d8a 0x87c11086a70cd6 0x21d442b80011086 0x36c210fc6110532) (w 0x192c5cc4221870e 0x113617e8b148533 0x16c2398cdbf0a29 0xfbc21347978992)) (q (w 0x1f6e254855e8f73 0x20062b481e91b8d 0x2d1240fc69d1659 0x136c4de483f8646) (w 0x212e3428870908f 0x87e0008843043e 0x216a42bc10b0a51 0x1f0a10fc21f194a))) (q (q (w 0x132c32a47c3824a 0x19a242dc6610cd2 0x351a42fc62b09ea 0x87c4254863841a) (w 0x1f9a000c0011086 0x3f4656421f8f5a 0x1f9e1b48bce8f5b 0x2d0204ec6950139)) (q (w 0x1a7c50248438d3a 0x219e2fe8d3e9097 0x214a435c2071951 0xe1429248538702) (w 0x85e2fe82168a4b 0xd62438c6af177d 0x12842744359802a 0x13a60038bba8943))))) (q (q (q (q (w 0x4d243ac0fd17b5 0x17f469e413586da 0x178c33685e690f3 0x179e19088528bc7) (w 0x13a2429c5ef17e5 0x18146cb44e980de 0x4d63498134934b 0x27162f885f31271)) (q (w 0x2786447807f0fa1 0x1f2e3e585ed0f99 0x1f36447806f0f49 0x292a502c4b30339) (w 0x2c8434f853d14ca 0x292e11a8c4c948b 0x299600080e11831 0x28822c8c0170b21))) (q (q (w 0x9e2566c103130e 0x19a2128c25100b2 0xd2258ac62d0622 0x12c43644b2d849e) (w 0x2d542df8d5e966f 0x3f4354866f0ce2 0x184465e45bf870a 0xe143564b41919e)) (q (w 0x2e3e34c8c3c968b 0x417c884f0e59 0x213e08c814c8e5b 0x1b2200fc93d003d) (w 0x2e925d4c62d07ae 0x2a0432582c71b8a 0x1b04315801f0aee 0x219449e88b3134e)))) (q (q (q (w 0x43c2944bbb8d5e 0x13ec10485b0977f 0x4bc092877a979f 0x2fce0828c9097b7) (w 0x3e466f4bf98a2a 0x3f46768d5e9807 0x377c33e89929833 0xc5421e4c1d86fa)) (q (w 0x15bc2b58928987b 0x20c42b4883c9893 0x15cc2944c499892 0x1445344c5b823a) (w 0x145c222808102ca 0x2db4641c67d0642 0x32461be80fd0672 0xa16219828502d1))) (q (q (w 0xdf414280810529 0xb945544ca781fa 0x329c4cb894f055a 0x88c11d8615050a) (w 0x9bc1be842101fa 0x32441de83cd0792 0x311419d4285983a 0xdf407e8285132f)) (q (w 0xdf407e8996850b 0xdf46418338932f 0x3f44cb8223183a 0xa141e68bd2983b) (w 0xa164cb8c1d0476 0x265e3db81e10ffd 0x265c0e581d50f69 0x17a430e8b1e932f)))))) (q (q (q (q (q (w 0x5c3dd4b1f8d2a 0x1f3e3e78013001a 0x16b23cbc7970b55 0xdbc1ad4c1d89ea) (w 0xc744754c8387fe 0x32460f28cc291d7 0x10961f58c850849 0x14e262fc05118bd)) (q (w 0x1c5a653c0450092 0xd2a654c69b08e6 0x23e2656c3f5023a 0x15c436648f988ae) (w 0x13dc275800c997b 0x337e0e7814e9987 0x12a62d184a90b3d 0x1ba2372c0010dc9))) (q (q (w 0x437946e98002 0x1bae00086ea8de7 0x1ca2378c0010de1 0x404d47298002) (w 0x1c9e00087268137 0xa6a377c0010ddd 0x463f429b8002 0x28060008a0098ff)) (q (w 0x313a119c0010465 0x40024c4f8002 0x161f781848003 0x28043b282f509c1) (w 0x15bc36841858e4a 0x17b445f42f587de 0x1d443b844e1917a 0xa3a8c7db0e4b)))) (q (q (q (w 0x18043c740038bee 0x1ec43a684268ecb 0xbd61f782f50ee3 0x1b9603186e50df9) (w 0x1bf6346868f1295 0x5c00680130fd1 0x13c432f47db9262 0x1bcc24a49318c56)) (q (w 0x10ac1f18232892b 0x78c55e46f3884e 0x339e2a18a8a957b 0x3702676c6830ff1) (w 0x72c3ec4d178b02 0x1a7c09b853a9a3b 0xa6456c4d3d8a16 0xa54012828e8533))) (q (q (w 0x35be33b86c09a7f 0x2dda6bbc0e31021 0xa941ee4d9786d6 0xda45594db1853a) (w 0x159c2b1875a9b77 0x286412b8a969b7f 0xdac5b84a9786b6 0x28dc3714dcd81f2)) (q (w 0x349e34e8d269ba7 0x115c28d80230915 0x377e1b48dde9bbb 0x35d26f0c5f50bc1) (w 0x5a26bac0fd19d2 0x2b1a6f1c1670192 0x186c6d74ac7849e 0x18143564daf8c3e))))) (q (q (q (q (w 0x244e6d789129bcb 0x244a6d7c1cd029d 0x1a4467149138c0e 0x244e489893c9bcf) (w 0x244a6f4c683129d 0x1a2c4544df38d06 0x37de489837f1beb 0x37ce4f28df3129d)) (q (w 0x37a26fcc70d1a51 0x244e4898df31bee 0x14b26f4c1190df5 0x118c5674df38232) (w 0x2b3e34e85e906ca 0x7a6fbc6c712a5 0x36242e14dfb8d06 0x46c2944dfd8b8a))) (q (q (w 0x37fe09081628237 0x2cc2700c0eb088d 0x3ac0b24b3180a2 0x1a0c49e4e03824a) (w 0xbc06584469c0b 0x7a408c8c868197 0x15a4698852c990f 0x382661687469c0f)) (q (w 0xdac60c4e0b8852 0x18843604c19863a 0x275c2e24e0d8c36 0x186c15582a7127a) (w 0x6a43cf42ab8c3e 0x1a0c15588a88353 0x25c468c42ab8d0a 0xedc6fb49d78f2a)))) (q (q (q (w 0x188630d8621075a 0x253a6fbc31d06b9 0x1ab2707c2ab1972 0x2bc43fb4e118706) (w 0xaac708894e8fef 0x464310842495e3 0x109648988db05de 0x1fda310caf11be9)) (q (w 0x1aac3488923084a 0x17143c782831186 0x2bc44548621127a 0xaac4a78e0f12ae) (w 0x1a9a155c61f0c36 0x13fc32f44258d26 0x18861278a708c3f 0xc6a3c7c79f0e86))) (q (q (w 0x187415082ab0c3e 0xa86489861b054e 0x253a153c1e90851 0xa8430886071c0a) (w 0xaae33883368543 0x36b230fc0551a5d 0x187433047f794d6 0x1b4a150c2a10c36)) (q (w 0x15a408c83eb1562 0x381c2e88a828c37 0xfac30d85450ad2 0x8ac195461d8232) (w 0xa8630882a09153 0x276a461c9750855 0x236e1f581191562 0x37ca489c02d0489)))))))))) (q (q (q (q (q (w 0x1a044a749238ad2 0x18ec36642a18542 0x4cc576456d8ada 0x254a31dc507064a) (w 0x1b3a150c2a11c1a 0xda44b1493d87ca 0x46401c8348929f 0xfb41f2872892a7)) (q (w 0x25d60808ae492af 0x2802535c38115f5 0x2f0c3524a71897a 0x2bb626d848a95cb) (w 0x352a575c32515d5 0xee44ab4af183d6 0x134171826a9787 0x239c2098d2f8382))) (q (q (w 0x239c3ff4df383e6 0x2eea6fac809103a 0x24ac4a089430d32 0x16146f94bbb917a) (w 0x149c26086cc9be7 0x134404f847e9c0b 0x351a268c48d0186 0x104c36f4e078b0a)) (q (w 0x366e1e68d9a9c1b 0x30dc626802d0211 0x38461e68bea9c1f 0x231c41d83671741) (w 0x22f461b89409743 0x1f5c51787fa9c27 0x20ca70ac7e10ffa 0x13ec2444e17974e)))) (q (q (q (w 0x1b43b94e198bf6 0x3d41e58be89c37 0x181c3344e1d86fa 0x385c45d4e1f8c4a) (w 0x293e1b58a4e9c2f 0x1f843fd89b30ff9 0x38761018e1c9c43 0x388e4ae8b89118d)) (q (w 0x17925bcc2a116f1 0x8941564e2584ce 0xd7c1b083f707fa 0xdac4634e278542) (w 0xc745274e298ff6 0x38b610289f09c57 0x22c2717c69906c9 0x28da718c80907a6))) (q (q (w 0x38ce1508401109a 0x38d631286070b95 0x22b24d7c9af11bd 0x38de45788a3135a) (w 0x9aa71cc37d067d 0x22a45d54e3b809a 0x22a631289fb075a 0x38f6113822506b9)) (q (w 0x1a542d986431bc1 0x38fe1b88b469bc3 0x48c720c12d0ee5 0x2dc455f82231706) (w 0x2574714831d1512 0x22b43fd8941118e 0x385c3f74a898542 0x390e33985c29c2f))))) (q (q (q (w 0x391634a86511501 0x912723c5f50b85 0x6242134e498c66 0x16cc72341898316) (w 0x228c45289991c8f 0xfee15083fa9c97 0xfe2156c2a10559 0xa8443743f98542)) (q (w 0x1f1615087c490df 0x2aa2548c2a11521 0xa841e34aa98542 0x2ade1508ab6878f) (w 0xefa55ac2a11569 0xa8456a43bf8542 0x2a861508aa095ab 0x28aa59cc2a11671))) (q (q (w 0xa8451b4a2b8542 0x2e561508b94946f 0x2a1a5ccc2a11731 0xa845d64a878542) (w 0x2e1e1508b86975b 0x2e0a5bac2a116e9 0xa845874b838542 0x28661508a18961f)) (w 0x2d4a006c2a10019 0xa8415e4b538542 0x4e1508012857b 0xbc2a1002d)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,1108016365720871127),(2,11806488200064943775769),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,8412530502476195242009),(15,1026940575633997924),(16,7674638256168252850309),(31,1612345848115683335),(32,154489504727128),(48,136903627546777),(66,1491011),(77,3189150858733424164177580376726053472253952017),(78,1148544913740587177),(81,139103590383803),(85,927826745524093071),(86,113260906021007),(101,7342691439533838475398),(106,1148541613997547665),(115,1044962121573073032),(141,12617996333166656675859),(154,5152348602382944499075917903282326),(181,3210026235790281138205),(183,623979815286658158755778363540),(188,14430150789),(191,123709487833223),(193,981889732597473426),(194,17614096561584327188230061121174118446),(196,11806335077677747380245),(198,11806208974138932191257),(199,1062977069368484009),(212,207262103035942),(216,8227964015537009361036),(267,1108012515215138985),(270,16711983319),(271,548888),(272,7121298999746523029657),(278,76473782516606729610182818),(280,127557308375089),(281,14905446628855839596585),(290,810742502202318980),(291,1026915284316102788),(292,1026919682362613892),(293,1026919682631049348),(296,89464348038143194538647559),(297,886453928013460628651850924038),(298,10847144907794660253702),(308,609136625549358428175966994566),(309,1035923583082487942),(310,1035927981531652230),(312,1148555359436914878),(322,959372835650085017),(332,631425893670486598187381924002),(333,1769972931565568044),(336,235),(339,11806353092076257017881),(341,1112492474403037348),(342,102266259734690),(346,626468390599008423199957573777),(350,1139514071697440930),(360,1720444882952527919),(378,4685909879624235745311),(384,1044961021927227590),(390,1720444883154198590),(391,1053948428160475298),(403,837769598330101906),(417,19647332212727234408218646),(428,959367887847751827),(429,855785096552431766),(433,828761848849604741),(456,3468280650071825137689),(460,9076843046387410460847),(463,15369691349),(465,1053966022494265479),(467,1062977069301235887),(468,226507516346456),(479,869298643609600157),(483,1139514621251829917),(487,8412562077158187901096),(504,1720444882952609823),(508,869299742987010207),(509,1148524020670759074),(515,9408708773486836048025),(524,1144019871287656606),(526,1035950524204638342),(529,215421214167891416913954471967),(530,16712007863),(534,631425893227580087885358186656),(544,11806353092076257116189),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(550,62870599741582824055120008),(553,112713230590085),(560,1026937276964839556),(564,1468220762757849094),(565,1468229558850871302),(573,15369674900),(574,8523395679379461947524),(575,1035945575865442438),(586,262470492037476332790507159556),(588,923326993851793540),(590,932334193106534532),(592,9408974512256620175567),(593,986377388634980484),(594,119860593524899),(596,12986944728738331992096),(597,139102516814029),(602,1067447680156934276),(605,76170185763930494244798588),(607,886471457437845055620573159456),(609,869298644079050780),(616,38552277361872608387087029389998825608),(624,8486529194685113376822),(628,8523422683936004055175),(647,981902380739747986),(658,9187523500931043066009),(668,122060220711062),(671,123709488226454),(690,106390158035981287140098077),(694,1720444883556900943),(712,8634058124478226407589),(714,9371954918370892693659),(720,314466089898014505589134327839),(730,123709957873823),(732,140202833338521),(734,9335174023510947725493),(735,9187528004530670469273),(753,1071984270166769830),(755,1031423831812808851),(767,125908377051289),(781,38387453493357689371549721),(782,38387195238940657437827097),(783,1108003719927357575),(784,11437553339481809412137),(785,4685909891719199383590),(794,8449626711987856973988),(795,1135037413527748780),(797,959367336615452819),(798,2941239),(799,1648378493358686254),(800,1648386740299874350),(810,1144045712428351662),(813,8818611126460476784800),(861,1144052860663316666),(879,140203706269886),(880,7896021713497137275014),(882,19948751844240868136501252),(883,11437553313091718209561),(884,1769950938648330244),(885,1787965337157812228),(886,869298094524981415),(887,1751958533056086060),(888,1823994134176776196),(889,1000352269719158943043713048608),(890,7748447747163028619411),(891,188574767759422),(892,3547445),(893,227052842434582),(894,136905774579814),(896,4746561748935957752424567479197849),(897,1026918033095172228),(900,3449113),(901,2109588490735310590562870363340808),(902,3514649),(903,3547417),(904,1108007568553951367),(905,3514655),(906,3547423),(907,1108009218089869510),(908,3252519),(910,257511175503540295367743766536),(911,77077654945955001257967776),(912,3547433),(913,32039854998555396720312336),(914,12876304794493026664514),(915,1783483730447679532),(916,1819512527466643500),(918,1176501089039917271056484411686916),(919,11252991316006586122306),(920,139102516641940),(921,3416373),(923,217896187293743957622208512008),(924,720660063086346385),(925,106389051208817217095589913),(926,3137847),(929,3547447),(930,140203303493808),(934,3547457),(935,3006791),(936,2515281262251981717995589676318748),(937,3318087),(938,36573843362444225194147860),(939,14942340130748496445506),(940,80273342496875),(941,14610298737421724516418),(942,1026900988382969956),(943,954852191243387012),(944,864771401797632064),(945,1144034165945630846),(946,136904701305001),(947,1860038329056813078),(948,3449175),(949,1396185707835744278),(950,3514711),(951,7933032305682778628231),(952,1724914395572043808),(953,1134987379439861884),(955,118211392823431),(956,3514721),(957,1143994578694602878),(959,15100805265),(960,31133566412661804285370376),(961,3449191),(962,3481959),(965,9076843046387410346119),(966,963850593599782998),(967,13909417045358889328681),(968,123709957988512),(969,819735405523927094),(971,15101190304),(972,127558718603469),(976,1035908187637710950),(977,684627416702812184),(978,1116972980930379896),(979,3137857),(980,4990042272347147856988088550359193),(982,99516071190662),(983,14295400595),(988,11806488200064943783967),(989,657604719426961424),(993,127008022667411),(994,8523251547150365327510),(997,8486529173794392449040),(998,9150242661430939549736),(999,981897982155816976),(1005,1008926177124515936),(1011,824258248953725061),(1012,1008886589873487968),(1019,26296534932603932728623129),(1024,871548175516229443590220685337),(1030,68915560935102387431063700),(1031,869295344739147911),(1039,8781695141208258961583),(1045,118211795656857),(1046,711649014467035166),(1055,75564874335441879613825181),(1057,8523224525002509770911),(1059,106393183410099065501442080),(1061,7932928714643804070023),(1063,84628054391824420939399176),(1064,810728206269186100),(1065,13208364209366676987945),(1066,116558031536260),(1067,1540314091997560919),(1069,9372008966515296960686),(1071,1139538264174731440),(1073,123709957546129),(1075,1040432680737775752),(1077,8301958157414907936913),(1079,77078355922228152618000549),(1080,77078282130749907755303060),(1082,7859128216003533652100),(1084,76473266007797403948957853),(1089,828755250907390102),(1100,9335011874132817518745),(1101,569517405582540486678446145689),(1108,11364333886018043682836),(1113,1148557009711014095),(1114,9408979012006949699732),(1121,240188780772721979183956623392),(1125,16711606425),(1126,127008693756039),(1133,4685896380920317272089),(1138,117108861206662),(1139,9408663734191356371094),(1140,125908377272456),(1141,846777347407683732),(1142,125909182619784),(1144,68915560935102388437680265),(1145,529893651406141811864989008023),(1146,1117012568181407864),(1147,1108007568822427798),(1148,959381083127947397),(1149,7268841412844082880644),(1151,16980222140),(1153,1396163717603188767),(1155,8560329705973257527462),(1161,810742502202318997),(1169,846789373845037587407613386777),(1176,139104194724045),(1182,1720444884026400827),(1191,9076653868811761819798),(1193,11437373169105750794247),(1195,14905541226988472623148),(1199,11806208974138932191261),(1200,1008923978503233625),(1201,9076653869361651949718),(1202,6936804533563372576901),(1203,1720444882482815007),(1204,6383316631413488566420),(1205,9371954918370355814558),(1206,7121289988699581522068),(1207,127008023158934),(1208,3383639),(1209,3383607),(1210,125908376854661),(1211,154485544902678),(1212,26598655675502555197259796),(1213,1720444883153903647),(1214,140203706269907),(1215,65892360838755939798630540),(1216,232759326963731751916120752148),(1217,1265563178243907606),(1218,8302039248048467902494),(1219,16846069908),(1220,139104060350612),(1221,1396163717401862175),(1222,17114833132),(1223,3383679),(1224,56826191963905616159858828),(1225,117112082702469),(1226,138003004956805),(1227,711654512695975969),(1228,1067452076055625780),(1229,130306355986532),(1230,16980566252),(1231,15100747921),(1232,833250047998459944),(1233,7121271962204766388360),(1234,1139547610291798184),(1235,17114833084),(1236,117112082702489),(1237,9150310206077084893214),(1238,17114833125),(1239,1148523466418061376),(1240,1843422),(1241,140204712665269),(1242,194072325898302),(1243,136904768807096),(1244,16711999672),(1245,833250051756556328),(1246,106389936675054051826204704),(1247,1544791853705510950),(1248,16711614633),(1249,9408668240540568117398),(1250,1035953266741813289),(1251,1139538264443338965),(1252,833250047998476328),(1253,9076843046387410722982),(1254,1062977070777917636),(1255,127008023134358),(1256,833265441161150488),(1257,14295908557),(1258,140204713017532),(1259,13909241396177664401433),(1260,70126147164355531113824388),(1261,1720444882952658999),(1262,16711590057),(1263,4685864843627156733983),(1264,1116968032187777040),(1265,959366237774938265),(1266,2039992),(1267,84122639171612),(1268,1112492474403037332),(1269,6826006960130593456158),(1270,14295867540),(1271,869298094524932256),(1272,1843360),(1273,136905774579798),(1274,136904768422071),(1275,16711606441),(1276,1116976830227611700),(1277,16980418748),(1278,139104060145843),(1279,1143998427991883828),(1280,262470492037476332793191841836),(1281,16711868600),(1282,7564052382712339865754),(1283,16711614647),(1284,846777897163399315),(1285,959370087072440467),(1286,136905707823257),(1287,869299194305118377),(1288,968383332164452484),(1289,6936804533563641110676),(1290,139104999710901),(1291,14430150804),(1292,77075810226508334890238102),(1293,70125040170545079710187655),(1294,8560329705973257527465),(1295,7563957791726800871560),(1296,139104999612573),(1297,1148557009710989502),(1298,86321931657268),(1299,833250047327371304),(1300,127557107761288),(1301,105015844151461),(1302,1108003719927292039),(1303,140204712566941),(1304,571988448998597585581366231172),(1305,9334881264245931221140),(1306,7010591510958125162646),(1307,1148522920622260386),(1308,8449568155845845655700),(1309,6641553030194527731764),(1310,7895931627206777421888),(1311,8560158546095726952584),(1312,1044936279962443912),(1313,36573843362462369485029408),(1314,532374065510010513126495125558),(1315,3383655),(1316,1139541563179573456),(1317,9334921796642577686697),(1318,1139541563179573424),(1319,77075773324012987813666966),(1320,17114800312),(1321,1040432680804884615),(1322,1144045712428294318),(1323,1071984268623323333),(1324,70126147096801536703266948),(1325,1139538263033618601),(1326,16980566204),(1327,1589822351414583318),(1328,869294244422164616),(1329,7932928714643804045462),(1330,14942159953224739758086),(1331,8560158546095726968968),(1332,869295894495019144),(1333,815244452025278612),(1334,1121512867863363608),(1335,1121498015665127448),(1336,2251609936497483573855380341899308),(1337,4685765761687045324832),(1338,828750302903738501),(1339,139103590326429),(1340,1044961022799683748),(1341,711652310518341665),(1342,4686017978110256078873),(1343,11806488217657465503775),(1344,1148557009711120606),(1345,572008833883758630),(1346,8449437548707872874653),(1347,1139514621721690274),(1348,623966514704295407736429379608),(1349,12618144956902229598278),(1350,9335097462319832735940),(1351,62871706505693199774892168),(1352,609122116668432939773768941716),(1353,9224480046622017282231),(1354,2810167),(1355,5172593862300327173842513933123734),(1356,572008834085085222),(1357,1044961021927252132),(1358,130857454665901),(1359,11474298200596664598550),(1360,9298230997419579539660),(1361,16712007911),(1362,1148555905367113890),(1363,188569935462422),(1364,9298230997419579277484),(1365,67102393593621030745907350),(1366,84628054184646193696653329),(1367,10330856773201741160468),(1368,210560637919254),(1369,846777897297813668),(1370,869298644079460514),(1371,851279847053607069),(1372,9224371956382669463709),(1373,1148538315596882077),(1374,106390084249006641569603613),(1375,828761849185280148),(1376,1121499673590669476),(1377,1121500773102297238),(1378,9335097462319832473764),(1379,93695551328666361425813529),(1380,864776896871931929),(1381,3247018808627060588566),(1382,139102516584605),(1383,465545827166514644037136952800634645184599),(1384,11806479192865823260701),(1385,163285597749336),(1386,68009604521225754697244822),(1387,11437373174605322436639),(1388,1148557009711120574),(1389,6715326459403781218327),(1390,8560320698775009263749),(1391,6936696435076882399379),(1392,62870636653085369849487502),(1393,7674624745369370738828),(1394,36573843362462369619345440),(1395,138553766936629),(1396,9224480046622218576019),(1397,63475357754257671850197139),(1398,108864805601361),(1399,7674606730971398152334),(1400,11806353092076256960529),(1401,1121531562716111001),(1402,1108007568553975958),(1403,1108009767241474203),(1404,53199193175658590463164552),(1405,828755250907390100),(1406,11806208974137992675345),(1407,129757943029936),(1408,71937838568131166416920721),(1409,1013428127618302111),(1410,118211795779732),(1411,1720444882482896927),(1412,130857454641328),(1413,113260906135695),(1414,963859941059395735),(1415,58337681387915715420618897),(1416,7822122132367738052740),(1417,1139511872942645421),(1418,1139538263033618577),(1419,1013418780964036744),(1420,1144019871287582878),(1421,963857191877664901),(1422,6936754982421794029713),(1423,631419243840446821342454792354),(1424,118210789040275),(1425,9150553435095270719608),(1426,210022760964190),(1427,869298644079460476),(1428,9076694401758298259591),(1429,1540353674013499414),(1430,1396172513025007638),(1431,69824827285535),(1432,828754151395762311),(1433,6789217068524942598277),(1434,38387453524891684802379814),(1435,139101979844796),(1436,58337460022480482499559581),(1437,15101173920),(1438,123709488226464),(1439,76473192036147686804832416),(1440,1139547607808778304),(1441,3088727),(1442,136904768397465),(1443,9408708773487305965734),(1444,68009752068147399820951688),(1445,846777897163235461),(1446,16913170553),(1447,314463368375831114154378469384),(1448,139105000005820),(1449,626466575771392427262316134560),(1450,959382182505652377),(1451,9408911461310067622054),(1452,1022420481855627428),(1453,12618586322859784069145),(1454,968391031027835033),(1455,130857253478576),(1456,1860056469454905366),(1457,1013430327111630998),(1458,74355727132375417770549383),(1459,8523224525002509566087),(1460,67102393539577835217404049),(1461,9408839382824302059682),(1462,103366442524835),(1463,9298023808193663434908),(1464,8449437547608159715461),(1465,9076874545743393079471),(1466,77078355904215403845820578),(1467,9076626847213997645974),(1468,626473526762809314453939830934),(1469,8523251547150365376687),(1470,8523251547150365401238),(1471,963870386419851397),(1472,67102172214685994126139542),(1473,77075810226509984157679766),(1474,6936718953624775065733),(1475,5152341163862081262357426180636820),(1476,1148524020133961878),(1477,8781650092015765151889),(1478,9408893446911222489250),(1479,1148557008100057247),(1480,127008694124680),(1481,6494006103054195196039),(1482,68009198625294442967613599),(1483,954848893111279751),(1484,1139516821281816738),(1485,623990997887383082222459519124),(1486,9076870068535266418886),(1487,959382179284066437),(1488,623980117149097099099533393950),(1489,127008693616775),(1490,9408947485158747242658),(1491,1148518522441425049),(1492,16980025517),(1493,1139540463466348708),(1494,77078097798411661318832287),(1495,1720444882482872351),(1496,125355601207437),(1497,16712007895),(1498,136904768676024),(1499,9408893443614701092999),(1500,139105000071341),(1501,8412282819341036814390),(1502,16980476115),(1503,12617996333166656430099),(1504,8449437547607555735699),(1505,122106193731489567728967709),(1506,123708347064456),(1507,15302557817),(1508,1148547662855143593),(1509,631425893670432554441829171358),(1510,9335097462319832539309),(1511,15101075613),(1512,138553766936697),(1513,16913301625),(1514,15101313231),(1515,17114603727),(1516,7859263343234412232836),(1517,9371914347487110922366),(1518,15302295673),(1519,7121271975400449630368),(1520,40877493286893093070546677368456577159),(1521,4361173682034490242070852326752391),(1522,7047444454062500708488),(1523,846777897163571333),(1524,564557484216872355952596328596),(1525,9335079425378516115624),(1526,7822234725107067043972),(1527,1130538760830238870),(1528,84628054144112147782762501),(1529,7859209291242790887558),(1530,77078245219249011094184093),(1531,959372835784401053),(1532,7859258840735571787910),(1533,127558449922184),(1534,968373436358566035),(1535,210019539738718),(1536,108312969494662),(1537,6789217058628868120709),(1538,869298094457921700),(1539,77078171589914098054824056),(1540,16980082875),(1541,887303695062114436),(1542,117112082702493),(1543,118211795656861),(1544,74356870862035935812698271),(1545,13208337187766832390185),(1546,8744801651410431770822),(1547,77078356106882335416688802),(1548,68916630855267512113897604),(1549,981897982156210240),(1550,123709957972128),(1551,981902380337037398),(1552,435807185773826451725500874887),(1553,125908376821907),(1554,122060220391559),(1555,136354073288824),(1556,118211594346631),(1557,828762947488784519),(1558,227057674731582),(1559,14295908373),(1560,968387732626989206),(1561,959366236432547868),(1562,125908376780947),(1563,1139516820879220884),(1564,119860996194508),(1565,869298094457921684),(1566,869299194036560032),(1567,1400689309610598431),(1568,1139542110049312935),(1569,999917329071923359),(1570,14295654548),(1571,9298127387684947132540),(1572,1144031963700273247),(1573,1148545463832150192),(1574,1139516820879220900),(1575,168797668150216573936684183442075429158916),(1576,7121289989799294664863),(1577,1139514071965794452),(1578,210015244607582),(1579,1720444882952659003),(1580,1071986469256954001),(1581,12618144951954359902239),(1582,115465402853035462605004832),(1583,122060220457095),(1584,118210788319255),(1585,1139548160718766257),(1586,631420148874509976893289373841),(1587,68916630846242718391238756),(1588,125358687854678),(1589,117112082702483),(1590,140204712624301),(1591,138555109081189),(1592,9335119979764321132676),(1593,140204712566957),(1594,70730204196258027511496836),(1595,7637744768021773295756),(1596,136354743689336),(1597,4624854909797813294788254985568404),(1598,4685909874125201203225),(1599,519972560299795235629690440237428496515116),(1600,129660762420795607546511374),(1601,7121267464103569645718),(1602,176475777458198),(1603,38386973832963681350451225),(1604,869299194304913553),(1605,7674633752568625479820),(1606,13208332683068297371689),(1607,117112082899092),(1608,11806208974138261053457),(1609,118211795656837),(1610,127556637565063),(1611,15436906723),(1612,127557309087877),(1613,8560316187478465282246),(1614,16712122552),(1615,255035295425001063863829135382),(1616,959382182505652371),(1617,2040054),(1618,2040023),(1619,122060220211335),(1620,127008694296791),(1621,136905708019893),(1622,11437553330685045162015),(1623,7564011834922329342097),(1624,17114833101),(1625,7674633752569565028492),(1626,1148555360443162783),(1627,579420320474669516182225436829),(1628,17114800360),(1629,76473671809121789301661864),(1630,1720444884026613847),(1631,74355727132375417971966087),(1632,1612345848116158543),(1633,8634089656273022886021),(1634,74355948497810652570968233),(1635,981886983952621719),(1636,3088737),(1637,959375034069352613),(1638,123708950970527),(1639,1035945575395221638),(1640,828761847977156741),(1641,77078356124919273377595554),(1642,16980590821),(1643,8449455565305607004329),(1644,29319919527920164950769686),(1645,631425893670486598186979205282),(1646,7010591510958125006983),(1647,84628054292732034997731336),(1648,7785255666367503343748),(1649,136905708314808),(1650,6789122482486937452679),(1651,12618144970096973111366),(1652,828750302635262087),(1653,70126147029240945290018964),(1654,136349643218968),(1655,68915560935102388437680260),(1656,120410819035284),(1657,1044961022799421613),(1658,1062977070912282788),(1659,1044949475913965721),(1660,52896666541324006669254792),(1661,1108003720128938134),(1662,959361289905545364),(1663,140204712665245),(1664,38386973864503724363726880),(1665,139104932896952),(1666,14430150852),(1667,1148557009912316094),(1668,53198824209243672341971077),(1669,15369674962),(1670,64382089111547529301131412),(1671,140204712976574),(1672,1035925232349929606),(1673,129757943177392),(1674,15101313184),(1675,77077323039688356548247576),(1676,12617969311017995788313),(1677,869298094323605664),(1678,5829855727764107403288),(1679,9224480049372071608498),(1680,14295908485),(1681,1139538264443338916),(1682,7268863942938726662278),(1683,8523224525002509721750),(1684,84628054238688839737745430),(1685,84628386437726844896854036),(1686,16711688345),(1687,569519520464782982939780833430),(1688,12655038445049581412407),(1689,140202632265903),(1690,77077212210581484134981782),(1691,4685936917165254303785),(1692,2398355985748178763798),(1693,14295474309),(1694,122060220588179),(1695,8560118009301034123397),(1696,11806488200064943972400),(1697,1148541614736162970),(1698,1148541614736187546),(1699,123709957603473),(1700,609133602644441524198700105860),(1701,11806208975237504303121),(1702,14295441541),(1703,9076870068535266394319),(1704,16712122597),(1705,1148548761964372158),(1706,123709957595293),(1707,17114832957),(1708,140204511650014),(1709,1044962121103302852),(1710,1148557009710604447),(1711,7859141737249454194841),(1712,125908511531156),(1713,139104060350660),(1714,1013431975841890449),(1715,539803820480350808250998997125),(1716,140202833731774),(1717,628941550262556261794629034137),(1718,135803981701273),(1719,16980476083),(1720,16712122537),(1721,959374484917608601),(1722,7859159753297432412313),(1723,954848886466486293),(1724,8523251547150365376678),(1725,8818588628804915822788),(1726,125908377288852),(1727,9224412492627606724791),(1728,139104060186781),(1729,828755250437603476),(1730,1148545463832068262),(1731,139104999710877),(1732,887308094182588581),(1733,584377824689863841435209760933),(1734,1044962121572974728),(1735,140201625632927),(1736,76473118406819920859414704),(1737,1139548160517480621),(1738,71335183677961894706446504),(1739,9076622342514455814294),(1740,1108003719927685270),(1741,1139514621720789020),(1742,26599578080260235085398036),(1743,8560118008751278293128),(1744,9187325324955051303060),(1745,2089209),(1746,1396185707164459033),(1747,71335183677961894706487477),(1748,2040039),(1749,16711688373),(1750,1396163717401862169),(1751,84628054139606348930883592),(1752,864795044384989340),(1753,14430150861),(1754,1040457421293019305),(1755,117112082505881),(1756,711647912471830561),(1757,846777347407683748),(1758,127557241962632),(1759,119687567288493311217205314),(1760,981897982155882520),(1761,1860034479021023257),(1762,9335178529859555410082),(1763,106389936675054052161806368),(1764,6789194545579406041221),(1765,12618144956902229598230),(1766,8449433044008532385925),(1767,1445725305213296671),(1768,16711606453),(1769,5172633493308538258687149508755618),(1770,70124745022643199228035236),(1771,1720444884026662999),(1772,57128534157826009028919432),(1773,74356059178275094828277929),(1774,117111948624005),(1775,7859137233649826865285),(1776,140203236565158),(1777,828750302635253896),(1778,16711983288),(1779,136904567349432),(1780,1860034478551121945),(1781,70124486754712069675851909),(1782,7859141737249454227604),(1783,8301827550826086908040),(1784,950360688592978068),(1785,5172583969358076896419974768468118),(1786,440756830163169145189180882972),(1787,9076653869361651949734),(1788,129660541019333776495550486),(1789,1026940575633997945),(1790,71335183677961894102401192),(1791,6789122482486937550995),(1792,64382642428287602228510852),(1793,7933059319581075726472),(1794,115465033918152339146596431),(1795,1148541610776322193),(1796,176480139853886),(1797,4685896368825487982624),(1798,1148548761762848927),(1799,626461740068109465145184551058),(1800,9335079428127295185064),(1801,68915892976479219582009398),(1802,5608377720133963186200),(1803,77077285956981944502960152),(1804,127008694124740),(1805,9297848144166145523836),(1806,8412584591856715931801),(1807,139103590547632),(1808,7121127828872801714200),(1809,76169447894168094276288566),(1810,74357498236005667501957255),(1811,74356059178275094828253334),(1812,9297992278594801811480),(1813,9408663735840623763606),(1814,15100780697),(1815,9408695262138332397718),(1816,9334903781686459678748),(1817,1148522920622260288),(1818,139103590449316),(1819,810717210481557556),(1820,7121289988698641997972),(1821,1035923583082487951),(1822,1107989974287311011),(1823,9408708772937214509209),(1824,76169078833186381616939132),(1825,1130533264413204676),(1826,1148557008704356527),(1827,129757876101316),(1828,76473302878739515617616004),(1829,7231934393003637768244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728370,get4 s2728370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad25dbc2a1176d 0xa8411642b58542 0x32de1508cb6845b 0xc3a66dc2a119b5) (w 0xa8438f430f8542 0x305e1508c168e3f 0x2cfa5c6c2a11719 0xa842164b3f8542)) (q (w 0x31d61508c74885b 0x334a6e2c2a11b89 0xa8443c4cd38542 0x31961508c6490f3) (w 0x330a1d1c2a10745 0xa843804cc38542 0x164615085908e03 0xa626e9c2a11ba5))) (q (q (w 0xa8454b42998542 0x2a5e09087728543 0x385e4508e17126d 0xd6a726c00d10a1) (w 0x2e9c40e4e4f8272 0x1e4a728c8090ffe 0x2db45a94e3f9c7e 0x5c3c94e53879a)) (q (w 0x5c3b94e55801a 0x138c1d1800d1caf 0x4c3d04e5989de 0x361272dc00d002e) (w 0x4c7264d858bfa 0xc1c1fd4e4d802e 0x171272ec439087e 0x18241474e5f8c52)))) (q (q (q (w 0x8dc31485ca9cc3 0x89471f4e638c12 0x54113800b0022 0x4a420982a09c7f) (w 0xcfc18a886e9ccb 0xc54203486f879a 0x283a203c387104a 0xfec61e4e67982e)) (q (w 0x399a72ece5d07a2 0x2f7a733c3cd16da 0x2f7e4f78b99062a 0x34ca734ccb51759) (w 0x39b65438e6b882a 0x31cc73486710672 0x2dd44754e698d5e 0x19c418f8bca96eb))) (q (q (w 0x8d46ae8bac9797 0xce419f86711796 0x69c4794b7596ea 0xab419183ab06ba) (w 0x94a0d3c6990542 0x183c675403f807e 0x340098e5684a7 0xebc1d9872891e7)) (q (w 0x4e4099875c9797 0x395e0408bc499d7 0x172a737c1e50f69 0xcea738c6090c4a) (w 0x34d2739c2270446 0x18546894d35882a 0x54005882c9ceb 0x39b673689a69cef))))) (q (q (q (q (w 0x39e618b86150529 0x284a662ca371989 0x284e2088a37156e 0x293a73dc1d30f65) (w 0xbf405d4a4f84ba 0x6640cf81af078e 0xc2c1564e7d810e 0x18541488e7f85fe)) (q (w 0x10b671f842c8523 0xab26ddc23b1b75 0x1f9271fc40f0812 0xc1c0d34e819c42) (w 0x69e200843705f6 0x5442d1805715d9 0x133426786d88803 0x134c2cb4aed88fe))) (q (q (w 0xa822cbca2315b2 0x4c00c42a1946e 0x164c741c00d002e 0x200c6588e6d0b16) (w 0x94e11d82529d0b 0x1f5c07680ff0f45 0x293e18e8a4e9d0f 0x3a2627d86150ccd)) (q (w 0x10da720ce41118d 0xc946934e8b9732 0x190c18586609d1b 0x4c72a4e8f8bfa) (w 0xfde1fb82ac9cab 0x2872748c31d1a4d 0x349e3018d270cf6 0x3a4e1118c4d10ed)))) (q (q (q (w 0xd6c09c81330ec1 0x23ac5438257081e 0x393a74ac84d0fce 0x183c51f4e4f84ba) (w 0xc1c1fc4a3f8476 0xfda110c221087e 0x4e43f4430787fa 0x103c51a43f78266)) (q (w 0x2a1c16d828c9d2f 0x15e42c18e4c9d33 0x38fc55582ac9c9b 0x18243128e429d37) (w 0x320c73b4e4399aa 0x1fc273bc011044a 0xa3a74ec7fb1c86 0x349a74fcd3f0496))) (q (q (w 0x136c2d14a319462 0x3a86187843a9a4f 0x27bc59c82fb077d 0x4a40fc8162877f) (w 0x4e409987a49673 0x3a962088dc49d47 0xd7414682b9146d 0x389c5c34ea78d32)) (q (w 0xaaa754c31d157e 0x3a626ecc2351bb2 0x4b40844e99866a 0x26da084c0c9000e) (w 0x8dc56249b78c02 0x39e603f8e78846f 0x23d2755c6470bc1 0x2fd2756c4eb09ee)))))) (q (q (q (q (q (w 0x367a5fac2ad154a 0x26fc68c4d9f8c2a 0xbfc12c8294937f 0x3ac608c814a9d5f) (w 0x23d2759c58311e9 0x19c6104eb58b16 0x189430485c49843 0x2b1656282ac9d6f)) (q (w 0x20472b86151435 0x3ae6231852e9437 0x2a1c66b8b591589 0x2b16149829705b2) (w 0x20d266bc1210f25 0xcfa75dc75d0242 0x9b207ac0f5156e 0x29045624ebd80aa))) (q (q (w 0x8d41564ac58476 0x3afe19c833f063e 0x1112610c3091841 0x94e73982531782) (w 0x2f0640383d3112d 0x21321dfc209077d 0x1ac2254ec19d26 0x18245628eb700ea)) (q (w 0x2a022f3c23b0bce 0x172a327c64f0d2a 0x23d2562c62708a2 0x3ada761c5770b02) (w 0x164c75a4ec58b66 0xa5417086de9d6b 0xf145438e7f0c96 0x39fa5bac38116ea)))) (q (q (q (w 0x8ec1554ec7881a 0x3b2e23185269d93 0x178a54bc127152d 0x11642e54ecd8c72) (w 0x23d22e5c60f047a 0x171a767c4e309de 0x49c66b4ed18cda 0x3b4e594844699af)) (q (w 0xa4c76ac2d904d9 0x4e43b94ed7852e 0x18343554ed98266 0x2aae2068aaa8c1b) (w 0xefa76dc40f06c9 0x15dc47a43bf86de 0x3b7e1c689c09dbb 0xa3a770c1cf0295))) (q (q (w 0x1252771c223044a 0x3b32233c46708ca 0x2cec499449588c6 0x194420a8ad89d9b) (w 0xfe461e4ee58d2a 0x8860fb822107a2 0xab261ec2fb0579 0xd9433d83231d56)) (q (w 0x10da755c69d1c7e 0xdbc18a862d060e 0x2f7c35781a69dcf 0x3cc73e41a786de) (w 0x3ce03d884919ae 0x39f609081270ec1 0x1182268c07f09a1 0xa1c1458eb710be))))) (q (q (q (q (w 0x13ec5e28c990912 0x3b860898ee0850f 0x3ba62c585931ca9 0x3ada775c3c70d89) (w 0x2a9c2944eed8446 0x3bbe16d82bc954f 0x2b2a778c46f0bc9 0x17842ef824d08c6)) (q (w 0x1b6c2698a229597 0x79c5564ef38d5e 0x3bd62bc8e54955b 0x32ee1bf83cd1975) (w 0x393659d8e4d0b55 0xdcc44a4ef783fe 0x19142f14ef986fe 0x3bf631683fa9df7))) (q (q (w 0x113277fc2c10181 0x18b41fc444d80fe 0x225a780c6c3086e 0x19143334b419682) (w 0x1acc47a8c27061e 0x36246c988730d62 0x18942e185c508a2 0x178a6c4c5f70b66)) (q (w 0x39242e34d9385b2 0x3bf43304e498b86 0x3bf65c686431a1e 0x3c0e22c82430b8d) (w 0x1642782c0510bc9 0x1ac4187845115fe 0x21922c8c5c50b86 0x8a442085f31a46)))) (q (q (q (w 0x164257fc5eb0446 0x18945a880a30ce6 0x29060408a408b23 0x2902762c23b1d89) (w 0x20d2783c7dd070e 0x17ec77e4f098b22 0x3c2e08988389dfb 0xc1a2c8c6070b21)) (q (w 0x13ec70f4f0d9496 0x3a861fc8ea09c3f 0x250a61ecc3d0875 0x95c74f4f0f8b22) (w 0x28c1874e9f86de 0x1ac43228c1a9e23 0xadc59b8b510cc2 0x17146fe85c3057e))) (q (q (w 0x235446b86250b66 0x17ac13785f30be2 0x3bee2378efa9bfb 0x2a32747c62d1d1d) (w 0x139432f4a8d88a2 0x1ac41568c1b0c8e 0x18944268b510146 0x19842408d929e27)) (q (w 0x3c4c54386470cbe 0x16cc5e685c308a2 0x17ac42685f111ae 0xbfc33144818c4a) (w 0x3c4e31682ac9b27 0x19cc35983990d92 0x10341564f158d8a 0x353e3228d4e9e2f))))))) (q (q (q (q (q (q (w 0xab278cc2d90cc1 0x192c669483f907e 0x3c661728f189e37 0x19ac3368d9516a1) (w 0x20526cac6050c4a 0x1ac43634f1d83b6 0x125612684949e3f 0xab2790c98f13b5)) (q (w 0x3c8e33986b30732 0x334a67ac5f519e9 0x160c2d34f258ca2 0x38fc3e24f2789c6) (w 0x18cc71f883e8f8b 0x18c436046338d8e 0x16602c814e907f 0x396a772cee5078d))) (q (q (w 0x3b943624f298b16 0x3cae10380c29dcb 0x172276dc2651db5 0x370c3824f2d857e) (w 0x3b7676e85aa9e5f 0x143a76dc69d1db5 0x35fc1d580d70aa6 0xac60540d78646)) (q (w 0x154e18e8dde8a1f 0x3732001c69b0005 0xda47484c0b863a 0x335e0948cd69aff) (w 0x3bea562c6071589 0x7f47034dcd8bf6 0x381e0f98b029bbf 0x399a437c37b10dd)))) (q (q (q (w 0x8a47764e6786f6 0xe6634e83989d23 0x1cea6a7c5fb1a9d 0x151c427473b8a8a) (w 0x374e34c8dd2909f 0x248a725c6bd1c95 0xdec51f49238a8a 0x39961ba8e64947f)) (q (w 0x10b25facab717e9 0xe1c110442d8682 0x2f7e1b78bde8443 0x3afa2f3c3810bcd) (w 0x39cc5484ebf96da 0x29161a08a449523 0x284a74acc371d29 0x110c2334a1386d2))) (q (q (w 0x2e1e7398b8688cf 0x3a626c8ce1f1b21 0x12046fe4e998662 0x3ce0f780f28903) (w 0xce204dc1c70135 0x71e1ec8103188a 0x3082216c3710859 0xda474a4c2183de)) (q (w 0x3ce09480f29bfb 0xa1a319c3c70c65 0x39146e242878c2a 0x162c6e04e459446) (w 0x8b6206822c9d2b 0x10367938ef50b4d 0x2a1a776c5790b4d 0x1acc7894ef5844a))))) (q (q (q (q (w 0xf1c77dc6c50d92 0x139432686669e27 0x1acc11b82ac8c9b 0x3ada319c6330ce6) (w 0x182c4a14eb78476 0x3cce6bd865e9e63 0x3cd634983730d51 0x31b2759c5791d65)) (q (w 0x2aac69a82ad078e 0x1d1476386de9557 0x1b42484d358c92 0xcdc1208b789d8f) (w 0x3a6a79bc31d16a2 0x18fa5b4ce3f16d2 0x18f42eb463f8e9e 0x1614736463d868a))) (q (q (w 0x3a6e0ed814a8e9f 0x6f279cc6fb0e09 0x1e5c76e41bd82ea 0x3cee2c087909dbb) (w 0x3b364998ecd1db9 0x3b760f181e90fad 0x5c0098bad1059 0x192432584a5001a)) (q (w 0xf3a5d6c68d1502 0x370c3a34f3d878a 0x11327a0c2a71e7f 0x95c14a444d89fe) (w 0x23ac1e28a871cfe 0x3d165438ebe9e87 0x271444485ed1115 0x6a424a86d29117)))) (q (q (q (w 0x263c4b885691516 0x3bb400f44958f2a 0x3d1e2bc85aa938b 0xd7a7a4c3eb0929) (w 0x33d27a5c66d0cf6 0x111a6c5c5b31b16 0x3a3c51b4f4d88ee 0x5ec2ab4e8f9a1e)) (q (w 0x3a3c114809c9e9f 0x250c2f6894a9d1f 0x228c2f688a49ea3 0xa861ba82a09ea7) (w 0x18e41b283e10da5 0x42c2f285e30cf6 0x263c545852908c6 0x2a2e2b4869d12e2))) (q (q (w 0x33d46f0827f1791 0x23ec518427f8c4a 0x189443c4a3186ea 0x4e43bd4bc99d22) (w 0x1fc42f687f29bc3 0x2044338f449eab 0x2a1c60482ac9eaf 0x21942f688689813)) (q (w 0x3d6e00b882c9eb3 0x290268bc5771a2d 0x342254f5d8bd6 0x11aa7afc013002e) (w 0x37541ae4f618ea6 0x3b441148c0904ae 0xda418e823b0b8e 0x256a6eacdbb07ae)))))) (q (q (q (q (q (w 0x1a2c49f4f638d4e 0x1c8a7b3c8ab1ecb 0x12a42d185650972 0x1a743538f669ed3) (w 0xe3c4dc4f678bf6 0x3d9e2108f67118a 0x43c7b5c9830295 0x3dbe353893e9edb)) (q (w 0x3dc609c813310a1 0x23d2772c6af1dc9 0x17dc4e34f738a0a 0x3dd648a89c78b66) (w 0x39247bbc02d0a35 0x16cc2fb845514f2 0x3d9c6d48f749c93 0x3dd607787ae9ecf))) (q (q (w 0x3de644a8f35112d 0x3d927bdc6470ccd 0x2b726c4c8ab1b12 0x23727bec45f1eee) (w 0x36266d48f671b12 0x3c545cc84331ef5 0x1a7427d89f10bf6 0x2cec75985aa8867)) (q (w 0x16ae49989ab1072 0x17c3e882110efd 0x223c2d581130292 0x1f427b3c8dd1266) (w 0x16ac2d881cd09fa 0x5427bfc1c31266 0x2ee44c640418082 0x1a1444b4bb98d5e)))) (q (q (q (w 0x392c22a889c9f03 0x392e341868517ba 0x44c7b54f838b9a 0x3e1e2a1856b1f0b) (w 0x22726c4cf831b11 0x1a2c3ae4f898d0a 0x89c11283609f17 0x3e3e34287e09f1b)) (q (w 0xf1a7c8c68b1219 0x3e343e248439086 0x4040cf47c58d3a 0x330c05e4101810e) (w 0x7027c9c175035e 0x3e5e2c18f95814e 0x3e662d985f714f1 0x29c0e084c90185))) (q (q (w 0x3e7608385149f37 0x1ac42828ae91a42 0x10e4777843e9f3f 0x34fc161824a9ddf) (w 0x3aac41c4d3f851e 0x21cc12f810b0226 0x36d411b84631b3a 0x24fc0f485b30bf2)) (q (w 0x3624345876511ba 0xb6c1564d9d8a8a 0x36744fb89329b6b 0x27dc4554d9d9b12) (w 0x168a6cecd891b3a 0x2a8a755c56914be 0x3e8e4628fa18c02 0x23d26cecd891b3a))))) (q (q (q (q (w 0x3e9633a86b113a6 0x28744e98ad507b9 0xd9433d867d0646 0x1b1436082c71c7e) (w 0x97c34e8f271f4a 0x26c256ac76510e6 0x256a7d3c9f10356 0x3c5474783ad000a)) (q (w 0x2b5278ac8730d3a 0x30b256ac6031f4e 0x3d8c3a3856107de 0x1a747478f151362) (w 0x12616c6030eca 0x30b441c4dcf9b9e 0x1d9448a88dd15aa 0x124c2828ece95ab))) (q (q (w 0x30b622b80791a42 0x36246ce8ad51f45 0x9c600828c95ab 0x19f418a8dc90a2e) (w 0x320c1ae81331d46 0x1a741b7880f07fe 0x3b9c3344c8384be 0x256c75584db062a)) (q (w 0x1d94439851d034e 0x85403f8a66834f 0xdbc5ef81a707a6 0x320c499887304be) (w 0x7442fe8765122a 0x151464188390226 0x69e3b289151266 0x69c3b288730865)))) (q (q (q (w 0x10ce1c489b6834f 0x362456a81a7118a 0x16cc11e8adc834f 0x69e7c181a68ecb) (w 0x28724dbcf471871 0x26da50ec44b088e 0x7cc42c88790c56 0x21c0f98f9294cf)) (q (w 0xec41dc872895ab 0x18ac5de89d295bb 0x1a542c28e44977b 0x69c7c74c838d5e) (w 0x36744fb87f89b3b 0x69e6c481a70fc6 0x19d42838d87020d 0x362622a8d0b0a36))) (q (q (w 0x1e9456fc0ef15bd 0x18042fc8f649b3b 0x37262758c388bf3 0x2b2a722cfa111b9) (w 0x1b3c7b786390b66 0x1ec434786010d16 0x34ac1f587431266 0x1d9a565c1190ed6)) (q (w 0x320c4ad4ecf8232 0x17f455188731072 0x2a8a773cee11547 0x3b9c38289731206) (w 0x3b9449b4ee79c8a 0x34ac40a88611066 0x3c5608c8ee11d36 0x10aa595cb2b1a0d)))))))) (q (q (q (q (q (q (q (w 0xac61d9832b0562 0x16a4249844f1d65 0x20e43e885f909fa 0x2b2c2fccda9122a) (w 0x53402b8ee11f06 0x4640a581e50386 0x3b9c78a414d834e 0x5360d38f83029a)) (q (w 0x1c6412a80431a31 0x24cc0f482b10e4e 0x1ccc13785cd129a 0x1c343a589710e0e) (w 0xd246d683e707c6 0x1c144b9876b1dce 0x69c7c18119029a 0x4643b58f628087))) (q (q (w 0x10c34786011656 0x25cc4b88dad07c2 0x3e0c08c814d0e0a 0x15a47674043834e) (w 0x3e0c0218e44829b 0x1d0c3d886d08087 0x1c141fa8dc284ab 0x10cc7bf814b0b56)) (q (w 0x2b2e21081190b3a 0x2cae61083f91879 0xf4c0808adf0f4a 0x74440c87d11072) (w 0x52c0e181dd03ce 0x24cc48a88730232 0x5343824c3d9596 0x2b2e5658933187a)))) (q (q (q (w 0x21cc5658efd12b5 0x69c7c180430866 0x7944f085f88087 0x24cc46e826f0386) (w 0x294c0f98d9c8bf3 0xeb41da82ef1032 0x20e42fc87f70852 0x180c61683410726)) (q (w 0x10c2a28933122a 0x1dac4b9874707d6 0x69c08c8f8311ba 0x14bc7b08bca8bf3) (w 0x1b4c1688035098a 0x15cc0d281490852 0x1ec42fc81cf1b9e 0x1c34389876d0e8e))) (q (q (w 0xfac3a089730e86 0x69c08c85cd0ed6 0xd67c188dd129a 0x13161f481cf0fed) (w 0xd44ad8aa31aae 0x3e0c0d388dd1266 0xd66d480430a8a 0x180c6168d891ec9)) (q (w 0xd421989151266 0xd67c180430a8a 0x3e0c01a8fa11155 0x24547248f64806b) (w 0x36a401a8f830087 0xd46d488aa806b 0x129c50040359f06 0x1f8434287f8834f))))) (q (q (q (q (w 0xd66d480350867 0x97c12d8f131011 0x19e428a44a7844a 0x14be2fe8f130732) (w 0x19cc33b8b25159d 0x17e64b8898f17fe 0x20624f0c6751a15 0x14142cd4a538d0a)) (q (w 0x27c46e6851503e6 0x14743658aa39362 0x38c06d84a714a6 0x1a144994a53806a) (w 0x5c2224a5394a6 0x117c22d84a50026 0x6b4133835a9597 0x26c44f888e51f4e))) (q (q (w 0x202c4018a7d0ffe 0x3c4a0d6c8091032 0x9945514acf84ca 0x3e0c46288731e26) (w 0xe5c0d686cb0a3a 0x6b601a80db01c6 0x294c0d68e4b1265 0x333453341ad8b9a)) (q (w 0x245453e882f03e6 0x23fc6b7884294a7 0xe5c66689b70c56 0x29f441781f314a6) (w 0x242c46788591022 0x38c0d688b7122a 0x97c54541ad806a 0x26de17f8d3e9087)))) (q (q (q (w 0x21e478984a70c4a 0x17f442488090726 0x21cc2978818894f 0x38c06d84a70d0a) (w 0xf6c3e244a7806a 0x17e43b386c50216 0x14be1128ace87b7 0x3c2a2fcc1e915c9)) (q (w 0x199a1edc76707b6 0x31146bc82db0bf6 0xf6c3ba85a309b6 0x7a42978f130c8e) (w 0x2314439881911ba 0x36c25383970d0a 0x15a42a2803501c6 0x1a1448a41ad835a))) (q (q (w 0x1cc20d6c1ad05b7 0x824777439787a6 0x24541cb881887b7 0xd407180db0d0a) (w 0x22aa0d6c1ad072f 0x1620d6c1ad1f06 0x1dd46934059822e 0x1ac42828ab8822f)) (q (w 0x14be2a28dca894f 0x3c4c43c825b136d 0x14ba12dc5fd1792 0x96c021452f8232) (w 0x38c34288731032 0x96e72588aa8087 0xd42e683930086 0xf6a021c1ad0682)))))) (q (q (q (q (q (w 0xe5c02141ad87a6 0x10e6d485cd04b6 0x96e2b48d310a51 0x1ffa1c9c705029d) (w 0x3c9477543979906 0x2b6a1edc6af1772 0x1d1c0c647c58232 0x231441c8dc3075a)) (q (w 0x3b941f086c511ba 0x1abc6878cff07b6 0x1a14439895b1032 0x36a401a80e30086) (w 0x343c65a8dc487b7 0x22bc34a86af108a 0x22d243cc3db0086 0x211444e803501b6))) (q (q (w 0xd61ed8043115e 0x334c1d687f71129 0x3bf45dc86c5112e 0x22840e886af108a) (w 0x190c43c8825006a 0xf6c4578d0f07c2 0x15c429440358086 0xf6e30188428087)) (q (w 0x10ce6d480350865 0x15c61ba81231d19 0x1462421c09f0179 0x18b475044b38966) (w 0x21e636286c90d66 0x10f421f82e11731 0x181c4e68d7c887b 0x225a4dbc62508aa)))) (q (q (q (w 0x1ab24e6c38b070a 0x141428945bf8b7e 0x299e79c814a94a7 0x1382551c68310c9) (w 0xa82526c5eb149a 0x294c5dc8d2111f6 0x20453442a18a0a 0x38c7b54acf870e)) (q (w 0x34a256dc11903ba 0x362a4c1c1131306 0x21e2592c6250bea 0x19f41ae487983e2) (w 0x37e43a04bc98cde 0x7025e5c11d1b5a 0x2947cd81b90b2a 0x47454f89028b2b))) (q (q (w 0x2ffe34188bc953f 0x30b61e689ad17b9 0x20d261ec6831271 0x30b44d34c458d06) (w 0xc541bd8436985b 0x21ec3418f0e9907 0x197a65ac8af079a 0x1a0c4d7465f8c0e)) (q (w 0x1a0c46a49af8d7a 0x34a608c8aac9a4f 0x19dc1bd8235066d 0xdec6418f0107f2) (w 0x2d4a698c3cd062a 0x91a5a9c1f706fa 0x240a69fcb131e22 0xa7c20f4d6f92e6))))) (q (q (q (q (w 0x2f9c69f4d9d853a 0xd9c626831d18a2 0xa62628c3cd1a62 0x19fa14cc3d107f6) (w 0x89c11484a50a0a 0xa6463683fa9a7f 0xe7433f4c6d8d1a 0x2ee464b83dd1bf3)) (q (w 0x343c2cb8505135a 0x192c3628eeb0d5e 0xe421eec6af15b2 0xa7c20b40c7818e) (w 0x11246fc4391853a 0x5c0068013055a 0x363c2c58c97094a 0x35743578d071a1e))) (q (q (w 0x164c5d644178d1a 0x105c6e28d3f093e 0x1abc4d68bb90d8a 0x1a346ae8cb10342) (w 0x11240838518882f 0x129400b800d0026 0x2f2a24fc6311596 0x208c40287df07ea)) (q (w 0x1ac456545979126 0x16fa5d6ccd51c86 0x181465c45bf870a 0x1aa42de8cba9797) (w 0x27c22dec3cd06fe 0x32ee33586c50862 0x27c26fcc017020d 0x346fc4e43841e)))) (q (q (q (w 0x391633a85129bf3 0x2e5441185731305 0x21041e883c1061e 0xc1c43f48238a8e) (w 0x7fc1878597086e 0x1b14777862d0d66 0x151c40288230d92 0x223c42087df035a)) (q (w 0x3d9a2cbce430d96 0x2e543868839038a 0xf04195830f0e6a 0x21cc21083ad07a2) (w 0x262c462432b81c6 0x1c141f0830712e6 0x26ac1878f67086e 0x3bbc31686b30386))) (q (q (w 0x38c19586c90d8a 0x1fe40d6822f1032 0x165c5ee8873127e 0x22a2071ce430842) (w 0x14620d6c51901b6 0x26c2117c5c91226 0x15dc6ac432b8aee 0x165e341892a8783)) (q (w 0x2f9c12345c99266 0xf3418e8c4d06ce 0x201607e896c8e6b 0x2222411c5931cd5) (w 0x7147b548418d06 0x2b1c4a3487f8ae6 0x2f5c69f48a992e6 0x1a0c4a1496d916a))))))) (q (q (q (q (q (q (w 0x19d4258896d1307 0x26a428d89890cde 0xcac6e04b9581fa 0x2e543fe8cb117ae) (w 0x392678d8c08972b 0x37ea746ce731169 0x1d3c5eb817d1a8a 0x3c45518cb1159a)) (q (w 0x51c1ca8f3d1d1a 0x39223a7c3411306 0x2ea434c88b31a7e 0x2eea459ccb10d5e) (w 0x2eee35e874f0d06 0x351628a867d1bd9 0x1a4050c0a1017d 0x2e6477d4ded860a))) (q (q (w 0x39fc1d382ac9bf7 0x189433986b3046e 0xe9c5cc42378c12 0x10146a943a7862a) (w 0x3c06688e49aa7 0x1ac4282867f064e 0xc9e0ff89f0819b 0x3a7a066c6a10199)) (q (w 0x392614e83150c2a 0x89c1e6837b066d 0x2edc7004e8d8446 0x6546fc4e01916a) (w 0x32c44d388b50aee 0x20f406d8f849bf3 0x3a862828eed0a2a 0xbfc744864b1305)))) (q (q (q (w 0x111a767cba91812 0x1454075815b1436 0x35342cd824b0a0a 0x84a50dc1f91cae) (w 0xbfc18b82bd078e 0x133443d8e891cae 0x26c45eb8f2709a6 0x8dc5d642bd93e2)) (q (w 0x3b2211bce9119aa 0x26fa1e3c3cd06f6 0x194c6a949bf849e 0x3b2606481069aa7) (w 0x3b966858bd51ee5 0x3842773c4ef0b4d 0x95c5cc4eef86ce 0x26943398da69df7))) (q (q (w 0x189466a8d0313f6 0x15847b549a58c0a 0x2b2c24f8d629a07 0x358e2528448893f) (w 0x25d433a883f0026 0x2b2c24f85131eea 0xfa47978ee0893f 0x193e2c0864e907f)) (q (w 0x178c4b884631a31 0x1cdc0a7824d0e0a 0x2ea460447378232 0x369e42c86471a33) (w 0x3c5a780c62b1871 0x7a785cd8f1046 0x164c794401f8b16 0x21a44528e6d1e1f))))) (q (q (q (q (w 0xf4c43c4f159962 0x3c5e0ee880890f3 0x1692379cadd0de5 0xbc42144f1b8ab6) (w 0x1bce37983e71e4b 0x3382794cadd1485 0x3cbe28a81610a0e 0x3cba79ecc2d135d)) (q (w 0x4842224f2f9a9a 0x3534797851b024e 0x1f740ee88029ec3 0x21e40ee88069ec7) (w 0x30627b3c8450fc2 0x30b44a14c199a9a 0x1bdc2944f6b91aa 0x248a7b7c3f5023a))) (q (q (w 0x25c43bc8aad1ed2 0x1e7c3ca879d0e1e 0xe4a7b4c1190ad2 0x1a94553814d04ea) (w 0x2d4c3f881191ed2 0x219449d8f6f106a 0x9d62b4888911de 0x36c41a8f870fe1)) (q (w 0x22f47098c511132 0x205c43286bd04ea 0xdf43f84275959a 0x9d40e181dd1ca6) (w 0x1a144518acd102e 0x165c34188d51ed6 0xe4e0f68f6084eb 0x1abc6c788230459)))) (q (q (q (w 0x130431f846a845b 0xd1467385d105ae 0x372c1f5811f0da6 0xee4648411f8ad2) (w 0xb5e62e87231402 0x205c235c0f71ec1 0x75c0f187f1106a 0x130643281c303d2)) (q (w 0x2194116801f1cd9 0x7c0b58834803f 0xeb43258cd3117a 0x31cc43289a71a32) (w 0x2b340b5c817003f 0x32c434288a30c7f 0x47a411c2750d06 0x47e4b98971131e))) (q (q (w 0x1e5435282731505 0x15a41f58e0b023e 0x12a42b282d6954f 0x1e743a68779137a) (w 0x15a44c78c570f3e 0x222c1328a8a85af 0xb3416b86a50bd6 0x4e45fc85e29517)) (q (w 0x3b6c32382650cf2 0x1a942f5888b0732 0x29f441a8a8b0f2a 0x24ec68c8c190fe2) (w 0x2b3440b88ef10ca 0x130455388bd063a 0x250c34288a31112 0x9d613a86831046)))))) (q (q (q (q (q (w 0x165a260c3ed1e49 0x150c2cb427584ea 0x1154117427584ea 0x19cc33a83d1079a) (w 0x208e3128cd513f6 0x22ba440c2751102 0x23be3428897185a 0xca479e8cb511c1)) (q (w 0x11540d64a8b91de 0x335433a879f0df2 0x2b2a0d6c5430d4a 0xc1428c866509da) (w 0x7843f287c101fa 0x136c32f46f99592 0x34646cd86f90b46 0x208c4268897159a))) (q (q (w 0x1ac43668639035a 0x189466a89fb0cea 0x1e544c78a8b0ad2 0x150c352879d0ef2) (w 0xf346c588a4835b 0x2bfc34285910c4a 0x6b42f585f10902 0x14620d6c2751102)) (q (w 0xcd622a8bab066a 0x19d44d68625115e 0x1992240c9fb19aa 0x1e741778779108e) (w 0x197e2a186a51486 0x19d4312833510f9 0x1be634289fb19aa 0x78c3f08db7100d)))) (q (q (q (w 0x1b3431c865f03d2 0x17c43528795131e 0x19d43128b25114a 0x15a44fd83ad19aa) (w 0x1be42a186850902 0x33544fd8675066a 0x6b613a81ad0c4a 0x2282240c3050559)) (q (w 0x335433a8685066a 0x27ec0d682750c4a 0x77475841ad84ea 0x1f5c0f087b284eb) (w 0x110e2218526866b 0x197e34c8e331de5 0x20b237ccd9b1781 0x35341b8820b1856))) (q (q (w 0x209c3db87d91846 0x211e6b988049047 0x2112440ce450d89 0x2f0c1534a8b96da) (w 0x157a153c1e31486 0x215c797455f8e4a 0x2a9e1be8d748e4b 0x2b2643d89ff0e49)) (q (w 0x317202ec05d17e1 0x1de43ca898f0a86 0x21141c94b258f3a 0x25521c9c825100e) (w 0x3dc3924b5398aa 0x1eac3b48ce68e4b 0x150c4de8c5d0972 0x263c70247698ad2))))) (q (q (q (q (w 0x150c3b4877512e2 0xbcc21547698ad2 0x29642894bc18772 0x146a5f8cd4d1787) (w 0x139c3b14c1981ee 0x115460c4c5189e6 0xfe01f852c9923 0x32d62b185591b8d)) (q (w 0x6b2669c0130891 0x191c6fd4ce78b3a 0x35ce2d184db0cce 0x626c5c2211049) (w 0xa145ee4d8f824e 0x2e6421a4d9b99ce 0x10d6189807b0b2a 0x209c0b380fb19ad))) (q (q (w 0x20240e5808115f6 0xe1c21a45958386 0x35bc4d788e0886b 0x35347578874935f) (w 0x34641c080810c2a 0x124243ac8251042 0x25c404086151d96 0x136c6738dc78f2a)) (q (w 0x1a943ce87790b46 0x29ac1c94e058a86 0x339c79e81e313ce 0x1a144d78ac90386) (w 0x1e544b88e050386 0x26be6cd85430d4a 0x111473e80eb1e5d 0x2bbc249809f08ae)))) (q (q (q (w 0x202c0f087c109fe 0x20a4040861508d6 0x38140e1811f109a 0x1e5467389af1ede) (w 0x26be6cd85430d4a 0x20f4413869907b9 0x10447894a6b9042 0x20844138a6b0ffe)) (q (w 0x20240798aaa94d7 0x3ce73287bf1dd2 0x8944248cd711cd 0x2ee407982270016) (w 0x197c639889681e7 0x32c41508c1b0d0a 0x339c42688e11162 0x197e535883c8543))) (q (q (w 0x2072079ccb101e5 0x197c079887b08d6 0x70c0eb81e303d6 0x167428e83291c0a) (w 0x366c4d782a119ce 0x168c26d8dc681e7 0x2bea32fc79d0ef2 0x197c0e181e313ce)) (q (w 0x9bc15080f3144e 0x366c2a186a519ce 0x3f47a140f3935e 0x225c04086150543) (w 0x9bc513884d1162 0xc3416881848cbf 0x31541f883ef14fe 0x2294231803e94d7))))))))) (q (q (q (q (q (q (q (q (w 0x20430a83db0922 0x291c4b8826f112a 0xb340c28f28807f 0xfc07e8e731e8a) (w 0x15943ad87570e32 0x2c9462a8147043e 0x1de42d184db0952 0x315c1378a270f3a)) (q (w 0x366c4d786850cbe 0x1a943ca898f19ce 0x28d201fc0f30a86 0x14a41f088090216) (w 0xc3473981c71e8a 0xfc4f3855f0726 0x1a14513865f14d6 0x2c942d1859f0952))) (q (q (w 0x87c673826f0d7a 0x25c43cf874d028e 0x26bc6cd879d0ef2 0x1e544c780f318aa) (w 0x1d8201fc5430d4a 0x2bec6158de301f6 0x9bc4e488b10102 0x208439287fe81e7)) (q (w 0x21242358808830b 0xdd40948882859b 0x75c0f18185059a 0xfc0e180f3059b) (w 0x1e544b88ce7135e 0xfe6cd85430d4a 0xe4e040885702c9 0x202a1edc11d0a51)))) (q (q (q (w 0x197e426882908d6 0x3a442f386851b15 0x33da38ccce7007e 0x136c392c60908aa) (w 0x3e0242bcce70b46 0xfc67385e70e32 0x1c6670281cb03c6 0x268a42bc54310ad)) (q (w 0x308c0408d4d1b1e 0x6160c28c91070e 0x13cc52984e71d05 0x32443da84550e4a) (w 0x61432f81eb09cf 0x1c6442b81c307b6 0x1de43ca897119ce 0xfc2a186a50f3a))) (q (q (w 0x39dc21a87ba87b7 0x4a440780fb01d6 0x1474411839307fe 0x10b413789c9028e) (w 0x72c0f0859501e6 0x9bc4e4859d030e 0x75427341e18386 0x70c07981e1030a)) (q (w 0xf6c70281c3059a 0x1a943ca8971007e 0x235201fcce70a86 0x132c5d640f3850a) (w 0x182418a818f0cc2 0x101c45741858c4a 0x332435241d5850a 0x20a44f58e5c83c3))))) (q (q (q (q (w 0x1ffa166c82104de 0x20940f18381038e 0x2a32166c1c3059a 0x3f473443938cf2) (w 0x268444b884d1052 0x339c137868503aa 0xfc2b585690ac2 0x185407e8b7483ab)) (q (w 0xf6e41088250102 0x196424884630ba5 0x109c1f086df0c72 0x18544d3898d075a) (w 0x35641ed8f150102 0x201a1edc4210d5e 0x2bec1c0884508d6 0x15841ed8ce687ff))) (q (q (w 0x1e7c3a6803f0ad6 0x7543528795148e 0xffa1edc6850a86 0x70c16681e313ce) (w 0x339c0ea868507b6 0x1dea0eac03f0ad6 0x8e46cf42cd81f6 0x59409081270ef6)) (q (w 0x22bc4ff83811e8a 0x312443d80810d0a 0x15a4673851d03aa 0x2ee4156403f807e) (w 0x3954282855702f6 0x2e3c73588491a6a 0x5ee3578cb10c2a 0x75646c886f114d)))) (q (q (q (w 0x14b425c8559189d 0xf6e2d1859f0952 0xf6c6df84df1e35 0x1bac37486ff00c6) (w 0x201a031c01d01ba 0x225a1edc86f19fe 0x18c1ed880b145e 0x53c06d895303aa)) (q (w 0x21413786bd0296 0x269a0eac1190682 0x1de40ea81dd0df2 0x1e743a1870f12e2) (w 0x3a04352879f0f2a 0x339c2a186bd0d0a 0x3a520eac6cb007e 0x1f746588e6d045a))) (q (q (w 0x1a943ca8d6f0fb2 0xfc3f081d50a86 0x2d4521422d8d0a 0x167c00086e50316) (w 0xd04042811b0b46 0x1e743bc879512e2 0x46e00e85430d4a 0x26b40c5c6831275)) (q (w 0x9bc35e806307b7 0x1de43ca897119ce 0x1e7c387814f0f3a 0x1ffa1ffc5430d4a) (w 0x201a203c825145e 0x3a12216c8451dd6 0x1abc735842d159a 0x35bc04283ff080e)))))) (q (q (q (q (q (w 0x1d0c4a9811b0ac2 0x1c3c695814f0f2a 0x4642a186a50f3e 0x7541a08685045a) (w 0x1f5a08dcce704de 0x7a40f187e1145e 0xfc0ea86850236 0x1a1469887e08237)) (q (w 0x339c2a18f6f0fb2 0x1ff42b487dd0fca 0x10ea0eac03f0236 0x7c46d6831507c2) (w 0x2384031881d07a6 0x14a42b48c4912aa 0x1de40a5814f12a6 0x1e743a1870f12e2))) (q (q (w 0x464352879f0f2a 0x150c28e86bd03aa 0xd040428ce704de 0x2e6415a41f18236) (w 0x185443c8335089a 0x14a2116c7dd0386 0x1e544b881190a86 0xcd62a181d50d4a)) (q (w 0x19c04f8c510185 0x129c18981010ef6 0x20743ea83d315be 0x15842b48c4911c2) (w 0x7540ee81e7066a 0x339c28e81f10386 0x17f47a441d58236 0x1b4c29385d10fe6)))) (q (q (q (w 0x1ff42b483eb0352 0x263c4b8811b19ce 0xfc0ea86a50f2a 0x28e44c141a98a86) (w 0x207434288af07b2 0x36c4aa895300c6 0x464695852f029e 0x25c43bc81a903d2)) (q (w 0x1e543ce87430e1e 0x46c0ea86a50f3e 0x150c35e8341010a 0x1fc2031cce704de) (w 0x3314543411b8d06 0x1a6418e836907ae 0x8ec22a8e708353 0x1f8434187f103ab))) (q (q (w 0x7c601f8ce70d0a 0x2f72189c369038d 0x1a1444b8ce7030a 0xcd634288a4830b) (w 0x162c33f800d19a5 0x34fc15683dd073a 0x288c36d8ef30c96 0x325c2fc8ae907c2)) (q (w 0x269c4d68bb9075a 0x150c2ce851d1962 0x7c4210803f0866 0x1a1444a86990d5e) (w 0xa9a1cec18500c6 0x32d416b875705a2 0x110c4c7879f0e9a 0x1de4254879512e2))))) (q (q (q (q (w 0x1da42a186a50f3a 0x26646c98632854f 0x1a0c42286bd1146 0x201c3a88cbd0c72) (w 0x168c26d8615054e 0x263c3b488950b3e 0x12a453e88250d7a 0x25c4221879d0ef2)) (q (w 0x22bc2a186a50f2a 0x339c1ce8b530d0a 0x1a943ca898f00c6 0x6162a181f1030a) (w 0x22544578b8f1049 0x15a42b080630d0a 0x22c20c2c1850ad6 0x6a436242d79cce))) (q (q (w 0x1af416b8ec1073b 0x1a0c00f42d78d5e 0x7c7428406803f 0xca465889ad159a) (w 0x339c031818505ae 0x25c429481f10226 0x7e2a186a50f2a 0x21246fd86ed1cf1)) (q (w 0x2b3410a83cd06f6 0x22c41e68d311a36 0xfc673859d1092 0x320a1eec18500c6) (w 0x1e521ffc3cd1e1a 0x150c203c6a50ece 0x235411d8e60885b 0x2a1c73f82570d06)))) (q (q (q (w 0x3b041ff8369078a 0x36ec69344358d7a 0x1af476083ff086a 0xf761ee8ce7030a) (w 0x40c1ec8a3917fd 0x18c46482a71012 0x1a943ca898f16a6 0x61400f854307ba)) (q (w 0xd6a00fc1f119ce 0x17e41f08a351dea 0x1b12153c369075a 0x2acc5b6823516f2) (w 0x7c153c369054e 0x150c1ee842d0216 0x7e0c281f119ce 0x37f440780f10ef5))) (q (q (w 0x312446488e10aa6 0x15840bd42d785ae 0x18c2b5882719ce 0xf763078a7882f7) (w 0x38f20bdc17b003d 0xeb40d485f907c2 0x28620d4c3690d32 0x2db406d8235155e)) (q (w 0xc740d488eb1566 0x1e7c387817b06d2 0x7c2b482d70d4a 0x14746738063030a) (w 0x37820bdc54303e2 0x23242a982a70266 0x15a416b817b1892 0x339c2a1851d003e))))))) (q (q (q (q (q (q (w 0x7e0c281f100c6 0x40456f8b2b0f25 0x202471888270f7e 0x18c67388491162) (w 0x7440ee81e90386 0x18e0f8801f03ce 0x4060e18f63167d 0xdbc08083d313dd)) (q (w 0x70c22641018386 0x202c41487c11e26 0xfc6738101109a 0x79c0e881dd03d2) (w 0x7e03181f1003e 0x3dba01fc685115d 0xb9475e40638a86 0x11540408a69091e))) (q (q (w 0x17342f584e1149a 0x29a2080c387062a 0x18945cc80811e32 0x40403188351e12) (w 0x17ac67383870442 0x3a72031c01f0bda 0x1af40318f5508aa 0x17ac78385ed0b9a)) (q (w 0x30b401f8ce7003e 0x1d84529801280c7 0x115407d84e509e2 0x23544db87251846) (w 0x17b467380630fca 0x15a44774063803e 0x10cc3f9406380c6 0x20dc7b7894a82f7)))) (q (q (q (w 0x219c6fd4185917e 0x88462481850102 0x150c28e83151dc6 0x5ec1c3801f0bd6) (w 0x18e0318c2d19ce 0x308c22a8f4d091d 0x3e020c2c7650102 0xe9c5d6406380c6)) (q (w 0x21147a989990b22 0x1a142f685eb0d7a 0x7c0a3803519ce 0x51c01a833500c6) (w 0x38da031cf8100c6 0x17b436586bd0d0a 0x9fc5ee41a9803e 0x6120f8cce7066a))) (q (q (w 0x7c20c2cf990446 0x45c39241f18352 0x3d4c4578569023e 0x339c2a18685112a) (w 0x3e3c00f85cd00c6 0x22ba08bce4b03e2 0x6a434288950c3a 0xd419a811700c6)) (q (w 0x1fc2031c117028e 0xf345ac40f381e6 0x179c11d8eb70fca 0x5ac13789d101e6) (w 0x2b34673801f0bda 0x3dbc75d40f39962 0x3abc4a182390ad2 0x3d1407981651b3e))))) (q (q (q (q (w 0x22f407e83810102 0x150c0ea87f110ca 0x7c2f685eb19ce 0x15a47b78f0881e7) (w 0x21944a183cd1a62 0x339c2a181d511aa 0x164208bc01f0bd6 0x22c4270811f879a)) (q (w 0x173479e81171092 0x18fa0b5c01f0bda 0x7c2f689ad1962 0x96c4a141a982d6) (w 0x75408c85ed0a86 0x3cc0b5801f19ce 0x13820d4c0630352 0x339c2e681a903aa))) (q (q (w 0x235a0d4c063003e 0x3d5a0eac7f3050a 0x1f8a0f8c0fd1482 0x35cc3ba897118b6) (w 0x34c418a85690fb2 0x7c43ee87e51d02 0x150c35e89d103aa 0x7c2f58ce704de)) (q (w 0x7560d480630652 0x34c42b48f6f106d 0x88646b88691296 0x35ca08bc683022d) (w 0xc542b487c514be 0x22c446488bf1a62 0x3cf40ea81171092 0x7c2f58ce70a86)))) (q (q (q (w 0x1e5208bc1a900c6 0xeb436241d59ade 0xa9e3a3842704ff 0x30f20f8c38103e1) (w 0x46a16bc7f30bce 0x7c2f58ce703e2 0x18c67382d71d8a 0x26b461e42d78352)) (q (w 0xcd412d894a866b 0xa9a19ac1190a86 0x1abc68783e11b86 0x96e08c825a854f) (w 0x96c3418ec51285 0x339c2a18335054e 0x1a0c76288bc854f 0x45c16b82a7117e))) (q (q (w 0x18e0318ce70352 0xc541c3843d159d 0x235c2f688d4822f 0x7c3428f528353) (w 0x294c2728c1a854f 0x3a44392811713a6 0x13fc4cb411788aa 0x1f94116818f1b02)) (q (w 0x11542e18679022e 0xa9c312801f0bd6 0x1ed208bcce70386 0x63e0c78d8109fe) (w 0x1f0418b84ff09a1 0x79c22a818f1052 0x189408b81dd03a2 0x17ac673851d054e)))))) (q (q (q (q (q (w 0x88208bc1c3003e 0x150c08b8f3d02d6 0x3c5a08bc06319ce 0x40431287e31b02) (w 0x45c45888bf09c2 0x406031801f19ce 0x1f941168d1d0fad 0x9bc4e881c703e2)) (q (w 0x6145ee41178bd6 0x45c21985eb02d7 0x404673801f00c6 0x23544328d30822f) (w 0x7447628683106a 0x40408b8147006a 0x333a01ac06319ce 0x13fc5778491009e))) (q (q (w 0x17ac7aa87cb0102 0x3e3c2738ce6809f 0x7a40f5804f03c6 0x339c00f80630386) (w 0x1fca080c0350a3a 0x13c08080f30bce 0x70c00f8ce70a3a 0x18c01a81eb03d2)) (q (w 0x17ac0b58ce6809f 0x3ce0278433003e 0x3b1408d85eb03e1 0xd40f4804f01e6) (w 0xd6031801f19ce 0x11fc009839313a5 0x1c94529848f098e 0x2f72027c4550102)))) (q (q (q (w 0x339c7ac81a907fe 0x1642031c035003e 0xdbc183835d1df6 0x19b433d8f811d22) (w 0x11547318dd50b86 0x17ac67380630c4a 0x1d82031c035003e 0x7c456784e91a9a)) (q (w 0x97c2f583750ae2 0x346417f8f7a81e7 0x45e2838c6a8203 0x77475584db0201) (w 0x202c3f288e10216 0xc4c76083ff1afe 0x150c35e80f30866 0x18c747801f0bd6))) (q (q (w 0x10ca079cce7006a 0x3b1474885c31462 0x5ae31285b30eca 0x17ac673806301e6) (w 0x2f72031c035003e 0x339c1ba80810542 0x7c7ac80350bd6 0x616006844881e7)) (q (w 0x2e020c7c6af0739 0x3647a28a35036a 0xc741b480f10266 0x1bc6ec8e3e8353) (w 0x86c0d4875d1c9e 0xc4c2a983691cf2 0x319c7a241a98cde 0x154c1b4825704ba))))) (q (q (q (q (w 0x6a46758360836b 0x154c1b48835036a 0x3d4453e8683063a 0x3cc7aa8bdd031e) (w 0x7c673859d1eb2 0x3ce0318421006a 0x19b47a5828106c9 0x209471f8f710cf6)) (q (w 0xfc34287e114fa 0x398c71a85c3135a 0x147422a804f0b96 0x18c01a801f0bd6) (w 0x339c0798e910c4a 0x39fc12b828e807f 0x8ec6dd83c5150e 0x3cc748803f06d2))) (q (q (w 0xd400f85eb19ce 0x13a46a68a1c807f 0x10cc1ba85711eba 0xd401f801f0bd6) (w 0x3c8c631404f99ce 0x178c14a8f431d32 0x4e402980451632 0x35fc747869d143a)) (q (w 0x97c1b4831d1af2 0x85c242851681e7 0x141c0788f431e8a 0x154c1b4869d01e6) (w 0x7c2f5804f1546 0xd401f80630842 0x339c01f816b19ce 0x7e01a801f0bd6)))) (q (q (q (w 0x7fc358864d0b35 0xd650a89b30606 0x26c45ee8d191a4e 0xfe28e81ad13e2) (w 0x166a027c01f0b2d 0x22d42828ec708e2 0x3f44d481f911ca 0x18e4d889f109f6)) (q (w 0x35ec35085110cfd 0x344c33386bf0c96 0x3c9c4e240f389f6 0x24c40c7c68302d7) (w 0x3cc18282df0426 0xe545f58d45065a 0x27c45668d1900c6 0x10845ee804f09f6))) (q (q (w 0x325c351851d007e 0x390c693403f9546 0x2d0c5ad40f3809e 0x46c2a38bff0d4a) (w 0x3ce027888b01e6 0x2ffc0d4ca731729 0x166c26a82ed049a 0x10641d686570cba)) (q (w 0x1cc44c488b50a0a 0x51c07e89a903f2 0x346421081c30a3a 0x1fcc12781a8836b) (w 0xfac57241a98fbe 0x1a8c0d485470e9e 0xeb45ff84211116 0x70c0da839517d6)))))))) (q (q (q (q (q (q (q (w 0x2f7421089b113e2 0x13c351803f01e6 0x2784360403f9546 0x351201fc03f0c4a) (w 0x8ba079c36b01fa 0x181c79941a99e5a 0x349a0dac62508aa 0x2f745d481d18e6a)) (q (w 0x6b427d81b5007e 0x29f462241f18a3a 0x2ef408d8bbb031e 0x7c42108bdd01e6) (w 0xfc0d684fb036a 0x7e00f86a30a3a 0x1daa01fc0290489 0x299456e40f38232))) (q (q (w 0x6b62828aba831f 0x6d624980490911 0xd920f8c9ff0ff9 0x380450d42178272) (w 0x35340318a5b099a 0x13ec5de89b11cae 0x390c4f8884d0c2a 0x13c00f811b0a3a)) (q (w 0x8862b98f6e8437 0xa9474f80cd0b35 0x14745518dfb1bf2 0x7c18a8c970d46) (w 0x3462066c4d303fe 0x296c0668e8d006a 0x13ec4d889f11d12 0x7c28e83150c2a)))) (q (q (q (w 0x349c027821b028e 0x86e2a38eb0819b 0x2084116cecf17b9 0x8b2117c3eb07d2) (w 0xaf472b847f0022 0x2c1a140c01f0a3a 0x1a1443a811d1562 0x27c40fc822f0502)) (q (w 0x2d82117c421003e 0x8bc0664281823a 0x4143d1422f809e 0x8be117811a8543) (w 0x1abc65886991a7d 0xaf4116884910f6 0x26c420e8e56845b 0x440318a1a854f))) (q (q (w 0x395c1538a5b08e2 0x27c430a84fb1362 0x46c365801f0a3a 0x334210801f045a) (w 0x32031c22f009e 0x1d8a116c4e509e2 0x15840e18df91d42 0x2ef427d89b113e2)) (q (w 0xaf42a381470652 0x1a0c4328ecf1146 0x334031804f0842 0x13ec0b5422f803e) (w 0x29f43418835177a 0x334031804f045e 0x3361038d4680c7 0x5ae2a389d70d49))))) (q (q (q (q (w 0x7e00f823700c5 0x19e433786030f15 0x353c4b68d6a80c7 0x146c22789f11362) (w 0x19bc33a86790a0a 0x7c28e80fd1352 0x2072117c04f17ba 0x7445ff42a7872e)) (q (w 0x1e544b88ba916b6 0x8bc08d85470d4a 0x46a0e8c04f17ba 0x129454342bd845e) (w 0xe5462983991a9e 0x33f433786790a0a 0x17ec5de85151a8a 0x1a0c3ae42d79752))) (q (q (w 0x54402b8ba305db 0xb5c06d80f1020a 0x151c352879f0e1e 0x1a8c4f881c3057a) (w 0x13c1178bdd003e 0x85a0e8c1d10842 0x2d84153421784ce 0x3b8408c8e9b1006)) (q (w 0xa9468c422f8a8e 0x3a3442642a58552 0x180c27d8100854f 0x13c00f82a70203) (w 0x37da15ec1d117ba 0xc4e12f83690d3a 0x23943d183811ce5 0x146c283806308ae)))) (q (q (q (w 0x1f74080432d8a2a 0x34fa196c32d01fa 0x113c47282251de2 0x19bc33a867900c6) (w 0x18e30185150a36 0x20844248fa71afd 0x40c770822f0202 0x1e54387806301b6)) (q (w 0xcb42a386a50f3e 0x7c5ee81d1057a 0x111c5c84063809e 0x233447280eb02b2) (w 0x5666a68aff13e2 0xb642f1847717e5 0xd432382d70cce 0x27c44d884fb1a32))) (q (q (w 0x17ac3518aff02b2 0xd45518100806b 0x13c28e806317ba 0x271c00f4035803e) (w 0x7ac3da401f806a 0xa043a3403583c6 0xbf457c828c809f 0x2c043823901ea)) (q (w 0x18e1c0807b0402 0x14da080c131139d 0x5e448841598afa 0x2dc4082891083a3) (w 0xc7409b813f0eb2 0x1a7c57a8910845f 0xdb46f3801a8503 0xb5e34288a6857b)))))) (q (q (q (q (q (w 0x2dc217ec68112a1 0xf5c5ac432d820a 0xc745c182410cfe 0x229c49d86af0a06) (w 0x1a1434189511222 0x255434f886d0d02 0x1a1411788a6866b 0x248446083350316)) (q (w 0x62c501894c8317 0x5c3ac418b9242 0x24ea117c013001a 0x182c1b688a70d16) (w 0xbf44a643359766 0x2304490818b066a 0xcd41ed894c85fb 0x255417e88c10316))) (q (q (w 0xb5c4a6418b9242 0xcd6281853685fb 0x123a17ec36b05f9 0x360c0408a45005e) (w 0x118c2f585f1111a 0x4c430c85db0baa 0xdd61bc8a02805f 0x253217ec8c105fa)) (q (w 0x24421c3c3750d0a 0x1e0c017894512de 0xf8412686cf0f56 0x186418e896306c2) (w 0xdd44a681310d3e 0xbc1c388a6805f 0x2e72017c8c105fa 0x7443ac42fd8c8a)))) (q (q (q (w 0x2484140813f026e 0x36cc48841d19182 0x7442bd8575045e 0xaf444641d19242) (w 0x24ea117c92113ee 0x25343418911073e 0x24bc3fa8921045e 0xbc0e882d7045f)) (q (w 0xa0646089210316 0x1a7c3458d511275 0x8bc4538281129a 0x24840c5802f03a2) (w 0x23b44a0402f9182 0x5f20c5c935122e 0x7c46841d18552 0x73c3db422f919e))) (q (q (w 0x7343e0428183ca 0x742154c2811052 0x1541b241d1802a 0xb5e2ba89b0857b) (w 0x1b145cc8cd51c91 0x3e7a1bac6b1142a 0x24921c3cd0b192e 0xe5e44f83938d0a)) (q (w 0x1ac416b8f35142a 0xe9e00f8f88873b 0xe9c48a8505070d 0x1ac450a839d0866) (w 0x38a1c3cf35041e 0x22ac48a895b1a16 0xe5c50a859d074e 0xe1c337869906ea))))) (q (q (q (q (w 0xb5c3588a151e6a 0xdd6089887e81c7 0x21741c3c01f10a9 0xe5e00a800b0022) (w 0xb5c79a80e310e6 0x38c21886c481c7 0x1ac46c389f10d62 0x3de400f88aa81c7)) (q (w 0x3cd448a439d913a 0x7c79a887287b7 0x39246fd442d90b2 0x1704440443587fe) (w 0x10ee62683cd0d92 0x138c21ec4cd1bb9 0x127c24b8ee51b12 0x7c79a80e30876))) (q (q (w 0xd04345839c8877 0x7c210843b127e 0x3c34507439d9e6a 0xe741b38eef079a) (w 0xf6a1cec42d0876 0xf6a21dc39d178e 0x3cda1d3c39d074e 0x383c1b383cd0192)) (q (w 0xe7421d83a7186e 0xe7621689f10412 0x9041838f11086d 0x3a4c1b38c4d079a) (w 0xe9e1b38e110d7a 0x227c1edc68b1239 0x10ee2368536885b 0x110e486868b1139)))) (q (q (q (w 0x113628181791f39 0x82459b87970949 0x2164682844d07a6 0x1112235c01510ba) (w 0x36cc6148c751642 0x38c2818d0502f2 0xe9c2358443085a 0xfa216c0e3073a)) (q (w 0x12dc3648bab07a2 0xfe27784510c62 0x30e41e8c57b17a9 0xe9c48480e3007e) (w 0x352201fc42d073a 0x127c2bd83351a7a 0xcd634f850302f2 0x13342648ddd1b11))) (q (q (w 0x19d40d4448597aa 0x18c436086c90ce6 0xcd42428acb183e 0xe9c235842d007e) (w 0x8dc01fc39d01c6 0xfc42e84348353 0xffa0d4c1a9073a 0x5a19ac6bd1d26)) (q (w 0xd7c2bd842f166e 0x113419281371a7a 0xcd423583bf17be 0x38c0d4869f1a0a) (w 0x6a601f836f073a 0xdbc5018f891229 0x383c09b8e26874f 0xefc1d3831d1496))))))) (q (q (q (q (w 0x6a448488590d3e 0xfe1ce803f06de 0x36ba0d4c57b0875 0x31d470c439d80be) (w 0x5c0068e5b088a 0x144c61c43a78026 0xffe2228449077f 0x1e5c2528017001a)) (q (w 0x83c0718c2b1676 0x359201fc03f06e2 0x1a5c0ac40e38af6 0x5c25283fe82b3) (w 0x2cec1b8c00d0026 0x83c59e82d707ff 0x127416b83be885b 0x181c23043bf888a))) (q (q (w 0x10d6653848b0922 0xb5c1df83d10025 0x14fc0ff8140877f 0x10ee00884a5167a) (w 0xe8c009857b0869 0x31d41df85030892 0xb5c216803f0876 0x11441e68442877f)) (q (w 0x36cc022848b166e 0x2fba21ac47509de 0x1136360843b8cd6 0x18c421d8a150885) (w 0x10d423a844d1b66 0xefe1df8db310aa 0x50221ac017001a 0x15342cc4443800e)))) (q (q (q (w 0x1112235c5390a7a 0x52a242c13f026e 0x2ba00ec14f003a 0xd12057c1b709aa) (w 0x11543ae41b7859e 0x26c2167c68310aa 0x279c19c44a78af2 0x12e619483ad0776)) (q (w 0x50a263ce09084d 0x79457e44c98192 0x134600f890a8997 0x13561bd8ab51d7d) (w 0x11cc11282290bc9 0x2272270c85d0d36 0x2762273c89f003e 0x1a2c42844e98c0a))) (q (q (w 0xe143d6833a89e7 0x14461118011044e 0x54005801109e6 0x149e344887689e7) (w 0x149a279c4f310e5 0x219430285c50c4a 0x2144114822309e6 0x2c00888730a22)) (q (w 0x14463ee84f3802a 0x1b3a293c62519e9 0x17ec270454d87d6 0x1a0443b838709c3) (w 0x21a4008800b002a 0xae3 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,130857387729111),(2,11806488200064943775769),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,8412530502476195242009),(14,10330573015638421454853),(15,139102516093015),(16,7674638256168252850309),(23,7181353014),(26,702640713217089569),(31,139103321989303),(32,36573843362444225194131464),(33,12618144953603694714902),(39,11843381700307326525471),(44,84628054391816724827807751),(46,84628054184646193965113349),(48,136903627546777),(49,6678482549341814923397),(66,1491011),(77,389300641935232441916208542080267184160785),(78,1148544913740587177),(80,62870636662084321626095751),(81,139103590383803),(85,927826745524093071),(86,113260906021007),(87,1004407731942195343),(99,28412155085388391460806675),(101,7342691439533838475398),(102,123709957578897),(106,1148541613997547665),(107,5071174397523272421231499501068471),(113,1013428127551193233),(115,1044962121573073032),(121,11437553330685716389913),(122,55617266207344130883035289),(128,1040449725516931225),(132,7822243731756700311687),(139,14295670931),(141,125354527105048),(143,1139536612759609506),(154,5152348602382944499075917903282326),(166,124826276785102732720005145),(172,1148541614467727558),(181,4464580488032411901977),(183,623979815286658158755778363540),(188,14430150789),(189,9334863232799689334808),(191,123709487833223),(193,981889732597473426),(194,65894242622850079749456006),(196,11806335077677747380245),(197,1134981881210372192),(198,11806208974138932191257),(199,2150098845719558013830939430526982),(211,507587455961990950708201242668),(212,1108009217821393103),(214,1148538315798208669),(216,8227964015537009361036),(218,127557309071495),(219,1396149973036703791),(222,67103463518288104782012566),(227,1139527816062607517),(232,89620802142363),(234,1697904892637011999),(240,194071923327064),(248,1143996227424518168),(267,74357461157846294518292615),(269,84629271876933286239608852),(270,16711983319),(271,548888),(272,572005537026596895),(278,14631444613),(279,1139528366354800704),(280,127557308375089),(281,14905446628855839596585),(283,139103590588585),(290,810742502202318980),(291,1026915284316102788),(292,1026919682362613892),(293,1026919682631049348),(296,89464348038143194538647559),(297,69217792390001096586739844),(298,170982581715006),(301,38386973837479376276873241),(308,609136625549358428175966994566),(309,1035923583082487942),(310,1035927981531652230),(312,1148555359436914878),(314,693275741697957409079974633492),(319,16980590653),(320,711647910324084761),(322,959372835650085017),(323,76472897032373089697472681),(328,6862949995027451101320),(332,9408979023550479835298),(333,1769972931565568044),(336,64381978300462753186365464),(338,16980074677),(339,1139510222869782592),(340,864777999537676313),(341,1112492474403037348),(342,102266259734690),(344,96725429056282854917668884),(346,76473118249173589580570769),(350,74356280566225577106915463),(358,76774648547637019265777790),(359,887289399934484601),(360,1720444882952527919),(363,15101288663),(365,16644735029),(374,1026900988382969977),(378,4685909879624235745311),(382,9076843046387611984070),(384,1044961021927227590),(387,869299743725289634),(390,1720444883154198590),(391,106115355779234),(393,1040435979809628329),(403,15101075615),(405,17114603739),(406,8449568153646822473861),(410,1139516820879220905),(417,19647332212727234408218646),(428,959367887847751827),(429,855785096552431766),(433,828761848849604741),(440,14631420108),(442,38386641791551661135831060),(451,9334710100518767632471),(456,864796144030818462),(457,136353803845685),(459,139102583545977),(460,1044962122311065775),(462,84628054184645643940839441),(463,15369691349),(465,123709689569415),(467,68010121102126211715580006),(468,226507516346456),(479,9335065929423644672132),(480,1148555359436939483),(483,9335165016312028504233),(487,8412562077158187901096),(488,15101255887),(493,125358687567925),(494,1031448573777354916),(504,1720444882952609823),(507,8264965591174996852832),(508,869299742987010207),(509,1148524020670759074),(511,123709689544864),(512,58491711379508817376749658617594191892),(515,4464580491881910820886),(518,8301971694054192439350),(523,1148557009912242335),(524,1144019871287656606),(526,1035950524204638342),(529,215421214167891416913954471967),(530,16712007863),(534,123709488111769),(537,1139537711398584407),(538,76472860107361394691244225),(541,138003139313814),(542,1004419828852318341),(544,11806353092076257116189),(545,6715326495144419672197),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(550,1139540462526840982),(553,112713230590085),(560,1026937276964839556),(563,262474421489161483201370275844),(564,1468220762757849094),(565,628947897159989211547749826710),(573,15369674900),(574,8523395679379461947524),(575,1035945575865442438),(576,837766849014022289),(578,7932987261437885997188),(586,7647042894575060158912772199399479),(588,923326993851793540),(590,932334193106534532),(591,76473007681312884855832728),(592,9408974512256620175567),(593,986377388634980484),(594,119860593524899),(595,15101288607),(596,12986944728738331992096),(597,139102516814029),(601,959382183109361805),(602,1067447680156934276),(604,55617266225352479594782781),(605,76170185763930494244798588),(607,886471457437845055620573159456),(608,11806488200064071442464),(609,869298644079050780),(610,3210026235790281138201),(611,4685896368825488080928),(612,7895918115861831000198),(613,11806208974137992618001),(616,1139533859148005463),(618,7121258459653295325332),(624,15503482966),(627,1139528365549494324),(628,75264081897717705106325636),(633,10939998328),(647,108313439338637),(648,10939727896),(658,9187523500931043066009),(659,139103724937380),(663,12618144956902162227225),(668,122060220711062),(671,123709488226454),(678,1720444884026400823),(681,959367338091946117),(687,307041169708493860410606764060),(690,106390158035981287140098077),(694,1720444883556900943),(696,10939736166),(712,1139536612759666850),(715,125359358943328),(720,314466089898014505589134327839),(725,1116958684728524830),(730,123709957873823),(732,140202833338521),(734,1139547607875887272),(735,1121513417351692441),(740,136354744500320),(764,299612925157436709689281183769),(767,125908377051289),(774,1121531562514907305),(781,38387453493357689371549721),(782,38387195238940657437827097),(783,1108003719927357575),(784,11437553339481809412137),(785,4685909891719199383590),(794,8449626711987856973988),(795,1135037413527748780),(797,959367336615452819),(798,3837386676580274069542),(800,1648386740299874350),(807,1148557008704381135),(810,1144045712428351662),(813,8818611126460476784800),(861,1144052860663316666),(879,140203706269886),(880,7896021713497137275014),(883,11437553313091718209561),(885,1787965337157812228),(886,869298094524981415),(887,1751958533056086060),(888,1823994134176776196),(889,1000352269719158940293994381341),(890,7748447747163028619411),(891,188574767759422),(893,227052842434582),(894,136905774579814),(896,477901681466873220910678270105),(897,1026918033095172228),(900,3449113),(901,2109588490735310590562870363340808),(902,3514649),(903,3547417),(904,1108007568553951367),(905,3514655),(906,3547423),(907,1108009218089869510),(910,257511175503540295367743766536),(911,9408708773487171616928),(912,3547433),(913,32039854998555396720312336),(915,1783483730447679532),(916,1819512527466643500),(918,1176501089039917271056484411686916),(919,11252991316006586122306),(921,3416373),(923,39549238965584192134316546891953938440),(924,720660063086346385),(925,12986944727638752878617),(926,3137847),(929,3547447),(930,140203303493808),(934,3547457),(937,3318087),(938,36573843362444225194147860),(939,14942340130748496445506),(941,14610298737421724516418),(942,1026900988382969956),(943,954852191243387012),(944,864771401797632064),(945,1144034165945630846),(947,1860038329056813078),(949,1396185707835744278),(950,3514711),(951,7933032305682778628231),(952,1724914395572043808),(953,1134987379439861884),(955,118211392823431),(956,3514721),(957,1143994578694602878),(959,15100805265),(960,31133566412661804285370376),(961,3449191),(962,3481959),(966,963850593599782998),(967,13909417045358889328681),(968,123709957988512),(969,819735405523927094),(971,15101190304),(972,127558718603469),(976,1035908187637710950),(977,684627416702812184),(978,1116972980930379896),(979,3137857),(980,4990042272347147856988088550359193),(982,99516071190662),(983,14295400595),(988,11806488200064943783967),(989,657604719426961424),(993,127008022667411),(998,9150242661430939549736),(999,981897982155816976),(1005,1008926177124515936),(1011,824258248953725061),(1012,1008886589873487968),(1019,26296534932603932728623129),(1024,871548175516229443590220685337),(1026,7859182273494592667801),(1030,68915560935102387431063700),(1039,8781695141208258961583),(1045,118211795656857),(1046,711649014467035166),(1055,26599578057754881734942740),(1056,125355600846888),(1057,62870046294216368882516103),(1059,7859195787042723635353),(1061,7932928714643804070023),(1063,84629271876933285769805832),(1065,13208364209366676987945),(1066,116558031536260),(1069,9372008966515296960686),(1071,1139538264174731440),(1073,123709957546129),(1077,8301958157414907936913),(1080,77078282130749907755303060),(1084,1139516819469754525),(1088,139102516707516),(1089,828755250907390102),(1100,9335011874132817518745),(1101,569517405582540486678446145689),(1108,8377249254085287559378848803184665),(1113,9408979012006949871797),(1114,9408979012006949699732),(1121,240188780772721979183956623392),(1125,16711606425),(1133,4685896380920317272089),(1138,117108861206662),(1139,9408663734191356371094),(1140,125908377272456),(1142,125909182619784),(1144,68915560935102388437680265),(1145,1135026966690889852),(1146,1117012568181407864),(1147,1108007568822427798),(1148,959381083127947397),(1149,7268841412844082880644),(1151,16980222140),(1153,1396163717603188767),(1155,8560329705973257527462),(1161,810742502202318997),(1169,103367843486942513972305945),(1182,1720444884026400827),(1191,9076653868811761819798),(1195,14905541226988472623148),(1199,11806208974138932191261),(1200,1008923978503233625),(1201,9076653869361651949718),(1202,6936804533563372576901),(1203,1720444882482815007),(1204,6383316631413488566420),(1205,9371954918370355814558),(1207,127008023158934),(1208,3383639),(1209,3383607),(1210,125908376854661),(1211,154485544902678),(1212,26598655675502555197259796),(1213,1720444883153903647),(1214,140203706269907),(1215,65892360838755939798630540),(1216,232759326963731751916120752148),(1217,139653278580857),(1218,8302039248048467902494),(1219,16846069908),(1221,1396163717401862175),(1222,17114833132),(1223,3383679),(1224,56826191963905616159858828),(1225,117112082702469),(1226,138003004956805),(1229,130306355986532),(1230,16980566252),(1231,15100747921),(1234,139104932896936),(1235,17114833084),(1236,117112082702489),(1237,9150310206077084893214),(1238,17114833125),(1240,1843422),(1241,140204712665269),(1242,194072325898302),(1244,16711999672),(1245,833250051756556328),(1246,106389936675054051826204704),(1247,257522661258232982507327135769),(1248,16711614633),(1249,9408668240540568117398),(1253,9076843046387410722982),(1254,1121498022309003316),(1257,14295908557),(1258,140204713017532),(1261,1720444882952658999),(1262,16711590057),(1263,4685864843627156733983),(1265,959366237774938265),(1266,2039992),(1267,84122639171612),(1268,1112492474403037332),(1270,14295867540),(1272,1843360),(1273,136905774579798),(1274,136904768422071),(1275,16711606441),(1276,1116976830227611700),(1277,16980418748),(1278,139104060145843),(1280,262470492037476332793191841836),(1282,7564052382712339865754),(1283,16711614647),(1284,846777897163399315),(1285,959370087072440467),(1286,136905707823257),(1288,968383332164452484),(1289,631407152995754114171500994708),(1290,139104999710901),(1291,14430150804),(1292,77075810226508334890238102),(1295,7563957791726800871560),(1296,139104999612573),(1297,1148557009710989502),(1298,86321931657268),(1300,127557107761288),(1301,105015844151461),(1302,1108003719927292039),(1305,9334881264245931221140),(1307,1148522920622260386),(1309,6641553030194527731764),(1310,7895931627206777421888),(1311,1031430429688012936),(1313,36573843362462369485029408),(1315,3383655),(1316,1139541563179573456),(1319,77075773324008039138902151),(1320,17114800312),(1321,14698586308),(1322,1144045712428294318),(1323,1071984268623323333),(1324,70126147096801536703266948),(1326,16980566204),(1328,869294244422164616),(1329,7932928714643804045462),(1330,14942159953224739758086),(1331,26598397344524329598238740),(1332,869295894495019144),(1334,1121512867863363608),(1335,1121498015665127448),(1336,2251609936497483573855380341899308),(1337,4685765761687045324832),(1338,828750302903738501),(1339,139103590326429),(1340,1044961022799683748),(1341,711652310518341665),(1342,4686017978110256078873),(1344,1148557009711120606),(1345,572008833883758630),(1346,8449437548707872874653),(1347,1139514621721690274),(1348,623966514704295407736429379608),(1349,103366442377268),(1350,1139538264443338957),(1351,62871706505693199774892168),(1352,74355727132377067642077332),(1353,9224480046622017282231),(1354,2810167),(1355,9297875169613139968124),(1356,572008834085085222),(1357,1044961021927252132),(1358,130857454665901),(1359,28413003779752413337411615),(1360,9298230997419579539660),(1361,15302156409),(1362,1148555905367113890),(1363,7859182273494592520345),(1364,9298230997419579277484),(1366,84628386437713650757320721),(1368,210560637919254),(1369,846777897297813668),(1370,869298644079460514),(1371,851279847053607069),(1372,9224371956382669463709),(1374,106390084249006641569603613),(1375,828761849185280148),(1376,1121499673590669476),(1377,1121500773102297238),(1378,15369609380),(1379,93695551328666361425813529),(1382,139102516584605),(1383,106114214838425),(1384,11806479192865823260701),(1385,163285597749336),(1386,557121078272726585324201902213),(1387,11437373174605322436639),(1388,1148557009711120574),(1389,240188780625143517496624783385),(1390,14905446628856040898589),(1392,62870636653085369849487502),(1393,7674624745369370738828),(1395,138553766936629),(1396,9224480046622218576019),(1397,63475357754257671850197139),(1398,77078245480481431196590214),(1400,11806353092076256960529),(1401,1121531562716111001),(1402,1108007568553975958),(1403,1108009767241474203),(1408,71937838568131166416920721),(1409,1013428127618302111),(1410,118211795779732),(1411,1720444882482896927),(1412,130857454641328),(1413,113260906135695),(1414,963859941059395735),(1415,58337681387915715420618897),(1416,7822122132367738052740),(1417,1139511872942645421),(1418,1139538263033618577),(1419,1013418780964036744),(1421,963857191877664901),(1422,6936754982421794029713),(1423,631419243840446821342454792354),(1424,118210789040275),(1425,9150553435095270719608),(1427,869298644079460476),(1428,9076694401758298259591),(1430,1396172513025007638),(1431,69824827285535),(1432,828754151395762311),(1433,6789217068524942598277),(1434,38387453524891684802379814),(1436,8301863596116719902868),(1437,15101173920),(1438,123709488226464),(1440,1139547607807819828),(1442,136904768397465),(1443,9408708773487305965734),(1444,68009752068147399820951688),(1445,846777897163235461),(1446,16913170553),(1447,314463368375831114154378469384),(1448,139105000005820),(1450,959382182505652377),(1451,9408911461310067622054),(1452,1022420481855627428),(1454,968391031027835033),(1455,130857253478576),(1456,1860056469454905366),(1457,1013430327111630998),(1458,74355727132375417770549383),(1459,8523224525002509566087),(1460,4503148070054836992469201363058833),(1461,9408839382824302059682),(1463,9298023808193663434908),(1464,8449437547608159715461),(1465,9076874545743393079471),(1467,9076626847213997645974),(1468,626473526762809314453939830934),(1469,8523251547150365376687),(1470,8523251547150365401238),(1471,963870386419851397),(1473,77075810226509984157679766),(1474,6936718953624775065733),(1475,628947895979257966596365402260),(1476,1148524020133961878),(1477,8781650092015765151889),(1478,1148544911525945506),(1481,6494006103054195196039),(1483,954848893111279751),(1484,1139516821281816738),(1485,623990997887383082222459519124),(1487,959382179284066437),(1488,623980117149097099099533393950),(1489,127008693616775),(1490,9408947485158747242658),(1491,1148518522441425049),(1492,16980025517),(1495,1720444882482872351),(1496,125355601207437),(1497,16712007895),(1498,136904768676024),(1499,1148541615004549255),(1500,17114833069),(1502,16980287693),(1503,12617996333166656430099),(1504,11806208965891655467037),(1505,70126147105808735958007940),(1506,123708347064456),(1507,15302557817),(1508,950363987329343654),(1509,17114800357),(1510,9335097462319832539309),(1511,15101075613),(1512,138553766936697),(1513,16913301625),(1514,15101313231),(1515,17114603727),(1516,7859263343234412232836),(1517,9371914347487110922366),(1518,15302295673),(1520,40877493286893093070546677368456577159),(1521,4361173682034490242070852326752391),(1522,7047444454062500708488),(1523,846777897163571333),(1524,564557484216872355952596328596),(1525,9335079425378516115624),(1526,7822234725107067043972),(1528,70126147105808735958007961),(1529,7859209291242790887558),(1530,77075699505508196780597405),(1531,959372835784401053),(1532,7859258840735571787910),(1533,127558449922184),(1534,968373436358566035),(1535,125356540370998),(1536,108312969494662),(1537,6789217058628868120709),(1538,869298094457921700),(1539,77078171589914098054824056),(1540,1139510223205400738),(1541,1031424932129742981),(1542,117112082702493),(1543,118211795656861),(1544,74356870862035935812698271),(1545,13208337187766832390185),(1546,8744801651410431770822),(1547,9408978994413287415970),(1548,117111142981785),(1550,123709957972128),(1551,981902380337037398),(1552,6383334645262242160775),(1553,125908376821907),(1554,122060220391559),(1555,136354073288824),(1556,118211594346631),(1557,828762947488784519),(1559,14295908373),(1560,968387732626989206),(1561,959366236432547868),(1562,125908376780947),(1563,1139516820879220884),(1564,119860996194508),(1565,869298094457921684),(1567,1400689309610598431),(1568,1139542110049312935),(1569,999917329071923359),(1570,125354929758238),(1571,9298127387684947132540),(1572,1144031963700273247),(1573,1148545463832150192),(1580,1071986469256954001),(1582,115465402853035462605004832),(1583,122060220457095),(1584,118210788319255),(1586,77075699519013497903227025),(1588,125358687854678),(1590,9408979025199747293346),(1591,138555109081189),(1592,9335119979764321132676),(1594,8043748802220791185540),(1595,7637744768021773295756),(1596,136354743689336),(1597,4624854909797813294788254985568404),(1598,4685909874125201203225),(1599,519972560299795235629690440237428496515116),(1600,129660762420795607546511374),(1602,176475777458198),(1603,38386973832963681350451225),(1604,869299194304913553),(1605,7674633752568625479820),(1606,13208332683068297371689),(1607,117112082899092),(1608,125908376854681),(1609,118211795656837),(1610,127556637565063),(1611,15436906723),(1612,127557309087877),(1613,8560316187478465282246),(1614,16712122552),(1615,255035295425001063863829135382),(1616,959382182505652371),(1617,2040054),(1618,2040023),(1620,127008694296791),(1621,136905708019893),(1622,11437553330685045162015),(1623,7564011834922329342097),(1624,17114833101),(1625,7674633752569565028492),(1626,106389936675052402558369821),(1627,64382089111547529435299997),(1628,17114800360),(1629,1139546510511841465),(1631,74355727132375417971966087),(1632,1612345848116158543),(1633,1013429776952729733),(1635,981886983952621719),(1637,959375034069352613),(1638,123708950970527),(1640,828761847977156741),(1642,16980590821),(1644,29319919527920164950769686),(1645,77078356160925530475372706),(1646,7010591510958125006983),(1647,84628054292732034997731336),(1648,7785255666367503343748),(1649,136905708314808),(1650,6789122482486937452679),(1652,828750302635262087),(1654,136349643218968),(1655,68915560935102388437680260),(1656,120410819035284),(1657,1044961022799421613),(1660,52896666541324006669254792),(1661,1108003720128938134),(1663,140204712665245),(1664,38386973864503724363726880),(1665,67400861462303310816133140),(1666,14430150852),(1667,1148557009912316094),(1668,53198824209243672341971077),(1669,15369674962),(1670,64382089111547529301131412),(1671,140204712976574),(1672,1035925232349929606),(1673,129757943177392),(1674,15101313184),(1675,9408852910117267636248),(1676,139100369043618),(1679,9224480049372071608498),(1680,14295908485),(1681,1139538264443338916),(1682,7268863942938726662278),(1684,693275741697957409080779939857),(1685,84628386437726844896854036),(1686,16711688345),(1687,569519520464782982939780833430),(1688,9334921795542260662431),(1689,140202632265903),(1691,4685936917165254303785),(1692,2398355985748178763798),(1693,14295474309),(1696,11806488200064943972400),(1697,1148541614736162970),(1701,11806208975237504303121),(1702,14295441541),(1703,135255434215631),(1704,16712122597),(1705,1148541613930717359),(1706,123709957595293),(1707,17114832957),(1709,1044962121103302852),(1710,1148557009710604447),(1711,7859141737249454194841),(1712,125908511531156),(1713,65894242622850078675615876),(1714,1013431975841890449),(1715,539803820480350808250998997125),(1716,140202833731774),(1718,135803981701273),(1719,1860034479222349855),(1720,16712122537),(1722,7859159753297432412313),(1723,954848886466486293),(1724,8523251547150365376678),(1725,8818588628804915822788),(1726,125908377288852),(1729,828755250437603476),(1730,1148544911861424294),(1731,139104999710877),(1734,1044962121572974728),(1736,9335097460119869898928),(1738,9335174033409303806120),(1739,9076622342514455814294),(1740,1108003719927685270),(1742,1144019320927789214),(1744,9187325324955051303060),(1745,2089209),(1746,1396185707164459033),(1747,1139542112868139189),(1748,2040039),(1749,16711688373),(1752,864795044384989340),(1753,14430150861),(1754,860289795288826018),(1755,117112082505881),(1756,711647912471830561),(1758,127557241962632),(1760,981897982155882520),(1761,1860034479021023257),(1762,1139548157497426082),(1764,8302016734450324963473),(1765,12618144956902229598230),(1766,15503843494),(1767,4685864843627962032153),(1768,16711606453),(1769,77078245444448234050519202),(1771,1720444884026662999),(1773,74356059178275094828277929),(1774,117111948624005),(1775,140202833338513),(1778,16711983288),(1779,136904567349432),(1780,1860034478551121945),(1781,70124486754712069675851909),(1782,936844939492425863),(1783,8301827550826086908040),(1784,950360688592978068),(1785,5172583969358076896419974768468118),(1786,440756830163169145189180882972),(1789,139101174349986),(1791,6789122482486937550995),(1793,7933059319581075726472),(1795,1013428127618293917),(1796,176480139853886),(1797,4685896368825487982624),(1798,1148548761762848927),(1802,5608377720133963186200),(1803,67704494910301063121977368),(1804,127008694124740),(1805,9297848144166145523836),(1806,8412584591856715931801),(1807,139103590686896),(1808,7121127828872801714200),(1809,76169447894168094276288566),(1810,74357498236005667501957255),(1812,9297992278594801811480),(1813,9408663735840623763606),(1814,15100780697),(1815,9408695262138332397718),(1820,7121289988698641997972),(1821,1035923583082487951),(1822,1107989974287311011),(1823,860288145685758111),(1824,76167972019532010070442038),(1825,15101075609),(1827,129757876101316),(1830,1013408882943582260),(1831,7010591510957722427527),(1832,54709649410832983379918876),(1836,1135030815786934396),(1839,1044961022799356068),(1843,1148557006153883817),(1844,631425892784817696069005861012),(1846,9408979010355534774431),(1847,5756032705080064180249),(1849,101167217795220),(1850,129757473013929),(1853,5608458752490387791896),(1855,102266461036706),(1857,981897982155915292),(1859,6678405983748827086872),(1860,130856984641705),(1861,76471679389622843269824674),(1867,6789226074075533926550),(1873,9150409306713055330424),(1874,9408979025749368823970),(1875,42372976196676532995588376372647837832),(1876,628947895684105556716598509716),(1878,9150598490336890331256),(1881,9150598493085333971064),(1882,9408956492908697215096),(1884,1540340480276619286),(1889,9408956494009484279928),(1891,1044949476048052359),(1892,6641530511650326749316),(1894,1148554255159722080),(1896,1112516666678870180),(1897,609126650177158998776142250116),(1898,1035927981732978822),(1899,574473698252265855907775185030),(1900,9297983259302731743356),(1901,8523220018653901873302),(1902,702645111263600673),(1903,16711491737),(1904,84628054391829918900232212),(1907,15101313229),(1910,123709756670111),(1913,1148557009710866622),(1915,1013416031111340084),(1916,1121502422502916148),(1918,1148557008704118946),(1919,62870636653088118829883534),(1920,1139541012484096206),(1921,1044961022799421573),(1922,74357498236005667501695111),(1925,1148531715977003167),(1927,9408875428115404546150),(1928,9335083931727190958242),(1929,139099899183261),(1934,8264843959344669401113),(1935,139104060399804),(1936,1860056471401144375),(1939,15101190303),(1941,68009751991577410062631048),(1944,1144051210187161700),(1946,16711688375),(1948,154485075001366),(1949,140202833731744),(1951,1445703313302937625),(1952,29319661151891647279530009),(1955,123709756276895),(1959,9224371956382669693087),(1965,65894058146376852752597022),(1967,124809201172684),(1968,7859042646511504793748),(1970,136354743648309),(1971,626455997190742847402220617761),(1974,28413003779731519931842579),(1978,14295474323),(1979,117111143047301),(1982,1044961022799683717),(1983,9150125545296075431961),(1989,1026900988382969909),(1990,1107986675685154966),(1992,15302557749),(1994,67103020796430335752716433),(1995,68009715161141307633746065),(1996,127008962683044),(2002,9335183041157240832120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728370 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x441c3868110ed 0xe1e288800b002a 0x1a1442282cf16a9 0x543c688550a06) (w 0x2d42167c0110016 0xe1c16745958d5e 0x29e2167c7dd0a22 0x8a411183878c0e)) (q (w 0x16663a183488a23 0x166e42283cd1515 0x441138c330675 0xdf42cd42278446) (w 0xe244e0459b908a 0x174e0ff8b028b97 0x10e621c8a2b087d 0x1a3c219860115e5))) (q (q (w 0x178e2bd87108bb7 0x277a2f2c5750e21 0x10141ef45e783a6 0xa321efc39b053a) (w 0x145a202c36904ba 0x1445a3460181f6 0x180e18e83671712 0x1e3230cc12d149d)) (q (w 0xce2318c123025a 0x17bc25f463381fa 0x18fe4f48c9c897f 0xbf2322c5670ead) (w 0xb0c42d42fd88f2 0x145223cc29d056e 0xccc353864d8cde 0x256c457861113ca)))) (q (q (q (w 0xc412446579232 0x2f0a32ec51b08f6 0xb4124860b08aa 0xc47bb42498cba) (w 0x256c19482488cbb 0x181431385c28cbf 0x1a862c488f68cc3 0x92a35fc66f1945)) (q (w 0xc46be824b88f2 0x145e33783290a2e 0x144c19484550495 0x27041448517005a) (w 0x92e6b8866f0d1e 0x1d8a13ac54504e9 0x1a2c4a142898b12 0x195c125865e8a2f))) (q (q (w 0x1a9a125c95b1232 0x246232bc6c50cd6 0x31840a5465f873e 0x10062a481dd0802) (w 0x2c12134cf0504d1 0x197c4c1468f8062 0x3440cb465f8496 0x141c65046e58192)) (q (w 0x11dc034848c8dd3 0x1bfe22a86e88df3 0x257237cc4ff0df1 0x197c494801f0d02) (w 0x143a125c24b1232 0x15d447b450f8582 0x1c662398e188cbf 0x1494392c68b115d))))) (q (q (q (q (w 0x29e42a289430ffa 0x1844355866d13e6 0x1802398c9190496 0xc943bd860188ae) (w 0x140c61481011136 0x360c70182cc8203 0x30a409881010102 0x139414441018a06)) (q (w 0x3dc7638a290432 0x220c6c1847518be 0x380c30a8bdb0ef6 0x363476b40f78102) (w 0xc5c07b800708ae 0x2041498297062a 0x145a07bc1010c2a 0x5940f8851308aa))) (q (q (w 0x1ff448c850317b6 0xd646118bdc8203 0x1804080806d0ef6 0x1ff4494850301ee) (w 0x1cc44ad85490a86 0x3de2ce89190496 0x181c53c86790a25 0x40648c84550496)) (q (w 0x256c3fe83850e49 0x250c07b85430a8a 0x40428b41f18202 0x256c2a487fc8513) (w 0x256a166c3830702 0x1ff41c287258d06 0x22bc16688930036 0x4044a181f10512)))) (q (q (q (w 0x19ac2ab40f781ee 0x14540138bd88203 0x81460c8ce902d2 0x7c60e98d4a804f) (w 0x32144c60b0601 0x1452166cc7508da 0x3932180c55d13ce 0x1cf4656473183f2)) (q (w 0x1cf624d8d668e6b 0x22ba058c2eb0161 0xbdc2f3474f9b46 0x276c3d381f08ea3) (w 0x16741fa89f11476 0x3b7c43e874f0ac2 0x267c3de8731104a 0x1d3c46588948e9f))) (q (q (w 0x368c2f388ae8e9f 0x273417b8731104a 0x1d3c43187bd13ca 0x227a2f3cedf10fa) (w 0x179e2f38731994a 0x201c0f1827f14e5 0x22bc335866f1b6e 0x22844e68da31946)) (q (w 0x93c456889d0bce 0x209213fc6a31376 0xfac1f488af082e 0x7746178a66882f) (w 0x361c45088070a8a 0x328c335866f1976 0x225c1c4887d049e 0x105e08c889d082e)))))) (q (q (q (q (q (w 0x1cee6e187750e75 0x2bd42c482cd0a79 0x1d3e09e85031b66 0xe3c3acc6931945) (w 0x29bc13f88a48ec7 0x9fe6d48763028e 0x3742ac84671245 0x167c25486f7100e)) (q (w 0x105c43c8a67003a 0x37a438287751ece 0x3bdc45085450ad2 0x368c45788a7108a) (w 0x21f46d488a5049e 0x329444f8119115a 0x9fc1c587e11df2 0x1b9c2b98254882f))) (q (q (w 0x227c20b882507ea 0x1f84452824f194a 0x9fc77c838b1b52 0x279443e8da3115e) (w 0x141d6865684ab 0x26ec1c487e1112e 0x1a8c12a861704de 0x166d188af115a)) (q (w 0x1444b8b610e8d 0x209408e89c10712 0x27dc44a8da3115e 0x16652889f04aa) (w 0x19bc4e989851361 0x95430b889d0d4e 0x225a002c0050342 0x3b7c1c487e10c3a)))) (q (q (q (w 0x22546d188af1382 0x227c2ed88a513ee 0x228412a88ad194a 0x1c0834005800a) (w 0x9fe3c185d484ab 0x27d220bc70f0291 0x244a2eac8951df2 0x18e453c8d7d153a)) (q (w 0x1d0c3d886d5113a 0x176e1fa85730dce 0x34544c284510cc1 0x13ec2ed882503fe) (w 0x19b42ea85e70fc2 0x17541278d510cde 0x227c452887d0c22 0x16d20ffc5cb194a))) (q (q (w 0x1d0c6568825130a 0x2a8431c88530f0e 0x19bc27d889d13a6 0x93c0ff86a71146) (w 0x18442e5887d0baa 0x1435e8ca5113e 0x1a0445641ff914a 0x17566d188aa8b6b)) (q (w 0x18e46eb85990f61 0x1ef418c84ff0cce 0x37a43828611155a 0x21f46d488a5049e) (w 0x4642ea88af0712 0xe2c3f085451df2 0xc6645587311156 0x9fe367827f0f55))))) (q (q (q (q (w 0xc6618c89e51155 0x7fa2cccab10da1 0x22ac18c88a11b52 0x3c420ffc5d5115e) (w 0x19fa181c3031732 0x1a6c17e43198a9e 0x153e3138e4685fb 0x15022edc39f17b9)) (q (w 0x2c22a0c13d0d3e 0x7842d240b189ae 0x135e2b785a083c3 0x1b4a2d0c6291c8d) (w 0x139a2d2c56f07de 0x1af400288ab073e 0x1dc67044e7913a 0x18a624b896a8c2f))) (q (q (w 0x2f7232bc6971501 0x1af400288ab09ce 0x19242c6865689cf 0xbf62fa82fc8caf) (w 0x16d2330c9e702bd 0x3ec5cf44e789ce 0x16d634388a281f7 0x176e65285db1155)) (q (w 0x155a12ac00f04a9 0x17e2065c5130196 0x1d0c3b545f987d6 0x302369c6a50f3e) (w 0xba454046d5813e 0x1b9e35786dd1b8a 0x2fc0618201012d 0x1d961f584288ec7)))) (q (q (q (w 0x1da622b848512dd 0x21523b5c98f18b9 0x36d23c1c12d0246 0x1faa3c3c39b0572) (w 0x1e2e48588111c5a 0x250440d8c910ff5 0x1e2e341878b003e 0x1a0c4818b071511)) (q (w 0x1e9e3a38973131e 0x38923bfc2070efd 0x1dca3d5c69d08ee 0x16cc3d58f030dfe) (w 0x1bd23dec5f7122e 0x1bd618e833906a2 0x99440f82e906c9 0x1e6400b42e98d3a))) (q (q (w 0x16cc4838799899e 0xd3419c47bf8a1a 0x5a1a6c31d0736 0x171c2e284b11a9e) (w 0x35c5be832f0737 0x141c33a85b30d3a 0x35e28680d30a16 0x35c1a687bf0bc1)) (q (w 0x33e2d9869d019e 0x1ae448387990bc1 0x16cc18e80cf0cfe 0xccc1cd40d78d3a) (w 0x35c37a80c916fa 0x2bdc1d086b9074a 0x16cc34e80cf0cfe 0x1a0448a40cf863a))))))) (q (q (q (q (q (q (w 0x2b0407887bd01af 0x2f342e282c7067a 0x16cc13282ad0482 0x9960678015063a) (w 0xd8415683331cbd 0x5418e80c905d2 0x1a742d98265019e 0x1714163833c865f)) (q (w 0x1ac400b42c78482 0x35c48b434d951a 0x34c33f834d17f2 0xab45b982e906da) (w 0x1784267832f058e 0x540678265120e 0xc742d9869d001e 0x21542d987aa819f))) (q (q (w 0x9962d98f03019e 0x8941338f03088d 0x16cc34e85e10bbe 0x196424442c7819e) (w 0x3c0c22a84470b86 0x99428882c70f56 0x3caa067c0cf0b66 0x17dc067426589ee)) (q (w 0xb1e35b8b1e819f 0x18d210bc69d042d 0x73c3ff42e98482 0xd360968b66865f) (w 0xc7455f8a19170d 0x1f240e988328737 0xa8607882a0874b 0x123a267c4550b41)))) (q (q (q (w 0x143622384450bf6 0x168622784f10925 0x1d941778e1f178d 0xfac79f45df83b6) (w 0x333447f8c388bc3 0x129c40883d903e6 0x29f42f0882f0bbe 0x129e0a38433003e)) (q (w 0x177e1e689fb178d 0x17860a38433003e 0x1b0231ac221105d 0x193c36c85771e02) (w 0x129c48c86af0d2a 0x10cc6d385e1119e 0x38a253c01f028e 0x16437540e38422))) (q (q (w 0x144455145e180ba 0x189430385c48c9f 0x193e32788588deb 0x2ba3ccc36f1bb5) (w 0x15c427940af85ce 0x15c6098863089e7 0xa82318c57f1885 0x7f47cb42a181fa)) (q (w 0x179628485e483fb 0x304237cc5fb0df1 0x2439e47ab8d3e 0xb1e33982c68e7b) (w 0x3aa23dec5451a51 0x7bc5b447bf9ce6 0xe9e25283a68f83 0x299a1cdce730735))))) (q (q (q (q (w 0xfcc0db47c58232 0xfce2a485f8836f 0x312a0a6c5450299 0x11442a745f989f6) (w 0xf0635a83c08a9f 0x22423e5c64f146d 0x2a822f9c9410be6 0x2e3462547dd94ae)) (q (w 0x32a422883a68fbf 0xe9e2e6871905fa 0x1c6648785f11109 0x25623fac29d16dd) (w 0x1a2c495478b8f16 0x46479a88bc9007 0x202631784b6900f 0x202e1b3830706b9))) (q (q (w 0x1a6c2d985f71395 0x203e07c8e388bef 0x207e34b857d0e21 0x76c1f587710a99) (w 0x20960ef8d4a9047 0x243a422c5011915 0x38243dc4851803e 0x7c442485787de)) (q (w 0x153c479485b9122 0x15fc41d48638d6a 0x21960798da5124e 0x134c31b829d0ca9) (w 0xa241458aa11cea 0x274c27d8da9178a 0xa2630986a70cde 0x1db42b086cb1d72)))) (q (q (q (w 0x245c4e088678e82 0x379457348698232 0x1a144ac8869071e 0x22b443283410842) (w 0x270444848658ff6 0x257443289b090d3 0xe2446f838d1972 0x231c65289270706)) (q (w 0x2244309886906ee 0x62c0ae8d7c8713 0x19bc34589171282 0xe14456859d1946) (w 0x18e4550415d93ca 0x2502432c5b710a6 0x1cfc3c288651a16 0xfac12789d30696))) (q (q (w 0x13ec4ae89490cde 0x368c6d48ca30c22 0xe240ae87fb0232 0x574652892682bb) (w 0x17c0f2870a82bb 0x5760ae891690cb 0x1a2c434ccab0009 0x57446f8d511282)) (q (w 0x115401184e890db 0x250448b818b1afa 0x27941bf88ad0d16 0x1674436866d0cde) (w 0x57446f838904de 0x8c3ac88c68047 0x5764c989168047 0x62e5e98d61122d)))))) (q (q (q (q (q (w 0x264c1218679070d 0xe1e22a86e90ee6 0x245a1c4c5051a15 0x1a14456486d91da) (w 0x21b4024838710df 0x2f4c0118959122e 0x2562024c02312b2 0x21b6011838797a6)) (q (w 0xe2472c86070911 0x245c024886d08aa 0xea64b983a88093 0xc5414743498692) (w 0x15a436e895c90db 0xd1c29483e10ac2 0x1e7c3ca874312e2 0xf7476886730d4a))) (q (q (w 0x93c448823b0c1e 0x2f4c45684550692 0xf7648b89350d0a 0x21b61bd823b10d9) (w 0x1a145e9823b1159 0xd2608c834890eb 0x150c48b8c93124d 0x1c3c3be876a90f3)) (q (w 0x8f414b487b8e0a 0xbae17580be847b 0x1c7243ec0771c35 0x162c36e471d85ee) (w 0x48c720487f8d6a 0x184c6b68af29107 0x2e6c5e9488b922e 0xa1444589590702)))) (q (q (q (w 0x16fc4ac488d922e 0x18cc33e89a89127 0x35f45e9489b922e 0x19f468648a5922e) (w 0x224c44d83c9114a 0x2cca449c917111a 0x231a07dc0fb0cfa 0x33a43b948839106)) (q (w 0x91244dc35919a2 0x3e6403987730dfe 0x17cc22a86f9099e 0x1be644885f11292) (w 0x115443b8bf319e1 0x115437c84928dff 0x245c27f85f30bd6 0x22960168d7c8df3))) (q (q (w 0x11dc47987730a0a 0x21f4249848f09ca 0x153c22a8f991846 0x14144528f98914f) (w 0x245c2a784e511e6 0x1a5443186da914b 0x1c141f0814d12ba 0x33c46387bd0e6e)) (q (w 0x24d40f388a5048a 0x3e6427d84e50cb2 0x17c22a8e47099e 0x1fec2a386f90fa6) (w 0x17c44a48917114e 0x79e2f585f31122 0xc8c35c85051a3d 0xe646a782ad11e6))))) (q (q (q (q (w 0x133c2d988770d3a 0x356c47943998a9e 0x11542a781e70712 0x25242f985eb122e) (w 0x9a20f3c8910be2 0x11cc2d9896f0732 0x249c134c9170d36 0x17cc2f8894903ce)) (q (w 0x245a0f3c8910bd6 0x1c6c13c43998732 0x93424680570df6 0x23ca246cdcd09ca) (w 0x1fec08c848d0712 0x1154453854f0456 0x9a449389171f32 0x79c4488399118e))) (q (q (w 0x23cc37f886e84d3 0x11bc23b89170a9e 0x2c9c602426984d2 0x4bc09287728733) (w 0x79c2a186a4824b 0x18fc1068959126a 0x1e544af83ad1aea 0xbdc4b987d30e8e)) (q (w 0x7241f483430696 0x61c4468891122e 0x150c0ea86a488ef 0x17d413441d583ce) (w 0x26e44ac826997a6 0x42c23b824f1292 0x22344488a971076 0x220c0c38125124e)))) (q (q (q (w 0x1ba4287833c88ef 0x31402587730dc2 0x1f4c17785011bde 0x257c4128429075a) (w 0x25640ea8c85126a 0x11dc0aa8157070a 0x249c44689171122 0x20ec1f481c9024a)) (q (w 0x61c0858883152e 0x1f4c1068738818b 0x22441f487a7104a 0x237c0a38e290652) (w 0x353454b447786fa 0x7e443b8f60891b 0x14144d444cf81fa 0x17ce07e89ec8a1f))) (q (q (w 0x357c55f888d1995 0x3f428d8877004e 0x11da013c9a90cfa 0x20ac49380fd018a) (w 0x25641c0837d11be 0x9c267883b0046 0x8c41589270f16 0x2f4a013c935028e)) (q (w 0x3f428d802708be 0x9e49a802312b2 0x226a22fc24f0c79 0x21f223bc9e301fa) (w 0x58607e81610f5e 0x118c267c22d0915 0x14143ca89710a56 0x115c4c989270d4a)))))))) (q (q (q (q (q (q (q (w 0x55c54b812b10f2 0x79c01381610216 0x11dc1c2895913c6 0x7540c5892682c3) (w 0x237c4ac81611076 0x11dc714837d070a 0x9c07e814713c6 0x11de07e818a82c3)) (q (w 0x5946c1835910f9 0x11dc493452b81fa 0xdf446f802703aa 0x38a41c0838512b2) (w 0x11de41d81470a56 0x220c18e865d1abd 0x58423b8155118e 0x4bc1d68d248c7b))) (q (q (w 0x3214493842716ba 0x42c01380fd03aa 0x4920eac8df07d2 0x49623b8b5d08ae) (w 0x93c3e982f70685 0x26e440d89490402 0x25640928b7f018a 0x3f446f83e903aa)) (q (w 0x554085883b0386 0x18f41a0816108ee 0x298444940c59122 0x54c0aa80fd018a) (w 0x2f4a062c16108ee 0x49607e851b08aa 0x314092888b12b1 0x14ac092c48d018b)))) (q (q (q (w 0x152c2ad864482ab 0x1e743bc81e1137a 0x28020eac5430d4a 0x75426f84dd196a) (w 0x1de457886f307ce 0xec43cf879d0e9a 0x150c52186a50772 0x5541c2895903ce)) (q (w 0x70c013890112a2 0x223444882f71036 0x7dc46f81ed01fa 0x58406281f50fa6) (w 0x9c714852a804f 0x249a013c125028e 0x9e48b80271056 0xba2062c31d14c5))) (q (q (w 0x4343aa412588b6 0x1d3437986f114ca 0x1a943cf870f00ba 0x16c17c415583b6) (w 0x1bc4532872b0082 0x1d940db8add0dde 0x454086874d0e86 0x1b4c3cf83b10772)) (q (w 0x15240f486a507e6 0x21d453c8916821b 0x4540aa810c82c3 0xd0404285490da6) (w 0x45617b870a821b 0x236a0aac5db1139 0x117428d41b78ad2 0x26c4433834683ab))))) (q (q (q (q (w 0x22541c7811907d6 0x175434989e5115e 0x1435e8ca3113a 0x1f8435181ff112e) (w 0xc4424041e18bce 0x7860f087308403 0x2a6a174c6131971 0x22ba124c5130492)) (q (w 0x225c44a81b705d2 0x78445086a303fe 0x5564fb8155113e 0x1d1c3a587790ed5) (w 0x7fe343800483c3 0x228c30284550491 0x5560aa889d03fe 0x2fc4289866f1419))) (q (q (w 0x5543f0860b08aa 0x1644e80050b6a 0x22aa0aac08b15c5 0x302002c00509ce) (w 0x1e411e41ff811a 0x44e089852c847b 0x1e52164c2c90969 0x1294166445b9bd2)) (q (w 0x30c257809688bb 0xf243c382e717ca 0xf3c1874477956a 0xc0e18a83cd0606) (w 0x19f45a88993048d 0x18cc19f8d9d0cee 0x7dc48480fd1132 0xc0c21b8c17087e)))) (q (q (q (w 0xf3e42e837d079a 0x2422240c9fb17d5 0x29c21e7c3cf050a 0xfc425485a30566) (w 0x1ee42d282d1061a 0x1e743a6898f0ef2 0x75c705879f0f2a 0x3cec61c42d187de)) (q (w 0x307a1f8cb3b0656 0x16c43cb84ad0656 0x2ad4002448d931a 0x13ec2fd87de895b) (w 0x13761e68004896b 0x139e1f5824f04fd 0x12ea295c60f10d9 0x21dc55a84d51416))) (q (q (w 0x14ac5e944d586f6 0x7c5e9452b803e 0x94c078844a8a5b 0x14b43078161047a) (w 0xdec00f82fb04b2 0x11c51f41618a56 0x7c0b084d50a5a 0x396424541618a56)) (q (w 0x3304391423d8712 0x168c2b284a90f0a 0x1e743cd805f0ef2 0x15a40ee86a50082) (w 0x904665823d126a 0x2fdc40d890112a2 0x1fec2a3889103ce 0x30ec06d8399004e)))))) (q (q (q (q (q (w 0x11c02a860312ba 0x2f9c3b982671292 0x21dc55a8a0b063a 0x2e82129cbd306ce) (w 0x99e463883b1db2 0x180c4ae825306ea 0x30ec5f380db0ee6 0xd9c43b8ab51416)) (q (w 0x231c5fb881b063a 0x94e01387fb0a8e 0x101a17dc54706e9 0x2f4c19682670ae6) (w 0x2d1c1ad895d0216 0x151c463831d06ce 0x9e2133c0270ff6 0x30d43b9427995a6))) (q (q (w 0xc7406d8bd3065a 0x34221bac8c706ce 0x98c1ba41fb83f6 0x79c46383fd04ce) (w 0x93413c437584a6 0xd661ac877284f3 0x7ec3e9439986ce 0x9e402b805f0732)) (q (w 0x9c3fd88910456 0xb64171826303ce 0x9e607884ba83f7 0x98c13c81fb0675) (w 0xe620fdc367063a 0x20ec17d8e231636 0x99c131837503f6 0x79c2a3825307fa)))) (q (q (q (w 0x2fdc40d80270ff6 0x25620fdc51d118e 0x7ee46381fb1e6a 0x311c13c868f0675) (w 0x94e493831d027e 0xd843df861f04f1 0x140c34f82531712 0xd9c18e81fb124e)) (q (w 0x25dc13a41fb918e 0x2d241fc42538232 0x1f4c41d809f09fa 0x213c0ec81c500ae) (w 0x94c49a89770436 0x7661f088770232 0x71449a817f1075 0x24d210dc14b03ba))) (q (q (w 0xcdc120801b02fe 0x21dc20183f9156a 0x94e49380270ff6 0x20ec08881c512f1) (w 0x1fec0ec83e104a6 0x2d8c4794253804e 0x24d423a853f13a6 0x249c28182530a92)) (q (w 0x40c13c881b03b2 0x94e01387fb01b6 0x574582845519dd 0xa423b42678a06) (w 0x53c3e9805717ca 0xf8443b8977073a 0x4442178b270796 0x9c3fd84c3038a))))) (q (q (q (q (w 0x151c13389268053 0x2afc1fc883b0052 0x224443b83390676 0xa60fd80270ff6) (w 0x8f61238ccb0479 0x23cc38b85750201 0xef4217817d167a 0x274c6ce823d066e)) (q (w 0xd042a48935103e 0x114029810501e2 0x764493813b0a06 0x1fec06d81031036) (w 0xa41298279004e 0x86a080c89103f6 0x249c080813b92ee 0x94c40d81d90216))) (q (q (w 0xa406d810304f2 0x9c3fd889103f6 0x49400d402987c2 0x15fc35089350026) (w 0x4446cc883b07f2 0x36c388813b0216 0xf8401387fb10ee 0x206a080c18b0a3a)) (q (w 0xd1a080c101181e 0x40449381190752 0x4061f080270ff6 0x17942f189d30025) (w 0x15242a38935124e 0x40601387fb0202 0x404092c15d0ee5 0x19c433d867d0642)))) (q (q (q (w 0x7ec0f388910052 0x19f419081248053 0x4041968bd08203 0x178c009410186b2) (w 0x151c50b8926824b 0x4920aec0270ff6 0x84458741258bca 0x1c340a4805f0fa6)) (q (w 0x1a6c4a48ac70e82 0xfd40ae80db024a 0x274c4ae8111038a 0x140c0ac881b1076) (w 0x249c607817f08ea 0x21dc2a48547126a 0x9c3fd889103f6 0x33ba014c1010052))) (q (q (w 0x4ec02b80db11da 0x4440e283f5169e 0x9c3fd817f1076 0x2574607881b000e) (w 0x93c3388503103e 0x7ec448869b1292 0x4ea0acc1010052 0x20ec06d811107ea)) (q (w 0x1c44092857f191e 0x207c40d895d02b2 0x7ec01387fb181e 0x4ee28180290202) (w 0x115438787790801 0x1a943cf879d08ea 0x6c06d81031036 0x9c3fd851d126a))))))) (q (q (q (q (q (q (w 0x4ec49a801b1ac2 0x9c3fd88910a3a 0x406014810103ce 0x252209dc11907b9) (w 0x1fec0f3813b04d2 0x4044938049004e 0x33ca014c1fb0052 0x32ca024c5b30bea)) (q (w 0x2940f781bf0326 0x4ee3218e0c8203 0xe6a0acc01f1219 0x2f4a0aec66f06d6) (w 0x7a469c417d82b2 0x62e2c68c0682ff 0x3ea0e2c8710009 0xdac6af40fb82a6))) (q (q (w 0x1b46724153863a 0x79e3a9846883b3 0x86e1e68303087d 0x20ba11ecdab0009) (w 0x196c4ea42538ad6 0x99e636829915b2 0xf4c134c689122d 0x24242b48adb1022)) (q (w 0x322455687c684eb 0x5341f0882f0e0a 0x15a408c85990442 0x99a13ac90904ea) (w 0x9d448c82690d1a 0x172c42c8885116e 0x145a133c9e506e6 0x14a213ac24b14f2)))) (q (q (q (w 0x4642b487410eda 0x29e401684e884f3 0xb630884551afa 0x24e440382791659) (w 0x19bc0168da9117a 0x1a2c1948ca30cda 0x32e4651866d04ea 0x27941b982670c22)) (q (w 0x222213cc23d0b96 0x19bc01682790d16 0x172c1338ca30cda 0xb41ed823d0652) (w 0x99c651866d0cde 0x329411e85cb0652 0x242410e890c84cf 0x19bc016891c84f3))) (q (q (w 0x9e46518bb30cda 0x15142e5868b0c22 0x99e11e832904ce 0x19b4337802d0fd5) (w 0x8f419487f11aa2 0x1a2c69682670b96 0x32e448c4267847a 0x19b413a42798c22)) (q (w 0x52213acca31972 0xb448541cd839a 0x24ac6a8866d0cde 0x172c4f883290d16) (w 0x3692133c23d04ce 0x10c452e4299987e 0x9a217dc9e51946 0x3544336866f005a))))) (q (q (q (q (w 0xb613382fb0652 0xbec016868915cd 0xb611e85cb04ce 0x122211ec5791571) (w 0x1a14002426788e2 0xbee2c7854084d3 0x1f1a196c3670009 0x151c484435980be)) (q (w 0x11c022835a86e7 0xe6634087fa86eb 0x4dc590865f0599 0xb5c252439d8d3e) (w 0x121d4c5030352 0xf3424043bd96d6 0x112219ac367066a 0xf3628a81170cba))) (q (q (w 0x249c48b81610051 0x1e6426a89168053 0xa434f831d1096 0x7ec48b416186ce) (w 0x14340834102c2 0x7ee01387fa82c3 0x24d21b3c23f101d 0xcd40b043d38d02)) (q (w 0x15243f54161800a 0xff6254855e87bb 0x246a200c851123d 0x1a7c3a7440789a2) (w 0x10fe3428160885f 0x1faa234c1591239 0x162c0de44779196 0x12066e7882e837b)))) (q (q (q (w 0x246225dc0231269 0x12063f589090902 0x1a2425d44c3919e 0x13a65df85e089ab) (w 0x2dea295c68b0009 0x6c00245418822 0x152e55b819e8037 0x23522afc6871179)) (q (w 0x3fc5f645998d0e 0xdb429545a59022 0x158c294452b8d56 0x7560ea800c8b6b) (w 0x23522e5c3e91a71 0x4ac61845d58d16 0xfd40e58d008bb7 0xb43f241cb8ade))) (q (q (w 0x179628285148bc7 0x6fa2f3cda10009 0x2fd20dfc0a5082a 0x10560df81970116) (w 0x13bc27183a30309 0xe8e0068d62830b 0x37c2277c5e50025 0x17d64c981050cba)) (q (w 0x30c05e82bb012d 0x187e0888cde8577 0x33621d1c0130745 0x1231ec5630ab2) (w 0x160c32a43838706 0x1fc14582131d12 0x9546d8841d178a 0x145436289f1032a)))))) (q (q (q (q (q (w 0x2fec3158460832b 0x1c03786c119aa 0x65414384cd08fe 0x1a9c335866d0cde) (w 0x184c76f8da91766 0x130a0cac9dd13ca 0x170414883ab075a 0x19c43358bb31dbe)) (q (w 0x184c5fd80110d4e 0x10640378bc500aa 0xa1e01682e913ee 0xa1c33482830b89) (w 0x118400985790aa2 0x1a9c33684fb13ca 0x184c0378bfb000e 0x19a416f8a548507))) (q (q (w 0xa0c22884b10fba 0x36a40378bfb178a 0xb40ca84fb0c26 0xedc240428385d2) (w 0x8c4ee80051dbe 0x2ecc174802d032a 0x5c2bc88cf0c26 0x195425882a3088a)) (q (w 0x32641458e891a26 0xa0c20e8bc50912 0x13ec01682e91b52 0xa0e3098bb313ca) (w 0x326c5e2828b16bd 0x13ec24b84cd09a6 0xa0e30989e50506 0xb7c14e86371a25)))) (q (q (q (w 0x326c5508a55050f 0xa2c5fd429189f6 0xa2e27d86670fba 0x23b414582870ca9) (w 0x107426689d300de 0x1a9c5d982890cde 0x36a44f281950506 0x26c4016861305d2)) (q (w 0xa0e0ed8e6e832b 0x3d3a143c2010041 0x12144c5090b12 0xdfc002428b8796) (w 0xba61d086ba8547 0x121bfcaed1bb9 0x35d400243a18b7e 0x1066340885a8797))) (q (q (w 0x221a240cbe70009 0x164c7ca44198832 0x133623685da8987 0xb42284c46d0edd) (w 0x11545f842d18ade 0x16fe2fd85f88aa3 0x106620c839f1081 0x122e0cc0f0009)) (q (w 0x1a1c44445c58206 0x17e656180048bb7 0x152a190c3210009 0x104c43f41038206) (w 0x16462c88bc68a97 0x93c1a4463f90b2 0x2f1c08f80048693 0x1faa08fc8590d0a))))) (q (q (q (q (w 0x19164b083731c86 0x399c69886351231 0x191442c8685000a 0xc9c20346358a3a) (w 0x14743528795029a 0x5362a38221105e 0x233c2a685d108b5 0x5ac3ca898f029a)) (q (w 0x53648785470d4a 0x39fc05183c504d1 0x147430e84071c3e 0x5ac31a88ce82d7) (w 0x53438c85ed08d2 0x53642c851d121e 0x10ca0b5c4a7080d 0x9a60a3814d0bbe))) (q (q (w 0x1d043b6852f02d5 0x9a446783eb068e 0x5360a681190a3a 0x2b820b5c37d0009) (w 0x9a640885a5013e 0x12193c4f71b91 0x4bc4b74347954e 0xf561ea800486fb)) (q (w 0x1211fc23f0009 0xe140024235846a 0xcde19b8004870b 0x1219dc33b0009) (w 0x258c002436386c6 0xce619c80048867 0x121b6c36d0009 0x3f400243c98792)))) (q (q (q (w 0xcf619e800481fb 0x1219fc33f0009 0x2594002445b9322 0x41e1948106894f) (w 0x1207fc0ff0009 0x3a400240ed81da 0x3c6078800481d3 0x1207cc0f90009)) (q (w 0x41400243318662 0xcce1998004820b 0x121bdc37b0009 0x8e400243818702) (w 0xda61b480048473 0x121b5c36b0009 0xc7c002431d863a 0xf0e1e18004863f))) (q (q (w 0x121e2c3c50009 0x904002423b8476 0x90e12180048483 0xe3a2a6c9950009) (w 0xca4122438f8652 0xf661ec8004848b 0x121ebc3d70009 0x28cc00245d19352)) (q (w 0x17b655980048bbf 0x1231acac10009 0x2adc00246459522 0x196e5c480048cb3) (w 0x12334cb4b0009 0x2d54002466d974e 0x1a5658980048d1f 0x1234ecabf0009))))))))) (q (q (q (q (q (q (q (q (w 0x2a1c002416f82de 0x1b4e5c180048d77 0x12370cb770009 0x2d6400246ef96e2) (w 0x1be660680048de7 0x1237dcbfd0009 0x23c400246ff8fce 0x1c5e61b80048e17)) (q (w 0x1238cc9930009 0x3104002472b9366 0x1cde65b80048e63 0x1239ccc330009) (w 0x4d4002474f99b6 0x1d4e5f48004826b 0x123aacc7b0009 0x1c7c002476b99a2))) (q (q (w 0x17fe2ff80048e3f 0x123b7ca850009 0x2854002478b9442 0x18603080048f33) (w 0x123cdc7ad0009 0x357c00247a79bd6 0x1ebe40680048f5b 0x123dcc32914b1)) (q (w 0x20ac00247d39926 0x1f8663280048fbf 0x123f3cba90009 0x29dc002480797f2) (w 0x14962928004901b 0x12142c2850009 0x2b34002480f9806 0x154e2a98004903f)))) (q (q (q (w 0x12155c2ab0009 0x302c002482b9b2e 0x212e4a780049083 0x12427cb790009) (w 0x38ac002485b9c3a 0x1efe3df800490bb 0x12431cb7d0009 0x39a400248679cda)) (q (w 0x21be743800490db 0x12438cbf50009 0x284c00248759412 0x21f6728800490f3) (w 0x12441c9e90009 0x71c00240f581ea 0x221e5a28004838f 0x12445c3291b29))) (q (q (w 0x22cc002488d9e06 0x201640280049127 0x121e3c3c70009 0x302400245bd8b7a) (w 0xc4e1898004912b 0x127a0bdc32902f5 0x211c002449f8652 0xa9e1538004908f)) (q (w 0x12152c2a50009 0x18c00248979a32 0x12e625c800480c7 0x1244ccdd10009) (w 0xca47644227844e 0x227671c80049137 0x12319c6330009 0x18640024117822e))))) (q (q (q (q (w 0x101620280048c33 0x12374c6e90009 0x180c002489f9416 0xe6e1cd80048c07) (w 0x952150c2a10009 0x33c00242558652 0x143e2878004819f 0x12405c80b0009)) (q (w 0x9c00240c5818a 0x9261948248804f 0x120a9c1530009 0x86c00241fb83f6) (w 0xf3e1e780048437 0x12014c0290009 0xd9c002415d82ba 0x3ee07d800486cf))) (q (q (w 0x122d2c5a50009 0xc0c00243cd879a 0xcd619a80048607 0x122f9c5f30009) (w 0x105400240498092 0x17d62fa8004882b 0x12194c3290aa1 0x9a400241038206)) (q (w 0x24546d4890e800b 0x4c0068f5a84d3 0x228600f882e8aa3 0x1fc4528868b0545) (w 0x21c2151c68d1aa2 0xc4a451c659163a 0xf0c19e431390f2 0x6fc32c43c3863e)))) (q (q (q (w 0x93c53941bf882a 0x25c438484e8882b 0x255a274c7470e92 0x1d6c27484411782) (w 0x15142b481e30eae 0x3db22adc55b0ab2 0x1c9c02c86eb14ca 0x130402e83e512ae)) (q (w 0x78443d84411782 0x15142b481e30ab6 0x15942548c7e80bb 0x1c3c43d898f0efa) (w 0x156e2608bc10e0a 0x251a06ec0dd1ed9 0x1c8c1f084bf1a1e 0x24fc1d684cb0882))) (q (q (w 0x23f44a689ad134e 0x168c25485590a8a 0x256c55e89590b3e 0x1c3c2ad8a470efa) (w 0x253427485e10e0a 0x11062a280dd11fa 0xe7600a8db30739 0x5e468283a90889)) (q (w 0xe742818c290d3e 0x32c00b439d9b66 0x41c29f8539002a 0x140c3358d211136) (w 0x1a0c3d240cb9b66 0x197c22e853c8753 0x4960d481250282 0x74425285750aad)))))) (q (q (q (q (q (w 0x19ac0a084450a7e 0x2d8c0094141824a 0x26c20e8c4750a7e 0x50422ec1d10a6a) (w 0x140c0928d210a26 0x23da0a0cdb3073a 0x14fc00b85750196 0x36cc00781170192)) (q (w 0x11d62bf89b08197 0x742065c0cb0282 0xb3c2898445025e 0x140c0a38d4d01d6) (w 0x36cc22e40eb9b66 0x170469d839f1f16 0x50607580cb01de 0x50409284fb1c0d))) (q (q (w 0x140c07580cb01de 0x140c28a8db3073a 0x3ae0f98c1c8197 0x3be484814d1699) (w 0x27920a0c14d122d 0x222c6a841d1870a 0x74448a8edf1f22 0xe0419f41d1922a)) (q (w 0x137431f439d81f2 0x1ad42c386d8873f 0xc84092445d8d2e 0xcea092c6710cfa) (w 0x181c2e144bf8ce2 0x34e2228c4510c4e 0x115412443b5876a 0x13a6484860b0493)))) (q (q (q (w 0x1a9a29ac47b1211 0x14d46f283331da2 0x14d648484550c16 0x242229ec02d11a1) (w 0x24941ed8edf0742 0x156601689248aaf 0xe122adc3eb04fd 0x24942ab8de509d2)) (q (w 0x2422274c9251dbe 0xf3c5e985578bfe 0x26b449343cf89d2 0x15643418681123a) (w 0xe4a2b2c8d10ab3 0x31a44924393805a 0x144430b88e88c4f 0x181c19446179846))) (q (q (w 0x19bc5068c268653 0x1a1419486170a0a 0x199a194cd0b0bfe 0x41a2d7c5af0172) (w 0x146c33c85071efa 0x181c19484550a26 0x1bc6de80128bff 0x14143dc844908a2)) (q (w 0x144c4ba8f750cf2 0x17fc30384550a22 0x4c27282668bff 0x1444224851284cf) (w 0x185e22a85ff0dd2 0x99e13384f10369 0x13c644686790e31 0x13c422a82670c2d))))) (q (q (q (q (w 0x115452986070bfe 0x141c28283a284cf 0xaf602982bc8747 0x1b6a1a4c5f10691) (w 0x25c46e544f1946e 0x185e3578ea48bff 0x31da11fc23f0679 0x1dc231fc7e1010e)) (q (w 0x145236dcb0707de 0x19bc375c6c50662 0x2794651838f0cd6 0x1c8e20c888f005a) (w 0x1d5e20c89a5111d 0x1a4c391868b0741 0x223c3ab88891946 0x176c44843a18832))) (q (q (w 0x67a1d0c2670742 0xb3220cc08701fe 0xcf2243c487096e 0xf6436442438486) (w 0xe861d08884896f 0x169a2edc0cb1231 0x176e27d85db0afa 0x1a2c4a18f310491)) (q (w 0x7c4ad81950b7a 0x9262ed89291232 0x19bc283837f0891 0x12ac4f689d304aa) (w 0x2e641958d5311ea 0x269c67f872b1dfa 0xb4357891510e6 0x7c08f4255828e)))) (q (q (q (w 0x176c12482550ab2 0x1fac10783f08493 0x1fb451e848c84ab 0x10842ce8255003e) (w 0xcae2be89b084ab 0xa8e12a82a30ff1 0x83c766838b14a1 0x167419582550546)) (q (w 0x95472187fc84ab 0xb43fc42498492 0x390c3f687eb003e 0x32c21687ea84ab) (w 0xb5c21a425584aa 0x122c30a80828547 0x38c1df8461001e 0xa8c271846d182a))) (q (q (w 0x24221432b8196 0x25cc6d2882e8013 0x124402b81490e0a 0x5261e3860f1aee) (w 0x20c24585bb0921 0x3c28581a90292 0x82400483bf0656 0x38c2e9810b0386)) (q (w 0x11b4271853f167a 0x9241a0862b0546 0x260658255028e 0x137421886a905b5) (w 0xa8c59d86c9133a 0x26065800907a2 0x954124814d1211 0xb448a40e38012))))))) (q (q (q (q (q (q (w 0x105a071c0e30217 0x1b443e887b100be 0x1e5c2b983f50422 0x23d42d58f7f0232) (w 0x924210859d124a 0x113c358800904aa 0x19ac43484dd1102 0x19d428a80db0d7a)) (q (w 0x5261d080e30f32 0x240a4801f18d1 0x38c26e888108aa 0x3a2426980128293) (w 0xa9c18a84451362 0x1ac42a6844f0292 0x137408b87991102 0x127a0a4c0e30842))) (q (q (w 0x7c7b2414d8712 0x38c004802d0726 0x10f408340098292 0x141c0c28bd51b0e) (w 0xe2423d814d0cea 0x52400485111a16 0x2612a814701c6 0x1b0a071c57511e9)) (q (w 0x27c2083cb5118e2 0x23ec0ae414983f2 0x3f42e8865d0a36 0x3c843a3414d82a6) (w 0xfac69c84270a42 0x21d424087a4830b 0xc744398e970cb2 0x1bfa0d4c3691c9e)))) (q (q (q (w 0x6a60d48ea301fe 0xc7434c887906b9 0x82600f87ea83f3 0xa8450b42498732) (w 0x30a212ac2490fda 0x9243f682550a06 0x1c23081b484ab 0x169c3158c15083a)) (q (w 0x19ac27d8da90d82 0x9bc4d286110d4e 0x1a9c335866f0dd6 0x184448e868b13ca) (w 0xe82151c26f134a 0xa8e15182a7832a 0x1a9c3568693071d 0xcae137861105b7))) (q (q (w 0xdfe35184e90842 0x13a43f685350035 0xdfc151891b0d46 0x184c1c186ac8547) (w 0xf6c151837f8742 0x242415183a1046e 0x99c48442378a7a 0x24a21c4cc690547)) (q (w 0xa5c1d0438b8aca 0xe4e145833e852f 0xe821ccc4dd0671 0xc8419d423b8476) (w 0xf241b343bf81d2 0xf1e270850c86cf 0x13743ef859b0b21 0xf463408027079e))))) (q (q (q (q (w 0x24521edc7df1229 0x4c441543f184ce 0xf441ed83ce882f 0xeae18f83aa87a3) (w 0xf3e1e7806107a1 0xd1c1e8cce910a9 0x1c040fb83670642 0x201444e822302d6)) (q (w 0x5ac0fb870307a2 0xc543804347913a 0x2274111816b046a 0x1c0418f830e86cf) (w 0x5ac1a382410672 0x37fc1b3889d0446 0x5a2187c16b03ee 0x5ac0fb830f0cd2))) (q (q (w 0xc3e33b833883ef 0x24521a3c16b14a1 0x5ac2f383678c66 0x19f42e8891487a3) (w 0x9a1a3c34707a2 0x94c48543d18d02 0x220c3a783d084a7 0xd1c44e822302d6)) (q (w 0xf6e30683a0868f 0x10b641982211175 0x20e440c855d0395 0x10b449b41cb918a) (w 0x1cd44bd442d879e 0xa14126882f116e 0x7dc21683cf159e 0x88445b4431868e)))) (q (q (q (w 0x1a040e54435905e 0x10c421a832910b6 0xd1c69681f7085a 0xd1c44e824b079e) (w 0xc740b083668397 0x34b40b581cb02c3 0x5860b581608397 0x20643e884df0135)) (q (w 0x1c5418082af09ae 0x332c0e182030416 0x211c1e587b10cfa 0xfd408e8285100a) (w 0x20e4462891512ce 0x150c62480f7129a 0x14740b58147043e 0x26e6968161079e))) (q (q (w 0x24dc4198b2f1175 0x22740e581610136 0xd1c69681f7079e 0x1c641cf89148137) (w 0x107c3768acf020e 0xe6421b867d063e 0x26c01383030e2e 0x5ac1878d2d03ee)) (q (w 0x26e1a3889d0446 0x83c21c831f0671 0x26e0b5889d0136 0x41e04d84dd07a1) (w 0x24fa0b0c2671215 0x5ae48a868704ce 0x26c26e8027020e 0x11dc48a4027805a)))))) (q (q (q (q (q (w 0x27e41cf83d08137 0x9e01380fd1a5a 0x22f2035c06b0741 0xa4c1d041078652) (w 0x7de53483a08397 0x80e28e87c3078d 0x24aa105c40707a5 0x32043a0420f82c2)) (q (w 0x88e2b5898b023a 0x1962142cfa50d89 0xc7471e835d04ae 0x1c405d429386d2) (w 0x48c171882d010e 0xa4c3d4835d025a 0x19643e586d30603 0x19b434c831d07aa))) (q (q (w 0x18cc417430386d6 0x1edc1b5831d0606 0x28dc18043038cda 0x179c34e839b0cb2) (w 0x1edc51283031072 0xd04336836b10fa 0xb3c34c86cb063a 0xb6427c80c08603)) (q (w 0x1fac181c103014a 0x6f42618dc1011a 0xb3c34c831d06ca 0x194c0ea43478826) (w 0x7521b3c1ad1602 0x7563f581ad0c7e 0x4e4099886f0f46 0x29ec3d98edd068e)))) (q (q (q (w 0x78c0eb81eb0602 0xc0621082cf0386 0x4cc09c8d3b0f45 0xdb452843478fd6) (w 0x3d1c66180d48733 0xd1c3eb81df0f66 0x70c09c81330f46 0xd9206ac3010fde)) (q (w 0x104c06a884b1a5e 0x1a640e1831d0b0a 0x7fa06ac3010fde 0x16046e081ff89ee) (w 0xb9417186df0aee 0xc741b28d1104d6 0xdb41b043478d32 0x1044340826b0ff2))) (q (q (w 0x1f5c34c831d068e 0xdb415b8be0868f 0xf5404587f90c6a 0x1a6418e8a370d02) (w 0x22c1888b92878f 0x140454780128797 0xab41d581771ad2 0x98c32c83cb154a)) (q (w 0xf1c1b28047009a 0xb3c34c831d068e 0x13ac27741778fae 0x374a132c2650186) (w 0x2edc14e82df0aaa 0x13dc081819912fe 0x2de2e2800f016e 0x2f40468bb70199))))) (q (q (q (q (w 0x2de2e28265016e 0xb3c02580450fd6 0x74c3d981770fae 0x1f640e486cb1c2a) (w 0x70c18087ef01aa 0xd1e1ea8b1c84cb 0x1faa1e3c5010179 0x21c1e5c7a31eea)) (q (w 0x1cc1e543c7878e 0x37021e3c7ef078e 0x2a635a8aa50152 0x2c6c39e857d1ba6) (w 0x2a468b8dd28797 0xf2c3d180d110d6 0x21bc1a383c70162 0xb3c0e1817704ca))) (q (q (w 0xc043658e150fde 0x74c3d981c90fae 0xeaa054c0d50fb2 0xc3c15687a301a2) (w 0xa4c12b8347094e 0x21bc43c81f90866 0x2c61b487d70d32 0x28dc18482350809)) (q (w 0x2c412e806706ba 0x74c3d980a906d2 0xc7406a87d90392 0x2a616786990386) (w 0x3d440881c9105d 0xc7414e82350f5a 0x203c41640b186d6 0x18640e181c901ab)))) (q (q (q (w 0x19b405886d30246 0x5de05482cf06d6 0x37ba031c0631021 0x1fa424e83171616) (w 0x154c03141f980f6 0xd74091817703f2 0xc740588a370da6 0x19b418082cf0d32)) (q (w 0x18e054861906d6 0x3a9c1aa82931021 0x154c03a839d02be 0x70c18e80f90472) (w 0x20b2058c36b0d32 0xe6a0bbc7bb03a6 0x48c074869906d6 0x19b421080b102ee))) (q (q (w 0x7243db40b18c32 0x18c058817783be 0x18e054866d059e 0x20ac42e8b3104d5) (w 0x352058c36b0d32 0x1edc058812d0246 0x19b40e181df0392 0x35603180a906d6)) (q (w 0x4b40918a751059 0xdac33687ff0162 0x23ec60c87828163 0x7e6091812d0032) (w 0x7e440780fb0f8d 0x9961b589e702d2 0x35405881d3059e 0x2c605481c300c6)))))))) (q (q (q (q (q (q (q (w 0x217413580470cc1 0x18c06a80b11056 0x1a640e180a906d6 0x212c0528e3a80c7) (w 0x37d42c284130382 0xc741a082830ffe 0x73c34c86cb0386 0x1542054c06303b6)) (q (w 0x1b7c2bb858103fe 0x344420882e305ca 0x2c618e8df304d6 0x70c06ac103105d) (w 0x208451b808b0822 0x2c47178281039e 0x2a46f982810386 0x2c603181cf063a))) (q (q (w 0x28dc208808b01a9 0x35618e8df31042 0x13405bc0b7105d 0x2c406a8365008e) (w 0xc746f982811042 0x18c0e786990386 0x3b441640b18152 0x1b4c43c825d06c6)) (q (w 0x212c4e18f8d06c2 0xc7405480b106d2 0x2a603181cf0d32 0x1f6c04683031215) (w 0x104c47381bd0986 0x205443087c91066 0x7940e1831d0152 0x18c0ed81cf03d2)))) (q (q (q (w 0x29403980ba8153 0x21c09c8d1104d6 0x1f841b340b187ee 0x196411f40bb81fe) (w 0x2c448580bb10e2 0xfdc07f8861063a 0xda414984a68163 0x20cc1fb84130162)) (q (w 0x2c634c88150f92 0x3205dcddf0f75 0x16146b480eb10fe 0x104c09c81330176) (w 0x76c05480b10d32 0x18c0f281e9039e 0x16046b2400d8386 0x34c4358d430aa2))) (q (q (w 0x2c6c41684c901a2 0x12c02280b68177 0x20ba025c8210176 0xa0402580b78b82) (w 0x76c05480b1001a 0x51c0f281e9039e 0x1692006c1c300c6 0x377c3ff404b8e72)) (q (w 0x2a4058800d0506 0x7940f481cf03b6 0x4ea006c1c300c6 0x2a600680638b0a) (w 0xc3c663829f09e1 0x3d432c8bb1032e 0xdac2798a250a82 0x33c2e68699063a))))) (q (q (q (q (w 0x24c27a88088163 0xf546638bb7140a 0x19cc51b840b0db2 0x14402985e916ae) (w 0xf040588b0d0286 0x3434c81c30c86 0x1e9c37f40538152 0x36142fe82291da6)) (q (w 0xda434c831d013a 0x14e006805304be 0x28dc32c8969067d 0xcfa049c34f0822) (w 0x150432c86e51762 0x32418980cf063a 0x307400b409d802a 0x1b8c35a82c708de))) (q (q (w 0x39ec3ec40b1802a 0x160400b886b0552 0x196432880b10aee 0x2741a8875507aa) (w 0x48c06883130126 0xc7402980150192 0x33c34c81c30842 0x1f62029c0a9001a)) (q (w 0x1f5a049c1db0392 0x99204ec093065e 0x2740e181c903a6 0x1eda058c0a900a6) (w 0x21f441681df101e 0x2c205dc09d0386 0xd3409180bb09e6 0xd04029809d06d6)))) (q (q (q (w 0x342e686cb063a 0x194436f40538152 0x3852058c4190cb2 0x73c05dc7f90d02) (w 0x24c0068da90d96 0x24e05480530262 0x3fc1a38a370161 0x1f64410882d0502)) (q (w 0x4dc09f809d0126 0x2a402981310afa 0x1fba029c00d0386 0x24e53d8833039e) (w 0x18fc14384f90fb5 0x9c40df86b7035e 0x3fc48581ad0362 0x1f2443083f7010e))) (q (q (w 0x104c0e181e503d2 0x2a600680530126 0x385c0f581d50f65 0x2a416787a310de) (w 0x68420982170266 0x70c18e83410126 0x61c029800d0d96 0xc4c32c87528153)) (q (w 0xdac2798a250a82 0x17340e1831d0152 0x1ffa054c00d019e 0x2052058c1e303ae) (w 0x19b40588e170392 0x14c3658341028e 0x3c743f740b18152 0x2a405880c99dba)))))) (q (q (q (q (q (w 0x18c064405380a6 0xa02054c00d013a 0x2ec00680630efe 0x61c0068da90d96) (w 0x228c3d940638152 0x61c3f7886f03d6 0x32ba058c0930386 0x1f6c22d87e901fe)) (q (w 0x7a43e484c30116 0x21c432c80b103ca 0x3b6c47381bd044a 0x18c0498413042e) (w 0x14c0e1831d0152 0x28940b14063801a 0x72441640a986d6 0x2c607c80e90032))) (q (q (w 0xdac1a680a90736 0x3402980630cda 0x70c210831d0d32 0x77c03887b6801b) (w 0x1ed2029c7ff105a 0x7240e9801900e2 0x33a40b4812300a6 0x204200cc1c302c6)) (q (w 0x4240b3806502ee 0x70c00c80fd0162 0x70c615401986d6 0x1e6c59c405386d6) (w 0x661b5801900a6 0x64512836b1671 0xdd434e8e3e80a7 0x74c4174063863a)))) (q (q (q (w 0x70c0b140658f8e 0x64512836b0153 0x1c407d80648163 0xb3c1b580b103f2) (w 0x14c00c8187028e 0x6451281c302d2 0x75c416401986d6 0x36e41d240538fd2)) (q (w 0x48c029880f00cb 0xdac0e18129025a 0x77c40a40538032 0x20ac07a80350f92) (w 0x57c0388025097e 0xb3c1b581c301f2 0xd60298019028e 0x5740318aeb0fd1))) (q (q (w 0xb3c1b58a2502be 0x1a4c3df4063828e 0x2c603e815e80e3 0x20540ef87c906d6) (w 0x70c029803500c6 0x242a01ac0190842 0x64419803501fa 0x2a40f189e6806b)) (q (w 0xd61b58053006a 0x19440a8a250161 0xd40d081c903ae 0x70c1b5801900a6) (w 0x1fb42e087ea8033 0xd60e780190492 0x1a0441d81c7105d 0x4e466e4035806a))))) (q (q (q (q (w 0x146425f840f1802 0x171411387370c76 0x14e3378187063a 0xd402985df1699) (w 0x19609c85a480c7 0x210a054c2490fd9 0x6e4009819109ee 0x8f41ab804703fa)) (q (w 0x2c604f866f0cd6 0xaac51583270009 0xd6c71f840907aa 0x440f287c70162) (w 0x18c03285a50152 0x19bc34f823d00a6 0x61c00c81c30cd6 0x2d944214005806a))) (q (q (w 0x22c22d88550272 0x14e18e836307aa 0x21c3348ad5032d 0x18c659865880c7) (w 0x4cc2d28855010e 0x14c71f84330272 0x210a029c18710b2 0x140402940b1808e)) (q (w 0x1401a81c30f8e 0x14e00c80a903ca 0xcec32281390799 0xc7402985c5044e) (w 0x14e0028035030e 0x38fc1b18ed30a71 0x15fc37d8f8d0866 0xd40028053027a)))) (q (q (q (w 0x7a43e44005863a 0x7ac3f740358f66 0xc445f1405383ca 0x242a05dc31d0f46) (w 0xd8c04580bb03d2 0x10cc3708e3f0e6e 0x1a7c09e86fb1f1a 0xd404981c3063a)) (q (w 0x2ee00c800500a6 0x2ec05481e90415 0x2e4a002c0050032 0x22c3f486351456) (w 0x102407f80ed0cb2 0x1c41b086e11c7e 0x218449986930bf2 0x1c0c31a40bb863a))) (q (q (w 0x1dbc0458c211726 0x38fc07f886f0cb2 0x17e403883610dc2 0x7a416787f90d26) (w 0x340e1831d0176 0xd40498005030e 0xd7205dc01900a6 0x38fc32c802519f2)) (q (w 0x1a7419c833b010e 0x21bc3d18693004b 0x61c18e82cf0ff2 0x1a4c07f802481a3) (w 0x7a4430893307ee 0x2ec09c813301a2 0xc740498053006a 0x9600280190386))))))) (q (q (q (q (w 0x8605284fd0041 0xb6401089e51d45 0x21c38580bc8127 0x3ab40d480ff0dde) (w 0x19ac349823d1d46 0x294049835d1792 0x18a043c31d081e 0x1cdc32c875f01fe)) (q (w 0x18e0998139063a 0x21c03189e510e5 0x20e40e787f880c7 0x9403189e5010f) (w 0x18e00c80050386 0x1400c89e50ff1 0x7944f287d08127 0x18e00280630126))) (q (q (w 0x1f4403885c50f8d 0x18c002800d03ca 0x1c42e284768177 0x6400680bb0ff2) (w 0x2c2038c063000a 0x338c13581351762 0x196431a850113ee 0x1a4c7c683610dc2)) (q (w 0x70c210831d1b52 0x1c40318025001a 0x3acc04688428163 0x55471f87c106ea) (w 0x2ee2808873013e 0x8f4659808d11e9 0x6a4335866f04d6 0x10cc431835b03fa)))) (q (w 0x1e9205ec0bb0a02 0x38fc32c836310ea 0x21cc05d80bd081e 0x24c0e780b11072) (w 0x14012806300e2 0x58386 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,130857387729111),(2,6789226064172949078049),(4,139103321989175),(6,1148518514655920161),(9,119860593524871),(11,119860593524883),(12,824242848810827809),(13,8412152194057900466201),(14,10330573015638421454853),(15,139102516093015),(16,68008571395454743230947461),(17,138555177050236),(19,12953264180),(20,76170222711481077169332276),(22,2040001),(23,7181353014),(26,8264825971334438985744),(31,139103321989303),(32,36573843362444225194131464),(33,12618144953603694714902),(36,127008962355252),(37,81922609283100),(39,11843381700307326525471),(41,1008889883777048593),(44,84628054391816724827807751),(46,172881056634404904272801227475779668123673),(48,136903627317300),(50,64079820664061687834771484),(53,84121834545192),(66,1491011),(67,9150296712871999447073),(77,116560514449432),(78,711654513232584737),(80,62870636662084321626095751),(81,139103590383803),(84,117657945710616),(85,927826745524093071),(86,113260906021007),(87,122608365469839),(91,968360791839768606),(98,7932928714642998607924),(99,28412155085388391460806675),(100,1008892088639037473),(101,15101255893),(102,123709957578897),(103,127008962437172),(107,16644735101),(110,28413003779731520200318995),(113,74961702855361106359713912),(115,1044962121573073032),(116,84122639949876),(118,86321663205428),(119,7896161296495799623705),(120,117107988783156),(121,11437553330685716389913),(122,55617007907890002828402740),(123,139646433239129),(125,64382088985431893978685492),(126,117108257234996),(127,86321663090740),(128,549708248595942827329437540497),(130,117107988668468),(131,959366786456518710),(133,14228660344),(134,2576165633193640785307732891901977),(137,103366625961301252495368217),(138,17281748958193625693593963363058196488),(139,14295392308),(141,125354527105048),(143,139102449574009),(146,557138004968316745645319979060),(160,64077754471082948571881497),(164,15100797081),(166,7859177767144910954548),(169,959367336950964276),(172,1139536058171293783),(176,15369764960),(181,16644022392),(183,623979815286658157105034461236),(188,14430150789),(189,9334737104521325355032),(190,125352446558295),(191,29318849481640505665331222),(193,981889732597473426),(194,38386678685058502333227040),(196,11806335077677747380245),(197,9408956492909435781240),(198,11806208974138932191257),(199,2150098845719558013830939430526982),(202,16711950505),(211,507587455961990950708201242668),(218,127557309071495),(219,4685909891719199383577),(226,77078282130749906077515828),(227,1139527816062410804),(229,8560118003803140194344),(230,84625951183758698876117000),(232,139102449246328),(236,828750303037956231),(240,11843381705806428364832),(243,1824005133320118278),(248,11806208975237504294929),(251,869295894293446696),(253,138546787024920),(254,8301967182756440096913),(256,102266460979345),(257,8523364120095464931460),(260,1139494276729331736),(261,123159664599136),(263,15033204832),(269,9334921797191058325556),(270,16711983319),(271,548888),(272,572005537026596895),(273,29319661138376998563078158),(278,14631444613),(279,1139528366354800704),(280,127557308375089),(281,14905446628855839596585),(282,95119098552372),(283,139104932773974),(284,92919806599220),(285,125905154768936),(286,9224385467181551575197),(288,125905692565556),(289,8449455560355388366900),(290,774711505958502453),(291,1026915284316102788),(292,83571004596248),(293,17047003262),(296,89464348038143194538647559),(297,1008922875367514199),(298,7859137217703082098712),(301,38386973837479376276873241),(307,1876181),(308,14228062310),(309,1035923583082487942),(310,1035927981531652230),(314,1121523864859295797),(316,16711843966),(319,4685968447862754230310),(321,702640711069343769),(322,9335169511116435325048),(324,1126020317795803295),(325,106115556941876),(328,628949710843934104761715556556),(331,8560118009300698333224),(332,572010482681241625),(333,1769972931565568044),(336,959348643239198744),(337,15369683030),(338,16980074548),(339,16711950376),(341,1112492474402897972),(342,102266259734690),(344,96725429056282854917668884),(346,76473118249173589580570769),(349,515044717463179285298995593348),(350,9076694405056833142919),(356,130302598029444),(358,981902929958592674),(359,1335320),(360,933445176927096132923457806367),(363,15101288663),(365,9187523489385298460725),(372,1144052860663316669),(373,72240992360238507778736264),(374,1026900988382969977),(378,4685909879624235745311),(381,7933045821429597528223),(382,127008962699471),(387,869299743725289634),(390,1720444883154198590),(396,9076816020391130185906),(398,12282388532),(399,12550823988),(400,12013690932),(404,15369674905),(405,1121501870532501545),(406,106115288719412),(408,103916265185332),(409,101715899752500),(410,139101174423604),(411,846777896962129972),(412,846777896961998900),(413,828760198978109492),(414,846774597487591476),(415,846777896022474804),(417,19647332212727234408218646),(420,36573806468986316358230041),(428,954842288591413257),(429,855785096552431766),(436,101717107875892),(437,101717107744820),(438,136901614297140),(440,14631420108),(441,963886876610732057),(445,106115288604724),(446,1040449725718012039),(447,16710533160),(448,101716168220724),(449,136901614182452),(450,136901614051380),(451,138555109965948),(452,14362288214),(453,117656200593472),(455,7084382990302365024309),(456,864796144030818462),(457,7121271964953813876788),(459,139102583545977),(460,140204444147764),(461,74356022284786945529905204),(463,1139527266910281780),(464,1376296),(465,117112150016204),(467,127008962781399),(468,1116972980930379877),(474,19647332212729982784610326),(478,9408839382824301903924),(479,828752501658509364),(481,842263300809064500),(482,139100906020916),(484,106115557072948),(490,103915459944500),(491,139100905906228),(492,139100905775156),(493,1121531562514907176),(494,954846692007223385),(495,9408974489714014150812),(504,16644874360),(505,314473343821889584590508974105),(508,869299742987010207),(509,1148524020670759074),(510,3925099952609621029030692009565788943832842268),(511,123709689544864),(512,1139537163924217958),(518,8301971694054192439350),(522,38387195094810625283792928),(523,9076766458802043297844),(524,6936696433976565342260),(526,1035950524204638342),(529,215421214167891416913954471967),(530,16712007863),(535,968391030155264159),(537,9076653869361651695668),(541,138003139313814),(543,12953510009),(544,540409607172448953590687496436646177644569),(546,887298196832829572),(547,896305396087570564),(548,950348591616016516),(549,124804368744580),(550,1139540462526840982),(552,15369781453),(553,112713230590085),(558,140203706245335),(559,3837386676580274069545),(560,1026937276964839556),(563,262474421489161483201370275844),(564,1139536064412590180),(565,628947897159989211547749826710),(570,15101255839),(571,136903426236440),(572,1144041864137384101),(574,8523395679379461947524),(575,1035945575865442438),(576,846777896961876020),(578,7932987261437885997188),(579,584378126515440841373624057996),(586,7647042894575060158912772199399479),(588,923326993851793540),(590,932334193106534532),(592,9408974512256620175567),(593,986377388634980484),(594,119860593524899),(596,12986944728738331992096),(598,869298643609600052),(601,959382183109361805),(602,1148544913673560226),(603,139104059891764),(604,55617155432282649463857204),(605,138555176222816),(608,11806488200064071442464),(610,3210026235790281138201),(611,4685896368825488080928),(613,11806208974137992618001),(614,118211392823449),(615,981893583572369541),(616,1139533859148005463),(618,138555175993397),(622,139101174472756),(627,38387453524891682856165417),(628,117658012811350),(644,968387732492722311),(647,120410818682932),(648,15369674915),(651,139653278580789),(658,9187523500929902125108),(659,139103724937380),(661,1121531562716225637),(662,125358620745815),(663,12618144956902162227225),(668,122060220711062),(671,123709488226454),(677,1148553159608033439),(678,138003004563508),(679,15504023757),(683,1031441972680376372),(685,38387453524891682856165414),(687,125356540403766),(694,1720444883556900943),(696,824242854582845526),(714,140204712960188),(715,125359358943328),(716,125357211492416),(720,127557644689544),(722,954845043611828252),(727,71939646569752613035843721),(730,12618009845614873600022),(732,140202833338521),(735,140203236532400),(736,118211795460148),(738,117108525670452),(740,136354744500320),(741,2398346975798601441302),(744,117112082473012),(746,125357210992693),(752,65968618583419216146528560072083316754),(753,136899398729752),(754,14698586260),(758,846777897297674292),(761,117111746928692),(762,117110337478708),(763,127008962699430),(764,1121500773102043188),(767,15237582615368985927702),(768,117112082473093),(769,1148524020133584948),(779,1148557006019682466),(781,38387453493357689371549721),(782,38387195238940657437827097),(783,84628054292745229539942408),(784,11437553339481809412137),(785,4685909891719199383590),(787,136354744418390),(788,1144037465621373086),(792,1013428127954034847),(793,7859159753297231028276),(795,1135037413527748780),(797,959367336615452819),(798,29319808829440770737152022),(800,1648386740299874350),(806,16577634452),(807,1335417),(810,1144045712428351662),(811,140204712845519),(812,851275997957562420),(813,1148524020133707828),(815,1108009218089869462),(839,959382182505422900),(842,1139511872674177076),(846,828760199582089268),(848,1108005919286091926),(861,1139514621251829812),(863,2040019),(874,62870636594538024132509831),(877,4685864843627962040351),(879,140203706269886),(880,9076626847213594787892),(883,1148557009710989474),(884,117111142899764),(885,9335178518315958476852),(888,1823994134176776196),(889,1022420481855488052),(890,139103590695076),(891,188574767759422),(892,117112082505780),(893,968361341596360756),(894,136905774579814),(900,3449113),(902,3514649),(903,3547417),(904,1108007568553951367),(905,3514655),(910,257511175503508768520681955336),(911,9408708773485896532020),(912,3547433),(914,139654620758117),(915,1783483730447679532),(916,1819512527466643500),(917,140204712665140),(918,1176501089039917271056484411686916),(919,11252991316006586122306),(920,1139542110049198132),(921,3416373),(922,14130777965446639697951),(923,64382089098034530724585524),(924,959348643239198748),(925,29319845718411576177057817),(929,3547447),(930,140203303493808),(934,3547457),(936,4685864843626686963729),(940,2039991),(941,14610298737421724516418),(942,1026900988382969956),(944,864771401797632064),(945,4219246330294658315468693994274948),(946,11806488200064608370720),(947,1860038329056813078),(948,8523364153084907806882),(949,828750302635139124),(950,3514711),(953,1134987379439861884),(955,118211392823431),(956,3514721),(957,1143994578694602878),(960,31133566412661804285370376),(962,3481959),(963,105016045478050),(965,139104999415860),(966,963850593599782998),(967,13909417045358889328681),(968,123709957988512),(969,819735405523927094),(972,139104999710772),(976,1035908187637710950),(977,684627416702812184),(978,1116972980930379896),(981,7932955736241568268447),(983,68915560921577844452261940),(989,657604719426961424),(990,84628386433217748785111057),(991,76775866172376164510892084),(993,127008022667411),(994,26599578012709539679510548),(998,9150242661430939549736),(999,981897982155816976),(1001,118211795263540),(1005,1008926177124515936),(1006,9298230997419579539653),(1007,118211795427380),(1011,16979959860),(1012,1008886589873487968),(1018,1135012671898640540),(1019,26296534932603932728623129),(1024,871548175516229443590220685337),(1025,125359358738485),(1027,7859258840734296490036),(1029,609124836751513567388557918260),(1030,139103590129716),(1039,139102516387892),(1041,38387453349227657217417241),(1042,11806208975237504278545),(1055,26599578057754881734942740),(1056,1031424930250530868),(1058,8301823051074750234764),(1063,626473526762809309505466318900),(1064,1139537157682937943),(1065,13208364209366676987945),(1066,116558031536260),(1067,4685896368825353633823),(1071,1139538264174731440),(1074,2109588495873503591856173706559505),(1075,9408979010354259681332),(1078,631425892784817685623443980340),(1089,1112492474402766900),(1091,136904768167988),(1094,1044961022799028276),(1097,9408979012006949871668),(1098,1139506374780403764),(1099,139099899183156),(1100,16711606324),(1103,959370087072161844),(1104,1139497575264215070),(1108,8377249254085287559378848803184665),(1114,9408979012006949699732),(1121,240188780772721979183956623392),(1125,16711606425),(1133,4685896380920317272089),(1138,117108861206662),(1148,959381083127947397),(1151,16980222140),(1182,1720444884026400827),(1200,1008923978503233625),(1208,3383639),(1209,3383607),(1212,26598655675502555197259796),(1214,140203706269907),(1216,232759326963731751916120752148),(1217,139653278580857),(1219,16846069908),(1223,3383679),(1229,130306355986532),(1230,16980566252),(1231,15100747921),(1237,9150310206077084893214),(1238,17114833125),(1240,1843422),(1242,194072325898302),(1246,106389936675054051826204704),(1247,257522661258232982507327135769),(1257,14295908557),(1261,1720444882952658999),(1266,2039992),(1270,14295867540),(1272,1843360),(1276,1116976830227611700),(1277,16980418748),(1278,139104060145843),(1280,262470492037476332793191841836),(1283,16711614647),(1288,968383332164452484),(1291,14430150804),(1295,7563957791726800871560),(1297,1148557009710989502),(1298,86321931657268),(1301,105015844151461),(1302,1108003719927292039),(1307,1148522920622260386),(1315,3383655),(1316,1139541563179573456),(1326,16980566204),(1334,1121512867863363608),(1335,1121498015665127448),(1337,4685765761687045324832),(1342,4686017978110256078873),(1345,572008833883758630),(1353,9224480046622017282231),(1354,2810167),(1356,572008834085085222),(1359,28413003779752413337411615),(1360,9298230997419579539660),(1364,9298230997419579277484),(1378,15369609380),(1379,93695551328666361425813529),(1384,11806479192865823260701),(1387,11437373174605322436639),(1388,1148557009711120574),(1396,9224480046622218576019),(1398,77078245480481431196590214),(1412,130857454641328),(1416,7822122132367738052740),(1418,1139538263033618577),(1419,1013418780964036744),(1421,963857191877664901),(1425,9150553435095270719608),(1428,9076694401758298259591),(1432,828754151395762311),(1434,38387453524891684802379814),(1437,15101173920),(1440,1139547607807819828),(1446,16913170553),(1455,130857253478576),(1456,1860056469454905366),(1474,6936718953624775065733),(1477,8781650092015765151889),(1483,954848893111279751),(1489,127008693616775),(1490,9408947485158747242658),(1495,1720444882482872351),(1497,16712007895),(1498,136904768676024),(1500,17114833069),(1502,16980287693),(1504,11806208965891655467037),(1507,15302557817),(1509,17114800357),(1511,15101075613),(1513,16913301625),(1515,17114603727),(1535,125356540370998),(1545,13208337187766832390185),(1554,122060220391559),(1555,136354073288824),(1556,118211594346631),(1564,119860996194508),(1570,125354929758238),(1580,1071986469256954001),(1588,125358687854678),(1591,138555109081189),(1596,136354743689336),(1598,4685909874125201203225),(1603,38386973832963681350451225),(1606,13208332683068297371689),(1607,117112082899092),(1610,127556637565063),(1611,15436906723),(1614,16712122552),(1615,255035295425001063863829135382),(1617,2040054),(1618,2040023),(1624,17114833101),(1628,17114800360),(1631,74355727132375417971966087),(1638,123708950970527),(1642,16980590821),(1649,136905708314808),(1654,136349643218968),(1656,120410819035284),(1661,1108003720128938134),(1665,67400861462303310816133140),(1667,1148557009912316094),(1671,140204712976574),(1673,129757943177392),(1674,15101313184),(1680,14295908485),(1681,1139538264443338916),(1685,84628386437726844896854036),(1686,16711688345),(1689,140202632265903),(1691,4685936917165254303785),(1693,14295474309),(1696,11806488200064943972400),(1702,14295441541),(1703,135255434215631),(1706,123709957595293),(1707,17114832957),(1710,1148557009710604447),(1716,140202833731774),(1719,1860034479222349855),(1723,954848886466486293),(1724,8523251547150365376678),(1725,8818588628804915822788),(1736,9335097460119869898928),(1742,1144019320927789214),(1745,2089209),(1748,2040039),(1753,14430150861),(1761,1860034479021023257),(1766,15503843494),(1767,4685864843627962032153),(1779,136904567349432),(1782,936844939492425863),(1789,139101174349986),(1807,139103590686896),(1808,7121127828872801714200),(1823,860288145685758111),(1857,981897982155915292),(1861,76471679389622843269824674),(1881,9150598493085333971064),(1882,9408956492908697215096),(1884,1540340480276619286),(1889,9408956494009484279928),(1891,1044949476048052359),(1898,1035927981732978822),(1904,84628054391829918900232212),(1907,15101313229),(1910,123709756670111),(1913,1148557009710866622),(1919,62870636653088118829883534),(1925,1148531715977003167),(1927,9408875428115404546150),(1929,139099899183261),(1935,139104060399804),(1939,15101190303),(1948,154485075001366),(1949,140202833731744),(1952,29319661151891647279530009),(1955,123709756276895),(1967,124809201172684),(1970,136354743648309),(1978,14295474323),(1989,1026900988382969909)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728370 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9640c81db0ff1 0x23c0608a2b0bd9 0x60c0dd85831d06 0x4471f8139001e) (w 0x3bfa007c09f0812 0x11c1b082ab056e 0xc74007849b0576 0x4471f8139000e)) (q (w 0xb14060400f813e 0x27c280800f0572 0x3240e181db0506 0x1404e80111c7e) (w 0x2e5c34e400f8032 0xc7400780a90c62 0x2740088e3f0192 0x92007c019000a))) (q (q (w 0x64002800f140e 0x20444e98e82801f 0x7040ed85830af2 0x1a7c012804d0152) (w 0x10cc2fc835b0cde 0x2740e18139001e 0x3e00c80050192 0x136409801f1021)) (q (w 0x13434f813d0865 0x1404e86811036 0x2042031c1db0032 0x1ce40b740718c62) (w 0x18c0388811009a 0x274210831d03b6 0x3c00c80050192 0x2a431887ea801f)))) (q (q (q (w 0x32404e800f00c7 0x92007c019000a 0x64002800f13ca 0xdb43408024800b) (w 0x132007c019000a 0x76c007881b00e2 0x141b680250192 0x32401280630032)) (q (w 0x3e002836d0032 0x643fc82550fd5 0x30e2012c00506da 0x3334358862b103e) (w 0x3c0e1878b096e 0x5c4076819a809b 0x19404f81b880c7 0x61c0cd85c50b4a))) (q (q (w 0x16940c886d480cb 0x4a038c1870b8a 0x2152047c13903fa 0x23c22284490a32) (w 0x804038819f011a 0x1404032817502e6 0x672031c0630832 0x22c188819f00e2)) (q (w 0x18e28080631c7e 0x5c22483530cfd 0x4c7af82e90372 0x160c2bc8193011a) (w 0x40405288450042 0xf5432c8e3f060a 0x1340318501063a 0x340e18005001e))))) (q (q (q (q (w 0xac67887ce801b 0x2ac3dd81990122 0x4e31d85c50272 0xd940cc866f0965) (w 0x15e405781b30f9e 0xc7405680131a2a 0x103c32c40138b8a 0x1f3a00bc19b0372)) (q (w 0x70c00b817513da 0x940f2800f0b8a 0x4e469d87ba802f 0x18ec6668013002e) (w 0x3c0e1800d0f8e 0x1292006c02503ca 0x17144f685a90af2 0x160c066401390b2))) (q (q (w 0x443dd85010026 0x70c00680150016 0x3601281e5001e 0xdb4007c6831265) (w 0x940f4800d000a 0x940f4800d041e 0x343408086801b 0x4e00c800506da)) (q (w 0x20ec45080b71061 0x21c01281cf0026 0x141b6800d013a 0x181c52440058032) (w 0x7c45b400d89f6 0x32c42a40139172 0x1d7401683a8802f 0x1d72010c4550033)))) (q (q (q (w 0x193c3d240258d0e 0x19bc16d86ea8057 0x279430881950cd6 0x21dc00f88731946) (w 0x51c00b878d004a 0x14442228021059e 0x21ca00bc855088a 0x1e3422282ed194a)) (q (w 0x9616784448043 0x187442486930a55 0x18446d187a10ef6 0x213417688731b52) (w 0x943ae84450032 0x115401080170fd2 0x3294015401790aa 0x328c33785128033))) (q (q (w 0x6400b839710e6 0xb3a00cc77310aa 0x5c2894021828e 0x128c61c80190892) (w 0x6600c849d0932 0x3882012c6150741 0x1ae4144402b804e 0x18e2008268809b)) (q (w 0xd2032c6990a95 0x55c07d403580a6 0x1c618e880a80a7 0x12e2043c0cb1b21) (w 0xfac0bf408b876e 0x23e013814c811b 0x16ba048c5f109cd 0x120c24340938a02)))))) (q (q (q (q (q (w 0x27e1c683a0813b 0xe82052c6130741 0x8d41d040a98616 0x2b618a83a08157) (w 0xe82057c6090741 0xddc1d040b18bfa 0x2ee1b783a0816f 0xe8205ec37b0741)) (q (w 0x1ec1d040c185fe 0x1fe03f83a080f7 0xe82040c0810741 0x19c1d0407580ea) (w 0x1be03783a080cf 0xe82066c2390741 0x95c1d040d186d2 0x35612c83a081a7))) (q (q (w 0xe82075c2610741 0x1e41d040ed84be 0x3e612e83a080f3 0xe8207dc3810741) (w 0xa3c1d041018706 0x42614683a08207 0x9aa099c2950741 0x9bc123413584de)) (q (w 0x4ee13782448273 0xe520a1c26f0635 0x9bc041414d84de 0x556137838e8107) (w 0x4ea0abc1e90881 0x4ee2e185c70586 0x123a0aec0ad0265 0xca4467415f8102)))) (q (q (q (w 0x94247416791aa 0x1a0400c41718102 0x84223817082e7 0xdac3194021802e) (w 0x2943564171863a 0x4ec7c5409f813e 0x1e942258017070a 0x1e94356802102e6)) (q (w 0x5cc3d2861102e6 0x6634480188043 0x1224041841d0125 0x13ec08084931af6) (w 0x8400b861113ca 0x1dea00bcda90032 0xb43b08da3036e 0x1fa2010c0210f46))) (q (q (w 0x5e28e8021002e 0x5c3c980191131 0x32943c640178f4a 0x5e0b987a5002e) (w 0x119a00cc0bd0051 0x9414b40218952 0x99c48b4029815a 0x2ec0ae408397a6)) (q (w 0x39e27d80e68127 0xab209dc0bd086d 0x12420aec0a90182 0x38a0b9c081004a) (w 0x17141c940e38af6 0x3be077891882eb 0x242a0bbc2090ff5 0x99c2cb417f8652))))) (q (q (q (q (w 0x15240c3c90b0307 0x1f4c37487e88323 0xc9418c82cc8327 0x14ec3f48cfb192e) (w 0x115c22784850ed2 0x140c614869f10c2 0x27b42f287da832b 0x48400b41978b8a)) (q (w 0xca42cb4121824e 0x242c0c887ef024f 0x66601688d28323 0x6440cdcda31265) (w 0x67619488028323 0x5bc3fa813506b9 0xdac18e8171197e 0x5be07e80270d32))) (q (q (w 0x862093c1271215 0x1ee0b2816300f6 0x6640b8c1831265 0x6540c941839216) (w 0x6560c389328327 0x221a0d4c2671005 0x676308890b033a 0x2052093c1271266)) (q (w 0x13fc0cb87c9104a 0x304c231849109ca 0x1cfc4b987850e8e 0xfac12785ef0696) (w 0x4640c18191126e 0x18443f788991176 0x246c48582671256 0xdfc6d4892d024e)))) (q (q (q (w 0x6b605286aa824f 0x49e0ca8ca5024d 0x140c61482670325 0x65605b81ac8327) (w 0x49e48581a9024d 0x1efa0b8cca502e1 0xb8409a41af86d6 0x5c4485413586be)) (q (w 0x6c6133892a82e3 0x175a0d4c1a91215 0x276c495851f0bde 0x1d0c3c287b104ce) (w 0x464127834b0e7e 0x60c0c8893707d6 0x24cc6d4892d1216 0x6ce0b8891b0a8e))) (q (q (w 0x6cc45d868b1131 0x5c448d85471266 0x1fba0d8c90b0362 0x5fe49581b102fe) (w 0x48c192813506c1 0x36a403680770fd2 0x1fbc09383790d26 0x3e0bf800f0362)) (q (w 0x9ec2918b610e35 0x1b612785ef0f02 0x1b417b807d0f91 0x1a0c4998da9125a) (w 0x1fbc0bf800f1176 0x60c0c889370362 0x5c448d812700ae 0x3c03f8126801f))))))) (q (q (q (q (q (q (w 0x1de343820e80db 0x1344499800f013d 0x1ab209ac1711236 0x3dd440a83b50202) (w 0x1bc03c80a50fd2 0x4d43f780350232 0x24d4268890b1266 0x49c0c183eb00ee)) (q (w 0x64449b81711236 0x652036c06d001e 0x1fbc2a389330d26 0x22ec00781711236) (w 0x49c007808100da 0xa5c76a81ca801f 0x1de054829680db 0x674499851d0415))) (q (q (w 0x12b406980708153 0x2ac14b40718792 0x11e06a8047055a 0x1992093c0ab0205) (w 0x4d631782cb095e 0x22da0b8c2671285 0x5fe4678009007e 0x40a0a1c2dd0285)) (q (w 0x15dc2d64183808e 0x3d1c2c183708323 0x6762c08370832b 0x34542c0857706e1) (w 0x3a41cd41b19676 0x4fc06241238246 0x246a062c0d101f2 0x1d400b413f8152)))) (q (q (q (w 0xf0c0608183052e 0xefc0578a2501ea 0xdc207ac23b01f6 0x2ac03b40a7814e) (w 0x60e060829680ef 0x4261aa87870211 0x1b20d9c9ad1699 0x2f1a02ac1cb00aa)) (q (w 0x1bc13641b38366 0x852081c2970206 0x2d7c1b884ff0b16 0x34cc5548b090cce) (w 0x1c7c25683df0c96 0xa2c26e80270e8a 0x4fc3f741b98792 0x57c22c8202827f))) (q (q (w 0x3ac23980b10102 0x11741b8415f8bee 0x49a0ddc6571962 0x35e42058a3702ba) (w 0x2c418e80d101da 0x3b629984528163 0x3fe07f8b850679 0x1fc2093c58b06e1)) (q (w 0x192c35d41bd804e 0x23520ddc5950376 0x4400b41bd837a 0x14da005c0150016) (w 0x140c34b8711100e 0x460d986850016 0x5628180fd191d 0x6fe01280810b41))))) (q (q (q (q (w 0x161c1b88db30365 0x30a008c0110b1a 0x29e0f78a1f014e 0x1a5c3738cb10315) (w 0x99c7b240c38016 0x4442e5418b922a 0x72605b86ac8383 0x38fc156832306bd)) (q (w 0x16241b841cf8016 0x756065890c83a7 0xfe004803f1189 0x2c5406983071d15) (w 0x9427f807f0126 0x24e00580bb015a 0xdc205dc6a106e1 0xfea0ebc53f0cbe))) (q (q (w 0x2c15641df8016 0x7ae00583f883cb 0x1aea0f7c00b146d 0x2c5d241f98016) (w 0x7fe00588b483fb 0xad2101c00b11c9 0x2c1de42098016 0x83e00587368417)) (q (w 0xb3210bc00b0e3d 0x2c23e42258016 0x8a6005884e844f 0x21b211ac00b10cd) (w 0x2c71f42398016 0x9160058f12847f 0x37ea123c00b1129 0x2c44b42558016)))) (q (q (q (w 0x806005820084af 0x10ba10dc00b0435 0x2c25a42598016 0x276005809c84bb) (w 0x284212fc00b0c2d 0x2c78542618016 0x23e005808e84cb 0x6e207ac00b01e9)) (q (w 0x2c08441b98016 0x576005815c8213 0x11a038c00b00e1 0x2c05840478016) (w 0x2e00581ba8163 0x21a0ddc05f0399 0x21e16b885f044a 0x5ca0e6cc6f127d))) (q (q (w 0xf6a135c4e508da 0x232c45b40b7816e 0x9be14c882884db 0x233a138cca50315) (w 0x16c378427b9a5a 0x141475c84ce80b7 0x3b1a140c60108ae 0x940df83a308e2)) (q (w 0x325c54981e48507 0xe8c32589ad1772 0x1a646878ef315b2 0x245412f8cb10d5e) (w 0xca4345893884bf 0x36a4138806302f6 0x62c6d489490316 0x9ee13d87ea82f7)))))) (q (q (q (q (q (w 0x2da143c4e90fd9 0x8dc49340b78d26 0xa361fe859e8513 0x1e603c806f002d) (w 0x1faa083c1070fc5 0x2f2c48c426d84da 0xa22149c90d051f 0xa56138818b0d12)) (q (w 0x17fa14ec11912f1 0x99c2ea429f8a8a 0xaa60c5802d119e 0xaae7938eed06e1) (w 0x1d043b6852f0351 0x6a614a82a901e6 0xfa45118f0f106d 0x355c3fb42ad87c2))) (q (q (w 0x1bf40f48cb1055a 0x36a449689491296 0xdc2156c2950316 0xabc4a886b5034e) (w 0x7f468386dd0c92 0x15842b185670dbe 0x26041f083e307ce 0x62c04281e9053a)) (q (w 0x348a0d3c2950232 0x145a0feccd50ce6 0x29413a42af84ce 0x12a450042758316) (w 0x288c2da82b10ac2 0x1ccc4b8874b0efa 0x11941f083e307ce 0x1c1c382870d0e1e)))) (q (q (q (w 0x21469581a7053a 0x1a340f482950232 0x357412241a78316 0x2cc0a742458d1a) (w 0x2a7c01e82d30e5a 0x3d0438283b3075e 0xfa46b781c10446 0x35dc122882f04a6)) (q (w 0x7a40d380e501be 0x245c488890b1232 0x46415482ad04ea 0x1a240c582950352) (w 0x2ce2a2800e807b 0x22dc133868b1179 0xf614a80b3007a 0x340a06fc99d0d4d))) (q (q (w 0x36c4f889b10386 0xa54353866f0a2a 0xa72072c18b014a 0x34546aa81c31aee) (w 0x20bc3b685290ac2 0x3cc1f582210e82 0x2940728cb91232 0x46401e818b0552)) (q (w 0xaac41e40e5852a 0x27c426281c3030a 0x1b1431583ad09f6 0x32e4154829501be) (w 0x29401186a70cd6 0x1a24072803d0316 0x158442b882681cb 0x27c44d8840d0386))))) (q (q (q (q (w 0x1b1431583ad09f6 0x1a9c33582a901be 0x62c0528cb91192 0x8f479383fe81bf) (w 0x37c26a40f383e6 0xf4072818b0b3a 0xf60c580a50392 0x3d1c0ca879106e1)) (q (w 0x27940c540df9676 0xaa40a3842102aa 0x13e41b8403d807a 0x24ac06f883481cb) (w 0x23e464a801681bf 0x1d6401e415589fe 0x118c0aa403d8316 0xa1c2b482ae82ab))) (q (q (w 0x1fc20c2c271007a 0xf4345809f04ce 0x27c3f541958316 0x27e01e818b032a) (w 0x69e0c5802d0655 0x62c016868b02cd 0xf40bd82868353 0x2a640b8417b84e2)) (q (w 0x5ec345809f049e 0x27c0c281a70352 0x232c345810682e3 0x62c0b8809f034e) (w 0x62c6d18689007a 0xa1c3118918820f 0xf4136824f04e2 0x32e40c58da9121e)))) (q (q (q (w 0x27c08388cf0c22 0x145204fc18b005a 0x69c4f8815b0d7e 0x9c401e813f13ca) (w 0x41e04f81950316 0x41c3f581d109a9 0xf601e818b013e 0x27e24481b508fd)) (q (w 0x245a01ec6850079 0x34c1ae410782fe 0x5c60d9891882b7 0x5ee48d8011126d) (w 0x231a0bfc4d11269 0x8bc46f40138026 0x52c01b8040830b 0xde352879f0e1e))) (q (q (w 0x2472020c1071215 0x22da0c5c9430022 0x1eaa0cac8cf087e 0x89417d41a7847e) (w 0x348c562867906e2 0xdc087805a8353 0xde2a3814b02a2 0xdc202dc58f03a5)) (q (w 0x1942098ee71ad2 0x1a7c0eb40658b0a 0xb7c32a410f827a 0x4ac26680ba827b) (w 0x1acc131841a8177 0x27f4363836106be 0x1424001846082a3 0x89c235862909a6)))))))) (q (q (q (q (q (q (q (w 0x1a6c003812f06fa 0x6441b8412f88e6 0x8342808f3b1676 0x6be09881ae8323) (w 0x6d601e83d90d8d 0xcf20e0c54904b5 0x17141ec86f90cfa 0x261c0da41c9807a)) (q (w 0x8ec05781fc836b 0x17140da41d1807a 0xf1405141b5807a 0x155c3f640a3807a) (w 0x78c20a41f3807a 0x3c419d41fd8776 0x2f40ba420d8642 0xf41064175807a))) (q (q (w 0x1a7c07e81ae841b 0x9c0b341af807a 0x88e01e81678b6e 0x64e01e80cb0325) (w 0x1faa113c03d0df1 0x8be01e826701f6 0x574598804d0431 0x72c0368371192a)) (q (w 0x2045628055052e 0x2bc11d826b02be 0x1b2026c03d01ea 0x13202ac01700ea) (w 0x99c3f5859d0842 0x2452026c1f3045e 0x4bc00b406d8366 0x153c3e1888d0176)))) (q (q (q (w 0xf430385b30d36 0x14e4095882e80eb 0x118c54185610ade 0xfac2f8824f08be) (w 0x1d41338919121e 0x245413388b70b3a 0x99c036804d04ce 0x99c3f582671212)) (q (w 0x99c11187ea809b 0x1d613388ce80db 0x1fac01e804d02cd 0x60c0fc404d84ce) (w 0x348c02a86f300d6 0x8ec1df80af0a4e 0x8bc02acb4d007a 0x1254428406b84ce))) (q (q (w 0xfac2a186a50f1e 0x35041d68f1e81eb 0x1ec46e6874d1872 0x2a0c4ed824d04e6) (w 0x3d42f888510a9e 0x18941f585690c0e 0x22dc1338681122e 0x6cc035891904ce)) (q (w 0x134124804d04ce 0x1360368267122a 0x25cc1a285cf1045 0xfcc21388110e8e) (w 0xfac0f483ad07b2 0x6cc48c8681122e 0x243c33986c7007a 0x245c4cd85271a46))))) (q (q (q (q (w 0x8ec13385b70d02 0x99c45b803d015e 0x70448c406b809a 0x12da036c8b70366) (w 0x3c7c1b840af807a 0x17dc001854f0e62 0x4342f8890f05fa 0x245c48880af1022)) (q (w 0x24642db86811336 0x242401e82670366 0x134133806d00d6 0xe7a001c267116e) (w 0x233c5a6803d04ce 0xe001804d84ce 0x2452035c243002d 0x1faa001c2670006))) (q (q (w 0x182c036c03d110e 0x3d600180af84ce 0x5c612877703a5 0x43601e8451111a) (w 0x26b4144861d1231 0x9a44678917043a 0x22dc01686a304ce 0x4be07a800304ce)) (q (w 0x1aa0afc03d06fd 0x19ec33c8a2d0096 0x1bec20a810d075a 0x2424408882f0d22) (w 0x18140db81fd18fa 0x9a40af824f03d2 0xa3c01e86a304ce 0x22dc0168267119e)))) (q (q (q (w 0x4bc00180f504ce 0x1a403980168007 0x1fac07d80548097 0x7ea02ac03d04ce) (w 0x24431c8681001a 0xc485817100aa 0x99c3f58027119e 0x191c0064055807a)) (q (w 0x1240fd80a303ca 0x1544878681007a 0x99c48580af122a 0xf419b40498006) (w 0x1ae01e833a80ab 0xcb2039c03d0671 0xf419e40f5807a 0x4be01e833e821b))) (q (q (w 0x3a20b3c03d0b89 0xf407840e9807a 0x60e01e833081e3 0xcca082c03d0209) (w 0xf418e41cb807a 0x7f601e831e83a7 0x1532111c03d0481 0xf426e422f807a)) (q (w 0x8f601e83d88477 0x174211fc03d07ad 0xf44fc4241807a 0x91601e85ec8487) (w 0x29ba129c03d14d9 0xf432d425b807a 0x9ae01e868e84c7 0x1a72136c03d0d29)))))) (q (q (q (q (q (w 0xf40fc4271807a 0x9ce01e86e083f3 0x82a0e2c03d0389 0xf4395420b807a) (w 0x601e800084eb 0x83a00dc03d0035 0xf43b5420f807a 0x85e01e8216851f)) (q (w 0x170214ac03d0901 0xf43c54297807a 0xaa601e8798853b 0x1f7a155c03d0f5d) (w 0xf43f342ad807a 0xac601e880c855f 0x207a15ac03d0a49 0xf45a042b7807a))) (q (q (w 0xaee01e88408573 0xaa114c03d0451 0xf411a402b807a 0x8e601e8238846b) (w 0x224a161c03d1105 0xf412342c5807a 0xa9601e82a4848f 0x45a12bc03d04ad)) (q (w 0xf444f4117807a 0xb2e01e8602858f 0xa82166c03d0735 0xf406742a1807a) (w 0x54e01e8152819f 0x86a0fdc03d03f5 0xf4029421b807a 0xb3e01e833480a7)))) (q (q (q (w 0x71a169c03d0be5 0xf428741c7807a 0xb7601e836a85b7 0xe12171c03d06d9) (w 0xf407e42e9807a 0xbb601e85f481fb 0x492145c03d0515 0xf41e14125807a)) (q (w 0x18601e806085f7 0x9a080c03d0201 0xf407d4027807a 0x2f601e80bc81f7) (w 0x12066c03d0199 0xf41cc4005807a 0x23e01e808e85fb 0x2aa068c03d01a1))) (q (q (w 0xf400c40ab807a 0xbfe01e84168033 0x4ea0cbc03d032d 0xf40dc413b807a) (w 0x48e01e81228373 0x5ba03bc03d00ed 0xf4062416f807a 0x1c601e8070818b)) (q (w 0x2a023c03d008d 0xf40de400b807a 0x3fe01e80fe837b 0x2c200ac03d0029) (w 0x1cd45d7403d807a 0x5c07481628163 0x3a60ec828f0242 0x245a0b0c00302c1))))) (q (q (q (q (w 0x35a0b1c26703a2 0x58c10e81d184ce 0xa3e133817083b3 0xc06133800d122d) (w 0x792048c0910c72 0x3470f826d05be 0x24448a426d8146 0x2522048c21d04ce)) (q (w 0x53404883a704da 0x2460a38421043a 0x874048828f07e1 0x1240b081d90d02) (w 0x24610e8267122a 0x3be13381b301dd 0x24520d9c0910092 0x5840d98267054e))) (q (q (w 0x70c177834283b3 0x158431c8d150cce 0x1d0c3d889db0d9e 0x242412781190696) (w 0x181c27d83eb04d2 0x58404881b304ce 0xfc2048c1d90092 0x24413385b70526)) (q (w 0x99c02040918366 0x245404886810006 0x42a001c21d04ce 0xc03a826701de) (w 0x1ca001c0490122 0xc45b40418516 0x12ec4ac400384ce 0x1d62ad81068093)))) (q (q (q (w 0x24ca048c1711229 0x3be3f780a902f6 0x99c34080b71229 0x54205bc1630006) (w 0x7e41228223039e 0x15c409182ff002e 0x147421082bb05ba 0x6a2083c0030d3e)) (q (w 0x20bc00186071e3e 0x79c119410b84ce 0x18e449e85d90ada 0x1f1c27f86070cc6) (w 0x93413b82ef05ee 0x8ac1118251034e 0xd0428e802f03a6 0x99c48780b70be2))) (q (q (w 0x3162091c003019e 0xb6417287c70c0e 0x8fc0fc84cb034e 0x20bc091810b075a) (w 0x1d343908a47131e 0x1a943cf879505a2 0x242c08387eb07ba 0xd0428e802f03a6)) (q (w 0x17c4005891911c6 0x33c133890f016e 0xb7c70f400b8006 0x2c4fd81f90602) (w 0x99c48b85b71336 0x24541718ce28017 0x99c001869f0016 0x379a005c26701ae))))))) (q (q (q (q (q (q (w 0x2e001800b05c6 0xbe05f84ed01c9 0x17c44b082d10d49 0x18c48a89110122) (w 0x2dc0678267122e 0x2c09f8003043e 0x99c340809a817f 0x99c23b80bf0006)) (q (w 0xb7413640bf8006 0xc13389170fd6 0x22c36d40bf817e 0x99c3f5809105ba) (w 0x2c0f9800503a6 0x22e05780bf0006 0x99c4848a7d1229 0x99c048808b0016))) (q (q (w 0xb8c3498ce28117 0x22e001808b015f 0x91205fc00b0545 0x33541148223047e) (w 0x22c417812905ba 0x1fac5a6800304ce 0x22e00182670136 0xbbc100835904f9)) (q (w 0x18e437a86630456 0x1b1c36686730d66 0x26e30380b704ce 0xeb411e805d1021) (w 0x20044de84db0136 0x1447189110ad2 0x1e544c7879f0e42 0xdcc352879d0ef2)))) (q (q (q (w 0x99c48785f10016 0x26e05b8003019e 0x1f1c394818f006d 0x8045e0893d0856) (w 0x2044051863905de 0x242c158800d1c3e 0x244448b899b0136 0x1e544c785b711c6)) (q (w 0x164048874d0982 0x17c4352879f0e1e 0x24541b980cf121e 0x1405f82670016) (w 0x74405b808b0006 0x24540268003015e 0xe00180af04ce 0xc156811b0ff1))) (q (q (w 0x366a783708017 0x2e0058389050d 0x243401bc6831229 0x2e001800b009b) (w 0x16641d8299118d 0xc045c68118f1 0xc14c8bfe8137 0xa12051c003188a)) (q (w 0x9843e6849109ca 0xeb40128179022e 0x4445b08747031a 0x16405188c51072) (w 0x9bc45840a38136 0xc00d80a2815f 0x22e414c88308147 0x22dc14c882e816f))))) (q (q (q (q (w 0x2c05780b70146 0x5a005c0030b92 0xaaa051c179184a 0x5409580bb0ce2) (w 0x7ea00ac00301fa 0x115c01940af8d02 0x7d40908095019a 0x3a40b2807703da)) (q (w 0x3f40408025037e 0x3c402d80a28067 0x2c02dca171b66 0xc3138003009a) (w 0x30a415085148017 0xa5400b40958a06 0xbd462240a3858e 0x34406280a3075a))) (q (q (w 0x140e980950036 0x160018bc70006 0x2560788105002d 0xc0028259178d) (w 0x414066806a800b 0x5c07882cc816f 0x34406280b71646 0x24540d787f90036)) (q (w 0x2c0e9869f000a 0xc31380030d96 0x3c409b82cc800b 0x34406280b7002e) (w 0x246a05dc69f03a6 0x2c002890b0326 0x2ec00d87e4800b 0x233c46988d1035e)))) (q (q (q (w 0xc365800b000a 0x2e07d807a800b 0x168c21480b5029d 0x2d844da87470e0a) (w 0xaa203dc1e907d6 0x8ec16382610876 0x7da05ac179017a 0x2d402880bf817a)) (q (w 0xb1c0bc8079002e 0x4ea028c0bd0476 0x4ba05ac23b015a 0x33e00b80cd819a) (w 0x39603780d5017d 0x1a7c06280710145 0x6f2038c0bd03a6 0xc21080a38d06))) (q (q (w 0x1c40288058818b 0x7ac055810280a3 0x41406640598806 0x16c0284071802e) (w 0x245a028c005018a 0x1460028051023e 0x14202dc2c7019d 0x59c02040518d02)) (q (w 0x1c616380708083 0x14600180510b2d 0x14210801b0145 0x1460c380510006) (w 0x28e03780eb017d 0x2b405a802500b1 0x27f402a4059817a 0x2d40f580ab0c5a)))))) (q (q (q (q (q (w 0x31a202ac23b017a 0x792028c00300a2 0x16c05581fd01ca 0x59c0ba828b0082) (w 0xc0e64041817a 0xa5c48a405b80a2 0x91a05fc051124a 0x1fc6ce813305c2)) (q (w 0x2f43658093004a 0x1fe05a8055015a 0xb9c35882c9005d 0x19c12a82a90d92) (w 0x2f411d8071000e 0x85448a80b5015a 0x2f401380550436 0x14405f800500b6))) (q (q (w 0x14449987f90036 0x160018005004e 0x1405281011769 0x24743438288805f) (w 0xbe01780050006 0x1c72028cca50009 0x1fbc3e4803500be 0xd431c8b8a806b)) (q (w 0xfac49585ef04fe 0x1fb202dc003049e 0x1435184e90036 0xc028802f1236) (w 0x24fc0ac80ae800b 0x9243fc402f8006 0x309c141405181f6 0x90408b8505028a)))) (q (q (q (w 0x2e07e851d0016 0x45c1d18471002d 0x6fc6a681730482 0x71c1a0800a80bf) (w 0xcc002801f00a2 0x7c3fc800500a2 0x1401781fb006e 0x2e002802f0d0e)) (q (w 0xbe28e81c10309 0x12a402184bd0e5d 0x26d437b85a305f2 0x23403d82b305aa) (w 0x321c30d83eb03d2 0x2142b4894d11ba 0xba019c1190682 0x2c05980330d02))) (q (q (w 0x1a0c0ac400b800a 0xce001852c805f 0xbe001802f0105 0x34c07c81f900e1) (w 0x45c03c403781a2 0x9412b80c10266 0x245401b80d10087 0x2c0178959118a)) (q (w 0x31e4340800b800a 0x2e0af80030016 0xbe46f861d1291 0x4040d6866f044d) (w 0x146001855e806f 0x4e2033c5691a6d 0x34ec0da81c90c5a 0x113c006407b8006))))) (q (q (q (q (w 0x90428d86790a0a 0x19c4a3800d8c9a 0x19e002801f0486 0x4e40a980310a35) (w 0x74c16e815304e2 0x1fe41218067118a 0x2c0fd801f11ba 0x1d6a033c003000a)) (q (w 0x7a4254828d0bc2 0x2be00183868107 0xbcc1dc805d1185 0x1c9a02ec1e90ad2) (w 0x131a05ac3ed07ca 0xc3404140bf8762 0x7844c787090ef2 0x13043a387490e96))) (q (q (w 0x15a406e80bf0e4e 0x17405a805d03d2 0x253447e856902ae 0x17403d881880bb) (w 0x1405980af003e 0x237400f88de80bb 0x14033805d0107 0x26c001804d0016)) (q (w 0x17617489e4809b 0x1f5a033c0030fe2 0x9c409c40b580ba 0x43423c8138817f) (w 0x19c45398d21075a 0x1844651824f0cde 0xc6d486cb0fe6 0x1ec05a81e300ba)))) (q (q (q (w 0x1ee0c186c480bb 0x2d665189e50cd6 0x2d402e825b13c9 0x176026800b03f6) (w 0x23465183ad14b9 0xbe6d48119005e 0x19bc03dc07b0a29 0x23665189e50cd6)) (q (w 0x1844212802f118e 0xbe026800500ba 0x13401782b911bd 0xba416186aa805f) (w 0x31631087f280bb 0x19bc15f8d210271 0xba435582b500ba 0x184402ec00301fa))) (q (q (w 0x1ec43a180c5019b 0x1f8a062cda913b6 0x314308842500ba 0x13400580050ad2) (w 0x1d640db80508017 0xbc026800b000a 0x2c00185988017 0x187445b400b805e)) (q (w 0x9a4308806d084a 0x14026800b0d46 0x1fe2005c00b119e 0x1fc10a402f82ee) (w 0x2f401380590436 0x6600c8958809b 0x85405180930099 0x8ec10d805500e2))))))))) (q (q (q (q (q (q (q (w 0x147405e80410032 0x252200cc005004e 0x82020c9590692 0x37431e87c501c2) (w 0x26fc3ba81dd0232 0x251c2f7824f053e 0xadc4a6893f1032 0x4642b48041003e)) (q (w 0x860018027005e 0x7c41c82090fa1 0x1c143de80af0476 0x88401085fb0ece) (w 0x9c01785690232 0x4e00988c48043 0x4c21f82cf12b1 0x2cc28e80190042))) (q (q (w 0x140058027005e 0x65200cc0030116 0x108401789150282 0x64002800b004e) (w 0x2c016801901ae 0x24fc23489408017 0x3c40aa40198006 0x93c28a89bf006a)) (q (w 0x1844080866f0bde 0x24ac1f589e51946 0x24b428e800f027e 0x5fc49980a91b52) (w 0x86001800b000a 0x84020c7591175 0x2c002817f1266 0x140bf89330332)))) (q (q (q (w 0x4fa010c6810016 0x1428e800b1b86 0x7f4023404d87d6 0x15c03880730266) (w 0x53c17783ad01b6 0x3c3b284270296 0x1428e813f0232 0x11e00588d307d6)) (q (w 0x29402380370191 0x1d1c00280a90202 0x2c469804d0e0a 0x15c064814e806f) (w 0x118c02d8491032e 0xd44df861109fe 0x1c1401b824f0bde 0x8842b08833009a))) (q (q (w 0x24ac46d811907d6 0x3c054851d027e 0x36a4496800511a6 0x24cc02080030016) (w 0x24ca002c00b0042 0x14016800b0042 0x752002c00b1216 0xc48e80050006)) (q (w 0x21c152815c8017 0x64046890c801f 0xc4a0800b0a3a 0x205a01ac6810043) (w 0x3cc0e1874715a2 0x19bc41a80df12e6 0x328c058834b0cd6 0x142ce815f049e))))) (q (q (q (q (w 0x4641f58da91272 0xd449f800300ce 0x2e00180210016 0x24fc00587591179) (w 0x2352005c003006a 0xd449f800b005a 0x86341800b8006 0x18448a80cb0009)) (q (w 0xd465287f8806b 0x43a01ac021050e 0x25410140379dce 0x3e012800e8083) (w 0x26c2023c59d0092 0x13611e88ff01c6 0x1cc14a8b110a71 0x23fc0718125044a))) (q (q (w 0x329402682d70196 0x2cd2028c59d0092 0x251c332824f0c72 0x158407185fb0c56) (w 0x7e418289b1010e 0x16c4026821300a2 0xd0465284fb029a 0x142ce80490012)) (q (w 0x51c1f580470342 0x11d441c4047800a 0xd40238051994a 0x2372023c0050042) (w 0x2402380558572 0x142ce80210092 0x27404482608013 0x14c40c1808701b2)))) (q (q (q (w 0x113413983050302 0x3b9c3158257054a 0x74c16b81d711fe 0x3b407140478d3e) (w 0x84c0238b231362 0x329427d85b1009a 0xda023c59d0092 0x329446280470afe)) (q (w 0xde00281470842 0xdc02a8ca5007d 0x8402480350012 0x2492004c0050b3a) (w 0x2e40734037846e 0x17bc0d08213128e 0x144043804d0b62 0x2ecc01f84fb001e))) (q (q (w 0x51c2ce80490bd6 0x12401b8009000a 0xd400580050b3a 0x2600586870042) (w 0x14007c4fb00bd 0xd601089150ff2 0x3acc10982c905d5 0x344c333800700de)) (q (w 0x2ef402089b113e2 0xadc06084fb004a 0xde05e891504ae 0x2564023c6870015) (w 0x140a38037009b 0x10a01ac0350042 0x10e12b804101aa 0x142ce8049122a)))))) (q (q (q (q (q (w 0xd60108035008e 0x3fc08682c10271 0x11e0018167033e 0xfbc0f8804f1189) (w 0x267c41c87d1011e 0x237400289150292 0x1fe40048035004e 0x25c6f640498042)) (q (w 0x27c41768eb30426 0x13ec5de80411362 0x245412b82af056e 0xd40a6804d009f) (w 0x1402481470842 0xfc02640518042 0x8402888dd007f 0x81c023404d800a))) (q (q (w 0x373c3a883ad0fa2 0x12c0504047800a 0x1c1098305012e 0x16c412b82af022e) (w 0x1e27d8bbd0082 0x1c4ac83bb1b9d 0x51c00280471032 0x1e48a88dd1072)) (q (w 0x10600180bf00d5 0xd40e9803f000d 0x240248021009a 0x3acc4d84007800a) (w 0x1c0058c6f177a 0x8448a8021000a 0x8600282a7000f 0x139a01ac0b50a29)))) (q (q (q (w 0x274c01a8aa10c72 0x96c3f9866f0bde 0x13ec06686111946 0x1c6d4800b13ca) (w 0xd60018021000a 0x1c01fc25313c9 0x3342f14035806a 0xd413d8021000e)) (q (w 0x1a1c0114035800e 0x19ac337807b008f 0x2c024c9e51946 0xd0a026c005000e) (w 0x4641f581db0462 0x20442f7824f00ea 0x8c03188b7053a 0x36a4004851d0016))) (q (q (w 0x13ec02680350042 0x1430886a70cd6 0x4f46894021800e 0x125c04f84b10fba) (w 0x184401086bd0522 0x2428e86cb09f6 0x13400280071b52 0x15402340098006)) (q (w 0x24351800b005a 0x1c3ac8005000e 0x40407d87f8800b 0xc0be818a800f) (w 0x26001893f000a 0x2e3f680110ff9 0x1e00280fb000e 0x1414380c312b5))))) (q (q (q (q (w 0x8e00486830043 0x5a410c84ff00bd 0x90c00781c70102 0x8c017801f01f6) (w 0xe8a007c1fb0842 0x90c120851b089e 0x32c42c981268047 0x5407e89290472)) (q (w 0x140054035800a 0xd600380350017 0xd414380150ff1 0x32c475a4007800e) (w 0x90c002895b0472 0x1c017801f01f6 0x1404881fb001e 0xdc42c58234800f))) (q (q (w 0x3e6588bb904ca 0x256200ac6830011 0x544ad89250186 0x1d1c0c44035800a) (w 0x151439d8d6f107e 0xdc021404787d2 0x20e440c80471266 0x256c0a3800f056e)) (q (w 0x201bc005122a 0x20fc38280c7003a 0x4642b580471ade 0x2562000c54503d2) (w 0x1c00a88c5006e 0x1e0048687006a 0x2ba2004ca9515ad 0x6200ac017038a)))) (q (q (q (w 0x1c21080bb0d06 0x74c208815a802f 0x5200ec69901a2 0x5a00ac699012a) (w 0x5e00280910d02 0x7bc05581090489 0x3e41b0835d008a 0x74c05b820f002a)) (q (w 0x24400e869901a2 0x325c003801712b6 0xc00284210b9a 0xc0028982802b) (w 0x20e40078c6e803b 0xe40048112806b 0x35bc382861f0076 0x62a2856b0002))) (q (q (w 0x5c4ad803d128d 0x57c0028015000e 0x1e405e8028800f 0x238412580bd041a) (w 0x140488005000e 0xc29680908013 0x24008838b000a 0x77a00ac005000e)) (q (w 0x1c409d806f00ee 0x2f405680250372 0x24003801511ba 0x1e0af80050122) (w 0x1ff448c80cd0e49 0x1c00280031286 0x24fc00880188013 0x8200ac00300ce))))))) (q (q (q (q (q (q (w 0x2492008c51d0022 0xa043b140178d06 0x1f400f802309ca 0x1db43e881a50132) (w 0x1d0417782f70e26 0x2b5c08e856b193e 0x32c40f1883907d2 0x20c40c8bb9001e)) (q (w 0x93c00b801f005e 0x7ec00880ef0056 0x32007c005000e 0x1fb448f800d81fa) (w 0xbc0068946802f 0x440078017003e 0x2400a81fb056e 0x246d180110026))) (q (q (w 0xfc048400d83f6 0x2c3fc400f800a 0x3c04d800c8017 0x2bb2006c0091b46) (w 0x8b426784930bba 0xd74690822f0a0a 0x4b4098805303de 0xb3402082710062)) (q (w 0x9c07e82dd02a6 0x2c003869903a6 0xb746a680408017 0x3c00681d301fa) (w 0x14b43fc4011800e 0x34007800b0022 0x3272005c0030012 0x3434c800b05c6)))) (q (q (q (w 0x14b44ad40098012 0x1ff406580cd1252 0xc00380050012 0x13ec0ce85a88017) (w 0x3610282db05a6 0x120c332814309b1 0x25f41c8826b0c6e 0x16e46b486490942)) (q (w 0x160427d80270322 0x1c16d82d306e2 0x4607e81ff0006 0x128400885fb02dd) (w 0x34169837103fe 0x2c00480fd05b6 0x102004c003000e 0x89c69d814d0cfa))) (q (q (w 0x360038bcf02ce 0x243f88da319d9 0x2600780030016 0x179405381170095) (w 0x59c17d820109fe 0x15c08a87d48017 0x20f427284910016 0x7a4000837108c6)) (q (w 0x27b42f7824f137e 0x18444a588e10bca 0x744ad8da9005a 0x92c4a1890502ce) (w 0x2400d811901ee 0x2e0018005000e 0x3e00382f710c9 0x124402b8f39029d))))) (q (q (q (q (w 0x118c00787d509fe 0x23842f7824f137e 0x36a401686111296 0x20740ee801d12b6) (w 0x2400d81190016 0x1c00280f71286 0x1d644ad400b8006 0x1400588c9003a)) (q (w 0x74024895a8017 0xc00589371286 0x14b400d400b800a 0x165c00180070012) (w 0xc00d400f8006 0x401a4011800e 0x446d1893f010a 0x600180090016))) (q (q (w 0x5ac46e827512b1 0x2314000800b1b46 0x66c007800b1b46 0x2562000c00b001e) (w 0x31e2008cda304be 0xc00580111b46 0x2c6a000c001001e 0x2540d5804102f2)) (q (w 0x98c165820b042e 0x74c6d188dd01ea 0x32c313400f800e 0x368c29680118006) (w 0xa6a00ac0030027 0x19040d1878902da 0x304c4298c8d0a3e 0x1cfc3a087850e26)))) (q (q (q (w 0x16fc4a385ef158e 0x253417782f305e2 0x141f48119127e 0xfa42118003000e) (w 0xeec0d881c31072 0x51c210804f12b2 0x26c200bcda31032 0x3b0c4d840198b0a)) (q (w 0x368c00ec9ed0037 0x1c145d188a8803f 0x36c04a8ee100d2 0x84c00b83e9003e) (w 0x5446280191072 0x6c40a6800d0022 0x2c00481471b46 0x3600384210002))) (q (q (w 0x7c06d8f390375 0x8444a387d1049e 0x26ac46e811904ba 0x368c0d88033118a) (w 0x2c004800d0716 0x1c00080cb0b3a 0x2f5c1d14007800a 0x360b3822713da)) (q (w 0x2008c2c517a5 0x4e001800b0026 0x6a00ac2fd0039 0x80409a4017889e) (w 0x60c0e58ec30dae 0x2ca44d8840b03de 0x1a400b8b17057a 0x84c0098015012a)))))) (q (q (w 0x51c0d8800d00ca 0xbf434c81d30012 0x1084000800b000e 0x34008800e801b) (w 0x2c0048147000e 0x242000c0030002 0x2800104f2 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  intro h28 h36 h42 h56 h58 h59 h64 h100 h108 h110 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728370 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z814,Z1586,Z2682⟩,⟨⟨(R u100 Z187 100),Z4019,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1017,(R u100 Z1845 100),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,Z1216,(R u120 Z2057 120),Z3359⟩,⟨(R Z668 u69 69),Z1434,Z2416,Z3784⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3962,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z842 1) 21),Z1606,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z332,Z4041,Z332,Z332⟩,(R u85 Z1064 85),(R u101 Z1896 101),Z3050⟩,⟨⟨Z539,Z4127,Z539,Z539⟩,(R u121 Z1271 121),Z2177,Z3515⟩,⟨Z724,(R u85 Z1482 85),(R Z2459 u64 64),Z3866⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,Z927,Z1659,(R Z2830 u56 56)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z559,Z4146,Z559,Z559⟩,Z1341,Z2222,Z3578⟩,⟨Z775,Z1530,Z2586,Z3903⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4000,(R Z163 u36 36),(R Z163 u36 36)⟩,Z972,Z1763,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z470,Z4078,Z470,Z470⟩,(R u85 Z1166 85),(R (R Z2034 u36 36) u56 56),(R Z3262 u128 128)⟩,⟨(R Z613 u108 108),Z1391,Z2382,Z3670⟩,⟨Z792,Z1553,Z2642,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z819,Z1591,(R u120 Z2686 120)⟩,⟨⟨Z286,Z4026,Z286,Z286⟩,Z1030,(R (R u100 Z1865 100) u108 108),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z507,(R Z4114 u42 42),Z507,Z507⟩,Z1220,(R u121 Z2102 121),Z3434⟩,⟨Z684,Z1438,Z2421,Z3820⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1631 u28 28) u64 64),(R u120 Z2792 120)⟩,⟨⟨Z336,Z4045,Z336,Z336⟩,(R u85 Z1069 85),(R u37 Z1907 37),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,Z1288,(R (R Z2193 u41 41) u59 59),Z3524⟩,⟨Z754,(R u85 Z1493 85),(R (R Z2483 u108 108) u110 110),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3986,(R u65 Z118 65),(R u65 Z118 65)⟩,Z933,(R u101 (R u65 Z1703 65) 101),(R u120 Z2840 120)⟩,⟨⟨(R u65 Z434 65),Z4064,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1112 85),(R u101 Z1986 101),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z586 u28 28),Z4152,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2242,Z3616⟩,⟨Z780,Z1537,(R Z2592 u122 122),Z3909⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4004,(R u100 Z174 100),(R u100 Z174 100)⟩,Z983,(R Z1787 u36 36),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z488,Z4084,Z488,Z488⟩,(R u85 Z1170 85),(R u120 Z2045 120),Z3319⟩,⟨(R Z617 u108 108),Z1422,Z2388,Z3719⟩,⟨Z796,Z1559,Z2646,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3950 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,Z823,Z1597,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z291,Z4032,Z291,Z291⟩,Z1038,(R (R u100 Z1869 100) u108 108),(R u121 Z3028 121)⟩,⟨⟨Z518,(R Z4118 u42 42),Z518,Z518⟩,(R u120 Z1224 120),Z2152,Z3458⟩,⟨Z702,Z1442,Z2427,Z3830⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3971,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,Z1644,Z2796⟩,⟨⟨(R Z352 u69 69),Z4050,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1937 101),(R u121 Z3137 121)⟩,⟨⟨Z548,Z4136,Z548,Z548⟩,Z1326,Z2207,Z3563⟩,⟨Z763,Z1503,(R (R (R Z2487 u108 108) u110 110) u128 128),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3990,(R u65 Z128 65),(R u65 Z128 65)⟩,Z946,(R u100 Z1750 100),Z2850⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z591 u28 28),Z4158,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1375,(R u101 Z2317 101),Z3645⟩,⟨Z784,Z1541,Z2613,Z3915⟩⟩,⟨⟨⟨Z178,Z4011,Z178,Z178⟩,Z995,(R u100 Z1798 100),(R u121 Z2938 121)⟩,⟨⟨Z495,Z4088,Z495,Z495⟩,Z1187,(R u120 (R u100 Z2049 100) 120),Z3325⟩,⟨Z645,Z1426,Z2394,Z3746⟩,⟨Z806,Z1569,Z2656,Z3932⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z827,Z1602,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u21 Z1049 21),(R u101 Z1890 101),(R u121 Z3038 121)⟩,⟨⟨Z522,(R Z4123 u42 42),Z522,Z522⟩,(R u120 Z1228 120),(R (R Z2168 u110 110) u122 122),Z3501⟩,⟨(R Z719 u110 110),(R u21 Z1449 21),Z2432,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3978,(R u1 Z91 1),(R u1 Z91 1)⟩,Z923,(R Z1655 u128 128),Z2806⟩,⟨⟨Z396,Z4055,Z396,Z396⟩,(R u85 Z1104 85),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨Z555,Z4141,Z555,Z555⟩,(R Z1337 u122 122),(R Z2218 u108 108),Z3572⟩,⟨Z771,Z1514,(R Z2564 u49 49),Z3898⟩⟩,⟨⟨⟨Z149,(R Z3996 u42 42),Z149,Z149⟩,Z968,(R u100 Z1754 100),(R u120 Z2888 120)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u85 Z1156 85),Z2009,(R Z3258 u128 128)⟩,⟨⟨Z602,Z4165,Z602,Z602⟩,Z1387,Z2333,Z3663⟩,⟨Z788,Z1545,(R Z2619 u59 59),Z3919⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4015,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1013 u28 28),Z1808,(R u121 Z2942 121)⟩,⟨⟨Z499,Z4092,Z499,Z499⟩,(R Z1205 u56 56),(R u120 Z2053 120),Z3339⟩,⟨Z656,Z1430,Z2412,Z3762⟩,⟨Z810,Z1582,Z2677,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3942,(R u1 Z10 1),(R u1 Z10 1)⟩,Z815,Z1587,(R u100 Z2683 100)⟩,⟨⟨Z188,Z4020,Z188,Z188⟩,Z1026,(R u100 Z1847 100),(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z504,Z4100,Z504,Z504⟩,(R u120 Z1217 120),(R u121 Z2093 121),Z3417⟩,⟨(R Z669 u69 69),Z1435,Z2417,Z3787⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z862 65) 85),(R Z1627 u28 28),Z2753⟩,⟨⟨Z333,Z4042,Z333,Z333⟩,(R u85 Z1065 85),(R u101 Z1898 101),Z3052⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,(R u121 Z1274 121),Z2179,Z3517⟩,⟨Z747,(R u85 Z1487 85),(R Z2460 u64 64),Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3983,(R u1 Z104 1),(R u1 Z104 1)⟩,Z929,(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120)⟩,⟨⟨Z404,Z4060,Z404,Z404⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z560,Z4147,Z560,Z560⟩,(R (R Z1362 u25 25) u28 28),Z2229,Z3579⟩,⟨Z777,Z1532,(R Z2588 u122 122),Z3904⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4001,(R Z164 u36 36),(R Z164 u36 36)⟩,Z979,Z1765,(R u120 Z2908 120)⟩,⟨⟨Z471,(R Z4081 u42 42),Z471,Z471⟩,(R u85 Z1167 85),(R u100 Z2042 100),Z3263⟩,⟨(R Z614 u108 108),Z1392,Z2383,Z3689⟩,⟨Z793,Z1554,Z2643,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z820,Z1592,(R u100 Z2687 100)⟩,⟨⟨Z287,Z4027,Z287,Z287⟩,Z1032,(R (R u100 Z1866 100) u108 108),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z512,(R Z4115 u42 42),Z512,Z512⟩,(R u120 Z1221 120),(R u121 Z2106 121),Z3436⟩,⟨Z690,Z1439,Z2424,Z3821⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3967,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,(R (R Z1632 u28 28) u64 64),(R u120 Z2793 120)⟩,⟨⟨(R Z348 u69 69),Z4047,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z545,Z4133,Z545,Z545⟩,(R (R Z1309 u25 25) u28 28),(R (R Z2194 u41 41) u59 59),Z3545⟩,⟨Z757,Z1496,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3987,(R u65 Z125 65),(R u65 Z125 65)⟩,Z934,(R u101 (R u65 Z1704 65) 101),(R u120 Z2841 120)⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1128,(R u101 Z1987 101),Z3211⟩,⟨⟨(R Z588 u28 28),Z4153,(R Z588 u28 28),(R Z588 u28 28)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2278 37),Z3618⟩,⟨Z781,Z1538,(R Z2593 u122 122),Z3910⟩⟩,⟨⟨⟨Z175,Z4006,Z175,Z175⟩,Z985,(R Z1788 u36 36),(R u121 Z2935 121)⟩,⟨⟨Z489,Z4085,Z489,Z489⟩,(R u85 Z1171 85),Z2046,Z3321⟩,⟨Z618,Z1423,Z2389,Z3721⟩,⟨Z797,Z1560,Z2647,(R Z3929 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z824,Z1598,(R u120 Z2691 120)⟩,⟨⟨Z293,Z4033,Z293,Z293⟩,Z1039,(R (R u100 Z1870 100) u108 108),(R u121 Z3029 121)⟩,⟨⟨Z519,(R Z4119 u42 42),Z519,Z519⟩,Z1225,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3465⟩,⟨Z705,Z1443,Z2428,Z3854⟩⟩,⟨⟨⟨Z87,Z3972,Z87,Z87⟩,Z908,Z1646,Z2797⟩,⟨⟨Z359,Z4051,Z359,Z359⟩,(R u21 Z1078 21),(R u101 Z1938 101),(R u121 Z3138 121)⟩,⟨⟨Z550,Z4138,Z550,Z550⟩,Z1328,Z2214,Z3564⟩,⟨Z765,Z1511,(R u121 Z2516 121),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3991,(R u65 Z129 65),(R u65 Z129 65)⟩,Z957,(R u100 Z1751 100),Z2852⟩,⟨⟨(R u65 Z447 65),Z4070,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z596,Z4159,Z596,Z596⟩,Z1377,(R u101 Z2320 101),Z3649⟩,⟨Z785,Z1542,(R (R Z2615 u49 49) u59 59),Z3916⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4012,(R u100 Z180 100),(R u100 Z180 100)⟩,Z996,(R u100 Z1799 100),(R u121 Z2939 121)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,Z1193,(R u100 Z2050 100),Z3327⟩,⟨Z647,Z1427,Z2401,Z3756⟩,⟨Z807,Z1571,Z2662,Z3933⟩⟩⟩,⟨⟨⟨⟨Z35,Z3959,Z35,Z35⟩,Z829,Z1603,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z308,Z4037,Z308,Z308⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 Z3039 121)⟩,⟨⟨Z528,Z4124,Z528,Z528⟩,Z1229,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3508⟩,⟨(R Z720 u110 110),(R u85 Z1475 85),Z2434,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3979,(R u1 Z92 1),(R u1 Z92 1)⟩,Z924,(R Z1656 u128 128),Z2823⟩,⟨⟨Z400,Z4056,Z400,Z400⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z3155⟩,⟨⟨Z556,Z4142,Z556,Z556⟩,(R Z1338 u122 122),(R Z2219 u108 108),Z3574⟩,⟨Z772,Z1516,Z2579,Z3899⟩⟩,⟨⟨⟨Z152,Z3997,Z152,Z152⟩,Z969,Z1755,(R u120 Z2889 120)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R u85 Z1157 85),Z2011,(R Z3259 u128 128)⟩,⟨⟨Z603,Z4166,Z603,Z603⟩,Z1388,Z2344,Z3665⟩,⟨Z789,Z1546,(R (R Z2620 u49 49) u59 59),Z3920⟩⟩,⟨⟨⟨Z184,Z4016,Z184,Z184⟩,(R Z1014 u28 28),Z1809,(R u121 Z2943 121)⟩,⟨⟨Z500,Z4093,Z500,Z500⟩,Z1213,(R u120 (R u100 Z2054 100) 120),Z3341⟩,⟨Z660,Z1431,Z2413,Z3763⟩,⟨Z811,Z1583,(R u120 (R u100 Z2679 100) 120),Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z816,Z1588,(R u120 Z2684 120)⟩,⟨⟨Z247,(R Z4023 u42 42),Z247,Z247⟩,Z1027,(R u100 Z1848 100),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z505,Z4101,Z505,Z505⟩,(R u120 Z1218 120),(R u121 Z2096 121),Z3432⟩,⟨(R Z670 u69 69),Z1436,Z2418,Z3789⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z868 65) 85),(R (R Z1628 u28 28) u64 64),(R u120 Z2790 120)⟩,⟨⟨Z334,Z4043,Z334,Z334⟩,(R u85 Z1066 85),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z542,Z4130,Z542,Z542⟩,(R u121 Z1277 121),Z2188,Z3519⟩,⟨Z749,(R u85 Z1488 85),(R Z2461 u64 64),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R u65 Z116 65),(R u65 Z116 65)⟩,Z930,(R u101 (R u65 Z1692 65) 101),(R u120 Z2838 120)⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,(R u85 Z1110 85),(R u37 Z1974 37),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z564,Z4148,Z564,Z564⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2230,Z3613⟩,⟨Z778,Z1533,(R Z2589 u122 122),Z3905⟩⟩,⟨⟨⟨Z172,Z4002,Z172,Z172⟩,Z980,Z1782,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z473,(R Z4082 u42 42),Z473,Z473⟩,(R u85 Z1168 85),(R u120 (R u100 Z2043 100) 120),Z3317⟩,⟨(R Z615 u108 108),Z1393,Z2385,Z3690⟩,⟨Z794,Z1557,Z2644,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z821,Z1595,Z2688⟩,⟨⟨Z288,Z4028,Z288,Z288⟩,Z1036,(R u100 Z1867 100),(R u121 Z3026 121)⟩,⟨⟨Z515,(R Z4116 u42 42),Z515,Z515⟩,Z1222,(R u121 Z2109 121),Z3437⟩,⟨Z695,Z1440,Z2425,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3968,(R u65 Z69 65),(R u65 Z69 65)⟩,Z896,Z1634,(R u120 Z2794 120)⟩,⟨⟨(R Z349 u69 69),Z4048,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,Z1320,(R Z2195 u59 59),Z3547⟩,⟨Z760,Z1500,(R (R Z2485 u110 110) u128 128),Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3988,(R u65 Z126 65),(R u65 Z126 65)⟩,Z936,Z1712,(R u120 Z2842 120)⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1129,(R u101 Z1995 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z589 u28 28),Z4156,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1372,(R u101 Z2313 101),Z3619⟩,⟨Z782,Z1539,Z2594,Z3911⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4007,(R u100 Z176 100),(R u100 Z176 100)⟩,Z988,(R u100 Z1796 100),(R u121 Z2936 121)⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,Z1180,(R u120 Z2047 120),Z3322⟩,⟨Z621,Z1424,Z2390,Z3722⟩,⟨Z804,Z1562,Z2649,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z825,Z1599,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z297 u69 69),Z4034,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1040,(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121)⟩,⟨⟨Z520,(R Z4121 u42 42),Z520,Z520⟩,(R u120 Z1226 120),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3467⟩,⟨Z709,Z1445,Z2429,Z3858⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3973,(R u1 Z89 1),(R u1 Z89 1)⟩,Z920,Z1653,Z2798⟩,⟨⟨Z372,Z4052,Z372,Z372⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u121 Z3143 121)⟩,⟨⟨Z551,Z4139,Z551,Z551⟩,Z1331,Z2215,Z3569⟩,⟨Z766,Z1512,Z2537,Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,Z959,(R u100 Z1752 100),Z2858⟩,⟨⟨(R u65 Z449 65),Z4071,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z597,Z4160,Z597,Z597⟩,Z1384,(R u101 Z2322 101),Z3651⟩,⟨Z786,Z1543,(R (R Z2616 u49 49) u59 59),Z3917⟩⟩,⟨⟨⟨Z181,Z4013,Z181,Z181⟩,Z999,(R u100 Z1800 100),(R u121 Z2940 121)⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,Z1196,(R u120 Z2051 120),Z3328⟩,⟨Z648,Z1428,Z2409,Z3758⟩,⟨Z808,Z1572,(R u120 Z2674 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z830,Z1604,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z309,(R Z4039 u42 42),Z309,Z309⟩,(R u85 Z1060 85),(R u101 Z1894 101),(R u121 Z3040 121)⟩,⟨⟨Z531,Z4125,Z531,Z531⟩,(R u121 Z1265 121),Z2170,Z3510⟩,⟨(R Z721 u110 110),(R u85 Z1478 85),Z2435,Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3980,(R u1 Z101 1),(R u1 Z101 1)⟩,Z925,(R Z1657 u128 128),Z2824⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z3158⟩,⟨⟨Z557,Z4143,Z557,Z557⟩,(R Z1339 u122 122),(R Z2220 u108 108),Z3575⟩,⟨Z773,Z1527,Z2580,Z3901⟩⟩,⟨⟨⟨Z155,Z3998,Z155,Z155⟩,Z970,Z1756,(R u120 Z2898 120)⟩,⟨⟨Z460,Z4076,Z460,Z460⟩,(R u85 Z1158 85),Z2020,(R Z3260 u128 128)⟩,⟨⟨Z605,Z4167,Z605,Z605⟩,Z1389,Z2345,Z3666⟩,⟨Z790,Z1547,Z2630,Z3921⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4017,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1015 u28 28),Z1811,(R u121 Z2944 121)⟩,⟨⟨Z501,Z4097,Z501,Z501⟩,Z1214,(R u100 Z2055 100),Z3351⟩,⟨(R Z665 u69 69),Z1432,Z2414,Z3764⟩,⟨Z812,Z1584,(R u120 Z2680 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,Z818,Z1589,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,Z1029,(R u100 Z1850 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,Z1219,(R u121 Z2100 121),Z3433⟩,⟨Z671,Z1437,Z2420,Z3792⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z873 65) 85),(R (R Z1629 u28 28) u64 64),(R u120 Z2791 120)⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,(R u85 Z1068 85),Z1905,(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,Z1282,(R (R Z2191 u41 41) u59 59),Z3521⟩,⟨Z751,(R u85 Z1490 85),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3985,(R u65 Z117 65),(R u65 Z117 65)⟩,Z932,(R u101 (R u65 Z1698 65) 101),(R u120 Z2839 120)⟩,⟨⟨(R u1 Z411 1),Z4063,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z565,Z4151,Z565,Z565⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2233,Z3614⟩,⟨Z779,Z1536,(R Z2591 u122 122),(R Z3907 u42 42)⟩⟩,⟨⟨⟨Z173,Z4003,Z173,Z173⟩,Z982,Z1785,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨(R Z484 u42 42),Z4083,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u85 Z1169 85),(R u100 Z2044 100),Z3318⟩,⟨(R Z616 u108 108),Z1421,Z2387,Z3716⟩,⟨Z795,Z1558,Z2645,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,Z822,Z1596,(R u100 Z2689 100)⟩,⟨⟨Z289,Z4031,Z289,Z289⟩,Z1037,(R (R u100 Z1868 100) u108 108),(R u121 Z3027 121)⟩,⟨⟨Z516,(R Z4117 u42 42),Z516,Z516⟩,(R u120 Z1223 120),Z2112,Z3439⟩,⟨Z700,Z1441,Z2426,Z3825⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3970 u42 42),(R u65 Z70 65),(R u65 Z70 65)⟩,Z898,Z1635,(R u120 Z2795 120)⟩,⟨⟨(R Z350 u69 69),Z4049,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1076,(R u101 Z1935 101),(R u121 Z3132 121)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,Z1325,(R (R Z2196 u41 41) u59 59),Z3551⟩,⟨Z761,Z1501,(R (R Z2486 u108 108) u128 128),Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3989,(R u65 Z127 65),(R u65 Z127 65)⟩,Z945,(R u100 Z1749 100),Z2849⟩,⟨⟨(R u65 Z441 65),(R Z4068 u42 42),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z590 u28 28),Z4157,(R Z590 u28 28),(R Z590 u28 28)⟩,Z1373,(R u101 Z2316 101),Z3620⟩,⟨Z783,Z1540,Z2601,Z3913⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4008,(R u100 Z177 100),(R u100 Z177 100)⟩,Z989,(R u100 Z1797 100),(R u121 Z2937 121)⟩,⟨⟨Z492,Z4087,Z492,Z492⟩,Z1182,(R u100 Z2048 100),Z3323⟩,⟨Z622,Z1425,Z2392,Z3724⟩,⟨Z805,Z1563,Z2651,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z826,Z1600,(R u100 Z2693 100)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1041,(R u101 Z1889 101),(R u121 Z3037 121)⟩,⟨⟨Z521,(R Z4122 u42 42),Z521,Z521⟩,(R u120 Z1227 120),(R (R Z2167 u108 108) u122 122),Z3488⟩,⟨Z718,Z1446,Z2430,Z3860⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3974,(R u1 Z90 1),(R u1 Z90 1)⟩,Z922,(R Z1654 u128 128),Z2804⟩,⟨⟨Z395,(R Z4054 u42 42),Z395,Z395⟩,(R u85 Z1103 85),(R Z1957 u110 110),(R u121 Z3144 121)⟩,⟨⟨Z554,Z4140,Z554,Z554⟩,(R Z1336 u122 122),(R Z2217 u108 108),Z3570⟩,⟨Z770,Z1513,Z2541,Z3897⟩⟩,⟨⟨⟨Z141,(R Z3995 u42 42),Z141,Z141⟩,Z967,(R u100 Z1753 100),(R u120 Z2886 120)⟩,⟨⟨(R u65 Z450 65),Z4072,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1142 21),(R u101 Z2000 101),Z3257⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1385,(R Z2325 u110 110),Z3661⟩,⟨Z787,Z1544,(R (R Z2618 u49 49) u59 59),Z3918⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4014,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1011 u28 28),(R u100 Z1801 100),(R u121 Z2941 121)⟩,⟨⟨Z498,Z4091,Z498,Z498⟩,Z1199,Z2052,Z3333⟩,⟨Z654,Z1429,Z2411,Z3760⟩,⟨Z809,Z1580,(R u100 Z2676 100),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R u1 Z836 1) 21),Z1605,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z331,Z4040,Z331,Z331⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R u121 Z3041 121)⟩,⟨⟨Z532,Z4126,Z532,Z532⟩,(R u121 Z1268 121),Z2175,Z3512⟩,⟨(R Z723 u110 110),(R u85 Z1481 85),(R Z2458 u64 64),Z3864⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3981,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R Z1658 u128 128),(R Z2829 u56 56)⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z3193⟩,⟨⟨Z558,Z4145,Z558,Z558⟩,(R Z1340 u122 122),(R Z2221 u108 108),Z3577⟩,⟨Z774,Z1529,Z2583,Z3902⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z971,Z1758,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,(R u85 Z1159 85),Z2026,(R Z3261 u128 128)⟩,⟨Z612,Z1390,(R Z2354 u42 42),Z3668⟩,⟨Z791,Z1550,Z2641,Z3922⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4018,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1016,Z1817,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z502,Z4098,Z502,Z502⟩,(R u120 Z1215 120),(R u120 (R u100 Z2056 100) 120),Z3352⟩,⟨(R Z666 u69 69),Z1433,Z2415,Z3776⟩,⟨Z813,Z1585,(R u100 Z2681 100),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
