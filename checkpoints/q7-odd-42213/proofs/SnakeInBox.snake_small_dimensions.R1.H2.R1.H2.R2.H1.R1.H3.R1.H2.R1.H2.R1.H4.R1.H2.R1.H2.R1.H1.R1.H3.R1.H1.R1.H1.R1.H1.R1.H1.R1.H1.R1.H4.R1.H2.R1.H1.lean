import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2726478 : Store4 := (node (node (node (node (node (lf 155655) (lf 9076653869361651925158) (lf 68726792429613) (lf 155655)) (node (lf 12147925125) (lf 11732417495893935570990) (lf 1024117) (lf 12147925125)) (node (lf 56628540137479) (lf 15906513101) (lf 3252619) (lf 56628540137479)) (node (lf 7449468967) (lf 778331) (lf 3219847) (lf 7449468967))) (node (node (lf 13221798021) (lf 12685107379) (lf 17114718439) (lf 13221798021)) (node (lf 1270046982634954770) (lf 35738289045536) (lf 8523849851) (lf 1270046982634954770)) (node (lf 26940786663461) (lf 8781650092566125265038) (lf 3309863) (lf 26940786663461)) (node (lf 11879702697) (lf 6913040483) (lf 139648446742556) (lf 11879702697))) (node (node (lf 2751537159) (lf 33538661785629) (lf 1153052362330144944) (lf 2751537159)) (node (lf 532513) (lf 15369543813) (lf 563017031415988284) (lf 532513)) (node (lf 101716168319113) (lf 1810581) (lf 3309887) (lf 101716168319113)) (node (lf 11289668611578937106450) (lf 1892455) (lf 100067638165556) (lf 11289668611578937106450))) (node (node (lf 3422740499) (lf 103915996946589) (lf 2023669) (lf 3422740499)) (node (lf 125905692598437) (lf 1908873) (lf 141304358887615) (lf 125905692598437)) (node (lf 7315267629) (lf 14832853147) (lf 3293521) (lf 7315267629)) (node (lf 103915996881045) (lf 7047274597) (lf 138553766936676) (lf 103915996881045)))) (node (node (node (lf 9798992004) (lf 9076653868811560468630) (lf 16980484325) (lf 9798992004)) (node (lf 3691175943) (lf 140200686117051) (lf 8389566517) (lf 3691175943)) (node (lf 100617059377319) (lf 5436465223) (lf 3350935) (lf 100617059377319)) (node (lf 12819226791) (lf 8523604047) (lf 100065222246416) (lf 12819226791))) (node (node (lf 2617434119) (lf 1548349) (lf 17114718383) (lf 2617434119)) (node (lf 1286173) (lf 141300197695649) (lf 8523833403) (lf 1286173)) (node (lf 468400752277372964) (lf 1513254010252525584) (lf 3244331) (lf 468400752277372964)) (node (lf 11879686313) (lf 4280131071041755430980) (lf 1572928) (lf 11879686313))) (node (node (lf 9740061023700435124228) (lf 95507501207548606221221916) (lf 1153051262549885104) (lf 9740061023700435124228)) (node (lf 12886220944) (lf 1468229558850871302) (lf 9445872513900345131228) (lf 12886220944)) (node (lf 8560081976655523119240) (lf 5570617367) (lf 3227975) (lf 8560081976655523119240)) (node (lf 12550856883) (lf 56631493189671) (lf 138550545711156) (lf 12550856883))) (node (node (lf 10403111059) (lf 7084401006900703232156) (lf 2007219) (lf 10403111059)) (node (lf 125906229502117) (lf 181425459019852) (lf 9445881521099197104318) (lf 125906229502117)) (node (lf 11879686309) (lf 8389369933) (lf 3318163) (lf 11879686309)) (node (lf 9002839869819446395028) (lf 15638257893) (lf 139654889193596) (lf 9002839869819446395028)))) (node (node (node (lf 4630585349) (lf 106115288703145) (lf 16980484269) (lf 4630585349)) (node (lf 3691175943) (lf 140200551866551) (lf 16980549813) (lf 3691175943)) (node (lf 127005875314855) (lf 7449731143) (lf 3326217) (lf 127005875314855)) (node (lf 35737416622121) (lf 17047478490) (lf 1277980) (lf 35737416622121))) (node (node (lf 10134560903) (lf 68723570860085) (lf 16040960209) (lf 10134560903)) (node (lf 8117414157133615890572) (lf 9445602264933327044768) (lf 16980598971) (lf 8117414157133615890572)) (node (lf 101716168335525) (lf 1728595) (lf 3211569) (lf 101716168335525)) (node (lf 11879653521) (lf 130307497681061) (lf 2080894) (lf 11879653521))) (node (node (lf 11342585993) (lf 103916399665309) (lf 958515) (lf 11342585993)) (node (lf 29139809902597) (lf 126457663250566) (lf 9335178535360133824700) (lf 29139809902597)) (node (lf 483373) (lf 5503500310) (lf 3195211) (lf 483373)) (node (lf 33538661720085) (lf 468430992672604198) (lf 126456051843126) (lf 33538661720085))) (node (node (lf 1946329093) (lf 1564735) (lf 2023603) (lf 1946329093)) (node (lf 1026915284316102788) (lf 14631420108) (lf 141304359002305) (lf 1026915284316102788)) (node (lf 11611185293) (lf 16980353243) (lf 3342701) (lf 11611185293)) (node (lf 34088551858214) (lf 15638257833) (lf 34088551858214) (lf 34088551858214)))) (node (node (node (lf 10000343173) (lf 1531963) (lf 69826438291503) (lf 10000343173)) (node (lf 2147663892) (lf 1581121) (lf 17114783975) (lf 2147663892)) (node (lf 1035923583082487942) (lf 14966972615) (lf 3227941) (lf 1035923583082487942)) (node (lf 35737416605713) (lf 6308986912) (lf 105563585773596) (lf 35737416605713))) (node (node (lf 13355901063) (lf 68723839311925) (lf 17248919761) (lf 13355901063)) (node (lf 2214830097) (lf 15369609413) (lf 2072701) (lf 2214830097)) (node (lf 128104984289447) (lf 1728659) (lf 3178813) (lf 128104984289447)) (node (lf 3959857203) (lf 8707908163813707907236) (lf 125355600674856) (lf 3959857203))) (node (node (lf 44533509398537) (lf 106115557138589) (lf 811091) (lf 44533509398537)) (node (lf 55528894275589) (lf 1712325) (lf 69827176546398) (lf 55528894275589)) (node (lf 12483674284) (lf 8255152219) (lf 3342667) (lf 12483674284)) (node (lf 522446697188851732) (lf 8781695141208057757862) (lf 126456722931776) (lf 522446697188851732))) (node (node (lf 10537312403) (lf 69823350956087) (lf 1859795) (lf 10537312403)) (node (lf 30239321546759) (lf 7315529805) (lf 3162371) (lf 30239321546759)) (node (lf 3288719399) (lf 16980353181) (lf 3309935) (lf 3288719399)) (node (lf 101717107957927) (lf 15638241449) (lf 101717107957927) (lf 101717107957927))))) (node (node (node (node (lf 141838207991812) (lf 9076653869361651925142) (lf 68726792233005) (lf 141838207991812)) (node (lf 1237015) (lf 11732696719620923932718) (lf 958565) (lf 1237015)) (node (lf 10846928735012546469894) (lf 15906480325) (lf 3260675) (lf 10846928735012546469894)) (node (lf 7449600047) (lf 8523604059) (lf 3309947) (lf 7449600047))) (node (node (lf 1543577607) (lf 12685107355) (lf 16040911055) (lf 1543577607)) (node (lf 1270064576834273307) (lf 35738154827808) (lf 8389615707) (lf 1270064576834273307)) (node (lf 22542605918217) (lf 1712209) (lf 3326247) (lf 22542605918217)) (node (lf 106114751783057) (lf 15504023779) (lf 1376296) (lf 106114751783057))) (node (node (lf 1140924421) (lf 68723570810925) (lf 1071986469257216176) (lf 1140924421)) (node (lf 4362346513) (lf 1630279) (lf 563017030879117372) (lf 4362346513)) (node (lf 128105521160357) (lf 14832672917) (lf 3326271) (lf 128105521160357)) (node (lf 12282405043) (lf 61029942616135) (lf 105565196386356) (lf 12282405043))) (node (node (lf 3025491222364862709779) (lf 139100905971885) (lf 2056437) (lf 3025491222364862709779)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 9445881521099734106334) (lf 99517145063557)) (node (lf 4094009381) (lf 1810525) (lf 3178845) (lf 4094009381)) (node (lf 6936804533563976614036) (lf 57731273498665) (lf 139653278580836) (lf 6936804533563976614036)))) (node (node (node (lf 1089541) (lf 106115288719541) (lf 15906676941) (lf 1089541)) (node (lf 188423) (lf 106115691372719) (lf 7852564533) (lf 188423)) (node (lf 96218610196615) (lf 6376005711) (lf 3178761) (lf 96218610196615)) (node (lf 16040452263) (lf 8523604059) (lf 126453501706256) (lf 16040452263))) (node (node (lf 4764917767) (lf 35738222026805) (lf 16040714415) (lf 4764917767)) (node (lf 51131384569877) (lf 9445602264933595545776) (lf 13946306041455445753914) (lf 51131384569877)) (node (lf 468396903785332744) (lf 1712335) (lf 3260715) (lf 468396903785332744)) (node (lf 12953460909) (lf 4280131071041755430948) (lf 1867876) (lf 12953460909))) (node (node (lf 9731907719) (lf 95509714816837451367415836) (lf 1007733) (lf 9731907719)) (node (lf 1351717) (lf 15503843527) (lf 9445872513900345131196) (lf 1351717)) (node (lf 8560118005452542083208) (lf 6375923735) (lf 3293511) (lf 8560118005452542083208)) (node (lf 12282388627) (lf 61029808136231) (lf 139650057355316) (lf 12282388627))) (node (node (lf 1220629) (lf 9298023808194401697948) (lf 2056439) (lf 1220629)) (node (lf 125905692565637) (lf 1695949) (lf 9445881518900173848766) (lf 125905692565637)) (node (lf 12685025453) (lf 6241755165) (lf 3178861) (lf 12685025453)) (node (lf 9002857884217955877012) (lf 15638257893) (lf 9002857884217955877012) (lf 9002857884217955877012)))) (node (node (node (lf 2483200005) (lf 105565532897460) (lf 1135037413527748780) (lf 2483200005)) (node (lf 10134634630) (lf 140200551833775) (lf 2007269) (lf 10134634630)) (node (lf 127004935774343) (lf 7449862223) (lf 3277077) (lf 127004935774343)) (node (lf 26941189333009) (lf 17047478478) (lf 92369446043676) (lf 26941189333009))) (node (node (lf 11208302727) (lf 68723570860061) (lf 16040960177) (lf 11208302727)) (node (lf 1318945) (lf 9445602263833815416992) (lf 17114816731) (lf 1318945)) (node (lf 92919941079177) (lf 745555) (lf 3244337) (lf 92919941079177)) (node (lf 12953460881) (lf 130307497435301) (lf 98967321215016) (lf 12953460881))) (node (node (lf 918828891648401540) (lf 139100906021045) (lf 1007715) (lf 918828891648401540)) (node (lf 55528894308389) (lf 1630405) (lf 9445872510601273245884) (lf 55528894308389)) (node (lf 163831125229612) (lf 6308806678) (lf 3244363) (lf 163831125229612)) (node (lf 270245118056103956) (lf 131407143297191) (lf 138550679928886) (lf 270245118056103956))) (node (node (lf 3557007381) (lf 35738356244535) (lf 2056419) (lf 3557007381)) (node (lf 1026919682631049348) (lf 1679437) (lf 17249067201) (lf 1026919682631049348)) (node (lf 15906218149) (lf 14832853149) (lf 3211631) (lf 15906218149)) (node (lf 34088551858198) (lf 15638257833) (lf 34088551858198) (lf 34088551858198)))) (node (node (node (lf 11074084997) (lf 4228358203) (lf 61029808201775) (lf 11074084997)) (node (lf 1476558856) (lf 35738356260913) (lf 17114783927) (lf 1476558856)) (node (lf 1035927981128999046) (lf 16040714439) (lf 3162407) (lf 1035927981128999046)) (node (lf 35737416572945) (lf 6308888608) (lf 125354795368476) (lf 35737416572945))) (node (node (lf 13356032135) (lf 35738221912093) (lf 17248919729) (lf 13356032135)) (node (lf 4362346525) (lf 1876165) (lf 68726792364093) (lf 4362346525)) (node (lf 101716168335497) (lf 1810643) (lf 3277117) (lf 101716168335497)) (node (lf 3557187603) (lf 9003056068993060733092) (lf 126455112319016) (lf 3557187603))) (node (node (lf 7674638247921714299016) (lf 139101174472885) (lf 811059) (lf 7674638247921714299016)) (node (lf 10773348923201055662084) (lf 1908933) (lf 69827176546366) (lf 10773348923201055662084)) (node (lf 1417261) (lf 4501428942933745877018) (lf 3178833) (lf 1417261)) (node (lf 522450545680875540) (lf 9076843046387410583718) (lf 138551351017536) (lf 522450545680875540))) (node (node (lf 12147925139) (lf 69823350956079) (lf 1859763) (lf 12147925139)) (node (lf 56628540153895) (lf 6241755205) (lf 3187075) (lf 56628540153895)) (node (lf 4228259887) (lf 139103053652125) (lf 3342703) (lf 4228259887)) (node (lf 100617327796375) (lf 1908905) (lf 100617327796375) (lf 100617327796375))))) (node (node (node (node (lf 1106053) (lf 9076626847213796245654) (lf 1639370194458083372) (lf 1106053)) (node (lf 3691175955) (lf 11732696719070832541742) (lf 958517) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 15906611405) (lf 3293443) (lf 10847144907794660253702)) (node (lf 11879702695) (lf 778319) (lf 85771570872336) (lf 11879702695))) (node (node (lf 2617319431) (lf 16845889723) (lf 16040911023) (lf 2617319431)) (node (lf 119857237680274) (lf 106115691323553) (lf 8389615675) (lf 119857237680274)) (node (lf 26940786663433) (lf 5436465169) (lf 3162411) (lf 26940786663433)) (node (lf 12953460911) (lf 15436906723) (lf 1474612) (lf 12953460911))) (node (node (lf 2751537157) (lf 68723570810909) (lf 1153052362329948336) (lf 2751537157)) (node (lf 106113677893777) (lf 6912860231) (lf 563013732344234044) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 1098999269451923604) (lf 3350935) (lf 6789194545579406164104)) (node (lf 12550840499) (lf 57731273252903) (lf 125356405981236) (lf 12550840499))) (node (node (lf 10134659219) (lf 139100905971869) (lf 2007267) (lf 10134659219)) (node (lf 125906229469349) (lf 745549) (lf 9445881521099734106302) (lf 125906229469349)) (node (lf 7315234853) (lf 8389369947) (lf 3277149) (lf 7315234853)) (node (lf 9002857885867424759972) (lf 7047274537) (lf 138553901154406) (lf 9002857885867424759972)))) (node (node (node (lf 1409359877) (lf 101717107974313) (lf 15906676909) (lf 1409359877)) (node (lf 450583) (lf 140200686117047) (lf 16980549861) (lf 450583)) (node (lf 127005338443943) (lf 7449747535) (lf 3211529) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 8523604047) (lf 138548129792016) (lf 8781505959783715618958))) (node (node (lf 4765048839) (lf 35738222026781) (lf 140203773452463) (lf 4765048839)) (node (lf 6936696433977169445004) (lf 9445602264933595545760) (lf 17114833147) (lf 6936696433977169445004)) (node (lf 468400752277356552) (lf 1712333) (lf 3309867) (lf 468400752277356552)) (node (lf 11879686289) (lf 4280113054993776934948) (lf 1884262) (lf 11879686289))) (node (node (lf 11342520455) (lf 106115557187765) (lf 958563) (lf 11342520455)) (node (lf 29140078370853) (lf 13893165191) (lf 9445872513900345000124) (lf 29140078370853)) (node (lf 8560118009301034123400) (lf 6308905030) (lf 3342663) (lf 8560118009301034123400)) (node (lf 1482805) (lf 495453140528414790) (lf 105565330604086) (lf 1482805))) (node (node (lf 1946329107) (lf 9298023808194401632412) (lf 2023651) (lf 1946329107)) (node (lf 125906229436549) (lf 1794253) (lf 9408965512754617893054) (lf 125906229436549)) (node (lf 15906250925) (lf 8389369885) (lf 3244397) (lf 15906250925)) (node (lf 9002857885867424645268) (lf 128108608659625) (lf 9002857885867424645268) (lf 9002857885867424645268)))) (node (node (node (lf 4630683653) (lf 105565532897448) (lf 1957999) (lf 4630683653)) (node (lf 2214780949) (lf 1144019871287689390) (lf 16443547829) (lf 2214780949)) (node (lf 127005875364007) (lf 14966989007) (lf 3195163) (lf 127005875364007)) (node (lf 35737416605737) (lf 6376103969) (lf 98966515908636) (lf 35737416605737))) (node (node (lf 13355835527) (lf 35738221977645) (lf 17248936113) (lf 13355835527)) (node (lf 4362346525) (lf 1613893) (lf 17114816699) (lf 4362346525)) (node (lf 101716705222823) (lf 679955) (lf 3227955) (lf 101716705222823)) (node (lf 1466419) (lf 9003074085041039229124) (lf 100066832859176) (lf 1466419))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 1007699) (lf 918828892453707908)) (node (lf 55528088969221) (lf 1712327) (lf 2089087) (lf 55528088969221)) (node (lf 1433773) (lf 6376104027) (lf 3260747) (lf 1433773)) (node (lf 522450545680990244) (lf 9076870068535266394310) (lf 139650191573046) (lf 522450545680990244))) (node (node (lf 3556941829) (lf 69823350956091) (lf 2056403) (lf 3556941829)) (node (lf 1368103) (lf 5436448837) (lf 17249050817) (lf 1368103)) (node (lf 15906349229) (lf 16980353229) (lf 3244399) (lf 15906349229)) (node (lf 30239925518358) (lf 1908965) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 11074117765) (lf 4228341811) (lf 1648378493358686254) (lf 11074117765)) (node (lf 2147663880) (lf 35738289143856) (lf 16577781943) (lf 2147663880)) (node (lf 1035927981531652230) (lf 16040845519) (lf 3211559) (lf 1035927981531652230)) (node (lf 11215841098488869093392) (lf 6174670880) (lf 126454307012636) (lf 11215841098488869093392))) (node (node (lf 1122313) (lf 68723839311917) (lf 15906513073) (lf 1122313)) (node (lf 4362346513) (lf 15369543813) (lf 563017031416119388) (lf 4362346513)) (node (lf 101716705222821) (lf 1728661) (lf 3211583) (lf 101716705222821)) (node (lf 3959873587) (lf 9003074083391570215076) (lf 138549740404776) (lf 3959873587))) (node (node (lf 1543675923) (lf 139101174472877) (lf 679987) (lf 1543675923)) (node (lf 99517413531813) (lf 1613961) (lf 69827176415294) (lf 99517413531813)) (node (lf 3288703013) (lf 14967087323) (lf 3211601) (lf 3288703013)) (node (lf 103916265447573) (lf 9076870068535266164902) (lf 139650862661696) (lf 103916265447573))) (node (node (lf 10537312389) (lf 69823216705591) (lf 1728691) (lf 10537312389)) (node (lf 56627600613383) (lf 7315497029) (lf 3195139) (lf 56627600613383)) (node (lf 7449485359) (lf 1135028616763637916) (lf 3252619) (lf 7449485359)) (node (lf 105015642742935) (lf 1941613) (lf 105015642742935) (lf 105015642742935))))) (node (node (node (node (lf 1204357) (lf 9076653869361651826838) (lf 1639378441399271468) (lf 1204357)) (node (lf 188435) (lf 106115691405495) (lf 8389566565) (lf 188435)) (node (lf 10847144912193109417990) (lf 1695823) (lf 3326211) (lf 10847144912193109417990)) (node (lf 12819243183) (lf 1040479) (lf 1179664) (lf 12819243183))) (node (node (lf 4764803079) (lf 9224227824150620029082) (lf 17114718415) (lf 4764803079)) (node (lf 119859250946194) (lf 141300197695665) (lf 8523833435) (lf 119859250946194)) (node (lf 26940786647049) (lf 5436448785) (lf 3195179) (lf 26940786647049)) (node (lf 106114751766697) (lf 1876069) (lf 1490998) (lf 106114751766697))) (node (node (lf 2751602697) (lf 68723570745373) (lf 1153052362061512880) (lf 2751602697)) (node (lf 10805805200) (lf 6912794631) (lf 139104127525053) (lf 10805805200)) (node (lf 8560118009301034123428) (lf 6376022087) (lf 3342661) (lf 8560118009301034123428)) (node (lf 12148170899) (lf 61029808365639) (lf 126455917625396) (lf 12148170899))) (node (node (lf 12013707411) (lf 139100905906333) (lf 2007251) (lf 12013707411)) (node (lf 125905424130181) (lf 745551) (lf 9445881521099733975230) (lf 125905424130181)) (node (lf 7315365933) (lf 6241869853) (lf 3342685) (lf 7315365933)) (node (lf 9002857885867424759956) (lf 7047258153) (lf 139653412798566) (lf 9002857885867424759956)))) (node (node (node (lf 2483101701) (lf 106115288719529) (lf 16980484301) (lf 2483101701)) (node (lf 3691175955) (lf 140200686117039) (lf 2072821) (lf 3691175955)) (node (lf 100616656707719) (lf 6375989319) (lf 3227913) (lf 100616656707719)) (node (lf 1450033) (lf 14967062734) (lf 139647641436176) (lf 1450033))) (node (node (lf 9597689991) (lf 68723839311931) (lf 1144045712428351662) (lf 9597689991)) (node (lf 8117288054694580748428) (lf 9445602264933595480224) (lf 16980599003) (lf 8117288054694580748428)) (node (lf 97318121824421) (lf 1712273) (lf 3326251) (lf 97318121824421)) (node (lf 12953460905) (lf 4280131071041755185188) (lf 2064508) (lf 12953460905))) (node (node (lf 11342520453) (lf 139101174472891) (lf 958547) (lf 11342520453)) (node (lf 55528357437477) (lf 15503777927) (lf 9445872513899808129212) (lf 55528357437477)) (node (lf 8560118009301034107016) (lf 6308904982) (lf 3162443) (lf 8560118009301034107016)) (node (lf 29140480991253) (lf 495453140528414758) (lf 125356540198966) (lf 29140480991253))) (node (node (lf 3556941843) (lf 9298023808193998979228) (lf 2023635) (lf 3556941843)) (node (lf 810742502202318980) (lf 1794255) (lf 17249067261) (lf 810742502202318980)) (node (lf 12684992677) (lf 12839492372788972978204) (lf 3309933) (lf 12684992677)) (node (lf 1499191) (lf 1908967) (lf 1499191) (lf 1499191)))) (node (node (node (lf 4630814725) (lf 105565532881064) (lf 69826438291535) (lf 4630814725)) (node (lf 1543675913) (lf 1144019321196298414) (lf 2007221) (lf 1543675913)) (node (lf 127005875298439) (lf 16040730831) (lf 3195173) (lf 127005875298439)) (node (lf 26941055115281) (lf 6308986960) (lf 100066027552796) (lf 26941055115281))) (node (node (lf 11208417415) (lf 35738221977629) (lf 17248919785) (lf 11208417415)) (node (lf 270365) (lf 178125984538628) (lf 16846119099) (lf 270365)) (node (lf 97318121824393) (lf 1794259) (lf 3309875) (lf 97318121824393)) (node (lf 3691421747) (lf 9003074085041039229092) (lf 105564391079976) (lf 3691421747))) (node (node (lf 113809185431687) (lf 106115557138605) (lf 1007667) (lf 113809185431687)) (node (lf 55528894341157) (lf 1630345) (lf 69826438225983) (lf 55528894341157)) (node (lf 1532077) (lf 6241869907) (lf 3293515) (lf 1532077)) (node (lf 522450545680990228) (lf 9076870068535266394278) (lf 125357211287616) (lf 522450545680990228))) (node (node (lf 10182836931262867980292) (lf 35738356211759) (lf 2056371) (lf 10182836931262867980292)) (node (lf 56628003282983) (lf 6241787981) (lf 141304291885248) (lf 56628003282983)) (node (lf 1433647) (lf 14832738461) (lf 3285391) (lf 1433647)) (node (lf 34088551759894) (lf 15638241449) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 11074183301) (lf 12819341499) (lf 1648386740299874350) (lf 11074183301)) (node (lf 2147647496) (lf 35738289143840) (lf 2056315) (lf 2147647496)) (node (lf 1384489) (lf 14966972559) (lf 3227943) (lf 1384489)) (node (lf 106114751783081) (lf 1859683) (lf 138548935098396) (lf 106114751783081))) (node (node (lf 1140924423) (lf 68723839311901) (lf 1153052362330144976) (lf 1140924423)) (node (lf 270353) (lf 15369609413) (lf 563017031416119356) (lf 270353)) (node (lf 97318121808009) (lf 14832787605) (lf 3277119) (lf 97318121808009)) (node (lf 3691405331) (lf 9003074085041038983332) (lf 139649252048936) (lf 3691405331))) (node (node (lf 3422724115) (lf 139101174472861) (lf 549502932790951986) (lf 3422724115)) (node (lf 95119098552453) (lf 1712265) (lf 69826371108926) (lf 95119098552453)) (node (lf 4094042157) (lf 16846135515) (lf 3244369) (lf 4094042157)) (node (lf 101716973625493) (lf 1908841) (lf 126459138850916) (lf 101716973625493))) (node (node (lf 12147990677) (lf 69823216672815) (lf 9224480056518695862450) (lf 12147990677)) (node (lf 56628540203047) (lf 7315628109) (lf 3227907) (lf 56628540203047)) (node (lf 4228243495) (lf 1826911) (lf 3187075) (lf 4228243495)) (node (lf 7010591510958326464662) (lf 68726792429645) (lf 7010591510958326464662) (lf 7010591510958326464662))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae16283850699 0x7fe0ff8471040d 0x78e0f1846903d9 0x13720f6c1c30405) (w 0xa3c0ac42078942 0x115426e42898512 0x134c23184ce851f 0xee423283be899f)) (q (w 0x11c423d83d68773 0x15402b805a877f 0x88c053405585e2 0xd3a02bc0af0162) (w 0x6dc0f9405b88ba 0x123c25684c8814f 0x2c625084c0815f 0x8dc111c07303ad))) (q (q (w 0x1712269c45d089e 0xf322f6c5c90812 0x13c426645ef8742 0x16042a845f1895a) (w 0x17d625684cc8be7 0x12b4146842109c9 0x16b42d785b1093a 0x115426c45f78b4e)) (q (w 0x17ee25684ca8bf3 0x14522fec27909b9 0x69c0ac45158b02 0x18060d782b28bff) (w 0xa12301c1b703b1 0x181622b81b909b2 0x74e0ed845103a5 0x155a0edc409099d)))) (q (q (q (w 0x54c174852d0ad2 0x182621481588c0f 0x182e03d81c703cd 0x14ba306c1af0555) (w 0x80a297c1530a12 0xa24155460f8936 0xeb2308c25b01ba 0x1244266461388b6)) (q (w 0x12c40ac461584ca 0x180e24286028c2f 0xdee1bd840f099d 0x56230cc10903fd) (w 0x11f41a242918522 0x125c07282bb03d6 0x18761fe84ce8c37 0x54a30fc4a709b9))) (q (q (w 0xc6c217452d8a5a 0x188e0d782b08c43 0x189620881a90891 0x532313c28f069d) (w 0xeea314c3fb035e 0x11740eb462b8576 0xba42f985728c5b 0x18be13d85f3883a)) (q (w 0x13fa318c4ad09c5 0x18ce00185290afa 0x18d6129826302b1 0xd3231bc1b703a9) (w 0x6dc0f84639870e 0x95413381588c77 0x141e284850684ab 0x1372284c1c908fd))))) (q (q (q (q (w 0x4a231ec271093e 0x7240ac463f81a6 0x111c0b6843e8c83 0x30411c829e8c87) (w 0x191e25a81588c8b 0x19261c3808d06a5 0xa325c3230739 0xaaa27fc50109fe)) (q (w 0x104a280c189030a 0xc0622084470602 0x15ea326c0470139 0x20c04c464f8a5e) (w 0x45432082028ca3 0x19560e181e48ca7 0x194c0e4822508fd 0x54a112c11502b2))) (q (q (w 0x14a40a946338c66 0x194e22983a88a53 0x5622a9c55305d1 0x9440ac4657849a) (w 0x5bc0f3425184c2 0x30405b859884c3 0x13ec27c80028cb3 0x13ee05b839889f3)) (q (w 0xe6232dc08306a5 0x22404e465d86fe 0x19860e482268cbf 0x1392331c06b0131) (w 0x9d43274665895a 0x136426e8183083a 0x199e0db81f48c9f 0x19a61a8845d03e9)))) (q (q (q (w 0x27a160c2c10775 0x115c260466b80ea 0x19be0da82028cdb 0x11fa338c3870b7d) (w 0x16da339c3390396 0xca233ac5cd0222 0x195a33bc5690ac2 0x5bc136465784ae)) (q (w 0x9ac0ab826e8cf3 0x9be22d83aa84d7 0x11641e6467b83b2 0x55c14a467d86a2) (w 0x14049429582aa 0x3c40f2467f800e 0x181a340c157038a 0xf5a20cc4170832))) (q (q (w 0x69415846838746 0x79c10f86788d0b 0x6ac0ac467983d2 0xab415982870516) (w 0x1a2608a82008d0f 0x802345c4810161 0xeb2346c49b051a 0x102426542b5856a)) (q (w 0x141e28380028d1f 0x802148c2930521 0x12b414984e50316 0x62410246918936) (w 0x12c40ac81c303da 0xe841e7469388d6 0x1a2624e86888d2b 0xf42130c26103d1)))))) (q (q (q (q (q (w 0x126c0f646978742 0x1a4431a4699851a 0x191c27246918386 0x97412781588d37) (w 0x1a7e25084da8d3b 0x13ac27384290c8d 0x179411f859c8d43 0x95c0d582b28d47)) (q (w 0x132423983bc8d4b 0x13a423584ea8d4f 0x13ae105869889d3 0xb02315c4930c55) (w 0x123435342c18926 0x89624e82248d33 0xa302c1b70c09 0x13f400145058a0a))) (q (q (w 0xe281800289fb 0x54a281c52502a5 0x14ac0a945258a4e 0x149e29a81c082a7) (w 0xba20e0c5370381 0x1544174452b8a9e 0x14de2aa82e88a6b 0xba22a7c55705d1)) (q (w 0x160c25542e98ab2 0x146e2bf851a8957 0x14aa281c57f0a05 0x160428b452b8afe) (w 0x13f62c084fc8a2f 0x14d2292c5810a49 0x15f428745358b02 0x14662be85188a1f)))) (q (q (q (w 0x152228fc57d0a3d 0x15f429345498afa 0xe2bb80028a4f 0x14da0a9c57702a5) (w 0x15a42a545378aee 0x15462b485608a97 0x153a282c5690a09 0x15142a1454f8ad2)) (q (w 0x148e2a285228a87 0x1842288c5450a21 0x1402a45458422 0x155622d81d880ab) (w 0xeba2abc0d30cf5 0x184c0ea455981a6 0x8e42cf456181a6 0x6e43194569846e))) (q (q (w 0x75c06885778376 0x122c2b040d183a6 0x44424e83da8ac3 0x5d60ba84cc8afb) (w 0x12d4130826d03cd 0x6dc0eb426d88ee 0x1606148860e8aff 0x7a22c1c2370545)) (q (w 0x118c136460f81c6 0x120424185e084db 0x120c24285c488c7 0xac614582b08c23) (w 0x714309c01f03c9 0x114c25e467b8d02 0x185a340c4870756 0x5b626784cd02da))))) (q (q (q (q (w 0x185e07b80fd0c65 0x3c2353c4ad09cd 0x7940f3801f02e6 0x79626784cd08ee) (w 0x19ee0e2867b03cd 0x187a354c08509fd 0x1c404f461f8706 0x1ab607d86948d57)) (q (w 0x1abe04281bf03e5 0x16c2358c3830731 0x7ca359c5a7051a 0x12c426646b588ba) (w 0x92c0a9853a8d6f 0xe00185128497 0x1412289c3670d61 0x3e40fa453b80da))) (q (q (w 0x1ae627886a68d63 0x1aa235dc0b70b21 0x14e412440898112 0xa0c0a9853e8493) (w 0x1302354c21b0a73 0x8ce11986bd894a 0x136e0bd817d09b5 0x1afe0bd817d09bd)) (q (w 0x852360c4f10bf5 0x8560f181eb0386 0x584295856b080d 0x1b0e00a83ae8ad7) (w 0x1b16194852b0ab5 0x151a363c161080d 0x1b2600a82b70a0e 0x1b2e0e1820b03cd)))) (q (q (q (w 0x87610e85270a51 0xa3415582570d41 0x7da366c4f30416 0x1312367c17b02f2) (w 0x8bc35e46d182be 0xbd432984bc8da7 0xc03b465387fe 0x1de01583d08007)) (q (w 0x5f60be81790d29 0x120c36ac3a10755 0xc3c18983cc8daf 0x124412d86ca8db3) (w 0x1de01480768db7 0xada299c4ff0a65 0xe841d442b785ea 0x1b0e06a86c28dbb))) (q (q (w 0x82c248825b0ca9 0xb9c17283288dbf 0x1b8614682aa85cb 0x1b8e2e984f50b99) (w 0x1b9617d82ff075d 0x13fc2b2806d06dd 0x1332373c5530a6e 0x15c2374c1eb08ee)) (q (w 0x1b1e36386eb8a5e 0x1bb613a84a909b9 0x1bbe27784f50bb9 0x1362374c4910dd1) (w 0x1bc61c4839b061a 0xa379c275053d 0x8400446f580ba 0x197e020865e8def))))))) (q (q (q (q (q (q (w 0x1b4237cc0130255 0x11409646d182c2 0x48c0fa40d581aa 0x1bf604080088df7) (w 0x163a37fc27109b9 0xde42c847018366 0x98c20885fa8e07 0x13bc2fa47058922)) (q (w 0x1012384c4910e0f 0x1072385c54f0ade 0x10841eb470d8af6 0x8bc379470f87de) (w 0x6440ca852c8de7 0x1fc13282148e23 0x1c5613d82a08e27 0x1c5e212811507ad))) (q (q (w 0x1a8238cc4ef0e09 0x126c14686cd0356 0x14fc14246cd89e6 0x14fe23984ec850b) (w 0x1a8238dc6ed0c0d 0x1a6a38ec4f30512 0x13cc0d581a50512 0x96403f86ca8d37)) (q (w 0x15e420e46cb892e 0x1ab418883d08e3f 0x1c8607d83a107c6 0x132a219c4330995) (w 0x10941ee47238962 0xe241c185528e4b 0x1ca61b183988e4f 0xe62395c3270739)))) (q (q (q (w 0x6940ac472d86da 0x1c1414441ab8356 0x1bf603d86fc8e0b 0x1362309c61303cd) (w 0x10a4272472f8942 0x103c1ba80ae8e63 0x1fc12881e6881f 0xd0e1a181ea8e67)) (q (w 0xe6a0bec17d0541 0xf40a446d98db2 0x9dc07f81f08e6b 0x22408081f483e3) (w 0x1cde29685290a0a 0xc3618683090799 0x66415146d98db2 0x1ce608482008333))) (q (q (w 0xb4239dc239097d 0x126c332473d8632 0x1d0620484c88e7f 0x93c34e81ab0561) (w 0x108434d46878d0e 0x102c224469b8932 0x62c1e981188e87 0x13c433243d38076)) (q (w 0x1a1e27a86868e8b 0x1d1e35282890559 0x4623a4c3370689 0xde42f8474b806e) (w 0x61408c474d84be 0xd941c083988e9f 0x8f436882a28ea3 0x1d4e04683508da3))))) (q (q (q (q (w 0x11fa300c2110c01 0x2dc1ce47558746 0x79c0e386f68eaf 0x1cc04c46f783c6) (w 0x30404c4759816e 0x1bde37b83448eb7 0x138a3aec2cb07a9 0x3ba3afc4990842)) (q (w 0x97c267476182e6 0x1d961d983448ec7 0x1d9e247837909a1 0xf323b4c19b0541) (w 0x12842fe476b882a 0x12240eb45fd870e 0x12343a0476d836e 0x1dbe0d784488e83))) (q (q (w 0xeea391c4090e45 0x123434747718746 0x1d36247874c8d1f 0x1dce18a831709d1) (w 0x111a3bac23903a9 0x10ac22047778656 0x1dee05d829e8ef3 0xed23b9c7730889)) (q (w 0x119c23c83bb0ec2 0x102427784c888cf 0x107a264c48d095a 0x44410247618302) (w 0x1dfe23d82048efb 0x7a23c0c1b503ad 0x3ba3c1c1c3092a 0x8340f3417182e2)))) (q (q (q (w 0x83407287828f0b 0x1e1e02d81f48f07 0x5322ffc19f0bfd 0x8023c4c10d0342) (w 0x12641ea478b893a 0x142624e85088f1b 0x1e3e210849907b9 0x1e4613e827f0c0d)) (q (w 0xf341e881810205 0x15f61d1857c8207 0x7ca39fc2910e7d 0x75a3c9c08d00b6) (w 0x90c26045778aee 0x15f61f6857c8f2b 0x90c0ea81650989 0x7d401683508f2f))) (q (q (w 0xc2416447998122 0x9e41c386268f37 0x125c040860e84f3 0x43c03480928c1f) (w 0x1a0a313c201044e 0x17e41a74683822a 0x1e76023809e8bf3 0x1e7e21084990cc9)) (q (w 0x1e86250838709b1 0x1a12086c10d0e49 0x1d1c35286570512 0x188e14686228d0b) (w 0xd12352c09506a5 0x1dda392c4930576 0xb3c1ed4747884e 0x8a430e41138226)))))) (q (q (q (q (q (w 0x1dde11482aa8c3b 0xdba3d1c4290d39 0x3041cc47a585ee 0x115431c47a7870e) (w 0x1a0a3d4c6f10612 0x3041514683893a 0x1e7e277879e8f57 0x1a5234bc3e10d2d)) (q (w 0x1234391469587c2 0x1e261f887888e47 0x1562086c3f10219 0x12b413645598916) (w 0x1b5e1f086d684db 0x1cca2a2c4f10a89 0x12440f24733892e 0x1a16279868483cb))) (q (q (w 0x1bda382c4f30e09 0x122c2ab46f7892e 0x194e24386528aaf 0xe461c882ef0725) (w 0xe4e1ec846d07b9 0x15fa1ecc3e30d59 0xbdc32943dd890a 0xf941f385de8aff)) (q (w 0x194e06986028bbf 0xeb2356c0dd0dbd 0x1eb61d080d30916 0x1d92038c0710a75) (w 0x133426786e908ea 0x14ee03f826506f2 0xb64223842b05e1 0xc0c0788143027a)))) (q (q (q (w 0xd140f381590042 0x11dc25884af02e6 0x185437484cf08ea 0x123c1bc807f04ca) (w 0x50e1f087ac8043 0x18ca16cc48503ad 0x5ec10d805d00ee 0x7d409481d903aa)) (q (w 0xc0e07d81b70c76 0xc0c094815f03a9 0x7620afc0fb036e 0x57e0db815f001a) (w 0xc0e07e80410255 0x6b620881ad0891 0xd422b7c5510add 0x67230ac335010e))) (q (q (w 0x23404d45338a66 0x18ee24d847e8c67 0x98c26746e9895a 0x17436447658822) (w 0xd3a3d6c09f013a 0xb4c1a247af810e 0x6fc0fa47b18dfa 0x2343c347b3811e)) (q (w 0x1ede1c385b08f6b 0x2e62c380b90b21 0xeb41d48165080d 0x1e12203c459089e) (w 0x2f40cc444f8386 0x129c1c584d88f0b 0x1eee2a682c88f73 0x1ef623284790689))))) (q (q (q (q (w 0xbde1cd82f70731 0x1efe0c783230891 0x1f0628285210209 0x1f0e2e783e10ba1) (w 0x1e9429bc5370ac9 0x5cc0b484428acb 0x12427c850a8f8b 0x1f1e1c384de8a17)) (q (w 0x1c423e4c50705d1 0x1f2e14f82a304e6 0xaba396c0bb0e59 0x116c1e740c5818a) (w 0x1e8c3a247cd83ea 0x53400d81468f47 0x3ae07583b88f9f 0x154a3e8c20d0ca9))) (q (q (w 0x19023e9c3850702 0x19060ff85810212 0x1df23eac29109d9 0x834307477d893a) (w 0x6dc04681f28c1f 0x1f663db82068faf 0xf5a3edc387040d 0x152416447dd87d2)) (q (w 0x1d2c10147df8aa6 0x135c0fb474b8402 0x1eee28387ba8fc3 0x196a3f1c4a10979) (w 0x19a232dc2090586 0x23c1a747e5811a 0x1d1624c8744811f 0x1ad604686b50ea5)))) (q (q (q (w 0xd123f3c3630f4d 0xd2c0fb42b5856a 0x59c1d547e98d2e 0x20c10447eb82c6) (w 0x30415047ed84e2 0xcc09b81188fdf 0x4e409783b8826f 0x4e625084be825f)) (q (w 0x74a20cc3650831 0xe1c1cb47f18196 0x34c24581d48fe7 0x1d403787368feb) (w 0x1fe600f80ee8fef 0x7523fdc06f0f91 0x105c26c47fd8372 0x65409643898712))) (q (q (w 0xb1c34b47ff819e 0x60429740fd81fa 0x200619a84fe8303 0x200e043808b0a0d) (w 0x20162528231097d 0x13ea403c27109d1 0x9433444fb86da 0x14b2404c08d004e)) (q (w 0x181a405c27b04ea 0xda4395480d8702 0x203e1c082e88e57 0x20460bf8183079d) (w 0x34c1d0815f0255 0x1da6061876882bf 0x204e020808b0135 0xd4240ac23b1015)))))))) (q (q (q (q (q (q (q (w 0x205e4018507058e 0x206634b8311083d 0x1cba40dc35908bd 0xe341a6881d8622) (w 0x207e20084be871b 0x4ac0968179020d 0x5e6016812a820f 0x117a410c53d0505)) (q (w 0xf2c31f48238792 0x209611b81d28c7f 0x74a0e0c5050381 0x207a06bc23501ae) (w 0xfd4224481f847a 0x45e08b83da904f 0x11ac24f86ff0405 0x1be600686f88dff))) (q (q (w 0x20a600680130259 0x14a2415c3ef0f1d 0x8d40e941938326 0x129c174482d819a) (w 0x12a410d84dc905f 0x10841d1878c9063 0x126c104478d87d2 0x165c12f85cc9067)) (q (w 0x64e0cb8192906b 0x65e20483f50771 0x12f23fec2310ff9 0x13242e4483788ae) (w 0x179241cc5cb0b8a 0x1fc434c483b9056 0x1fc620481db0452 0x1a84318821f0c11)))) (q (q (q (w 0x65c1da816f08da 0x1a3c204848d07ea 0x9c0bc46a1895a 0xa4011812a82f3) (w 0x5c2011c17906a2 0xa3435c401d803a 0x9040e940298936 0x10843ee40cd819a)) (q (w 0x139a0b8c4990746 0x12b40bcc49b051a 0x9062e585c10b86 0xed2273c4730769) (w 0x13c412046b988da 0xed2120c5cb0b86 0x3ec16443e987d2 0xfa61d183e88fbb))) (q (q (w 0x1722124c5030491 0x201c3f442418482 0x140e1ec80fb082a 0xfdc070840d076d) (w 0x38420683b88fd3 0x7142ff40e187ee 0x96c0f181e70a8a 0x1c1430645458922)) (q (w 0x17fa382c25b09e2 0xab615982ad050e 0x93c34e85ff0561 0x1a4422742ad855a) (w 0x72431342b18922 0x189e24d864102b2 0x131203bc0770205 0x115c0ea46418472))))) (q (q (q (q (w 0x1dc61f687708d23 0x201e11582350a59 0xee241ec6910981 0xeb241fc3f70812) (w 0x13bc35048418742 0x210e20a84e88d43 0x532422c2350c0d 0xa7a0d8c1b107f6)) (q (w 0x3943b84847845e 0xa4439c4771892a 0x212601f809c8e73 0x212e0d081a902b1) (w 0x1f4624a80e50fa1 0xaac0cf81a70c4d 0xc6c2714627851a 0xe3a426c2d10632))) (q (q (w 0x1a9e3538665063a 0xaaa321c6430521 0x6a4220484f8d3a 0x562428c3f10842) (w 0x70c3be4287850e 0x1abc0bf810490a7 0xa2c14346af8f66 0x18d40c38144850f)) (q (w 0xa7626d829c8517 0xfdc204848d09cd 0x3cc0a344e78e82 0x59c12447cf8f9e) (w 0x78414542498306 0x6c602881b08517 0x21560d0810b0299 0x111242bc08d0131)))) (q (q (q (w 0x131c0d088598856 0xfdc1db44c78c6a 0x13fc3e943b78812 0x1e2416b810c90b7) (w 0x71406e8158821b 0xee216bc1e703c6 0xa723c4c40b0572 0x10541c9429d84f6)) (q (w 0x217e40182e890bb 0x1186230846d0775 0xf42430c0c30651 0x61408e4025804a) (w 0x1aa2431c14f0296 0x219e0fa886582fe 0x1bac20248698fae 0xf416182e28dd7))) (q (q (w 0xb1c16287c890d7 0x2176161885c8f93 0x200a436c2910d4d 0x10c335486f8086) (w 0x83c256862690e3 0x21ce12a84cc8c4f 0x21d626783fd0ab1 0x1e72326c0bf0c99)) (q (w 0x8a40e9479d817e 0x33606680d090ef 0x155e0e9861d0aad 0xa2230ec4230725) (w 0x21e63cf85fb0822 0x3b615e80ed0775 0xae4178832b0891 0x11cc1da84af0356)))))) (q (q (q (q (q (w 0x1024246868f0e46 0xeee2168744857b 0x173a3a2c2bd0b55 0xa241dd487b8812) (w 0xaf21ddc69d04ba 0x1ab414342bd87ea 0x21f604685a68d5b 0x1f3e10781090f9d)) (q (w 0x187243fc7230355 0x1044428461d8596 0x220621182f090a3 0x133c441c41102b1) (w 0x133423984b10e2e 0x108e211875c910b 0x217236ac3e30da9 0x1c5c0ac475d81ea))) (q (q (w 0x1c4242ec4730962 0x10b439f42198432 0x11c05e809e910f 0x181630281d49113) (w 0x1a0a445c0410139 0x61409b442d885a 0x6160e1860e826f 0x1e22307c20d10a5)) (q (w 0xfbc30e468387ea 0xbee17d86c88c3b 0x1f8a29dc4950a75 0x8442a247898902) (w 0x1c1610887048a8b 0x3b21dbc48d076d 0x127438b40ed892a 0x108e1f78422891b)))) (q (q (q (w 0x1e52363c1610d8d 0x126c3ea47178912 0x188e27986228f2b 0x190239dc4890e75) (w 0x83c15646418912 0x1e5e2448796855b 0xac23d8c4970f61 0x120426042b1841a)) (q (w 0x1bfe23b86fe8fab 0x1aba0eec1dd0515 0x13c431340018002 0xb7416d88548517) (w 0x5cc07881c502b2 0xd141d986f7000a 0x79c23b84d108fa 0x1fc0f1849106f2))) (q (q (w 0x14ec01042db84ca 0xb7610786228043 0x133426784b11105 0x111a23ec2550767) (w 0xbc2258c32b0856 0xdee266837b095e 0xeda267c2cd05c5 0x11cc26843b781ca)) (q (w 0x188e05a80988a77 0xb8a313c03305c5 0x532357c09d007a 0x94c31a884b0212) (w 0xb5a37bc491089e 0xf9c2d542d78c6a 0xa443cf47e38b46 0xf942f348538e32))))) (q (q (q (q (w 0x11ec10148558b7e 0x2144148488388da 0x179a428c4ef0f3e 0x171a2f1c5e307c2) (w 0x137a2e2c5c507c2 0x11ec20a820904e2 0xb0c04183db0726 0xe1c24e8639069e)) (q (w 0x137e1e1834c87b7 0x56216bc49105ad 0x1ade24886350d6e 0x119623984650999) (w 0x18ba446c3110fbd 0x18be14784d90de2 0x7622abc0d30aad 0x1bc4327488f8376))) (q (q (w 0x224604380988c9f 0x15da449c08b0131 0x122c06b81d301b2 0x1e6c1ab834c81af) (w 0xd3a245c54b0a9e 0x153c24583570116 0xdc41ba82f08aef 0x1d8e1bc8762912b)) (q (w 0x109634e8425088d 0x5b615781a302d9 0x127444086310b61 0xe641bf837106ea) (w 0x74a0d1c3630f4e 0x2212093c2a3024e 0x1bfa440c49d07de 0x8a444046ff870e)))) (q (q (q (w 0x27c0d1848f024e 0x17d42ea41a38b4a 0x165c150827b06f2 0x8ac11b8711100e) (w 0x49c04385050452 0x204c04f8099008a 0x68e0d185c1091e 0x123c2568175015d)) (q (w 0x68e0d185a282eb 0x12e41cc83870bed 0x17da2fac5a90782 0x22122fbc3c10972) (w 0xfbc24781b3084a 0xe6c191849d0b0e 0x10963ce85f7070e 0x16c41dd848f0be1))) (q (q (w 0xd8c21285a88bef 0x169c2d181a30bea 0x109606085a88347 0x97c0b6863d0999) (w 0x161c2c8848f070e 0x2cc21287030bee 0x5b60d180b7017e 0xa8440584ef0b61)) (q (w 0x141409388070322 0x21c2d485a5105a 0x204c04f8099008a 0x9c4337412782da) (w 0x168a0d1c29f03ae 0x1ea41cd4127824e 0x5b427a81268beb 0x17de0da8208824f))))))) (q (q (q (q (q (q (w 0x49c0b684f50849 0x5b627a85b6824f 0x75c14381150bed 0x1274114825d0d3a) (w 0x17de0c887148b6f 0x18f61d183eb0c55 0x161a337c0270f75 0x20b604f85a3008e)) (q (w 0x5620a9c1530509 0x5cc0a34187830e 0x11dc15282870996 0x444107877d03fe) (w 0x9ec4224173855a 0xccc14781d70de2 0x1bb417b845d08aa 0x7fe242838707b6))) (q (q (w 0xd8c1bc87a70b41 0x8dc152c885050b 0x2212265c851093a 0x1f9e24e85cb0fce) (w 0x2d431187ed053d 0x75c0da82a5016b 0x12743f384850996 0xe62152c8510222)) (q (w 0xe1c1b183790cb2 0x127415285dd110a 0x63c39a42a590a2 0x32c06082a3013e) (w 0xf6a265c11103a6 0x170c2ee84850c5a 0x188c26585a48c47 0x44442882a50452)))) (q (q (q (w 0x3040ff85b0854b 0x1e0405a41ff8222 0x13bc0ff40b5846e 0x1154199862e83ff) (w 0x3041c382f707b6 0xf0427781ff0b96 0x39c16041ff8222 0x7fc15242c18746)) (q (w 0xefc32d41ff824e 0x136413884150726 0xe1c1ed8455051e 0x44437783bf893a) (w 0x123c09382a503fe 0xa961f9812683ff 0x8b6116823b0a59 0x5ca0ffc2a503fd))) (q (q (w 0x20c3be85b708d2 0x2cc10784850132 0xa2a0b9c4f5055a 0xefc2e5428b8776) (w 0xfcc145811102e6 0xeb2093c12703fe 0x49c2d341738022 0x28e28a80a2824f)) (q (w 0x1f020ffc1b903ad 0x149428e428b866a 0x20240b1821b020a 0x7d431983dd02fe) (w 0x2340db86030fae 0x1e1c3ae85f8854b 0x1bec15242ad8c92 0x169404681b70c06))))) (q (q (q (q (w 0x49e09383c10c66 0x1e1c1a7827f0515 0xa8a145c08d0f26 0xeb611a81d302ba) (w 0xf6e1c3808d0559 0x7d4234c02d06a5 0xde443944cb8122 0xb4c3de45b7891e)) (q (w 0xafe15f82f08c47 0xefa316c11508f9 0x30414f462f8222 0x1bbe1f8862e8cb7) (w 0xd4c2fc83110cdd 0xe1c0378075012e 0x1e9419986388cdf 0x200c2a685670f36))) (q (q (w 0x1e9c337809d0116 0x15362e680c10736 0x1cc1e084b90dde 0x1562377c38700ea) (w 0xff420485ab0fc6 0x1bfc17d84d10b46 0x1e9c04e80830116 0xf04337806f0182)) (q (w 0x16441bc85a904aa 0x1cc1f783bf022a 0xf0425c854d091e 0x1bbc1c3807500e6) (w 0x95609386ef042e 0x10541f782d307a9 0x11d424f834509b2 0xde423284cd08d6)))) (q (q (q (w 0x123c1c3859104be 0x954093807300d6 0x222a12ac25509ea 0xccc36242d38116) (w 0x19341a785f90622 0x169217dc38706a6 0x23413c425584aa 0x1f04016864884f3)) (q (w 0x6dc04681f5023e 0xf6a232c7d704fe 0xa2a12ac25507de 0xa2e046878708d2) (w 0xde40ba88870b6d 0x20243e04469895a 0x13bc234859088d7 0x49c03982550b62))) (q (q (w 0x9c43eb85a6824f 0x95409385b10f3e 0xbac176838e824f 0x49e09385a485db) (w 0xe2c234c333069d 0x23e19a808e8a9b 0x1582048c0910d61 0x9bc3fa45598452)) (q (w 0x19be297870c84df 0x1b22358c0f103d5 0x215a377c1d30376 0xeec43c46fb80e6) (w 0x7bc43e87588777 0x17c237fc74d0b22 0x126c35387a306e2 0x135424786b30b4e)))))) (q (q (q (q (q (w 0x1cc04580cc8e1b 0x33624280730132 0x33237fc6ff0e19 0x1a742d08177016e) (w 0xad2066c22904be 0x169212fc33108b2 0x15408d42b584b6 0xc7c1fd82e1031a)) (q (w 0x31c1c7832f0962 0x69421482af09d2 0x104438286b080ab 0x29400385a50d82) (w 0x11c402a8159044e 0x1a3c1dd82890d4e 0x7bc3608411095a 0x7ac06586d6800f))) (q (q (w 0x11c42e085d10b9e 0xa24353849b000e 0xdc41a083fd0822 0xad42f886c10d1e) (w 0xeec207874d095a 0x8441554007891e 0xfd421f4055835e 0x46e046864c814b)) (q (w 0xa5a113c3430779 0x1e8a0abc15502ae 0x11fa14bc25d0512 0x88423f42e1866e) (w 0x13240ba83a504d2 0x1e7c3538371066e 0x1112110c4ad091e 0x882134c41102d6)))) (q (q (q (w 0xdc421484cd0b6e 0x12b424786a70cca 0x9a618a82688443 0xafa18fc45d0c71) (w 0xafe3a084e7095e 0x123c1a2806b0fe1 0xef43fc83448687 0x1a740d58858871f)) (q (w 0xa44110424f849e 0x9a431843bd8936 0x9a6213849b0e7e 0x1b7c105861301e1) (w 0x12c2208c25b0386 0x1a741d9447187f6 0x6bc3bc869c8767 0x165c41a837a895f))) (q (q (w 0x12c628f857486f7 0x1ad433e82711085 0x42434e44e7811a 0xa5c10786e08b6f) (w 0x1ada14bc49b035e 0xdfc1a945f18eca 0x57a273c08d09ce 0x1bbc3fa415f81f6)) (q (w 0xbf41fe85fb0452 0x34c07e81430dae 0x1c44011850481fb 0x11740dc81bb002a) (w 0x34c3fa856103a6 0x2ec11b858307ce 0xbf605b859c8287 0x1f2a309c0b70b2d))))) (q (q (q (q (w 0xdac1ce4665845a 0x9dc0c882a08d63 0x205415146658cca 0x144c2a787110542) (w 0x1b7e1cd87a90d83 0x141a370c6ff000d 0x224c17486c50086 0x144c039809f1122)) (q (w 0x1c361c3839b05ee 0xe64364836310e9 0x49c17e473585ee 0x123c25684cd06f2) (w 0xf9c04787350b62 0x16b217ec2290ca6 0xdfc3db84ad0ebe 0x57c3fa809105fa))) (q (q (w 0x24624183e7036e 0x2bc11483fd04dd 0x12b4069848f099a 0x108432185cc82bf) (w 0x9be1f783bb0f3e 0xc8c13786ff0bb1 0x3f40af8363072e 0x9be24183e7091e)) (q (w 0x17439a86c90ab1 0x1ac12f834f0046 0xbdc1cc83630aae 0x34c24183e7091e) (w 0x1acc38082ae85fb 0xbf405980cd017e 0x1742066c26f0bba 0x3f43af85a90052)))) (q (q (q (w 0x3341bf87b7095a 0x170a014c48f0122 0xa4048c5b1000e 0x1c2d440298b46) (w 0x3362d88007839a 0x2541a740298052 0x123c2ab806b04be 0x3f606983e70906)) (q (w 0xbf407e83790d75 0x23417d40fd870e 0x97e1c382f70736 0x9be2d280210d75) (w 0x97e2d180fd04be 0x16943b284110b4d 0xe1c1cc8363091e 0x97c2d180fd04de))) (q (q (w 0xa62d580290b52 0x16c42c8837902bd 0x168c1f381430906 0x1c8420f40fd8052) (w 0x14942d6857307b2 0x9c413981950f3e 0x8a40bb829f0546 0x50e2d887090be2)) (q (w 0xdfc3af85030b59 0x2ec0a183630732 0x16c401084ad0b22 0x1a9a0a1c5a30b4a) (w 0xef42e0415f85c2 0x126c0e1815e84bf 0xa441d284ad091e 0x5d412f85a710a6))))))))) (q (q (q (q (q (q (q (q (w 0x1c64436415f8532 0xdc42d385a50936 0x3f40a185b102be 0x204411640fd8052) (w 0x1b140cd87690546 0xbf20a1c0bb0a9e 0x57e1c385a30182 0x35c36381cf0dad)) (q (w 0x18b41df41758546 0x8ec3c241cf87de 0x8b63d486c50c0e 0xbdc1b185f102ee) (w 0x2ec289839b0732 0x1bb42d980210b26 0x1143ff425f870e 0xabe10e81c104df))) (q (q (w 0x70406781730ffd 0xe8422f8061043a 0x842e081cf0b8e 0xd3c13d802b0b22) (w 0xccc253861f0c72 0xd8c3d486c10aca 0x12e41cd839905ee 0xe1c3768483091e)) (q (w 0x9e40af825f07ce 0x16ac01480fd0182 0xbdc289822c8053 0x1861c386ed0736) (w 0x97412d82bb071d 0x1d040ed847308ea 0x16a207ec409091e 0x33404885b10dfe)))) (q (q (q (w 0x11d415d83428123 0xc8c05240cd8e82 0x8432c839b014b 0x105406680fd0b86) (w 0x10243a0849f09b2 0x225207ec091070e 0x21fc222415f849e 0x1a3c24f84d9082a)) (q (w 0xc8c2d4840902be 0xe1c07e8363072e 0x1112048c0290122 0xe6c1518323031e) (w 0x1a640f0834481fb 0x10242e582bb091e 0x76c3a084750992 0x105406080fc82bf))) (q (q (w 0x1d0424f840909b2 0x57c1c381db0452 0x2ec2c840cd819a 0x63c191882681fb) (w 0x8a40afc2a3073a 0xd8c20487030176 0x8dc0af4173819a 0x5cc2fd85a10176)) (q (w 0xd8c1bc8409091e 0x3f41cc415f819a 0xd8c0af8173870e 0x1dca0afc0cd06f2) (w 0xa8c14f818f04e2 0x10242e582f1084e 0x10ac31a41c18452 0x63c3258444839f))))) (q (q (q (q (w 0x70417881cf0546 0xdd41b883630812 0x706066815f0452 0xe7207ec37901f9) (w 0x3a40ac842b014a 0x11dc17885cb044e 0x1a3c39185fb08e6 0x102424780fd0382)) (q (w 0x3341ba837106c6 0xd8c1bc817302be 0xa60148091019a 0x1f32048c37105e1) (w 0x1ea433b40a581f6 0xa7c1cd82f71016 0xe1c15181950336 0x3f60b68028819b))) (q (q (w 0x18413d86bf0fdd 0x13bc2df867100c3 0x3f4014815f8176 0x141443882e482db) (w 0x9ec06088070aa2 0xccc1a780870c3e 0x1b5c00587ba82e7 0x56c0b1816701e2)) (q (w 0x16cc125807f042a 0x164c14c822902e6 0x3041cd87a90dda 0x18e4015861f04f6) (w 0x16e4199834f010e 0x16ec3d686dc81e3 0x73406b8255012e 0x443dd40978182)))) (q (q (q (w 0x32c1d786d70f5a 0x16cc132807f042a 0x3c415186c7012e 0x164c14c8483091e) (w 0xac30f827b0dda 0xccc1a780870c72 0xbdc1cd87a90aca 0x3f43d3816d0182)) (q (w 0x13bc33884b90b7e 0x1c7a04bc5b90052 0xac04b83e10916 0x1ee431c834f04f6) (w 0x1ea42b283330c3e 0x3043d382f70736 0x12e427785bf0ce2 0x5b407e85b90052))) (q (q (w 0x35e29b836e812f 0x13d42d440f18dca 0x1bbc2b040fd8052 0x200a0adc0d30fea) (w 0x1043734163808a 0x5b64018099013a 0x19aa0e0c0450d55 0x1bb436f41cf808a)) (q (w 0xe5c06186c4844f 0x3f425c80d70732 0xa6c31f848a845b 0x9ec1f380cd100e) (w 0xba2066c39b0732 0xadc203416d82da 0xd4c40185470ae2 0x7040b68309069a)))))) (q (q (q (q (q (w 0xbdc1cc839b06ce 0xca2125c0bb07ce 0x156c401839d0c9a 0x5b629582e902da) (w 0x12e427787b70495 0x92e07e80970052 0x93e1cc8861072d 0xe6a116c24b0459)) (q (w 0x15dc38f42558182 0xabc22f83a104bb 0x187c3dc85f7019a 0x23404385b10dda) (w 0xf9c241839906b2 0xccc1a6834f0056 0xa4277822d04aa 0x3f4060809701fa))) (q (q (w 0xe6c3d485b0819b 0x304066802909de 0x30417b40cd81fa 0x1b0a066c0fd019a) (w 0x11406a809f0ad6 0x3561f3848302da 0x32c06987130b95 0xbd41d7416d891e)) (q (w 0x5b4078839d05f2 0xe042d080c101aa 0x13bc0668387070a 0x3f414c80290972) (w 0x92c04b83e70906 0x2ec1c38226812f 0x3561c385f4819b 0xa8a04bc0970b55)))) (q (q (q (w 0xbda078c23b032a 0x10720b6c3870176 0xa3c113c4d90306 0xac3ef422d88aa) (w 0x1eea015c34d069e 0x2740368041102e 0x70440183510132 0x107a11dc2e90083)) (q (w 0xd9c1cc40f781ee 0x1b640a1424b8702 0x3341cf83a30bce 0x10241fa815f076a) (w 0xe6c17b82bb09de 0x92c04b8029091e 0x20043e9414381fa 0x8ee0e083850476))) (q (q (w 0xf341e8857b01ed 0x95619a83470a0e 0x97e161834b0d5d 0x97c1e680f707a1) (w 0xc8c12a80410af6 0xc0c11d836b073a 0x7041cf83a30bce 0x65c0af83b50196)) (q (w 0x92c277840907ea 0x50c15d8385070e 0x3f404b8029091e 0xe8c09b82088083) (w 0x110c171846d08f6 0xb0c15d83f5076a 0xd3413884150106 0xccc30f87b9069e))))) (q (q (q (q (w 0x35413c85650b6a 0x12e427784090b7e 0x3f404b8029091e 0x11408340f78646) (w 0x23440180cb0db2 0xaec0cb84590116 0xc2428d834d06a6 0x1e9406b85630ace)) (q (w 0x41e17b839b0972 0x1ef401e806b013d 0xaec1fa83b505c6 0x41c199834d0586) (w 0xe641b1848f0812 0x25c07b839b0646 0xe6c1cc82f70082 0x8a40e9883881ef))) (q (q (w 0x1ef43b3806b00fe 0x65c1da80cb08e6 0x16841bc82bb07ea 0x123c25c84ef0812) (w 0x10407b8387074e 0x3f406080970052 0x3f40af85928083 0x5b406640f78052)) (q (w 0xed41d188550b3a 0x3dc1f283df0576 0x13bc02080fd091e 0xa604b84090052) (w 0x1f403f826701dd 0xed423987bd0ece 0xa41bc82bb032e 0xf7c04b848f0812)))) (q (q (q (w 0x13d437f40298082 0x169c24d82208083 0xde423e40978b62 0x169c04b85910526) (w 0x1dba04bc4ef091e 0xd8c1ce40cd89ea 0x11041918317057e 0xfdc27a81af019a)) (q (w 0x1efc15140f78812 0x1a3c1b18229073a 0x102425684c909de 0x41e02085a881fb) (w 0x164209bc3f701f9 0x50e2d480b70e9a 0x57e03a806f0a0d 0xd4c18483670dcd))) (q (q (w 0x5b61cd839905ee 0x5b43e983270d61 0x13fc27e850d0092 0x16520b6c00d00da) (w 0x8211dc5450e9a 0x16642e1825589de 0x1ac404816d0476 0x47c25c8099013a)) (q (w 0xa40838143011a 0x8ee05d86fa8287 0xe641a783330f49 0xd1c41142678736) (w 0xe04255841f0cfa 0x15cc2b18267070a 0x1f0427e84f90a0a 0x1bc13b82731012))))))) (q (q (q (q (q (q (w 0x1f5c04e81f500ea 0x47c25c808d0eb6 0x6dc24284d50052 0x50c06081430476) (w 0x47c25c816c8477 0x1642133c09d0052 0x99c12ac5a504aa 0x2343ad809d1012)) (q (w 0x50c06081430476 0x1eec03a82a48287 0x8ee01683110796 0x47c11d85f90b61) (w 0x2341a9808f0052 0x8b42588104811f 0x16c42fc83110796 0xb41a78029023e))) (q (q (w 0x1482016c08d06a6 0xb2082c2c90a96 0x50c3c9878702fe 0xb60a187b7011a) (w 0xfec1d986250f9d 0x123c07b84f5035e 0xfe415d82e281ef 0x98c39c86348287)) (q (w 0x8ee24d81c3041a 0x98e07282bb107d 0x142a133c20d05b5 0x26404e833500ea) (w 0xa3e1a982c7069e 0x17042e184f1052d 0xa5e0168029020e 0xecc0d7847106f5)))) (q (q (q (w 0x173437185f50e1a 0xe641b184b90baa 0xccc03a86e68537 0xbdc1cc834f0132) (w 0xc8c07b85a8855f 0xa6c1cd839906c6 0x123c014802d052e 0xc8c1b180f6852f)) (q (w 0x1704014839b0732 0x3de14b85c3005a 0x88214bc02d0b4d 0x1c1c114865b04e2) (w 0x126c14c848f09de 0xc9401382ae8443 0xe6c147809d06a6 0x1b1402187c8851f))) (q (q (w 0xb14039824b013e 0x134c36c85648537 0xa5a157c4590666 0x3dc1cc83630442) (w 0x5b419a80028443 0xd3c1a9800d004e 0x110a013c09d0132 0x117c0c7817510f6)) (q (w 0x9ec20a83c70546 0x187c3dc8173069a 0x1c342b2833306b2 0x175406a86ed07f6) (w 0x22c242832305ee 0x47c1cd8399051e 0x5d422f42b78972 0x187c0b983a104f6))))) (q (q (q (q (w 0x12142d885ab0dda 0xe641ac82f70736 0x4cc236877e82e7 0x50c1dc83b50282) (w 0xfec0b984090576 0xadc0418323091e 0x15941a482c30116 0xb414780870536)) (q (w 0xe6c17b8029023e 0xd3425c82c50732 0xe6c17b84b9055e 0x1e1417241338732) (w 0x149c10e855f0fd6 0x16920a0c48308be 0x4ce07b82210266 0x187c3dc827b0839))) (q (q (w 0x1c342bc856502e7 0x8842f380d50aee 0xe6417b81330b8e 0x49c25c80f70736) (w 0x3c2aa807681ef 0x26404f834b1006 0xba406b851f00e6 0x12141c083850fa6)) (q (w 0x90408387b68267 0xe1c1bf802d0972 0xdac04b410781ee 0xa408f84b90266) (w 0xa6407b8387005a 0x3c2994133820e 0x5ec0dd808b00b2 0xb6404c809f075a)))) (q (q (q (w 0x8dc039865b03a6 0x4cc1ce80970b06 0xe1c0168029023e 0x1edc083829901ee) (w 0x49c2d685a501ee 0x3de38285cc80b3 0x133419f83a50dd1 0x70c11d81e70fa2)) (q (w 0x123c27780f7041a 0x5c42f40f7895a 0xe8436b83a90db2 0x95412585ab0906) (w 0x13bc09b80af07fa 0x1641e080f7039a 0x12e40138029005a 0xd8c17b81cd023e))) (q (q (w 0x5e01480590732 0x8441d985010361 0x84063872904b6 0x1734371825b0c02) (w 0xb4014848f0972 0x13d402a402180b2 0x16a4057c25b0d5a 0x8407bc02900b2)) (q (w 0xf1c0a085ce8043 0x1ee430d834d04f6 0x99419983590c3e 0x1842cb856500fe) (w 0xb42ea80d50dda 0xe641b182f70736 0x5c0108027010e 0xa408f8059039a)))))) (q (q (q (q (q (w 0x186431a40178972 0x834114865b04e2 0x5340878008805b 0x134401e84370876) (w 0x374349809f099a 0x113c32a806b00f6 0x123c1068185005a 0x9c1b18083002e)) (q (w 0x47c25c80210732 0x5e02c81cd0052 0x1602010c3f90c55 0x195403580dd0ca2) (w 0x8340e1823b089e 0x1642478297005b 0x5e00b87b70052 0x179a083c23b0e0d))) (q (q (w 0x20c307859d00c2 0x47c25c8107004e 0x3dc1cc8363039a 0xa5c1338017091e) (w 0x1eda00bc02900b2 0x123c14b8017005a 0x1a1a00bc0590052 0xa42d4820f0166)) (q (w 0x5e14b80170182 0x1e1a016c4f10dc1 0xafa02cc08d011e 0x334257832d0122) (w 0x12e42e285ed057a 0x18627a83e107be 0x35c22384150f71 0xe6417b870d0646)))) (q (q (q (w 0x23e1c385f50736 0x6bc27a85b100c2 0x49c1ef80290972 0xe1c02c4061802e) (w 0x186016806080b3 0x179c03a806f08c9 0x1842e885c7054a 0x49c014811f005a)) (q (w 0x9e43e140618b52 0x16aa07bc3c10bc6 0xf8403083df01fa 0x1ef41da40fd802e) (w 0x1d6c14282bb00d6 0xf7c247808d0df6 0xf0c31c4107802e 0x1c3406b83330f72))) (q (q (w 0xe1c06a87a705ee 0x3dc20481070baa 0x3f400b80610972 0x170413c85ca820f) (w 0x3f603080fd020e 0x9dc0fa846b0139 0xa94053807500de 0x17442e3808d036e)) (q (w 0x47c030812701fa 0x13bc00340618052 0x96c27a8744800f 0xf7c01482630bae) (w 0x3f600b83e1002e 0x131c21383150c61 0x1324347889508da 0x16ac27784ad076e))))) (q (q (q (q (w 0x41e00b83e10052 0x5c014826301ed 0x3de030810701fa 0xcd400081050ea5) (w 0x20241c2816d0006 0x26404e8027001a 0xa408f84b9011a 0x3dc03085a7039a)) (q (w 0x8b40b9802a8003 0xbdc045848b0af2 0xe1c3d380270736 0xf141a9402781aa) (w 0xf842eb402b8f0e 0x1642f140618bb2 0x5c2e280610082 0x1d8c19785848083))) (q (q (w 0x2fc2d484f5019a 0xa40208409016e 0x16b2020c01707be 0x106000804101fa) (w 0x1f0c20487630c25 0x12e402085cd0dc6 0x169a020c001002e 0x49c00385b107b6)) (q (w 0x1e00b83df0082 0x600380c10001 0x17142f180b3011d 0x6bc27a802d0d0e) (w 0x12e403080af041e 0x400b83df0052 0x8042db82bc800f 0xb610784f5050e)))) (q (q (q (w 0x10619984df0f71 0xe6417b870d01ad 0x16a202cc3870bea 0xed4236847b005a) (w 0x1c20482bb01c2 0x5c1ef8029091e 0x18bc2ee40078002 0x5c1ef8127015e)) (q (w 0xa4000800710a2 0xb619b82f0800f 0x7e409a86e90e8e 0x186277840f091e) (w 0x25a047c0730169 0x1c14c800103de 0x20c0d1409789aa 0x8dc047809900c2))) (q (q (w 0xa424d809700e6 0x3041d2800107be 0x1c00b86110b8a 0x10413d825c80c3) (w 0xbdc02c861f0f72 0xe1c06a87a70736 0x12e42e280610bc6 0x10600380170182)) (q (w 0x1ba4158833f0999 0x123c25684ef0476 0xf8401340598386 0x73402c85e30b56) (w 0x12e41d280c10082 0x400b8029023e 0x10543024027800e 0x202c2a1844302ba)))))))) (q (q (q (q (q (q (q (w 0x153c191818f0d7e 0xbdc151829f05d2 0x8dc12580d50736 0x1061c384850176) (w 0x103c1b8826905e1 0x123c27784c90bf6 0x1cc41240598812 0x4c410440618b96)) (q (w 0x23e23d846d1106 0x32c03080410b49 0x134403588768083 0x186239848f0f7a) (w 0x16402085a5050a 0xaec0cb83b50196 0x400b83df091e 0x1060138409000e))) (q (q (w 0x18d44258109028d 0x83407287d104a6 0xf7c01480270082 0x49c013c001002e) (w 0x217421a84328083 0xe4c0a686f703ba 0x2401c8031052a 0x1e2c3078851093a)) (q (w 0x166088820d0386 0x16403d810d05ad 0x614106849d091e 0xa6400b83df0082) (w 0xa40008027000e 0x1e06580608003 0x5e04582c706a5 0xd4a013c3350f5d)))) (q (q (q (w 0x23435a867d09ae 0x11bc1f981128053 0x9f426e404188f2 0xff439d40598952) (w 0xc2c22c834c80c3 0x2f42c34097861a 0xec10440b58b52 0x2f622888368077)) (q (w 0x3de11f82470d51 0x3f6261844b0989 0x3604e800d0131 0x41608082c70fc9) (w 0x14a2083c72b05d1 0xba2086c6d10da6 0x1b3c150411386ca 0x24e0328092824f))) (q (q (w 0x32c22b80610771 0x18611c81d303ae 0x4a2099c4810ee9 0x33e06786d502c2) (w 0x1f5209ac1c30c75 0x125c3a4413788ae 0x13ac01b868c8283 0x13f201bc1c30416)) (q (w 0x20440be414780de 0x19b43fa416d8742 0xddc1b982f082e7 0x59c0b082a282eb) (w 0x19403480ac82cf 0x1cc12281d280cb 0x2b6407839880d3 0x4ca0bec30f0fbd))))) (q (q (q (q (w 0x21240ce4133836e 0x149428285310116 0xa8c14f817b0a5a 0x68e43381f2830b) (w 0x19e00f80670011 0x6c617582ef06f9 0x21fa0eec32d0e85 0xfa20d2c1a50d3a)) (q (w 0x39c01042218816 0x8b624d871c8043 0x69211bc40d07d1 0x6cc06241a589ea) (w 0x89e11384dc818b 0x86c25e82490e5d 0x8ee25082070d16 0x90602682cd0285))) (q (q (w 0xe6406080b70475 0x8f4140423b8902 0x1cbc0c188310c0e 0x153c2a084a109ba) (w 0x92e1b6823a8493 0x103a09cc4810271 0x18243ca425389de 0x51e03a814684ab)) (q (w 0x61a04bc309012d 0x180a0b5c21f02d6 0x61e3358075001e 0xd4c1a6845900ed) (w 0x1274167811680ef 0xd7c21182f0822f 0x19cc1da8345060a 0x127415d833900f6)))) (q (q (q (w 0x45c0768009092a 0x8da08bc3eb0746 0x181a10fc4930576 0xa7c262817b05f2) (w 0x8de36886d30546 0x9760e082d309fd 0x98e34b87610bdd 0x13b2132c4930ea9)) (q (w 0x99e24f84530ed6 0x60e10381830e5d 0x182a134c3ed0581 0x1224402427b892e) (w 0x7761fa81dc84fb 0x20f2067c3e3019d 0x1bc44742858912 0x49e13b8126851f))) (q (q (w 0x8820b9c48702e5 0xe2c11342218572 0x9de417857b05d2 0xa5625183550981) (w 0x88e24482450445 0x2343a9817d069d 0xa5e187881c82fb 0x220c30c87e902b1)) (q (w 0x163214dc2030392 0xf2c2fc42af817e 0x23401483870563 0xf4c31381188053) (w 0x126432485e8856f 0x241af81c704ca 0x3b437e81410ba6 0xb0c15d83a3022e)))))) (q (q (q (q (q (w 0xcdc13241c7866e 0x56417881c9096e 0xe8c24e848d0846 0xaf62498221043e) (w 0xaf415fc3db0ba5 0x1c92160c78d0bd2 0x1d6400f859f06e6 0xcdc0e385c901de)) (q (w 0x8842e982f1011a 0x124c31e821f057a 0x71e16082cb059e 0x27a15ec3690979) (w 0xa8a0b1c09902c6 0x4e20cac195047a 0x60a160c4010fd6 0x6042bd4183870e))) (q (q (w 0x15e4131870a8303 0x121c40f42d78a9e 0xb6e0b3813885b3 0x1422170c36d0ead) (w 0xe72172c1590c8e 0xbe425e4237846e 0x50a177c369072e 0x1dda0a1c32f00a2)) (q (w 0x127c25a84c10bfe 0x1e1a0bcc28d02f2 0x1ed2014c02b0052 0x6aa015c08d0fc2) (w 0x96c24881a50cf6 0x76c0f241a5835e 0x79632b85a483b7 0x1cda17ac0010b5d)))) (q (q (q (w 0x1be40014085810a 0x9b613685a485f7 0x69612d81a50565 0x1db208ec1890239) (w 0x150403a82830462 0xb14177854f0f92 0x9c1a984550666 0x3fc3eb8485069e)) (q (w 0xa0e0db808d03ea 0x88c122836d026d 0x2bc12d81da826f 0x74a057c4f50416) (w 0x90c09c816582ca 0x5e4059865c83b7 0x5e610784f305ba 0xbe4194856f0809))) (q (q (w 0x9161c3823a8447 0x9141b686cb0b21 0x1c92122c5af0b4a 0x1a6c3a7425b86c6) (w 0x104a02ac2ab00aa 0x111c22283f505da 0x1a1436680c7065e 0x95c12c820b09e6)) (q (w 0x195c0c5824d0356 0x14d420185248317 0xf44188841f0ae6 0x8cc22984a3079e) (w 0x12041b680fd0982 0x21542f485a10bce 0x5dc34481090316 0x82c07a8657050e))))) (q (q (q (q (w 0x95c12c82290386 0x5dc34685b082ef 0x1a320bbc1c30416 0xa34279803700aa) (w 0x82c12281770b62 0x2ba01bc5a50386 0x169401b86db0682 0x15617b80d6806f)) (q (w 0xa02057c3690831 0x1fea06bc5250a7a 0x10b4172417780ea 0x6ae22b873a8317) (w 0x75a105c23d0a5d 0xe0423441ab8356 0x91613988468467 0x1e3a044c089014d))) (q (q (w 0x9642d240a781ea 0x95e1c28396849b 0x92212cc79710c9 0x202a124c2070f22) (w 0x1fc2d2428d85b6 0xb6e1b2839880ff 0x1a42051c0a30a19 0x59c151873b02ba)) (q (w 0x2620b3c235090a 0x3742d242dd8cb2 0x7a60f485a481bb 0x16920f6c1ed0b49) (w 0x7ac2d241e783ce 0x78e0f185a483d7 0x169203dc07b0b49 0x77c2d240818102)))) (q (q (q (w 0xb9624b85a483bf 0x1692108c2110b49 0x8342d240e381c6 0x70e0e185a4841b) (w 0x16920e2c1c50b49 0x3a42d240e581ca 0x85e0e6821681d3 0x3ba109c1cd0425)) (q (w 0x73407940ef839a 0x9ae0e6826a81e7 0x16920f0c1e10b49 0x9442d242ed8caa) (w 0x98613085a484a3 0x169217ec6790b49 0x1ccc2d24215842a 0xc1634285a48607))) (q (q (w 0x1692184c1cd08cd 0x1ec42d243158f06 0xc963b885a4862f 0x1692076c0ed0b49) (w 0x4d42d243278d6e 0x9ee13d85a4826b 0x169200ec1cd0039 0x45c2d241418282)) (q (w 0x6960d285a4822f 0x220e6c6fd0b49 0x82a020c3390082 0x2ac444420b845e) (w 0x13fc03888908157 0x9d4405852905a6 0x1dec07885f70382 0x12240d540f18176))))))) (q (q (q (q (q (q (w 0x3ec01587cc8357 0x13fc17b85528057 0x102c1fa83b48383 0xbfc202422f8572) (w 0x1224260873b0573 0x1bc430342ff8472 0xfe407283b8867f 0x9f406982b88687)) (q (w 0x12fa0a8c1510ffa 0x88416842b988ae 0xcac120422185d6 0xce417883090012) (w 0x1962120c3f50576 0x161a175c0b30566 0xd161ce8309817e 0x1614178807f0281))) (q (q (w 0xd2615d80b7017e 0x20b2184c32f0611 0xd8c19b872500d6 0xc8c19783450612) (w 0xc26195832d05e2 0xacc03586030ce9 0x1cec1b182290e4a 0x32c25087890272)) (q (w 0xe1c1cd42b38c7a 0x4c415f82b30166 0x10c421c80410726 0x16c41fe8409087a) (w 0x1e341f4857d04d2 0xaec24983250c7a 0x47c16a832307ea 0xe3412440418612)))) (q (q (q (w 0x1ac0ec845d070e 0xda41b282430e4a 0x12043c4813906c6 0xff418480e50196) (w 0x162c0ed80ae8167 0xe6c3de80bf00d6 0x1fcc1c387a106c6 0x2cc1da84810ffa)) (q (w 0xcbc19183f50926 0x39406580410576 0x10c435c40b38612 0x92627984e90e3a) (w 0x2fc2c582830b11 0x83c124837f0736 0x16a407083230512 0x1ac12d42498926))) (q (q (w 0x8e4030825b850a 0xcbc1fa824904d3 0x32c24080410576 0x2cc2d8830901ca) (w 0x92615d82688083 0x183212dc25b03a5 0x8a42d484f30512 0x3841fa824904b6)) (q (w 0x39406584810576 0x10405985b10612 0x84c1a4839a8083 0xa44144837f06ba) (w 0x163a059c4e509c6 0x9263c4839d017e 0xe543da80bf0b11 0x9a410780b484d3))))) (q (q (q (q (w 0x2cc12487b70736 0x10e40a4814f01ea 0xbc41fe843d0862 0x118431583b908e6) (w 0xcbc19183f50082 0x38416f832b065a 0xaba020c2bb0612 0x1c1da40b38002)) (q (w 0x124c20481970686 0xd8c2d783f50576 0x2cc1848323073a 0xcac016832f0082) (w 0x1342674007865a 0x218a059c0090083 0xc6438e87950426 0x84e213804105c6))) (q (q (w 0x7760d784f303b9 0x802124c23904b5 0xdfc38e425b854e 0xcc018820884d3) (w 0xe401d403385c6 0x103407483b88073 0xa5c1e585f28077 0xd943da86490bf2)) (q (w 0x1f6c3c4827f06d2 0x3a61fe808d070e 0x19242fc83cb0bc9 0x3a404683db0f6a) (w 0x3a61fa8409070e 0x1ed432482b10515 0x9fe03a8387011a 0x32c1a18603023e)))) (q (q (q (w 0xfd415d80e90772 0x4ac43583d0823f 0xf94015412b81f6 0x3e4446402b811a) (w 0xbbc32482330bf2 0x179424084a10f0e 0x168c04683870056 0x3a41f4811f0002)) (q (w 0x16b2074c2bb0926 0x1c1fa82bb0256 0xf942d640f98b46 0x179207cc0f90b46) (w 0x8cc1e4817d057a 0x116c046875303ea 0xff422c8453089a 0x11641cf8799076a))) (q (q (w 0xaec24980f908b6 0x97a07cc00107ea 0x117405e8753072a 0x47e04687b503ea) (w 0x47c2d180fb0b59 0x32c1dc85af07fa 0x1c1fa82bb01f2 0x3d408f40f98002)) (q (w 0x71c2d883fd02e2 0xaec24980f907d2 0x4074800707ea 0x10fc18e809081f3) (w 0x94c35084ef0992 0x2461fa82bb0812 0x392095c46d0a7d 0x272099c0cb0266)))))) (q (q (q (q (q (w 0xf40bec08d016a 0x1cf427982e30286 0x11cc236812b09ca 0x1c07c80410746) (w 0x71e21382bb07ea 0xa2401e805102f9 0x5f615d80f901c2 0xb8c0a4843b1099)) (q (w 0x1040e3811d02fa 0x11b407c81ef000e 0xaec1dc83a308e6 0x6bc0a4404187ea) (w 0x26c3ad85a9007a 0x3dc0f9411d80d6 0xdcc05e80fd0b22 0x3fc08e87bd06c6))) (q (q (w 0x16bc2d6811f01ea 0xff402082f1011a 0x1c1fa86830772 0x3e41d1800101d2) (w 0x9a414140418576 0x16bc2d681330b52 0x3de07283a308da 0x32c0ea813304b1)) (q (w 0x4760728485036e 0x38407480f70081 0x10600080f90576 0x10602080e90b61) (w 0x208207bc3370481 0x1cdc0808235028e 0x1c941b1811d0bca 0x5fc10d80f502e2)))) (q (q (q (w 0x1d43eb866703aa 0x4301806b00de 0x121407485b10196 0x18ac07280f7036e) (w 0x8bc07c802107ea 0x8604684930082 0x8b412a826b0cc1 0x12cc1b9835d06c2)) (q (w 0x10543d040418522 0x6bc3c483fd0886 0x1c1fa85b10b5e 0x12140bc85a681cb) (w 0x174c02082f081d3 0x13cc0ee874701d2 0xd8c01083f501ca 0x3960d782bb01c2))) (q (q (w 0xfd407284090199 0x188417140cd800e 0x112421f813f0342 0x9242e640e589ee) (w 0x4f410040e98ba6 0xfc42d40f9825e 0x341cc830b0d8a 0x8cc147839d013a)) (q (w 0xbc417983770cb2 0x23c2218083084e 0x3a4148804101f2 0x11b423d80cb01ca) (w 0x124c1da83e90772 0xd8c010800707ea 0xaec07084850676 0x16ba01fc0cd0002))))) (q (q (q (w 0x3961b1849f097a 0xbc41b985690b31 0x7540ec80730166 0x124c339847f036a) (w 0x32c07480e50762 0x102c07380210676 0x4066803f07fa 0xaec1fa8007090a)) (q (w 0x2ce3d385da80e7 0x1cc24d85b10f12 0xcec1b1802101d2 0xfc1fe80cd0002) (w 0x2d41cc40738196 0x109c028879506fe 0xd8c02082f10426 0x10941cc40b588e6))) (q (q (w 0x2d61b180b50f6e 0x2d42e986410b99 0x1cc230863d0c56 0x401f83fd0816) (w 0xfd415d80e1019a 0xfe1b18021000e 0x109c27284f30b51 0x11cc148804105e2)) (q (w 0xd8c3c486410b62 0xff420685a70b5e 0x1a0c0cb862b0772 0x841fa82bb08c2) (w 0xe7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,253),(1,1918587496001439842308),(3,1876177),(6,2147663877),(11,6912983047),(14,92370050850869),(16,1876023),(17,468419443975028743),(18,3837386691973973352455),(19,770067),(20,572013783833567254),(21,69825901027369),(22,14161658060),(25,4990047229547987754162475928797319),(27,12953509940),(28,9076694405056833142919),(29,1044961020786090036),(31,125908913823797),(32,77078319154861685955985461),(42,37480168814823610415054876),(43,66498963579883003948712076),(44,69825297080375),(45,6308651030),(48,574473396463276075697048035348),(50,6936696433976968110220),(51,98417364869254),(52,68723033800733),(56,222653050953734),(57,125908913782837),(59,88859885128365019291369512),(61,10000425012),(63,10537312308),(64,10000310324),(66,255033179546539802133392449540),(68,1787963140617969668),(71,8375677594009993519254),(72,140204712960208),(73,10134659206),(75,57181517520975),(81,1193503383168974875),(82,4058752127205888040982),(83,1148545463832068135),(85,3431387165223612030993),(86,1837519230737154080),(87,38388006958739093413380140),(88,572025879938170940),(89,1135012667737473116),(92,10470162465),(94,68726725247027),(98,9445602264933595324561),(103,4280108551390592573478),(104,287220224957064504802296365062),(106,8523472928),(107,2361467000100808409132),(110,95119098552372),(112,125907236135081),(113,92919806599220),(117,8707908163811694452869),(118,1044961022799028276),(119,774711505958502453),(120,571992890830823453),(121,1026915284114505781),(123,1031440326835863605),(126,68726725247036),(129,727940178971584252433408524294),(130,6912663559),(131,15053106163583673434129),(134,119688268350334854356123680),(137,1837537373685661772),(139,127008962437172),(141,3691323409),(147,292764215503224854),(149,1148548762098712766),(154,77078245471472032650027060),(155,8389042205),(156,69827377856572),(160,990912327699300404),(161,125907370320017),(168,110016861793418370311692329),(169,4648863265240792809516),(171,139650796011693),(173,31435797894589808457883654),(175,224853684822022),(177,224852879605780),(178,490925348289355796),(179,562985691106353184),(181,12819341489),(182,3837386693622905561120),(185,4612140932571314167849),(186,14832746653),(187,3320765255823652986886),(192,1652882090032988199),(193,8523849775),(194,160950341134414148100799217668),(195,30240126795781),(197,5172618633796568188539819372503212),(201,1783457341564592145),(202,562985690569449504),(203,139103590449316),(204,292766964148076561),(209,38083524775852071021019158),(210,9445872482560236585012),(213,4612172442925298786324),(214,9445872504002324045969),(216,138553297854620),(224,28413077526175417653837828),(225,12282388532),(226,12550823988),(230,10000318516),(231,29139809861637),(233,32988905898004),(237,572025875709927444),(239,101715899752500),(240,103914923008052),(241,846777896022474804),(242,106115557081140),(243,9002857885867223187508),(244,9002839868169239298100),(245,9002857882567748780084),(246,9076653869361651695668),(248,463906499438460975),(255,522450546083667988),(259,69827377741886),(261,1842040971433844782),(262,101717107875892),(264,106115288604724),(266,73751559392985784054349876),(267,105565532782645),(268,1819557058157355049),(270,19042574141505591390339090),(271,15504023725),(272,1099004216918728838),(273,4021840612566875078672),(274,4949479939901214698630587385962646),(275,13503588686185123004494),(278,1148539963723669676),(279,134155788370125),(281,745494),(283,309520072064720169385184428064),(285,572025878461775924),(290,562985691509088288),(293,572025878461448221),(294,106115556941876),(295,12396635406480561504321),(296,103915527053364),(299,6174670927),(301,636375536251890757990742368422),(302,1787951594202177554),(303,8560226106682240458784),(304,9002839868169843277876),(305,110621361542676137166618694),(306,9224480049372071608498),(307,631423777164660360175984369734),(310,77078282130749906077515828),(311,3837377666631099293701),(315,1837538473801269324),(316,8523358263),(317,103366442246196),(318,68726724976693),(319,571987392802914325),(321,38085775467801689352233013),(323,106115691372716),(324,140200686117036),(326,122106193817057960648998944),(327,63775231475731),(328,140200551833772),(330,563013731471810620),(331,69827377619015),(333,609140252252868158485553291414),(334,572024227247915055),(338,459397402118651924),(342,8560329651540451581974),(346,139101174472756),(347,591805464962388550286618984615),(348,563013732343971891),(352,38388006981257641843245101),(361,2751725575),(363,2555853512424546430943676898787372),(364,563017030409134125),(365,68725785714720),(366,105563585429524),(368,8389263389),(370,2007092),(372,224306412503116),(373,9445579743636118274081),(374,9002857885867558862900),(375,563017031416004685),(378,124),(379,6308864032),(381,257507245719818253582884552710),(382,5111771392894879038907413972549684),(383,110016861820443816769265708),(384,77380550686333686760472748),(385,828760199649271860),(386,1148524020200898612),(390,468430992672694351),(394,1031424931324395572),(395,990907380098187316),(399,8523399219),(403,9445872497402972569652),(415,314473645536741074742530113568),(452,69827176489039),(456,2080991),(470,292763115857379348),(476,1062977070777794724),(479,1044962119425245311),(494,32989040254996),(529,135255434215631),(560,1112516666678870180),(561,16913301621),(613,51680737902599),(621,69827176046639),(627,9445881440825787334711),(637,8389378077),(639,218254266122244),(642,222652312633348),(643,224851335888900),(645,1475820599486753849348),(647,3252489),(648,3350793),(649,69825095532573),(650,3219739),(651,3219749),(652,3252517),(657,3350823),(658,216057927548972),(660,217707194990636),(661,213861052039244),(663,224854020571180),(668,4648867771589467684908),(669,9335151509363719110844),(673,3350847),(676,3252551),(678,8523571222),(679,222657145061452),(680,3318097),(681,217709342736460),(703,563007134804615245),(751,126459138875433),(757,6912884815),(759,495453140528439366),(761,4095636601008770613294),(763,571992889958408224),(766,69827377504311),(769,30240126828564),(771,3320765255823988736044),(778,573459),(779,31131979875570177766735876),(782,15503843494),(783,8523571262),(784,1144045712428294318),(785,124809335333012),(788,869295894495019144),(789,127558718603428),(793,3691151368),(795,522450545815232548),(796,8523497542),(802,68723839320117),(804,8523399223),(806,2751643665),(807,38387896237737304828248096),(812,12886179873),(815,30239321489415),(817,9999482902),(818,14905261975772418277405),(819,30240126844950),(820,38486598270998),(821,29139205685253),(823,4095636594410358423596),(825,9224480056518695641235),(831,1237125),(832,4612172464368527310884),(837,69827377725500),(838,9408708773487305965734),(842,60480052568102),(843,56631627399206),(847,69827377872958),(849,9298194926832661831741),(850,51681744396309),(857,106115690905654),(858,4698128439),(862,563013731270230075),(866,405368501919383568),(872,4612208486566060204064),(876,468430992672677920),(882,4280113054993441464356),(885,4021840609816753848364),(886,69825297129531),(888,69827176292384),(889,572025876515348512),(890,1918587497101152796676),(903,1148553160413692070),(904,1819489987478298665),(906,571992890025566240),(907,563017029805056045),(909,314465183056012789434441646124),(914,125908847050900),(915,217711825903692),(916,14831829024),(917,68724644380689),(918,68725785501725),(919,69827377872990),(920,9445881521099733713071),(925,563017030878896181),(926,126458804101254),(933,609136019573626447386241253544),(935,1035925232349929606),(936,8389353504),(941,4362256404),(964,69827377856604),(965,8523251547150365376678),(970,9408965508355497320620),(971,563000534513369133),(974,2751627281),(976,8523849838),(979,8523579457),(981,4362567728),(985,3691298835),(986,6308683814),(987,2080863),(988,8523726939),(990,124809335308436),(992,30829305680793252013326340),(994,1071984268623061157),(995,8523726910),(996,3800434644936837709828),(1001,26575888460),(1003,4161200181),(1004,139646500577342),(1005,8523849790),(1006,98530332310453589293457414),(1007,3763541157889266212870),(1015,4362584112),(1019,255033179546553315131432206357),(1022,563013729055580196),(1025,27447713796),(1028,3691061255),(1029,1819524072808636460),(1030,3505232696561084252204),(1032,468430992672546863),(1033,2751627271),(1035,1842028877946437636),(1036,110621361574201334557949990),(1037,4280086028997496553522),(1044,468400752277233669),(1045,140203236311206),(1049,9408695262138332397718),(1053,9408974493560760926310),(1056,4280113056093489889316),(1059,562985691710447648),(1060,17593662578695),(1063,77380587377136758250930350),(1067,3691249684),(1076,311980234963780167453859217430),(1079,224851671523337),(1089,1022421581367271574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2726478,get4 s2726478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2726478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d3c27b828704b5 0x110c21f846d08f6 0x1e242d740b5876a 0xb2c18d80b507fa) (w 0x6c17180050926 0x1c1fa82bb01de 0x1cc2d88363007e 0x7e40fd8224816b)) (q (w 0xe8c1df849d04ca 0x2d417882d106be 0xb8c110833b0b62 0x1c1fa82bb0036) (w 0xfc03980ef000a 0x19fc10140b58926 0x8b4276821708ee 0x104178831b0632))) (q (q (w 0x88405a82910936 0x3bc002801b05c6 0x1c1fa82bb0926 0x1d2a020c03f00e6) (w 0x2d627984e1042e 0x22066c2710f8d 0x824154803100ca 0xb8c0d880cd0e96)) (q (w 0x16c4310842f09ee 0x1054236847b016a 0x5bc15b83b50892 0x103407581690f8a) (w 0x124c0208155043e 0x7400383f50576 0x169c000803f00e6 0x8ec2e9401d8042)))) (q (q (q (w 0x842ea8001070e 0x1cba01fc01d06c6 0xff421f84150f6e 0xd8c05983630f12) (w 0xdc00084f70b62 0xfd400e8007007e 0x10624084bc807f 0x124c09a849f0b5e)) (q (w 0x24400e833b06c6 0x1961fe8007007e 0x85411480fd0b5d 0xc5401b80650762) (w 0xfc00380910682 0xff42498363003a 0xdfc12f826680cb 0x1a8c2c9839907ca))) (q (q (w 0xdfc09540738cb2 0xbc406084270732 0x8fc039837706e6 0xd8c07e80410b52) (w 0xe0412f82d68083 0xe6436886d905f2 0x16b406083e5073a 0xe7c26a84810b46)) (q (w 0x16bc02085a906c6 0xa442498065076a 0x126c15d83f50076 0xdc1a08315022e) (w 0x1c01f8091003a 0x169a00ec0210b4e 0x109c09540218042 0x2d4224403f8e7a))))) (q (q (q (q (w 0xee423d81690f8a 0x38410f840d076a 0xfd415d849302aa 0x106010849b000e) (w 0xb8a019c0390065 0x424026818d006a 0x56407784290342 0xcc23d81c90c56)) (q (w 0x126c00383f50576 0xd601080410522 0xa6c09880670411 0xa4424d849301de) (w 0xd404980210082 0xfe01f82d08073 0x85c08c84f30e61 0x82401f82e30276))) (q (q (w 0x18ac239847b1106 0xaec01a80930072 0xa4424d800707ea 0xb8a01ac0210082) (w 0x7c00c862b007e 0xfd415d8035000a 0x840208291000e 0xd41d1818a806b)) (q (w 0x841fa84930082 0xc7c0ec4035867a 0x27a01cc2c3090a 0xb8c0a1803d0172) (w 0x1ac00380790072 0x3bc01a85b10196 0x7c15d83b5081a 0x2424983f50c56)))) (q (q (q (w 0xfe1fa862b003e 0xfc026803905c5 0x7c2d8840d01de 0x124c31583b50196) (w 0x1ac00383f50576 0x23c0774039806a 0x105413880830f8a 0xe1c26c84dd00b6)) (q (w 0x1c1fa81d908ae 0xe403584850042 0xd42d8801f0196 0x76c05787a0803f) (w 0x9f42d0859d0f12 0x5c0e0403f826e 0x167c1c380b70a26 0xc1c01f85e90bca))) (q (q (w 0xb8c16182d10c2a 0x14005801900fa 0x1f642ee400b80d6 0xfa00cc271050e) (w 0x64019800900f2 0x103400585af00c2 0x7c0cb83b907fa 0xe4236847b0746)) (q (w 0xfd415d806b006a 0x2e2428021000e 0xc6c3ca86390b61 0x6c17182c30e7a) (w 0x3dc2068423000a 0x11bc23a8331005a 0x1c9431583b5045e 0xaec249800b0f7a)))))) (q (q (q (q (q (w 0x8400e800707ea 0x167c05580f0800b 0xe642de85db0b1a 0x15c20a80b90d3e) (w 0xbc02980c90642 0x16c43db83910096 0xb34138829105c6 0xb420480090066)) (q (w 0x8bc076846f0672 0x1c940a08315076a 0x7400384930f7a 0xdc15d83f50076) (w 0x2e01080050386 0x65c1da81e10a75 0xfd415d84930812 0x6e0058005003a))) (q (q (w 0x9c414887d90b61 0xe2411e871a803b 0x16742cc8183070e 0x4e41b2836d06d2) (w 0x16c41fe84a10f12 0x7e236849b076a 0x7c0f6808305b9 0xec24981df003a)) (q (w 0x1ac08b82bb07ea 0x1401b800b00fe 0x7600d85af0042 0x64103872d0b41) (w 0xcc13882910f6e 0x16bc00e84610012 0x1fc03d80810036 0x1401d81c30016)))) (q (q (q (w 0xfd415d80070042 0x1e11c81aa800b 0x2e12e806d02c5 0x660b182d302bd) (w 0xa0200dc28d053d 0xccc2a1834f011a 0xcfa00ec5f304ee 0xda41b281610de6)) (q (w 0x1cec060829d0546 0x120425082390162 0x861c182da803f 0x1c52016c4570f2d) (w 0xba400d820b09b6 0x30c39580210a9e 0x53c2d1401b8942 0xce12681e2805f))) (q (q (w 0x168a01ac4f50349 0x18a42d140398296 0xb0c07a86688077 0xfe04683d507ae) (w 0x1ad40fb82c3014d 0x23401f812b04e2 0x19ba01fc4990842 0x2c17440418626)) (q (w 0x8438d400b8fa6 0xfec2d140218de2 0x14e24487fc8097 0x92a02bc4830581) (w 0xf84131405b826e 0x196250829c80c3 0x168a033c1a70b45 0x37c2d1406d8352))))) (q (q (q (q (w 0x1e606e85a280e7 0x168a03dc19f0b45 0xfc42d1407d835e 0x24610785a2811f) (w 0x168a049c2110b45 0x1442d140a78342 0x13602685a280a3 0x168a055c0e30b45)) (q (w 0x4242d140b1841a 0x2d608585a28167 0x168a05cc1110b45 0x43c2d1404f809e) (w 0x3360a285a28193 0x1f406ec14d0b45 0x116c25d83aa81bf 0x38624481d903a6))) (q (q (w 0x7540ad845d0045 0x38e0ed80d68047 0x13fc38881510219 0x15c4068806f0a0a) (w 0x122400c82d3039e 0xa5411b40198472 0x72072c39d0616 0x192417780590622)) (q (w 0x17f43ed81830f42 0x76202cc4a1070e 0x39e03a809b001e 0xa1a06fc09101bd) (w 0x24401c878b00e6 0x3a604982aa80e7 0x3ae05c80910d19 0x36a019c07f0065)))) (q (q (q (w 0x6e402981d70026 0x4e28b85250462 0x3cc0ac81c900e5 0x37401c806700f6) (w 0xba01cc08f0172 0x34c011402f80da 0x2e404780dc8047 0x1b611881fe80cf)) (q (w 0x1ce1a8830f069d 0x18203dc387002d 0x18634b85ef0302 0x36e06d85190ad9) (w 0x206a042c3ad0109 0x36c17f40ed86ae 0x1b4375800681b7 0x129406d8052800f))) (q (q (w 0x1cac003807502a6 0x5ec0098531033a 0x59c24287ab053e 0xba003c2390182) (w 0x44420401380f2 0x7f40b580cc8023 0x264437809e805f 0x111c19780c6819b)) (q (w 0x13cc18281e50852 0x13c00440db849a 0x48c301404f809a 0x7d40de853881df) (w 0x1740fa40f183ee 0x8c435e405d837e 0x59c0c8801881e7 0x1d6a00cc0c10f56))))))) (q (q (q (q (q (q (w 0x3040db81f1010a 0x1cb41b680e4810b 0x8ac04240e5847e 0x216060818707ba) (w 0x213a05dc0bb01c9 0x37c0d680b3050e 0x1f4025832f00a2 0x90c29440df8122)) (q (w 0x6dc43440e58462 0x13c01c40f7811a 0xe607581cb0122 0xf5a027c0bf1091) (w 0x108405c882b0c46 0xe62048c04b0936 0xd94079405580aa 0x39c11987c881d7))) (q (q (w 0x9c0db808d0c92 0x9c3e440f9870e 0x3f2084c369072a 0xa2085c68103a2) (w 0x1940684029870e 0x34613f82a480cb 0x1e5c29485390111 0x2260db848501e6)) (q (w 0x75a059c0b30401 0x1a7a087c4850572 0x10606b82070082 0x35e2ba8727044d) (w 0x12140ed806d0081 0x4460db87f68083 0x176a08bc0010ba5 0x59408741198002)))) (q (q (q (w 0x3bc319410f8486 0x442077c08d0cce 0x6dc0f882350456 0x5741398110823b) (w 0x474151829f0c6e 0x7c40608485010a 0x1b40714085836e 0x1a9406a40e3890a)) (q (w 0x72088c387052e 0x38c08885f301d6 0x60c3d0820705de 0x128424280d1070e) (w 0x7617a801f05ea 0x22201cc0050071 0x2024265809d072a 0x1bc333817f0f82))) (q (q (w 0xa943eb808d00ea 0xe42d340d1836e 0x16b406885b10b52 0x61201cc2f5003a) (w 0xa940c3827300de 0x3040b386450472 0x16c404885a681a3 0x3cc03583630b5a)) (q (w 0x5ec068815300da 0x30432287ab02ce 0x121400e80390472 0xd94345401d85ea) (w 0x57c27f82e901ca 0xbbc07c80e300ea 0xe1c00f8027040e 0x128403d83890306))))) (q (q (q (q (w 0x5dc42b401f890a 0x2241c2839506d2 0x121407382330506 0x199c07f8101036e) (w 0x44a01cc01f011a 0x9c050406b86d2 0xe0419984a306b6 0xe54084835280f7)) (q (w 0x25c1cd40898466 0x116c0814091870a 0x3c1cd81d90696 0x334401855b0652) (w 0xd94035852b0a46 0x264045809f06d2 0x76204bc091090a 0x10c0078223017a))) (q (q (w 0x41c285400f890a 0xd2c030800f1006 0x25c1cc839d0702 0x27c036801f0122) (w 0x121404c80870116 0x10e00285aa801f 0xe4007809787c2 0x10c06c80e0801f)) (q (w 0x1492050c06b0a0e 0x116428e83cd0836 0x28416285eb00ee 0xe41ca8017004e) (w 0x43c007848500da 0x121406c8010802f 0x6ec05180628023 0x26c008850b0092)))) (q (q (q (w 0xb1c1c0834b068e 0x1ec28a855c8023 0xe5c2bf86c50652 0x7c09b80610022) (w 0x46087848500da 0x4401cc30d04ad 0x2fc00b80430742 0x3e04b810f001e)) (q (w 0x1d40af8803009d 0x4403580ac8023 0x9404e40118e56 0x57c40b880308b2) (w 0xda41b2806b0f92 0x5e048806f00ea 0xe04362857f0085 0x4400b8399073a))) (q (q (w 0x4604b800f0122 0x18408583ff0f91 0x3cc03780750086 0xb438b4025890a) (w 0xe8401c8024805b 0x224016804307c2 0x1d400880950466 0x7417a801f001e)) (q (w 0x5c1f08006801f 0x1b407980850182 0x59c042817b02a6 0x8e406086450f56) (w 0x121400e801f001e 0x22c164400785ea 0xe2c199854d069a 0x8e4032400f85ce)))))) (q (q (q (q (q (w 0x46409810f090a 0x440c1801f0081 0x1524007401181de 0x44417780d70be6) (w 0x60c3d08387003e 0xbd400884a1090a 0x8e400c400f800e 0x8a008c00705ea)) (q (w 0x34c24281730dca 0x442d4401787ce 0xb4c27f81928033 0x11c05f866b025a) (w 0x13cc35980c50b0e 0x90c07b85910032 0x14c2d880170452 0x34c1f38069051e))) (q (q (w 0x1214007800705ea 0x1e00285ab0022 0x16c42d684990e1d 0x1c0498032801f) (w 0x120401480588023 0x1cc3ee4017811a 0x13fc19a87b30c2a 0xbea00cc08d0a92)) (q (w 0x1c0f4401d800e 0x8e00381e6803f 0x78a012c00703d5 0x1c03f4029800e) (w 0xce0038080805b 0x70a01cc00705c9 0x1c0e24041800e 0x13e00382b4808f)))) (q (q (q (w 0x942029c00705d9 0x1c1304059800e 0x18e00382fc80c3 0x872032c00704d9) (w 0x1c0014069800e 0x1b600386f48007 0xc5a037c0070605 0x1c1934075800e)) (q (w 0x1ee003827a80ef 0xda01ac0070069 0x1c0e64037800e 0x206003824c80ff) (w 0x2aa042c0070125 0x1c0584089800e 0x1e600380788117 0x36a048c00701d1))) (q (q (w 0x1c0094093800e 0x4e0408022800f 0xe40198089003d 0x8e042803a803f) (w 0x13c03e84f50121 0xa604480288077 0x2d401140898012 0xcc0144023809a)) (q (w 0x1ec04440298012 0xe401680128067 0xa603d80288027 0x1e4023802302b1) (w 0x4404080130066 0x1da008c085005a 0x55c06e81890e52 0x135406f804b00a2))))) (q (q (q (q (w 0xec27a807d010a 0x8e13c81188027 0x15441274033802e 0x15c177880b015e) (w 0x81c3978275082e 0x12841c383e10742 0xb64327403b8902 0x17342e780c10076)) (q (w 0xee00284a1070e 0xe6c00d83650d89 0x30417786f10f4e 0x6e24084a1070e) (w 0x1bc03080a70601 0x12c2cc8415005a 0x12e41c3805b0e5e 0x1401c808b0082))) (q (q (w 0x13dc019803b0036 0x6e26a82f50972 0xd341e580cf00d1 0xccc30f87b901da) (w 0x154a019c3a1070e 0x30417b805504ba 0x19bc13784fe8077 0x129c3dc803301ae)) (q (w 0x3543d382f70076 0x17dc16980270dda 0xe1c2f0846307ce 0x46400080050182) (w 0x82011c01b0046 0x12841778183032a 0x16a406083870902 0x31a00dc0230036)))) (q (q (q (w 0x2141c380350026 0x16bc02784f505d6 0x46042801100fa 0x4e000802b0bc9) (w 0x23400983ef0559 0xdc08b4013870e 0x5c00d80110026 0x4401b85a68023)) (q (w 0x3400c40118036 0x19a009c08d0cbe 0x274150803d031e 0x9c410280830182) (w 0x22c24e80b90402 0x206434a40178082 0x82c0cc40198022 0x6e1b2806b0c0e))) (q (q (w 0x6c1cc86d11019 0x9140b686d90e56 0x30c1f084870742 0x143c035810c8037) (w 0x3400d80490a22 0x30436c816d013a 0x41404684870742 0x10c17a85a707c2)) (q (w 0x2403286728037 0x10414980b28013 0x22010c49b0116 0x442d8400980fe) (w 0x126c01c80088047 0x20c33180628013 0x2406482050402 0x8c24d802100de)))))))) (q (q (q (q (q (w 0xe400f82f50972 0x1041e083a50532 0x1400d80c10116 0x1e401780528037) (w 0x81410080310522 0x7c03780090192 0x126c04580410072 0x5d403a40098042)) (q (w 0x20aa00fc82b0c3a 0x1ed41a980f50586 0x86046803f06fe 0x6c2d385ad011e) (w 0x242f340278046 0x5c0028011074a 0x16a401382990036 0x13400382888013))) (q (q (w 0x12c04980290122 0x2403e84f3010a 0x204407840078046 0x1c00880fb03ee) (w 0x4c0ca85288013 0x2340608245024e 0x15fc3e94017800e 0x5c41d401b85c2)) (q (w 0x17416180f501f6 0xb4c00680030c2a 0x1c04680c10eb6 0x16ac0678008802f) (w 0x3ec27380a5078e 0xf7c1f780098b5a 0x1c0008463011a 0x177c0044027800a)))) (q (q (q (w 0x16a427980270042 0x4231808d002e 0x2600280070152 0x19340cd882900d9) (w 0x169a014c0070f3a 0x1c433240098012 0x3043ad801705a6 0x6a00bc007011a)) (q (w 0x166400984fb07ce 0x1c32c81190bae 0x10540524013800a 0x6cc01084470b3a) (w 0x161401383e7065e 0x13cc08d808d0b36 0x4e00280070026 0x3f405e82470345))) (q (q (w 0x13ec18586c505f2 0x16bc009836d05c2 0x23408d8233002e 0x4401180090002) (w 0xe040054013800e 0xb8427d857f0616 0x45c2cb83e7016e 0x8c00480130b9e)) (q (w 0x2102004c005000e 0x48430b809f002a 0x9c43f78847024a 0x65402080f51066) (w 0xf9c04380830182 0x58c2bd400b800e 0x5b4005801d0032 0xf9c04380c105a6))))) (q (q (q (w 0x2e00280070b56 0x20ac23c82cf003d 0x3e00885ad001e 0x1414094821902b1) (w 0x9402280cb0f8a 0x45400e8059013e 0x10841f7800f01ea 0x161c197800b0b5a)) (q (w 0xe42d583e70052 0xb406082d30082 0xbd400084630152 0x1400380870046) (w 0x3e2bf839c8017 0x1294297860700d6 0x6541d0816d08be 0x3a008c00707ce))) (q (q (w 0xf9c00887df06d2 0x185403985ab000e 0x34001833500be 0xbd400587510132) (w 0x423180c105a6 0x164400380050152 0x1400084630176 0xdc2d4800905ea)) (w 0x12 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h42 h56 h59 h64 h79 h81 h100 h108 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u106 := (R (R (R Z3970 u15 15) u42 42) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u120 := (R (R (R Z3977 u15 15) u56 56) u79 79)
  have u107 := (R u108 (R u106 (R u100 Z2251 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2260 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2263 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2264 100) 106) 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u12 := (R (R (R Z3919 u15 15) u76 76) u79 79)
  have u43 := (R (R (R Z3971 u15 15) u79 79) u107 107)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u60 := (R (R (R Z3978 u15 15) u79 79) u124 124)
  have good : Claims4 f s2726478 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1389,Z2771,(R u1 Z9 1)⟩,⟨(R u106 Z505 106),(R Z1574 u15 15),(R u60 (R u57 Z2947 57) 60),(R u106 Z505 106)⟩,⟨Z956,(R u101 Z1934 101),Z3322,Z956⟩,⟨(R u21 Z1142 21),(R u48 (R u43 Z2383 43) 48),Z3868,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1478 85),(R u120 Z2837 120),(R u65 Z71 65)⟩,⟨(R (R Z639 u5 5) u15 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3106 57),(R (R Z639 u5 5) u15 15)⟩,⟨Z990,Z2009,Z3505,Z990⟩,⟨(R u120 Z1215 120),(R u57 Z2490 57),Z3960,(R u120 Z1215 120)⟩⟩,⟨⟨(R u12 Z149 12),Z1517,(R u120 Z2907 120),(R u12 Z149 12)⟩,⟨(R u48 (R u12 Z796 12) 48),(R u106 Z1758 106),(R (R Z3181 u64 64) u190 190),(R u48 (R u12 Z796 12) 48)⟩,⟨Z1029,(R u108 (R u106 Z2156 106) 108),Z3611,Z1029⟩,⟨(R Z1256 u17 17),Z2594,Z4034,(R Z1256 u17 17)⟩⟩,⟨⟨(R u1 Z420 1),Z1543,(R u121 Z2930 121),(R u1 Z420 1)⟩,⟨Z922,(R u108 (R u100 Z1864 100) 108),Z3246,Z922⟩,⟨(R u21 Z1080 21),(R u101 Z2311 101),Z3694,(R u21 Z1080 21)⟩,⟨Z1331,(R u60 Z2649 60),Z4146,Z1331⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1393,(R u120 Z2790 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z520 12),Z1583,(R u57 Z2953 57),(R u12 Z520 12)⟩,⟨Z967,(R u37 Z1959 37),Z3328,Z967⟩,⟨(R u85 Z1166 85),(R u48 Z2390 48),Z3902,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1500,(R u120 Z2841 120),(R u1 Z102 1)⟩,⟨Z671,Z1651,(R u57 Z3118 57),Z671⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2034 u36 36) u56 56),Z3521,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1221 120),(R Z2562 u178 178),(R (R Z3966 u15 15) u79 79),(R u120 Z1221 120)⟩⟩,⟨⟨(R Z164 u36 36),Z1521,(R u120 Z2911 120),(R Z164 u36 36)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R (R Z1788 u33 33) u36 36),Z3205,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨Z1038,(R u43 Z2185 43),Z3645,Z1038⟩,⟨(R u121 Z1274 121),Z2610,Z4048,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z443 65),Z1547,(R u121 Z2934 121),(R u65 Z443 65)⟩,⟨Z927,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3261,Z927⟩,⟨(R u85 Z1103 85),(R u48 Z2343 48),Z3756,(R u85 Z1103 85)⟩,⟨Z1338,(R u120 Z2674 120),Z4167,Z1338⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1431,(R u120 Z2794 120),(R u1 Z39 1)⟩,⟨(R u43 Z532 43),Z1592,(R u121 Z2979 121),(R u43 Z532 43)⟩,⟨Z971,(R u37 Z1970 37),Z3359,Z971⟩,⟨Z1187,(R (R (R Z2431 u79 79) u107 107) u112 112),(R (R Z3940 u15 15) u79 79),Z1187⟩⟩,⟨⟨(R u65 Z116 65),Z1507,(R u120 Z2888 120),(R u65 Z116 65)⟩,⟨Z723,Z1657,(R u121 Z3138 121),Z723⟩,⟨Z1017,Z2064,Z3546,Z1017⟩,⟨(R u120 Z1227 120),Z2574,(R (R Z3980 u15 15) u79 79),(R u120 Z1227 120)⟩⟩,⟨⟨(R u100 Z186 100),Z1532,(R u57 Z2918 57),(R u100 Z186 100)⟩,⟨Z897,(R (R Z1817 u97 97) u107 107),Z3209,Z897⟩,⟨(R u21 Z1046 21),(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3663,(R u21 Z1046 21)⟩,⟨Z1305,(R (R Z2618 u59 59) u179 179),Z4058,Z1305⟩⟩,⟨⟨(R u12 Z470 12),Z1553,(R u121 Z2938 121),(R u12 Z470 12)⟩,⟨(R Z932 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3294,(R Z932 u81 81)⟩,⟨(R u85 Z1108 85),(R u106 Z2361 106),Z3817,(R u85 Z1108 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 Z2680 120),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1447,Z2824,(R u65 Z63 65)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1606,(R u121 Z3036 121),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z3491,(R Z985 u81 81)⟩,⟨Z1196,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3946,Z1196⟩⟩,⟨⟨(R u65 Z129 65),Z1513,(R u120 Z2899 120),(R u65 Z129 65)⟩,⟨(R u48 Z792 48),(R u100 Z1750 100),Z3158,(R u48 Z792 48)⟩,⟨Z1022,(R u121 (R u106 Z2100 106) 121),Z3598,Z1022⟩,⟨(R u57 Z1242 57),Z2590,Z4026,(R u57 Z1242 57)⟩⟩,⟨⟨Z372,Z1538,(R u57 Z2926 57),Z372⟩,⟨Z903,(R u108 (R u100 Z1855 100) 108),(R (R (R Z3232 u59 59) u64 64) u191 191),Z903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2284 37),Z3670,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1312 u28 28) u154 154),Z2643,Z4072,(R (R Z1312 u28 28) u154 154)⟩⟩,⟨⟨(R u106 Z492 106),Z1560,(R u121 Z2942 121),(R u106 Z492 106)⟩,⟨Z944,(R u37 Z1908 37),Z3317,Z944⟩,⟨(R u21 Z1130 21),(R u106 Z2374 106),Z3824,(R u21 Z1130 21)⟩,⟨Z1369,(R u100 Z2689 100),Z1369,Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1390,Z2773,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z512,(R Z1577 u15 15),(R u60 (R u57 Z2948 57) 60),Z512⟩,⟨(R Z957 u17 17),(R u101 Z1937 101),Z3323,(R Z957 u17 17)⟩,⟨(R u21 Z1144 21),(R u48 Z2385 48),Z3871,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1481 85),(R u120 Z2838 120),(R u1 Z90 1)⟩,⟨(R (R Z642 u5 5) u15 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3111 57),(R (R Z642 u5 5) u15 15)⟩,⟨Z992,Z2011,Z3506,Z992⟩,⟨Z1216,(R u121 Z2516 121),(R (R Z3963 u15 15) u79 79),Z1216⟩⟩,⟨⟨(R u12 Z152 12),Z1518,(R u120 Z2908 120),(R u12 Z152 12)⟩,⟨(R u48 Z797 48),Z1765,(R (R Z3182 u64 64) u190 190),(R u48 Z797 48)⟩,⟨Z1030,(R u106 Z2161 106),Z3612,Z1030⟩,⟨(R u121 Z1265 121),Z2600,Z4035,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z429 u137 137),Z1544,(R u121 Z2931 121),(R Z429 u137 137)⟩,⟨Z923,(R u100 Z1867 100),Z3258,Z923⟩,⟨(R u21 Z1081 21),Z2329,Z3742,(R u21 Z1081 21)⟩,⟨Z1335,Z2651,Z4147,Z1335⟩⟩⟩,⟨⟨⟨Z35,Z1421,(R u120 Z2791 120),Z35⟩,⟨(R u43 (R u12 Z521 12) 43),Z1584,(R u57 Z2955 57),(R u43 (R u12 Z521 12) 43)⟩,⟨Z968,(R u37 Z1960 37),Z3351,Z968⟩,⟨(R u85 Z1168 85),(R u43 Z2394 43),Z3911,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1501,(R u120 Z2842 120),(R u1 Z103 1)⟩,⟨Z690,Z1654,(R Z3129 u53 53),Z690⟩,⟨(R (R Z1013 u28 28) u148 148),(R u120 (R u100 Z2043 100) 120),Z3522,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),(R Z2563 u178 178),(R (R Z3973 u15 15) u79 79),(R u120 Z1223 120)⟩⟩,⟨⟨(R u100 Z174 100),Z1525,(R u57 Z2915 57),(R u100 Z174 100)⟩,⟨Z883,(R u100 Z1797 100),Z3206,Z883⟩,⟨Z1039,(R u43 Z2188 43),Z3649,Z1039⟩,⟨(R u121 Z1277 121),Z2613,Z4049,(R u121 Z1277 121)⟩⟩,⟨⟨Z459,Z1549,(R u121 Z2935 121),Z459⟩,⟨Z928,(R u101 Z1889 101),Z3262,Z928⟩,⟨(R u85 Z1104 85),(R u48 Z2344 48),Z3810,(R u85 Z1104 85)⟩,⟨Z1339,(R u100 Z2676 100),Z1339,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1443 u76 76) u124 124),(R Z2804 u117 117),(R u1 Z43 1)⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1597,(R u121 (R u106 Z2980 106) 121),(R (R (R Z560 u76 76) u79 79) u107 107)⟩,⟨Z972,(R u37 Z1972 37),Z3417,Z972⟩,⟨Z1188,(R (R (R Z2433 u79 79) u107 107) u112 112),Z3943,Z1188⟩⟩,⟨⟨(R u65 Z117 65),Z1510,(R u120 Z2889 120),(R u65 Z117 65)⟩,⟨Z777,Z1658,(R u121 Z3143 121),Z777⟩,⟨Z1018,(R u57 (R u43 Z2076 43) 57),Z3547,Z1018⟩,⟨(R u120 Z1228 120),Z2586,Z4017,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z296 u69 69),Z1533,(R u57 Z2923 57),(R Z296 u69 69)⟩,⟨Z898,(R u108 (R u100 Z1846 100) 108),Z3210,Z898⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),Z3665,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R Z1309 u28 28) u154 154),Z2639,Z4063,(R (R Z1309 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z471 12),Z1554,(R u121 Z2939 121),(R u12 Z471 12)⟩,⟨(R Z934 u81 81),Z1905,(R u120 Z3299 120),(R Z934 u81 81)⟩,⟨(R u85 Z1109 85),(R u106 Z2362 106),Z3820,(R u85 Z1109 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R u100 Z2683 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1449 21),Z2825,(R u65 Z64 65)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1608,(R u121 Z3038 121),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨(R Z986 u81 81),(R u101 Z1996 101),Z3498,(R Z986 u81 81)⟩,⟨Z1199,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3953,Z1199⟩⟩,⟨⟨(R u65 Z130 65),Z1514,(R u120 Z2900 120),(R u65 Z130 65)⟩,⟨(R u48 Z793 48),(R u106 (R u100 Z1752 100) 106),Z3178,(R u48 Z793 48)⟩,⟨Z1023,(R u108 (R u106 Z2144 106) 108),Z3602,Z1023⟩,⟨(R u57 Z1245 57),Z2591,Z4027,(R u57 Z1245 57)⟩⟩,⟨⟨Z402,Z1539,(R u57 Z2927 57),Z402⟩,⟨(R Z906 u17 17),(R u108 (R u100 Z1858 100) 108),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z906 u17 17)⟩,⟨Z1076,(R Z2299 u173 173),Z3689,Z1076⟩,⟨(R (R Z1314 u28 28) u154 154),Z2644,Z4077,(R (R Z1314 u28 28) u154 154)⟩⟩,⟨⟨(R u106 Z495 106),Z1562,(R u121 Z2943 121),(R u106 Z495 106)⟩,⟨Z945,(R u37 Z1910 37),Z3318,Z945⟩,⟨(R u21 Z1131 21),Z2375,Z3825,(R u21 Z1131 21)⟩,⟨Z1381,(R u120 (R u100 Z2692 100) 120),Z1381,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1391,(R (R Z2776 u53 53) u56 56),(R u65 Z19 65)⟩,⟨(R u12 Z515 12),(R Z1579 u15 15),(R u60 (R u57 Z2950 57) 60),(R u12 Z515 12)⟩,⟨(R Z959 u17 17),(R u101 Z1939 101),Z3325,(R Z959 u17 17)⟩,⟨(R u85 Z1156 85),(R u48 (R u43 Z2387 43) 48),Z3896,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1488 85),(R u120 Z2839 120),(R u1 Z91 1)⟩,⟨(R (R Z666 u69 69) u79 79),Z1640,(R u57 Z3112 57),(R (R Z666 u69 69) u79 79)⟩,⟨Z995,(R u48 Z2020 48),Z3517,Z995⟩,⟨(R u120 Z1217 120),(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3964 u15 15) u79 79),(R u120 Z1217 120)⟩⟩,⟨⟨(R u12 Z155 12),Z1519,(R u120 Z2909 120),(R u12 Z155 12)⟩,⟨Z817,(R u43 Z1782 43),(R (R Z3184 u64 64) u190 190),Z817⟩,⟨Z1036,(R u106 Z2168 106),Z3613,Z1036⟩,⟨(R u121 Z1268 121),Z2604,Z4042,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1545,(R u121 Z2932 121),(R u65 Z434 65)⟩,⟨Z924,(R u37 Z1875 37),Z3259,Z924⟩,⟨(R u21 Z1083 21),(R u48 Z2332 48),Z3746,(R u21 Z1083 21)⟩,⟨Z1336,(R u60 Z2656 60),Z4152,Z1336⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1422,(R u120 Z2792 120),(R u1 Z37 1)⟩,⟨(R u43 (R u12 Z522 12) 43),Z1586,(R u121 Z2977 121),(R u43 (R u12 Z522 12) 43)⟩,⟨Z969,(R u37 Z1961 37),Z3352,Z969⟩,⟨Z1180,(R u43 Z2399 43),Z3916,Z1180⟩⟩,⟨⟨(R u1 Z104 1),Z1503,Z2850,(R u1 Z104 1)⟩,⟨Z718,Z1655,(R u121 Z3132 121),Z718⟩,⟨(R (R Z1015 u28 28) u148 148),(R u120 (R u100 Z2049 100) 120),Z3524,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),(R Z2565 u178 178),(R (R Z3974 u15 15) u79 79),(R u120 Z1224 120)⟩⟩,⟨⟨(R u100 Z177 100),Z1527,(R u57 Z2916 57),(R u100 Z177 100)⟩,⟨Z894,(R u100 Z1798 100),Z3207,Z894⟩,⟨Z1040,(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),Z3651,Z1040⟩,⟨Z1288,(R (R Z2615 u59 59) u179 179),Z4050,Z1288⟩⟩,⟨⟨(R u12 Z460 12),Z1550,(R u121 Z2936 121),(R u12 Z460 12)⟩,⟨Z929,(R u101 Z1891 101),Z3263,Z929⟩,⟨(R u85 Z1106 85),(R u48 Z2345 48),Z3813,(R u85 Z1106 85)⟩,⟨Z1340,Z2677,Z1340,Z1340⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1445 u76 76) u124 124),Z2806,(R u1 Z44 1)⟩,⟨(R u12 Z566 12),(R Z1603 u79 79),(R u121 Z2981 121),(R u12 Z566 12)⟩,⟨Z980,(R u101 Z1986 101),Z3443,Z980⟩,⟨Z1193,(R u48 Z2439 48),Z3944,Z1193⟩⟩,⟨⟨(R u65 Z127 65),Z1511,(R u120 Z2894 120),(R u65 Z127 65)⟩,⟨(R u12 Z789 12),Z1712,(R u121 Z3144 121),(R u12 Z789 12)⟩,⟨Z1020,(R u57 (R u43 Z2080 43) 57),Z3557,Z1020⟩,⟨Z1235,Z2588,Z4018,Z1235⟩⟩,⟨⟨(R Z298 u69 69),Z1536,(R u57 Z2924 57),(R Z298 u69 69)⟩,⟨Z899,(R u108 (R u100 Z1849 100) 108),Z3211,Z899⟩,⟨(R u85 Z1060 85),(R u37 Z2278 37),Z3666,(R u85 Z1060 85)⟩,⟨(R (R Z1310 u28 28) u154 154),Z2641,Z4064,(R (R Z1310 u28 28) u154 154)⟩⟩,⟨⟨(R u12 Z473 12),Z1557,(R u121 Z2940 121),(R u12 Z473 12)⟩,⟨Z936,(R u37 Z1906 37),(R u120 Z3305 120),Z936⟩,⟨(R u85 Z1111 85),(R u106 Z2372 106),Z3821,(R u85 Z1111 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u120 (R u100 Z2685 100) 120),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1458 21),(R (R Z2829 u53 53) u56 56),(R u65 Z67 65)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z3040 121),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,⟨(R Z988 u81 81),(R u101 Z1998 101),Z3500,(R Z988 u81 81)⟩,⟨(R Z1205 u56 56),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3954,(R Z1205 u56 56)⟩⟩,⟨⟨Z141,Z1515,(R u120 Z2901 120),Z141⟩,⟨(R u12 Z794 12),(R u100 Z1754 100),(R (R Z3179 u64 64) u190 190),(R u12 Z794 12)⟩,⟨Z1026,(R u108 (R u106 Z2147 106) 108),Z3608,Z1026⟩,⟨(R u57 Z1248 57),Z2592,Z4032,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1541,(R u57 Z2928 57),(R u1 Z408 1)⟩,⟨Z920,(R u108 (R u100 Z1859 100) 108),(R (R (R Z3234 u59 59) u64 64) u191 191),Z920⟩,⟨(R u21 Z1077 21),(R u101 Z2304 101),Z3690,(R u21 Z1077 21)⟩,⟨Z1326,Z2645,Z4078,Z1326⟩⟩,⟨⟨(R u106 Z503 106),Z1566,(R u121 Z2944 121),(R u106 Z503 106)⟩,⟨Z946,(R u37 Z1911 37),Z3319,Z946⟩,⟨(R u21 Z1133 21),(R Z2379 u112 112),Z3854,(R u21 Z1133 21)⟩,⟨Z1384,Z2753,Z1384,Z1384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1392,(R (R Z2777 u53 53) u56 56),(R u65 Z21 65)⟩,⟨(R u43 (R u12 Z516 12) 43),Z1580,(R u57 Z2951 57),(R u43 (R u12 Z516 12) 43)⟩,⟨(R Z962 u17 17),Z1958,Z3327,(R Z962 u17 17)⟩,⟨(R u85 Z1157 85),(R u48 (R u43 Z2388 43) 48),(R (R Z3897 u15 15) u79 79),(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1496,(R u120 Z2840 120),(R u1 Z92 1)⟩,⟨(R (R Z670 u69 69) u79 79),Z1650,(R u57 Z3117 57),(R (R Z670 u69 69) u79 79)⟩,⟨Z1001,(R u48 Z2026 48),Z3519,Z1001⟩,⟨Z1219,Z2541,(R (R Z3965 u15 15) u79 79),Z1219⟩⟩,⟨⟨(R u12 Z158 12),Z1520,(R u120 Z2910 120),(R u12 Z158 12)⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R u43 Z1785 43),Z3204,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨Z1037,(R u43 Z2181 43),Z3641,Z1037⟩,⟨(R u121 Z1271 121),Z2606,Z4043,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z440 65),Z1546,(R u121 Z2933 121),(R u65 Z440 65)⟩,⟨Z925,(R u37 Z1879 37),Z3260,Z925⟩,⟨(R u21 Z1085 21),(R u48 Z2333 48),Z3749,(R u21 Z1085 21)⟩,⟨Z1337,(R u60 Z2662 60),Z4153,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1425,(R u120 Z2793 120),(R u1 Z38 1)⟩,⟨(R u43 Z528 43),Z1588,(R u121 (R u106 Z2978 106) 121),(R u43 Z528 43)⟩,⟨Z970,(R u37 Z1969 37),Z3353,Z970⟩,⟨Z1182,(R (R (R Z2430 u79 79) u107 107) u112 112),Z3917,Z1182⟩⟩,⟨⟨(R u65 Z115 65),Z1504,(R Z2858 u117 117),(R u65 Z115 65)⟩,⟨Z719,Z1656,(R u121 Z3137 121),Z719⟩,⟨Z1016,(R u120 (R u100 Z2056 100) 120),Z3525,Z1016⟩,⟨(R u120 Z1226 120),(R Z2567 u178 178),(R (R Z3979 u15 15) u79 79),(R u120 Z1226 120)⟩⟩,⟨⟨(R u100 Z183 100),Z1530,(R u57 Z2917 57),(R u100 Z183 100)⟩,⟨Z896,(R u100 Z1801 100),Z3208,Z896⟩,⟨Z1041,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),Z3661,Z1041⟩,⟨Z1296,(R (R Z2616 u59 59) u179 179),Z4057,Z1296⟩⟩,⟨⟨(R u12 Z462 12),Z1552,(R u121 Z2937 121),(R u12 Z462 12)⟩,⟨(R Z930 u81 81),(R u101 Z1895 101),(R u120 Z3292 120),(R Z930 u81 81)⟩,⟨(R u85 Z1107 85),(R Z2354 u42 42),Z3816,(R u85 Z1107 85)⟩,⟨Z1341,(R u120 (R u100 Z2679 100) 120),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1446 u76 76) u124 124),Z2823,(R u1 Z45 1)⟩,⟨(R u12 Z567 12),(R Z1605 u79 79),(R u121 (R u106 Z2982 106) 121),(R u12 Z567 12)⟩,⟨Z982,(R u101 Z1987 101),Z3489,Z982⟩,⟨Z1194,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3945,Z1194⟩⟩,⟨⟨(R u65 Z128 65),Z1512,(R u120 Z2896 120),(R u65 Z128 65)⟩,⟨(R u48 (R u12 Z790 12) 48),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u121 Z3150 121),(R u48 (R u12 Z790 12) 48)⟩,⟨Z1021,(R u121 (R u106 Z2096 106) 121),Z3560,Z1021⟩,⟨(R u57 Z1239 57),Z2589,Z4019,(R u57 Z1239 57)⟩⟩,⟨⟨Z333,Z1537,(R u57 Z2925 57),Z333⟩,⟨Z901,(R u108 (R u100 Z1853 100) 108),Z3231,Z901⟩,⟨(R u85 Z1062 85),(R u37 Z2281 37),Z3668,(R u85 Z1062 85)⟩,⟨(R (R Z1311 u28 28) u154 154),Z2642,Z4071,(R (R Z1311 u28 28) u154 154)⟩⟩,⟨⟨(R Z484 u42 42),Z1558,(R u121 Z2941 121),(R Z484 u42 42)⟩,⟨Z943,(R u37 Z1907 37),(R (R Z3313 u112 112) u124 124),Z943⟩,⟨Z1129,(R u106 Z2373 106),Z3823,Z1129⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u120 Z2686 120),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u85 Z1475 85),(R (R Z2830 u53 53) u56 56),(R u65 Z69 65)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z3105,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,⟨Z989,(R u101 Z1999 101),Z3501,Z989⟩,⟨Z1213,Z2488,Z3959,Z1213⟩⟩,⟨⟨(R u12 Z146 12),Z1516,(R u120 Z2906 120),(R u12 Z146 12)⟩,⟨(R u48 (R u12 Z795 12) 48),(R u106 Z1755 106),(R (R Z3180 u64 64) u190 190),(R u48 (R u12 Z795 12) 48)⟩,⟨Z1027,(R u106 Z2150 106),Z3610,Z1027⟩,⟨(R u57 Z1251 57),Z2593,Z4033,(R u57 Z1251 57)⟩⟩,⟨⟨(R u1 Z414 1),Z1542,(R (R (R u57 Z2929 57) u59 59) u185 185),(R u1 Z414 1)⟩,⟨Z921,(R u108 (R u100 Z1862 100) 108),(R (R (R Z3236 u59 59) u64 64) u191 191),Z921⟩,⟨(R u21 Z1078 21),(R u101 Z2310 101),Z3691,(R u21 Z1078 21)⟩,⟨Z1328,Z2647,Z4141,Z1328⟩⟩,⟨⟨(R u106 Z504 106),Z1571,(R u121 Z2945 121),(R u106 Z504 106)⟩,⟨Z954,(R u37 Z1913 37),Z3321,Z954⟩,⟨(R u21 Z1140 21),Z2382,Z3866,(R u21 Z1140 21)⟩,⟨Z1388,Z2770,Z1388,Z1388⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
