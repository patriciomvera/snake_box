import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (lf 57727112241161) (lf 98531217785703672605851654) (lf 139104127590605)) (node (node (lf 918828891648401540) (lf 16912711708) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452239) (lf 1695823) (lf 2056315)) (node (node (lf 1261025489527685140) (lf 125356405981236) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12819292327) (lf 761885) (lf 3211543)) (node (node (lf 2214797329) (lf 139653412798566) (lf 2214797329) (lf 2214797329)) (lf 7084401006900703232156) (lf 1908841) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3342715) (lf 2483101701) (lf 2483101701)) (lf 483363) (lf 12101532530700077006856) (lf 132507192058031)) (node (node (lf 7674566190327676371080) (lf 16912728094) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030849681) (lf 16040714383) (lf 1139548160517701820)) (node (node (lf 10404369013426501156891) (lf 131953610063926) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 16711590057) (lf 140202699514015) (lf 3195173)) (node (lf 417827) (lf 140200686117023) (lf 57731139051561) (lf 3260747))) (node (node (node (lf 4764803079) (lf 86871619387416) (lf 4764803079) (lf 4764803079)) (lf 7315234853) (lf 745549) (lf 132507192074417)) (node (node (lf 29139004497941) (lf 15435874339) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 186923151294484) (lf 1040505)) (node (node (lf 8117414157133615890572) (lf 15301640259) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 3959840795) (lf 59930162520133) (lf 3244331)) (node (lf 125905692598437) (lf 4362477601) (lf 128108608430249) (lf 3539287))) (node (node (node (lf 22541666164741) (lf 16912678936) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 7315529805) (lf 2056419)) (node (node (lf 2080579607) (lf 11274838056) (lf 2080579607) (lf 2080579607)) (lf 1387137825643986964) (lf 6241869851) (lf 3326211)) (node (node (lf 8191210140077751713934) (lf 131954818023496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 106115557187765) (lf 57731273482279) (lf 3408183)) (node (lf 56628540137479) (lf 4899512325) (lf 876643) (lf 3359079)))) (node (node (node (node (lf 1106053) (lf 3539315) (lf 1106053) (lf 1106053)) (lf 10920940888539839889416) (lf 127007486173319) (lf 8855504637150434525356)) (node (node (lf 113811198828687) (lf 92369580261406) (lf 113811198828687) (lf 113811198828687)) (lf 62125695688745) (lf 6375989319) (lf 13946306040904549089338)) (node (node (lf 10268893333) (lf 131953475846196) (lf 10268893333) (lf 10268893333)) (lf 12282405017) (lf 138553297944780) (lf 3490073)) (node (node (lf 88521357631633) (lf 16644923512) (lf 88521357631633) (lf 88521357631633)) (lf 35738356211743) (lf 57731273498665) (lf 3293509))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (lf 1417379) (lf 119310502125705) (lf 140203773452495)) (node (node (lf 7674638256168252833928) (lf 12080021539) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 7583965257) (lf 8523604031)) (node (node (lf 102815008792731) (lf 12885450816) (lf 102815008792731) (lf 102815008792731)) (lf 16711688345) (lf 778333) (lf 3162407)) (node (lf 1466531) (lf 105015642808479) (lf 66527500509225) (lf 3211601))) (node (node (node (lf 11208302727) (lf 98966247473176) (lf 11208302727) (lf 11208302727)) (lf 11879686285) (lf 876635) (lf 1085498367919587504)) (node (node (lf 1946329093) (lf 1925283) (lf 1946329093) (lf 1946329093)) (lf 12282405043) (lf 6375923735) (lf 1040449)) (node (node (lf 86441664369572614550798350) (lf 16107044931) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 12685107355) (lf 13134568226422340206628) (lf 3522863)) (node (lf 125906229436549) (lf 869299194305052832) (lf 136904835899593) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 10940022812) (lf 40134926082057) (lf 40134926082057)) (lf 4228243471) (lf 5167947789) (lf 1859763)) (node (node (lf 3691175955) (lf 126455112319016) (lf 3691175955) (lf 3691175955)) (lf 846776247694688404) (lf 14967087323) (lf 3514795)) (node (node (lf 2214846493) (lf 126459138850916) (lf 2214846493) (lf 2214846493)) (lf 139100906021045) (lf 13208364209916567371814) (lf 3359035)) (node (lf 127005338443943) (lf 97926681079912863791333380) (lf 1925347) (lf 3539303)))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (lf 11879653541) (lf 44535120453701) (lf 69826572574823)) (node (node (lf 44531361882121) (lf 13087522846) (lf 44531361882121) (lf 44531361882121)) (lf 62126769446957) (lf 14027448519) (lf 17114816731)) (node (node (lf 14563877013) (lf 105565330604086) (lf 14563877013) (lf 14563877013)) (lf 16711688375) (lf 778319) (lf 3277083)) (node (node (lf 106113677893785) (lf 17047576702) (lf 106113677893785) (lf 106113677893785)) (lf 69823216672799) (lf 66527500755017) (lf 3342663))) (node (node (node (lf 11074117765) (lf 100065222246416) (lf 11074117765) (lf 11074117765)) (lf 1925295) (lf 119311039013001) (lf 8855513644349823500462)) (node (node (lf 10109040946669330530323) (lf 12885426211) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 132503030800529) (lf 114912858284177) (lf 140203773386943)) (node (node (lf 85837127663781805736280076) (lf 126456722931776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116992775226982552) (lf 761889) (lf 3326247)) (node (lf 55528357437477) (lf 7084410014100092207262) (lf 136904835916005) (lf 3424597))) (node (node (node (lf 11208417415) (lf 13087473688) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 1925325) (lf 1007715)) (node (node (lf 86321931657363) (lf 16644333688) (lf 86321931657363) (lf 86321931657363)) (lf 12282388627) (lf 22951804950) (lf 925761)) (node (node (lf 122606218076311) (lf 2064451) (lf 122606218076311) (lf 122606218076311)) (lf 9224227824150620029082) (lf 130307766132933) (lf 3277107)) (node (lf 8412526040113556504708) (lf 1614019) (lf 136905372803241) (lf 3195235))) (node (node (node (lf 110511187370117) (lf 105563585773596) (lf 110511187370117) (lf 110511187370117)) (lf 11879702695) (lf 15906513101) (lf 16712130743)) (node (node (lf 87421443301523) (lf 136350717116456) (lf 87421443301523) (lf 87421443301523)) (lf 34638307581975) (lf 14967070875) (lf 3326217)) (node (node (lf 2214846481) (lf 136354743648356) (lf 2214846481) (lf 2214846481)) (lf 139101174472885) (lf 127008828350631) (lf 3309885)) (node (lf 127005875298439) (lf 918844288368394372) (lf 13429734148749316948012) (lf 3244397)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 57729259970569) (lf 110621361578709332567638062)) (node (node (lf 82209907429036952849072140) (lf 10604077086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783081) (lf 16040714439) (lf 139104127525053)) (node (node (lf 1269787) (lf 125356540198966) (lf 1269787) (lf 1269787)) (lf 12953493673) (lf 6376087583) (lf 3522847)) (node (node (lf 864779649611399312) (lf 16913465464) (lf 864779649611399312) (lf 864779649611399312)) (lf 106115691372703) (lf 62129454227529) (lf 3490121))) (node (node (node (lf 7231862348606289805445) (lf 136349106503696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288703013) (lf 8560262138234951729288) (lf 111225344864161882050265136)) (node (node (lf 1220629) (lf 13422362659) (lf 1220629) (lf 1220629)) (lf 8855234388183685070992) (lf 14698569875) (lf 1148555359906676926)) (node (node (lf 6936696433977169445004) (lf 136352327729216) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 106993846205060452603936802) (lf 3506473)) (node (lf 55528894341157) (lf 35738356260897) (lf 132506789404873) (lf 3359063))) (node (node (node (lf 1122313) (lf 10201423896) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 1053962173398220994) (lf 2056439)) (node (node (lf 17044108140563) (lf 17046986878) (lf 17044108140563) (lf 17044108140563)) (lf 33538661834789) (lf 16644776088) (lf 3227907)) (node (node (lf 8191075032088930599054) (lf 125357748158536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 35738221977629) (lf 1044961022799544484) (lf 3473717)) (node (lf 30239321546759) (lf 1613893) (lf 9150666052578913616040) (lf 3391845))) (node (node (node (lf 42333143965709) (lf 126454307012636) (lf 42333143965709) (lf 42333143965709)) (lf 11745419407) (lf 15906611405) (lf 2039929)) (node (node (lf 100615985488007) (lf 105565196386356) (lf 100615985488007) (lf 100615985488007)) (lf 1396149973036613654) (lf 1810525) (lf 3522833)) (node (node (lf 2214830105) (lf 15772467302) (lf 2214830105) (lf 2214830105)) (lf 103915996946589) (lf 8781695141208057757862) (lf 3326271)) (node (lf 26940786663461) (lf 6912811079) (lf 132507057823917) (lf 3244399))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 57727112224777) (lf 127007486189767) (lf 139104127590573)) (node (node (lf 918828892453707908) (lf 139648446742556) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 5436465223) (lf 8523833435)) (node (node (lf 1261021641035644936) (lf 126455917625396) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 9076653868811560468630) (lf 6241755165) (lf 3375385)) (node (node (lf 4362346521) (lf 16107044971) (lf 4362346521) (lf 4362346521)) (lf 1564735) (lf 62129454243941) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 114912455614661) (lf 140203907735759)) (node (node (lf 7674638247921714299016) (lf 139648580960286) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 1712209) (lf 139104060407996)) (node (node (lf 10404369013426366930962) (lf 136351656640566) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 16711590041) (lf 139652943790286) (lf 3227941)) (node (lf 811043) (lf 105015911309471) (lf 66528037642313) (lf 3293515))) (node (node (node (lf 2617434119) (lf 10200834072) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 876621) (lf 132507191877809)) (node (node (lf 1946361877) (lf 15436374118) (lf 1946361877) (lf 1946361877)) (lf 3959873587) (lf 22817767444) (lf 8523817025)) (node (node (lf 1302559) (lf 15302418532) (lf 1302559) (lf 1302559)) (lf 8254873627) (lf 55531981545509) (lf 3260715)) (node (lf 125906229469349) (lf 11806208975238779502624) (lf 136905372803301) (lf 3359067))) (node (node (node (lf 40134925950981) (lf 139648178307096) (lf 40134925950981) (lf 40134925950981)) (lf 4228243495) (lf 5436448781) (lf 2056403)) (node (node (lf 30238247673863) (lf 13087604776) (lf 30238247673863) (lf 30238247673863)) (lf 11363464594523139899412) (lf 6376087579) (lf 3350935)) (node (node (lf 1318945) (lf 136352864600136) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 57731273252903) (lf 3473719)) (node (lf 88858040197222780681601030) (lf 6778626117) (lf 1007723) (lf 3408231)))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (lf 10920940892388331929608) (lf 927851487757353094) (lf 9298240007368015970476)) (node (node (lf 927837190414786694) (lf 98966650126366) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 7449731143) (lf 17114833147)) (node (node (lf 10268893321) (lf 136351522422836) (lf 10268893321) (lf 10268893321)) (lf 16711606453) (lf 121510666272924) (lf 3522841)) (node (node (lf 106113677910173) (lf 2064491) (lf 106113677910173) (lf 106113677910173)) (lf 69823350956087) (lf 66528037642343) (lf 3342661))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 119311039013061) (lf 140203773452463)) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (lf 132503030833297) (lf 5436416017) (lf 69827243532351)) (node (node (lf 120407194837147) (lf 13087801408) (lf 120407194837147) (lf 120407194837147)) (lf 16711491737) (lf 6376103969) (lf 3211559)) (node (lf 1859747) (lf 140200551833775) (lf 108807751488355205487820872) (lf 3342673))) (node (node (node (lf 13355786375) (lf 100065759117336) (lf 13355786375) (lf 13355786375)) (lf 15906250925) (lf 12175328519692063703106) (lf 1085498367919390896)) (node (node (lf 3557007381) (lf 16107044899) (lf 3557007381) (lf 3557007381)) (lf 12550840499) (lf 22952001606) (lf 991345)) (node (node (lf 86441664369572614550765582) (lf 16107724912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 12819325107) (lf 13134550210374361710628) (lf 3178801)) (node (lf 6641602578041397330052) (lf 565315) (lf 136904835899561) (lf 3408225))) (node (node (node (lf 79791760533807327459983364) (lf 92369446043676) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7449600047) (lf 7315628109) (lf 1126035161941164210)) (node (node (lf 3691241495) (lf 11275165736) (lf 3691241495) (lf 3691241495)) (lf 1499191) (lf 14832853203) (lf 3547567)) (node (node (lf 18144022437905) (lf 15301697636) (lf 18144022437905) (lf 18144022437905)) (lf 139100906021021) (lf 13208337187768711561254) (lf 3178813)) (node (lf 127005875314855) (lf 125907840344261) (lf 2056427) (lf 3211625)))) (node (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (lf 11342749833) (lf 40136939708425) (lf 62129856897103)) (node (node (lf 26940249612297) (lf 109961766567966) (lf 26940249612297) (lf 26940249612297)) (lf 35737416572945) (lf 14966989007) (lf 17114816699)) (node (node (lf 14563942553) (lf 12214362166) (lf 14563942553) (lf 14563942553)) (lf 12282306713) (lf 1040479) (lf 3326235)) (node (node (lf 106113677893777) (lf 136355548954736) (lf 106113677893777) (lf 106113677893777)) (lf 96114251527134608856825886) (lf 66527500754985) (lf 3375433))) (node (node (node (lf 13221601413) (lf 105562780467216) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 8560262142083443769540) (lf 9372026984762365821102)) (node (node (lf 12013756563) (lf 12886237248) (lf 12013756563) (lf 12013756563)) (lf 132504104607889) (lf 132505178579145) (lf 1148555360443678942)) (node (node (lf 85837127663781805736230924) (lf 12885778496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116998272919339160) (lf 1585318752055590944) (lf 3375401)) (node (lf 29139809902597) (lf 9371810785588751548590) (lf 128108608659657) (lf 3473749))) (node (node (node (lf 13355901063) (lf 109961363914776) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 1794255) (lf 1007667)) (node (node (lf 86321931657349) (lf 2064419) (lf 86321931657349) (lf 86321931657349)) (lf 12550824083) (lf 136903761928345) (lf 3162371)) (node (node (lf 105014032031887) (lf 2064579) (lf 105014032031887) (lf 105014032031887)) (lf 1548349) (lf 130307766132901) (lf 3309875)) (node (lf 1368103) (lf 1630403) (lf 132506789159081) (lf 3309923))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 12819243183) (lf 14832738501) (lf 17114783975)) (node (node (lf 87421443301511) (lf 16912810024) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036711974) (lf 14698569883) (lf 3244301)) (node (node (lf 4362346527) (lf 16913301604) (lf 4362346527) (lf 4362346527)) (lf 106115557073053) (lf 131407143297191) (lf 3326269)) (node (lf 6715398561535624495238) (lf 1026932878448541828) (lf 13429720636300764741676) (lf 3309933)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 385069) (lf 12101532530700077023300) (lf 110621361574202983892762670)) (node (node (lf 97317584773261) (lf 15771877406) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849705) (lf 13893165199) (lf 139105000063196)) (node (node (lf 32437673631771) (lf 126456051843126) (lf 32437673631771) (lf 32437673631771)) (lf 12953493657) (lf 8523604047) (lf 3211553)) (node (node (lf 1335331) (lf 139654620758136) (lf 1335331) (lf 1335331)) (lf 140200686117047) (lf 62129454227497) (lf 3162443))) (node (node (node (lf 1105927) (lf 16912613392) (lf 1105927) (lf 1105927)) (lf 4094042157) (lf 8560262142083443769480) (lf 132507192107241)) (node (node (lf 1677893651) (lf 13423108168) (lf 1677893651) (lf 1677893651)) (lf 1466419) (lf 119860928987282) (lf 1148553160883421374)) (node (node (lf 8117288054694580748428) (lf 16913006656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 8254890043) (lf 15504023779) (lf 3522857)) (node (lf 55528894275589) (lf 4362592317) (lf 132506789404841) (lf 3408215))) (node (node (node (lf 22541129293831) (lf 15771828248) (lf 22541129293831) (lf 22541129293831)) (lf 3288719399) (lf 1679437) (lf 2023651)) (node (node (lf 30238247673875) (lf 98967321215016) (lf 30238247673875) (lf 30238247673875)) (lf 29140480991253) (lf 1794139) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 126457259802696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33538661785629) (lf 1062975421309026468) (lf 3506485)) (node (lf 56628540153895) (lf 5167980613) (lf 1925227) (lf 3457381))) (node (node (node (lf 9887797121270329483268) (lf 10469859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040452263) (lf 14832738445) (lf 25233924200)) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (lf 11437260579116744491030) (lf 761947) (lf 3490067)) (node (node (lf 2214830097) (lf 131956831289446) (lf 2214830097) (lf 2214830097)) (lf 139100905971885) (lf 9076843046387410583718) (lf 3350935)) (node (lf 22542605918217) (lf 4899528711) (lf 139104396091597) (lf 3285391))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (lf 10920940892388331929636) (lf 113812943986823) (lf 130307497500845)) (node (node (lf 9961593105864873598982) (lf 10603487262) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416622121) (lf 6376005711) (lf 8523833403)) (node (node (lf 1261025489527685128) (lf 12080472116) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12953510069) (lf 139103053766813) (lf 3408153)) (node (node (lf 87045020344130017658339344) (lf 16108052592) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244535) (lf 66527500755045) (lf 3227973))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (lf 10994736881380318609442) (lf 119310502125765) (lf 140203907735727)) (node (node (lf 7674638256168252850316) (lf 11274616867) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030833321) (lf 5436465225) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 16912924726) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12953395353) (lf 122610177917086) (lf 3309861)) (node (lf 1351843) (lf 140200551866551) (lf 66528037642281) (lf 3342667))) (node (node (node (lf 4764917767) (lf 10939990040) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 745551) (lf 132507057856689)) (node (node (lf 1677893637) (lf 1925155) (lf 1677893637) (lf 1677893637)) (lf 3691405331) (lf 22817570836) (lf 1040497)) (node (node (lf 52231030448159) (lf 15435874371) (lf 52231030448159) (lf 52231030448159)) (lf 94905178124558541550665754) (lf 57731139018789) (lf 3309867)) (node (lf 125905424130181) (lf 12953575613) (lf 132506789388489) (lf 3391835))) (node (node (node (lf 22541666230281) (lf 86871887822876) (lf 22541666230281) (lf 22541666230281)) (lf 3154436111) (lf 6241755205) (lf 2056371)) (node (node (lf 1677910023) (lf 109962437656616) (lf 1677910023) (lf 1677910023)) (lf 1387141674136010772) (lf 8255135771) (lf 3416479)) (node (node (lf 18144022470681) (lf 16913072200) (lf 18144022470681) (lf 18144022470681)) (lf 139101174472891) (lf 56631493189671) (lf 3506487)) (node (lf 88859811084653856798556166) (lf 5167947781) (lf 1941739) (lf 3457383)))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 1335429) (lf 1335429)) (lf 10920940892388331913224) (lf 1035941177349128326) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 100066161770526) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 5302181903) (lf 16980599003)) (node (node (lf 14563877015) (lf 16912908340) (lf 14563877015) (lf 14563877015)) (lf 12953510057) (lf 1826911) (lf 3162395)) (node (node (lf 106113677910169) (lf 2064619) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705591) (lf 62129454243913) (lf 3211591))) (node (node (node (lf 13221568645) (lf 9663963152) (lf 13221568645) (lf 13221568645)) (lf 1925293) (lf 114912455598217) (lf 131407143362735)) (node (node (lf 3422724115) (lf 12214255651) (lf 3422724115) (lf 3422724115)) (lf 106114751733905) (lf 101553901283135817486237712) (lf 69826438225983)) (node (node (lf 981886983818403986) (lf 109964048269376) (lf 981886983818403986) (lf 981886983818403986)) (lf 864791196094234776) (lf 6376005665) (lf 3227943)) (node (lf 1351717) (lf 140200551833759) (lf 108807751488355205487591464) (lf 3375445))) (node (node (node (lf 11208351879) (lf 105563317338136) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 1695949) (lf 1085498367650955440)) (node (node (lf 3556941829) (lf 16107462768) (lf 3556941829) (lf 3556941829)) (lf 12148170899) (lf 188022797156374) (lf 8121098305)) (node (node (lf 122606352326807) (lf 16643981379) (lf 122606352326807) (lf 122606352326807)) (lf 12819325083) (lf 13134568224772871192612) (lf 3211569)) (node (lf 8412526040113757855906) (lf 581699) (lf 128108474212521) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 98966515908636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449468943) (lf 14027432133) (lf 17114800375)) (node (node (lf 3691175943) (lf 15771959336) (lf 3691175943) (lf 3691175943)) (lf 34638307680279) (lf 14967070931) (lf 3383707)) (node (node (lf 35736342749209) (lf 15772450916) (lf 35736342749209) (lf 35736342749209)) (lf 106115557138605) (lf 13208364209916567142438) (lf 3244349)) (node (lf 127004935774343) (lf 112713432342661) (lf 1941613) (lf 3342697)))) (node (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (lf 11879653513) (lf 44535120453641) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 125354929586206) (lf 44533509398537) (lf 44533509398537)) (lf 62126769446953) (lf 16040730831) (lf 139105067180253)) (node (node (lf 14563877001) (lf 13087719478) (lf 14563877001) (lf 14563877001)) (lf 16711606441) (lf 778271) (lf 3440925)) (node (node (lf 106113677861009) (lf 16913399920) (lf 106113677861009) (lf 106113677861009)) (lf 106115691405471) (lf 57731273269289) (lf 3408201))) (node (node (node (lf 13221666949) (lf 125353990062096) (lf 13221666949) (lf 13221666949)) (lf 1053944579064430754) (lf 7969930299079227113608) (lf 1974385)) (node (node (lf 14161240211) (lf 1335363) (lf 14161240211) (lf 14161240211)) (lf 7084346957107568115856) (lf 114912724066449) (lf 1148555360443678910)) (node (node (lf 121508719730843) (lf 15772155968) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 1859683) (lf 3408169)) (node (lf 55528894308389) (lf 1581121) (lf 128108608659625) (lf 3490133))) (node (node (node (lf 13356032135) (lf 125354526933016) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 1925327) (lf 811059)) (node (node (lf 810733705035423890) (lf 2064547) (lf 810733705035423890) (lf 810733705035423890)) (lf 6863008549520194945170) (lf 16644776136) (lf 3187075)) (node (node (lf 122608365592731) (lf 17046683715) (lf 122608365592731) (lf 122608365592731)) (lf 35738222026805) (lf 1062977070778040516) (lf 3375413)) (node (lf 30239724216359) (lf 1728707) (lf 136904835670185) (lf 3342691))) (node (node (node (lf 110512261243017) (lf 109961632350236) (lf 110512261243017) (lf 110512261243017)) (lf 16040468655) (lf 15906480325) (lf 17114783927)) (node (node (lf 100615985504407) (lf 139649252048936) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036711958) (lf 16846119067) (lf 3326221)) (node (node (lf 18143888220177) (lf 139653278580836) (lf 18143888220177) (lf 18143888220177)) (lf 139101174472877) (lf 9076870068535266394310) (lf 3211583)) (node (lf 8486285992611741450374) (lf 1630279) (lf 139104396091621) (lf 3342701)))) (node (node (node (node (lf 872488965) (lf 3277179) (lf 872488965) (lf 872488965)) (lf 483373) (lf 12101532526851584983048) (lf 140203907735783)) (node (node (lf 114910844559501) (lf 131951999451166) (lf 114910844559501) (lf 114910844559501)) (lf 106114751783057) (lf 16040845519) (lf 139105000063164)) (node (node (lf 50029859676187) (lf 12214689846) (lf 50029859676187) (lf 50029859676187)) (lf 16711688373) (lf 8523603999) (lf 3244321)) (node (node (lf 303139) (lf 17047715966) (lf 303139) (lf 303139)) (lf 106115691307167) (lf 66527500738633) (lf 3195211))) (node (node (node (lf 1543577607) (lf 139647641436176) (lf 1543577607) (lf 1543577607)) (lf 7315267629) (lf 8560262142083443753096) (lf 132507192107217)) (node (node (lf 1946329107) (lf 15301640227) (lf 1946329107) (lf 1946329107)) (lf 3691421747) (lf 6241689621) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939732) (lf 139650862661696) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341787) (lf 8634112179769926238370) (lf 3162411)) (node (lf 88255274378863047984037892) (lf 4362592305) (lf 136904835915977) (lf 3473751))) (node (node (node (lf 22541666164743) (lf 131951596797976) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 5436448837) (lf 2023635)) (node (node (lf 1677910035) (lf 100066832859176) (lf 1677910035) (lf 1677910035)) (lf 1387141674136125476) (lf 6376104027) (lf 3260675)) (node (node (lf 8191210140627843104910) (lf 13422649416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 11658630518499585654812) (lf 1062977070777794724) (lf 3522869)) (node (lf 56627600613383) (lf 55530505183301) (lf 893035) (lf 3506533))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 12819226767) (lf 15906480269) (lf 16712130777)) (node (node (lf 18143619768341) (lf 13087703092) (lf 18143619768341) (lf 18143619768341)) (lf 12819292339) (lf 6241869853) (lf 3522835)) (node (node (lf 4362346525) (lf 136354877866086) (lf 4362346525) (lf 4362346525)) (lf 139100905971869) (lf 9076870068535266164902) (lf 3375425)) (node (lf 57727112241189) (lf 6912860231) (lf 139104396091565) (lf 3342703))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506547) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 89464347790445215167578120) (lf 127007083520135) (lf 139104127393965)) (node (node (lf 113810124972175) (lf 10940039198) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 5436465167) (lf 8255135803)) (node (node (lf 1261025489527668744) (lf 15772057652) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12282405033) (lf 139103053652125) (lf 3473689)) (node (node (lf 88521357631641) (lf 16643981419) (lf 88521357631641) (lf 88521357631641)) (lf 35738356211759) (lf 57731273498697) (lf 3260741))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (lf 1433773) (lf 119311039013063) (lf 132507191861423)) (node (node (lf 7674638256168252850312) (lf 11275624488) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 5436448841) (lf 8523833439)) (node (node (lf 87421711769747) (lf 139650191573046) (lf 87421711769747) (lf 87421711769747)) (lf 16711688361) (lf 6376104017) (lf 3326245)) (node (lf 1368227) (lf 140200551866527) (lf 62129453998121) (lf 3178833))) (node (node (node (lf 4765048839) (lf 92369177608216) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 876623) (lf 1085498367919587536)) (node (node (lf 3556974613) (lf 1335403) (lf 3556974613) (lf 3556974613)) (lf 92484965266054652776169490) (lf 186923151294484) (lf 8523751489)) (node (node (lf 86441664369572614550798358) (lf 1925187) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12819341499) (lf 13134568226422340206660) (lf 3326251)) (node (lf 125906229502117) (lf 12953575601) (lf 132506789388457) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 10469269532) (lf 40134926016521) (lf 40134926016521)) (lf 7449468967) (lf 7315497029) (lf 1859795)) (node (node (lf 3691192343) (lf 125355600674856) (lf 3691192343) (lf 3691192343)) (lf 12685058213) (lf 12765696389844770185242) (lf 3482023)) (node (node (lf 18144022470673) (lf 139651399532616) (lf 18144022470673) (lf 18144022470673)) (lf 103916399665309) (lf 13208364209916567371846) (lf 3522871)) (node (lf 88859811120685952352403462) (lf 6778560517) (lf 1958123) (lf 3506535)))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 1597573) (lf 1597573)) (lf 11879653543) (lf 1646665) (lf 1957999)) (node (node (lf 44531361898505) (lf 105563719991326) (lf 44531361898505) (lf 44531361898505)) (lf 62125695672361) (lf 7449862223) (lf 16980598971)) (node (node (lf 10268876937) (lf 139650057355316) (lf 10268876937) (lf 10268876937)) (lf 12953510041) (lf 778331) (lf 3244315)) (node (node (lf 106113677910161) (lf 17046683755) (lf 106113677910161) (lf 106113677910161)) (lf 69823216672815) (lf 62129454243881) (lf 3227975))) (node (node (node (lf 10000375941) (lf 98965710602256) (lf 10000375941) (lf 10000375941)) (lf 1532079) (lf 119310502109321) (lf 140203773255855)) (node (node (lf 1812127763) (lf 12215148598) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 132505178595529) (lf 14093884496544365527102)) (node (node (lf 1286173) (lf 125357211287616) (lf 1286173) (lf 1286173)) (lf 1116998272919437480) (lf 778273) (lf 3309863)) (node (lf 29140078370853) (lf 140200551768223) (lf 132506789404901) (lf 3391829))) (node (node (node (lf 13355835527) (lf 10201096216) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 1794253) (lf 1085497268139327664)) (node (node (lf 83417800140907063963435012) (lf 16643981347) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550856883) (lf 22952001558) (lf 991297)) (node (node (lf 122608365609119) (lf 16644595832) (lf 122608365609119) (lf 122608365609119)) (lf 12550824091) (lf 13134568226422339960868) (lf 3244337)) (node (lf 8412490009117514285188) (lf 811075) (lf 136905372803273) (lf 3514795))) (node (node (node (lf 110511187370119) (lf 100066027552796) (lf 110511187370119) (lf 110511187370119)) (lf 91277957943850287122137102) (lf 14832771277) (lf 16712130791)) (node (node (lf 84022336846697872777953286) (lf 131952670539816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 30239992635415) (lf 16846151899) (lf 3178761)) (node (node (lf 2214846489) (lf 131956697071716) (lf 2214846489) (lf 2214846489)) (lf 106115557138589) (lf 128108608413863) (lf 3277117)) (node (lf 127005875364007) (lf 125907571875973) (lf 62129722662957) (lf 3178861)))) (node (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 57729259986953) (lf 110620845065368920025317422)) (node (node (lf 82209907429028706310520840) (lf 126454441230366) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 91882494649641645491191824) (lf 14966972615) (lf 139105067049149)) (node (node (lf 7969714099905612644488) (lf 109963377180726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711606425) (lf 8523604059) (lf 3522845)) (node (node (lf 864779649745617040) (lf 139654083887216) (lf 864779649745617040) (lf 864779649745617040)) (lf 140200686117051) (lf 66528037642341) (lf 3457353))) (node (node (node (lf 13221798021) (lf 15771762704) (lf 13221798021) (lf 13221798021)) (lf 1417261) (lf 8560226109437932765320) (lf 62129856946225)) (node (node (lf 7748434236364146507923) (lf 1597603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8855301943827497320616) (lf 132505178546321) (lf 1148555360443547838)) (node (node (lf 121506572181645) (lf 131954281152576) (lf 121506572181645) (lf 121506572181645)) (lf 4228358203) (lf 6913040483) (lf 3457321)) (node (lf 55528088969221) (lf 35738356260913) (lf 136905372803303) (lf 3539285))) (node (node (node (lf 7305658333200028598407) (lf 126454038577176) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 1925339) (lf 203417839222834)) (node (node (lf 1237015) (lf 17046683683) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 14564262040) (lf 3195139)) (node (node (lf 7010483411371519295630) (lf 17047249022) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 35738221977645) (lf 1062977070778040484) (lf 3391797)) (node (lf 56628003282983) (lf 1859779) (lf 8855486620552901755048) (lf 3375461))) (node (node (node (lf 24740957921293) (lf 125354795368476) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 13758931085) (lf 16577781943)) (node (node (lf 100615985488019) (lf 100067638165556) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3211535)) (node (node (lf 35736342732825) (lf 15435915366) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472861) (lf 9076870068535266394278) (lf 3277119)) (node (lf 1384489) (lf 5302198343) (lf 132507057823949) (lf 3211631)))) (node (node (node (node (lf 1409359877) (lf 3309947) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 12101532530700077023240) (lf 132507192058063)) (node (node (lf 6493974569610265067656) (lf 136350046027806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132504104607919) (lf 14966972559) (lf 139104999932092)) (node (node (lf 10404368998033204142098) (lf 15772074038) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12148088985) (lf 140202699612319) (lf 3178789)) (node (lf 319523) (lf 140200686117039) (lf 66527500738601) (lf 3244363))) (node (node (node (lf 2617319431) (lf 85772107743256) (lf 2617319431) (lf 2617319431)) (lf 4094009381) (lf 647245) (lf 132507192107185)) (node (node (lf 3556941843) (lf 15302156388) (lf 3556941843) (lf 3556941843)) (lf 3959857203) (lf 22817767492) (lf 8523817073)) (node (node (lf 8117414157133615939724) (lf 13422362691) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 8254906427) (lf 1876069) (lf 3195179)) (node (lf 88255274414894044026257412) (lf 4362575921) (lf 136904835915945) (lf 3490135))) (node (node (node (lf 40134925950983) (lf 136349643374616) (lf 40134925950983) (lf 40134925950983)) (lf 3288719375) (lf 6241787981) (lf 2023603)) (node (node (lf 30238650343447) (lf 105564391079976) (lf 30238650343447) (lf 30238650343447)) (lf 1387141674136125460) (lf 8255152219) (lf 3293443)) (node (node (lf 8191210140627843072142) (lf 15772221512) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11658630518499183001628) (lf 1892455) (lf 3359031)) (node (lf 56628540203047) (lf 6778593349) (lf 909419) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 136349911810076) (lf 112711552966797) (lf 112711552966797)) (lf 16040583343) (lf 8707854109071898083468) (lf 136905708339416)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (lf 12282388647) (lf 761933) (lf 3178773)) (node (node (lf 35736342700049) (lf 16913317990) (lf 35736342700049) (lf 35736342700049)) (lf 139100905906333) (lf 9076870067985174806694) (lf 3522881)) (node (lf 26940786663433) (lf 6912794631) (lf 132507057627309) (lf 3457393))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132a344c5e30d11 0x1444265499f87f2 0x162c49049a187fa 0x93c09c49a39236) (w 0xe7c11a49a5849a 0x208c3ec4397872e 0x269e28a84cc8fb3 0x26a615e80c705bd)) (q (w 0x1e4c4d5c8270f71 0x15ac32a82f6935b 0x1b9c37487e50eca 0x76c26687bd0f7e) (w 0x1d7a373c3f90b2a 0x26c638189af904e 0x31c15e810105ea 0x17403080069367))) (q (q (w 0xe3c0ea82f2936b 0x1c7c3a081bd044a 0x1b4c36c86d50db6 0x39c08049b7800e) (w 0x26ee4d587029373 0xaf417a49bd899e 0x1a2c34d49bf81d6 0x209641388249383)) (q (w 0x4b24e1c0eb09a1 0x269a168c2d1059e 0xcac46f49a781c2 0x270448749c59272) (w 0x17d448049c7921a 0x237a4e4c909121a 0x8d24e5c31f0636 0x159a1cac395073a)))) (q (q (q (w 0x1a2c34f439d8a6e 0x1ee441387ac939b 0x274626584c1139f 0x23c24e9c3291389) (w 0x27164e289d3064a 0x27324eac3a102ad 0x273c26249d786e2 0x195a4edc4cb13b3)) (q (w 0x23c2401c6ed1006 0x1ef24eec31f0646 0x27863f289df9002 0x1ad24f1c9af0ea9) (w 0x19dc345839b0c3a 0x279e41187ae93cb 0x14cc26089e98f96 0x21542e4885e93d7))) (q (q (w 0x173449749ed90a6 0x24424f7c8df125a 0x23724f8c8df0626 0x27c64f8830f064a) (w 0x212c423830d1099 0x1f3c3e649f193e2 0x13941a181248f9b 0x2134193885e824b)) (q (w 0x1ec2272c9c5108e 0x4cc26387151022 0x1c560c689d4898f 0x21323d8c9e90a65) (w 0x20464e588470632 0x277446d832b1215 0x2756345869c938b 0x3ba4f4c19110c9))))) (q (q (q (q (w 0x61c0ab40ef8e02 0x138c27085328e03 0xa8e151823489c3 0x138e47f84d31215) (w 0x27ce438832510d5 0xbca4fac18702b1 0xaf4170475f8ebe 0x27e62fa86a293ef)) (q (w 0x236a4fdc6650d39 0x27f64e588f9064a 0x112c3a287c70f45 0x189411a49ff844a) (w 0x280e31286489403 0x1a7a502c3710d3d 0x1b8c3a34a0786a6 0x19542a54747844a))) (q (q (w 0x282e1be869e9413 0x10ea506c68f0469 0x1d5a507c43908da 0x253c00d4a119046) (w 0xcac491494f91a2 0x17ec3514a138626 0x1f3c3ad4a158a0e 0x28661708a178f6a)) (q (w 0x287615e8a1b898a 0x287e3ed88010f65 0x282a510c54b098a 0xe9411a4a238d16) (w 0x2896336867e874b 0x217c27286c910c6 0x28a63e787b4944f 0x1f82515c5ed0d45)))) (q (q (q (w 0x28be3eb8a2d904e 0x1a7a518c5f50c8d 0x141422c4a3389f2 0x1d163a28224946b) (w 0x28de37687e10acd 0x28e62fe82a50c9d 0x28ee37687b9099d 0x224644388910035)) (q (w 0x28f6424830b1095 0x28f418b832311ed 0x28fe1c582f2947b 0x8143ab88230e69) (w 0x125c27885228eaf 0x2102520c15f02ae 0x1efc265417382e6 0x1a2c3594a438dd2))) (q (q (w 0x291e40586d8948b 0x182a524c0070e82 0x182e2aa855904a2 0x292e1b4837b0469) (w 0x112c0038a470f3d 0x293615e82dc948f 0x132a527c80b0f3d 0x208c3ca4a518a26)) (q (w 0x18042aa4a538f5e 0x295e300855694ab 0x8d252cc2bd05e5 0x28d252dc36b06fe) (w 0x6d42a54a358a0e 0x5641a683b294bb 0x1b8c370434d82be 0x1b943d784be8767)))))) (q (q (q (q (q (w 0x1b8e167866a8dc3 0x1d9452fc7cf0f7d 0x298e0da820494c3 0x1a343354a658b36) (w 0x130a291c52309da 0x8d2533c5010196 0x1a3434784590c0e 0x28d452d86a30d3e)) (q (w 0xe440c588408c0f 0xaf41bb82f30792 0x7a40f7884b065a 0x69c303827704e2) (w 0x218416b885b03a6 0xf4c33f84d70806 0x1ba43b2856f0cde 0x1eb4533883f0f7e))) (q (q (w 0x144c26587b90dda 0x1b244264a3587ea 0x28d651a8849063a 0x29a60da85a10a95) (w 0x296251aca3510c5 0x132c3df86e90eca 0xc844244a6b8706 0x9dc42581f314d6)) (q (w 0x1acc35a83010a1a 0x74c0d383f50d16 0x19bc51a886100aa 0xf7c4964a358ae6) (w 0xd4c1e44a6b925e 0x17fc22c4a6d82c6 0xf4c32686490922 0x1934125864694df)))) (q (q (q (w 0x29ce323860d14e3 0x29d6138820f03e5 0xbda53bc6930469 0xaf42668a7994c2) (w 0x1f3c3cc44cd81ce 0x82c20f87390f33 0x29ee14a85a70952 0x41c385c6eb0e15)) (q (w 0x29fe1ef84be94fb 0x1a540c0c310d9 0x1d7a541c6db0db2 0x273c528475f8dda) (w 0x1ebc2614a858986 0x9dc13883c8950f 0x2a2e2d0841c9513 0x412546c12902b5))) (q (q (w 0x1a45454a8f80ca 0x23fc1ef89009517 0x24641ef89169523 0x1cee375873a9527) (w 0x8d23b3c6eb0ecd 0x169c20f4a9583d2 0x4a409f4a978952 0x2a6e06389f69533)) (q (w 0x892375c6eb0eb9 0x31c543475d9492 0x2a76254841a9493 0xbca54fc7410449) (w 0x1e7c2254aa18caa 0xd861b082348f3f 0xd9e1bc83670469 0x1b8a1bcc8010ffd))))) (q (q (q (q (w 0x83c11a81f30d1e 0x69c3268a7104e2 0x147c09584f68fff 0x1f643ca44f78d22) (w 0x299614a8a649547 0x2a2552c7af0989 0x1e6420d4aa78312 0x2aae3ec87349553)) (q (w 0x21f2556c0c705c1 0x20043cb4aaf8c0e 0x2a02558c7070f2f 0x2cc16a4a81818e) (w 0xb5655881068167 0xba2558ca530989 0xb5454b4ab38576 0x180c2ab42d580d2))) (q (q (w 0x29264118a48956b 0x21c255bc0df05f1 0x1c1255cc18302f2 0x13fc25f4abb93ce) (w 0x1b543698006957b 0x2b061c88ab6957f 0x24ea561c6e5150d 0x4140c18ac5863a)) (q (w 0x1ee43768703158f 0x2494564c0e709a2 0x2b2e51a83f50616 0x25cc2ac84250cfd) (w 0x1b6c3a082250362 0xb0c16289b50db2 0x1efc374876505ee 0x7cc073825909a2)))) (q (q (q (w 0x74c0d383f5124a 0x2544469898b00aa 0x23cc0348965035a 0x15c42b7866f0616) (w 0x2b2e51a8acb0642 0x2654305859b12e5 0x12dc21184b5040a 0x62411280a70516)) (q (w 0x30c36d88810e82 0x22844b2883b0db2 0x26d413c82710202 0xe1c1c4806900ca) (w 0x24ec47981f30306 0xb0c162831d0642 0x1ccc3b282f905ee 0x1efc37686e90e06))) (q (q (w 0x249407384d10f72 0x1540e981a707ea 0x26344c585710ade 0x2b2402c895111a6) (w 0xfd4565830b124a 0x26ac3aa46d9946a 0x39c54d84d10db7 0x1cde40087368e83)) (q (w 0x1aec4ce49b58e0e 0x132c528850d1593 0x2b2e2b9866f07ea 0x8d4306847d1531) (w 0x265425b8a710c8e 0x1e0c1f4853f14ca 0x22840c486d30daa 0x220400389651076))))))) (q (q (q (q (q (q (w 0x19406e80e106a6 0x13fc011806900ba 0x4041728a6709f2 0x1eb45438aa5020e) (w 0x1b9438187330eaa 0x2b2c3dc87bb0dda 0xc04479893b0306 0x24940f581ef0622)) (q (w 0x74c0d383f50e82 0x234c4c685730ade 0x2b22306c0c712a2 0x26cc28685130706) (w 0x7ac49280e7099a 0x15644b981b511e6 0xfd433f84d7084a 0x15cc2b781d30cde))) (q (q (w 0x1b644868a350ae2 0x26ec26846d3835a 0x1b4a36ac0e71372 0x1b64486860d0306) (w 0x29243dd460d946a 0x133436a84d10a56 0x24ec188892501ce 0x31c0e983f50c1a)) (q (w 0x183651a86d9121a 0xaf4369ca7909a1 0xe6c35a46d981ce 0x1d062f58a768dcb) (w 0x26ee2618abb0201 0x29260ce81a11559 0x41253bc3d9097d 0xe2417c40e381c6)))) (q (q (q (w 0x2a6634586b4950f 0x248253ac1a714e9 0x1b4453a864d01ce 0x109c51a857300aa) (w 0x15bc337867f09ae 0x1b445288996954b 0x269c4514ac987ea 0xe404d815b14a2)) (q (w 0x13cc25c801b01aa 0x181c3ff8459039a 0xad42f285fb0bea 0x2b243268a710c8e) (w 0xc0417f8a990a46 0x2a940f581ef0616 0x69c1fa83d301ae 0x109c2b8857300aa))) (q (q (w 0x135c20184250852 0x15bc337860d0cfe 0x26e3dc8a35076a 0x134206ac38305f1) (w 0x26e1fa87b90136 0x243c3038a671105 0xc2c1808a991322 0x7360d3866f03de)) (q (w 0x19340f5c6d11241 0xf4c36481cd14ea 0x100c213857300aa 0x19bc306867f09ae) (w 0x26c37687ad0ade 0x30c13b8aae839b 0x26144cb89b91532 0x29d432686c90da2))))) (q (q (q (q (w 0x1bb438181cd05d6 0x69c1e981830136 0x109c51a857300aa 0x183433f84d70806) (w 0x24f204dc56f0cde 0xe0c54c890f063a 0x1efc374876505f2 0x74c07386d909a2)) (q (w 0x249c13b8a98839b 0x69c193831103e6 0x24441808a98884b 0x7360e68425127a) (w 0x181c47c8a6710e1 0x24d448881ef0616 0x3844464425834e 0x2a240b1818b0202))) (q (q (w 0x31c533886f06ee 0xc7418881f311ee 0x1c0c3d68425064e 0xf4c52887b90dda) (w 0x1542b981cd034e 0x2422212c3f50cde 0x74c28984cd0d8a 0x1b1449b4429863a)) (q (w 0x29d43268429099b 0x26c0e6842505d6 0x19fc26b84270806 0x15433783f50c1a) (w 0x26e51a85730ade 0x23d20e6c8190e19 0x49c05b44258a26 0x10a61d386bc816f)))) (q (q (q (w 0x1934291c6d11211 0x102c53a88f90922 0x134c18b83230652 0x1541e9866f0cfe) (w 0x15c604d85730ade 0x181e06585011509 0x18363e787dd0a9d 0x26a374c06714f5)) (q (w 0x209c39946ed862e 0x193419484cc8e1b 0x69c0fb81f304e2 0x1541e9840b0922) (w 0x15bc33c86c913a6 0x274e376809b0ae6 0x29c4cb86e91079 0x44c08a88f50c9a))) (q (q (w 0xca453a8967127a 0x274c522867f0656 0x102c24b84910936 0xf4c1fa866f03a6) (w 0x26c2b9856f00aa 0x4ac09e41158dda 0x1ba6269867e8937 0x26c2b7866f022a)) (q (w 0x57c07588a0822b 0x9e413b84970da6 0x44c08681f30816 0xaf433f832b09a6) (w 0x69c0e98115124a 0x1541e983f50cde 0x1bb42b8809b0ade 0x45634984288137)))))) (q (q (q (q (q (w 0xbee17d8a6109a1 0x19fa1b0c36d06c1 0x5dc36a436d8cde 0x1cec10244298186) (w 0x15c641387d68adf 0x1bb617086550a91 0x274e32684710c91 0x82a51ac40309ad)) (q (w 0x1aba53dc5a700d2 0x21ba552c5670ca2 0x4744ff4aaf8186 0x14ec2bd411b8236) (w 0x8d2564c66f0b62 0x294c2104acb8c56 0x81e39d820694a7 0x130a566c3df0989))) (q (q (w 0xd82567c4cf139e 0x8d21b0c371131a 0x13121b1c36306e6 0x208c3f14ad194d6) (w 0x2b564d6841c95a7 0x134256bc53b0aed 0x2b661fc84c3139e 0x19543e787e70ad5)) (q (w 0x1efe26882fb0f7e 0x2b6e4af85cf1309 0x1f9256eca1f0a8d 0x2b4c3d74adf9002) (w 0x130c29b856b0f5f 0x103c54884c495a7 0x1c3638687e095c3 0x1ed23f0c6530d5d)))) (q (q (q (w 0x20043ed460d8c1a 0x133c4d5880c8f6b 0x200609483508fb7 0x2b8e2d4859312b5) (w 0x1ee2572c5f50d39 0xf7c268854b0ae2 0x1ad22b8c53707f2 0x19cc2bd47b98cc2)) (q (w 0xece1d9800695cf 0x2ba62d2859f12dd 0x2bae49080eb1139 0x15a21d2c3ab0749) (w 0x2ac420e4aed8a6e 0x1dfe3c0877e95df 0xfe4578c5370ad5 0x2bd63a086b495e7))) (q (q (w 0x1f963f289df099d 0x277e1ba83650469 0x12fa38cc7810e31 0x18943a0460d8c1a) (w 0x1e1257bc6bb0d6e 0x1e161f4844b149e 0x293e2d485a512c1 0x2be645080eb1249)) (q (w 0x2bee34d86610ab5 0x1d0411a83a70d6d 0x1ae432c86ba95fb 0x225c075891a8d73) (w 0x25941ef89728d77 0x10361e9840c95ff 0x14f2318c5e70c61 0xf4c20543d787ae))))) (q (q (q (q (w 0xf561ea84ba8817 0xfc21f9c3d107e5 0x69c0f943f187a2 0x7d60d381f483e7) (w 0x182225dc5e70c65 0x6940e7453d8bca 0x72e0d281ca839f 0x2ca0e8c1a503a1)) (q (w 0x17742f940b3869e 0x17c62ee85f0869f 0x79a0f1c19f03c5 0x67c0f241e7833e) (w 0xb1e0d082c683cb 0x10021f4c3cb07d1 0x177c30c4401879a 0x18262ef861a8be7))) (q (q (w 0x14e230bc5df0c2d 0x6740de45398bc2 0x6fe0ce81be837b 0x2a1a30cc58715e5) (w 0x8b4537461b81d6 0x26de0ce89b68c67 0x1a36fc6df000d 0x1b7400346d78dae)) (q (w 0x1b7637d80b0800f 0x892058c6fd0161 0x1cfc11246fb8e7a 0x8963a182248dfb) (w 0xb1a137c74904dd 0x1d4c163473d8ea2 0xd163b48344858f 0x112a39fc79b0895)))) (q (q (q (w 0x1e8422547438f3a 0x1d463d1844a8e93 0x139a225c7a50895 0x1f1427347538f86) (w 0x1da63ea853889cf 0x14e23cdc7d10a71 0x201432b45398fa6 0x1e8640486568f3b)) (q (w 0x1a2232bc8070cad 0x208434447a3903a 0x1a2640f86888f4b 0x1d4a1a2c8270689) (w 0x208c2734753904e 0x1e76411879c89cf 0x1b72384c7cf0e11 0x1e0438b46dd8f9e))) (q (q (w 0x1be63c086f88e2f 0x9ba058c7810161 0x2064394426f8f02 0x1bee40c86fa8e53) (w 0x1c8239fc8190e7d 0x206c36b47219036 0x1bf640d86fc8daf 0x1e6a3a1c81b0e85)) (q (w 0x202c39147819036 0x1cb6405872c8e47 0x1e1a3c7c80b0f1d 0x1fec00347878ff6) (w 0x8963fd8224800f 0x1e223a4c7fb0e91 0x1f1c36f47898f8e 0x1d463e387508dbf)))))))) (q (q (q (q (q (q (q (w 0x1c9a3bcc77b0ef1 0x1dec38947278ef6 0x1cc63bd87308e27 0x1dca378c77b0de1) (w 0x1dec37a47738ef6 0xf461e8801a8deb 0x6a1e9c3d30035 0x250c00d477b91c6)) (q (w 0x1f0e495801a8f37 0x6a3e2c9530035 0x252c00d47c792ae 0x1f4648a801a8f9f) (w 0x6a3e9c8510035 0x6422c401b91fa 0x1f5645b84588033 0x1162007c00f08b1))) (q (q (w 0x23243ea4015802a 0xf5e0d583d688b3 0x1da2059c1a90165 0x68c29c47698346) (w 0x1e060d187808a73 0x1e6a3bdc8a70ef5 0x22cc3e1479b917e 0x1f1646a87c48f87)) (q (w 0x1f3a3e3c8d90f8d 0x22bc3e847cf919a 0x1f4e42287d28fa3 0x15c200dc8ab0035) (w 0x6d437645718b0e 0x1f560da854e8ddb 0x1fee0da8a0905b9 0x20162d4859f12b1)))) (q (q (q (w 0x6cc16082bf0eb9 0x73a403c2e505be 0x1f643fd48098056 0x644a747fb9422) (w 0x202e4c4800f002a 0x20661c480eb05e9 0xe0240dc76705e9 0x1a6c327868f054a)) (q (w 0x20762e385f50d46 0x207e29e82550d3d 0x208647f83f91205 0x208e2dd861d0c91) (w 0x291435b827f0761 0x184448148278d16 0xf7c4b348519212 0x165c48048b792ea))) (q (q (w 0x165c4cb48e39212 0x165c49048fd92ea 0x16744ba49159232 0x207c34d492b92ce) (w 0x23fc2ce8900903f 0x2a612b80a89287 0x13024a5c4a90841 0x255e08389539576)) (q (w 0x2832504c9e70989 0x2836351869f0496 0x29be0eb81dd0eb9 0x8d2579c68b0d6d) (w 0x15a2580c2a7053a 0x2c0e29b861103b6 0x2bb2057c0af023d 0xb2c400411f83b6))))) (q (q (q (q (w 0xf24580868f160b 0x183c28686b2960f 0x67c0ce82049613 0x2c3627d844a9617) (w 0x23444c48b011071 0x22540c78834961f 0x2c4e29584c29623 0x36c58ac2c505e9)) (q (w 0x16942cd897081b7 0x2c6627d84be962f 0x1e72515c4f91455 0xe844464b1b8a86) (w 0xe6c4514b1d924e 0x40258ecb1d0732 0x14f206cc0bb01b2 0x15aa58fc69d08f2))) (q (q (w 0x11e434f4b2183b6 0x5400c87c29647 0xf7c2104b25801e 0x76417b442180d2) (w 0x3c00a87c6964f 0xe841e44b299322 0x2cb630885669657 0x1dda597c0df05e9)) (q (w 0x1dde19b8393044a 0x12fa598c3830791 0xb241994b338796 0x1fbc2f84b3585d2) (w 0x1d2a59bc5dd0e7e 0x153a3a5c2970df6 0x1cfc3d34b39804e 0xe34179473f895a)))) (q (q (q (w 0x2cee11e85f08f4f 0x29123d3c2c30f4d 0xeb45794b3d8c3a 0xf341e58a8a967f) (w 0x2d0e0d68ab29683 0x292a5a2c5e10a91 0x2d1e0d385e704f6 0x2d2612e825b05f1)) (q (w 0x192a5a5c18f1655 0x62c5954b4d8c3a 0x2d46022856a969f 0x2d4e130825b15d9) (w 0x41a5aac37105d1 0x204a5abc061018a 0x14dc33d85490f6a 0x1224247856696b3))) (q (q (w 0xdc41b78880891f 0x2d460218b5096b7 0xbca5aec70b102d 0xcfc1c94b5f8706) (w 0x2d8e29b854696c3 0xba259cc1b71671 0x11042564b659496 0x118c03d4441888a)) (q (w 0x11ac2a74b678266 0x2ec5414b6988ca 0x17f41ca4b6b8f3e 0xba4332869e96db) (w 0x2cec3a387f496df 0x11ac2a34b718bba 0x2dd64eb895496e7 0x1a6a5bbc3ad1141)))))) (q (q (q (q (q (w 0x1a420f4b798bda 0x2d162ee8b4496f7 0x38a5bec03707a1 0x9410440e380ba) (w 0x6400a879a96ff 0x1841064b81801e 0x7ec17b4b83836e 0x2e1e39b820a970b)) (q (w 0x26d608389b50419 0xd861b888d506c1 0x2c925bec1a516f9 0x6b42a74b25926a) (w 0x2e2e22e86e09713 0x20c25c6c6cf1275 0x1eaa5c7c9210566 0x118c03d84ad0dea))) (q (q (w 0x1bd632f82e880f7 0x2e462ee85e10a8d 0xdec5c9c5fd13a9 0x2e560e9830286f7) (w 0x62c57b82a90791 0x3c3cd4b978742 0xf245b6864e8f37 0xa14145874496db)) (q (w 0x18840f78576850b 0xdec1d286b69733 0x74c1044b9b8d16 0x141c282880a973b) (w 0x2e861cb8af6973f 0x2bd2386c70d0415 0x2bd6154829f072e 0x76c2a58aab0411)))) (q (q (q (w 0x63c1e44aab8a6e 0x63c5b64ba38566 0x15aa5b6c2b3096e 0x14dc2c4811f0916) (w 0x18744e94ba583b6 0x2e9e30e8af50b72 0x15ec2ba827b0469 0x1a7c2fe86610d1e)) (q (w 0x12cc4054ba98d46 0x1a3c34e4bab895e 0x2ebe310857c975b 0x8d452585fd0d39) (w 0x2ece00a8b7c9763 0x1acc5dac6610aed 0x15d25dbc5b70c3a 0x187404d86b30cc2))) (q (q (w 0x1fa25dbc5b7176e 0x26c417c4bb98ece 0x1d7c39949b1820a 0x264400c8b288ebf) (w 0x25b400a879a9653 0x2eee1be8a148f37 0x14dc0ed870d0ad5 0x13e4370470d8b12)) (q (w 0x8d2370c68b0d3e 0x26425dec2a9053e 0x2efe2f385eb0d66 0x1f3a5e0c37b072d) (w 0x1f3e4c28019002a 0x283e50783f30871 0x15ec2ba827b03e5 0x2f1625b843a9787))))) (q (q (q (q (w 0x10ca1ebc5e907ad 0x1a82016c43b005a 0x265221dc47108de 0x2f2649d8bc78da2) (w 0x27525e5c27f0c61 0x282c4374b239646 0x1ad25e6c4f90a02 0xa843a08235074e)) (q (w 0xebc35a4bcf8556 0x2f3c3264bd18c4a 0x2f4e275866a979f 0x2f563ee8a29097d) (w 0x2f5e06f83890295 0x2f661c381df05e5 0x17ca5edc1e105ed 0x106c49f47f78fee))) (q (q (w 0x21e25eec3cd0796 0x37c5434bdf8a6e 0xf9c06284c081bf 0x15d404d8576950f) (w 0x102a5f1c66d17c3 0x133a5f2c053092e 0x4dc0414be781d6 0x29c124802f08f6)) (q (w 0x19d454c402f8142 0x4de1ea866a8107 0x1a6a23dc50d0995 0x187457a4be98bea) (w 0xf7c20e4af58ce6 0x193a5f6c3f917d7 0x165c4774bef8bee 0x15cc0fa4bf191ce)))) (q (q (q (w 0x267a2b9c05504f6 0x2e45614bf39356 0x2fde13a82b897eb 0x2fe6472859111d1) (w 0xfe44cf8b090acd 0x2afc3c183e89613 0x17e40e385568f07 0x2ff60758ace97f7)) (q (w 0x29fa306c3df0c19 0x155a5ffc99f139e 0x14ec2aa4c018a76 0x7c45644c038b62) (w 0x16c429d8be083e3 0x39c2674c058cde 0x9061208b36980f 0x133c06e80e50765))) (q (q (w 0x27842b34c098896 0x30364f0856a9817 0x2882607c66d15e5 0x26ac2684c1187be) (w 0x305656e84c49827 0x305e29b85830a91 0x5360a681510275 0xbca60cc4dd0985)) (q (w 0x134260dc19f0342 0x254c0804c1d81ce 0x254e06181790a02 0x402060c0c10201) (w 0x31c2624c1f8306 0x251459088e09843 0x12a44a485b70ba2 0xf2c1e685810836))))))) (q (q (q (q (q (q (w 0x308e56f8797079e 0xb7a612c3cd1839 0x30a65338c27942e 0x189435c4c2b8196) (w 0x1ae4140815e985b 0xddc6158872985f 0x203433d4c3186a6 0x100c2ba4c339356)) (q (w 0x1aca61ac6730c52 0xb7a61bc6730c3a 0x9440e54c398196 0x30f61bb86a29877) (w 0x30fe34583770d3d 0x2c861e783cd1641 0x2542620c9df1399 0x27525bac6c116ea))) (q (q (w 0x148435c4c438bea 0x1ea623c623188b 0xdd434e407b8122 0x312e301868b1893) (w 0x21ca40dc81b0f81 0x10ec00744298852 0x10ee21e84390922 0x31361e783cb14b9)) (q (w 0x1b52627c56f0fbd 0x1a044014c51818e 0x1a2c5e84c53879e 0x200c3aa82de98ab) (w 0x316639a820c98af 0x26a447d837d0851 0xf3461287c10dd6 0x1654590442986a6)))) (q (q (q (w 0x19bc2db867e98b7 0x317e2d8836c98bb 0x2a761e583cd1539 0x155a630ca1507e1) (w 0x26b460e4c638bea 0x213c2d38069083a 0xf34190832311c2 0x1b244944c658796)) (q (w 0x31a626b832918cf 0x29a2610c3cb1841 0x23844a08a9d1546 0x16dc2df85b11292) (w 0x31ae1e783cb0b02 0x132c20d8527097d 0x1f744d587991452 0xf3453485a10fae))) (q (q (w 0x2522636c3cf0796 0x2504602861d0da2 0xcac49488e118da 0x31be269893f0652) (w 0x1e72638c2e70aad 0x2f2c35b4c738d02 0x1b625e5c66d0d66 0x23ec42788e103b6)) (q (w 0xf3418e8329064e 0x19fc336895518ce 0x2c2434589508db3 0x39c0824b09945a) (w 0x30ae15e8c2a98cf 0xdc41bb88fb10e6 0x1b044e6895498eb 0x31e627c89cc98ef))))) (q (q (q (q (w 0x279c4aa83771666 0x254c3dd86c110e6 0x25441e580e7184a 0x14ec0f68ae690e7) (w 0x308447d41ed880e 0x31f615e879c98f7 0xb7263fc2bd05bd 0x1a6c0d68c530eaa)) (q (w 0x27e42fa83530aae 0x1a2c5f44c53857a 0x320e2cf867a9903 0x15625d6c5f51759) (w 0x309c2624c858a76 0x24fc62d8944984f 0x24a2643c5cf0b6e 0xd4c4d446c78d8e))) (q (q (w 0x25142c68b2c9913 0xf34336866f12aa 0x160454e4b2d879e 0x2c844a24c8b8f2e) (w 0x24fc2ea85bd11c2 0x16044898adf1916 0xc8c612884e9917 0x313447d8c8d9226)) (q (w 0x250459087e30fb2 0x16f42e488e1128a 0x1ef42c089130baa 0x1ef46464c4d9916) (w 0x1e6454e4c8d9916 0x24fc2c08c5b0fce 0x251254ec913189a 0x323447d8a9d18d6)))) (q (q (q (w 0x2c2254ecc4d127e 0x2f744aa87930cda 0x23842df894514a2 0x313449f84a9153a) (w 0xf342c08c8b0f7a 0x1b444944a9d879e 0x24a40c18c509613 0xcac19388fb109e)) (q (w 0x313648983cd0642 0x19b419486c712a9 0x2c22363c4d30cfe 0x279c61088fb063a) (w 0x1b1c4278c250f76 0x23ea363c913153a 0x251433f8c6518de 0x316c596884f12aa))) (q (q (w 0x26ac5168c2514a2 0x12a42d38bdd0f26 0x313447086c7127e 0x1b1e54e8913079a) (w 0x19fc36c866f1289 0x1b1c4a485cf1226 0x250462189548db3 0x244c59085890d92)) (q (w 0x17b42a689408f27 0xf2c34589d515ca 0x19a41744a9d879e 0x187454e8be3035a) (w 0x1e4c4a286c912aa 0x2b7c47d8c4d11c2 0x1ef405c80c70fb2 0x309436a84290f76)))))) (q (q (q (q (q (w 0x1b64269884f0306 0x173c48983cd12a2 0x31ea214c6c71292 0x279c2148929063a) (w 0x1b664898c250f76 0x24a436c8329109d 0x1b244aa44298852 0xc8c47d46d98cda)) (q (w 0x321c3f187d914d2 0xf3c214893f1226 0x170c4a085d111c2 0x19fc1e586c71292) (w 0x1b6619489290db2 0x316c4aa8c6f1289 0xf344d58a2d14a2 0x244c36c8429127e))) (q (q (w 0x1a6c3308c528db3 0x1b643d68b3309f2 0x31b44a089510bea 0x10a449f832311f6) (w 0x1b6648986c71292 0x29fc3cc852717b9 0x1ecc3de87e7133e 0x308c64389451282)) (q (w 0x1b642c085b70b86 0x10a449f86c71292 0xcac47045279226 0x31a44aa45278a4e) (w 0x19bc602867f0c3a 0x316c5a089451282 0x2b7c6118c4d11c2 0x244c61287bd0f2e)))) (q (q (q (w 0x149c42786c71292 0x40a214c429127e 0xdf457245279576 0x21cc48946c78d16) (w 0x253236cc429129a 0x24a23c9c4290d9e 0x193236cc7930db2 0x12543244793895e)) (q (w 0x6b42ae48738c9e 0x25163138648927f 0x2504641832511c1 0x203c36c884f15ca) (w 0xf2c27c84bf13ce 0x1b2c4a486cf1252 0x254436089550d16 0x31d236cc429129a))) (q (q (w 0x24a44a886d906a6 0x10a44a689130d9e 0x25344a88c770db3 0x23ec15e8c310852) (w 0x2534367892916ea 0x254436c89130852 0x156461d85548853 0x1b3c49446678cce)) (q (w 0x1b6618b894d061e 0x244e1e68c3309a1 0x2a762a384f916f1 0x19ea584c2db0f39) (w 0x1b642144b21901e 0x19d41d683028db3 0x244407384e4965b 0xb423a83f29683))))) (q (q (q (q (w 0x31c4dc402d8866 0x2c161d38b0496eb 0xbdc1c280ab0eb9 0x12ea5eec2f317b2) (w 0xff45284c2384ea 0xa8e14c82a29863 0x296c310829b0c91 0x12c2064c3b8d46)) (q (w 0x12e219843d0932 0x1072621c6730ae9 0x313630c83f903f6 0x15f2371c6770dc5) (w 0x23e2628c61d0ce6 0x30c06388711416 0x316e01b81ca98a7 0x31962ab8555049a))) (q (q (w 0x17d44fc869b0cc2 0x31ae1be887098d3 0x159c2b5826703c5 0x5ce0c1817283c7) (w 0x31b605f80cd0765 0x3c00a80190fa5 0x95c05247d390b6 0xe9c24a82350496)) (q (w 0x19b46078a45075e 0x20a052c0870a42 0x26ac6034083874a 0x31be1a38234980f) (w 0x31d634f869b04aa 0x1f3e4c2800f0f9d 0x1a72060c1650181 0x6f263bc66106ee)))) (q (q (q (w 0x1b7c39180ed164e 0x18c20dec745153e 0x1342593c2810942 0x1d9c4d582f7008e) (w 0x31ee0768817101a 0x133a643c4830801 0x39c17b4c8b8a26 0x2c2c39989af191b)) (q (w 0x16042e788cb052a 0x20b2647c1a1033e 0x1641fa88cb178a 0x8242b58b030526) (w 0x1d8c39b8adf1616 0x235c4608a3f0b12 0x323c33f866d0cde 0x68c0ce81a1033e))) (q (q (w 0xc8c421831d1162 0xc84452830b115a 0x12d44ea8508947f 0x54c04f80a10496) (w 0x1f409c81410256 0x1adc1d7836715fa 0x20b446b88850312 0x1434289851510ce)) (q (w 0x2e4061805900ca 0x1a040808105099e 0x1d943ce870914be 0x60c07382f70ec2) (w 0x22b44528a3f0cfa 0xc2c19088b11086 0x6840cf831d0646 0x1f60d188c50336))))))))) (q (q (q (q (q (q (q (q (w 0x27e3b28a5f099d 0x1a22050c9bf01d6 0x2d7433d44b58ea2 0xfe42b545098202) (w 0x152a51fc1a3033e 0x68c0ce8b0387be 0x22c25e2c7d916bb 0x7bc56b4c8f8d9e)) (q (w 0x32462f6854895af 0x2c8626189e71641 0x233a649c065020d 0x22c264ac30b0d9e) (w 0x15a264acc95060a 0x67c6464c9795be 0x29e42674c8d8342 0x2f2c05289d494f3))) (q (q (w 0xdf40c4868b0d8e 0x145443388d7110a 0x133c061850d0a26 0x22b407388c50336) (w 0x414032882d192a 0x1d943848a5f0202 0x6840cf80e705ee 0x210c18e88b10306)) (q (w 0x229403e88bd0646 0x29664a88ad0642 0x8243998a2d147d 0x29445c859500d2) (w 0x210c0ce819f1182 0x29619088a50646 0x2bf2416c1c71569 0xdf431589d50c06)))) (q (q (q (w 0x145443388d7110a 0x133c061850d0a26 0x22e403e88bd180a 0x297c082810100d2) (w 0x39c17b87650e12 0x22c40c180a50cde 0x67c191831d1086 0x22b4462819b0342)) (q (w 0x1f619088a5192a 0x2b944528c831179 0x22c446583710632 0x203434586cf0d96) (w 0x210c07382f7135e 0x3254456807d119e 0x235a052c1a1033e 0x1d9452f80a51916))) (q (q (w 0x67c42180e705ee 0x29664a88ad0342 0x1874645c6731531 0x29418d8c8e992b) (w 0x306a03ec07d119e 0x19cc35b40a58706 0x2ebe0f48bae9933 0x234a64dc175020d)) (q (w 0x188c3c9407d80fa 0x327630e8be28f27 0x230430c8a2f16b9 0x170c2db88b9117a) (w 0x28be2c0819f0b9e 0x67454d89e31919 0x235a4f1c07d1152 0x1b3c36088b113ca))))) (q (q (q (q (w 0xfa43c387a293cb 0x17d446585a30d7e 0x88400188bd0d36 0x2302001c68111a6) (w 0x3234456858513ca 0x165c46588d3135e 0x2924508880f0cf6 0x19ec001807d1152)) (q (w 0x119426f8a11101e 0x130c2628a4909f2 0x68c0d08803018e 0x29da001c07d1152) (w 0x1a6c2aa822189f2 0x232c46085f50a76 0x167c2d28593117a 0x29445646bf8b02))) (q (q (w 0x219c0c8830f0792 0xd4c1df80cb1162 0x2c2c16e82e10506 0x19ec40b873b0dd6) (w 0x26bc469819d0d7e 0x68c0d088030d02 0xc421807d1152 0x22b41dd8a58814b)) (q (w 0x67c19283131162 0x323a0cfc07d1152 0x210c05288a5064a 0x95c29e40038006) (w 0x17d435040a588fa 0x504019847707e6 0xefe1ec84bf09f2 0x1afa001c003119d)))) (q (q (q (w 0xc9446b88a50d16 0x210c36788b10d82 0x1d544068a490cf6 0x1f445488d30006) (w 0x2b9445e4003919e 0x1afe2d2859f1196 0xd4c35f819f1149 0x292416e867b1086)) (q (w 0x1f4454819d0342 0x1bac401880f0d02 0x1edc3d689e70ece 0x68c0d088cf0006) (w 0x287c53f400391a6 0x2c2c1db82dc833f 0x1d9c39d86eb1836 0x6842ca8a3f0fd2))) (q (q (w 0x67603e88a9033a 0x22f43b085a11789 0x18741c18c051836 0x22e40ce88c1192a) (w 0x232c5178a2509a6 0x229436486d111ae 0x210c194832b1162 0x676469800313c6)) (q (w 0x221434f8c5514b5 0x130c070886709f2 0x28a4345810114ce 0x1d6c46b88cb0e12) (w 0x60c52486c90da2 0xc4442188b1018e 0x22a4462819b062e 0x674456867100fa)))))) (q (q (q (q (q (w 0x1fa2001c00311a6 0x19dc56b407d8dd6 0x67616788008337 0x32720d0ca170985) (w 0xfd421c41a38b6e 0x1afe1a98a2a876f 0xfc23c3c5fb13a9 0x155428387e9806e)) (q (w 0x2b92421c6a30aae 0xddc50a486786ee 0x1b6636c884e910b 0x1da229cc3cf0a71) (w 0xf3c3c04769879e 0x1e0661286d8879f 0x2bc2427cc210db1 0xacc5a548a58b0a))) (q (q (w 0x22b63398bb69153 0x1ada458c66f17c1 0x16ec5d748b98cda 0x23062c28b58917b) (w 0x2c8a462c16d17ad 0x168421048cb8d16 0x233e33a8b9a8843 0x2aaa469c673174d)) (q (w 0x16ec61d48d78b12 0x27960c58b0693c7 0x15e62bc865b0af9 0x234a08fc589023d) (w 0x117c5c5457d88a2 0x287e2e18c6891a7 0x283a4f2c37713c9 0x25a201ac439006a)))) (q (q (q (w 0x4fa507c5930b3e 0x12fa517c47308ee 0x129402f8c6d161a 0xc20d841d094e) (w 0x13ec27f844a947f 0x297629b8a5c9493 0x2fe253bc0191765 0x2c242624aab95c6)) (q (w 0x29fc35f87d495af 0x203c4f387d90ff6 0x502571c59d0cf6 0x1d72052c6a3014a) (w 0x97419b80ab16a2 0xbdc10282e105ba 0x1d9c39d86eb14b2 0x1d7600181db057a))) (q (q (w 0x1d74102823b05b9 0x76c15e873b0dd6 0x9ac3af82048ebb 0x47c0ed858916a6) (w 0x2d4405586de8ebf 0xb842a582f7004e 0x1ccc50887d9135e 0xbac21482bd0e6a)) (q (w 0x76c2c481b50a6e 0x7c1704af18006 0x10a415e86eb0eba 0x18dc59d475d85d6) (w 0x1f7c2a5854908ce 0x2bc410482050eba 0x16243a286fb0fde 0xaf43af853703b6))))) (q (q (q (q (w 0xc08f85df036a 0x1d7e34387a08df7 0x1bec3af8467166d 0x152c2a48637047a) (w 0xbac214875d0fbe 0x81408f85df174a 0x14dc0ed85890412 0x2a7c2f785f28c6f)) (q (w 0x1d7600187f90bbe 0xb823afc7691005 0x294c25f47f98376 0xc3c14a5387be) (w 0x2bc6155864e8f07 0x285c1724b078bfa 0x1a7427c83530986 0x315457e4b098d36))) (q (q (w 0x24f4447866d06f6 0x22cc28685130a2a 0x39c5674b0b926a 0x2c8e488884d161b) (w 0x60432682a11065 0x12bc11a81010c4e 0x1a3c3518b250bfa 0x282c5dd837d0d1a)) (q (w 0x2c8c27c850110e2 0x1f0438589351166 0x21340738b0b099e 0x173c185891109a6) (w 0x2c9430f88b0966f 0x76c28289311697 0x199433482f71416 0x20225accbbb0576)))) (q (q (q (w 0x28d430f843714e2 0x14145054809895e 0x1941034b5d8d1a 0x6b42c481db0f82) (w 0x2dbc49884cf1066 0x2c2c07382830542 0x2cdc32680b91162 0x189c4fc892f095e)) (q (w 0xc8c426832111be 0x2b42103c30b1222 0x1f745b78a290172 0x14dc46b8547035a) (w 0x168453586a30bda 0x235e4968069125e 0x15dc24884090ffd 0x81c46b89311752))) (q (q (w 0x27e449a88b30cfe 0x213419088df0c4e 0x81e18589110646 0x16dc2e788d71261) (w 0x237c4268911040e 0x27e419083230616 0x198c34785fd046a 0x282c35186590cc2)) (q (w 0x81e1be89351166 0xc8c1858b0b1645 0x2eec592820709f2 0x191a204c0b916ba) (w 0x210c31384918856 0x198411a867f0aaa 0x2eb457281c70cb2 0x24c2331c37d0bea))))))) (q (q (q (q (q (q (w 0x191c404860f023e 0x237c32c86950cfe 0x19aa3ffc4af125e 0xf5433e880907ae) (w 0x73c005802b0876 0xf643ff869d0bfa 0x24bc53f84bf125a 0x2b7c5ac82e90cc6)) (q (w 0x1eec3de876713ce 0x2c2c07384cf0f82 0xdf449a88b30812 0xc2c488832111be) (w 0x81c27c8323109a 0x81e5ae8bbb164a 0x24b458580e70dcd 0x81c2db85cf1262))) (q (q (w 0xc2c46f884d1222 0x1862103c3210646 0x31342a544098f5e 0x28b43cb87b50877) (w 0x14dc53f87ad0f66 0x19f623a86a28cc7 0x1f043858ab90201 0x1ebe07388710186)) (q (w 0x81c3d78b0b099d 0x2134185891101ce 0x155c23987e8840f 0x81e19182068f5f) (w 0x29fc2628c6d1491 0x19d459f47ff8006 0x210e4de81009013 0xce619b833905e5)))) (q (q (q (w 0x98412e8aa10ad1 0x14dc1fc856684c3 0x26f6073810291af 0x3262550c6c112e9) (w 0x25b45c04b0b8d16 0x218418489249647 0x2fa44cb4b37921a 0x167c47a4b3f8d96)) (q (w 0x3741fe8a4696b3 0x291e00184cf0996 0x4b25c0c3f909a1 0x4b60af8161030e) (w 0x58607482c505ed 0xc55f86ff019d 0x1bfe11c81be819f 0x1f6e07387db1905))) (q (q (w 0x1af25c5cc33099d 0x1b2c4ca4b9b8c56 0x15fc2f38aca974f 0x3b40674acb8ce6) (w 0x1bb25d7c0e701d2 0x205c40786eb0fb2 0x31ba5d9c0c70cf6 0x4ec09e827d04a6)) (q (w 0xbe2129c15b13ea 0x133a13ec39101d6 0x10024fac0e10a32 0x3141d98bb78f22) (w 0x36408281010082 0xf9426240d98006 0x1e343a186d7018a 0xbe406d80470802))))) (q (q (q (q (w 0x26ac60e80d9028a 0x14643b3870b13ce 0x2e2c40b880f101a 0x36600180e10cf6) (w 0xc28b851b13fd 0x3840b681048a33 0x46e001811a978b 0x29ba403c003100d)) (q (w 0xc55f4a6f8006 0x1e0018006957f 0xeca36bc0030dad 0xc54143b38006) (w 0x1b7e00186de9507 0x1d1a3a2c0030e89 0xc54f47478006 0x1bf600186fc953f))) (q (q (w 0x27fa112c0030449 0xc14249ff8006 0x1d2e001874a850b 0x2dc25b5c00316d5) (w 0xc3bb4b718006 0x2f5e0018c088eef 0x31b25eec00317b9 0xc0de4be18006)) (q (w 0x6f636f87448007 0x29742a484670be1 0x1bba5fcc1b50a6e 0x19b45224c09957e) (w 0x130c26f84b49837 0x304225ac9e70f3a 0x19bc4c04c118a6e 0x39c4214c218cda)))) (q (q (q (w 0x265a619c0c3184b 0x31363648c3b8da2 0x31a62fd84b30c8d 0x1f4a636c3b30895) (w 0xa12637c5070a0a 0xfdc20d4c8d870a 0xed440844a5894a 0x13a424e87d2991f)) (q (w 0x275c23c8ba11532 0x21145e0837113aa 0xba25d0c37b10b6 0x19ec0d6880f17ea) (w 0x197c336885f1182 0x323c42b85891742 0x211442d8bc1192a 0x27542f689d709f2))) (q (q (w 0x1f4a5d0c85506e2 0x1b2c42e4bc189d2 0x1a2c5728ba097eb 0x19542b44ba186e2) (w 0x323e3b38a2d05ee 0x217a5d0cba117e9 0x21025d0cba1063a 0xe6c1d0884b137e)) (q (w 0x11cc33e4c9d8706 0x1a8c346850a8cfb 0x6d41704c9f8d3a 0x139442582bd1943) (w 0x328e42f884d0622 0x329612b82550281 0x15e454ac1a71529 0x95412583c8994f)))))) (q (q (q (q (q (w 0xfec5f0876884ab 0x1b5c0774ca987f2 0x5b4070884281df 0x89c11783809957) (w 0x32b605580ce845f 0x32be288850f0f3d 0x30e2658c3a50d79 0xf6c6364c3986b2)) (q (w 0x32d633483509967 0x32de15e80e705e9 0x32e62f285eb0d39 0x32ee2aa87e90aad) (w 0x32f62f485e508a2 0x100265fc5af0aed 0x205a660c79f0f1e 0x1efa2b7cc830ade))) (q (q (w 0x13e456c4cc381d6 0x331e0ed8a58998b 0x2c8255bc1db156d 0x31c0814cc9818e) (w 0x13061ec84c09997 0x1a6a666c70b0205 0x263465c83770a16 0x179422b84510bd6)) (q (w 0x333e0ed820a88a3 0xb741c682430df5 0x26bc50882bd198e 0x1f642a48733145a) (w 0x162429b81b50e6a 0x313e627854899a3 0x1864669c9e1133d 0x335e1ef866299ab)))) (q (q (q (w 0x8c44c683611971 0x336666882049973 0x2eda66dc6730d69 0x39c5c54bb78766) (w 0x17942f5869a99bb 0x264266fc4f9131a 0x316c2aa4ce18d82 0x3a42674ce38aae)) (q (w 0x144026812c99cb 0x170415b40118022 0x1144118822d0b72 0x17a42f388b080a3) (w 0x339e3678988825b 0x4b62288935025a 0x264428b80dd18d9 0x132c268848507ba))) (q (q (w 0x2a2c01d8053165a 0xfd420582c916f6 0x74c0da857f120e 0x2f14105820d1136) (w 0x11542f380691706 0xa0c4a385e90bb6 0x19dc028895f11da 0x26ac40b873b0e16)) (q (w 0x19ec40a8799101a 0x24d42d7896d0b02 0xadc09685b71312 0x14e1188451045a) (w 0x31b21eecbeb12d9 0x2ac22f84dd090a 0x12fc26584d10836 0x251c2ed83df098a))))) (q (q (q (q (w 0xf74545c06308bf 0x11541fa840b0076 0xf764b6895f11da 0x8140da8309120d) (w 0x216c1ee857f03a6 0x279c4d5879900a6 0x203c40688150e76 0x179c33b867b102e)) (q (w 0x160447682830bd2 0x26242d7896d00a2 0x8b415b812d0b6e 0x1e7a029c23108a2) (w 0x2a0c06784fd0a06 0x176e4a385db07bb 0xbd4565838b1321 0x58407482c503a6))) (q (q (w 0x17a411988c9045a 0x176c571898c928f 0x131425f83f7128e 0x279c40b876708be) (w 0x1e6440689ab101e 0x17c1ef8c83102a 0x257c2c0806900c6 0x14c48f893500a2)) (q (w 0x16bc4b685b71312 0x114411682b7025a 0x2642029c8ed0462 0x82c0e98acb0d86) (w 0x17a411988c900a6 0x1cec49a85810506 0x16dc4c48c83102e 0x4b42d7896d11da)))) (q (q (q (w 0x8c4228822d056e 0x107402f8a8a80a7 0x16041ef805307ea 0x203c4f3805112be) (w 0x20543cc880d1356 0x25b42db89891906 0x8b415b812d0b5e 0x146476823108a2)) (q (w 0x24d409685bf19cd 0xba2028c05108a2 0xe1c4ff40538422 0x229426482f880c7) (w 0x8fc1218548825b 0x114436789348467 0x39c0c189b288bf 0x247c483832b10b6))) (q (q (w 0x2a6418a83210706 0x19b422889350bce 0x176e22f8989131a 0x264422886c91269) (w 0x33622edc5db0bd3 0x1b0e2c481db036a 0x2972464c3b30f21 0x6cc106494787be)) (q (w 0x2a2e286899e94bb 0x1342035cc0900d5 0x25e2571c3ff01da 0x2e0e4d580511516) (w 0x337c65e8cd712d9 0x1444bc895f0b2a 0xad415b8647096e 0x179c11685db11da)))))))) (q (q (q (q (q (q (q (w 0x2fae22885e50462 0x1154604c3ad0a49 0x19b435986b508ae 0x241a65ec5e70bd6) (w 0x1ccc10281b50646 0x32f448f8b8303b6 0x160402889790506 0xadc5f585c312da)) (q (w 0x8c4228822d03ee 0x179c2f5866d0d66 0x2e0e5c1877c80a3 0xf0c1a989d51319) (w 0xa0c2f281831706 0x26361c18451126a 0x1acc4c6805110b5 0x179c2f5866d0d6a))) (q (q (w 0x179c54586b880a3 0x24d40288ce6931b 0x2b6c673405188a2 0x7dc15b863500a2) (w 0x114449a8231045a 0x1b444c2405197d6 0x23b422f89890ba2 0x2fac228893500a2)) (q (w 0x76c09687da80a3 0x203451688170ece 0x8b63648990825b 0x146228893500a2) (w 0x8c64af85c512d9 0x1ad215bc5950cc5 0x24d222fcbbf1812 0x26143edc4510da2)))) (q (q (q (w 0x179c02886491517 0x6b41724b838bca 0x2e0c2e88a8a977f 0x151c551841a97d7) (w 0x2fae5f588ec9547 0xeb448f81db19a9 0x1ad4359850d0a4a 0x11542f385eb0cda)) (q (w 0x25b456d8beb08ae 0x26142db89790b86 0x114449a822d1706 0x1e64210422d8fb6) (w 0x25b44af8c83102a 0x208c2d785b911da 0x128c324822d1312 0x1442f285e70c96))) (q (q (w 0x208e0638acc88a3 0x241c33d880f13ce 0x8b44c4895f1972 0x17ac33a86e495b7) (w 0x2b6c4b646e58bce 0x19242c085d30b8e 0x25b602885e50bce 0x2b6e032818118cd)) (q (w 0x226a41bc4b7106e 0x26341c183a1156e 0x1c2c4d5883712be 0x19ec40b880d0ece) (w 0x14432485810c96 0x8b44c485e50bce 0x1b9448f896d11da 0x2624670845112f2))))) (q (q (q (q (w 0x216c4c28935045a 0x1b96537856a88a3 0x20de0db83e70a95 0x216e0ee83ff1149) (w 0x8b44c486cf08a1 0x3941d944518fb6 0x13fc4ff47db81ba 0x179c2f5845e92bf)) (q (w 0x264433a845708aa 0x115e0208c1c88ab 0x15fa22fc33d0241 0x1cac0f2496d8cee) (w 0xe844df889a83cb 0x8b467349918706 0x17a43528454956f 0x24d655b893488ab))) (q (q (w 0x28ea55bc51517cd 0x2e0e406851501d6 0x241e4838cb91269 0x8c25f5c0ed1505) (w 0x25e416e898d036a 0x2cac66d864906a6 0x179c2f58991031a 0xaf422880510bca)) (q (w 0x26ac40b86eb0ece 0x23b45c1889b101a 0x8b44c489070cf6 0x2a2c2f48455123e) (w 0x15a2118c5db126a 0x2e52228c26304d6 0x1cec16e82050576 0x7e416e44558dd6)))) (q (q (q (w 0x19244c245e994b2 0x1442f285e70b4a 0x8b44c482310b02 0x40a028c5db11da) (w 0x82a116c05d01ca 0x10040208231808e 0x132c0228cac8bb7 0x19ec40689ab1716)) (q (w 0x6dc10645e58db2 0x232464341b7803e 0xecc1ff84d08bcf 0xd043a945eb8fb6) (w 0xf8c5b984be8683 0x88c39e88029137 0x122c2f942238bc6 0x23040fc8aed114a))) (q (q (w 0x2d4c3fa87fd1676 0x1e7c2478a468e7b 0x26ac0038a830446 0x19cc522448f945a) (w 0x19dc59e48a58c3a 0x23b60348bec9193 0xecc268805d0461 0x178411142318fb6)) (q (w 0x2e4426e8b6a8447 0xf7c53f83fb11a6 0x203c3ec89e70842 0x122406288150f32) (w 0x234e1f184be89bb 0x247e52489078896 0x47c0b085df18d9 0x2d143a1493583b6)))))) (q (q (q (q (q (w 0x10040b0878d03f6 0xf9c22b8935176e 0x26f460c846507be 0x1c2c3b384c3098a) (w 0x203c3ec89e7102e 0x30742448781145a 0x20344d580e7099e 0x13745db47818cf6)) (q (w 0x137605d80c50912 0x24ea4bcca83195d 0x130a4c2c925060a 0x19ec40789e709f6) (w 0x26361b88c6a9313 0x137c2a58b431005 0x203c3ec880d097a 0xd0416349918172))) (q (q (w 0xc1443843418ca6 0x2e745964a8b90de 0x2cd449e82c9035a 0x248259ec911111e) (w 0x128c1e4802d0c8a 0x14cc0c589d50d96 0x2c744468917124e 0x2a2c26c8b3d060a)) (q (w 0x26441a088030d06 0x14fc16b8679131a 0x20543e688170e76 0x132c1fa8b8b01ae) (w 0x2e433d880d1356 0x30c07e80ff130a 0x226c36f848f1312 0x3ec29b88ed106e)))) (q (q (q (w 0x279c40686cf05ae 0x20543cc880f0fb2 0x38407280dd0cf6 0x288c49e48ed9716) (w 0x264618289269313 0x26345458989139a 0x1404545c4f90d82 0x203c4f384c30d9e)) (q (w 0x2cf636789850cf6 0x824106825b03cd 0x29fc643853296a7 0x203c4f386cf1516) (w 0x26ac26588150f9a 0x1f6c3c880fd0186 0x23b459e80c5101a 0x261433d8b8b01ca))) (q (q (w 0x14ac28448ed8d9e 0x306424780dd1517 0x216c47682d70986 0x226c41b880d145a) (w 0x203c4f387d90a6e 0x143c2474b3d8cf6 0x20dc44d8b3d0176 0x279c16b853710b6)) (q (w 0x2034516880f0fb2 0x2922247c8ed0cf6 0x14442848b3d8fb6 0x203c4f384c30a56) (w 0x2dce49985098cf6 0x2dcc28483051239 0x203c4f384c507ce 0x11c1044b738cf6))))) (q (q (q (q (w 0x39402e84d11707 0x1cac07f8b52972b 0x2e5426e86d709a2 0x20344d588170e76) (w 0x2cd25cec0bb018a 0x19e449d8b35931a 0x6b406180b901f6 0x123c3678b73173a)) (q (w 0x249a5f6c67b11da 0x144c28a8b1d0d6e 0x2634174865f0cca 0x249258ec50d060a) (w 0x2fb458e8c09860a 0x2e40618b9d035a 0x1b3c476848f16e6 0xc14494448f8cf6))) (q (q (w 0x27d41c948ed8852 0x1ab422582c30eea 0x226c17b86d704d6 0x216c096811f0bd6) (w 0x205c3b3853703b6 0x28b440787d913ce 0x39c2678c1d0912 0x31433d880d1356)) (q (w 0xe4a096c7810176 0x226c37e85190eea 0x82c0d880d904ba 0xfec17c86550586) (w 0x76463d805d172a 0x1cec3b3812d09ba 0x203c3ec89e7102e 0x133c60e84890f02)))) (q (q (q (w 0x19ec40689ab01ce 0x6b41b78ab281b3 0x2d14499887b1006 0x30c06c85e30bc2) (w 0x23b424787810172 0x19ec407880d0fb2 0xc1446f40d98d9e 0x4b606c88dd0d9e)) (q (w 0x5d40b5845f0db9 0xecc03680db058a 0x115c22587130de2 0x306423283df07ce) (w 0x130c26289b9137a 0x39c2678c1d0912 0x226c287844a82d7 0x23ac47085370bd6))) (q (q (w 0x39c2678c1d0912 0xe84585445f9356 0x14542128889091f 0x117c47488f30a1a) (w 0x133c0b580c50176 0x1f644d5812d01ce 0x20543b3870b13ce 0x19ec40b880f101a)) (q (w 0x36447088eb11be 0x1b0449e40d98d9e 0xa410481d3165a 0x1cec1fc87830046) (w 0x39406e80d7102e 0x20344d584cb079a 0x279c26184c508ca 0x39c488867b101e))))))) (q (q (q (q (q (q (w 0x4b65c580e1111e 0x200c0df821d058d 0x1cac39284df16a6 0x1da403483f717ae) (w 0x1f6c3c186d70dbe 0xf3407280dd01ce 0xb1e23289ab0996 0x16cc22fc1d30af5)) (q (w 0x8c014892d0412 0x19dc29d82c707c2 0x26ac26583f51262 0x39c4888933125e) (w 0x2444164812c89bb 0x130c26284dd01ce 0x1cec5c5880f13ce 0xb5c33d880d102e))) (q (q (w 0x24843638926825b 0x83226ec91910de 0x8c0148b570782 0xf061e683f90f06) (w 0x39c0038223058d 0x132c1e680e501ba 0x60c5ab42c79356 0x119409683c1058e)) (q (w 0x1c2c16b84c3098a 0x203c4f388170e76 0x19ec40689ab0996 0x4b65c580e501ba) (w 0x26ac26583cd1491 0x117429943c1901a 0x1b7625f87830a33 0x2d4c1fc83fd0782)))) (q (q (q (w 0x1cec33c8b35035a 0x1f3440789e7102e 0x88c36b872b102a 0x26ac26583cd000e) (w 0xf0616b867b101a 0x6fc105821b03cd 0x24ea10dcb530dfe 0x3fc3ed86cf0782)) (q (w 0x2e406180c501fa 0x39c06c80fb025a 0xf345c580e501ba 0x19ec40689ab0996) (w 0x275c3608990825b 0x2e2c07383c189f2 0x19ec40789e70986 0xb1c1fc87828de3))) (q (q (w 0x132c1e680e501ba 0x3022163c4651356 0x1bc65c580e70de2 0x203c4f383c10db9) (w 0x86c1fc88150f9a 0x1b5c39586df0e4a 0xb5c40b873b079a 0x19ec40689ab0996)) (q (w 0x31407e80ff130a 0x39409683b50de2 0x3645c580e701ba 0x2dec242844a825b) (w 0x1f6c00387830446 0x132406e80e70796 0xf042958b568783 0x1e6440680d905ae))))) (q (q (q (q (w 0x8b40968c19102a 0x131423288170e16 0x19ec40789e70986 0x203c4f384c31516) (w 0x24f21e0c12d0cf6 0x2e34488888f1012 0x4b428685130d9e 0x1372378c0e101ce)) (q (w 0x144c3658985060a 0x4b406c86f1076a 0x1bc61e080e70186 0x8c41d986ff1729) (w 0x14a409642318e4e 0xdf434588828dfb 0x200a389c9f917d2 0x1c9410d47278d12))) (q (q (w 0x1e0636b86df0e56 0x24da476c52f0209 0x10e42e289858d96 0x1bfc104499180b2) (w 0x2edc39281db199e 0x264447649f58dbe 0x24cc22583db125a 0x12241fa870b125e)) (q (w 0x1bc4489823109a2 0x26ac1e080c50176 0x36440b873b101a 0x1bf425f83d905ae) (w 0x143c33d880f13ce 0x3ec33c84d9025a 0x2d0c5ca42318d9e 0x26ac40b873b18f6)))) (q (q (q (w 0x1bfc10546fd901a 0x1b2c26e46ff8412 0xe4a26ec305124a 0x1954161856904d6) (w 0x1dd40ed82f905ee 0x137437e86d7176e 0x28b440b876716b6 0xed440689ab09a2)) (q (w 0x23b226ec9130172 0x144c28a84dd00d2 0x1bc426884890462 0xf0406180c50176) (w 0x203438589ab025a 0x4b606c867b102e 0x8c601184130f05 0x3941188183020d))) (q (q (w 0x3645c584cb01ba 0x26ac40b870b11c2 0x130c2628465101a 0x4b433d880f13ce) (w 0x8c20987848783 0x137626881030912 0x14242958023020d 0x131426188170e16)) (q (w 0x142633d880f13ce 0x4b447588e10782 0x39c18288dc8783 0x133c60c84dc8de3) (w 0x137626184c508ca 0x23841e088df0de2 0x205c38580d911d6 0x20344d5880f13ce)))))) (q (q (w 0x237a1e0c12d0cf6 0x4b437886fd8d9e 0x1bf609686fc8de3 0x279435c8bf70791) (w 0xe841b786c71896 0x23cc1b7c0510316 0x1bf428a84251112 0x21ac37884cf0a1a)) (w 0x20344d583c10186 0x4b445388e70cf6 0xd981b2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3456759802112509794809503356645026060241616900),(3,1805979735667294212),(7,1053962173398220933),(8,549711270910478348705445650567),(10,1053962173398220935),(12,1053962173398220947),(13,810728206269186100),(22,71637415128356456089854150),(23,66800826099900788803485832),(26,70126110225834137407889544),(37,72241878047170969931948228),(40,235),(41,6936791021115759992980),(49,17614096554156082120668585983862038572),(53,178283313818643190094904737796),(61,277323052425788736680180654084),(62,2941237),(65,77078356124919273377595554),(77,136904701436071),(79,20871626774),(80,423372453524709407),(82,626470203840285489743847989396),(84,71636529450430094686429320),(87,10404368998033204142103),(88,15975105562108967944211),(89,100067639189659),(91,63475173286816934754680979),(96,10330415389101976133654),(103,163423802254450952530827460612),(106,1396220891536605206),(108,815243899651817497),(109,1396149973036507155),(111,11437274089914821238809),(113,10330424401798990340103),(119,163424406791147737239764647940),(138,9408947493956987871391),(141,2150128559605231334346751075393563),(143,13208364209366676987945),(146,1270082716897075218),(155,9224480046622554079378),(166,67405731727066671241920652),(176,170427993604115),(181,4783975407861244568791948342761576232388861972),(185,86871619674145),(205,8781695141208258961583),(206,75564874335441879613825181),(207,196269604307017),(208,20737392660),(209,1148554810352263394),(219,89464348029139843910115333),(222,262463237744553761983627837444),(223,10773348927599370608644),(229,810742502202318980),(230,3186971),(231,1026915284316102788),(232,1026919682631049348),(241,7261830578286269596025549368918022),(242,14462706746241732370438),(243,10847144912193109417990),(245,131953609678902),(246,77077581330140232613699719),(248,9187519006128649724039),(249,819750800968704134),(250,1035923583082487942),(259,9335174030108285902912),(269,3300910509964962717898521519793856967237222404),(272,22818824389),(273,15238812103562534223890),(274,1806001728584532012),(278,1261030437329993735),(279,864795044384989340),(280,247610980067397176060280905734),(281,13134550210374361653293),(288,33853944744784538091667493),(297,318541185977412686956187226029941211709588),(298,1067459227310989472),(304,886458763716739078921877053478),(311,130870278536229392593764366),(318,1396185707164516383),(322,14905446628855839596585),(337,8633945523490613698722),(347,3800484193328966434857),(355,4605506795101000488792975430471396076875341828),(360,981885336094474395),(362,34154847944022551831978004),(381,2582823423736159715350),(412,1396149423549374502),(416,8377635450273033844062937831333906),(418,124826092160020613624643610),(422,5152281742740121736583994464714894),(423,1639370194458083372),(432,106115557138606),(433,8633945525139679756445),(435,8633927506343123763357),(438,136904768807128),(439,42374274382317557818377342878297088157),(444,3481969),(445,1148557009375109293),(458,8633945526239057166495),(459,9408893426020367302818),(462,13208364209916567396422),(466,9408893424920318804130),(473,1842008532686258180),(475,8560262138234817019975),(479,6896645738468202290431507240820884),(487,216060880781411),(488,887298196832829572),(489,896305396087570564),(490,14631461010),(491,15436906723),(494,17614157401381870244437316511660556292),(500,11953940561512800755716),(504,112163609419908),(505,125358017388676),(512,12027736546106405347334),(516,1535784104560762918),(517,113263121064070),(518,126457663250566),(528,12101519019901194674201),(532,1491011),(541,59490174161313986950119928488872411177),(544,12396716470724299653136),(549,15053020595190753755202),(552,13208337187768711503919),(554,589409937122046760968407870430560546791460),(555,1540261310808268807),(556,119860593524899),(559,9076843046387410583591),(573,22953058374),(583,9408979015306088816799),(584,72846562344937563495145669),(589,66499000599473590939918484),(594,1477237857684365380),(602,69288565126371709874699922422316285972),(605,1144046262788145326),(608,186930197921812),(611,27807802878564067291856908),(614,131954281275456),(622,6937425968304303876740808297332756),(624,1585317101982449691),(625,8006697660043565269044),(626,65974992961560),(627,15385134048311526514714),(635,9408830389920510238877),(644,36573917221512751438045204),(652,12986931216839199989792),(657,131953475461172),(659,1535741218305245192),(668,222108194734179),(670,1080994217999302828),(695,36573843420999817516859428),(696,463926291855605782),(697,131404995559591),(700,1071984270166769830),(702,77077913371520365246292130),(749,6612798422729536300421297610293289),(754,299612925046594095316922966020),(755,252564251418715710793019604996),(756,6288309566936781686715703032684585),(757,123625283092449297627758596),(760,1639371844329504812),(761,13503584177088541343790),(771,69823686418461),(772,13503584176538181550126),(773,623994323983129723818510745796),(774,3984965149814021496868),(779,13503521126143398363182),(780,1612345298226061350),(781,1396151622304055327),(792,1080995317645164718),(793,72846562326915467196104877),(795,7261835529744121302002566739337252),(811,235303676428338),(817,31435871794173687508795433),(819,70126147096801536703266948),(830,139101979844796),(836,1819523526945357882),(860,140203706269886),(861,1035927980457377815),(863,139095536541757),(865,38387195256937462955900969),(867,9408979020804116619421),(873,315282213841453078),(874,315282212633387028),(875,1769950938648330244),(876,548888),(877,2810165),(878,479174066842975936381533032488651714510852),(879,1823994134176776196),(880,1878141249326121028),(881,9224412492627606724791),(882,3991977687542609296293890848450006720660520964),(883,3800452657685006196758),(884,1121531562716373145),(885,3547445),(886,881506399244266231986032812052),(890,1112492474201571476),(892,3547409),(893,886396201694690895436865437737),(895,6004316231099598000573751083728900),(896,57429843203460139597349006),(900,3514649),(901,3547417),(902,31133566412661804285370376),(905,76473450452714096398680092),(906,77076142159802075190575246),(907,3547421),(908,3547423),(912,3219749),(913,3252517),(915,124836496411929454764834866),(916,3186983),(918,3252519),(920,3350823),(923,3481897),(925,3547433),(926,555400308323666172760917676041713052164137),(927,2271892346101135253292025345753104),(928,1148555905367113890),(929,14499618272979467206722),(930,1819512527466643500),(931,1842030525603495980),(932,14794766178158820032578),(933,277330607695589446404865884176),(936,14942340130748496445506),(937,15237560095721850101786),(939,11400556238304780271652),(942,980486596373007170792585642030),(943,15238848140609112014898),(947,3547447),(948,224307217989731),(953,3350845),(955,311992928795602618697247981598),(956,3350847),(957,756685010740740136),(959,3547457),(960,3300651863796856685990537217635618789364121604),(961,247610980104290664207699984388),(962,2150183033198643116711202311913476),(963,1148557009375305916),(964,3318085),(967,3252551),(969,9408924972659309617328),(971,3481929),(972,3514697),(973,8412697195593711370340),(974,229256362475570),(975,14610298737421724516418),(976,237502699683890),(977,1801509128435875898),(978,1837537925454839866),(979,1396185707433091110),(983,71335183677961896854094021),(984,1535779156154515488),(986,3481957),(988,1148553160883462334),(991,31435871654545605177688086),(993,864771401797632064),(994,138548264091780),(995,1143994578694602878),(998,3514721),(999,1080983771162443888),(1000,819735405523927094),(1001,981897982155882520),(1002,107598382910851808959569961),(1004,3416421),(1005,1842008533156159492),(1008,14093884489946221756467),(1010,24092852246),(1012,112163609419941),(1019,14462814868921438027822),(1020,11363649242107861958661),(1021,126034354072493372836585513),(1023,6896281739058151410905390025973766),(1024,75564874335441879278280861),(1025,227057339220018),(1026,1026930674324283433),(1027,51177427936563469212387987541813526534),(1028,1148557008100057247),(1029,1117012568181407864),(1032,99510097608728),(1036,1396151622304153631),(1037,1544768760739938326),(1038,5132046386041928847735396098187420),(1039,9335178533160573698252),(1040,1035937877538168884),(1041,1531279403542552601),(1042,3383679),(1043,631425893670432554441829171358),(1046,9335097462319832539309),(1051,13134550210374361489413),(1057,423355958836772884),(1063,22817562677),(1064,8855473082259450224692),(1069,13208413748962577948679),(1075,9335178533710396399773),(1081,1085497268139319472),(1090,1139543210634780829),(1096,711649014467035166),(1101,13135613061535890161741),(1106,1148557009375518942),(1108,9408924951217557463185),(1110,1148554810352263390),(1112,1121527164670107874),(1115,1144039663100477509),(1116,1148555360644874430),(1118,9076883578782177681577),(1120,544994935452770340),(1122,86441664383096057816621070),(1124,9408979020804251173047),(1125,140204712763580),(1127,631425893486019173392735183010),(1129,186923755470925),(1131,13208364209916567396425),(1137,8855464075059792781364),(1150,9372026978707803414633),(1155,1010261834662702205569900068930),(1162,8855464076159304409142),(1167,123322977864099390194040898),(1173,9371972920119112179817),(1178,3992255357787822697983132766719908444970729476),(1183,1062977070777794597),(1185,8412616116501197168692),(1186,8892393620597305114799),(1187,107598235332395619991330857),(1189,12101573076290862874632),(1191,1116972980930379896),(1193,37385341706262),(1195,3394507171931082620936),(1199,262471399174571908733356851244),(1206,8781690634857772146854),(1212,32040039443471534716403716),(1218,131954281226304),(1220,76472675522808372297449536),(1222,1139514621720789020),(1231,188023401332809),(1232,22952075343),(1233,8855473083358559150134),(1234,6383316631413488566420),(1235,188021186224153),(1236,1387141674270367769),(1237,3383639),(1238,2810185),(1239,3383607),(1240,18740379517029239962648584),(1241,2287643992258695602198),(1242,257506036793989633953746812936),(1243,28318010464902690997973752619012672195767316824068),(1244,1261038134381191188),(1245,414348759582031892),(1246,1261038133911388168),(1247,1396149973036736543),(1248,140204713017564),(1249,188021186420767),(1250,84120693014568),(1251,1062970470419120180),(1252,1067452075250319412),(1253,99516070494248),(1254,140204712886460),(1255,2810197),(1256,423388947205881876),(1257,1085498367650930864),(1258,140204713017532),(1259,1148557007965921461),(1260,23018897428),(1261,51681744683028),(1262,99516070953000),(1263,9335106449725394895010),(1264,2941271),(1265,5132046388158065644493244875423901),(1266,5132029043999939549621778342191249),(1267,3416405),(1268,7121168378863580069916),(1269,3468402261008142565396),(1270,8596867351469420511256),(1271,8597047484457519939624),(1272,35187996295192),(1273,702645658804617244),(1274,221502997016559089918075834167429225614762821153767428),(1275,1387138925356941332),(1276,1139543212245614780),(1277,139104060145843),(1278,84116934918184),(1279,262470492037476332793191841836),(1280,77077913407565104177053858),(1281,9408924974860010389679),(1282,1139548159443738805),(1283,139104999931965),(1284,27984953364),(1285,1139548159443640477),(1286,76473192157747075364536482),(1287,1035953266741813289),(1288,3416373),(1289,92919001186358),(1290,1139543210634739869),(1291,2793781),(1292,1535756613347213332),(1293,306273915075067924),(1294,306275014788022292),(1295,76473745654667421699965096),(1296,3837377684774584614932),(1297,1148557007965823133),(1298,140204444549336),(1299,8560262111291681079320),(1300,3514709),(1301,139100838273117),(1302,3383655),(1303,7564052382712339865754),(1304,9335137999664684245200),(1305,139104999669853),(1306,1040450824827363480),(1307,15237506058024618049606),(1308,9335137996364538290345),(1309,27716730902),(1310,136892821962776),(1311,462838519510496423441706004650627793494037),(1312,76774132205442189797539982),(1313,28790472774),(1314,1148557009711120606),(1315,56826647010267201814008213775407169540),(1316,1837526928325197890),(1317,9335106447525834768546),(1318,1387141674270367780),(1319,1080973869852729385),(1320,22952271942),(1321,3837377681476855341064),(1322,9335097462319832735940),(1323,9335097462319832735908),(1324,1396149973036736550),(1325,9335106447525364908189),(1326,89464347812967061796225029),(1327,3514711),(1328,2810167),(1329,89464348029142593159110694),(1330,89464680070542517336350758),(1331,22817447965),(1332,107598124629397786098835497),(1333,1026930679088717888),(1334,869299193498804257),(1335,2150190453584585897409895756611588),(1336,1085498367650955437),(1337,623994626362167588914137268428),(1338,100067437764742),(1339,8634058124478226407589),(1340,423368604898344982),(1341,89464679944432381115809817),(1342,1950076232515354632),(1343,186923755470921),(1344,98966515687445),(1345,1787965337157812228),(1346,69825162952724),(1347,1531279404817391621),(1348,869298093920936096),(1350,67102393593621030745907350),(1351,10330361346455935041553),(1352,1026930678283411508),(1353,1026930678417629238),(1354,8634116660276118233255),(1355,12101573059248231096328),(1356,1148557009711120574),(1357,1387138925356941337),(1358,881489781753121847771413585988),(1359,1783483730447679532),(1360,139653278539876),(1361,267426484283635819374929559620),(1362,7748766872050519959116362566647870),(1363,62870636590033324993511560),(1364,15827774833589406449732),(1365,1035937876733272169),(1366,1387137825643986969),(1367,819740897712480277),(1368,22079373332),(1370,9335097462319832473764),(1371,22951682079),(1372,105563585519641),(1373,2793753),(1374,22817644612),(1375,1751936540138848260),(1376,11437553313091718209561),(1377,27985149972),(1378,138555176689728),(1379,84634105653533006538915848),(1380,1121523316177813670),(1381,631419243840446821342454792354),(1382,186923755315220),(1383,51683220701204),(1384,12544812900801583775764),(1385,31435871794173687307223060),(1386,12654934849062871531528),(1387,126043061030288249131016229),(1388,463921344053166100),(1389,1261038134985170961),(1390,12581165904211053658180),(1391,3481959),(1392,12544812889798481444884),(1393,188023401013255),(1394,1139548160853319868),(1395,9408884439714182512806),(1396,1080989263015518249),(1397,1080963976731164695),(1398,13208364209916567396390),(1399,3837251568591855321096),(1400,8892393620597372199057),(1401,1148557009710989502),(1402,77077913385045457242562722),(1403,77078097884006443725979810),(1404,138550680207383),(1405,9335115476717939490980),(1406,631423777607526361175199858847),(1407,138553767559237),(1408,8633945523490613641361),(1409,13134550210374361751588),(1410,77078245219249011094184093),(1411,9335137996364538290321),(1412,9335178530949804883988),(1414,423388946198896660),(1415,9150454357554480742416),(1416,8412584580857035210768),(1417,186923352334356),(1418,1396149973036482579),(1419,1117018059497611305),(1420,22817759300),(1421,15385134052158273372197),(1423,76473782543651419803058348),(1424,66527433555988),(1425,1026940575633997924),(1426,981897982156210240),(1427,131957436235919),(1428,1144034165945630846),(1429,9408708775685859311775),(1430,9408663734191356371094),(1431,11437260579116744433689),(1432,869298093987987519),(1433,22817767491),(1435,138542089404440),(1436,107598382910851807147368453),(1437,1639371844329504817),(1438,32039965665502439602839556),(1439,76776124724056065315946617),(1440,7084369445411642212375),(1442,1603340298196131876),(1443,1139542110049312935),(1444,1396146124343336982),(1445,5050916748534422440199289138839616),(1446,9408924974859943542960),(1447,9408708775685859303581),(1448,13208337187768711176199),(1449,6004321182859828938078344638955526),(1450,9334921795542864658580),(1451,1261030437799796741),(1452,9371702663459204046949),(1453,106115557138460),(1454,139102919237789),(1455,1396220891536703526),(1456,96114251792847536963043358),(1457,13134568226422474448964),(1458,626468388717372965990725599380),(1459,386605299826227137133964494015745254096900),(1460,13134550210374026240036),(1461,2150158270771006118223683948429316),(1462,42041724006838508032711102438137127057),(1463,9335043396581295685780),(1464,33853944681723146380099628),(1466,1261038135790534681),(1467,1148556456263868446),(1468,139104999932013),(1470,108312969494662),(1471,89464347758918367367462917),(1472,188023401160726),(1473,89464347894028006462652423),(1474,93693780387184392930508809),(1475,15680200863405396246536),(1476,13134824933800324931652),(1477,66527433572374),(1478,16913006713),(1479,7121262964898364047376),(1480,1603340298196131908),(1481,1148557009375166637),(1483,5172623588276476220650027312472221),(1484,74357830281905344559374511),(1485,77078245480481981489201327),(1487,9335169515514481582200),(1488,9408978994412616089624),(1489,8892199942722308792465),(1490,13208332683068297371689),(1491,16913399929),(1492,42041825436218292447837640288003129506),(1493,9150670547930928717944),(1494,1139543212245352635),(1495,19949305399692064763060228),(1496,626473226634512921529914081442),(1497,36573991008492343938850841),(1498,9261373541367982907558),(1499,252563344724350999821138575364),(1500,2941239),(1501,1139543210634682525),(1502,8892384591956164354210),(1503,1387199398966370324),(1504,8228243265655498014744),(1505,609136625549358428175966994566),(1506,1261043631872221192),(1507,16913399873),(1508,16913400000),(1509,77078245493997728710770894),(1510,9335178501271581335606),(1511,42374132435165730415674679977227575441),(1512,9408965512754818834591),(1513,9224480046622755741874),(1514,23958618180),(1516,11437445232199360462895),(1517,11437445226701466550279),(1518,3456759802610970310560007358970267057571020804),(1519,1035913682980986908),(1520,1842008535035191302),(1521,9408961004756541432034),(1522,122608969900183),(1523,188022797033503),(1524,1139548160853319900),(1525,14647012062338903851012),(1527,8892375604549595537584),(1528,8855464068462723014696),(1529,227056064118857),(1530,131951596871704),(1532,7383678542890939560975766636560425),(1533,8892375604550803300525),(1534,423388946198945812),(1535,463926293265350729),(1536,1062977070912282788),(1537,1121526065091354820),(1538,136905171460325),(1539,227055459819545),(1540,138551418593334),(1541,12654961887705280823366),(1542,12654934865557425012774),(1543,1148557009912316094),(1544,3837386693623442341908),(1545,27716534294),(1546,3984965149814424109076),(1547,13134590746619634556964),(1548,186923352809492),(1549,1148557009912447198),(1550,188021186420761),(1551,1261043631469543444),(1552,136905774579814),(1553,1144046262788145329),(1554,423368603690278932),(1555,306277763567206420),(1556,270245118056046612),(1557,32989040255005),(1558,1148550411030347951),(1559,77077212210581484134981782),(1560,188025012019279),(1561,423368603690311705),(1562,9408884439714182586569),(1563,1148555360108077278),(1564,1387144422915194909),(1565,139654083887169),(1566,1139540462862344349),(1567,1148557007965921437),(1568,77078356106897178957824162),(1569,9408911461862038323398),(1570,1148548760756273311),(1571,1148550410023714975),(1572,1139548160517480621),(1573,1148557008569901229),(1574,17047617601),(1575,267426484283635801780595769380),(1576,9408924972660920205478),(1577,76473782453559625508921365),(1578,9408979023553700946079),(1579,4501446939737518915604),(1580,15348159470078624301064),(1581,887308094182588581),(1582,136905372786904),(1583,136904701681880),(1584,76473450322097063291232388),(1585,9335137996365948010660),(1586,71335183677961894706446504),(1588,9335137999664684048585),(1590,262470492037476332790507159556),(1591,9335047910074916995096),(1592,8707908163813707849909),(1593,229265019519026),(1594,76473782516625421978943650),(1595,1139540463332106397),(1596,140204712624221),(1597,207261633232903),(1598,1878068121399910453),(1599,1387141674270367764),(1600,1148557009375502556),(1601,206716307021865),(1602,1044962122512498852),(1603,12027736547755672788998),(1604,1387212592770359321),(1605,1148557009174192318),(1606,122105418783589787157012521),(1607,1072180899670766655730818007062),(1608,13135149190774271000612),(1609,10330361346455935025169),(1610,1148557009375518910),(1611,15680227915793647288358),(1612,1148555359436914878),(1613,10330307299411780313096),(1614,93701159728911094554992664),(1615,1139540461788561564),(1616,11363649242107862130708),(1617,762617007808613081687085219860),(1618,8744747577974843482260),(1619,589330189420618157237992784041),(1620,30226798274494133749325845),(1621,423374101181308948),(1623,1783483732930953282),(1624,5172633493308538258687149508755618),(1625,2150158270770895451292580360273924),(1626,9224394458436411547802),(1627,1396149973036736537),(1629,8707908163813707972808),(1631,74357830308926942525276326),(1632,2150187984958800258232302042628102),(1633,31435871654545605177688095),(1634,995352147396837396),(1635,11437445230550093045801),(1636,544992735690924057),(1637,1261037034399776776),(1638,1950072384023330824),(1639,89464348038150891925479432),(1640,89767428043307229095829545),(1641,197369250168905),(1643,3837386693624717713449),(1645,1148555359906750654),(1646,544992735825158169),(1649,71335183677961894102401192),(1650,188022797033491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba096ca6f14c9 0x2bda112c35d044a 0x18e21b9cb9706e6 0xf242f689090506) (w 0x1b044878c3d192a 0x23e40c5839906ee 0xf7c4818c870916 0x291c3c88a490d9e)) (q (w 0x205c39d87db058e 0xf34072881306f2 0x241440689ab0996 0x38444580e711ee) (w 0x13ec27c84c51716 0x1404436890d09fe 0x19ec40789e70986 0xb1c2988b56858f))) (q (q (w 0x279c40b870b0986 0x2caa163c67b101e 0xddc33a8a990c82 0x10cc486890f1212) (w 0x2a4425186c10d96 0x13ec58c853307b2 0x24221e0c3990316 0x1b2c486890f192a)) (q (w 0xe6452389030d82 0x31448286cf11f2 0x132c1e680e5058e 0x23dc33d880d1356) (w 0x2e2c070888b01ce 0x10941f18abc884b 0x203c4f3853f0782 0xfd407d867909b2)))) (q (q (q (w 0x38444580e711ee 0x3f436788f91502 0x1f342658b8b058e 0x19ec40689ab102a) (w 0xff452486dc8783 0x1c941e0821b07f2 0x1f6c36b86df0e56 0xb1c06280fd01fe)) (q (w 0x279c40b873b120a 0x39c40a87cd101e 0xf345c580e501ba 0x19ec40689ab0996) (w 0x8cc367835c81fb 0x2ab41728771057e 0x2ecc0da86df0a82 0x1f6440b86eb07ce))) (q (q (w 0xf345c580e501ba 0x299c40689ab0996 0x203c4f380c7098a 0x14c408340ff8cf6) (w 0x13fc07f821b8462 0x3f406384c3098a 0x132c06e80e5079a 0x279c40b870b1716)) (q (w 0x19ec40689ab101e 0x3fe404833081fb 0x1434445890f121a 0x3ec07e85130a2a) (w 0x263a163c0d90cf2 0x14244c5889901fe 0x144c163884f018e 0x279c07e850d0a2a))))) (q (q (q (q (w 0x3ec06c867b101e 0x6e417240fd8cf2 0x1b2c47740ff86ae 0x1b0447a8c95058f) (w 0x23a436788df0732 0x131423283e7148e 0x23cc40689ab09f6 0x19ec40789e70986)) (q (w 0x222407388dd01ca 0x31c2848b8b01c2 0x36447088eb11b6 0x374072821b01fa) (w 0x11942848b8b0996 0x23ac06384c3098a 0x26ac07e88db11c2 0x203c406870b13ce))) (q (q (w 0x36606c867b102e 0x82210dc5b318a1 0xfe40ed87830052 0xfdc63643c18462) (w 0x14ec573442587c2 0xc2448844338b66 0xff40eb89fe8a83 0x1b76334830283af)) (q (w 0x1bc649d898910e1 0x1bc237ec33b1005 0x1b0428084f90d9e 0x1bc436788f88de3) (w 0x2584219897a8de3 0x86c4bf443392de 0x2e84431421b92ca 0x21b23b7c84910c2)))) (q (q (q (w 0xc6c486890f187e 0x13e406c86c10ede 0x279c26186f10a02 0x2132378c67b101e) (w 0xc6c3b745418a82 0x2dbc2f68b888ee3 0x140c63648998d46 0x2dfa476c0c909fa)) (q (w 0x17844014913803e 0x16e462849898bc6 0x4a429d8aca9323 0x2ce409e8ca5125e) (w 0x223c49885ed030e 0x26345f381db0d42 0x24ec2a088710d16 0x2e442688b3127a))) (q (q (w 0x1a860e984cb07ea 0xb92143c287153d 0xb92545c1af06ae 0xd72559c1af0476) (w 0x1f642a787fb0486 0x9c1ef87809597 0x14ec2e288208f03 0x17c2573c55b0aba)) (q (w 0x6d437682e50486 0x1f5435f87fa9617 0xc3c48c46bf897e 0x26604c806a9633) (w 0x6d415e81af136d 0x15062a088f8936f 0x2a7c0eb872d16a5 0x267c3c241d78412)))))) (q (q (q (q (q (w 0x8ec1024b1d9342 0xe2e1c582f106ba 0x16bc30e853b1885 0xfe43a88538966b) (w 0x1d443934b4387ee 0x3142393c3f71686 0xc0a5b7c97f0b5e 0xddc4884b738cea)) (q (w 0xe6c4594b7b90de 0x14433a8a990106 0xe6c45983a496ff 0xa2454f4b8980a2) (w 0x11ac1a74289851e 0xd3e5c48b72851f 0x21e2143c28d050d 0x156c0d5853b14b6))) (q (q (w 0x11ae02885f515ca 0x2e562fa85c50ab9 0xa1c12d806b0411 0x2e5e36c8a83153e) (w 0x1e025cec06b16a5 0x5223c0c3f90826 0x522132c26304ca 0x994102825f04ba)) (q (w 0x82a12fc7190e76 0x52204cc6d90132 0x1ac135826d02ce 0x2edc537820b15da) (w 0x2a0c54f8445023a 0x1cc40f341678db2 0x9961fb83f90896 0x130c26284650f05)))) (q (q (q (w 0x137c19d87a484db 0x211462088608e63 0x1a642ad4aed80a2 0x3340d989f69743) (w 0x9a613480849767 0x2e5e11d8339172d 0x14ec5258c55112d 0x2b9c5d0865b0356)) (q (w 0x2dbc0288ae50bea 0x26244764ae787ea 0x81420982ef097e 0x9bc54f48ed841a) (w 0x9be16182ed05de 0x1ff45db85f3023d 0xcfc40142ed8766 0x150c5ebc2f316df))) (q (q (w 0x4c25f6c2c303f2 0xb0c19c82f3067a 0x76c0358093050e 0x10fc2348bb713ea) (w 0x1b6454184bd0f06 0x2fde0d88a9e867b 0x994160821f0e4d 0x2472132c3db084a)) (q (w 0x21644998c3d861e 0x1092132c6d904ca 0x99415e80e91312 0x9961ed80450db2) (w 0x24ec4978c81126d 0x24bc23589369883 0x11ac4904c439276 0x2172633c919124a))))) (q (q (q (q (w 0xc3c430885508d6 0x754621cc4318ce 0x1a043438a9f04b2 0xb6c3658a831006) (w 0x13ec26180ab1952 0x6b40d782650892 0xf84209820b041a 0x205c39d86d907b2)) (q (w 0x11440789e714ce 0x26ac4cf8b8b0996 0x996367867b101a 0x21ec4998c3f1315) (w 0x2f845248449931e 0x99425f84c509f2 0x279c53386d90d9e 0xfdc5c58045101e))) (q (q (w 0x19ec40689ab0996 0x1c9c37e82de84cb 0x319e5a184250582 0x262449982bd1879) (w 0x319c2624c3d90b2 0x13ec27f8a4917c2 0x9646214c6b87ee 0x5c440182970d02)) (q (w 0x3bc0d681af05b6 0x1b5c3a6872b16a6 0xa1a621c6d90156 0x3ac40181850d0e) (w 0x1c6c3658c43057a 0x109436b8a830a66 0xf64209841107b6 0x12fc05580cd1952)))) (q (q (q (w 0x1b3c61e8c6b0986 0x1bac39d86d904ca 0x299c40a87cd102e 0x132c022880f13ce) (w 0x20344d5899f1716 0x8c452e42658cf6 0x2c7429c471b8f06 0xd7419d89891006)) (q (w 0x1e2c3c481af0ee6 0xb041f482df05c2 0x2dca000c9ab0002 0x263c499891d0736) (w 0xafc0e9825b03ae 0x2acc17082090576 0x8c438d81b31766 0x12f436780010f06))) (q (q (w 0x1bac39d80d70db2 0x203c4f38a67102e 0x20344d584cb008a 0x13ec1328b8b0cf6) (w 0x97c0f3400189fe 0xafc16d8123040a 0xcfc0a441d78e76 0x75c40187a50686)) (q (w 0x1c3c07785310e32 0x2ac36b872b1506 0x26444b441d78db2 0x2fa410d423192b2) (w 0x25d210dc4330462 0x18e410d899d167e 0x87452c828f03a6 0x200c34087a5067e))))))) (q (q (q (q (q (q (w 0x123429c81d7057a 0x1d9c4d084830916 0x1fd436f84f907ea 0x26ac26580450156) (w 0xa1c5ce41d78db2 0x1cac54182bf05b6 0x52210dc6d90dae 0x1e941a1833f0a62)) (q (w 0x14e4077821b1006 0x52636c80ab0dbe 0x1e94398833f0bd1 0x14e40a482bd1006) (w 0x29244d0848d03ae 0x2f8436f86cf0892 0x426280ab019a 0x1d9c36c84f909f6))) (q (q (w 0x205c37587190e76 0x279c533881306f2 0x26ac2658045101e 0x9945c5867b101a) (w 0x24bc58c88548003 0x24b45ca89368293 0x2b941bb887483af 0xc3c490421b972a)) (q (w 0x5240eb821b10ba 0x2be418788608463 0x1a04118825f971a 0x15940d682db1006) (w 0x5c4035820b041a 0x203436c80ef0286 0x279c53388170e76 0x2ac022867b101e)))) (q (q (q (w 0xa3e36586cf019a 0xb4c28285210f35 0x4a41a8813d02b6 0x1a2c1bb83c9177a) (w 0x25bc43b8895125e 0xd0e0288975117e 0x141413a8c450f9d 0xddc1e4869f0572)) (q (w 0x312c10d8aeb10fa 0x2e544cb43e98d16 0xd0c0eb83e912ce 0x543e243e981ae) (w 0x1ae428f800f0032 0x157421b863d095e 0x25944ca89730b8a 0x6b41f4899d15f2))) (q (q (w 0x1641028383011a 0x333c0ed8cc7030a 0x1d9c14782eb01d6 0xfd453388170e76) (w 0x2a0c38e83d90172 0x1b3c21f8bb708b6 0x117429981630d96 0x132c02280cd0f06)) (q (w 0x2ac132880d1356 0x12fc36c8b8b0986 0x20543e6880f13ce 0x36436080010cf6) (w 0x2dec572428f80a2 0xb7415d834f1242 0x96c14b82370476 0x8c40d6820903a6))))) (q (q (q (q (w 0x249a0a4c1490d16 0x218c49e8231861e 0x1ac12f81490477 0x35c077814302e2) (w 0x299c40b86eb0e76 0x1d3c33d880f13ce 0x1b2c36786d91506 0x25cc2e285588293)) (q (w 0x6b41f48965132a 0x24c2b482090a6a 0x6141c185f3011a 0x3ac0ed8cc704c2) (w 0x58c147814905d6 0x2edc29986cf0d96 0x1c7421f845b08ba 0xf6454187830ffa))) (q (q (w 0x2e405580cd17c2 0x1b6400084c3097e 0x28b440b873b0ece 0x279c53388150f9a) (w 0x26ac2658045101e 0x9945c5867b101a 0x2422000c0d90d82 0x243c480890d1902)) (q (w 0x24c3b886a08127 0x20344d5880f0fb2 0x205c39d80250412 0x1b2c2f2801f0cf6) (w 0x1b3c00086f101b2 0x526360850109f2 0x3bc3c181690a31 0x9c05586d90f02)))) (q (q (q (w 0x310449e4261808a 0x24da049c093140a 0x2422132c92f15ce 0x1dbc18d890115ce) (w 0x2d34498426584ca 0xc6c0e5428f926e 0xa3c3b781170056 0x9940d688ed0506)) (q (w 0x2ac06b80b90db2 0x9961fb80eb008a 0x243c431831b1279 0x142c23c846f04ca) (w 0x2182049c12f0126 0x24c5c6890d0636 0x1a1c26d8a9f046e 0x262440184250d02))) (q (q (w 0x74c0ea82ef02c6 0x13543b486ff0a66 0x267c209841107b6 0x1b3c3608679081e) (w 0x1c9454183b307b2 0x11436c80ab0dbe 0x132c01385e504c2 0x279c25f880d1356)) (q (w 0x1cec40a87cd101e 0x5245c5867b102e 0x24e06c80010de2 0x27d4299817b00d5) (w 0x1b643c1843f08ba 0x994365809284cb 0x9c02285e504c2 0x26ac3e684bf0996)))))) (q (q (q (q (q (w 0x2054055873b13ce 0x2e2c40b880f101a 0x437880d90cf6 0x219c48440018292) (w 0x2b94490409390da 0x2c2c366835c8293 0xecc54187f50eda 0xf9c12182c1057e)) (q (w 0x1bb417082e509fe 0x299c36c84c3098a 0x1b2c2f84261836a 0x12f43ea87fb0486) (w 0x1b645f087f509fe 0x132c5c5804504c2 0x1bac4f3880d1356 0x19ec40787d9102e))) (q (q (w 0x83439e8b5284cb 0x19d45c48454851f 0x1a721f4c93d1222 0x1046345834f16f6) (w 0x2492118c23110c5 0xaec118834f0822 0x90c0e982dd07d2 0x2fe453185ed046e)) (q (w 0x14cc64380951182 0x3bc147806b02e2 0x6d4375873b01ae 0x1b5c39587f50f22) (w 0x20204ac6d9008a 0x1c0409c808b0012 0xa7c46182350252 0xe845a788850552)))) (q (q (q (w 0x1444c8889710f2 0x141428387ce8103 0x8c643e80a502e3 0x224c147c3a11929) (w 0xce414343e992b6 0x264442b43398ade 0x126a040c3e90102 0x228c4428b290a0a)) (q (w 0x20611880811106 0x265457f899112fd 0xce40e98081133a 0x58c0c2808d065e) (w 0x321c1a984810a66 0x3ac31b82dd176e 0x19e404a82eb057a 0x35c16b853f0d82))) (q (q (w 0x20543e68a2d0ece 0x1e4405c83f514ce 0x1b64541871d17c2 0x98406680bf0d9e) (w 0x26ac2658b8b008a 0x205c39d86eb101a 0x29fc0da87d9168a 0x36413284bf07c6)) (q (w 0x433d880f13ce 0x1b3c1af40818d96 0x3ac17880af068a 0x734394877303ce) (w 0x2cec5b887ef0fea 0x1b2c11e825b008a 0x82432a86510a6e 0x940db88371672))))) (q (q (q (q (w 0x13fc28085e5003e 0x1bc400080d909f6 0x205c39d8b8b0102 0x26ac265880f0fb2) (w 0x4c204ac67b101a 0x1a1c0b380770466 0x1cf41a0811d1006 0x321c22584ad0a6e)) (q (w 0x88c0b485330906 0x1c36f8a2d01de 0x1141d987ab0f22 0x2d9449d40778db2) (w 0x2be02888f91166 0x240c484828f1115 0x2caa0b3cb55023b 0x59c486825f06c2))) (q (q (w 0x61618d890e82cf 0x964057876f02ce 0xb0c1378a9f0506 0x24c20b3c0eb0576) (w 0x24f449b8a6b1322 0x73618d811c836f 0x26544bf899112c9 0x6dc3b78185039a)) (q (w 0x2fb4105818583a6 0x150c0b388030f4a 0x203429f81ad0362 0x19ec40b873b0ece) (w 0x614104416781d6 0x58c0bd806b02ce 0x111c245848d0a66 0x14fc2008c87088a)))) (q (q (q (w 0xecc3c883f50172 0x1b3c36c80451506 0xf8c2f2807701d6 0x279c53f84bf07ce) (w 0x1f344d584cb012a 0x1c5c40787d9102a 0x2ac40b873b0e32 0x20433d880d0de2)) (q (w 0x2e2c06c86c10002 0x544ef878682cf 0x1ae424f808b0026 0x242444583a10e2a) (w 0xc6c4878051121a 0x2bc3a9876f0232 0x6b404682bb0ca6 0x15bc12c806b05e6))) (q (q (w 0x333c26d860f04d6 0x24d408f81db05da 0x3ac0b389a10e7a 0x35c05c86c100ee) (w 0x1c5c38c873b0ece 0x1f3451687d9102e 0xf8c3678a7f102a 0x12fc1f383b30bca)) (q (w 0x440789e7012a 0x20344d584cb008a 0x2ac06c86d90cf6 0x1b2c04086f11716) (w 0x19d41d28af28003 0x1a6c46689210c06 0x4e028868b17d2 0x225203bc3fb18cd)))))))) (q (q (q (q (q (q (q (w 0x4c040c9191012 0x2dcc02681f4812b 0x1ae433286250c3a 0x2bea026c6750d6e) (w 0x17d44fc8353177e 0xf6c1fd84248157 0x29141a38a00815f 0x694126865b15ee)) (q (w 0x17d42e28b950aaa 0x59e028868b15ca 0x183c312856708d5 0x128c2ad864b0a6a) (w 0x82420f8283035a 0x3bc021803d0416 0x17d434586d90992 0x224c4048916830b))) (q (q (w 0x2bc59a8976836f 0x6142688b8107ea 0x143436c8167036e 0x1340af418587b2) (w 0x2e0a026c0f5075a 0x279c35f41b78082 0x202444e41cd8fb2 0x225a111c92103cf)) (q (w 0x246a118c88d1192 0x216c1188809114a 0x7341f18caf1506 0x2d144068a2d0a1a) (w 0x19ec40787d9036a 0x1fc0a041cd8a2a 0x296c11a87cf0a0e 0x4a4593862b0942)))) (q (q (q (w 0x56c0af86bd0256 0x19d407a83ad030e 0x2334490887d113a 0x1a2c28a81cd10ba) (w 0x32c05c850d0db2 0x1fe02880bf019a 0x1344021803d0411 0x2da4469403d836e)) (q (w 0x4c4cb40438896 0x25d2009c99512de 0x1320a0c0ab012a 0x218449288a1031a) (w 0x14540a0899d1276 0x131427c83d90026 0x88a009c50d0986 0x20427c84bf030a))) (q (q (w 0x132040c50d012a 0x265444088a10322 0x20449d8861124a 0x2fc11d85150a1e) (w 0x143400980cb019a 0x4e2898a2d1356 0xb045858a830fe1 0x13141708b6907ce)) (q (w 0x2282040c1b50986 0x22040c8804d0a2a 0x24ec4308925132a 0x32c286823b00fe) (w 0x26ac0da803d0102 0x20543cc86cf0026 0x1f64000880d0e76 0x205c375880f13ce))))) (q (q (q (q (w 0x13606c86d90cf6 0x13428b851b0085 0x2d1401e808117c2 0x1b643678013036a) (w 0x1bac39d800101b2 0x203c3ec89e7102e 0x20543cc880d1356 0xe6c57940138cf6)) (q (w 0xb6440140438cea 0x2444404888e809b 0x4e365801280ff 0x2060d7835b05c9) (w 0x1dc04ac0e909a1 0x144c65787851506 0x131460c84650a22 0x26ac40789e70986))) (q (q (w 0x262440b86eb1766 0x19ec15e8c7b101a 0x5060ed8bb680ef 0x1ab42b6418585ee) (w 0x1d7a0dbc1db198e 0xbdc17a81db0d56 0x6162648184839b 0xd0a0ebc1d7125d)) (q (w 0x22544ba8b110742 0x265c247897a8447 0x75c111821b15d6 0x187466d421b81ae) (w 0x265457c897f0742 0x18e410d899d1276 0x6b40fd81f9012e 0x182404282dd14b2)))) (q (q (q (w 0x1e9410f833b067e 0xbac3b488030d02 0x17ca042c7fd057a 0x331c2b6826b0d96) (w 0x614268808503b6 0x117423384690d9e 0x116c25f83d907b6 0x144c2878caf1492)) (q (w 0x1ff437b85150a22 0x2fc5f086d71506 0x1b6403b80b90196 0x1d9c000850d01b2) (w 0x26ac40789e70df2 0x2ecc4098379145a 0x20344c488170dd6 0x4c33d82bd18f6))) (q (q (w 0x6d45cb8a6280ef 0x32bc52488d2810b 0x2fc5f08a830a22 0x31ec03b81b513ee) (w 0x4c15e8bb31312 0x203400080d90db2 0x203c4f388170dd6 0x187465f40138cf6)) (q (w 0x1ada03bc6730a76 0x107204bc6750736 0x15b202fc3fb00be 0xc24426418583b6) (w 0x260c467898e83f3 0x7e618281f88437 0x2472111c5290985 0x86e02888c70436)))))) (q (q (q (q (q (w 0x243c47b804311f1 0x8ee33085548463 0x243c47b88091115 0x8f628985150a1a) (w 0x7e4425831b1221 0x36459b823d0d9e 0x2c520fcc0130002 0x8c104423d81d2)) (q (w 0x96e0b083b30052 0x97e01380af176d 0x764130c0410dfd 0x76413084d084cb) (w 0x98639086d701da 0x1ae2137c6030395 0x15ac307865516be 0x23e2147c1db030a))) (q (q (w 0x1441cb411d823a 0x8d6028823485b3 0x296a176c0510729 0x1441b342f180a2) (w 0xcfe028860a8673 0x29ca1a0c05106c5 0x1441d2434580a2 0xd7e02889de86b7)) (q (w 0x2bf21b0c0511495 0x144007436380a2 0xd9e02889e4801f 0x2c021cac0511419) (w 0x14400a439780a2 0x660288018802b 0x2ea21d2c05116d9 0x1445d843e980a2)))) (q (q (q (w 0x104e0288bbc8823 0x2bd220fc051179d 0x14463a443380a2 0x20e0288082887f) (w 0x278a151c0510545 0x144129444780a2 0x11260288a7684a7 0x329a22ac0511961)) (q (w 0x14454a446780a2 0xa1c11c874a80a3 0x176c16187231692 0x2bc63d803d04ca) (w 0x1d9c130878d04be 0x20344d588170e76 0x1c8c1444239804e 0x31ec13285db0586))) (q (q (w 0x98412f80af0f1a 0x20344d588170e76 0x1e9c1434265804e 0x1b64541806b03fe) (w 0x6b45aa81d68513 0x75e15d82ef040a 0x200a235c2c317ad 0x11ac3d2828703ae)) (q (w 0x2a0c1d986ff00d6 0x75e36c8abf0e3e 0x5ec03582970419 0x87419d81bf0262) (w 0xbbc40187a5024a 0x1c441d981d703aa 0x1b6455f871f000e 0x13441ed84690d96))))) (q (q (q (q (w 0xecc12f87690896 0x145438b8767019e 0x428785130a22 0x1d3425e83d90172) (w 0x20344d5802704c2 0x7e433d88170e76 0x7dc07e86d90026 0x13441328238824b)) (q (w 0x1b64009812501da 0x19ec40689ab01fa 0x4287851103f2 0xc6c499412583ee) (w 0x7dc07e812510b2 0x243c2478902824b 0x200a098c88b11f2 0x1e441e7877916c2))) (q (q (w 0x2dbc39341bf8f1a 0x6fc20083db1686 0x8f4268898903aa 0x1407480ad02c2) (w 0x1b640098131024a 0x205c3b3850d01fa 0x7e433d880d1356 0x143c28985110a2a)) (q (w 0xbca056c1f70002 0x15ac2f9865504d6 0x262092c1db030a 0x132419e82f904d2) (w 0x1ac0bd86cb024a 0x112c22e83db08d2 0x144428a86f90e2e 0x33c000850f0a26)))) (q (q (q (w 0x98437b825b0ffa 0x2b8c55f871f0dfe 0x58440689ab145a 0x4c07e86d90ece) (w 0x205c39d802703b6 0x2660fb81f90cf6 0x110c2ef83c10309 0x76c0b08ae30132)) (q (w 0x1d9c07e86d9015a 0x28b44d588170e76 0x7dc0fc867b101a 0x26429484be8133) (w 0x433d880f13ce 0x203c4f3822303ee 0x2660fb80010cf6 0x1b344bb88a51305))) (q (q (w 0xb0c37e40ad931e 0x2663678098819f 0x2434430831b1275 0x7dc04c80fd0026) (w 0x6fe20084d082f7 0x236446680771185 0x8120ebc1a7117e 0x6a0fcc1ad0506)) (q (w 0xe1c3a2401b801e 0x5ec1da8b8c843b 0xc6c11840998132 0x14342898b370ede) (w 0x3f400980010a82 0x24d40df417b83ee 0x1d12002c00501d2 0xbe40d885db04ba))))))) (q (q (q (q (q (q (w 0xf442d84d10586 0x2a0c0768c7b03b2 0x32bc3a8878f000a 0x1cec3b385110a1e) (w 0x203451689ab102e 0x4c448640059906 0xf9c1f18004837f 0x203c4f38a7f097e)) (q (w 0x1b64000817b1906 0x14a404c81f701fa 0x1636781f70002 0x5ee00780190fa1) (w 0x2912111c0190f89 0x47c10d42318c52 0x203451686cd015a 0x143418d89330cf6))) (q (q (w 0x21642ef80990002 0x7dc009890501fa 0x428980051316 0x364423400183ee) (w 0x17ac22540058002 0x12fc59980bb07c6 0x1932009ca870986 0x26ac00940998c1e)) (q (w 0x2b6407880d13ce 0x213206cc0c71219 0x218a07ec8f91992 0x31ea10dc90f1992) (w 0xc944794239857a 0x121420d425d8002 0x8e45f042618912 0x9a64e78b8084cb)))) (q (q (q (w 0xd02135c3190009 0xabc35c8b4f0c4a 0x36443042978742 0x6400a801a81b3) (w 0x2c8413580d88037 0x18fc320855484d7 0x196c31283411656 0xbbe1d083730d72)) (q (w 0x143417785151111 0x21ac0c883d9114e 0x97413542ef8196 0x9ae3b389be84bb) (w 0x4c212ec25d1275 0x1dbc18c867b015a 0x279c48340ad800a 0x19ec11c880f17c2))) (q (q (w 0x10a405680c71096 0x143c590868b012e 0x143412e85150a22 0x4c618c821a815b) (w 0x2fd2056c005015a 0x2104065883f052e 0x143400288450ede 0x1b2c049421b8a2a)) (q (w 0x30c06383191202 0x2c8434580050436 0x14098825d015a 0x112c5f089fc8127) (w 0x23a41ce83e307fe 0x28b4339860f097e 0x203457986b913ce 0x222433d83a1101e))))) (q (q (q (q (w 0x3ec36c850d0002 0xc9428785110a2a 0x2b6590825d0126 0x4c600780190ef5) (w 0x272c46d82ef058d 0x203c4f384c3097e 0x86e00088e70cf6 0x86a163c18d13d1)) (q (w 0x2b60568093064a 0x2b4000832511e9 0x24a428440938126 0x97c00989ee815b) (w 0xf6402c84570872 0x3074057892d07ea 0x86e49480bb097e 0x17044f780131261))) (q (q (w 0x60441980730872 0x2bc496821b020a 0x12fc60e83d907ea 0x39c38589e71356) (w 0x244440b880f101a 0x2b405d83070cf6 0x19e4288850f09b2 0x213400088df1252)) (q (w 0xd8a009c09301fa 0xebc61640ad97a2 0x152210dc36101fb 0xebc11a425f8a6e) (w 0x24b40b3898485df 0x112c1f183db125e 0x130c25f8be107b2 0x19ec407823913ce)))) (q (q (q (w 0x144428789fd13e2 0x24a412e850d0002 0x4c07d8093127a 0x197c16588268027) (w 0x23dc063884a8127 0x2104063888a84bb 0x78e5a881e2867b 0x4a1b9c04109a1)) (q (w 0xc1c00240138d9e 0x16d464243c18612 0x3c00a82228803 0xd541ab87448447) (w 0x115e31283608887 0x11a62e385f50ab9 0x1342242c6010fa5 0x2c9c0af448b87f6))) (q (q (w 0x8d433983a70d72 0xebc617415f86c6 0x123e1d786b8891b 0x126e42e80c71211) (w 0x2a0441f80cb1091 0x240406388548a13 0x19cc1d78b9a8a33 0x57e246815e8a73)) (q (w 0x21c2245c0ed0915 0x27322a0c9d71446 0x14a400945678436 0xa6c15282348027) (w 0x16d62e982190adf 0x5ae0b580e709b9 0x223a060c0e10181 0x12d2163c2c7030e)))))) (q (q (q (q (q (w 0x2a0c16082df06aa 0x279c26283e70a6e 0xea41d182348bcb 0x17a63b7884c8747) (w 0xf061e083191221 0xf0447b830d11f1 0x27c21e0c6cf000a 0x2492304c0011992)) (q (w 0x182e186886f187e 0x17041f38a471261 0x20ca31ec92d13de 0x16403981070302) (w 0x182c496863d0872 0x132c1ec80af07ea 0x279c4d5884f098a 0x203407280dd0e16))) (q (q (w 0x2e2c0638817101e 0x140427f89f10cf6 0x430484f909f6 0x19e426c80050026) (w 0xf7c63540738782 0x1ce36780728783 0xddc1e482af17e9 0x21040c5800510c2)) (q (w 0x32744268a67107e 0x2e2c3b389e701d6 0x17a433d8817101e 0x1cc3678cdd109a) (w 0x302448640058026 0x125c24c86b280e7 0x1274292440d881a 0x2c9221ccaf31532)))) (q (q (q (w 0x44f846098a0a 0x54045460b81f6 0x1c540ad84db093e 0x104c1f181290f3e) (w 0xf245728343053e 0x21ac1bb88851152 0x236c4748a671342 0x23bc34589cb192a)) (q (w 0x9c54186cb11e6 0x1b6426184bf0172 0xe844d588a701f6 0x22e46f8889031a) (w 0x14044798c3f10d5 0x3b44f3808b09f2 0x203406b80eb01d2 0x237c33d8b8b101e))) (q (q (w 0x4c002860b0002 0x150c39888028117 0xf043ff43438766 0x121e0cc6b07ee) (w 0xd8224fc08b064a 0x31a434e864f04ea 0x2c9231ec5fb0966 0x192a320c51f0a42)) (q (w 0xda41b0856f0c4a 0x17ec34d869d08de 0xe9c1a846878d16 0x141409582528d43) (w 0x12bc2598b250c82 0x22cc03a85d3086e 0x45c109846884a7 0xb1c12984d514d6))))) (q (q (q (q (w 0x2e41ec887107ea 0x130c25f8a670996 0x203c40689e71356 0x3ac44789fd0cf6) (w 0x2e3449b8b8b01ae 0x182c00086790d96 0x127c0458013000a 0xb7c3fc83428427)) (q (w 0x119a1a1c4c505c2 0xdac17889310c4a 0x10ac1df89a11472 0x99408b82531492) (w 0x24dc2e983430172 0x24b403a86cb1882 0x223c16383f50782 0x35c07580e90996))) (q (q (w 0x2e2c37589e71356 0xaf440b880f101a 0x150447c867b0472 0x140449d88710d16) (w 0x127c459821309f2 0x1b64009860b0116 0x16367800501f6 0x9b2045caaf1095)) (q (w 0x6e416e42138052 0xd543a2423986ae 0x4a415183c884a7 0xa9432442658682) (w 0x4c21a1c5bb0c3a 0x540bd4131802a 0xefe186892682f7 0x23d4009886319ba)))) (q (q (q (w 0x1449e8001000a 0x24f400088f5064a 0x1636086cf000a 0x24044e485c70c91) (w 0xf8465940139212 0x2ec06283b28783 0x279c29b889a88cf 0x11a446a449f8fb2)) (q (w 0x2b542654541834a 0x2332356c3f90c17 0x1b3c49945418a82 0x447583190d7b) (w 0x203235fc005120a 0x19ee15e867b1312 0x19ec48e830d0d79 0x400288eb0d7e))) (q (q (w 0x2e044f086188003 0x21fc061885e800b 0x219406188408cf7 0xf8c03c84c68d7b) (w 0x190c21b40798a06 0x2b82321c6b5081a 0x2ad235fc9010812 0x3cc4a746cd8382)) (q (w 0x18842bb46f181e2 0x149e29384c48def 0x2c1237cc7bb1839 0x2ed237ec2350e82) (w 0x19cc2e085390c56 0x2aec4dc41e983d2 0xab441c4539898a 0x17066068c1c855b))))))))) (q (q (q (q (q (q (q (q (w 0x21fc33d81771375 0x147c405417790be 0x1404505887e8e2b 0x9a453f471b89f2) (w 0x1c2452f84dc84d3 0x1c763b0876513ce 0x155a0f2c3cf03c9 0x5da1e7c5f50b8e)) (q (w 0xf020bbc87f0a02 0x2b8c1d943c181d2 0x2eba38fc9a10896 0x143c1e04721804a) (w 0x267c4d08b810836 0xf721e0c48b07f2 0x107453f8261003e 0x26ac3cc8a290996))) (q (q (w 0x3a407687d70fba 0xfe460885710a96 0x2752130c3df0a6e 0x152a1eec8cb0a7a) (w 0x295c1f8441d97aa 0x1c9e4f088d68e47 0xbd2023c047176d 0x33343e047298ec2)) (q (w 0x1b7c3f985f08e57 0xffc0f087be8e7b 0x1d364d5871e8e97 0x17ac1ff81e11819) (w 0x31405d8a4916d6 0x12fa3a7c4fb09fe 0xe8445c475f95ba 0x12fa3b7c88b0edb)))) (q (q (q (w 0x1b2447c4771953a 0x13de27b880a8ee7 0x2b523bcc0230989 0x2a92245c48b07f6) (w 0x1ef452f8adf1056 0xff428d86150996 0x1e0631a8c4c8ef7 0xc8400083071245)) (q (w 0x143461b897c860f 0x17dc1f5855c8f0b 0x1e262868c368f0f 0x26ac1348785099d) (w 0x1c52134ca7f0f5a 0xe9c2b747158a42 0x21fc1ec89528f0b 0x1e2e0e186c708d2))) (q (q (w 0x125c522865f00a5 0x202c01686230f26 0x2e42e989d51756 0x26ec4b1837d16ba) (w 0x1e2c4b8826902ee 0x217c26c80e70306 0x1a1c345871b063e 0x1b4436489931336)) (q (w 0x4183899911a2 0x14c18c893880a7 0x1dba029c3210002 0x68a183c50d0a2a) (w 0x14c486476f8a76 0x4ec01881d08f17 0x13c410c81970172 0x12dc34c82771086))))) (q (q (q (q (w 0x2a6428685250862 0x1e4c522864d0c92 0xbc42b7862518aa 0x135c336837f06d6) (w 0x222a0cbc5d1144a 0x22ac2868515015a 0x1034202801483a3 0x14cc02c84a3086e)) (q (w 0x26ac38587c9020a 0xf640e884cf0f82 0x14142f685fd0ebe 0x1a7c34e88cb09f2) (w 0x212407388ab032e 0x1a2c336831511ee 0x242c2e88a2509ae 0x240448185370002))) (q (q (w 0x2a0428089ba8433 0xe9c292440590da 0x74c21b85b5146a 0xbe402c84a3035a) (w 0x1d9c08285330a92 0x1f0438187c90fae 0x1d7c2678c0707b2 0x17b428685350706)) (q (w 0x68c64a84f90a0a 0x86434f869d115a 0x22ac4808405032e 0xc5447b884901ce) (w 0x174451284d70d16 0x4a10cc0011216 0xdac178856f0c4a 0x59a009c6351156)))) (q (q (q (w 0x254c61983d90a1a 0x14fc572801310da 0x1a2c51284d70432 0x39c3648183121e) (w 0x7dc1da89c51092 0x1e2c18a88f70ba2 0x4e02980011216 0x4c10cc32711f1)) (q (w 0x4e00080531216 0x448585230431 0x2b5a009c0530026 0x2e042b887bb13ce) (w 0x152a029c53707be 0x1f643ce84c505b6 0x6ec50e421993ce 0x146c0208cc085b7))) (q (q (w 0x1eec08184cf09a2 0x44cc40418e0a 0x288402687ac881b 0xcac430404d898a) (w 0x1c2451484dc8863 0x13763aa875b1356 0x15622a5c0e71352 0x122402345718cb6)) (q (w 0x11e26884cf05ee 0x17462df85d512b5 0x267a023c2bd008d 0xfc36947278e4e) (w 0x133a245c3fb0916 0x292465784a5135a 0x2fc0668be11506 0xe14031478b89fe)))))) (q (q (q (q (q (w 0x1d9c3cb82f5094a 0x28743db87b30372 0x13fc27d878b098a 0x18e15e83df0916) (w 0xaf45338a171871 0xf7c4ec899e8917 0x284407f89fe8f17 0xbda3c6c385070e)) (q (w 0x3e43e2479183a6 0x145465540f781ee 0x1e6e1c480a081f3 0x1e5c1e0479f8a2a) (w 0xf063d687b31356 0x1ec23d2c3a71519 0x21fc41c8a670956 0x6560b18191032a))) (q (q (w 0x25e28680971245 0x572255c4b30c9d 0x514135415d84ca 0x130c56789bb0f6e) (w 0x402132c0e1018e 0x14d40d1426b82da 0x1f1653e87b68f4f 0x20623e6c3f5086d)) (q (w 0x152a3e8c9c314c2 0x172c512454b818e 0x1fbe42a84d710c6 0x26723f8c4310819) (w 0xc5449247f38d92 0x203e18a840c901b 0xf8c244850f0f19 0x1b5461289b30e0a)))) (q (q (q (w 0x24940738b750a72 0x4c0638951101e 0x1e3649d87f10306 0xd5c1aa838712bd) (w 0x26cc4dd84890a1e 0x39c36a8c250a96 0x60c3c68315124a 0x254449d87f1018e)) (q (w 0x32ba3c6c40d0026 0x8fc3bb47f18e5a 0x1e32131c2f704c6 0x31b2206c40d064e) (w 0x252a3c6c3ff07fa 0xa4262480f9562 0x28444f382e104da 0x1d2c5f082de8053))) (q (q (w 0x1d243d1838506aa 0x284424f879d0896 0x204e29b8013057a 0x205628a809f1031) (w 0x4c15e88130e51 0x127c2f28cae8e53 0x179628880131422 0x3a41c381df05f5)) (q (w 0x12d41d9874707fa 0x1fe426183550e62 0x1e7424f823905be 0x4c15e8a1113ce) (w 0x3ac40a41df8a6e 0x7b62e681ec85f7 0xb6a25ac4fb015d 0x2f841d982db87ce))))) (q (q (q (q (w 0x204e40d84ce8b9b 0x1c143dd83730205 0xf9c59e437381ca 0x210a40ac4c50986) (w 0xb8a40bc0c70306 0x131450b8a210caa 0x7841ff86d285c7 0x30dc17880a49037)) (q (w 0x2f8440d897d03d2 0x23444a684f91492 0x202449182bd0d16 0xe1c0de484f8172) (w 0x8e40238ae3070a 0x1d9c37589ab05ea 0x213c25f87b70f5a 0xaf429f894d12c6))) (q (q (w 0x2024491848b10fe 0x33405f8001081a 0x1b444c940478026 0x4c0318269109f) (w 0x2024491868b129a 0x227c20685131336 0x18e28680010a2a 0x29140528629173d)) (q (w 0x7a461b867305e2 0x32bc541881b12fa 0x18c4b1804707c6 0x253405c80bf019a) (w 0x1a2c288853f11a2 0x248c245887f057a 0x1034289899b1012 0x4c2868515113e)))) (q (q (q (w 0xeec17a40478002 0x131461387b70ece 0x227c4048923057a 0x266c206850d0a2a) (w 0x18e00080130a26 0x1a2409080b10f41 0x1ca440d83851506 0x2c600982bd0a6e)) (q (w 0x2c44be8c37109d 0x32bc3a887490e22 0x11c03183e307ce 0x2534245887f030e) (w 0x248c345850f0a22 0x1034289899b1012 0x42868515113e 0x7dc27240478026))) (q (q (w 0xe745ec85f280c7 0x264c61b897d0163 0x1d9c51686d11336 0xf8c25f87b70f5a) (w 0x25343fe8a490896 0x3b407485cd057a 0x248c03180470992 0x227c4cd868b1012)) (q (w 0x145428985110a1e 0x253420680130a1a 0x266a023c00110be 0x7a600081218d92) (w 0x2922e6cbe11491 0x18ac38a82f10a0e 0x19cc66d8c9515e6 0x33436f881b12fa))))))) (q (q (q (q (q (q (w 0x23444a680b9017e 0x2c6a344c2bd0d16 0xb7c17084c50e62 0x1d143a38689159e) (w 0x1bac4f381870472 0xe0c1c28387113e 0xbec43f87c10f76 0xaf424584cf1026)) (q (w 0x7a435283131246 0x14fc20680130002 0x1c4636289928d13 0x217c0fb868909c9) (w 0x151a344c0470002 0x1d543eb82390be2 0x151e15e85370e9a 0x1874394cc690e29))) (q (q (w 0x151a398c68b186e 0x2fc27f84fb097a 0x26822a3c013019a 0x29243c686131816) (w 0x872309c4ff09f6 0xebc54c421d870a 0x1c523a4c6730c56 0x25f461b861d13a6)) (q (w 0x16410b82150d5a 0x258c26a83df022e 0xcd42da42178002 0x2f645ee874503a6) (w 0x1edc0d681b90ece 0x1b7c15e84bf083a 0x6e629b80cd017e 0x74c19a81ad0b69)))) (q (q (q (w 0x17c45ee87a30a92 0x1eec11c87670f3a 0x26843aa87d70f82 0x1c15e844b0e9a) (w 0x2c2003c5370fea 0x1f043de876715be 0x2eac21b83f50996 0xf8c003844509b6)) (q (w 0x25f42a381b907b2 0x85c03a85d30e62 0x1fd43fe86d11326 0x3ac076889f17c2) (w 0x23444a68a13057a 0x1a2c35280d70002 0x2fc05c840d03d2 0x284a003c013019a))) (q (q (w 0x1c0c3889f01d6 0x400980cb10fe 0x30dc50a8714800f 0x1e2c613897d06a6) (w 0x284a03ac68b07be 0x3fc12940b18002 0x130c3db86eb05be 0x1eec5ec89a11492)) (q (w 0x1cc44be81df0ec2 0xecc03a89630ba6 0xb6c44f887f0dbe 0x3ac24580ed01d2) (w 0x103400980b1057a 0x7a43528001129a 0x1394000884f000e 0x217c0fb80470d12))))) (q (q (q (q (w 0x18bc27b40078002 0xebc35b86b90cba 0x1a6c34f860105e2 0x2752023c68b11a2) (w 0xbc411a80b18c06 0x10e20dcc48d0f4a 0x217a0efc50506b6 0x25120f4c0011426)) (q (w 0x85e1b582f10ade 0x85c5d6856f10e5 0x1c52129c5c70bea 0x1a2c023869b0c02) (w 0x202c129884e808f 0x11c19ac5070a0a 0x21fc44f86c91336 0x7a415e848b05f6))) (q (q (w 0x25c4468840d0026 0x2ff2003c001000e 0x1c27241e98a2a 0x8d2003c00103ee) (w 0xc0c33482cf0dee 0x213a222c6770746 0x1c5428389c10bf6 0x1034364899b1012)) (q (w 0x1ea27bc0011246 0x14cc3688483082a 0x4cc286801d0996 0x1f2c404810701fe) (w 0x1c2c37587171356 0x1edc3d689e71336 0xd6453385010d92 0x31c20684f710fe)))) (q (q (q (w 0x449181830026 0x3e444f401d800e 0x4c00380c7003a 0x84c172401d8002) (w 0x1ee50889e71412 0x18041f5823b0d35 0x144c404899a81ff 0x11c09042138a1a)) (q (w 0x25c4468833512e2 0x38428a8816808f 0x6b4239855c8477 0x1c542e385f51902) (w 0x1bac404899305ca 0x1b243db899b0da2 0x11c43f835914ce 0x744b8823b113e))) (q (q (w 0x31c20680011246 0x26a200ec013000e 0x204c1dc87c10dd6 0xaf40638c25099e) (w 0xd5c4d4404781ce 0xe141c38a110e8e 0x26cc4dd87051492 0x60c60f83358a22)) (q (w 0x7407380470773 0x1c0638001129a 0x8fc112401d8026 0x1454109889e844b) (w 0x2c9c14c815c8427 0x62c1bb82970792 0xe8457986730d72 0x14040bc89ba82bb)))))) (q (q (q (q (q (w 0x227c0ae899a852f 0x234428685150a26 0xe0c15683c8882b 0x309440981630302) (w 0xa5c43f8377082a 0xc3449182bd01ce 0x1c063801d1272 0x1e20680130002)) (q (w 0x1d12156cac30ec1 0x120e1ab835517b2 0x13de45e82f107d1 0x1da22a3c3151235) (w 0xf841ef85c78766 0x212a2e9cc2718ae 0x402317c3150656 0x3941ff8c130e06))) (q (q (w 0x279c3ec87708d13 0x2e0402987bb0d02 0x1dc2029c53707be 0x279c3ec82190d02) (w 0x249c45289208433 0x78a2a3c547062a 0x39436f87e30e5e 0x14c0dd821901ba)) (q (w 0x31c60883df0a6e 0x38413546ad87f2 0xc542df891a84d7 0x18bc07d84d70cfe) (w 0x19fa37bc40f1842 0x1ab433689190b96 0x135c18a8429124e 0x103c37b862f01f6)))) (q (q (q (w 0x1034003801303ee 0x18bc00346ad8d92 0x147c290817a8c5f 0x13dc1fa89a68def) (w 0x1c0c43784f91356 0x38413582971376 0x187463486f7111a 0x30840c185471242)) (q (w 0xc5448d88af124e 0xc5448b85478da2 0x1b2435680c70ba2 0x18bc009840d000e) (w 0x13243f1839c8ba3 0x13e434489bb0bca 0x2bcc522843f0c1e 0x22bc21481830a1a))) (q (q (w 0xc54493868b0cda 0x1c31780c70ba2 0xe7620686c90026 0x13e425187b10985) (w 0x2bcc056843f1472 0x55a2f2c68b17a2 0xd240cc8437009e 0xac410a84730c86)) (q (w 0x193c34d86b10702 0x17ec63482f11472 0x179437b88cb0966 0x2f441ce884301ae) (w 0x60c07d83b505ae 0x22bc07c888d0abe 0x1754493868b0cda 0x31c2e88315122e))))) (q (q (q (q (w 0x1c35680130c5e 0xc540f586c9081a 0x132451b4199800e 0x14d426189bb0f5a) (w 0x8d421f86cd09f2 0x29141d383af0c1e 0x1a2c336850d15e6 0x1bdc0d687868563)) (q (w 0x22bc2fa85e51612 0x246415881eb0d16 0x245c33685d50332 0xc544468927115e) (w 0x31c0c185d101f2 0x1c00986ad0c5e 0x29120ccc6c9081a 0x132c46b850d0c1e))) (q (q (w 0xf7c10c87bb0fc6 0xac61fc866d0a6e 0x8c21a4c32b10c5 0xbc434f8c6f0a42) (w 0x8c641f88410e92 0xd2600386c90691 0x25821cec32b0fdd 0x14841b145d18da2)) (q (w 0x1a7463785fd0c5f 0x1a2c5e882f10d3e 0x1b4442e4643908a 0x1ab633686430d13) (w 0x2ce0598127026d 0x1a7463786030c5d 0x211434582f10d3e 0x1f4c63780fe8c5f)))) (q (q (q (w 0xebc607851f0a42 0x2102317c66d0c5e 0xd24195883f0d5a 0x1c206848b05f6) (w 0xd260098199057a 0xee2206c3d90a71 0x11c06382eb0852 0x6641a4804781ce)) (q (w 0xf7c10c41998026 0x129c3f842198a6e 0x1f8c20d899f03c6 0x78e10c87950f76) (w 0x1822031c67900c5 0x1b144bd43498a0e 0x1826362885c8773 0x14c456746ad95ca))) (q (q (w 0x144c397cc250a63 0x32223c5c0c70ea3 0x13e43e0869f0dd6 0x1e860638acf099e) (w 0x26cc65b852b0559 0x1e8428686b70706 0xab6063868b0cda 0x244415687511279)) (q (w 0x19e418a83271682 0x4c03180c703ee 0x1d46516863680c7 0x6d466882e10eaa) (w 0x6cc4db47a3857a 0x18dc5dc82888f63 0x6d43618cd10412 0x206a361c1db057a)))))))) (q (q (q (q (q (w 0x6dc26547e381da 0x6de4d789ab145a 0x1fbe0da83df1435 0x1a0c4d580af14a1) (w 0xb7c61385d30eaa 0x130c25a84c48d07 0x1d6c4d58a2914a2 0x33c3d844b58eaa)) (q (w 0x33e3db87ad0ece 0x1a140578a430cad 0x130c262835d09f6 0x1da43b580cf14ce) (w 0x8fc0d983b3157e 0x3b434184b505c2 0xaf43f7851301d2 0xb7c11282e0847f))) (q (q (w 0xe341c787c10dd6 0x2b3c40984cf0a02 0x89628982bd047e 0x299a11fca190985) (w 0x33a341c75b1452 0xb7c17081b30b8e 0x33e15e87b70dd6 0x13e41bb83e90c11)) (q (w 0x299c26183f5107e 0x1d6c4d58a2914a2 0x171e42b88450eaa 0xb8406781b304d9) (w 0x3a407685c71946 0x16f427282bd0db2 0xca442b866f10a6 0x19842ac45c78cf2)))) (q (q (q (w 0x1a7c42a81ad07b2 0xddc65182e1098a 0x1eec41f86eb13ce 0x133c27c85010f82) (w 0x144c15e85c7159e 0xca442b88530b7a 0xfa405245c78cf2 0xfd45db848118de)) (q (w 0x1a1642b88450db2 0x1a8c3f8c5ed0fa9 0x1f4a25ec4f9097a 0x22141f484f5146a) (w 0x2114052813d0d3e 0x324463b44f586ee 0x31bc201857b0a6a 0xb7404281d309ea))) (q (q (w 0x1d9c39d86eb0fb2 0x1a1426587c10f76 0x215c15e853f036a 0x62c076837710a6) (w 0x56a042c0eb1082 0x180c24e80b305da 0x1a7c34e8c6f0a0a 0x56e0c58377108a)) (q (w 0x9ec342cc6f0729 0xe0c56484810792 0x294435783f5176e 0x1a043ce87bb1052) (w 0x301429d860f02b6 0x62c04288550ed2 0x3ac076884117c2 0xaf417586d901ae))))) (q (q (q (q (w 0x16f433f8513108a 0x2e442b866f10a6 0x14241bb80bf019a 0x100c2bd415b85ae) (w 0x152427a853518de 0x28d434247698a7e 0x21546028ac904ea 0xf2416e82430ed2)) (q (w 0x2a0c0c587b1153e 0x21043b386eb0fb2 0x1f043dd81d303b2 0xe0c1c68391071e) (w 0x56c40984cf14f2 0x33405f850906ee 0x19fc28985c70172 0xb5c36c88530b7a))) (q (q (w 0x211433c84e5057a 0x56e19488570cde 0x135c33f85b70c11 0xca442b840f0cde) (w 0xfec369415b82b6 0xfd436943fb83b2 0x171e2bb857503a6 0x72c05980310271)) (q (w 0x15542ac86950c06 0x198435640318a0a 0x27b41bb83d90062 0xc60c588550cf2) (w 0xe343d8838b05b9 0x1d9c39d86eb198e 0x1964356438b857a 0xb5c27c84bf0062)))) (w 0x18c85506ee 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(1,3456759802112509794809503356645026060241616900),(2,463926291855622166),(3,136350784110696),(7,119860593524869),(8,549711270910478348705445650567),(9,11342250036),(10,119860593524871),(12,119860593524883),(13,981897982156111924),(14,1116985623434821697),(20,8458012414493703604840307800293382),(22,71637415128356456089854150),(23,66800826099900788803485832),(24,17075267792083237840835455349162168843706686407191618795249688),(26,70126110225834137407889544),(30,12618906069084391374855),(32,566250962201062673701264147941851327021076),(33,1148557008100139191),(35,477417298320597017),(37,72241878047170969931948228),(38,302088805383626460474229825556),(40,1040433780048076967),(41,76468395477318918742646806),(47,12101532526851450544135),(49,1139547606264643648),(53,178283313818643190094904737796),(57,138551417552948),(58,23295503726829033586934484060568549337698497085460),(59,1148550411634647206),(60,30528218014090309706874897),(61,8458012414493703636367154459328518),(62,2941237),(63,77078356052838581608562718),(64,11363433064927097757716),(65,9408979019151762096290),(66,468782018118583678618854784426638310141156411953154397377844194445741220031512580),(69,819740904289386517),(73,631425892784853725417055871134),(74,188021186420755),(75,77078245489468283177132086),(76,1085495067505197167),(77,136904701436071),(79,20871626774),(80,423372453524709407),(82,626470203840285489743847989396),(84,71636529450430094686429320),(85,762647537650246963435265237012),(86,631424986976153428354602909855),(87,32039854962522750940889106),(88,1148557008569860269),(89,5071211535724598421478847825551515),(91,63475173286816934754680979),(96,1261037034802487321),(103,3802449937406207079908944308626064934206324742),(106,1396220891536605206),(108,138550545940501),(109,1396149973036507155),(111,11437274089914821238809),(113,10330424401798990340103),(119,163424406791147737239764647940),(123,1135007722082852996),(124,35736208482324),(126,1148550411030225055),(127,9335097462319430082761),(138,9408947493956987871391),(141,2150128559605231334346751075393563),(142,631425891234966891266946007070),(143,13208364209366676987945),(144,139654620708929),(146,498232874412924257371370953789574434185257),(150,27039040427022260400586103174857123343236390338564),(152,981897982156013608),(155,9224480046622554079378),(160,12961433468201827564956800591341862916),(164,76473782494089831051558966),(166,67405731727066671241920652),(173,344407131460178052846601714084699303223320),(174,631425892784858221868582428829),(175,631421963775849894883164938390),(176,170427993604115),(179,77078356138427326098120900),(181,583981373029937081151360724052727445004308),(184,9335133486717462618224),(185,86871619674145),(187,9150287705672744706070),(189,981897982156128310),(194,108202919607636518030991401),(202,5030515475225687905584047291179061),(203,1563334791506606712493949942461047613876467995346651521046),(204,92915846938689),(205,8781695141208258961583),(206,75564874335441879613825181),(207,196269604307017),(208,20737392660),(209,1148554810352263394),(219,1022576859681883548122777821225),(220,5172640915810248617503006563475606),(222,262463237744553761983627837444),(223,67102024383988087071866910),(229,810742502202318980),(230,68629671273075783261677231825687486486),(231,1026915284316102788),(232,631424986976153405264858177588),(235,734156016010969188),(239,5172640920948146551959222582755485),(241,189326759701422121086520751595682648800481188025532439),(242,30831298194869440427122694),(243,77078356133919875562078238),(244,50581226119188),(245,131953609678902),(246,9408879935013365555335),(248,9187519006128649724039),(249,819750800968704134),(250,1035923583082487942),(252,10921269719486788083750),(259,9335174030108285902912),(265,1139547057448484959),(267,5132046388157991749413516550095005),(268,126039851215757381370191925),(269,631425893485965112055130505375),(270,14905446628856175190060),(272,22818824389),(273,138553096519884),(274,21103644621065359905096896898385911828),(278,1261030437329993735),(279,864795044384989340),(280,42374274434318294425147974603161960472),(281,13134550210374361653293),(282,102266259734690),(284,11363649248705133297709),(285,35737684926489),(286,170428463505427),(287,414360306131959828),(288,33853944744784538091667493),(297,76473450452706948768088221),(298,1067459227310989472),(301,67963069564372893894241612690201296902),(302,819754098428919829),(303,13134568226422474448932),(304,17614380569795091252955042655789940760),(305,421971072472991200474520751223059568115734),(306,414361405844873241),(308,5172633493913111335482022271983638),(309,1261043631872221204),(310,841829452516177347846678298628),(311,76473302878739515617616004),(318,1396185707164516383),(322,14905446628855839596585),(323,14610298719827592028177),(324,3456788386828373837507289138230258900228161540),(327,7261870238008866770775881139281961),(331,15944596504596),(337,869296994543542434),(342,77078356174360454262628374),(344,631425893780581545194084180021),(347,3800484193328966434857),(355,5940558740992907526172),(360,981885336094474395),(362,34154847944022551831978004),(364,1148524020670759074),(365,454893802491117573),(369,31435797858561011438878740),(374,869299742987010207),(375,9408699767386824523935),(376,1139514621251829917),(381,35737819299871),(387,77078245493971886831034420),(410,382494994617071323147317343962337995046932),(412,851279847053607069),(414,810734804546076693),(415,76171182117838041390874820),(416,869298643609600157),(417,9408924974859943256233),(418,76171219038349435975893196),(420,9335047910077265846336),(422,5152281742740121736583994464714894),(423,77075773310498890396647488),(429,1148522920622260386),(431,1139516821281816738),(432,1139514621721690274),(433,77078097798411661318832287),(435,626455997559776813569933549713),(438,136904768807128),(439,42374274382317557818377342878297088157),(441,228700096462855),(444,3481969),(445,1148557009375109293),(453,324037933063290755799040879663134149094592432071393286),(458,9335043396581027332258),(459,869296994543485073),(462,9187379361550019887128),(465,860288145685758111),(466,5132046386947922168615372374401169),(473,1842008532686258180),(475,8560262138234817019975),(476,131956831412326),(479,1144020419566616630),(480,844307147164235817232902930487),(487,9335137994716478775460),(488,887298196832829572),(489,896305396087570564),(490,14631461010),(491,15436906723),(494,9408979020254293754028),(500,5132058769069541985837987443212450),(504,112163609419908),(505,125358017388676),(509,2693472360231642251271),(512,1040457421158686884),(514,6641530456666758389782),(516,1535784104560762918),(517,113263121064070),(518,887239365309440020),(520,76473782548131927001776290),(521,1085473625552068770),(522,76473708544973502589894751),(526,3837377684776195489828),(527,5172623588277066692111766601851025),(528,12101519019901194674201),(530,2150158270166432550494117516427270),(532,1491011),(536,138555176591384),(537,9408924972108614082722),(540,9408979023552157565086),(541,59490174161313986950119928488872411177),(543,9335178522162974015650),(544,12396716470724299653136),(545,14905446628856040955950),(546,4888635188480499354405059534512278),(547,626470506366937855769185632413),(548,981897982156251301),(549,15053020595190753755202),(552,13208337187768711503919),(554,631424986976139917556459077794),(555,77078356138432821441503394),(556,119860593524899),(559,9076843046387410583591),(563,1842008533156143110),(564,9335137994714465509540),(565,15238406774648604123174),(573,22953058374),(577,8194861034739966328879498849067058),(578,76473302878760408888573976),(581,35737819324445),(582,9408839372927153725590),(583,1148548761762783391),(584,72846562344937563495145669),(589,1080962876816883733),(591,1878058226131181645),(594,1477237857684365380),(597,8892393620597171101872),(602,93394205515646523077197842),(605,1144046262788145326),(606,7221164273383223972913916424822805),(608,186930197921812),(611,27807802878564067291856908),(614,131954281275456),(622,93393430725369978469662740),(624,1585317101982449691),(625,8006697660043565269044),(626,65974992961560),(627,15385134048311526514714),(634,23112737947774744246685507691728796071596930531352),(635,42041825436217687947984793133521322141),(644,98966516727829),(652,1026919681288339477),(657,131953475461172),(659,306258520033099784),(664,51679261278228),(668,306275013378646036),(670,1080994217999302828),(672,1031432078150099056),(675,344407132251375261556224412569529584132116),(677,32040223865872979486744601),(691,631425893485965129097560735903),(695,1085469776657326242),(696,1112516666678870180),(697,131404995559591),(700,1071984270166769830),(702,77077913371520365246292130),(730,596747854320938922644857962632),(736,31435871780650792790573081),(739,609138438975003871649924005910),(742,32039965665502441481871366),(744,131954817695809),(745,20272795922258734757703468920091066374),(749,6612798422729536300421297610293289),(754,2843689419446627945842752006363852375958224916),(755,252564251418715710793019604996),(756,684616416888258584),(757,123625283092449297627758596),(760,1639371844329504812),(761,13503584177088541343790),(771,69823686418461),(772,131951596920856),(773,3837346145833432154120),(774,3984965149814021496868),(777,67792919959790646357133347830219554820),(779,13503521126143398363182),(780,1612345298226061350),(781,1396151622304055327),(791,42374274431838183032597230798696022040),(792,1080995317645164718),(793,72846562326915467196104877),(795,7261835529744121302002566739337252),(798,626473226634503924777362038946),(800,9408843892471847182400),(801,631425893670518104690860949528),(811,235303676428338),(817,31435871794173687508795433),(819,70126147096801536703266948),(829,1116978479696379925),(830,139101979844796),(833,20737073181),(835,77078356138414129206861986),(836,131951596412952),(848,77078245219249010892857498),(860,140203706269886),(861,1035927980457377815),(862,711654513232298005),(863,68915413009811295680380948),(865,11601851327384144534526031304542786851197755113476),(867,9408979020804116619421),(870,9335097462319832473769),(873,315282213841453078),(874,315282212633387028),(875,1769950938648330244),(876,548888),(877,2810165),(878,9076820505846399418518),(879,1823994134176776196),(880,1878141249326121028),(881,9224412492627606724791),(882,3991977687542609296293890848450006720660520964),(883,3800452657685006196758),(884,1121531562716373145),(885,3547445),(886,881506399244266231986032812052),(888,9150301217023463555192),(890,1112492474201571476),(891,9408843892471176093750),(892,228703116648473),(893,886396201694690895436865437737),(894,631406246227570903356657623197),(895,6004316231099598000573751083728900),(896,57429843203460139597349006),(900,3514649),(901,3547417),(902,31133566412661804285370376),(904,136355549012088),(905,76473450452714096398680092),(906,9408956492908697215096),(907,3547421),(908,3547423),(909,9335178537555465273437),(910,93997893635177293057015828),(911,6936846558870360396928066777137156),(912,19949305399697012900945941),(913,626467786025566776830234755204),(915,4058752127208975482953),(916,42374274429365023369301643267086213240),(917,1544748417559986184),(918,3252519),(919,423368603220492308),(920,5172640921553347552238305503600760),(923,3481897),(925,3547433),(926,277331514832712041192136687620),(927,2271892346101135253292025345753104),(928,1148555905367113890),(929,14499618272979467206722),(930,1819512527466643500),(931,1842030525603495980),(932,1148557008703971487),(933,3837386672181757526023),(934,8376897640729628997028321618444292),(935,17614380569794185296514143875334610965),(936,8377368057944963175319665560068132),(937,15237560095721850101786),(939,11400556238304780271652),(942,980486596373007170792585642030),(943,3984965149814424305732),(947,3547447),(950,9408965514402811355295),(951,1148554810352263397),(952,881516076001036457593285656644),(953,105565196902452),(955,311992928795602618697247981598),(956,186918318972933),(957,572014334193557566),(959,3547457),(960,17046577217),(961,247610980104290664207699984388),(962,77077913191360984840945823),(963,8892375604549394178212),(964,1148555360108077151),(965,571987392802791446),(966,262474421489111940856354586628),(967,3252551),(968,1396207697397170198),(969,9408924972659309617328),(971,3481929),(972,3514697),(973,423374102792151071),(974,229256362475570),(975,35737819324447),(976,76473781886030755175538710),(977,38387195256937462955843604),(978,77077212197062438848536726),(979,1148554810352263267),(983,71335183677961896854094021),(984,421971238626495623837783361260723659489286),(986,3481957),(988,1148553160883462334),(991,31435871654545605177688086),(993,864771401797632064),(994,1535745066797269000),(995,1143994578694602878),(998,8560226109437798056007),(999,1080983771162443888),(1000,315287711735234591),(1001,981897982155882520),(1002,107598382910851808959569961),(1004,3416421),(1005,1842008533156159492),(1008,14093884489946221756467),(1009,56628540227591),(1010,24092852246),(1012,112163609419941),(1015,3726571094802541387796),(1016,107603142170822826023886889),(1017,17047715905),(1019,14462814868921438027822),(1020,11363649242107861958661),(1021,126034354072493372836585513),(1023,6896281739058151410905390025973766),(1024,75564874335441879278280861),(1025,227057339220018),(1026,1026930674324283433),(1027,51177427936563469212387987541813526534),(1028,1148557008100057247),(1029,1117012568181407864),(1030,138555176591414),(1031,4169432575156343177224),(1032,99510097608728),(1033,423372453524684822),(1034,841831266974871994550360137748),(1036,1396151622304153631),(1038,5132046386041928847735396098187420),(1039,9335178533160573698252),(1040,1035937877538168884),(1041,1531279403542552601),(1042,3383679),(1043,631425893670432554441829171358),(1046,9335097462319832539309),(1051,13134550210374361489413),(1057,423355958836772884),(1063,136355548954689),(1064,8855473082259450224692),(1090,1139543210634780829),(1096,711649014467035166),(1100,7221164283057729943153543209590852),(1101,13135613061535890161741),(1108,9408924951217557463185),(1110,1148554810352263390),(1112,1121527164670107874),(1115,1144039663100477509),(1122,86441664383096057816621070),(1125,140204712763580),(1131,13208364209916567396425),(1137,8855464075059792781364),(1150,9372026978707803414633),(1161,10920940888539839766533),(1162,8855464076159304409142),(1167,123322977864099390194040898),(1173,9371972920119112179817),(1178,3992255357787822697983132766719908444970729476),(1183,1062977070777794597),(1185,8412616116501197168692),(1187,107598235332395619991330857),(1191,1116972980930379896),(1195,3394507171931082620936),(1206,8781690634857772146854),(1212,32040039443471534716403716),(1218,131954281226304),(1220,27716837426),(1222,1139514621720789020),(1224,9408924972109151125670),(1231,188023401332809),(1232,22952075343),(1233,8855473083358559150134),(1234,6383316631413488566420),(1236,1387141674270367769),(1237,3383639),(1239,3383607),(1240,18740379517029239962648584),(1242,257506036793989633953746812936),(1244,1261038134381191188),(1245,414348759582031892),(1246,1261038133911388168),(1247,1396149973036736543),(1251,1062970470419120180),(1252,1067452075250319412),(1254,140204712886460),(1256,423388947205881876),(1257,1085498367650930864),(1258,140204713017532),(1259,1148557007965921461),(1261,51681744683028),(1262,99516070953000),(1267,3416405),(1269,3468402261008142565396),(1270,8596867351469420511256),(1272,35187996295192),(1273,702645658804617244),(1276,1139543212245614780),(1277,139104060145843),(1278,84116934918184),(1281,9408924974860010389679),(1283,139104999931965),(1284,27984953364),(1285,1139548159443640477),(1287,1035953266741813289),(1288,3416373),(1289,92919001186358),(1290,1139543210634739869),(1291,2793781),(1292,1535756613347213332),(1293,306273915075067924),(1294,306275014788022292),(1295,76473745654667421699965096),(1296,3837377684774584614932),(1298,140204444549336),(1299,8560262111291681079320),(1300,3514709),(1301,139100838273117),(1302,3383655),(1303,7564052382712339865754),(1304,9335137999664684245200),(1305,139104999669853),(1306,1040450824827363480),(1308,9335137996364538290345),(1309,27716730902),(1310,136892821962776),(1311,462838519510496423441706004650627793494037),(1312,76774132205442189797539982),(1313,28790472774),(1314,1148557009711120606),(1316,1837526928325197890),(1318,1387141674270367780),(1319,1080973869852729385),(1320,22952271942),(1321,3837377681476855341064),(1322,9335097462319832735940),(1323,9335097462319832735908),(1324,1396149973036736550),(1327,3514711),(1329,89464348029142593159110694),(1330,89464680070542517336350758),(1331,22817447965),(1332,107598124629397786098835497),(1333,1026930679088717888),(1334,869299193498804257),(1335,2150190453584585897409895756611588),(1336,1085498367650955437),(1338,100067437764742),(1340,423368604898344982),(1341,89464679944432381115809817),(1343,186923755470921),(1344,98966515687445),(1345,1787965337157812228),(1346,69825162952724),(1348,869298093920936096),(1349,11363487112520941248532),(1351,10330361346455935041553),(1352,1026930678283411508),(1353,1026930678417629238),(1355,12101573059248231096328),(1356,1148557009711120574),(1357,1387138925356941337),(1359,1783483730447679532),(1360,139653278539876),(1361,267426484283635819374929559620),(1363,62870636590033324993511560),(1364,15827774833589406449732),(1365,1035937876733272169),(1366,1387137825643986969),(1371,22951682079),(1372,105563585519641),(1374,22817644612),(1375,1751936540138848260),(1376,11437553313091718209561),(1378,138555176689728),(1379,84634105653533006538915848),(1380,1121523316177813670),(1381,567643494639579544455698294409163197153308),(1382,186923755315220),(1383,51683220701204),(1384,12544812900801583775764),(1385,31435871794173687307223060),(1388,463921344053166100),(1389,1261038134985170961),(1391,3481959),(1394,1139548160853319868),(1396,1080989263015518249),(1398,9408830375624443101208),(1399,3837251568591855321096),(1400,8892393620597372199057),(1401,1148557009710989502),(1403,77078097884006443725979810),(1409,13134550210374361751588),(1411,9335137996364538290321),(1412,9335178530949804883988),(1413,60487095108637490171915278097915912212),(1414,423388946198896660),(1415,9150454357554480742416),(1417,186923352334356),(1419,1117018059497611305),(1423,76473782543651419803058348),(1425,1026940575633997924),(1426,981897982156210240),(1427,131957436235919),(1428,1144034165945630846),(1429,9408708775685859311775),(1430,9408663734191356371094),(1431,11437260579116744433689),(1432,869298093987987519),(1434,1148550411634647238),(1437,1639371844329504817),(1440,7084369445411642212375),(1443,1139542110049312935),(1445,5050916748534422440199289138839616),(1447,9408708775685859303581),(1449,6004321182859828938078344638955526),(1451,1261030437799796741),(1452,9371702663459204046949),(1453,106115557138460),(1454,139102919237789),(1457,13134568226422474448964),(1459,386605299826227137133964494015745254096900),(1465,9408695262138332397718),(1466,1261038135790534681),(1467,1148556456263868446),(1468,139104999932013),(1469,9334903781686459678748),(1470,108312969494662),(1471,9408979019151762096192),(1472,188023401160726),(1474,93693780387184392930508809),(1475,15680200863405396246536),(1476,1148522920622260288),(1478,16913006713),(1479,7121262964898364047376),(1480,1603340298196131908),(1481,1148557009375166637),(1484,74357830281905344559374511),(1487,9335169515514481582200),(1488,76473007717346079250292900),(1489,8892199942722308792465),(1490,13208332683068297371689),(1491,16913399929),(1493,9150670547930928717944),(1494,1139543212245352635),(1495,19949305399692064763060228),(1499,252563344724350999821138575364),(1501,1139543210634682525),(1504,8228243265655498014744),(1505,609136625549358428175966994566),(1506,1261043631872221192),(1507,16913399873),(1508,16913400000),(1509,77078245493997728710770894),(1510,9335178501271581335606),(1512,9408965512754818834591),(1513,9224480046622755741874),(1516,11437445232199360462895),(1517,11437445226701466550279),(1518,3456759802610970310560007358970267057571020804),(1519,1035913682980986908),(1520,1842008535035191302),(1521,9408961004756541432034),(1522,122608969900183),(1523,188022797033503),(1524,1139548160853319900),(1525,14647012062338903851012),(1527,8892375604549595537584),(1528,8855464068462723014696),(1529,227056064118857),(1531,119687567306487366009823269),(1533,8892375604550803300525),(1535,463926293265350729),(1536,1062977070912282788),(1537,1121526065091354820),(1538,136905171460325),(1539,227055459819545),(1543,1148557009912316094),(1546,3984965149814424109076),(1547,13134590746619634556964),(1549,1148557009912447198),(1550,188021186420761),(1551,1261043631469543444),(1552,136905774579814),(1553,1144046262788145329),(1554,423368603690278932),(1555,306277763567206420),(1556,270245118056046612),(1557,32989040255005),(1560,188025012019279),(1561,423368603690311705),(1562,9408884439714182586569),(1563,1148555360108077278),(1565,139654083887169),(1567,1148557007965921437),(1568,9408830375070526111808),(1571,1148550410023714975),(1572,1139548160517480621),(1573,1148557008569901229),(1574,17047617601),(1575,267426484283635801780595769380),(1576,9408924972660920205478),(1577,76473782453559625508921365),(1578,9408979023553700946079),(1580,15348159470078624301064),(1581,887308094182588581),(1582,136905372786904),(1583,136904701681880),(1584,76473450322097063291232388),(1585,9335137996365948010660),(1586,71335183677961894706446504),(1588,9335137999664684048585),(1591,9335047910074916995096),(1592,8707908163813707849909),(1593,229265019519026),(1595,1139540463332106397),(1596,140204712624221),(1598,1878068121399910453),(1599,1387141674270367764),(1600,1148557009375502556),(1605,1148557009174192318),(1606,122105418783589787157012521),(1607,1072180899670766655730818007062),(1609,10330361346455935025169),(1610,1148557009375518910),(1611,15680227915793647288358),(1612,1148555359436914878),(1613,10330307299411780313096),(1614,93701159728911094554992664),(1615,1139540461788561564),(1616,11363649242107862130708),(1617,762617007808613081687085219860),(1621,423374101181308948),(1623,1783483732930953282),(1626,9224394458436411547802),(1627,1396149973036736537),(1629,8707908163813707972808),(1632,2150187984958800258232302042628102),(1633,31435871654545605177688095),(1634,995352147396837396),(1635,11437445230550093045801),(1637,1261037034399776776),(1640,89767428043307229095829545),(1641,197369250168905),(1643,3837386693624717713449),(1645,1148555359906750654),(1649,71335183677961894102401192),(1650,188022797033491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4342ca1f0c11 0x3ac420838b0f6e 0x76c175851314f2 0xb5c28480cb0172) (w 0x2afc3b586c310aa 0xaf43f186d9019a 0x28a43bc4031817e 0x814104875b0512)) (q (w 0x331c1c687b105c2 0x1b6401487610e6a 0xa263d181db057a 0xa24074851314f1) (w 0x76c15e87e30062 0xe2c3e08a508063 0x32c0668abf0ed6 0x1b4c07487e30db2))) (q (q (w 0x1ab61fc81db057a 0x1ab426184f90d09 0x1eb43eb894710aa 0x56c01883f9036e) (w 0x18c33c84e50652 0x16f4374403185ae 0x1dac565415b8cde 0x133c55f838d0f76)) (q (w 0x32c15e83fb1026 0xf7c0da80bf019a 0x1abc36286168d0b 0x90c1ae821f071a) (w 0x20943da82dd0faa 0x1ecc32884810dd6 0x107459287b70f5a 0x13e4283850514fe)))) (q (q (q (w 0xf7c0da8871057a 0x28542db8b4a843f 0x1a7c05286610d1a 0x129451487fe8487) (w 0x1fec16e87950eb6 0x1dac10f824306a6 0xb1c5f08abf0ffa 0xf7c34280eb01da)) (q (w 0x237c15e853f036a 0x24c40ad892d00c6 0x21c405f80cd0172 0x102a10fc5130196) (w 0x223c24c8a41009e 0x74c1c183911592 0x13e3528a791026 0x18b424e84a10699))) (q (q (w 0xa045208ac88487 0x287c25d827b04fe 0x3ac44782430692 0x19fc0868113009e) (w 0x87c49785b1180a 0xbac35282d70a26 0x56c3378063057a 0x13e06588711262)) (q (w 0x24c40ad82251259 0x13e03188df009e 0x1f0c333865f016d 0x172403780710cfe) (w 0x134c49783d9022e 0x292449686c3097e 0x1edc3e08c31133e 0x3ac1c5888f058e))))) (q (q (q (q (w 0xb5c2898a7901ae 0x2f8405c81db109a 0x2afc3b580cb10e2 0x237c3f186d9019a) (w 0x213402780bf057a 0x87e03180310db2 0x24dc1a984f913f1 0xfe436282df150a)) (q (w 0x29e40748289096a 0xaf43f186d90a26 0x87c3d1892f03b6 0xc442688df009e) (w 0x212a018c6d900c6 0x170c4b4404f8622 0x52448c421f8b6e 0x52632c867116f6))) (q (q (w 0x90e48c85c31241 0x13e0188329009d 0x13c42683171221 0x21440940318062) (w 0x19fc42a83830a1a 0x16f460286b5148a 0x2e433688570c52 0x273463780bf019a)) (q (w 0x1a2c16b850906ee 0xc4442582bd10a6 0x1f5c39d8750809f 0x14dc0da85490fbe) (w 0xb6421c4085857a 0x27b442a862f1896 0x141433688450cf2 0xa264298377139a)))) (q (q (q (w 0xc4402780851095 0xa241bb89d50bda 0x2102027c2d70a12 0xe0c1d0850d0142) (w 0xb1e34586b5148a 0x1adc1a6cc4b05b1 0x18ec24e86290bae 0x19fc188884b058e)) (q (w 0x31bc027840f09ae 0x14241bb89d5139a 0x1a2c423884505ae 0x30fc41f404f8cda) (w 0xb1e2618a6709f2 0x14ec52b8bc11399 0x21540d683530c52 0xb8416f86b515e6))) (q (q (w 0x1d9c3758c9d1946 0x19e42de82c70f6e 0xaf4429866d0d16 0x18c21aec3111096) (w 0x12740018ae504b2 0x21540d781b306a6 0xb7c35a8af3066e 0x331c0b08ca305c2)) (q (w 0x1b643b386eb193a 0x215c0ed82bd0d16 0xcdc3db82c6866f 0x19e4188884b06ba) (w 0x135c33f42c78cda 0xe2e33685b106bb 0xcdc1fc87c10995 0x2bcc286838b10ae)))))) (q (q (q (q (q (w 0x1fbc42a8c4b05b2 0x19e4188884b057a 0xb1c207866d108a 0x18c4238863009e) (w 0x32bc521404f8062 0x12fc541876507b6 0x76c1e087e314b2 0x1f5219bc3f9057a)) (q (w 0x27342f684f9033e 0x1ad20cfc3df13aa 0x21a41af82d90c56 0x1a2c1ba837710f2) (w 0x5c0d481368717 0xf062f686ec826f 0x2c24250c5ed0109 0x19543f744bb836a))) (q (q (w 0x6d417146179442 0xca402742e387be 0x18b64d7846a809f 0xb7412c8755153e) (w 0x2a0c4ea835305e2 0x2143f185ed0bde 0xaf40ed8537036a 0x173c488892f126e)) (q (w 0x19fc49883170b92 0x19b445984d302b6 0x1484050888e8ca3 0x1ad452283830a1a) (w 0xe0c19b46678d16 0x24c449b86b70952 0x199c3148623093a 0x19b434583171222)))) (q (q (q (w 0x33405f8651125a 0xd2427c806311be 0x2bca19bc0cb10e2 0x127634586b5093a) (w 0xcde34583370d3d 0x223c1c1850d0141 0x18ac3a486b5148a 0x28448846678d16)) (q (w 0x2dfc44783830a1a 0x18ac3a486b5148a 0x7fc31c46ad8d16 0x2b7c1bc8a970ada) (w 0x12a43de85ed0f2e 0xd2449b899f0d36 0x127430786250a1a 0xfe434586b515e6))) (q (q (w 0x223c28a80a083ff 0xe0c1ad83af1222 0xbc4356893103fe 0x1944496833706fe) (w 0x32c06680bf10e2 0x19b4459806311be 0x244425d892e83ff 0x19fc49883170b92)) (q (w 0x19b434584d302b6 0x1adc1a5866a866f 0x2c9411a84e909d6 0x2754465869f0c06) (w 0xd2e336868b1166 0xbc416f868310e1 0x2f8c314834b06a6 0x1fbc49785b10a76))))) (q (q (q (q (w 0xc5c48882bd0cce 0x27521bcc66d1166 0x1ecc1a987b50fe2 0x24bc5358ad105c6) (w 0x61448842e3925a 0x1acc35b860f06b6 0x26ac51684cb0a1a 0x180c27c84c30f5a)) (q (w 0x1a2c45989d50d3e 0x28b423d828e8953 0xb7c3aa89af1356 0xd4c18b8911057a) (w 0xde449883f90952 0x7fc19b892d05c6 0x213446f893d0cda 0x1b640318031009e))) (q (q (w 0xca418e88488063 0x2b7c21d404f8062 0x1eec3de87d90f2e 0x24045488a510a6e) (w 0x7fe1fc840f11b6 0x1b1448185b71211 0x2a44331428f83fe 0x1332171c40f1202)) (q (w 0x334c0c24337840e 0x1ad4579860f0a1a 0x23e21bcc3f90d16 0xc4027884d0646) (w 0x32c50c8a668063 0x144c073872e809f 0x1cb4143443b818e 0x2ab45a9820d057e)))) (q (q (q (w 0x1c143838a110e6e 0x194421810701ca 0x26ea143c0c70302 0x223427c80e102de) (w 0xd7c34783a50d3e 0x2c1c3268621046a 0xa1c4188b8f096e 0x10ec48c88af036a)) (q (w 0x16f42af8513018e 0x11ee0c08a8e850f 0x222c1c187e1165d 0x18841af83a50792) (w 0xacc25b864d0c1e 0x1c2c415847b105e 0x133c3e08a5f0ece 0x144c45588f701ce))) (q (q (w 0x5bc42144a98b7a 0xaa432744bb81c2 0x15542ab842b18b6 0x15b62de85f50a76) (w 0x18e601882870951 0x194646d843b11b9 0xc4328856d0c71 0x10ec490463980c6)) (q (w 0xc431c86639212 0x1a3c58f83948c73 0xf241cb829d054e 0x19fc3628638853b) (w 0xe5e2de831d0622 0x10ec490856d050d 0x20ba143c6c50ca2 0x1f040c9870b08f6))))))) (q (q (q (q (q (q (w 0x39c61984cf10da 0xa1c31cc16311ee 0x19fc1888651072e 0xc403185bd063a) (w 0x1b1433142878a26 0x7ec2a188e6872f 0x279c0818a9b098a 0x297c32b870b0dd6)) (q (w 0x29e434087c10f76 0x39c15e87a1099e 0x1a44074543818e 0x245c46e8a931242) (w 0x23fa331c0c70a86 0x16c42db8663051e 0x135c33f831d0622 0xc407d8063050e))) (q (q (w 0x14c442142878a26 0x2c2a147c0c70a26 0x2c2a298ca110fb2 0x1edc3d986eb0f6a) (w 0x14c43dd8c31102a 0xf8c1f387db0fea 0x31c29b81b51442 0x324a298c28f0d8a)) (q (w 0x12dc32746638302 0x90c333c67f09ae 0x1c2c3318831171e 0x287c27c84c30f6e) (w 0xe5c29889190bea 0x31c16b80fb0d8a 0x18c48d88dd0852 0xc4401882870876)))) (q (q (q (w 0xacc25b80988d5b 0x11ec2e7882f0ad2 0x1b9c381865511fe 0x39c0ed8a3b14f2) (w 0x1ef456f88db0133 0x240c47b80e7099e 0xc741cb46af863a 0x195464b87bc8d67)) (q (w 0x76c0738a79099e 0x1cb648188f710a2 0xc4428986af0d65 0xc403182870d5a) (w 0x1ab632a8a20850f 0x28a402083e30989 0x1ace54d875b1422 0x1c7450881b51535))) (q (q (w 0x39c65b872f8ec2 0x1fbc3594751818e 0xaf407380c7036a 0x1c2c0fd81028d67) (w 0x137453c87c11536 0x31c07382bd099e 0x1dae39584ce8ed3 0x1d1c08181cd0e05)) (q (w 0xbdc54d81af03f6 0x1c7426e838d071e 0x31c07382bd0ea2 0xe3c0f28656839b) (w 0x14fc3408a5f007e 0x133c3b58a791026 0x39c06385430f42 0xf7c30b41e5857a))))) (q (q (q (q (w 0x7343b44617836a 0x31c3d186b2839b 0x245c3d1895a8caf 0x1cac5c046b38c2e) (w 0x38428e876a8e57 0x76c07380048e8f 0x1d4648188f711fe 0x15542ab837518b5)) (q (w 0x1de62fa876995ca 0x19641cb85311232 0x246c16b84290cb6 0xc4337843b11ba) (w 0x14c603182870ce2 0x14c23f0c2d7072d 0xa1c33887e10b9e 0x181c0a445318062))) (q (q (w 0x14c448b86b307f2 0x246c46e87e10c6a 0xc403180c70876 0x52614386710cde) (w 0x1cb407387e50131 0xc74289890311ee 0xa1c01886710cde 0xc7446d40998292)) (q (w 0x18c0a48099050f 0x14740b288428133 0xe44409414981c2 0x2c4c5ba41658a3a) (w 0x2a6c3ad87091452 0x150c1568975036a 0x1bb228ec0c701ce 0x1edc3d986eb0f6a)))) (q (q (q (w 0x13e45bd89cc8a63 0x17b42988a670986 0x246434581b51612 0x145425d46b3924e) (w 0x299c5ef85488e5b 0x17b43ac85310f6a 0x1f860da8b0905ca 0x26428e83110d65)) (q (w 0x1ace0318031018e 0x2a6c0ea81af0eed 0x137417b82f50a96 0xaf4214872d0e3a) (w 0x1dde06382eb01ce 0x232c3f2c4e902f5 0x201a3f7c68b0d3e 0x1edc37580818102))) (q (q (w 0x299c12c87f181ca 0x2dec1af880f852e 0x2bcc24e87ef06a6 0x249c4578c4b05b2) (w 0x14fc3bb80c70852 0x26435983110fdf 0x39c15646b38062 0x205c18888dc902f)) (q (w 0xc403186b311ea 0xc7448746b38132 0xa72412c68b1037 0x47444586350742) (w 0x128c054411d9156 0x14cc1e382d900b2 0x50c0b78439020a 0x1f2423d882f023a)))))) (q (q (q (q (q (w 0x14143e089ab0e16 0x22ac5408639099e 0xbac18e890f060e 0x1a7c27c869d01ce) (w 0x4762af80a9904a 0x1f0412a876701a9 0x18e435784cf07ba 0x2a4487830703b6)) (q (w 0x39c1758063063a 0x1acc08e88250d3a 0x2a02054c0310132 0x2a4357c37706e2) (w 0xc1c56740a98062 0x273427c831d1053 0x1404414482b8d16 0x20ac1bb837110da))) (q (q (w 0x264054881b0d16 0x2a601880e70d66 0xb64282849d0035 0xc7448788ab1502) (w 0x1a7c34e84790c06 0x6a357c6af104a 0xb64579849d09d2 0x22ac46589cd1896)) (q (w 0x3092414c31d121e 0x243c4128179060e 0x20a41bb837110da 0x26401880a90d5e) (w 0xc4447b40a98d66 0x1acc0548825863a 0x2a603186b3050e 0xa1e28e853f0eed)))) (q (q (q (w 0x19c447a89271036 0xc403180a90cda 0x1cbc17b40998132 0x195a054c0e7057a) (w 0x144c0e68acf09f6 0x237c14380e7018e 0x18c01880991252 0x1bac3ec83c08caf)) (q (w 0x13e43e087bb0d46 0x2c2a1e0cacf099e 0xf8c3ed87f50d8a 0xb9432a804d106e) (w 0x1ecc37587b5155a 0x144c1e081b50f6e 0x17ec266404d818e 0x120427c8b250d46))) (q (q (w 0x1a3402688150986 0x144c1e089290d02 0x14c4261404d818e 0x2c2434f85ed09f2) (w 0x1360da80c7009a 0x16f41d486dd0af5 0x21c449882f103de 0x20541fa83fd01ae)) (q (w 0x28a452884cf14ce 0xb943aa875b1356 0x185c496804d06a6 0x22cc49488df036a) (w 0x223c28986571222 0xc406380630e5a 0x49c4d2404d8132 0x2df40c48087005e))))) (q (q (q (q (w 0x135c215842f18b6 0x19fc2ab8c9f164a 0x300c0f885b108e6 0xbe34a868d0cc2) (w 0x327c1278245154d 0x10ac217847318b6 0x172433f85550aae 0xbc49883f9125a)) (q (w 0x1edc38586631066 0x1a5454284c307ea 0xb5c46f80fb09f2 0x1984063872d111e) (w 0x21e50f84cc805f 0x1332017c2d7005e 0x195c488802f15ca 0x134497803100c6))) (q (q (w 0x1a5c04341278132 0x14ca0c4c92f05ae 0xbc455c887116ce 0x198c40386f304b2) (w 0x1bac38b87cb1506 0x3740d781b30e16 0x2c243db89e701ca 0x13e434c84c3159e)) (q (w 0x144c06388b31252 0x62404381f186a6 0x237c026892f024e 0x264018806305ae) (w 0x24c460b8936809b 0x1d6431586250f6a 0xbc41bf82e516fe 0x21c427c869f06a6)))) (q (q (q (w 0x17b42988a670986 0x1a2c45981b51612 0xbc41d5849c810f 0x24dc6208ae50692) (w 0x49e497868b1166 0x13e432086010d35 0x1cb4567888f00fe 0xbc41a541898d16)) (q (w 0x14ec60286290c56 0x143403f424f9166 0x18c20c4c72d0312 0x8bc601855d0b86) (w 0x2c241a48473035a 0x1ad446586010d36 0x1fc1d685210c82 0x24bc0c480e1111e))) (q (q (w 0x13449e868b010e 0x26446f86571222 0x18c01880c705ae 0x21e37582e4809b) (w 0x1340c4c33711f1 0x127c38f422f8132 0x1d94287893114be 0xbd440986290ec2)) (q (w 0xba429082bb148a 0x89c11582510762 0x24bc18583dd1222 0x13447c82071252) (w 0x10da115c3830132 0xf6402c88330962 0x12fc37f847b0b92 0x279c39b8709125a)))))))) (q (q (q (q (q (q (q (w 0x1d8c3b283f507f2 0xbe43df87250ec2 0x24443a581db0dbe 0x93c30189311712) (w 0x18c46f822b0a7e 0x2ec06280b91252 0x23e44c689d509f2 0xd2424e8383009a)) (q (w 0x1a2c62980c310e2 0x264117893d0062 0xbe40a08c1c8457 0x1a40308911047a) (w 0x223c1168103075a 0xe0c3b3870b1356 0x12743db87ad02de 0xd2426189bb0902))) (q (q (w 0xa5c4388a0b09f2 0xd8a0a0c68b1252 0x2bcc1d783610162 0xc411581408163) (w 0x13447c806311be 0x18e04c822f127a 0x18c073830b1221 0x26402688f90062)) (q (w 0x24f432b81888063 0xc433889110cda 0x31c05440318132 0xc41948932809b) (w 0x26618e890480c7 0x2472054c859051e 0x216440b81418622 0x24cc03180a9131e)))) (q (q (q (w 0xc449980990062 0x2164073814080c7 0x18c01889330652 0x40c5c28a9a8063) (w 0x1e7438187550ec2 0x23ac48e82bd1312 0x17842f183270622 0x187c2bc4063818e)) (q (w 0x31bc42e8a350133 0x160442a84f50b36 0x15b451a8c228153 0xf240548ac9180a) (w 0xe4442b88410316 0x204c0e981db0706 0x1a9433f84d714f2 0x212c19388470a26))) (q (q (w 0x14241bb80b90622 0x5062c0831d0652 0x124115c3f3086d 0x7cc257822f8012) (w 0x141c04d8a8910ba 0x13d4054859b18de 0x211c188867f10aa 0xddc2c08329064e)) (q (w 0x14fc36285aa8153 0x103c33c88570152 0x1604194867f09ae 0x193a054c7ed0316) (w 0x31dc2aa84130856 0x215442e85f5175a 0x2f8405485890b1e 0x50407580ed1082))))) (q (q (q (q (w 0xc7405c850906ee 0x211c214867f09ae 0x212c15e8845064e 0x2a62c083290622) (w 0x5061fa84f907d1 0x20fc52884c306ee 0x13c42e89ab1452 0x6d42cd87550eb6)) (q (w 0xc9c42386791946 0xc4442582bd108a 0xc405485810652 0x21542b68608866f) (w 0x135c18e8857066e 0x160419483270cfe 0x1ec417043378062 0x331c3db838d0dd6))) (q (q (w 0xa427c87610986 0x29e442e80e9143e 0x76c2c787e310aa 0xaf405483370b12) (w 0xc9c18e88471096 0x135c20783110852 0xc42c083290cfe 0x50452840a98a26)) (q (w 0x1c0c4f389ab0986 0xe9441886630e0a 0x506396888d115e 0x2dec19bc68305c9) (w 0x166c490814106a6 0x237448d8919036a 0x135c18883270a86 0xc42c083290cfe)))) (q (q (q (w 0x7920a0c0c70a26 0x15b41cb41e5839a 0x14fc0f2891b0723 0x135c193831d0282) (w 0xc4421483290cfe 0xc42c080a90a26 0x20c45c786668283 0x130c3db870b0cc6)) (q (w 0x24842fa8a1f09f2 0x23742c4858f1232 0x2a406381410876 0xc441948327063a) (w 0x2422054c0310b02 0x16242cd89030952 0x135a0a0c5130c72 0xc9c188867f0722))) (q (q (w 0x79618e83291092 0x2b0448483a50679 0x79448181db0b1e 0x1d9c4558a8106ee) (w 0x1f04385847b105e 0x20940738513099e 0xc9c46d81411202 0xca433f84d71092)) (q (w 0x7962c0831d0622 0x804030816104d9 0x5040f2876b045a 0x1eec3b3870b13ce) (w 0x209407384cf0f82 0x144c054884911b6 0xc442148327063a 0xca433f84d7081e)))))) (q (q (q (q (q (w 0x1e4a054c0310b02 0x31bc42b885d0866 0xa244e685890b36 0x218c163850906ee) (w 0x160442385e9108a 0xb620a0c40f0062 0x248464a81e58bfa 0x1a2c0da859b1612)) (q (w 0x249c457891b1232 0x31c18882870fde 0x19fc26b80a90282 0x160418e83270652) (w 0x205c47a422d8062 0x162448c428991ba 0xa2414387ef045a 0x135c05481410622))) (q (q (w 0xc7419383290cfe 0x472116c0310b02 0x236c06186af0716 0x240c412890f064e) (w 0xe2c415411d863a 0x39c08e8c2502f2 0x243c3458307104a 0xacc333411d863a)) (q (w 0x16242c789091392 0x1c2c23d882f023a 0x39c18384cf0f82 0x236c48788250d16) (w 0x135c0548141045a 0xc7433f83270652 0x21c2054c0310b02 0x287c065861f0692)))) (q (q (q (w 0x24dc4988225180a 0x16842d38595125e 0xc5c2698911125a 0x19e433f832b09ca) (w 0x213449480310b02 0x24ba08ec2d70152 0x168449b89310ede 0x134c49685a70b2a)) (q (w 0x47449e867f09ca 0x19e4426832311f2 0x47605480310b02 0xd24592868d0d3d) (w 0x8b640082348283 0xbfc18082710d2a 0x15e4323864d14e2 0x28d4257861f07d2))) (q (q (w 0x19fc4598a150282 0x2d5c2f385328283 0x1edc4f3870b0f96 0x21c42808a670c0e) (w 0x39406e81411572 0x24c42898929051e 0x223c33f84d7081e 0xcb446f80c70e5a)) (q (w 0x3ec018858105ae 0xbc40f784448283 0x20cc43884b7160e 0x133c3318a6701ae) (w 0x1d6c4d587091452 0x5041a982e50eaa 0x22cc0da859b126e 0x19fc26b89310a26))))) (q (q (q (q (w 0x237c063872d111e 0xc42c082d7065a 0x1a5c0f8428781f6 0xb5c50f814103e3) (w 0x474143892f11be 0x50605484cd0152 0x7dc18a8b41051d 0x47433c8141050f)) (q (w 0x151426241418152 0x1bac4f38a9b0513 0x39c26787c10f76 0xc54488428f818e) (w 0xb1e2c4828f11be 0x287c0f8802f15c9 0x237c196858f126e 0xb1c49782d701f6))) (q (q (w 0xc408e85130282 0x2a433c82870152 0xbe0548189023a 0x50664a85fd06b5) (w 0x166c0da89371612 0x205c488831511be 0x1a2c4598031018e 0x24dc2cd88de8313)) (q (w 0x62447c82070642 0x80c17241898062 0x1c2c37588df020e 0x299c48887b7062a) (w 0xd4c1b088f9102e 0x18a431580c30696 0x14ec6028ab910e2 0x22cc0c4892f049e)))) (q (q (q (w 0x205c48841898062 0x7c6190831511f2 0x130c55c82030f89 0xcb406381271612) (w 0x81c2fa84f911f2 0x162449b8c41125e 0x24c40f888df0b1e 0xbc49e868b0312)) (q (w 0xc4054811d01f6 0x13740fe8a9a805f 0x2a606380e7009a 0x476337832910ad) (w 0x49e42384d311c9 0x4740c4c58909c9 0x7c601780310cf2 0x21542c7877910b9))) (q (q (w 0xc74193832909ca 0x196c32c85810cf2 0x7c40178031023a 0x10ec18e8902823b) (w 0x19c4337891b1842 0x23d20f8c11d005e 0x19b418e83270ca2 0xc40f885890ce2)) (q (w 0xee20f8c11d005e 0x10ec481837115ca 0x19c448d8c210cb2 0x7f633789690cde) (w 0x196448c87791241 0xc9c18e86710cb6 0x24244e48768849f 0x163c12780a91202))))))) (q (q (q (q (q (q (w 0x10a432d86590b02 0xc9c18e81fd0ce2 0x158463e86f88153 0x32dc17b86ab0ac6) (w 0x31c15e87a10e3a 0x23d446e88db01ce 0x196418e83270152 0x7f433884290cda)) (q (w 0xbc018811d03e2 0x47633c81888153 0x155c1f7824d0395 0x24b42fa8ae50aaa) (w 0xc8c2c78595126e 0x160433c84e50656 0x24bc426865b0cb2 0xc43378931023a))) (q (q (w 0x23e208ec02f0152 0x81c49b41898f16 0x7c60fb858f065a 0x7c446f83210311) (w 0x24c4336893d0062 0x47407380fb0cde 0xbc33880a91222 0x24740738062805f)) (q (w 0x216418e8311120a 0xbe01789330652 0x14d434e863f0b8d 0x104c3a282330d1e) (w 0x1f641e486df05ba 0x76406680bf0dd6 0x1eec1c1838d071e 0x204c53c83c10f82)))) (q (q (q (w 0x6d415e8513099e 0x32540f289d48063 0x2a630f864c80c7 0x1a3c4058bab0826) (w 0x32d208ec8d10d1a 0x187c20985750252 0xbb440583c90806 0x1a7434f85fd0a0a)) (q (w 0xc4075889f023a 0x64444280631336 0x2344027887f06ee 0x6d41878923057a) (w 0x1c478831b1216 0x217c36c89630002 0x187c2ba41898002 0x141420e880b0a6a))) (q (q (w 0xfd41fb83e91492 0x45c5f080590c16 0xc426a80d701da 0x6d418789230a26) (w 0x64405c83df081e 0xddc031899b110a 0x23c430b80cb10fe 0x234418d890b000e)) (q (w 0x217c36c81890002 0x200420940318002 0x83459d87d48313 0x1ecc253873b0f6a) (w 0x29243ff8a530f6e 0x1643fa860b07ee 0x35c076811717c2 0x6d428984d50d0a))))) (q (q (q (q (w 0x258c30b80b907be 0x7c6000800711e2 0xe8428680a1113d 0x1a2c64a8c370706) (w 0x21fc0c881f11336 0x16e44b186170196 0x23c436c86350062 0x248c18d890b000e)) (q (w 0xbc000885f061e 0x24037822a8063 0x100c2ba8bc3092a 0x7f628285071016) (w 0x34401a8407129d 0xd608780d30222 0xf419d81d50379 0x200c11e8a5905ba))) (q (q (w 0x1d9c39d86eb1356 0x9543ef87d70706 0x14f41f38549046e 0x14d463b841d0bda) (w 0x29427c850703fa 0xc3c49182bd006a 0xc6c48581b50a7e 0xddc000800711e2)) (q (w 0x67c4cd40358322 0xddc01a89630d8a 0x248c15e804f10fe 0xc6c48581b5061e) (w 0x44c9800711e2 0xd6000885f0db2 0x29141c1850d1025 0x67e4cd8629093a)))) (q (q (q (w 0x6843fc41bd8e22 0x1b140cf41a1819a 0x1414283880b12fa 0x6d415e804f10fe) (w 0x12720cfc001005e 0x227c362899b0742 0x141c405819f01d6 0xaf4027887f0a0a)) (q (w 0x242c0da830f1246 0xbc000885f0636 0x227c0a98056833f 0xe0c52c89bf03a6) (w 0x14f412b8255027e 0x26bc1ec843508e2 0x14c43aa8407098a 0x3442f682e1129e))) (q (q (w 0x43c06981110212 0x67c05286a30172 0x13c43f83770322 0xc3c49182bd12fa) (w 0xc6c48581b50a7e 0xbc000899310be 0x25f401880350bb2 0x400388f10a7e)) (q (w 0xf9c5db4031805e 0x316c08e8c48806b 0x17d42aa855707d6 0x1c4402bc5b30a76) (w 0xc44b88963014b 0x217c003897d0636 0x33a068c02f0002 0x181c567804501d2)))))) (q (q (q (q (q (w 0x33e0658a670a02 0x11e4087c4e91015 0x18ac1af89d5139a 0xb645798c8b093a) (w 0x32ea088c8d11896 0x14ec2fa85af110a 0x32c43f813f8e22 0x266c068840f044a)) (q (w 0x23c44be86d90222 0x248c18d890b000e 0xc44b8885f061e 0x592018c02f0002) (w 0xdd433e40d181d6 0x155c01b8c5b07e2 0x14ec2fa85af0aaa 0xbb40c4864c82a7))) (q (q (w 0x16e42fe8bab0c3e 0x23444b186c51326 0xddc068889f12fa 0x21fc28385051016) (w 0xbc0da82bd009e 0x103c36281f082cb 0xddc34e869f02ca 0x196436c804f10fe)) (q (w 0x34444f818d0cbe 0x25f401886731336 0x6d41878923057a 0x23c442f831b1216) (w 0x6260178001000e 0x21fc1bb8ae50e21 0x23c436c8513019e 0x19cc4cd8659000e)))) (q (q (q (w 0xc6c485897d0062 0x25c442f830f1246 0xc601780010312 0x33e07681d914f1) (w 0x6540c8850110fd 0x44633981108313 0x682068c2bd01a1 0x64606683e70d5a)) (q (w 0x7f20cac2710af1 0x1a7c0b2865f0cd2 0x221408e83770d3a 0x25c40da804f10fe) (w 0x139416b832500ae 0x217c1878923057a 0x1c44017897d12c6 0x15e01780310b02))) (q (q (w 0x5962aa826f0ab1 0x67e18780d11245 0x264c64a83c500c5 0x44446884e5162e) (w 0x7943244063805e 0x686219861d192a 0xc402b80631335 0x264a02bc02f12fa)) (q (w 0x16842d3897102a6 0x103c42f832509ca 0xc402b82d7005e 0x217a02bc02f12fa) (w 0xbc02b890b0636 0x18e33e83f080af 0x155c2aa81c98392 0x25c44c9853b0bea))))) (q (q (q (q (w 0x103c2c085a10b4e 0x7c618c88f083cb 0xa6420082210729 0x15a0fec3c90422) (w 0x12144ea42078d82 0x18ac576835f09d2 0xb645798c8b093a 0x21742cb88551896)) (q (w 0x81c43186730342 0xc42c0884510ae 0x12bc327422180ae 0x1a3420983eb0892) (w 0x2012112c5570aaa 0x22fa115c8e502a6 0x6ac453859f18c6 0x2fc2119c581034a))) (q (q (w 0x1984112424f95d2 0x8962fa8ae5175a 0x8940d08b5912e9 0x9be2c0822b0466) (w 0x19cc4e6849d02e1 0x141c0984171932e 0x19cc4e6849d0a0a 0x5c60b885a511ea)) (q (w 0xa1e47a85a5132d 0xa6645385a503ad 0x6400783d102c9 0x2bcc24e84e9002a) (w 0x275423c8299069a 0x14ec1438673139a 0x1604137824f0a7e 0x19242fa897482cb)))) (q (q (q (w 0xd7c47a86210b3e 0x160411984130342 0x18ac645426f86ca 0xa641a6835f058f) (w 0x9bc12782870a7e 0x18ac2bb416582ca 0xb5c192816484df 0xd7c2098a028533)) (q (w 0x25ec2fa8ae506ca 0x230c2c08a0f0b4a 0xc9447442ff8d16 0x81c14c898105fe) (w 0x88602b80310442 0xa66480859f11b5 0x17d420986210c91 0xcee1928844860f))) (q (q (w 0x283c2d2822512f5 0x25d21a5c8c30b02 0x259c47a82250b3e 0x5921c5c5810342) (w 0xbfc474438d8636 0xc941c682ff9302 0xc411082070bd2 0xdc40e4420780ae)) (q (w 0x17d40a985570aaa 0x2aac47788e70a76 0x18c2aa41c98b02 0x14ec1e785f5038a) (w 0x1a942c08aa100c7 0xe36192885c8443 0xc6448442218442 0x684031892a8723))))))))) (q (q (q (q (q (q (q (w 0x75c1c683978b02 0xc9442b42218442 0x16740e48221074b 0x88620785a90b46) (w 0x19242fa832510a9 0xabc19d835f0c42 0x8841d2833b871a 0x16a42d1859d0392)) (q (w 0xc42c08207081e 0x16944bd403180ae 0x714200405791d2 0x8944c1420787de) (w 0x231c2cf85a512d6 0xc9447542218b02 0x261c00088590442 0x886018895d005e))) (q (q (w 0x16944b583071305 0xd7c19288eb0b3e 0x2164463822106ca 0x261c000858112ee) (w 0x18a110c02f0062 0x23ac4c1896b0676 0x103c2d485a30b3a 0x25dc00085810442)) (q (w 0xc60178031130e 0x1f8c48980bf0d85 0x334415e81db0f46 0xc6c187890b1246) (w 0x261c00388f110be 0x234411289710443 0x1e94209430792c6 0x3ac44f8b2b0e2a)))) (q (q (q (w 0x18da19dc8d101ae 0x6d43b1873715be 0x221419d438d857a 0x227c0c6804f10fe) (w 0x76c1c682f701d6 0x242c49181b5057a 0x23c442f831b061e 0x8944b88987000e)) (q (w 0xc1c4cd896311a2 0x2cac32289d4809f 0xbdc075889f031a 0x266c15e838d03b6) (w 0xc3c110890b1246 0x1c478885f0636 0x13c2e28971130e 0x11ac37d404f92c6))) (q (q (w 0x313c39985ef145a 0x6341e4828314c6 0xbdc1c180eb113e 0x14dc0da838d198e) (w 0x76c18d890b057a 0xeda110c30f1246 0x1bc4369830787de 0x57c06b810b021a)) (q (w 0xaf4468818d0e2a 0xc3c491831b1216 0x3ac28a8a788677 0x27424c8434874b) (w 0x1bc401c82b90c62 0x9d40858109021a 0x57c35c85530aa2 0x63438a833b0792))))) (q (q (q (q (w 0x275430083a5113e 0x8844b88c4b069a 0xaf40ed86c51336 0xc6c187890b1246) (w 0x258c468885f0abe 0x264c4c3800711e2 0x8944b84039809e 0x23442c785891326)) (q (w 0xe4272804f8b02 0xe601789630062 0x214c42e822510a9 0x894473409d908a) (w 0x42647288a711de 0xae644982251129 0x27e464f846f0c9d 0xc94084433b8bea))) (q (q (w 0x16140008581013a 0xe400085930b16 0xaf461440398062 0x32c42f830f1246) (w 0x242c1bb887f06a6 0x276017803906e2 0x27c461589f3107d 0x164c01c837706a6)) (q (w 0xe96018809d0002 0xdc41d289fd1091 0x27400085930072 0x46427340398062) (w 0x112c3b089a50a2e 0x1dec52c887f0ab6 0x32c5f083d907b6 0x12fc1c182ed0172)))) (q (q (q (w 0x198434083c90986 0x27e4572841309f2 0x1b144c985f5175a 0x1eb43eb894712e2) (w 0xaf40db818d0fc6 0x67c491889f03b6 0x23444c383f9061e 0x19c386409d8b2a)) (q (w 0x2b9445489711072 0x11e438a40678d16 0x312c4ea89cd02be 0x19c4c9822112e2) (w 0x6341d083c90506 0x1b4c06b80eb113e 0xc3c49181db057a 0x19e2ca88d107f2))) (q (q (w 0x63444f85150311 0x274033899a82bf 0xe401886d909ca 0x242a033c02f10be) (w 0xbc42f80670636 0x266c286848c80cf 0x227c4d581b70996 0xb7c06b80eb0eaa)) (q (w 0x248c0ed82bd0da6 0x32c1fc8595061e 0x21fc272890b02be 0xd4c1bb837106be) (w 0x217c01c803100ce 0x2033c02f11a2 0xc401c80670b22 0x1c2464d887e8063)))))) (q (q (q (q (q (w 0x83444f87390252 0x20e41a880650e8e 0x104c159868f059e 0xe64688283078e) (w 0xe64033c72d113d 0x19e0c58066813b 0x1f642618a2b0dd9 0x299a0afca1113ce)) (q (w 0x5d4083870513ce 0x1d1c44f812910fe 0xb3c41c835100ca 0xf1c20982b30d1e) (w 0x7dc16b8331018e 0x198a094c8d101f6 0x299c41c87b70e16 0x21fc0a4889f031e))) (q (q (w 0xf22033c0c700ce 0xcc40638129013a 0x1c4407d81f705ae 0x276017803100ce) (w 0xd3c27881510871 0x2c3c15382cf06a2 0x8340e980651072 0x10c345828314c6)) (q (w 0x7dc16b83310736 0x227a094c1b501f6 0x1940708839031e 0xf240b181070202) (w 0x57c38287350252 0x25c464a8993162e 0x2744cd81110736 0x31c4be83310cee)))) (q (q (q (w 0x3ec01782d703ee 0x16e40d0409d8062 0xe0c4f381fc8253 0x204c4b881630f76) (w 0x144c1478c25099e 0xc3449180e7057a 0x261c00380c711a2 0x5d6186892282a3)) (q (w 0x626018802f02a1 0x10540c6c29710fd 0x248c14780e7033f 0x266c088830d12e2) (w 0x27447880070312 0x25f44c38031018e 0x1364016409d805e 0x474405869d0806))) (q (q (w 0x2d742dc88851756 0x3ec33d8711023b 0x3ec08e818c8313 0x624182892301ce) (w 0x47601780310a7e 0x6260b185131849 0x25f44b1811d0e21 0x476017809d1216)) (q (w 0x16cc46882250e21 0x20e41b3887e831b 0x258c0c68970836f 0xbc4be811d005e) (w 0xaec0de880a823b 0x2e433d82e916ba 0x94418289230ce6 0x4444eb84790a7a))))) (q (q (q (q (w 0x36c5db418d93aa 0x30741c180610912 0x26ac1b982550206 0x279c0b187670e16) (w 0x26ec56787b70f5a 0x39c0c680e70986 0x11e429e83051246 0x275c09489d509f2)) (q (w 0x3ec08e899b0222 0x258c468894d0062 0xbc04e890b12fa 0xbc04e890b03e2) (w 0x55c22782d0813b 0x15fc2dc8281103e 0x19a426583f50af6 0x112c181851b0cca))) (q (q (w 0xf9c02087db01ae 0x131427c84fd0a06 0x28444d58a290986 0x6d417287550eb6) (w 0x258c4a6898712e2 0x19dc43f8149113e 0x292020c97d03de 0x258c198804103ee)) (q (w 0x242c1af835312fa 0x52444f82ed03ee 0xdc41bb887f1502 0x19c468837501f6) (w 0xbc04e83711216 0xb6416340418062 0x152a052c35f06ea 0xc344918513051e)))) (q (q (q (w 0x36e4c38007129a 0x2944cd804111e2 0x2741a983711216 0xbc4be88d10062) (w 0xc0c0f7822c8083 0x6d44b8409d8cee 0x23442098039175a 0x7dc198890b018e)) (q (w 0xe641e4871101f6 0x242c06384bb113e 0xe607d81f70662 0xbc018890b00ce) (w 0x7dc1988213023b 0xc401780fb009e 0x55e63c8ace8293 0x20e40c788a90539))) (q (q (w 0x25c40af87050cc6 0x6361cd80c711a2 0x1c540c6860113a9 0x14340ab80e1113e) (w 0x1320abc0c70086 0x55c491804d83b6 0xc448581491336 0xbc027894d130e)) (q (w 0x20e414682048293 0x1b7c1b381ad0e8a 0x2e4062867b05d2 0x23444a6898701f6) (w 0x13e414f8394831b 0x6340c48b0d0792 0xe0c1c786111326 0xbe42b483ff113e))))))) (q (q (q (q (q (q (w 0x1d9c56f856b04fa 0xaec32a82c3058a 0x29e43e087bd0e66 0xbc46884cf1476) (w 0x6260ed803101ce 0x6220c6c5c50449 0x524017804f0a26 0x63e18289228313)) (q (w 0x6260a4802f0312 0x12c410480590869 0x20e41ec81ad07ea 0x11ec25f82e90ad6) (w 0x1eb415d865515be 0x29e43de87030e66 0x39c0ed84cf1476 0x2d74491880b09b2))) (q (q (w 0x3ec05c867b060a 0x275423c84f9009e 0x275c27c8b0d13ae 0x1bf2027c3051246) (w 0xf2412a853d053e 0x227c1d0818b06de 0x11e4468867b0a2a 0x62e28689d713aa)) (q (w 0x26ec14b8181036d 0x234428a889f0742 0x6de07389d709f2 0x130c3db8c8f0f59) (w 0x13c0c581b6837b 0x7dc182892301f6 0xbc0a481891336 0x31cc34f404f8062)))) (q (q (q (w 0x29e427c87bb0ac2 0x39c15e8acf099e 0x261c0038175018e 0x5262898031005e) (w 0x5240c4c3191215 0x6de017804f11e2 0x67c0fec0e70f41 0x6240cfc0e7018e)) (q (w 0x266c345830d1246 0xc402788f1036e 0xecc309404f805e 0x14dc0da8a2107ce) (w 0x13c02041898b1e 0x299a020c02f12c6 0x1d0a027c2970fe2 0x130c1fe84fd0a06))) (q (q (w 0x1d6c4d58a290996 0x1b5c0d982e50eaa 0x8360da8b08836f 0xd4c4a68987009d) (w 0xddc43f80311502 0xd7c12c83711216 0x13e01788d10082 0x242c018835301b5)) (q (w 0x5d206dc02f06e2 0x67c04b417583fa 0x36c4cd868b02ea 0xbc1b8890b0062) (w 0x10402788f1012f 0x63448c4041805e 0x13e45789171242 0x7dc4ad822b149d))))) (q (q (q (q (w 0xf2c4ed40db8b26 0x8cc4664175879a 0x592110c5a503ee 0xb5c06d834b0d82) (w 0x36e000859303ee 0x23fc484818d0531 0x89611085a503ee 0x25bc43e834d02e1)) (q (w 0x1b0417f838b050e 0x16942cf81f70186 0x5c600082210b26 0x584115c305009d) (w 0x8043b389e704da 0x1f043dd806100ba 0x16942cf84cf0ed6 0x5d400080db044a))) (q (q (w 0x174073822a80bb 0x167c06d822502e2 0x144c02ec0010b4a 0x19cc1a68af281b7) (w 0xe2c4cb896f02e3 0x17428680db05fe 0x164c2d2859f03ee 0xbfa02ec0010442)) (q (w 0xdc436080db82ca 0x40fb859300ba 0xe2c2c282fe80bb 0x5962c088a70212) (w 0x5d648181a1121d 0x249c48b81291235 0xa3c0d0c30d0253 0x42c0858502ea)))) (q (q (q (w 0x25d40c689668443 0x204c0b18b30831b 0x146407382bd184a 0xc34572804f1202) (w 0x3ec110818d0d16 0x22fa110c319055e 0x2b9445588af051e 0x23643458319061a)) (q (w 0x88600081650442 0xc3449081fd0721 0x88447789970d16 0x11e43f241fd8d96) (w 0x27344ea86b7093a 0x24543458673069a 0x88618689271346 0x7f602e86c103f9))) (q (q (w 0xc3445742258a26 0x23d402183308457 0x7f4286805d01f6 0xbc0188041044a) (w 0x14a429789ba845b 0x143428a81bf018e 0x8940fe823381ce 0x10400085850062)) (q (w 0x684186891484ab 0x429f858504aa 0x8b40188041044a 0x2a0414b887684ab) (w 0xabc15c815d0676 0xa5c43e418d831a 0x265c24d889d02ba 0x1454119858b031a)))))) (q (q (q (q (q (w 0x1434000858101f6 0x954116822503fa 0x57601880e70082 0x152c54d8263196d) (w 0x10a407384dd0e3a 0x263a0c6c2bd05d6 0x5c64bb896b02e2 0x10020dfc18d037d)) (q (w 0x32dc0d68145081a 0x243c47e89811536 0x31e413241458002 0x240c1a68c988467) (w 0x514345823311c6 0x5c426e871d037e 0xc4073850d0002 0x6320a2c2eb0852))) (q (q (w 0x684110418d8466 0x13e186804e8343 0x574027858b0341 0x104112800104aa) (w 0x2332027c22d0062 0x16142cb88c3186e 0x10c06388af031a 0x231c46c88ab0d16)) (q (w 0x7f42868001009e 0x10e0188041044a 0x165c29f8165049d 0x15a027c0010632) (w 0x18d42c5834d1932 0x23d408488e70d16 0x402783190b02 0xc64453404f8a1a)))) (q (q (q (w 0x7f41128043009e 0x10e018804100ba 0x238a027c30d1231 0x161429f858102ea) (w 0x1c24514816a80af 0x1d6c4d789ab1312 0x42615e89a90eaa 0x15c08481291229)) (q (w 0x161406d830d0852 0x21b202bc0010a7e 0x39c2148109052e 0xdc41bb8a8105d6) (w 0x1894477412986a6 0x36c46e858b16fe 0x18941df40db91ea 0x268a0aec5f50c92))) (q (q (w 0x5741868927014a 0x4a406d82a3009e 0x42c0835f00ae 0xd941ba835300ba) (w 0x1b041b883771502 0x13e01880410086 0x229c45581090455 0xdc4540804f116a)) (q (w 0x174021835306ee 0x185a020c0410062 0x13e405540438b42 0x202027c4b5150a) (w 0x13a02bc6eb04b2 0x3742ca8aef07b2 0x54c4be83f90e56 0x2534021897103ee))))) (q (q (q (q (w 0x242c0638069130e 0xbc0188041081e 0xf6c26f8424809f 0x309c2e984cb0986) (w 0x1d6c15d89ab1452 0x7bc04083030eaa 0xddc1af887f04b2 0x23444a6898706a6)) (q (w 0x37401c897d0cee 0x19c3b580d701ca 0x10c0e689230732 0x1d1c44f894d130e) (w 0xc448580c700d2 0xbc02789930b4e 0x15c43f40398082 0xd4c1bb835f0f82))) (q (q (w 0x3941fc811d0996 0x169c289876b0072 0x104034804f1326 0x31c468894d130e) (w 0xe6018802f1216 0x25c0a4815112f9 0xe44788031005e 0x276a01cc02f1216)) (q (w 0x43b58419082e 0x17843ce404f81ce 0x1a9c65b87610e3a 0x31c15e804f0d52) (w 0x10a407380010b3a 0x18841af405785d6 0xabc02ec0630c92 0x250c48489031392)))) (q (q (q (w 0x172031c5811156 0xabc48c891b0bea 0x19e2c0830d00bb 0x1c8c2a040818002) (w 0x340d281ab117e 0x2041868920801b 0x16a40e4800d0b22 0x42d1859d0b02)) (q (w 0x7240318057081e 0x16a42d1859d0b22 0x103c01880390002 0x13e444c400d8082) (w 0xf7c4f387d914fe 0x108429684ce8073 0x1c143ca87bb020a 0xf7c29380b90072))) (q (q (w 0x25f201cc0e700d2 0x1dac373867b027e 0x39c03480fb081e 0xdc401c89710a26) (w 0xc4020802f001a 0x16540f2897c80af 0x20402b818e8103 0xbc00683710082)) (w 0x15e017800d03e2 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,3456759802112509794809503356645026060241616900),(2,463926291855622166),(3,136350784110696),(6,1139516820677451840),(7,119860593524869),(8,549711270910478348705445650567),(9,11342250036),(10,119860593524871),(12,119860593524883),(13,981897982156111924),(14,1116985623434821697),(20,8458012414493703604840307800293382),(22,71637415128356456089854150),(23,16980582464),(24,139101173448728),(26,2069055867037116163483543460265990),(28,5131915149886374635475016618418201),(30,12618906069084391374855),(32,139101173514304),(33,454903698095939604),(35,477417298320597017),(37,72241878047170969931948228),(38,32040334546334672830668825),(39,4464535444338549923860),(40,1040433780048076967),(41,76468395477318918742646806),(43,1139516817120624704),(46,344405803023377008015894192820454593167414),(47,12101532526851450544135),(49,344398989938835110922253321863049436233780),(51,42041723922646797153832723170923937846),(53,178283313818643190094904737796),(57,138551417552948),(58,23295503726829033586934484060568549337698497085460),(59,1148550411634647206),(60,30528218014090309706874897),(61,8458012414493703636367154459328518),(62,2941237),(63,77078356052838581608562718),(64,626472620216009515332878802985),(65,9408979019151762096290),(66,32644834516288609951588393),(67,1950091627557322772),(69,819740904289386517),(73,631425892784853725417055871134),(74,188021186420755),(76,8892375605649039999142),(77,136904701436071),(78,340320752233440098372717451361705985810582),(79,20871626774),(80,423372453524709407),(84,8892375605649107181744),(86,631424986976153428354602909855),(87,32039854962522750940889106),(88,631425893670464096131559473311),(89,5071211535724598421478847825551515),(91,63475173286816934754680979),(96,1261037034802487321),(103,423368604898369543),(104,69822679785503),(106,1396220891536605206),(108,138550545940501),(111,11437274089914821238809),(113,10330424401798990340103),(119,163424406791147737239764647940),(123,1135007722082852996),(124,35736208482324),(126,1148550411030225055),(127,9335097462319430082761),(132,19949489880657345776918548),(135,9150589484786702188664),(136,77078356169953623471038584),(138,9408947493956987871391),(141,2150128559605231334346751075393563),(143,13208364209366676987945),(144,139654620708929),(146,498232874412924257371370953789574434185257),(147,9187455922190305001496),(150,27039040427022260400586103174857123343236390338564),(152,981897982156013608),(155,1126035161941229731),(160,77078356138431724748464290),(162,1551065094308934761393301800224613019522376512735875096596),(166,67405731727066671241920652),(171,347130056125239414084166675111396675756057),(173,136904701452441),(175,1032518464258541976166102016020),(176,170427993604115),(179,77078356138427326098120900),(184,626464762382563895886088028260),(185,86871619674145),(187,9150287705672744706070),(189,981897982156128310),(194,108202919607636518030991401),(196,153825244208546616794779513455984005758982),(197,347130056125239414084093104334276727136277),(200,3837377681475043098629),(202,8781695141206178537647),(203,1563334791506606712493949942461047613876467995346651521046),(204,92915846938689),(205,8781695141208258961583),(206,75564874335441879613825181),(207,5132068674704037327889876270882841),(209,1148554810352263394),(219,4382240728350559080880033260569272114877710342),(220,5172640915810248617503006563475606),(222,272378244514537281425355489300),(223,302200652011544600342353998342299356176404),(228,5131944864076456216780372924203048),(229,810742502202318980),(231,1026915284316102788),(232,631424986976153405264858177588),(235,734156016010969188),(239,5172640920948146551959222582755485),(241,189326759701422121086520751595682648800481188025532439),(243,77078356133919875562078238),(244,50581226119188),(245,131953609678902),(246,9408879935013365555335),(248,1116998822607650856),(249,819750800968704134),(250,1035923583082487942),(252,10921269719486788083750),(255,564555065774694086767465275444),(259,1040457421494231173),(262,76473782525567191029719060),(265,1139547057448484959),(267,5132046388157991749413516550095005),(268,126039851215757381370191925),(269,631425893485965112055130505375),(270,14905446628856175190060),(271,1121528814003601508),(272,42041703622904521794892468634763730998),(273,138553096519884),(279,574473094674898860917516460167),(280,42374274434318294425147974603161960472),(281,77078355899640876993077273),(282,102266259734690),(284,11363649248705133297709),(285,35737684926489),(286,170428463505427),(287,414360306131959828),(288,33853944744784538091667493),(289,9187527987483609169974),(297,76473450452706948768088221),(301,67963069564372893894241612690201296902),(302,819754098428919829),(303,13134568226422474448932),(304,17614380569795091252955042655789940760),(308,5172633493913111335482022271983638),(309,1261043631872221204),(311,77078097843478997297914022),(322,14905446628855839596585),(324,1531281604444725268),(327,3874271170722108186649),(331,15944596504596),(342,77078356174360454262628374),(344,631425893780581545194084180021),(347,3800484193328966434857),(362,34154847944022551831978004),(365,454893802491117573),(369,564555063413402752342502572073),(374,869299742987010207),(375,9408699767386824523935),(376,1139514621251829917),(381,35737819299871),(387,70126147119322280666112071),(410,382494994617071323147317343962337995046932),(411,270245117116522516),(412,851279847053607069),(413,76473450466229843553288348),(414,810734804546076693),(415,76171182117838041390874820),(416,869298643609600157),(417,9408924974859943256233),(418,76171219038349435975893196),(420,9335047910077265846336),(429,1148522920622260386),(430,1121531562716364952),(431,1139516821281816738),(432,1139514621721690274),(433,77078097798411661318832287),(438,136904768807128),(444,5172640920947002498004342903595049),(445,1148557009375109293),(454,11474338740137988890665),(459,344405803003094598412463883325393467285609),(462,9187379361550019887128),(465,860288145685758111),(473,1842008532686258180),(487,9335137994716478775460),(489,896305396087570564),(490,14631461010),(491,15436906723),(494,9408979020254293754028),(500,5132058769069541985837987443212450),(504,112163609419908),(505,125358017388676),(509,2693472360231642251271),(514,6641530456666758389782),(516,1535784104560762918),(517,113263121064070),(520,76473782548131927001776290),(526,3837377684776195489828),(527,5172623588277066692111766601851025),(532,1491011),(536,138555176591384),(537,9408924972108614082722),(540,9408979023552157565086),(543,9335178522162974015650),(544,12396716470724299653136),(545,14905446628856040955950),(546,4888635188480499354405059534512278),(547,626470506366937855769185632413),(549,15053020595190753755202),(552,13208337187768711503919),(554,631424986976139917556459077794),(555,77078356138432821441503394),(556,119860593524899),(559,9076843046387410583591),(563,1842008533156143110),(564,9335137994714465509540),(573,1261030437330010129),(577,8194861034739966328879498849067058),(581,35737819324445),(582,9408839372927153725590),(583,1148548761762783391),(584,72846562344937563495145669),(589,1080962876816883733),(590,1148557009710866622),(591,1878058226131181645),(592,71632692198860400835862569),(594,1477237857684365380),(597,8892393620597171101872),(606,7221164273383223972913916424822805),(608,186930197921812),(611,27807802878564067291856908),(624,1585317101982449691),(625,8006697660043565269044),(635,42041825436217687947984793133521322141),(644,98966516727829),(652,1026919681288339477),(654,5132066192778407128161976882372633),(657,131953475461172),(664,103064911087296948547690516),(668,306275013378646036),(675,344407132251375261556224412569529584132116),(691,631425893485965129097560735903),(695,1085469776657326242),(696,1112516666678870180),(697,131404995559591),(702,77077913371520365246292130),(730,596747854320938922644857962632),(736,31435871780650792790573081),(742,32039965665502441481871366),(744,131954817695809),(749,6612798422729536300421297610293289),(754,2843689419446627945842752006363852375958224916),(757,123625283092449297627758596),(760,1639371844329504812),(761,13503584177088541343790),(774,3984965149814021496868),(779,3837377671029682675732),(780,1612345298226061350),(781,1396151622304055327),(790,1860040526133649446),(791,42374274431838183032597230798696022040),(792,1080995317645164718),(793,72846562326915467196104877),(795,7261835529744121302002566739337252),(798,626473226634503924777362038946),(800,9408843892471847182400),(801,631425893670518104690860949528),(817,1261030437329993745),(819,616568497394419297189232836753),(829,1116978479696379925),(830,139101979844796),(835,77078356138414129206861986),(836,131951596412952),(848,77078245219249010892857498),(854,3837377668280769347604),(860,140203706269886),(861,1035927980457377815),(862,711654513232298005),(863,68915413009811295680380948),(867,9408979020804116619421),(870,9335097462319832473769),(873,315282213841453078),(874,315282212633387028),(875,1769950938648330244),(876,548888),(877,2810165),(878,9076820505846399418518),(879,1823994134176776196),(880,1878141249326121028),(881,9224412492627606724791),(882,3991977687542609296293890848450006720660520964),(883,3800452657685006196758),(884,1121531562716373145),(885,3547445),(888,9150301217023463555192),(890,1112492474201571476),(891,9408843892471176093750),(894,631406246227570903356657623197),(896,57429843203460139597349006),(900,3514649),(901,3547417),(902,31133566412661804285370376),(905,76473450452714096398680092),(906,9408956492908697215096),(907,3547421),(908,3547423),(909,9335178537555465273437),(910,93997893635177293057015828),(911,6936846558870360396928066777137156),(912,19949305399697012900945941),(915,4058752127208975482953),(916,42374274429365023369301643267086213240),(917,3800358055702337585160),(918,2080579604),(920,5172640921553347552238305503600760),(923,3481897),(925,3547433),(926,277331514832712041192136687620),(927,2271892346101135253292025345753104),(928,1148555905367113890),(929,14499618272979467206722),(930,1819512527466643500),(932,1148557008703971487),(934,8376897640729628997028321618444292),(935,17614380569794185296514143875334610965),(936,569512871077681204204363128857),(937,15237560095721850101786),(939,11400556238304780271652),(942,980486596373007170792585642030),(943,3984965149814424305732),(947,3547447),(950,9408965514402811355295),(952,881516076001036457593285656644),(953,105565196902452),(959,3547457),(960,17046577217),(961,247610980104290664207699984388),(962,77077913191360984840945823),(963,8892375604549394178212),(964,1148555360108077151),(966,262474421489111940856354586628),(967,3252551),(968,1396207697397170198),(969,9408924972659309617328),(971,3481929),(972,3514697),(973,423374102792151071),(975,35737819324447),(978,77077212197062438848536726),(979,1148554810352263267),(983,71335183677961896854094021),(986,3481957),(988,1148553160883462334),(991,31435871654545605177688086),(993,864771401797632064),(995,1143994578694602878),(998,8560226109437798056007),(999,1080983771162443888),(1000,315287711735234591),(1001,981897982155882520),(1004,3416421),(1005,1842008533156159492),(1008,42041906538598447413806445968455180308),(1009,56628540227591),(1012,112163609419941),(1017,17047715905),(1019,14462814868921438027822),(1021,126034354072493372836585513),(1023,6896281739058151410905390025973766),(1025,227057339220018),(1027,51177427936563469212387987541813526534),(1028,1148557008100057247),(1029,1117012568181407864),(1030,138555176591414),(1031,3549684143876860696452596303601684),(1032,99510097608728),(1033,423372453524684822),(1034,841831266974871994550360137748),(1036,1396151622304153631),(1038,5132046386041928847735396098187420),(1039,9335178533160573698252),(1040,1035937877538168884),(1041,1531279403542552601),(1043,631425893670432554441829171358),(1046,9335097462319832539309),(1051,13134550210374361489413),(1057,423355958836772884),(1063,136355548954689),(1096,711649014467035166),(1101,13135613061535890161741),(1110,1148554810352263390),(1112,1121527164670107874),(1115,1144039663100477509),(1122,86441664383096057816621070),(1125,140204712763580),(1131,13208364209916567396425),(1167,123322977864099390194040898),(1178,3992255357787822697983132766719908444970729476),(1183,1062977070777794597),(1187,107598235332395619991330857),(1195,3394507171931082620936),(1206,8781690634857772146854),(1212,32040039443471534716403716),(1218,131954281226304),(1220,27716837426),(1222,1139514621720789020),(1224,9408924972109151125670),(1231,188023401332809),(1232,22952075343),(1236,1387141674270367769),(1237,3383639),(1239,3383607),(1240,18740379517029239962648584),(1242,257506036793989633953746812936),(1244,1261038134381191188),(1245,414348759582031892),(1246,1261038133911388168),(1251,1062970470419120180),(1254,140204712886460),(1256,423388947205881876),(1257,1085498367650930864),(1258,140204713017532),(1262,99516070953000),(1267,3416405),(1269,3468402261008142565396),(1270,8596867351469420511256),(1272,35187996295192),(1277,139104060145843),(1283,139104999931965),(1284,27984953364),(1285,1139548159443640477),(1288,3416373),(1289,92919001186358),(1290,1139543210634739869),(1291,2793781),(1293,306273915075067924),(1294,306275014788022292),(1295,76473745654667421699965096),(1296,3837377684774584614932),(1298,140204444549336),(1299,8560262111291681079320),(1300,3514709),(1302,3383655),(1303,7564052382712339865754),(1304,9335137999664684245200),(1305,139104999669853),(1306,1040450824827363480),(1308,9335137996364538290345),(1309,27716730902),(1310,136892821962776),(1311,462838519510496423441706004650627793494037),(1314,1148557009711120606),(1316,1837526928325197890),(1318,1387141674270367780),(1320,22952271942),(1322,9335097462319832735940),(1327,3514711),(1329,89464348029142593159110694),(1330,89464680070542517336350758),(1331,22817447965),(1332,107598124629397786098835497),(1334,869299193498804257),(1335,2150190453584585897409895756611588),(1336,1085498367650955437),(1338,100067437764742),(1340,423368604898344982),(1341,89464679944432381115809817),(1343,186923755470921),(1344,98966515687445),(1345,1787965337157812228),(1349,11363487112520941248532),(1352,1026930678283411508),(1356,1148557009711120574),(1357,1387138925356941337),(1359,1783483730447679532),(1361,267426484283635819374929559620),(1364,15827774833589406449732),(1366,1387137825643986969),(1371,22951682079),(1374,22817644612),(1375,1751936540138848260),(1378,138555176689728),(1379,84634105653533006538915848),(1380,1121523316177813670),(1382,186923755315220),(1383,51683220701204),(1385,31435871794173687307223060),(1388,463921344053166100),(1389,1261038134985170961),(1391,3481959),(1394,1139548160853319868),(1400,8892393620597372199057),(1401,1148557009710989502),(1403,77078097884006443725979810),(1409,13134550210374361751588),(1411,9335137996364538290321),(1412,9335178530949804883988),(1425,1026940575633997924),(1426,981897982156210240),(1427,131957436235919),(1428,1144034165945630846),(1430,9408663734191356371094),(1434,1148550411634647238),(1437,1639371844329504817),(1443,1139542110049312935),(1447,9408708775685859303581),(1451,1261030437799796741),(1453,106115557138460),(1454,139102919237789),(1457,13134568226422474448964),(1465,9408695262138332397718),(1467,1148556456263868446),(1468,139104999932013),(1471,9408979019151762096192),(1475,15680200863405396246536),(1478,16913006713),(1480,1603340298196131908),(1481,1148557009375166637),(1484,74357830281905344559374511),(1487,9335169515514481582200),(1488,76473007717346079250292900),(1489,8892199942722308792465),(1490,13208332683068297371689),(1491,16913399929),(1493,9150670547930928717944),(1494,1139543212245352635),(1495,19949305399692064763060228),(1499,252563344724350999821138575364),(1501,1139543210634682525),(1505,609136625549358428175966994566),(1506,1261043631872221192),(1507,16913399873),(1508,16913400000),(1509,77078245493997728710770894),(1510,9335178501271581335606),(1512,9408965512754818834591),(1513,9224480046622755741874),(1516,11437445232199360462895),(1517,11437445226701466550279),(1518,3456759802610970310560007358970267057571020804),(1520,1842008535035191302),(1521,9408961004756541432034),(1522,122608969900183),(1523,188022797033503),(1524,1139548160853319900),(1525,14647012062338903851012),(1527,8892375604549595537584),(1529,227056064118857),(1531,119687567306487366009823269),(1533,8892375604550803300525),(1535,463926293265350729),(1536,1062977070912282788),(1537,1121526065091354820),(1538,136905171460325),(1539,227055459819545),(1543,1148557009912316094),(1546,3984965149814424109076),(1549,1148557009912447198),(1550,188021186420761),(1551,1261043631469543444),(1554,423368603690278932),(1555,306277763567206420),(1561,423368603690311705),(1562,9408884439714182586569),(1563,1148555360108077278),(1565,139654083887169),(1568,9408830375070526111808),(1571,1148550410023714975),(1574,17047617601),(1575,267426484283635801780595769380),(1576,9408924972660920205478),(1578,9408979023553700946079),(1580,15348159470078624301064),(1582,136905372786904),(1583,136904701681880),(1584,76473450322097063291232388),(1586,71335183677961894706446504),(1588,9335137999664684048585),(1591,9335047910074916995096),(1592,8707908163813707849909),(1596,140204712624221),(1599,1387141674270367764),(1600,1148557009375502556),(1606,122105418783589787157012521),(1610,1148557009375518910),(1616,11363649242107862130708),(1621,423374101181308948),(1623,1783483732930953282),(1627,1396149973036736537),(1632,2150187984958800258232302042628102),(1633,31435871654545605177688095),(1634,995352147396837396),(1635,11437445230550093045801),(1637,1261037034399776776),(1643,3837386693624717713449),(1645,1148555359906750654),(1649,71335183677961894102401192),(1650,188022797033491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a420783190391 0x15c000859d0b46 0x21fa006c041001a 0xd4c1bb835f101e) (w 0x1342ca892302ae 0x10c4b8811112fa 0x31c468894d130e 0x67c491404d9216)) (q (w 0x242c02688f1061a 0x62c373404d8d16 0x25c4088897d0e56 0x7dc07d80e70072) (w 0x1341b8808100d2 0x134182892303e2 0x104018802f1336 0x8cc4c04039801a))) (q (q (w 0x5140b881bf072e 0x31c0eb804f0a1a 0x16a40e4859100c6 0xe400085a30b3a) (w 0xc4020840f001a 0x1340338220809b 0x16740e4859103ae 0x103c2d185a9001a)) (q (w 0x13601c80010082 0x31c17584290211 0xc3402e8920809f 0x18c0268353009e) (w 0x16440eb85810062 0x16a4006859d0392 0x4020840f0b46 0x16740e483190072)))) (q (q (q (w 0xe400085a90b46 0x2c92006c041081e 0x2b94324868d0c3e 0x155412682450cfa) (w 0x17d429d855719c6 0x164c49789371262 0x16040fb859f0b4a 0x3436089388063)) (q (w 0x100c04c4039805e 0x28242a282e48083 0x1363e087bb0dd6 0x11b423984471039) (w 0xf3c2aa81c507e2 0x24bc49885f50a76 0x168c2ce8591126e 0x237c2c088b3081e))) (q (q (w 0x2844f840578062 0x31a41c18641111e 0x30dc30e8c950a1a 0x24f434588f90b02) (w 0x15c49680310072 0x3401789390002 0x22cc10b834880bb 0x1bac63f89f080c7)) (q (w 0x21c406584c30f6e 0x2b9427c835300c6 0x16144978c410bea 0x23e42c0805d1262) (w 0x24f4345803111be 0xbc49c80010072 0xd0a02ec635001a 0xa3c4888b7f0bfa))))) (q (q (q (q (w 0x24c461b861d0a1a 0xc446f88f90b0a 0x401c893d0d16 0x174006802f1272) (w 0x223c320807e80cf 0x1edc3c3870b0182 0x130c0d6804f10e2 0x13e4584835300c6)) (q (w 0x24bc62085f515ca 0x18d402e80c700ce 0xc446f88f90b02 0xe449e868b125a) (w 0xbc49c800100ae 0x144137404f801a 0x2952028c673046a 0x19ac25c8b2507d6))) (q (q (w 0x1b3461a805105a6 0x19cc29d82070f86 0x162c497893103da 0x1a2c02789370b2e) (w 0x15c4968039127a 0x1604459803111be 0xbc00689390002 0x104107864c8063)) (q (w 0x285459284af0c3e 0x13e061887116ba 0x193a02bc4af0151 0x15c59284b30bf6) (w 0x22cc346868f0ade 0x13c27c8ace80bb 0x237c02e88110d3e 0x14ca027c0010b02)))) (q (q (q (w 0x1934251850102d2 0x13c1b0898d0536 0x3ac5f389ab0f92 0x19045bf888f1222) (w 0xdec61b861d0a1a 0x17431e8039127a 0x161446f892d1262 0x1604459859f0b3a)) (q (w 0xbc00689390002 0x12bc32340398062 0x1a3411a8b250c42 0x17d44598ae5175a) (w 0x19242118194809f 0x13c1b086210c8e 0x14ec416855507d6 0x16a42c9892d1262))) (q (q (w 0x13e2fa85811166 0x193c5a3842d0b69 0x164414d892d0c92 0x2b94498836106d2) (w 0x11a42ab86610a76 0x17d402788df0386 0x16044598039125e 0xbc00689390002)) (q (w 0x3449c89850062 0x56c196400d805e 0xc60a089d4805f 0x56c017884510c6) (w 0x13e364800c8073 0x227c041879f1245 0x18744ea87310bfa 0xe4468890b1336)))))) (q (q (q (q (q (w 0xe600683b5009e 0x188430f84590469 0x1984346868f1162 0x2ca202ec5fb0bfa) (w 0x272031c61d0c3e 0x6ac04188a30746 0x19e28280631162 0x220c03fc61d0105)) (q (w 0xaec1ac806710d2 0x3843758aad05ca 0x130c4dd87b701ae 0x340c181b5018e) (w 0x1fc487406789f2 0x1a7c03380819156 0x19e2fe85fb00ba 0x1c2c58386631079))) (q (q (w 0x18c3db82350966 0x31c45884c30c42 0x13e4330868d0d1e 0x1a8c34e88d9121e) (w 0xed4017806713aa 0x5b44dd4067801a 0x1a7c44f84f901c2 0x266c063868b0e62)) (q (w 0xe402780671216 0x17f411a4039801a 0x25e07d84d680cf 0x1d242fe83a70469) (w 0x259a04cc9d5192a 0x224c04c809d8d92 0xc5c48b82bd05f6 0x23fc1b6809710a6)))) (q (q (q (w 0x3401c89631176 0x16dc2dc89628073 0x13c0188974812f 0xe44b888bf005e) (w 0xc604b800d076a 0x12dc222809b086d 0x1fe03f883d1146 0x69c46c8b2d110d)) (q (w 0x35c1ec807f0352 0x41c08084c500b2 0x1c24514866304d6 0x6d406382e50eb6) (w 0x1fe040800d0306 0x18c487868d0419 0x193c32484b30c3a 0x17f41bf82471502))) (q (q (w 0x193203fc35300fe 0x13c03f4081884e 0xc04213899080ff 0x3254041809b94e2) (w 0x1b2443140a58c3a 0x1fc42280a50153 0xed40ad836d005e 0x192203fc097001a)) (q (w 0x248a055c5fd048e 0x227c05580830142 0x3254398850d0706 0x23443458c370c3a) (w 0x1fc48581210143 0x25d203fc097001a 0xdb401780a50d92 0xc403f8971117e))))) (q (q (q (q (w 0xbe04b800d076a 0xebc15e82fb1125 0xd1c0418235122e 0x3430e8c950156) (w 0xc647f88bb012e 0x27203fc31709ad 0xbc4ac80390062 0x14ca017c097001a)) (q (w 0x292422584ad0a1e 0x4044d087db0f56 0x1f2c1f383e30cc6 0x57c51087050f76) (w 0x60c0da85890a6e 0x218c4ba8981018e 0xc6006898f12aa 0x148422c819d0469))) (q (q (w 0x1a2c40483ad18aa 0x5c1ea4039942a 0x10e417e835b0cd6 0x1a7c33885050072) (w 0xe64ea85fd0d16 0x13ac60782fd0cd5 0xe4465850b09d2 0xc5c018868b0d3e)) (q (w 0x25e1eb86350ce2 0x19fc32c84a10d39 0xc4493858909a6 0xc64b389751302) (w 0x256c48b85890109 0xcb42f684d312b2 0x25c0188a2513aa 0xc60068635076a)))) (q (q (q (w 0x18ec0418085122d 0x259c4ea85ed0bfa 0x173c45d895912b6 0xc601780310b02) (w 0xd6c28584e9181d 0x138c2fe832d0072 0x28944ea88cb0d3e 0x23fc48785cf0d16)) (q (w 0x341da80311156 0x1932018c02f07ae 0xe8c181827b04e2 0x13c0184039846a) (w 0x25e1c68cc68063 0x77a052c4d30659 0x218c321884506fe 0x1a6458480c70a12))) (q (q (w 0x28a453388788183 0xb94312875b05e2 0x260446180c70106 0x20a06dc35310ae) (w 0x211417881098c4a 0xb94063850910c6 0x14dc2a487df0dd6 0x17b42fe80db0b12)) (q (w 0x1a6a06dc1b506a6 0x205408040c18182 0x26ac3848a291342 0x60c17287550eb6) (w 0x25544c08863018e 0x36c060868b131e 0x36e0068353036a 0x2684088c4ad0a65))))))) (q (q (q (q (q (q (w 0x1eec3e587a9011a 0x1ec0db8247056a 0x39406e85010c9e 0x21dc22d84b30bf6) (w 0x14341788b231086 0x202462a851f0a42 0x14640c180f9112a 0x22fc4a0897510aa)) (q (w 0x135c06d896912d6 0x18d41da867f062e 0x1ee338800d06a6 0x36e178837f0211) (w 0x36c43a80cb0fc1 0x22ec4ac89670d16 0xd4c03d85810b9e 0x4262c4825e80f7))) (q (q (w 0x2c243ac85ed0f6a 0x1ea08ec1b505ca 0x191a03dc031005e 0x13c03d41298c4e) (w 0x26040528a2480f7 0x1cdc10240a592b6 0xb745ee87590516 0x76c1c680cd0fc6)) (q (w 0x263c493811d057a 0x3433f8a250cb2 0x4fe2c481b50852 0x21d44498c5505e1) (w 0xaf41c6848b1032 0x5064b389170cda 0xd4c09f84d31176 0x134c512413f801a)))) (q (q (q (w 0xcb409f895912ea 0x29600683b5014a 0x22ec4ac814112b5 0x13c00680a50b9e) (w 0x1ee018802f00f6 0x118c3d584410e7d 0x4cc4d085eb0a66 0x1f2c286866316ae)) (q (w 0x202438587171356 0x222c3db87ad13ce 0x140406e80e10986 0x36c43684050a12) (w 0x241445583530c6a 0x296006818311f6 0x29409fc6c9121d 0x341758317147a))) (q (q (w 0x2894271832c814b 0x243a0a0c8ff0b9e 0x240c0528141009e 0x341da803100f6) (w 0x43c35b4031805e 0x17ec041835b0c46 0x23444ea869f0bfa 0x202203dc6750d16)) (q (w 0x18ec04140a58e2a 0x506018807a821f 0x36c43f80cb066d 0x6d4468814106a6) (w 0x266c018890b12e2 0x1d320a0c04f0062 0x8fc1f1875509f6 0xaf416d8a1d05c2))))) (q (q (q (q (w 0xa2c3ab8238828b 0x5840a280cd17ba 0xaf40ed838d0fc6 0x6d42c481411246) (w 0x2534485897112fa 0x340178031130e 0xc6122864e805f 0x50667185570856)) (q (w 0x5162e1853b1806 0x6b427487870a15 0x225c58480db1012 0x2604135868b13aa) (w 0x3426b814510ae 0xc5c338867f0bea 0x130c3db870b0b86 0x18d40eb8a1f09f2))) (q (q (w 0x52600686c90a7e 0x31c42b814510a5 0x19c433f83170292 0x1eba0a4c5c30bea) (w 0x14ec601836d028a 0x319457241458b86 0x170c2fa86590cb6 0x12dc5838ce282a3)) (q (w 0x275434e883d0cc2 0x191a0a9c5c30bea 0x15742b4842b0c1e 0x6b40fd82030caa) (w 0xd4c34b80c105be 0x60c331810702a6 0x1bac385800d0bea 0x130c3d68a2d0f6e)))) (q (q (q (w 0x19fc26b8a1f09f2 0x54e0a883170b86 0x13a4123835b181d 0x1e1c215850b0c9e) (w 0x36c58481ad0aba 0x2114431868b13aa 0x135c50f85f502a6 0x54418b85c30cfe)) (q (w 0x15520a9c00d0d92 0x5220a0c5c30282 0xbc20a4c02f02a6 0x19843238ae50c4e) (w 0x21146378141095e 0x524063850910a6 0x19fc50f85f5062e 0x52601785c302a2))) (q (q (w 0x2f640b083850005 0x6bc0d98767198e 0xaf4261823f0f6e 0x2f44178400383b6) (w 0x54e2fa868b13aa 0xbec43a8893013a 0x22ec48b82bd0916 0xed40a4832d09a6)) (q (w 0x170c0a8867f001a 0x240e5409d805e 0x1e1c596824d03ea 0x13a4421850b01ae) (w 0x36c5e888090a1a 0x222c09f814995ca 0x340c188ab0e5a 0x2a0406d813e82af)))))) (q (q (q (q (q (w 0x19843348ae502ae 0x23fc19688490282 0x19fc04e84e31156 0x170c50f814502a2) (w 0xbc2fa800d076a 0xb04231878c813b 0x131c4e889eb09b6 0x1e1c1ec850b184e)) (q (w 0x6cc4be817d0aba 0xd4c050887f035a 0x275406d8b0909f2 0x261c2fa868b1902) (w 0x171400688d1129a 0xc42ab41578426 0x14143308bab19c6 0x17142fa86a30d3a))) (q (q (w 0x340ab81208063 0x9142ab41579216 0x36c090415d99c6 0x32c43f803102bf) (w 0x242c468800d02ae 0x55e017809d12c6 0x14145d581291015 0x338c3308be90a0e)) (q (w 0x17d4018837f05e2 0x21fa018c5c511a2 0x55c49180310916 0x242c4b1802f001a) (w 0x1b4083402f813a 0x1edc04686ef0e16 0x6ec53382b5157e 0x193c584886b048e)))) (q (q (q (w 0x232c25985fb05e2 0x210c09880e501ba 0x3154286851f0a42 0x1a2c39688891012) (w 0x31c47088a7076a 0x19c433f81270306 0xc600688e50b9e 0xc4046c6c911e9)) (q (w 0x28940464031801a 0xc446e8047024e 0x173c47588db001a 0x232018c8e711ca) (w 0x198433488890292 0x31c0c1872d065a 0x19fc09384d30282 0x17d450f8151028a))) (q (q (w 0x236c45385cf0062 0xed401788f111ca 0x1fc33f402f801a 0x17f408740318ce2) (w 0xb0415f86e480ff 0x28b404ec2df0caa 0x130c3db87ad0dd6 0x13e41a981af0366)) (q (w 0x1fc34d89d51612 0x87c4ba83f90d16 0x10c4b588bf1282 0x28a451f40e58b02) (w 0x8641fc87dd0f2a 0x26044c788b7128e 0x31c36c840f12ea 0x230c2868bfe821f))))) (q (q (q (q (w 0x1fc27c8a45117e 0x19c44ea869f0c76 0x1a2c20780310b6e 0x19ac27683d4824f) (w 0x1fc52280170352 0x5e34586710c76 0x1fe43c8cd710ed 0x1fc06d8505026d)) (q (w 0x49c00b869b09f2 0x394065810f0d16 0x16dc1eb85810ce2 0x183203fc40f0062) (w 0x1b2403f40e5836a 0x5c4e3407f801a 0x7fc171890f09f2 0x16dc1eb807f1206))) (q (q (w 0xbc20780310b02 0x13e40018968802f 0x2f44178869f0132 0x122c3cf8877112a) (w 0x25d448c868b0cda 0x10a4021896b117e 0x1684072407f801a 0x2643cf889481cb)) (q (w 0x49e45f89751232 0x17b402e8a3301c9 0x285403188b080bb 0x1a7444186610d1a) (w 0x34093805d13aa 0x43a02ec07f0196 0x18e2d080e518f2 0x2254093c3a705dd)))) (q (q (q (w 0x19b43cf859506f2 0x22fc4ba891912d2 0x342f685fd00c6 0x1684087406380fe) (w 0x17403189d512ea 0xaf448e405d80fe 0x129402f82dd0ffe 0x1f743ca86eb1452)) (q (w 0xf7c2a787fb0fbe 0x4a621485a1036a 0x1e7c1788c551129 0x22fc4ba891910ee) (w 0x107432a82dc826f 0xecc3db8a490dd6 0x1e54252805f0ffe 0xf7c09487fb0bba))) (q (q (w 0x33421485a1036a 0x19b409b4129817e 0x341a9812912ea 0x275209bc07f0196) (w 0x16042db810f00c6 0x13c03f813700ba 0x1684094861680bb 0x1d7c3d3890280c7)) (q (w 0x1eec27c81d1133e 0x1b8434f85ed0bfa 0x4fc345866d13aa 0x103c5488901001a) (w 0x17b41fa8aa280ff 0x19343248c510946 0xd1c11a827304ee 0x187464a85350156)))))))) (q (q (q (q (q (q (q (w 0x12087c5b70346 0x98428086bf0e42 0x240c3a882e303b6 0x23dc4828429081e) (w 0x4fa094c9010b42 0x168403f8129021e 0x17445589011522 0xbc207800d002e)) (q (w 0x1762078030802f 0x1a7c2f684f901c9 0x1fa203fc68b13aa 0x19842aa85570cfa) (w 0x3962e185f515ca 0x225c0a986c91301 0x246c245879f10f2 0x3ba087c00d1186))) (q (q (w 0xb0415e851500be 0x157416f899f07b2 0x6cc37589ab0f2e 0x1edc3d687b3035a) (w 0x16542618b0915b2 0x5ec249864681df 0x141c28288270c4a 0x21bc0a982f106d6)) (q (w 0x4a62fa88af124e 0x6b42b5807d05b9 0x1f62aa855d0a6a 0x26ac51689a10249) (w 0x12fc3db87ad0ece 0x2f843fe807d07b2 0x4a415e81db0fc6 0x17d431a800d076a)))) (q (q (q (w 0x10a41a985c309f2 0xfe407786c90196 0x10a407d810f0b2a 0x17d4006803109ae) (w 0xd4c2e1867f09f2 0x1f620780e50d2e 0x1f2077c5c30061 0x5442fa8a1f028a)) (q (w 0xf6455487e680fb 0x193c2ae81850946 0x2ac123824d0c1e 0x3ac44581530702) (w 0xde41c183470f7e 0x23dc0ed86c9121e 0x240c410859500ba 0x514072807d1156))) (q (q (w 0x17d42e18a1f02a2 0x103c00683b5002e 0x14dc0f14017805e 0x16dc47483f900a6) (w 0x23ac20780310b02 0x14e17583df11c2 0x222445380990119 0x14c46e800d0f3e)) (q (w 0xbc462a808c80bb 0x21ac453866f00ba 0x343cf88890916 0x23d2029c05311ba) (w 0x86415887bb14a2 0x23a202ec58707f2 0x14e46d805d00a6 0x224323849302b1))))) (q (q (q (q (w 0x141417881310c4e 0x222443581350a0e 0xaf41fc87d10916 0x23a41968113021a) (w 0x3bc0a2867f11ba 0x170c50f815101ca 0x229c02988e70bea 0x341da801711b6)) (q (w 0x1ffa00bc02f081e 0x1e6451484a500be 0x25b2029c3df0b42 0x75420d892307ea) (w 0x17c453184a703a6 0x1b7c3fa8a9f050a 0x187c01e8be11506 0x1ecc40589ab0f2e))) (q (q (w 0x1a8c53f85050f5a 0x33431a8a15097a 0x10c065887f017e 0x251c4be85350e72) (w 0x8e42d0854f0bda 0x195416e835506a6 0x1d6c1ef87dd14d2 0x6d44c3894d00a6)) (q (w 0x318419d4053801a 0x155c0ae824d006e 0x16bc29d8ce30aaa 0x2754090405d8bea) (w 0x14c4b885f5001a 0x299c0af887e80bf 0x84c4cf87bb13ce 0x17c4be800d11a2)))) (q (q (q (w 0x103c029897100ba 0xbc00b890b11e2 0x5c00683b5065e 0xbe2d78c00802f) (w 0x25d4029c59b0a61 0x14c591405d932e 0x17452286290f9e 0x100c22f40538cde)) (q (w 0x2ca43308a650b7a 0x1a744cb897512ce 0x19bc02985ed13aa 0x1b24029c7b70e76) (w 0x26ac00684cb0a1a 0x120401a405d8f5a 0x195416087cf0a9a 0x6d4298823f0b36))) (q (q (w 0xf3426187b30f6a 0x17e368896e806b 0x31344ea85ed006a 0x14c2868acf008a) (w 0x130c02e855f001a 0x218a01ac00d0d92 0x126a022c96702b6 0x56c2e840538da2)) (q (w 0x217202ec00d00a6 0x17a03ec96102b6 0xd4c37582e5036a 0x17426180350f6e) (w 0x263c0964035801a 0x2264cb898112aa 0x1524084859b12f5 0x195404489d50bda)))))) (q (q (q (q (q (w 0x6d4172823f06aa 0x2a2c3d987b50e76 0x22626187b70dd6 0x246444a85211011) (w 0x3740448b2312ea 0x60c396810116ae 0x1edc385800d0a3a 0x16244bd408d8986)) (q (w 0xb0404481910b36 0x2462044c1b5047e 0x25a442a8003062e 0x23436c808912d6) (w 0xe00686c9001a 0x15ac12c83ff100d 0x25a453782f10b1e 0x25ac45f894112de))) (q (q (w 0x6d432a82c1057e 0xd4c17282df0366 0x1bac5168a8b0006 0x3426187b70f5a) (w 0x236368897a8007 0x17bc5ee40ab801a 0x3be18b892081bb 0xe0c04b410f90ba)) (q (w 0x19b43e7810f093a 0x340558c3b0da2 0x141c01a8003018e 0x17c00b84f90a0a) (w 0x343648017001a 0x20c31582f08007 0x1a7c3458c4c806b 0x1cb43a4889c812f)))) (q (q (q (w 0x1b44466807d05e2 0x5c0068097189a 0xd4c04340978006 0x6d426180890f6e) (w 0x200c1608188810f 0x42462787d703ba 0x263c14a858f0a6e 0x1a2c4cb898112aa)) (q (w 0x1a8c34f85ed0d02 0x232044c1b5001a 0xd4c626868b023a 0x17c00680870112) (w 0x5c04b86c9001a 0x4ea043c003001a 0x29142928155029e 0x2de404240899532))) (q (q (w 0x25ec087868b0b12 0x1b44006408d932e 0x174063808d012f 0x23600b8003010e) (w 0x2c9c0a680b30e01 0x2f2c04488950d62 0x113c23e82bd05f6 0x1a6c40f8919089a)) (q (w 0x25d4345866d062e 0xf5c05c808d0a32 0x34001808700ba 0xe00686c9002e) (w 0x23344cb80351241 0x17b4298403586fe 0x21f4441859b13aa 0x6d4172835306b2))))) (q (q (q (q (w 0x17602f87b70dd6 0x132a02fca6710f9 0x1b4402f40878f9a 0x5c364800d00ba) (w 0x37202ec003001a 0xe340ed80850fc6 0xc5c43c886f057a 0x21dc43d859b02b6)) (q (w 0x142436c887d10ea 0x17406380cb019a 0xe00680170006 0x23ba02ec6311531) (w 0xe00b8003012e 0x17e032817f1369 0xf639a87bb0079 0x216286851503cd))) (q (q (w 0x1804239893f1611 0x14843e7408981fe 0x2272046c8090a3e 0xcb4044808d0e5a) (w 0x19b433f84d310ba 0x25844cb85c90d16 0x5c04b800d076a 0x2dc3e3408d8006)) (q (w 0x61c08b807100de 0x1b4c18387c680df 0x35c078810b01e6 0x197432f88a300de) (w 0x19fc0ed82bd05f6 0xc5c2698981124e 0x218c44180450b92 0x1724374406f92ce)))) (q (q (q (w 0x1c636889610936 0x1a6a055c00d0cda 0x1ba05bc6010a0e 0x31c05c800d0156) (w 0x23400180170196 0x1be36888ee8007 0x13c00680170006 0x2360c18c248007)) (q (w 0x3400180170a45 0x25ec5f987028007 0x60c0348c5f020e 0x2ae207885d09ae) (w 0x2dc0dc851f0f9d 0x1e7c245889d10fa 0x44c08686291242 0x16c41b68c050062))) (q (q (w 0x1a2c466840f001a 0x1a7c1a9809c8063 0x130c26284f907c2 0x1bac4f38adf1516) (w 0x267c3e087bb0f7a 0xc44bd859507f2 0x25244cb868b0156 0x10c006896f1306)) (q (w 0x18a021c00d0da2 0x1fc1a9803505d6 0xc64cb803112de 0x16541bc8383198d) (w 0x267c3e0876701de 0x21f4336803112f6 0x1b4406589970936 0x25ba018c00d0086))))))) (q (q (q (q (q (q (w 0xdfc03f89d50c06 0xebc245836310fa 0x22743368c0f1242 0x344668997010a) (w 0xb5201ac5150a1a 0x1b4401a40438306 0x34037800d0062 0xd624e805c8063)) (q (w 0xc600686c90061 0xc01880971211 0x18ac0cd4031802e 0x3400b884e80bb) (w 0x13cc1ea40178062 0xb3c3718351016a 0x1fe07683fa80c7 0x102042c5c50f0d))) (q (q (w 0x19dc5cc40418b72 0x2ae1e58782813b 0x251a05ac67508a9 0x1b6403540dd8b42) (w 0x3be1e68bb680d7 0x3302078c3390df9 0xf3405740f3879a 0x24e1648092815f)) (q (w 0x18da07fc3cd0f19 0x17243174107836a 0x4362dd84f68217 0x235a087cba51269) (w 0xf7c15b41138b0e 0x4761858030822f 0xfa4092c4f91375 0x2ca407384030306)))) (q (q (q (w 0x265c5dd804516ba 0x16f446c866f001a 0x176a022c37d12ce 0xf8c39b8caf0f1e) (w 0x1b5429c85110e0e 0xa540c1808d183e 0x220a094c0e70b36 0x39c0948297008a)) (q (w 0x249c4c7832310c6 0x10a42af800d12ea 0x1041178a74808b 0x149425784030f26) (w 0x30dc26b81ab0132 0x1a2c2db8a250346 0x60c4dd40999196 0x264490807d01ce))) (q (q (w 0xdf45ae8a0b09f2 0x4a6191868b001a 0x30dc34f84e90131 0x20462840998d16) (w 0x2641b0827704e6 0x68c64a84d70356 0xc8c2db8a250c3a 0x21f407382968103)) (q (w 0x204490807d0133 0x11602280970252 0x3cc07783e50a71 0x2f0c0e9803b02c2) (w 0x1c0c1fa89af1592 0x26e436a85110a1e 0xc8c4318183011a 0x157c0068927131e))))) (q (q (q (q (w 0x11429d85b10cde 0xb2c5e987ce8077 0xd8411a88cb0d3e 0x1a2c337855f03ae) (w 0xf4c5e1407d8346 0x18ac04b807c8253 0x20b401d8be30c52 0x11429f85b10a76)) (q (w 0x116092843e8077 0x14344448af30e92 0x60c04680f901ce 0x229c191868b108e) (w 0x3401d88dd11ea 0x1a44de403b8cde 0x496191886280fb 0x13143db870b00fa))) (q (q (w 0x249c01d840f116e 0x265c14a8a7a825b 0x15d40e98b4701ca 0x1cdc60e83f51592) (w 0x1f438187071356 0x14ec2d8840f0cde 0x34493812d024a 0x60c4ab407d8076)) (q (w 0x25bc42e83df00d2 0x135c27c867f0b6e 0x4b6207866f1416 0x16dc490809910b9) (w 0x4b433784d70cfe 0xc8c345840f001a 0xc8c26b4099812e 0x1f404c812d98be)))) (q (q (q (w 0x211a03ec03b081e 0x30dc191850d180e 0x2b343d6806f0d16 0x4b44734099801a) (w 0x1f446e88f50132 0xc408e803b081e 0xffc1f3810e8077 0x14e424f89af145a)) (q (w 0x143c38287030daa 0x16240468c1f0306 0x25d4092800d01ce 0xa5c27c871280fb) (w 0x1e044cb81831376 0x49403e800d01ce 0x10a44c088f5124e 0x18f437b80ac80fb))) (q (q (w 0x1a2c33685cf06f6 0x22340f58099915e 0x28f448b800d01f2 0x9fc022410f85ae) (w 0x60c2868c1b15e6 0x19b400688c3011a 0x352022c0e70d16 0x14343818af3135e)) (q (w 0x39c006808d183e 0x19b402281db01ab 0x232a092c10f008b 0x147c1d787d306c2) (w 0x291454c812d8a42 0x2adc08f88410c1e 0x19b43d689ab145a 0x282c41f4131908a)))))) (q (q (q (q (q (w 0x130a09ac4f90a02 0x4c634581350262 0x148428f863d0fa5 0x3ac368884110ba) (w 0x4d4422800d159e 0x1f4a09bc50d0d16 0x210209dc5210a3e 0x27b409b80b103d2)) (q (w 0x19b409a813110aa 0x215c42288530d16 0x1c7a087c10f024a 0x1dc444d823d07ce) (w 0x26bc4d5838311ce 0x2bcc05889e70fb2 0x15942b187050e06 0x143428786d51112))) (q (q (w 0x60c07c80d5183e 0x23ac345800d011a 0x211c092c0e7114e 0x10a408788e911ba) (w 0xec08e807d0cda 0xe9c208410f8062 0xc4191810e826f 0x19fc2e18918821f)) (q (w 0x2f3426b8921022e 0x3ec1fc840f0086 0x28f4345866d001a 0x114021c2d71236) (w 0x4fe1918856808b 0x210442a812d0161 0x4b63368131108a 0x22fc44a83af026d)))) (q (q (q (w 0x102456641318d16 0x3ac191812c828b 0x19b41bc83830f7e 0x4fc0ed859507f2) (w 0x4fe1c48cc2825b 0x1f402180450259 0x11633681248087 0x23740228323108d)) (q (w 0x1f4087804311d2 0xc401d811d0852 0x17d46388ae48077 0x191c13a82348087) (w 0x13c01d40458c9e 0x12bc41680448077 0x151c42540458cc2 0x341958315122e))) (q (q (w 0x21a03ec5bf0abe 0x1a6c026821508e6 0x12cc2fd83530c9e 0x22bc2f286f71196) (w 0x24740cc868b0cda 0x3e444681830baa 0xc54006832b1096 0x1f6c03c844a810f)) (q (w 0xbc40dd883110de 0x2c2433389bb06a6 0xa942fe84f913aa 0x143c5798363087e) (w 0x2f44043850d0a22 0x22bc21485831242 0x24740cc868b0cda 0x3e444681830baa))))) (q (q (q (q (w 0xc54006832b1096 0x28e42298bca80f3 0x1574178842b0a16 0xd8c0e0860313aa) (w 0x1bdc57983af087e 0x19fc03c89190112 0x19b434585d5111a 0x245c425891b01f2)) (q (w 0xc5447b8927115e 0xec03e800d0656 0x2a6c482874280f3 0x10a42d685450fd6) (w 0x260a03ec3e305d6 0x664463887b021a 0x14e44dd84f900fa 0x14442af81f7052e))) (q (q (w 0x1b541fa808d0a1e 0x307c3828a110306 0x240203ec0e7001a 0x21e0738975055a) (w 0x22615e8989008d 0x3404386d100f9 0x1f603c866f0076 0x21e4c78047121d)) (q (w 0xfd42bd81d301aa 0x60c03e86d50a76 0x16fc3378079001a 0xbec118407d8076) (w 0x211415e848b0d16 0x19bc03e884910c6 0xec1958079001a 0x3542b1801280fb)))) (q (q (q (w 0x22448789030cda 0x60c60f86d50e06 0x2152044c0e7001a 0x190c085885d0b06) (w 0x66417d883f1082 0x215c15e848b0cda 0x2124431885310b2 0x34195807d0112)) (q (w 0x3203cc0790076 0x1a3c033407d810e 0x19e178869f0d46 0xb8203cc04f00f1) (w 0x1bac4f380290512 0x1e2043c7c10f76 0xd7203cc03b0642 0x247433681990b02))) (q (q (w 0x3ec207800d124e 0x16fc1b640d5862a 0x22607d84d70112 0x35207ccb910331) (w 0x3e2044c40f0112 0x19b41ae40d58b02 0x224195840f10c6 0x1ed406a803b00f2)) (q (w 0x341ef8acd0f66 0xe7206ac0790076 0xec03c8089081e 0xec190804f01aa) (w 0x1e609580b28077 0x1a6a044c77d0785 0x12cc2fd804b08e6 0x227c1d680a51532))))))))) (q (q (q (q (q (q (q (q (w 0x1ec10980a11956 0x11c49186750d16 0x48401d800d130e 0xec4c3801d0b02) (w 0xec006884f001a 0x5c01d885f09b2 0xc0a025c03b1216 0x213a050c6590cca)) (q (w 0x11a2059c3ad192a 0x30405281ad08e6 0x264c2fa8c8100f6 0x25f42c3858d12e2) (w 0x266c34586750166 0x261c006801d1216 0x258c00680170d92 0x11a025c03b0096))) (q (q (w 0x11e006803b130e 0x34025823b113d 0x242c42f80471246 0xc4c00b40478076) (w 0x1cc4427404b808e 0x742c086c91336 0x3401d8987002e 0x1a2c3c48074814b)) (q (w 0x1b242cc899b1326 0x5c00e80a512c6 0x122c43f82bd130e 0x242c006804b1246) (w 0x120c61340758076 0x8fc3db85450ece 0x21c4d08a490986 0x161c16d83b30dbe)))) (q (q (q (w 0x132043c2bd0fc6 0x2b3c26784f9140e 0x8d41788b92809b 0x1ae2052c7a5091a) (w 0x2ce31187930f0a 0x2cc5cf80fd00cd 0x1604468804d0a1a 0xec4c3800d003a)) (q (w 0x266c04380e90d16 0x161c4c989630d92 0x253403a897d0b06 0x21fc4c38017003a) (w 0x3402589230916 0x1552026c03b1216 0x4f203ac601145e 0x1bc431480d3173e))) (q (q (w 0x1d438a87a5022a 0x1b3403c805106d6 0x61c468853b0ce6 0x94c5cf40758d16) (w 0x213c03cc8d11902 0x25c400b804f1336 0x248c245887f009a 0xec006890b0096)) (q (w 0x136027899a8097 0x36c03d40878076 0x284c02340c191a2 0x227c28a879b002e) (w 0xec006890b0096 0x1ec22b8082808f 0x25c2025c37b11a2 0x25f432d85890086))))) (q (q (q (q (w 0xdec38a8731015a 0x1a2c46885810c7a 0x1a2c38d8ace8087 0x12c49180eb00f7) (w 0x20e01d8047010e 0x258c02180d3913e 0x35601d8047010e 0x59c4f384f90981)) (q (w 0x186c4b887611902 0x30dc4be81db0b12 0x10c44f80d50a1a 0x12c491868b001a) (w 0xec4b18047010e 0x285438a80a48087 0x58c0be887f06fa 0x16e439840a591a2))) (q (q (w 0xd84350841081ab 0x17cc3a982590232 0x117412d87fd0896 0x1cf206dc68b0d4a) (w 0x305441b81b108c2 0x171451840f99442 0x183c06d80f912e2 0xaec32986550ad2)) (q (w 0x10c468894d130e 0x248c07680e903b6 0x1edc39d87670096 0x26843d987b5145a) (w 0x3544be87ad1356 0x1f2c29984a312c6 0x294345871b13ce 0x264c041889f01ae)))) (q (q (q (w 0xec0068047010e 0x25c4363887e81b7 0x2a7c04881b10266 0x82c0108a8300d6) (w 0xeec1c283bd040a 0x14cc06d82f317b2 0x1d9c39d87170f96 0x261c26187b713ce)) (q (w 0x1a2c38d8043129a 0x3544be81db011a 0x248c07680e912c6 0x227c06b80a50096) (w 0x11c04389930106 0x3f2010c03b001a 0x2b9431e83610e2a 0x1ae34588d10b8a))) (q (q (w 0x1a2c38d8021159d 0x8601d8047010e 0x1c6c0358ad312e1 0x248c07584c9113e) (w 0x25f44b180470096 0x21c345850d186e 0x49c35c406b8076 0x14540de889f0c1e)) (q (w 0x248c1bd88d10e36 0x30dc4be80470096 0xec043868b0a1a 0x30dc4be81db00d6) (w 0x1a2c02180210a1a 0x21c4c9804b1246 0x3252010c03b008e 0x10e3458749026e)))))) (q (q (q (q (q (w 0x25c426184f91901 0x1ef456f861913ce 0x25f40ed899f0f76 0x12c49188d10086) (w 0x34c01d8047010e 0x86c572406b8076 0x51409f8971113e 0x25f41fc859503b6)) (q (w 0x84035850d186e 0x248c345800d11a2 0x11c04389930096 0x277442f40218076) (w 0x1ae025892301ce 0x21c4c9802100f6 0x5da03dc03b008e 0x2cc2b38b9f063e))) (q (q (w 0x16044b1806b11a2 0x844c388f1003a 0x3402380871326 0x1ae03d850d0076) (w 0x1ec0358515113d 0xc7c42f406b8076 0x20e025892301ce 0x161c4b88cc51901)) (q (w 0x1ec2868c3712fa 0x23c400e806b0106 0xec4c389930042 0x21c3458047001a) (w 0xb2c028401d812e 0x15c13881f28043 0xa01dc5b90082 0x3a023c40f0616)))) (q (q (q (w 0x2ca202bc0090076 0x12421b406b8d92 0x28d4020803b0093 0xee257805707e6) (w 0x2ebc020c6c9124d 0x30c00680c50852 0x106020800c80f7 0x1d7c17485ed13f5)) (q (w 0x21e1ec83f3006e 0xe143838285170d 0x10dc02c89b1020a 0xfd41ff86df010e) (w 0x162429b874f0b82 0x263c4c0897503b6 0x1ec02086c911ea 0x1ac24084af0076))) (q (q (w 0x2e41be8bbb16ba 0x3142e7842905ae 0xee05d800d0306 0x23606186c91105) (w 0x2b942fa8bad0089 0x2eec5ae803b00d6 0x173c006808d06fa 0x236201dc00d0152)) (q (w 0xee006803b0d92 0x39c2e086550da5 0x11c01d8c4c808b 0x103c00e800d0006) (w 0xac01b843c8077 0x1a7417485fd039e 0x196432f84af15ca 0x2eec5ae867f00d6))))) (q (q (q (q (w 0x2341be80b90b9e 0x34054800d189a 0x74207803b0006 0x160ed80048007) (w 0x23d44b389751302 0x317403d80410d92 0xb5c046837d01ca 0x2a40068c4d001a)) (q (w 0xc426b830b001a 0xc2001c01d0006 0xe02680030646 0x245c5e681171235) (w 0x28941858c5d0486 0xae31a868b09ae 0x125c0828059086d 0x12bc3e08c1b0e16))) (q (q (w 0x5ec26780870c46 0x38428a85370b12 0x246c31e837d16ba 0x22c48c8183111a) (w 0x2645e68081115e 0xac2e7830b147a 0xb5c006868b0172 0x541b188908057)) (q (w 0x189422c800f0032 0x663368a450c46 0x210431e813b0159 0x1a2c07380eb108a) (w 0xc62e7837b0cda 0x64078852108b1 0xdec336814318aa 0x2aa01bcbbb16ba)))) (q (q (q (w 0x11740d682010a92 0x12fc29982e905f2 0x19543b380e3020a 0x1eb43e487d70576) (w 0x301c40987c10e06 0x145400c403b899e 0x2c1ea40198a1a 0xaec174866b039e)) (q (w 0x10e41c180191026 0xdf45ae8bbb006e 0x2e1bd866d0d16 0x1eac524889b0221) (w 0x119c29b8589174a 0x11ec43d887710f2 0x10a40c180c301c6 0x142c4e6401985d6))) (q (q (w 0x18f405683610a3e 0x31542e7837b0d16 0x30c43440418cda 0x76c42b4047908a) (w 0x2b7c3e4861b0032 0x1d9c38589e70fb2 0x1f043dd87bd1356 0x10435e8515099e)) (q (w 0xf5c018800b008e 0x18d405c840f0102 0x66006802b05d6 0x3ac098811710a5) (w 0x10e427c86bb01ce 0x2d7450580370016 0xf5c175866d0d16 0x215a018c4d718ba))))))) (q (q (q (q (q (q (w 0x4d442a8853022e 0x21dc0028878806f 0xdc06180e710ea 0x6426b8c5d0062) (w 0x1634580b90056 0x316200cc30b03d5 0x7c14a859b0dc2 0x215442e8027004a)) (q (w 0x10a400680e7175e 0x54094401f85d6 0x19b42de8c35001e 0x28c08f8834801f) (w 0x11ec60e805901de 0x60c05d80e3020a 0x47c42a4015818a 0x2c9c24a801510ae))) (q (q (w 0x2b7c3848a5f0c1e 0x1d8c3b28a451796 0x204c17a850d0a22 0x103c00780350706) (w 0x34175866d0d16 0x1b7c4c18744801f 0x33c1c283870da2 0x5617584291026)) (q (w 0x291431486d10f9d 0x31405d80150a1a 0x175c344866d001a 0x7c00784d70cfe) (w 0xba415d8669059a 0x8dc128824b04ae 0x232c1ee82270452 0x4bc1be8b5d13aa)))) (q (q (q (w 0x6433682d70172 0x21f2007c00d000a 0x3200ac0c30da2 0x1400780150d12) (w 0x18942484005801a 0x11c208855d09ae 0x1b1c1b482e70cfe 0x1a2c2fa8ae50b86)) (q (w 0x64006400f8cda 0x2c444e4019802e 0xe0c01d850d0a2a 0x19b43e788cd093a) (w 0x282c27c80b716ba 0xdf44ea85ed0d16 0x7e073800d0306 0x26c462f81db12f5))) (q (q (w 0x103c034838309ae 0x1b443e7801f093a 0x3140c180bb01ce 0x34007866d0172) (w 0x1a2434580b716ba 0x1a2200fc00f001a 0x3c00c801f002a 0x5c006801d000a)) (q (w 0x1600b83230006 0x1bc005808107ad 0x1ba005c8dd001a 0x39c435800b001e) (w 0xc2c42388dd0186 0x5c006801d0172 0x5c19180050006 0xed40258332800b))))) (q (q (q (q (w 0x144278017001a 0x2d2005c003001a 0x16cc181857f17ca 0x8d402e81ef0c56) (w 0xd6c33a853b00c6 0x561848016801f 0x23440788715091d 0x15c084897c8033)) (q (w 0x258c0d681cf0fb2 0x133c13482e90f76 0xbec28a80eb0576 0x17b43118019113e) (w 0x1c6c5ae89d5173e 0x2e41bd8a15139a 0x248c4b8868b003a 0x5c1be800d11e2))) (q (q (w 0xc0058015109e 0x1bd200fc00d000a 0x227c2a480ad035a 0x3fc3a6813f0fae) (w 0x162429b875f07c6 0x13a461b897d03b6 0x17b423c850b09b6 0x1a2c05c89cd13aa)) (q (w 0x23444a68987001a 0x140400e80bd0192 0x47a012c37b10fe 0x28b431689a10eba) (w 0x81462787331356 0x9e29b858903b6 0xae31683850111 0x1c32013cbf7004d)))) (q (q (q (w 0x9c54183ff00b6 0xa0c15088390056 0x258c25985fb0c96 0x76c29b81170e2a) (w 0x10c1d7897d0d72 0x25344c3800d0d4a 0x9e312825911a2 0xa2c1f184870235)) (q (w 0x51c0a584bf0a66 0x1c644f387c90786 0x1f043dd89ab0efe 0x14541c480eb099e) (w 0xd8412c8027113e 0x25344c3802506a6 0x7405e80c911a2 0x21fc280800d02fa))) (q (q (w 0x54491801f109e 0xc00b800d12e2 0x2e005800511e2 0x5664a827700ed) (w 0x2eac00fc4e90d71 0x1924323896304e6 0x9631285810b2a 0x19242858273003d)) (q (w 0x2fa42fa85c50c7a 0x2b941b086250d8e 0x7e4325401f8d16 0x11cc23787331742) (w 0x1ae4286871517e6 0x227c62a83af0cb6 0x7c4b183f9027e 0x544be81db004a)))))) (q (q (q (q (q (w 0x2fa449183610c4a 0x1a2c02585f515ca 0x2c42788d1001a 0x34001801711e2) (w 0x18a45f14003800a 0x112002c53b0b62 0x218a005c1db07f2 0x148400d401580fa)) (q (w 0x232c28285fd015a 0x22ac0cb806713aa 0x190c063818301ce 0xed4284800317a2) (w 0x19b4345801d001a 0xc5412e801500a6 0x56001800d003a 0x5200bc0c70ee5))) (q (q (w 0x1c200ac00d0d92 0x5c03e866d02a6 0xed4284831504ba 0xc455800d081e) (w 0x2a200dc01d018e 0x74284801b0216 0x5c487401b801a 0x28945138017818e)) (q (w 0x542e5801b09ae 0x341da800303ee 0x23c2704015803a 0x1c3c377812300da) (w 0x51c01f8a83157e 0x1c645e2861b118a 0x1f0438187c90ece 0xbec2678c070586)))) (q (q (q (w 0x7dc18a825d0712 0x340b98509025e 0x38405d80c50a2a 0xc47d8015067a) (w 0x97200dc01d018e 0xc424879b062a 0x5419e8515001a 0x103c00d4015803a)) (q (w 0x289400b401b802a 0x4c2c0801b09ae 0xc00e8015018e 0xc195800d076a) (w 0x2ca009c0030642 0x19c50a8b9f0e2a 0x1ae200ac8d105e2 0x5431283af0e52))) (q (q (w 0x248c15e82fb113e 0x1c2c0800d0182 0x32c43f89870006 0x340908013003a) (w 0x213c009890b12c6 0xba200ac013001a 0x6410884970126 0x2eac3118793005a)) (q (w 0x1a1c2828b9f13aa 0x266c4e686c706f6 0x19ec26c86c906fa 0x7dc00e80b913ba) (w 0x160400683b511a2 0x258c4c38003000e 0x3442780150026 0xbc450a40158026))))) (q (q (q (q (w 0x25f461b87490e2a 0x1a2c03c89710b0e 0x1e7c44f86c91336 0x1c00688d11426) (w 0x21fc00a89870006 0x74063885f0196 0x1e433d40178026 0x1c6c1348971063e)) (q (w 0x13c4cd868b0106 0xc00e80171216 0x3a00bc0150026 0x1e7c44f400f859e) (w 0xdac007892300ea 0x217c090868b00a2 0x242c06580c710fe 0x1b3400688d1003a))) (q (q (w 0x25c42c6897d0a76 0x5400b89930b32 0x261c00180070b02 0x84174400f8026) (w 0x19ec364837d1336 0x1b3400781c313ba 0x16344b8897d0a76 0x5400b89930b32)) (q (w 0x23440fb801d0172 0xc0038581001a 0x32001c013130e 0xa12001c0030d9e) (w 0x113c292400786aa 0x1e442bd400d889a 0x4e1d08c46801f 0x2faa005c5950015)))) (q (q (q (w 0x44c4bb401581d2 0x99c3fb40178bbe 0x5c08986190e86 0xfd4264800e802f) (w 0x1b7c00a8bda801f 0x661c2821d153e 0x2742ba86330469 0x336c33086910d26)) (q (w 0x6e1cd861d0866 0x15dc2ba805503e5 0x6cc1f08a1a803b 0x861ef8b62803f) (w 0x960f083ff0089 0x9e59a805500ed 0x2672015c5b10ab1 0x285c54d402d915a))) (q (q (w 0x332a018c1b51046 0x14dc627403580d2 0x17dc2aa403783b6 0xc4ce403b8b86) (w 0x76c1fc86d2807f 0xae29d802a8083 0x2432021c5ff0955 0x240fa40478006)) (q (w 0x13600a8cae8097 0x13e33687b91161 0x1461cf86910d69 0x902029c4b317dd) (w 0x1f645818021093e 0x1561ed8abc8043 0xce019847707e1 0x2aa00bc55f002d)))))))) (q (q (w 0x15e26284c308ca 0x14a01fc6c9007d 0x19d400d40538b8a 0x16e15e81068037) (w 0xda02ec29300bd 0x33400f40378b12 0x23cc2d28994803f 0xaf438e82f680bf)) (w 0xc7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,991336),(1,253),(2,1148554809681158351),(3,122105418783588687511167017),(5,463910897484898329),(6,14966956190),(7,6288156113757567189795191566819378),(8,549711270910478348705445650567),(9,1148550410023739551),(10,1787965339640979460),(11,59485508672314747789346711321707094082),(12,3456759802610970310562425395103963050370285572),(13,77077913376038257987870882),(14,609138438975003871658447847592),(15,328791913211961349),(16,69288281167687010600096304125593591874),(18,468430989786554375),(19,1148550411634647175),(20,8458012414493703604840307800293382),(21,1121523316177797284),(22,9298280541963484381310),(23,1085497268072390820),(24,3726571095902254342169),(25,13423386765),(26,10330505473189956755478),(27,32644797613767974040444964),(28,334877896749610535963965019597208064090262),(29,9187564042126802657476),(30,1873554622342529031),(31,2080833),(32,3800358072196891222038),(33,8892375591354986004653),(34,3837386676579804168217),(35,1474612),(36,70125372288515545213755527),(37,1035923583082487941),(38,32040039443471537199570948),(39,9408961004756541431998),(40,9408947493956786593967),(41,1085493418036633776),(42,22817644617),(43,102762384340328391255310340),(45,108209781791927237838544937),(46,31434469571377318393446417),(47,1135039058767978601),(49,2150183025944239545194550543958036),(57,138551417552948),(59,1148550411634647206),(63,328793012723589127),(66,1085493418036633764),(74,188021186420755),(77,42374031015688258422132834364802130093),(79,20871626774),(80,1130507972356915350),(87,3911115107729827995666),(103,423368604898369543),(104,69822679785503),(108,138550545940501),(110,13134545706773056495657),(111,11437274089914821238809),(120,77075699505508196780597405),(121,262474119257666047147497807878),(123,1135007722082852996),(126,1148550411030225055),(139,463926293130977321),(160,5050916749743274472837073518100648),(173,136904701452441),(176,170427993604115),(209,1148554810352263394),(229,810742502202318980),(249,819750800968704134),(250,1035923583082487942),(270,14905446628856175190060),(273,138553096519884),(282,102266259734690),(374,869299742987010207),(410,382494994617071323147317343962337995046932),(415,76171182117838041390874820),(416,869298643609600157),(418,76171219038349435975893196),(429,1148522920622260386),(433,77078097798411661318832287),(454,11474338740137988890665),(473,1842008532686258180),(504,112163609419908),(517,113263121064070),(527,5172623588277066692111766601851025),(536,138555176591384),(545,14905446628856040955950),(549,15053020595190753755202),(552,13208337187768711503919),(563,1842008533156143110),(573,1261030437330010129),(591,1878058226131181645),(696,1112516666678870180),(697,131404995559591),(702,77077913371520365246292130),(742,32039965665502441481871366),(761,13503584177088541343790),(790,1860040526133649446),(854,3837377668280769347604),(860,140203706269886),(875,1769950938648330244),(877,2810165),(878,9076820505846399418518),(879,1823994134176776196),(884,1121531562716373145),(885,3547445),(901,3547417),(910,93997893635177293057015828),(915,4058752127208975482953),(923,3481897),(928,1148555905367113890),(930,1819512527466643500),(942,980486596373007170792585642030),(947,3547447),(950,9408965514402811355295),(1004,3416421),(1009,56628540227591),(1017,17047715905),(1030,138555176591414),(1051,13134550210374361489413),(1057,423355958836772884),(1101,13135613061535890161741),(1110,1148554810352263390),(1167,123322977864099390194040898),(1212,32040039443471534716403716),(1231,188023401332809),(1232,22952075343),(1236,1387141674270367769),(1237,3383639),(1239,3383607),(1240,18740379517029239962648584),(1244,1261038134381191188),(1245,414348759582031892),(1257,1085498367650930864),(1267,3416405),(1288,3416373),(1293,306273915075067924),(1298,140204444549336),(1300,3514709),(1302,3383655),(1309,27716730902),(1316,1837526928325197890),(1318,1387141674270367780),(1327,3514711),(1334,869299193498804257),(1336,1085498367650955437),(1340,423368604898344982),(1343,186923755470921),(1345,1787965337157812228),(1357,1387138925356941337),(1378,138555176689728),(1379,84634105653533006538915848),(1382,186923755315220),(1389,1261038134985170961),(1391,3481959),(1400,8892393620597372199057),(1403,77078097884006443725979810),(1437,1639371844329504817),(1447,9408708775685859303581),(1453,106115557138460),(1465,9408695262138332397718),(1467,1148556456263868446),(1478,16913006713),(1489,8892199942722308792465),(1491,16913399929),(1505,609136625549358428175966994566),(1507,16913399873),(1508,16913400000),(1516,11437445232199360462895),(1520,1842008535035191302),(1529,227056064118857),(1533,8892375604550803300525),(1537,1121526065091354820),(1538,136905171460325),(1539,227055459819545),(1550,188021186420761),(1554,423368603690278932),(1561,423368603690311705),(1562,9408884439714182586569),(1571,1148550410023714975),(1576,9408924972660920205478),(1582,136905372786904),(1583,136904701681880),(1606,122105418783589787157012521),(1616,11363649242107862130708),(1623,1783483732930953282),(1627,1396149973036736537),(1635,11437445230550093045801),(1650,188022797033491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x19e33a835b15ed 0x1a64b9859f11e5 0x1ae4b285a911e5 0x18603080c50205) (w 0x1d540808a6d1351 0x17a036c0c70e06 0x9ec00081f50c3a 0x1a4c05089990022)) (q (w 0x1ae435b83170d22 0x3d44ce83ad0cea 0x1dc13c801c8023 0x25fc339861d0a76) (w 0x16042c9805f00d2 0x3c60e401d83ee 0x16c429d89ab180e 0xd44b9871d0e06))) (q (q (w 0x262c15e8031018e 0xc6073866f12a2 0x1ada01ac6ad1435 0x1be286851516ee) (w 0x3c2038c6c11331 0x228407e8b4f0552 0x1d646a850d0a2a 0x1aa039c0e700e5)) (q (w 0xacc00e80a7096e 0x11ec41d83050326 0x41402c831911e6 0x1cc26787c10e16) (w 0x3644408b5b00ea 0x267407d80c70186 0x14a44dd401d8002 0xc3447940599086)))) (q (q (q (w 0x249400d897f0b26 0x2e9c00e805901ce 0x2354038899d171a 0x764cc80010b02) (w 0x3f44e9851f0445 0xacc00983410c4a 0x2e9c1d088d51746 0x24ec0c0883b0b02)) (q (w 0x22840bc88810306 0x2664000801d02de 0x76360899c8027 0x2662009c9990026) (w 0xc945c6401d803a 0x4e00988611332 0x15f40f980510445 0x187433988d50036))) (q (q (w 0x9c03b8c35171a 0x1ac2c9897f0a76 0x4c479805f00d2 0x26640008581003a) (w 0x18743b68bc88003 0x300a009c001180a 0x1a44111860507d6 0x6e00288d50e82)) (q (w 0x4602861d178d 0x301c3aa8a9a803b 0xc4418e8925121a 0xac0d6801d1276) (w 0x88c0ad83eb10c2 0x14009850d0a3e 0x301431589650036 0x309449240138002))))) (q (q (q (q (w 0x24ec18e80d90622 0x5bc5e388610002 0x4602861d10c2 0x4c450815b0a2a) (w 0x18744ca85a712ca 0x6e00088f3180a 0x7630e809b06b5 0xbe40238201158d)) (q (w 0x1c0c3e08767196e 0x24940738c07099e 0x13c4308383003a 0x22b430e84d30a1a) (w 0x16844ca896518ba 0x235400d89730b36 0x6e2c088f30002 0x12dc28a841f1141))) (q (q (w 0x19452f883b099e 0x235417c89b10eca 0xc7449d81830cda 0xc2c49281db01ce) (w 0xfac01d401d8002 0x19842778c470446 0xe2435c86b51142 0x2184336801d0706)) (q (w 0xc7449d8a2509a6 0x76000830b124a 0x214029824501e1 0x147c61982231102) (w 0x2fea013c8d50a1a 0x9c1b186b70cc2 0xc2c492866d11aa 0x218418e893b0306)))) (q (q (q (w 0xee0008a2509a6 0x39c28a809f01bd 0x10ac578883a80a3 0x71c4d8855d00ca) (w 0xec1b183830bf2 0x189402888a1004e 0x39c0ed801d0c46 0xc2c49d89250306)) (q (w 0x218433688d5063a 0x760008a2509a6 0x9e07381db00c5 0x19c33085f90281) (w 0x2354286806f0077 0x1ada028c0010cda 0x2dca01dc66d0076 0x9d433481cb0096))) (q (q (w 0x14c0a08647048a 0x88c2fb80850966 0xeb4623803b0a3e 0x210c06b80e11142) (w 0xc4449d818300a2 0x243406c8027124a 0x28942698861003a 0x16544ca897312ca)) (q (w 0x6c4bf858f0b12 0x446a89511316 0x24ea00dc58111e6 0x6c3f9403b8d92) (w 0x146362899c8097 0x12c029c3111275 0x3282025c001124a 0x39c15e84cf0db6)))))) (q (q (q (q (q (w 0xc74430890d01b2 0x6c4ce85130652 0xec00088f30096 0x24ea02cc01b133a) (w 0x18e364805f8652 0x1b2032c00101b2 0x301c2fc863f05da 0x135c430814101ce)) (q (w 0x301429d8c5f0652 0x1644b9851311aa 0x6c4ce80d11142 0x1a6000804b121a) (w 0x25fc013832910c1 0x44a8898b00d2 0x12c486805911e6 0x6c4ce80650076))) (q (q (w 0x1b24562403b932a 0x2674000803b0097 0x6e00d80510036 0x1bac08181fb1535) (w 0x133c53c87c10e16 0xee15e80e7018e 0x18d4028c3291791 0xec028886080b3)) (q (w 0x146000863511e6 0xcfc09580330271 0x220422d81870446 0x2e45f080cb0896) (w 0x262c16e82e106a6 0x134268403392a2 0x26ac514800f00aa 0x3e3aa875b135e)))) (q (q (q (w 0xfc4004840b1785 0xac2ab84750013 0x21840078033035a 0x103c018807f003e) (w 0x142d8853b0026 0xbac47989511316 0x1444000866f057a 0x1628a88a10a1e)) (q (w 0x2a6c007c05910c1 0x144b981b50002 0x18d44bf899d00a2 0x1734566401391e6) (w 0x3cc04a403194fe 0x286c1f383e30766 0xc448f82bd17c2 0x28444d58a29007a))) (q (q (w 0x6d400987550eb6 0x1444287800512e6 0x25fc362899d00a2 0x6c47989511316) (w 0x3a002c635121a 0x41c682f701ce 0x3e15e88f303b6 0x584104802300ad)) (q (w 0x1d6c4d787371452 0x286c17087550eb2 0x4e15e87e303b6 0x364011c0590001) (w 0x23cc00d800f0026 0x32ba007c90d000a 0x1ccc4f38bf300aa 0xa5402f40318e6a))))) (q (q (q (q (w 0x3a45418031040a 0x2c020801f10c2 0x44a8898b001e 0x1f8c47981db0036) (w 0x3e48682bd000a 0x9a00fca251339 0x6d4011886101b2 0x25444c58005001e)) (q (w 0x7a002c90d11e6 0x29e44b2851309a6 0x3e0ed80010082 0x24ec6638bd90031) (w 0x1f8c01483290ec2 0x3c07481af0366 0x262c4a8802710c2 0x40da89730b86))) (q (q (w 0x87402f4019857a 0x1b7c0d7898b198e 0x267a00fc9510366 0x279c52f8055195e) (w 0x6400f87610eca 0x218400780e9002a 0x1f8c4a8898b004e 0x25cc2e181b3057a)) (q (w 0x2592007c001036a 0x14d42b583f90dd2 0x12fc1ec85590ae2 0x2b7c52f89a11492) (w 0x1d843b1876513ce 0x36405f8be1003e 0x6d44b985c3001e 0x44a8898b035a)))) (q (q (q (w 0x76c00289950036 0x243415e87e311e6 0xca4003893a801f 0x218406686df000f) (w 0x2a6c16e82e1040a 0x1d843b18a110e6e 0x6c00089511316 0xaf43f188f303b6)) (q (w 0x87200ac00f121a 0x262c194893b06ae 0xca4646893a8033 0x29343ac8737040a) (w 0x262c06686df0032 0x25e45f9401992a2 0x4a00fc3e107b6 0x28b439b801f00b6))) (q (q (w 0x286c17087550eb2 0xbdc07388610032 0x25444c58015198e 0x23cc0ed801b0002) (w 0x3c48682bd0fc6 0x1041c68012802b 0x540748161017e 0x6c47981db001e)) (q (w 0x2672007c90d057a 0x74c28983f518a2 0x26ac0b08ce509a2 0x2fc1708755135e) (w 0x42db82bd01d2 0x2bc28880f28027 0xb200ac4d1099e 0x7e000850d0a26))))))) (q (q (q (q (q (w 0x132c057815b12c9 0x13fc00a80e710c2 0x26ac51484c309f6 0x286c17087550eb6) (w 0x7c00082bd1316 0x267200ac97f0026 0x132c1fa8c5100c6 0x7c00085b71356)) (q (w 0xb74221805e8047 0x44c580230eaa 0x33436f81d3057a 0x7640ea801501b2) (w 0x24344bf801312a2 0xb7400382048047 0x1d843b18a110e6e 0x33400c86df05e6))) (q (q (w 0x5415e89511316 0x400d80130046 0xec43082bd019e 0x2654007897f003e) (w 0x1e479890d000a 0x187c23a815b0011 0x301429d802f0056 0x1c0d681b512e6)) (q (w 0x16dc00f803b10c2 0x2654007897f0cde 0x23cc000890d000a 0x4191800585d6) (w 0x107c0068344800f 0x68c456861d0a76 0x135c36484b7133a 0x20ec18e8c5d1276)))) (q (q (q (w 0x133c3e0870b15b6 0x7c003886101ce 0x1447988d50b6e 0x2f1c000897f0cde) (w 0x1e0008005158a 0x4002831d1791 0x74025899c8013 0x1400085c90012)) (q (w 0x1c479800b12ca 0x112c0b083b28013 0x1f6424f89af106e 0x14dc0ed87050e06) (w 0xa440d880368017 0x1d143ae85f30726 0x2a0c22887fd0eea 0x15a41d986d70dbe))) (q (q (w 0x28b4316816105f2 0x3629b81db135e 0x119c261852b1371 0x1eb43eb889b0896) (w 0x143c0058061001a 0x9407385150a26 0x14dc0ed804507fa 0x8142f78b3a8017)) (q (w 0x1fd43a281b10a92 0xbe41d986df08a2 0x1d9c24f8adf00c2 0xb0c38187330fae) (w 0x1f043dd87bd058a 0x2c2678a791476 0x9400489730a6e 0x6c4a8898b01ce))))) (q (q (q (q (w 0x1e479800703b6 0x14003832310c1 0x14c00040058002 0x11a003c005124a) (w 0x400289250616 0x185427d80208013 0x267c39381170f76 0x170c4bf89730a6e)) (q (w 0x23cc00089510b6e 0x2e28986350036 0xe2006c61d009d 0x1a4c11184b314e2) (w 0x1ae435a851f0cca 0x3e1d68c4711aa 0x4e348851f0d6d 0x562b9804903e9))) (q (q (w 0xb3c11a82ab0085 0xf6441d80150606 0x23540da803500ba 0x1b7200cc4b311e6) (w 0x17dc1f58555002a 0x88c259801912e6 0x3400786250026 0x173c33883ad188e)) (q (w 0x384450803f001b 0x3640c1884301ae 0x14492801b10c2 0x4003800905ae) (w 0x40028925062e 0xfb427c847e801f 0x35c07b82491376 0x3425980430bfe)))) (q (q (q (w 0x36462382230306 0xeb4033801310c2 0x144c450899d0022 0x173c007850d0a2a) (w 0x2494338801b11aa 0x2416b8001000a 0xc5c492400d800e 0xfa002c001000a)) (q (w 0x400284d7144a 0x5a002c00d000e 0x13fc4d58a2d1342 0x37408b87d709f6) (w 0x170c005897f12e6 0x344b280050b6e 0x44a886350012 0x160038bc711e6))) (q (w 0x2003c3271275 0x3092004c0050862 0x31c07389b9066a 0x25444c5880d0306) (w 0x1c00480050002 0x11a003c0050002 0x400280070642 0x6))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h42 h43 h48 h58 h59 h62 h64 h92 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u48 (R u43 (R u42 Z2224 42) 43) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z999,Z1788,Z2796⟩,⟨⟨(R Z296 u69 69),(R Z3959 u62 62),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1171 85),Z1958,Z3105⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4042,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u92 Z1372 92),(R u48 (R u42 Z2342 42) 48),Z3424⟩,⟨⟨(R u48 Z795 48),Z4153,(R u48 Z795 48),(R u48 Z795 48)⟩,Z1547,Z2647,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3872,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1053 21),(R Z1844 u44 44),Z2839⟩,⟨⟨Z401,(R Z3979 u62 62),Z401,Z401⟩,Z1218,(R u101 Z2000 101),(R Z3209 u122 122)⟩,⟨⟨(R Z642 u5 5),Z4061,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u92 Z1435 92),Z2428,Z3489⟩,⟨(R u21 (R u1 Z847 1) 21),Z1589,Z2663,Z3666⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3919,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1083 21),(R u37 Z1875 37),Z2892⟩,⟨⟨Z471,Z4003,Z471,Z471⟩,(R u57 Z1245 57),(R (R u42 (R Z2139 u41 41) 42) u44 44),(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨Z723,Z4087,Z723,Z723⟩,(R u21 Z1464 21),Z2547,Z3521⟩,⟨Z922,(R u64 Z1626 64),Z2683,Z3724⟩⟩,⟨⟨⟨Z155,(R Z3938 u62 62),Z155,Z155⟩,(R u21 Z1133 21),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z519 43),Z4020,(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3327⟩,⟨⟨Z776,Z4110,Z776,Z776⟩,Z1527,Z2598,Z3574⟩,⟨Z956,(R u42 Z1727 42),(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3841,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1013 u28 28),Z1810,Z2802⟩,⟨⟨Z346,Z3963,Z346,Z346⟩,Z1189,(R u37 Z1969 37),(R Z3129 u62 62)⟩,⟨⟨(R u92 Z594 92),Z4046,(R u92 Z594 92),(R u92 Z594 92)⟩,(R u92 Z1423 92),(R (R Z2376 u106 106) u112 112),Z3437⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,Z1559,Z2651,Z3639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1061 85),Z1853,Z2849⟩,⟨⟨Z405,Z3983,Z405,Z405⟩,Z1223,(R u48 Z2028 48),(R u64 Z3221 64)⟩,⟨⟨Z647,Z4065,Z647,Z647⟩,(R u92 Z1439 92),(R u64 (R u48 Z2438 48) 64),Z3498⟩,⟨(R u85 (R u65 Z873 65) 85),Z1596,Z2667,Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3923,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1105 85),(R u37 Z1885 37),(R Z2907 u128 128)⟩,⟨⟨(R u42 Z477 42),Z4008,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u121 Z1265 121),(R u43 Z2188 43),(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨Z748,Z4095,Z748,Z748⟩,(R u85 Z1481 85),(R Z2563 u58 58),Z3543⟩,⟨Z929,(R Z1656 u128 128),Z2687,Z3758⟩⟩,⟨⟨⟨Z161,Z3942,Z161,Z161⟩,(R u21 Z1143 21),(R u37 Z1912 37),(R u121 Z2943 121)⟩,⟨⟨(R u43 Z528 43),Z4027,(R u43 Z528 43),(R u43 Z528 43)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3337⟩,⟨⟨(R u48 Z781 48),Z4141,(R u48 Z781 48),(R u48 Z781 48)⟩,Z1533,(R Z2616 u59 59),Z3589⟩,⟨Z969,Z1735,(R u101 (R u85 Z2745 85) 101),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u92 Z1026 92),Z1819,Z2811⟩,⟨⟨Z366,Z3968,Z366,Z366⟩,Z1197,(R u101 Z1985 101),(R u121 Z3143 121)⟩,⟨⟨(R u92 Z607 92),Z4050,(R u92 Z607 92),(R u92 Z607 92)⟩,(R u92 Z1427 92),(R u48 (R u43 Z2387 43) 48),Z3446⟩,⟨⟨Z815,Z4161,Z815,Z815⟩,Z1572,Z2655,Z3651⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1068 85),Z1862,Z2855⟩,⟨⟨(R Z429 u41 41),Z3987,(R Z429 u41 41),(R Z429 u41 41)⟩,Z1227,Z2044,Z3257⟩,⟨⟨Z695,Z4072,Z695,Z695⟩,(R u92 Z1444 92),(R u64 (R u48 Z2451 48) 64),Z3506⟩,⟨Z896,Z1600,Z2675,Z3710⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3927,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨Z486,Z4012,Z486,Z486⟩,(R u121 Z1277 121),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨Z763,(R Z4099 u62 62),Z763,Z763⟩,Z1496,Z2579,Z3559⟩,⟨Z934,(R u101 (R u65 Z1692 65) 101),Z2691,Z3767⟩⟩,⟨⟨⟨Z182,Z3946,Z182,Z182⟩,(R u85 Z1156 85),(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,Z1358,(R u101 Z2317 101),Z3359⟩,⟨⟨(R u48 Z786 48),Z4145,(R u48 Z786 48),(R u48 Z786 48)⟩,Z1539,Z2636,Z3603⟩,⟨Z982,(R Z1760 u106 106),(R Z2777 u62 62),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z1834,Z2830⟩,⟨⟨Z377,Z3975,Z377,Z377⟩,Z1213,(R u101 Z1996 101),Z3204⟩,⟨⟨Z618,Z4057,Z618,Z618⟩,(R u92 Z1431 92),(R u43 Z2395 43),Z3467⟩,⟨⟨(R Z829 u112 112),(R Z4165 u62 62),(R Z829 u112 112),(R Z829 u112 112)⟩,Z1585,Z2659,Z3658⟩⟩,⟨⟨⟨Z87,Z3915,Z87,Z87⟩,(R u21 Z1077 21),Z1868,Z2882⟩,⟨⟨Z459,Z3993,Z459,Z459⟩,Z1231,(R u121 Z2109 121),(R Z3261 u128 128)⟩,⟨⟨Z718,Z4076,Z718,Z718⟩,(R u21 Z1452 21),Z2511,Z3514⟩,⟨Z901,Z1609,Z2679,Z3716⟩⟩,⟨⟨⟨Z141,Z3934,Z141,Z141⟩,Z1129,(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121)⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,Z1293,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3321⟩,⟨⟨Z772,Z4106,Z772,Z772⟩,Z1512,(R Z2591 u122 122),Z3568⟩,⟨Z944,Z1712,Z2699,Z3776⟩⟩,⟨⟨⟨Z262,Z3954,Z262,Z262⟩,(R u85 Z1167 85),(R u101 Z1939 101),Z3052⟩,⟨⟨Z555,Z4035,Z555,Z555⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3399⟩,⟨⟨(R u48 Z790 48),Z4149,(R u48 Z790 48),(R u48 Z790 48)⟩,Z1543,Z2643,Z3612⟩,⟨Z990,(R u43 Z1773 43),Z2792,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1005,Z1797,Z2797⟩,⟨⟨(R Z298 u69 69),Z3960,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,(R u37 Z1959 37),(R u57 Z3117 57)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4043,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1393,(R u42 Z2347 42),Z3432⟩,⟨⟨(R u48 Z796 48),Z4154,(R u48 Z796 48),(R u48 Z796 48)⟩,Z1553,Z2648,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),Z1845,Z2840⟩,⟨⟨Z402,Z3980,Z402,Z402⟩,Z1219,Z2011,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z643 u5 5),Z4062,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u92 Z1436 92),(R (R Z2429 u107 107) u112 112),Z3491⟩,⟨(R u21 (R u1 Z849 1) 21),Z1591,Z2664,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3920,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z1876 37),Z2895⟩,⟨⟨(R u42 Z472 42),Z4004,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u57 Z1248 57),(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R u64 Z3271 64)⟩,⟨⟨Z724,Z4088,Z724,Z724⟩,(R u21 Z1467 21),Z2551,Z3522⟩,⟨Z924,(R Z1627 u28 28),Z2684,Z3733⟩⟩,⟨⟨⟨Z157,Z3939,Z157,Z157⟩,(R u21 Z1140 21),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨Z520,Z4021,Z520,Z520⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3328⟩,⟨⟨Z777,Z4111,Z777,Z777⟩,Z1529,Z2604,Z3577⟩,⟨Z957,(R u42 Z1729 42),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1014 u28 28),(R Z1813 u107 107),Z2803⟩,⟨⟨(R Z349 u69 69),Z3964,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u37 Z1970 37),(R u121 Z3132 121)⟩,⟨⟨(R u92 Z599 92),Z4047,(R u92 Z599 92),(R u92 Z599 92)⟩,(R u92 Z1424 92),(R (R Z2377 u106 106) u112 112),Z3439⟩,⟨⟨Z806,(R Z4158 u62 62),Z806,Z806⟩,Z1560,Z2652,Z3641⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),Z1855,Z2850⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1224,(R u48 Z2029 48),Z3227⟩,⟨⟨Z648,Z4066,Z648,Z648⟩,(R u92 Z1440 92),(R u48 Z2439 48),Z3500⟩,⟨(R u85 (R u65 Z875 65) 85),Z1597,Z2668,Z3696⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3924,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1106 85),(R u37 (R Z1888 u5 5) 37),(R Z2909 u128 128)⟩,⟨⟨(R u42 Z478 42),Z4009,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u121 Z1268 121),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨Z749,Z4096,Z749,Z749⟩,(R u85 Z1484 85),(R Z2565 u58 58),Z3545⟩,⟨Z930,(R u37 (R u1 Z1666 1) 37),Z2688,Z3759⟩⟩,⟨⟨⟨Z163,Z3943,Z163,Z163⟩,(R u21 Z1144 21),(R u37 Z1913 37),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u43 Z531 43),Z4028,(R u43 Z531 43),(R u43 Z531 43)⟩,Z1341,(R u101 Z2307 101),Z3339⟩,⟨⟨Z782,Z4142,Z782,Z782⟩,Z1536,(R Z2618 u59 59),Z3598⟩,⟨Z971,Z1750,(R u101 (R u85 Z2746 85) 101),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u92 Z1029 92),Z1822,Z2812⟩,⟨⟨Z370,Z3969,Z370,Z370⟩,Z1199,(R u101 Z1986 101),(R u121 Z3144 121)⟩,⟨⟨(R u92 Z610 92),Z4051,(R u92 Z610 92),(R u92 Z610 92)⟩,(R u92 Z1428 92),(R u48 (R u43 Z2388 43) 48),Z3449⟩,⟨⟨Z817,Z4162,Z817,Z817⟩,Z1577,Z2656,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),Z1865,Z2856⟩,⟨⟨(R u65 Z449 65),Z3988,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1228,Z2049,(R Z3258 u128 128)⟩,⟨⟨Z697,Z4073,Z697,Z697⟩,(R u92 Z1445 92),(R u48 (R Z2457 u44 44) 48),Z3508⟩,⟨Z897,Z1601,Z2676,Z3712⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3928,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1110 85),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨Z496,(R Z4013 u62 62),Z496,Z496⟩,(R u121 Z1280 121),Z2269,Z3317⟩,⟨⟨Z764,(R Z4100 u62 62),Z764,Z764⟩,Z1500,Z2580,Z3560⟩,⟨Z936,(R u101 (R u65 Z1698 65) 101),Z2692,Z3773⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,(R u85 Z1157 85),(R u101 Z1936 101),(R u121 Z3036 121)⟩,⟨⟨Z543,(R Z4032 u62 62),Z543,Z543⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3375⟩,⟨⟨(R u48 Z787 48),(R Z4146 u62 62),(R u48 Z787 48),(R u48 Z787 48)⟩,Z1540,Z2639,Z3604⟩,⟨Z983,(R Z1763 u106 106),(R Z2778 u62 62),Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1044 21),(R Z1839 u44 44),Z2832⟩,⟨⟨Z393,Z3976,Z393,Z393⟩,Z1215,(R u101 Z1997 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z621,Z4058,Z621,Z621⟩,(R u92 Z1432 92),(R u43 Z2399 43),Z3470⟩,⟨⟨Z830,Z4166,Z830,Z830⟩,Z1586,Z2660,Z3661⟩⟩,⟨⟨⟨Z88,(R Z3916 u62 62),Z88,Z88⟩,(R u21 Z1078 21),Z1869,Z2886⟩,⟨⟨(R u42 Z463 42),Z3994,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1235,(R (R Z2112 u106 106) u107 107),(R Z3262 u128 128)⟩,⟨⟨Z719,(R Z4077 u62 62),Z719,Z719⟩,(R u21 Z1456 21),(R u121 Z2516 121),Z3515⟩,⟨Z903,(R u64 Z1610 64),Z2680,Z3718⟩⟩,⟨⟨⟨Z147,Z3935,Z147,Z147⟩,(R u21 Z1130 21),Z1905,(R u121 Z2936 121)⟩,⟨⟨Z515,Z4017,Z515,Z515⟩,Z1296,Z2276,Z3322⟩,⟨⟨Z773,Z4107,Z773,Z773⟩,Z1517,(R Z2592 u122 122),Z3569⟩,⟨Z945,(R u42 Z1723 42),Z2700,Z3780⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3955,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,(R Z1367 u59 59),(R u48 (R u42 Z2330 42) 48),Z3408⟩,⟨⟨(R u48 Z792 48),Z4150,(R u48 Z792 48),(R u48 Z792 48)⟩,Z1544,Z2644,Z3613⟩,⟨Z992,(R u43 Z1774 43),Z2793,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1011 u28 28),Z1798,Z2798⟩,⟨⟨(R Z326 u5 5),Z3961,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1187,(R u37 Z1960 37),(R u57 Z3118 57)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4044,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R u92 Z1421 92),Z2365,Z3433⟩,⟨⟨Z798,Z4155,Z798,Z798⟩,Z1554,Z2649,Z3635⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 (R Z1059 u5 5) 21),Z1846,Z2841⟩,⟨⟨Z403,Z3981,Z403,Z403⟩,Z1221,(R u48 Z2016 48),Z3211⟩,⟨⟨(R Z644 u5 5),(R Z4063 u62 62),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u92 Z1437 92),(R (R Z2430 u107 107) u112 112),Z3495⟩,⟨(R u85 (R u65 Z862 65) 85),Z1592,Z2665,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3921,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z1879 37),Z2898⟩,⟨⟨(R u42 Z474 42),Z4006,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u57 Z1251 57),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨Z734,Z4089,Z734,Z734⟩,Z1470,Z2557,Z3524⟩,⟨Z925,(R u92 Z1633 92),Z2685,Z3735⟩⟩,⟨⟨⟨Z158,Z3940,Z158,Z158⟩,(R u21 Z1141 21),(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨(R u43 Z521 43),Z4022,(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2296 37),Z3331⟩,⟨⟨Z778,(R Z4112 u62 62),Z778,Z778⟩,Z1530,Z2610,Z3578⟩,⟨Z959,(R u42 Z1730 42),(R u101 (R u85 Z2736 85) 101),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1015 u28 28),(R Z1817 u107 107),Z2804⟩,⟨⟨Z353,Z3965,Z353,Z353⟩,Z1194,(R u37 Z1971 37),(R u121 Z3137 121)⟩,⟨⟨(R u92 Z601 92),(R Z4048 u62 62),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u92 Z1425 92),Z2382,Z3441⟩,⟨⟨Z809,(R Z4159 u62 62),Z809,Z809⟩,Z1566,Z2653,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3898,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1064 85),Z1857,Z2851⟩,⟨⟨(R u1 Z414 1),Z3985,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1225,Z2034,Z3231⟩,⟨⟨(R Z669 u69 69),Z4067,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u92 Z1441 92),(R u48 Z2444 48),Z3501⟩,⟨Z883,Z1598,Z2672,Z3707⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3925,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u101 Z1889 101),(R Z2910 u128 128)⟩,⟨⟨(R u42 Z479 42),Z4010,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u121 Z1271 121),(R (R u43 (R Z2192 u41 41) 43) u44 44),(R u64 Z3282 64)⟩,⟨⟨Z757,Z4097,Z757,Z757⟩,(R u85 Z1487 85),(R Z2566 u58 58),Z3546⟩,⟨Z931,(R u37 (R u1 Z1672 1) 37),Z2689,Z3762⟩⟩,⟨⟨⟨Z164,Z3944,Z164,Z164⟩,(R u21 Z1145 21),(R u101 Z1932 101),(R u121 Z3026 121)⟩,⟨⟨(R u43 Z532 43),Z4029,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1353,(R u101 Z2313 101),Z3341⟩,⟨⟨Z783,Z4143,Z783,Z783⟩,Z1537,(R Z2619 u59 59),Z3601⟩,⟨Z972,Z1751,Z2753,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1032 92),Z1825,Z2823⟩,⟨⟨Z372,Z3973,Z372,Z372⟩,Z1200,(R u101 Z1987 101),Z3192⟩,⟨⟨(R u92 Z611 92),Z4052,(R u92 Z611 92),(R u92 Z611 92)⟩,(R u92 Z1429 92),(R u48 (R u43 Z2389 43) 48),Z3454⟩,⟨⟨Z820,(R Z4163 u62 62),Z820,Z820⟩,Z1582,Z2657,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1866,Z2859⟩,⟨⟨(R u65 Z450 65),Z3991,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1229,Z2050,(R Z3259 u128 128)⟩,⟨⟨Z707,Z4074,Z707,Z707⟩,Z1447,Z2488,Z3509⟩,⟨Z898,Z1606,Z2677,Z3713⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3932,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1896 101),(R u57 Z2927 57)⟩,⟨⟨(R Z508 u106 106),(R Z4014 u62 62),(R Z508 u106 106),(R Z508 u106 106)⟩,Z1282,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3318⟩,⟨⟨Z766,Z4101,Z766,Z766⟩,Z1501,(R Z2588 u122 122),Z3563⟩,⟨Z941,(R u101 (R u65 Z1703 65) 101),Z2693,Z3774⟩⟩,⟨⟨⟨Z187,Z3949,Z187,Z187⟩,(R u85 Z1159 85),(R u101 Z1937 101),(R u121 Z3038 121)⟩,⟨⟨Z544,Z4033,Z544,Z544⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3380⟩,⟨⟨Z788,Z4147,Z788,Z788⟩,Z1541,Z2641,Z3608⟩,⟨Z985,Z1765,Z2790,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3870,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1046 21),(R Z1842 u44 44),Z2837⟩,⟨⟨Z395,Z3977,Z395,Z395⟩,Z1216,(R u101 Z1998 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z622,Z4059,Z622,Z622⟩,(R u92 Z1433 92),(R u43 Z2401 43),Z3471⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4167 u62 62),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1587,Z2661,Z3663⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3917,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1080 21),Z1870,Z2888⟩,⟨⟨(R u42 Z466 42),Z4001,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u57 Z1239 57),(R u42 Z2135 42),Z3263⟩,⟨⟨Z720,Z4078,Z720,Z720⟩,(R u21 Z1461 21),Z2537,Z3517⟩,⟨Z906,(R u64 Z1615 64),Z2681,Z3721⟩⟩,⟨⟨⟨Z149,Z3936,Z149,Z149⟩,(R u21 Z1131 21),(R u37 Z1906 37),(R u121 Z2937 121)⟩,⟨⟨(R u43 Z516 43),Z4018,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2278 37),Z3323⟩,⟨⟨Z774,Z4108,Z774,Z774⟩,(R Z1524 u62 62),(R Z2593 u122 122),Z3570⟩,⟨Z946,Z1724,(R u37 (R u21 Z2710 21) 37),Z3782⟩⟩,⟨⟨⟨Z287,Z3957,Z287,Z287⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R u92 Z3088 92)⟩,⟨⟨Z566,Z4037,Z566,Z566⟩,(R u92 Z1368 92),(R u42 Z2336 42),Z3410⟩,⟨⟨(R u48 Z793 48),Z4151,(R u48 Z793 48),(R u48 Z793 48)⟩,Z1545,Z2645,Z3614⟩,⟨Z993,(R u43 Z1782 43),Z2794,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3840,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1012,Z1801,Z2799⟩,⟨⟨Z335,Z3962,Z335,Z335⟩,Z1188,(R u37 Z1962 37),(R u57 Z3124 57)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4045,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u92 Z1422 92),Z2375,Z3436⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,Z1558,Z2650,Z3637⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1060 85),Z1849,Z2842⟩,⟨⟨Z404,Z3982,Z404,Z404⟩,Z1222,(R u48 Z2022 48),(R u64 Z3214 64)⟩,⟨⟨Z645,Z4064,Z645,Z645⟩,(R u92 Z1438 92),(R u48 Z2437 48),Z3496⟩,⟨(R u85 (R u65 Z868 65) 85),Z1595,Z2666,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3922,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1880 37),(R Z2906 u128 128)⟩,⟨⟨(R u42 Z475 42),Z4007,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1256,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u64 Z3273 64)⟩,⟨⟨Z747,Z4092,Z747,Z747⟩,(R u85 Z1475 85),(R Z2562 u58 58),Z3525⟩,⟨Z927,(R u92 Z1637 92),Z2686,Z3756⟩⟩,⟨⟨⟨Z160,Z3941,Z160,Z160⟩,(R u21 Z1142 21),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨(R u43 Z522 43),Z4026,(R u43 Z522 43),(R u43 Z522 43)⟩,(R u92 Z1325 92),(R Z2299 u41 41),Z3335⟩,⟨⟨Z779,Z4113,Z779,Z779⟩,Z1532,(R Z2615 u59 59),Z3579⟩,⟨Z962,(R u42 Z1732 42),(R u101 (R u85 Z2742 85) 101),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1020 92),Z1818,Z2806⟩,⟨⟨Z360,Z3966,Z360,Z360⟩,Z1195,(R u37 Z1972 37),(R u121 Z3138 121)⟩,⟨⟨(R u92 Z605 92),Z4049,(R u92 Z605 92),(R u92 Z605 92)⟩,(R u92 Z1426 92),(R u48 (R u43 Z2383 43) 48),Z3445⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,Z1571,Z2654,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3901,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1066 85),Z1859,Z2852⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1226,Z2043,(R Z3237 u59 59)⟩,⟨⟨Z671,Z4071,Z671,Z671⟩,(R u92 Z1442 92),(R u64 (R u48 Z2445 48) 64),Z3505⟩,⟨Z894,Z1599,Z2674,Z3708⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3926,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u101 Z1891 101),(R Z2911 u128 128)⟩,⟨⟨Z480,Z4011,Z480,Z480⟩,(R u121 Z1274 121),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨Z760,Z4098,Z760,Z760⟩,(R u85 Z1490 85),(R Z2567 u58 58),Z3547⟩,⟨Z932,(R u37 (R u1 Z1678 1) 37),Z2690,Z3763⟩⟩,⟨⟨⟨Z176,Z3945,Z176,Z176⟩,Z1154,(R u101 Z1933 101),(R u121 Z3027 121)⟩,⟨⟨Z533,Z4030,Z533,Z533⟩,Z1355,(R u101 Z2316 101),Z3351⟩,⟨⟨(R u48 Z784 48),Z4144,(R u48 Z784 48),(R u48 Z784 48)⟩,Z1538,Z2630,Z3602⟩,⟨Z980,Z1754,Z2766,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1035 92),Z1828,Z2829⟩,⟨⟨Z376,Z3974,Z376,Z376⟩,Z1206,(R u101 Z1995 101),Z3194⟩,⟨⟨Z613,Z4053,Z613,Z613⟩,(R u92 Z1430 92),(R u43 Z2394 43),Z3458⟩,⟨⟨(R Z828 u112 112),Z4164,(R Z828 u112 112),(R Z828 u112 112)⟩,Z1583,Z2658,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1076,Z1867,Z2863⟩,⟨⟨Z455,Z3992,Z455,Z455⟩,Z1230,Z2056,(R Z3260 u128 128)⟩,⟨⟨Z715,Z4075,Z715,Z715⟩,(R u21 Z1449 21),(R u57 Z2490 57),Z3512⟩,⟨Z899,Z1608,Z2678,Z3715⟩⟩,⟨⟨⟨Z139,Z3933,Z139,Z139⟩,(R u85 Z1112 85),(R u101 Z1901 101),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,Z1288,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3319⟩,⟨⟨Z771,Z4102,Z771,Z771⟩,Z1511,(R Z2589 u122 122),Z3564⟩,⟨Z943,(R u101 (R u65 Z1704 65) 101),Z2696,Z3775⟩⟩,⟨⟨⟨Z261,Z3953,Z261,Z261⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨⟨Z550,Z4034,Z550,Z550⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3384⟩,⟨⟨Z789,Z4148,Z789,Z789⟩,Z1542,Z2642,Z3610⟩,⟨Z989,(R u43 Z1770 43),Z2791,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3871,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R Z1843 u44 44),Z2838⟩,⟨⟨Z400,Z3978,Z400,Z400⟩,Z1217,(R u101 Z1999 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4060,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u92 Z1434 92),Z2424,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1588,Z2662,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3918,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1081 21),(R u37 Z1873 37),Z2889⟩,⟨⟨(R u42 Z469 42),Z4002,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u57 Z1242 57),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R u64 Z3269 64)⟩,⟨⟨Z721,Z4079,Z721,Z721⟩,(R u21 Z1462 21),Z2541,Z3519⟩,⟨Z908,(R u64 Z1621 64),Z2682,Z3722⟩⟩,⟨⟨⟨Z151,Z3937,Z151,Z151⟩,(R u21 Z1132 21),(R u37 Z1907 37),(R u121 Z2938 121)⟩,⟨⟨Z518,Z4019,Z518,Z518⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2284 37),Z3325⟩,⟨⟨Z775,Z4109,Z775,Z775⟩,(R Z1526 u62 62),Z2594,Z3572⟩,⟨Z954,(R u42 Z1726 42),(R u37 (R u21 Z2716 21) 37),Z3783⟩⟩,⟨⟨⟨Z293,Z3958,Z293,Z293⟩,(R u85 Z1170 85),Z1957,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z567,Z4038,Z567,Z567⟩,(R u92 Z1369 92),(R u48 (R u42 Z2340 42) 48),Z3412⟩,⟨⟨Z794,(R Z4152 u62 62),Z794,Z794⟩,Z1546,Z2646,Z3619⟩,⟨Z995,(R u43 Z1785 43),Z2795,Z3829⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
