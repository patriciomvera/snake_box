import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2755665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658213859356) (lf 57349) (lf 57349)) (lf 123705863954585) (lf 127007083520135) (lf 15906480301)) (node (node (lf 92918464454789) (lf 116560312827956) (lf 92918464454789) (lf 92918464454789)) (lf 483373) (lf 44535523123217) (lf 3252619)) (node (node (lf 99516339626131) (lf 136353669906516) (lf 99516339626131) (lf 99516339626131)) (lf 1482805) (lf 14967070875) (lf 3506487)) (node (lf 981886983818403986) (lf 35738356244511) (lf 123710025113761) (lf 3162479))) (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (lf 303139) (lf 114912455598217) (lf 130857723298000)) (node (node (lf 112709673787525) (lf 876598) (lf 112709673787525) (lf 112709673787525)) (lf 7315267629) (lf 14027432081) (lf 3522833)) (node (node (lf 30238650343447) (lf 15772450916) (lf 30238650343447) (lf 30238650343447)) (lf 106115288604825) (lf 139103322218715) (lf 3293509)) (node (lf 1302559) (lf 140200551768223) (lf 13208364209916567142438) (lf 3416479))) (node (node (node (lf 2617368583) (lf 13423108168) (lf 2617368583) (lf 2617368583)) (lf 99517145063557) (lf 1794255) (lf 1040505)) (node (node (lf 114909770817673) (lf 138551351017536) (lf 114909770817673) (lf 114909770817673)) (lf 7449468943) (lf 122610110881943) (lf 3326235)) (node (lf 10330320810210796666888) (lf 35738222026805) (lf 53332690034719) (lf 3211601)) (node (lf 8191075032088930599054) (lf 869298094524989600) (lf 57731139051561) (lf 117657408552976))) (node (node (node (lf 40133852209159) (lf 98967321215016) (lf 40133852209159) (lf 40133852209159)) (lf 127004935774343) (lf 15906480325) (lf 208915598770268)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 11215908654132681342992) (lf 136903762043033) (lf 3195179)) (node (lf 7969822190145161576596) (lf 103916399665309) (lf 122610245099679) (lf 3318163)) (node (lf 18143888220177) (lf 117111747322053) (lf 15638012073) (lf 117657945423896)))) (node (node (node (node (lf 9518817198302440767492) (lf 136349911810076) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88521223381137) (lf 7896134315035445444742) (lf 13503516619794991923246)) (node (node (lf 110512261111941) (lf 136351522422836) (lf 110512261111941) (lf 110512261111941)) (lf 10994736881380318609442) (lf 53331750363153) (lf 3326211)) (node (node (lf 117108525703317) (lf 125358687682646) (lf 117108525703317) (lf 117108525703317)) (lf 169328347742228) (lf 68725987057755) (lf 3195197)) (node (lf 85837127537679366701088780) (lf 69823350956087) (lf 1013431976714698912) (lf 3482023))) (node (node (node (lf 9463472261) (lf 136350046027806) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 8560226109437932765320) (lf 130857454665904)) (node (node (lf 112710479093893) (lf 17046683702) (lf 112710479093893) (lf 112710479093893)) (lf 15906250925) (lf 15101206673) (lf 3162391)) (node (node (lf 84023517546404981246148614) (lf 15772467302) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 864792845361676440) (lf 123709890928845) (lf 3342663)) (node (lf 86441664369572614550798358) (lf 11806208975238779502624) (lf 130857454854342) (lf 3539325))) (node (node (node (lf 9597689991) (lf 14362632278) (lf 9597689991) (lf 9597689991)) (lf 125906229436549) (lf 1053962173398220994) (lf 1040487)) (node (node (lf 7674638256168252850316) (lf 14228676692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819226791) (lf 118761685827734) (lf 3359007)) (node (lf 1261025489527685128) (lf 35738221977645) (lf 53332689936415) (lf 3342673)) (node (lf 8191210140077751713934) (lf 1614019) (lf 128108608659657) (lf 136349106503696))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663433) (lf 6376005711) (lf 1711436585126035516)) (node (node (lf 29139004497941) (lf 125357748158536) (lf 29139004497941) (lf 29139004497941)) (lf 106114751783057) (lf 119311307448473) (lf 3326251)) (node (lf 10404224882845128286226) (lf 139101174472885) (lf 140202699579551) (lf 3440993)) (node (lf 53328528777233) (lf 7822338331541218279556) (lf 909419) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 92369580261406) (lf 1597573) (lf 1597573)) (lf 123705863938193) (lf 44535120453641) (lf 16040911023)) (node (node (lf 110512261243017) (lf 548918) (lf 110512261243017) (lf 110512261243017)) (lf 1532079) (lf 15101206735) (lf 3457285)) (node (node (lf 117108525670533) (lf 139652339056726) (lf 117108525670533) (lf 117108525670533)) (lf 34638307581975) (lf 53332555767837) (lf 3375425)) (node (lf 86322065875085) (lf 34638307647519) (lf 59930430971941) (lf 3424633))) (node (node (node (lf 11074117765) (lf 12080021539) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 745549) (lf 2040021)) (node (node (lf 96217938927759) (lf 116561118134336) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 186923151433748) (lf 3375385)) (node (node (lf 87421443301511) (lf 16643981419) (lf 87421443301511) (lf 87421443301511)) (lf 1116998273120665752) (lf 123709890863261) (lf 3490121)) (node (lf 105014166282395) (lf 1441187618913386528) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 15435874339) (lf 10134610055) (lf 10134610055)) (lf 30239724216359) (lf 7315529805) (lf 843831)) (node (node (lf 1812127763) (lf 15302418532) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 119311441764553) (lf 3211559)) (node (lf 101715094462601) (lf 68723839311901) (lf 140202833862875) (lf 3473749)) (node (lf 35736342749213) (lf 55531042054213) (lf 136904835915977) (lf 10200834072))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 14027448519) (lf 140203773386943)) (node (node (lf 46732801155093) (lf 138551887888456) (lf 46732801155093) (lf 46732801155093)) (lf 97318390276241) (lf 136903761928345) (lf 3326257)) (node (lf 102815008792731) (lf 103915996946589) (lf 53332690051153) (lf 3391845)) (node (lf 53330676293657) (lf 56630151028807) (lf 68726792429645) (lf 86871887822876)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 123708011454617) (lf 12101532530700077023240) (lf 9372022478413690945710)) (node (node (lf 9887797121270329483268) (lf 14362001462) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 14027432137) (lf 3195149)) (node (node (lf 1237015) (lf 136354475212896) (lf 1237015) (lf 1237015)) (lf 136902151184565) (lf 68725718556749) (lf 3522881)) (node (lf 8117414157133615939732) (lf 106115691307167) (lf 1603338648727093284) (lf 3539321))) (node (node (node (lf 7231862348606289805445) (lf 12886237248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274414894044026257412) (lf 1679555) (lf 2072757)) (node (node (lf 26939175837705) (lf 126456722931776) (lf 26939175837705) (lf 26939175837705)) (lf 3288719399) (lf 990910679573102740) (lf 3490073)) (node (node (lf 118208171532423) (lf 17047576702) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 9298167940976811344076) (lf 3260747)) (node (lf 105014032031887) (lf 869299194305118384) (lf 66527500754985) (lf 105562780467216))) (node (node (node (lf 7305658333200028598407) (lf 16644333688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56627600613383) (lf 14027432133) (lf 16711884985)) (node (node (lf 84672462880915) (lf 16643981379) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 136904298930391) (lf 3457321)) (node (lf 119307280490633) (lf 95507501207548606221221916) (lf 123710025162911) (lf 3391835)) (node (lf 53328528793625) (lf 55531042021381) (lf 15638241481) (lf 105563317338136))) (node (node (node (lf 92919001325703) (lf 139649252048936) (lf 92919001325703) (lf 92919001325703)) (lf 8560081976655523119240) (lf 14966972615) (lf 140203706269886)) (node (node (lf 83418980840616371454885892) (lf 125358553464916) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879686289) (lf 6376087579) (lf 3473717)) (node (lf 120409073885339) (lf 9298023808194401632412) (lf 12986944728738600452128) (lf 3359079)) (node (lf 106113677910173) (lf 118211393167559) (lf 15906676941) (lf 105563585773596))))) (node (node (node (node (node (lf 155653) (lf 123155772080156) (lf 155653) (lf 155653)) (lf 106113677910161) (lf 127008023109831) (lf 139104127393965)) (node (node (lf 110510650499205) (lf 117659824472116) (lf 110510650499205) (lf 110510650499205)) (lf 385059) (lf 53331750412305) (lf 3260675)) (node (node (lf 117108525670547) (lf 138552693194836) (lf 117108525670547) (lf 117108525670547)) (lf 33538661720085) (lf 122060556427418) (lf 3522871)) (node (lf 981886983952621714) (lf 69823350956091) (lf 1013431976714764496) (lf 3211631))) (node (node (node (lf 4630585349) (lf 125354929586206) (lf 4630585349) (lf 4630585349)) (lf 319523) (lf 119311039013001) (lf 130857723297968)) (node (node (lf 95118293082253) (lf 1925174) (lf 95118293082253) (lf 95118293082253)) (lf 7315234853) (lf 15101206729) (lf 3195157)) (node (node (lf 47830836387863) (lf 136354743648356) (lf 47830836387863) (lf 47830836387863)) (lf 136902151184553) (lf 123709890977949) (lf 3342661)) (node (lf 52231030431771) (lf 864796144299262110) (lf 131407277777095) (lf 3441021))) (node (node (node (lf 2617434119) (lf 14227767331) (lf 2617434119) (lf 2617434119)) (lf 125906229469349) (lf 1925327) (lf 991335)) (node (node (lf 6493974569610265067656) (lf 139650862661696) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 122609976533143) (lf 3440925)) (node (lf 10330320810210796666888) (lf 68723839311931) (lf 69825498701911) (lf 3244369)) (node (lf 8191210140627843104918) (lf 1597507) (lf 66527500509225) (lf 123154966773776))) (node (node (node (lf 40134925950983) (lf 11274731560) (lf 40134925950983) (lf 40134925950983)) (lf 783718705347707014) (lf 13758931085) (lf 208915598770236)) (node (node (lf 29139004465171) (lf 116561655005256) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 123709622493385) (lf 3244331)) (node (lf 7969822186296669536392) (lf 139100906021021) (lf 140202699612319) (lf 3342687)) (node (lf 35736342732825) (lf 117111478853765) (lf 136904835670185) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 106113677893785) (lf 8486430125394151096454) (lf 13503584176538449985582)) (node (node (lf 92919001391241) (lf 138550545711156) (lf 92919001391241) (lf 92919001391241)) (lf 1433773) (lf 12396576851988690042896) (lf 3350935)) (node (node (lf 99516071190661) (lf 126458199326806) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136010772) (lf 68725718605909) (lf 3277117)) (node (lf 85837127663781805736280084) (lf 35738356146207) (lf 1013431976446263456) (lf 3252619))) (node (node (node (lf 10000343173) (lf 139648580960286) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 8560262138234951729288) (lf 129757943038128)) (node (node (lf 918828892453707908) (lf 12885450816) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 8265082710607389065360) (lf 3227927)) (node (node (lf 84023517546408279781031942) (lf 136354877866086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1116998273120764072) (lf 139103322218709) (lf 3408201)) (node (lf 86441664369572614550798350) (lf 1441187619047702576) (lf 130857454854310) (lf 3359103))) (node (node (node (lf 10134560903) (lf 15033172003) (lf 10134560903) (lf 10134560903)) (lf 8412490009117514285188) (lf 1679437) (lf 1040471)) (node (node (lf 7674638256168252850312) (lf 14362001475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 999917878962077846) (lf 3522847)) (node (lf 1261025489527668744) (lf 35738221977629) (lf 69825498701855) (lf 3375445)) (node (lf 1318945) (lf 1630403) (lf 16712016103) (lf 139647641436176))) (node (node (node (lf 22541666230281) (lf 116559507521576) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929636) (lf 7449747535) (lf 139104060407996)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 12953460911) (lf 136903762026649) (lf 3178801)) (node (lf 10404369013426366930962) (lf 106115557073053) (lf 8265145767599913156766) (lf 3490145)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 1941739) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 98966650126366) (lf 1204359) (lf 1204359)) (lf 123708011454621) (lf 12101532530700077023300) (lf 17114718415)) (node (node (lf 7379454313395251101828) (lf 1597494) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1925295) (lf 123709085573265) (lf 3514795)) (node (node (lf 117110136348821) (lf 125359358771296) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 68725987057741) (lf 3408193)) (node (lf 121506572230797) (lf 96114251522628260181950494) (lf 59930162274341) (lf 3449251))) (node (node (node (lf 13221601413) (lf 442403) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 745539) (lf 2039989)) (node (node (lf 113810124972175) (lf 117660629778496) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 186922681532436) (lf 3408153)) (node (node (lf 118208171548823) (lf 16644923512) (lf 118208171548823) (lf 118208171548823)) (lf 4228341787) (lf 139103322218653) (lf 3162443)) (node (lf 122606352326811) (lf 106115691389105) (lf 66527500755045) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 15436374118) (lf 11208417415) (lf 11208417415)) (lf 56628003282983) (lf 5436448781) (lf 712759)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 136903762043093) (lf 3227943)) (node (lf 88520954912905) (lf 68723570810925) (lf 123710025195679) (lf 3490133)) (node (lf 53328528793629) (lf 46734143692805) (lf 136904835915945) (lf 92369177608216))) (node (node (node (lf 84122371432583) (lf 15771959336) (lf 84122371432583) (lf 84122371432583)) (lf 101716705222823) (lf 14966989007) (lf 17114710238)) (node (node (lf 29139004465157) (lf 139651399532616) (lf 29139004465157) (lf 29139004465157)) (lf 11879686313) (lf 9150593986187708924056) (lf 3375413)) (node (lf 120407194837147) (lf 139100905971869) (lf 1585320401457348688) (lf 3457381)) (node (lf 53330676293649) (lf 56629748359175) (lf 68726792429613) (lf 92369446043676)))) (node (node (node (node (lf 1597587) (lf 109961766567966) (lf 1597587) (lf 1597587)) (lf 123708011454609) (lf 12101532530700077006856) (lf 16040960209)) (node (node (lf 9887797121271134789636) (lf 15033172022) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 114912724066449) (lf 3244301)) (node (node (lf 17044108140563) (lf 138553498501216) (lf 17044108140563) (lf 17044108140563)) (lf 101716973658265) (lf 68725718556701) (lf 3547567)) (node (lf 8117414157133615939724) (lf 140200686117039) (lf 1603340847750348836) (lf 3187075))) (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 99517413531813) (lf 1794253) (lf 1876181)) (node (node (lf 44533509398541) (lf 12885778496) (lf 44533509398541) (lf 44533509398541)) (lf 4228259887) (lf 1761367) (lf 3522841)) (node (node (lf 711652314142883974) (lf 138555109113976) (lf 711652314142883974) (lf 711652314142883974)) (lf 12819325083) (lf 9298154428528259072156) (lf 3293515)) (node (lf 122608365592731) (lf 869299194305118368) (lf 57731273269289) (lf 9664225296))) (node (node (node (lf 1122313) (lf 16912449571) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 14832771277) (lf 136904768684216)) (node (node (lf 1220629) (lf 16644595832) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 123709622509721) (lf 3506473)) (node (lf 119307817394313) (lf 106115557187765) (lf 140202833862863) (lf 3178845)) (node (lf 35736342749201) (lf 97926090784102505085681668) (lf 15638241449) (lf 10201096216))) (node (node (node (lf 110511187370119) (lf 12080037940) (lf 110511187370119) (lf 110511187370119)) (lf 8560118005452542083208) (lf 16040714439) (lf 140203706269886)) (node (node (lf 86321931657363) (lf 126458065109076) (lf 86321931657363) (lf 86321931657363)) (lf 12953460905) (lf 1558297154291458074) (lf 3506485)) (node (lf 120407194820755) (lf 9298010295745849426076) (lf 1585320401457250336) (lf 3178861)) (node (lf 123705863954589) (lf 127007486189767) (lf 15906676909) (lf 10469531676))))) (node (node (node (node (node (lf 286725) (lf 125354795368476) (lf 286725) (lf 286725)) (lf 123705863954577) (lf 118211393151111) (lf 9298226494919463764140)) (node (node (lf 92919001325701) (lf 123157382692916) (lf 92919001325701) (lf 92919001325701)) (lf 483375) (lf 53331750395977) (lf 3293443)) (node (node (lf 86321931657349) (lf 139652204838996) (lf 86321931657349) (lf 86321931657349)) (lf 169328817643556) (lf 1810525) (lf 3522875)) (node (lf 1286173) (lf 35738356211759) (lf 8302034753247350751392) (lf 3285391))) (node (node (node (lf 4630683653) (lf 126454441230366) (lf 4630683653) (lf 4630683653)) (lf 1351843) (lf 8560262142083443769540) (lf 1071986469257216176)) (node (node (lf 112710479126669) (lf 16643981366) (lf 112710479126669) (lf 112710479126669)) (lf 11879686309) (lf 123709085524113) (lf 3277077)) (node (node (lf 30238247673863) (lf 138553766936676) (lf 30238247673863) (lf 30238247673863)) (lf 136902151184537) (lf 121510733455517) (lf 3162439)) (node (lf 52231030431767) (lf 1581121) (lf 128108608413863) (lf 3473789))) (node (node (node (lf 4764917767) (lf 14228414548) (lf 4764917767) (lf 4764917767)) (lf 99517413499013) (lf 1794243) (lf 991319)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 122060287959238) (lf 3490077)) (node (lf 1261025489527685140) (lf 68723570860085) (lf 53332690001951) (lf 3260753)) (node (lf 8191210140627843104910) (lf 565315) (lf 15638257893) (lf 125353990062096))) (node (node (node (lf 13745036271621) (lf 105564391079976) (lf 13745036271621) (lf 13745036271621)) (lf 1035923583015338118) (lf 15906611405) (lf 208915598639164)) (node (node (lf 46732801122323) (lf 117661166649416) (lf 46732801122323) (lf 46732801122323)) (lf 97318524493969) (lf 123709622493337) (lf 3260715)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 140202699579599) (lf 3375457)) (node (lf 53328528777241) (lf 125908377247941) (lf 9150634525732254580904) (lf 125354526933016)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 8486466157489704943750) (lf 17114718439)) (node (node (lf 110511187435657) (lf 139650057355316) (lf 110511187435657) (lf 110511187435657)) (lf 1532077) (lf 123709085573321) (lf 3416479)) (node (node (lf 117108257235077) (lf 136353804124246) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136010772) (lf 53332555767885) (lf 3277119)) (node (lf 85837127663781805736280076) (lf 69823350956079) (lf 1013430876934635680) (lf 3375481))) (node (node (node (lf 11074084997) (lf 11274616867) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 8560262142083443769480) (lf 2072825)) (node (node (lf 9961593105864873598982) (lf 13087801408) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11611185293) (lf 1744981) (lf 3277079)) (node (node (lf 87421443301523) (lf 138553901154406) (lf 87421443301523) (lf 87421443301523)) (lf 1116998273120764056) (lf 123709890928797) (lf 3424585)) (node (lf 86441664369572614550765582) (lf 1441187619047702560) (lf 127558852591782) (lf 3383707))) (node (node (node (lf 11208302727) (lf 15301640227) (lf 11208302727) (lf 11208302727)) (lf 8412526040113556504708) (lf 5436448837) (lf 1040439)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 122060220711062) (lf 3309861)) (node (lf 84122774184073) (lf 68723839311925) (lf 105785658223678075989245982) (lf 3391829)) (node (lf 18144022470681) (lf 1613893) (lf 15638257865) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 117659019165736) (lf 40133852274697) (lf 40133852274697)) (lf 10920940888539839889416) (lf 6375989319) (lf 2089087)) (node (node (lf 29138736029701) (lf 13422649416) (lf 29138736029701) (lf 29138736029701)) (lf 11879702673) (lf 136904298930377) (lf 3211569)) (node (lf 10404369013426501148690) (lf 139101174472877) (lf 9371954918371161129118) (lf 3514795)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 1958123) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 10603642910) (lf 1335431) (lf 1335431)) (lf 106113677861009) (lf 12101424440460528091144) (lf 17114718383)) (node (node (lf 7379454317793297612932) (lf 13422362678) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1925307) (lf 14027448465) (lf 3547567)) (node (node (lf 6641530511650192507012) (lf 126458870415456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115288703145) (lf 53332555702301) (lf 3440961)) (node (lf 6936696433977169445004) (lf 106115691405471) (lf 1603340847951945796) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1335350) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 12175328519692063703106) (lf 2072805)) (node (node (lf 96217938911367) (lf 123158187999296) (lf 96217938911367) (lf 96217938911367)) (lf 8707709976289488437388) (lf 1531274456545656852) (lf 3424537)) (node (node (lf 118207768879239) (lf 16912449643) (lf 118207768879239) (lf 118207768879239)) (lf 1414164371881811994) (lf 121510330736797) (lf 3195211)) (node (lf 105014166282391) (lf 106115288670369) (lf 57731273498697) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 1925283) (lf 13355901063) (lf 13355901063)) (lf 30239321546759) (lf 7315497029) (lf 2039929)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 26941189333009) (lf 119311441764505) (lf 3408169)) (node (lf 119307817394325) (lf 68723570810909) (lf 123710025162959) (lf 3539285)) (node (lf 18144022437905) (lf 55530236715013) (lf 128108608430249) (lf 98966247473176))) (node (node (node (lf 92918464454791) (lf 136350717116456) (lf 92918464454791) (lf 92918464454791)) (lf 6789194545579406164104) (lf 16040730831) (lf 17114710206)) (node (node (lf 46732801187861) (lf 117661971955796) (lf 46732801187861) (lf 46732801187861)) (lf 106114751766673) (lf 1794139) (lf 3391797)) (node (lf 102814874558611) (lf 139100905906333) (lf 12986944728738600452128) (lf 3506533)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 13429720636300764741676) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 116558836432926) (lf 873787397950718084) (lf 873787397950718084)) (lf 7084274890716363292816) (lf 119311039013063) (lf 16040927409)) (node (node (lf 86321394720901) (lf 15301640246) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 15101206733) (lf 3326221)) (node (node (lf 30238247673875) (lf 139653010145376) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280873) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 8117414155484147122316) (lf 140200686117023) (lf 1062977070777794724) (lf 3219847))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 95119098552453) (lf 1925325) (lf 1876149)) (node (node (lf 44533509398537) (lf 15772155968) (lf 44533509398537) (lf 44533509398537)) (lf 7449485359) (lf 1540282755446259734) (lf 3277083)) (node (node (lf 963853893275631750) (lf 139654620758136) (lf 963853893275631750) (lf 963853893275631750)) (lf 104466222637210) (lf 1826911) (lf 3342667)) (node (lf 105014031999119) (lf 869299194305052832) (lf 66527500738633) (lf 109960827043856))) (node (node (node (lf 13745036271623) (lf 17046683683) (lf 13745036271623) (lf 13745036271623)) (lf 96218610196615) (lf 15906513101) (lf 2072701)) (node (node (lf 15944596496403) (lf 16912449603) (lf 15944596496403) (lf 15944596496403)) (lf 35737416572945) (lf 136903762043081) (lf 3522857)) (node (lf 6789122479188201341064) (lf 106115557187741) (lf 140202833862815) (lf 3211615)) (node (lf 53328528793617) (lf 97926681079912863791333380) (lf 16712016073) (lf 109961363914776))) (node (node (node (lf 110512261111943) (lf 12080144436) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034123400) (lf 1712209) (lf 3195139)) (node (node (lf 99516071190675) (lf 14227955796) (lf 99516071190675) (lf 99516071190675)) (lf 11879653521) (lf 14967087323) (lf 3522869)) (node (lf 981871590655615122) (lf 1564735) (lf 1585320401323032608) (lf 3309933)) (node (lf 88521357598865) (lf 127008023060679) (lf 16980484301) (lf 109961632350236))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 123708011454623) (lf 127008023044231) (lf 1957999)) (node (node (lf 110511187370117) (lf 126455917625396) (lf 110511187370117) (lf 110511187370117)) (lf 876591) (lf 53331750395921) (lf 3318163)) (node (node (lf 99516339658901) (lf 123159664394326) (lf 99516339658901) (lf 99516339658901)) (lf 169328817643540) (lf 53332555817045) (lf 3178813)) (node (lf 51129237069845) (lf 35738356211743) (lf 1013431976714764448) (lf 3342703))) (node (node (node (lf 78582687194285503361908741) (lf 10604077086) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1368227) (lf 7969930299079227113608) (lf 130857723101360)) (node (node (lf 95118293049477) (lf 16912449590) (lf 95118293049477) (lf 95118293049477)) (lf 12685025453) (lf 14027399313) (lf 3293461)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 136901614182553) (lf 139103053766813) (lf 3227975)) (node (lf 86441664234464075638292494) (lf 35738221944865) (lf 131407143297191) (lf 3506557))) (node (node (node (lf 4765048839) (lf 14362001443) (lf 4765048839) (lf 4765048839)) (lf 125906229502117) (lf 1925339) (lf 991287)) (node (node (lf 7674638247921714299016) (lf 14227767363) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 122060287959190) (lf 3522845)) (node (lf 1261021641035644936) (lf 68723570860061) (lf 69825498701903) (lf 3293521)) (node (lf 8191210140627843072142) (lf 581699) (lf 136904835916005) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 11274838056) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 14832738445) (lf 1711436585126035516)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 11879702697) (lf 136903762026697) (lf 3309867)) (node (lf 7969822190145161560200) (lf 106115557138589) (lf 122609976598687) (lf 3408225)) (node (lf 35736342732817) (lf 117111747289221) (lf 893035) (lf 126454038577176)))) (node (node (node (node (lf 1335429) (lf 10603487262) (lf 1335429) (lf 1335429)) (lf 106113677893777) (lf 1646665) (lf 16040911055)) (node (node (lf 110512261177481) (lf 12885426230) (lf 110512261177481) (lf 110512261177481)) (lf 1433763) (lf 14027448521) (lf 3449251)) (node (node (lf 99516339626117) (lf 138552827412566) (lf 99516339626117) (lf 99516339626117)) (lf 846777897163456660) (lf 68725987057749) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 69823350956063) (lf 1876069) (lf 3408249))) (node (node (node (lf 13221568645) (lf 11275624488) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 8560262142083443753096) (lf 2040037)) (node (node (lf 87420906365063) (lf 109964048269376) (lf 87420906365063) (lf 87420906365063)) (lf 15906218149) (lf 186923151433796) (lf 3293463)) (node (node (lf 118207768879251) (lf 139653412798566) (lf 118207768879251) (lf 118207768879251)) (lf 1116994424494424216) (lf 139103322218701) (lf 3457353)) (node (lf 88521357615255) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3539327))) (node (node (node (lf 13355786375) (lf 15302156388) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 6241787981) (lf 843863)) (node (node (lf 1543675923) (lf 15301640259) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 123709622509781) (lf 3326245)) (node (lf 101715631349911) (lf 68723839311917) (lf 123710025195735) (lf 3424597)) (node (lf 18144022470673) (lf 55530505183301) (lf 15638257833) (lf 86871619387416))) (node (node (node (lf 40134926016521) (lf 123156577386536) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 7449731087) (lf 1720444884026638398)) (node (node (lf 46730922074117) (lf 136352864600136) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766697) (lf 136904298930329) (lf 3309873)) (node (lf 87421711769747) (lf 139101174472861) (lf 1843297) (lf 3539297)) (node (lf 53328528744465) (lf 1630279) (lf 1941613) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 105563719991326) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 12101532526851584983048) (lf 140203773452495)) (node (node (lf 15944059559941) (lf 14227767350) (lf 15944059559941) (lf 15944059559941)) (lf 1053944579064430754) (lf 123709085556937) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 15772418144) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106115288703129) (lf 68725987057693) (lf 3506497)) (node (lf 8117288054694580748428) (lf 140200686117051) (lf 1603340847951945764) (lf 3506553))) (node (node (node (lf 13221798021) (lf 12885426211) (lf 13221798021) (lf 13221798021)) (lf 88253503491431971867082756) (lf 1695949) (lf 2072789)) (node (node (lf 927837191354310790) (lf 125357211287616) (lf 927837191354310790) (lf 927837191354310790)) (lf 1433647) (lf 1531274456545656852) (lf 3473689)) (node (node (lf 118208171532435) (lf 16913358972) (lf 118208171532435) (lf 118208171532435)) (lf 12819341499) (lf 139103053652125) (lf 3244363)) (node (lf 105014032031895) (lf 7121298999747529801888) (lf 57731273498665) (lf 9664118800))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (lf 56628540153895) (lf 7315628109) (lf 25233924200)) (node (node (lf 10403111059) (lf 1925187) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 123709622509769) (lf 3424553)) (node (lf 101715094446217) (lf 68723570745373) (lf 140202833862871) (lf 3359063)) (node (lf 35736342749209) (lf 55531042086981) (lf 16712016101) (lf 10200989720))) (node (node (node (lf 110510650499207) (lf 138549740404776) (lf 110510650499207) (lf 110510650499207)) (lf 8560118009301034123428) (lf 14027448463) (lf 17114579134)) (node (node (lf 46732801122309) (lf 123159530176596) (lf 46732801122309) (lf 46732801122309)) (lf 12953460909) (lf 6376104027) (lf 3424565)) (node (lf 120407060603027) (lf 9298023808194401697964) (lf 1585320401457348640) (lf 3539301)) (node (lf 88521357631633) (lf 98531217821735768159698950) (lf 16980484325) (lf 10469425180)))) (node (node (node (node (lf 872488965) (lf 117658348077086) (lf 872488965) (lf 872488965)) (lf 8264866511433774596240) (lf 128106595147913) (lf 16040730801)) (node (node (lf 95117487743109) (lf 15435874358) (lf 95117487743109) (lf 95117487743109)) (lf 3288702989) (lf 123709085556881) (lf 3244303)) (node (node (lf 17044108140551) (lf 126459138850916) (lf 17044108140551) (lf 17044108140551)) (lf 136901614280857) (lf 123709890978005) (lf 3227973)) (node (lf 8117414157133615890572) (lf 140200551866527) (lf 1892455) (lf 3391869))) (node (node (node (lf 1543626759) (lf 13422362659) (lf 1543626759) (lf 1543626759)) (lf 125905692598437) (lf 1695939) (lf 1745077)) (node (node (lf 82208726765350394861289480) (lf 136352327729216) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 4228243495) (lf 122610110881991) (lf 3293467)) (node (node (lf 1253401) (lf 139654889193596) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 69825498701915) (lf 3178833)) (node (lf 7010483411371519295630) (lf 869299194036617376) (lf 66527500738601) (lf 116557896908816))) (node (node (node (lf 22541666164743) (lf 17046986878) (lf 22541666164743) (lf 22541666164743)) (lf 127005338443943) (lf 14832738501) (lf 68726792364093)) (node (node (lf 29138736029715) (lf 17046683715) (lf 29138736029715) (lf 29138736029715)) (lf 11215841098488869093392) (lf 119311441666201) (lf 3162411)) (node (lf 7969714099905612644488) (lf 139101174472891) (lf 140202699612375) (lf 3293535)) (node (lf 53330676293663) (lf 97926681115943859833552900) (lf 16712016041) (lf 116558433779736))) (node (node (node (lf 84122371432581) (lf 109963242962996) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034107016) (lf 53331750412361) (lf 3227907)) (node (node (lf 117108257235091) (lf 15772319828) (lf 117108257235091) (lf 117108257235091)) (lf 12953460881) (lf 14832853147) (lf 3359031)) (node (lf 981886983952629915) (lf 35738356244535) (lf 123710025212113) (lf 3342701)) (node (lf 106113677910169) (lf 118210990497927) (lf 16980484269) (lf 116558702215196))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7460e883870759 0x250635a87930ed1 0xdc418749438aee 0xa5a4a2c10f048a) (w 0x1dc24a3c3970736 0x151425e47718f42 0x25260788306897b 0x1bfa4a5c5650989)) (q (w 0x253e358894d8f5a 0x1d9c4a8c7a10f3d 0x17c033800892a7 0x255e093814492ab) (w 0x65c0cf83390305 0x1f2416e887492b3 0x131a4adc07300f2 0x1eb43d5495d8266))) (q (q (w 0x2586074830692bf 0x219225ec1230979 0x24ea432c8bf064e 0x259631989638c72) (w 0xe661ca8399052d 0x24644148207117d 0x1bdc3c986c292cf 0x25a63d087128d87)) (q (w 0x1cd24b5c32510c9 0xc8443a496d8f3a 0x160a432c86512d6 0x1eb43b2496b8946) (w 0x21d24b7c57b0f56 0x1bda4b8c31b063e 0x15a426349738f26 0x25de1ff805892eb)))) (q (q (q (w 0x19d24bcc39d0ced 0x178c32d497b8c1a 0x25fe3d0874c92fb 0x1db43b549818ece) (w 0x1bd24c1c7170ed7 0xea61d4898592d2 0x13224c3c6f50611 0xc8c3f5498987fa)) (q (w 0x1f4e43287d30fb2 0x131a432c7930e9d 0xc9c444498b8ab2 0x132a430c97110c2) (w 0x1624b8c56907fe 0x1eb4388498d84c2 0x26464a68710931f 0x264e38a89730619))) (q (q (w 0xa5a4cac5dd0cb5 0x251c482499785de 0x12e24ccc84511fe 0xbec1e0499b87c2) (w 0x267e0fa81c0933b 0x1b12343c6870d5d 0x18dc48046af8d26 0x188a4d0c62d0d8b)) (q (w 0x1d8439d49a385f6 0x269614484350dce 0x21fe477863310fd 0x724d3c2fb0771) (w 0xe741df49a987fe 0x1a2c37449ab83fe 0xdf41d746e98512 0x25762b4895c935b))))) (q (q (q (q (w 0x10b2355c78b0d55 0x1bd24d7c42b08b2 0x236c00e49b18f42 0x17f433548db90b2) (w 0x1db437d49b38a6e 0xc244dbc753136b 0x13c448649b98966 0x138447249bb89be)) (q (w 0x1d424ddc9bb11de 0x15f24dec7730f12 0x40c25c49bf9302 0x1eaa4e0c3e10a6a) (w 0x26141d847ab931e 0x26fe4df84b6931f 0x26a24e1c76d0ea5 0xbec13f49a98796))) (q (q (w 0x1e463c98790938b 0x156426549c78e2a 0x1de63d687789393 0xa224e5c52f0b05) (w 0x15742c546e78dce 0x98413e42018402 0x117c22449cd8baa 0x162c2c6847909fa)) (q (w 0x27460bb8502939f 0x178413f82af0c45 0x178417d827c93a7 0x82c1b783c093ab) (w 0x25ce4b987a293af 0xd544ecc665060e 0x19924edc0e90a2e 0x145c332497392e6)))) (q (q (q (w 0x277e29a899a93bb 0x57a4f0c985060d 0x264418949e3811a 0x25a43cf4991875a) (w 0x1b524f2c3ad12d3 0x4140b349e78f42 0x1b5c3c9871493d3 0xf8424c842e93d7)) (q (w 0x145c4b9830493db 0x77c3e749ef86aa 0x1cb63c9872c93e3 0x27d620c89f38ed2) (w 0x1bc3d849f78af6 0x27ee3c5867e93f3 0x1b5a4fec0090dc6 0x27ec39b46d78f26))) (q (q (w 0x1f5a4fdc4350012 0x1e7c33249ff8c9a 0x254c332479f8d1a 0x1d343d0872a92a7) (w 0x280e4c084ae9403 0x28160b985270a05 0xd8e1b18375052d 0x1a221bac2310b31)) (q (w 0x1d3425746898d16 0x281e395868b8d1a 0x9aa504c22704c5 0x27fc3f74a0b8462) (w 0x144407a84b0941b 0x28462f78620941f 0x12ba509c47d0c51 0x19943d1868f0e9e)))))) (q (q (q (q (q (w 0x8c42e08598942b 0x198423e8a10942f 0x1a3c3b387a30afa 0x12bc3a6874f0d1a) (w 0x1f3c1e887d303be 0x12fc2b487dd0cb6 0x1f5c32987e107fa 0x18c43ef850f04ce)) (q (w 0x2834339862f0fca 0x1d3e32a85a50b4e 0x28462bb89830759 0x19d4164874f04c5) (w 0x28342d38057044e 0x220a3a7c62d0fda 0x1bfc1894a0d8ca6 0x4842bb87650d2e))) (q (q (w 0x28342b4881303b2 0x143c127863310f6 0x22ba409c37d0a7a 0x15da506c8b707a2) (w 0x76425b8a199302 0x227444a881507a2 0xd3440b4a1b8a1e 0x1bec18989490242)) (q (w 0x1d4c34b86930dfe 0xc8c50d84b10e96 0xff425f85690cb6 0x14f428785a5049e) (w 0x89c164826306fa 0x286e40980f100ae 0x484459839d103d 0x25241898653069a)))) (q (q (q (w 0x1d2c34b86ff06fa 0x1a4e3a986930df6 0xe7444781f10aed 0x1a4c44c84bd102a) (w 0x1a5c34687570ece 0x12c4287874b0e9a 0x3c429e850f07de 0x12f43178a1a897b)) (q (w 0xef225ec24f1026 0x12f433a4693867e 0x199225ec74f0b4e 0x26141d6469793ca) (w 0x11223a5c3070dff 0x18a431184710c02 0x12f433947578796 0x180431044bd8b4e))) (q (q (w 0x26164a985769027 0xaa631482a90c41 0x19ca4f2c63111e9 0x264225fc65b097e) (w 0x22044588121069a 0xc741918631112e 0x19d41be82c904c6 0x89c0ec89e5097e)) (q (w 0x188a440c057049e 0xe8c146862f0c0a 0x2646164832304e6 0xaa631082a90c09) (w 0x264432d862f083a 0x15ac204843b088e 0x98c1e5867308f2 0x111e02b82270592))))) (q (q (q (q (w 0x18c447f8757052d 0xa5c40984488ad7 0x196c318841d11fe 0x158c204856b04e6) (w 0x111c1cf867308f2 0x15bc1e582c904c6 0x12ec32e8057044e 0xb0c1398262888f)) (q (w 0x169422386748ad7 0x2072223c4bd0b4e 0x19cc47a85691102 0x169425e84470c62) (w 0x198a223c74f0b4e 0xb0c13144bd92d2 0x1cc63b687309027 0x193444b46db8db6))) (q (q (w 0x1aee34a86ba9103 0x24124c8c7a90296 0x111c31889e59102 0xefc1b583989437) (w 0x52250ec1f90782 0x18c44404a1f8232 0x28861e884ae9103 0x288e319864d10f5)) (q (w 0x22323fac0eb0fe9 0x1e8a511c6331446 0x25cc4a44a2590ca 0x28a64618a27869a) (w 0x1e9c515c9c30961 0x143c1a68665145b 0x3c45164a2f81e2 0x1a0433f80089463)))) (q (q (q (w 0x19344d1888e9467 0x28bc51886610bde 0x268e28785a70b4a 0xabc1e080c104fd) (w 0x117430284ab0566 0x18a4311841d08e2 0xbec49c865d0ade 0x268c2d383230cb6)) (q (w 0x28a431785a51446 0x3062878a231346 0x8c420ec62f124d 0x288e1a689d89347) (w 0xc24514ca2b0df5 0x268e07889a31457 0x280625b8a010829 0x30428789a310f1))) (q (q (w 0x268e50d874f088e 0x15c11388130c45 0x8c431789089027 0x19842f788129463) (w 0xc2437b868f0f46 0x169c2d283fd1462 0x1d32347c50f0c96 0x170425b826d13ce)) (q (w 0x72c4c846f787a2 0xca42f783bd0cc2 0x204e16482c30c46 0x83c1de82c904c5) (w 0x1ef445787fd05fe 0x2646113806b00e2 0x1bde45b86f7115d 0x279e113881304c5))))))) (q (q (q (q (q (q (w 0x28c616482c30771 0x264437b89e704c6 0x15c12782270c5e 0xcfc18085a70b4a) (w 0x143c4ec8355069a 0x30407889a30d1e 0x1bde50d874f088e 0x204a4a1c9430295)) (q (w 0x98c518850f00e2 0x8c431788e9116e 0xcfc1a6868f0dee 0x169402b822713b2) (w 0x111c060850f0b4e 0x286c3a780f10602 0x1934431468f9346 0x286c06089a30d1e))) (q (q (w 0x1812347c74f088e 0x1bde311862908ba 0x170420b48138586 0x98c14588129323) (w 0x248611389211027 0x197411388731025 0x170450384169027 0x24841e8881300e2)) (q (w 0x70a409c50f0cba 0x18bc409487382e2 0x169c2d2805707de 0x1d3c2238a1b0182) (w 0xff432588828183 0x1954319887f111a 0x21fe19f86649027 0x111c34780c11025)))) (q (q (q (w 0x111e03889908183 0x1a3e44e83d11129 0x1b72409c4550cc1 0x1a5438146dd8d2a) (w 0x248612f82968e07 0xc224c8c1710335 0x1a5437e49a381e2 0xa2237ec9a30d2b)) (q (w 0x27cc2be49e793fa 0x27f6078898693e7 0x1982371c6e30511 0x72c0a54a1b945a) (w 0x1cde39b8434945b 0xa5a1adc35b052d 0x26fa1b0c37106c2 0x249444583d101e2))) (q (q (w 0x28c631688f09117 0x23040f88a131115 0x18cc19182730c5a 0x12fc33a82c904c6) (w 0x24fa445c057044e 0x28c44458a138c5a 0x158c0b985029117 0xa343ab83a3146b)) (q (w 0x98c19182730dee 0x18b416489371016 0x89c50984bf0cea 0x14142d385a500ae) (w 0x16c0a547578a22 0x16943ab888a9017 0x1aca3abc3fd0b4e 0x28de37a888b8f42))))) (q (q (q (q (w 0x1caa3abc62f0ead 0x116c3104a398ee2 0x28f63b886d49477 0x1cba51fc02d0129) (w 0x3c43fa472f8f12 0x290605182b48feb 0xeba521c09d033d 0x25042be4a458e2a)) (q (w 0x522524c14b148f 0x25fc3594a4b929e 0x293e32688a6949b 0x8c40a5888b130d) (w 0x1d5e52787569117 0x1d5a4c3c16f0385 0x1d3e3a780c10c5a 0x1d36346874d0961))) (q (q (w 0x243c3abc653114d 0x1b623a7c74f14a3 0x294e35b86d98f12 0x29562588a4d0289) (w 0x244252bca4d0961 0x3043a74a598c9a 0x296e3cf87128e9f 0x2452ec1250291)) (q (w 0x19fe340867f12aa 0x1c54340c7930d69 0x15ae113856a8d6b 0x27f23a7c62d0e9d) (w 0x193444c47938d1a 0x48c40a49558c96 0x297e325889893fb 0x2986436865310c5)))) (q (q (q (w 0x1a5a531c0710291 0x3044814a658712 0x52a060c62d0e9e 0x1704136474f81da) (w 0x1bd41834a678462 0x194c488468d8d1a 0x26d64da83068deb 0xbe40644a698d72)) (q (w 0x29b60388a6694d7 0x1c422386db14cd 0x29be1cf867a8db7 0xc1a060c6310181) (w 0x260c2be4a718df6 0x29d63168a5094e7 0x29de131828b0ded 0x138432d83270ad6))) (q (q (w 0x169402b822714ea 0x18bc49b80c10b4e 0x3d44ec49378c5a 0x1bfc1824a7986aa) (w 0x296652c889894f7 0x1d724dac9b50ea5 0x1d762a6843512da 0xec219cc33906ed)) (q (w 0xd941ad437785ba 0x10dc23882a886b7 0x138427884090886 0x98c193865b0c5e) (w 0x169402b83cb044e 0x24dc32e80c10b4e 0x197431786f68183 0x30414582930586)))))) (q (q (q (q (q (w 0x30649b85a50b4e 0x15ac316862f14ed 0x24e4277865b064e 0x102249bc227123a) (w 0x12fc278867308f2 0x98a4b6c3cb0cb6 0x19d4164896d064e 0x24de02b8227126e)) (q (w 0x89c13182c90ce9 0xa5437b426380ae 0xe8c316862f051a 0xc8c33986750aba) (w 0x16942b5826304be 0x241a14ac0570b4e 0x25b644d856b8ca6 0x51214ac0c1052a))) (q (q (w 0x75c0788313129e 0x221445a88f70242 0x15a42ab88211136 0xdf4318824f0ce6) (w 0x155c339494f8cea 0xa544a787e314ef 0x169c13186330646 0x194c44d42638182)) (q (w 0x1024276896c852b 0x196c25f867308f2 0x169402b83cb04c6 0x1bd2131c0c10b4e) (w 0x1d4c25944bf87fa 0xd344a486fb0eda 0x1b6c43c83231186 0x249c48283d101e2)))) (q (q (q (w 0x18b43178631127e 0x12fc47983ef0cb6 0x12fc26c86f4897f 0x12fc319888c897f) (w 0x93c3f7891d1152 0x169c060893704c6 0x11c42c242638b4a 0xd440f183b0897f)) (q (w 0x169e28d8a788b4b 0x1176314845d0c45 0xefc1dd82e906b5 0x1d4e28d84b08db7) (w 0xeec1e082f5128d 0x253e17583be926f 0x50a4b6c0b10195 0x28c0cf4143949a))) (q (q (w 0x29f62aa84c494f3 0xc3a53fc54f0989 0x1ef2540c3c1054a 0xa5a541c07100d6) (w 0x19da542c35d06d6 0xbdc1e0455d8aba 0x1d043ce871c950f 0x2a26251842e8e3b)) (q (w 0xc2a545c5cb0cb5 0x2a3e07a8a8d86aa 0x1632543c365150d 0x199a548c52f092e) (w 0x175c44e4667944a 0xf0417b8398944b 0x15642c54a938776 0x12442aa858a952b))))) (q (q (q (q (w 0x2a66298858c952f 0x2a6e2a785230b0d 0x2a3a043c08713d1 0x26dc25a4a8f8df2) (w 0x2a7e3c48772953b 0x2a860b2802b02c1 0xefa551c4ef1515 0xbd41cc42c38586)) (q (w 0x285a552c3bb0782 0x1dce54787890ee6 0xcf2547c23107a2 0x133c2634aa782e2) (w 0xac016830e9553 0x170c2dc88ea9557 0x41c3a98808955b 0x13c2d64aaf81b6))) (q (q (w 0x253e4a3894e9563 0x18a2559c60d0ce5 0x222ecc5d90946 0x153c26546898d12) (w 0xefc1678626956b 0x1bc20d4ab785d6 0x2aee05780ca9573 0x1c6255ec557098d)) (q (w 0x12a406647198e36 0x50e0a184b6957f 0x2b061b6835f052d 0xdea3a9c0f50ea5) (w 0x1b2a1bdc28b0522 0x271c1d746cb8e36 0xa5c1cf86769587 0xc4156824a958b)))) (q (q (q (w 0x17b430c4031844a 0x10361e5840c855b 0x1022205c3cb0815 0xf241f644098796) (w 0xfa61e483e887db 0x9921f5c3c907d5 0x17ac3024265844e 0x92e112824a8c0b)) (q (w 0x17d2126c2250499 0x88c12d45f58bce 0xf7e1e283de84b7 0xfd21eec3c507b9) (w 0xf1c1fb43f5878e 0x8de110823687ef 0xf6a305c5e90c15 0x17a430443db878a))) (q (q (w 0x8e611082388c13 0x273230cc13912e1 0xbcc4e9497180fa 0x273e1e489ce939b) (w 0x224e9c2031549 0x19f400446858d0a 0x2634180088cfb 0xa22013c691004d)) (q (w 0x1b8414446838dbe 0xa2637282888d23 0x10d219ac7050669 0x1cd421a46df8e66) (w 0x1b9639c84348dc3 0x10d2382c73b0869 0x1d6427d44358e7a 0x1b263d686c889f7)))))))) (q (q (q (q (q (q (q (w 0x9a27dc7a109f5 0x1db435c40278f12 0x1b1e38d86c68d73 0xcd2350c71b0d41) (w 0x1e6c35443358e36 0x1c6e3cd87248d53 0x1a0a392c79b0f01 0x1e6c36f46838f36)) (q (w 0x1a663ce86988dbf 0x1c22351c79d0d45 0x1e7433e47098f3a 0x1a463ce86908cfb) (w 0x1b4a370c79d0dc1 0x1e2c38f46d38f16 0x1c9e3c587268e3f 0x22399c7850e89))) (q (q (w 0x1e1414440098f0a 0x1b963c286e48513 0x1afa353c7610d4d 0x1d8439046bf8ec2) (w 0x1cd63b087468e43 0x1a1239cc7610ebd 0x1d8438246858ec2 0x1b3e38786ce8e0b)) (q (w 0x1a72360c70f0d81 0x1c3c378469d8e1e 0x10fe21f801c8de3 0x721e4c3c90039) (w 0xf2c00e43c38786 0x10e621c801c8797 0x72222c4450039 0x232400e470f91a2)))) (q (q (q (w 0x1cf6456801c8e77 0x723a2c8e10039 0x235400e47479126 0x6e00d8448803b) (w 0x11223acc83d0891 0x5c22440118022 0x112642a8758802f 0x1c3a1e1c83b0785)) (q (w 0x211439d470f909e 0x1cf641c873c8e77 0x1d1a3a2c85f0e89 0x214c00e4747906a) (w 0x1d661188308803b 0x23a23afc2310609 0x1d7a3b0c5c30b7e 0x6c46d476d9362))) (q (q (w 0x1e064998011002e 0x18823c2c7710b2d 0x9322fcc5f9093a 0x17544b8827b054a) (w 0x271c1d642a584c2 0x19dc16783a28f13 0xf44479478b8ce6 0xe1c454479b924e)) (q (w 0x16f444a479d871e 0x12442c147a1913a 0x25e241cc55b0f5b 0xe6c1df483d8ad2) (w 0x213e4c78304908b 0x215616282cd0185 0x24f2449c031033d 0x3ac25b48ad8c9a))))) (q (q (q (q (w 0x234652684b69193 0x144407588d58296 0x25c64f9841a91c3 0x279a4c7ca570295) (w 0xa5a12cc25304b2 0x28ca17ac2f505d2 0x15042bb49f3823a 0x88c110826a954b)) (q (w 0x28162b08a04958f 0x2b260b7813701b1 0x2435641018202 0x3ac25846ad8256) (w 0x4943444acb8a22 0x52c0a480ef01c2 0x4740708144959b 0x19c02f8688959f))) (q (q (w 0x1e52566cacf159a 0x215c56386570db2 0x2b4e12886e295a3 0x15da56ac507095d) (w 0x205256bc5070a7e 0x2a9256cc8a9073a 0x46c0a245078a0e 0x1d343b34adb81c2)) (q (w 0x157c3c04add8aee 0x2b860908a5495bf 0x2aa004c0090d49 0x3740c446a588c6) (w 0x47406e81448313 0x2b961fc894a95c7 0x4400b801b0e79 0x2b9e08c84c68e7b)))) (q (q (q (w 0x2ba603883d10835 0x24e400880170e89 0x27404180cc95d7 0x1de03b8aba8107) (w 0x30a55dc39d0779 0x1fda576c0af0146 0x2b641de4aef83ca 0x3bc1ec802695e3)) (q (w 0x5221ecc23300ce 0x1eda579c05f023e 0x165c4264af58406 0x4944f94af78442) (w 0x1ff41fe880693e7 0x2bee287857c95f3 0x2bf6231803307d5 0x236a1a3c3470cc9))) (q (q (w 0x236a03bc08300ee 0x12ba57fc1370272 0x47c4fd4b01878a 0x2c16198830e9607) (w 0x17c0a4804304d9 0x2aea583c6dd0d76 0x191c44a4b0983f2 0xb8434186ea9617)) (q (w 0x2c3e32388a6961b 0x1b7c39f4b118c72 0xff42624b138916 0xf6c3448722962b) (w 0x131a391c3c5004a 0x940a54b1789a2 0xf1c1e28446804b 0xb7424488ae9633)))))) (q (q (q (q (q (w 0x2c0e581875c9637 0x1bc617086f10869 0x223c578c36715e1 0x7640f881cb15de) (w 0xaec15c8312963b 0x19043238b1c963f 0x9b2590c2d1163b 0x179c3304b238466)) (q (w 0x88c110826c964b 0x17c4510848a964f 0xb8437787350cc2 0xa743344b2988d2) (w 0x122a596c5f31657 0x12bc38583d10e66 0x25443328acb06b2 0x1e5c3b5857d08d2))) (q (q (w 0x1c2e32b878f12fe 0x1c2a1ebc3d70d15 0x2cb44bf8b29050a 0x1e5c3b5857d12a2) (w 0x1c2e32b878f07ae 0x122a399c3d10d15 0x12bc37383d10e6a 0x11a459286650686)) (q (w 0x2cbe1a186649653 0x1892594cb290af9 0x1684428860d0b9a 0x1c6c39283f50c16) (w 0x1c4245883f0e7e 0x217457b8b270bde 0xb4c5948223000e 0x1e6436e82d10e16)))) (q (q (q (w 0x1e343bc877112fe 0x11a423e8951165a 0xf5c3cb876b0afa 0x1ab2003c6570f1e) (w 0x12bc2c98b070c8e 0x38458186610a0e 0x52c0a48b2707b2 0xf5c003806b0176)) (q (w 0x1b7435d87951602 0x2544592897f0f32 0x1dac2be84690f1e 0x4aa003c6570f2e) (w 0x150405dc0010c8e 0x52437080cf01f2 0x122c0388b190296 0x1aa439a86610be2))) (q (q (w 0x1bac37783470d46 0x1aec1708b0d0dda 0x2cb459287310f32 0x15f4234878f12a2) (w 0x4ae32b87970ed6 0xf6644a8b17112d 0x164c3568045088e 0x9b406781190466)) (q (w 0x1b7435d814b0292 0x1163cb87310f32 0x19f404c818906b1 0x122c3a086990e12) (w 0x626038806700be 0x19840c486470089 0xc043ae866509f2 0x254459287990d8e))))) (q (q (q (q (w 0x11a429e86570f1e 0x6261018aba808b 0x1eec46f881906b6 0x11441d88d71156) (w 0x47c1198a32808b 0x1c40a4826d0236 0x1b7c39b873f0916 0x182e306862687eb)) (q (w 0x16842ca88d30bde 0x1dc41e383c511be 0x16863c687790f1e 0x1aec022854107e9) (w 0x254459287990dba 0x11f42d084690f1e 0x195c3cb876b0afa 0xfd62f88660808b))) (q (q (w 0xa1415e82b90089 0xb44180812b056e 0x254459083f5165a 0x1bba022c6570f1e) (w 0xb8403883db0e42 0x8841418b270b32 0x1e6436e8045000a 0x1dc44a883f5165a)) (q (w 0x3e2022c6570f1e 0x150433283510176 0x52c0a489a5019e 0x1cd424580711632) (w 0x1aec37386a70d0e 0x11a459287310f32 0x1e5c3b5857d07ea 0x195c3c78951165e)))) (q (q (q (w 0xf6c38e848a8177 0x884593859900e2 0x11416980bb000a 0x2cb43cc86dd0602) (w 0x2c842be83f508d2 0x1dc44a887970ed6 0x3e2002c6570f1e 0x2c2448240098012)) (q (w 0x23ca022c81d0ffe 0x2c2440d40bb962e 0x11405d8b170ffa 0x22c458b8b1a808b) (w 0xcfc02240bb85ba 0x1e3c4a883470cca 0x11608c853d0cae 0x39c519812507b1))) (q (q (w 0x1534219866506b2 0x1a0c37187390e0e 0x2c9418080450dce 0x14f432b878f12a2) (w 0x1662022c0cf0232 0x22445938b030466 0x1504090811f0e46 0x46406780bb008a)) (q (w 0xb540a58149164e 0x1403582dd0912 0x11a4320800707ea 0xc0429e8b210afa) (w 0x1e6436e86bb05a2 0x2c943cb876b0ee2 0x1e3c4a88b11165a 0x15a446140058cae))))))) (q (q (q (q (q (q (w 0x2c742bb4007902e 0x195c3cb876b000a 0x3bc0a5400585a2 0x19c012404580ce) (w 0x2ee35d8798804b 0x229a095c60d0c51 0x2ec32b42838c72 0xade30686788177)) (q (w 0x16a215ec63f1205 0x18342e682e187fa 0xf662b4881486b3 0x198a1edc0710831) (w 0x22a214ec5f3053a 0x33c00443d987b2 0x10ce01b83c88013 0x52a2d0c63f1039))) (q (q (w 0x18fc44b468780e2 0xd0c1c083ac8d33 0x191c28786988d47 0x1600286a99622) (w 0x249a377c4890835 0x191c44e47078c82 0x1c2e02f8a5c8e13 0x12c2002c0050e11)) (q (w 0xa84595471b81c2 0x8cc03382708e3b 0x1c8626889888467 0x5240a580430011) (w 0x2412004cac704de 0x18e415e47238c7e 0x1c9635c8144857b 0x9c239fc0bb0289)))) (q (q (q (w 0x1e360a5877994a6 0x1cea3cac7310f2d 0x166241dc101015e 0x32a52ec6d50ee2) (w 0x129c17f80831076 0x18fc3df87ff11c6 0x20e02d80710b42 0x2c122d0c647112d)) (q (w 0x894219483b9126 0x224e4e386568867 0x8cc00449c78762 0x195c3cc86bb0dba) (w 0x22f439e4abb918e 0x1c8c15b88fa8e7b 0x1d04348838d0c86 0xfd429e84690916))) (q (q (w 0xebc2be857706fa 0x25443b5807100d6 0x1e3c3cb8abb0e32 0xd441a783430f32) (w 0x23f445889c70cae 0xc0431f82bd1086 0x2b4a391c6a9000a 0x1ac332826f06ae)) (q (w 0x2b8c51987430916 0x1e6436e86bb0e16 0x1dac2be857708d2 0x1e3c4a883470f2e) (w 0xfbc26643478cae 0x20c2a086e086af 0x1efc245820f0e82 0xc043ff800900d6))))) (q (q (q (q (w 0xd1c23488fd118e 0x1aec47e88c71086 0x15dc2be87990dba 0x2632b87970ed6) (w 0x1c42798ae70291 0x14f444b8009081e 0x1dac119857707ea 0x1e5c35d86dd12a2)) (q (w 0xaf432b87990f1e 0x15bc09f87230c7e 0x1d0a004c6a9000a 0x12c424580e11466) (w 0x20e580805f00d6 0x198215ec44d0d15 0x20c13884af0b26 0x2fa1a3c469008a))) (q (q (w 0x94404d848b015a 0x1a6c34f87430242 0x10c0758a330506 0x9bc0a5871b045a) (w 0x2c04022814904e2 0xaf423483470106 0x1dac022857d0aee 0x1b74350897f12a2)) (q (w 0x1e643c787970d76 0x1aa4002865715a2 0x1a2c3c740058012 0x2400283d10cae) (w 0xbfc3db40058d52 0x191c5778af10013 0x26e0f781d90396 0xeba056c2ff0f95)))) (q (q (q (w 0x1a743a440bf8716 0x26622980990916 0x2242116c647111d 0x193444842bd8c8e) (w 0x1a7630986728d37 0x1a7e00281f10459 0x1634f809b0009 0x12540e081930191)) (q (w 0x4e405780170ace 0x2cc24a80c88137 0x1632080048327 0x198234fc01b0795) (w 0x2b6c4fd46a188a2 0x1aa6022850715e6 0x1c8e382877d0be9 0x1cda3a1c7870c11))) (q (q (w 0x1c22393c3f70e4e 0x2b6c4f34005800a 0x1aec351804515e6 0x1c2616c82d30e32) (w 0x2cbc35084691349 0x1ea42be85770a0e 0xb6416987090ede 0x18342d447098a1e)) (q (w 0xff42d887070e93 0x16fc3b085b9123e 0x25040a44005800a 0x1df61fe87488e0f) (w 0x16aa3c3c6431215 0xb6437348bd8c1a 0x191c44c48fd85a6 0x19da002c00513cf)))))) (q (q (q (q (q (w 0x192430449fb928e 0x7dc03b46098cde 0x240438488290202 0x24c442b84a70c7e) (w 0xb743e482d111b2 0x9406780f880ef 0x2ba44b881490296 0x61403b88ef00e2)) (q (w 0x1cb43b786bb0602 0x2cbc47e86a70ed2 0x24c42be876712a2 0xd44332402590ae) (w 0x1d9c4a880251012 0x25a435140258afa 0x33e4d2875d165e 0xccc2a6873911f9))) (q (q (w 0x1b1c1d6818d0346 0x114c33487a90e32 0xd4423484310be2 0xd3c1c580ce81f3) (w 0x1a0438a83b1075e 0x1a420c6c75d0d52 0x21943a087a3165e 0x19c03580830916)) (q (w 0x68e38683928107 0xec21c9c3fd0999 0x5a427d45f194b6 0xebc4f5826e82d3) (w 0x1a9e00288a489f7 0x1aa6287863f1201 0xcd2384c35112a5 0x199434887a906fe)))) (q (q (q (w 0x33c24584f90e82 0x1c242be846901f2 0x23bc03b880906a2 0x243446c893110ae) (w 0x3e616c82d305ba 0xc443718b231465 0x1c2c0a4837f023a 0x1c6435d86dd075a)) (q (w 0x332188c6650f52 0x14d404d8031147e 0x7dc089883b160a 0x384359867e8063) (w 0xf4446a868b01de 0x2024018809b9202 0xcfc1a183510dc6 0x13d42a088290622))) (q (q (w 0x11f42348485019e 0x3e42078071004a 0xb7416982d90f92 0x24cc498885705a2) (w 0x1aa409f826711b2 0x248c48688bf0d4e 0x2b3c3424031800a 0xd3c31f86e71202)) (q (w 0x1c2c1198b2f070a 0x1b744a883af0762 0x1dbc3b387190d76 0x33e46c893110ae) (w 0x2b341c387630a99 0xf5c38986b3075e 0x3e62be8469031a 0x28cc11487790e15))))) (q (q (q (q (w 0x36c07080ef061e 0x20e3718083131e 0x254434086d7068d 0xebc389871512fe) (w 0x3e42188083070a 0xd0c1a7863f1202 0x15f423485f1067e 0x23644988857019e)) (q (w 0xe1427d40838d52 0x18fc04d40f984a2 0xd0c1a780f90dc6 0xc404180710be2) (w 0x236449888570d52 0x1a9c19888bf1246 0xc6002813f04ce 0x1c14090811d02d1))) (q (q (w 0x23bc038847f0292 0xfd435f880900ee 0x215c01288fd0e12 0x1dbc35d88d91262) (w 0x15dc3b38951165e 0x1aa42bb80cf0d52 0x22fc48689230062 0x1a9c32686a7000a)) (q (w 0x22943be88ac804b 0x16dc2e0892b11de 0x248c48680250b62 0xf842134025800a) (w 0x157c02587810932 0xffc57284c50992 0x1de38c83ac8063 0x1822041c9f50af9)))) (q (q (q (w 0x1b844d287830706 0x1a0438a83ac8137 0x140128964819f 0x3e635a814a804b) (w 0x44e1d787ab0cdd 0x47629b85270f01 0x15f424484850de1 0x25343b4871d163e)) (q (w 0x1acc358868112a2 0x4842a085490292 0x636328892a82d3 0xe7433c82338c1a) (w 0x236449881691052 0x14f44778071074a 0x229431f89010a1e 0x182c4954169927a))) (q (q (w 0x198412b847d0bde 0x1b643b4826f0afa 0x1acc35b868112a2 0xf3c39343118292) (w 0x106c20c825704aa 0x1adc36c872f04de 0x4842a085490292 0xc4219ac0710b82)) (q (w 0x20a409083350ae2 0x5a41198679073a 0x248c2e088d91262 0xbdc45288ef00e2) (w 0x24cc49e853d13f6 0x258c002802510b2 0x1cbc20d4169800a 0x251c33a43118d6e))))))))) (q (q (q (q (q (q (q (q (w 0xcd21a3c2f7066b 0x157c2b287810c02 0x15d423e86270ce6 0x8cc1a386810ed2) (w 0x19e219ac8591266 0x4844148569073a 0x8cc35483350292 0x259445288ef00e2)) (q (w 0x14486893d02d2 0x28f41364025804a 0x22920b4c2570b32 0x9400282338c9a) (w 0xcd61ac818c804b 0xef21e7ca4b0625 0x11721ebc2ff0406 0x18341a385cd0c1a))) (q (q (w 0xcd619a88a48863 0x94002890d127a 0x13d62688b14804b 0x9600282330049) (w 0x10b227dc013016d 0x1e022a6c5cd07fa 0x22b22b8c48f0932 0x1f2417f83670312)) (q (w 0x202445f8829114a 0x7940f881d903de 0x2b2a002c005004a 0x1944475402592fe) (w 0x3e607c83ae8313 0x4ea2f8c649124d 0x182626384c500aa 0x2bcc56d80451465)))) (q (q (q (w 0x19fe52684ae8c17 0x19da348c65111f5 0xd4434b46a78742 0x12f41d646a98a2e) (w 0x151c29f8704897b 0x1b5e328892c8d6b 0x1b861108a5d164d 0x1bc649c801b15d5)) (q (w 0x1c2647985691035 0x1c2e46f85691031 0x1c04386c6b90281 0x1c9e52981488e03) (w 0x194444a473984de 0x143c2bb474191d6 0xbdc17582968ec7 0xd5e08c83568ef3))) (q (q (w 0x1df60a589410af5 0x13223c1c50f114d 0x281c20d47ab880e 0x24e6328888e9077) (w 0xbfc1e049639172 0x16319800492d3 0x1a7e1fc83ff0d3d 0x263e4d783ed0855)) (q (w 0x16b42d482cb1411 0x27d63408a44935f 0xbe216802f0849 0x1092503c64d125d) (w 0x194449743ed87da 0x28fe3b58576947b 0xaa2522c04b084d 0x2940cf4a4b8c26))))) (q (q (q (q (w 0x297630a867494a7 0x2aee30a83a10ce9 0x15ea377c06d0ddd 0x11b623f841308da) (w 0xfd205fc2d7017d 0xb6c1d843f592a2 0x2b2e2a4857a958f 0x8da566c55f0989)) (q (w 0x17342d442378546 0x98c2d54acf8c1a 0x198a131c66d0b52 0x11ec2054ad1869a) (w 0x10222d1c5a315a7 0x2b8e02a84790986 0x1e5a573c0d70305 0x139c4ca4aeb8ed6))) (q (q (w 0x7bc244857a95df 0x32c01480aa95e3 0x12342c540298192 0x103623c840c8157) (w 0x2a064a383651501 0x59408b80130125 0x2852579caa102c2 0x270c25a4af787a2)) (q (w 0x2c0e3068346896b 0x24a582c04f0815 0x12a424e80170022 0x2ac60268ab0960f) (w 0x2c2628b83551309 0x102a586c5ff0cd5 0x2c4626484c708f2 0x2c5654389470775)))) (q (q (q (w 0x2c5e0b0804b02cd 0x16aa58cc0a30199 0x1662060c5a90182 0x57258dc751153e) (w 0x232258ec10500fe 0x171c06048c987a2 0x2c8617583b88b8f 0x12da591c4a30c55)) (q (w 0x1c741d84b2787a2 0x162a594c34f0e3b 0x2cb626b8b2b8946 0xeba598c3151339) (w 0x1cc4189841704d2 0x1ddc3ba87190e06 0x18bc4678a170b82 0x191c46c832710ce))) (q (q (w 0xe1c0ef83c5078e 0x19444694269918a 0x1bea59ac3fd1667 0x78c392c3070e4a) (w 0x5cc3fd834b01d2 0x131c08c87db0276 0x161c4664b378a02 0x53c08c82691673)) (q (w 0x2cd426381331032 0x13fc28084c5166e 0x196426380d71122 0x1c447042698a02) (w 0x134c46288cd118e 0x131c0e684dd09b2 0x5ec06b87fb1032 0x13fc28083c513a2)))))) (q (q (q (q (q (w 0x5140f28b3882f7 0xf1425987550d76 0x18c44634b3581d2 0x6bc0b987fb166a) (w 0x196426381190276 0xc8c3ed886702f6 0x140413488ab064a 0x18cc43e417b89fe)) (q (w 0x233a0bdc17b04d3 0x1adc39784470c5e 0x206409081d90292 0x22441e283c702e6) (w 0x231403884d9119a 0x111e27087db09ba 0x111c3fd81e511c1 0x23343ed88c700e2))) (q (q (w 0x136427084d3118a 0x512223c3c509ba 0x794288865991a2 0x1fec59c88e181d6) (w 0x4fc09d81af02e6 0x18c44638119078a 0x13fc28084c701ae 0x2cd6106858689ff)) (q (w 0x196c33985dd0b45 0x2cde32688de8b47 0x224422384c50b46 0x15f2223c17b0a02) (w 0x5cc3fd45a383ca 0x46406b813b11c2 0x102a470c7db078a 0x131432d85e30ba6)))) (q (q (q (w 0x5ec280844109c2 0x1f6a0bdc44710ce 0x102a223c17b09fe 0x237c28084411566) (w 0x13fe22384dd0d36 0x231c27f88e10999 0x111c26c84d3119a 0x2c020bdc50102f6)) (q (w 0x3a40a244478a1e 0x178e0f8814489ff 0x5ec470c6531195 0x12d4538417b9122) (w 0x29c630a8678896b 0x160a580c0d70275 0x12e259cc4a309ae 0x162259dc11107c6))) (q (q (w 0x191c46c4b3d8952 0x5ee448817b167f 0x90e18d8243061d 0x12fa5a0c4d512b9) (w 0x2a44ac44bf8aaa 0x1e563ca84168153 0xf0e00d80110785 0x3d41834b438922)) (q (w 0x25c62448970968b 0x1fea5a3c09102c5 0x12745a14b4982de 0xfb601783ec9687) (w 0x23825a4cb491031 0x124c2c54b4b89c2 0x2d3e34a8776969b 0x2d4615e862d11b1))))) (q (q (q (q (w 0x11e626384790991 0x2d224f1c1fd13c5 0x62a5a4c1df03d6 0x262a361c3070d86) (w 0x3d425a498b89b2 0x1ea433244b5878a 0x2d56201894a96a7 0x2d5e15e863111b1)) (q (w 0x159426684031665 0x2b9459b4b59966e 0xaf446c889109ba 0x2d764a58b3696b7) (w 0x193446f86130cf1 0x1384260813b036e 0xaf446c8b5901ae 0x6dc33c44c19122))) (q (q (w 0x19ea304c0d70c12 0x18244ae81830676 0x11ec59b80d702f6 0x2d6c2608b5d15c6) (w 0x1306465889116b2 0x237c304cab31665 0xc940b046798c9a 0x76445587db09c2)) (q (w 0x15dc06a81cb1692 0x1d9c287818315ce 0x35640c844712fe 0x2cca33dc1df0aed) (w 0x35419d86750c1a 0x14f446e88cd0ada 0x684326870a81ab 0x232c463867901aa)))) (q (q (q (w 0x19e616e83ae81ab 0x5ec44884c101a9 0x2d445ab82bd11b2 0x2d0a06ac8910ca6) (w 0xcec33b44c191ae 0x162c100820d02fe 0x2382100c4ef0982 0x2cdc10088198aae)) (q (w 0x193440c88de8403 0x5ec10088909033 0x5ee06a82bd11b2 0x4ea100c2130b11) (w 0x155c06b8677036e 0x5ec44888e1157a 0x35e06a869b11be 0x35c0bdc4d911c1))) (q (q (w 0xaf446c80d51122 0x35e2e58b3281ab 0x2b9e2628055098d 0xeba5a1c4050995) (w 0x25225a4c38703be 0x13742644b51869a 0x13642644b5780a6 0x2d6620385ad00a6)) (q (w 0x1d225adc0530991 0x234c46f85cb080e 0x35444886510c9a 0x2d7624e858c81ab) (w 0x232c5afc6531121 0x263a06ac0d516c3 0x1004318862f1562 0x161a200c00b0ba2))))))) (q (q (q (q (q (q (w 0x3c42594b6383f6 0x18341314b65878a 0x171e30685c684c7 0x2cfa5b3c06d0291) (w 0xb7a06ac89101aa 0xd541834b3f8dd6 0x2dae0ec857696d3 0x2cb25b6c2bd11b1)) (q (w 0x75c1d64b2d8aae 0xda45984b6f870e 0x130600b84c09663 0x2dc609780fd01b1) (w 0x9fc13d82e704c9 0x2dce2ab858284f7 0x13021e1c0170785 0xf0a260c49111ae))) (q (q (w 0xb1431343c391ae 0x155409a8b4296eb 0x2dde2a785029687 0xf0e2a785550785) (w 0x12d63fd83550969 0x1414297853111ba 0x2de6048842c8ff7 0x22425bdc5df0cb5)) (q (w 0x1fec46348199032 0x20642c147fb8a52 0xaf446c82690ff6 0x141429184b48ff7) (w 0xaa43068b36896b 0x235c2e5862d0c5e 0xaf446c88911666 0x12d446347fb8ff6)))) (q (q (q (w 0x18cc318850310fa 0xaf446c80d50982 0x18b446e40d58ff6 0xaf446c80d5096b) (w 0x3541e188e081ab 0x5ec3fd849d1122 0x35644882bd11b2 0x16b20bdc34d0609)) (q (w 0x17441fe89af16ae 0xf0e4b7866e857b 0x193446f83591665 0x2242260cb611122) (w 0x26f450b40d781ae 0x18bc46e88cf088e 0x219c31888c70c5a 0x196c18f832710fa))) (q (q (w 0x35446683c501ae 0x22445a584c1118a 0xc7e05280cc81af 0x29340a347fb8942) (w 0x234a40cc0f116ca 0x2d7c00286510b8e 0x1f6c06a88cd1122 0x1c2c30445c781ae)) (q (w 0x171c43e88190242 0x18c4463869b11be 0x23140388b5f1196 0x224406b87db0982) (w 0x18265b282688b8f 0x7c445583230781 0x3c419f814b0396 0x1d5434a86bb1292))))) (q (q (q (q (w 0x105424487bb05fa 0x231c30487510e5e 0xf1406b87db0c62 0x233426088c5078e) (w 0x9a42e3886701aa 0x22ac1a684b481ab 0x2524114827f0646 0xbf4319887d1346)) (q (w 0x35402d806d0f76 0x231c30487550d2a 0x171c43385df0c62 0x130446280d70fb6) (w 0x35e247862881ab 0x179206ac0d516d9 0x7ac1d6426984ce 0xf1e20584c4878b))) (q (q (w 0x1a7220ac07b02c9 0xd341d644b58ab6 0x171e07889568983 0x179621b84911495) (w 0x5c008801b0e75 0xe7c553460991fe 0xbb414b83610d37 0x2bc4c6469d85f2)) (q (w 0xb8c4cb470b880e 0x283c0e98a188e77 0x77c3da47bb8a22 0x7c44f847db83e6) (w 0x39407b86889033 0x21f6287868a90cf 0xa5a448c52116ed 0xac13a48ab866e)))) (q (q (q (w 0xd544ee4035806a 0x12240ee857a918f 0xc1415186689197 0xa8e4a889b106a6) (w 0x20ca466c22102f5 0x1bfc46648cf8c9a 0x217237fc831069a 0x28fc37d485d919e)) (q (w 0x512467c8cd0a1e 0x152c56e40cf819e 0x1ac16e80f891a7 0x235e1e8859881f3) (w 0x1ac0a548dd8442 0x1c2e03a870a91bf 0x15f2470c50f0961 0x7840a548ff8912))) (q (q (w 0x2a1c4a7835a92af 0x191c42b494f962a 0x35a4b7c8330c66 0xb944b640d78c26) (w 0x11ce239858c931b 0x98a28ec44f0a39 0x194c41942638b96 0x1bfe4b786fe932f)) (q (w 0x14f42ab88cf1095 0x211c37f837d0cee 0x20c43188843132e 0x1bfe316885b12de) (w 0x4641be83131065 0x13642ab8abd0cee 0x88e4cb88470446 0x1f4440784e112b9)))))) (q (q (q (q (q (w 0x212c37f81f103be 0x2334379894d0446 0x265c423896f1062 0x2372111c62d10b6) (w 0x88c42e46f38b82 0x1bfe32888508447 0x210a407c5cb1066 0x11f44df48518c62)) (q (w 0x17bc1e0862b0396 0x2a7c185859b067e 0x2c9c3aa87510d2a 0x20fc28783d101e2) (w 0x216c426884b0fa2 0x18bc26c84e109ba 0x18c432d862d1086 0x88417d85df0646))) (q (q (w 0x265c423896f1062 0x1b82185c223106e 0x20fc1e885c100e2 0x138426e884d0fa2) (w 0x265c423865b0c5e 0x1bfa2cdc30b105a 0x2134379883f057a 0x268c37c8a9f0c5e)) (q (w 0x166c19288330fa2 0x20dc4cb88470442 0x20c4185882d0446 0x886428880f12de) (w 0x20ca111c50f13b1 0x88611088570c8e 0xc2e190808502cd 0x28b22cdc12f1311)))) (q (q (q (w 0x12a42c546e180b6 0xdbc4d94217842e 0x12e431d8afc8de7 0x137c2cd46ff833e) (w 0x1c2e09c870a8b37 0x2c421fac51907e9 0x76c05f47d18026 0x179622185e4817f)) (q (w 0x2ba2152c00b0549 0x7ac354480f8b82 0xc626880308d53 0x3e2416c491160d) (w 0x16dc0b440f983da 0xa9603e82a482d3 0x20b2218c43d0861 0x1464350443d8946))) (q (q (w 0x16e42df891e8d43 0x21d404787c8905b 0x2a0c4fc87dc9063 0x8d611a83089067) (w 0xc2441bcb4f0b31 0x128c27185828613 0x155c26d821689c7 0x4d40978744842f)) (q (w 0x4c0058116907f 0x7240fa81809087 0x142c2574181838e 0x4bc07e81608393) (w 0x212e3288914908f 0x213649986471145 0x9d2428ca3d1151 0x1514488485785f6))))) (q (q (q (q (w 0x150c41545458a96 0x22a22a2c545103e 0x229242dc6410c8e 0x19144f3485d915a) (w 0x2294329890c919b 0x7a43f848cf919a 0x7743d941e98f6a 0x161a0f4c1e903a6)) (q (w 0x14c42c4447388e6 0xd3c33248dd893a 0x265e0f68ac692df 0x66416682b11155) (w 0x22ae0e1899f032e 0x26f602980570995 0x26fe025804f0995 0x15644eec137098d))) (q (q (w 0x27c61fe8a7e93cf 0x27e624f84930021 0x15da50cc1d70291 0x962227c57b089e) (w 0x88433e42598442 0x1a2611086888cfb 0x1a12516c2211465 0x88437346858442)) (q (w 0x1ba611086e88dcf 0x1a0a371c2210dc5 0x88414446838442 0x1ab611086ac8513) (w 0x269204dc2210135 0x88447e49a58442 0x182e110860a91fb 0x219a4f9c22113e5)))) (q (q (q (w 0x11f431542218442 0x28ce23f89a490cf 0x28f63f584d51219 0x28f426984eb0fc1) (w 0x3ec08288da89a7 0x6ac01f868889d7 0x3cc0c380e30352 0x6a401f81aa81c7)) (q (w 0x1474072822102d6 0x1b7c360875b01c6 0x15ec227846b086a 0x1c4436485e90aee) (w 0xb8201fc7170ed6 0x1a1437340e38b92 0x2c4c16d89a481e7 0x6a63188896830f))) (q (q (w 0x193432088811149 0xb6e078874a8357 0xfc14082850135 0x15ec227850f08d6) (w 0x1c5c3b585070aee 0x19bc2f483ad0e96 0x77c2a581ab01aa 0x8c4436403f871e)) (q (w 0x1dc3d7409b9212 0xfe0ef838f007e 0x67a03bc6890869 0x9da0cec19d0366) (w 0x1ffa016c27d005a 0x16320d5c0f101d2 0x24820d9c21909b6 0x26fc4bb4285844e)))))))) (q (q (q (q (q (q (q (w 0x30a235c135137a 0x27e03f82f5013e 0x19ea28ec34b1689 0x13a425c45c98a1e) (w 0x16aa1f1c3e3021a 0x8c413844e98b8a 0x16ac02b85a88bd3 0x34c0b3467b8bda)) (q (w 0x7540a546c182ca 0x95c09083128d93 0x24a432888a28eb7 0x220607881468f5f) (w 0x163212bc25704dd 0x1ba43a1426f8436 0x16ac33d8a088e87 0xf2a149c2930bda))) (q (q (w 0x8240af810501f6 0x24a656186569243 0xa4e14985cb1099 0x173c2f680c11099) (w 0x102248bc9170526 0x2a2c4bbc4d909da 0x16ac33d85a904e6 0x17b432389330ba6)) (q (w 0x228c48b82930886 0x8c442742738f5e 0xf1e57383c68527 0xeba1bac3d106e9) (w 0x142c330444383e2 0x228e09984ca8cf7 0x245e2648b0502bd 0x2d6a3c8c7910cad)))) (q (q (q (w 0xc0c1d8493380ae 0x17ac2f68622937b 0x9ce3d785cb04e6 0x104a2f5c0f10d19) (w 0x9c22f6c5951472 0x23523d7c3b113d6 0x8dc2ca48d587a2 0x37c03b42378b32)) (q (w 0xa7614e80f280ef 0x23f20e4c3d10391 0x23f41d845998d0a 0x18433e86ec93d7) (w 0x1ab2376c2df00d2 0x9545164a398e36 0xd143314a3d8dc6 0x28fe0f884c08cc7))) (q (q (w 0x1b9a525c50d0af9 0x195a1c1c38d0706 0x137c5a347898f12 0x285e1e88a169507) (w 0x176c1264a878ee2 0x2b0e28787328bb7 0x283a563c1f30cf1 0x3dc5164add92fe)) (q (w 0x9ce139884c95d3 0x9b413882b904b5 0x6fe0b881be909b 0x22ee2f38ad11175) (w 0x2bf62e684a30849 0x9aa583c5cd0849 0x1b4442642398472 0x213605780588da3))))) (q (q (q (q (w 0x223a3a4c5c50e91 0x1cda588c7f706de 0xc1258ac5190a16 0xe2c3714b33868a) (w 0xc5c1874b378702 0x19a422a85f4968b 0x13a630684e888ab 0xa5a4a3c273128d)) (q (w 0x9cc4e7429784e6 0xe661398398939f 0x1bda50ec2731439 0x9cc1b146f784e6) (w 0xd86139836086c7 0x2a121adc27306b5 0x9cc1544a8584e6 0x2a4e1398a928553))) (q (q (w 0x2b024e9c27313a5 0x9cc5624ac184e6 0x1b6e13986da958b 0x24da008c2730021) (w 0x9cc17a493784e6 0x5e139801685eb 0xd1a00dc2730035 0x9cc4fd434784e6)) (q (w 0x2a061398a8093f7 0x1de221ec2730879 0x9cc4a7477984e6 0x2c0e1398b02929f) (w 0x1cea34fc2730d3d 0x9cc34e473b84e6 0x27e613989f88d3b 0x27a455c2731155)))) (q (q (q (w 0x9cc142409f84e6 0x82c10c880284e7 0x4400d8746850b 0x8161028b3c968f) (w 0x123624b848d0de1 0x4400d80170039 0x2d3e1b289469697 0xeec1e082ef128d)) (q (w 0x3c00a874696af 0x1cec1df4b5b8032 0x2d5c1b6835f128e 0xe8414b473b8432) (w 0x21ec07887d696bf 0xe604e803896c3 0x22163f180f11109 0x1fd43e680f50fa9))) (q (q (w 0x1fd607887e48fab 0xa5a172c2e50185 0x6640518b6582e2 0x20520ccc363033e) (w 0x11ec3394b6d840e 0x97405a805896ef 0x9760b788aa80b3 0x2d1a455c2d11359)) (q (w 0x2db444d49ad802e 0x4b6096825c968f 0x9f212ec2ef0731 0x1a2213ac2750bb6) (w 0x4b2070c0e101de 0x123c156412d8032 0x146c1aa86668bb7 0x3ac3f546678ea6)))))) (q (q (q (q (q (w 0x13b44be47539012 0x29e053819496db 0x1e022d5c6110b55 0x1a6c14b4b7d8a46) (w 0x23fe0f988fe8d37 0x29525bfc4a90b19 0x2e06404875303c6 0x233a576c07515d9)) (q (w 0x13bc5bd4b838976 0x26064c08a20970b 0x2952178c2f115d9 0x192c4544aed8a1e) (w 0x27d64fa8148970f 0x2cf2188c3110291 0x1a9c5624b3d8422 0x2b1630b86728d4f))) (q (q (w 0x1bda5bec53116f9 0x2e26542836b0c2a 0x1e025c5c6531149 0x260c1d84497892e) (w 0x26dc28e49838afa 0x21ce1cf8872936f 0x1e025c6ca2d166d 0x7543e44b8f893a)) (q (w 0x2e161938b849723 0x1c92595c4ed1655 0x174c32d4b938246 0x193c329889e972b) (w 0x2e661a68af6972f 0x1f325abca8516ad 0x98c4544b9b8a36 0xf025cfc89f173b)))) (q (q (q (w 0x219a5d0c20b150a 0x82c5ab48678bde 0xe6c17183be96af 0x89c13b4b5796ae) (w 0x82c5ab4ba3844a 0x1484297878096af 0xdfc1c280f2974b 0x2ea6514851c974f)) (q (w 0x2e0a5d5c4ef0b15 0x9741dd4bad8c5a 0x265212ec1f9143a 0xf444dc4baf89e2) (w 0x8c451549b98462 0x1bec4e18a0e9457 0x2ec64c08572941f 0x175e2e585d7123d))) (q (q (w 0xd1a5d9c6510fad 0x7bc46f461d8c3a 0x226c276889491bf 0x2ede51b8146976b) (w 0x2a9e1de8aa70ef1 0x16b205ac0b5052d 0x26c43ac45ad80a6 0x2eee31a89229773)) (q (w 0x2d1e0938123168d 0x25b25deca370619 0x5e4281496d85da 0x165e2db859682f3) (w 0xe7c5af4bbf953e 0x17bc1f785ec873f 0x7b43c645ed88fa 0x17c0a44b5f80d6))))) (q (q (q (q (w 0x13bc106858c9783 0xa5c301866a9787 0x414521460386c6 0x140628081829487) (w 0x236a4f0c9e10755 0xcc3524bc580e6 0x27c626b89f08d4b 0x95a235c4df08d5)) (q (w 0xd8434d42578b72 0x2d5e1908b568d37 0xbc204fc00f013d 0x85404f42f183ee) (w 0x4b607d812c813f 0x59a5c4c36f1711 0xc9c3eb4bc78412 0x7b4036814a9793))) (q (q (w 0x2efe5df86f89797 0x5825e6c1e30289 0x7b44fa4bcf89d6 0x1fc0af49f580d6) (w 0x2f4e07a880697a3 0x217a5eac5b31009 0x1aca45ec227117a 0x1c44454bd79772)) (q (w 0x2ee05d814a9117 0x23f25ecc0710b86 0x4440cf4bdb8682 0x14bc3044bdd813a) (w 0xabc1264bdf8a42 0x68a016c277005a 0xb1414b41a38512 0xb1635d874e8513)))) (q (q (q (w 0xa5a5f0c38f0e95 0x12942174be38556 0x2f9608188da894b 0xd24186829b0761) (w 0x2f9e0f887888537 0x1b425f4c3830885 0x26f4138467d8cfa 0x26f60f68b668da3)) (q (w 0x1b424fec12713f9 0x225a368c7190dba 0x7dc0cc4beb8ca6 0x2fb605780c48333) (w 0x11d622c8475002d 0x230a5f7c49d1359 0x22e25f8c7ef064a 0x2444ea4bf38c86))) (q (q (w 0xc841dc4bf58642 0x3a43924bf785f6 0x17dc01641238246 0x173c13983210c46) (w 0x1f2403688ee84e7 0xa2c14683a28bef 0x2ef65de814a8e4b 0xd2c0748a690bc5)) (q (w 0x139e273897c8bc7 0x2aca429c26310a5 0x1a940634a698aa2 0x1a962ea8b78818f) (w 0x2b12069c0d30229 0x127430441158ab6 0x1826190873a8ab7 0x145624285150af9))))))) (q (q (q (q (q (q (w 0xe1439dc2d3075d 0xe361c6873a958b 0xa606482b10051 0x572176c2ed052d) (w 0x19c3a7473b80e6 0x89c5fa884096f3 0x2106168862a844f 0x13fa575caeb0cad)) (q (w 0x12640084127824e 0x112c21a44ff891e 0xb7c34186ea97eb 0x1bae26784c485bf) (w 0x512307c60f0b51 0xcf43bc414581e2 0x94451e433d8772 0x28f60f9857a84a3))) (q (q (w 0x25aa161c2c90585 0x6bc263496b8a42 0x161c5d6890d1122 0x24425fcc62d0a42) (w 0x6c426386410aba 0x2fe43228503035e 0x102a0d7c5210b0e 0x2acc42d41b195ce)) (q (w 0x15764b58441078e 0x19044888ab30f0d 0x2c022aecbad0aba 0x6bc44884c715ce) (w 0x1e1e316890c835f 0x6be2ae8bad035e 0x131c0a78a8b10b9 0x25ac3c383c71566)))) (q (q (q (w 0x11045d6855d035e 0x10620d7c5210b0e 0x1aec398814906ae 0x1a221abc7990f2e) (w 0x157621a811b023e 0x13123c3c36d1619 0xae4138489187f2 0x9c6118807114ce)) (q (w 0x224215cc3d10b29 0x26e22cac55509ae 0x1d3436a489181e2 0x135c2aa80aa92d7) (w 0xf2434f8afc8157 0x5c00d80111696 0x24c0b343c989ae 0x2a5c0084b01822e))) (q (q (w 0x2bcc09a812f1602 0x14cc29784db0432 0x194400e4af38a42 0x5c2054b018e8e) (w 0x191c4d64b0d88e2 0x14842978ba517f3 0x86454b8af3064a 0x156c0d94af389b6)) (q (w 0x136c2c3854f08e6 0x191c5c7455b8432 0x153c23981b30c5a 0x2fbc10c84db0b0e) (w 0x161c2a781b308e6 0x2bcc239c21909b6 0x2e3e1e584c495e7 0x27e400b801b0892))))) (q (q (q (q (w 0x14bc26d84930afe 0x216c5d244938a42 0x8642c585550aae 0x2bca290c62d09b6) (w 0x148423984ad0926 0x2d34579447388e6 0x8642958bdf0aaa 0x156a249c47309b6)) (q (w 0x18e423984930c6e 0x102c55a801a88e7 0x9cc4218117029a 0x2cc426d863704ea) (w 0x275c16182910516 0xc8417183bf059e 0x6ca08bc21908e6 0x6ce297814d893a))) (q (q (w 0x19343a34117822e 0x2c5c097883f04e7 0x182426d811702c2 0x8642398321051e) (w 0x45c01a830a822f 0x136c10c82e30586 0x6ba01ac4730642 0x2b044ce41178a9e)) (q (w 0x45c01a81b30892 0x136c23982190642 0xd626d8219152e 0x2a440558bf90f01) (w 0x136c3168117006a 0x216c49e40358432 0x6ce3208232822f 0x1c43834275822e)))) (q (q (q (w 0x52c01184b6851f 0x25fc3b786bb01de 0x149451a40238ece 0x185c20185a881df) (w 0xc2e1aa89608587 0x7c416c834f0f5d 0x2ca459786e288e7 0x1d2402b84e88927)) (q (w 0x14ae16b8b128a43 0x2262297c6470e8d 0xd2c01f455b975a 0x84c54283ba8aff) (w 0x185e0f683768c13 0x2712383c4d916f5 0xc5442b47af8bbe 0x215e17d8ba2907f))) (q (q (w 0x64007801504e5 0x1944429427390be 0x5400780190e8e 0x19443a3427384e6) (w 0x9ce139885890a7 0x5400780190a5d 0x25860ef878890bf 0x1d2a4cec3f10825)) (q (w 0x39457449d7870e 0x9ce42f827293f3 0x276251ac0e50961 0xc945bd4a91867e) (w 0x2b061928bae956b 0xe0a574c5490ae5 0xc8c5b643838d6a 0x2aa62ab8aa895e7)))))) (q (q (q (q (q (w 0x161a589c45b0b0d 0x2d362a78b318a3e 0x27225b6c4d90989 0x22024e4c4db0266) (w 0x7640a2488180e2 0x2f7e2a78ae69747 0xcdc145839b06f1 0x9be254826e86f3)) (q (w 0x19a25c9c0f11725 0xfb25f7c71312a2 0xdda1fdc5d107f6 0x144c2be437783e6) (w 0x100c3074bf9890a 0x2fee1a6879e8c1f 0x29ea5fec561098d 0x29cc1bb4bff869a))) (q (q (w 0x12445d54a738912 0x300e03883569803 0x299a2d6c5ad135d 0x42393c0710e4e) (w 0x29f2602c5350a4a 0x14a45ae4a7d8806 0x2a360748a8c96bb 0x122a603c34504a1)) (q (w 0x122e2be857708d2 0x67a096c1f50259 0xec219cc1970672 0xc22604c35103ce) (w 0x153c26343098462 0x2bf61fe8afc9817 0x19e2606c62d1775 0x204c501467983b6)))) (q (q (q (w 0x1a8628786a10afa 0x42409c12f0991 0x15ea1fcc69f07f2 0x14c4054428f851e) (w 0x194444340a98876 0x221e16782968d3f 0x280e2448a471795 0x131c09c8137171d)) (q (w 0x25a61078968948f 0x2b4a5c7c3231729 0x155c13184c515ce 0x221a53bc4d914ee) (w 0xcdc31586290566 0x188417582ac910f 0x2a7c11488d6855b 0x3062e580c08c43))) (q (q (w 0x2b4e28789530ae5 0x211610588451741 0x18aa5cac4dd12f9 0x25fc0e442ad855a) (w 0x2a4c1758a84981f 0x21ea175ca1d03f2 0x120c2b94a1d8c8e 0x6c60d88acc8907)) (q (w 0x18603480611459 0x1164210863b07d5 0x135426243eb8972 0x11c6238894a8843) (w 0xb04597896f0e85 0x6b4337864908de 0x1d94365895112be 0xe3c2bc876f0ece))))) (q (q (q (q (w 0x2c401441ad8a96 0x278a014c2e90406 0x10cc21542c18266 0x184c2b286728867) (w 0x15e62e2860e88df 0x104c20d803d07ed 0x183e02784c887ef 0x2692337ca1d1111)) (q (w 0xbfc06647438a82 0x152c5b54765842a 0x1645b281c08a97 0x7dc09c80af05e2) (w 0x4e60f78b6680b3 0x26420e0c4a117d9 0x257e17482f5150a 0x2b2a4b7c00d12b1))) (q (q (w 0xb3405b499188fe 0x278e56e8766859b 0x83400681050151 0xcc23183e88153) (w 0xff42ea898e8067 0xff421943e98122 0xa22219c4df0b36 0x2c12144c337054e)) (q (w 0xa9e23c84c9083e 0x7dc17a8395037d 0xbd62e18656837f 0x220c3f080e91001) (w 0x46c08f8b8c883f 0x46c08f8a2c88c7 0x175632087448b37 0x1c42e1879505e9)))) (q (q (q (w 0x1f0c0ed88208f2b 0x243c2d388008fc3 0x1fca441c8f51106 0x243e43588770b4e) (w 0x24ec50ec5a71011 0x3022444c9011112 0x11444d24a9385ba 0xec41d686690576)) (q (w 0x255a228cb29165e 0x4c439d466981d2 0x217e42f89468e77 0x15dc2bd85091465) (w 0x191c40a4957889e 0x2b2e5fc89a49467 0x2b7628f85290f01 0x290a04fc28d013d))) (q (q (w 0x14cc59e4a438412 0x1ebe19187ae960b 0x180a57ec4d715f9 0xa2444346038a6e) (w 0xf2622483c8910f 0xc221fdc43707f5 0x83c4af43098b6e 0x257e16e8b5e8893)) (q (w 0x14aa4fac2dd13e9 0x7bc5014287850e 0x245e23c89168a57 0x61a501c1f314e5) (w 0x2c942494187850e 0x6b60ef81ac850f 0x266a228cb2508a1 0xb1c05b44938206)))))))))) (q (q (q (q (q (q (w 0x2492062c0cd018a 0x1d22163c92d0b66 0xd3c4cb45b387de 0x265e581812a8e93) (w 0x292a27bc4f70cc9 0x42c5a24485890a 0x292e2918b349337 0x2dea539c55715cd)) (q (w 0x2c4c54a4b258646 0x15543d64a958ab2 0x5dc09780d89627 0x2ca62a98b3082ef) (w 0x155c26283fd0dad 0x2cc626c864d127e 0x102a36bc4030dad 0x136457386d704c6))) (q (q (w 0x1b5e598855716da 0x229a598c70d0df5 0x116c2c546d78dae 0x1e4c3594b358b0e) (w 0x293444047938282 0x1b5c527893e9103 0x2936326893e8daf 0x17a236bc6d714a1)) (q (w 0x117c1f645e98b82 0x273c544445f884a 0x5cc2918502949f 0xb0626f82c08a07) (w 0x19da204c409135d 0x119c0644b5f8ac6 0x2d9627f842688cf 0x24b45b3c651114d)))) (q (q (q (w 0x7f60fe873a96d7 0xb8239dc5490e09 0x9ec017827f0c3e 0xff413d42e18bc2) (w 0x105213dc5e105c2 0x253a170c13509be 0x152439b4415862e 0x136c0978abc8c3f)) (q (w 0x2c3c319893a96db 0xc2607a830896f7 0xec24a1c0711285 0xb641a785f317de) (w 0x19943c887a28be7 0x2e360f88afa8f23 0xbb21f3c3e70971 0x7ec54c42ed85f2))) (q (q (w 0x26064c085c89533 0x193444682630d3d 0x234490469f90f6 0x260a43dc4cb07fe) (w 0x22360f583510a2e 0x1212490c3890789 0x19ea4c1c3f50ece 0x19ee3bf84350bea)) (q (w 0x29aa1edc5c307b5 0x145c2d1477f8146 0xce01982b48b47 0x52c0a4811f01c1) (w 0x2b6c21a873700c2 0x21ee26f887a856b 0x141c24289910569 0x29ae0828bd0856b))))) (q (q (q (q (w 0x19ba15ac1d90569 0x134132466f8d3e 0x1a7e034841a809b 0x19ba56dc4590971) (w 0x3d45b44415882a 0xe743ad881e96d3 0xd6c337475b86fa 0x2f464bd890a86b7)) (q (w 0x265a5f6c0f5164d 0x1d6a4cbc4a30b9a 0x1c0644c806b0e02 0x3d41a583a9060d) (w 0xda61b4866e8753 0x20123adc4cf1699 0x159456f4b4d8b4e 0x2fbe29483e695bf))) (q (q (w 0x23ca604c1350f55 0x23aa608c325175e 0x192c3278c1104c6 0x13c632a84f11376) (w 0x13c41928a8b0e81 0x18cc33744f19582 0x10041fe89ae8c9f 0x10062768af30ba2)) (q (w 0x2f8a3a0c3231729 0x108c4ea87af0592 0xefc1e08337110e 0xc8c17d885712fa) (w 0x7645c949d58bba 0x2964325882b1332 0x2b0619f89470732 0xf0c56981ef0f7d)))) (q (q (q (w 0xf0c2a188828787 0xf0e528837d0602 0x6841ce86f515b1 0x107c09087009107) (w 0x21b440f88991216 0x15141318b970f82 0x15d220fc1e90602 0x23d4400850f13c6)) (q (w 0x2e4c3298ad88a8b 0x207409187fe8e03 0x7a420f85450e02 0x188c30383c31106) (w 0xdac1b682b314a2 0x221c23e84a71582 0x17741df83c1067e 0x265426e8aef13aa))) (q (q (w 0x2eb457687568247 0x2b44cc81ef01e2 0xe5452c89fd0c96 0x3c411140ad872e) (w 0x150c0f78b088447 0x88c47a87bf0ffe 0xdb632888968567 0x88c482826311f6)) (q (w 0xd7c1ae8a510566 0xbdc05683bb067e 0x2bbc091877905fe 0x20d2056c99509ba) (w 0x137405688490ca6 0x4ac5cb40ad932a 0x24253864b1152 0x194c43188df0f6e)))))) (q (q (q (w 0x3c447087550d76 0x268c317809a8247 0x143c0918a2913aa 0x29d407889d50bba) (w 0x26c5f588f48137 0x176a04dc64f0c62 0xecc311862b059e 0x7bc035878c8247)) (q (w 0xb3e32888a88567 0x225c00480f10565 0xb4411885b70ca2 0xd7e328889c8567) (w 0x19444d642b38566 0x157c159862b0932 0x2b9431786310cee 0x1e4a159c4dd0bba))) (q (w 0x1edc07881ef00d6 0xd7c1188651112e 0x19c425384c70232 0xacc1d986230c56) (w 0x13742ee862f0c62 0x567 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,8228216236355917185054),(4,106114750791696),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1035908187637710950),(17,13023815693936053395461),(18,1878054376631935001),(19,128450877253388956818538501),(20,515044718680813029445344657553),(22,586853704731351957705168593062),(23,8560262142083443769477),(24,77078171553884201188122744),(25,584371778990724007074964283556),(26,1139534415212847257),(28,59243416400319521383055493),(31,4685909879624235917343),(34,10330559509787811454981),(38,126455515504777),(44,36890438091371539232572340068531896455),(48,14647043593583743614985),(59,17614096554156082120614521895129235460),(65,257520848017045989606123896840),(67,65289410679057909577621637),(76,24483625863555102978187268),(77,75263528382803852525314073),(79,7121222419309793493125),(83,56825896815999337094086789),(84,8301958157964865118341),(85,1013428127551529120),(86,5050817701542518577317867585708057),(90,6862963503626974257287),(93,4464580457792821952520),(95,1441187618040832017),(96,136905171460193),(98,515045321926098099812703469702),(99,515042602433362833698198765704),(103,19647332235236435579551764),(105,6641530511650326749316),(106,67),(107,1148545462221480112),(112,15089819494548301324294),(113,1071983720276877513),(119,1148538315798208669),(121,262463237744553761983627837444),(124,2398355975300804935697),(128,968373436358566035),(137,38387453479834795660148768),(138,140203236532431),(139,17047683198),(142,9335169515514481582200),(145,628944875140655631399462101177),(147,84628017354219986402648089),(149,1148545463832150192),(150,8191345248066774179987),(156,10330613570575056158737),(161,227806659411078104409348145160),(162,10330559516384881221654),(166,8302025743298578620569),(180,31133566403654604560826376),(187,8080642264526599913619),(188,999920078253678749),(189,1387177409069359140),(192,4503234731298638596562915014361230),(195,17614096561584327188257083269163991089),(196,126457259556919),(198,136354877866039),(201,7637744768021773295756),(204,626464157218677831915835392145),(206,67405731857672160349945996),(209,311992928758686608703401328670),(212,16710795318),(213,954848886466486293),(214,2576175536713696791423149022634006),(215,1139534415682822360),(216,631418941461512557183219908808),(217,2031743),(223,477898356109135971996419629198),(224,61963351929505397001486471),(228,12544348975607361216585),(232,11806208974138932191261),(244,711654512695975969),(254,6789117975588439728263),(256,8302034753246813757597),(258,1013431976714297489),(267,1148541614467260561),(272,15089819494550180372486),(273,4612122914324513988633),(275,869287647755051080),(278,12885893184),(281,16644038776),(282,1387164214124249093),(283,881501563393400291938766487556),(284,49187358565167906820731697376048496644),(289,8449455562006065258644),(293,1026915284316102788),(294,1026919682631049348),(296,2150098843603716459575852614696964),(299,89464975227449398050234376),(300,2150190453584585897409895756611588),(301,10847144912193109417990),(302,58337607600932823512637597),(305,17114800359),(306,126455515504774),(308,9150634525732254580777),(311,1013430876934512785),(312,732891939054826197901163962393),(313,163),(314,2081016),(317,4381532849360965123743560152170629),(321,12147720246),(322,869283249036984348),(323,980563370873363775201135149088),(324,105016045478050),(327,240188780329932554224498057238),(329,30527775292244086824968224),(330,15033172055),(331,102266259734690),(333,96725429056282854917668884),(334,517249969057446105599272303691146228449284),(337,1878069770264682541),(338,69823878703367138647023751),(339,8597218685024631701641),(340,9298230997419579539660),(342,76775497453693314849685697),(345,2843683973266694796685450249953632801599594521),(346,7140101458947501073167453675315225),(347,140203236507838),(348,13134568226422340100169),(350,1121523315238314152),(352,7933005262641651941521),(353,1148545463832207567),(354,15975119076206586167301),(355,9298194966416557285481),(358,927846537203146886),(359,17046683751),(365,25692072022796618007052313),(367,32038674262801896899411984),(368,7933005276386017091719),(370,52896740328292604724740232),(373,869295894025199773),(374,102266460979345),(376,6383334645262242160775),(378,206716306792489),(388,31133566480222945857052701),(389,1387177408263856153),(392,257515709381282286892631638024),(399,62871706577752443885592712),(410,1148554258851373176),(412,5111711971772587458231506138464396),(414,7121298999747529687194),(419,1148548759816642722),(427,7647018130937722546051923184918536),(428,140203236450505),(429,869298643609600052),(431,15301664868),(432,851279847053607069),(433,1139514621251829917),(436,139101174472756),(438,14227923028),(442,107598235323379624643567657),(443,11806353092076122742801),(444,9408974489714014150812),(445,1135011022027219100),(449,2576128492272046993798201755557932),(454,11806488200064071442464),(457,1040453574143320214),(460,869299742987010207),(463,1148522919883980959),(468,25692072022792769380810781),(482,11806353092076257116189),(483,8486502191785355886792),(484,68010121102126211715899494),(485,896305396087570564),(487,18740379517029239962648584),(491,869299194304913553),(492,1004420922859765790),(493,99136381680793537099407385),(494,11953940561512800755716),(495,11953940565911115702276),(497,990909029500002437),(499,8117540287063461625989),(500,4685801184391377315352472852832388),(501,66498890031626076663390340),(502,574473094970082798742581878982),(506,1878069770868924493),(507,6653437518339196800118881595760708),(508,8043748802220925706402),(509,616563963442890313427863593161),(512,9187519003930767466689),(516,70126220897294129323901062),(517,1035941177416278150),(518,1035950524204638342),(522,9408708761391134351412),(526,139654687866980),(528,999917329072046233),(536,9408879921819226218658),(537,574474001627504458328219648134),(538,15053020595190753755202),(540,923326993851793540),(542,1013429776952918153),(543,932334193106534532),(545,11806353092076257017881),(546,986377388634980484),(547,1531292599292960835),(548,544751954487240799467821211788),(551,1585320401457225760),(552,517282369375186869726752533728843304239136),(554,940944446718610369150523506732),(558,130857454641328),(559,574473095154568256077478568134),(561,2150098845719631791801134525636612),(563,66800826302577616448790670),(565,8191322753158112985223),(566,871608923411475773052359835680),(567,17114521807),(568,1148536666665394383),(569,2535558721303479567159450793091080),(570,1076480171736342663),(572,118761685901462),(577,12986944728738600443921),(578,12986944723789791436832),(581,871611341004838065631303827472),(582,9371959419221405409406),(585,66498890031623881197068435),(587,74961702832839809687953528),(594,70125999545369695016329352),(602,17114603727),(606,4612172442925433061408),(607,68010194893611054185111712),(608,11806479192865823432736),(617,977398225181523992),(625,1013431976714739913),(627,1121513418694000809),(628,140203236565158),(629,9150292209824074612856),(632,136902150922312),(634,1040453574143418569),(635,1711436584253612092),(637,927837191354343567),(639,119860794826885),(640,1004404982089474194),(641,1013431976647188637),(643,12986944727088862855199),(650,12986944719391476154397),(654,1387155418836803613),(656,140203236565127),(661,29319845655362828647956497),(663,80273342496889),(677,12987079838376688607257),(678,8523368657784785150088),(685,16980295734),(686,2150158270771006118226982751887364),(693,123159664394295),(696,1117012568382709880),(700,127008962699471),(703,4685909879623765975069),(714,123709488226505),(715,13134568225872583925796),(716,2150098845719447346883892655210500),(717,14647012049144898576388),(720,14228070484),(721,12987070831176628543513),(722,11806479192864883712025),(723,68725181423645),(725,127558852403366),(726,1044962120431894679),(729,140203236565063),(739,84628017489329076144701465),(740,106390084249006641368277023),(746,1143994578694602873),(747,136904834859108),(748,1071982620496699568),(753,3578961113414436593686),(754,9408974512256620175567),(756,89464237222577361335427080),(757,1878047777884643353),(758,71636566447463096423882820),(760,139653278392420),(761,37782658519626953905217568),(762,1639370194458083372),(763,9150485859658302169097),(764,1071984270032773325),(769,9334975841486903722141),(770,1135037413527748780),(772,68009198652320438912565405),(773,983009019136208714960300400665),(775,972895727079465095),(779,11806208974137992618001),(780,9408812373322373521543),(782,1148546011037573282),(783,980480551227337207140613373983),(784,15680475613773018341449),(807,2039860),(812,27808430103891370167156756),(817,1711436585125765173),(819,563009332753899549),(820,10330415388002196004872),(823,1474612),(828,11806208975237504294929),(829,67798335410197147198151780023988142124),(830,402911604467305548626650698080924291088388),(831,154487558414404),(832,3449113),(833,1751958533056086060),(834,1823994134176776196),(835,10330505466592283009044),(836,1842008532686258180),(837,229254349103172),(838,229252201357332),(839,1026930671908069430),(840,126458064961591),(841,869299193499615293),(842,3547445),(843,4612100385331395133472),(844,12147392566),(845,77075699505508196780597405),(846,77075699519013497903227025),(847,99135754491495030840303621),(848,14020088499304699371552),(849,11806479192865621934111),(850,69823436013043914066174105),(851,1148539962314211487),(852,563003284097843229),(853,3252503),(854,212945636025492529259076435972),(855,3514653),(858,122408425186410819356295234),(860,3514649),(861,3547417),(863,3318043),(864,7969822190145161552008),(865,27807507699133690547486740),(866,139104864895060),(867,3547421),(868,10330316306611035054088),(869,3547423),(871,3350821),(872,8782540869556344792471200375939080),(873,3252519),(875,138555177050236),(876,3481897),(877,58337681387915715420618897),(878,3547433),(879,14352044320389790793794),(880,1261096415543894036),(881,1783483730447679532),(882,14794766178158820032578),(883,1819512527466643500),(884,1842030525603495980),(885,1013431976379195590),(886,12130544221903226470881691335905116169),(887,99135754568056224505602065),(888,1144034165945630846),(889,139101979811997),(890,139652339056695),(891,9298230997419579277484),(894,1950105371452669977),(895,544758907139040309621623595156),(897,3547447),(898,14942340130748496445506),(899,1121520016703291561),(900,8228216240753963761694),(901,8523364128893101547655),(902,15827450544176243048456),(903,1026900988382969956),(908,3547457),(909,1531274456545304595),(910,940931148534558564588571697184),(911,3252549),(912,1040449725718405270),(913,269902968788186869195566759980),(914,105565935476894),(915,250085952787394322802864758806),(918,3449161),(919,3481929),(920,3514697),(921,1878056576125411401),(922,3318097),(923,14610298737421724516418),(924,257506036793998641153001570312),(925,1002763471934474052088797610015),(926,981897982156210240),(927,4464580457792821968916),(928,1121514518205702313),(929,17614238573113873849913672600012554271),(930,1143994578694602878),(931,80273342496822),(932,11806479192864682352657),(933,2398355985748044546068),(934,229254349103124),(935,10330415389651463372805),(937,9150287705672744869909),(939,16912449623),(940,1387164214124421140),(941,1013430327111753888),(942,2555846082063747991168796903096350),(943,1387164214594281513),(944,1026930674324283433),(945,12987070831177568526368),(946,7674714813513627435144),(949,3514721),(950,1878056573977665577),(952,3416421),(953,2535551290036761647528482061975581),(958,29319919473846178935898120),(959,7674624745370176069774),(960,1117012568181407864),(961,1134960438653132854),(962,1878060425221546020),(963,139102986444973),(964,4464580475937247166496),(965,1148539963656585374),(968,563016480854868028),(970,4464440867097980248089),(973,9371972920119111884869),(974,139642339319839),(975,229256563753020),(976,1026930674324283446),(981,1040450275608019079),(982,1013431976714764495),(983,1121502421430075528),(989,3579091735397427044381),(1000,8486475169636828758163),(1001,833231906056503320),(1002,810733705034899477),(1005,711647912471830561),(1008,8264852992934283845665),(1018,8412399899736201928725),(1021,7563957791726800871560),(1029,1261083214357930004),(1031,99135643833552435346219033),(1033,972895730300821651),(1036,711652310518341665),(1046,1035953266741813289),(1048,9150490359409638965264),(1049,900803498021822473),(1051,1391669466240679972),(1052,1148541614803321039),(1053,31435465893739874790965256),(1054,140202162528415),(1055,7121258456904314945672),(1056,129757943038001),(1057,954862087519248519),(1058,77076142272404161106780313),(1059,65289927187903518518485139),(1061,126458870366263),(1062,59847953106111429574983815),(1063,2398346974700163596320),(1064,17047535742),(1065,80273342496871),(1066,7047444454062500708488),(1067,1044941228771451043),(1069,2080889),(1070,17047683192),(1071,1148524020670759033),(1072,833250051756556328),(1074,3449173),(1075,127555160875089),(1081,77077212197062438848536726),(1085,549710364621833915466157047953),(1086,1878069770600489028),(1087,208919893876828),(1088,103064062397431580375326742),(1090,8264952076524132671509),(1092,9298276022417515315320),(1093,30528070408617470642561044),(1094,4612122911576070422557),(1096,3726625148993387438105),(1097,21542936680),(1105,8191327264457341788313),(1109,1441256895997812768),(1110,139654620708919),(1117,1711473419906539573),(1118,127558852305022),(1123,1711436584387518493),(1124,102762421323924269040902169),(1125,12986944728737324982289),(1126,1753209),(1127,2031830),(1128,1265562078530797588),(1129,38386973855492673059938324),(1130,250091696365773224897927086088),(1131,13134550210373489336356),(1133,1116972980930379896),(1134,1013431975707672733),(1135,10330613552982870097937),(1136,1531292599292960788),(1150,14905446628855839596585),(1151,12986944727637813633041),(1159,9298113868640062709800),(1163,569517707998534876020811677844),(1168,96718751479049958212427805),(1172,4464580475937247068192),(1177,118761685573767),(1179,77076142290422957662797969),(1180,12885745728),(1184,2892057),(1185,240188780772654411993527296020),(1186,828761848849604741),(1187,1148524020670759074),(1188,1387155418501259289),(1189,1148536666665377990),(1190,3383607),(1191,9408708773487171616928),(1192,3416445),(1193,194072191664188),(1194,1753215),(1195,479138343962291102634094280808997119688736),(1196,544759509646406076895413289100),(1197,74959046136860937992806449),(1198,1148536666664984729),(1199,31434469571377318393446417),(1200,36573843402994766265679903),(1201,15436611648),(1202,12147720312),(1203,9150310206077084893214),(1204,869298094524833937),(1205,163283651436564),(1206,7674633752569565028488),(1207,544759509646406076895413239941),(1208,257520848017014461657402974216),(1209,169882935853116),(1210,1148536666664984726),(1211,9187491977934352736390),(1212,140202632290463),(1213,17114652862),(1214,1121515067961442473),(1215,3416405),(1216,2535551293664313977727450777919519),(1217,37782658542155949306093600),(1218,4612122919274463854624),(1219,67102393472023290916814995),(1220,1040450275608436886),(1221,1121520016703086742),(1222,62870599741582824055120008),(1223,574473094970082794893887996036),(1224,12986944720490987782175),(1225,1445688469291827220),(1226,136903694819512),(1227,9408879932814342496418),(1229,7121289988698641997957),(1230,99135754595081671299113028),(1231,67101249760377172994998414),(1232,16979525716),(1233,1387155418031357977),(1234,262470492037476332793191841836),(1235,869299194305118377),(1236,7933005284632488460420),(1237,9408708773486836048025),(1238,119860593524790),(1239,1044962120431894662),(1240,3416373),(1241,139101979771037),(1242,187470759501844),(1243,1535774206540029981),(1244,3726625148993387438100),(1245,977365239832690760),(1246,10330505479785952755729),(1247,999917878961578119),(1248,7969952819276588228755),(1249,3514709),(1250,8560158546095726952584),(1251,4464580475937112850464),(1252,1013428126947205273),(1253,9335065933273479381197),(1254,8781555503777529012360),(1255,8302007725051375820960),(1256,999920078253432979),(1257,7121289990347775271057),(1258,1121506821087240352),(1259,19647258425753687946420244),(1260,563000534983155732),(1261,563003283292266521),(1262,999917878961758355),(1263,7969952819276588228756),(1264,2398355985748044677140),(1265,1589824000480419869),(1266,17047388244),(1267,1013428677843869843),(1268,65288783381671362859958405),(1269,1000352269719158943043914375200),(1270,8560262144832491298952),(1271,563003283292323869),(1272,1040455223679312073),(1273,14647012062339038109700),(1274,2398355975300804952081),(1275,257520848090832965900962103304),(1276,14647097636781151133702),(1277,1148539963723579554),(1278,86867257270295),(1279,10201587736),(1280,227806659853984634505198206984),(1281,29319845655362830996938769),(1282,1139531116677685405),(1283,139653412601911),(1284,95668787273862),(1285,89464348029142593159110694),(1286,8412616123095850721344),(1287,1391665616876118045),(1288,29319919527907518889558048),(1289,139654687867004),(1290,563000536661000252),(1291,13134536690777708732457),(1292,10330469432297236119560),(1293,563009333223923732),(1294,9150287690829337894965),(1295,1261090910939324424),(1296,1531279404817883209),(1297,563000535318700052),(1298,136904834842678),(1299,4612100396326712680473),(1301,3726656680787848798228),(1302,1787965337157812228),(1303,4612122914324849532953),(1304,136902620446792),(1305,10604191774),(1306,1531274456545533971),(1307,2531609),(1308,462799306878925532512718438117670727499780),(1309,1071986469257322701),(1310,12986944728737795022865),(1311,96718677692073663508422681),(1312,71333560125763489279221905),(1313,8117414155484079988869),(1314,65289669010057028514799751),(1315,8191327264454925869188),(1316,29319845686869884097691656),(1317,8302034752697594519705),(1318,139654889177143),(1319,574472188275700069523564789896),(1320,16913186940),(1321,66498484090639526938181777),(1322,3394583733124747935764),(1323,154487558414356),(1325,176480005619772),(1326,17114316975),(1327,14362337334),(1328,14362673192),(1329,10330505466592283009046),(1330,38388006873149807557795872),(1331,89464237222577360865640456),(1332,140203236532443),(1333,65287897924442826694860933),(1334,89464237222577360865640473),(1335,1148548761762881695),(1336,140202632265903),(1337,1148541614534877319),(1339,1148554809278390472),(1340,66497856833787026402869393),(1341,2398355985748044578848),(1342,1040455223477985487),(1343,1013430327178879174),(1344,631407757753825344061393076372),(1345,64987179224159199817810068),(1346,869298643609600157),(1347,15385039467770274029609),(1348,8560302678878136598664),(1349,136904701575352),(1350,11363757328497979400217),(1351,37782658488106155097006109),(1352,851249055224209428),(1353,11806479192864413949969),(1354,8302007728900068868255),(1355,1013428677844263072),(1356,8302007725051778162845),(1357,8302021240249377882269),(1358,1391662868097171476),(1359,3481957),(1360,7969822190145161576581),(1361,1121523315909263513),(1362,12986944727639021322271),(1363,58337681405919668435411101),(1364,1148541614467752086),(1365,846777897163235461),(1366,1035937873579024425),(1367,841874186793285181288087486549),(1368,127558852092039),(1369,17114652894),(1370,1121515067424448665),(1371,8707800057628622971040),(1372,99135754491495030840434705),(1373,17114194079),(1374,1148541614534877334),(1375,8301827554674377588872),(1377,15385147562959034818633),(1378,11806208971389616332832),(1379,11806353092076256960529),(1380,968361341596369043),(1381,3925101313739088702876491449669232917922283552),(1382,1148538315999994054),(1383,140203236335814),(1384,1711436585125814325),(1386,1531277205727518788),(1387,12987079838376621940768),(1388,869299739899117598),(1389,8117540287063730528404),(1390,9150598491986426708088),(1391,9408956492909435781240),(1392,27808430045344575414018068),(1393,122608969900183),(1394,1148536666665377993),(1395,122060287959175),(1396,12986944727638283509791),(1397,23690420328),(1400,12986944728737324933137),(1401,1121520015763841193),(1402,869283249439293456),(1403,4612140932572992053308),(1404,7932996253789706584092),(1405,12987070831176964505632),(1406,1040455223410761924),(1407,9150553421901131186296),(1408,126453636186244),(1409,1148544911525945506),(1410,1139534415682314385),(1411,8523368653936024666308),(1412,4612122919271846379549),(1413,13422764104),(1414,8486484173537817460935),(1415,16912449657),(1416,1139514613868970012),(1417,1013430876934693071),(1418,119688268305299409180672066),(1419,7969822190145161560199),(1420,62870636653085369849487496),(1421,1535784654316535844),(1422,55616491367525793297211525),(1423,1396146124343336982),(1424,869299194305118383),(1425,1062977070509400240),(1426,136903694753961),(1427,12544240884268099248148),(1428,8302021240249243664543),(1429,1121520017173192864),(1430,1148541614467653792),(1431,1711436584052072507),(1432,11400231966485950660616),(1433,1387177408666705956),(1434,1013431976446238880),(1435,14610298723676822274079),(1436,1013431976714756297),(1437,8117540287063193264261),(1438,1013431976714281105),(1439,14314894102872073764880),(1440,1148536116774953113),(1441,8302007728900203028615),(1442,7121289988698641997972),(1443,7121168344774290382871),(1444,11806353092075787255839),(1445,1035947774888738918),(1446,8412417927879613653045),(1447,9408708777335999340706),(1448,11363757346092111798297),(1449,237502900961340),(1450,1148544913069760719),(1451,9408708765239559299225),(1452,9187523510829600923783),(1453,1335350),(1454,1013428677710028960),(1455,140202430939295),(1456,810731501515096085),(1457,8302034753247350349981),(1458,65894427067769522454855813),(1459,16912449639),(1460,1387177410411536413),(1461,16913318012),(1462,1148541614467260563),(1463,11806208974138932191257),(1464,968373436022988947),(1465,9408852908468806017232),(1466,1071986467646464175),(1467,140202632405191),(1468,10330415394599735599109),(1469,16912916604),(1470,9150598491985956544632),(1471,1013430876934242449),(1472,5030423864941480082096185101459478),(1473,2031703),(1474,136904298537113),(1475,17046364214),(1476,631419546145666184945985667229),(1477,16643981399),(1478,106390084249001693230407705),(1479,1121523315305357481),(1480,9150233644879191466009),(1483,1884247),(1484,37782658519637950900740149),(1485,5756068766866458976280),(1486,136904700837942),(1487,136897654210614),(1488,58337459990954185596313753),(1489,84628386424209449347653654),(1490,9335169517714511872120),(1491,2150098845719631841347876782391300),(1492,3394583751268568899604),(1493,9187491980683265704089),(1494,2072663),(1495,136902688047257),(1496,30528956037008634526957641),(1497,10201391128),(1498,1121515610669908022),(1499,1391626030229389320),(1500,1878056573507805204),(1501,139104864895076),(1502,18135842811238431282331656),(1503,11400574282943886073892),(1504,10330361346455935041543),(1505,9187491979583754051737),(1506,74959046177398833338679416),(1507,65288783368158364619120776),(1508,1121498023382663192),(1509,10330505479785952739345),(1510,10330469431197724491796),(1511,5030572427419076916943468037718136),(1512,1148535565475168342),(1513,8486204891529061244949),(1514,8412417925680926089244),(1515,1265567024185417748),(1516,4464440851152645595156),(1517,122105418783588687511167017),(1518,66498779238544706290983045),(1519,1013430327178879111),(1520,38385793119739175386734612),(1522,74961259836229473207877752),(1523,36573843402994766265679897),(1524,8194885799887723414043628885344281),(1526,102762421323924269041098781),(1527,8302007727800557142149),(1528,9372067487464949284888),(1529,126456723087424),(1530,15053466460350761779266),(1531,869299194304995481),(1532,12987070831176427577376),(1533,1878069770264780853),(1534,986407080079646870),(1535,4611978786491584512032),(1536,9187491980683198595225),(1537,7647018130937722546051923788955673),(1538,995412629462950021),(1539,170158797070203461017491916287379673071620),(1540,1040450275608043655),(1541,1013430327178879126),(1542,16979525732),(1543,15385147562958632165449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755665,get4 s2755665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19443bb86fd112d 0xd7c1cac2310b2e 0x192416782b30bde 0xace056862f0c62) (w 0x1d6437d89c311c1 0x247c49682cf81e2 0x18c431682b311f6 0xace4ea82bd0c5e)) (q (w 0x143c07881d915c1 0x17bc0788a1a86bf 0x243c19f8aa70246 0xd7c408883d0446) (w 0x218c43588770a1e 0x18c415e82b3105e 0x2754056809b0c5a 0x26e32784f10bba))) (q (q (w 0xc8c17d8a910781 0x18b4478850f01e2 0x21a2056c63111c6 0x23c447480ad059e) (w 0x18c4316862f11c6 0xc2c51b8668815b 0x193c04d80ac8247 0x23ec15e88f48137)) (q (w 0x19443f340ad8c62 0x1f5c4ff87ef04c6 0x26e278809b0447 0x2a22159c4650559) (w 0x128c4e7840d009e 0xb3c13186f4859f 0x1634317845f1656 0x21421d9c5dd0946)))) (q (q (q (w 0x117c1d983fd0aae 0x128c595858d0c5e 0x98c42543b38bba 0x15aa1d9c3b3123a) (w 0xece1d984ed09ba 0xecc47982630311 0x117a0c4c09b0c62 0x18bc2c68557059e)) (q (w 0x2ed42518b2b132e 0x22a42ee889b106a 0x26c0c48631112a 0x100415989ac8313) (w 0x13f425185dd0156 0x128c2c68a5f1656 0x624336889b176a 0x26e0c4864d0136))) (q (q (w 0x26c44a864d0311 0x6261858a308137 0x239438388c711cd 0x23c434a87a9024e) (w 0xc8c37d86b90c5a 0x49e0e58189112a 0x239c471835f1129 0x206c318862d11e2)) (q (w 0x49c3fe821303f2 0x18c42d388e2824f 0x1acc5dc88e88313 0x239c3de88df0c5e) (w 0x6243fe8213041e 0x21a431888e301e2 0x2cc2093c09b024e 0x626074830b0242))))) (q (q (q (q (w 0x2bd2093c1271461 0x295435d89fd11be 0x194c28788e10eaa 0x295a159c1cb01e2) (w 0x17bc33342cf81e2 0x193413189108767 0x22641ddc6511216 0x1fda200c6530787)) (q (w 0x226c52a82130a36 0x225c07882b3168e 0x72c52883c30802 0x2a32159c09b0c5a) (w 0x1fdc200c5ef177e 0x107e11882131646 0x1edc46f894115f5 0x17bc315847d094e))) (q (q (w 0x3c420f889b072a 0x227444b88a7113e 0x26541da85dd0396 0x80c412439589ba) (w 0x51446f81210f8e 0x3c43ac86fb0d72 0x72c32880ad123e 0x1c3220fc2bd0976)) (q (w 0x1f1c37d812100d6 0x81c10d8759104a 0x2b448f891501e2 0x12ec20f86510396) (w 0xacc15e8395057a 0x18bc04d81270c5a 0x20440fc890e80d7 0x2b643b886b06be)))) (q (q (q (w 0x84c59183b30fe5 0x26541da80ad10de 0x21dc43585dd09ba 0x18b4035886314c2) (w 0x1ae318809b024e 0x108c30d89cd0c09 0x1d044aa40ad8932 0x1f412687ae83f3)) (q (w 0x7e403542b38016 0x171c45441f9824e 0x3c447087550d76 0x2bcc4888905123a) (w 0xc8c273862d14a2 0x1f413243958e82 0x103423084288767 0xabc4fd86050566))) (q (q (w 0x18a416583b30f5e 0x215c17d80ad005a 0x18bc4be87410bba 0x87a016c32304c6) (w 0xee427f8a8516be 0x2b62538947049a 0x226447a835f120d 0xee41ce8b97103e)) (q (w 0x18543d780ad0556 0xb431586230846 0x29441ca862f04c6 0x1d044be81f90c5a) (w 0xc8c17d84e710ae 0x49c2ee806b15e6 0xc0404d81cb09e2 0xb632784f10446)))))) (q (q (q (q (q (w 0x26a2035c5530a05 0x131a04dc55f13a2 0x4bc54140ad8abe 0x3c4470412781fa) (w 0x23820fcc78f12fe 0xff4017424d92fe 0x190c3f342ab8b9a 0x162c27e858c8567)) (q (w 0xece2a78b38872b 0x266a1dac5410869 0x145c3ff4245848a 0x98c5c3440d8a1e) (w 0x1f5a211c899083f 0x3b403b4429945e 0x117e1a0894880ef 0x25da273c6d71235))) (q (q (w 0x1a3c259447b88f6 0x8c43c244fd96c2 0x127e24f858c89ff 0x26d2281c34f0dd1) (w 0xe3c4f04543869a 0x22c444888ae8a8b 0x143c5104553916e 0x13322b5c6fb1386)) (q (w 0x20122cbc4030ace 0x19ba2e3c7fd1122 0x264c30b4005800a 0x124415445db81e2) (w 0x1f62154c977086e 0x11ec15445538aa6 0x14c429180108553 0x1816118877288f7)))) (q (q (q (w 0x1f5c19488910059 0x293a30bc66f04ce 0x124423d461b8946 0x18145d585870fee) (w 0x186c44a868f15c6 0x196c30b8151029e 0x18cc33789af0552 0x18c4317889d112e)) (q (w 0x1974133800b0b96 0xaa431686d68553 0x11ee0eb80ce8553 0x169c2828b630fed) (w 0x2c94447834d13b2 0x4ec5b084d90ab2 0x18cc5c2866f027a 0x18b436b8863112e))) (q (q (w 0x2c00686310552 0x23cc44887ee8277 0x218a09ec879124e 0xaa619183190c2e) (w 0x19bc5b0854309f9 0x1e7423d4319911e 0x223c09b834d102a 0x2d8436b82a90e8e)) (q (w 0x18b432d8b590cde 0x1f5c21184d90c66 0x2e74336813b0232 0x226c2e58631112e) (w 0x3002211c62f113a 0x186c097840915c6 0x53c2d680550796 0x2e142778aa302a2))))) (q (q (q (q (w 0x4ec2e588350846 0x75c5f040559136 0x22a44c48a5e8277 0x226c02a84ed04c6) (w 0x156c18c86d682a3 0xd3409d4319912e 0x18b44c586d7102a 0x223c3378b610632)) (q (w 0x18c444b813f0552 0x226c02a8b9d113a 0x297a154c62f02a2 0x218c1548b9f0e0e) (w 0x22742cf866f1122 0x225c0a888950c5e 0xaa6319889b0c62 0xc6624e85311785))) (q (q (w 0x226453e8c0b135a 0x1a3c302864b0fee 0x22a436b8151112a 0x218c131862d0cde) (w 0x1f5c5c284ef0c66 0x15444e88970552 0x156317889b0c62 0x8c4447856b02f5)) (q (w 0x18cc30b866f064a 0x227402a85cb0cb6 0x224400241518c5e 0x227444c84e10fae) (w 0x225c31781510c96 0x18c42cf8b9f00aa 0x193c2878b9882a3 0x1fda0bdc631112e)))) (q (q (q (w 0x19bc3088ba10b4e 0x223c17d86330182 0x2f24318889702f6 0x227441a80550fae) (w 0x3060a888630c5e 0x20543fb833f04b9 0x1e9c2a588c70cca 0x12dc4bf89c30ece)) (q (w 0x225c28783d101e2 0x18cc3188b9f0cde 0x227441a859f0646 0x3040a888630c5e) (w 0x28bc0d4415180aa 0x3040a8888f0c9e 0x12644d640c180aa 0x1a643374151891e))) (q (q (w 0x11f408c81ac82f7 0x15841f68989102a 0x143c1fe88a10876 0x4dc3a341a9912e) (w 0xfec2b684c90096 0x6a40a8854d0556 0x1542b785cb0c5e 0x22a41fe802d111e)) (q (w 0x225444c84dd04c6 0xff426286310182 0x30444a889909ba 0x18b44534055883e) (w 0x1414510405580aa 0x4de51780048183 0x546488865300a9 0x1d7c1a68bf11515))))))) (q (q (q (q (q (q (w 0x2a6c18c86f08353 0x15ac48e820d14fa 0x20340d4815109c2 0x224409e860509c2) (w 0x23cc0a8858f07a2 0x4f6509841d04ce 0xf020d4c4d9171d 0x8a419f827f0dc2)) (q (w 0x1aec34a89a3060e 0x1fbc0788b270eaa 0x2a2c287892709c2 0xc8c17d893f0c5e) (w 0x6b62e981510c5a 0x9764618a2f1425 0x23cc09e8879035a 0x1f2c0458bc68553))) (q (q (w 0x203406d876711fe 0x143c2d389d910fa 0x18bc49f879b069a 0x1fbc19384e10c5a) (w 0x5440d688c30552 0x6b609e887911e6 0x146c5bf82111019 0x2f2c25b87cb0a0a)) (q (w 0x17ac37d86b31386 0x230c078834d1292 0x1e6c3f7862d0dae 0x18bc5c284d90352) (w 0x4f443c81ad123a 0x4f632788f302a2 0x18cc337874104b9 0x9ea0d6c151027a)))) (q (q (q (w 0x2441f482a50866 0x12b40d687ef064e 0x4f426e86330ba2 0x4840a041ad82a2) (w 0x279c0f686b91056 0x3c43a287cb0df6 0x16c03e808f1292 0xbc216834d0fde)) (q (w 0x1234461893f0d4a 0x24744f881a90c5a 0x154319866f035a 0x4f41fe84dd0ba2) (w 0x54409e82bd02a2 0x18c4482402f8c5e 0x30141f3402f805e 0x1c5c38e407d8022))) (q (q (w 0xd3c35986b912a2 0x16bc23a842c827b 0x193401741518856 0x291a017c05504c6) (w 0x15a455940558ad2 0x6b631684e68353 0x301a0f6c63f0cdd 0x1caa12ec0d506a6)) (q (w 0x2d3c36d42638e66 0x3dc12e427b926e 0x8c45ff42a581ca 0x2c41d081c48553) (w 0x654051869a838b 0x14c0a84195838a 0x84424f40538096 0xaae0908a1882a3))))) (q (q (q (q (w 0xaf645a84d91165 0x1a43a78a370469 0x954393431981da 0x2edc3ac4125824a) (w 0xe86076806704ab 0x49406f8473174d 0x170444582310552 0x7c418c80d500e2)) (q (w 0x52406f8060824b 0x956038825487cf 0x95439380df04b9 0x1acc3b6812103b2) (w 0x4840ec865884ab 0xe8412a8a6284bb 0x1f9a12ac12103b2 0x2ddc1e343a19766))) (q (q (w 0xfb62ab83e9898a 0x242218ec31d0cdd 0x14ea1fdc8230ab2 0x10dc2c1858b041a) (w 0x25cc18544098882 0xe243a5430b86aa 0x107632488b88713 0x14c40a8441f805e)) (q (w 0x21c4328886282a3 0xd9c3374423805e 0x10b608489de86cf 0xc7e10782ff063d) (w 0x10ce29a84d10925 0x218c211864710e9 0x10de27b84508847 0x272a21dc37d0ced)))) (q (q (q (w 0x2dd433a4451893a 0x15a435344738c2a 0x11ee030874e88eb 0x19ba246c50f17f5) (w 0x157c0d84107820e 0x14244c241b18882 0x13940868bee891f 0x124e2e2862a821b)) (q (w 0xa6a18bc3170cdd 0x63a24fc1e301d2 0x131628d8b530d8e 0x19ba1b8c3710cdd) (w 0x2514337423b8476 0xd961b2866e89cb 0x19ba187c30f0cdd 0x3f4337410f821e))) (q (q (w 0x42e085866e81fb 0x19ba276c6390cdd 0xc5433744ef8c7a 0xc6e18d866e862b) (w 0x19ba120c2410cdd 0x9243374247848e 0xcbe180832e8493 0xcb2194c3010651)) (q (w 0xc04195432d8602 0xdce1b9866e8657 0x19ba27ec9650cdd 0x2aac337436186c2) (w 0x150e557866e8a77 0x19ba1bdc30106f5 0xa0c33741018202 0x152e540866e8507)))))) (q (q (q (q (q (w 0x19ba2a6c94f0cdd 0x2dc433742438486 0x15b634e866e8ac3 0x210a2d6c8470cdd) (w 0xc0444245cb8602 0x174e18087d48ba3 0x19ba30bc69b0cdd 0xc04069461b907e)) (q (w 0x18ce5a2866e81a7 0x222219cc3010671 0x2dec33743018602 0x18f64cd866e8c73) (w 0x19ba122c2450cdd 0x9ec3374127824e 0x6560ca866e84f7 0x18fe480802f11f5))) (q (q (w 0xb32325c4db0361 0x172c58b41bd837a 0xc36115830c859b 0x172e1b08a790c2d) (w 0x202232cc387075d 0x125c2c646698426 0x2ac26b8b7d1536 0xa6014835a892f)) (q (w 0x140a337c68711dd 0x15a445145038686 0x6540e283608d0f 0x71659d8be4832b) (w 0x15462a885231679 0x138a34cc4d115c9 0x40c21c44e38aae 0x191c49541039676)))) (q (q (q (w 0x27c434dc89f0c62 0x1a6a34ec5950792 0x1a6e34e83e115fa 0x1a6a34eca450991) (w 0x138c318885d0c86 0x2b7432183c889c7 0x147c29486310b2a 0x7ec46e43c989c6)) (q (w 0x138e10a841483f7 0x1a4228fc55f0ce5 0x2eb43ab4529805e 0x1a4632088a88b2b) (w 0x163234dc6dd0cf9 0x10e2352ca97174a 0x17d2353c10501f6 0xf0c486445788ae))) (q (q (w 0xf441318ab88787 0xa2431142638912 0x1e9433245f58cea 0x1b6e46683c28d8f) (w 0x2ccc331823108ad 0x25443cc86950502 0xd5434642818f1e 0x198e4ed82b288af)) (q (w 0x227a370c6431229 0x217c4d346f18c86 0x1bf632288988deb 0x24ac380c6511149) (w 0xba405884668e0f 0xa6101835b0052 0x28f201ec03d0d11 0xa8456842038912))))) (q (q (q (q (w 0x2f2a150c34d0762 0x43c0cf42e981e2 0x4d40ae4467813a 0x2f7c205415d80e6) (w 0x21ea386c4d914fe 0x1104386471d8266 0xd3421b4441805e 0x11cc1b1443788d2)) (q (w 0x12642fe89b30e1b 0x1d061fc894a8e4f 0x12da11ac0f70469 0x2204258465f8cbe) (w 0x24f408a818c8963 0x456323862d0c9a 0x1d3e3c0802f1695 0x1e023abc6530db5))) (q (q (w 0x155c4fd47738a9e 0x4545d28787115a 0x191c316875710b2 0xc54120830e822b) (w 0xf442da8b1a8eef 0x2bc0c14779964e 0x1d0a0c1c19b0186 0xae23a1c9571322)) (q (w 0x8401e42b98b6a 0x225a010c41b0826 0xc844e2403d8f06 0x24ec287863e8643) (w 0x2a72209c59f005e 0x105a3c1c949079a 0x2c41724047808e 0x105e2a3848285cb)))) (q (q (q (w 0x58a241c6471231 0x1e3609a860f8c1e 0x120e44d864f0905 0x226a13fc27f0845) (w 0x152c33b47938c8e 0x191c3fb454b8aae 0x152c32782748f3b 0x42c2418219001e)) (q (w 0x10522a5c6db062e 0x236c2ea821904e6 0x193c10c84db0b5a 0x1b6c3c985ad862e) (w 0x193c48c45d58a96 0x1b6c2a585ad0baa 0x4d40ac87aa8a97 0x16b617d842282b3))) (q (q (w 0x10f42c68465156d 0x193c42e45d586b6 0x4d40b289bf0aae 0x1e9618b821909b6) (w 0x25ac12b8159125d 0x16c06d8641120a 0x190445480790846 0xf042c682d10a0a)) (q (w 0x155400b85d5087a 0x1e44df854f0aae 0x136c58b813502ca 0x1e9418b80150432) (w 0x1b6c0f6854b0906 0x9cc1058414802b 0x95e2e1889482b3 0x20ea21ec6210ea1)))))))) (q (q (q (q (q (q (q (w 0x912241c8950d1e 0xd64378424586ca 0x191c32088a90a97 0x191c378454f8db6) (w 0x5ee323817a8bab 0x1bc24185b30105 0x138c0e587b70912 0x190c44a889f082a)) (q (w 0x95c0bd850f16b6 0x191c34884230c8e 0x18f2041c0150a9e 0x215414b417b8492) (w 0x95e27686388493 0x7a44c240838106 0x263a241c53d0ad2 0xc8427782411352))) (q (q (w 0x137c04885e1044e 0x49e18b840f024e 0x27ec206833f0905 0x138c5ab86f5044f) (w 0x18e418b82250476 0x1752112c1ed09da 0x1b6c11283210b9e 0x25ea112c0150106)) (q (w 0x11e40bf840b072e 0x2d5c0ad8813015a 0x640978561082a 0x26ac11280790a5e) (w 0x7b4093831705f6 0x89a00cc6db0106 0x9143bb84e316ae 0x18e400c800f0216)))) (q (q (q (w 0x20c0f686db09da 0x2174007c85b002a 0x26ec4d484c88033 0x236c09a885911de) (w 0x4bc09a88da8107 0x56e2e08262824f 0xd6a00cc64f0031 0x21641b2894714ba)) (q (w 0x56c21142258c9e 0x89400c42279246 0x1ddc1134225801e 0x2fdc125417b82f6) (w 0x5fc277828d072e 0x13bc491417f8ac2 0x15d43b387330497 0x143c24481cb0a7a))) (q (q (w 0x138c3e484ed0c72 0x7b44808859082a 0x91c11342638c9e 0x18cc13189fb0476) (w 0x18e40aa87c90a1e 0x2164276841509c6 0x26ec32781ed1202 0x540078019044a)) (q (w 0x89e287825682ab 0x98e3b3897f0a85 0x49c46d80ad02fd 0x216420a81ff02b2) (w 0x130c5b2417f8c9e 0x27ec0b188ef0abe 0x91429d803702f6 0x89c18b863302fe))))) (q (q (q (q (w 0x138c3e481ed1202 0x236a01bc64f10b2 0x193c01b810b01fa 0x2c0098082806f) (w 0x14f4131857482c7 0x251c19e417b8996 0x24ac3bc8923048e 0x58c244817b080e)) (q (w 0x72c12b83170452 0x2b40be84e30f92 0xdc0098159026a 0x7b4480822702aa) (w 0x36c0ff8015044a 0x643278859082a 0x92a056c00f0db6 0x108c0378a0107a2))) (q (q (w 0x5ec1f780570c36 0x20c06d81350912 0x72c12b8153015a 0x4c00584e30f92) (w 0x24041138155006e 0x105400a822503da 0x1b6c00c864f10b2 0xdc09a860f001e)) (q (w 0x3c00c822502aa 0x2e18b86db002a 0x15d43b787191691 0x23bc0f988290912) (w 0x256c3e486870a7a 0x1cc02789bf00f6 0xd44508400f914a 0x56203818c8027)))) (q (q (q (w 0x1c641048ac70f91 0x1724009876f1012 0x20a400cc3870396 0x13f4263895d0a7a) (w 0x2c45f800f02be 0x1e344528861026a 0x4d455e400f8786 0x3c28784fc806f)) (q (w 0x7b448080371232 0x1fec3e4400f8786 0x2d2456382d112b6 0x4c3b788090e32) (w 0x13f428780190b92 0x22fc45281df070e 0x15a44148adf0a7a 0x13f428789808027))) (q (q (w 0x4c21182431246 0x22fc29e85691052 0x4d400a84cc8027 0x13544808013114a) (w 0x3c4dd84db1232 0x185a007c00b0786 0x4e4b6856d1632 0x2a00acadf0ce5)) (q (w 0x212c44d40199706 0x200c0e787c2806f 0x2e5a027c1e91042 0x2c00c8057805e) (w 0x6603c84228017 0x108a03cca07113d 0xa9c360407b8bbe 0x56c4934083825e)))))) (q (q (q (q (q (w 0x138455a862f0846 0x13c432a80570786 0xf445a640ad8a1e 0x15d43b4872d1572) (w 0x2ad44228423009e 0x15bc139800b0c3a 0x16c431784890a1e 0xfa429e883d0cb6)) (q (w 0xf0c270802f064a 0x13c4207865500ae 0xc243d9404f815a 0x108c30e83d1108a) (w 0x18bc55a865b0f8a 0x2c02787c70f96 0x13840178273064a 0x13c432a80570786))) (q (q (w 0x1fdc3288806809f 0xbc13982ff108a 0x2b60178851064a 0x8c43bc4153809e) (w 0x6f200ec70f003a 0x1fc04f876508ee 0xac400e809f9542 0xdec19b8083052e)) (q (w 0x196c21183c1077e 0xb3455a862f05fe 0x8540a9818501ea 0xc94005850f009e) (w 0x1974256802f04e6 0x195402b83c309c2 0x85404f401d89e2 0x20c14b82b11602)))) (q (q (q (w 0x6141bd8337059a 0x2b432d83c1077e 0x9cc192800b05fe 0x138432e84ad005e) (w 0x85432a80570786 0xf443028802809f 0xfb430e8913108a 0x13c4207800b04e6)) (q (w 0x2ad4211862f0cb6 0x1384192801d005e 0x7632a80570786 0x22a4118806f02d1) (w 0x24bc493879b0f96 0x2ad40278423003a 0x1384005802f0c5e 0x103c32a80570786))) (q (q (w 0x14c40a6401d89e2 0x110454b874f009f 0xa143288915100e 0x103c005802f0c0a) (w 0xf0c2708ab50846 0x13c41e8865500ae 0x26b402787f68107 0x8642208a970c0a)) (q (w 0x2c1e880831136 0x2ad421184f1081e 0x195402b83c309c2 0x175c3288a248107) (w 0x1384192865b0106 0x20e32a80570786 0x1b1a04fc64d1449 0x8541e08a9f067e))))) (q (q (q (q (w 0x19343db8009142e 0x20c287809f02b6 0xc9455a865b0846 0x15c1e184e10016) (w 0x2600e84f10caa 0x1384017812f0fa1 0x243168b6a803b 0xdb431f4009805e)) (q (w 0x18c432a800900af 0x20e2fd86268013 0x117204fc6470319 0x19ca056c6751156) (w 0x251c1de414d8ad2 0x20840eb87e282a7 0x77c3f841559032 0x1f6c3f0415983d6))) (q (q (w 0x20a40eb87ea82c7 0x20240f187ea82d3 0x30c051839882f7 0x1cc05781bf038e) (w 0x20d41b78a430e8e 0x30a0bec12d0412 0x267c0c8817105da 0x1d1c03980af02ba)) (q (w 0x4b4104832b163a 0x30e099817d106a 0x26b416484051099 0x2c405280730302) (w 0x6640cf87470522 0x30c1b9810708ce 0x82441a812d0c5a 0x2152058c133140a)))) (q (q (q (w 0x65c1b186a700e6 0x29410481bb0336 0x29410481c08187 0x28142b389ad00e6) (w 0xdcc172832a82bb 0x29ac521807f09c2 0x5f60998209163a 0x65c0be816f0e8d)) (q (w 0x20d40ae86a70332 0x159c4d680a50412 0x55c0c1415d940a 0xedc07d86a702e2) (w 0xdbc224819d0336 0x26b405280c302ba 0x281410488350ace 0x5c40c882488187))) (q (q (w 0x2c44cf81c705e2 0x82441a855b0186 0x4c605780730262 0xb944c680a51619) (w 0x11ac058870b00b2 0x1cc1048a050186 0x20d40988199015e 0xb940cc40598ab6)) (q (w 0x1d1c0458105013a 0x156c061812d0162 0x166104883500b2 0x1ce29b85271359) (w 0x2c02057c4f7091d 0x2f5c46f40b1805e 0x4b62f084228187 0x111429788530e9d))))))) (q (q (q (q (q (q (w 0x4c6139843f0872 0x2c72028c0510379 0x44403e415d8412 0x5f6250831e80fb) (w 0x29720bfc39b1641 0x2c3eb41818736 0x6162e082708307 0x1c8a0c8c1d70cb1)) (q (w 0xd9c01441998bce 0x6560fb81948053 0x108a0cdc1f70b95 0x67e32d819d864e) (w 0x108a0ddc2ef0845 0x8f421141bd85e6 0x70611d8422837f 0x108a0e7c2e30845))) (q (q (w 0xc8c21141d78b9e 0x7fe18a842283c7 0x108a10ac2fd0845 0x22c211422585ce) (w 0x23e04784228117 0x108a048c0910845 0x2042114085810a 0x1d603a84228103)) (q (w 0x108a113c2410845 0x984211423b84be 0x8fe11f8422847b 0x108a044c0890845) (w 0xc7421142418636 0x91613b84228487 0x108a123c27d0845 0x99c504424984f2)))) (q (q (q (w 0x97e13383308497 0x252049c2670125 0x99c197409584ce 0x98e133832884c3) (w 0x2a92133c2670655 0xb2412542718a12 0x9de03185988497 0x183445e83cb0b51)) (q (w 0x197c2f542798e8a 0x25fc07883d10572 0x219c20d427d8ee2 0x9fc54f805b0572) (w 0x2c605888da850b 0xa72146c34d14c9 0x6142f48b330086 0xa46038823114da))) (q (q (w 0x2afa13cc1d704f1 0x7c44e3429d8422 0xa7610a829c854f 0xdc405342b1813a) (w 0x43c0da839f036e 0x960128712814f 0x1af40b68333075a 0x13e423484530dca)) (q (w 0x43e28885770afa 0xaec14f803b01e5 0xeb41d8814b0666 0x1dbc01187190d76) (w 0x34428880eb021e 0x3ae46c8931117e 0x2302079ca0f1291 0x5b6016810f8c5a))))) (q (q (q (q (w 0x22e20dac1ff0771 0x6de01787e70012 0xa5a164c1bd04fd 0x282a166c1bd044a) (w 0x9de2e08a6704ee 0x1b5413b82511149 0x24c407283410692 0x9b207bc9b901ee)) (q (w 0x1cac36a8063008e 0x1be454f8a16808f 0x35407b8231060a 0x15543b94063950e) (w 0x9b609f8b8081ef 0x32213bc4d91625 0x252066c0cd0092 0x3fc098402b8056))) (q (q (w 0xb8e6028b3a81ff 0xb8c56685250135 0x5d406c409b8d32 0x364166862481b3) (w 0x1834604827903ae 0xbc01b41758cda 0x14d41f284b884f3 0x67e03d819e85cb)) (q (w 0x58a132c93304c9 0x89c1874163842a 0x2d4058410b8216 0x70c0e3816f02e2) (w 0x2d62df8a0a8163 0xf7a0b8c345060d 0x37c18341c38e3e 0x28140bc878a838f)))) (q (q (q (w 0x2fca113c55f0a4e 0x28ea173c55f1566 0x75c28f873d0bfa 0x11bc32188b90c1a) (w 0x17f42fa866a85db 0x18340eb851f0e7a 0x9cc1768bf308de 0x3d42888a2a85db)) (q (w 0x26cc3238b1085df 0x13b445882ef0ff2 0xbb4173873d0c6e 0xb9e31a846f116e) (w 0x247a0dfc1bf0491 0x11c431442498c86 0x18ec16342ed8c26 0x75c11d85aa858f))) (q (q (w 0x5c00d813085e3 0x17b431440118022 0x184411285af0c46 0x102200bc1d70476) (w 0x17142fc401b8922 0x86e10d827a85e7 0x184c314808304d1 0x124400840838922)) (q (w 0x16b4095845d04f7 0x4ae3068a6903ae 0x189a17dc5571565 0x2d7400842fd8c02) (w 0x2ca454b8010860f 0x81e2678207152a 0x133c54b875b060d 0x2a6c0278010860f)))))) (q (q (q (q (q (w 0x42027c219152e 0x2ac1ca858d08ca 0x21409840ab89ae 0x1cc02c40198032) (w 0x11bc3fb87b7102a 0x1bf40ef81eb03e6 0x216287879e80b3 0x1f5a184c8bb1269)) (q (w 0x11fc574431583e2 0xc6e2288010862f 0x6c1068b350021 0x6e2ab84db0c96) (w 0xad2059c0b30021 0x1e5c3b587990d76 0xc7e10589e8863b 0x11bc11387270021))) (q (q (w 0xb9e17388c08643 0x42164c1c10591 0x9cc29885230e82 0xc8e2ab8b3909ae) (w 0x84c1df81cf0c11 0xc960908ba2839f 0x442538563043d 0x1bdc22e86290bb2)) (q (w 0xd6c1bc861514e2 0xda400580d70a9a 0x4c206bc36506ce 0xf34008803902ee) (w 0xc1425787fb0452 0x219404582150412 0x1ea43d187b70d2a 0x1d9c33280db11fe)))) (q (q (q (w 0x1fdc01e848d1446 0xd342d388951136 0x15e42908b0f0c8e 0x1f5a01cc5d50c6a) (w 0xe601c81778c8e 0x147c38c80ad0021 0x195c02c846f0f32 0x18343d0889b114e)) (q (w 0x2b202cc5d503ae 0x534008845d02c6 0x162056c46f0a3e 0x224c05640598c8e) (w 0x1643ee87e50b7a 0x1662ea81d70c1a 0x226c347803d1429 0x1641a686470cba))) (q (q (w 0x28bc3c940398072 0xf6202cc635161e 0x226c3398657063a 0x19b406a87a1112a) (w 0x164323860d1142 0xe611685d50072 0xe202cc4291135 0xe646685d506b2)) (q (w 0x2332056c49d0021 0x175401c814d85f6 0x147c16180108073 0x117446681638c1a) (w 0x17542d681d70c1a 0x21f43c740398072 0x13bc3d0868f0cae 0x13b445383591136))))) (q (q (q (q (w 0x91a01cc0390baa 0x87e0eb82250476 0xe646686470071 0x75c112c45d02c5) (w 0x175211dc5ad0c1a 0x168401c82c3829a 0x24a45ed87888073 0x229c0fc87d6863b)) (q (w 0xc9e1048a5283f3 0x1a1414d8b370639 0x19c38c8695145a 0x2ec3cc811b023e) (w 0x19e0ec86570e7e 0xc7600381d90fb1 0x312194c1df07b1 0x17c516432b812a))) (q (q (w 0x19c59b80df0da2 0x7c45bc87190886 0xd2432b87990d76 0x2fe43a1405f854e) (w 0x158c0b98194865f 0x12144c8870482e7 0x1d641ee43318a0e 0x4a44fc80030966)) (q (w 0x3540d28043089e 0x1e6434a871f0d56 0x1e5c3b5878f12fe 0x1d6428683dc8087) (w 0xc0728a350966 0x1e3c4bf87990d2a 0x69c29e86768007 0xdf402186850082)))) (q (q (q (w 0x1dac19887990d96 0x165445080d50f2e 0x104000825a8083 0x636988a10dce) (w 0x12ca020c97b1229 0x8bc181844f07ba 0x19dc05a826b0a7a 0x1e6436e837d0002)) (q (w 0xc0b5878f12fe 0x2cdc38f80d50662 0x195c3cb876b0a0e 0xe40ef89c70696) (w 0xe041c586e70d7e 0x25ec55640019142 0xd642ea40038072 0x1045e880010006))) (q (q (w 0x95c2ca837d0c86 0x1e4c0ef89c68003 0x1040ef884e8087 0xd2411580430b72) (w 0xdf400082570072 0x1e4c06a805e8003 0x152c5e840418072 0x228402085b90006)) (q (w 0x229a001c0390b2a 0x1444d40418c6a 0xc01c85950082 0x19da000c37d0002) (w 0x2264001c66d07b2 0x42ca837d0087 0x165417386da8003 0x17c37987f680bf))))))))) (q (q (q (q (q (q (q (q (w 0x14f42af87bb0022 0x165436d867708de 0x405ac793114e 0x1b6c141800306fa) (w 0x1e42000c37d0b2a 0x2252001c34d0a1e 0x4a62e186f106b2 0x233400080390006)) (q (w 0x9c439d40039136 0x1b9c22386a10b92 0xd3c4bf89510ed6 0x195c4e3878f0f2e) (w 0xe041c5812903be 0x22720b5c8a10072 0xe4c44a8ac309de 0x1e3c3eb81330baa))) (q (q (w 0x19b41ec88150cae 0xafc3678238834b 0x1a8423481a30cf6 0x2bec3b1858f069e) (w 0x4dc15381f1008a 0x1e6436e86bb1142 0x25fc22387970ed6 0x195c3c78951165e)) (q (w 0xe433681a50a1e 0x4001816b0976 0x226c37e80390252 0x2c0c43f83bc8007) (w 0x254410585d5026f 0x9cc32b878f03f2 0x1fdc287865d06fa 0xe4094888f0b4e)))) (q (q (q (w 0x216042878e82d7 0x1d8c35082710c3d 0x68e22381d90c16 0x68c0c1c183111d) (w 0x1aec4bf89510ed6 0x195c3cc878f0f2e 0x4a40d1c8a10072 0x25e20b5c03902d6)) (q (w 0x19b4447881507b2 0x69e15b86f0834b 0x5ac115c66d07b2 0x2334000800306fa) (w 0x115443e40018f26 0x1c72001c50f12a2 0x23ac3e388070ad2 0x20b5c8250fce))) (q (q (w 0x155c0d340018c8e 0x191444c837d0002 0x36c19c40018c8e 0xebc0ef8042845f) (w 0x195c3cc87190f26 0xf62021c6450002 0x19dc141866d016a 0x68e0d1822a816b)) (q (w 0x1bc2115c043111d 0x1dac2bb81cb026e 0x195c3c7879712a2 0x1e4c287853d04e6) (w 0x10c05a81a70456 0xe7c40a40438c8e 0x5ac11a8258826f 0x28d444e83751416))))) (q (q (q (q (w 0x17fc559866b0a0a 0x1b7445082730c6a 0x1e3c3b8897f0d2a 0xeac1a080d5067e) (w 0xe432b87990e32 0x4dc45384ed0002 0x110c56381eb03be 0x1e6438c83af04e6)) (q (w 0xf6400080390cae 0x1c641d7879303be 0x433686570f32 0x1cc3c3416b8086) (w 0x17c17789fb0fee 0x11bc31a8ab30492 0x1ce141803904e6 0x2b6437987bb0fed))) (q (q (w 0x14f42af801100be 0x11bc141866d00e6 0x1ce3c9805f914e 0x1dfa0b5c04302d6) (w 0x66c29c81b908b6 0x41c0b981950516 0xca43db8137102a 0x226c56381df062a)) (q (w 0x72c1a683510fee 0x1e6438c83af0756 0xe4139866d0cae 0x2acc2ea41378cba) (w 0x217c1a382fc832b 0x9cc2b9847d111e 0x159400886710a7a 0x143c0ca8aeb0abe)))) (q (q (q (w 0x40b581370f26 0x148412540438086 0x191c021413789d2 0x28ca021c6450db6) (w 0x1b6c0ef827308ea 0x1e6438c83af0f26 0xa6432280010cae 0x17c05a40018086)) (q (w 0xa8a02fc6450db6 0x195c3c7805f0a1e 0x1b6c3c9805f0346 0x17e02180010c8a) (w 0xa6402f885f111d 0x632380010086 0x155c25a81af0635 0x4a416180008087))) (q (q (w 0xe2000c6fd0072 0x41c160405f8252 0x632380008253 0x15f4245847f0cf5) (w 0x1dec00183a70d42 0x1b9c34186e90e6a 0x25fc223850f165e 0xcfc520400392a2)) (q (w 0x1ce03980b482d7 0x7e4042820b0d25 0x416887f7111e 0xd1433240858cba) (w 0x285c1908894816b 0x147444e88a70fee 0x1e6434a83a504e6 0xe432b878f0ee2)))))) (q (q (q (q (q (w 0x22540948814832b 0x77c18a87f70f6e 0x23f439a848b03d6 0x2cbc24683f51586) (w 0xb74450850f0006 0x1e3c4a882d905a6 0xe32b87970ed6 0x652094c0050305)) (q (w 0x10637e82570082 0x10432280730db5 0xc37e40418c8e 0x195c09b80848007) (w 0x402080030b4e 0x1ce27785d50072 0x17bc31185cd1129 0x227456182310f0a))) (q (q (w 0x183416886570f1e 0xe400080410baa 0xc039812900e6 0x10432280010072) (w 0x1bf402f87930c8e 0x225c2ea814d0c8e 0x20c00840018c8e 0xc8c108855111ba)) (q (w 0xbcc008400385f2 0x157201cc60d14d2 0x1aec531899117f2 0x1dac0ec82710f32) (w 0x1e6403882c50f2e 0x287c266404183b2 0x1bb202fc3ef0822 0x5bc098406d80da)))) (q (q (q (w 0x29403a8081032e 0x1ce10a87fb0a6a 0x1a541ab81c700d9 0xcba036c47f0f32) (w 0x27041fc40758542 0x1344171809b1352 0x1d2041c2730d32 0xe2c38c89510ed6)) (q (w 0x1e643c787970702 0xd340ef865712c2 0x228444a888f102a 0x216323807581aa) (w 0x13d411d8637161e 0x4a62ea87930002 0x5360008637161d 0x1d7436f8203167d))) (q (q (w 0x2bc5fc82bb00da 0xd340f88a3f054e 0x12ec44a888f0fae 0x1e6438c80d50cda) (w 0x254418487970ed6 0x431b86570f1e 0x13d411d814d0c8e 0xa640008b410342)) (q (w 0xbc43068a6f052e 0x1e4c13985d50252 0x2036c00103da 0x2f54403412983da) (w 0x1e820b7c08313b6 0x13d403681838c76 0x1b632380010baa 0xbec26783c907d1))))) (q (q (q (q (w 0x1b6000806d032b 0x1b42e180850299 0xbb2042c0011682 0xbdc559840b04d2) (w 0x2b9c31d808513f6 0x432a84d50842 0x2c2c0bb827300da 0x1cdc14881c2810b)) (q (w 0x2bc06f847f0f2a 0x2de4601805f17f2 0xd340f88a6317b2 0x1aec2e18001095a) (w 0x25443cc86950dba 0xbd43cb876b0f1e 0x254445d822d00da 0x35403682f50f1e))) (q (q (w 0x191c0d2405f9616 0x2be17a80d50082 0x1b405786471141 0x21402f8b0b074a) (w 0x13d42ea405f829a 0x28b202fc00100be 0x37c35d859b1782 0x1e6416c8b3701da)) (q (w 0x195c1538be700ce 0x190c57c406783e2 0x17c3c940858cc6 0x2be31b88f080bf) (w 0x140a02fc05f0251 0x23f44e383af0716 0x1a8c4c884350e0a 0x1e6438c85c304e2)))) (q (q (q (w 0xbd43cb876b17f2 0x29f453480108253 0x2db4098810d0baa 0x17c2678a730fae) (w 0x162a086c6470002 0x5241ed81cb08fa 0x1e643cb86bb0e62 0x1b4086807105ea)) (q (w 0xfbc5548119099e 0x2c2c000805f0dd6 0x17e000805f0792 0x1d2036c109064d) (w 0x1d6323889b0306 0x17c2b485570002 0x1752086c14d081e 0x43608681778476))) (q (q (w 0x25443b582a10e85 0x1e5c1c583810e32 0x195c4b087990f1e 0x2c243fc4183869a) (w 0x4340f641838306 0x191c1ec410d8002 0x68e0f8831c8337 0x18ec19f876d116d)) (q (w 0x4a40c187b900da 0x14142bd84890896 0x14f43cb876b0aee 0x195c3c789510612) (w 0x4431b810d0b86 0x402f85650abe 0xd3447e89c680db 0x205c03687d88253))))))) (q (q (q (q (q (q (w 0x1c143bd82810252 0x112c2b483090dbe 0x15942af80110c6e 0x1e3c4a880d50002) (w 0x15dc284857b08fe 0x170c32b87970ed6 0x53402f853d021a 0x11842398a8480db)) (q (w 0x42410584b90dfe 0x13543ce812984e6 0x15942af80110002 0x15ec23e8b09081e) (w 0x1e5c3b585770a0a 0x14f408685c30cae 0x60405b418380be 0x69605280c9019a))) (q (q (w 0x1f343d882ff041e 0x11f4244806d0306 0x15a429e857b1612 0x17c2b2855f0022) (w 0x170c32b87970ed6 0x1dfa036c14d021a 0xce44ac828b09f6 0x128405285350212)) (q (w 0x74c0ef87b90ff2 0x60e0e580111196 0xd343b6863b1045 0x1e29e8183000e) (w 0x1c0aac1550fb1 0x42456d8128800f 0x17bc27f41298a6a 0x183431d8627100a)))) (q (q (q (w 0x74c3fb8651100e 0x170c32b878f0002 0x7a425082ff0336 0x433684d50252) (w 0x15942af80110ad2 0x60e086840f00be 0x1f3425082ff0349 0x1f3c46581d30f62)) (q (w 0x1b40e580070306 0x1e3c3cb876b029a 0x155c29e866d0cae 0x18dc08685c30ad2) (w 0x17c2b2855f0022 0x1e00081ed0002 0x2282036c2911045 0x1b2020c0410242))) (q (q (w 0x18ec0a68041104e 0x2f645318b7901be 0x35402f85690002 0x1e6434a86dd0d76) (w 0x1c32b878f12a2 0x25ba020c10d0b86 0x14d4066832b0056 0x128417f817d014a)) (q (w 0x7640d187b50fe2 0x4fc00881cb03ca 0x10431d80048057 0x1e5c3b58af10056) (w 0x19b425d80070cae 0x157c2b2853d0002 0x170c207805f0ad2 0x17c2ab8793021a))))) (q (q (q (q (w 0xae31b87ec800f 0x106096809113d9 0xae01588f109aa 0x11840ba84c30b51) (w 0x1f408484b908b2 0x15942af80110a6a 0x9cc30681d709aa 0x15a42ab807480db)) (q (w 0x157c00884d50082 0x106000805f0aca 0x126421283fd0565 0x1f7409684d107c2) (w 0x431b802b0082 0x17c2b2855f0022 0x1d7a015c177000e 0x23a41e68231106e))) (q (q (w 0x14d408482e50972 0x8c44f74041869a 0x43658487fc80eb 0x157c008853d0082) (w 0x1354003805f0aca 0x18ec3b040418002 0x4457804102eb 0x2c1a020c14d000e)) (q (w 0x12642ea814d87fa 0x4426a804107c2 0x402f85650abe 0x12640a682b28083) (w 0x1c3ee83e109a2 0x17c2b2855f0022 0xae01580410002 0x1c478843116d5)))) (q (q (q (w 0x157c008802b0c6e 0x9cc000805f0aca 0x14f4094810c8083 0x17c2b2855f0022) (w 0x43600084d5000e 0x10408684310ba9 0x15942af80110056 0xaca020c27300be)) (q (w 0x1043ee802b0862 0x15942af8011000e 0x205a015c27300be 0x1060ac87f903a6) (w 0x43638481df115d 0x434268842d02a9 0x4a43fe40418082 0x1c336870903a6))) (q (q (w 0x15942af801109aa 0x3fa086c00100be 0x130c062815f0142 0x23424d842707fe) (w 0x4341f0842d03d2 0x442b4800109aa 0x72c02f85650abe 0x109c02581308143)) (q (w 0x20c219807d0992 0xf843d887cd0936 0x1f740ee81d309a2 0xac02080a10f9e) (w 0x15a42ab80010cda 0x17c2b2855f0022 0xae00081ed000e 0x10ba020c0071615)))))) (q (q (q (q (q (w 0x36c05d805b025a 0x15ec282847d0972 0x195c3cb876b0aee 0xf84268802b0a7a) (w 0x17c2b2855f0022 0x40c069404b8002 0x14c044845b07d6 0xff4390842b084a)) (q (w 0x14e13983e109a2 0x18ec163816f0849 0x12c2d880530932 0x104268863707c2) (w 0x15942af80110002 0x106015813f00be 0x4033834d015d 0x22bc0ba88ed118a))) (q (q (w 0xac003866d0e12 0x2c3a025c00100be 0x1c842648083010a 0x12e406d873f0232) (w 0x1e5c3b585770a0a 0x4fc003853d0cae 0xf8431b84d10056 0x44020804b00a7)) (q (w 0x402f85650abe 0x18ec0a6882c80cf 0x13441f080670932 0x4400080410096) (w 0x12e02f85650abe 0x189c300885f0ce9 0x190c475860d1606 0x1e5c3b5857b08fa)))) (q (q (q (w 0x157c008853d0cae 0x12c02f80070aca 0x104000817504e6 0x157c008805300cf) (w 0x14e000805f0aca 0x14c218863b1059 0x4025804100ce 0x17c2b2855f0022)) (q (w 0x126c34e404184e6 0x14d404189df0206 0x1fc43da84d107c2 0x7940f781d90e12) (w 0x157c00885690cda 0x7b2025c2730aca 0x4015804b0082 0x1b82015c00700be))) (q (q (w 0xf842688499029a 0x155c003802b11ce 0x17c2b2855f0022 0xae42d80078002) (w 0x7dc3fd80b30195 0x42025c2150083 0x1fec0208053892a 0x1dac15a405f842a)) (q (w 0x19e38a87170d02 0x274051839f0161 0x1a5414d408384e6 0x7dc02f40858e32) (w 0x1924454405f80b6 0x5c0c640a1913e 0x1e041e889b306c6 0xc84113892311de))))) (q (q (q (q (w 0x193449e863508de 0x9cc31683a5114a 0x52c02f87c8802f 0x1844495405f9796) (w 0x26cc2da83630bea 0x89c49187810bfa 0x9cc2d8863508de 0xe9400b88a5115a)) (q (w 0x229419088ac802f 0x9cc00b88ef074a 0x20c402587c8802f 0x18b400b404b8ae2) (w 0x192449e40178d8a 0x5e3168016815f 0x275a058c3891149 0x2682059c0e90696))) (q (q (w 0x18b400b88090a22 0x49c0bc807c802f 0x2d5417884c70746 0x2d04269806d056e) (w 0xe9438384bb0fd6 0x33a036c9011012 0x11ec2cd40bb87ce 0x264439b80bb0236)) (q (w 0x1c5438b86810ed6 0x2ee0f8834d147e 0x26c0e289df0f01 0x9cc268803115ca) (w 0x3161c388a48063 0x23bc46c89310176 0x16442c9846c8197 0xc4c4f984bd0e6e)))) (q (q (q (w 0x1cb43b58245049e 0x1c5438b8229129a 0xd342608bff0e22 0xada067c1f10632) (w 0x229419680cf06fa 0x24ec46c8931074a 0x18ec49181d7027e 0x20a42b48a6f059a)) (q (w 0x23bc383860d0196 0x141449e806d0062 0x143c48085090a26 0x5c49d85171012) (w 0x7d448b406d84e6 0x1fac26981090266 0x2b2409840cb8976 0x302423c8bfd00fa))) (q (q (w 0x1fac26981090266 0x8cc036407d8976 0x36c4eb88a480db 0x2b9404d878113be) (w 0x134401f81df127a 0x194401e403f84e6 0x18c431f8631007b 0x143c0368017019f)) (q (w 0x8fc019859c81a7 0x24b2019c1bd0bf6 0x34c318802f007a 0x248a00bc01700da) (w 0x2294092806d8c76 0x3fe477893101a7 0xd340ef80c50759 0x20a403e80ca818b)))))))) (q (q (q (q (q (q (w 0x248c3b68713018a 0x32e1a680ff0c76 0x20a457f87210e0d 0x32c2688b3b007e) (w 0xfe1a689011012 0x32e23088410525 0xfa07fc6491209 0x19742878517019e)) (q (w 0x1b201fc0170a0a 0x18dc49d406d8b82 0x40e1398320819f 0x22445dd410d90ba) (w 0xfc0678900824b 0x303403188ee829b 0x5c1d2810d1276 0x1444404803f1276))) (q (q (w 0x26e45dd4017829a 0x536316892c821b 0x55600b802f007e 0x5c0aa862d16cd) (w 0x4ec3f24017807e 0xecc220403f87f6 0x2f0c0acc0ad02ab 0x18c402b416f84ee)) (q (w 0x5d61a6854480af 0x9e201fc34d007d 0x1fd401f4177802e 0x1f3c2ed87b4807f) (w 0x5e41c78a7a82f3 0xfe1a6803f0462 0x16dc11880f112bd 0x24bc49387cb0fde)))) (q (q (q (w 0x2a642c681cb007e 0x12740a88b730b06 0x18bc13b81550022 0x136401785050976) (w 0x2094078813a807f 0xfc273413b8fce 0x5dc02b80170c5a 0xfe0bb850502de)) (q (w 0x21441a686490275 0x4424e8b731532 0x1364017827702aa 0xb8436081308277) (w 0x4c2043c091010e 0x5940b38135020a 0x674043801d0032 0x136401f813b041a))) (q (q (w 0x15c31684e702ee 0x3fa00ec0170a0a 0x554008849d16e6 0x18fc47b84d904ee) (w 0x1eb40ac403f8c62 0x15e26c85570b06 0x20340178649100d 0x6b428280570a36)) (q (w 0x5c282803f04f2 0xfe119801d803a 0x21e49e85570329 0x3dc3fd81691015) (w 0x2c1410882150ab2 0x1fac07882e90f92 0x24f417d87068123 0x7400b8919007e))))) (q (q (q (q (w 0x12fc60580ac802f 0x15644e481330b0a 0x3da00ec20d09b6 0xfe3528587093a) (w 0x55c05b828b0671 0x2943fd80cd0192 0xbe41178174815b 0x2f3a05bc3a505a2)) (q (w 0x29405b80cd015a 0x2b649d8829074a 0x38c2e28ab10125 0x57c3af892b1246) (w 0x36c32486071362 0xb743a581130e26 0x2b43e481db0cf2 0x2a424e838f024e))) (q (q (w 0x15542ab80f7127a 0xd3400e88290a7a 0x136c106803f1276 0x24e26d820d0b0e) (w 0x6c2054c2d10751 0x128c24e801114d2 0x196a056cb731072 0x23ea05bc07b03c6)) (q (w 0xc32066c92d0a1e 0xf406640e386a6 0xfcc03b403d805e 0x18c401e407787e2) (w 0xf601780370c5a 0x30c3e440cd8466 0x1bcc56f89fa8187 0x24f407bc2730f0e)))) (q (q (q (w 0x24042888809019a 0x22fc48c85050c6e 0x52207fc03d002e 0x65a030c06113e6) (w 0x2f7404e835d0a02 0x36088800d041e 0x33449e823b0e0d 0x27601e8017117e)) (q (w 0x19441dc81371255 0xbdc1b588a504c2 0x2292082c27313f6 0x24c4082892304aa) (w 0x20a401888ef0fd6 0x18ec4804105907a 0x1dc34d41118a1e 0xa3c4fb876f023e))) (q (q (w 0x3b40ec80710af6 0x8c412a877d01be 0x236449881111246 0x23bc03885090a26) (w 0x141428789010062 0x22fc41e882903b2 0x1de28b8809002e 0x29406480490129)) (q (w 0x83c17f800d02fa 0x1dc23e84890f92 0x20f4082853d15be 0xc44778017117e) (w 0x145c40487eb013a 0x143c48080cd127a 0x141448c80ff1276 0x2c0c22e400d807a)))))) (q (q (q (q (w 0x16ec495860d02c6 0xc4477800d0b62 0x2024066893d013a 0x24ec28785171202) (w 0xf448c88bf01fe 0x3613980170a0a 0x1a7a01ec1151149 0x4ac383404987a6)) (q (w 0x5c45f800d10ba 0x163428d866880ef 0xf2426b84a31202 0x25601e893b0a0a) (w 0x9a411884010559 0xf1c31d85811246 0xf449d87eb1256 0x2c4c05683071012))) (q (q (w 0xf54013409d899e 0x46c08f867d012e 0x1acc36a86f90282 0x248c118876d151a) (w 0x167c31d864d00da 0x72c49e87c9013a 0xc1c056826f1052 0xd5448084cf040e)) (q (w 0x1414404851b01d2 0x1c401e893b11b2 0x22fc04a88ef00ee 0x9e3f5800d002e) (w 0x1b6139826105d5 0x94c16a859b0e71 0x10641f88b15134a 0x1cbc07181710092)))) (q (q (q (w 0x19bc35986b71362 0x1f24036882903aa 0x14141008b3d08fa 0x3c403888d91262) (w 0x240428c850b0fd6 0x24ec0138213060e 0x23bc03b85bb007a 0x3400b88bf012a)) (q (w 0x1242ab80ae8093 0x2172024c00d1256 0x224449185790072 0x1fac10983071202) (w 0x1dc013804911de 0x3400b88bf012a 0xe65cd87de804f 0x23e41aa82311779))) (q (q (w 0x20cc0e5862f0ffe 0x9bc05b802d081e 0x18b436b80390356 0x12742c682130c62) (w 0x136413b81550022 0x1262828027001a 0xe4024851b0b8d 0x103c318862d0dae)) (q (w 0x18bc05b802d0426 0x554008849d0b1a 0x9c26c850504ee 0x10744614039801a) (w 0x9c01780570072 0x3600b8505001a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497145),(1,42374172972746327403024976074647937065),(2,8412152194057900466201),(3,17114521721),(4,16711688345),(5,12953264180),(6,968357490822193205),(7,5172628524015820398903995317010484),(8,14631420108),(9,5172529480954918044955637892317236),(10,9408956501155772989560),(11,968339896823980085),(12,84122438541352),(13,5172638440232512420829926620635289),(14,8302025743295491317913),(16,8296317647994327530687072294838290),(17,13023815693936053395461),(18,1445708812404367385),(20,547232368628052524075070922804),(21,1761401),(22,16711688264),(23,2040039),(24,631424381553895830670951030904),(25,70126147101307335890804776),(26,1139534415212847257),(27,15436873824),(30,1139547060267655288),(31,626472621581244269956793892984),(32,65894131807252909323853960),(33,1148557008301654231),(34,10330559509787811454981),(35,125732122491488924701327367),(37,614084153359024889931694931984),(38,126455515504777),(39,8302007728899263537305),(40,113262516691087),(41,119860794851473),(42,9408812373319756275844),(44,67705454271614328515248181),(47,3122441924126960987786137181722728853816942612),(48,8052809881137044397161287738605572),(49,614054530986762204219399643177),(51,794789545334485120562950823961),(53,123709756268701),(57,527424420087501509101635117096),(58,4612140935319623376925),(60,17047535718),(61,16712015912),(62,614088082884690667022253490200),(64,79723788017704),(65,5172564142671518223296825515942008),(66,15975173130948329078804),(67,9150598488687891169400),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,25579100035155912076451119256542970342274922618920),(73,41210631956251816527201770136832221225),(76,24483625863555102978187268),(77,631415616694129672019758039197),(79,16644882487),(80,17047535670),(83,631407152220891777286089515060),(84,53498103757207935801098269),(85,8744770119065946103968),(86,1148541614803321047),(88,614056647307832725481239871508),(89,19647073949294206656946201),(90,1711436584052023349),(91,136903694753832),(93,1393940870750453478199875775019644083323002905),(95,1441187618040832017),(96,1531345376119529545),(97,5030394144708429722278157502062612),(98,792356583155685986657620107295),(99,515042602433362833698198765704),(101,38551831126575079291815588825907142688),(103,136353737048184),(105,337595501216557067246784185631159496286233),(106,67),(107,5172588913865048104683166642749492),(108,842259452048605331),(112,15089819494548301324294),(113,11363757328498583478292),(117,22655416413519708907631435691055055124420672806925),(119,1148538315798208669),(121,3579051189256885346329),(123,631425893744210536182265913464),(124,2398355975300804935697),(126,84122639949876),(128,968361341596360756),(129,9408979006508586500253),(131,86321931657268),(133,6936804518167793008680),(134,626472617706819949902139039764),(135,136902083575872),(139,17047683198),(142,9335169515514481582200),(145,4611924725152235003912),(146,626472617706819949902139039769),(147,9150553418602596302968),(148,631414709889039453461983502489),(149,1148544913673560104),(150,15638011944),(152,9798992004),(155,1148544913941979177),(156,10330613570575056158737),(158,10367633169960086642720),(161,227806659411078104409348145160),(162,10330559516384881221654),(166,136904633712742),(169,77076142290418560287391904),(173,30528956027997586175893521),(174,6789108968389319204997),(181,71333117390389973095686205),(182,136897519747136),(184,1387177408666705940),(185,631415614701629079690111230004),(189,9150287705672744706081),(191,1148524020469530799),(192,17114341551),(194,89464237222577361268318233),(195,17614096561584327188257083269163991089),(196,309501634506863773921598185480),(200,11806208971389683359769),(201,7637744768021773295756),(204,32946918338680239438708780),(207,136903694426152),(212,140203236450463),(216,9408875425917187055816),(217,2031743),(218,7121298999746991915048),(219,136896043286552),(221,106114751766568),(222,11879686184),(223,70124191570776442023223336),(224,95118829191208),(228,12544348975607361216585),(231,68009198652320438107217960),(232,11806208974138932191261),(235,15638257704),(241,136902151184424),(246,1744948),(253,1013431975707664541),(254,6789117975588439728263),(255,106115287646248),(258,1013431976714297489),(259,1013428127954116767),(266,11879456808),(267,1148541614467260561),(269,77077322904561673210830900),(271,1040432680737505320),(272,15089819494550180372486),(273,16711352344),(274,9408911461862038233264),(275,9408979008708549279901),(281,16644038776),(283,881501563393400291938766487556),(285,1148544913002471464),(286,127004801294376),(287,125905692565544),(288,101715093651496),(289,136901613223976),(290,8560118009300832780328),(291,8560118009300832550952),(294,1878069770600488980),(296,2150098843603716459575852614696964),(302,240188176051467677345383653396),(303,1116998273120534569),(304,1116994422614433833),(305,864792843481686057),(306,1035946675980845223),(307,1116998273119723561),(308,9150634525732254580777),(310,614065412020146542477396090902),(313,163),(314,2081016),(317,123709689569484),(318,1032479775496354295908254785561),(319,8560118009300698333224),(322,38824794879627280103624703397362798814687394299944),(323,980563370873363775201135149088),(324,105016045478050),(326,38388006873149807222235168),(330,15033172055),(331,102266259734690),(333,96725429056282854917668884),(334,8301741978034784763944),(337,1878069770264682541),(338,2535563669436711720926666868187157),(340,37782658398028115235643424),(341,10330469445491778330632),(344,8301741978034516303912),(346,7140101458947501073167453675315225),(347,140203236507838),(348,13134568225872584286281),(350,9187455935386055524416),(356,8560118007649551155240),(359,1265562078530674713),(365,25692072022796618007052313),(367,32038674262801896899411984),(373,869295894025199773),(376,15503581224),(381,140203236532439),(384,9298276022415904407605),(387,123709488275616),(389,563000534513197081),(391,846777896022474804),(392,257515709381282286892631638024),(395,12986944727638216351775),(399,65289115531151080688779397),(401,1148541614467653789),(402,84628386424210550335725593),(407,479138343962291096286975437379767795712031),(408,8215247431306696700396243467370527),(410,1148554258851373176),(428,140203236450505),(431,37782510914143669815861273),(432,851275997957562420),(434,106115557072948),(435,106115556941876),(443,11806353092076122742801),(449,2576128492272046993798201755557932),(452,38385793119740276307656724),(454,11806488200064071442464),(464,15436283928),(468,25692072022792769380810781),(474,1010191112170186327141122588703),(477,136903559659575),(482,11806353092076257116189),(484,123709488275657),(487,18740379517029239962648584),(491,869299194304913553),(497,990909029500002437),(502,9408875429215721939144),(507,6653437518339196800118881595760708),(521,9298199461219823001693),(523,12987079838376689000465),(527,136902083600448),(538,15053020595190753755202),(539,63144820480370397701593152072028954656),(541,17114579007),(542,12581422609389813669961),(555,1878069767647240212),(558,130857454641328),(559,11363577191111498047513),(561,2150098845719631791801134525636612),(567,17114521807),(570,1148536114023514271),(582,15385147560759206092853),(585,1062976521022079152),(587,74961702819324609671962744),(591,96725429056282854917644313),(594,70125999545369695016329352),(600,227806659595640129534912806932),(608,11806479192865823432736),(610,37782068079683264107937804),(617,977398225181523992),(626,828757449729155124),(627,138555176222816),(629,9150292209824074612856),(630,2072628),(631,1876020),(638,8322482228),(643,12986944727088862855199),(650,12986944719391476154397),(654,1387155418836803613),(655,140203706245335),(660,136903425425463),(661,29319845655362828647956497),(678,9408708773485896532020),(681,564564738362135384879714967593),(688,968358592548855860),(693,11400650843037771669577),(694,77075551877505264414498868),(703,4685909879623765975069),(715,1040449725315408022),(721,12987070831176628543513),(722,11806479192864883712025),(723,68725181423645),(726,12953460776),(744,8264825944947502260245),(745,702645110458195989),(746,1884281),(753,3578961113414436593686),(754,9408974512256620175567),(760,139653278392420),(761,37782658519626953905217568),(763,9150485859658302169097),(769,9334975841486903722141),(780,9408812373322373521543),(799,116556286443604),(807,2039860),(819,563009332753899549),(823,693321382779867144933582512148),(828,11806208975237504294929),(831,154487558414404),(836,1842008532686258180),(837,229254349103172),(838,229252201357332),(839,1026930671908069430),(842,3547445),(843,4612100385331395133472),(844,1148536116775346377),(849,11806479192865621934111),(852,563003284097843229),(854,212945636025492529259076435972),(855,3514653),(858,122408425186410819356295234),(860,3514649),(861,3547417),(865,27807507699133690547486740),(866,139104864895060),(868,10330316306611035054088),(876,3481897),(877,1753174),(881,1783483730447679532),(887,99135754568056224505602065),(895,544758907139040309621623595156),(896,16643981415),(897,3547447),(899,16644882552),(902,77078356115897780874264733),(908,3547457),(909,1531274456545304595),(912,1040449725718405270),(914,105565935476894),(918,3449161),(919,3481929),(921,1878056576125411401),(932,11806479192864682352657),(934,229254349103124),(937,9150287705672744869909),(939,1753143),(943,1387164214594281513),(946,7674714813513627435144),(950,1878056573977665577),(956,31133566511757490439618580),(960,1117012568181407864),(961,59542991199769006644076564),(975,229256563753020),(1001,833231906056503320),(1021,7563957791726800871560),(1031,99135643833552435346219033),(1054,140202162528415),(1069,2080889),(1070,17047683192),(1081,77077212197062438848536726),(1094,4612122911576070422557),(1096,3726625148993387438105),(1110,139654620708919),(1124,102762421323924269040902169),(1127,2031830),(1128,1265562078530797588),(1129,38386973855492673059938324),(1130,250091696365773224897927086088),(1131,13134550210373489336356),(1133,1116972980930379896),(1151,12986944727637813633041),(1163,569517707998534876020811677844),(1168,96718751479049958212427805),(1180,12885745728),(1184,2892057),(1185,240188780772654411993527296020),(1187,1148524020670759074),(1188,1387155418501259289),(1190,3383607),(1192,3416445),(1193,194072191664188),(1198,1148536666664984729),(1201,15436611648),(1203,9150310206077084893214),(1204,869298094524833937),(1208,257520848017014461657402974216),(1209,169882935853116),(1210,1148536666664984726),(1213,17114652862),(1215,3416405),(1217,37782658542155949306093600),(1219,67102393472023290916814995),(1227,9408879932814342496418),(1230,99135754595081671299113028),(1232,16979525716),(1234,262470492037476332793191841836),(1240,3416373),(1241,139101979771037),(1243,1535774206540029981),(1244,3726625148993387438100),(1246,10330505479785952755729),(1249,3514709),(1252,1013428126947205273),(1257,7121289990347775271057),(1259,19647258425753687946420244),(1260,563000534983155732),(1262,999917878961758355),(1265,1589824000480419869),(1266,17047388244),(1269,1000352269719158943043914375200),(1273,14647012062339038109700),(1274,2398355975300804952081),(1277,1148539963723579554),(1281,29319845655362830996938769),(1282,1139531116677685405),(1286,8412616123095850721344),(1291,13134536690777708732457),(1294,9150287690829337894965),(1297,563000535318700052),(1299,4612100396326712680473),(1303,4612122914324849532953),(1308,462799306878925532512718438117670727499780),(1316,29319845686869884097691656),(1317,8302034752697594519705),(1318,139654889177143),(1323,154487558414356),(1325,176480005619772),(1329,10330505466592283009046),(1331,89464237222577360865640456),(1339,1148554809278390472),(1342,1040455223477985487),(1346,869298643609600157),(1350,11363757328497979400217),(1351,37782658488106155097006109),(1353,11806479192864413949969),(1359,3481957),(1373,17114194079),(1374,1148541614534877334),(1378,11806208971389616332832),(1381,3925101313739088702876491449669232917922283552),(1383,140203236335814),(1386,1531277205727518788),(1387,12987079838376621940768),(1394,1148536666665377993),(1400,12986944728737324933137),(1403,4612140932572992053308),(1407,9150553421901131186296),(1409,1148544911525945506),(1423,1396146124343336982),(1425,1062977070509400240),(1427,12544240884268099248148),(1430,1148541614467653792),(1438,1013431976714281105),(1440,1148536116774953113),(1441,8302007728900203028615),(1448,11363757346092111798297),(1450,1148544913069760719),(1460,1387177410411536413),(1463,11806208974138932191257),(1470,9150598491985956544632),(1476,631419546145666184945985667229),(1477,16643981399),(1478,106390084249001693230407705),(1480,9150233644879191466009),(1483,1884247),(1492,3394583751268568899604),(1495,136902688047257),(1496,30528956037008634526957641),(1500,1878056573507805204),(1501,139104864895076),(1506,74959046177398833338679416),(1510,10330469431197724491796),(1513,8486204891529061244949),(1524,8194885799887723414043628885344281),(1526,102762421323924269041098781),(1530,15053466460350761779266),(1532,12987070831176427577376),(1543,15385147562958632165449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x144440480f710b9 0x22fc282893b1342 0x1c82013c919002e 0x22b201cc3e3024e) (w 0xe437f8a850302 0x82c45286511256 0x240440484d30212 0x2464013850f0a2e)) (q (w 0x3409f85050976 0x9e1398017117e 0x86428d83071201 0x22fc00680351276) (w 0x13a01cc027002e 0xe4404804989b6 0x3400b88bf004e 0x6dc0048938804f))) (q (q (w 0x5c006813f004e 0x4fc49c81b6801b 0x8ec42e40178012 0x22b201cc707004f) (w 0x1224524404f907a 0x15e47787c90bee 0x42036c089037d 0xc434c809b0a6a)) (q (w 0x28e2018c27309a2 0x8e3b3802312fe 0x3431b89d91275 0x202407488bf0696) (w 0x3ac0c740778fd6 0x48437d86af0316 0x1dc480826d0a3a 0x22fc1a581f1001a)))) (q (q (q (w 0x1de3f5880901d2 0xf142bb85150705 0x26c438b876f093e 0x7c435986b90d76) (w 0x34436140898696 0xec03480958d5a 0x15fc0448bcd0296 0x226074834b03e2)) (q (w 0x25e3598457019d 0x236400684bb0129 0x145418b83b4812b 0x118c1e2409b8aee) (w 0x26c3b78719010a 0x1a404a811b0d12 0x25c5e6814b0076 0x7c446c8931001a))) (q (q (w 0xee45f80e90696 0xb6c49e853d0875 0x3425d80890aee 0x278c0f888d91262) (w 0x1dc01d89010696 0x1fac01c88bf1012 0x17a01dc8ef1232 0x275c359882901de)) (q (w 0x15f202fc34d0d1a 0x1c5c3b78577086e 0x1acc35c86bb12a2 0x2bfc041819280ef) (w 0x10403980810022 0x10610a80ef03ee 0x20a41c385410175 0x1f2429e847d0082))))) (q (q (q (q (w 0x23fc2bb857d17f2 0x7c446c8931001a 0x36c4a986371276 0x18dc49d834d00be) (w 0x7c4006864d127a 0x1c32020c919117e 0x1e042fe89b30942 0x193449e846f044e)) (q (w 0x3c451780571276 0x7c400680411202 0x9cc4778919117e 0x1fac01c803b114a) (w 0x4644ba893c8077 0xd2c26885e30712 0x7c4059882901d2 0x1045d489008083))) (q (q (w 0x229407488bf001a 0x17e018885c8083 0x2fa2039c0411012 0x105c22686b5030e) (w 0x12dc2bb857d15ae 0x1c5c3b7829b08be 0x1ae435d89b112fe 0x20607881f10d66)) (q (w 0x1c6404286b517d1 0x15f43aa8487017a 0x1ab4011871b0aee 0x5140a5805d00ca) (w 0x684502804b0102 0x2364498800d0976 0x24ec078840f03e2 0x20a2011c64d145e)))) (q (q (q (w 0x40c49e802311a6 0x24040788a2f1276 0x22fc0f8800d00e6 0x1fac01d80411012) (w 0x2a32011c0391232 0x18dc49d835512e6 0x202431d89230462 0xe601187eb001a)) (q (w 0x2fe44d281850331 0x1dbc07181710cc2 0x1aec4d889510db2 0x14fc2a386b30d6e) (w 0xee03889430296 0x12e139826113a5 0xf0202ec83d10b9 0x24f44fd836b04c2))) (q (q (w 0xec17f820f0a7a 0x20a40ec80571286 0x23bc31b893b00ba 0x1fac46c8931001a) (w 0x9cc01c80231232 0xee01c88bf00be 0x1c40a58077019d 0x7c446c800d11de)) (q (w 0x229414680ce80af 0x17c02b4065801a 0x8c48c87eb0076 0x13c45f403b8072) (w 0xe441e7404f914a 0x1dbc05a832f04a2 0x1acc35d89510546 0x37c076812114c6)))))) (q (q (q (q (q (w 0x24ec45281d900e2 0x23bc02788290c6e 0x17c46c8931001a 0x34c49d40579232) (w 0x17e47789310c6e 0x24f2039c6a313d5 0x7c402f803100ca 0x1fac01c803b00ae)) (q (w 0x19ba018c0231232 0x79401cc0f114ae 0x12c06189228077 0x3c4079833f0c6a) (w 0x24642d3893b117e 0xc448080230fd6 0x15e19288a48097 0x18d44918bb90d66))) (q (q (w 0x24ec078804b1052 0x8c3f589190b4e 0x102025c0311202 0x3401d804b074a) (w 0xc448089190046 0xb3c02b403b8fd6 0x2464006804f1052 0x1063f580311202)) (q (w 0x24f201cc1f10071 0x12e1d281030162 0x13e078800d0e99 0x51437189f31149) (w 0x1c4c359838d008a 0x40c49e88d91262 0x12c1a08349074a 0x28bc49d800d0072)))) (q (q (q (w 0x10402780f103e2 0xc4480803b1012 0x8e01189190fd6 0xc63e485f70d91) (w 0x3c445281210961 0x9cc4a340398fd6 0x10613982968077 0x27ea022c27306c1)) (q (w 0x9cc2a6404b84e6 0x15e1398b02809f 0x2e2202fc2730ad9 0x9cc301406584e6) (w 0x206139828880ef 0xbaa02ac27300a9 0x9cc4cb408384e6 0x2261398474810b))) (q (q (w 0x54a014c2730051 0x9cc009409584e6 0x25e13981ce8027 0x86a04dc27301ad) (w 0x9cc053409d84e6 0x29e1398172814b 0x24ec006830b1011 0x1fac01188bf007a)) (q (w 0x51c02d829c815f 0x20a401881210146 0x24f441e8095059e 0x3c44ec833f0c9a) (w 0x2bc10983071202 0x8c01e893b001a 0x22943f588bf0b5a 0xf4333893a8063))))) (q (q (q (q (w 0x20242f783c91202 0x4b459180ab0426 0x22fc01884a30b5a 0x62440440318046) (w 0xc1c41481cb0426 0xf449d87eb040e 0x24aa055c023117e 0x17bc25482ff0926)) (q (w 0x48c33387c90c92 0x20f4041893d1012 0x224401c89231052 0x229413080ab1202) (w 0x22fc01e893b001a 0x1fac01880710046 0x84c24b403191de 0x8c45f8031015e))) (q (q (w 0xe651389008063 0x20e0118233010d 0x3431a893b0072 0x2322043c0310fd6) (w 0x2ae3f588ef136e 0x248c05580831201 0xc40068809010e 0xf4446880908107)) (q (w 0x3431b890101e2 0x24601880230fd6 0x133c29680ad10b9 0xe649d80390046) (w 0x20c04389230122 0x23bc3f58031001a 0x18dc0928900810f 0xe404388ef0fd6)))) (q (q (q (w 0x1fac018800d0106 0x20e511893a8073 0xe426b804310b9 0x240407880830046) (w 0x8c01880390792 0x22b2011c00d0fd6 0x432018c8bf0476 0x23bc40486c501ea)) (q (w 0x18ec03a89228073 0x1d649d89191012 0x24ec03a85a71201 0x229438380310072) (w 0x287448040319012 0xd449d8219060e 0xc645f80230062 0x117201ac47f1339))) (q (q (w 0x240400a837d0152 0x22b431b860d12f6 0x202448c81eb0e0e 0xe1c35440398062) (w 0x24f40118b411052 0x202448c893b0c9a 0xe601880390602 0x1d638381d7114a)) (q (w 0x24045a081d11051 0x1c4c490893d17da 0x1d7c37d89b11386 0x3401c85c51246) (w 0x20241a588ef0046 0xc403a87071232 0xbec42e4031914a 0x2172018c0310e0e))))))) (q (q (q (q (q (q (w 0x1c1c01cc3fd159e 0x3ec00c40318062 0xc7a03ac16502c2 0x1d409781270032) (w 0x1d601180310416 0x21e237811d01ed 0x281455d80770f01 0x57446d407788de)) (q (w 0x1c4c039409183fa 0x1ce1a681df0f3e 0x24ec0af80db1445 0x21cc4ee80770032) (w 0x340fa81330ad2 0x1d200cc0310046 0x22fc011813f0fa6 0x1de26d8b4280eb))) (q (q (w 0x1dc5be803f0105 0x340af80db09d6 0x8c018820d09b6 0xfe299803e80ef) (w 0x22c158812700ed 0x3414681db0f92 0xfc49d8075114a 0xc401184db041a)) (q (w 0x9c45f403f927a 0x6a442e40278e0e 0x20422e40758e0e 0x18344bd80151366) (w 0x123438984c0802b 0xe1c45680151276 0x240403a882903be 0x9c0eb803109aa)))) (q (q (q (w 0x1c1c01188a51232 0x77c1c3869680eb 0x6449d8829069a 0x3403a885d002a) (w 0x246401381d70062 0x18c00ac707114a 0x24045dd801991de 0x9e02e88bf0c6e)) (q (w 0x261a031c13f00f9 0x24f40488569026e 0x7d4383864d04ce 0x229401181330062) (w 0x280c49180db0f92 0x18c48080191446 0x22fc013893b069a 0xc4011800d00ba))) (q (q (w 0x5448c88ef0e0e 0xc4043885c804f 0x4a428f878080bb 0x22b426a860d16aa) (w 0x8c0188707114a 0x18341124063917e 0x11f43b2407580ae 0x299c1fb80a300b6)) (q (w 0xa9418b8729012a 0x11c11087c9067e 0xc1436a872b0ece 0x1ccc4dc815b0ad6) (w 0x1714491823107a2 0x24f402b80750b62 0x236400684bb0c9a 0x82c383859f1262))))) (q (q (q (q (w 0x229402e893b0062 0x22fc03189010046 0x246400a80271052 0x1c4c062405791de) (w 0x24ec491834d0eda 0x20a448c86370c76 0x16e00a8057004e 0x1cc24687670661)) (q (w 0x24c446c86351276 0x248c48081df11de 0x3402d89010032 0x9c41480151232) (w 0x100c5be401580ae 0xc4011801d1392 0xbec01f40198e0e 0x5400c88290e0e))) (q (q (w 0x24c53e8b7c8033 0x136c02488bf0032 0x1c1c0188023002a 0x2c9a00ac7070072) (w 0x129200cc8f70ba2 0xbc03c401d811e 0x9e00a80238ca2 0x227a018c02f0299)) (q (w 0x1cbc1424039805e 0x2c9c3bc87510452 0x241401fc0f107a2 0x17c42da86490fde) (w 0x78c2d6802d0c62 0x5ac3fc404980f6 0x12444740578bde 0x5431780270072)))) (q (q (q (w 0x16d401f4027801a 0x18b43f689251206 0x1ec0f185ad0c5e 0x18c40b68031021e) (w 0xf44078825c8063 0x6dc48f88fb104a 0xd7c411403f805e 0x9fa024c7e511f2)) (q (w 0x12aa026c245009a 0x18ac010861317ea 0x1ec415784890c46 0xee44b481c90076) (w 0x1fa403289c3006a 0x174c07287750e56 0x1de446b873301e2 0x14a41e8804d0452))) (q (q (w 0x35401f80490b6a 0xc4318856f005e 0x604317802d0b5a 0x8603d81e3107a) (w 0x13407882290ef1 0x1f5c44f889d112e 0xb431781810042 0x18c401781e30b5a)) (q (w 0x1e0c2ce402180f6 0xcc2fd823f067e 0x15c3dc403381e2 0x1bbc5b489490572) (w 0x8a43958695153e 0x1de413e87550ea2 0x22dc50685b5164e 0x205c04481bd0066)))))) (q (q (q (q (q (w 0x22c407888af06be 0x843ec88b9111e 0x1ec318802f0062 0x16d421e804c8043) (w 0x245447b81810032 0xb431784d91226 0xbc0f185ad016e 0x22d2018c07b0c62)) (q (w 0x8401882bd07da 0xbc00684bb004e 0x224447d4021802a 0x9e01781b7123e) (w 0x8e011802f0141 0x224444e4031802a 0xfe31880148067 0x9c3288033112d))) (q (q (w 0xfc1d0802d0c5e 0x9e00a8021005e 0x9c31786310aa5 0x1fba010c0150042) (w 0x229a013c7e70c92 0xe2019c89700b2 0x1a545a840398c92 0x28bc496403f8eaa)) (q (w 0xcc328804991f6 0x15bc328803280af 0x18b400a40498092 0x84318802f0092) (w 0xfc00c4049802a 0x29dc47b891311ce 0x18bc318862d09ce 0xc4010800d0092)))) (q (q (q (w 0x6600a8223002a 0x54016841f1185 0x2412010c019081e 0x29340f88a2f051a) (w 0x15bc31880330c5a 0x289c4f240318c5a 0x18b401884e70c62 0x9c00a800d0042)) (q (w 0x1b2010c015005e 0x9941318131037a 0x15a430c8abb13ba 0x103c016802f0112) (w 0x9e26e85dd0cb6 0x22c440b835f111d 0x18c4207802d02da 0x5400c8021004e))) (q (q (w 0x18b4017856f00ae 0x72018c0150c62 0x1c940478215018e 0x19dc10e826300a2) (w 0x128c2ab8b2d157a 0x196c207802d0646 0x9c26e8ae50bba 0xbc0188036803b)) (q (w 0x5400c8021003a 0x6600a802f0742 0xe200ec02f12c5 0x77c15440218c9a) (w 0x24b4412891f070e 0x4cc3168027913e 0x36c5e98209122e 0x247c0ad89b90f8e))))) (q (q (q (q (w 0x5c01788eb11f6 0x13840cf862f0c62 0x42018c651002f 0x2b5421a844b08de) (w 0x1cac4e18221006a 0x8c43998775008e 0x26e434785bb142e 0x6c406a8895113a)) (q (w 0x8c0cf862f005e 0x225c450801709c2 0x201a00bc6310062 0x10c00d84e7151e) (w 0x23ac48a88fb123e 0x67c017862f0c62 0xdf41d4403189c2 0x19dc40281e705ba))) (q (q (w 0x85c2ab801b0f8a 0x18c44b188f91226 0x1384004862f033e 0x1fda019c62d005e) (w 0x226c44a8a8f0036 0x139c0198651112e 0x5c31880310c5a 0x13840178023033e)) (q (w 0x10bc0658010802f 0x19dc04684a70abe 0xeb41bb837d0f6e 0xd343b681df0e26) (w 0x1944453889d102a 0x53c55e401b804e 0x7400d8037165a 0x18bc0cf8ae512ba)))) (q (q (q (w 0x18b42ee8023175e 0x642708009002e 0x260068015005e 0x3609c894115e1) (w 0x2f1200ac009119d 0x6ec01d401780fe 0x24ec01e88be8033 0x5400483ba8037)) (q (w 0xbc5cb80091132 0x19440db4009802a 0x760158008802b 0x1b6a004c6450011) (w 0x2472004c009003a 0x9ea00ec907000e 0x1c4844023893a 0x44824027924e))) (q (q (w 0xbe2d686288057 0x272018c00909dd 0x7dc00940338012 0x2c7c4d240138012) (w 0x1ac409e86a3129a 0xad40338507075e 0x2e342348121070e 0xd60f88bf90aee)) (q (w 0x2dba01bc0090c9d 0x24272403980ce 0xfe0048364807b 0x3f2021c009061d) (w 0x2427640478012 0x14600481ec8093 0x11202bc00909f9 0x2408040458012)))))))) (q (q (q (q (q (q (w 0x16004800480b3 0x1582027c009009d 0x2402f405b8012 0x17e004823680bb) (w 0xd9a031c009020d 0x2401440658012 0x1b600482428053 0x902005c0090015)) (q (w 0x240ff40738012 0x3e004800e80eb 0x42a03bc0090381 0x240da40798012) (w 0x1f6004809a80f7 0x29203fc0090591 0x2405340818012 0x13416582448013))) (q (q (w 0xbe03a85ad005e 0x12a41eb80290409 0x20e273893a8053 0x2462015c02b1201) (w 0x4488401d803a 0x641e04087921a 0x660328213012e 0x1fba046c2950039)) (q (w 0x102047c7eb0002 0x16c021833b00ee 0x11e03c8131008e 0x6ca02dc35115ed) (w 0x19fc15540218042 0x25fc06085888123 0x52418886b308fa 0x203a049c3d100e2)))) (q (q (q (w 0x38439684350902 0x27d407c8715023e 0x146459e87c90cf2 0x25646c85050a16) (w 0x24043a9851b11a9 0x50a04bc809027e 0x24043a9851b07a2 0x1faa04dc809027e)) (q (w 0x1faa04ec8bf0016 0x1752036c06d00e6 0xeb2039c7010b3e 0x262050c34306fe) (w 0xa7c05c801f08d2 0x16940a585a30aee 0x131401286b30ece 0x4fc3a9817b049a))) (q (q (w 0xac404851b06a2 0x1c467401f8042 0x364020400790b6 0x49c098807705e2) (w 0x24f400780790086 0x1fac031806d121a 0x23fc3e4400f8042 0x1a2c10f87670116)) (q (w 0x104c1e8800f008a 0x1b449180510c7e 0x1243f5835911de 0x24f448682fb011a) (w 0xc401080731256 0x8f419b8046801f 0x1fc1238041056e 0x14f40458215043e))))) (q (q (q (q (w 0x1d9c47f85770f92 0x14431f83d10d16 0x3c40481eb0a2e 0x23447780491276) (w 0x248c0eb82fb06b2 0x243449e80731256 0xc401087eb00da 0x1d24565400f800e)) (q (w 0x1c5c3b780bf0142 0x15042a486b90d76 0x4840f8800d137a 0x25440308286801b) (w 0x1d9c16b87190d76 0x223407380dd0ede 0x7c4244852b11fe 0xe1416f40418a2e))) (q (q (w 0xd441e280a10762 0x1c0c58f82de8087 0xd0c1a7876f0322 0xe401a8067001a) (w 0x204263400d8242 0x20a42b48055056e 0xd6447784f3001a 0x4fc452893101aa)) (q (w 0x104c007863f1276 0x12417d801d00a2 0x24f448680731256 0x10a006c021000e) (w 0x10426283b1053e 0x7c3a98351004a 0x14431f800d1012 0x7402481f11276)))) (q (q (q (w 0x229449880d505f6 0x243449e80731256 0x84007813f000e 0x1e01b80071716) (w 0x3601080510055 0xe74044803f00f5 0x1dc01d400f8b5a 0x5fc03d804d003f)) (q (w 0x16b411d812d00fa 0x12b400088bf00ea 0x960038275001a 0x1a2c3e4872b0ddd) (w 0xf4448c806512d2 0x1b3201ac0311246 0x2a7c3b3805f0662 0x2c9c034875112fe))) (q (q (w 0x48401a87530136 0x24ac414850f0b6a 0x8ec007893b0396 0x23644988049009e) (w 0x246445f8075027e 0x248c1e88007013a 0x3413a84ad0002 0x229401288ef0062)) (q (w 0x3413a84ad0002 0x7c1dc400f919e 0x4b4251807d005e 0x3c09585ad00ea) (w 0x342568001117e 0x26a00fc275000e 0x48400f88ef0bee 0x2294491804f12ce)))))) (q (q (q (q (q (w 0x1f240f0801b0ade 0x64404809d0066 0x1c45f8075001e 0x9d400684ad0002) (w 0x9a003c0370062 0x8401889230c8a 0x1c0188004801b 0x3c25d8756801f)) (q (w 0x4c3fd8052801f 0xaa009c1f700ba 0x660108051006e 0x45a00fcac5000d) (w 0x22a2012c021006e 0x3e010891d001e 0xc401080050039 0xcd44774005800e))) (q (q (w 0x243402882750002 0x194c02882750002 0x14413a8001114a 0x26946078766803b) (w 0x17cc351801f065e 0x1c00c850f03be 0x1c0378970803f 0x152423f8bb0804f)) (q (w 0x640ef8983003e 0x7c3998712803f 0x27c024893b0826 0x248c46c8931117e) (w 0x14400c82750002 0x5c009401f8062 0x14403180010012 0x1f240f980268013)))) (q (q (q (w 0x16449d850f0012 0x22fc00f88290092 0x1fac49185c107a2 0x14400c82750002) (w 0x24ea004c0070062 0x2024288804900b6 0x248c45288bf0012 0xc400c82750002)) (q (w 0x9d4000890d00a2 0x448c800500a2 0x194c028801d04ea 0x14413a8001114a) (w 0x292c011858a8013 0x242009c4db041a 0xf444988387012a 0x1c00c80711246))) (q (q (w 0x165c13440178062 0x4401e85e515fe 0x20a4035808903f6 0x4c3f5825f002e) (w 0x15bc45f80490106 0x242ab801d081e 0x1c13a8001114a 0x15a008c0510062)) (q (w 0x25a009c0510002 0x85c3f5817b00e2 0x146c52d8a930f92 0x22fc008880906a2) (w 0x4c0008923003a 0x1c02882750012 0x2646780310032 0x22008c653010d))))) (q (q (q (w 0x4e1d28009806e 0x45a005c00b0011 0x24010840f005a 0x2143298004802f) (w 0x194400b80011256 0x144207802d011e 0x5e010800b0012 0x1440058015011d)) (q (w 0x3c005c0210026 0x2c5c58004801f 0xdc028800f0002 0x24c0018b90800b) (w 0x12c414812105f6 0x23bc2e0800b107a 0x155c00680170002 0x1c002821304ea))) (q (q (w 0xe02880090032 0x1f24414839d0051 0x202404b81e1039a 0x1400d85570006) (w 0x4477800b00e2 0x24006801704ea 0x44009800700a2 0xe01b802100a2)) (q (w 0xc01280011149 0x3700a2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h91 h120 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3951,(R u1 Z3 1),(R u1 Z3 1)⟩,Z810,Z1801,(R u120 Z2795 120)⟩,⟨⟨Z179,Z4039,Z179,Z179⟩,(R u21 Z1046 21),Z2018,Z3322⟩,⟨⟨Z491,Z4121,Z491,Z491⟩,Z1288,(R u101 Z2317 101),Z3578⟩,⟨(R Z669 u69 69),Z1556,Z2470,Z3818⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3972,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z836 1) 21),Z1857,(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z286,(R Z4059 u91 91),Z286,Z286⟩,(R u21 Z1080 21),(R u120 Z2053 120),Z3399⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,Z1437,Z2358,Z3639⟩,⟨Z724,Z1599,(R Z2617 u49 49),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3994,(R u1 Z100 1),(R u1 Z100 1)⟩,Z923,(R u101 Z1895 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z397,Z4077,Z397,Z397⟩,(R u21 Z1145 21),Z2203,Z3449⟩,⟨(R Z586 u28 28),Z1501,Z2386,Z3690⟩,⟨Z772,(R Z1658 u128 128),Z2663,Z3908⟩⟩,⟨⟨⟨Z150,Z4017,Z150,Z150⟩,Z972,(R u101 Z1937 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z463,Z4102,Z463,Z463⟩,(R Z1206 u56 56),Z2259,Z3519⟩,⟨Z614,Z1532,Z2421,Z3756⟩,⟨Z788,Z1749,(R u120 Z2692 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3958,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z814,Z1813,(R Z2829 u56 56)⟩,⟨⟨Z183,Z4047,Z183,Z183⟩,(R u21 (R Z1059 u5 5) 21),Z2029,Z3327⟩,⟨⟨Z498,Z4125,Z498,Z498⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2332,Z3599⟩,⟨Z693,Z1560,(R Z2485 u128 128),Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,Z1867,(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z291,(R Z4064 u91 91),Z291,Z291⟩,(R u85 Z1106 85),(R u120 Z2057 120),Z3422⟩,⟨⟨Z536,Z4149,Z536,Z536⟩,(R Z1441 u91 91),Z2366,Z3651⟩,⟨Z747,(R Z1627 u28 28),(R (R Z2641 u113 113) u123 123),Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3998,(R u65 Z115 65),(R u65 Z115 65)⟩,Z929,(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z403,Z4082,Z403,Z403⟩,(R u85 Z1166 85),(R (R Z2220 u105 105) u123 123),Z3460⟩,⟨(R (R Z590 u28 28) u44 44),Z1511,Z2391,Z3696⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),Z2676,Z3915⟩⟩,⟨⟨⟨Z156,Z4022,Z156,Z156⟩,Z995,(R u37 Z1960 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z471,Z4106,Z471,Z471⟩,Z1216,Z2264,Z3525⟩,⟨(R Z639 u5 5),Z1539,Z2427,Z3760⟩,⟨Z792,Z1760,(R u37 (R u21 Z2716 21) 37),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3963,(R u65 Z23 65),(R u65 Z23 65)⟩,Z818,Z1825,(R u120 Z2839 120)⟩,⟨⟨Z187,(R Z4051 u91 91),Z187,Z187⟩,(R u85 Z1066 85),(R u120 Z2045 120),Z3334⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,Z1358,Z2342,Z3614⟩,⟨Z702,Z1570,Z2554,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3983,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,(R u37 Z1875 37),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z334,Z4068,Z334,Z334⟩,(R u85 Z1110 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3432⟩,⟨⟨Z543,Z4156,Z543,Z543⟩,(R Z1445 u91 91),Z2370,Z3658⟩,⟨Z753,(R (R Z1632 u28 28) u64 64),Z2647,Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4003,(R u65 Z125 65),(R u65 Z125 65)⟩,Z941,(R u37 Z1908 37),(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨(R u1 Z417 1),Z4088,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,Z2251,Z3500⟩,⟨Z599,Z1516,Z2411,Z3712⟩,⟨Z780,Z1726,Z2681,Z3920⟩⟩,⟨⟨⟨Z161,Z4027,Z161,Z161⟩,(R Z1015 u28 28),(R u101 Z1985 101),Z3257⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,Z1220,Z2269,Z3551⟩,⟨Z647,Z1543,Z2437,Z3776⟩,⟨Z796,Z1771,Z2770,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,Z822,(R Z1843 u44 44),Z2858⟩,⟨⟨(R Z270 u5 5),(R Z4055 u91 91),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R u120 Z2049 120),Z3373⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1433,Z2346,Z3619⟩,⟨Z720,Z1587,(R (R Z2565 u49 49) u58 58),Z3864⟩⟩,⟨⟨⟨Z87,Z3988,Z87,Z87⟩,Z908,(R u101 Z1890 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z365,Z4072,Z365,Z365⟩,(R u21 Z1130 21),(R Z2165 u105 105),Z3437⟩,⟨⟨Z556,Z4161,Z556,Z556⟩,(R u85 Z1481 85),Z2376,Z3666⟩,⟨Z764,(R Z1654 u128 128),Z2656,Z3903⟩⟩,⟨⟨⟨Z139,Z4012,Z139,Z139⟩,Z946,(R u101 Z1932 101),(R u122 Z3094 122)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4097,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1193,Z2255,Z3512⟩,⟨Z606,Z1521,Z2415,Z3735⟩,⟨Z784,Z1732,(R u120 Z2685 120),Z3925⟩⟩,⟨⟨⟨Z175,Z4033,Z175,Z175⟩,Z1038,(R u101 Z1995 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z484,Z4116,Z484,Z484⟩,(R u120 Z1224 120),(R u37 Z2291 37),Z3568⟩,⟨Z654,Z1550,(R Z2459 u64 64),Z3784⟩,⟨Z806,Z1796,(R u120 Z2791 120),Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3952,(R u1 Z5 1),(R u1 Z5 1)⟩,Z811,Z1808,Z2799⟩,⟨⟨Z180,Z4040,Z180,Z180⟩,(R u21 Z1049 21),Z2020,Z3323⟩,⟨⟨Z492,Z4122,Z492,Z492⟩,Z1305,(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨(R Z670 u69 69),Z1557,(R Z2482 u128 128),Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R u1 Z842 1) 21),Z1862,(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z287,(R Z4060 u91 91),Z287,Z287⟩,(R u21 Z1083 21),(R u120 Z2054 120),Z3413⟩,⟨⟨Z519,Z4145,Z519,Z519⟩,Z1438,Z2359,Z3641⟩,⟨Z740,(R Z1600 u91 91),Z2626,Z3876⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,(R u101 Z1896 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z400,Z4078,Z400,Z400⟩,(R u85 Z1156 85),Z2214,Z3454⟩,⟨(R Z587 u44 44),Z1504,Z2388,Z3691⟩,⟨Z773,Z1659,Z2667,Z3909⟩⟩,⟨⟨⟨Z151,(R Z4018 u91 91),Z151,Z151⟩,(R Z983 u91 91),(R u101 Z1938 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z465,Z4103,Z465,Z465⟩,Z1213,Z2260,Z3521⟩,⟨Z615,Z1536,Z2424,Z3757⟩,⟨Z789,Z1753,Z2693,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3959,(R u65 Z19 65),(R u65 Z19 65)⟩,Z815,Z1814,(R Z2830 u56 56)⟩,⟨⟨Z184,Z4048,Z184,Z184⟩,(R u85 Z1060 85),(R Z2034 u56 56),Z3328⟩,⟨⟨Z499,Z4126,Z499,Z499⟩,(R (R Z1313 u25 25) u58 58),Z2335,Z3602⟩,⟨Z694,Z1561,(R Z2486 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3980,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,Z1868,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4065,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),Z2059,Z3425⟩,⟨⟨Z538,Z4151,Z538,Z538⟩,(R Z1442 u91 91),Z2367,Z3653⟩,⟨Z748,(R (R Z1628 u28 28) u64 64),(R (R Z2642 u113 113) u123 123),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3999,(R u65 Z116 65),(R u65 Z116 65)⟩,Z932,Z1905,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z404,Z4083,Z404,Z404⟩,(R u85 Z1168 85),(R Z2221 u123 123),Z3467⟩,⟨(R (R Z591 u28 28) u44 44),Z1512,Z2392,Z3707⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u120 Z2678 120),Z3917⟩⟩,⟨⟨⟨Z158,Z4023,Z158,Z158⟩,(R Z1011 u28 28),(R u37 Z1961 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z472,Z4107,Z472,Z472⟩,(R u120 Z1217 120),Z2265,Z3545⟩,⟨(R Z643 u5 5),Z1540,Z2430,Z3762⟩,⟨Z793,Z1761,(R u101 (R u85 Z2736 85) 101),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3964,(R u65 Z25 65),(R u65 Z25 65)⟩,Z819,(R Z1839 u44 44),(R u120 Z2840 120)⟩,⟨⟨Z190,(R Z4052 u91 91),Z190,Z190⟩,(R u85 Z1068 85),Z2046,Z3337⟩,⟨⟨Z504,Z4133,Z504,Z504⟩,(R (R Z1362 u25 25) u28 28),Z2343,Z3615⟩,⟨Z706,Z1579,Z2560,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3985 u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,(R u37 Z1882 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z335,Z4069,Z335,Z335⟩,(R u85 Z1111 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3433⟩,⟨⟨Z545,Z4157,Z545,Z545⟩,(R u21 Z1461 21),Z2371,Z3661⟩,⟨Z754,Z1637,Z2649,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4004,(R u65 Z128 65),(R u65 Z128 65)⟩,Z943,(R u37 Z1909 37),(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R u65 Z434 65),Z4089,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1187,Z2252,Z3501⟩,⟨Z602,Z1518,Z2412,Z3713⟩,⟨Z781,Z1727,Z2682,Z3922⟩⟩,⟨⟨⟨Z172,Z4029,Z172,Z172⟩,Z1020,(R u101 Z1986 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z476,Z4113,Z476,Z476⟩,(R u120 Z1221 120),Z2275,Z3563⟩,⟨Z648,Z1545,(R (R Z2456 u44 44) u64 64),Z3780⟩,⟨Z797,Z1775,Z2771,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3969,(R u65 Z32 65),(R u65 Z32 65)⟩,Z823,(R Z1844 u44 44),(R u120 Z2888 120)⟩,⟨⟨(R Z272 u5 5),(R Z4056 u91 91),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),Z2050,Z3375⟩,⟨⟨Z513,Z4139,Z513,Z513⟩,Z1434,Z2348,Z3620⟩,⟨Z721,Z1588,(R (R Z2566 u49 49) u58 58),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,Z920,(R u101 Z1891 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z369,Z4073,Z369,Z369⟩,(R u21 Z1131 21),Z2170,Z3439⟩,⟨⟨(R Z559 u91 91),Z4165,(R Z559 u91 91),(R Z559 u91 91)⟩,(R u85 Z1487 85),Z2380,Z3668⟩,⟨Z766,(R Z1655 u128 128),Z2657,Z3904⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,Z962,(R u101 Z1933 101),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,Z1196,Z2256,Z3514⟩,⟨Z609,Z1527,Z2416,Z3742⟩,⟨Z785,Z1734,(R u120 Z2686 120),Z3926⟩⟩,⟨⟨⟨Z176,(R Z4034 u91 91),Z176,Z176⟩,Z1039,(R u101 Z1996 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z486,Z4117,Z486,Z486⟩,(R u120 Z1226 120),(R (R Z2299 u41 41) u61 61),Z3569⟩,⟨Z657,Z1551,(R (R Z2460 u44 44) u64 64),Z3810⟩,⟨Z807,Z1797,(R u120 Z2792 120),Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3953,(R u1 Z6 1),(R u1 Z6 1)⟩,Z812,Z1809,Z2804⟩,⟨⟨Z181,Z4041,Z181,Z181⟩,(R u21 Z1050 21),Z2022,Z3325⟩,⟨⟨Z496,Z4123,Z496,Z496⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2329,Z3596⟩,⟨Z671,Z1558,Z2483,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z862 65) 85),Z1865,(R u120 Z2908 120)⟩,⟨⟨Z288,(R Z4062 u91 91),Z288,Z288⟩,(R u85 Z1103 85),Z2055,Z3417⟩,⟨⟨Z520,Z4146,Z520,Z520⟩,Z1439,Z2362,Z3642⟩,⟨Z743,Z1606,Z2630,Z3877⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,Z926,(R u101 Z1898 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,(R u85 Z1157 85),(R (R Z2217 u105 105) u123 123),Z3456⟩,⟨(R (R Z588 u28 28) u44 44),Z1507,Z2389,Z3692⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),(R u120 Z2674 120),Z3910⟩⟩,⟨⟨⟨Z152,Z4019,Z152,Z152⟩,(R Z988 u91 91),(R u101 Z1939 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z469,Z4104,Z469,Z469⟩,Z1214,Z2262,Z3522⟩,⟨Z616,Z1537,Z2425,Z3758⟩,⟨Z790,Z1755,Z2697,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3960,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,Z1817,(R u120 Z2837 120)⟩,⟨⟨Z185,Z4049,Z185,Z185⟩,(R u85 Z1062 85),Z2042,Z3331⟩,⟨⟨Z500,Z4130,Z500,Z500⟩,(R (R Z1314 u28 28) u58 58),Z2340,Z3610⟩,⟨Z695,Z1562,(R Z2487 u128 128),Z3858⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3981,(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,Z1869,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R Z326 u5 5),Z4066,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1108 85),Z2117,Z3427⟩,⟨⟨Z539,Z4152,Z539,Z539⟩,(R Z1443 u91 91),Z2368,Z3654⟩,⟨Z749,(R (R Z1629 u28 28) u64 64),(R (R Z2644 u113 113) u123 123),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4001,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,(R u37 Z1906 37),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,(R u85 Z1169 85),(R (R Z2222 u105 105) u123 123),Z3495⟩,⟨Z593,Z1513,Z2408,Z3708⟩,⟨Z778,Z1712,(R u120 Z2679 120),Z3918⟩⟩,⟨⟨⟨Z159,Z4024,Z159,Z159⟩,(R Z1013 u28 28),(R u37 Z1969 37),Z3211⟩,⟨⟨Z473,Z4108,Z473,Z473⟩,(R u120 Z1218 120),Z2266,Z3546⟩,⟨(R Z644 u5 5),Z1541,Z2432,Z3763⟩,⟨Z794,Z1763,(R u101 (R u85 Z2742 85) 101),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3965 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,Z820,(R Z1840 u44 44),(R u120 Z2841 120)⟩,⟨⟨Z191,(R Z4053 u91 91),Z191,Z191⟩,(R u85 Z1073 85),(R u120 Z2047 120),Z3339⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,Z1431,Z2344,Z3616⟩,⟨Z718,Z1582,(R (R Z2562 u49 49) u58 58),Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z343,Z4070,Z343,Z343⟩,Z1128,(R (R Z2142 u41 41) u58 58),Z3434⟩,⟨⟨Z547,Z4158,Z547,Z547⟩,(R (R Z1470 u25 25) u61 61),Z2373,Z3663⟩,⟨Z756,Z1649,Z2650,Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4008,(R u65 Z129 65),(R u65 Z129 65)⟩,Z944,(R u37 Z1911 37),Z3052⟩,⟨⟨(R u65 Z437 65),Z4090,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1188,Z2253,Z3509⟩,⟨Z604,Z1519,Z2413,Z3715⟩,⟨Z782,Z1728,Z2683,Z3923⟩⟩,⟨⟨⟨Z173,Z4031,Z173,Z173⟩,Z1036,(R u101 Z1987 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z478,Z4114,Z478,Z478⟩,Z1222,Z2276,Z3564⟩,⟨Z650,Z1546,(R Z2457 u44 44),Z3782⟩,⟨Z804,Z1787,(R Z2776 u56 56),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3970,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z824,Z1849,(R u120 Z2892 120)⟩,⟨⟨Z284,(R Z4057 u91 91),Z284,Z284⟩,(R u21 Z1078 21),(R u120 Z2051 120),Z3380⟩,⟨⟨Z515,Z4140,Z515,Z515⟩,Z1435,Z2354,Z3633⟩,⟨Z722,Z1589,(R Z2590 u113 113),Z3868⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,Z921,(R u101 Z1892 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z372,Z4074,Z372,Z372⟩,(R u21 Z1133 21),(R (R Z2192 u41 41) u44 44),Z3446⟩,⟨⟨(R Z562 u91 91),Z4166,(R Z562 u91 91),(R Z562 u91 91)⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3670⟩,⟨Z767,(R Z1656 u128 128),Z2661,Z3906⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,Z968,(R u101 Z1934 101),Z3158⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,Z1199,Z2257,Z3515⟩,⟨Z612,Z1529,Z2418,Z3752⟩,⟨Z786,Z1735,(R u120 Z2690 120),Z3928⟩⟩,⟨⟨⟨Z177,Z4036,Z177,Z177⟩,Z1040,Z2011,Z3319⟩,⟨⟨Z488,Z4118,Z488,Z488⟩,(R u120 Z1227 120),(R u101 Z2304 101),Z3570⟩,⟨(R Z666 u69 69),Z1553,(R (R Z2461 u44 44) u64 64),Z3816⟩,⟨Z808,Z1799,(R u120 Z2793 120),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,Z813,Z1811,Z2806⟩,⟨⟨Z182,Z4043,Z182,Z182⟩,(R u21 Z1052 21),Z2026,Z3326⟩,⟨⟨Z497,Z4124,Z497,Z497⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2330,Z3598⟩,⟨Z678,Z1559,(R Z2484 u128 128),Z3825⟩⟩,⟨⟨⟨Z61,Z3975,Z61,Z61⟩,(R u85 (R u65 Z868 65) 85),Z1866,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z290,(R Z4063 u91 91),Z290,Z290⟩,(R u85 Z1104 85),(R u120 Z2056 120),Z3418⟩,⟨⟨Z522,Z4147,Z522,Z522⟩,Z1440,Z2365,Z3645⟩,⟨Z746,Z1620,Z2639,Z3878⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3997,(R u1 Z104 1),(R u1 Z104 1)⟩,Z927,(R u101 Z1901 101),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z402,Z4081,Z402,Z402⟩,(R u85 Z1158 85),(R (R Z2219 u105 105) u123 123),Z3458⟩,⟨(R (R Z589 u28 28) u44 44),Z1510,Z2390,Z3694⟩,⟨Z775,(R u37 (R u1 Z1672 1) 37),Z2675,Z3911⟩⟩,⟨⟨⟨Z155,Z4020,Z155,Z155⟩,Z989,(R u101 Z1940 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z470,Z4105,Z470,Z470⟩,(R u120 Z1215 120),Z2263,Z3524⟩,⟨Z617,Z1538,Z2426,Z3759⟩,⟨Z791,Z1756,(R u37 (R u21 Z2710 21) 37),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3961,(R u65 Z22 65),(R u65 Z22 65)⟩,Z817,Z1818,(R u120 Z2838 120)⟩,⟨⟨Z186,(R Z4050 u91 91),Z186,Z186⟩,(R u85 Z1065 85),(R u120 Z2043 120),Z3333⟩,⟨⟨Z502,Z4131,Z502,Z502⟩,(R Z1335 u89 89),Z2341,Z3613⟩,⟨Z697,Z1563,Z2541,Z3859⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3982,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1870,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z331,Z4067,Z331,Z331⟩,(R u85 Z1109 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3428⟩,⟨⟨Z542,Z4153,Z542,Z542⟩,(R Z1444 u91 91),Z2369,Z3656⟩,⟨Z751,(R (R Z1631 u28 28) u64 64),(R Z2645 u123 123),Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4002,(R u65 Z118 65),(R u65 Z118 65)⟩,Z936,(R u37 Z1907 37),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨(R u1 Z408 1),Z4087,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1170 85),Z2250,Z3496⟩,⟨Z597,Z1515,Z2409,Z3710⟩,⟨Z779,Z1724,(R u120 Z2680 120),Z3919⟩⟩,⟨⟨⟨Z160,Z4025,Z160,Z160⟩,(R Z1014 u28 28),(R u37 Z1974 37),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z474,Z4111,Z474,Z474⟩,Z1219,Z2268,Z3550⟩,⟨Z645,Z1542,Z2435,Z3764⟩,⟨Z795,Z1765,Z2753,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3966,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,(R Z1842 u44 44),Z2849⟩,⟨⟨Z258,(R Z4054 u91 91),Z258,Z258⟩,(R u85 (R Z1075 u69 69) 85),Z2048,Z3341⟩,⟨⟨Z510,Z4136,Z510,Z510⟩,Z1432,Z2345,Z3618⟩,⟨Z719,Z1583,(R (R Z2563 u49 49) u58 58),Z3863⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3987,(R u65 Z71 65),(R u65 Z71 65)⟩,Z904,(R u101 Z1889 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z352 u69 69),Z4071,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1129,(R (R Z2143 u44 44) u58 58),Z3436⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,(R u85 Z1475 85),Z2375,Z3665⟩,⟨Z762,Z1653,Z2651,(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R u65 Z130 65),(R u65 Z130 65)⟩,Z945,(R u37 Z1913 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4092,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,Z2254,Z3510⟩,⟨Z605,Z1520,Z2414,Z3716⟩,⟨Z783,Z1729,(R u120 Z2684 120),(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z174,Z4032,Z174,Z174⟩,Z1037,(R u101 Z1988 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z479,Z4115,Z479,Z479⟩,(R u120 Z1223 120),(R u37 Z2278 37),Z3566⟩,⟨Z651,Z1548,(R (R Z2458 u44 44) u64 64),Z3783⟩,⟨Z805,Z1791,(R u120 Z2790 120),(R Z3945 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3971,(R u1 Z36 1),(R u1 Z36 1)⟩,Z825,Z1854,(R u120 Z2895 120)⟩,⟨⟨Z285,(R Z4058 u91 91),Z285,Z285⟩,(R u21 Z1079 21),Z2052,Z3385⟩,⟨⟨Z517,Z4141,Z517,Z517⟩,Z1436,Z2356,Z3635⟩,⟨Z723,Z1595,Z2594,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3993,(R u1 Z99 1),(R u1 Z99 1)⟩,Z922,(R u101 Z1894 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z374,Z4076,Z374,Z374⟩,(R u21 Z1140 21),Z2201,Z3447⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1500,Z2385,Z3689⟩,⟨Z771,(R Z1657 u128 128),Z2662,Z3907⟩⟩,⟨⟨⟨Z149,Z4016,Z149,Z149⟩,Z969,(R u101 Z1936 101),Z3178⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,(R Z1205 u56 56),Z2258,Z3517⟩,⟨Z613,Z1530,Z2420,Z3755⟩,⟨Z787,Z1737,(R u120 Z2691 120),Z3929⟩⟩,⟨⟨⟨Z178,Z4038,Z178,Z178⟩,Z1041,Z2016,Z3321⟩,⟨⟨Z489,Z4119,Z489,Z489⟩,(R u120 Z1228 120),(R u101 Z2311 101),Z3572⟩,⟨(R Z668 u69 69),Z1554,Z2463,Z3817⟩,⟨Z809,Z1800,(R u120 Z2794 120),Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
