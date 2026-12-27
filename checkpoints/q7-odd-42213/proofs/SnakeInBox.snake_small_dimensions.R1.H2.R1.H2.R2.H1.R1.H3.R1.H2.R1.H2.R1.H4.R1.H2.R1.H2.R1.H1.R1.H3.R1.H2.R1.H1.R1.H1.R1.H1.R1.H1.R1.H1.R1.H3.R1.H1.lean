import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s801694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650191573046) (lf 57349) (lf 57349)) (lf 10920940892388331913224) (lf 7315497029) (lf 1148555360443678942)) (node (lf 113811198828687) (lf 106114751783081) (lf 1810525) (lf 3375401)) (node (lf 84628054144109948558278664) (lf 9224227824150620029082) (lf 62129454243881) (lf 3375445)) (node (lf 35736342732825) (lf 35738356260897) (lf 1080995317645164718) (lf 3309947))) (node (node (node (lf 10000343173) (lf 2080894) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 7449731143) (lf 3260675)) (node (lf 3556941843) (lf 3691405331) (lf 122610177917086) (lf 3375413)) (node (lf 972861642219094152) (lf 12685107357) (lf 128108608659657) (lf 3277149)) (node (lf 29140078370853) (lf 5167980613) (lf 1085498367650955440) (lf 125354526933016))) (node (node (lf 13355901063) (lf 15906218125) (lf 132505178546321) (lf 3522833)) (node (lf 99516339626117) (lf 103915996881045) (lf 13134568224772871192612) (lf 3326269)) (node (lf 33537319477269) (lf 35738356211743) (lf 132506789159081) (lf 3506533)) (node (lf 125906229436549) (lf 6912794631) (lf 16712130743) (lf 98966650126366))) (node (node (lf 110512261111943) (lf 11745419407) (lf 729113) (lf 3440927)) (node (lf 3691241495) (lf 1107989974220161190) (lf 13208364209916567142438) (lf 3227975)) (node (lf 34636696838159) (lf 106115691372703) (lf 1957999) (lf 3482023)) (node (lf 127005338443943) (lf 119311039013061) (lf 2089211) (lf 139649252048936)))) (node (node (node (node (lf 1106053) (lf 131954281152576) (lf 1106053) (lf 1106053)) (lf 1044928033423917192) (lf 14027432133) (lf 1148553160883421374)) (node (lf 1204243) (lf 106114751766697) (lf 14832853149) (lf 3162411)) (node (lf 10330573015638421438472) (lf 33539064504349) (lf 66528037642341) (lf 3539285)) (node (lf 10625612834976808796176) (lf 4362575921) (lf 7584211053) (lf 3383707))) (node (node (node (lf 13221666949) (lf 131956831289446) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 16040730831) (lf 3350935)) (node (lf 1677893637) (lf 12148170899) (lf 15504023779) (lf 3506485)) (node (lf 32437673631771) (lf 106115557073053) (lf 132506789404841) (lf 3211615)) (node (lf 55528088969221) (lf 5167947781) (lf 811059) (lf 139648178307096))) (node (node (lf 22541666164743) (lf 7449485359) (lf 6241689621) (lf 3227927)) (node (lf 1237015) (lf 846776247694688404) (lf 1062977070778040484) (lf 3326271)) (node (lf 51131384569877) (lf 34638576148511) (lf 1941613) (lf 3457383)) (node (lf 1368103) (lf 113263121064070) (lf 2039929) (lf 125354929586206))) (node (node (lf 110512261243017) (lf 8781505959783715618958) (lf 136903761928345) (lf 3244321)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 9076870068535266394278) (lf 3375433)) (node (lf 86441664369572614550765582) (lf 140200686117023) (lf 13503584177088541540430) (lf 3539315)) (node (lf 127005875298439) (lf 8560262142083443753096) (lf 15906611389) (lf 1474612)))) (node (node (node (node (lf 1089541) (lf 126457259802696) (lf 1089541) (lf 1089541)) (lf 483373) (lf 15906480325) (lf 8523751489)) (node (lf 10109040946669330530323) (lf 106114751733905) (lf 8523604059) (lf 3309867)) (node (lf 119307817394327) (lf 33538661785629) (lf 66527500738601) (lf 3473751)) (node (lf 106113677910173) (lf 106115691421873) (lf 111225344864161882050265136) (lf 85772107743256))) (node (node (lf 1543577607) (lf 11879686309) (lf 1712209) (lf 3178761)) (node (lf 3556941829) (lf 33538661834773) (lf 57731139264549) (lf 3473719)) (node (lf 10404369013426501148690) (lf 12685058221) (lf 136905372803301) (lf 3514795)) (node (lf 10773348927599370608644) (lf 125907571875973) (lf 2023635) (lf 105563585773596))) (node (node (lf 40134926016521) (lf 4228243471) (lf 186922882859028) (lf 3408153)) (node (lf 30238650343447) (lf 30239992635415) (lf 1892455) (lf 3547567)) (node (lf 6936696433977169445004) (lf 69823216672799) (lf 16175177957) (lf 3244397)) (node (lf 56628540153895) (lf 57729259987013) (lf 16712122584) (lf 98967321215016))) (node (node (lf 918828891648401540) (lf 62125695688745) (lf 1794139) (lf 3260709)) (node (lf 100615985488019) (lf 8254890043) (lf 9076870067985174806694) (lf 3162443)) (node (lf 8191210140627843072142) (lf 105015642808479) (lf 140203907735783) (lf 3449251)) (node (lf 26940786663461) (lf 181425459019852) (lf 137454792966332) (lf 136351522422836)))) (node (node (node (node (lf 4630618117) (lf 1867876) (lf 4630618117) (lf 4630618117)) (lf 1532077) (lf 1695823) (lf 3187075)) (node (lf 7748434236364146507923) (lf 3691421747) (lf 8523603999) (lf 3522861)) (node (lf 119307280490633) (lf 106115557187741) (lf 62129453998121) (lf 3391835)) (node (lf 106113677893785) (lf 869299194305052832) (lf 132507057856689) (lf 100065759117336))) (node (node (lf 4765048839) (lf 11611185293) (lf 62127843385361) (lf 3244301)) (node (lf 99516339626131) (lf 1387141674136125460) (lf 59930162274341) (lf 3178813)) (node (lf 1286173) (lf 1564735) (lf 136904835899561) (lf 3342691)) (node (lf 125906229469349) (lf 5302198343) (lf 1859763) (lf 126454307012636))) (node (node (lf 79791760605864921497911300) (lf 12819243183) (lf 188022394503190) (lf 3244315)) (node (lf 3691192343) (lf 1396146124410372118) (lf 61029808136231) (lf 3293509)) (node (lf 1302559) (lf 106115691405495) (lf 15906676941) (lf 3244399)) (node (lf 10846928735012546469894) (lf 99135754527527676485877828) (lf 8523833435) (lf 1376296))) (node (node (lf 9961593105863934074886) (lf 35737416572945) (lf 8255135771) (lf 3227943)) (node (lf 18143619768341) (lf 3959840795) (lf 57731273498697) (lf 3293515)) (node (lf 18144022437905) (lf 7084410014100092207262) (lf 132507191861423) (lf 3187075)) (node (lf 26940786647049) (lf 1679437) (lf 8523604031) (lf 1490998))))) (node (node (node (node (node (lf 155653) (lf 109964048269376) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 5167947789) (lf 1148555360443678910)) (node (lf 82209907429028706310520840) (lf 132503030849705) (lf 6241869853) (lf 3408169)) (node (lf 10330573015638421454868) (lf 1548349) (lf 66527500755017) (lf 3391829)) (node (lf 35736342732817) (lf 35738356162593) (lf 1144046262788145326) (lf 3342715))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 5302181903) (lf 3293443)) (node (lf 29139004497941) (lf 11289668611578937106450) (lf 1859683) (lf 3391797)) (node (lf 972865490711134344) (lf 106115557138605) (lf 128108608659625) (lf 3293533)) (node (lf 55528357437477) (lf 6778593349) (lf 1085497268139327664) (lf 126454038577176))) (node (node (lf 13356032135) (lf 1433647) (lf 1080978823360118984) (lf 3490067)) (node (lf 702645114753925252) (lf 103366241173668) (lf 13134568226422339960868) (lf 3211583)) (node (lf 51129505521685) (lf 69823350956087) (lf 136904835670185) (lf 3539301)) (node (lf 810742502202318980) (lf 12027736546106405347334) (lf 17114783975) (lf 100066161770526))) (node (node (lf 92919001325701) (lf 16040452263) (lf 8120901657) (lf 3522847)) (node (lf 3691175943) (lf 1107989974220161174) (lf 131407277777063) (lf 3260743)) (node (lf 52231030431767) (lf 140200686117047) (lf 69826572574823) (lf 3359091)) (node (lf 100616656707719) (lf 8560226109437932765320) (lf 2056411) (lf 100067638165556)))) (node (node (node (node (lf 1204357) (lf 139650862661696) (lf 1204357) (lf 1204357)) (lf 1044931881915957384) (lf 14832771277) (lf 9408965512754617893054)) (node (lf 1543675923) (lf 132503030833321) (lf 14832738461) (lf 3195179)) (node (lf 88520954929301) (lf 35738221977645) (lf 62129454227529) (lf 3359063)) (node (lf 10625612834976808763408) (lf 4362575905) (lf 62129856946257) (lf 3506559))) (node (node (node (lf 13221798021) (lf 139653412798566) (lf 13221798021) (lf 13221798021)) (lf 4094009357) (lf 14966972615) (lf 3416479)) (node (lf 3556974613) (lf 12550856883) (lf 15436906723) (lf 3522869)) (node (lf 50029859676187) (lf 12953559213) (lf 136904835915977) (lf 3277151)) (node (lf 55528894341157) (lf 6778560517) (lf 203417839222834) (lf 92369446043676))) (node (node (lf 40134925950983) (lf 4228243495) (lf 186923151458372) (lf 3277079)) (node (lf 17044108140563) (lf 103366241058964) (lf 1044961022799544484) (lf 3350935)) (node (lf 85835946946058649289785356) (lf 69823216705591) (lf 62129722662957) (lf 3506535)) (node (lf 30239724216359) (lf 126457663250566) (lf 206716307046488) (lf 126454441230366))) (node (node (lf 24740957921293) (lf 1450033) (lf 16644776136) (lf 3178789)) (node (lf 87421443301511) (lf 1531963) (lf 8781695141208057757862) (lf 3408201)) (node (lf 88521357615255) (lf 105015911309471) (lf 13503521126143398363182) (lf 3252619)) (node (lf 1035923583082487942) (lf 647245) (lf 16779149532) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 131954818023496) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 15906611405) (lf 8121098305)) (node (lf 10134659219) (lf 132504104607913) (lf 6376087583) (lf 3326251)) (node (lf 119307280507017) (lf 11658630518499585720348) (lf 57731139051561) (lf 3490135)) (node (lf 88521357598865) (lf 869299194305052832) (lf 132507192107241) (lf 86871619387416))) (node (node (lf 4764803079) (lf 12685025453) (lf 62127843434569) (lf 3211529)) (node (lf 83417800140907063963435012) (lf 29140480991253) (lf 59930162520133) (lf 3506487)) (node (lf 87421711769747) (lf 12685058205) (lf 132506789388489) (lf 3162467)) (node (lf 99517413531813) (lf 112163609419908) (lf 2023603) (lf 109961632350236))) (node (node (lf 40134926082057) (lf 7449600047) (lf 6375923735) (lf 3473689)) (node (lf 2080579607) (lf 34638307581975) (lf 57731273252903) (lf 3178821)) (node (lf 8117288054694580748428) (lf 69823216607263) (lf 132507057823917) (lf 3309933)) (node (lf 56627600613383) (lf 40136939708425) (lf 136905708339416) (lf 100066832859176))) (node (node (lf 918828892453732493) (lf 35737416605737) (lf 6376104027) (lf 3309861)) (node (lf 100615985488007) (lf 4228341811) (lf 1908841) (lf 3195211)) (node (lf 1318945) (lf 140200551833775) (lf 132507192058031) (lf 3473785)) (node (lf 22542605918217) (lf 1695949) (lf 15839494332) (lf 139650057355316)))) (node (node (node (node (lf 2483200005) (lf 1884262) (lf 2483200005) (lf 2483200005)) (lf 12483674284) (lf 5436465223) (lf 3195139)) (node (lf 1220629) (lf 3959857203) (lf 12913288357382577569822) (lf 3522863)) (node (lf 720660063086346376) (lf 12953559227) (lf 66527500509225) (lf 3178845)) (node (lf 106113677861009) (lf 106115624206496) (lf 1085498367919587536) (lf 105563317338136))) (node (node (lf 10134560903) (lf 15906218149) (lf 12396716465226540220432) (lf 3211535)) (node (lf 86321931657349) (lf 1387137825643986964) (lf 13134568226422340206660) (lf 3244349)) (node (lf 33537051025429) (lf 35738356244535) (lf 128108474212521) (lf 3375461)) (node (lf 125905424130181) (lf 6912811079) (lf 1126035161941164210) (lf 131951865233436))) (node (node (lf 84122371432583) (lf 11879702671) (lf 1777753) (lf 3277083)) (node (lf 2080563219) (lf 1396149973036613654) (lf 13208364209916567371846) (lf 3342661)) (node (lf 52229017165847) (lf 106115691405471) (lf 15906676909) (lf 3285391)) (node (lf 10847144912193109417990) (lf 99135754527523827993837576) (lf 8523833403) (lf 125355600674856))) (node (node (lf 9961593105864873598982) (lf 62126769446953) (lf 12765696389844770185242) (lf 3260711)) (node (lf 13745439023113) (lf 8254873627) (lf 57731273498665) (lf 3342667)) (node (lf 35736342749209) (lf 9371810785588751483038) (lf 140203773452495) (lf 3219847)) (node (lf 10920940892388331929636) (lf 5436448837) (lf 69827243532351) (lf 125356540198966))))) (node (node (node (node (node (lf 155655) (lf 1572928) (lf 155655) (lf 155655)) (lf 792726454291169416) (lf 7315628109) (lf 1148555360443547838)) (node (lf 82209907429036952849072140) (lf 106114751783057) (lf 6241755165) (lf 3457321)) (node (lf 10330573011789929414664) (lf 35738222026805) (lf 66527500754985) (lf 3473749)) (node (lf 35736342700049) (lf 4362592305) (lf 1144045712428351662) (lf 3416479))) (node (node (node (lf 11074117765) (lf 131956697071716) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 7449862223) (lf 3318163)) (node (lf 1946361877) (lf 12282405043) (lf 6913040483) (lf 3424565)) (node (lf 972865490711117960) (lf 106115557138589) (lf 136905372803303) (lf 3342685)) (node (lf 29139809902597) (lf 4899512325) (lf 1007715) (lf 131951596797976))) (node (node (lf 7305658333200028598407) (lf 3288719399) (lf 941365585509941392) (lf 3522835)) (node (lf 810733705035423890) (lf 103366241173652) (lf 130307766132901) (lf 3244351)) (node (lf 51131384602653) (lf 35738356146207) (lf 8855486620552901755048) (lf 3359079)) (node (lf 1026915284316102788) (lf 127007486189767) (lf 17114783927) (lf 105563719991326))) (node (node (lf 92919001391241) (lf 12819226767) (lf 5973286937) (lf 3178785)) (node (lf 84022336846697872777953286) (lf 1107986125593821334) (lf 128108608413863) (lf 3293511)) (node (lf 86441664369572614550798358) (lf 106115691307167) (lf 62129856897071) (lf 3391859)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 2056379) (lf 105565196386356)))) (node (node (node (node (lf 1204359) (lf 1638472) (lf 1204359) (lf 1204359)) (lf 1044931881915941000) (lf 15906513101) (lf 8523817073)) (node (lf 3422724115) (lf 106114751766673) (lf 121510666272924) (lf 3244331)) (node (lf 119307280507029) (lf 35738221977629) (lf 62129454227497) (lf 3408215)) (node (lf 88521357631641) (lf 4362477601) (lf 62129856946225) (lf 3342721))) (node (node (node (lf 7231862348606289805445) (lf 139654083887216) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7315365933) (lf 16040714439) (lf 3547567)) (node (lf 1946329093) (lf 12282388627) (lf 1876069) (lf 3359031)) (node (lf 10404368998033204142098) (lf 12953559197) (lf 136904835915945) (lf 3318163)) (node (lf 55528894275589) (lf 11953940561512800755716) (lf 2056439) (lf 98966515908636))) (node (node (lf 22541666164741) (lf 3154436111) (lf 1531274456746983444) (lf 3293463)) (node (lf 30238247673875) (lf 1499191) (lf 1062975421309026468) (lf 3440961)) (node (lf 85837127663781805736280076) (lf 34638307647519) (lf 1639371844329504812) (lf 3539303)) (node (lf 56628003282983) (lf 1646665) (lf 136905708339416) (lf 131951999451166))) (node (node (lf 9887797121270329483268) (lf 35737416622121) (lf 14564262040) (lf 3195173)) (node (lf 100615985504407) (lf 4228358203) (lf 9076843046387410583718) (lf 3457353)) (node (lf 8191075032088930599054) (lf 140200551866551) (lf 13503584177088541343790) (lf 3375481)) (node (lf 1035927981531652230) (lf 745549) (lf 16779149500) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (lf 163831125229612) (lf 14832738445) (lf 211114689167424)) (node (lf 10403094675) (lf 8855234388183685070992) (lf 8523604047) (lf 3391789)) (node (lf 88520954912905) (lf 11658630518499585654812) (lf 66528037642313) (lf 3539287)) (node (lf 106113677910169) (lf 106115624304816) (lf 132507192107185) (lf 92369177608216))) (node (node (lf 2617434119) (lf 15906250925) (lf 62127843418185) (lf 3326217)) (node (lf 86321931657363) (lf 33538661720085) (lf 55531981545509) (lf 3522871)) (node (lf 102815008792731) (lf 12684992669) (lf 132506789388457) (lf 3195235)) (node (lf 125905692598437) (lf 125358017388676) (lf 2056419) (lf 1277980))) (node (node (lf 79790579942186610048679940) (lf 91277957943850287122137102) (lf 188022797303878) (lf 3490073)) (node (lf 30238247673863) (lf 1396149973036711974) (lf 61029808365607) (lf 3227973)) (node (lf 8117414157133615939732) (lf 96114251527134608856825886) (lf 16175177933) (lf 3342701)) (node (lf 56628540203047) (lf 57729259986953) (lf 16712007896) (lf 105564391079976))) (node (node (lf 25840603766799) (lf 26941055115281) (lf 8255152219) (lf 3326245)) (node (lf 711652314142883974) (lf 4228341787) (lf 62129454243941) (lf 3244363)) (node (lf 18144022470681) (lf 140200551833759) (lf 140203907735759) (lf 3506553)) (node (lf 57727112241189) (lf 1794255) (lf 2089087) (lf 105565330604086)))) (node (node (node (node (lf 4630683653) (lf 1966192) (lf 4630683653) (lf 4630683653)) (lf 1417261) (lf 6376005711) (lf 3227907)) (node (lf 1677893651) (lf 3557187603) (lf 140202699612319) (lf 3178801)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 132506789404901) (lf 3195229)) (node (lf 725166411895472272) (lf 106115489988768) (lf 1085498367919587504) (lf 109961363914776))) (node (node (lf 13355786375) (lf 12684992653) (lf 132505178595529) (lf 3244303)) (node (lf 99516339658901) (lf 11363464594523139899412) (lf 13134568226422340206628) (lf 3277117)) (node (lf 51129237069845) (lf 35738356244511) (lf 136905372803273) (lf 3391845)) (node (lf 99517413499013) (lf 4899528711) (lf 17114800375) (lf 139648446742556))) (node (node (lf 92919001325703) (lf 16040468655) (lf 729161) (lf 3326235)) (node (lf 3691175955) (lf 11437260579116744491030) (lf 13208364209916567371814) (lf 3162439)) (node (lf 52231030448159) (lf 140200686117051) (lf 15906480301) (lf 3342703)) (node (lf 100617059377319) (lf 99135754527527676485877768) (lf 8255135803) (lf 126455112319016))) (node (node (lf 96217938927759) (lf 62125695639569) (lf 14967087323) (lf 3309863)) (node (lf 18143619768329) (lf 94905178124558541550665754) (lf 66528037642343) (lf 3211601)) (node (lf 35736342749201) (lf 9371806279240076607646) (lf 140203773452463) (lf 3244411)) (node (lf 10920940888539839889416) (lf 6241787981) (lf 69826438225983) (lf 126456051843126))))) (node (node (node (node (node (lf 141838207991812) (lf 125357211287616) (lf 141838207991812) (lf 141838207991812)) (lf 1044931881915957412) (lf 6241755149) (lf 1148555359906676926)) (node (lf 7674638256168252833928) (lf 132504104607919) (lf 1567303803656044572) (lf 3522857)) (node (lf 10330573015638421454856) (lf 35738222026781) (lf 57731273269289) (lf 3490133)) (node (lf 10625612834976808796184) (lf 35738221944865) (lf 1974385) (lf 3359103))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 3020201997) (lf 14027448519) (lf 3326211)) (node (lf 29138736029701) (lf 12550840499) (lf 194620404039779) (lf 3473717)) (node (lf 17044376608787) (lf 12953559221) (lf 132506789404873) (lf 3162463)) (node (lf 55528894308389) (lf 6778626117) (lf 1007667) (lf 136349643374616))) (node (node (lf 1122313) (lf 4228259887) (lf 1080978823360118928) (lf 3178773)) (node (lf 810733705035423876) (lf 99517749035156) (lf 1062977070778040516) (lf 3277119)) (node (lf 51129237020685) (lf 69823350956063) (lf 9150666052579047833768) (lf 3408231)) (node (lf 1026919682631049348) (lf 113812943986823) (lf 16577781943) (lf 1294366))) (node (node (lf 110512261177481) (lf 16040583343) (lf 8120901657) (lf 3211553)) (node (lf 87421443301523) (lf 1107989974220062870) (lf 9076870068535266394310) (lf 3342663)) (node (lf 86441664369572614550798350) (lf 140200686117039) (lf 69826438291535) (lf 3506547)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 17114816699) (lf 109963242962996)))) (node (node (node (node (lf 9798992004) (lf 125357748158536) (lf 9798992004) (lf 9798992004)) (lf 385069) (lf 14832738501) (lf 8523817025)) (node (lf 3422740499) (lf 132504104607917) (lf 1826911) (lf 3260715)) (node (lf 88520954929289) (lf 35738221912093) (lf 66527500738633) (lf 3424599)) (node (lf 88521357631633) (lf 11806208975238779502624) (lf 7584194609) (lf 1179664))) (node (node (lf 1105927) (lf 90673421238059478307602444) (lf 16040845519) (lf 3383707)) (node (lf 3557007381) (lf 1482805) (lf 57731139264581) (lf 3408183)) (node (lf 10404369013426501156891) (lf 103915996946589) (lf 128108608430249) (lf 3342687)) (node (lf 10773348923201055662084) (lf 125907840344261) (lf 2023651) (lf 100066027552796))) (node (node (lf 22541666230281) (lf 7449468967) (lf 186923151458324) (lf 3375385)) (node (lf 1677910035) (lf 34638307680279) (lf 1062977070777794724) (lf 3522881)) (node (lf 121506840682645) (lf 69823216672815) (lf 1639370194458083372) (lf 3178861)) (node (lf 30239321546759) (lf 44535120453701) (lf 16712122600) (lf 139648580960286))) (node (node (lf 9887797121271134789636) (lf 26941189333009) (lf 16644776088) (lf 3227941)) (node (lf 100615582834823) (lf 4094124083) (lf 9076870068535266164902) (lf 3490121)) (node (lf 8191210140627843104918) (lf 140200551866527) (lf 13503584176538181550126) (lf 3408249)) (node (lf 1384489) (lf 745551) (lf 16779018428) (lf 131953475846196)))) (node (node (node (node (lf 4630585349) (lf 139651399532616) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 15906480269) (lf 3162371)) (node (lf 10403111059) (lf 1466419) (lf 6375989279) (lf 3457325)) (node (lf 119307817394325) (lf 106115557187765) (lf 66528037642281) (lf 3359067)) (node (lf 106113677910161) (lf 106115624304800) (lf 132507192074417) (lf 98966247473176))) (node (node (lf 4764917767) (lf 12684992677) (lf 44535388905489) (lf 3178765)) (node (lf 99516071190675) (lf 1387141674136125476) (lf 57731139018789) (lf 3359035)) (node (lf 120407194837147) (lf 7084401006900703232156) (lf 136904835899593) (lf 3309923)) (node (lf 99517145063557) (lf 1630279) (lf 2056371) (lf 125354795368476))) (node (node (lf 79791760533807327459983364) (lf 11879702695) (lf 188022797303830) (lf 3522841)) (node (lf 1677910023) (lf 1396149973036711958) (lf 56631493189671) (lf 3260741)) (node (lf 8117414157133615890572) (lf 96114251522628260181950494) (lf 16175177901) (lf 3211631)) (node (lf 56628540137479) (lf 57729259970569) (lf 2056315) (lf 109962437656616))) (node (node (lf 43432789811215) (lf 62125695672361) (lf 8255168603) (lf 3211559)) (node (lf 1253401) (lf 8254906427) (lf 66527500755045) (lf 3260747)) (node (lf 35736342749213) (lf 140200551768223) (lf 140203907735727) (lf 3539321)) (node (lf 26940786663433) (lf 14631420108) (lf 8523833439) (lf 109963377180726)))) (node (node (node (node (lf 4630814725) (lf 2031736) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 6375989319) (lf 3252619)) (node (lf 1946329107) (lf 3959873587) (lf 140202699514015) (lf 3309875)) (node (lf 972865490711134356) (lf 12685107381) (lf 136904835916005) (lf 3244381)) (node (lf 1351717) (lf 1613893) (lf 1085498367919390896) (lf 1245208))) (node (node (lf 11208417415) (lf 15906349229) (lf 132505178579145) (lf 3326223)) (node (lf 99516071190661) (lf 1387141674136010772) (lf 13134550210374361710628) (lf 3309885)) (node (lf 51131384569883) (lf 35738356211759) (lf 136905372803241) (lf 3457381)) (node (lf 125906229502117) (lf 6912860231) (lf 16712130791) (lf 92369580261406))) (node (node (lf 110511187370119) (lf 12819226791) (lf 991321) (lf 3522845)) (node (lf 2080563207) (lf 855784546461073558) (lf 13208337187768711561254) (lf 3211591)) (node (lf 34636696870935) (lf 106115691372719) (lf 1080994217999302828) (lf 3457393)) (node (lf 96218610196615) (lf 99135754527527676485861384) (lf 1702429936633724986) (lf 131952670539816))) (node (node (lf 96217938911367) (lf 91882494649641645491191824) (lf 14967070931) (lf 3326247)) (node (lf 18143619751945) (lf 12819341499) (lf 62129454243913) (lf 3342673)) (node (lf 18143888220177) (lf 1581121) (lf 140203773255855) (lf 3277179)) (node (lf 10920940892388331929608) (lf 6241755205) (lf 14093884496544365527102) (lf 131953610063926))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20be3fe84fd0ffd 0xb7e16f85b305cd 0xb2a173c2a505c5 0x86a418c0c1036e) (w 0x1cf21aec35d06ce 0x2ac15c473d8f0a 0x1e2438548338532 0x1ab241bc6e9106b)) (q (w 0x72c16a48398f12 0x1a340d78215069e 0x187430c861f0cd6 0x13a241dc0070c2e) (w 0x40a41ec5b30b72 0x193a41fc0d908c2 0x210e22b8841906a 0x2116070829905ad))) (q (q (w 0x113a423c5e10bd5 0x1e243c3484988ba 0x117407084588f0f 0x19ee3ad867a9097) (w 0x21363f785510fd5 0x86a427c5ad0bd5 0x136a1adc35b06ca 0x11a44064365894a)) (q (w 0x1e7c429c81f10a3 0x215e2f085ee90ab 0x1c0242cc5430ba9 0x17b242dc70b0f12) (w 0x1f1a42ec5d10b5a 0xc9c42b485f832a 0x115442d845090c3 0x1d8c2d5486388be)))) (q (q (q (w 0xddc10d47638c5e 0x16fc29585cc90cb 0x219e40d880d103e 0x207a352c7710d49) (w 0x21a640687d910b2 0x21ae3a487610e21 0xb8a436c37505bd 0x1c0a437c5c506ea)) (q (w 0x14dc3d348718f0a 0x4c23d3c79d0f42 0x1fd217dc47905f6 0x17b223cc80b10de) (w 0x179418048738bc2 0x21de27b881890eb 0xe3c36686a5057d 0x1b362d982c48d4b))) (q (q (w 0x1fc243cc2890435 0x173a3f8c7e708d2 0x93416a487b8b7a 0xa4c1ce425184a2) (w 0x5b60c6816c90fb 0xaea356c6ad05a9 0x17042e9487f8532 0x17ca441c5431103)) (q (w 0x189432648858aa2 0x19362db85ec8c4b 0x1be2443c1b90585 0x8541f886910e5a) (w 0x222e2bb821a9113 0xb12446c5c10ba1 0x150c2e9488f8552 0x224e14983949123))))) (q (q (q (q (w 0x154444ac5770b39 0x226619385ee912f 0x1a4e10a86290d25 0x226e35187850edd) (w 0xb7a44ec5c505c5 0x22861b0889f83c6 0x6cc451c35d0729 0x16a425f48a5864e)) (q (w 0x22a619985ee914f 0x1922455c5e50435 0x10241f346498ed6 0x8c410d43e787ca) (w 0x22b63c286a28813 0x22be24585550be5 0x22c638387310d51 0x22d622888b38576))) (q (q (w 0x1d8438248b78532 0x12fc22888b98e7e 0x22f62f088a89177 0xb7a45fc3330589) (w 0xdb410d48c183ba 0x230e398870686db 0x1f1a462c1991009 0x15242f948c7831a)) (q (w 0x1144438876e9193 0x1d163c487449197 0x852466c5c505c9 0x16f42e846918d22) (w 0x14bc0f3820a919f 0x2346145820c83cf 0x234e14481b30419 0x23562ab828b0b45)))) (q (q (q (w 0x235e317870b08ad 0x1a8c16b862b0d5d 0x167246cc87f0532 0x236e2a0820d0476) (w 0x3a45fc2a5117d 0x82a46ec0ef01d2 0x200246fc5410526 0xcb41ce48e191ba)) (q (w 0x67c0fd48e38332 0x239e2f0860091cb 0x1a34474c76b0c39 0xcc410d48eb800e) (w 0x18bc385845491db 0x23b618f88ec91df 0xfc400388e90de9 0x23c63b586f491d3))) (q (q (w 0x1baa479c2a5058d 0xb5247ac7030f0a 0xcd410d48f78532 0x69c25f43218642) (w 0x189e314862691f3 0x18a631587030895 0xb141b582370435 0x18ae15282e7058e)) (q (w 0x1acc47dc7310e25 0x2e605c888e91fb 0x223e28681a703f5 0x23da47fc2ab0435) (w 0x16fc2e749018686 0x12fa272c4e51207 0xe5a482c1a70a26 0xe8c401490786b2)))))) (q (q (q (q (q (w 0x179c10d4909900e 0x243647e82d89217 0x195a377c7310ddd 0xca41ad46578c5a) (w 0x243e0c8839d0736 0x1eb2488c3a30895 0x187400347ad814a 0x18bc356461d8c3e)) (q (w 0x97c12b83948c3f 0x1ab6218859a8c5f 0x244e3f383a30fd5 0x24563fd83a30fed) (w 0x1a1a48bc2a50585 0x18b435a46878c5a 0x24660f0821a8d6b 0x1aaa48dc0ab10fd))) (q (q (w 0x23ac10a462d8c5a 0x1a3634682148d57 0xfc2475c1730211 0xc5c10d46f58dea) (w 0xcbc18e821a923b 0xcbe3b0875e863b 0x142e1d1850b07b1 0x1a8e35187850ca1)) (q (w 0x223a3afc73d0dd5 0x9c162491f84f6 0x248e11b82c49243 0x1bb2492c0ab0575) (w 0x2ac3d646ed8ec2 0x249e47a84508f5b 0x21a494c2970591 0x156c26440878886)))) (q (q (q (w 0x34606882da8887 0x1a495c8710ca1 0x34230bc6190c2e 0x1d84342461986a2) (w 0x1162329c6530d0b 0x24b606c883f1082 0x40a497c90d08b1 0x41a498c44f1256)) (q (w 0xd0416d40d581aa 0x24d62f086029267 0x182a053c0a70211 0x1d04261493786de) (w 0x11a42e949398e62 0x12f445c844e9277 0x179e2f38936927b 0x116249bc0c908b1))) (q (q (w 0x247249fc2dd11fa 0x16fc2e6491d8646 0x250e34381fa9283 0x12f24a2c7890e75) (w 0x24fa4a3c2bb0b52 0x24b24a4c35101c2 0x14c0ff492d88c2 0x136c2d285fe9297)) (q (w 0xe5c142891c8b4b 0x1314161494d8736 0x16b42d9894f8bda 0xd724a8c5d50ba2) (w 0xc9c2f683970ab6 0x8c416149538bc2 0x255611a85ed0b6e 0x2222420c8410201))))) (q (q (q (q (w 0x13b2095c1290256 0x255e2df851f0952 0x245a47ac8f507bd 0x1142490c2a51242) (w 0x216c22749598746 0xca410d495b88ae 0xe7c26643198632 0x242648484508653)) (q (w 0x116223cc4790f89 0x11e24aec4e110d6 0xb0a23cc0c901a6 0x257e10c82a7038a) (w 0x160a4b0c7850e8d 0x20dc1ed4583885a 0x212442d8458906f 0x137a42dc3bb08ba))) (q (q (w 0x1c4c2d487310e96 0xe741af83188e27 0xc64483474b8736 0x1d2c14782870436) (w 0x1164389893e8e97 0x241e45c84ba8e27 0xd6a49fc5490bd9 0x258e1cb839d051e)) (q (w 0x1c0a3a4c7610e91 0xda43e0470392c2 0x1c1e49c870692c3 0xb2a39fc7610e7d) (w 0x95c1cd4939817a 0x2596191891d06b6 0xe5c1ce828d06b5 0xa1403e826892cf)))) (q (q (q (w 0xc8c48e896506b6 0x16dc162407d92ce 0x120404d85ef04d3 0x130a4b2c44b08a2) (w 0xb140cf85b7127e 0xa3c10d493f8596 0xe5c1ce835906be 0x25ae41a876c92d3)) (q (w 0xd6410d496d88ae 0x25c609a830092df 0x25ce2e2836305c1 0x25d628d85051021) (w 0x1c2a4bbc5510bd9 0xe8c22c84bf128a 0x10224a2c4a50776 0xb2c153840984b2))) (q (q (w 0x5c24bcc39d058a 0x16e4161497b891e 0x25fe2e184ec92fb 0x1a4c0c43907bd) (w 0x144441246278c4e 0xeec38949838a2e 0x2616400881708ba 0x261e3ff80e10f99)) (q (w 0xdb24c4c2ff06f5 0x704163436d86e6 0x112c09e81649317 0x1dc4380866108a2) (w 0x115c385870f0f12 0xb82330c45d0746 0xdcc301870b84c6 0xb92387c5c50bc2))))))) (q (q (q (q (q (q (w 0x1dc615282e704be 0x26362d685e50436 0xb9a4c7c4a509b9 0x1dc44c449918b8e) (w 0x248c163498985ce 0x249e49383da9247 0x5c2367c6d10d9d 0x9861b882df04c2)) (q (w 0x137a4c9c36d05cd 0x265e1dd8995894a 0x26224ccc1770cc1 0xa9416287710c56) (w 0x1dc62e289928c57 0x26261b185c505cd 0x264e2b183bb12b9 0x266e152870f11d9))) (q (q (w 0x86a4cec90b0c05 0x24d24cfc32b0636 0x11524d0c99f04ba 0xd8416f49a38776) (w 0x198e3688662934b 0x242a383c7070895 0x269e30486050aee 0xeb41f888f10da9)) (q (w 0x183c309882c8dab 0xa94076886e91e3 0x179c43289a69353 0x13322f3c5c30ae2) (w 0x1812432c5eb0b6a 0x26ae485821b06de 0x25e61938979072d 0x181e30385ad0c11)))) (q (q (q (w 0x9601282390389 0x228211cc5c10b9d 0x1840f3460981e6 0x228627c899683cf) (w 0x2552499c0e11265 0xa2c46d49558662 0x11e606c847891b7 0x264a4b3c19712cd)) (q (w 0x65c03e499389fe 0x188e311800680fb 0x1a30dc61b000d 0x190c04840078c42) (w 0x24632280908c43 0x852321c6890429 0x1a3c10a46458d16 0x1a2634a822e842b))) (q (q (w 0x8ba345c697045d 0x1a6c12a422f8d32 0xa8e34f82a284ab 0xfc217ec6b705f9) (w 0x1bcc1f8468f8de2 0x1a5e37b83f08d2b 0xfc234cc6f907e1 0x1c5c23d43f18df6)) (q (w 0x11ee38c847a8d37 0x129a34fc739094d 0x1cdc25346b78e6a 0x129e39984a68de3) (w 0x16aa379c7650b55 0x1d9c2d546f78ed2 0x1be63bf85de8b57 0x177a37dc7830bbd))))) (q (q (q (q (w 0x1df42ef47178f02 0xbf63c482fc8bbf 0x1a2234dc7890d35 0x1e1423d46898f0a) (w 0x1bce3c286f288f7 0x1952345c7610d15 0x1cc431046558e62 0x197e368865e8c43)) (q (w 0x242320c6d10c81 0x1b4411740918da2 0x9563688254845f 0x1c9a368c7790db9) (w 0x1de432146dd8ef2 0x1a3e3bc868e8c87 0x19b2253c779094d 0x1dec38e466d8ef6))) (q (q (w 0x186e3bd861a8e33 0x1a52322c77b0c89 0x1dec35b46958ef6 0x19be3b5866e8d6f) (w 0x1b8233cc76b0cf1 0x1d6c33846e18ed6 0x1b5e3ad86d68ce3 0x1a371c75b0dc5)) (q (w 0x1d6c10a40078eb6 0x1a5e3ad8696842b 0x1b9236cc72d0db1 0x1cb439146e58e5a) (w 0x188e39686228e3b 0x1b2234cc72d0d31 0x1b2c31f46c98d96 0x19d636586748c7f)))) (q (q (q (w 0x19fa32ec6cb0cb9 0x1b2c31a467f8d96 0x1b0636586c08c6b 0x25121c8c3911341) (w 0x69c4a346cb89f2 0x1c9e0d384c28e47 0x1cb60d388a7056d 0x1cc628d8511101d)) (q (w 0x1cce14e829b0d55 0x1cd615f82b9034a 0x1cb6456873d0e59 0x1cde1a080e105ad) (w 0x1ce60f285c709d9 0x17ba3adc6b505ad 0x21123b0c55f047e 0x226c15c476586a2))) (q (q (w 0x1da61b6889c8ecf 0x1fb23b5c8cb0b95 0x16723bcc7e70776 0x1df6294877b8ae2) (w 0x239c302826706f1 0x124c34c477f8bc2 0x3bc0074781892e 0xa940db82c68f07)) (q (w 0x1fbc28487ea8f0b 0x209c284882c8f13 0x1fec28487fe9137 0x205c2878826913b) (w 0x142428a880e914f 0x251622f84569197 0x251e27b85091051 0x1faa3b0c7610bd5)))))) (q (q (q (q (q (w 0xe6a4cbc7e70a1e 0xd9e4cf839106ce 0xe5c142828d12dd 0xd7c1cd4391873a) (w 0xd9e1b383969343 0xa9c4d6c0270585 0x96410d895f92be 0x25e41ce839712aa)) (q (w 0xb2c0128156935f 0x26c611d855e804b 0x104c4d849b38916 0x17b42f782c31363) (w 0x11424dac5ad0b66 0x8d445549b790e2 0x1aaa455c5f30bde 0x18124dcc1cd03a6))) (q (q (w 0xc9c4d749bb8bc2 0x9c11d81c4935f 0x17bc2db82c3058a 0x257c16249bd8be6) (w 0xa1410d495f854e 0x74426e4285851a 0x263a146c4a50ac6 0xa9c4b849bf83a2)) (q (w 0x270615082d692e3 0x120446440cd819a 0x20041b487c29193 0xd841b187ce8f87) (w 0x32c08147c38f86 0x67c16440cb813a 0x271611881c49387 0xf7a4e3c4130bdd)))) (q (q (q (w 0xb624e4c0530746 0x158c26d49cb839e 0xd841c949cd894a 0xd5410a86c6939f) (w 0xce41cc49d185da 0x6c4311867293a7 0x1a3c3a7854c93ab 0x27661ad839893af)) (q (w 0x9fe13f86430d39 0x153234ec34b05a9 0xa7c34e49db8446 0x277615282c48d3b) (w 0x24a24efc3751375 0x91416d4929833e 0xdc26f49e1848e 0x924122898e93c7))) (q (q (w 0x279e19382c893cb 0x27a602680a90211 0x172c25e873f0ee5 0x109426d49eb894a) (w 0xc9c4ee49ed883e 0x278e01a89e293df 0xb524f8c6570eed 0xc9c48b49f38672)) (q (w 0xffc20284c293eb 0x1bd404e861c93ef 0xb242db85ee93f3 0x27f619382ca93f7) (w 0xf8a4ffc4050975 0xc1c0a54a018882 0x28162a485ea9407 0x1d8a503c05307b9))))) (q (q (q (q (w 0x155c0e24a09894a 0x35602480d49417 0x802506c01b03f9 0x1b40a64a0f8ca6) (w 0x284e1fd86289423 0x2856198855710e5 0xba250bc2970589 0x9cc3484a198392)) (q (w 0xd7c1ca4a1b84da 0x28541b68604943b 0x7240fe4a1f8bc2 0xa1c1ae899c9443) (w 0x108426f499d851e 0x74425284fb137e 0x28962f285ec9447 0x71648b89210389))) (q (q (w 0x7f2513c57309dd 0x155c2f646538ca6 0x1d32514c21b11da 0x187c3404a2b8d6a) (w 0x28b619988ae8c3f 0x1f44a682671239 0x86a03ec19712ce 0xb92143c28f050e)) (q (w 0x28541ae428f9442 0x25360a780c2923b 0x28be2db89b10bd9 0xf9e1f383b507c9) (w 0x16024d6c9ad0589 0x271c4394a3184ce 0x15dc1bb8602938f 0x28d64cd81c49467)))) (q (q (q (w 0x28d42f6823b122d 0xb0a51ac5e11336 0x16cc2f689ad1416 0x75416a4a0b8b5a) (w 0x67c16341d5867e 0xeac054844c946f 0x139c27284e8889b 0x38422b44e58b7a)) (q (w 0x1c32580e489cf 0x28ee2c086029473 0x17aa51ec5c51269 0x17141b34a3f8aa2) (w 0xa1c4d0436786c6 0x25a64b4831b133e 0x29062e185711339 0x290e3ed85090fbd))) (q (q (w 0x267c1ca859510e5 0x48a2cac9350aee 0x16e02d819301d6 0x1f72075c0e11289) (w 0x26d2522c7d70a06 0x1b4c1d64a0b9416 0xe8c3144a478c2e 0x292629285ce8c53)) (q (w 0xe8c3834a4b8b7e 0x293625484c88e0f 0x131a527c5310b9d 0x1c2a528c51f0952) (w 0x10bc2c0470b84ce 0x295623685d094a7 0x1d144504a578a7a 0x165648e859494b3)))))))) (q (q (q (q (q (q (q (w 0x3a52dc03f03d5 0xb8c1708093007e 0x297606c8456807f 0x16fc52fc51f0b9d) (w 0x33c06b862694c3 0x29961f8845714c7 0x213e2a8884f149d 0xe5c303825d0631)) (q (w 0xc66487819106d2 0x22ea533c5bd1375 0x129427c8a698746 0x29b641a845894d7) (w 0x29be48b83590811 0x12f2538c90708a1 0x113a539c4a509ea 0x36422c4a7588e6))) (q (q (w 0x28e051810294ef 0xae253cc0a51259 0x15dc3034a7b9162 0x20d43b685ca94fb) (w 0x206040817094ff 0x18020b8c1b90595 0xae2540c5c30ae2 0xcb42f94a83815e)) (q (w 0x2a1e22f85ca950b 0x17b253fca7f14ed 0x2a262ad85e10656 0x28ca3adc75b0e29) (w 0x1a8415c4a8b8bc2 0x14942e64a8d8ec6 0x28c43024a8f8b7e 0x173a518c5bd0c02)))) (q (q (q (w 0x11a44484a9189e6 0x2a4e02e820a9123 0x28fa54ac48110ad 0x14442e54a978bc2) (w 0x28962a88a249533 0x114254dc4a90995 0xd0c16b4a7b94f6 0xc0c4194a9d8532)) (q (w 0x2a8629685d2953f 0x173a551c4690ba9 0x14fc2e74aa58a7a 0x17841998976954f) (w 0x2aae04d8a169553 0x133a556c43d0b41 0x7941044aaf833e 0x2ace1e6846a9563))) (q (q (w 0x293a52fc5c714bd 0x12045024ab58b82 0xacc3794ab78976 0x2aee1b182de9573) (w 0xb9255ec76f150d 0x2dc1634abf83ca 0xdd41744ac18372 0x6e44794ac38b8a)) (q (w 0x2b16055883e91e7 0x1aaa4b8c36f12e1 0x75416c833b0116 0xa9c1614ac785aa) (w 0xa0443c4ac98372 0x784141820a90f3 0x2b362e382e09597 0xed249dc5bf1275))))) (q (q (q (q (w 0x7cc1ed4acf8052 0x13ba568c8a10776 0x2222569c5710b86 0x1f9256ac34b069e) (w 0x29405587b11152 0x70e01581c295af 0x2b6626484c7046e 0x154444285eb0b6a)) (q (w 0x2b7619987b095b7 0x189a56fc4a90e71 0x20a2570c0a10162 0x28f2571c5030a2a) (w 0x20d452e4a3d86da 0x2b9617f821a94bb 0x8fe2f785eb047e 0x2b9e165814f0739))) (q (q (w 0x812051c1750145 0x248a010c0270042 0x7c51c4ae9817e 0xae415f8299053a) (w 0x148c56f4aeb8892 0x16d419685ec95bf 0x38c4e581ae95db 0x1a4434686230cde)) (q (w 0xb6401c84589397 0x1ddc3b686b5106a 0x106c1e14aef81c6 0x2bce34c871695e3) (w 0x27c608189f10b95 0x2bd604d848112b5 0x3d257bc0bf0f09 0xfa204bc1e3012e)))) (q (q (q (w 0x21c455e40f58882 0x2a1a55ec44f0883 0x243422b4af98eda 0x6fe0df8442921b) (w 0x24d257dc195072d 0x2bfe2b88afd8b86 0x1812580c4110765 0x7845134b038b86)) (q (w 0x27660ca89d883c3 0x2ab218bc3171591 0x15c42724a278aea 0x105c120855e955b) (w 0x46c034846a882f 0x22e44884b05823e 0x2c26316874c960f 0x2ab2585c8b1089d))) (q (q (w 0xc0c4644aad8a4a 0x2c3e01583b2961b 0x2c462ab85711479 0x2b3a475c04711d5) (w 0x170c5244acf881e 0x265627b89949493 0x24ea565c5291595 0x14a40f0493b8a56)) (q (w 0xa36280828c83c3 0x27aa4e6c4f51399 0x17844e349eb89ee 0x1b2e22e86ca938f) (w 0x287a4e4c5131391 0xc945734a1f8b8a 0x31400580c695cf 0x13ac2d784ee8017)))))) (q (q (q (q (q (w 0x31e2de8a4e818b 0x26fa275c2a91581 0x11944e444ef89f6 0x27261fe8a12937f) (w 0x2b6a509c45f12b5 0xa41f34ac18a62 0x14444114adb87ca 0x6cc4fa4b138a0a)) (q (w 0x24006894c962b 0x3625288f88013 0x114247cc9751489 0x2c34393494d9572) (w 0x21c439e872d1222 0x25d628785cb0ede 0x55e2f9841702ad 0x1aaa20bc7670b95))) (q (q (w 0x91c176808b13c6 0xb640fd82bb056e 0x1ad4343862d11ee 0xada355c1d10532) (w 0x18b435581fb0442 0x1aae0e882990d0e 0x2794129861f03f5 0x187e27781d109f6)) (q (w 0x744f1808b0c45 0x20e415d84bf05b2 0x1a0c34088ad0e7a 0x13ec0d384a50532) (w 0x4c15d476783a2 0x1aae14c862d0d56 0x12f4200858d13b5 0x7ec3558743097e)))) (q (q (q (w 0x190c3a7876703fa 0x12940e884fb0d22 0x13bc0d382990c3e 0x1bde2ee86f68c3f) (w 0x187c37b840113ad 0x12fc25e858d0446 0x13bc51186ab0e86 0x74427d81fd03f6)) (q (w 0x152c2b64223894a 0x1d8a2c6c7590d1a 0x6b415d46ab8d3e 0x1d3e47a844a8def) (w 0xafa3acc45d0746 0x1204181844f1162 0x256a3b3c5eb0bda 0x122445448f581b2))) (q (q (w 0x1c0c4504a458bc6 0x1cfc56884be9573 0x1c0438287450dda 0x2b46252845d1222) (w 0x2c3a208c4110be5 0x131c58bc4c9081e 0x8e2427c551109e 0x17144ef4b198a7e)) (q (w 0x210e421810293bf 0xbb617682ef05a9 0x1f6258dc3bb09b5 0x2c763fc881b09de) (w 0x41258dc4a51635 0x17845814b1f81b2 0x17842e285ba9643 0x155c19885f28b77))))) (q (q (q (q (w 0x2c9628887e09647 0x33c593c3bf11d1 0x126a594c45708aa 0x1162595c6950e52) (w 0xa8416c4b2d8776 0x93c2b74b2f81ba 0x185c32380b29663 0x115420e83dc8167)) (q (w 0x87c0d846478772 0x2ac04e89d49667 0x7f4082821f0152 0x1196029846503fe) (w 0x118c06c896d1531 0x25144b58a8688c7 0x2094287881292d7 0x129440d48cb9196))) (q (q (w 0x37407180b292db 0x1cf439149d581b2 0x172c3bb876f0c5a 0x2b92233c4670156) (w 0x54c0aa8265047a 0x115a0a9c16f02da 0xf0a0b6c0d30926 0x2a40b7c6270dce)) (q (w 0x32c08381030066 0x2a41d48450847b 0xf0c36f86950c36 0x57416d80cd0072) (w 0x21c441a8a77047a 0x1db424986b50cae 0x2a1c4b587770ede 0x1254444423d81a6)))) (q (q (q (w 0x5ec08342658922 0x11f425043a981a6 0x188c33e81d895cb 0x13a20ecc08b13c6) (w 0x2cd625481e50a46 0x2cde2a180690419 0x3425e84010a99 0x86a59cc1a7094a)) (q (w 0x17941728b3b83ba 0x18c259ec5ad0b6e 0x16f44004b3f8c2e 0x239a5a0c2390b9e) (w 0x11d45794b438b7a 0x2bce43886f3089e 0x20aa534c4a514d1 0x210a5a2c5bd0b7e))) (q (q (w 0x184440e4b4781b2 0x166a5a5c8211693 0xfda5a6c555087e 0x24d44dd847d085e) (w 0x2d462d484dc969f 0x2d4e35a874505b2 0x1232208c40f0821 0x2d562f685f30bc6)) (q (w 0x8e1058023040d 0x13a25abc5b70bd5 0x2d662dc85b30a5e 0x115a062c9190189) (w 0x2b8434f4b5b88c2 0x210a5aec3bb077a 0x2d860bd8b5f81a6 0x23fa5b1c08b0165))))))) (q (q (q (q (q (q (w 0x1da616f876903ba 0x182a47fc0bf1315 0xc34541460b86da 0x2a0e1d088e89317) (w 0xb5a55fc5c7157d 0xf225b2c29901b2 0x1474274403d807a 0x1bd437083c296cf)) (q (w 0x2a644a1877696d3 0x2dae07087129287 0x3425b6c1d111ed 0x2ac55e40d183a2) (w 0x2dc632b810496df 0x187a5b9c1d103fd 0x2db415b834b045a 0x1d1441c88ad0532))) (q (q (w 0x1a0c39e84bd0d02 0x187e27d84a5034e 0x296e1708a5b05c5 0x25aa5bac61f03f5) (w 0x70c2634b7781b2 0x121437a4b798992 0x2dee30e80b30906 0xb6a020c0410795)) (q (w 0x12f25bec99508a6 0x2dd25bfc225045a 0x2dd627d81d1034e 0x15a1bdc37b05d1) (w 0x38c22c4b3f967e 0x2df42314b818782 0x1d143bb86b503a2 0x162c58d44638eda)))) (q (q (q (w 0x16cc161450b8a16 0x2e0e4dc81fa8b17 0x81a5c2c50715a1 0x7244804b87833e) (w 0x2e2e0cf82be9713 0x1d7e25d875f07b1 0x82a5c6c7450519 0x26e426f4b8f808e)) (q (w 0x68c13982009723 0x6a41d584be9727 0x74c1e08994972b 0x2e6624a83f0972f) (w 0x29da5cdc05307bd 0xe43134b9d8066 0x4be17a812e973f 0x286217ac46b0245))) (q (q (w 0x1a1c15b81fb052e 0x1c6c2434a198c5a 0x4125d1c68f1743 0x7fa5d2c04901ae) (w 0xf0c0198ba78072 0x115401b8b629753 0x1db441a845f12d6 0x34c4f84bab950e)) (q (w 0xfbc2434bad82f6 0x1c945d8cba9175f 0x291c2254bb38dce 0x189c1e08458976b) (w 0x11cc2254bb794c6 0x2ee636d83f1075a 0x11245ddc2f90d35 0x15342ee84bb0ec6))))) (q (q (q (q (w 0x2edc3aa84a51652 0x2ef641a809d0152 0x27fe1d389ff0895 0x2e4c0ff8bbd1371) (w 0x2a441a845701f6 0x3e45364bbd813a 0xbc437a838f077e 0x177e23b85df05ee)) (q (w 0x2c74536ca1f1041 0x3e40ff845909b2 0xbcc177838f01fe 0x123c2ef87630546) (w 0x1ddc34386cf177a 0x12944ff82af106a 0x117c3b788710e7a 0x2e5c054861d0c46))) (q (q (w 0x206c543876d0e8a 0x15b207fc09d0c1e 0x7c44c789950842 0x1d543ae89db13d6) (w 0x2edc30782f393ca 0x2a43b68745106a 0x1cf425289ff013a 0x117c543876f10e2)) (q (w 0x208456187c68bbf 0x263c0e48b1d132b 0xa5c15182130ada 0x121c1f784750ec6) (w 0x2edc31187250eba 0x12941578745106a 0x1b7438d49db8c1e 0x29d420f84870936)))) (q (q (q (w 0x276c0678b5b08b2 0x2eb43b688350c1e 0x11441d5844f07fe 0x117c543876f10e2) (w 0x276e23a87628dbb 0x1db43a28b970db9 0x27b459446dd950e 0x27c453183f113db)) (q (w 0x2e5c36e81810906 0x1db43a28835094a 0x11441d5844f07fe 0x117c543876f10e2) (w 0x6160c280588dbb 0x20d430e89ed0de9 0x161c36e49ed8e8a 0x2ca6309881c8dbb))) (q (q (w 0x121a36ec81b0dba 0x298c53a8bbd8e4a 0x1db441a845908aa 0x21c4227845107fe) (w 0x11bc1f24bbf8ede 0x15c42e188e69783 0x11bc07a878e9787 0x2efc0c08109009e)) (q (w 0x3dc2e48bc1076e 0x11441cf87770cae 0x117c543876f10e2 0x2ec45df40f58a4e) (w 0x298c0c086e70e4a 0x3d402381050212 0xffc3bb86870cae 0x21c422f844f08a2)))))) (q (q (q (q (q (w 0xe8c2688a870ede 0x1dbc43884510756 0x3d6594845f150e 0x123c237ca6d0ff1) (w 0x11c5e083b708aa 0x1724307838d0212 0x1ddc32b852701ee 0x11441cf876d106a)) (q (w 0x117c543876f10e2 0x1b7407a827b103a 0x11441d1880c81eb 0x2a1c22f876f10e2) (w 0x107c34740f581ea 0x29b61ff8ba10dbb 0x21c453a8451089e 0x60422f8a870ede))) (q (q (w 0x3245ad845913e2 0x2a1c3b6883501ea 0x3fc07ac7d908be 0x161c2ef84d10b0e) (w 0x2e9a07acb2901ea 0x298c31384590092 0x206c1ba8afe81ff 0x183c3fc87c71042)) (q (w 0x11ba2efc96b01a6 0x11be2ef848f0c1e 0x27e22efc72b0935 0x24441de89c908e6) (w 0x1bbc3b78871137e 0x26fe20f80a90eea 0x1f6407a846f1651 0x11be1d3844a81eb)))) (q (q (q (w 0x27260e88b2f11d1 0xe8c1d58b9d16d2 0x114458f8a7507fe 0x1ddc32b86b5089e) (w 0x29dc20f876f10e2 0x20d406c8b5b08be 0x27aa4fcca870eda 0xd0c2c6868d0346)) (q (w 0x13bc30e833b067e 0x1db43a28b9708c6 0x107c4df816e8b1b 0x7fa4dfc09d0152) (w 0x73c02482db0706 0x2742c689bf01aa 0x195c35a89f90152 0x29dc20f87770d0e))) (q (q (w 0x20d406c8b5b08be 0x3d43ec8a870eda 0x273c06089c481ab 0x201419989ef13ea) (w 0x5cc3da87f90f8e 0x273a060c4ad0212 0x20141428333031e 0x1ed43fc87c70f1e)) (q (w 0xa8c17580c1009e 0x113c23a84830ec6 0x1ddc32b80d5055e 0x1db44b580d3019e) (w 0x2a1c3b78871094a 0xc9c56e40c188be 0x12fc494876281eb 0x1cf43b6844908ea))))) (q (q (q (q (w 0xa8a0c7c09b0ede 0x2b0a175c5a71776 0x202c152819f1442 0xe0e3fa87c50596) (w 0xe0c2c6c9ef0ff1 0x63c17587630bb2 0x1ddc34382af01ea 0x2a1c3b6896b0192)) (q (w 0x30405280fb0136 0x2e544ff862313da 0x1db406a845f094a 0x2a1c3b7873d10e2) (w 0x25ac06980d7019e 0x20ac4c888008183 0x201419387c310ae 0x171c1b082e6831f))) (q (q (w 0x201440d87f90f8e 0x25ac06980c901aa 0x9140ed40c18182 0xb2a173c1fd0402) (w 0x9c06142eb81ea 0x1fe41c1c9ef13ea 0x1c6c40284870272 0x33c22c841f0d1e)) (q (w 0x113c53a89ed0112 0x30441a80d501ee 0x2e543b68745172e 0x21c439e84a513fe) (w 0x264622f8a870ede 0x27ae07a89dd0ff1 0x3544c8809b014a 0x2efc36e871a9323)))) (q (q (q (w 0x11441ff8a75090e 0x1b763b78871089e 0x298c31380490209 0x116400283c293db) (w 0x1a5453189ed0dbe 0x3240c74a2187e2 0x107c24a849708b2 0x1ddc32b8a21031f)) (q (w 0x120453a876d106a 0xeac1d1844f07fe 0x2a1c3b7887108a2 0xe40fe4a2188be) (w 0x35c02484591587 0x19dc07d82e695bb 0x2b744df861b08b2 0x1db441a87770d0e))) (q (q (w 0xbaa5d0c09d0152 0x2e840cf80a50136 0x3044c880d51442 0xd52060c45f150e) (w 0xfc414f86c302da 0xb6430d82530bfa 0x118c2778bb713fe 0x1ad425281d1172e)) (q (w 0x1dbc39e88710eee 0x117c53b841f0e8a 0x1db441a80d916b6 0x27e404e80a9150e) (w 0x994361835485d7 0x8f412389ff0c8a 0x16a414f81ff0346 0x12456e83bd05b6))))))))) (q (q (q (q (q (q (q (q (w 0xbac4df81cf15de 0x21c43bb86870d6a 0x107c4fc876f0e7a 0x3645ad845f14ee) (w 0x304543876d106a 0x1882060c7d901aa 0xa840bf8179025e 0x18d43138059019a)) (q (w 0xeac5ce83f10cba 0x2c7c53a83ff0746 0x107c2278451107e 0x3645ad845f14ee) (w 0x5e61b48b2081ab 0xbae0d882110545 0x19cc23a82e70ec6 0x14c1dc8a650cee))) (q (q (w 0x291c30d86230d3e 0x35c06780d914c6 0x118e1ff883508aa 0x26524c8c1c909d9) (w 0x2aa44004995854a 0x26fe3fd87af0ffe 0xe341004995932a 0x291c00b801f13d2)) (q (w 0x60424349f98776 0x1c6437283c307de 0x27a417386770cfa 0x118c1d28017003e) (w 0x11441ff880513f2 0x1a1c32b82af089e 0x11543b788710eee 0x2a1c3b6883508be)))) (q (q (q (w 0x25ac06b80cf01b2 0x7fc10781da93f3 0x28861738b330362 0x83c1128357071d) (w 0xd5e59981b10422 0xd5c0fe81c91329 0x19cc40286130c1e 0x3ec30d86230d86)) (q (w 0x27e405280a901f2 0x1a1c36780c1055e 0x33c06c80c90eee 0x2a1c4b580d301ae) (w 0xc9c4e787c6932b 0x9ac4fcc7f9139f 0x7c4f4820102e6 0xeec5238b21802e))) (q (q (w 0x3643bb86870cae 0x25ac06980d7019e 0xffc3b6883508aa 0x21c422f844f08a2) (w 0x118a5d0ca870ede 0x195c1578ba11642 0x34c06c87770d0e 0x113c228876d12d6)) (q (w 0x2a1c3b7887108be 0x118c1dd8a469643 0x20d422a80d7019e 0x19fc173446387fe) (w 0x2941bf89ea9743 0x3644ca8b210136 0xfc24cac0c112d6 0x298c5238a07083a))))) (q (q (q (q (w 0x20124f5c453019e 0x1a1c00f8201071a 0xffc4f589e9002e 0x1bbc2288a75174a) (w 0x1ddc32b80c10eea 0x1dbc438845f089e 0x9ac4fc8995150e 0x7c4f4820102e6)) (q (w 0x36406989eb002e 0x1dd437786870182 0x195c5d2899514ea 0x113c22883ff0eee) (w 0x2a1c3b7887108be 0x14c02686d493f3 0x27e422c8105083e 0x113c2288a7507fe))) (q (q (w 0x1ddc32b80c108be 0x1db441a876f10e2 0x121a4fcc995150e 0x27430b871b014a) (w 0x2c8623980d70152 0x126c5d3c60f1009 0x11cc59083eb1763 0x186c39480d3132a)) (q (w 0x35c4fc80a9013a 0x9e413d843a9643 0x281c40283570402 0x27ac52383ef0922) (w 0x1bf4361845301a6 0x35c30d86230ce6 0x2ec21abc2af01b2 0x35c30d872901a6)))) (q (q (q (w 0x112c1ab83eb07da 0x1b3c060845f1642 0x1dbc43887770d0e 0x265454387750dde) (w 0x3ec07c809d0152 0x6443e340f993f2 0x26c2c680f881f7 0x2b7207cc9f901b2)) (q (w 0x19d407f86271666 0x3fc3978bb081ff 0x1ddc34380a9013a 0x116420f82af0182) (w 0x11cc3b6883501f2 0x117c54389f9132a 0xccc2f087bc86af 0x207440c8885147e))) (q (q (w 0x120405288050c26 0x27e44ca83570932 0x19cc51043578182 0x1bf630d86230cee) (w 0x2ee402983bb077a 0x21c4307849b07da 0x1cbc22c841f0ede 0x20d4054809d01fe)) (q (w 0x2a1c3bb86870eda 0x28dc1004a0788be 0x1d8c14b829f1436 0xeec1de869f0c46) (w 0xfb423b8bb900a6 0x2014503860f0936 0x265422c841f0136 0x27407c80ff0e5e)))))) (q (q (q (q (q (w 0x1db441a89f90152 0xabc06087770d0e 0x117c543876f10e2 0x2b745998ba8940f) (w 0x1af430b86710782 0x19c607f86e70d72 0x7445b98b3303f9 0x28de311816f0ce6)) (q (w 0x1fda590c5331781 0x20644108b21143e 0x1d8a590c5c9103a 0x3dc5904bb18df6) (w 0x112c023839f076e 0x1164309876f10e2 0xea4029876d106a 0x117c54387770cae))) (q (q (w 0x2c840e889329643 0xea4029804902de 0xd5c5038499100a 0x1ddc32b86b50182) (w 0x27e404e80a9091e 0x117c07c8459083e 0x2654543876d106a 0x2bbc4948adc8093)) (q (w 0x1db441a87770d0e 0xb642fe8b5086af 0xd5c0b781d105b6 0x1ad41d4c58d064e) (w 0x107c239849b0e8a 0x20d407f872f08b2 0x2a1c3bb86870eda 0x2ef2494c45f055e)))) (q (q (q (w 0x11cc4948b9b07fa 0x26c3ba86ef0892 0x2a404e80ff014a 0x1ddc343876d106a) (w 0x24a622f82af150e 0xeb41f683a90935 0x116420f87450d6a 0x20d407f872f0db6)) (q (w 0xabc3bb86870eda 0x2a1c3b788710896 0x12441f843a988be 0x8041138082940f) (w 0x1d8c14f869104ea 0x1ec503849b08ee 0x19cc0c48a210396 0x119431d86670cee))) (q (q (w 0x41c34f861b0c46 0xeec1d083cf077a 0x24a422583a900a6 0x1dbc43886410cae) (w 0x116420f80a50136 0x2a404e80ff0e5e 0x1ddc343876d106a 0xdfc22f82af150e)) (q (w 0x119643088008753 0x67c2b6827703f5 0x16a434882c909ba 0xb641a68349052e) (w 0x8f431181d101a2 0xc9c4ee846506ae 0x3fc3ae87450d6a 0x117c15787770d0e))))) (q (q (q (q (w 0x1204543876d106a 0x18741fe86f486af 0xd5c1de8b9b1253 0x26c3ba86ef0892) (w 0x5b422c809d0152 0x2a1c3b6883508be 0x7f459981fe86af 0xc4c4e18688940f)) (q (w 0x13742b68277064e 0xd2414b85a90d22 0x34431182d9069a 0x163411e83c103a2) (w 0xeb433884010806 0x1b6c22c87450d6a 0x1db441a80ff0eba 0xdfc15787770d0e))) (q (q (w 0x2a1c3b788710896 0xe841f840d188be 0x5b41ab844b01a2 0x1dbc43883a90932) (w 0x116420f80a50136 0x20d4054809d01fe 0x2a1c3bb86870eda 0x1fea068c45f055e)) (q (w 0x94c1aa40ff93de 0x3e4068804882db 0x1f64060899513f2 0x5c1e98a468093) (w 0x5c1e986d48183 0x34622c8105083e 0x11441ff8b5b14ea 0x2dfc18a40f9889e)))) (q (q (q (w 0x1f940d382bf0536 0xafc1858b38869b 0x21bc3f94357834e 0x26e448f43a98f82) (w 0xa6c1ab830b0ce3 0x1f8a1abc1a7057e 0xd3430783570752 0x5bc2528763052e)) (q (w 0x1afc24383ef08ea 0x1a1c1d1834d8c46 0x364064873d0c5a 0x11441ff80d301ae) (w 0x1c943b78871089e 0x20d422a89ed0eaa 0x195c4b580cf0eda 0x4e422f8a870eee))) (q (q (w 0xea612781fe86af 0xb942e385c51055 0x1fec2a888648d7f 0x7243078b290d7e) (w 0xa6c4028a1b1296 0x121c23a8763052e 0x1c941cf84810192 0x1bc432b813913da)) (q (w 0xeec173819f0c46 0x30430d8677148e 0x20d422a80d7019e 0x113c23180d907fe) (w 0x1a1c3b7887108a2 0x25ac543876d0eee 0xafa1abc35708be 0x20143f481a7061a))))))) (q (q (q (q (q (q (w 0x1cf43168687069a 0xffc06980d90192 0x1d5439280d7089e 0x1db441a845513da) (w 0x1ddc32b896b019e 0x1dbc43884510746 0x29921a6c45f150e 0x11541dc894b8906)) (q (w 0xd5c1a68a470f6a 0x20d44b580d7019e 0x113c22883ff0eda 0x2a1c3b7887108be) (w 0xc5410a86bc869b 0xafc14d83578442 0x1fa235ec7e5124a 0xafa1c3c387057e))) (q (q (w 0x1f9435e8995828a 0x113c3bb862d070e 0x117c543876f10e2 0x27a40fe8201048a) (w 0x11441a68017003e 0x1ddc343865708be 0xd36543876f10e2 0xd341c3c0ab0fd1)) (q (w 0xc0c2f9434d8092 0x119c0d382bf0a92 0x1ddc233c62d0fd2 0x21c422f844f0902) (w 0x20a35eca870ede 0x1a4413781ff049a 0x62423a87630536 0x6844a5848700de)))) (q (q (q (w 0xf3c1dc86f105ce 0x30452381090776 0x1a1c32b86bd08c6 0x34c06c87770c82) (w 0x298c392862306fe 0x18dc30d86770cce 0x20d422a80cf0c2e 0xffc4b580d70eda)) (q (w 0x21c422f844f08a2 0x33e1c38a870ede 0xafc14d814506ad 0x9141bf87e9124a) (w 0x114400f81fd0402 0x2a402689e9089e 0x195c22f834d019e 0x21c43bb862d0d0e))) (q (q (w 0x33e0248a870ede 0x2e9441a89eb01a1 0x113c22883ff14ea 0x113c240846681a3) (w 0x21c43ba86ef01a2 0x1db43bb86570ede 0x33c024845f150e 0x1fa2068c049070e)) (q (w 0x136c17340498092 0x222432284250cee 0x8840fe8201048a 0x249415f85a90536) (w 0x7c22982010092 0x29d458f810507fe 0x2a4026844f08a2 0x117c06780d10002))))) (q (q (q (q (w 0x1ddc31686870cae 0x1db43a2876f10e2 0x6ac15f4049950e 0x149c5e0404d8616) (w 0x3460198184819f 0xcc02c817f0db9 0x298c22c810513e2 0x195c24a83f10c6a)) (q (w 0xffc3b688350eee 0xe8c1d58a75089e 0x1dbc43880ab08a2 0x1f6202cc45f150e) (w 0x22f441041098092 0x1fa40c2c4810f6a 0x4243cf41898906 0xd364d487c68357))) (q (q (w 0x36c1abc7f91042 0xffc1f8862701ba 0x11441d58037089e 0x117c543876f10e2) (w 0x7a405b800e88c7 0x1dc435f8ae91246 0x7a640d8821054a 0x17bc40e8a3311d9)) (q (w 0x1f1c233c5e10c26 0x170c0f487f901d6 0xefc40288211036 0x11544b580c908c6) (w 0x624240876d106a 0x1dbc438844f174e 0x1fa40d5845f150e 0x12b419389bc8313)))) (q (q (q (w 0xc9401241e98fd2 0xdfc3da88c5017a 0x12040f48188804b 0x2a1c3b78871089e) (w 0x19e4510418988be 0x7a634786f50cd6 0x281a192c0bd117d 0x2882231c76305a2)) (q (w 0x129c34f866b0cfe 0xd361a687f8894f 0x37406d83570fd1 0xd5e01b83ff148e) (w 0x129c3b1847503d1 0x118a0f4c6fd011e 0xfc434f867308ea 0x7a406e86270c46))) (q (q (w 0xd5c1dc83d30776 0x26fa0f4c03707fe 0x1d8c14b8821119a 0x59a1abc4750906) (w 0x1e40bb812b067a 0x192431f848701ca 0x1bd41f888890e36 0x2e8434f40798d1e)) (q (w 0x59a231c1fd09ae 0x3940bb833d0252 0x1c643228625090e 0xefc17386770cfa) (w 0x118c1ab80790846 0x72412280370192 0x9ec139827903fa 0x148456940798402)))))) (q (q (q (q (q (w 0x2034410881b103a 0x1fa403c81d11032 0x7f40e4880504f6 0xe9400b801f0402) (w 0x1a1c4b581e90006 0xedc1ff87770cc6 0x2a1c3b6883508aa 0x7f203ccba708be)) (q (w 0xeec0e88a47003e 0xee447441e98182 0x1e42284357874a 0x2a1c3b78871089e) (w 0x4240c4879f08be 0x2074193888480f3 0x1834253c7e91032 0x262441044d78902))) (q (q (w 0x2aec3f1462588ca 0x2082312c6250fe6 0x135c31bc7e910c2 0x12a44bf44d78902) (w 0x135c03c45218a42 0x2a1c3b78871089e 0x222203cc18908be 0x20020c4c3bf039a)) (q (w 0x1d8a26bc7bd064a 0x22a43db463f85e2 0x20a2324c5e1152e 0x148641288130a42) (w 0x19fe30688851039 0x2b4241848511d1 0x1afe0098a0c8d7b 0x1b76009801b0401)))) (q (q (q (w 0x135c3fc82a51199 0x6c0fe81c90f3e 0x25ac0648bab0026 0x135e54387770d0e) (w 0x286c0ff808500ad 0x59c1a2833d03b6 0x106c21183b9077e 0x188c31986770d7a)) (q (w 0x51c09e8a390c36 0x22c26b80ad0286 0x1ddc32086630d0e 0x1db441a8455006e) (w 0x15e4b5845f150e 0x2b4a26bc8bd0f69 0x18ce40e880d0a4e 0x1a340d183bf0d3d))) (q (q (w 0x1c5c0fd87630d7a 0xcec19f82cf05a6 0x120c0a48143071e 0x2b4311861d0c4e) (w 0x206a0a4c0370116 0xefc23386fd8b86 0x120441087c70d7a 0x115401b808b01d6)) (q (w 0x2a1c3b6845f106a 0x201402b818512d6 0x15e03c8109174e 0x17642ff860d0ad5) (w 0x9bc346418587de 0x11ac02f800e84df 0x276408f811b037a 0xaa416587c7032a))))) (q (q (q (q (w 0x206a02fc327058a 0x97412b81d109e2 0x8c4142829503f6 0xa9c02f826b050e) (w 0xb140cf85b30b72 0x163407581ab0596 0x1e404d85c9064e 0x1a1c4b580c9055e)) (q (w 0x20d422a83b70eee 0x2e9c22f8a870eda 0x68418582be837b 0x6f60de87e8852b) (w 0x119e0d08221057d 0xd5c109834b0309 0x1d7452381e91076 0x21fc31381a70342))) (q (q (w 0x1a1c35a829901ba 0xdc3c387770c5a 0x25ac3b6883508aa 0x117c227845107fe) (w 0x616543876f10e2 0xd5c5ae85d90ec5 0x13c605083a30742 0x17fc0e884210ad5)) (q (w 0xd2c14f85db05aa 0x14cc3bc456b8426 0x1c5e26684cf0952 0xafc38cc22d0a99) (w 0x6123bcc1a70e46 0xea20c2c87f034a 0x1a341a985ff0492 0x11d40d087630536)))) (q (q (q (w 0xeec1ab82e70d3e 0x18343bc8a470182 0x1cf43bb862d0d0e 0x113c22883ff0f0e) (w 0x1d5430e876f10e2 0xdc30d86770c4e 0x2a1c3b6883508aa 0xdc51c896b08be)) (q (w 0x2a1c3b6883508aa 0x1cb2124c96b08be 0xd4e2258727161a 0xea61e983bb05cd) (w 0x8044a5c085167d 0x8ae110822b12ff 0xc541a585db0bfd 0x5bc21084230456))) (q (q (w 0x26a630e86bb15e2 0x1ec0d0822b056d 0x2db41a7834b0d1a 0xeb41f583fb02de) (w 0x18f457086db09e2 0xa6405080b10c3a 0x15ae306856a89e3 0x26fe14c81a11075)) (q (w 0xeac15d829d0491 0x11443bb862d034e 0x117c543876f10e2 0x27a6181867e93b3) (w 0x694124829d0572 0x113c24087770c5a 0x2a1c3b7887108be 0xafa124c9d91032)))))))) (q (q (q (q (q (q (q (w 0x276440c824913d2 0x113c24087770c5a 0x2a1c3b7887108be 0x2a1c3bb862d030a) (w 0x926306881c830b 0x1ed446287f912d2 0xdfc3cf8185015e 0x26fe0d389be93b3)) (q (w 0x74408e8ab31351 0x88410081fb008e 0x61c4df82b7062a 0x276407582990ad6) (w 0x1d7446286690d76 0x2b843da861d0dce 0x26c05780b10142 0xdfc0de879f030a))) (q (q (w 0x32408485c9174e 0x190431686870d6a 0x115401b87870eee 0x117c543876d106a) (w 0x120c18a418592d6 0x62433c82e6837b 0x1ffa0c4c1fd0d1a 0x15ae4008915152e)) (q (w 0x208c4128b11108d 0x154440e4679904e 0xe7c2b5867910ca 0x7fc12785908ad7) (w 0x1a442b5824f84e2 0x11d43b1854f0536 0xeec1ab83cf0de2 0x6840608a47079a)))) (q (q (q (w 0x1a1c3b6819f034e 0x2a1c3b9832f0eee 0x1d5431183ff0902 0x4fc0b340c18c4e) (w 0xc54126824b028a 0x184c2c7888f0d22 0x291c391877916fe 0xafc1d485a90536)) (q (w 0x1aec33b80c10576 0x187430d86230eaa 0x198c3438a390c4e 0xffc39e87770c5a) (w 0x1dbc438844f08a2 0x1db441a8455006e 0x3064b5845f150e 0x5162f785e11041))) (q (q (w 0x120414e82b90606 0x62435c81bc8ad7 0x119c12283890c86 0xafc0fe82010536) (w 0x3040d280170576 0x11542b5803707fe 0x113c228876d106a 0x18b422f876f10e2)) (q (w 0x25ac54387770d0e 0x1b5c1dc83ac8183 0x121c38d87210d1e 0x30403c418987fe) (w 0xe3a060c1850212 0x7fc1a28b3f02fa 0x188c30e8a1b0d1a 0x119e33c87fa837b))))) (q (q (q (q (w 0x20820dec9b90379 0x15ae40e8819152e 0x190e3098481034e 0x16b42f2837b1001) (w 0x119c40e8a3f152e 0x76c121861306fe 0xa6c50d81fb0392 0x11d437d437b852e)) (q (w 0xdec15b8763060a 0x1a1c3b683bb16ba 0x2b8454387770c5a 0x2c430d86770c46) (w 0x20021bdc4810142 0x28fc54b85ad05d2 0x1ffc2e28a1888cf 0x206233cc61311e2))) (q (q (w 0xe3c19c867908ce 0x7ec59f81c902fa 0xa6c1588a1b0402 0x188c34386cf052e) (w 0x5bc1f58bb288cf 0xc2c18281fb1372 0xdec23382b70712 0x1a1c05080b1015e)) (q (w 0x2b8454387770c5a 0x1cb20acc48102b2 0x5644fb84c30e32 0x1dbc39e80c90c86) (w 0x2840588a39150e 0x112401b8ae10eaa 0x7e42c841598c26 0xff410983df0ade)))) (q (q (q (w 0x185424386fb080a 0xeec5ae876308ea 0x1d7439280af0772 0x7e615984490f1a) (w 0x1fd21bdc5c505d1 0x24d2233c7af065a 0x119c2e2860514a6 0x1642321c5e10bde)) (q (w 0x20120f8c1f109b2 0x17842f787b5065a 0x120405784d99042 0x9dc138868c8cf3) (w 0x18fe31f82b68daf 0x19e2137c27504dd 0xc843dc415982b2 0x15444bb84cd0952))) (q (q (w 0xe7c40c881d04eb 0x177434682430c26 0xe8437a87630bae 0x2bc1dc83bb16ba) (w 0x6840cf8a870eda 0x14cc26746798566 0x203440e87198aa2 0x187433c819f1032)) (q (w 0xe7c01b80b10142 0x1dbc43881590896 0x19e6309845f150e 0xac450d86890379) (w 0x2e0a0dec6230536 0xadc1c4830b060a 0x1004201816f037a 0x19e41d48a4707d6)))))) (q (q (q (q (q (w 0x1ddc31686870d9e 0xdc30d86771472 0x56422580a10162 0x117c543876f10e2) (w 0xfc40af847a837b 0x76c0be83bf071e 0x8040fd820f167e 0xac425e8a1b0a9a)) (q (w 0x1b3c2d385a90536 0x188c51c87770d0e 0xdc30d86770eaa 0x5f63b7873d034e) (w 0x2cfc578824d0109 0x7ec59c806f0d1a 0xe2c18583050402 0xe9c0be82b70712))) (q (q (w 0x184c0de81a70746 0x19043168687015e 0x1d54373873d0eee 0xdc30e863915c2) (w 0x56422580b10142 0x25ac3b6883508aa 0x117c543876f10e2 0x153c127868c80df)) (q (w 0x1bd43b185dd0c2a 0xf4c1e78b5d0742 0x5f615981a10772 0x1b5c34685650b21) (w 0x2a2451e87f8837b 0x98c16f438b900a 0x17bc233836d0c86 0xdb41ca447b8bc2)))) (q (q (q (w 0x11ec40285e90ff2 0x9ac25184cd0ab6 0xe2c2b0859109ba 0x18542c3881903e2) (w 0xfec200816f09a2 0x5f4523882107d6 0x1ddc34380c9033e 0x18743b9832f0e8a)) (q (w 0x1e343aa80b10142 0x112c1cf803715c2 0x1db441a845502b2 0x2a1c3b7887112d6) (w 0x7c6057806f08be 0x2cfc14d84630c7d 0x15842c8827d0dae 0x100440c86150716))) (q (q (w 0xea4523882107f6 0x1ddc316868703e2 0x1e3430e8773065e 0xdc30d867715c2) (w 0x56422580a10162 0x25ac3b6883508aa 0x117c543876f10e2 0xd8c40241f180de)) (q (w 0xadc14b837b0717 0x724316896b0192 0x2a1c3bb868703f6 0x91459f81fc86f7) (w 0x91630e868d04de 0xdc570878d0c29 0x1db441a845500de 0x4240c280c112d6))))) (q (q (q (q (w 0x76a231c45f150e 0x11ee10982f11412 0x83c1168a7303b5 0xdec158847b062a) (w 0x1a1c05781fb0ff2 0x187435d873d0eee 0x115401b861b0cee 0x284058876d106a)) (q (w 0x2a1c3b78821034e 0x614060896b08be 0x8b659f82e683b7 0x76c2c7827d14e6) (w 0x7c40d383a308c6 0x19dc0ac844b00de 0x20d422a80370c36 0x1db434388710e7a))) (q (q (w 0x2a1c4b587770ede 0x42422f80b10142 0x1fa2037c0c1030a 0x57c0a6415980ae) (w 0xc3c113815f871e 0x76e0bb81b11666 0xe3c18783071371 0x7ec59f808502c2)) (q (w 0x5320b0c1770402 0x5841c48a1b0252 0xfac1fd840302de 0x19cc0ed83a9148e) (w 0x186c31181770cee 0x112c00e8b631472 0xdfc037810902b2 0x1a1c36780c10116)))) (q (q (q (w 0x21c43bb86410cbe 0x20d422a80370ede 0x25ac22f8a870eda 0x1fb419c8afe82c3) (w 0x1fbc21183bf02ce 0x15c09e86bd0fe6 0x1ddc331808b030a 0x1db441a8455006e)) (q (w 0x15e4b5845f150e 0x4f619e83450d19 0x1d41268b3f03fd 0xc1c09d868d02ce) (w 0x187409e8177071e 0x9e40948a1080eb 0xe9c03a83891436 0x18e402b844b1222))) (q (q (w 0x28e430e862302ee 0x42400d81a316c6 0x22c309837f00de 0x198c34386cf0182) (w 0x1dbc43887770cbe 0x1db441a8455006e 0x5844b5845f150e 0xdfc037815880af)) (q (w 0xc3c035815e8253 0x22c1008075167e 0xbcc116406b82ee 0x186c33b806b04f2) (w 0xe9c5b18a390c4e 0x4a42258911003a 0x115401b816100ae 0x197c43888350e8a))))))) (q (q (q (q (q (w 0x22c36786870cc6 0x25ac3bb876f0eda 0x42422f8613150e 0x15e03780c1030a) (w 0x2014035c58d0fd1 0xb12094c09b00eb 0x4a209ec2a51336 0x15e060805700de)) (q (w 0x7fa037c3eb175d 0x1bc0b740c19296 0x2bc39e8449001a 0x3657087250162) (w 0x276a0afc5dd0ec5 0x69c1ff83570de2 0x117c43f844f08a2 0xf7a0b0c3bb0532))) (q (q (w 0xff40b3c8f703e6 0x11d437d84870676 0xa640d38b5d0ec6 0x1a320edc4490e4a) (w 0xc140f8c1fb0396 0xa6415b83890616 0x72c1288254845b 0x17744e58a1b067e)) (q (w 0x112c3b183a106ae 0x15a40b081db16ba 0x1ad422f83b90776 0x1dd4377876f10e2) (w 0x189c3ae86230eda 0x2a1c3bb862d1316 0x76e0d081a70532 0x113c22883ff148d)))) (q (q (q (w 0x9460e88ac6849b 0xac61f5806f1769 0x93412882f382de 0x8b40d381a103b6) (w 0x1ad422f86131316 0x21c43bb862d0d0e 0x187454382990ede 0x7e20edc6270e4a)) (q (w 0xbc437d41f9834e 0x2d7219ec475045b 0xadc19e876312ea 0x18b422f844903f2) (w 0xcbc3ba86ef0eee 0x2a1c3b682990ee6 0x884178868c83f3 0x80415b87630396))) (q (q (w 0xf4c0be86f103fa 0x5840fc844b1222 0x18b4343845f0776 0xcbc3b788710eee) (w 0x2a1c3b682990ee6 0x1e343aa86230c3a 0x9320bec1db0c4e 0x1e4a0fcc87f034e)) (q (w 0xe621a2c791121e 0x1f1c3da8195065a 0x120426c437b868a 0x5f40fc80af03b6) (w 0x1ddc316876f10e2 0x1332231c45f150e 0xdec402447b8bd2 0x84c03d80c104d6))))) (q (q (q (w 0x189c3c68615037a 0x187433481870c7a 0x5bc0e88b6d0672 0xfac1fd84010806) (w 0x684231844b148e 0x1a1c35a80e1034e 0x76c3b9832f0c82 0x21c40be81f9015e)) (q (w 0x2a1c3bb862d0ede 0x117c08480dd01c6 0xbb436b81fa837b 0x84c0e882f28427) (w 0x1e34392861d0c2a 0xda43e342138c4e 0x217c1cc882105e7 0x12cc2c8826b068a))) (q (q (w 0x201418a82f10ec6 0x108c11583030c2a 0x112c0b78af10842 0xadc109800d0446) (w 0x7e40578187037a 0x19a435d81db02fa 0x189c30e86e70f1a 0x38406e810908be)) (w 0x18b434386b501c6 0x1dbc43887770c82 0xa643b9832f0e8a 0x6ca870eda)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(4,995384038536683655),(5,98966516727957),(6,27916343794706217639510758089751191556),(16,792726454291046533),(17,1044931881915957381),(18,68916889154720540321325084),(30,113263121064073),(31,9076653868811560329348),(32,126457663250583),(36,756671264831381529),(38,11363649248705133256724),(43,6198651001502234492969),(44,314473343821907615481222987801),(45,972864940955279495),(47,614076596834859094547627147294),(53,106112804634676),(55,191321265004572),(58,81368155865140),(60,50779349004306304832184340),(62,106115020087441),(64,67103020796438582157107350),(67,4868288397835182769117675557847176),(72,15975105562108967944211),(75,55314591999054208163840151),(81,84628054238688839737745430),(83,84628054238689389224984581),(89,15717068780756244143063044),(92,103366241001619),(96,1814678264449886429628391664237996152915349817181549412356),(98,71939646596761015184359593),(99,140204444623077),(101,10330573015638824132627),(102,1396149973036507155),(103,614091105789481492201461710984),(104,5354734420190529641733038620614660),(106,583981373029937081151914284000925689520148),(117,1540297599322873887),(122,103915996053532),(124,846853755896494441131126472724),(125,106113677893662),(127,8412584591855373287478),(132,92367097757721),(148,35187996393493),(149,23576857594774246954082331),(151,10404369016175280226331),(158,140200014946452),(162,14765490302),(164,309072523556871834507353216720559118568560174399938581),(169,4503239673990855957787666187206804),(171,72543961883070644891132052),(172,475419754434590331868847439913),(175,1860040528281165874),(176,37729516226969231506673557278926858631768688443398),(179,3657744179975753154248051766879604229141766181),(182,96114251738804341434695710),(183,30830486416546749686530052),(184,1031427680908943508),(188,1148544913472233631),(194,6198678032446518968361),(196,30226576990126443101126660),(199,6937128832773813753554270872404022),(213,92369178271848),(223,1044961022799421613),(225,887308094182588581),(226,8412562074958963245224),(234,11437445232199360462895),(236,487301631484059925331918020952225086611460),(240,9076883578782177681577),(243,1040442026653720711),(244,402911604487672144803172735527578599833606),(248,8032567094983529813023131378720804),(266,220455974060076),(273,7261835529744121302002566739337252),(277,1814678264449886429630551740868213905272207024698354089988),(278,1837537925454839869),(279,130870204740245898366582796),(284,16712007863),(286,2454429084400878858845170304278553),(287,137453718986926),(290,3300651858811399798500765267985686288710811652),(292,16107167865),(294,841829453106500179803148173316),(295,7464659628803211030386869069488136),(296,51509674085803495879067915336741339140),(298,130870278536229392593764366),(304,8191178623676855869590),(306,4685900878472160854060),(308,138001327235220),(311,1783457341564592145),(314,619042865872813505811795722268),(319,33852284393686771224117264),(322,106115355779217),(323,132504104681649),(326,108203546837467422882455593),(327,6004202364495146816440283554938888),(330,11363487112520941248532),(337,14905230450026009223186),(344,57828314083523689179277164222951243780),(367,104465886920854),(371,6004321182859828938078344638955526),(373,8194816467083355486296141260275716),(374,1396149423549374502),(377,140200686116894),(378,9150485868456610807944),(381,1270082716897075218),(382,124826092160020613624643610),(395,1031430430090764457),(396,1148539963723473053),(398,103915996954781),(400,12685000861),(402,100617461932185),(404,1062975421308764229),(407,3481969),(414,1837537925454864445),(422,1148517421049888798),(425,8458646320793249802464488839356457),(427,27203635175230170374225926),(429,106115691282591),(430,140200686117036),(434,13208364209916567396422),(435,140200686051488),(438,140200551833772),(449,7121267470699968266386),(451,12079800341),(453,140200551833664),(456,869298094457749649),(468,49187399129978954575861002414317666310),(499,70126110225834137407783044),(504,224306412503116),(516,105015844151461),(520,13758931132),(523,36573843362459620236214292),(544,22885113960),(545,1044961022799356068),(550,12544240884268300181509),(562,8117436687227991081014),(563,851280389426561052),(567,1531279404817907789),(572,7084351434311667490839),(573,8449626720783950127268),(595,990898028410601524),(619,140202497974300),(626,9408961004756541432034),(627,1540282755513245727),(629,1031423831812808851),(631,13208364209366676987945),(632,1391934788763437527127284128750771161144559838400114584986066385805318),(645,59489605721532379004811555042629328966),(656,631421962890379130255658745928),(693,120954735689828),(705,1144046262788087982),(709,135802303979684),(710,106115019997238),(714,1148553161084510389),(722,7748766872050519959116362566647870),(725,235303676428338),(733,1148542163887775922),(751,14757962764753532731422),(755,9408924972110560198815),(771,140203706269886),(772,869295344739147911),(773,77078245480485829779841196),(779,213856219611140),(780,11437553313091718209561),(781,216055242866692),(782,218254266122244),(783,89767428043307229095829545),(784,15827531609519291531283),(785,222652312633348),(786,66498041269697066467508276),(787,224851335888900),(788,1878056576125435977),(789,76775866208404963610247316),(790,3547445),(791,106115489980583),(793,9408879917968586047560),(794,3350793),(795,120959232098356),(800,3547409),(802,216057927548972),(803,103375259109585892963590152),(804,9408924966060494192668),(806,15839232179),(809,10367538566328553340936),(810,3514649),(811,3547417),(814,3350811),(815,3547421),(816,250092300385911634847986851862),(817,3547423),(822,3219749),(823,3252517),(824,402913099869169875388582631721283182804996),(826,3350821),(829,3285287),(831,1031445273564405881),(834,3481897),(835,3547433),(837,128452353101016640017170444),(838,217707194990636),(839,213861052039244),(840,222105241501740),(841,224854020571180),(842,216060075294796),(843,220458121805900),(844,222657145061452),(845,15237560095721850101786),(846,1396185707433091110),(847,224307217989731),(849,2531609),(850,160950945671151468505186172948),(853,15238848140609112014898),(854,1085498367919587409),(858,3547447),(859,216060880781411),(862,3431445694425239535622),(863,10920940888539839766533),(864,3350845),(868,3350847),(869,463926291855605782),(870,135802303979668),(871,3547457),(872,3187015),(874,30226466255621554296102916),(875,1783487578738401321),(876,3318085),(878,10920940892388331790341),(880,3252551),(881,3285319),(882,3318087),(886,3481929),(887,3514697),(888,222108194734179),(889,229256362475570),(890,217709342736460),(891,11363649242107861958661),(892,1801509128435875898),(893,1837537925454839866),(894,17114783846),(897,2941269),(899,32644834507276465109278756),(901,1108016912255041711),(903,140200014921903),(905,257522661258156416915615301654),(907,596758434008402145875677732916),(908,1085493417768157348),(910,3318109),(913,881506399244266231986032812052),(915,107598382910851808959569961),(918,126034354072493372836585513),(920,1026930674324283433),(921,1955584580685928644612),(922,762589200042650530363560067078),(923,1396151622304153631),(924,8560329705973257527465),(926,3416421),(927,3481957),(930,3383655),(932,3481959),(933,1085473625350602909),(935,31435465907250673673076744),(940,3837377681476855341064),(941,1544768760739938326),(943,2190757759251544668352068463411268),(944,1126031863540580556),(945,227057339220018),(946,1396185707164639263),(947,9224434934748903931924),(948,9408695262137929769110),(949,544992735422611476),(952,1148518522441531542),(956,60487095108637490171915278097915912212),(957,9408924974860010840240),(958,9408924974859943280809),(959,77078097798421557863170206),(960,222657480589343),(961,824242854582960260),(962,824258248953725061),(964,8855464075059792781364),(979,8596867351469420511256),(982,98966515687445),(993,869299739899117598),(1016,8006697660043565269044),(1047,8855473083358559150134),(1048,846776247090651269),(1049,1387141674270367769),(1050,3383639),(1051,103669226351078687398985736),(1052,3383607),(1053,421971238504781358268365899946335844483076),(1054,1071984270166614182),(1055,1261038134381191188),(1056,103668635803040358059900936),(1057,3468384220218468253716),(1058,1396149973036736543),(1059,17114693852),(1060,186923151335444),(1061,1540271209433194527),(1062,1067452075250319412),(1063,9187564043776271597768),(1064,136903761535048),(1065,119307280253000),(1066,119305065267224),(1067,17114562748),(1068,136903694819497),(1069,463921344053166100),(1070,136905037119676),(1071,106113677860894),(1072,140202498072757),(1073,544987236656513044),(1074,1062975420906373284),(1075,118755309699144),(1076,118755309453352),(1077,2941271),(1078,1148518521434792086),(1079,1148518522240098454),(1080,3416405),(1081,17114693820),(1082,855787295844221082),(1083,125352446599271),(1084,106115355779241),(1085,17114800360),(1086,1085473625686220960),(1087,1387138925356941332),(1088,136904768684215),(1089,1121515067961434281),(1090,132506520879292),(1091,1031427680909017257),(1092,3320765255823988736044),(1093,1148550412171165868),(1094,16711876791),(1096,1121531560635736217),(1097,1085473625820594345),(1098,9408924974860010389679),(1099,9408924972660785807535),(1100,137453719003317),(1101,9372026978707803414633),(1102,8855464076159304409142),(1103,855784545856962695),(1104,1612345298226061350),(1105,1148524020469465260),(1106,9408708771837568688293),(1107,9371972920119112179817),(1108,137453718904989),(1109,120958896971950),(1110,3416373),(1111,132504910004381),(1112,2793781),(1113,1535756613347213332),(1114,3246933230887956152340),(1115,3246933231987669106708),(1116,2924885),(1117,31435797993684394429415444),(1118,140202497974429),(1119,100617461932180),(1120,855784546259771542),(1121,3514709),(1122,88521223381056),(1123,88521223381022),(1124,12617359453),(1125,1080989268317249641),(1126,1148518522240155798),(1127,17114800344),(1128,8892375573760652378248),(1129,8560158544446727987336),(1130,1085495067505172649),(1131,227055460089878),(1132,2287643992258964013076),(1133,8892402610751847866504),(1134,100615582834820),(1135,8892235973167320187016),(1136,9371635123209427206198),(1137,106114684526745),(1138,10921215642752396894246),(1139,140204243271902),(1140,3320765255821304053764),(1141,10330901836139807842324),(1142,12685058222),(1143,227055460089926),(1145,1031424932129874068),(1146,3468402265405316603924),(1147,1396149973036736550),(1148,1035937876733272169),(1149,3514711),(1150,2810167),(1151,1031423832416788613),(1152,11437553318590417379366),(1153,16712007911),(1154,107598124629397786098835497),(1155,12581165904211053658180),(1156,102767107283366575902031892),(1157,140204578291884),(1158,3468384232864529825814),(1159,106114684543133),(1160,1531279404817907785),(1161,1026930678283411508),(1163,103366375415972),(1164,1040433780048076967),(1165,1387138925356941337),(1166,1148550409084199093),(1167,89464680070542517336350758),(1168,103366375415941),(1169,99517749108884),(1170,1387137825643986969),(1171,31435318265738591692029960),(1172,28110846084807848009711620),(1173,2793753),(1174,315282212633387028),(1175,3246942239186722537494),(1176,3394597243923630047252),(1177,1396151622304055327),(1178,140204243271870),(1179,188026622509126),(1180,846776246755106969),(1181,136904701452441),(1182,267426484283635825973005680660),(1183,107601334736706614734921796),(1184,136904768807128),(1185,299612925305010652931699294244),(1186,188024609292310),(1187,1080990362527146085),(1188,38386641715003663019458591),(1190,1032544755960121347877407989797),(1191,9224421501474652463282),(1192,1121522215793688757),(1193,1148543812014350496),(1194,12148154541),(1195,1121523316177813670),(1196,1531279404549349396),(1197,423388948413464596),(1198,33249297426088778719870998),(1199,1026924081684324520),(1200,9408708777335394304030),(1201,1085473625686147231),(1202,1531327239546404932),(1203,106115489849489),(1204,132504104657056),(1205,66527433572374),(1206,15435866211),(1207,869299743725306028),(1208,77078245219249011094184093),(1209,1148524020133937318),(1211,137455128584380),(1212,106115020095636),(1213,7010483411371250794591),(1214,124807187701924),(1215,1814678264449886429628391664233044392758208296081952915460),(1216,812122821762932697843544236040),(1217,1080989263015518249),(1218,5152227270354012280195753988898838),(1219,1080963976731164695),(1220,1148524020133961878),(1221,1387144422915194909),(1222,1130504123932049558),(1223,13208364209916567396390),(1224,9076843046387410583591),(1225,38387564200844279685627926),(1226,93090719443434730103742484),(1227,8412616116501197168692),(1228,250092300385925162139543379990),(1229,140200417616053),(1230,9408947495607329104049),(1231,12953559214),(1232,869295345209041056),(1233,1540287703718494281),(1234,869295344537821334),(1235,9408947495606255337644),(1237,9408947485157673500831),(1238,103366241173637),(1239,1026926830060634272),(1240,1080994217999442085),(1241,8855504633851429560477),(1242,1112521064658206901),(1243,229254080528404),(1244,31131979875570177766735876),(1245,140204243140798),(1246,1026941673937477800),(1247,51510160846302823079829717666335080452),(1248,1396149973036482579),(1249,846776247694557221),(1250,1026918033095172228),(1251,17114439868),(1252,6287802019983819595468743240630276),(1253,51509613221243524374070328495995764740),(1254,13208440776058035019846),(1255,7121267470701310509086),(1256,38083524784862568542208030),(1257,869298093987987519),(1258,2029376050683380408324),(1259,4132561614353581309996),(1262,103366375415956),(1263,140202632208543),(1264,1396146124343336982),(1265,13208337187768711176199),(1266,13208337187768912715823),(1267,869294245831540884),(1271,106115154485396),(1272,36573843362444225194147860),(1273,1396220891536703526),(1274,106115154485412),(1275,13134550210374026240036),(1277,990895284262568084),(1278,106115020128404),(1279,107606942200102012205072461),(1280,72846340826363998915141768),(1281,703169589535524665697258078220),(1282,16779018349),(1283,6004316231099598000573751083728900),(1285,1112514464904028328),(1287,10367538570177045364744),(1289,544987238132531220),(1290,140203907260589),(1291,103366240927795),(1293,1819489987478298665),(1294,869298094457880751),(1295,1148550411030290613),(1296,3300910509964962717898521519793856967237222404),(1297,13208332683068297371689),(1298,132506520617147),(1299,9408924972659309617328),(1300,1126032410477502638),(1301,2941239),(1302,132504909947037),(1303,8855464097604278050981),(1304,77078245493997728710770894),(1305,9408965512754818834591),(1306,1148543261587447976),(1307,27038940065497935781015113150859528935513658540036),(1308,16321605477540953080250372),(1309,631424986976148929155303981230),(1310,140203705950380),(1311,137455128584412),(1312,1148550411634352305),(1313,8855464068462723014696),(1314,14698324125),(1315,30225949719762040749342724),(1316,140204444623079),(1317,16712081639),(1318,1062977070912282788),(1319,136905708413157),(1320,1121526065091354820),(1322,136905708077208),(1323,1121531563320615064),(1324,1860043277731438630),(1325,74357424264358147099312296),(1326,1860038329056550937),(1327,136904701681847),(1328,16711999717),(1329,224851805790212),(1331,140204444467390),(1332,31435871794171488485277716),(1333,3800484191129942917140),(1334,3505300258252948807708),(1335,7121303503347090104497),(1336,32644834507279763644121108),(1338,1531276106215915540),(1339,1540279455770402841),(1340,315282212633419801),(1341,3246933234736448290836),(1342,1148550411030347951),(1343,4464580488582167715865),(1344,1148555360108077278),(1345,27203708962205362278154244),(1346,129757137608861),(1347,25233924200),(1348,140203102052525),(1349,1148553161084362911),(1350,4501446939737518915604),(1351,136905372786904),(1352,16712122473),(1353,8560081976655523029127),(1354,17114300509),(1355,140203907653852),(1356,1693419987123503145),(1357,1044962122512498852),(1358,11437553318590417379350),(1359,1387212592770359321),(1360,1121531562649387177),(1361,136904768561305),(1362,136905708413129),(1363,136905708413097),(1364,1148550411500036253),(1365,103366240133141),(1366,1148554810352263394),(1367,1062977070777794597),(1368,8560329682331811217544),(1370,136905372770487),(1371,107603621786168744485822532),(1372,1535784104560762918),(1374,544992735691210772),(1375,1040432131183288470),(1376,9187564042126399799464),(1377,89464347894028006462652423),(1378,1261038135790534681),(1379,51509674085803495879067913687473897476),(1380,1031427681311695017),(1381,1085494515534733448),(1382,1040435979809603750),(1383,125359158239381),(1384,31435871794173687508795433),(1385,9408924972660920205478),(1386,38386715538020300621275180),(1387,9224362934330208755733),(1388,71335183677961894706446504),(1389,70126110225834137407889544),(1391,1040457421293019305),(1392,224853684822022),(1393,1080990362527146057),(1394,122610379243678),(1395,8154330174825319137437),(1397,6247212435628205807655357578928134),(1398,129757607370909),(1399,1697905441721696263),(1400,12027736547755672788998),(1401,8458076795234576041453222296436756),(1402,995377437574103062),(1403,824258248953766021),(1404,27649843304),(1405,869299194304913561),(1406,140203706343614),(1407,140203907670206),(1408,130305551278212),(1409,1148555359436914878),(1410,9150346256868162322580),(1411,1607840598483206217),(1412,2941237),(1413,169880721227796),(1415,112163609419941),(1417,1035953266741813289),(1418,869295345544569001),(1419,71335183677961896854094021),(1420,136905372393641),(1421,13208364209916567396425),(1422,13208904684757167489125),(1423,10330573028282805157896),(1425,132505916580013),(1426,9371702663459204046949),(1427,31133160611322574518927364),(1428,16107118657),(1429,4649007398022665568286),(1430,1540287703315718166),(1431,170427993604115),(1432,13503584176538181550119),(1433,10773348927599706152964),(1434,9076870067985376010409),(1435,9187383869000824160409),(1436,7383678542890939560975766636560425),(1437,837770147548962983),(1438,1130504123328045206),(1439,21761550277852453192908804),(1440,136904767946806),(1441,140204444598494),(1442,136905774579814),(1443,3468384232863321759764),(1444,16107167809),(1445,17047617601),(1446,1085498367650930889),(1447,1148553159742423230),(1449,1072180899670766655730818007062),(1450,129756063826076),(1451,15839494323),(1452,8781690621112601616550),(1453,188022796787734),(1454,3689794711241959579669),(1455,3468384220218870931476),(1456,3468384238360812789780),(1458,1396149973036736537),(1459,74357830308926942525276326),(1460,30830929165428868883472390),(1461,257522661258156416915615301663),(1462,11437445230550093045801),(1463,4464580490782398914585),(1464,15975276698345052209160),(1465,89464348038150891925479432),(1466,38387195256937462955900969),(1467,544992735825158169),(1468,71335183677961894102401192),(1469,230280423279132698003074236420),(1470,7261870197505461475081063447846950),(1472,1540287703315570695),(1474,3800484193328966434857),(1475,1044931881915957285),(1476,11437733496661043765301),(1477,1387199398966370324),(1478,124826276857168574034665513),(1479,1044931881915957257),(1480,59485062437019034444343754795411193860),(1481,89464348029149190027550728),(1482,13134550210374361489413),(1483,13208413748962577948679),(1484,1837538473331605580),(1486,12617969293422789468167),(1487,1842011282874712068),(1489,418884248603820060),(1492,6612798422729536300421297610293289),(1493,299612925046594095316922966020),(1494,36573843362462367538683924),(1496,124836643985882044441247794),(1499,123625283092461392255664132),(1500,8276064947743246359656797374578692),(1504,74961961010689599970934920),(1505,140203907670238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s801694,get4 s801694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s801694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5f605881a510fd 0xc2c1828a1b03e1 0x23da0dec299056e 0xbdc0b341db83e6) (w 0x11d424386fb07fa 0x59e05787250892 0x72c47b824703fd 0xe841f885dd1396)) (q (w 0x6840b3844b07a6 0x8020b3c3b90532 0xc54225822107a6 0x59c15b82f1067a) (w 0x2d743b180af0532 0xac20b3c6bb0532 0x320f8c6270e4a 0x2a1c3bb862d02fa))) (q (q (w 0x23b454587ca801b 0x1c5c23d85af0952 0x207440c89770aa2 0x1d8c2eb856b1042) (w 0xf3c0ff859105a2 0x1af4225839f07a6 0x2ccc10782290ade 0x1db422f819f0362)) (q (w 0x21c43bb868701c2 0x2a1c3b9832f0ede 0xee433986270eba 0x38c06e86230de2) (w 0x1af422541f98776 0x1d8a109c20107a6 0x1b4168814d05f6 0x112c1e983a103fa)))) (q (q (q (w 0xe2413c838d02b2 0x18e432f80e106fe 0x188c378861d0cb2 0xee40fc82130776) (w 0x61400680791756 0x1dbc438883508aa 0x37407187770d0e 0x15c4b58a870eda)) (q (w 0xfc2036c45f0212 0xa7c1d087630bba 0x9c435e868d0896 0x1e3430e806d0c2a) (w 0xeec31186f10c4e 0x2eac1dc81f90426 0x11540c2800d00f2 0x1a1c3b78871106a))) (q (q (w 0x1db406e80e30eee 0x42402b896b150e 0x9dc30a406d88be 0x7e4109806d04e6) (w 0x1dbc43887770d0e 0x61400680791756 0x42407186270f1a 0x11541dc896b01ba)) (q (w 0x15c543876d106a 0x1af4488406d88be 0x38c06e83b900da 0x4245d5876f10e2) (w 0x20d422a800d00f2 0x25ac22f8a870eda 0x1852036c057030a 0x153c22585910292))))) (q (q (q (q (w 0x2bc41f58421148e 0x6c40fd81d102de 0x189c3c687550dce 0x38c06e86230ce6) (w 0x2cfc0c1814c8363 0xfac1f68a370262 0x117c0a4844b148e 0x1a1c36780e10eda)) (q (w 0x1dbc43887770cbe 0x37430e8659150e 0x46c3cf413181c6 0xfec060817303f3) (w 0x744023844b148e 0x5bc51b807b0d7a 0x190434380e10192 0x11543b788710eee))) (q (q (w 0x117c543876d106a 0x187431e8bab0136 0x3064b580e301ba 0x30420d84210b21) (w 0x8a411381310c2a 0x38c313878d044a 0x6c4107821101ba 0xcbc41a84551756)) (q (w 0x1a1c3b788710ee6 0x2a1c3b687770d9e 0x2ec2060c45f12d6 0xb440b786f107de) (w 0x84406081fb03a2 0x1ddc34386cf0362 0x1dcc197876f10e2 0x2a1c3b6883508aa)))) (q (q (q (w 0x188c3138bab08be 0x3064b580e301ba 0x4c613c827d0c29 0x340acc37f02b1) (w 0x2a1c3b6883508aa 0x61402b896b08be 0x84631b88048363 0x291c22584810362)) (q (w 0x4c459f8a3707d6 0x21c43bb86870182 0x115400680790ede 0x117c543876d106a) (w 0x374313878d030a 0x15c4b580e30212 0x4ec1c740c180da 0x60c2d382cf0d36))) (q (q (w 0xa7c0af413184a2 0x4c430a85650d1a 0x2cfc0d186bd07e2 0x12945b9894313fe) (w 0x1d140b781d109de 0x4c6313878d0c3a 0xb3c16882550d19 0x18cc58e413b853e)) (q (w 0x57e16a81c91042 0xedc16686fb05ee 0xfbc06e80e30c4e 0x6c622f84550842) (w 0x60c3468307071d 0x7ec59f81cb05a6 0x6c43b184b50402 0x108430e87450276)))))) (q (q (q (q (q (w 0x1b406081310846 0x37407186b50e7a 0x1a1c0a4844b0c26 0x1e45d587770d9e) (w 0x1db441a8455001a 0x21c4084818512d6 0x117c02b8a870ede 0xb4c0c1838e8277)) (q (w 0xc3c5c981fb167e 0x38c06e813b0346 0x2eac3bb86870d9e 0x115400680790212) (w 0x117c543876d106a 0x1b402b818512d6 0x1204108413b8182 0x80425c844b0293))) (q (q (w 0x1ddc343845f167e 0x60e543876f10e2 0x2160a381430109 0x26c064810903f1) (w 0x20d422a800d00f2 0x2a1c0c2896b0eda 0x50e023845f00ae 0x50c3cf885f1009)) (q (w 0x21422584b90402 0x4ec30a85910306 0x4c420d84210846 0x1a1c35a86cf01c2) (w 0x1cf443887770c82 0x2eac3b9832f0ede 0x20d422a800d00f2 0x61422f8a870eda)))) (q (q (q (w 0x42407186270f1a 0x1b402b896b01ba 0x15b427740858182 0x4c6313875d02de) (w 0x108450d829f02bd 0x184c1c2826d0262 0x1d143bb86b5059a 0x1db441a8455076e)) (q (w 0x1b4311845f150e 0x37407180850182 0x1b60c2805712d6 0x30616a82f70ec5) (w 0x1e7c402805f0fd1 0x214135806d00bf 0x26c07080c90b92 0x20d422a800d00f2))) (q (q (w 0x61422f8a870eda 0x1b602b896b0212 0x112a042c18b0299 0x1e4036801d02b2) (w 0x1db441a8455001a 0x1dbc438818512d6 0x17c22f8057150e 0x38406481090b92)) (q (w 0x1a1c36e826b0136 0x3403c806d0eee 0x25ac3b6883508aa 0x117c02b8a87030a) (w 0x201c54b8808801b 0x200c38c880880af 0x1fac54b87ee80db 0x192429040798fe6))))) (q (q (q (q (w 0x226402b880a8277 0x6643a5405780f2 0x1ea43de8801105a 0x17141b689ba80f3) (w 0x28fc2f587ff0ab6 0x51e40c81438bc2 0x51a0acc481091e 0x564227415f8902)) (q (w 0x117c543876f10e2 0xc0c5c588648307 0x20820c2c551110a 0x67c38c41838306) (w 0xa6c1d082b7101a 0x189c3118a1b07e2 0x56c0b180df071e 0x125c1cf80a10162))) (q (q (w 0xef41ab415b8926 0xbfc44541638742 0x8dc2d789a711ce 0x15442998719098e) (w 0x11620d8c5e112ee 0x284249815b02c6 0x15dc26d827482b7 0x13342cf84a30ac2)) (q (w 0xf74135819f0862 0xd401881ff03fa 0x15442f084531472 0x19dc15983a883f3) (w 0xef423b861b0ec6 0x7e422c816316ba 0xc0c0d8880d02b6 0x1d1441a848f12ee)))) (q (q (q (w 0xe7c2f080a10162 0x112c40c881d015e 0x37c570415982b2 0xe840b183f108b2) (w 0x56e24b84930142 0x1a1c367845f02b1 0x1dbc43887770c5a 0x2a1c3ba86ef0eda)) (q (w 0x2084084800d0306 0x1d4c38e806e82b3 0x27dc2a689d7061a 0x1c8c53a8295057e) (w 0x1f1a0c1c1a7089e 0x2b0a0fcc7f913be 0x37c22c82138066 0x125c24983f115c2))) (q (q (w 0x69c24783a703f2 0x1cf44388352844f 0x1a1c3b7845f044e 0x2a1c3b688350eee) (w 0x95601881fc844f 0x21c439e82270305 0x2a1c3bb862d0ede 0x9520c1c45f001a)) (q (w 0x84e1098459006a 0x5660ac81831041 0xc841fb83710101 0x3b40a985f1026e) (w 0x11c1474081831a 0x12241fb843d07c6 0x28e422c83b70102 0x16bc2da85b90426))))))) (q (q (q (q (q (q (w 0x14cc38c84c7033e 0x1f1c40680ed0aa2 0x1e7c3fc88190f6a 0x2061cf83f90742) (w 0x11ba09bc60f02b1 0x20620acc3f113ee 0x6161cf8183830a 0x61441281431059)) (q (w 0x123c22784510902 0x21cc2e28466830b 0x1f0c03c85511376 0x1e20c6c8051032) (w 0x2064402880d0362 0x2bc247818d02b6 0x1e4405418d873e 0x6340af844a80f3))) (q (q (w 0x2bc03c848f103a 0x20720afc835030a 0x1144240839f0306 0x15445424183889e) (w 0x61640c88050f6a 0x12a457689e30f71 0x84c0cf84cd0946 0x1b540b18ae108b2)) (q (w 0x2064402855107e2 0xe7c05080b1015e 0x614240844b0102 0x28405880af0136) (w 0x124424a8183103a 0x20d4247815f0932 0x18743a840818e8a 0x27dc1d5829d0ef2)))) (q (q (q (w 0x69c22784510576 0x2bc113807882bf 0x20d40d3821302be 0x1db434381370102) (w 0x1dbc438873d001a 0x42454387770c5a 0x12540ac407988be 0x57c57080790922)) (q (w 0x4dc04081a70426 0x1a1c006810908be 0x1cf443887770c5a 0x2a1c3b688350ede) (w 0x2060fc882080f3 0x26ea09bc61300f1 0x57e2e2815986c6 0x26ea0c1c7fb100e))) (q (q (w 0x20843fc85c50716 0x4de09b800d091e 0x4da0c2c04b07b9 0x185a03cc0790c1a) (w 0x62438d845901ba 0x188209bc3ff090e 0x1384378418d81ba 0xfc40e58763084a)) (q (w 0x26fc4e586f902c2 0x1c311824d0c4e 0x1dd4184813f031a 0x1db40be87450d6a) (w 0xa6415c8a7515de 0x117c227845107fe 0x21fc0d0876f10e2 0x4dc54387770c5a))))) (q (q (q (q (w 0x21c4227845114ea 0x18b40be88350ede 0xa64577876d0eee 0xf7209bc45f150e) (w 0x10740f8833b03b6 0x1cbc24d86fb083e 0x1a7c3b1860f08ee 0x1cdc0de81a104a2)) (q (w 0x1dbc43886870d6a 0x2bc3b687750dde 0x28430e862315c2 0x117c14c8aef026e) (w 0x2a1c3bb862d02fa 0x76e0e8816e82c3 0x56c22c81f985b2 0x28414c80e1092e))) (q (q (w 0x1384129856c82b7 0x2d7437881d116da 0xfb423b8bb90ec6 0x1d7414c874507de) (w 0x1d8c17b86fa844f 0x1d1447b84e10d3e 0x8b43b142518532 0x7440f9869f056e)) (q (w 0x10940f883dd04a2 0xa6424d841f083a 0x132c41341f18e5e 0xbb415b819f0c0e) (w 0xce42b0856506aa 0x7445b6854709c2 0x2d7425186f109a2 0x2ee43b18587079a)))) (q (q (q (w 0xfbc1f68477044e 0x2bc3a2848f03e2 0x1c363862315c2 0xa640ad839f0142) (w 0x176c17e4227906a 0x68415a883b0696 0x17f4270422d8532 0x8aa128c1d116da)) (q (w 0xbc418a820f00f6 0x83e128869f0ec6 0xe841fd822d056e 0x124424a812d07e2) (w 0x56c0c3822709e2 0x2bc14c8745106a 0x185c35c866515c2 0x186c31d80070cb6))) (q (q (w 0x59c0ed42278142 0x7c4070845905b2 0x2b840578299106a 0x1aaa0b3c0a10c3a) (w 0xb6416b81d10bf6 0x114c1ec820e83b7 0x4b411682b703b6 0xff40b38499030e)) (q (w 0x112c239848700de 0x1ad42e48161044e 0x1dbc43886410d0e 0x1db43ba86ef0e8a) (w 0x19945708725015e 0x1c32d86170d72 0x4dc050861b0c76 0x1ddc316817d001a)))))) (q (q (q (q (q (w 0x117c543829915de 0x7e2096c10900f2 0x1b4403413788a6 0x178437e860480db) (w 0x88c41082f302c3 0x20143a28299034e 0x56e41a815b091e 0x59e4fb8473090d)) (q (w 0xe9c0ad84911731 0x2bc0d381670896 0x18740de8ae10e4a 0x69c43f80a10c46) (w 0xa640be8aef025a 0x1db4006845f00f2 0x1ddc31686870d6a 0x2a1c3b7873d10e2))) (q (q (w 0x12a42b88b6680f3 0xd8c302412d8b86 0x12c1ed415b8b8a 0x744270417d877a) (w 0x2cb41e98a20830f 0x189c04781bd88b2 0x237446641f1875a 0x7e63fa879b1016)) (q (w 0x25cc107c4650fc5 0x7e43cf862511c2 0x1834253880483f3 0x121c0a5838d03f2) (w 0x80434b87210902 0xbe417781fd0392 0x7c00b80190546 0x1b4c0f880110006)))) (q (q (q (w 0x1a3c1f886730cfa 0x1a1c41a82970d32 0xffc53a87770cbe 0x1dbc438844f08a2) (w 0xb9a0a5c45f150e 0x192c00f80170cf6 0x136c04780e51472 0x107c212849708b2)) (q (w 0x1d1441a85a90296 0x21c422887770d0e 0x23e22f8a870ede 0x612072c67305d5) (w 0x1a641d6841f083a 0x410980e50db2 0x29d41ff808f000a 0x21c4377844f08a2))) (q (q (w 0x1ddc3b787750d0e 0x23e41a845f150e 0x1fe440289f50fd1 0x125424b808081cb) (w 0x424047414b891e 0x23e57c8079001a 0x61609380db0c41 0x9cc50d812b1405)) (q (w 0xb9c0fe8201039a 0x189c00f80170032 0x1ca424d8177030a 0x1a541f88ba30cfa) (w 0x200200cc3ff0d32 0x50c5918a3f131a 0x32440c8b290c26 0x6420f84590fd2))))) (q (q (q (q (w 0x24da00cc481091e 0x21940cf898d0752 0xe7c2a88b23147e 0x73611482008257) (w 0x1dd403c860f0031 0x20d43bb865f0d0e 0x3453a808f0eda 0x1dbc438844f08a2)) (q (w 0x19ca00cc45f150e 0xf7450383ad0db2 0x107422c8031006a 0x1162018c001083e) (w 0xef40258a07006a 0xc434c86d50ce6 0x5643f240358002 0x1fd20acc7f30fc6))) (q (q (w 0x16cc0ac82a51132 0x7f40e481f90b6e 0x189c008801f002e 0x46247849b030a) (w 0x4ae403812b1011 0x217c1cb8a6f0739 0x1fe409583270706 0x1b54044860d0fd2)) (q (w 0x4e434c867d0c4e 0x1a5439480110932 0xffc01a83f11746 0x12043b688350dde) (w 0x21c42288a75089e 0x1ddc343845f0ede 0x1e7a044ca870eea 0x1fe44e7812b90be)))) (q (q (q (w 0x80413588050fd2 0x1264044801f002e 0x2e8c34a87290022 0x1bbc1ff803507e2) (w 0x113c240876d106a 0x1dbc438845114ea 0x1dd43bb868708be 0xffc01a8019150e)) (q (w 0x21c42288a75089e 0x23c3ba86ef0ede 0x1ddc343876d106a 0x4240068079150e) (w 0x724312401188be 0x3240c7880509c2 0x109424a84590fd2 0xd400c8011083e))) (q (q (w 0x114453a848107fe 0x20d43a286ef089e 0x1db43ba868710e2 0x117c54387770ede) (w 0x2ea2008c079001a 0x37c59984590782 0x2b435e821302fa 0x2e8c33986df013e)) (q (w 0x6622486990d2a 0x120424781471041 0xd447440898c26 0x6f2047c493092e) (w 0x1b5404586730cfa 0x740478781006a 0x1ffa06fc493092e 0x4f43fd87f70362)))))))) (q (q (q (q (q (q (q (w 0x123c06f83a11042 0x1fa4309839f0136 0x1db441a87770d0e 0x22422587750dde) (w 0x117c543876f10e2 0x20841a6879e8113 0x1f92044c0890fd2 0x37e3f987e302be)) (q (w 0x16343fa813d1015 0x26c247808901be 0x37e2da84c68113 0x1af20acc5af098d) (w 0x183c044418f813e 0x1e400681090252 0xd5c5b440118022 0x1cdc22c81d10542))) (q (q (w 0x22607084971266 0x1bbc04782a10309 0x4a62fd8762811f 0xc1d281e90785) (w 0x2e8c34a808f0dbe 0x38424b8459006a 0x1db441a87770d0e 0xffc53a87750dde)) (q (w 0x21c422f844f08a2 0x2072047ca870ede 0x6162f08819147e 0x15440d8c51d098d) (w 0x20ac41684a9037b 0x61c3098185104e 0x7a6595841f084a 0x7a20f8c0dd1381)))) (q (q (q (w 0xe7c3b687450c1e 0x2084430880483d3 0xa8409481f083f3 0x201c2a888088253) (w 0x1162113c8990bd6 0x5c0fe83c305a2 0x1d8c313801f074a 0x125441a86f10252)) (q (w 0x7c00b81fc8453 0x89a115cb2f0c4e 0x7c00b820104ee 0x175c2ed862704ca) (w 0x74437882290252 0xfc436f822b0396 0x20d401a86990d2a 0x1fa40f481f9092a))) (q (q (w 0x1db43bb86870d6a 0x120453a87750dde 0x117c227845107fe 0x23c543876f10e2) (w 0x1fb409687ee806b 0x5ba047c7eb0fe6 0xf7a0f4c01d02c6 0x2cc09d81f98026)) (q (w 0x640c783fd1042 0x23c0f4844b0902 0x7240e781d10c26 0x1ad41a0893303e2) (w 0x1dbc43887770d0e 0x11641db87750dde 0x1db441a845f01c2 0x16cc4dd4019950e))))) (q (q (q (q (w 0x2a24193835d058a 0x4ee4108819100a 0x26c24780190fd2 0x124c24b8499006a) (w 0x8a60198a068033 0x8a422c422d839e 0x19b430d80e3039e 0x94e03c87e88453)) (q (w 0x8ac36881d10785 0xeb433a86d3045a 0x20b212ac3ed1772 0x209c2548613037a) (w 0x28542f341bd9056 0x206c136c613103a 0x95459681bd0f8e 0x1ad4247845f08a6))) (q (q (w 0x1dbc43887770d0e 0xe7c543876d106a 0x184c0c241bd803a 0x16a44f98606830b) (w 0x7440c384df0ac2 0x286c47284cc84e3 0x12a414f82d10ab2 0x61440d8763091a)) (q (w 0x123c40c82710d3e 0x1ddc34386b5001a 0x188c313839f0e8a 0x22c03c89d50272) (w 0x20d422f845901c6 0x208400e8a870eda 0x342388477037a 0xe841e1418580f2)))) (q (q (q (w 0x11640e88b2b037b 0x1b8c00280dd165e 0x126c394872b0452 0x1e4006845f030a) (w 0x20d43bb86870d6a 0x61600e8a870eda 0x11ac3c781930239 0x11c028879f0f8e)) (q (w 0x291c1e68647023b 0xc422c80c90116 0x614018c3eb083e 0x1a1c22f85c9003a) (w 0x1bbc3b688350eee 0xd404d8a870eea 0x3403c80110032 0x15aa084c2530212))) (q (q (w 0x21c422584810c26 0x424543845f0ede 0x4ec04741098c1e 0x1b5c0e68590811f) (w 0x72c598868d011e 0x1d8c503829f0392 0x187430b869f0cd6 0xef41e783d30c4e)) (q (w 0x1d5c24d847704aa 0x20d424782290e52 0x7c419c8160811f 0x208400e848f011e) (w 0x9542ef408f8136 0xf045968b2f000e 0x20d4229808f03a2 0x474503408f803a)))))) (q (q (q (q (q (w 0x291c3b183cd05a2 0x19ac24d83ed08ee 0x189c30b87290d3e 0x32404580e30452) (w 0x123c047845904e2 0x208400e8745106a 0x26c41a80310136 0x12a40d84031803a)) (q (w 0x1fac3f6884d0fde 0x9bc10f827e811f 0x2ea414f866f13c2 0x58c5778213045a) (w 0x1ad411486df03d2 0x1db441a87770d0e 0x6f434c411d803a 0x1409486f10dca))) (q (q (w 0x1ddc35a876d023a 0x47622984950922 0x2ea414f866f0dad 0x4ee36f8aef045a) (w 0x64018860d0239 0x1bbc3b9832f006a 0x1a1c3b788710eea 0x2a1c3b687770d6a)) (q (w 0x258208ec5c908be 0x123c0b0880510c2 0xc422584811042 0x1dcc19780350032) (w 0x1ad434387750dde 0x124006876d0eee 0x2a1c3b788710b92 0x1e4084845f0022)))) (q (q (q (w 0x93c1aa416183de 0x1cbc14f80130d92 0xb64059840507fa 0x1af4595849b05b6) (w 0x2cbc5c0841f08a6 0x15c0b081d104e2 0x1784225848108e6 0x117c2e488210062)) (q (w 0x1ddc34386b5091e 0x1d1441a876f10e2 0xcbc3ba86ef0eda 0x42400c8a870ee6) (w 0x3403c8011006a 0x7e2018c1ef0092 0x9ac02f405787fa 0x38c35e89d50dba))) (q (q (w 0x172422c80c90116 0x1db441a87770d0e 0xd404d81090032 0xc424a804900f2) (w 0x1dbc438844b001a 0x117c0f78011150e 0x176c14f876280bf 0x1b7c37286910d6e)) (q (w 0x1b741e189e104ee 0x4ec0b740018002 0x1a1c35a80010452 0x63b688350eee) (w 0x63c5d180570165 0x13b4414405782fa 0xb242f98885098a 0x89c2d685b50b6e))))) (q (q (q (q (w 0x7f407a88190392 0x26c009801b015a 0x87c346401b876e 0x2ea414f866f13c2) (w 0x1b7c5778213045a 0x400d822902de 0x1ddc34386b500ae 0x1dd4377876d106a)) (q (w 0x120401884950922 0x2a1c3b788710896 0x42402f845308be 0x3403c8011006a) (w 0x1a2a000c1ef0092 0xf0c1ef81f703e6 0x1b0434986e50626 0x1bc4203840507fa))) (q (q (w 0x2e8c0ed81cb0696 0x23459781f10252 0x1db40008005013e 0x1bbc3bb86b50ee6) (w 0x1e401a81090eea 0x112c01884950922 0x44543876f10e2 0x3402f845308be)) (q (w 0x7bc03c87e903de 0x7dc34e826e8003 0x21200dc61d167e 0xbec122826f0442) (w 0x281c16887630bb6 0x196c30e8b330036 0x15e30b866b000e 0x1a444bf8141045d)))) (q (q (q (w 0xb540e581f300f6 0x1ad43b185db0bf6 0x17e31186410d0e 0x7ec0cf89e700d9) (w 0x62a042c29705a2 0x89403d814d0106 0x8040ff883b0396 0x1d8c02f85db05f6)) (q (w 0x100c3068057010a 0xfc41fd83a10802 0x190432f86870d6a 0x189c224839f0136) (w 0x7404580070cb6 0x1c306808e800f 0x189c31d86670d3e 0x22c07189d50452))) (q (q (w 0xe7c00e811d08b2 0x1ddc343845f0002 0xd4543876d106a 0x12403c80110032) (w 0xc424a84910212 0x61a000c1ef001a 0xa5c09b82d50bfa 0x67c03683270592)) (q (w 0xe8400d860d03f6 0x124404d810907e2 0x8ac1cf8031092a 0x2e0430b866b140e) (w 0x117c3b688350e8a 0x40e886b5165e 0x3403c8035003a 0x2a1c3bb86870092))))))) (q (q (q (q (q (q (w 0x1e43f481ef0022 0x1afc5bd400783de 0x2cbc5c080070896 0xc424a800103a2) (w 0x1e4006845f006a 0x1ddc34386b50092 0x1db441a876f10e2 0x60f78011150e)) (q (w 0x1fb2003c29f0181 0x1f043f287f302f2 0x660458a388023 0x1ed200ec3c308b1) (w 0x3cc16f40318332 0x1fa40128804806b 0x1c2c30540258f3e 0x22241a48b2a80af))) (q (q (w 0x1e403a405f95aa 0x21c4227809b03de 0x1b622f8a870ede 0x1406e89c90039) (w 0x441938396803b 0x124c24888050256 0x74419c841f16d2 0x37459781f108b2)) (q (w 0x16247845f000a 0x744003816d16f9 0x1e3a284a509de 0x2014008812b135d) (w 0x12b424781ef000e 0x2a643bb86b50eda 0x124c37a400788be 0xe9c3628007092e)))) (q (q (q (w 0x124c361800680eb 0x2ea4123805f0c8a 0xa7c16d81a3083e 0x73c1098b9708b2) (w 0x1b8430e80e315de 0x143a2868700ea 0x244422583a70756 0x1db441a876f10e2)) (q (w 0x117c54c87770d6a 0x3403c806d0002 0x992003c1ef0092 0xa7c16d81a3069e) (w 0x38c57781cf0426 0x124424a86f50c3a 0xeac1d38005000e 0x21c441a89110896))) (q (q (w 0x1dbc3b686b50d0e 0x117c0368a990eee 0x7bc0248079001a 0x1e40a480058002) (w 0x9c4e2400783de 0x16343fc80e5139e 0x126440287e90256 0x3403c8049000e)) (q (w 0x9e00084ad03de 0x2e5c4ff8b951391 0x1ddc35a84a51446 0x1d143b7873d10e2) (w 0x422f8a990eda 0xa5c0cf82c280bf 0x1ddc3438aef0426 0x1872036c76d106a))))) (q (q (q (q (w 0x11441d583a3003a 0x1bd4370806d031e 0x12403c8025090a 0x142398481095a) (w 0x1dbc43887770d6a 0x9c54c876d106a 0x1c24a800108be 0x1fa419381ef001a)) (q (w 0x1640281ef00f2 0xb14305870b11d9 0xa942e285e11246 0x763fc8821000f) (w 0x964108a1f1651 0x3424780050ff2 0x7bc03c87e903de 0x1b647685ee804f))) (q (q (w 0x9e002860f004d 0x2cac5b481cf1265 0x9c3bb86b500be 0x21c422583a71222) (w 0x117c0028a870ede 0x7bc006841f0002 0xcec10a872a80eb 0x1cdc16b849b067e)) (q (w 0x68c22885a913aa 0x27dc1d389ff0352 0x403c845f1746 0x1cf443887770d6a) (w 0x9c0028a870ede 0x1ee0f7800d08e6 0x384041c26d0f8d 0x17c03a881b08b2)))) (q (q (q (w 0x1db441a800d091e 0x117c0028a87004e 0x20840f780790fd2 0x2e5c59780b280eb) (w 0x15ec473408583a2 0xfdc042881b0b86 0x1fa43da88bd0916 0x2e5c0988270810b)) (q (w 0x179c476881b0486 0x207450a88570117 0x21ca046c8210c26 0x184c40e8a150116) (w 0x27c046848d0826 0x124c3e380850272 0x208403a83ef08e2 0x123c02480790fd2))) (q (q (w 0x1d143bb86b5001a 0x244422780270eda 0x1dbc438844b0756 0x117c0f78005150e) (w 0x123c04140018002 0x22422840499042 0x7c40e784850d7a 0x125c1a0893300f6)) (q (w 0x21c43bb86b508be 0x2a1c3b688350ede 0x42398027000a 0x206a03ac1ef001a) (w 0x17c03a87e90092 0x3403c800108e6 0x183c01381ef000a 0x2edc1f84001800a)))))) (q (q (q (q (q (w 0x113c225809d074e 0x242002c45f089a 0x1411e400d824e 0x1db443888351222) (w 0x1622f8a870ede 0xf62013c29915dd 0x2b82024c41f083a 0xc8c1ae405f804e)) (q (w 0xe5a03ac39b073a 0xa24193807986ba 0x3ec3da407580ea 0xe74144835c80f7) (w 0x21143df4083872e 0x1fa40578030810b 0x22e42287f88113 0x14d40da8553099d))) (q (q (w 0x23e35a8844811b 0x1da2048c45f1579 0x181204fc0ed06ea 0x3b41ba886f0b6e) (w 0xfb424d40b38b8a 0x56c3fc40c187d6 0xc643e041098bc2 0x26c03d89790f5a)) (q (w 0x124c002411d814a 0x1e7c084811d092e 0x2ac3cf4005891e 0x1604880050213) (w 0x2461ad88790725 0x2062002c0051041 0xe1c193811d82e2 0x117c55e809b0f3e)))) (q (q (q (w 0x21e2002c0050356 0xb2c16288a5054e 0x24744494131864e 0x4ee00087d8826f) (w 0xd740a0c8790735 0x526041832b0636 0xc9c09b414d8112 0x16042718204826f)) (q (w 0x85c14481b311a6 0x4dc4da855f0c02 0x104c08a848d07ea 0x4c443980bd0106) (w 0x20e2f0832710c2 0xc5c54488791145 0x2af2041c3270106 0x117c09d8083029a))) (q (q (w 0x21e2002c005091e 0x4561ce839706b2 0xc6c4cf88791341 0x14410414d822a) (w 0x56e51989aa800b 0x586476837714f9 0x28540ad85b3058a 0x129425e416d8bc2)) (q (w 0x16cc153877e82f3 0x160028804830b 0x62e3f180ab0f31 0xc04170816b012d) (w 0x17143b4821b0556 0x17e22f805e812f 0x11620b5c03308b1 0x38449981f1173e))))) (q (q (q (q (w 0x64e59583f10682 0x1e7a0d1c5231535 0xef422c41a9870e 0x125c24981928363) (w 0x5b60b6881c837b 0x73641087c70c26 0x1f1a0e7c48f092e 0x124c0e6416d82da)) (q (w 0x1ad441a81cf0326 0x7454387770eda 0x14247845f0136 0x117c55e83a70756) (w 0x74220844a803b 0xddc4dd401d88be 0xb1c47685b3030a 0xdfc40c81b902e2))) (q (q (w 0x26c247813b1042 0x2a1c3b78871089e 0x76002845f003a 0x15e2f085c500ad) (w 0x1424780250039 0x1e440578796803b 0x2ac3d040258f5a 0x2f0c40d41858fd6)) (q (w 0x10941b281cd903a 0x7320e7c48f083e 0x2cac23b86f3094a 0x184c39b848f039e) (w 0x1cbc060876d0e8a 0x1dbc438844f00be 0x1fe414c873708be 0x1454387770d6a)))) (q (q (q (w 0x30600e87e91032 0x6c20e6c0af0f69 0x743f441b181c6 0x7a646387b4839f) (w 0x14d4046815902b5 0x1f1c2f0881d0aa2 0xa6439b813b0c26 0x123c3fc80c1039e)) (q (w 0x112c1cf87770d6a 0x14543876f10e2 0x2c6a046c82108be 0x12241fb40c18e06) (w 0xc842ab88af0be6 0x20743da836d0aea 0x21c422780af06e6 0x26ec3f48a870ede))) (q (q (w 0x2342e2845f11ce 0x14309848f003a 0x58442b40059042 0x15e02b88ec803b) (w 0x189a046c45f14fd 0x41c06580a9173a 0x32e070845f107e 0x187405480d501f1)) (q (w 0x5740f882db0072 0x195c43888350196 0x1dbc3b687750d6a 0x117c0468a870eee) (w 0x22a2065c0e10002 0x5662f080050902 0x2cac20f808d0f3d 0x1fe40ac87b5090a))))))))) (q (q (q (q (q (q (q (q (w 0x1922046c00508e6 0x1cdc2d48b2913fe 0x21c439e845115ae 0x2a1c3bb876f0d6a) (w 0x117c3cf8ba307fe 0x120443085e108e6 0x1e7a0acc497000a 0x121437a83f10196)) (q (w 0x23424b87f902b2 0x135a046c00508e6 0x7459440cb8902 0x120424782110f8e) (w 0x14ec104401d800a 0x203440c80690372 0x2b422881630756 0x6f40f884590392))) (q (q (w 0x1ad443888351266 0x2a1c3bb876f0eda 0x32c24282110682 0x117c3ec87f901c2) (w 0x1423984810002 0x206a00ec01d011a 0x3240e481e512ba 0x21bc20f842505c2)) (q (w 0x17143e38b2b06ea 0x26c3da8bad090a 0x1e7c1088007117a 0x11cc240848f08be) (w 0x1f6400e82a5000a 0x23743b840078002 0x15a046c1b3036e 0x1c04689170662)))) (q (q (q (w 0xa9424780010fb2 0x227a003c7e9003a 0x2ec007401d81de 0xa2c10d4057816a) (w 0x4bc0c640ad8506 0x114400f861d03e2 0x9c14c805f0576 0x18b435a877508be)) (q (w 0x19743b788710eee 0x35406c80f880bf 0x52c5d140b588be 0x2d422883ff08e6) (w 0x1dbc438876d106a 0x1dd43bb86b50cae 0x2ee000845f0b96 0x28a065c48f0101))) (q (q (w 0x2ec06580a381a6 0x195c4388835016a 0x1dbc3b687750d6a 0x1e7c0d485cb0eee) (w 0xabc002800108be 0xc1457940bb800e 0x129430e829d0572 0x32e43884510756)) (q (w 0x35640288c506cd 0x51c4ff8a8112d9 0x1cf443885e1103a 0x35454386130ede) (w 0x120422f87b51746 0x125c3fc800508e6 0x35624780bb0102 0xe3c14d89e51111))))) (q (q (q (q (w 0xce44c5804d1036 0x18b43a288190ae2 0x239c4dd881d0d9e 0x184c3bb876d0286) (w 0x20141868177150e 0x354057848502be 0x1fe42e28081092e 0x142398481091e)) (q (w 0x2b84228404d800e 0x2cac24d83ff0e5e 0x17c38f40d588e6 0x11cc06a806f0e4a) (w 0x1dbc438845f004e 0x2014462814880bf 0xa643da805f0e6e 0x1bd202fc7770d6a))) (q (q (w 0x63442f861d092e 0x201400f813f0292 0x262c43f82b908a2 0x21c402f80af090a) (w 0x1ddc3b787750c5a 0x1342e580270532 0x422f80bb0fb2 0x16003800508e6)) (q (w 0x1e3e9815f0fa9 0x86a026c1b9122d 0x208202fc37106d6 0x262423c4005800a) (w 0xa0414480968177 0x6204bc363072a 0x3244c440198162 0x1f443e987d512d6)))) (q (q (q (w 0x4f43f240d58002 0x10bc250412f8fea 0x1da209ec9bb126a 0x155c423413f86da) (w 0x51e064896a8287 0x189c25a833d0ec5 0x168c12e88ec8297 0x155421f8b4d0bda)) (q (w 0x127424f83f682b3 0x2b42bb859e82b7 0x17b4205831f11da 0x5862f085550bd6) (w 0xaec15c86f70295 0x1fc022414b88a2 0x127c51d404583be 0x21b405985b703ca))) (q (q (w 0x1fe2e2837510de 0x155c10682370be5 0x2062059c5410516 0x1fa20b1c7e911e6) (w 0x920c6c7f9117e 0x26c097818d0262 0x4be0d580051426 0x1fa406482a50175)) (q (w 0x2ee09787f90f3e 0x4be240820f0fe9 0x12042f0899b0bdd 0x2ee05d812f0fd2) (w 0x2ec097cb770f3d 0x2344fe40bb800a 0x6340858074831b 0x1fa43fc88051312)))))) (q (q (q (q (q (w 0x4c440240d581aa 0x1d2085ca130136 0x42c070880510be 0x63624088608217) (w 0x20120a9c13302a5 0x35409d810b031a 0x2ee3f480050176 0x34c152886f0f8d)) (q (w 0x25ac064879f0ff2 0xf8a06ac7e9000a 0x4bc06a410b80c2 0xcc416140d5800a) (w 0x6361528771011a 0x20740b6816102b5 0x26c0b6c6130f8e 0x2a1c3b78871089e))) (q (q (w 0x3240c687f901c2 0x422f87d912d6 0x1fa400280bb01aa 0xb1c04987828357) (w 0xa94046818d15ee 0x40b687d8811b 0x174022806c82db 0x5b405b80bf001e)) (q (w 0x20d43e38455076e 0x25ac3b680c901c2 0x178404687f9150e 0x1204000845f0fb2) (w 0x6ac00280bb01aa 0xc0c42b40458fd2 0x12044378297082e 0x1b63e3845f16de)))) (q (q (q (w 0x206205dc01f0499 0xe8c06ac81b15be 0x1b20b6c80d0776 0x25ac3fc80c901a6) (w 0x143cf81a916ee 0x32036c045055e 0xcac1ca400d853a 0x20141b1813f0512)) (q (w 0x51e0a380010fb2 0x1fe4070885f0291 0x1f64402896b028e 0x150451341478002) (w 0x122448883f7101a 0xa2c45788190902 0x184c40e89770286 0x117c05787b5066a))) (q (q (w 0x1784543876f10e2 0x1f643fc80c9027e 0x15742f841438002 0x127424f830307ee) (w 0x3dc3e3808115d6 0x1fe4064813f0bc2 0x52c05d418d8902 0x2ee228844f0576)) (q (w 0x1ed42ad83350be1 0x222406584831032 0xefc26e85650d1a 0x2afc172881b0392) (w 0x2ec14b85a90536 0xf3403480b3103a 0x8742e285e10e8a 0x12043fc80c9027e))))) (q (q (q (q (w 0x11440c680db07fe 0x1dbc4388143089e 0x1db441a8455006e 0x2a1c3bb862d08be) (w 0x51c4b580010fb2 0x5b4002804500da 0x1f643fc814308a2 0xedc3b788710002)) (q (w 0x2a1c3b6883508aa 0x140a3896b08be 0xbd2059c04500da 0x15c05d805d079a) (w 0x117c2e48b050136 0x3744c587b503d2 0xdc059829901c2 0x18b4438883508aa))) (q (q (w 0x1ddc3b7876d0192 0x1b40a38a8712d6 0x14000845f0fb2 0x156c0394005808a) (w 0x1672016c02d0ab2 0x11629485710516 0x15e1ca8a1d12dd 0x23a2002c0051041)) (q (w 0x16e439c406d8756 0x2ce2978073957e 0x2ee3fa88bf0f61 0x554048c1350121) (w 0x105414880708197 0xd6c06581510726 0x6dc3da87c70122 0xc9c03d82cb0366)))) (q (q (q (w 0x246052879e80e3 0x1c6402809b00e2 0x32e3fc80d913e1 0x195c43888350169) (w 0x1dbc3b687750d6a 0x163406dca870eee 0x2cea09ac0010f3e 0x1f1c1ad89a50602)) (q (w 0xe0c0498095167a 0xc9c07d82a5162a 0x117c0b9812b0196 0x21e404a88748197) (w 0x273c19381b7001e 0x3943048361054a 0x4d406587c70ff2 0x1424c80710197))) (q (q (w 0x43cf80db0276 0x1409d849900e2 0x36e078800e80e3 0xdc416f80e581e6) (w 0x1e144ee88ed03ba 0xd60f1803481e3 0x1c63f480711009 0x1c4097809b0b19)) (q (w 0x3cc065813a81e7 0xc9c13488988197 0x12042a4893c826b 0x86c43c8a1c8287) (w 0xc9c58a88990bca 0x34c4ad84810ff2 0x4ec22f80cb0f3e 0x1c4097807101e6))))))) (q (q (q (q (q (q (w 0x26c05280ba8197 0x24c59e40f396ee 0xa944d685ef001e 0xb7c01080da825f) (w 0x4bc47681dd0506 0x2024591805f006a 0x117c4ad860d0902 0xc0410d402181e2)) (q (w 0xb7c00781dd012a 0x6cc02f8b3d006a 0x3c41528917135a 0x23b402f88c0806b) (w 0x8406480350662 0x7741418b8e8043 0x5d447685410202 0x23cc05d89dd1212))) (q (q (w 0x2b410540358fea 0x17940f180610a82 0x1342f7812f1212 0x11c102404d9646) (w 0x5d40ee82830202 0x13407a88ed0582 0x202432b8871006a 0x183438a870d0902)) (q (w 0x1f14069845712b6 0x2ddc3fa80f30042 0x1422f80cb0f36 0x863f480710276) (w 0x217c3e389630491 0x8419380050932 0x1360738152806b 0xd6a01ac0351009)))) (q (q (q (w 0x2bec1ce805f8512 0xd601a87e880c3 0x20340e4805d11bd 0x1ad433082dd001e) (w 0x206414b82a9103a 0xb143068715036e 0x3ac1a882cb02e2 0x217c2c6832701c2)) (q (w 0x25ba038c1730062 0x2c5400e809586be 0x1dc093806c803b 0x22140b481651032) (w 0x120c331887112ca 0x1c3440e8481090a 0xd443068a130e2a 0x743fc80e101d6))) (q (q (w 0x1e3c007802f064e 0x2dc05f803110be 0x5cc0cd80710136 0x8409d800508be) (w 0x21f440e401d806a 0xc9c002860d0043 0x1fa4402813b003a 0x114400983da803b)) (q (w 0xe94541402f874a 0x1dbc438802e806b 0x1fe2017c7750dde 0x12944ff406d82c6) (w 0x72038c73d10e2 0x2cd200ec0050c1e 0x1de2e38adf0b06 0xaf205dc85f12d1))))) (q (q (q (q (w 0x130c2d489d70622 0x1cfc384862d1176 0x207205fc4510e0a 0x183c30688050176) (w 0x1daa05dc0050932 0x7422f80cb8212 0x2ee05d87f881b7 0x7a408d40db81b6)) (q (w 0x29a073c09b015e 0x298c00b801f132a 0x422f805901f2 0xffc1f88449003a) (w 0x195c00284950922 0x1dbc43887770c5a 0x117c2e5876d106a 0x12441ff8ba30f3e))) (q (q (w 0x2ec06d8005092a 0x1645b7879e80b3 0x16605d801d08be 0x1152053c99f072d) (w 0x1ca05dc3bb106e 0x19fc40c40738a52 0x7740cf899f017e 0x1a42a088df041a)) (q (w 0x206c1dd83bf101a 0x20d44a280c900e6 0x12142418701076e 0x224018845110c6) (w 0x201440e89690526 0x1422f860f0c1a 0x120402c801d055e 0x7422f80cb0ff2)))) (q (q (q (w 0x14d42a880de817f 0x71c10340cb947e 0x8ec10d40db8046 0x267c1ca85f306b2) (w 0x150446f820d03ba 0x20641d1880d00d2 0x201440e82930196 0x1204002860f0c1a)) (q (w 0x352065c0bf073e 0x117c22a83b70776 0x23ac4b440d58746 0x201440685411782) (w 0x183c306881d0f3e 0x20d422a83b701aa 0x172c3bb876d0cae 0x1422f85c90196))) (q (q (w 0x2fc224839f00b2 0x10f42c240bf8ff2 0xd6410d88d511b6 0x82c0ee899f072a) (w 0xeec40680690a82 0x11541db80731036 0x284c38080c9106a 0xa4c4b48089089e)) (q (w 0x183c3068805103a 0xabc00285f508be 0x1e7c05f8059003a 0x117c00e80bf16de) (w 0x8940d740598ff2 0x402c87d8817f 0x1e7c0f48b0480b3 0x24a41ec40cb8136)))))) (q (q (q (q (q (w 0x1dd43778035005e 0x7c25a8a46805f 0x35622882bb07fe 0x3ae05780cb0fb1) (w 0x42e4802f01aa 0x1d94438862d004e 0x17dc37984950922 0x3245b281f10ede)) (q (w 0x142fc82d708a6 0x172c3bb86b50532 0x9e00e845f00b2 0x32401380eb089d) (w 0x17242fc82d716ca 0x1dbc43882990002 0x172c3bb86b50eca 0x1402c801d08be))) (q (q (w 0xbe05780ca804f 0xc0c402812b0041 0x1f6414c802f0572 0x1d9431680010b92) (w 0x183430787770d6a 0x117c2e58b77000a 0x74013896b0192 0x21ac450400180b2)) (q (w 0x2443da4005965a 0xb7c1338582803b 0x7940598abf16b2 0x9e01a84508043) (w 0x9a017c03d0415 0x440f402790e2 0x2462a1880c80b3 0x8e2059c52d1205)))) (q (q (q (w 0x6d422140cb8a72 0x67c04d88ba81ab 0x13a2075c2c3058a 0x11c1ed40f18ae6) (w 0x86c485897081e7 0x1144495883e81eb 0x426141820c8203 0x24c2093c3a71745)) (q (w 0x23ec07c412f8136 0x1abc35988710caa 0x154429a84c88277 0x52e1998938828f) (w 0x86a0a8c55b0435 0x23b4564897d0886 0x54e104820d04ae 0x5560dc80690a76))) (q (q (w 0xfa2084c53f0211 0x10c0f64163876a 0x824163825715b6 0x11a40348543166e) (w 0x10e44885bf0b66 0xf9c1f9842702c5 0x123c477873a82c7 0xfcc2a48a310976)) (q (w 0x25920b2c7610bd6 0x2dea0b4c93f1172 0xf6c48880490026 0x20d437788c308aa) (w 0x374071873b0e82 0xeec53486cb097e 0x21ca009c3a3094a 0x54a024c9c70abe))))) (q (q (q (q (w 0x27343d241538372 0x1c0441a874514ee 0x5b61d183bb08a2 0x2c6c1ec85610d59) (w 0x1abc16b41758776 0x4140688a76831b 0x36432a88fb0206 0x6ae5b8871481a3)) (q (w 0x4020d7c53f0ba9 0x2a820dec0a50302 0x4a431341cf8b7e 0x193c1e083f11072) (w 0x24b44988473092a 0x3640c08b47107e 0x20e441a819283bf 0x24c432783bf0906))) (q (q (w 0x60441f8b47125a 0xa4580419381b2 0xb1c014c4cb0992 0x1c4a0f1c5af0b66) (w 0x42a0f6c3c103ae 0x86a085c3c7087a 0xb1416582a70366 0x34435980cc83e3)) (q (w 0x101453840cd8c4e 0x26c0a141f7874e 0x17b444c8143833e 0x16b42c586cd094a) (w 0x2cc2e783271036 0x173a0fcc819100a 0x1e7a102c8990b5a 0x241c225420f88c2)))) (q (q (q (w 0x84e55b844a8423 0x33401c86b305b5 0x18d40c08a7901a2 0xeac22483f11746) (w 0x33606c8461074e 0x169201cc03905b5 0x1c4447d87490f16 0xefc24a856708aa)) (q (w 0x85658c881c81a3 0x161c5a542218ff2 0x23604687f8844f 0x1ac19381170229) (w 0x1fe42e085d1100a 0x1e7c110808d044e 0x162458d406b80b2 0x150c52a408d8e8a))) (q (q (w 0x3dc113c2390b82 0x6e40f185ce8453 0x8a43fc41e38a72 0x1ae03580590457) (w 0x54c031805d001d 0x6f2116c4eb0a6a 0x23b44bb422f8746 0x104c23e848c846f)) (q (w 0x9161d18964847b 0xa60b8897d0051 0x173c0b8c5bd1041 0xb1c08c8108848f) (w 0x4c075819f11da 0x206c40c83a3094a 0x8b422d88510b66 0x2cc03581af154e)))))))) (q (q (q (q (w 0x17d45a580f700b2 0x3ae23681ae8027 0x1b342c581430bd9 0x4262d683331152) (w 0x24c4066c4910199 0x740c081bd168e 0x34425281090f6a 0x215440d881901b2)) (q (w 0x7bc00080eb079a 0x116c55383430166 0x6e40a340eb835e 0x2a9c2d780eb0213) (w 0x1642fa80131696 0x14fc123401380d6 0x1c02035c01300b2 0x12044888211011a))) (q (q (w 0xe8c22e83bb02ca 0x206440685e1094a 0x14e42a1881b1696 0x1ac059881d048e) (w 0x233a009c0590026 0x236410806b88da 0x16b4193897703f1 0x6bc553880508b6)) (q (w 0x30412240eb8a7e 0x206c0f1880d1032 0x11a442c40c18166 0x158c19380c08287) (w 0x2cc40d881d100a 0x1640a1801301d6 0x84622e880c82cb 0x59602c814302ca)))) (w 0x173c0fc81b90b15 0x158c19380c10a86 0x2cc40d881d100a 0xc181d6))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,991336),(2,3800484191129942933526),(3,9408839369072419717160),(4,995384038536683655),(5,98966516727957),(6,130868175467782954218061843),(8,67102024383988087071866910),(9,815244448266461236),(12,16322454054790491575328774),(13,421971237936866459912162554896454367887364),(14,10470227989),(16,76775645023126360302100630),(17,1044931881915957381),(18,98966516727829),(19,1032469196841926756299633213446),(20,70126147047257542822797476),(22,4807498111846854990457324042256517),(23,70125298497036199161831590),(24,106113677860892),(26,3320765254175459262470),(28,11437301115362016935943),(30,113263121064073),(31,9076653868811560329348),(32,126457663250583),(33,616563055752248283043288350873),(34,9408924974859943256233),(36,1148549861677170860),(38,549711874266461908909560070291),(43,869298094457880748),(44,2031720),(45,972864940955279495),(47,869299743322611871),(48,7121289982101303845017),(53,140204444287128),(54,761189707597398068),(55,191321265004572),(56,15385052988466640126029),(57,8892371083905859920022),(58,1148524019999645856),(59,76775645023141753464930473),(60,1148524020469432480),(61,106113676853276),(62,106115020087441),(63,631421962337012868181298192534),(64,122054246842398),(65,9408839382824167743641),(66,93697949837745357125492776),(67,4868288397835182769117675557847176),(68,869293694934786069),(69,1396215944204165151),(70,136902620676222),(71,1950092727203307551),(72,136904835407944),(74,106115691372716),(75,631424985020559844320461725848),(79,9408663730893022814361),(81,10330573027183696257049),(83,106115624190112),(86,132503634845865),(89,16711999657),(90,71286788699943491351552011331432554516),(92,103366241001619),(93,31435871762646291093946376),(95,10773348932546904498180),(96,75262310753543511977164864),(98,71939646596761015184359593),(99,140204444623077),(101,136904567087273),(102,1416234809969399535806182248952545770842947609),(103,614091105789481492201461710984),(104,4685941425714227699774),(106,1044961022799356073),(109,70126110063690805182537894),(111,1130533264413204676),(114,100615985488004),(115,5645379301269576073237),(120,74357830281905344559308966),(121,99136972084698533400723524),(122,77075957791451526288629917),(124,846853755896494441131126472724),(125,106113677893662),(127,8412584591855373287478),(128,3246933231986259730452),(132,1085493419445756073),(133,72846340853387245947003015),(138,869298094457823392),(142,846776247090577508),(147,3726661187137933189148),(148,124833028428547197332021267),(149,106113676853272),(150,1148550411634647206),(151,5497544113511823777814),(152,1148524019999645844),(154,120959232549012),(155,1148550409084117161),(157,11474325222190267678740),(158,1148553159540981918),(159,1148518521837527190),(160,869299194170777760),(161,136902687924377),(162,14765490302),(163,1085493419445657764),(164,140200685936800),(165,99516809453721),(166,106115154387104),(168,130307497345198),(169,1044961019779424392),(170,1031434827734524057),(171,72543961883070644891132052),(172,9224457531922079883445),(173,140202699489439),(175,140202632290487),(176,1148550409889423529),(177,70126110225837436143992964),(178,6678482547141046501428),(179,881518488354874911593370779676),(180,56826191909832180303069252),(181,1540279452548800519),(182,4868154677035538914306515882401812),(183,30830486416546749686530052),(184,16712130686),(186,487338852667256153530471689934920101732420),(188,13134568226422474448932),(190,99135754527523827859398663),(193,9408866420359413891126),(194,1026919681288339477),(195,108202919607636518030991401),(196,30226576990126443101126660),(197,819754098428919829),(198,1873531533537984534),(199,418877648245268486),(201,20937430239702020023412677609206743044),(209,1040457421158686884),(212,12080840725),(213,12654862765077332918280),(215,136905372663977),(216,1540279455971729415),(222,3246933237485361405977),(223,1044961022799421613),(225,887308094182588581),(226,8412562074958963245224),(230,10469416981),(231,136904701575337),(234,11437445232199360462895),(236,487301631484059925331918020952225086611460),(237,68629671273075783261677231825687486486),(239,172880558194176511808024762687912895741956),(240,9076883578782177681577),(241,1121522214719889577),(243,1040442026653720711),(244,88520953937948),(246,31435871735610398470225927),(248,846776247426293908),(251,31435797993687144550998036),(258,1121523865329606837),(263,1245273),(264,1638489),(265,881516075889698465955963404356),(266,136901479964784),(272,136900539973686),(273,7261835529744121302002566739337252),(275,136901479964824),(276,136901479964697),(277,136900539498521),(279,30528623901024870159589401),(283,1126032413363183790),(284,16712007863),(286,130307094978716),(287,137453718986926),(291,16712007806),(294,841829453106500179803148173316),(296,59489240672820323180530519413730222121),(304,8191178623676855869590),(322,106115355779217),(323,132504104681649),(326,108203546837467422882455593),(330,11363487112520941248532),(367,104465886920854),(395,1031430430090764457),(398,103915996954781),(400,12685000861),(402,100617461932185),(404,1062975421308764229),(407,3481969),(429,106115691282591),(430,140200686117036),(434,13208364209916567396422),(438,140200551833772),(451,12079800341),(456,869298094457749649),(499,70126110225834137407783044),(504,224306412503116),(516,105015844151461),(520,13758931132),(626,9408961004756541432034),(627,1540282755513245727),(645,59489605721532379004811555042629328966),(714,1148553161084510389),(722,7748766872050519959116362566647870),(725,235303676428338),(733,1148542163887775922),(771,140203706269886),(779,213856219611140),(780,11437553313091718209561),(783,89767428043307229095829545),(785,222652312633348),(787,224851335888900),(788,1878056576125435977),(789,76775866208404963610247316),(790,3547445),(791,106115489980583),(806,15839232179),(809,10367538566328553340936),(810,3514649),(811,3547417),(816,250092300385911634847986851862),(824,402913099869169875388582631721283182804996),(826,3350821),(834,3481897),(835,3547433),(841,224854020571180),(849,2531609),(850,160950945671151468505186172948),(858,3547447),(869,463926291855605782),(870,135802303979668),(874,30226466255621554296102916),(886,3481929),(889,229256362475570),(891,11363649242107861958661),(899,32644834507276465109278756),(903,140200014921903),(905,257522661258156416915615301654),(913,881506399244266231986032812052),(915,107598382910851808959569961),(918,126034354072493372836585513),(920,1026930674324283433),(921,1955584580685928644612),(922,762589200042650530363560067078),(923,1396151622304153631),(926,3416421),(927,3481957),(930,3383655),(932,3481959),(935,31435465907250673673076744),(940,3837377681476855341064),(941,1544768760739938326),(943,2190757759251544668352068463411268),(944,1126031863540580556),(945,227057339220018),(947,9224434934748903931924),(956,60487095108637490171915278097915912212),(957,9408924974860010840240),(958,9408924974859943280809),(959,77078097798421557863170206),(964,8855464075059792781364),(979,8596867351469420511256),(982,98966515687445),(993,869299739899117598),(1016,8006697660043565269044),(1047,8855473083358559150134),(1048,846776247090651269),(1049,1387141674270367769),(1050,3383639),(1052,3383607),(1053,421971238504781358268365899946335844483076),(1054,1071984270166614182),(1055,1261038134381191188),(1056,103668635803040358059900936),(1057,3468384220218468253716),(1058,1396149973036736543),(1060,186923151335444),(1061,1540271209433194527),(1062,1067452075250319412),(1063,9187564043776271597768),(1065,119307280253000),(1066,119305065267224),(1067,17114562748),(1068,136903694819497),(1069,463921344053166100),(1070,136905037119676),(1071,106113677860894),(1072,140202498072757),(1073,544987236656513044),(1075,118755309699144),(1076,118755309453352),(1078,1148518521434792086),(1079,1148518522240098454),(1080,3416405),(1081,17114693820),(1083,125352446599271),(1084,106115355779241),(1085,17114800360),(1086,1085473625686220960),(1088,136904768684215),(1089,1121515067961434281),(1090,132506520879292),(1091,1031427680909017257),(1094,16711876791),(1097,1085473625820594345),(1098,9408924974860010389679),(1099,9408924972660785807535),(1100,137453719003317),(1101,9372026978707803414633),(1102,8855464076159304409142),(1104,1612345298226061350),(1107,9371972920119112179817),(1108,137453718904989),(1109,120958896971950),(1110,3416373),(1112,2793781),(1113,1535756613347213332),(1114,3246933230887956152340),(1115,3246933231987669106708),(1117,31435797993684394429415444),(1120,855784546259771542),(1121,3514709),(1124,12617359453),(1125,1080989268317249641),(1127,17114800344),(1128,8892375573760652378248),(1131,227055460089878),(1132,2287643992258964013076),(1134,100615582834820),(1137,106114684526745),(1138,10921215642752396894246),(1139,140204243271902),(1142,12685058222),(1146,3468402265405316603924),(1148,1035937876733272169),(1149,3514711),(1150,2810167),(1151,1031423832416788613),(1152,11437553318590417379366),(1153,16712007911),(1154,107598124629397786098835497),(1156,102767107283366575902031892),(1158,3468384232864529825814),(1159,106114684543133),(1161,1026930678283411508),(1164,1040433780048076967),(1165,1387138925356941337),(1167,89464680070542517336350758),(1168,103366375415941),(1170,1387137825643986969),(1171,31435318265738591692029960),(1174,315282212633387028),(1175,3246942239186722537494),(1176,3394597243923630047252),(1178,140204243271870),(1181,136904701452441),(1183,107601334736706614734921796),(1184,136904768807128),(1186,188024609292310),(1187,1080990362527146085),(1188,38386641715003663019458591),(1190,1032544755960121347877407989797),(1191,9224421501474652463282),(1192,1121522215793688757),(1193,1148543812014350496),(1194,12148154541),(1195,1121523316177813670),(1196,1531279404549349396),(1197,423388948413464596),(1199,1026924081684324520),(1203,106115489849489),(1204,132504104657056),(1211,137455128584380),(1212,106115020095636),(1213,7010483411371250794591),(1216,812122821762932697843544236040),(1217,1080989263015518249),(1218,5152227270354012280195753988898838),(1219,1080963976731164695),(1221,1387144422915194909),(1223,13208364209916567396390),(1224,9076843046387410583591),(1225,38387564200844279685627926),(1227,8412616116501197168692),(1228,250092300385925162139543379990),(1229,140200417616053),(1230,9408947495607329104049),(1231,12953559214),(1233,1540287703718494281),(1237,9408947485157673500831),(1239,1026926830060634272),(1240,1080994217999442085),(1241,8855504633851429560477),(1242,1112521064658206901),(1243,229254080528404),(1244,31131979875570177766735876),(1245,140204243140798),(1246,1026941673937477800),(1249,846776247694557221),(1251,17114439868),(1253,51509613221243524374070328495995764740),(1256,38083524784862568542208030),(1257,869298093987987519),(1263,140202632208543),(1271,106115154485396),(1277,990895284262568084),(1280,72846340826363998915141768),(1282,16779018349),(1285,1112514464904028328),(1287,10367538570177045364744),(1289,544987238132531220),(1290,140203907260589),(1291,103366240927795),(1293,1819489987478298665),(1295,1148550411030290613),(1298,132506520617147),(1300,1126032410477502638),(1301,2941239),(1302,132504909947037),(1303,8855464097604278050981),(1304,77078245493997728710770894),(1305,9408965512754818834591),(1306,1148543261587447976),(1310,140203705950380),(1311,137455128584412),(1312,1148550411634352305),(1313,8855464068462723014696),(1314,14698324125),(1316,140204444623079),(1317,16712081639),(1318,1062977070912282788),(1319,136905708413157),(1320,1121526065091354820),(1322,136905708077208),(1323,1121531563320615064),(1324,1860043277731438630),(1325,74357424264358147099312296),(1326,1860038329056550937),(1327,136904701681847),(1328,16711999717),(1331,140204444467390),(1332,31435871794171488485277716),(1333,3800484191129942917140),(1334,3505300258252948807708),(1336,32644834507279763644121108),(1338,1531276106215915540),(1339,1540279455770402841),(1340,315282212633419801),(1341,3246933234736448290836),(1344,1148555360108077278),(1348,140203102052525),(1349,1148553161084362911),(1350,4501446939737518915604),(1351,136905372786904),(1352,16712122473),(1353,8560081976655523029127),(1354,17114300509),(1355,140203907653852),(1358,11437553318590417379350),(1359,1387212592770359321),(1361,136904768561305),(1362,136905708413129),(1363,136905708413097),(1364,1148550411500036253),(1365,103366240133141),(1366,1148554810352263394),(1367,1062977070777794597),(1368,8560329682331811217544),(1370,136905372770487),(1372,1535784104560762918),(1375,1040432131183288470),(1376,9187564042126399799464),(1378,1261038135790534681),(1379,51509674085803495879067913687473897476),(1381,1085494515534733448),(1382,1040435979809603750),(1383,125359158239381),(1384,31435871794173687508795433),(1385,9408924972660920205478),(1388,71335183677961894706446504),(1392,224853684822022),(1393,1080990362527146057),(1394,122610379243678),(1395,8154330174825319137437),(1398,129757607370909),(1402,995377437574103062),(1406,140203706343614),(1407,140203907670206),(1409,1148555359436914878),(1411,1607840598483206217),(1412,2941237),(1413,169880721227796),(1415,112163609419941),(1417,1035953266741813289),(1418,869295345544569001),(1419,71335183677961896854094021),(1421,13208364209916567396425),(1422,13208904684757167489125),(1423,10330573028282805157896),(1426,9371702663459204046949),(1427,31133160611322574518927364),(1428,16107118657),(1430,1540287703315718166),(1431,170427993604115),(1436,7383678542890939560975766636560425),(1440,136904767946806),(1441,140204444598494),(1442,136905774579814),(1443,3468384232863321759764),(1444,16107167809),(1445,17047617601),(1446,1085498367650930889),(1447,1148553159742423230),(1449,1072180899670766655730818007062),(1450,129756063826076),(1451,15839494323),(1453,188022796787734),(1455,3468384220218870931476),(1456,3468384238360812789780),(1458,1396149973036736537),(1460,30830929165428868883472390),(1461,257522661258156416915615301663),(1462,11437445230550093045801),(1466,38387195256937462955900969),(1468,71335183677961894102401192),(1474,3800484193328966434857),(1475,1044931881915957285),(1476,11437733496661043765301),(1478,124826276857168574034665513),(1480,59485062437019034444343754795411193860),(1482,13134550210374361489413),(1484,1837538473331605580),(1489,418884248603820060),(1499,123625283092461392255664132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s801694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118422e88590f39 0x1640b280c108b6 0x45c09840c18026 0x20844028075119e) (w 0x2342a1824680eb 0x4c060807501d7 0x19c500407580b2 0xd6c1fa819d0796)) (q (w 0x155c0048acf091a 0x1b344bb814f0826 0xc9c1ce83950bda 0xa4c102846d0b5a) (w 0x14fc0d78aa7100a 0x1d43f440678166 0xe5c2ad835a8183 0x21c44a641658bda))) (q (q (w 0x117459686cb0e1a 0x12fa0cec4a50746 0x1cf437984510566 0x2b401741f990e2) (w 0x1cc155883d085a 0x22da017c1e5157e 0xcc5b44073835a 0x4145ad8459092a)) (q (w 0x2e62019c6510e1a 0xce0198b5b176e 0x20d432a88c301f1 0x20cc07cc6a10d52) (w 0x8164bd8454835b 0x40a0d6c0d90359 0x262a116c2bf0d46 0x85c03f42459162)))) (q (q (q (w 0x574047407f827e 0x113c4ad89310e12 0x3e2047c0d30156 0x2ac4198a7b0746) (w 0x40a09fc0d90532 0x364498410382f6 0x93e1db83e28493 0x1cda129c04701cd)) (q (w 0x6b212ac84b11fa 0x14fc0ba41ad8156 0x95e29c85ce82eb 0x99619c8173072d) (w 0xb64125822513a1 0x92e1e08b26844b 0x1bb441d801507b5 0x1c1418583050d6a))) (q (q (w 0x22dc2288a7b0e12 0x7c22840158532 0x22b443882bb049a 0x1144093844e849b) (w 0x49e45688711316 0x113c22c801f0311 0x23ec4c582bb08a2 0x1abc35988ad10e2)) (q (w 0x1ca00fc29905ae 0x1d6c22b40738756 0x1c340b581048313 0xaf206bc0d70ca2) (w 0x6320b5c8bb0b52 0x12542488343024e 0x22c40b5418d8532 0xf04497416b88a2))))) (q (q (q (q (w 0xddc49a41d783ae 0x502134c5c30afa 0x184195831b06b6 0xd0c00f4061832a) (w 0x2c2c4c5401f8922 0x156c4394141815e 0x6d42dc814684db 0x3b404f807f10de)) (q (w 0x12241b6813c80ff 0x27e43985ef0ab6 0x15641d780df0bd5 0x1c54316883281bf) (w 0x2d1c5ad81890702 0x6d606c82990156 0x6044c586a31589 0x155c02b426f8532))) (q (q (w 0x178404b40578526 0x12043a74097829a 0x7e0c6801e84e3 0x2e24104418d81b2) (w 0x22dc384819f0d6a 0x2cc40d427388a2 0x1acc47d8b2d04eb 0x9de10a87f9153a)) (q (w 0x1f1c21b82710099 0x194007878f0f6a 0x39c023806300ba 0x6a4057809b03d2) (w 0x3240718ae107e2 0x126424782af04ee 0x8543fc8491092a 0x2a72026c0590182)))) (q (q (q (w 0x6c407187150d6a 0x1254050804d006a 0x30410a87f90922 0x6bc409404d80b2) (w 0x21540d4814300cb 0x1641578001009a 0x2e8a026c0c10156 0x1ba41ec844b086a)) (q (w 0x184402641b18e02 0x7a60a1880c809b 0x2a9c2d885b30131 0x20743da87c70266) (w 0x39c031805d001e 0x3840d480af0136 0xa641a181890192 0x16415782150ff2))) (q (q (w 0x136308804d0182 0xf6c1ec843700a9 0x189c375863107e2 0x5403981270c2e) (w 0x19200ac299006a 0x114c00a405590aa 0x124400f80e301ba 0x13406081ef092a)) (q (w 0x17fc26a8900803f 0x176435a878b0de6 0x5438a870d11f6 0x9d41dd80d108aa) (w 0x7c0c480e301ba 0x88414c834300aa 0x7bc00080f70286 0x1e7c02680590182)))))) (q (q (q (q (q (w 0x7e0c681b4802b 0x13406080150442 0x50c3cc401580b2 0x13642a888d0fee) (w 0x84a00ac6110029 0x1c342eb88710e7a 0x12941d18b2d033a 0x7e42eb821280ab)) (q (w 0x76202ec8710e7a 0x1d1c45083650aca 0xe8c252805500ba 0x2062031c0b10776) (w 0x18c032c7f90196 0x18e110827503de 0x17437587470a15 0x1941d184a514e2))) (q (q (w 0x9d41dd822100c6 0x196060805900c7 0x132039c0d30205 0x26603280590002) (w 0x8a43fb85431681 0x5402c80650132 0x123c2b088e680cb 0x1c343a384551636)) (q (w 0x16f425283a300ba 0x95c40c40998776 0x21542e840cb8b7a 0x40c04c80ca8207) (w 0x413a88210b7a 0x49e059882a8207 0x32437580f30235 0x12941d1805500ba)))) (q (q (q (w 0x15240ba40f38776 0x16208dc6eb0e8e 0x40e06080150206 0x29da099c39f0201) (w 0x11442278a7514da 0x1abc359887111f6 0x16f44dd833916ca 0x6d4137848f1042)) (q (w 0x5403281030156 0x1fe200ac0590182 0x18c02640658b82 0xe8c02e404d8002) (w 0x134060405d894a 0x202c03087ce809b 0x18e02a809901c2 0x172442a88591019))) (q (q (w 0x5b408d8a708207 0x46e25283a300ba 0x1c34241800d004d 0x216c0f680d10e2a) (w 0x1f1c07083511096 0x3043da8061015e 0x40c3cf88050776 0xcbc2c8400d809a)) (q (w 0x158c2f687110a92 0x20742f2884b0872 0x18443c87c70f1e 0xa44135832d0776) (w 0x3440288e30526 0x206c3cf804d0206 0x32c410400d8166 0x3413a810300c6))))) (q (q (q (q (w 0x36060804d0f3e 0xe5c29c85431211 0x11c181819f0412 0x414419891b0392) (w 0x195c316887105b2 0x1c5438683390d6a 0x210c22b818902e6 0x9e06c82990156)) (q (w 0x644487805f072d 0x17bc3168a9e809b 0x256c22b84810e2a 0xc0c4b3405f8156) (w 0x5fc316878f1066 0x2ac22789310e12 0x20d4094803280c7 0x22b425283ab1072))) (q (q (w 0x20cc0d68a7b0d42 0x120424285ef0606 0x2ac3e387b500c6 0x124424c80d90532) (w 0xcc196804c8067 0x12642e785ad0f8e 0x9945b240338122 0x4fc09d892d0606)) (q (w 0x3dc019811b0776 0x201406080d90156 0x3ac060800d004e 0x2cc40d800d01ee) (w 0x9c11387f8804f 0x88a006c00d01ee 0xaec35080278e8a 0x13614c81a70c3e)))) (q (q (q (w 0x7f41118a2b0035 0xa640d38b750c3e 0x69441d401b83a2 0x7fc0fe834b043e) (w 0x1abc341804716da 0x38c42f824d0246 0xa6406480dd01c2 0x1b52031c04d03a2)) (q (w 0x113c228800307fe 0xefc2488871049a 0xb64497890d0d5e 0x1343d3806303ae) (w 0xe0e888550532 0x1ed2031c0e303ad 0x2460ff826b11c6 0x11c16c86b10d0a))) (q (q (w 0x22408f81250192 0x284031801b0f4e 0xc04d80af0162 0x21542ea87d903a2) (w 0xa64157800d0b92 0x6e2d689768007 0x20d43a2825108a9 0x96445540cb9072)) (q (w 0xc0c240839d072e 0x24206ec2b9089e 0x6a405780e7008e 0x1a04350870101ba) (w 0x2524064812b0196 0xeec3ec81d1125e 0xa64157800d0006 0x69c1d188b48007))))))) (q (q (q (q (q (q (w 0x206c53088188123 0x1f6414c809101bb 0x804064825281cf 0x1ad434382d7108a) (w 0x120419c844b0e12 0x14940ab839704d6 0x69c1d1832d11c6 0x3743da8903095a)) (q (w 0xa6415780891036 0x39c0d480af0136 0x1eda073c2af0fb2 0x39a075c7b914c2) (w 0x113a073c003001a 0x16fc40d41039166 0x172442a85d10237 0x1ecc49d87b8823f))) (q (q (w 0xc073811e8247 0x69c5344003900a 0x240c2e087fc81cf 0x10e43ac411f8b9e) (w 0xe44240878f00a2 0xcb44068157103a 0x37449d851f0a4a 0xc440d87b50ff2)) (q (w 0x47c04d80af0fb2 0x496001800d0f3e 0x208a09fc0511301 0xe420abc5250a62) (w 0xc0c09f878f0336 0x16a431686ed057a 0x114445d87090e0a 0x20743fc83a3034e)))) (q (q (q (w 0x147c292880d1032 0x4943ec881b1276 0x34001879f023e 0x2bb419480ba823f) (w 0x1f1c2ad80510932 0xd8404a878f0812 0x2ee1cb839106b2 0x3cc19688e31032)) (q (w 0x214c3fc87d90f6a 0x2bc04480650ba2 0x1e7c15785c90136 0x22608f800d0006) (w 0x172442a80650ba1 0xcb405d88e281e7 0xb2018c0310f6a 0x3c1cd8285098a))) (q (q (w 0x44408682ab16ae 0xb8408980ef01d2 0xe7c0e4833905be 0x114427085a50902) (w 0x21c43a4878b089e 0x1154386871111f6 0xd8413080a6805b 0x12643e3812b01da)) (q (w 0xc409c802d091e 0x2064298881d0ac6 0x1f642e885cf01ce 0x3cc1dd87f90b82) (w 0x343cf811f0112 0x9a001c8050006 0x12f43a1873b0d0e 0x9e14c84a5034e))))) (q (q (q (q (w 0x1aa016ca8906b9 0x21544674031879a 0xc3d480310b92 0xd7411a88728063) (w 0x6642348397102e 0x48c2e8832d11c6 0x165c4ce406b968a 0x205c3d9854511c6)) (q (w 0x13442e885cf08d2 0x66403c406b80d6 0x1ecc544832d00f3 0x17440358469102e) (w 0x14dc245855e80d7 0x17542f78599046a 0x11a419688e310ba 0x16b42de88170f7a))) (q (q (w 0x2c1c393406b80d6 0x21cc42b85490902 0x15f430140898746 0x1ee4053c99f06ba) (w 0x2ee2f0832b065a 0x3ce47182350091 0x21cc3ee87ab1492 0x55c07980ea821b)) (q (w 0x3ce439810d0112 0x156c256807901d5 0x173c05d887301e6 0x1edc2cc88e28177) (w 0x11f44dd40eb8a8a 0x2a2403c848d06ba 0x21cc4e3885701d6 0xcb43da40798b9e)))) (q (q (q (w 0x2ec268809900f2 0x2bc03583cd1042 0x3843e740eb801a 0x8d41cb892f06b6) (w 0x66414c81d10bda 0x20041dd832d11c6 0x17045a287e10f7a 0x1ac07585ad0b7a)) (q (w 0x1c8a035c00d015e 0x164c51840eb8a92 0x12341fa847d0c02 0x178443989c710ae) (w 0x172442985d081e7 0x44e2a48026821b 0x14dc41381a70ece 0x205c40084690baa))) (q (q (w 0x16f42e08b450fc2 0x24208fc10d0b5a 0x1f22048c8bb0b52 0x2260448183108a) (w 0x1ad40448085000d 0x1814384833906d2 0x120428f847d089e 0x271c42b80f3091a)) (q (w 0x69c0b540858bc2 0x29c3ee40898746 0xc0c19580dd0112 0x173c05d8139010a) (w 0x12b42a240858bc2 0x4e447180790b32 0x1e62e7887301e6 0xb7c3a481870ff1)))))) (q (q (q (q (q (w 0xe6c22a81110e22 0x1584131825d091e 0x267c1ae86031376 0xeec2e8832b0bc2) (w 0x1f641e684d100f2 0x1ac08f8821010a 0x96c1024085801a 0xd6c350839b106a)) (q (w 0xc0c195899f0572 0x3843e7819502ca 0x744413892f0192 0x20041dd80e70532) (w 0x16f42e08b450fc2 0x1ac08f80850b5a 0xe001800d0062 0x1784301842f1375))) (q (q (w 0x1ae28f887a8063 0x26c2001c0031009 0x173c2f685370a7a 0xb2c16286cd0b6e) (w 0x1e5c3ce8327026a 0xe540ca837c810b 0x85c10c8235073a 0x175429b853d0abe)) (q (w 0x17b43f387f10826 0x2262e482c50bde 0x224053c3270fd1 0x4342d685b30b82) (w 0x216001809b010a 0x14f43808b8d0fdd 0x1f9c3f885d5089e 0x1fac3e887e30fda)))) (q (q (q (w 0x17042df85c91416 0x2262d685ef0902 0x175205dc46912a1 0x2542073c4690a6e) (w 0x22407387e710a6 0x2ec50540898b92 0x43404487f3102e 0x34042879f014e)) (q (w 0x1b3452a40858006 0xb12044c797064e 0x1fa409a82cb145e 0x4361d181688177) (w 0x44629281570fda 0x1f244a481d10fb5 0xa5c0ca810d01fe 0xeec3f482c5135e))) (q (q (w 0x2ee2e780bb0222 0xb2c16284c50c99 0x173c05d87e901ff 0x43407f88268177) (w 0x29c2e780bb0fe6 0x2ec36687e88177 0x2261e68089014e 0x254205dc3cd14a9)) (q (w 0xc9c05d8a0b08da 0x1fa205dc3cd0f2e 0xa9c4a74111935e 0x1fa44aa821b0bca) (w 0xe5c1ce82590222 0x174408b80a70b9e 0x1f4456887ec8223 0xf3450587eb1226))))) (q (q (q (q (w 0x261c0e88712823f 0x264a091c7df0ffe 0x1f643e381d101c2 0x3741dd81230ff2) (w 0x74407089848247 0x1f845a288010f9e 0x5941cb83390246 0x25dc3f48951022e)) (q (w 0x17bc240811f095a 0x17042df85ad079a 0x22405d80a70222 0x216001800d010a) (w 0xe7408b82cb0fd1 0x292402482350476 0x11a443980790a3e 0x29c43d85bd0ba2))) (q (q (w 0xc00680850f3e 0x9041fa80868007 0x1242468117046a 0x21cc4e385ef021a) (w 0x123c27340798bc2 0xfd423e8a30810b 0x17bc07f80bd091a 0x21e28f85e1138e)) (q (w 0x173a001c0031009 0x12d43ed40898a56 0x41448d845103e6 0x16ac32b862d10e2) (w 0x175c38a870d11f6 0xa6402f8457121a 0x2952053c0ab01b2 0x173a05dc0f70112)))) (q (q (q (w 0x24c172411194ae 0x2410b80c303d6 0x71449089bd029e 0xc9c15289ef135e) (w 0x24e2d488ba8013 0x4ec45681a71235 0x3645b280c38d5e 0x7cc08241178156)) (q (w 0x243438a891b0cae 0x36414c845701f2 0x6ac22b411f8156 0x4140ed864e8247) (w 0x246c0d081f30d26 0x3e41a5834f05b2 0x36414c81170276 0xe8c04841258156))) (q (q (w 0x49408f4091834e 0x2ac3fc881b009a 0x4d63ec80bb024b 0x18b41c88303057d) (w 0x13c38a81730f1e 0x2ac09184571086 0x2494584898e829f 0xb8c16f82970392)) (q (w 0x32406987c706c2 0xe6c18d828482af 0x5a61b081970722 0x13c13e8a0f0209) (w 0x12643e381690f1e 0x158c0d38157029e 0x14dc40d881d1032 0x11b42e780ab0a7a)))))))) (q (q (q (q (q (q (q (w 0x4d42e880bb01ee 0x186403d40bb8fb2 0x1d3449886b5014a 0x26f414681730902) (w 0x14dc40e8819135e 0x173c08880d903a2 0x1fa43fc881b064e 0x295405d808901ee)) (q (w 0x2203dc7d901ee 0x1fa423680890a6e 0x2ec03d85cf0ba2 0x2600180f7001a) (w 0x131c264832b0385 0x49203dc55112ee 0xc00485c10b7e 0x282a044c00d0fb2))) (q (q (w 0x4163f480bb864e 0x5cc0278653107d 0x1f1c03e81650f1e 0x26c0cf88f50932) (w 0x226416282c30902 0x206c3f481d1064e 0x12641a88188809f 0x16b4027810480fb)) (q (w 0x3403285bf0b66 0x1f6404480090006 0x1cfc3914009801a 0x13e38487050c5a) (w 0x3ca032c53708d9 0x2542044c52b15ce 0x122032c5cf00ca 0x26ec41040f38476)))) (q (q (q (w 0x24b2053c0a7091e 0x27444ab815d076e 0x7240e881cb1056 0x246c16c89bb0342) (w 0x47c07c813b091e 0xce405384ad035a 0x2406c8299022e 0x29e00680030156)) (q (w 0x1204227804f1031 0x2ac43988570a92 0x3240d3814e820b 0x267c13182df1032) (w 0x57c1b18a3d091e 0x2084082832b0ff2 0x173c29b808c820b 0xc07b80a7020a))) (q (q (w 0x22404640a78012 0x21cc024823b046a 0xc9c2e789bd0b2a 0x22607b88210fd2) (w 0x2243f4832700c9 0x2400180f7001a 0x30c16c4003814e 0xa032c0d90532)) (q (w 0x343ec800902e2 0x18b439e80ea8007 0x120438a870d0be6 0xafa004c95b08ae) (w 0x115c18187150c5a 0x26e2004c1a70012 0x1d8c2a5898f0536 0x1294380804f0e8a))))) (q (q (q (q (w 0x23b413689aa801b 0x192044c9bb06ee 0xc40240658156 0x23613185808007) (w 0xa053c55706b9 0x12dc22840c39522 0x1c3431688711236 0x2ac06c84570e2a)) (q (w 0x41627d87d881d7 0x19407c81f51235 0x1752032c0ab01b2 0x172440d84f910aa) (w 0x30c2df800309e6 0x13fc427881c8223 0x20642ea8855079a 0x13cc2e481111036))) (q (q (w 0x30c2df85af0006 0x19e03389b48223 0x19a08bc11b0185 0xcc4104067864e) (w 0xce08284f901d6 0x1fe401980670fd1 0xc2568117020a 0x3dc06185c10b7a)) (q (w 0x1ec3ff40338222 0x13cc15780650ff6 0x25dc40e406583de 0x16b43f483270176) (w 0x16b4280806503de 0x19608d85c10b5e 0x134c1cb81731259 0x2d9416c83030672)))) (q (q (q (w 0xa6409d80f90572 0x1fe403dc0ab01b2 0x444019811b0b82 0x1faa05dc0030186) (w 0xc9c443406780ce 0x16cc3ec80670fd2 0xcc03280bb01ee 0x201406180030222)) (q (w 0x2c458586f68007 0x1961d5816e8067 0x1042033c0e100f9 0xac0e183b30656) (w 0x154428e84c70992 0x2f44bc407d8952 0xebc5aa40bb8332 0xa6403340c3898e))) (q (q (w 0x1660018058820b 0x2c41d580930065 0xe001881e8067 0x15c457f80a70b39) (w 0x154406140939482 0x70426540a78952 0x10441d940c38762 0xe5208bc1c10223)) (q (w 0x1dc04a811b8502 0x206428887d8823f 0xfdc21e85a2824b 0x131c2f18287075e) (w 0x15444bb8a25026b 0x53e27981250952 0x55e3eb807d0e61 0x16400182af029e)))))) (q (q (q (q (q (w 0x16742a88124829f 0x29c092415f89e6 0x57a053c4f311c6 0x267c0afc2870ae6) (w 0xc02c814f0636 0x5964c18a42829f 0x5a640e85170fb1 0x4ac0b5c1050ff1)) (q (w 0xc0a7816882db 0x43c017414f80b2 0x5c60f2820b00d2 0x5b6149839d02da) (w 0x8c2ce8551038d 0x267c48c8573040e 0xa4c0b6832b0636 0x1843e3416d855e))) (q (q (w 0x237208ac11502d6 0x20640108ab10376 0x207408285090ff2 0x13cc03481150256) (w 0x53c0b6880d0bea 0x16427980030f3e 0x4ae43c820a822b 0x246409580691019)) (q (w 0x53c08a832b0636 0x4563cf805909e6 0x25dc51285b50269 0x45440d41358aa2) (w 0x24c5928826822b 0x53e2798157026a 0x55e3f085171059 0x21cc209802d169d)))) (q (q (q (w 0x55c0b5c5c310ae 0x209a0a7c14f02ca 0x15cc288859d0aa2 0xa1c049899f0fc2) (w 0x2bf20b6c31b09e6 0xb44cf81758afa 0x53c0b6816502ae 0x5b60498820829f)) (q (w 0x5fe40e85091031 0x4f20c1c0e10311 0xb442b89bb08fa 0x20840c6c0610b86) (w 0x646279816d02fe 0x205c2e1857d09d1 0x82c0e380690952 0x21e448c8023040e))) (q (q (w 0x644195831b133e 0x64615784f3029e 0xc6c4cf82871129 0x145c414855112ee) (w 0x65e2f084f31626 0x1e7c08a81911035 0x1e8208ac00300b2 0x1e743ca81350a22)) (q (w 0x14443e8419189e6 0x29c40641998fd6 0x29e0cc895f050e 0x132426381170fcd) (w 0x29c2548551026a 0xc02c84f30322 0x145c3e840a7822a 0x29c0b441918fde))))) (q (q (q (q (w 0x1672053c00300b2 0x267c2a882870ae6 0xc6c19381990322 0xc02c84f3014e) (w 0x2dc16240a7822a 0xdf40db82a7001e 0x1a40f38acb041a 0x1e7c0308171101a)) (q (w 0x13cc3f4887d072a 0xa4c2fa811500b2 0x18343f740b7814e 0x21e448c820682e3) (w 0x12a418b81b901aa 0x13cc0b8817f0323 0x29c08a8003016e 0x1a409540b780b2))) (q (q (w 0xc9c48c87970fce 0x29c05b832b0636 0x206c08a805909e6 0x4d42888826814f) (w 0x13cc04988170fc2 0xc40ca8ae4816f 0x170c43089531376 0x2dc0b28157005a)) (q (w 0x65c3ee4157829e 0xc9c0ab41719056 0x1e220abc171029e 0x21ca0bfc7f3031a) (w 0x226c4308083047a 0x5b40bf80bb0322 0x251c411408389e6 0x20443f68155026e)))) (q (q (q (w 0x1a410540bb9056 0xc9c43c89190fce 0x2ec041832b0636 0x454053879f02ae) (w 0x20e001805909e6 0x13242638327022d 0x1f6c254855100fa 0x1f627988f90fbe)) (q (w 0x15440dd8111098d 0x2064053c4a9028e 0x1ffa088c4f30177 0x3543e68105023e) (w 0x232c3d284a900c2 0x4462fa84f30222 0x2ec3f781911195 0x229a05dc4f30222))) (q (q (w 0x4462798093014e 0x232c3d2818d1059 0x111205dc0bb0222 0x16740cd840b0852) (w 0x1544442839d0b46 0x2b8c3d188230526 0x143c03e84f30176 0x2ee1e6851b0a2a)) (q (w 0x109c3d08a930791 0x16842ce80c50aa2 0x2464149899f0ae6 0x31640e831b0656) (w 0x41408782df0ff9 0x99c415812b0736 0x1f2c2ce857704c6 0xa4c030899f0aa2))))))) (q (q (q (q (q (q (w 0x2b8c3d188230fda 0x2ec18d8327018a 0x146c28a850f00fa 0x1642798083079a) (w 0x145c41440598006 0x1d2411140838fba 0xa640d386b10d0a 0x1e9409a87a08177)) (q (w 0x4d43ed40c58f3a 0x168a087c7d70fbe 0x15444428b550816 0xa4c4718819022b) (w 0x43c40e800109e6 0x13dc00084f3018a 0xc000850509fa 0x98c2ce40c580b2))) (q (q (w 0x154440c41178256 0x1a409582630b3a 0xa1c3ec811f901a 0x20ba0abc00109e6) (w 0x4ac3e681dd020a 0x204c3ef806900c2 0x13cc18d899f02ae 0x314268879f0002)) (q (w 0x427b84fd0a0a 0x225a030c0590006 0x1ea43d0899f10f2 0x41618d87950f4a) (w 0x47c3ed88970fc1 0x13dc28284f3050e 0xc6c4cf881d0002 0x184082800109fa)))) (q (q (q (w 0x13f428284f3018a 0x164001800109ee 0x267c43c811680c3 0x1f443f7884d00d2) (w 0xc6c03087e70f2e 0x141427980c5064e 0xc00084f709fa 0x140c000406180b2)) (q (w 0x16602c80610006 0x1cf422788c90e45 0x24a030c8ad10e2 0x25456640c58a4e) (w 0x41615281e5162a 0x267c195835d02e9 0x47e2998134822f 0x113c3848b530e01))) (q (q (w 0x4d658a80948257 0x210a02fc0d900bd 0x23040abc1730192 0x47c3fd416d829a) (w 0x20620bac7f70ffe 0x20740bfc80d023e 0x428b8511031b 0x53e0a78170832b)) (q (w 0xc6c40d815f1039 0x14140ca8001133e 0x65600081ef0a2e 0x15c3fc41978fb2) (w 0x2ac50984810be6 0x1f1a02bc00101d6 0x6663fc839506c2 0x3ac149805701a6))))) (q (q (q (q (w 0x20740cb818d0002 0x3c440d40578fd2 0x16e4153821b0c5e 0x1b3416582c50366) (w 0x3643fc40d38136 0x13dc06988428337 0x66c0b9800109e6 0x21f41498395026a)) (q (w 0x207402b8197031a 0x1dc1af811a80af 0x2ac0c2818b0fda 0x25401f411b81ee) (w 0x27bc15280c3037e 0x20c3e984a90b8e 0xfe27987d70fb6 0x13cc41781911139))) (q (q (w 0x15e30680568187 0x43c05b84f702e1 0x24c3f940b789e6 0x3143fe41718fda) (w 0x1f0a062c8010fee 0x5341ca817316be 0x5c405580eb018a 0xa4c00084f309ee)) (q (w 0x209c08f88168317 0x6240b989d2823f 0x61406c8299168e 0x25c4bb81750fd6) (w 0x3dc0c5811f0bc2 0x2aac0c441858526 0x4d440080d9168e 0x4dc1ca81730672)))) (q (q (q (w 0x2dc149818510fa 0x2bd409841858002 0x17c3f7818b90c2 0x178404b87ff01b2) (w 0x3dc0c287df105a 0x246c05f883280bf 0x2fc42b87f2817f 0xffc1d686db0cea)) (q (w 0x284c22880170902 0x18b443883870246 0x3644a287150e1a 0x5e000805f0a12) (w 0x2004417816b1139 0x46c0ab8020817f 0x25c0a688171056 0x3dc0a78017017e))) (q (q (w 0x17c28484fd0b0e 0x64441540178002 0x62c010c4f31136 0x13f42c380d90fb2) (w 0x25c010411b8002 0x5c08d803f0186 0x142427e858701ee 0x65402b800100be)) (q (w 0x1abc25886f2802f 0x17e42fb8b6511b2 0x1fa4000829901b2 0x15e00b8387007f) (w 0x15c3ec82930331 0x15e00b8499032a 0x20e4094803902dd 0xce432784af0756)))))) (q (q (q (q (q (w 0xe5441f8101125a 0xa4c069887d02e6 0x125427980d90fb2 0xe5201cc00109ee) (w 0x1f6414987f9026a 0x6540c680570072 0x47201cc81d002e 0x183401c40578136)) (q (w 0x1c27b807a8073 0x43f0814f0fa2 0xe400b848f032a 0x206a003c0590006) (w 0x13cc40e88210126 0x142427b80590072 0x227202fc0030002 0x5fa03dc82d012e))) (q (q (w 0x8945b2409380be 0x3e409d81ad1236 0x44069c29901b2 0x57409981a28023) (w 0x20ac48d8b65033e 0x46e00087f31136 0x2c0a047ca95011d 0x23c3c487ed005a)) (q (w 0x4ec008811b0bc2 0x364247800101f2 0x23c069411b80b2 0x46c27e882d0fde) (w 0x5c00083870126 0x1c02c80030072 0xa0403b409380be 0x25c44d882b072a)))) (q (q (q (w 0x20b2069c893017e 0x4760ba8097023e 0xd7c4158077104d 0x13f405f80d3012e) (w 0x17c049811d0b0e 0xc01c800101ee 0x592003c00700b2 0x17e28484ad016e)) (q (w 0x4ba049c1371041 0x524098848102e6 0x364049882d10c2 0x34c09a80c48127) (w 0x142402f809300f6 0x407b84ad09ee 0xb4581808280bf 0x1f6c2f0858709fa))) (q (q (w 0xb627987e1021e 0x8203dc137023d 0x922010c82d09fa 0x30c24081730136) (w 0x25c43081490262 0x17c016807b0042 0x1c247800101ee 0xc0ca80170072)) (q (w 0x57c3ee400780b2 0x5e27b84ad02ca 0x8600080eb0fd1 0x1fe2016c1dd01b5) (w 0x13cc256802d0042 0xfc3fc40218002 0x5c43c802d0042 0x1eb400084f3095a))))) (q (q (q (q (w 0x18b441987e8802f 0x8606c89450e2a 0x251201cc02d0ff5 0x5cc06480471082) (w 0x1fe44b488c10416 0x15442ce826704c6 0x427980210072 0x6b43f440218f5a)) (q (w 0x8c07287c6807f 0x1fe404a81dd1182 0x13cc0108499007e 0x6b43f740218002) (w 0x18343ff403f8c1a 0x1ee04a816c80bf 0x5cc064819f0459 0x7740a688c1040e))) (q (q (w 0x4279805f012a 0x21e4010803f00da 0xc0c4cf80170fb2 0x3dc005831b0656) (w 0x654193832d0f5a 0x13cc0b887888017 0x2d200bc4f7095a 0x20e441a86551186)) (q (w 0x8641986a10d52 0x5c01080c51139 0x13dc0a78879005a 0x5e00084f3095a) (w 0xcb43d680210fd1 0x1f7a016c303064e 0x1f4c27e8a3d0aee 0x208201fc7e1029e)))) (q (q (q (w 0x154402fc59d0aee 0x200408b882e80db 0x32407c82be8107 0x1c3a049c0951182) (w 0x24c00787f3055a 0x2304011819f0076 0x2540ee82070416 0x21e401c806d0106)) (q (w 0x267c00b802d007e 0xc0c0ca800109e6 0xcb43d6831b0656 0xc003800b064e) (w 0x144c048400780b2 0xf5c1ea88628017 0x5e06c80010246 0x5c2fc813b16c9))) (q (q (w 0x364000850f0156 0x16742b9899e8047 0x2134149802d814e 0x13cc4cb87ef0fda) (w 0x1ff42a8802c8073 0x206a016c2930ff6 0x5cc42180c9005e 0x4279802d029a)) (q (w 0x1dc06a807a805f 0x2b8c46587ff0952 0x1f428185f5005e 0x145428784f30a36) (w 0x206a017c3cd0002 0x167408a899f0ae6 0x20640a6855101f6 0x126440e8293005a))))))))) (q (q (q (q (q (q (q (q (w 0xe40558023005e 0x143c279850300fa 0xc000851b0a2a 0x8e00383cd00b2) (w 0x24b2014c1b90051 0x1fec02b810107a2 0x208c43e810502e6 0xf3403e8029104a)) (q (w 0x143c28a851b064e 0xc000850309e6 0x8e00380590046 0x44088808f1055) (w 0x2ac00b848f0236 0x146c03e85030072 0xc00085150a1e 0x16400383cd0046))) (q (q (w 0xb404b882a8023 0x20b200bc4f30222 0x4400b80bf012e 0x1f4281805901ee) (w 0x145428d80230a1e 0xc0008007079a 0x5e05580208023 0x2e1a010c02d0ffd)) (q (w 0x5c010809303ba 0xcac18d899f10f2 0xe405580110606 0x1f428184f300b2) (w 0xf3428a851b0a1e 0x460018001000e 0xa441381371049 0x13cc03e8011064e)))) (q (q (q (w 0x428d85150a1e 0x1c1e680230006 0x155c0224003900a 0x4624485ee800f) (w 0x205200bc903103d 0x5e00b85250a4e 0x862ab82330b39 0x164c51e80270fed)) (q (w 0x205c43985490aae 0x13cc29e880f1022 0x21ea011c017048e 0x8c3f387f30a7a) (w 0x2edc3aa87788047 0x1c1414e862d0e7e 0xeac22781030e12 0x69c25288bb074e))) (q (q (w 0x1cca014c4fb0156 0x90c3168763052a 0x12f410d87430e76 0x15242ab85d70bca) (w 0xa424085f30bde 0x22ec38680d70756 0x69c27d84a500c2 0xc2c388191036)) (q (w 0x17042e688550156 0xbe29e880c805b 0x2db2016c017005a 0xee1a180398176) (w 0xfe40788110fee 0x206c27d80270ff1 0x16b440c85ed0a92 0xb401f853d0b9e))))) (q (q (q (q (w 0x1fa401180170006 0xcd42bb8a3c8047 0x13ec0bc402d8642 0x1a9c2a4873f007f) (w 0x1160d382bf0ece 0xce435240578bc2 0x2406480fd05d2 0x72419b813902ce)) (q (w 0x2ce410081fb043a 0x188c39287551436 0xa7414d8029176e 0x20d4342873f01ae) (w 0x1a9c45683ab151a 0x16dc2eb85e50d42 0x129402282bf1176 0xc0c1bf81a709f6))) (q (q (w 0x206c40c80ab0006 0x17042e885c110aa 0x2601180170b0e 0x1fe2011c02f048d) (w 0x2064001881b0076 0x1fa400b80090046 0x5e2c98a3c8013 0x168a004c009103d)) (q (w 0x2de426483e10462 0x2c5c29884a914a2 0x14c42548a511282 0x16bc56c89768047) (w 0xa629885510b5a 0x754597833b1395 0x6840d286b516da 0xa6422781030e12)))) (q (q (q (w 0x28cc190402f83a2 0xee2a885e110e6 0x260048029149d 0x1165bc82310991) (w 0x263ec8009103d 0x2e4200bc557002d 0x1662d4829d0536 0x18628981a70e0d)) (q (w 0x10c42a483b70ebd 0x97c2d0859d15a6 0x8417f821b04b2 0x2ab42b88aff0946) (w 0x5c43940218a4a 0x6200bc2391042 0x1c340be84550932 0xeec02a805d0dd6))) (q (q (w 0x2ac11c85251036 0xb3428980910746 0x10ea00bc0171032 0xf64037805107fa) (w 0x206c1dd8ad107b6 0x1bfc39282390a4a 0x2bc375817d15c2 0x144c04883a30e5a)) (q (w 0x5c40c83030b0e 0x15242408060802f 0x662f088730bde 0xd0c01c8a4b1035) (w 0xc00c88210ff2 0x8440d4051802e 0x1441d188210132 0x3c2010c0090a26)))))) (q (q (q (q (q (w 0x16fc29289050946 0x724353881b0e7e 0x240419082b70446 0x69c3fc87b50532) (w 0x1cb43a386830d5e 0x14401085130606 0x144c04883a3015e 0x206400480170006)) (q (w 0x104458740178fd2 0x25dc2da84c70992 0xada010c5310aa2 0x128c0cf84df1612) (w 0x1c02028c4c7099e 0xec22588210196 0x2bc3e3839f0f6a 0x744017825500a2))) (q (q (w 0x1fe428383bb0532 0x12b40018ab51036 0x154456080230902 0x8418180290a62) (w 0x2400b87e9079a 0x2932004c81f0fb2 0x143402740178a3a 0xfda011c82d104e)) (q (w 0x16fc01188e70af6 0x14ac1e289908047 0x205c1fb85b5123e 0x21cc2f6882d104e) (w 0x1a1c2df80230a92 0x123c5a480238e12 0x1c0441a800308aa 0x130420c80648053)))) (q (q (q (w 0x40c2d4829d07ee 0x113c382873f034e 0x2d2c43985491032 0x8c247895b006e) (w 0x113c01484d10006 0x219a011c0031692 0xde268802990aa 0x146406893b0351)) (q (w 0x206201bc0ab006d 0xc0c31682bf034e 0xdc22780230e12 0x20b4338882a8047) (w 0xfc286882880ab 0x1544398549097a 0xafc08183050b52 0x1c1439f8687034e))) (q (q (w 0x113c384862d052a 0x143427d8828807f 0x40c14e803f0066 0xa74006403f834e) (w 0xcc08185630b4e 0x206c28081a7007e 0x113c001881d1032 0x90c1e08734801b)) (q (w 0x26e4190850109be 0xa7414d88251046 0xae40d281a70b52 0xa540068303057e) (w 0x1c24380862d0e8a 0x2b1a006c003089e 0x44c3fc40338a96 0x156234888c807f))))) (q (q (q (q (w 0x18640987a50ffe 0x1fe401883390071 0x2154410888d0b7a 0x34055881b07ee) (w 0x1204244848b0046 0x245a488190012 0x15f4190400d8006 0x69c3fd8827147a)) (q (w 0xcd415c82bf0532 0x17845a540238606 0x9a43e340398bde 0xa4410832100e6) (w 0xe401186a90caa 0x245a484d10006 0x2082011c00d0006 0x514181881b00ae))) (q (q (w 0x8c5a4881900af 0x8e00680030012 0x178427d8a05004d 0x186416882900c2) (w 0x1784446803f0bd5 0x143440d882110aa 0x8c01b80ab00c2 0x2d2440c8009001a)) (q (w 0x13a006c0030012 0x1ef428688730a92 0xafc181830d0f76 0x2064384862d034e) (w 0x103412784548047 0x2042f58761091e 0x14ac13780730bc2 0x203401488210f6a)))) (q (q (q (w 0x1a1432a8201008e 0x1a8435386a9106a 0xe42868303057e 0x113c24084d1034e) (w 0x207413d8451073e 0x2d2440c80030046 0xa600680030012 0x113c40c848100ad)) (q (w 0xc5a480030046 0x8e00680090052 0x74401380630065 0x1ee43d782990176) (w 0x11a4286893b111a 0x943dd87b30f6e 0x3401180af0162 0x363ec80030012))) (q (q (w 0x15642078aaf0ecd 0x17940a8402381be 0x127c0468934804b 0x277c1ba886d0a3e) (w 0x9e2de80ed0472 0x91a014c15b13bd 0x36006880d0a6e 0x17aa019c5e1013d)) (q (w 0xa01bc5590916 0x2400680399692 0x2c40c400d8fd2 0xc8400883f6807f) (w 0x15f42bd85e1006e 0x4628f84a909ca 0x11542a483cf0b21 0xe7c41a832f14a2))))))) (q (q (q (q (q (q (w 0x262c53d86a10d4e 0x1ed43fc830d0532 0x1584008851f0472 0xfc28f84a909ca) (w 0xfe001827b0a32 0x28f43e383390115 0x15f413486af126a 0xc0c19083350e5a)) (q (w 0x16fc40c83a30032 0x1ed2027c0af0f6a 0xfc057804f0022 0xfe410881d0a32) (w 0x13e40c804f0015 0x120414c82451091 0x1ed411c823f0ff2 0x15f453385e10006))) (q (q (w 0x147c00885bf11ce 0x123c0278011039a 0x207428c8821007e 0x17bc01285f28023) (w 0x74c0ff40258642 0x90c18187350096 0x212424080250bde 0x1a1c3168871052a)) (q (w 0x1fe2012c7150e1a 0x21cc017855b06da 0x99c11f83210902 0x115424788e714ce) (w 0x206440d83bb004a 0x2c2de85e10006 0xc40e851904f6 0x262c1d280588017)))) (q (q (q (w 0x18b44db8749052a 0x9638a870d0e22 0xfcc1fa848d047d 0x239c5338a3104ce) (w 0xeec0128455091e 0x20743da881b0a32 0x2c2de85e10006 0xdcc19080328017)) (q (w 0xce45b687f9004e 0xd40d840258b7a 0x74c2a485910866 0x11c424484e10bd6) (w 0xc449a83f70ac2 0xcbc40c8037004a 0x20d435a805d0e92 0x178438a870d0e22))) (q (q (w 0x207413d85190b7a 0x1fe2012c3bb0006 0x26ac1b687c701c2 0x6443988190ab6) (w 0x299c518857f0642 0x268c596848f11ce 0x17840d4881b004a 0x2c05080af0b7a)) (q (w 0x208400580af0f6a 0xc5a487d90022 0x26004800d0fd2 0xa9447f400b903e) (w 0x6618e80f48023 0x2d1a012c519027d 0x38c0f6402788c2 0xce298884e805f))))) (q (q (q (q (w 0x2e201ac46116c1 0xe8c5c2403f8666 0x297c51a88208097 0x3cc439404f8012) (w 0x203202bc3330296 0x2c7a02cc9030a56 0x292c5a5405380a6 0x1e2030c00300bb)) (q (w 0x292c40e40638232 0x2064314865080cb 0x12043fc879f00a6 0x1e7a029c5e11152) (w 0x1fe440c87b5045e 0x24fa029c0530006 0x15c46783cd00c6 0x2143e340638746))) (q (q (w 0xc7c47682690efe 0x1cfc012878f00c6 0x1c0438288350dda 0x1fe440c83a312b2) (w 0x1942c3851900a6 0x1ac2df800306fe 0x13c3ec805900c2 0x2a945a540258012)) (q (w 0x266c136836c809f 0x17043878a5b146a 0x7cc52c4053854a 0x256453589270e02) (w 0x24029882080b3 0x2f43664061804a 0x16bc01940638666 0x15845a14033949e)))) (q (q (q (w 0x36447a812b091e 0xeac0c9406583a2 0x7dc45487b5037a 0x129427d80650902) (w 0x8da035c5e10006 0x14045a1881d0aee 0x178447a8065091e 0x1b6044877e80cb)) (q (w 0x1ed40c08027091e 0x12042f788a9063e 0x206c035881900ca 0x17842de800306fe) (w 0x233c3fc885500cb 0x9403088210fb2 0xdbc514406b8012 0x19603287f880df))) (q (q (w 0x2daa039cab912b1 0x1d240c340778682 0x24d438880798ac2 0x23b424783771346) (w 0x31c3e380870112 0x206403b879f10f6 0x7441dd850700e6 0xc3fc80651036)) (q (w 0x1ac3ec88210b7a 0x96004802500c2 0x20342e085f5009d 0x172030c0250006) (w 0x2e8a02ec0030bea 0x2e540ef845708e6 0x1cf403888fb089e 0x34435786b310e2)))))) (q (q (q (q (q (w 0x74425284fb05b6 0x3641a1881b1032 0x4ec16d40658006 0x3641a1881b03a2) (w 0x17403284ad0006 0x2a8c3cf405d8ff2 0x94030805d0a7a 0xe640680250072)) (q (w 0x1f6202ec53d1545 0xe8c02c40398072 0x13cc40d83bb1032 0x292c1e680330472) (w 0x17d40018b4b0ff2 0x13cc086881880b3 0xccc05e80630b9e 0x2062030c3cd0066))) (q (q (w 0x292c40d81d100e6 0x17d45a583cd0066 0xe43ec800300b2 0x13cc00a4025804a) (w 0xc01282470073 0x1fe442a888080b3 0xc01280390456 0xc00f87e880c7)) (q (w 0xf2c02d8446803f 0xfa426384270ab2 0x9cc40c839f07ca 0x2074034801509ea) (w 0x20343e3879f1036 0x73c0d785d30b5e 0xe414c806710aa 0x164031801f0006)))) (q (q (q (w 0x6bc5a5405b804a 0x16c3cb87f100cb 0x1642fa8063003e 0xfda00fc0250006) (w 0x29141da800f0216 0xfe199803f1062 0x9c498841f0199 0x1ed40c081bd14f2)) (q (w 0xd0c0f78819007e 0xe455385ad02b2 0x16bc08480d90006 0xe443d8b4b154e) (w 0x2062013c80d0006 0x3040aa803f89ea 0x20343cf881b103a 0x9c42a81cf035e))) (q (q (w 0x7c157806300b2 0x13e400a401f804a 0x2d2a02dc127004f 0xf34031c8190066) (w 0x9d2033c0030bea 0x19c001801509f2 0x7e012801f00b2 0x96413805b0005)) (q (w 0x1fe4410804d1031 0x2234467881b01ce 0x20343f4879f1276 0x118422e845b0fb2) (w 0x83c00f404d803e 0x16e02e8b4a80b3 0x116c467845d101a 0x174419389b480cf))))) (q (q (q (q (w 0x19c2ea88050a6e 0x117422d880d00ba 0x7c026805900cf 0x7bc22d8868809b) (w 0x7e00f845d009a 0x20740a9803f00e9 0xabc2a180691036 0x73c0d7879f101a)) (q (w 0x7e00f881e807f 0x13614c83410305 0x1784134806f15fd 0xc2e0804e80b3) (w 0x6fc2bc821a809f 0x115a035c5b50b36 0x1c447d824b0922 0x1c4c16d86af0d66))) (q (q (w 0x292c40d81d109f6 0x1be00183431032 0x15444bb8a2500d5 0x29141fb843d00de) (w 0x27406c8333145a 0x743ec88210152 0x14f422d879f0ff2 0x1b34199801c80d7)) (q (w 0x12044fd4071954a 0xe7c1da844b0056 0x13c0358b4a8057 0x7c22d8003001a) (w 0x6c2e6406b879a 0xccc3fc853d00de 0x2a404e80d91696 0x743ec88210ff2)))) (q (q (q (w 0x1ac006804f0f3e 0x83c001801f079a 0x206c0e88004801b 0x20340108a8f1032) (w 0x1fe419980d91696 0x22343cf801d0fb2 0xc006800908da 0x154002c01f041e)) (q (w 0x1402d8002801b 0x9ac5ba88188037 0x14447180e71036 0x1ed402e8b4b100a) (w 0x20843fc87e9015e 0x3400d80670fb2 0x36002801f079a 0x12641a386611031))) (q (q (w 0x3c3e381770022 0x3b440688210f6a 0x18ac06480e901de 0xc004837f064a) (w 0x1704006801f0136 0x3440c7400f800a 0x1ed4283804b005e 0xcc030881b1032)) (q (w 0xc1a1880d1496 0x20843fc8b4b0422 0xc004800f0fb2 0x7c002800d0422) (w 0x2a2c00c4005903e 0x257a004ca150b7a 0x8ec165400d863e 0x3e476821b10e6)))))))) (q (q (q (q (q (w 0x21ca008c5bd00d9 0xccc2f088a91366 0x96423e86068033 0x14cc0ac859d091a) (w 0x15dc5548a3f0aa2 0x6e2f0897711da 0xa5c34088e50591 0x622010c90d11ae)) (q (w 0xce45a1848f142e 0x241fb813d0aea 0x3641998a45145a 0x16f404d879f003a) (w 0x1dc3e340098ff2 0x206c1dd8a8b03a2 0x292c40684f31452 0x2402e85cf001a))) (q (q (w 0xc2de87d90bc2 0x2c72004ca350ff2 0x2d0c3a485610af6 0xce416b849f0d62) (w 0x864018829706f2 0x1241fb82c9042e 0xccc5228019138e 0x26c3cf801d01b2)) (q (w 0x28d43fc88190b7a 0xce407089988033 0x2d0c30187c7091e 0x1ed42a2857d04d2) (w 0x15c2348853001e 0x642e788cf001a 0x206451a87f90012 0x16f42f0801f0136)))) (q (q (q (w 0xdfc002800b103e 0x297c02940098006 0x147c2bd84e4801b 0xa9c4e1400f8952) (w 0x123c342801103f6 0x140416d80210d62 0xce4007881b03a2 0x291401b83f70062)) (q (w 0x1e7c00e80d90666 0xdfc2de85e10136 0x31c40e827b0ff2 0x1e4301400f8006) (w 0x1f1c4d183770e22 0xeec0088077091e 0x744429831f11da 0x37446784f301fe))) (q (q (w 0x343fc800f0b9e 0x2c1bf8009095a 0x178400f809b0006 0x1440f85bd0fb2) (w 0x2422d85d08013 0x16002881f0b7a 0x50c004c1a9003d 0x21ec40b400b800a)) (q (w 0x20b2006c0030072 0x9400a803309fe 0x360068003024e 0xc006803910f5) (w 0x12006c00b000a 0x17d40318003004e 0x2cc406881b0006 0x2e006800b000a))))) (q (q (q (w 0x24005845d03d1 0x26c0384009800a 0x21ec5a58009003e 0x203400280030072) (w 0x11b446780648017 0xc002800b079a 0x58c02083e68017 0x220c0908043036e)) (q (w 0x11a449d806902aa 0x26c0028039101a 0x2c0018009003e 0x206427c80128017) (w 0xf340f182af04ea 0x2c00180050012 0x118422e803e8017 0x14004800b08b6))) (w 0xb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,991336),(1,720960),(2,2039928),(3,1148550411634188457),(11,1085497268072390820),(13,1148550411500200117),(14,10470227989),(17,619040145789759920131105267732),(20,140201424248991),(21,841868143012935515360692699224),(22,1148550408815698077),(26,423374101181308948),(29,9408947495606724845725),(30,113263121064073),(34,71335183677961894102442152),(38,3468384238362423631903),(44,1148550411634253983),(47,8892393620595224731774),(63,9408870902523195809945),(81,10330573027183696257049),(86,132503634845865),(103,614091105789481492201461710984),(146,125355600846953),(150,1148550411634647206),(160,3394597262067451183133),(163,1085493419445657764),(173,140202699489439),(176,1148550409889423529),(180,131952670613609),(240,9076883578782177681577),(248,846776247426293908),(287,137453718986926),(438,140200551833772),(733,1148542163887775922),(811,3547417),(947,9224434934748903931924),(957,9408924974860010840240),(958,9408924974859943280809),(959,77078097798421557863170206),(1081,17114693820),(1083,125352446599271),(1112,2793781),(1128,8892375573760652378248),(1142,12685058222),(1197,423388948413464596),(1211,137455128584380),(1245,140204243140798),(1290,140203907260589),(1295,1148550411030290613),(1310,140203705950380),(1314,14698324125),(1326,1860038329056550937),(1344,1148555360108077278),(1355,140203907653852),(1381,1085494515534733448),(1407,140203907670206),(1428,16107118657),(1446,1085498367650930889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s801694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x207a004c8ed03e1 0x141440d4005800a 0x494000400b8fb2 0x5a4000400d800a) (w 0x1143bd8820801f 0x1544002800109e6 0x2032008c00d0952 0x20843ec801b0a36)) (q (w 0x3400280010022 0x183c00280010016 0x3c002845f0006 0x1c1b6400b800a) (w 0x56c3e3400795fe 0x123c3fc8b4d009a 0x15c45408007101a 0x2064410850f0bc2))) (q (q (w 0x2c00084f30fd2 0x36002845f0006 0x3e41384f71055 0x4008c8771035) (w 0xc307800d000a 0x1df2006c00508be 0x154400b812d0406 0x183c005800d1042)) (q (w 0x4e002845f0006 0x203403f801d0045 0x17844398029005a 0x13cc40d88210a06) (w 0x2c00685510002 0x56002845f0026 0xe7c15b88b10895 0x15440a384c7033e)))) (q (q (q (w 0xec0a087b4802f 0x120418180170b5e 0x1fe454b88730532 0x427980151042) (w 0xc005800d0aa2 0x234200ac00508be 0x26ec3cf836d00d2 0x123432b847d0146)) (q (w 0x1d9c0118709033e 0x12043da80af089e 0x21cc2e2802d101a 0x1f1c28185e1152e) (w 0x4279881b1042 0x4c005800d0aa2 0x4e00a800508be 0x16bc3bf82ff1375))) (q (q (w 0x12041818017091e 0x2a5c4398299009a 0x4c41087f90f8e 0xdfc00084f3002a) (w 0x2c002845f0006 0x183c3f4800d0aa2 0x36002845f0006 0xfda003c0071041)) (q (w 0x58451e842f08fe 0x3c2dd8a15143e 0x1e15280070956 0xc01a80590f8d) (w 0x123c006800508be 0x3e3cf85e11502 0x1a42408acb047d 0x143c070880d12b6))))) (q (q (q (w 0x16440c87f90f8e 0x2bfc002845f0002 0x3c2f08a81091e 0x1c410800d0016) (w 0x14000800b001a 0x11c1e280ce801f 0x1c04083802b0942 0xccc522880d0c9e)) (q (w 0x143c52e80d902f6 0x20643fc87c70f6a 0x3400085c9014a 0x117c001848f0136) (w 0xf2009c79f000a 0x2b2c0f080690856 0x58402c80130012 0x2a0404d800d0016))) (q (q (w 0x3c41085c30bc2 0x4005800d000e 0x140008011000a 0x1422f80030c1e) (w 0x4279805e800f 0xc7c05688ed0aa2 0x6e40a385b512ee 0x2c003800d000a)) (q (w 0x1422f80030c1e 0x117c59480028003 0x1000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h42 h43 h48 h58 h59 h62 h64 h92 h112 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u97 := (R (R Z4086 u48 48) u112 112)
  have u53 := (R (R Z4135 u48 48) u112 112)
  have u117 := (R (R Z4136 u48 48) u112 112)
  have u126 := (R (R (R Z4139 u48 48) u62 62) u112 112)
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s801694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1015 u28 28),(R u37 Z1911 37),(R Z3258 u128 128)⟩,⟨Z346,Z1213,Z2329,Z3508⟩,⟨Z587,Z1496,Z2654,Z3707⟩,⟨Z789,Z1609,(R Z2855 u117 117),Z3871⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4140 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u37 Z1970 37),Z3323⟩,⟨(R u42 Z469 42),(R u57 Z1251 57),(R (R Z2430 u107 107) u112 112),Z3563⟩,⟨(R Z615 u92 92),(R u126 Z1536 126),Z2676,Z3746⟩,⟨Z894,(R u42 Z1723 42),(R Z2910 u128 128),Z3932⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1112 85),Z2056,Z3399⟩,⟨Z502,Z1331,(R Z2566 u58 58),Z3604⟩,⟨Z683,Z1559,Z2692,Z3782⟩,⟨Z929,(R u43 Z1785 43),(R u121 Z3029 121),Z3964⟩⟩,⟨⟨Z177,(R u85 Z1167 85),(R u43 (R u42 Z2227 42) 43),Z3463⟩,⟨(R u43 Z531 43),(R Z1389 u92 92),(R Z2619 u59 59),Z3645⟩,⟨Z741,Z1585,Z2806,Z3830⟩,⟨Z969,Z1855,(R u126 (R u121 Z3132 121) 126),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4075,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u92 92),(R u101 Z1932 101),(R Z3262 u128 128)⟩,⟨Z406,Z1219,(R u126 Z2365 126),Z3517⟩,⟨(R Z591 u28 28),Z1506,Z2658,Z3715⟩,⟨(R Z801 u48 48),(R u64 Z1621 64),(R u64 Z2861 64),Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4150,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u101 Z1987 101),Z3328⟩,⟨(R u42 Z474 42),(R u121 Z1271 121),(R u121 Z2516 121),Z3569⟩,⟨Z621,Z1540,Z2680,Z3752⟩,⟨Z899,(R u42 Z1730 42),(R u57 Z2927 57),Z3939⟩⟩,⟨⟨Z149,(R u21 Z1133 21),(R u42 Z2135 42),Z3425⟩,⟨Z512,(R Z1339 u122 122),(R Z2589 u122 122),Z3612⟩,⟨Z690,Z1565,Z2753,Z3789⟩,⟨Z936,(R (R Z1813 u97 97) u107 107),Z3052,Z3973⟩⟩,⟨⟨Z187,Z1180,Z2269,Z3471⟩,⟨Z541,Z1393,Z2642,Z3652⟩,⟨Z749,Z1589,(R Z2827 u53 53),Z3841⟩,⟨Z982,Z1870,(R u126 Z3204 126),(R (R Z4041 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,(R u21 Z1046 21),(R u101 Z1937 101),(R u64 Z3273 64)⟩,⟨(R Z429 u41 41),Z1225,(R u43 Z2394 43),Z3524⟩,⟨Z598,Z1517,Z2662,Z3721⟩,⟨Z806,Z1634,Z2882,Z3918⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1103 85),Z2011,Z3351⟩,⟨(R u42 Z479 42),Z1294,Z2545,Z3577⟩,⟨(R Z644 u5 5),(R u126 Z1544 126),Z2684,Z3763⟩,⟨(R Z908 u17 17),Z1754,(R u121 Z2937 121),Z3946⟩⟩,⟨⟨Z160,(R u21 Z1143 21),(R (R u42 (R Z2141 u41 41) 42) u58 58),Z3433⟩,⟨Z518,Z1355,Z2594,Z3620⟩,⟨Z718,Z1572,(R u126 Z2790 126),Z3813⟩,⟨Z945,Z1821,(R (R (R Z3101 u92 92) u122 122) u128 128),Z4017⟩⟩,⟨⟨(R Z296 u69 69),Z1189,Z2276,Z3493⟩,⟨Z550,(R u21 Z1456 21),Z2646,Z3661⟩,⟨Z775,Z1596,Z2837,Z3861⟩,⟨Z990,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 (R Z3209 u122 122) 126),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4133 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1062 85),Z1958,Z3318⟩,⟨Z455,(R u57 Z1239 57),(R u43 Z2401 43),Z3534⟩,⟨Z606,Z1529,Z2666,Z3735⟩,⟨Z815,(R Z1656 u128 128),Z2898,Z3924⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1108 85),Z2030,Z3375⟩,⟨Z491,(R (R Z1311 u28 28) u58 58),Z2560,Z3598⟩,⟨Z671,Z1553,Z2688,Z3774⟩,⟨Z924,(R u43 Z1770 43),(R u121 Z2943 121),Z3954⟩⟩,⟨⟨Z164,(R u85 Z1157 85),(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3445⟩,⟨(R u43 Z522 43),(R (R Z1365 u28 28) u59 59),Z2613,Z3639⟩,⟨Z724,Z1580,(R u126 Z2796 126),Z3821⟩,⟨(R Z957 u17 17),Z1839,(R u57 Z3117 57),(R (R Z4025 u48 48) u112 112)⟩⟩,⟨⟨(R Z323 u5 5),Z1199,(R u37 Z2296 37),Z3501⟩,⟨Z566,(R u21 Z1464 21),Z2650,Z3668⟩,⟨Z782,Z1600,Z2842,Z3866⟩,⟨Z1001,Z1905,(R u64 Z3221 64),(R (R Z4056 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4067,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,(R u37 Z1912 37),(R Z3259 u128 128)⟩,⟨Z376,Z1215,(R u42 Z2336 42),Z3509⟩,⟨(R Z588 u28 28),Z1500,Z2655,Z3708⟩,⟨Z791,Z1614,(R Z2856 u117 117),Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z1971 37),Z3325⟩,⟨Z471,(R Z1256 u17 17),Z2488,Z3564⟩,⟨(R Z616 u92 92),Z1537,Z2677,Z3747⟩,⟨Z896,(R u42 Z1726 42),(R Z2911 u128 128),Z3933⟩⟩,⟨⟨(R u65 Z130 65),Z1129,(R Z2058 u112 112),Z3408⟩,⟨(R Z507 u106 106),(R (R Z1336 u92 92) u122 122),(R Z2567 u58 58),Z3608⟩,⟨Z684,Z1560,Z2693,Z3783⟩,⟨(R Z930 u81 81),(R Z1788 u33 33),(R u121 Z3036 121),Z3965⟩⟩,⟨⟨Z181,(R u85 Z1168 85),(R u43 Z2233 43),Z3467⟩,⟨(R u43 Z532 43),(R Z1390 u92 92),Z2627,Z3647⟩,⟨Z743,Z1586,Z2811,Z3833⟩,⟨Z970,Z1867,(R u126 (R u121 Z3137 121) 126),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4078,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u92 92),(R u101 Z1933 101),Z3263⟩,⟨(R u1 Z408 1),Z1221,(R u126 Z2375 126),Z3519⟩,⟨Z592,Z1511,Z2659,Z3716⟩,⟨(R Z802 u48 48),(R u64 Z1622 64),Z2862,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4153,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1084 21),(R u101 Z1995 101),Z3331⟩,⟨(R u42 Z475 42),(R u121 Z1274 121),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3570⟩,⟨Z622,(R u126 Z1541 126),Z2681,Z3754⟩,⟨Z901,(R u42 Z1732 42),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3943⟩⟩,⟨⟨Z151,(R u21 Z1140 21),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3427⟩,⟨Z513,(R (R Z1340 u92 92) u122 122),(R Z2591 u122 122),Z3613⟩,⟨Z692,Z1566,Z2766,Z3791⟩,⟨Z941,(R (R Z1817 u97 97) u107 107),(R (R (R Z3076 u28 28) u58 58) u59 59),Z3974⟩⟩,⟨⟨Z261,Z1182,(R (R (R Z2270 u106 106) u107 107) u112 112),Z3488⟩,⟨Z543,Z1447,Z2643,Z3653⟩,⟨Z751,Z1591,(R Z2829 u53 53),Z3854⟩,⟨(R Z985 u81 81),(R u37 Z1873 37),(R (R u126 (R Z3205 u122 122) 126) u128 128),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4110,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u101 Z1939 101),(R u64 Z3282 64)⟩,⟨(R u65 Z434 65),Z1226,(R u43 Z2395 43),Z3525⟩,⟨Z600,(R Z1523 u62 62),Z2663,Z3722⟩,⟨Z808,(R Z1653 u92 92),Z2886,Z3919⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1104 85),Z2017,Z3352⟩,⟨Z480,Z1296,Z2547,Z3578⟩,⟨Z645,(R u126 Z1545 126),Z2685,Z3765⟩,⟨Z920,(R (R Z1760 u97 97) u106 106),(R u121 Z2938 121),Z3949⟩⟩,⟨⟨Z161,(R u21 Z1144 21),(R u43 Z2188 43),Z3436⟩,⟨(R u43 Z519 43),Z1358,Z2604,Z3632⟩,⟨Z719,Z1573,Z2792,Z3816⟩,⟨Z946,Z1822,(R (R Z3102 u92 92) u122 122),Z4018⟩⟩,⟨⟨(R Z297 u69 69),Z1193,(R u37 Z2278 37),Z3495⟩,⟨Z555,(R u21 Z1458 21),Z2647,Z3663⟩,⟨Z777,Z1597,Z2839,Z3862⟩,⟨Z992,(R u101 Z1889 101),(R (R u126 (R Z3210 u122 122) 126) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4134 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),Z3319⟩,⟨Z459,(R u57 Z1242 57),(R Z2406 u48 48),Z3543⟩,⟨(R Z612 u92 92),(R u126 Z1530 126),Z2667,Z3742⟩,⟨Z820,(R (R Z1657 u92 92) u128 128),(R Z2906 u128 128),Z3925⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1109 85),(R Z2035 u48 48),Z3384⟩,⟨Z496,(R (R Z1312 u28 28) u58 58),(R Z2562 u58 58),Z3601⟩,⟨Z677,Z1554,Z2689,Z3775⟩,⟨Z925,(R u43 Z1773 43),(R (R u121 Z2945 121) u122 122),Z3957⟩⟩,⟨⟨Z172,(R u85 Z1158 85),Z2223,Z3446⟩,⟨(R u43 Z525 43),(R (R Z1366 u28 28) u59 59),(R Z2615 u59 59),Z3641⟩,⟨Z731,Z1582,(R u126 Z2797 126),Z3823⟩,⟨(R Z962 u17 17),Z1842,(R u57 Z3118 57),Z4026⟩⟩,⟨⟨(R Z326 u5 5),Z1200,(R Z2299 u41 41),Z3503⟩,⟨Z567,(R u21 Z1467 21),Z2651,Z3670⟩,⟨Z783,Z1603,Z2849,Z3868⟩,⟨(R Z1011 u28 28),(R u37 Z1906 37),Z3227,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4070 u48 48) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1036 u92 92),(R u37 Z1913 37),(R Z3260 u128 128)⟩,⟨Z377,Z1216,(R u42 Z2347 42),Z3512⟩,⟨(R Z589 u28 28),Z1501,Z2656,Z3712⟩,⟨Z794,(R u64 Z1615 64),(R Z2858 u117 117),Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4144,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u37 Z1972 37),Z3326⟩,⟨(R u42 Z472 42),(R u121 Z1265 121),(R u57 Z2490 57),Z3566⟩,⟨(R Z617 u92 92),Z1538,Z2678,Z3749⟩,⟨Z897,(R u42 Z1727 42),(R u57 Z2923 57),Z3936⟩⟩,⟨⟨Z139,(R u21 Z1130 21),(R Z2059 u112 112),Z3410⟩,⟨(R Z508 u106 106),(R (R Z1337 u92 92) u122 122),Z2580,Z3609⟩,⟨Z687,Z1561,Z2696,Z3784⟩,⟨(R Z932 u81 81),Z1797,(R u121 Z3038 121),Z3966⟩⟩,⟨⟨Z184,(R u85 Z1169 85),(R u42 Z2238 42),Z3469⟩,⟨Z533,(R Z1391 u92 92),Z2630,Z3649⟩,⟨Z747,Z1587,Z2813,Z3835⟩,⟨Z971,Z1868,(R u126 (R u121 Z3138 121) 126),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4105 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1041 u92 92),(R u101 Z1934 101),(R u64 Z3269 64)⟩,⟨(R u1 Z414 1),Z1222,(R (R Z2377 u106 106) u112 112),Z3521⟩,⟨Z595,Z1512,Z2660,Z3718⟩,⟨Z804,(R u64 Z1626 64),Z2863,Z3892⟩⟩,⟨⟨⟨Z87,Z4164,Z87,Z87⟩,(R u21 Z1085 21),(R u101 Z1996 101),Z3339⟩,⟨(R u42 Z477 42),(R u121 Z1277 121),Z2541,Z3572⟩,⟨(R Z640 u5 5),(R u126 Z1542 126),Z2682,Z3756⟩,⟨Z903,(R Z1735 u33 33),(R u121 Z2935 121),Z3944⟩⟩,⟨⟨Z155,(R u21 Z1141 21),(R u42 (R Z2139 u41 41) 42),Z3428⟩,⟨Z515,Z1341,(R Z2592 u122 122),Z3616⟩,⟨Z695,Z1570,(R (R Z2777 u53 53) u62 62),Z3792⟩,⟨Z943,Z1818,(R (R Z3099 u122 122) u128 128),Z3977⟩⟩,⟨⟨(R Z270 u5 5),Z1187,(R (R (R Z2271 u106 106) u107 107) u112 112),Z3489⟩,⟨Z544,(R u21 Z1449 21),Z2644,Z3656⟩,⟨Z772,Z1592,(R Z2830 u53 53),Z3858⟩,⟨(R Z988 u81 81),(R u37 Z1875 37),(R (R u126 (R Z3206 u122 122) 126) u128 128),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1940 101),(R u64 (R (R Z3288 u48 48) u62 62) 64)⟩,⟨(R u65 Z437 65),Z1231,(R u43 Z2399 43),Z3528⟩,⟨Z602,(R Z1524 u62 62),Z2664,Z3724⟩,⟨Z809,(R (R Z1654 u92 92) u128 128),Z2889,Z3922⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1106 85),Z2023,Z3359⟩,⟨Z486,Z1305,Z2551,Z3579⟩,⟨Z647,(R u126 Z1546 126),Z2686,Z3767⟩,⟨Z922,(R (R Z1763 u97 97) u106 106),(R u121 Z2939 121),(R (R Z3952 u48 48) u112 112)⟩⟩,⟨⟨Z162,Z1154,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3437⟩,⟨Z520,(R (R Z1363 u28 28) u59 59),Z2607,Z3635⟩,⟨Z720,Z1577,(R u126 Z2793 126),Z3817⟩,⟨Z954,Z1828,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4019⟩⟩,⟨⟨Z308,Z1194,(R u37 Z2284 37),Z3496⟩,⟨(R Z560 u107 107),(R u21 Z1461 21),Z2648,Z3665⟩,⟨Z778,Z1598,Z2840,Z3863⟩,⟨Z993,(R u101 Z1895 101),Z3211,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4137 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1076,(R u37 Z1960 37),Z3321⟩,⟨(R u42 Z463 42),(R u57 Z1245 57),Z2424,Z3545⟩,⟨Z613,Z1532,Z2674,Z3743⟩,⟨(R Z825 u112 112),(R (R Z1658 u92 92) u128 128),(R Z2907 u128 128),Z3928⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1110 85),Z2043,Z3385⟩,⟨Z497,(R Z1313 u58 58),(R Z2563 u58 58),Z3602⟩,⟨Z678,Z1556,Z2690,Z3776⟩,⟨Z926,(R u43 Z1774 43),(R u121 Z3026 121),Z3960⟩⟩,⟨⟨Z175,(R u85 Z1159 85),(R u43 (R u42 Z2225 42) 43),Z3449⟩,⟨(R u43 Z528 43),(R Z1367 u59 59),(R Z2616 u59 59),Z3642⟩,⟨Z734,Z1583,(R u126 Z2799 126),Z3825⟩,⟨Z967,Z1843,(R u57 Z3124 57),Z4027⟩⟩,⟨⟨Z334,Z1201,(R u101 Z2304 101),Z3505⟩,⟨Z570,Z1470,Z2652,Z3690⟩,⟨Z785,Z1605,Z2850,Z3869⟩,⟨(R Z1013 u28 28),(R u37 Z1907 37),Z3231,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4071,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1037 u92 92),(R u37 Z1914 37),(R Z3261 u128 128)⟩,⟨Z405,Z1217,(R (R Z2353 u48 48) u62 62),Z3515⟩,⟨(R Z590 u28 28),Z1503,Z2657,Z3713⟩,⟨(R Z800 u48 48),Z1620,Z2859,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1082 21),(R u101 Z1985 101),Z3327⟩,⟨Z473,(R u121 Z1268 121),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3568⟩,⟨Z619,(R u126 Z1539 126),Z2679,Z3750⟩,⟨Z898,(R u42 Z1729 42),(R u57 Z2925 57),Z3937⟩⟩,⟨⟨Z141,(R u21 Z1131 21),(R Z2061 u112 112),Z3412⟩,⟨(R Z511 u106 106),(R (R Z1338 u92 92) u122 122),(R Z2588 u122 122),Z3610⟩,⟨Z689,Z1563,Z2698,Z3786⟩,⟨(R Z934 u81 81),Z1798,(R u121 Z3040 121),(R (R Z3972 u48 48) u112 112)⟩⟩,⟨⟨Z186,(R u85 Z1170 85),(R u42 Z2239 42),Z3470⟩,⟨Z539,(R Z1392 u92 92),Z2641,Z3651⟩,⟨Z748,Z1588,Z2823,Z3840⟩,⟨Z972,Z1869,(R u121 Z3144 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4106,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1044 21),(R u101 Z1936 101),(R u64 Z3271 64)⟩,⟨(R u1 Z420 1),Z1223,Z2382,Z3522⟩,⟨Z596,Z1514,Z2661,Z3719⟩,⟨Z805,(R Z1627 u28 28),(R u64 Z2874 64),(R (R Z3909 u48 48) u112 112)⟩⟩,⟨⟨Z88,Z1102,(R u101 Z1998 101),Z3341⟩,⟨(R u42 Z478 42),Z1288,Z2544,Z3574⟩,⟨(R Z642 u5 5),Z1543,Z2683,Z3757⟩,⟨(R Z906 u17 17),Z1750,(R u121 Z2936 121),Z3945⟩⟩,⟨⟨Z158,(R u21 Z1142 21),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z3432⟩,⟨(R u43 Z516 43),Z1353,(R Z2593 u122 122),Z3619⟩,⟨Z710,Z1571,(R (R Z2778 u53 53) u62 62),Z3810⟩,⟨Z944,Z1819,(R (R (R Z3100 u92 92) u122 122) u128 128),Z3980⟩⟩,⟨⟨(R Z272 u5 5),Z1188,(R (R (R Z2272 u106 106) u107 107) u112 112),Z3491⟩,⟨Z546,(R u21 Z1452 21),Z2645,Z3658⟩,⟨Z773,Z1595,(R Z2832 u53 53),Z3859⟩,⟨Z989,(R u37 Z1879 37),(R (R u126 (R Z3207 u122 122) 126) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4113,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),(R u101 Z1941 101),Z3317⟩,⟨(R u65 Z443 65),Z1235,(R u43 Z2400 43),Z3531⟩,⟨Z604,Z1527,Z2665,Z3733⟩,⟨Z811,(R (R Z1655 u92 92) u128 128),Z2892,Z3923⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1107 85),Z2024,Z3372⟩,⟨Z488,(R (R Z1310 u28 28) u58 58),Z2557,Z3589⟩,⟨Z648,Z1547,Z2687,Z3773⟩,⟨Z923,Z1765,(R u121 Z2941 121),Z3953⟩⟩,⟨⟨Z163,(R u85 Z1156 85),(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3439⟩,⟨(R u43 Z521 43),(R (R Z1364 u28 28) u59 59),Z2610,Z3637⟩,⟨Z723,Z1579,(R u126 Z2794 126),Z3820⟩,⟨Z956,Z1834,Z3105,Z4022⟩⟩,⟨⟨Z309,Z1195,(R u37 Z2290 37),Z3500⟩,⟨Z565,(R u21 Z1462 21),Z2649,Z3666⟩,⟨Z780,Z1599,Z2841,Z3864⟩,⟨Z995,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u64 Z3214 64),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4138 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),(R u37 Z1969 37),Z3322⟩,⟨(R u42 Z466 42),(R u57 Z1248 57),Z2428,Z3560⟩,⟨(R Z614 u92 92),(R u126 Z1533 126),Z2675,Z3745⟩,⟨Z883,Z1712,(R Z2909 u128 128),(R (R Z3931 u48 48) u112 112)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1111 85),Z2049,Z3390⟩,⟨Z499,(R (R Z1314 u28 28) u58 58),(R Z2565 u58 58),Z3603⟩,⟨Z681,Z1558,Z2691,Z3780⟩,⟨Z927,(R u43 Z1782 43),(R u121 Z3027 121),Z3963⟩⟩,⟨⟨Z176,(R u85 Z1166 85),(R u43 (R u42 Z2226 42) 43),Z3458⟩,⟨(R u43 Z530 43),(R Z1388 u92 92),(R Z2618 u59 59),Z3644⟩,⟨Z736,Z1584,(R Z2802 u117 117),Z3829⟩,⟨Z968,Z1844,(R (R Z3129 u53 53) u62 62),Z4030⟩⟩,⟨⟨Z343,Z1206,(R u101 Z2313 101),Z3506⟩,⟨Z576,(R u85 Z1475 85),Z2653,Z3696⟩,⟨Z788,Z1606,Z2852,Z3870⟩,⟨(R Z1014 u28 28),(R u37 Z1910 37),(R Z3237 u59 59),Z4061⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
