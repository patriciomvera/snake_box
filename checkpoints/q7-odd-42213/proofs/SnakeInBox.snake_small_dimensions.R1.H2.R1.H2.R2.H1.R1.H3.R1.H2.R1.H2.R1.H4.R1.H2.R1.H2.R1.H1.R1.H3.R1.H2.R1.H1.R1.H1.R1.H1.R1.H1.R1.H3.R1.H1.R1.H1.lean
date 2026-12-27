import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1652298 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 16107044971) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545760) (lf 128108608430249)) (node (node (lf 110511187370117) (lf 3342703) (lf 110511187370117) (lf 110511187370117)) (lf 1433647) (lf 5436448837) (lf 132507192074449)) (node (node (lf 88520954929301) (lf 10940022812) (lf 88520954929301) (lf 88520954929301)) (lf 169328347856932) (lf 22817767492) (lf 70927023743073)) (node (node (lf 53328528793625) (lf 123157382692916) (lf 53328528793625) (lf 53328528793625)) (lf 103915996946589) (lf 1008928926708908190) (lf 3277083))) (node (node (node (lf 4630585349) (lf 3342673) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 125907571875973) (lf 909419)) (node (node (lf 43432789811215) (lf 3506553) (lf 43432789811215) (lf 43432789811215)) (lf 12819226767) (lf 6375989319) (lf 2039989)) (node (node (lf 50029859676187) (lf 10940039198) (lf 50029859676187) (lf 50029859676187)) (lf 101167352037526) (lf 8255152219) (lf 141304358772929)) (node (node (lf 88521357631633) (lf 15772074038) (lf 88521357631633) (lf 88521357631633)) (lf 69823216705567) (lf 141302345490641) (lf 3375401))) (node (node (node (lf 4765048839) (lf 3293533) (lf 4765048839) (lf 4765048839)) (lf 6789194545579406164104) (lf 40136939708425) (lf 1957999)) (node (node (lf 7674566190327676371080) (lf 85771570872336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62125695639569) (lf 53331750412361) (lf 8255135803)) (node (node (lf 86322065875085) (lf 11275624488) (lf 86322065875085) (lf 86322065875085)) (lf 136902151184553) (lf 6241755165) (lf 3187075)) (node (node (lf 123708011454617) (lf 15033983072) (lf 123708011454617) (lf 123708011454617)) (lf 105015911309471) (lf 55531981545509) (lf 3375413))) (node (node (node (lf 22541666164741) (lf 3375461) (lf 22541666164741) (lf 22541666164741)) (lf 3288703013) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 100615582834835) (lf 92369177608216) (lf 100615582834835) (lf 100615582834835)) (lf 7084346957107568115856) (lf 123709085556937) (lf 14093889002893577404510)) (node (node (lf 122606218076311) (lf 98967321215016) (lf 122606218076311) (lf 122606218076311)) (lf 35738221977629) (lf 8523620447) (lf 3293449)) (node (node (lf 88255274378863047984037892) (lf 15033262176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11806208975238779502624) (lf 128108608413863) (lf 3326271)))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 2064491) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1614019) (lf 136904835899593)) (node (node (lf 110512261177481) (lf 3457393) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 7315497029) (lf 9445818464107210014928)) (node (node (lf 101715631349911) (lf 105563585773596) (lf 101715631349911) (lf 101715631349911)) (lf 846777897163456660) (lf 2801734) (lf 70926621089857)) (node (node (lf 18143888220177) (lf 15772057652) (lf 18143888220177) (lf 18143888220177)) (lf 1564735) (lf 1843297) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3473749) (lf 10000343173) (lf 10000343173)) (lf 1333088032240467976) (lf 6912811079) (lf 1958123)) (node (node (lf 96217938927759) (lf 3277179) (lf 96217938927759) (lf 96217938927759)) (lf 35737416622121) (lf 100949364644900102929432590) (lf 2039929)) (node (node (lf 120407194837147) (lf 105563719991326) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 8255135771) (lf 141304224686305)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 96111964126363120197550110) (lf 141302345375905) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3277151) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034107016) (lf 1477224663142154248) (lf 69826572574799)) (node (node (lf 150636448661523) (lf 98965710602256) (lf 150636448661523) (lf 150636448661523)) (lf 97318524493969) (lf 62128917192781) (lf 141304224653533)) (node (node (lf 8117288054694580748428) (lf 12886237248) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9150449853405299277976) (lf 139103053766813) (lf 3260675)) (node (node (lf 417827) (lf 2064579) (lf 417827) (lf 417827)) (lf 140200551833775) (lf 1603336999258325028) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 3359079) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 745551) (lf 1974385)) (node (node (lf 100615985488019) (lf 13087473688) (lf 100615985488019) (lf 100615985488019)) (lf 8855301943827497287824) (lf 123709085556881) (lf 14093884496544365527102)) (node (node (lf 7010483411371519295630) (lf 109962437656616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 11658617006051033448476) (lf 6376087583) (lf 3358995)) (node (node (lf 99517145063557) (lf 16913268832) (lf 99517145063557) (lf 99517145063557)) (lf 11806492703664705503264) (lf 1071984270166769830) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 136355548954736) (lf 100616656707719) (lf 100616656707719)) (lf 6778593349) (lf 136905372803241)) (node (node (lf 86321394720901) (lf 3391859) (lf 86321394720901) (lf 86321394720901)) (lf 91277957943850287122137102) (lf 14832738501) (lf 9445818464106941382832)) (node (node (lf 6789122479188201341064) (lf 125354795368476) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 170427993702438) (lf 136904298930329) (lf 141304359002353)) (node (node (lf 53328528777233) (lf 139650057355316) (lf 53328528777233) (lf 53328528777233)) (lf 35738356211759) (lf 53332689952801) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3408215) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 6912794631) (lf 13429734148749316948012)) (node (node (lf 927828394321764486) (lf 3359103) (lf 927828394321764486) (lf 927828394321764486)) (lf 62126769446959) (lf 14027448463) (lf 3080313)) (node (node (lf 837756402579759250) (lf 125354929586206) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107875993) (lf 122060556427418) (lf 141303956250817)) (node (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 9445746397716005126304) (lf 3244331))) (node (node (node (lf 7305658333200028598407) (lf 3440993) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 128107668906183) (lf 110620845065368920025317422)) (node (node (lf 86321931657363) (lf 125353990062096) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 62128917192721) (lf 16980353213)) (node (node (lf 1302559) (lf 1335403) (lf 1302559) (lf 1302559)) (lf 4228341787) (lf 139103053652125) (lf 3416479)) (node (node (lf 1351717) (lf 13422649416) (lf 1351717) (lf 1351717)) (lf 9371810785588751548590) (lf 56631493189671) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3506535) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 1794253) (lf 62129722499121)) (node (node (lf 819742003734659206) (lf 126454038577176) (lf 819742003734659206) (lf 819742003734659206)) (lf 3557187603) (lf 132506252353681) (lf 140754603065534)) (node (node (lf 8191210140627843072142) (lf 131952670539816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 103916399665309) (lf 105785658228184424664121374) (lf 3375385)) (node (node (lf 8412526037914533249156) (lf 131956697071716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 141300197744817) (lf 136904835916005) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3359055) (lf 1597587) (lf 1597587)) (node (lf 127005875298439) (lf 139654620758136) (lf 127005875298439) (lf 127005875298439)) (lf 6778560517) (lf 9150666052579048063144)) (node (node (lf 112711552966797) (lf 3408249) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 5436465223) (lf 811059)) (node (node (lf 7969822190145161576584) (lf 131951865233436) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 136354476007576) (lf 141304358969569)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 12986944728738600452128) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 3539287) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 128104984289445) (lf 927851487757353094) (lf 139104396091597)) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 35737416605713) (lf 14966972559) (lf 141303956185305)) (node (node (lf 51131384569883) (lf 131951999451166) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 6241869853) (lf 9482770506746634698944)) (node (node (lf 106113677893777) (lf 131954281152576) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117047) (lf 13060772241828668530722) (lf 3359023))) (node (node (node (lf 22541666164743) (lf 3539297) (lf 22541666164743) (lf 22541666164743)) (lf 1925295) (lf 8560262142083443769540) (lf 132507192058031)) (node (node (lf 99516071190661) (lf 16912613392) (lf 99516071190661) (lf 99516071190661)) (lf 106114751733905) (lf 132505178595529) (lf 70927023595583)) (node (node (lf 10551960982613844549646) (lf 16644333688) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 1548349) (lf 6510338139) (lf 3383707)) (node (node (lf 55528894308389) (lf 16913072200) (lf 55528894308389) (lf 55528894308389)) (lf 35738356260897) (lf 1612345298024710182) (lf 3277117))) (node (node (node (lf 110512261111943) (lf 3309933) (lf 110512261111943) (lf 110512261111943)) (lf 12684992653) (lf 1925327) (lf 13577380161132323012656)) (node (node (lf 18790744089) (lf 136349643374616) (lf 18790744089) (lf 18790744089)) (lf 1482805) (lf 22817767492) (lf 2105473)) (node (node (lf 35736342749213) (lf 100067638165556) (lf 35736342749213) (lf 35736342749213)) (lf 139101174472885) (lf 123710025097375) (lf 3490073)) (node (node (lf 56628003282983) (lf 15435915366) (lf 56628003282983) (lf 56628003282983)) (lf 106115288670369) (lf 132506789404873) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3375433) (lf 155653) (lf 155653)) (node (lf 56628003266567) (lf 16108052592) (lf 56628003266567) (lf 56628003266567)) (lf 9445602264933595480224) (lf 136905372803301)) (node (node (lf 110512261111941) (lf 3375473) (lf 110512261111941) (lf 110512261111941)) (lf 3288719399) (lf 6241787981) (lf 141303419363537)) (node (node (lf 101715094462613) (lf 92369446043676) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125476) (lf 22952001606) (lf 70927023743041)) (node (node (lf 35736342749201) (lf 125356405981236) (lf 35736342749201) (lf 35736342749201)) (lf 139100905906333) (lf 1144037465621479582) (lf 3326235))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (lf 26940786663433) (lf 1026932878448541828) (lf 876643)) (node (node (lf 9961593105864873598982) (lf 3539321) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040583343) (lf 7449731143) (lf 2072805)) (node (node (lf 10404369013426501156891) (lf 92369580261406) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465886920854) (lf 6241869851) (lf 141304224751857)) (node (node (lf 106113677910173) (lf 131953610063926) (lf 106113677910173) (lf 106113677910173)) (lf 34638307647519) (lf 123710025113761) (lf 3408169))) (node (node (node (lf 11208302727) (lf 3342685) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123428) (lf 44535120453641) (lf 69826572574823)) (node (node (lf 7674638256168252850312) (lf 86871082516496) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446929) (lf 62127843434569) (lf 13946306040904549089338)) (node (node (lf 121506572230805) (lf 12080021539) (lf 121506572230805) (lf 121506572230805)) (lf 136902151184537) (lf 12839366271999406604316) (lf 3195139)) (node (node (lf 123708011454609) (lf 15302418532) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866551) (lf 59930162274341) (lf 3391797))) (node (node (node (lf 22541666230281) (lf 3391845) (lf 22541666230281) (lf 22541666230281)) (lf 4094042157) (lf 8560262142083443753096) (lf 9372026984762366017710)) (node (node (lf 87421443301511) (lf 98966247473176) (lf 87421443301511) (lf 87421443301511)) (lf 8855301943827497320616) (lf 132505178579145) (lf 14093889002893577404478)) (node (node (lf 122606218076303) (lf 100066832859176) (lf 122606218076303) (lf 122606218076303)) (lf 35738221912093) (lf 6510338079) (lf 3326217)) (node (node (lf 99517413531813) (lf 15772418144) (lf 99517413531813) (lf 99517413531813)) (lf 11806492703664705601584) (lf 131407143297191) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3490121) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 2064619) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1630403) (lf 136904835899561)) (node (node (lf 110512261243017) (lf 3482023) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 7315628109) (lf 9445818464107210014896)) (node (node (lf 101715094462601) (lf 13087506460) (lf 101715094462601) (lf 101715094462601)) (lf 1499191) (lf 22952001606) (lf 70926620958785)) (node (node (lf 35736342732825) (lf 131953475846196) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244535) (lf 53332690051153) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3490133) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508168) (lf 4899528711) (lf 1941613)) (node (node (lf 113810124972175) (lf 3309947) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 14027448519) (lf 25233981561)) (node (node (lf 120407060603027) (lf 13087522846) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719529) (lf 14967087323) (lf 141304224686273)) (node (node (lf 123705863954585) (lf 13087801408) (lf 123705863954585) (lf 123705863954585)) (lf 96114251527134608856825886) (lf 9445746397716005191888) (lf 3522857))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 1477224663142137864) (lf 69826572574767)) (node (node (lf 10134659219) (lf 100065222246416) (lf 10134659219) (lf 10134659219)) (lf 106114751783057) (lf 62128917192777) (lf 141304224522429)) (node (node (lf 8117414157133615939732) (lf 15033720928) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228358203) (lf 139103322218701) (lf 3293443)) (node (node (lf 811043) (lf 17047249022) (lf 811043) (lf 811043)) (lf 140200551833759) (lf 1603340847750348836) (lf 3522869))) (node (node (node (lf 79790579942186610048679940) (lf 3408231) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 876635) (lf 62129856946257)) (node (node (lf 100615985488007) (lf 109961363914776) (lf 100615985488007) (lf 100615985488007)) (lf 8855301943827363070096) (lf 132506252353737) (lf 141304358887615)) (node (node (lf 8191075032088930599054) (lf 123156577386536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 106115557187765) (lf 8523604047) (lf 3391763)) (node (node (lf 125906229469349) (lf 139653010145376) (lf 125906229469349) (lf 125906229469349)) (lf 11806492703664571285536) (lf 127558852591782) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 16913399920) (lf 127005875314855) (lf 127005875314855)) (lf 4899512325) (lf 132506789159081)) (node (node (lf 95118293082253) (lf 3539315) (lf 95118293082253) (lf 95118293082253)) (lf 11879702695) (lf 15906480269) (lf 9445818463007429755056)) (node (node (lf 7969714099905612644488) (lf 126454307012636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170428463505446) (lf 136903761928345) (lf 141304359002337)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 70925010313297) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3424599) (lf 11074183301) (lf 11074183301)) (lf 97318121824393) (lf 12027736546106405347334) (lf 13429720636300764741676)) (node (node (lf 927837190414786694) (lf 3383707) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 14966972615) (lf 25233981561)) (node (node (lf 981871590655615122) (lf 126454441230366) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297257) (lf 1810525) (lf 141303956119745)) (node (node (lf 88521223381137) (lf 126456722931776) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117051) (lf 9445746397715736690848) (lf 3260715))) (node (node (node (lf 1122313) (lf 3473761) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 119310502125705) (lf 110621361578709332567638062)) (node (node (lf 99516071190675) (lf 15771762704) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 1153060608667254972)) (node (node (lf 52231030448159) (lf 1925283) (lf 52231030448159) (lf 52231030448159)) (lf 12819341499) (lf 1008927827197264028) (lf 3449251)) (node (node (lf 29140078370853) (lf 15772221512) (lf 29140078370853) (lf 29140078370853)) (lf 9371810785588751483038) (lf 61029808136231) (lf 3506487))) (node (node (node (lf 110510650499207) (lf 3539303) (lf 110510650499207) (lf 110510650499207)) (lf 12684992677) (lf 1925325) (lf 13577380161132323242064)) (node (node (lf 1253401) (lf 10201423896) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 8855446076609906966728) (lf 140754602934462)) (node (node (lf 1318945) (lf 136350717116456) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 140202833862875) (lf 3408153)) (node (node (lf 8412526040113556504708) (lf 136354743648356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557171377) (lf 128108608659657) (lf 3178821)))) (node (node (node (node (lf 873787397950718084) (lf 3178833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 17047715966) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953940561512800755716) (lf 9150666052578913616040)) (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819226791) (lf 6376005711) (lf 203417839222834)) (node (node (lf 7969822190145161560200) (lf 136349911810076) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 855785096552431766) (lf 136354006106264) (lf 141304358969537)) (node (node (lf 53330676293649) (lf 125356540198966) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956063) (lf 12987084341976450695200) (lf 3227943))) (node (node (node (lf 1105927) (lf 3178845) (lf 1105927) (lf 1105927)) (lf 101716705222793) (lf 1035941177349128326) (lf 139104396091565)) (node (node (lf 82209907429028706310520840) (lf 3506559) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 62126769446957) (lf 16040714383) (lf 1153058409375531192)) (node (node (lf 51131384602653) (lf 136350046027806) (lf 51131384602653) (lf 51131384602653)) (lf 101716973658265) (lf 6510321741) (lf 9482770504547611443392)) (node (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (lf 106115691307167) (lf 1876069) (lf 3178801))) (node (node (node (lf 40133852209159) (lf 3228003) (lf 40133852209159) (lf 40133852209159)) (lf 1925307) (lf 7969930299079227113608) (lf 140203907735759)) (node (node (lf 99516339626117) (lf 139647641436176) (lf 99516339626117) (lf 99516339626117)) (lf 132504104607913) (lf 114912858284177) (lf 69827243663455)) (node (node (lf 88521357615255) (lf 2064419) (lf 88521357615255) (lf 88521357615255)) (lf 35738222026805) (lf 69825498701915) (lf 3178761)) (node (node (lf 55528088969221) (lf 139651399532616) (lf 55528088969221) (lf 55528088969221)) (lf 35738356162593) (lf 1612349146650951718) (lf 3326269))) (node (node (node (lf 84122371432581) (lf 3342701) (lf 84122371432581) (lf 84122371432581)) (lf 15906349229) (lf 1925339) (lf 13577380161132188794928)) (node (node (lf 18790686728) (lf 16912678936) (lf 18790686728) (lf 18790686728)) (lf 33538661834789) (lf 22817767492) (lf 70927023808625)) (node (node (lf 53328528793629) (lf 105565196386356) (lf 53328528793629) (lf 53328528793629)) (lf 106115557073053) (lf 140202833862815) (lf 3522841)) (node (node (lf 30239321546759) (lf 15772467302) (lf 30239321546759) (lf 30239321546759)) (lf 141300197695665) (lf 132506789404841) (lf 3211591))))) (node (node (node (node (node (lf 155655) (lf 3408201) (lf 155655) (lf 155655)) (node (lf 56628540137479) (lf 16643981419) (lf 56628540137479) (lf 56628540137479)) (lf 9445602264933327044768) (lf 132506789388489)) (node (node (lf 92919001391241) (lf 3408241) (lf 92919001391241) (lf 92919001391241)) (lf 4228259887) (lf 7315529805) (lf 141303419314353)) (node (node (lf 119307280507029) (lf 98966515908636) (lf 119307280507029) (lf 119307280507029)) (lf 169328817643556) (lf 22952001606) (lf 70927023611969)) (node (node (lf 53328528793617) (lf 126455917625396) (lf 53328528793617) (lf 53328528793617)) (lf 7084401006900703232156) (lf 1144037465621381278) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3391829) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 1630279) (lf 1007723)) (node (node (lf 87420906365063) (lf 3187075) (lf 87420906365063) (lf 87420906365063)) (lf 16040452239) (lf 5302181903) (lf 2072757)) (node (node (lf 87421711769747) (lf 98966650126366) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 8255168603) (lf 141304224751841)) (node (node (lf 123705863954589) (lf 136351656640566) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672815) (lf 123709890961617) (lf 3424553))) (node (node (node (lf 13355786375) (lf 3162463) (lf 13355786375) (lf 13355786375)) (lf 8560118005452542083208) (lf 1477224663142154308) (lf 62129856897103)) (node (node (lf 7674638256168252833928) (lf 10939924496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 91882494649641645491191824) (lf 62128917192783) (lf 17249050845)) (node (node (lf 103914386186381) (lf 12080930868) (lf 103914386186381) (lf 103914386186381)) (lf 136901614182553) (lf 139103322218715) (lf 3227907)) (node (node (lf 303139) (lf 1925315) (lf 303139) (lf 303139)) (lf 140200551866527) (lf 1603340847750594628) (lf 3424565))) (node (node (node (lf 40133852274697) (lf 3457381) (lf 40133852274697) (lf 40133852274697)) (lf 7315267629) (lf 647245) (lf 8855513644349823500462)) (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 8855234388183685070992) (lf 114912724066449) (lf 14093889002893577273406)) (node (node (lf 122606218043535) (lf 105564391079976) (lf 122606218043535) (lf 122606218043535)) (lf 33538661785629) (lf 69825498701855) (lf 3211535)) (node (node (lf 95119098552453) (lf 131956428636256) (lf 95119098552453) (lf 95119098552453)) (lf 11806492703664705601568) (lf 130857454854342) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 17046683755) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 128108474212521)) (node (node (lf 7379454313395251101828) (lf 3539313) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 14027432133) (lf 8892402629997261095088)) (node (node (lf 101715094446217) (lf 109961632350236) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973036711974) (lf 136904298930377) (lf 70926084087873)) (node (node (lf 53328528777241) (lf 136351522422836) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 70925010329693) (lf 3522847))) (node (node (node (lf 13221568645) (lf 3539285) (lf 13221568645) (lf 13221568645)) (lf 1333091880732491784) (lf 56629748359175) (lf 62129722662989)) (node (node (lf 96217938911367) (lf 3342715) (lf 96217938911367) (lf 96217938911367)) (lf 62125695688745) (lf 14966989007) (lf 25233981561)) (node (node (lf 120409073885339) (lf 109961766567966) (lf 120409073885339) (lf 120409073885339)) (lf 106115288719513) (lf 14832853147) (lf 141304224555201)) (node (node (lf 106113677910161) (lf 109964048269376) (lf 106113677910161) (lf 106113677910161)) (lf 96114251522628260181950494) (lf 8302034753247350751392) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3375457) (lf 13355901063) (lf 13355901063)) (lf 876603) (lf 119311039013063) (lf 69826438291535)) (node (node (lf 10403094675) (lf 13087408144) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 53331750363153) (lf 16980484317)) (node (node (lf 8117414157133615939724) (lf 15302156388) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4094124059) (lf 123709890863261) (lf 3326211)) (node (node (lf 1351843) (lf 123158724870216) (lf 1351843) (lf 1351843)) (lf 140200551768223) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 79791760533807327459983364) (lf 3424615) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12685025453) (lf 1486246157188972620) (lf 62129856946225)) (node (node (lf 711652314142883974) (lf 123155503644696) (lf 711652314142883974) (lf 711652314142883974)) (lf 3691421747) (lf 123709085524113) (lf 141304358756543)) (node (node (lf 8191210140627843104918) (lf 11275165736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187741) (lf 6375989279) (lf 3490067)) (node (node (lf 8412526040113757855906) (lf 15301697636) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115691421873) (lf 130857387475110) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (node (lf 127004935774343) (lf 139654083887216) (lf 127004935774343) (lf 127004935774343)) (lf 6778626117) (lf 136904835670185)) (node (node (lf 112710479126669) (lf 3252619) (lf 112710479126669) (lf 112710479126669)) (lf 12819243183) (lf 8707854109071898083468) (lf 1007715)) (node (node (lf 7969822190145161576596) (lf 10469859356) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1396149973036711974) (lf 136354476007624) (lf 141304359002305)) (node (node (lf 35736342700049) (lf 13087719478) (lf 35736342700049) (lf 35736342700049)) (lf 69823350956087) (lf 53332555735073) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3473751) (lf 13221666949) (lf 13221666949)) (lf 128104984289447) (lf 127007486189767) (lf 139104396091621)) (node (node (lf 927837191354318991) (lf 3408255) (lf 927837191354318991) (lf 927837191354318991)) (lf 26941055115281) (lf 16040714439) (lf 17249018073)) (node (node (lf 981886983952621714) (lf 10604077086) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297241) (lf 6510321755) (lf 141303419248833)) (node (node (lf 106113677893785) (lf 12885778496) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 9445746396616225063072) (lf 3309867))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13745036271623) (lf 13745036271623)) (lf 1925293) (lf 128107668971721) (lf 140203907735783)) (node (node (lf 86321931657349) (lf 131951059927056) (lf 86321931657349) (lf 86321931657349)) (lf 106114751766673) (lf 101553901283135817486237712) (lf 2089087)) (node (node (lf 10551816850933027127310) (lf 16107462768) (lf 10551816850933027127310) (lf 10551816850933027127310)) (lf 12685107355) (lf 1135028616763637916) (lf 3514795)) (node (node (lf 55528357437477) (lf 131954818023496) (lf 55528357437477) (lf 55528357437477)) (lf 1581121) (lf 1612349146651181126) (lf 3522871))) (node (node (node (lf 92919001325703) (lf 3178861) (lf 92919001325703) (lf 92919001325703)) (lf 11611185293) (lf 1695939) (lf 13577380161132323242032)) (node (node (lf 153933775577096) (lf 15771828248) (lf 153933775577096) (lf 153933775577096)) (lf 3691405331) (lf 8265082710607389065360) (lf 1153061708313116862)) (node (node (lf 18144022470681) (lf 16912810024) (lf 18144022470681) (lf 18144022470681)) (lf 106115557138605) (lf 123710025195679) (lf 3424537)) (node (node (lf 1368103) (lf 16913301604) (lf 1368103) (lf 1368103)) (lf 141300197728433) (lf 128108608659625) (lf 3227973)))) (node (node (node (node (lf 1089541) (lf 3211601) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 125907840344261) (lf 1925227)) (node (node (lf 17043571204103) (lf 3449251) (lf 17043571204103) (lf 17043571204103)) (lf 11745419407) (lf 7449747535) (lf 2072825)) (node (node (lf 17044376608787) (lf 16912711708) (lf 17044376608787) (lf 17044376608787)) (lf 104465954168998) (lf 1794139) (lf 141304358904033)) (node (node (lf 87046200935750735069642768) (lf 126456051843126) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576148511) (lf 12987084341976450596896) (lf 3309863))) (node (node (node (lf 2617319431) (lf 3244381) (lf 2617319431) (lf 2617319431)) (lf 128105521225897) (lf 1646665) (lf 132507057627309)) (node (node (lf 114908697059465) (lf 3539327) (lf 114908697059465) (lf 114908697059465)) (lf 35737416572945) (lf 8781650092566125265038) (lf 8523833435)) (node (node (lf 10478164998020239958042) (lf 16912728094) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 136901614280857) (lf 6510321693) (lf 9482761497348356702400)) (node (node (lf 106113677861009) (lf 16913006656) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117039) (lf 59930162520133) (lf 3211569))) (node (node (node (lf 40134925950983) (lf 3309923) (lf 40134925950983) (lf 40134925950983)) (lf 1053944579064430754) (lf 8560226109437932765320) (lf 140203907735727)) (node (node (lf 810733704834072708) (lf 86871619387416) (lf 810733704834072708) (lf 810733704834072708)) (lf 132503030800529) (lf 132506252353743) (lf 69827243532351)) (node (node (lf 87421577519247) (lf 2064547) (lf 87421577519247) (lf 87421577519247)) (lf 33539064504349) (lf 53332690034719) (lf 3211529)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 35738221944865) (lf 13208364209366475784230) (lf 3211583))) (node (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (lf 15906218125) (lf 1053962173398220994) (lf 132507192107217)) (node (node (lf 153933775577096) (lf 139648178307096) (lf 153933775577096) (lf 153933775577096)) (lf 1387141674136125476) (lf 2785372) (lf 70927023808609)) (node (node (lf 18144022437905) (lf 13087703092) (lf 18144022437905) (lf 18144022437905)) (lf 139101174472877) (lf 140202699612319) (lf 3162395)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 7121298999747529801888) (lf 136904835915977) (lf 3227975))))) (node (node (node (node (node (lf 1161947396767268868) (lf 3424585) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 88858040197222780681601030) (lf 16644923512) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602263833815416992) (lf 132506789388457)) (node (node (lf 110511187435657) (lf 3441009) (lf 110511187435657) (lf 110511187435657)) (lf 7449485359) (lf 6241755205) (lf 141303419117745)) (node (node (lf 88520954929289) (lf 100066027552796) (lf 88520954929289) (lf 88520954929289)) (lf 103915996881045) (lf 2801758) (lf 70926621089889)) (node (node (lf 53330676293663) (lf 12080472116) (lf 53330676293663) (lf 53330676293663)) (lf 9298010295745849426076) (lf 1144036915530023070) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3424597) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508196) (lf 5302198343) (lf 1941739)) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 7449862223) (lf 1876149)) (node (node (lf 102815008792731) (lf 100066161770526) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 6376087579) (lf 141304224751809)) (node (node (lf 88521357598865) (lf 16912924726) (lf 88521357598865) (lf 88521357598865)) (lf 69823216672799) (lf 141302345474257) (lf 3457321))) (node (node (node (lf 10134610055) (lf 3211615) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1477220814650114056) (lf 62129856897071)) (node (node (lf 1204243) (lf 92368640737296) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 62127843434513) (lf 17249050813)) (node (node (lf 6936696433977169445004) (lf 12215148598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9150418326558640242840) (lf 123709890977949) (lf 3252619)) (node (node (lf 319523) (lf 16644595832) (lf 319523) (lf 319523)) (lf 105015642808479) (lf 1603340847750594596) (lf 3473717))) (node (node (node (lf 40134926016521) (lf 3539301) (lf 40134926016521) (lf 40134926016521)) (lf 4094009381) (lf 876621) (lf 9372026984762365821102)) (node (node (lf 100615582834823) (lf 105563317338136) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320592) (lf 132506252353741) (lf 14093889002892771967038)) (node (node (lf 122608365592727) (lf 13087604776) (lf 122608365592727) (lf 122608365592727)) (lf 11658630518499585654812) (lf 8523604059) (lf 3522833)) (node (node (lf 125905692598437) (lf 136354475212896) (lf 125905692598437) (lf 125905692598437)) (lf 96718788228421268288176160) (lf 130857454854310) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 17047576702) (lf 96218610196615) (lf 96218610196615)) (lf 5167980613) (lf 136905372803273)) (node (node (lf 42333143965709) (lf 3359091) (lf 42333143965709) (lf 42333143965709)) (lf 7449468943) (lf 15906513101) (lf 9445818464107209818288)) (node (node (lf 119309428007061) (lf 123155772080156) (lf 119309428007061) (lf 119309428007061)) (lf 170428463505458) (lf 123709622395033) (lf 141304359002361)) (node (node (lf 35736342732817) (lf 16912908340) (lf 35736342732817) (lf 35736342732817)) (lf 69823350956091) (lf 53332690051105) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3359063) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 6912860231) (lf 62129722662957)) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622097) (lf 16040730831) (lf 25233981561)) (node (node (lf 120407194820755) (lf 123155906297886) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184567) (lf 14967070875) (lf 141303956250849)) (node (node (lf 123705863954577) (lf 123158187999296) (lf 123705863954577) (lf 123705863954577)) (lf 106115691405495) (lf 9445746397716005191840) (lf 3195179))) (node (node (node (lf 13356032135) (lf 3408225) (lf 13356032135) (lf 13356032135)) (lf 10994736881380318609442) (lf 128107132035271) (lf 69826438291503)) (node (node (lf 10403111059) (lf 109960827043856) (lf 10403111059) (lf 10403111059)) (lf 106114751766697) (lf 62127843385361) (lf 16980484285)) (node (node (lf 8117414157133615890572) (lf 15436374118) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8254890043) (lf 139103322218653) (lf 3350935)) (node (node (lf 1368227) (lf 126457259802696) (lf 1368227) (lf 1368227)) (lf 7084410014100092207262) (lf 1892455) (lf 3408183))) (node (node (node (lf 79791760605864921497911300) (lf 3457383) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879686285) (lf 1695949) (lf 70926084186161)) (node (node (lf 819738705199775878) (lf 125354526933016) (lf 819738705199775878) (lf 819738705199775878)) (lf 3959857203) (lf 132505178546321) (lf 140754603065566)) (node (node (lf 8191210140627843104910) (lf 15771959336) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 139101174472891) (lf 8523603999) (lf 3522835)) (node (node (lf 8412490009117514285188) (lf 15772450916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691389105) (lf 132506789404901) (lf 3522881)))) (node (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 16913465464) (lf 127005875364007) (lf 127005875364007)) (lf 5167947781) (lf 9150666052579048063176)) (node (node (lf 95118293049477) (lf 3375481) (lf 95118293049477) (lf 95118293049477)) (lf 11879702671) (lf 1695823) (lf 1007667)) (node (node (lf 7969822186296669536392) (lf 15771861020) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 123159866572952) (lf 141304358969585)) (node (node (lf 53328528744465) (lf 109963377180726) (lf 53328528744465) (lf 53328528744465)) (lf 35738356146207) (lf 12987084341976450695248) (lf 3326245))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (lf 101716705222821) (lf 127007083520135) (lf 132507057823917)) (node (node (lf 927837191354310790) (lf 3441023) (lf 927837191354310790) (lf 927837191354310790)) (lf 62125695672361) (lf 16040845519) (lf 17249018041)) (node (node (lf 1286173) (lf 15771877406) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 53332555816989) (lf 9482770506747171700928)) (node (node (lf 123705863938201) (lf 15772155968) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 6913040483) (lf 3326251))) (node (node (node (lf 40133315338247) (lf 3514795) (lf 40133315338247) (lf 40133315338247)) (lf 1532079) (lf 128107132035209) (lf 132507192058063)) (node (node (lf 99516339658901) (lf 136349106503696) (lf 99516339658901) (lf 99516339658901)) (lf 132504104607917) (lf 123709085573321) (lf 70927023726687)) (node (node (lf 10551960982613844549658) (lf 16643981347) (lf 10551960982613844549658) (lf 10551960982613844549658)) (lf 104466222637210) (lf 1826911) (lf 3547567)) (node (node (lf 29139809902597) (lf 136352864600136) (lf 29139809902597) (lf 29139809902597)) (lf 35738356260913) (lf 1612349146651181094) (lf 3178813))) (node (node (node (lf 110511187370119) (lf 3244397) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 1794255) (lf 111225898279995991998988336)) (node (node (lf 153933775577096) (lf 131951596797976) (lf 153933775577096) (lf 153933775577096)) (lf 92484965266054652776169490) (lf 8855378520966094717072) (lf 140203706269886)) (node (node (lf 18144022470673) (lf 139649252048936) (lf 18144022470673) (lf 18144022470673)) (lf 106115557138589) (lf 140202833862863) (lf 3473689)) (node (node (lf 30239724216359) (lf 139653278580836) (lf 30239724216359) (lf 30239724216359)) (lf 141300197728417) (lf 136905372803303) (lf 3260741)))) (node (node (node (node (lf 2483101701) (lf 3293521) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 112713432342661) (lf 893035)) (node (node (lf 25840603766799) (lf 3473785) (lf 25840603766799) (lf 25840603766799)) (lf 16040452263) (lf 5436465167) (lf 2040037)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 104465954168982) (lf 6376104027) (lf 141304358904001)) (node (node (lf 88521357631641) (lf 12214689846) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 12987084341976316379168) (lf 3326247))) (node (node (node (lf 4764803079) (lf 3277149) (lf 4764803079) (lf 4764803079)) (lf 128104984289417) (lf 44535120453701) (lf 8855504637150434525356)) (node (node (lf 6493974569610265067656) (lf 83572547584016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62126769446953) (lf 1712209) (lf 8523833403)) (node (node (lf 10478164998020239958028) (lf 139648580960286) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 106115288604825) (lf 53332555702301) (lf 3162371)) (node (node (lf 123705863905425) (lf 139650862661696) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117023) (lf 59930162520101) (lf 3227955))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 40133315338245) (lf 40133315338245)) (lf 1417261) (lf 8560262138234951729288) (lf 140203773452495)) (node (node (lf 87421443301523) (lf 10939990040) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607889) (lf 123709085573265) (lf 69826438225983)) (node (node (lf 105014032031895) (lf 17046986878) (lf 105014032031895) (lf 105014032031895)) (lf 35738221977645) (lf 6510338127) (lf 3227913)) (node (node (lf 55528894275589) (lf 126458870415456) (lf 55528894275589) (lf 55528894275589)) (lf 70922862567457) (lf 131407277777095) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 3309935) (lf 92919001325701) (lf 92919001325701)) (lf 8707709976289488437388) (lf 1679437) (lf 132507192107185)) (node (node (lf 153933775577096) (lf 86871887822876) (lf 153933775577096) (lf 153933775577096)) (lf 169328817643570) (lf 2785348) (lf 70927023808577)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472861) (lf 140202699514015) (lf 3195163)) (node (node (lf 56627600613383) (lf 16913317990) (lf 56627600613383) (lf 56627600613383)) (lf 9445602264933595545776) (lf 136904835915945) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0a50ec45509e5 0xe4c1f246c38c4a 0x10a42814a1f82f2 0x10bc2af85029443) (w 0x1dd444e88509447 0x36c0f48308944b 0xecc1de825c81b7 0x289e300845c8767)) (q (w 0x28a603b80810035 0x2214431c8af10c5 0x28b617682fe9457 0x200c517c8b3105d) (w 0x28ce45987cc9463 0xbb407c830f0ee2 0x1bc414f8322946b 0xdcc1c1825d0792))) (q (q (w 0x7dc1864a378da6 0x1ec40f0824f074a 0x1d143a087470f22 0x2ca51cc0070e7e) (w 0x190c3714a3b854a 0xd5409a4a3d8e06 0x1dc209ac149029e 0x28fe2838355945e)) (q (w 0x1f4c3728697061d 0x20dc3a98755116e 0xbb418747539066 0x290e45988b09483) (w 0x15bc522c7530a0d 0x3d60c580f4948f 0x29264dd834512c9 0x262c4c786351305)))) (q (q (q (w 0x1a843528a169497 0x1c9c39289ae949b 0x27a439989bc949f 0x6c449e4a4f949e) (w 0x462528c9e9137a 0xce44b24a538356 0xeec12e4a558676 0x6a408c43b18762)) (q (w 0x295e2db85d48777 0x273628985111399 0x27344f3850f13ad 0x23ac28688ec939b) (w 0x263a52cc9cd11f2 0x29764c68a5b8d3a 0x297e41788b31045 0x279c49d81b11375))) (q (q (w 0x298e52f850294c3 0x2922532c8af0fcd 0x1c3c4de4a678686 0x1c9c4df4a698e36) (w 0x203a393ca691436 0x28c2368765114e 0xcfc4b940a38002 0x24ba3b2ca4914ce)) (q (w 0x464524c1c10352 0x13ac2d54a67867e 0x29b6459884c94d7 0x297c27f4a6f9162) (w 0x1d64447869a94e3 0x29ce37f86e4911f 0x26ba3e2c89d0f89 0x24a2533c96b14ce))))) (q (q (q (q (w 0x46453381c10356 0x286438a89ba94cf 0x20d253ac727142e 0x1f0253bc86f1116) (w 0x19543784a799466 0x29f61e5831a94f7 0xc7a53fc6150d75 0x22bc4124a818796)) (q (w 0x13ec542c84f1507 0xcc44c944fb8b32 0xcfc4b14a8792ca 0x239a543ca87065a) (w 0x2a1c47288e10656 0x29b6536882e9513 0x2152545c2130bd5 0x16743f6885590ae))) (q (q (w 0x2a3e53287c2951b 0x2384473834111f1 0x227441347658eca 0x4fe09f85010f0a) (w 0x14064d6850f135d 0x1e164ed850f13d5 0x209e496850f125d 0x142548c3950dc9)) (q (w 0x22cc3f24a93842a 0x1dfe453877e952b 0x1f9254bc1b511fd 0x1f141824a999466) (w 0x1aea3e2c3e10fd2 0xb3c12e4a9b8c1e 0x2a7e16d8406953b 0xc32550c19f02d5)))) (q (q (q (w 0x13ac2da4aa38f9a 0x2434287890e954b 0x2aa61768300954f 0x21a4555c8b31105) (w 0x296e3508a5a955b 0x25823aac7550f0d 0x1e1e52a897b067e 0x11b43da884b1029)) (q (w 0x1a744c64a55849e 0x12942814aaf8d4a 0x6a41df8404894b 0x93c3a787b69563) (w 0x1f0c45788988f6f 0x2ad655486af1567 0xc6a55bc6a51239 0x2aee1db8ab98422))) (q (q (w 0x25e255ec19f1245 0x258a55fc9610662 0x2afe55f833b0652 0x2b064818331120d) (w 0x123622f848d08c1 0x1f0a561c26b04b9 0x271c00d4ac5915e 0xcc44cf49c792b2)) (q (w 0xd144d24ac792da 0x18e43694ac98662 0x215c3e44acb8aa2 0x2b3e1808acd9056) (w 0x2b4e1768ad189fe 0x2b56432888b1051 0x167a56bc5c909fe 0xf0c12e4ad9950a)))))) (q (q (q (q (q (w 0x2a5654a88b095b7 0x20aa56eca8f07d5 0x7044bd482b90ae 0x6d44d74adf9302) (w 0x67c4974ae1836e 0x73c1224ae3836e 0x18ac3694ae5839a 0x226e44e889a95cf)) (q (w 0x2bae3568ae98fd2 0x2a0c44c4aed87d2 0x1abc578c4ff15df 0x2bd6459886895e7) (w 0x93a57bc6bd0dc9 0x14cc2da47b58f6a 0x6ac2bd85b295f3 0x2aae55588b095f7))) (q (q (w 0x91a296c52d0b5d 0xc8257ec601042a 0x124423e4aff8426 0x16cc2da84b30a56) (w 0x4ae09585309603 0x2c0e3ac88690ba9 0x141a582c2db0809 0x2134583c759105e)) (q (w 0x6a585c59d1613 0x6a495c9211256 0x2c2a586c0e701c2 0x2c344d44b0b8ac2) (w 0xdfc2034b0f9396 0x2b741824b11836a 0x44a56ec1d9057e 0xa4c1fe4b13810e)))) (q (q (q (w 0x22bc3d14b158536 0x46a58cc7c3162f 0x2c345148b1b81aa 0x3445144b0d81c2) (w 0x28a65868119022a 0x22743f44b0d836a 0x22744194b1d8f4a 0x140c58fc8b71067)) (q (w 0x2c8e1cd83e89643 0x2c96428889d100d 0x1d12593c067117d 0x2ca600387b1112a) (w 0x140a595c8951021 0x1a7447d4b2d8ac2 0x2cc60cd859e965f 0x2cce41288af1009))) (q (q (w 0x30259ac2ed0619 0xe0c12e4b37812a 0x7642e4437386e6 0x1d363a7874c9673) (w 0x1d3e3a8882509f1 0x1f4c41bc857106d 0x3be06780ee9677 0x2cd259ec1d9044d)) (q (w 0x14f427e4b3f872a 0x2d0e1d784009683 0x2d164d884111359 0x100a5a3ca850b35) (w 0x2a3c1f24b4986b2 0x29b42cd4b4b85fe 0x2d3e59d8310969b 0x202a5a8c2ed0a0a))))) (q (q (q (q (w 0x2d4e3d4880b90ae 0xec23bdc7570ef5 0x68c203840506f6 0x2d5e268859c96ab) (w 0x1a5acc41109f1 0x2a8a3a2c7470e8a 0x297c59647478eb2 0x2c5c4124aa389fa)) (q (w 0xa6c14983fe962f 0x2d7627a868896b7 0x1a225afc82509f9 0x49c0b64b61897e) (w 0x2d96034844696c7 0x2d9e4bf84111305 0x2da64cd8411132d 0x1f523d5c7570f55))) (q (q (w 0x132c22447d58eae 0x1f2e3ab87ca96d7 0x93a594cb29049d 0x1a6418647b18f62) (w 0x2046408846c96db 0x9725b7c36b04b9 0x22221b8c38106e2 0x222642983819116)) (q (w 0x11125b8c59f0cf6 0x1c5c5094b738822 0x1c8c50a4b758e1e 0x14c2391cb751436) (w 0x22bc3b94b778252 0xafc59e47c38f86 0x2dee41284fe96f3 0x22325bec80b0889)))) (q (q (q (w 0x1d5e3f7867b0eae 0x1ddc404c88b1011 0x2ccc27f4b7f81fe 0x2e0e34b8a909703) (w 0x3125c2c091029d 0x2dfc5b544f389e6 0x1a5c3724b6b80d2 0x2e1e541877296ff)) (q (w 0x1a5c4c53b09f1 0xc4a39fc7410e7e 0x7644fa4741874e 0x2d7a5c5c69f14b6) (w 0x28bc3e047518ea2 0x1e9a5afcaa90a12 0x2e3e3bb8b8d9116 0x2cb42ab86f71435))) (q (q (w 0x2e462f184250a06 0x20bc3ac877101f1 0x26f40cc8b911727 0x2d7c4d3832f062e) (w 0xd542844b91884a 0x10940cc835581f2 0x2e5e29e859a972b 0xbb45cccb4f0a11)) (q (w 0xff41538b3c9737 0x6044de893d076e 0xd6407c81730332 0x1dc43d087c1060a) (w 0x1bc23acc82f0eb2 0x1c9c4de8b9d8772 0x1d645968b951436 0x84c4ba8b8b1722))))))) (q (q (q (q (q (q (w 0x296c4fa8b9b134e 0x178c0fa84250d3e 0x1f2c1804759965e 0x2e465c380f8965f) (w 0x7241804b9589fa 0x10945514b9b838a 0x1dd644e87749547 0xc4a5cfc0f90fd2)) (q (w 0x2d345964ba18726 0x29944124b4d8ac2 0x1094596482587d6 0x2e8e34b86e094cb) (w 0x1bda3acc69d0eb1 0x1adc18f4ba58796 0x2ea6092814a974f 0x16723bec8a50ef9))) (q (q (w 0x158c5d5c50514da 0x5bc0778170975b 0x18ac3448a1281df 0x218422285cb0996) (w 0x2cb441788b31006 0x27d450d8b8b0822 0x1a7c37789d912ea 0x1c8a5d7c6b50d3a)) (q (w 0x20c42228b2d0996 0x22bc5bd4805900a 0x27d4208880516f7 0x201634e869f13b2) (w 0x20125d8c07b0181 0x12ac5d74805884a 0x201435d84390966 0x1784027840b084a)))) (q (q (q (w 0x1d6419a82130bc6 0xfa40c3893c900b 0x22741c483cb0fd2 0x2de439c87a50dee) (w 0x1be42c483d5057e 0x6cc51447a58cd2 0x2d04160891d11b2 0x22cc3d08823167a)) (q (w 0x1e943938b2d105e 0x144c19a81cf03ea 0x24f415e8b228f4b 0x5cc0d9819f11b2) (w 0x208c5a0891d1452 0x26f441788b30fca 0x284c3918731165a 0x144c19a81cf0f4a))) (q (q (w 0x2c3448e47a58df2 0x20bc45988231682 0x109439389bd165a 0x1c9e28983350816) (w 0x161429e819f1239 0x5cc2c486d5169a 0x222c41a8504961b 0x155c3918b790f4e)) (q (w 0x24744118b408f4f 0x2c344178a291166 0x1c9c3d287a7165a 0x1a7c37c897513ea) (w 0x10d428986bb0d3a 0x102c21281cf03ea 0xcd41098a5b0bc6 0x1c9e40285e10eb2))))) (q (q (q (q (w 0x1f343acc8b30f41 0x1e9e1d38a468f4b 0x1f3629e8ad91681 0x201621281f51731) (w 0x1c9c52d89a705da 0x3340b547278d3a 0x29b653685969453 0x2ca586c0911761)) (q (w 0x22c08d4b23853a 0x2ebe2898345169b 0x2cee18a8b3b0a11 0x2dba5d8c0e51501) (w 0x2aac33a4b6f86ea 0x2ed634e8a1a9767 0x2ede21c850d13d1 0x1a7452d8b51134d))) (q (q (w 0x29e653c82fe96a3 0x155c21281f516a1 0x1bc25a8c5e30dde 0xc5e2f18b51062e) (w 0x1a7437784b3176d 0x13c20583170d76 0x2ed439385e30bc2 0x27ac3928a1a862f)) (q (w 0x89a2f0c3170e4e 0x2e7c1f547258f56 0x2e7e459886096a3 0x27a25dac19f175d) (w 0xc5c2f0870f0e32 0xe6c37243178e4e 0x39418f45e18ade 0x171a5dcc335176f)))) (q (q (q (w 0x1ba25ddc3010d32 0x14125dec5d50d2a 0x5ba5dfc4290ade 0x2a406140af815e) (w 0x2f0e32186e09783 0x48608f812114a9 0x19e2458cb9f1161 0x13ac30c4aab9556)) (q (w 0x2f1e44e88b6978b 0x2f26128825307a5 0x2f2e005800901d9 0x9725e6c093029d) (w 0x9b41724bcf8cc2 0x2f4620284010532 0x13fa599cb330895 0x15bc50c4bd38822))) (q (q (w 0x141c52f84fc97ab 0x1a403188ce97af 0xde45058b6e97b3 0xdb41bd825c97b7) (w 0x2f7e2bd86f297bb 0x14225f0cb4509fd 0xc825f1c5db14ee 0x29525f2c04d009e)) (q (w 0x1752327c64d0c9e 0x14cc2d54aad955a 0x2fa6518844697cf 0x19d4443c89d110d) (w 0x46244ec5d710da 0x190c3744beb8086 0x28ae51586748dd3 0x101420383b517b9)))))) (q (q (q (q (q (w 0x9745ee8b4297db 0x2d0e5f682d7059a 0x2fbe2a584e10b69 0x2fc64e9860f1405) (w 0x1712221c4430cf1 0x2f1c4364ad595aa 0x2f1e2ab85b290db 0x100420382d70761)) (q (w 0x21be445886e97e7 0x10f45facb6709fd 0x1d663ac886897ef 0x482434c0811635) (w 0x27c5944bf9813e 0x56408f811d013a 0x24f204fc17702ae 0x219208fca1b0ade))) (q (q (w 0xa408a41779116 0x17dc35d48658232 0x221c403488b8e5e 0x101c16a83b0900f) (w 0xb5c12e48878802 0x100420383af076a 0x2ff610b831c97f7 0x141c5ffca2f112d)) (q (w 0x972601c6ab1803 0x49c1ab4c05875e 0x302658f8506980f 0x13f2605c3b90639) (w 0x20ba577c6ab15de 0x14242e4882f973e 0x2e7e2db84290822 0x17aa14ac2951585)))) (q (q (q (w 0x15bc6014ac3808a 0x303e267844a981b 0x1014608c2990de1 0x1d340034c138766) (w 0x3056033844a8e9b 0x24da60bc2cd16dd 0xc8260cc0e5181a 0x47c6014c1b8432)) (q (w 0xed45b74c1d81ca 0x30a5b7c407080a 0xf2456d4c1f814a 0x3086538850695b7) (w 0x2a543734c238822 0x19e44038448952b 0x175a403c4cf0c86 0x240784c258b6e))) (q (q (w 0xe2418d4c278016 0x1fba615c1f51853 0xe2418e47ef8fe2 0xc6c14e8170985b) (w 0xa4c18d429d878e 0x30c656d831e985f 0x10a4619c5b70bb1 0x30de60485e0986b)) (q (w 0x30e645f82c111ed 0x12f261dc3b9063d 0x10a45f144bd8156 0xb045094c3d8c86) (w 0x17e42304c3f91b2 0x12405f4c4189d6 0xec42024c438086 0x21b43734c458362))))) (q (q (q (q (w 0x312637d8c0c988f 0x972625c5570b5d 0xe1a626c37d06de 0x31321c3c25104ae) (w 0x30bc2024c119822 0xedc18d4c2f876a 0x1e363f8878c989f 0x2a6a625c5331895)) (q (w 0x10dc6204a9b8a1a 0x1424212845a9883 0x11b459587f498a3 0x1c2450a47f58836) (w 0x305c5fd4b2b8dfe 0xb5c2034b6f96de 0xf143794c1786ea 0x1bec50d4c5384ba))) (q (q (w 0x276420889f498ab 0xc413a81ee98af 0x28ee25d8a3a83df 0x7ba591c0491645) (w 0x102c21d41ef839a 0x199631486648877 0x10e2331c6290cc5 0x102421144398816)) (q (w 0x86e0e7821a8847 0x199a10ec1cf0439 0x189c31f46678c52 0x7c60e681f08c7f) (w 0x7b20f9c1cd03e5 0x1a745c541ed839a 0x31661948bb09717 0x2a6a14ac1cd0529)))) (q (q (q (w 0x187c3194a9b8e5e 0x18c630f86308c67 0x82a103c1c7040d 0x71c104420b838e) (w 0x7260e482f6838f 0x1942104c6210ca5 0x188c2dc42f78c42 0x7860e281e08b73)) (q (w 0x2bf2328c0eb1575 0x257c587465380f2 0x2bf60d98b0c9577 0x221a204c4091601) (w 0x15ac2524887835a 0x2c061fa8c10894b 0x28e2327c6210c9d 0x1d2c00341c5838a))) (q (q (w 0x1d0e3a180068e97 0x322003c749000d 0x1dac06447498ed2 0x1dae3b680c88ed3) (w 0x93a064c76f0191 0x1ebc127476d8f5a 0x93e3d9824e8edf 0x722148c7b90521)) (q (w 0x203423641c98f7e 0x1ebe407846c8f5b 0x11b23d9c81308d9 0x205c23647b9902a) (w 0x12a640c84a888db 0x16e23dfc85b0b71 0x21742dc480d90be 0x203e448869a8b73)))))))) (q (q (q (q (q (q (q (w 0x1b0a34dc8930d35 0x22b436148139152 0x1b0e45586c2902b 0xa423a4c8b30e91) (w 0x22cc25442919166 0x1da645787688953 0x1de2407c8af101d 0x215c3b5477990ae)) (q (w 0x1d9e3f887668ed7 0x1fe2064c7f10191 0x229442247f1914a 0x1db6452876c8ff3) (w 0x1e4a3d6c8a50f59 0x229c3a14793914e 0x1dbe453876e8e87 0x1d7a3d7c8a70f5d))) (q (q (w 0x22543ca475f912a 0x1e6e44a879a8f2b 0x7223fec8950ff9 0x22543df41c9912a) (w 0x1fde43e87f68f7f 0x93a003c87d000d 0x21f43d9424f90fa 0x1d8642587608f67)) (q (w 0x207a3ffc84b0ffd 0x212c42048179096 0x1d2e425874a9033 0x1f823dcc84b0f71) (w 0x1f8c3cb47e18fc6 0x1e0e3f187828f2f 0x1d8a3cfc7e30f3d 0x1f8c3ed47638fc6)))) (q (q (q (w 0x1f8e4e2801a8fb7 0x6a23ac4750035 0x259c00d440b8816 0x21064e1801a903f) (w 0x6a422c9ab0035 0x272c00d484b9392 0x216e4ca801a90af 0x6a42ec8e90035)) (q (w 0x25f400d485f9382 0x2246466801a90fb 0x11f200dc90b0035 0x3c23e40198032) (w 0x5600a847c801f 0x194223ec9530fc5 0x72c40646518656 0x16e60e585b88fc7))) (q (q (w 0x207a0e5c1cb0f7d 0x253442047bf9282 0x207e4a48844901b 0x215a420c95d1095) (w 0x251c42d484592be 0x215e46f885c9097 0x21f242dc94b10bd 0x2314448485d928a)) (q (w 0x6e480801a90bf 0x2eea43ec3ed1601 0x38440f489183b2 0x2bac1f5489381ce) (w 0x290454c83e0912b 0x7642e548a58726 0x1bfc1cd8aec914f 0x22ae03b8c409153))))) (q (q (q (q (w 0x2ca2456c3611239 0x75c457c2f105de 0x271a459c30505fe 0x281c00780150032) (w 0x39c07089c6918b 0x2764033822c919b 0xc3a474c69d1716 0x1f54187490b8726)) (q (w 0x91413581f292cf 0x85610a86010ca6 0xf92329cab305fd 0xd8444a497d95d2) (w 0x26ae57886b0932b 0x11824bec97d0d59 0x26124e0c4eb0c26 0x1a2a4e1c97f0852))) (q (q (w 0x1ee24e2c5fb0caa 0x26a24e4c56d0ad2 0x242a4e5c39b0726 0xb0c5764a3985da) (w 0x2bac50f4ab38e12 0xbc408e874895d3 0xc741e1829495d7 0x84c2fd8247048a)) (q (w 0x55c5fc81589603 0x2292050c1590142 0x29e4520415786c2 0x29e61c982ed114b) (w 0x2c3607380e10f7d 0x1954587c2130bcd 0x21f41de84049777 0xb54602487d989a)))) (q (q (q (w 0x2fe620384010596 0xb2c602c3b50809 0x1002608cbf9189a 0x7bc0a7487d90fa) (w 0x132c22541ef8612 0x2dc62648b709883 0x2ca60fc81ff1651 0x89a62dc6410ce9)) (q (w 0xb2c12e4c5d83ea 0x7f42eb4c5f85aa 0x2bda630c5b70c86 0x13242364af78ab6) (w 0x7f46124c63898a 0x15762ae859a98cb 0x319e32085570ddd 0x31a630f86210ce9))) (q (q (w 0x235a635c77b1119 0x31b64ac8a0718be 0x31be3dc88790c65 0x156c57b8a6f0b35) (w 0xbd41874a6f8a6a 0x31ce1db831e98e3 0x227a63ac5bd101d 0x156c2cd4c77971a)) (q (w 0x14cc573455b8a6a 0x31e62e0880e95cf 0x31ee4d483bf124d 0x31ec1db83b9127d) (w 0x157629a855c98f7 0x166c63ec751109d 0x3206320867898ff 0x320e1b4824f0fb1)))))) (q (q (q (q (q (w 0x1b9a642c6431849 0x207a643c3a70aca 0x207e00780150032 0x2952644c5c30cf5) (w 0x165c32486bf0a76 0x322e57b86e70dca 0x1a4646c4110895 0x32460fd8310991f)) (q (w 0x324e048807d0189 0x307a64ac7150de5 0x190c2ea4c1f80e6 0xc941fe4c978b6e) (w 0x3c26d80c49933 0xc7a03ec09100fa 0xedc64c4c9b864a 0x1326264859e9933))) (q (q (w 0x1f7a1d0c3a10dc9 0xeae1a583ab049e 0x1f7e6498c1f138d 0x307e14282870dc5) (w 0x327614282870dcd 0x187c3d688750c61 0x1eea650c265193f 0x206a3ddc2c50eda)) (q (w 0x328e26a881b8f5a 0x18c2652c39f0619 0xbcc6524ca784ca 0x32a61e586f2994b) (w 0x171a655c6550ddd 0xa0c1894cad8c46 0xa0c6124caf850a 0x5dc44f4cb1850e)))) (q (q (q (w 0x32ce2db86b10b8e 0x32d625084a70ba9 0x172a65bc77b1145 0x1b822e5c4870916) (w 0x29ca65cc6250c42 0x2822539c38f0d7e 0x1c544dc4cbb8d4a 0x1cac50a4cbd8e22)) (q (w 0x286a65eccbd137e 0x32f450989bd0e3e 0x32fe24585c4997b 0x1122660c6a512b5) (w 0x187c6564cc380d2 0x6400a880c995b 0x2e3c116480d801e 0x202c4504b8f81fe))) (q (q (w 0xde44ae8bda998b 0x33263858894998f 0x1d3a40fc9b7103d 0x1afc37144818902) (w 0x332e437889e8e9f 0x2042666c3bf0de5 0xacc3da4ccf8ffa 0x85c2f342a98552)) (q (w 0x2c942254cd18cb2 0x6843ef4b258b3a 0x2c7658e822a8fbf 0x2b6c3794cd387d2) (w 0xe3c35f86e499ab 0x1fa41f24cd794aa 0x2a541f447758eea 0x15442a488c48fd3))))) (q (q (q (q (w 0x290c5c1830e952b 0x11fc4624b839466 0x319425185d899b3 0x231266dc1fd0b6e) (w 0x328a66ec4d909c6 0x21ca29bc5370a7e 0x1d1c3d0453f8faa 0xb5c166825c8e8f)) (q (w 0x18a43778a0e859b 0x3fc512859c85af 0x337e427859890e7 0x33863f28a33061d) (w 0x1236246842308bd 0x86a5c1c3951705 0x338e2f585e5053e 0x3396230802d08b1))) (q (q (w 0x53a673c42308b1 0x1c345094ce98aa2 0x1992676c9bd19d7 0x14fc1894cef8546) (w 0x33c6211845a8a7f 0x23125fec3c717f9 0x32d42ce4cf38156 0xe44100830c996b)) (q (w 0x127424c85d499eb 0x7d41234cb5996a 0x83418e40898112 0x2eee2fd8bba99ef) (w 0x1b542f283170bcd 0x33ee42a88a099f3 0x2e5a67ec7310d75 0x135c2d94b978326)))) (q (q (q (w 0xa840594cff8af2 0x11dc2ba816d02d6 0x12e402380b69a03 0x340e259843a8973) (w 0x341604080d90235 0x140a683c6a512e9 0x342e5178d098aae 0x21f2686c27105c9)) (q (w 0x3434369487d8772 0x31341668c049a1b 0x16ba687cbfb06de 0x10a44034d118a66) (w 0x10a42088446900f 0x54007808c9a27 0x2b0a68ac4f109ce 0x10c08b4ac38086))) (q (q (w 0x1c5443e4d178642 0xa7c2f1821c90fb 0x1c54378429f809e 0x34665418b408bc7) (w 0x2f5a687c72b1a1d 0x134433d4d1b8a7a 0xdec6098bdc9a3b 0x347e07181189827)) (q (w 0x1b9a690c071034e 0x14cc63f4d238c86 0x349e25f845c9a4b 0x34a639f87f30835) (w 0x128c32586bf14a9 0x290c28186e70dca 0x2cc0b84d2b945e 0x2a425f80c29a5b))))))) (q (q (q (q (q (q (w 0x34c60c987cc9a5f 0x1c9e2f287270bcd 0x34ce0c385630b39 0x2d6269ac3c71771) (w 0x44252fca2114be 0x302a69bc0d500f6 0x12c10e4d39842e 0xdb462f8b549a77)) (q (w 0x34f62f8872696ab 0x192421384a50951 0x145c35d44a5945e 0x145e53b85d48953) (w 0x2d544434d3f8a0a 0x1c6e38d86f296ab 0x1a4a6a0ca2f0a11 0x2b5427f4d4389d6))) (q (q (w 0x30460e18c109a8b 0x171a6a3c2c30cf1 0x13ac2d94d498b6e 0x353628f84fc9a97) (w 0x14245ffcbff0d5d 0x2a7e19b8a9e9a9f 0xc3c3578a33112d 0x2c6e03f8b1a9aa3)) (q (w 0x34f26a9c19901f1 0x1c145cb4d558c82 0x2b3417f4b978ac2 0x5ee0bd8c7e9aaf) (w 0x1ac26acc3bf17bd 0x16c26adca2f112e 0x357e3948d5d89e2 0x197c6b0c4350bc9)))) (q (q (q (w 0x35965ff8b2c9ac7 0x179a6b3c4bf0b59 0x12c40b84d69845e 0x331666286b08963) (w 0x33326b5c37f0da5 0x6a408a4ccd8e2a 0xcdc1844d6d867e 0x356c28441eb83d6)) (q (w 0x35be6a088969ab7 0x196e32d857f0de9 0x20e2673cce519cd 0x5fc51a496792ce) (w 0x1c944334d718726 0x53c01381128e4b 0x1f2c4334d7381aa 0x35de0e084009aeb))) (q (q (w 0xbfa589c1a71625 0x142a6bcc88f0f82 0x2140884b939726 0x6d408a41a7834e) (w 0xaf41f44d7b8686 0xd0c39986ba9afb 0x202c2234d7f8a22 0x360e0d785b29b03)) (q (w 0x16ba6c2c18707d1 0x28c42844d87836e 0x1a7c561848c9b13 0x362e00485fd086e) (w 0x35426c6c1a50b5d 0xec41fe4d518d2e 0x19fe33f84029b1f 0x16ba6c8cd090b5d))))) (q (q (q (q (w 0x14b26c9c72d0382 0x1aa428d452d8a5e 0x365e2bc85ac9b2b 0x2a0c6ccc8990d61) (w 0x355e6ab84fe9b37 0xc3a6cec5730a61 0x360a6cfc2ed072a 0xafc33c4d838af6)) (q (w 0x19de1c086769b43 0x15841ca87050ea5 0x368e2b08a208ea7 0x44a5c3cb8701f5) (w 0xcc41904da580ee 0x13ac2314da78426 0x2ffe5ff85029b53 0x4626d5c2130489))) (q (q (w 0x345a6d6c0e700ee 0x12fc2d84d1781ce 0x1d863b0879c9b5f 0x1aaa6d8c32d1a1d) (w 0xd408b4ccb9996 0x12d421c402d805a 0x4622f5c5eb0bce 0x36d62878db38116)) (q (w 0xc8a6dbc79b0415 0x2b6c3784db98796 0x2a4e0528a929b77 0x2a726dec42f1659) (w 0xd42114a9d858e 0x5ee29e817a9b7f 0x3706245851f08d9 0x370e1cf83a514a9)))) (q (q (q (w 0x29fa5abc70116ad 0x136c25e4dc58666 0x93c3ec8366897b 0x1b4a26dc28d0696) (w 0x215a6e3c37f0e56 0x23d400780150032 0x28a60658a2890af 0x372626b84e10029)) (q (w 0x166a1a9c35304b9 0x5d407c4dcb8e16 0x11c07280b09b9b 0x11e591832d0636) (w 0x2c601880270481 0xa601980290481 0x1672019c8af05fd 0x1452457c4cd030a))) (q (q (w 0x373e0888115010e 0x7826e8c5f51515 0x1ec43a587951922 0x194c3584c918f6a) (w 0xa9425d86648ca7 0x1c8460984009ba7 0x1422609c32d0772 0x1f5451783110082)) (q (w 0x141a6eac8a3112e 0x29046ebc7d3106e 0x376e3dc86c29bb3 0x32de07c8cb70d61) (w 0x9023bac77501f1 0xed467b4ddd84da 0x377e21485d899ef 0x16726f0c38915d9)))))) (q (q (q (q (q (w 0x1bfc6064de38ac2 0x15840cb859c981b 0x84406780ec9bcb 0x379e2b7850681db) (w 0x1be46f4c5571805 0x30a6f5c6f10dee 0xc7a6f6c4f1037e 0x366c27e4def8712)) (q (w 0x37c603180fe9b37 0x10025a7cb4f0a0d 0x311c2eb4df38352 0x363e0d48d8e988f) (w 0x2c126fac18901fd 0x1d40884b058772 0x195467c4df781ce 0x2e6c5628d9899f3))) (q (q (w 0x2a924a1ccc11286 0xd641814aa58a1e 0x124c13e863e9737 0x2d362878b4c8927) (w 0x454088808b0a29 0x250e4a189569983 0x250a264c53b0991 0x37ca4a1c95b0d3a)) (q (w 0xb245e04957867e 0x12b625685b492b7 0x2f062b081991b95 0x33e26ccc5610a0d) (w 0x2b3427e4cf98bee 0x18e427386929b97 0x37e61bf8aca9be7 0xff26fdc0530895)))) (q (q (q (w 0x59425c4dfd8656 0x12e62488dbe82cb 0x37e253dc71114f5 0x143c4554dbf8e56) (w 0x370630f8dc09157 0x55a6fbc3311bed 0xc945b7415782f2 0x856004821496df)) (q (w 0x3452637c61f18dd 0x1cb46084d1589ba 0x304e0da8c129823 0xbaa252c56b0949) (w 0x1612174c2e904a2 0x852175c58308ee 0x120c240407980f2 0x12062758d14842b))) (q (q (w 0x2c2a252c4c30949 0xd424644c38e0a 0x76455a403588be 0x14d429d846c8b07) (w 0x2ad62db8b388b0b 0x23ae5ec8b2711d5 0x10a42ea8c670a05 0x53a585c86b1062)) (q (w 0x2c9e36984938926 0x2f6617687d50621 0x1d1c1134c6783fa 0x31940fe8cb1051a) (w 0x345651983108e8f 0x37e60fe82ed0f42 0x171c244866d194d 0x89c63388670b92))))) (q (q (q (q (w 0x7f43b688751bf2 0x76417687470b6e 0x1d1e4a18c650c42 0x327a360c6c10d35) (w 0x9943a386c10912 0x219c2e485c70cda 0x89c6328cdb18ce 0xc02360c5b703fa)) (q (w 0x2ccc27c4c6783be 0x34a2653c4111667 0x1c4c3774d299286 0x357638e8d5c9bf3) (w 0x16d26ffcacd0609 0x35d42e44e0189da 0x13ac28d4d758602 0x3e2701c5af0b62))) (q (q (w 0x192c3da4a3f947e 0xbc417786e10e96 0x18bc2e183010d2e 0x2db42eb4e059286) (w 0x1752143c287050a 0x381e2db8b6d8852 0x203262acc551425 0x10ac284480d93de)) (q (w 0x382e38a8d6a9c13 0x269c50d8c591279 0x912706c98f11f6 0x18fa707c0750422) (w 0x33ec2cf4e11891e 0x2406e459f8d56 0x211c2b84cfb8022 0x38565068e138f5e)))) (q (q (q (w 0x19d270bc4290a11 0xc4270cc6430df6 0xcec6604e1b85ea 0x300660086b09c3b) (w 0x387e2b18561127d 0x1bda710c6610bd1 0x16dc4ef4e238cc2 0x38c06f885a9c4b)) (q (w 0x17b43148bce9c4f 0x274c62f88ce979f 0x217a62fc4cb09a2 0x234c00a800f0032) (w 0x12b625685ae90bf 0x38a6273854d0b61 0x38ae1db832b0635 0x38b626b85770b61))) (q (q (w 0x38be19582131815 0x1f2c718c8631121 0x38ce35888a31132 0x19cc33c826518dd) (w 0x2be1e680ae9c6b 0xe541768ce107c5 0xa8413c835299c3 0x5b455081490296)) (q (w 0xd4e55586e684f3 0x171c244862f14a9 0x33c2555c9430b92 0x1b82039c00900e6) (w 0x1b8a678c6bd0ace 0x20042194d519aa2 0x159c2b58a549c6f 0x2df44504e399286))))))))) (q (q (q (q (q (q (q (q (w 0xbbc17f4b7d8d5e 0x38f63898ca89c77 0x38fe2ce84830b35 0x48204fc943013d) (w 0x250c32741219286 0x322e4a18c8a8c9f 0x2ca2459c9431165 0x250c39f4b299286)) (q (w 0x1e4a180068e7f 0x1d323a1c9430e85 0x250c3a2474d9286 0x1d2e4a1874a8e8b) (w 0x2823dac9430f69 0x250c3db40a19286 0x1ec64a187b08f6f 0x1dba3b6c9430ed9))) (q (q (w 0x250c127476f9286 0x335e4a18cd6849f 0xaa252ac94314a9 0x250c3dd42a99286) (w 0x320e4a18c828f77 0x34aa1d5c9430755 0x250c26d4d2b9286 0x370e4a18dc289b7)) (q (w 0x3242019c9430065 0x3444e349439286 0x1d410882469923 0x2f265e481f29c83) (w 0x271a721c58518fd 0x2d2a722c0d101aa 0x1c142b28b7f030e 0x1e740e34e478736)))) (q (q (q (w 0xcc44d34e498e96 0x17d42f34e4b91f6 0x7d46424e4d8426 0x184c4fe82411422) (w 0xf92642c6010116 0xe6c72388bd0fde 0x18c2723c1870e0a 0x16dc55a85c70912)) (q (w 0x190c6234e4f83b2 0x1cfc3ad4c478b6e 0x6cc04281188eb7 0x394e34f89f49ca3) (w 0xd4a72ac56b0dcd 0x132c33c4e578996 0x13f42908dda9cb3 0x31fa6edca83101e))) (q (q (w 0x46272dc5590a6a 0x2c6c46689c700ea 0x3c00a885a9cbb 0x1a2272fc9e30032) (w 0x11b231cc63909c6 0x20cc2834e618e9a 0x130421384449cc7 0x39960ec83008983)) (q (w 0x90a733c70b0d65 0x100a015c2470056 0x3412121c27b04e2 0x1044579427b8672) (w 0x39ae0bf8a3e9cd3 0x94612882570709 0x95e2af85591021 0xe4c1878a99143d))))) (q (q (q (q (w 0x287e1b082fe870b 0x17b254cc69d1415 0x366c5034e6d8426 0x14cc3698a0a9cdf) (w 0xfc43138e6f1ce3 0x1a22737c3ed1532 0x39ce313862909d6 0x27bc73ac6a31415)) (q (w 0x39e62088af09cef 0x8b2738c6271ce1 0x8e46b44e7b83b2 0x13c2f242398c52) (w 0x17b26b4c6290bce 0x39f6314821917ca 0x262473fc6a51415 0x3a0e06b88f49d03))) (q (q (w 0x3a1640887fd0865 0x366a743c1d91ced 0x3a2631386d30a66 0x32c08d4e8b9416) (w 0x39c23e4e8d8232 0x30045034e8f81c2 0x2a645034e919532 0x3a1e74382269d27)) (q (w 0x2d7274ac1fd1669 0x11e4239862905be 0x7f41894b5d8c4e 0x3a663958a0a9d2f) (w 0x15ac242881b09a5 0x141c33c8cf10ac2 0x206e30e86431c32 0x3ea74dc7151415)))) (q (q (q (w 0x18a43784e9d8ef6 0x3a863788a0e9d3f 0x3a6c3148e6f0de1 0x3a960fe822a9d47) (w 0x3a9e0ec83251311 0xbf41cf82690e8d 0x28cc56282ed1d2a 0x218c2e387a115ea)) (q (w 0x1d1e2db81d90f46 0x3aa618e8d3b063d 0xc72392c7250b8d 0x39bc12c8c9b1a76) (w 0x1b7c1894c9b8b9e 0x26840fe8c0118ca 0x225c3ea8af51936 0x283c4b786b11146))) (q (q (w 0x39dc54c8a071d46 0x280c37d881a9937 0x18c03488d305be 0x3a8c507896f054e) (w 0x39bc12c8ea89a77 0x1d1c1134eab8b9e 0x3aac4d081fd1d5b 0xa9c64d898903b2)) (q (w 0x3a8c507896f1cee 0x2e3444f86b09937 0x290c1c08d3a9d57 0x1ac444b889f145e) (w 0x7f44d0832d10ae 0x7647558227045a 0x11ec23c8473054e 0x326c54c8a0712de)))))) (q (q (q (q (q (w 0x2bca64dce811cee 0x3aae22e8d3b881a 0x39dc37d8c97084a 0x19e425f84cf13a6) (w 0x225c44f8af50702 0x3a8432186fb0d5a 0x8f411d8341140e 0x39bc31482a707f6)) (q (w 0x11ec23c82d910be 0x326c16d8a0308e6 0xfee2f18a0a8477 0x29525d1cba305fd) (w 0xa24316862f098e 0x386433c86bf0d7a 0xe0461286e10dce 0x225c44f8af51486))) (q (q (w 0x11cc351880d0d5a 0x190c30e847b08f2 0xb6442f82a70df6 0x282c239847b08f2) (w 0x283c64d82db1406 0x370c52044c79d46 0x18b4317831d1342 0x309470c84a103ea)) (q (w 0x2bd41c08d4d192e 0x225c44f87d51506 0x203435688a31132 0x131c35286a31312) (w 0x11e4737861d054e 0x190c11d847308f6 0xb6c50186fb1416 0x8ee7518a0f1936)))) (q (q (q (w 0x282c11d869d140d 0x131e28f8a548477 0x326e3fa80250609 0x8ac750c1f50639) (w 0x3abe37d8d4e9d47 0x86c16c80b301dd 0x3be737847904b2 0x3bc024804b02e1)) (q (w 0x379c2ab89370362 0x225c2f48a2f0a0e 0x1bec75786af084a 0x8ec4fd86f1141e) (w 0x39cc50186291cde 0x225a077ca99140e 0x70c35785b31a16 0x84c21282e509da))) (q (q (w 0x1bec07785e70bca 0x96412a8e731406 0x18a473786f1141e 0x2a64503823b13f6) (w 0x17942128d6481df 0x283c54c8a070dfa 0x27ec3148e6f0de2 0x10942f44d0b8476)) (q (w 0x342c72f4eb183ea 0x11cc23c847b01de 0x19416c88d281df 0x342e661844912de) (w 0x202c68584250bc9 0x280c3558c5f1142 0x254c72f8b5d0dfa 0x11ec23c847304b6))))) (q (q (q (q (w 0x8ec4fd86f1141e 0x281c4e986291cde 0x17944fd4b5d9532 0x16ca62fc6290476) (w 0x234c0e18d099a12 0x12fc3448a03099e 0x2284517880b1a16 0x18a431386b1112e)) (q (w 0x2d7454c8a0713a6 0x215c0778c5f084a 0x3be239847908f6 0x10342e684111019) (w 0x1a4116844703a2 0x133c46982d912de 0x342c25f86891406 0x228c45087ab1016))) (q (q (w 0x11cc15389d30d62 0x18a4313847b08f2 0x2d762128a99140e 0x1a2462fceaf1405) (w 0x189c2128b5d089a 0x18a473786f1141e 0x3bc2f28a99140e 0x215c314823b13f6)) (q (w 0x3be239847908f6 0x12c02481b102e1 0x2c1c10d89370aae 0x9640fa82350e82) (w 0x250a024c9a11cde 0x1242f64741873e 0x1ac445187d5112e 0x8ec4fd86f1141e)))) (q (q (q (w 0x38da024c6291cde 0x15846014b5d8e9a 0x397c757c6fd1c6f 0x20342088b649d67) (w 0x2d9616d85ef12de 0x234c16c8e750c35 0x274c6858a03099e 0x3bc35888a11016)) (q (w 0x11ec42b8a99140e 0x274c5b2847308f2 0x27ec35888a11016 0x2a6450380ef0476) (w 0x11cc23c847b10ae 0x2d942fc8c5e96cb 0x283c54c8a07084a 0x39bc11d89fb0de2))) (q (q (w 0x281a5b2c0ef0c52 0x3bc5b28a990092 0x39bc3788a0f1d66 0x11ec54c8a070c52) (w 0x3a02024c47308f2 0x10942824b65967a 0x3ace37e8c0298bf 0x3ad62b08a99140e)) (q (w 0x18a473786f1141e 0x17cc5b2880c9d6f 0x17ce115806913a6 0x25bc35888a30f56) (w 0x11cc15381f5046a 0x8ec4fd847b08f2 0x342275cca99140e 0x28bc2128451089e))))))) (q (q (q (q (q (q (w 0x3ea227c6b1112e 0x70c22789d300d2 0x278c12c825505ca 0x1dec75c85ed1d6e) (w 0x8ec4fd86b11146 0x25bc54c8a070c52 0x8b47538ea285cb 0x17bc2fc880d11d6)) (q (w 0xa9c4b782e505be 0x215c11d89fb1cde 0x3bc239847908f6 0x133c68540498092) (w 0x180442f8a0313a6 0x202c02482d905b6 0x2a6450386b11142 0x3bc75c85ed084a))) (q (q (w 0x11cc23c847b10ae 0x31dc11d89fb0c52 0x12654c8a070d62 0x17b4077c4251a9d) (w 0x281c02486f90c52 0xb9611d89fb1532 0x7d411a85f312dd 0x228c3d582a705ca)) (q (w 0x1be411d89fb0d66 0x215c54c8a070092 0xb96239847908f6 0x18a4077c0ef0bc9) (w 0x27ec17280490df2 0x12654c8a070476 0xb966bf87271cbd 0x39ea227c6b11d25)))) (q (q (q (w 0x17bc4e9880d00ce 0x11ec23c84730bf2 0x8ac758844888a3 0x39cc25f89d300ce) (w 0x39fc4c484510d12 0xb7c16d885f12de 0x1bec37e8a0313c6 0x1bc45078a99140e)) (q (w 0x11cc31482a70df2 0x39bc313847b08f2 0x228c3d5823b13f6 0x17ce22788a11016) (w 0x1241728a0701de 0x11e423d823b13f6 0x25ba077c62908e6 0xb9673b8a070b06))) (q (q (w 0x74c0eb83a50e81 0x89c59e830d1c36 0xd0c17289a08b07 0xb962f98049065a) (w 0x1eac3ea861d0b05 0x2aa22c1c2ed1146 0x228c2c187cb0442 0x1d064b782a7089e)) (q (w 0x72c28386dd101d 0x1874187839f0f62 0x7dc11681d903a6 0xbb415387ab0b06) (w 0x228c3ea8897145e 0x1d0411d844f1132 0xfec507458392de 0xfee73786290b06))))) (q (q (q (q (w 0x15bc2c1c6f7141d 0x109449b85050aae 0x268418d85ed01ca 0x39bc31482e507f6) (w 0x28bc024823b13f6 0x442172c44f112e 0x3a3c18f43fb81aa 0x7d4743896e8a0b)) (q (w 0xa9c22788a30f56 0x159c28342e585ca 0x15c0e387990f5e 0x2f6455485c30896) (w 0x1f2c30e864b0c92 0x28bc451862d099e 0x87c450880b112e 0x282c2f18a0f0cf2))) (q (q (w 0x18044e984cf0cf6 0xe0415382d910be 0x280c2f9844f113e 0xb942fa880d05b6) (w 0x11e4239847b01de 0x18a4737823b13f6 0x17b40738438889f 0x8d422789a10636)) (q (w 0x3bc1728601047a 0x27ec73784790c52 0x12674080490476 0xb8a025c04b17d5) (w 0x96412a85f90c02 0x13c434440ef8092 0x18a439389e30e5e 0x1ca4505423b8c4e)))) (q (q (q (w 0x18a4172c4f10d12 0x95417082e30c4e 0x3592227c04904b2 0x278c50784250e16) (w 0xb8c11d8a07089e 0x1244db825505c2 0x61c49b423b84b2 0x11e421c444f87d2)) (q (w 0x1bdc1e589368be7 0x1d0631485570ac6 0x1a24406c7111415 0x8ec2f9885789de) (w 0xb8c31386291ad2 0x12412c825505c2 0x8ec31485e48477 0x17ce21285088477))) (q (q (w 0x17cc2f681f516c9 0x228c44b87ab145e 0x25bc15386290d62 0x17dc50385ef13de) (w 0x12412a82e30476 0x15ec4f1423b84b2 0x1584507485f879e 0x17fc3598a0697b3)) (q (w 0x283c6f086f697d7 0x281c38582a70ac2 0x1244db86290e4e 0x228c3ea831298ef) (w 0x7d44d086af1a13 0x1bdc2f383890796 0x61c49b8bd90c52 0x1c9c503870b18ee)))))) (q (q (q (q (q (w 0x2f6602489b70c52 0x283c5e7842516f9 0x1c2c20884cb0ac2 0x274c50389ef1406) (w 0x17fc2fa85fb046a 0x254c12a8bd901de 0x8ec02489b704b6 0x10445be4bd993c6)) (q (w 0x254c12a8bcf084a 0x26dc385823504b6 0x281c2fa89ef0092 0x17ec50184cb0bfe) (w 0x278c07789d30476 0x18bc3db858496fb 0x396433d86490c96 0x21541c08a730b2e))) (q (q (w 0x225c450889f1486 0x132c5be8a0f0d56 0x281c4f78a030e16 0x17fc2fa85fb13a6) (w 0x26dc153861d01de 0x2f644f1823b0092 0x2c3e3148b0e96fb 0x2f642f4842517fd)) (q (w 0x2df43938a070e16 0x1244db89e30c52 0x290c5bf830c98ef 0x1abc45188970faa) (w 0xe5463b81f51a17 0x26843858bd9141e 0x1c9c503823b161e 0x26dc4f1862916fa)))) (q (q (q (w 0x3a0c48b4bd98092 0x64c0cc89890612 0xf8c1f48b3506b2 0x1abc45187ef0faa) (w 0x179c1c481f50462 0x26845ec86f70472 0x1c9c503870b161e 0xa9c31489e316fa)) (q (w 0x8e611d8049136e 0x8e43148df91415 0x283c1ca83128473 0x1244db81f50472) (w 0x18a42f388a30faa 0xe241ca85828473 0x8e435745838c52 0x17b42128d6e8473))) (q (q (w 0x8e45f582350c52 0x1bfc16b42398476 0x1244db82390df2 0x39f421c42399d26) (w 0x2c3c2f680ef047a 0x18a411c89a10426 0x2ffa11cc23b08f2 0x17ec5038a030e12)) (q (w 0x8ec02489b70bfe 0x179c11c84250aae 0x2e0a5bec629009e 0x2fac44b82390aae) (w 0x26dc2fd8a030e12 0x8ec2ff8a070092 0x11e45be843897b3 0x2fae3148e6c96fb))))) (q (q (q (q (w 0x17a45e78bd9141d 0x96c4a9862904aa 0x254e11d8beb1342 0x2f3e1ca86ff1a15) (w 0x18a44a982350bc9 0x2f3c74949538476 0x2f3e58789a10aae 0x281c212855717fd)) (q (w 0x8e40fa8bcf062e 0x8ec4a98b7d01de 0x1bc25ecc049136e 0x2f6437c870b10be) (w 0x2f3c5078317140e 0x96c12c862903ea 0x2c3c11c8049136e 0x8ec4a98b7d01de))) (q (q (w 0x254c5be80ef0bce 0x39452940ef8c52 0x206a11cc08b0a1e 0x190c51e869516da) (w 0xa9c46982dd1406 0x3bc4fd8049136e 0x8ee5218af5145e 0x217e19880e50635)) (q (w 0xa9c6a084291035 0x3bc4fd8a43145e 0x254e3898a0a9037 0x141c40785251025) (w 0x77430e824f0b6e 0xa9c1f182fd0716 0x3bc4fd82ed19ea 0x10ea292c049136e)))) (q (q (q (w 0x19ec5014b0f809a 0x1a1e15384bf0d0e 0x1a2446984bf1661 0x26dc313862905ba) (w 0xe4452a4b318092 0x2f3e1ec80f896fb 0x234c16e881b1405 0x23d45e783eb032a)) (q (w 0xe6c4d0893710be 0x1dec3f782a7072a 0x227c1c088971146 0xe2402489b70d5e) (w 0x283c4a986f0979f 0x2f663148389179e 0x283c17380b90475 0x153c36987130e52))) (q (q (w 0xd641b089171416 0x96412a8bd907c6 0x1fbc44b82a70c4e 0x1abc44f83811146) (w 0x37aa5ecc049136e 0x29044d04bff8c52 0x283c5ff83cb18ef 0x61c0cd89370476)) (q (w 0x1f543f782a707d2 0x227c1c088971146 0x278c02489b70d5e 0x37a437b423b97b2) (w 0x8ec1c48bcf141e 0x171a357ce810c52 0x37e25e7c26704d2 0x225c51785030aae)))))))) (q (q (q (q (q (q (q (w 0x274c21486b10c52 0x282c4f18a031ce6 0x1bfc3858709141e 0x1244db86af0df2) (w 0x1abe74980ef13f6 0x3ab2547ca8f07c5 0x11825ecc1fd03b2 0xbc45944bff810e)) (q (w 0x1d344004d0b85de 0x18a417289e29003 0x95417182e10c4e 0xb9602486af04b2) (w 0x2a6450386ff1a75 0x14626a0c049136e 0x13bc22e8459010e 0x96412a82e305c2))) (q (q (w 0xb9454c86af0b12 0x28bc5328d410092 0x281c37f86b3112e 0xb9402489b71532) (w 0x35962088ab49a83 0x368a6f0c1d70459 0x274c3598897145e 0x281c37f82e51a82)) (q (w 0x27ec02489b71532 0xf2c22742e581de 0x1244db82a70712 0x11e40728580889f) (w 0x20343784d4188f6 0x1acc45187ef089e 0x95417186290e16 0x1abc02489b704b2)))) (q (q (q (w 0x1a226d1c2e5141e 0x189c31484f10e3a 0xc3434c8dde9bd3 0x268407789fb0712) (w 0x377e2ab8a20861b 0x28bc57a830d0dee 0x228c44b81fd0faa 0x18a46d186b31342)) (q (w 0x1c2c07789fb12de 0xb945078de913c6 0x95435782e105c6 0x368e02489b704b2) (w 0x14223adc75b00d9 0x99c6644e5f8862 0x1d143ad87b10332 0xc4c1c583911cbe))) (q (q (w 0x2e4153861d1c36 0x1244db80ef13f6 0x215c4e94e6d803e 0x283c31386291b46) (w 0x1abc17082e305ca 0x3a4c12c82550092 0x1abe1e5858085cb 0x113c4d081fd0619)) (q (w 0x1f543f780ef13f6 0x1acc44b8af51146 0xc3602489b70e16 0x215e3148ddf0de9) (w 0x215a6d1c19907d1 0x1acc44b8a2f061a 0x26dc54c8a070e16 0xc3607789fb0092))))) (q (q (q (q (w 0x7f47528e6d044d 0x28bc378844f1342 0x225c3f787d50f56 0x281c38586ad1146) (w 0xb8c334830d17e2 0x18a412a821f05c2 0x1244db82a704b2 0xc3617280ef13f6)) (q (w 0x69c11d80d71311 0x8f431486ef02ce 0xf3c12a861305ce 0x23d412c825b089e) (w 0xfa40c989170332 0xb9435688a30fde 0xa9c1c4830d12de 0x1bc402489b70e16))) (q (q (w 0x215c4fd41678c52 0x1acc44b8a2f01de 0xf3e02489b70e16 0x234c16e8e750c2d) (w 0xf3c1c483e90336 0x274c35988a30fde 0xa9c354870b02ce 0x25bc0778049136e)) (q (w 0x59e74982e5061a 0x281a186c70f1415 0x26dc153830d15da 0xf3e02481670df2) (w 0x3a346908b1b08f9 0x34406f81a6889f 0x5a43768aa08e1f 0x38c06081110282)))) (q (q (q (w 0x1b2c39e4169814a 0x57435c8149028e 0x2bf404880d5034e 0x2874387816908fa) (w 0x23d449b8917089e 0x5cc0cc81870326 0x16244db847908e6 0x51c0ae81a68d97)) (q (w 0xd6457e809101aa 0x281c0b48cc908fa 0x113c38786b9143a 0x26dc153847908e6) (w 0x8fc11e86cb0b12 0x1a1417381b305c6 0x96402482e502ce 0x350437b414784aa))) (q (q (w 0x24dc1c989a10636 0x16244db8629028e 0x8f436583cf0712 0x96417382e3047e) (w 0xb940b3868504aa 0xc3450341478092 0x1674428889b0d66 0x3e20d3c6f90996)) (q (w 0x113e35988a30ef6 0xb8c37c8615140e 0x12412c82550d0a 0x69c2ab86f68ddb) (w 0x51c47a86ed13a6 0xf3c1c48a030c52 0xb8c11f823d0d96 0x1a1412a825905ce)))))) (q (q (q (q (q (w 0x51e02482e502ce 0x185c4ca86a71311 0x3bc4db82a7140e 0x8fc11e86cb0df2) (w 0x95412c82e705c6 0x12417281670d0a 0x59c1868147122e 0x26543528988834f)) (q (w 0x69c30a8a070e7a 0x8f43658147122e 0x1a1417382e3047e 0x9542c481670df2) (w 0x1244db82a704b2 0x1e543d8414785ca 0x51c4a989e282cf 0x69e1e58bde828f))) (q (q (w 0x8fe31483890de1 0x1bbc186c5570a0d 0x1ac444b8a2f0c52 0x381a365c147079f) (w 0x21bc2e28b730cd6 0x20c441a88631012 0x16dc21484110a06 0x18444f789d31406)) (q (w 0x3bc4fd860b0c2a 0x140c4178d648ddb 0x27bc21486a11312 0xb8c334860317e2) (w 0x1bbc2ab86ed12de 0x9540a386cb140e 0x27ec02482590c52 0xd220a3c2e501de)))) (q (q (q (w 0xd647454603847a 0x180c18e838907c6 0x1ab445187ef054e 0x2a6450386ff1cfe) (w 0x51c5078049136e 0x1eb2301c2e50d0a 0x21d420a8af71b7a 0x153c7278ab513c6)) (q (w 0x1a8c369896f13de 0xc845058917047a 0x3941ac836106be 0x9641c483d307c6) (w 0xa9c313861d04b6 0x226443188a30fde 0x1ab444b8a43145e 0x3bc4fd8e7f1312))) (q (q (w 0x26dc54c8a070dfe 0x19a40a38a0f0092 0x8f630182e50d0a 0x2a6450386ff1831) (w 0x51c5078049136e 0x96c11e832284b7 0x2e440d423d8c06 0xe0411e8a0305ce)) (q (w 0x9543568897113e 0x2a6450386ff04b2 0x51c5078049136e 0x1bfc11d8e80847b) (w 0x26841ca8a99140e 0x26dc0a38a0f047a 0xe54684423b8092 0x25bc356825b83fa))))) (q (q (q (q (w 0x27ec11e89a10476 0x2a6450386ff01de 0x51c5078049136e 0x13e027843a828f) (w 0x8ce02182330439 0x87211dc71d079d 0x10944e082e100e6 0x11cc12a85bb1866)) (q (w 0x8cc0fa89fb0092 0x13ac12c80ef028e 0x18140278460847b 0x11e4275823d13de) (w 0x3bc12c81470466 0x8d411785cc809f 0x274c61a8e76845f 0x7d407789fb009e))) (q (q (w 0x1aac44b8af5028e 0x13e02489b70dfe 0x155c39b8be709f1 0x8bc5e186a3081a) (w 0x19e44f78695097e 0xb8c3218c250bae 0x290c1c0804f1406 0x225c44f8a8315ea)) (q (w 0x96412a86ab1132 0x51c0fa82a70c4e 0x1b5407789fb0d52 0x13e02489b70dfe) (w 0x274a117cd3b045d 0xf4e28782e58852 0xf4c47a8195196d 0xb74469804f1866)))) (q (q (q (w 0x39dc61286431406 0x225c57a814703ea 0x1244db86ff0d56 0x25ba301c0ef13f6) (w 0x1eac15381f516ca 0x26dc37f86ab1146 0x1a160a386030092 0x27bc3028d3b0b99)) (q (w 0x189c03489d30d0a 0x964115825505c6 0x7d44b7822703a2 0x228c3d582a7028e) (w 0x26dc30186ff0d56 0x30cc73b46038092 0x2bd430188f507a6 0x1bfc02786ab112e))) (q (q (w 0x51c0fa8049136e 0x1182027c0ef13f6 0xb9c17184ed046a 0x8cc0248255047a) (w 0x27ec619842504b2 0x8f60a381f501de 0x2bd461983d305ca 0x7d473b86b1112e)) (q (w 0x180e07789fb028e 0x1be43848e731405 0x180e3018d948d0b 0x8be0a38627045d) (w 0x8bc1708de905c5 0x283c024825904aa 0x1814171422f809e 0x12412c8255046a))))))) (q (q (q (q (q (q (w 0x1a1411742e1828e 0x180c02489b705c2 0x283c37c83ce845f 0x8ec17142e1809e) (w 0x51c12c8255046a 0x8ee024804f141e 0x3aaa171c71d1ce5 0x8ec17182e709da)) (q (w 0x2bd4619842505c2 0x8bc4f786b1112e 0x8cc0fa82550c06 0x3bc4fd8259028e) (w 0x1244f1804f141e 0x8f41728c32809f 0x7d4358889715ea 0x278c07789fb028e))) (q (q (w 0x2bca027ce77009e 0x1244db804f0e16 0x280c7388b30845f 0x2154153867b0d0e) (w 0x1aac44f83811142 0x1244db804f0e16 0x191c52a423b897e 0xb8630e8c9f047b)) (q (w 0xb8429a85590b2d 0x105422e84bf0476 0x2f3c1ad822f081a 0x16dc12c823306b2) (w 0x228442a889910c6 0x30cc2128c250946 0x1c2c355889715ea 0x27bc02489b7009e)))) (q (q (q (w 0x51c0fa80ef13f6 0x350418f422f9cea 0x283c29286f71342 0x23d416e8a030c86) (w 0x66c0cc838911a6 0x18a4117889507c6 0x1fbc44c8589054e 0x28bc45187cb0faa)) (q (w 0x1aac44b8af5184a 0x1244db804f0e16 0x27bc07789fb03ea 0x3be0a382311cea) (w 0x2a0c0778bd313a5 0x13c38586ab1132 0x39d44f78049136e 0xa9c59e896f046a))) (q (q (w 0x228c3d5814703ea 0x1c2c73a89ef0d56 0x3a0402489b7009e 0x1d6461240499d26) (w 0x1d4c283404f967a 0x15842cb40ef8ac2 0x18b452a41478996 0x2c845e1422f8c5e)) (q (w 0xbf211ac4290463 0x202c647423b83b2 0x27bc4e986b11142 0x17bc2fc825992de) (w 0x1a2c54c8a07138a 0x18a438f868f097e 0x194a16ec0490c4e 0xb8654c8a0706b2))))) (q (q (q (q (w 0x101c36981b90aa5 0x124313847b08e6 0x1b4c2998b5885c7 0x2a0c5e942e185c2) (w 0x274c73c86b085cb 0x2e721e7ca99140e 0x10a422445258c52 0x12fc46980650aa7)) (q (w 0xf3c4f7460393a6 0x18a434586130c0e 0xf3e38f80490c4e 0x194e031819701f9) (w 0x3a5a342c4ef11a6 0x1a144e988570712 0x225c3ea877b145e 0x12434786b11146))) (q (q (w 0x2a6450386270c52 0x14944d083cf12de 0xf3e16e89fb0e3e 0x13ac2788cc50c05) (w 0xb744fd83cf13c6 0x189c314871f0d1e 0xb7654c8a070092 0x9621e7c3891481)) (q (w 0x23d42f785f90bf6 0x12fc3458a99140e 0x189c50186290d1e 0x1a144b742598092) (w 0x189c17045ef8c26 0x39fc4c482ed1416 0x2264541860713de 0x228c3bd85ef13a6)))) (q (q (q (w 0xb7450786fd0d56 0x1a2c4f18a99140e 0x12431386290d1e 0xe7c638874285c3) (w 0xb1401287bb0f7a 0x112c2168261050e 0x1a4661822b0452 0x2e4170896f03fa)) (q (w 0x11cc2f789d309ea 0x1a3c25f861d08f2 0x1eac3bd87d513f6 0x202c44b8af51146) (w 0x1a2c37e86ab1142 0x283c31386290092 0x278c50189b705ba 0x234a05cca99140e))) (q (q (w 0x1a3c25f84ef1bca 0x1bf402486270c52 0x378a143ca99140e 0xb8c1bf8917031a) (w 0x1bf435588a110aa 0x282c54c8a0713c6 0x13d44d084bf0656 0x1aac4508855050e)) (q (w 0x278c54c8a070dfa 0x1a3c23c82dd141e 0x11cc02486270c52 0x25bc2148cc2858b) (w 0x2e414389d3058a 0x1aac450880b10aa 0xb7450789e30dfa 0x12fc4db8a99140e)))))) (q (q (q (q (q (w 0x189c50186290d1e 0x154a05cc9fb0092 0xbfa162c8a11016 0xb1435842dd86b2) (w 0x13c44e988d300ca 0x9644fd80b909d6 0x189c314868f097e 0x281c47a8a030092)) (q (w 0x29423e40b99532 0x3a6405c4259818e 0x21d205cca03136e 0xacc11642c58eda) (w 0x9643a642b383aa 0x14c03080590186 0x10642e442598092 0x10c461941db83b6))) (q (q (w 0x15ac23642e183fe 0x278c27888d285c7 0x962216c199032a 0x245c41081a11926) (w 0x18c469853709aa 0x167471f893701fa 0x18742b08bc1181a 0x16dc65a88a30ef6)) (q (w 0x225c57a860513de 0x27ec35988a110aa 0x18a4024868d0bf2 0x281c50189d30c4e) (w 0x283c4b781991532 0x278c37c80b90e22 0x23d45018a0b0e52 0x13bc6f888d288e7)))) (q (q (q (w 0x1acc451877b08e6 0x2e40cc86f912de 0x280c505872913c6 0x274c47a8a99140e) (w 0x228c3bd80fc88e7 0x11cc03480fd8d66 0x1be439489e30332 0x281c47a80b91406)) (q (w 0x11ce4b78a0b1532 0x2a6450386ff01f9 0xd643f783e081fb 0x8fc3588e891146) (w 0x23ac15e80fd141e 0x281c27584f111a6 0x10b44b78a0b1532 0x18a4239868f0172))) (q (q (w 0x23d450180490c4e 0xb5c14389d281fb 0x155c35189ef191e 0x228440588550b3a) (w 0x3f44f1870b0d66 0x11cc34784bf085a 0x124313862912de 0x281c47a80b91406)) (q (w 0x354a07eca0b1532 0x281c35988a30ef6 0x1a8c4f7423f9532 0x283c37c8e36850f) (w 0x282c39489e30e22 0x10b654c8a071406 0x13c446980651919 0x1c2c11f4065897e))))) (q (q (q (q (w 0x2284405806513c6 0x181c4e989ef0d62 0x10b4345868f0c26 0x18a450180b901fa) (w 0x2a6450380490c4e 0xe3c3a7406591ea 0x134c40e876f0173 0x3094317849903f2)) (q (w 0x121435189ef192e 0x18743218e190cf2 0xe0444b8a4315ea 0x281c37d86b3113e) (w 0x1944b782bf1532 0x19ea07ec8f5032a 0x223a11fc62d042a 0x7642df80050392))) (q (q (w 0x225c115822d0416 0x7263cd88a30f56 0x82c27f85c3044d 0x228c3d581c900b2) (w 0x2a443cd88991506 0x19243d88a550d7a 0x19e4317862d0c96 0x227c1c0861d0cf6)) (q (w 0x225c5218a73057e 0x19437d88f50d66 0x1eda0e4ca99140e 0xacc11586e10516) (w 0x20843d782590d7a 0x1eac30e84d3103a 0x324c0bf89371146 0x5cc0c589170092)))) (w 0x234c4f189d309da 0x2a645038a73032a 0x159c8971486 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,6789194545579406041221),(21,8560118009301034123397),(22,7969880750134456926341),(25,762603102947862041928107343876),(26,70126110225834137407889544),(35,62266801009150399167463567),(36,1925297),(37,7969822193993922060423),(39,33249260523574189116170278),(50,15771828336),(57,564565947583156974830799167623),(60,69823878703367138647023751),(62,4746623650774252489188737853563013),(68,70125113957525223174709287),(79,5801031618344750597251546052960260),(80,47522051017484428797194651566868766737),(81,262470492037476321796196261893),(87,77077212287142677800280218),(88,6789194545579405975685),(92,14093889002892771729467),(100,238047623069715),(109,6936804533563372576901),(118,55314591999054208163840151),(119,69825498456119),(122,1261043631738003464),(126,42041602148948619690102572425398460449),(143,139654889455711),(144,262466865186095392525568417819),(149,999920078253432979),(154,544759509646406076895413289100),(159,3394507187324715245580),(163,106390195064589518612693065),(171,2398324456702026702877),(178,122607224676495),(179,1319612968828518444),(180,349852646556287192490701929761965796819079),(187,3481957),(189,576514084925857821),(211,1153061707440382111),(226,3456788386828941752405645341575308781704757252),(227,10847144907794660253702),(228,4766742629017243668701931211595817),(229,218259904036963),(237,1603336999258103813),(240,10773348923201055662084),(245,8449478083853298245780),(246,1026919682631073957),(247,4624934140076169162931527503552660),(248,1026919682362613892),(249,1026919682631049348),(259,10846928735012546469894),(260,13503584177088541343790),(261,10847144912193109417990),(266,27985059917),(269,819750800968704134),(270,1035923583082487942),(279,279807396018245097444260397102),(280,38690312250164139675861062),(281,1035925232752582793),(282,38690312250164139675861065),(284,68009493773203470409785497),(285,11363649245956354228265),(286,2292187139941694766760776815820844),(287,126044094074986223182127152),(289,9445800424966601416864),(295,1806001728584532012),(296,864795044384989340),(299,1783483733065326668),(300,67961548165792101386977253042033991689),(301,13909417045358889328681),(316,318541185977412686956187226029941211709588),(317,65289410719601851297374341),(323,16980467812),(328,124825649438156246720233486),(330,1053947328648847525),(334,67102172214685994126139542),(335,131404995559591),(340,14905446628855839596585),(345,18933179475527216218938282010675901956650691365894655039512601),(354,1643872141999194156),(358,8892384591956164354210),(363,140753260757118),(366,169337474687026),(368,1612345298225799175),(369,15053115179580162523212),(370,27985223753),(372,1080969475564830864),(373,139653010940062),(379,13503521126143398363182),(390,2801887),(395,1121523314164293758),(425,316951037621289723150257864752),(426,4697882649),(440,8633927506343123763357),(441,9335106447525364908189),(448,3481969),(450,38688024574643933399998493),(451,1135011022027219100),(464,115457138711704185023717407),(469,311992928795602618697247981598),(472,8633945526239057166495),(473,9408893426020367302818),(477,65289115531152180200521864),(487,170437120548917),(489,8670983143866927734855),(509,55616491367525793297137797),(516,633896030576569881606447734944),(517,896305396087570564),(529,125358017388676),(540,113263121064070),(541,126457663250566),(545,911162558709727147213654982665),(551,70376864612377),(552,6004190000812819124239354625859601),(566,1837526928123871308),(570,932334193106534532),(574,129202415255684),(576,72846414721437680799121545),(582,70126110225834137407783044),(585,594282856124500891624589729940),(594,1860056472676327497),(596,77380439978843246813446296),(598,9445746396616225054880),(600,67103094659984316997820566),(604,125359158239381),(606,71939277553794800009076881),(608,1477234009393668164),(609,572010484359241760),(611,262472003748162185987759652908),(612,12987084350772744921120),(621,33551602492314600885026844),(633,39881383643391652943156546327947608200),(637,3579091739247529984032),(640,8006751703237483102272),(642,8670825499740041584772),(651,1544795152240623686),(658,1153061708111552695),(662,9445746396066468855963),(671,197366498385958),(685,12987084358469326430240),(686,12987084341976248877087),(705,1058467962585342007),(706,1837526928593756238),(719,4722911471757045661728),(732,222108194734179),(741,1603336998922854436),(752,14093889002893577035807),(753,1148557009173881022),(757,1044962120566096006),(761,2801863),(792,1639371844329504812),(793,1639370194458083372),(796,77380587593335931865243849),(799,1080994217999302828),(807,38387490413869084560539692),(808,869295344739147911),(809,1261061224729354257),(813,9445881516149314142367),(817,1144046262788341934),(818,1080995317645164718),(819,1144046262788145326),(827,128453091209504457738551344),(831,633898146713357608616604434592),(845,237502699683890),(855,77077286146200209263681719),(864,7261835529744121302002566739337252),(865,1819523526945357882),(884,115457101795693092269703230),(903,55616823417928518548480145),(909,1148554809076883646),(913,141303955308656),(914,32644723813277031559643172),(915,1121527164670107745),(927,213856219611140),(928,1148547109877456991),(929,216055242866692),(930,218254266122244),(931,89767428043307229095829545),(932,227052506791955),(933,222652312633348),(934,224851335888900),(936,3416156),(938,3514653),(939,11843386218203490943024),(940,2941225),(941,21761550277852453192908804),(943,3252489),(944,2416905),(945,3350793),(946,833231906056503320),(947,3547409),(948,229251530047507),(949,235848599814163),(950,1751958533056086060),(951,1769972931565568044),(954,4722659250934311551001),(956,3514649),(957,3547417),(958,3186971),(959,3219739),(961,3350811),(962,9371923354684687646792),(963,833250047998459944),(966,3547423),(969,3219749),(971,3350821),(973,3252519),(975,3350823),(978,2548009),(979,70377267453983),(981,3547433),(982,1751958535203831884),(983,1769972933713313868),(984,1783483730447679532),(985,1806001730732277836),(986,1819512527466643500),(987,1842030525603495980),(988,1824016129241759820),(991,756685010740740136),(993,2531609),(994,19647332235247981995261984),(997,3547445),(998,576514083986341917),(1002,3547447),(1005,3350845),(1007,5030552625516973389041000359534712),(1008,3350847),(1009,224307217989731),(1012,316951037510537185169835950112),(1015,3547457),(1016,3187015),(1018,262473514794756239832910438404),(1019,3285317),(1020,3187039),(1022,3252551),(1023,3318087),(1024,179771359150084),(1026,109412614594610),(1027,316951037621258186405846327304),(1028,3481929),(1029,3514697),(1030,141304358904043),(1031,229256362475570),(1032,1783483732595425356),(1033,1801509128435875898),(1034,1837537925454839866),(1035,3318097),(1036,3318109),(1039,981897982156210240),(1042,12581255954760372453408),(1043,8006598580850152505374),(1045,3514709),(1049,3449175),(1051,3514711),(1056,138548264091780),(1058,1143994578694602878),(1061,819735405523927094),(1066,3514721),(1069,1008886589873487968),(1070,810728206269186100),(1071,7010586999661312336025),(1073,3416421),(1074,7969822190145161576581),(1076,65289410679057909577621637),(1078,3137895),(1079,3481959),(1081,38689205319400780829237256),(1086,631425893227580087885358186656),(1091,633896029395852146902847185041),(1092,3023201),(1093,9187564043226247266488),(1095,227057339220018),(1096,13135468948546837192745),(1097,7084373967159050666048),(1098,4722911454162711871520),(1102,316946806270231605255644512294),(1106,279256165937225778),(1107,13134568224770857803817),(1108,4686017966014487330847),(1109,8892371098750474723463),(1110,1134992872366907445),(1111,106390194929471082820001809),(1112,3137893),(1113,762603102947862041928107630598),(1122,1117012568181407864),(1126,9150409303414520447096),(1140,10921593997897654149137),(1157,1396151622304153631),(1173,711649014467035166),(1185,421967749281292422864199536463851429183492),(1195,77378373754336013704224921),(1197,62870599741582824055120008),(1203,188570405363762),(1214,4722911454162846187552),(1226,38690090632497087360794653),(1237,991300),(1248,72846082639502610793832584),(1249,1035937877538168884),(1251,1116972980930379896),(1252,1824016129577287711),(1253,1144014365272825887),(1254,977365239832772680),(1295,1387144422915194909),(1296,188023401332809),(1297,188023401357391),(1298,2892057),(1299,69823140833611887920095368),(1300,8191075032088595030158),(1301,13171551791510713106480),(1302,169328817659957),(1303,3383639),(1304,2810185),(1305,3383607),(1306,279253417023766553),(1307,42540468506035234244706733728592011414),(1308,1396151622304178207),(1309,131401304367238),(1310,115457101795693092269465662),(1311,6308495385),(1312,170428463505461),(1313,3383679),(1314,576530577600528439),(1315,576530575452987423),(1316,869283249036984350),(1317,1067452075250319412),(1318,1482872),(1319,141303955062848),(1320,1134995623226376222),(1321,68010047175512486482985096),(1322,32039854985043497118449708),(1323,1612349146651205702),(1324,977347096280104984),(1325,2039860),(1326,12080578612),(1327,463926293265350729),(1328,9150310206077084893214),(1329,22884892742),(1330,188029844054113),(1331,4381456082570165067537778129305630),(1332,141304358969408),(1333,77380144799411771899838665),(1334,12655042948649678766160),(1335,4722938493354742628384),(1336,2809924),(1338,141295700869184),(1339,2941271),(1340,292766964819337247),(1341,1148557009375518910),(1342,9408668240539762811030),(1343,9445854480807251869865),(1344,1148519072331456662),(1345,3416405),(1346,2892117),(1347,833250047998476328),(1348,833201119059836952),(1349,1044962120432017577),(1350,11843386209406458396704),(1351,11400664334043095466032),(1352,115457138711704185023766583),(1353,571988146213632262875227684999),(1354,9335169515514481582200),(1355,7121168378863580069916),(1356,2040043),(1357,1121528813467541688),(1358,8633945523490613698722),(1359,77380144655277889508679840),(1360,67101249760377172994998414),(1361,109409930584156),(1362,77380144799410671112683673),(1363,8006589573650897764380),(1364,169328482099236),(1365,59152937987187786304390413185527955492),(1366,1661888742552256582),(1367,16979525684),(1368,77380661164109754017243289),(1369,4464621008333893271569),(1370,13134545706772720951337),(1371,12147982364),(1372,7010591510957722353799),(1373,9371635123209427206198),(1374,6198831174628346757150),(1375,833250047327371304),(1376,6825997952930667626524),(1377,127558852092039),(1378,3416373),(1379,833250050884157480),(1380,833258850064728118),(1381,9445872508949925167261),(1382,2793781),(1383,187470289715236),(1384,37386952523812),(1385,37387086766116),(1386,1535786853340037188),(1387,55531914428452),(1388,12581255972354706243616),(1389,9408893424920318804130),(1390,316946805937996533502375698464),(1391,6641553030194527731764),(1392,725165861937872960),(1393,725165861937872926),(1394,1044936279962443912),(1395,1153060605445120093),(1396,38690090632500936121245725),(1397,1860015785242763283),(1398,4722911454162846089248),(1399,8590925916),(1400,3088452),(1401,8590925892),(1402,3383655),(1403,14093889002891899527230),(1404,9445746394416664543325),(1405,77380661308242536426627225),(1407,1040432681274646678),(1408,631422266450292380783674204296),(1409,1860047126156558406),(1410,633902378027315072781677568160),(1411,3383390),(1412,2891870),(1413,15348844131025599348809),(1414,6752265019837868179496),(1415,126457663250583),(1416,77380587377133459179020441),(1417,65289410566464070132859025),(1418,7121289990348647751840),(1419,2793769),(1420,2531625),(1421,65288783422205409042309253),(1422,1445681871416770568),(1423,3137879),(1425,113260906021007),(1426,316941969976531219095985848328),(1427,5192923328738667914020240177209492),(1428,262474420308376188456381071364),(1429,1144046255405473857),(1430,188025011970118),(1431,238047824592932),(1433,414375151082700808),(1434,1396149973036736550),(1435,62871706505693199774892168),(1436,13134536697924198768681),(1437,315286062467792934),(1438,10920927384338698674214),(1439,11437553318590417379366),(1440,22817808413),(1441,5192893616363044901254203937390749),(1442,1026930679088717888),(1443,12581255972354840559648),(1444,9445602264932790042685),(1445,38688024583653881635291168),(1446,68009493773195773224362132),(1447,51680737902630),(1448,4722659249833994616857),(1449,2695465),(1450,633896029395834120409508454545),(1451,106390158108042180115562513),(1452,186923755470921),(1453,9445602263833815408807),(1454,30830486416546749686530052),(1455,38486598393892),(1456,9445818464107210014801),(1457,67102393593621030745907350),(1459,1026930678283411508),(1460,1026930678417629238),(1461,34155733401264832295206937),(1462,1612349146651181129),(1463,633898146528692003997742284960),(1464,316946806196395083316181991456),(1465,1477236208484032582),(1466,141304358969456),(1467,999920078253449373),(1468,89464680070542517336350758),(1469,3416132),(1470,2150158270771006113740977525415980),(1471,14093889002891697963059),(1472,2695236),(1473,15237587135461690187831),(1474,66497856775238581375606917),(1475,22884327432),(1476,186923486912580),(1477,16710443045),(1478,3481897),(1479,1771072098454196133896),(1480,22884384793),(1481,51681744388121),(1482,6174277657),(1483,1585336894332870685),(1484,38486598369318),(1485,1387212592636117028),(1487,56631627423780),(1488,1396151622304055327),(1489,945879282025079356971152801845),(1490,1148548761762848927),(1491,1157562006184059030),(1492,66497856775239681491239059),(1493,4722803383715915939872),(1494,4722803376018663145503),(1495,9187383865151929393300),(1496,1148519072331456665),(1497,14130782483343609790512),(1498,75263048623324056102576276),(1499,855785096552374425),(1500,1121500773102117017),(1501,1148550411634270377),(1502,945894393560854486646461612094),(1503,1540300898461884447),(1505,115457138711704186299146334),(1506,614088687901070386829911990440),(1507,9445746394416664543327),(1508,628942455813101224312129699972),(1509,86871620378757),(1510,66497856833787026402869393),(1512,5192891141994123632034088530215056),(1513,22817841225),(1514,1144050652847792159),(1515,770140),(1516,38387195256937462955900969),(1517,869298644079460514),(1518,8633945525139679756445),(1519,1153061707440439455),(1520,1531349231054880832),(1521,60480052314150),(1522,109413756493959),(1524,1544774809060671496),(1525,1058472919314129065),(1526,5192876272810673208979631618916509),(1527,77380587521266241387438240),(1529,5192893616363044919269152202686623),(1530,1531349231054782516),(1531,1531349229711728692),(1532,5192876272810820787439669213397137),(1533,5192893616363044919269153611989152),(1534,1040432681274695839),(1535,70125667467947571359719569),(1536,991326),(1537,8590925918),(1538,77378373727311667630825632),(1539,855787295844065437),(1540,3137630),(1541,1148524020201087142),(1543,12101573059248096681992),(1544,626468390340754003970409906321),(1545,631420150497895524518841262233),(1546,12101424440460393652241),(1547,77380144655275690485457056),(1548,71031144099824206416437369),(1549,1040432681274491015),(1550,76776087528784956790669433),(1551,14093889002893576904751),(1552,770116),(1553,6778765385),(1554,1612349146651205670),(1555,100066162565253),(1556,828762947891413055),(1557,828762946816958503),(1558,101167352037439),(1559,77378373727311667563593878),(1560,77077654905422054251839638),(1562,1612345298226061350),(1563,4722938507098839326751),(1564,8855121781692070961176),(1565,1148524020201087126),(1566,572019281995833382),(1567,1135039057156775977),(1568,12101573072442572177416),(1569,6494006103054195196039),(1570,5192876282482411811793592086970527),(1571,316951037621258201802096492582),(1572,69827109462047),(1573,9445746394413442785373),(1574,9335106449725394895010),(1575,7121271975399778410646),(1576,12618545838299545108616),(1577,633902377769191254640641196191),(1578,1144052859924390009),(1579,138553767559237),(1580,1148518522441425049),(1581,13577880068937499902000),(1582,1333157302144147492),(1583,22952861790),(1584,108203546837467422882455593),(1585,15053052129185513554001),(1586,13208364209366676987945),(1587,1387164214124494853),(1588,1657395039200698416),(1589,3023129),(1590,9150454357554480742416),(1591,4021840617514677665836),(1592,170428463505427),(1593,869295895434485910),(1594,15385134056558467522610),(1595,1396245089315438645),(1596,15385134052158273372197),(1597,869299739899117598),(1598,2891868),(1599,576514084926357536),(1600,13577880068937499672624),(1601,32038784983802034472189980),(1602,3992170989362809710471791451314379272255111269),(1603,115457138711697588155244575),(1604,911162558709686618665165127717),(1605,4259921471762197779774685341935317692266692652),(1608,74959193782878819228614776),(1609,62871559003799854209179781),(1610,1148557008100139198),(1611,13208440776058035019846),(1612,58337607596435821894566047),(1613,51177428020752459749913283023105130549),(1614,14093889002891697856559),(1615,4132561614353581309996),(1616,4132561614353581310001),(1617,277330608654923736974124187664),(1618,1396185707433091110),(1619,454914145268604936),(1620,1153061707239055519),(1621,1153061708514517214),(1622,195720251220004),(1623,170427993694255),(1624,1612345298225864751),(1625,544994935452770340),(1627,8120434713),(1628,1720445434923409502),(1629,1482859),(1630,141295700803648),(1631,13134536697925876686916),(1632,614085966120610051017088876692),(1635,106115557138606),(1636,4464548950739721256992),(1637,24093130873),(1638,1148557008100139167),(1639,1472735358306861132),(1640,1085495069048758447),(1641,316932297389238548562901729288),(1642,77380661348778229930229922),(1643,519972726879255022191171031727895904370732),(1644,1117012568180719693),(1645,13208332683068297371689),(1646,9150670547930928717944),(1647,15348127970173423058976),(1648,38690311993429820636045360),(1649,8560329690579020873862),(1650,8560262142083443769477),(1651,70126110225837986101665990),(1652,76472122102460217629507724),(1653,1135039056150536257),(1654,1135039060378656865),(1655,1080995317645164735),(1656,1720445434923434075),(1657,74961444515344891086233720),(1658,11437445232199360462895),(1659,869295895434617001),(1660,140204444623079),(1661,98966516703367),(1662,9187564043775398912184),(1663,77379554463060768935116959),(1664,557139212270719285252192338054),(1665,126458804101254),(1666,65289410679069454651039877),(1667,12148080680),(1669,262474420123940274566078980100),(1670,5192923328738372621993826374189200),(1671,626470506292979722898237571232),(1672,9445746397715736297565),(1673,1477237309404946440),(1674,227052842532902),(1675,7969822202789545279623),(1676,27985190941),(1677,6510329885),(1678,111225898279994891748900881),(1679,65288783381672462371586183),(1681,115457138711699237825658942),(1682,995365892903387168),(1683,8560194582591139020881),(1684,30225949719762040749342724),(1685,68623991745296475396497139308222201900),(1686,4503205020737253030085446568378502),(1687,53199193144132843315724369),(1688,576514083986612253),(1689,12987084341975510949919),(1690,1121496924274548889),(1691,55616491367525793297211525),(1692,9408879915221015519407),(1694,1121527164602982497),(1695,495452590437023814),(1696,8670978643567848923287),(1697,77380144848956865694474416),(1698,59380406698052),(1699,111225898279995990119817233),(1700,1603340847884836900),(1701,77380144799411771631280288),(1702,22817792091),(1703,8590925894),(1704,115457138711703636341669943),(1705,153938137980953),(1706,1121523316177100897),(1707,37387422310450),(1708,1153061707440464031),(1709,991302),(1710,77077913344508114605703313),(1711,76473450434700800018350225),(1712,1071984270166843593),(1713,1148545463832142025),(1714,13134545706773056495657),(1715,8302034753247350358097),(1716,129208187412615),(1717,9445872506202152771741),(1718,65289115463598185789964436),(1719,3088454),(1720,292764215905869849),(1721,544758906216522944908151144581),(1722,3726683693039764258852),(1723,77379554359468630784540825),(1724,549493034635927602),(1725,75263602133731558665928852),(1726,96718788228421267012976657),(1727,1121523865665151129),(1728,1932084377014534152),(1729,77380661308242536426627217),(1730,96718788372538105765691423),(1731,77379554490089514531528857),(1732,2695238),(1733,1121523315305422983),(1734,77379554490089514531545245),(1735,4746561748935957752424567479197849),(1736,103372603323447410662047814),(1737,76472860125378542650794137),(1739,68010194893607205894095007),(1740,22952271969),(1741,991324),(1742,1148541614803345562),(1743,1396185707835744309),(1744,111225898279995990119817257),(1745,96718788372538105765691417),(1746,65289410570967669760229511),(1747,1040432130579177622),(1748,72846340934460285912645768),(1749,70126220762173494038659208),(1750,65289410679070554162667655),(1751,9445746397716004733009),(1752,626470506292979722347072454809),(1753,65289410679062857581273238),(1754,68009493773195773224362134),(1755,14647174191377277050886),(1756,1148518521434792086),(1757,77380661366799225509478562),(1758,1540300898462081103),(1759,1139543210634780829),(1760,1837528577726980174),(1761,314468809833471633321831620652),(1762,9445854480807251861673),(1763,9335137998564367016093),(1764,8634089656273023344775),(1765,2531420),(1766,153933708501017),(1767,614085966120569514771950502033),(1768,1040457421293019305),(1769,131957436235919),(1770,207261633232903),(1771,2547806),(1772,51681207705653),(1773,1032480077838476149360834330674),(1774,57128534157826009028919432),(1776,10920711208807335788549),(1779,22952271903),(1781,140203706007673),(1782,72846082459332233862955144),(1783,101167351906367),(1784,1261030437799796753),(1785,77380587593332632860598448),(1786,1261023840260202504),(1787,6752269527285920596103),(1788,1148557009174143198),(1789,1477255999693332548),(1790,58337681405931214381326496),(1791,187470759501860),(1792,77379554481080115246923921),(1793,633900262407274883261901570200),(1794,34896786080281556538212538895909248156936129527812),(1795,1612349146651205705),(1796,22951829511),(1797,9408979018054733668509),(1798,9297726496392966553624),(1799,70124486763719268796407943),(1800,1080994217999343788),(1801,311992929976338370547801489438),(1802,628911624662493794067850821662),(1803,22952075337),(1804,111225861422538290866479152),(1805,170427993604115),(1806,614085966009929586574831566996),(1807,139648580722783),(1808,9408884439712303276198),(1809,1148544913472209071),(1810,1035951066376331360),(1811,8264857501485405077600),(1812,77380144799411770892746909),(1813,7121267464103569645718),(1814,77380661308244735383117984),(1815,1148544911525994665),(1816,15385971725539402489897),(1817,544994935318159401),(1818,7464243680950084911581899065507916),(1820,38387305910391852656607276),(1821,169328817692725),(1822,9408979012007553851551),(1823,12987084341976450572320),(1824,70124486763723117422649479),(1825,123315156444609938589335584),(1826,9150292209824074612856),(1827,4685909879624235917343),(1828,30829305680793252013326340),(1829,1135008822264774680),(1830,1071983720276615337),(1832,65288783422203759506407569),(1833,16913473636),(1834,14093889002892771844158),(1835,2596462900193605425565408629866544),(1836,111225898279995991260733488),(1837,70375254482976),(1838,41210449325424029869817061098728341624),(1839,22952075271),(1840,32039854985043494433767428),(1841,3448926),(1842,1387164214124494889),(1843,206716306989121),(1844,70376865177673),(1845,51681408835609),(1848,140753260478557),(1852,25300869193),(1853,10920927384338698674184),(1855,1925301),(1856,1925172),(1858,262474119257666047147497807878),(1860,1153060608599883897),(1862,7969822190145161552008),(1864,1925214),(1866,11437445230550093045801),(1869,141304358854849),(1870,29058342920),(1871,140754603040958),(1872,104465954168871),(1874,10920936392637465042952),(1876,8486358059002946240680),(1879,8523817057),(1881,69827109331038),(1882,15771623521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1652298,get4 s1652298 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1652298 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaca216c4990a05 0x22640e4842d042a 0x1bec3598897145e 0x19415f8a99140e) (w 0x96407d41c991ea 0x228c3bd861d08da 0x8fc54c8a070d66 0x27bc0e4856b0ace)) (q (w 0x13b464980fd0d46 0xe0444c804913a6 0x281c37d86b3113e 0x1944b782bf1532) (w 0x24dc0ca88d302e6 0x23d40c5891702fe 0x76414340fd93c6 0x8b435289890393))) (q (q (w 0x228c3d580fd00d2 0x281c37d88f50d66 0x1944b782bf1532 0xd247508b3c81fb) (w 0x187409b86a51906 0x25bc15f83d51532 0xd7c4c4425980ca 0x245a12cc6a504b2)) (q (w 0x27bc4c4825906c2 0xe644d086a30d4a 0xfa41a58389072a 0x1eac3f780fd07d6) (w 0x281c37d86b31146 0x1944b782bf1532 0x72418240fd9416 0x39fc4c48e8906b2)))) (q (q (q (w 0x72654c8a070e5a 0x282a12cc4ed0b59 0x1f2c07e89b70392 0x1bec4b786b31146) (w 0x278c54c8a0700ca 0x167c3db8c6281fb 0x9a4738838f0732 0x1cec1f4855b06b2)) (q (w 0x18741ea81991992 0x1fbc2c486d50cd2 0x1acc45088551146 0x281c03286fb11ea) (w 0x38ec4c442b39532 0x165c29a8a550d4a 0x1bec30e864b0cd6 0x18b43178a99140e))) (q (q (w 0x165427e434980ca 0x19241a4442d8cf2 0x2a0c45187cb085a 0xe0445088551132) (w 0x19437d86b3113e 0xa1c2b08a99140e 0x1bec22788f48693 0x113e0328a99140e)) (q (w 0x322a1a4ca0b0692 0x10b4325866b09b6 0x290c44c8a830c3a 0xe044508855112e) (w 0x19437d86b3113e 0x9a41598a99140e 0x158447a818d0692 0xc2c1a342b3889e))))) (q (q (q (q (w 0x1dbc3ee86a50752 0x1b841c486bf07fa 0x290c024861d1916 0x1acc4508855112e) (w 0x2a6450380650df6 0x245c1bf818102e6 0x26dc47a80fd031a 0x1acc45088550b3a)) (q (w 0x281c03286fb01fa 0x19b433885611532 0xacc15f82ad056e 0x282c032896f01fa) (w 0x281c7198e8081fb 0x3f450582871532 0xafc1f140fd92de 0x3a7c4db83890e12))) (q (q (w 0xd643f787cb0392 0x1c4c3588e891146 0x2a64503896f00ca 0x278c50580fd141e) (w 0x7243838c028393 0xace0328a99140e 0x1c544c4852518ed 0x3f45078a0b1cfe)) (q (w 0x1c1c35988a30faa 0x19454c8a070392 0xea603087448693 0x10b66d18349136d) (w 0x283c31483890ded 0x3f6159855701fa 0x1acc45187ef085a 0x281c0e4870711ea)))) (q (q (q (w 0xd220e4c0651532 0x72415f89b701fa 0x1b4a07ec06512de 0x13f417f853306b2) (w 0xace3af87b08393 0xb5a1a4c7150a49 0x11e431486f10d5e 0x1012216ca0f08f6)) (q (w 0xac471c444f8656 0x12663148df888e7 0x20fc03781890a85 0x121c40887b30ebe) (w 0x12840108441007e 0x3e407d8af315de 0x87c30e8d4f1a9a 0x228c3bd8e9101fa))) (q (q (w 0x281c35988991506 0xb5a07ec8f51532 0x281c07e86f90df6 0x3a442ab80651532) (w 0x15843a08a0e81fb 0xd6c1588a5485af 0x136e07c88f489ab 0x2a64503870715dd)) (q (w 0x3f4748858f00ca 0x1acc451877b09b6 0x2a6450380fd0e0e 0xfc284406580ca) (w 0x16bc276851a81fb 0x1043a644db8b62 0xd461a8812289df 0x19ea27ac76f0f31)))))) (q (q (q (q (q (w 0x13d40e345258906 0xe641c787b489eb 0x113e1db844e8a6f 0xc8c0fa8b79050d) (w 0x228c3d589b71312 0xa1e032833112de 0x1144224842913f5 0x274c46982bd00ce)) (q (w 0x1a3c25f84eb09e2 0x189c31487290d16 0x179c4fd44518092 0x186c59e8d6503ea) (w 0x143c4e986a313de 0x1eac0328a990c52 0x25bc44c88631146 0x280c1c482868aa7))) (q (q (w 0x22844058a0b08a2 0x1bfc35688a30f56 0x39fc4c48a99140e 0xcc44b789b713c6) (w 0x129c6e0428780ca 0xbc45bf874d0dc6 0x2bcc18084190d2e 0x8b401e889115de)) (q (w 0x1a8c4f78b3d03b2 0x114450182bf050e 0x1eac032833112de 0x226443188a30f96) (w 0x228440588971486 0x26244db86ff0d5a 0x2a6450389e31cfe 0xafc2a942879416)))) (q (q (q (w 0x154e3348989043e 0x1a540fa8c291479 0x190c1e98b6d0bb6 0xf4e032850f13a6) (w 0x27ec5f5855312dd 0x11e4287843907a6 0x225c5218af500ca 0x281c73f86ff0d5a)) (q (w 0x11cc5bf455b9532 0x27bc1c481dd07c6 0xbbc35185410a0a 0xd8450f8aef060a) (w 0x45423e80d1122e 0x19430e855b10ca 0x290c45187cb0fde 0x26dc37f86ad112e))) (q (q (w 0x2a645038e7f1312 0x27bc73c89d288e7 0x1a3c4b7860709d6 0x18a439484510d16) (w 0x228c3d580490c4e 0x1bfc35688a11016 0x2a645038e7f1312 0x306414344519416)) (q (w 0x2a6450386ff00ca 0x7cc1204287936e 0x8646b485f500ea 0xf4c2a989fb12de) (w 0x2bd4032804904aa 0x1bfc35688971486 0x2454c8a071cfe 0x201c2f689fa84ab))))) (q (q (q (q (w 0x1d4469896f057a 0x274c029804500e2 0x9546d681190096 0x1bfc032862908e6) (w 0x306454c8a07136e 0x281c37f8065050e 0x11445018a0b1532 0x22a2022c9e3136e)) (q (w 0x6fc49b88d30586 0x281c03281730356 0x3445d440719532 0x1146cf89a084ab) (w 0x1f542288a0300e2 0x26dc37f86ad1146 0x281c4f18e7f1312 0x74c45940459532))) (q (q (w 0x15bc6004071860a 0xedc49b8a99140e 0x704024832d080a 0x35aa024c72d00ca) (w 0x722143c72d0a9e 0x228c44c87cb1506 0x2a6450386270d62 0x1cb402489a105da)) (q (w 0x1145058e7f1312 0x155c600404593c6 0x282c54c8a070932 0x1160228a0f13c6) (w 0x190c5e186950bad 0x7261db8bb68093 0xf4e5078eb50089 0x36e2228c0670891)))) (q (q (q (w 0x162431486f71a82 0x2de40fa8065008a 0x25bc239c6a313de 0x262473388a30f56) (w 0x2a64503806518b2 0x11ec31486f70b02 0xe24022858908f2 0x26dc334873d07a6)) (q (w 0x16241e986d5085a 0x280a23eca99008a 0x10b423e8499901a 0x1141e985890daa) (w 0x11f41988a8088fb 0xe2437b85811a82 0x19423d84790c52 0x11e6022858907a6))) (q (q (w 0x61c1f482bf0931 0x19462c847b926e 0x162436a842d0df2 0x1eac239447d808a) (w 0x280c1e586b31146 0x1be44c4896f0e22 0x16241e986d5085a 0x11f454c8a07008a)) (q (w 0x11e435988a30fde 0x10b437c896f136e 0x1142c483d30daa 0x11ec5058a99140e) (w 0x25bc35988a30fde 0x10b437c8a99140e 0x1142c483d30daa 0x2ec2239c479136e))))))) (q (q (q (q (q (q (w 0x194239847b8662 0x157452a406587a6 0x131413182b106b6 0x34cc57683e51c7e) (w 0x280c0328937030e 0x1be416b861d0e22 0x16241e986d5085a 0x215445187ef08f2)) (q (w 0x39fc4c48e671142 0x26dc54c8a07008a 0x1fc1fd40459416 0x1141a48a0a80cb) (w 0x158c283404587a6 0x26dc2ab858284c7 0xc3c02289a11d22 0xbb435888a30faa))) (q (q (w 0x281c74080451342 0x3a6c37a42d79532 0x3a442ab82d7079e 0x3a0435888a30faa) (w 0x18a41e980451342 0x150a022ca99140e 0xd263d682d79076 0x8aa1e9c05901f5)) (q (w 0xfee219803f0082 0x10b6253849b0cf1 0x11ce44a83630a6d 0x19d410a862f1c71) (w 0xe3c1cc86df0cf2 0x15ec71e447998d2 0x1266742850888fb 0x150a282c17f196d)))) (q (q (q (w 0x1a9447d455388d2 0x157635289a68ab7 0x1d322c1c18b196d 0x10c46a7459f9cbe) (w 0x172629b8e548b7f 0x17b620a8cbf09f1 0x27d22f7c6a513d1 0x148444745f58d4a)) (q (w 0x89c0ea864e8c07 0x654037461d984a 0x12846508cb28c4f 0x141c28482251a9a) (w 0x28bc451877b01f6 0x13fc27e8487112e 0x18a635888991506 0x1462336c4ed08b9))) (q (q (w 0x146622f845d09d6 0x109428c805301f5 0x66465b451981e6 0x32b4110861c8ce3) (w 0x1eb42198571049a 0xb5c25087f10ff2 0x2bd443188a30f56 0x13f42438505112e)) (q (w 0x353433884ff0822 0x16435888991506 0x10cc6568cce8443 0x19a41108629044a) (w 0x104427e848710c6 0x22645418d4d09fe 0x89602c84a10d62 0xafc3148a011d09))))) (q (q (q (q (w 0x1640c582250442 0x3ec65b8d4d0942 0x228c3bd85070a12 0x13f42438897145e) (w 0x226454184ff0822 0x1d8c03742218d62 0x884683422588da 0x15ec71e89748443)) (q (w 0x1a4689424d92ee 0x187620a84f885af 0x319470d86211cc1 0x186422e462983fa) (w 0x24a423e89be8ce3 0x16c2342c9af1326 0x1cd4338468789da 0x23644f484ed0b62))) (q (q (w 0x163c35289bd13b2 0x14c031842502e6 0x103407d8509196e 0x1aa427e84ff0a66) (w 0x228c3bd82210b76 0x173c6008557145e 0x228440582d7112e 0x88635888991506)) (q (w 0x1eb216bc0630459 0x150c6b7883b0942 0x13f427f84871a9a 0x32da338c8991506) (w 0x2a0c27e868d8b1e 0x1d32347c6b11132 0x15b434246ad87a6 0x1421946af8ad6)))) (q (q (q (w 0x1ebc35687fb0a12 0x128428446ad88da 0x1ab444b8a2f0d67 0x104420c86a51412) (w 0x13f427f8d4d090e 0x226454188a30ef6 0x1ab63588897145e 0x26f2365c0410451)) (q (w 0x88435646df8d4a 0x1daa110cd071802 0x6240be835186a2 0x1d340378c7105ea) (w 0x3f423687830ec6 0x353424384110832 0x13f427f80f901f6 0x1ab628385090942))) (q (q (w 0x266a376c6fb1c69 0xc9462746fd8d46 0x223a192c9a7127a 0x103c5ae471f8d86) (w 0xc4c31081fb08da 0x1bfc1ca825b1aa2 0x290c45187d50ace 0x225c51785090942)) (q (w 0x1a9c62b425b8d62 0x1cf621e86a50e6f 0x88611086a70be9 0x17d601084411a51) (w 0x128401084410fe9 0x3534220c50901f6 0x13f427f84870a0e 0x11ce2398aec8e83)))))) (q (q (q (q (q (w 0x263c4c0847d1321 0xc123a7c979124a 0x1f623a9c1d906c2 0x263a3afc367049e) (w 0x1eee4c187958d46 0x19c2235c46b0a85 0x1ac44c3897b0b06 0x19c409d8cb68f7b)) (q (w 0x38cc0ec83050c3e 0x13f445187cb0fb3 0x1ef435888991506 0x28bc4c384408f7b) (w 0x188c178888e8fbb 0x3ec3a085f50c4a 0x1ef43eec7dd0a12 0x1dec1e98897145e))) (q (q (w 0x13fc2438d4d1146 0x1ac444c8a8309fa 0x1f723dec2211802 0x121c6a683d3145e) (w 0x23221e9c4fd09fe 0x32dc03181730d0e 0x263c5b3872d01f6 0x13fc29985571302)) (q (w 0x2a0c1e985bb09fa 0x225c451877b1132 0x13f43e587d90d62 0x1dec44c8a8307a6) (w 0x1ef435888971146 0x260a110cc010442 0x10545c443d38d46 0x1ef63478c008d0f)))) (q (q (q (w 0x77418242218442 0xf645bf47d986be 0x32dc01f86268fbb 0x189e3b1850901f6) (w 0x189c236856b0499 0x1064356841112c6 0x228c3bd87d51142 0x121c4b68897145e)) (q (w 0x35344b584fd09fe 0x1ac444c8a831802 0x8844b285051246 0x28bc451877b0e82) (w 0x2a0c110896d112e 0x19c2126c6b11132 0x32dc01f806f0312 0x11b43b1850901f6))) (q (q (w 0x28bc451877b0ad6 0x353427e8487112e 0x2a0c27f84110832 0x25d2338c6b11132) (w 0x19c44bb83b9192a 0x1f5445086ad12c6 0x225c51788a30ef6 0x1ac444c8a8312da)) (q (w 0x93460085570442 0x1fc639086f2849b 0x228c3bd824d0e81 0x8844b68897145e) (w 0x1ef435888991506 0x1ef62ad88e2849b 0x2a923fcc6df12f5 0x13ac22c47fb8e52))))) (q (q (q (q (w 0x1c246d048078bf2 0x1dc420480d9316 0x9ec08a811901a6 0x7043528c570a1e) (w 0xddc0f7481b8672 0xc820f7c33901ae 0x109c73043778652 0xcb461d481d8826)) (q (w 0x1c2415f8c689043 0x21463518a08905f 0x215e21781f914a9 0x7ba44dc34f111d) (w 0x7be352891d036a 0x22a60248c2b1a45 0x7be36f81ef0f79 0xebc1da81cf04b9))) (q (q (w 0x234e022831f0642 0x23ae47d8329134d 0x223a47ac377134d 0x230a48bc6250c46) (w 0x1ec249bc1ab037e 0xd7c18242ab8556 0x1afc1d0495383a6 0x128c35e846c8743)) (q (w 0x26c24b7c6e70dca 0x1edc4b749898d46 0x13ac302845892df 0x9a431846058a1e) (w 0x26860ec8891060a 0x27c24dbc3b70801 0x1144cd894d1b62 0xbb40e981c4938b)))) (q (q (q (w 0x274e35189dc838b 0x238a0e2c1d90389 0xd2c37249e38d4a 0x1a8c5b449ef8d7e) (w 0x27dc23e893093f7 0x27b2501c99b13ba 0x109c20d485190a2 0x20ec41f87ad0fee)) (q (w 0x16e23fbc4870a86 0x20ee21384290f72 0x109c41d87b90e3d 0x281e2dc888e8e3f) (w 0x2794276850f0b69 0x282e46a89d511ee 0x11aa507c1b71549 0x143c08a446788ce))) (q (q (w 0xee44a48ada88d7 0xab43d84a1d808a 0x122c31942b7856e 0x287650e832294e7) (w 0x2442155c2b50555 0x8a215ac9dd0a9e 0x1ec415582830eb6 0xe5c3d842838e8a)) (q (w 0x11942a9438d871a 0x2ca414182268aa7 0x20742dc86028507 0x13f427f81d9090e) (w 0x10a417689171552 0x13fc2438d288c07 0xd3c40a4a9989fa 0xdfc200434f8a42)))))))) (q (q (q (q (q (q (q (w 0x24f42a788fe8a43 0x2c860eb8aa895fb 0xbfa598c5ef1301 0x2074178871f1136) (w 0x17d46f0471f9076 0x1a8c4fb45f59a52 0x23ba44dca1b1077 0x21f24e2c9b1138a)) (q (w 0x1a941e94b5d865a 0x2d96352899087a7 0x27925b4c6a51435 0x11425c4c7130e22) (w 0x16c446c89d9097e 0x114638e8d5d154a 0xf845cec2ef0551 0xe241b08a1f02f2))) (q (q (w 0x1ecc41f86f30a86 0x27b450187130f72 0x1c7a501c6a313ba 0x2ea64ec871f8856) (w 0x23ec4fa8a130c0a 0x12845018a0913d2 0x1fbc2ab8509084a 0x225c51788a30f96)) (q (w 0x103427e84871a9a 0x1ac444c8a8309fe 0x24c43888ca88c0b 0x280e351899b13e2) (w 0x75c2fa8b9d0601 0x1c7c3fa80030002 0x14245018a090f72 0x155c30285630abe)))) (q (q (q (w 0x28bc45187cb0f56 0x13f42438d4d112e 0x1ac444c8a8309fe 0xdcc36945f59136) (w 0x37e42d8865d0cfa 0x27c448882b5036e 0x2e244ee88ef129a 0x10ac40e42b5808a)) (q (w 0x1a8c15a4605881e 0x226e3028508856b 0x30025dbc50f1a95 0x154a2fac24d0bea) (w 0xd8443c855f1032 0xc142e58631193e 0x13f44488d4d12a6 0x153c507463183b2))) (q (q (w 0x2664654892e941f 0x2f3e0d588fe9783 0x1b2e284803f0d95 0x2f9e3888cab1265) (w 0x1f2c60086310be9 0x22644318a831146 0x2e741f145f58d62 0x20fc2a18361143e)) (q (w 0x20fe3dc87b30a6e 0x13fc4a9848710a2 0x1a8c468485189fa 0x2e760d28e0291a3) (w 0x228c3e587ef10a1 0x158435888991506 0x1bfc600856b0ace 0x1f2c60086310bea))))) (q (q (q (q (w 0x22644318a831146 0x7044d845f58d62 0x1a8c47789c513ba 0x2edc5d484508c63) (w 0x26f447d89e90382 0x32f43188a1b1412 0x284c35189f088a3 0x1a8c50189f690a3)) (q (w 0x269c654893c93e3 0x11442b189f11436 0x3534299848710a2 0x32f42ab84fd09fe) (w 0x11e023817088a3 0xedc07284f109ba 0x294449e87350b62 0x23ec4d38a1313d2))) (q (q (w 0x13f42998631137a 0x155c22885610ade 0x26843a2887688a3 0xc042e5841905e2) (w 0x18c60ec84fd09fe 0x32a4428c5631279 0x764365863090ef 0x300412685f508a2)) (q (w 0x2a0c45187cb0f56 0x225c517889910c6 0x114635888a11016 0x26542b8815307c5) (w 0x162c1a4883f06c2 0x31bc3d7867b108e 0x13fc6a68953090e 0xafc216882f09fa)))) (q (q (q (w 0x122433d45f58e12 0xd2424585248c63 0x20be5e089ea8a4b 0x10b6216851f0a49) (w 0x1496631863108d9 0x1f2c3f785f51801 0xe0444c8a831146 0x17d622886b1113e)) (q (w 0x26c4318c3b91929 0x1c7c284483f9336 0xc140eb871f8fea 0x1a8c41f4847945e) (w 0x35da41dc83b1363 0x269c4f483b9065a 0x20ec50d89bd11f6 0x155c2b6884706b2))) (q (q (w 0x3044023483b890e 0x292419680e5092e 0x257c4d4893f1c2a 0x20bc63d89b111fa) (w 0x11e02285570d0a 0x26f44f48d591279 0x121c41d80471436 0x267c0e08b5c808f)) (q (w 0x278450689b51412 0x20ee022895111e6 0x89c17dc2fb111d 0x19d4323828b0b72) (w 0x1edc4098c6f055a 0xd243d9835d06ca 0x15b44e4884708da 0x1cb44f542ad890e)))))) (q (q (q (q (q (w 0x27c63428715108f 0x286c4de872113d1 0x11c37c82ad13e2 0x20ec27e84ff1a9a) (w 0xab60e7831c808f 0x24741dc832d1826 0x26f447d89a713d2 0x26ba41dc0451436)) (q (w 0x26fa4f8c7150e26 0x1482423c9f1108e 0x247c1968c7b0352 0x23f44df89a91c3e) (w 0x24a2290c5571362 0x26c638a8993174a 0x89c33d81d318dd 0xc6c1fe81f5054e))) (q (q (w 0x31ec0d480e506fe 0x26a470f891f065a 0x14844d888fd137e 0x148671a86410aae) (w 0x26f44d383b90ded 0x38d432085211436 0x13f42ab853b0b16 0x157c2ac8b410e0e)) (q (w 0x300412680470ac6 0x228c3e587ab112e 0x227c1c088991506 0x11e2fa84510d62) (w 0x1d34302805d0891 0x190c0e5888f05e2 0x1762098e350db6 0x16c428081cb897e)))) (q (q (q (w 0x11b440881ab0b5e 0x26bc47389b51252 0x159c2b785610aae 0x72c41345218ad6) (w 0x155c4978d930b62 0x15ac2b3881108da 0x72e2b0856f1492 0x30bc18d81cf1899)) (q (w 0x72c1db80e50802 0x15bc2b08a49065a 0x28c05d41cb808a 0x30e432580210046) (w 0x13b471a87f5117e 0x16c428d84bf087a 0x23b446e81b10b5e 0x158433485570396))) (q (q (w 0x8e2b585670ade 0x27843398a491b5d 0x28e30f862111e6 0x143c25f805d132d) (w 0x26645248d930b62 0x11b4408802311ca 0x15842ab85210146 0x8e2b585670ade)) (q (w 0x1760e983650609 0x8c4c4872d13a5 0x13f427f8533090e 0x1d9c44b824d0d52) (w 0x202c44c8a831146 0x1ac444f83811142 0x1bec60085610bea 0x31ca011c451008e))))) (q (q (q (q (w 0x269c08f8c1d065a 0x1bec01189bd11f6 0x9342fa80470daa 0x1d32011c4511802) (w 0x10646e0804785e2 0x13f427f88910602 0xa0a051c6b303b2 0x1b2c05140bb85de)) (q (w 0x1eac600802303b2 0x218c54188a30f96 0x1ac444b8a2f1132 0x28e3fb85088047) (w 0x223c25385db0b71 0x204c301846d03ee 0x2a643a681c51286 0x4e43b580070e96))) (q (q (w 0x2bd43ea88a106ba 0x375444b89171642 0x121c17682ff1a9a 0x226454184fd09fe) (w 0x228c3e58aa903a6 0x158438f40078d62 0x121c00380a30abe 0x2a0c27e84ff1a9a)) (q (w 0x1f2c5908a2f1132 0xbb444b89171146 0x10cc28440078d62 0x8c0038c008397) (w 0x74e28f8542800f 0x1c141c1d91551 0x1ac445187cb0046 0x8e1dc86f2800f)))) (q (q (q (w 0x2602228c32d1815 0x211c41745218d4a 0x157c2b5856d13d2 0x1ca44c545b98aae) (w 0x63c23945f59302 0xf4a239c6ff057a 0x190c50343d3800e 0x1a9c4fa46038db6)) (q (w 0xf4c383c98f0db7 0x39c42043d3800e 0x25e4011897a8e3f 0x305446447679322) (w 0x11ae0d5846a905f 0x26444bd87150ecd 0xbd440e8e848ecf 0x2e84485850903fa))) (q (q (w 0x4ec576481d8ada 0x250e3598e12917f 0x26265048897145e 0x96c18981fb0e99) (w 0x228c3ea839518e2 0xe24379425b8d62 0xece02283b29363 0x28da12ec04504b9)) (q (w 0x11420449d3808a 0xec602283b08813 0xdc21b9c04506e5 0x1145ee4371808a) (w 0x281e0228bec93e3 0x2dba51bc04517e5 0x11414a4b21808a 0x2b6e0228ada852b))))))) (q (q (q (q (q (q (w 0x221a5aec04517f5 0x1146224887808a 0x2ea60228c4c96df 0x30c25e0c04518a5) (w 0x1145804bdd808a 0x3e022800e9603 0x525f5c04517f1 0x11400c4015808a)) (q (w 0x1f6022807c8033 0xb32240c0450901 0x11468742cd808a 0x21f6022887c97db) (w 0x33525a1c0451685 0x1145aa4bf1808a 0x2fce0228c1296ab 0x2a725fcc0451b75))) (q (q (w 0x1146e44a9d808a 0x9e6022827897f7 0xf4a022c0451b1d 0x329415543d3843e) (w 0x88e3a2875b0446 0x2642155c6a5130d 0x302e492897b199a 0x2372606c0df1081)) (q (w 0x304652488ed0362 0x19ea609c7351641 0x11444254c19857e 0x1431481ca88a3) (w 0xfec14287b48397 0x1424179831303aa 0x37540fd86cb05c2 0x1ee43fe81cb0e8a)))) (q (q (q (w 0x1f542af855904ae 0x2bd451788a30f56 0x263a0e5c6b1112e 0x1d9c4c742859816) (w 0x2104287827a8ecf 0x14f40f7828484f7 0x88400385630ac2 0x366c29985bb0aae)) (q (w 0x7be1e9821f1802 0x143c142cc5709fd 0x1a9450d87210b5e 0x2a0c60085bb0aae) (w 0x7041e986b11132 0x7bc59882210f7a 0x87c0038d9b0a66 0x364c2878bf49817))) (q (q (w 0x1ef46058c29931e 0x16ec60085570442 0xf4c35888991506 0x366c29981ef1662) (w 0x18a2605c21f000e 0x336c17085ed03b6 0x2a0c45187d50b6e 0x225c57a889910c6)) (q (w 0x1fe2314c3d30d62 0x302e10f80071816 0x315c06f80e304f5 0x27a408f84ff1036) (w 0x226454185bb11f6 0x304436a83d30d62 0x7bc6008c0b0ade 0x9ee352821f0442))))) (q (q (q (q (w 0x9ec4c08c2911c5 0x16ec2ab8221000e 0x22645418d9b0a66 0x30040f783d30d62) (w 0x87c00387f9043e 0x1c44320880c83df 0x24941e58ca90dee 0x162c35289791322)) (q (w 0x1c1108e0d1b36 0x1ac444f83810aae 0x30042b0856303de 0x10540e5427b843e) (w 0x30045ac84f90832 0x1ac444c8a8307a6 0x10440e547f984f6 0x9ec1e98c010832))) (q (q (w 0xda20e5c7f90a76 0x72c27f426984d2 0x72e35888991506 0xfec40382bf1425) (w 0xb844ff8509084a 0x12fc275880c84f7 0x276460e846a85c3 0x269c4f488eb023e)) (q (w 0x1a941b4c98f11f6 0x117c2e78bc488d7 0x2042128e8508b6 0x1d1406388410a12) (w 0x2f123fcc50f1022 0x123447a845b0432 0x24073807717ca 0x143c3fe827b0ff2)))) (q (q (q (w 0x104420a8c571022 0x15b427f840d0832 0x38344d389e911d6 0x1eac1e985bb0d52) (w 0x28bc44c8a831146 0x7bc358889715ea 0x72c6cd87bd0a3e 0x87c11080071802)) (q (w 0xb842d5427b8d4a 0x37e43208bf50a1e 0x26044c789910e26 0x88400387bd04f6) (w 0x2a0c1e985bb0aae 0x1ac444f83811132 0x366c29981cb03de 0x44213dc21f1802))) (q (q (w 0x85406b83691bf6 0x147c1a4891d082a 0x269c60e898f11d6 0x27a447d811f0356) (w 0x143c0438a5285c3 0x1ee423988d9050a 0x47c60e82e10a82 0x23ec4d389e911d6)) (q (w 0x16ec1108007131e 0x202c44c8a8307a6 0x147c0e586b11142 0x30042b586d51b36) (w 0x7bc13d86ff043e 0x11e445f83e285c3 0x22641e98c01057e 0x227c1c088a30fde)))))) (q (q (q (q (q (w 0xb821b4c6ff0d62 0x20bc4bf44798d4a 0x17d44c58a0f1abe 0x105410a848b1832) (w 0x26042998349120a 0x11cc6af88c8842b 0x15041b487b91316 0x238c49281ab042a)) (q (w 0x1bfc17084791302 0x147c13d856f0ad6 0x8840038d9b0a66 0x22641e98c010aae) (w 0x227c1c088a11016 0x72c10f81ef0d62 0x3a140fd8ba0842b 0x228c3ea86291c26))) (q (q (w 0x10545ac82150396 0x1ac444c8a8309f2 0x300425083d303de 0xb8600c884084f7) (w 0x138426b8bfb001e 0x7ec063880086d3 0x3a94115884107f6 0x1dc0408087187e)) (q (w 0x2bec22d871d00a6 0x14742b4893d06d2 0x300421284a104f6 0x286c10a88a30f56) (w 0x143c27c8419081a 0x22645418b5913b2 0x88447d83d30d62 0x14240e589e9043e)))) (q (q (q (w 0x9ee3588897145e 0xe441c5824f1091 0x1a64485830f0ae2 0xd242e585ed03aa) (w 0x2a0c45187d507a6 0x7bc358889910c6 0x300428f82150396 0x11942b6898883ab)) (q (w 0x1a640ed874487f7 0x2e844858c7103f6 0x15044c488110726 0x9ec28f83fb03aa) (w 0x228c3ea83d31802 0x7bc358889910c6 0x1a940edc2150396 0x150440e84fe84f7))) (q (q (w 0x15b45d081d503f6 0x226454188a30faa 0x7bc3588897145e 0x30046cd851f042a) (w 0x190432a880c83ab 0x6ac2d88df9097e 0x264449289850e26 0x75429089e304f6)) (q (w 0x366c299851f0c52 0x155c003822103b6 0x1ac444f83811802 0x8540e5821f03de) (w 0xf4c20c825a8397 0x8540f781cb1802 0x1ac444c8a8309fe 0x87c00382aa8397))))) (q (q (q (q (w 0x2382003c1cb1412 0x11b20e5c007049a 0xb6c22741d58b3e 0x7be08e80c883b7) (w 0x24aa0fdc3b90fe1 0xbb46ea42158026 0x128424d84448443 0xb6c60b8b6e849b)) (q (w 0xdd41d9425b8e6a 0x100213dc405080e 0xb1c1678bdb0766 0x184c6d4427b84f6) (w 0x17cc4e042ab8116 0x16aa1bac50f0116 0x184c2758da90972 0x101c16783b287a7))) (q (q (w 0x18dc2e643fb8802 0x29020f3c60703ce 0x73c22844658faa 0x114600b800d0026) (w 0xec4239ca9d07f9 0x31ec0d8840088f3 0xdbc54e448b927e 0x6a455883fb0937)) (q (w 0xcfc38a8945124a 0xecc54e84048a43 0xfec1be836f0ae3 0x6a454b45f58e2a) (w 0xdfc1df89568c53 0x34009801b1256 0x1c5431485f5002e 0xebc54e401b867e)))) (q (q (q (w 0x301231bc4070802 0x18dc1b78ba9153a 0x37e433e8b268e3b 0x1fc62d886d30d46) (w 0x19f40828aff0cc9 0x16c42d786d3095e 0xc740ad80ec820b 0x3b65ee825d06ae)) (q (w 0x56e1c88caf15d9 0x72a3fccbb11279 0x1422193c329064e 0xe4c5d08c7109de) (w 0xb82194ce1308da 0x71a00ac00f002a 0xd7c3da42e18ba2 0xdc406d44ef86b6))) (q (q (w 0x3ac074820d1082 0xf2c54082ad063a 0x1ff604589c0855b 0x18d42e648018a1e) (w 0x15a419445cd8c0e 0x143c15546358ada 0xf4e28783d28557 0x2044709811d0e89)) (q (w 0x13b42d9411d8a4e 0x20366e981708a4f 0x212a40dc3cd1c45 0x212a40ec017001a) (w 0x49c092825d012e 0x207640e814f0296 0x20be5718bcf121d 0x25c2424cbe71271))))))))) (q (q (q (q (q (q (q (q (w 0x22fe654871108f6 0xdcc007809119d1 0x373c19889410f7e 0xa9625d82a51476) (w 0x238a25dc3730da5 0x1d3e185874f0a0a 0x2432470c6131a85 0x6dc481891906ea)) (q (w 0xcc45d8892e91d7 0x24361af8a5491eb 0x17a425f82a71901 0x84c3008a270056) (w 0x5c006892a9313 0x37dc3f88373002f 0x20bc49188ff15fa 0x1c4c37983c908fa))) (q (q (w 0x3940cf8cc0905f 0x270619885891c3e 0x23ea4f1cabd1205 0x2c2513c6a50d1e) (w 0x2bc0b782971646 0xdc40a28091079a 0x1fc0f480db0072 0x37c0718841001a)) (q (w 0xcec06b819f1c3a 0x3649e8975123a 0x32057c38b1bb5 0x13fc2068a270d4a) (w 0x16242ab80070d52 0x2264541853d0ac6 0x366cd858d0d56 0x2c649e82ad1239)))) (q (q (q (w 0x2dea06dc6ad0e81 0x1ac41a48899090e 0x147c6ad84a1028b 0x5d4709416f9b36) (w 0x23ec6ad8cb70942 0x366c28f816f0a82 0x2d3214bc00d0d4a 0x25d44f489d90676)) (q (w 0x384c24389aa855b 0xdc60068d9b0a3e 0x356a356ce1d12d5 0xdc61b88a278942) (w 0x17ba513ca271c25 0x1c8413d4a3b801a 0x2a5e0038d0684f7 0x2362558c1c10dbd))) (q (q (w 0xd8c1f082b911a2 0x1064742820114aa 0x10417984ff0c0a 0x242c63886350a12) (w 0x1f545418a2f1742 0x228c44c88970fde 0x150455883930d62 0x5cc0db81bf156e)) (q (w 0x18d62b68d9b0a3e 0x9ee352895d04f5 0x233a468c33b0dbe 0x16bc505850f1aba) (w 0xf8437c87090572 0x80452a836315d2 0xbcc27f86051d0a 0x242c63885090082))))) (q (q (q (q (w 0x1f545418a2f1742 0x228c44c88970fde 0x23441c981790d62 0x2a5c31a81450a82) (w 0xdc42b68a3b0aba 0x14cc2ab829701e6 0x5160068d9b0a3e 0x78c14bcddd0611)) (q (w 0xddc18e810715b6 0xae61088376820f 0xa5e0f1807f052d 0x26f21b8c0e70571) (w 0x1a9405881fb0a0a 0x5cc65b40b1826e 0x9ec2c189bc8c6b 0x2c455b86a50c6a))) (q (q (w 0x2c654b83270f7a 0x190437c8ccb1849 0x7d418c8deb0de6 0x22c287811684f7) (w 0x30d45bd886a8b07 0x9ec2c189d918ae 0x41c0fa821313fe 0x257438383270d4e)) (q (w 0x40415c8840820f 0x2a5c08380d301b2 0x155c51d80b10d4a 0xa5c4204101828a) (w 0xddc18e80e115b6 0x14c6c0410792ba 0x30d4214811110e2 0x7d410989ff04f6)))) (q (q (q (w 0x37dc1568411020e 0x41e19380070e0e 0x34c06c83711081 0x2c43528101020e) (w 0x340a28a3b152e 0x5cc07c400d8aae 0x40624384fe8163 0x28bc06d41078692)) (q (w 0x22843ea877b1506 0x1ac44518899112e 0x9ee00388e3028b 0xdec2b84297801a) (w 0xae639083fb06da 0x332433d838b04d1 0x227c1c082c31566 0xb2405f42698d56))) (q (q (w 0x5240a7815d06e6 0x2bc63841498122 0x17443a280af85ea 0x32ac4c28431184a) (w 0x9a44c582090e22 0x10f43fa81491192 0x2c6c0ad851509fe 0x142442e801d00fe)) (q (w 0x155c35480df01c6 0x163c2c589450a66 0x67c2c287db1022 0x21fc29e8905124a) (w 0x147c29d855f0f72 0x25842b1852112f6 0x1f5414b898f000e 0x28bc44c8a831146)))))) (q (q (q (q (q (w 0x1634355889715ea 0x33046cd800d1302 0x67c00389610d52 0x241414b8563124a) (w 0x346cd89810a7a 0x1d142db80ae82b7 0x1c446558419130a 0x13fc4c7898b0f76)) (q (w 0xa9c57640af9506 0x5c40a08389017e 0x9a446480a51542 0xec03a80e3015e) (w 0x155c06880d510ba 0x14ec408858f0b16 0x157c2c287db0a3e 0x14f44828925033e))) (q (q (w 0x158c290897b1132 0xa5c4c7800712c2 0x1aac45187d5001a 0x26120aecd9b0b1a) (w 0x2bc3888cab0b7e 0x232413482099316 0x37c071885d0292 0x251429985570216)) (q (w 0x14ec408858f0b16 0x157c2c287db0a3e 0x14f44828925033e 0x158c290897b1132) (w 0xa5c4c7800712c2 0x163435588a30faa 0x26040ae815b1b36 0x8244c7410b801a)))) (q (q (q (w 0x8dc05480be8413 0x2440a7803906e6 0x103410482691192 0x14cc2ab807f09fe) (w 0x20442c7858b128a 0x16143ed851f0a76 0x2414492819f0abe 0x158c290897b0a7a)) (q (w 0xa5c4c7800712c2 0x226454188a30faa 0x56c6cd858d0d56 0x56e006898102ba) (w 0x14ec2af80af1021 0x2584290897b0a3e 0x228c3ea898f000e 0xec2c686ab1132))) (q (q (w 0x9e4092815b10ba 0x67c29985570216 0x24144a2815d052e 0x158c4928d9b0a7a) (w 0x972057c00d1302 0x5c41e68373179a 0x2bc13488c9014a 0x49c092815b10ba)) (q (w 0x25ec0ae810b04f2 0x148448287db033e 0x162c2c78585124a 0x158c2af858d0a7a) (w 0x366c29985571302 0xa5c4a2800712c2 0x2002057c00d131e 0x32ac28489c3084a))))) (q (q (q (q (w 0x2acc44b898b145e 0x249446483930d62 0x5cc0d581bf15be 0x42e2c4800712c2) (w 0x56e38983730fe1 0x147c194841309fd 0x1a8c5fb415d8a82 0x25fc35888991506)) (q (w 0x1c4c08585af0a1e 0x155c14b898f015e 0x2be0068d9b0a66 0x5c4085c2131ba5) (w 0x1a3c47180e510be 0x19e416188c90342 0x1bdc1c0898b0c82 0x32a41e5889f0e22))) (q (q (w 0x263c3b386ab120a 0x163429e858b124a 0x25846cd85570ac6 0x340578979000e) (w 0x147c2828e128343 0x37444e142099b36 0x8441904237884a 0x12fc3848d4684d3)) (q (w 0x143c1ba85ab1316 0x28bc1c084ff16ce 0x226444b889f1506 0x232400389610a66) (w 0x2a0c5854297837e 0x260c2db8bf70653 0xdb4470897e86db 0x18ec1698cab130a)))) (q (q (q (w 0x1c4c00389611316 0x1aaa1b6c98f0d46 0x155c1b68709052e 0xa5e4c786a30e26) (w 0x37e41b9810502b5 0xcc438986f30792 0x1aac384836c820b 0x16bc2878b6715e2)) (q (w 0x2b6c351874f052e 0x1c4c6fc86f30c82 0x6844c0898f0ece 0x344a280af12f2) (w 0x366cd85330aae 0x782057c0e71571 0x1a3c472415b8576 0x1d141a88c708343))) (q (q (w 0xbb418084ff004a 0x1f2c3ea88a10442 0x1e0c44c8a831146 0xc041778aaa852f) (w 0x19e42e185bd0562 0x239c47b8e350ce6 0x1bdc38a87110c82 0x23ec46e8ca90796)) (q (w 0x158c2ab84ff0d1e 0x2a0c45187cb0abe 0x227c1c0889910c6 0x161414b81a10d56) (w 0x162c29d86ab04ae 0x158c2af858d0a7a 0x6860068d9b0a3e 0x384c2dc818b01f1))))))) (q (q (q (q (q (q (w 0x373435888a30ef6 0x13fc24380db02de 0x1f543bd8a83145e 0x228c44c88971142) (w 0x1c0d088ed0d62 0x207206dcd9b0a3e 0x26720d0c94706e6 0x67c0d0881b0b7e)) (q (w 0xec49389a7120e 0x18a40cf89288343 0xdb6228887c86a3 0x1fe41b68bb11251) (w 0x21221a8ca8706a2 0xa341d643718b7e 0x2acc66486790696 0x230c1b8828d8586))) (q (q (w 0xe040cf81b3127a 0x1fe21bbc6ab113e 0xeb607989751c96 0x2bb44be825f09a9) (w 0xc74290c38915b6 0x397c49945718426 0xd6c6ed45b98ae2 0x267417f85b70b7b)) (q (w 0x1c443a28cab05e2 0x13fc50189a30832 0xbfa314c9a71506 0x16dc3a282f10b7a) (w 0x16f654184ff0832 0x1aac44f83810519 0x20442de86fc851b 0x1f2c44c8d9b0a3e)))) (q (q (q (w 0x18d64d386ab1146 0x52c049812704b9 0x267440d8373029e 0x249c0cf89470c6a) (w 0x18a414688cb120e 0x14cc44c88a30f96 0x258c00d89930aae 0x163c3f089a7000e)) (q (w 0x14ec40882970b16 0x1aac06d855f0b0a 0x342b1853d0b1a 0x2fa31acd9b0a3e) (w 0x5041e6825d05a2 0x2940b58171024e 0x34406a884b01c6 0xa3446580850c6a))) (q (q (w 0x163c2c585570c52 0x228c3e588990fc2 0x241c493819f128e 0x1c4b1801b1326) (w 0x14ec4088297134e 0x1aac06d855f0b0a 0x147c2b1853d0b1a 0x212a05fc00d1b36)) (q (w 0xec0d080d101aa 0x14cc2ab8907017e 0x161429d8811052e 0x163435580db0abe) (w 0x147c00685630a7a 0x194442040bf9b36 0x6864ba893d137a 0x240c48e801b1211))))) (q (q (q (q (w 0x294463401b86a2 0xa340928129054a 0x22fc13c81710dee 0x248c4f180e50796) (w 0x212213cc6a91282 0xa34152ca030b7a 0x162c0d983771186 0x1f2c44c87e10b1e)) (q (w 0x2fc1d6801b1146 0x161429d8811052e 0x14f42c686ab0abe 0x158c6cd851f001a) (w 0xd46003855701b6 0x385c495801d0fe9 0x24cc6e785bd01c2 0xa9414685711186))) (q (q (w 0x28bc45187cb0d52 0x226454184ff112e 0xd446fb80170662 0x6c1d6827908f6) (w 0x1aac29d8811052e 0x16143f0851f001a 0x14f42c5858f0abe 0x1c6cd85330b1a)) (q (w 0x158c2ab80db017e 0xddc2dc837086ef 0x11ec1a88df7002e 0x162c29982790662) (w 0x225c51787e10b1e 0xa5c05f83ad0036 0x157c2c2853b1022 0x3429e858d0d56)))) (q (q (q (w 0x36c2b18d9b0a3e 0x231a00bc0070aae 0x5c44b880a5051a 0x2c3465483cb0e22) (w 0x9e649189e30f7e 0x29f40b8810b0ded 0x3940cf83cb0e22 0xa92085c3311952)) (q (w 0x4c01d80af0a42 0x9e4198810b1256 0xeb400b80d101aa 0x22643f0858f0b16) (w 0x2fc00d88a30f96 0x14ec4088297000e 0x1634355855f0b0a 0x158c6cd853d0a3e))) (q (q (w 0x4e006855701b6 0x19044898c251c69 0x1bdc48c81f50426 0x3941e5871114fa) (w 0x247456088ff1952 0xe0405f80131206 0xa5c44b889f15ea 0x14ec2c288110d56)) (q (w 0x157c2c6853d0b16 0x147c2ab80070ac6 0x4e06d800d1b36 0x21f200bc8f51331) (w 0x6e4a589af15c2 0x2e242f68cab1c49 0x218c54189e5056a 0xd242438af2817f)))))) (q (q (q (q (q (w 0x366c28f80170ada 0x36c009800712d6 0x1c2405f88988217 0xd2400d810b0d62) (w 0x3cc6cd851f121e 0x5c2b689990662 0x4c003896b13d2 0x295200dc55701b6)) (q (w 0x25f41778261072e 0x1f2c50f8305112a 0x5e41b086ab1146 0xbbc6588a54817f) (w 0x287c3ec89df07c2 0x2bd44ee86550712 0x1bcc4f287ef0f96 0x228c44b86a30dde))) (q (q (w 0x2fc35886f90e12 0x18c44d7836102f2 0x5c2b6801b0a82 0x366c28f85571332) (w 0x1c4b580db001a 0x384a00bc01313d2 0x20f200dc51f0202 0x6c2a98843052e)) (q (w 0x40644c8a830a3e 0x26bc570833f0be9 0x252c48781011216 0x228c3ea82ed13d2) (w 0x1d142b688108217 0xcfc2fa876b1492 0x13fc4d780250272 0x150450f8aa905fe)))) (q (q (q (w 0x22843e58a830216 0x88417688a31132 0x252c4f480170d62 0x1c06d801312d6) (w 0x4e0068d9b0a3e 0x5e009858902dd 0x1a1401181b1124d 0x8e2c48a510e26)) (q (w 0x4c2c4851f144d 0x36e6cd80170a82 0x239447d863111cd 0x5be0ba8cb68217) (w 0x23c42de843114ad 0x1f2c57a8cab11de 0x226444b88f70d46 0x190435887091146))) (q (q (w 0x20443898df9017e 0x15b40b788fb0216 0x155c00b854101b6 0x4c0068d9b0a3e) (w 0x241c15c899281b7 0x2592085c94712c6 0x9864a0890317e6 0x16244838ae10215)) (q (w 0x6dc484410b950e 0x36cc4d642798382 0x2524082428d8a02 0x9e441d86311212) (w 0x155c003810b04c2 0x4c2c48d9b0a66 0x244a085c0db01e6 0x24644758bbb1c0e))))) (q (q (q (q (w 0x19041c48ab3056a 0x24743898df90de6 0x6fc48389031182 0x155c0038173036e) (w 0x2bd451780f30b12 0x6a130c6b1112e 0x202c44c8a83049a 0x27ec4d3424d9142)) (q (w 0x1c4c2d7850f09fe 0x2a0c2998557134e 0x42c13086b11132 0x9e66cd801301b6) (w 0x11a12cc50f04b1 0x382427f82ff0826 0x412023c56d08da 0x248c06880d5042a))) (q (q (w 0x16241d6847d105e 0x8542b68106842b 0x14cc2ab800704f2 0x226454185890a3e) (w 0x36c08582610d62 0x13da10acd9b0026 0x84c655824105a2 0x381c02981d11226)) (q (w 0x121c488844b0b96 0x15b41a486a308fe 0x2b6c2878aa7097e 0x16c447f8641095e) (w 0x11f46fc86f30b5e 0x2404560891d0e26 0x98410a89071206 0x22844318af51016)))) (q (q (q (w 0x42c3588899112e 0x147c2998557000e 0x36c00985891b36 0x14c407081308217) (w 0x1384332881f1b4e 0x26b42d584eb09ae 0x6ac0e085890a02 0x2bac00e8744842b)) (q (w 0x381c4d98da71126 0x208c5178af51c12 0x20fc10a843d17c2 0x19041e483c30d46) (w 0x1abc37786f31022 0x8c4b289930e26 0x14cc2ab8007137a 0x3409b85890a3e))) (q (q (w 0x7046cd810b0a82 0x29aa011c0db0026 0x1c244b489710a1e 0x1c4c2b680bf008e) (w 0x155c00389751246 0x2a0c45187cb06c2 0x1ac444b8a2f1132 0xe245598848842b)) (q (w 0x128425386f30baa 0x24f470989370e26 0x6ac0b985890aae 0x233c1ba88d484c3) (w 0x29541cb83e1055e 0x11c38487f50fb2 0x854130856d017e 0xc1434c82ef004a)))))))) (q (q (q (q (q (w 0x2a0c5178af5143e 0x226444b87ef0f96 0xd844d586b11146 0x5cc0d581bf0046) (w 0x36c009851f0a66 0x366c0858541001a 0x264c2fa89a68047 0x18c44b24215928e)) (q (w 0x26f2130c97512c6 0x2d144d541fb83f6 0x18c42d7850f0d46 0x98410a81fb0e26) (w 0x14cc2ab8007150e 0x8c6cd80db0026 0x37e432a89ce84c3 0x14244ec89d50862))) (q (q (w 0x1c243a285af0a1e 0x2fc02388110df2 0xbc401289430ada 0x2a0c5178a1f060a) (w 0x228c44c88970f96 0x9841b089ab0d62 0x36c08585410046 0x366c28f85330aae)) (q (w 0x4e0098589001a 0x782011c2e1111d 0x20543c8888f0b82 0xd943b5874d0e7e) (w 0x13fc012835d0272 0x2a0c00b8aa905fe 0x226444b88a10f96 0x1ac411082ed1146)))) (q (q (q (w 0x147c003800d0026 0xf0412e400d9b36 0x2aec08c4013878e 0x1e144ed8b1b0116) (w 0x6ec1bf8636802f 0x126c22740db8656 0x24fc24581b10217 0x211c06d891f02de)) (q (w 0x26fc195868f13d6 0x286c4af800712ee 0x4e600688fd1352 0x822130c00d16d1) (w 0x1a3c27f84870d66 0x226444b8a83145e 0x366c47e81390d62 0x49c2394139801a))) (q (q (w 0x39448f816d06fe 0x387c29e8c7b0352 0xcc44af85570ac6 0x70438e42099352) (w 0x26fc10489eb108e 0x8264d4833112be 0x390415886131429 0xd6c1af82a714aa)) (q (w 0xe2428a897d07d2 0x211403a80af0232 0x67c3f780d501a2 0x247c45189911382) (w 0x14ec35580e50d4a 0x163470f853d0b1e 0x147c35485890abe 0x4e410489a90662))))) (q (q (w 0x3400389771436 0xa8405a42799b36 0x2d622d805109ae 0xa8604583d30b05) (w 0x2cac3c28a6b13b5 0xd8405f80470df2 0x24fc48f856d0a82 0x14cc2ab81ab036e)) (q (w 0x1f2c13c89eb0a3e 0x28bc44c8a831146 0x9844c886b1112e 0x25dc50d81390412) (w 0xa966cd800d000e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,991273),(6,1148487182333067359),(7,119860593524869),(9,860288145685758111),(10,138553096519884),(11,42206721248010246976263757704492286006),(12,119860593524883),(13,841837311788518589174104309790),(17,8377363111926096849801784871673862),(20,6789194545579406041221),(21,8560118009301034123397),(22,7969880750134456926341),(25,762603102947862041928107343876),(26,70126110225834137407889544),(34,477901681466873220910678270105),(35,465562776384909306870846838055171338444831),(36,945894393597824541485708328998),(37,7969822193993922060423),(39,33249260523574189116170278),(46,1387137825308483613),(50,55616823422432118175875205),(56,93091199090315190665027590),(57,564565947583156974830799167623),(60,69823878703367138647023751),(62,539803519761609985081052635269),(68,70125113957525223174709287),(79,5801031618344750597251546052960260),(80,47522051017484428797194651566868766737),(81,6936846557963887469720368155164676),(87,7010591510957722378375),(88,18791800857),(90,2509127872200584590782962731572205651737247879),(92,14093889002892771729467),(93,27038962370325525408277374165328610927216661938180),(95,21270102366591187856058542824991481885),(100,238047623069715),(109,633901772974109454557689168029),(118,347119587237805747220371113660322533351576),(119,69825498456119),(122,1261043631738003464),(126,22951305223),(128,62642425147446526674536933458467602460),(130,347130055658815803393863585041862202990745),(131,102762605809383803833663516),(133,5192923314532350520866966590455967),(142,20937491106743614484343124846683668484),(143,139654889455711),(144,262466865186095392525568417819),(149,999920078253432979),(154,544759509646406076895413289100),(156,5608377718488320172086),(159,3394507187324715245580),(162,544993832719417369),(163,106390195064589518612693065),(164,2821343744180241810753128682455294829202047109),(171,2398324456702026702877),(173,722991138786707769473682939908),(174,31243389046602872555608262681039167460443188289565),(178,122607224676495),(179,1319612968828518444),(180,349852646556287192490701929761965796819079),(183,66522534092825),(187,3481957),(189,576514084925857821),(208,76169078801650733361201182),(211,1153061707440382111),(226,421971238626475815890386589443662727397380),(227,10847144907794660253702),(228,869295895434485913),(229,11275534457),(233,12839366273099119558684),(234,846783027205854541740815564804),(237,77380144655275139924230303),(240,10773348923201055662084),(243,1085493417432424617),(245,8449478083853298245780),(246,1026919682631073957),(247,1950086128522731539),(248,1026919682362613892),(249,1026919682631049348),(253,9408974508407926480960),(259,10846928735012546469894),(260,5152358488070163840012124630286390),(261,10847144912193109417990),(266,77075810221999786654433334),(269,819750800968704134),(270,1035923583082487942),(272,207261633257479),(273,3456788386828373837507289138230258900228161540),(274,17614096554156082341916899035880407044),(279,279807396018245097444260397102),(280,38690312250164139675861062),(281,1035925232752582793),(282,38690312250164139675861065),(283,69218382694824703269855284),(284,68009493773203470409785497),(285,11363649245956354228265),(286,2292187139941694766760776815820844),(287,126044094074986223182127152),(289,9445800424966601416864),(294,7646780413506656088200310468149278),(295,1806001728584532012),(296,864795044384989340),(298,66497856775239681491280019),(299,1783483733065326668),(300,68010268698594047796912273),(301,4888617845835191006764427119952031),(302,102266259734690),(304,815220809907650655),(305,22952026143),(308,828762948092739719),(316,4649124500410345447478),(317,6641512480206366367796),(321,1387164214258737193),(322,186933890023624),(323,1139540463197888669),(326,3894678256918597267293917615292480),(328,124825649438156246720233486),(330,105015844151461),(331,1012754951932288202596665245724),(334,67102172214685994126139542),(335,131404995559591),(336,42540184490400456168240418880163618966),(338,5940419111815092101174),(340,14905446628855839596585),(341,8892344063958235553945),(342,623976489596816456219661762600),(345,1193512179262144556),(347,14610330271413866733609),(348,631417429234169230792559165597),(354,1643872141999194156),(358,1085473625552068770),(363,10920688686960572833809),(366,169337474687026),(369,15053115179580162523212),(370,27985223753),(372,1080969475564830864),(373,139653010940062),(379,13503521126143398363182),(381,15237560097918792671269),(390,2801887),(395,1121523314164293758),(402,76169447894176891979350046),(403,101717107974265),(404,12581832519969166606409),(420,32040076413534073967443996),(423,1837537925454864445),(425,316951037621289723150257864752),(426,4697882649),(436,1135030815786934473),(438,631425891714906540893229228086),(441,1139514621251829917),(448,3481969),(450,38688024574643933399998493),(451,1135011022027219100),(454,14610298723676822274079),(464,14093889002891697938463),(468,14646899455855209553926),(469,311992928795602618697247981598),(472,869299742987010207),(473,1148524020670759074),(477,65289115531152180200521864),(487,170437120548917),(509,633902376256405123706484179104),(516,77379554463061318557016224),(517,896305396087570564),(529,125358017388676),(534,7464243680949937319617660530851868),(540,113263121064070),(541,126457663250566),(544,6937277362911095094437766213705753),(545,911162558709727147213654982665),(552,1148524018791555126),(562,238048428613685),(563,1567311500640231452),(565,345756961577191683164465575966218123640856),(566,1837526928123871308),(570,932334193106534532),(572,3914970575181383483416618820960415),(574,1148557008301383839),(576,8892344073304956797065),(582,70126110225834137407783044),(585,594282856124500891624589729940),(588,846783027168961053593396903942),(594,1860056472676327497),(596,77380439978843246813446296),(598,9445746396616225054880),(600,67103094659984316997820566),(604,125359158239381),(605,77380587570808034231074973),(606,71939277553794800009076881),(608,1477234009393668164),(609,572010484359241760),(611,262472003748162185987759652908),(612,12987084350772744921120),(618,18777495598732707710880014604138061868),(621,633900261816965561000775581841),(631,14905446628856040955950),(633,39881383643391652943156546327947608200),(634,262474118076930293647676858374),(637,3579091739247529984032),(642,66524815810585),(651,1544795152240623686),(652,693321384293004650107967692825),(658,67798092028711659455418278584670265392),(659,77379554490087314501664913),(662,9445746396066468855963),(667,14905541226988472623148),(671,197366498385958),(685,12147949592),(686,12215296054),(705,68009493773195772754575508),(706,1837526928593756238),(719,1842160270995243012),(734,4650245793470139059093920210943094622303723526),(735,70376865193991),(740,8195039304755601077921806696325164),(741,1603336998922854436),(742,9335137994714465509540),(752,14093889002893577035807),(753,1148557009173881022),(757,1044962120566096006),(758,1603468391099416653),(759,15033868384),(761,2801863),(762,77078355922229801415622816),(769,1022660578643487147123047915570),(770,3911115107729827995666),(782,186923755470925),(787,8296352363509676212887246701010948),(792,1148557008100139191),(793,1639370194458083372),(795,633883637721715641268915421344),(796,77380587593335931865243849),(799,1080994217999302828),(807,38387490413869084560539692),(808,869295344739147911),(809,1261061224729354257),(813,9445881516149314142367),(817,1144046262788341934),(818,1080995317645164718),(819,1144046262788145326),(822,70125999477814051338330248),(824,314473343895694592328635580441),(827,128453091209504457738551344),(831,633898146713357608616604434592),(835,186923755511885),(838,544988887601881113),(845,237502699683890),(854,5030592233553011100300846631223336),(857,22952009807),(864,7261835529744121302002566739337252),(865,1819523526945357882),(869,1540393803033378823),(877,16912916580),(879,12886384704),(884,115457101795693092269703230),(886,61147063971741439635919211535813689420),(903,55616823417928518548480145),(909,1148554809076883646),(910,633901771793477301443631530144),(911,9297983256004196974724),(913,141303955308656),(914,32644723813277031559643172),(915,1121527164670107745),(923,138551888355397),(926,12147302469),(927,213856219611140),(928,12619104324229381521433),(929,216055242866692),(930,218254266122244),(931,89767428043307229095829545),(932,227052506791955),(933,222652312633348),(934,224851335888900),(936,3416156),(937,11363649248705133223965),(938,3514653),(939,11843386218203490943024),(940,2941225),(941,21761550277852453192908804),(943,32038895677780574146494492),(944,2416905),(945,3350793),(946,833231906056503320),(948,229251530047507),(950,1751958533056086060),(951,1769972931565568044),(954,4722659250934311551001),(956,3514649),(957,3547417),(958,3186971),(959,3219739),(961,3350811),(962,9371923354684687646792),(963,833250047998459944),(966,3547423),(969,3219749),(970,15369404468),(971,3350821),(973,3252519),(975,3350823),(978,2548009),(979,70377267453983),(981,3547433),(982,1751958535203831884),(983,1769972933713313868),(984,1783483730447679532),(985,1806001730732277836),(986,1819512527466643500),(987,1842030525603495980),(988,1824016129241759820),(993,2531609),(994,19647332235247981995261984),(997,3547445),(998,576514083986341917),(1002,3547447),(1004,1387164214929825837),(1006,945824880326154566981942403105),(1007,5030552625516973389041000359534712),(1009,224307217989731),(1012,316951037510537185169835950112),(1015,3547457),(1018,262473514794756239832910438404),(1019,2150183035012585311505202387582980),(1021,76473450434699699231654041),(1022,72846082639502610793832601),(1023,3318087),(1024,8892344063958369771673),(1026,109412614594610),(1027,72846304040972138493558980),(1028,3481929),(1029,3514697),(1030,594283460661206683532781674646),(1031,229256362475570),(1032,1783483732595425356),(1033,1801509128435875898),(1035,3318097),(1036,3318109),(1037,1148544913472086175),(1040,1148524020133732502),(1042,12581255954760372453408),(1043,8006598580850152505374),(1045,3514709),(1049,3449175),(1051,3514711),(1056,138548264091780),(1059,1157564200911634496),(1061,819735405523927094),(1064,138549069095007),(1066,3514721),(1067,2150190460838805019490860472279079),(1069,1008886589873487968),(1071,7010586999661312336025),(1073,3416421),(1074,7969822190145161576581),(1076,65289410679057909577621637),(1078,3137895),(1079,3481959),(1081,38689205319400780829237256),(1083,77380661429843023222284383),(1086,77078355922229802355146912),(1091,77378373745326614956466321),(1092,3023201),(1093,9187564043226247266488),(1096,13135468948546837192745),(1101,12618050377460757340178),(1102,316946806270231605255644512294),(1106,279256165937225778),(1107,13134568224770857803817),(1108,63477898356985088577035623383708786782),(1109,8892371098750474723463),(1110,1134992872366907445),(1111,106390194929471082820001809),(1112,3137893),(1113,762603102947862041928107630598),(1122,1117012568181407864),(1126,9150409303414520447096),(1129,869295895434592406),(1140,10921593997897654149137),(1157,1396151622304153631),(1158,2150158270771006113739878013771822),(1163,27716837426),(1173,711649014467035166),(1179,1013398437112299536),(1193,1387144422915153961),(1195,77378373754336013704224921),(1197,62870599741582824055120008),(1203,188570405363762),(1207,519972726879255022190654491360937594175532),(1220,4103651570837539401708459397597514209157972081),(1226,38690090632497087360794653),(1232,901327954361401350216898486313),(1237,991300),(1240,140754602934335),(1243,77378373745326616365760671),(1250,626466574553583014687113920536),(1251,1116972980930379896),(1252,1824016129577287711),(1253,1144014365272825887),(1254,977365239832772680),(1257,5192928284428129117191315299475606),(1271,14093889002891697954875),(1272,869298643609600157),(1283,633883637574137181230851162269),(1287,77380587593328782958895257),(1294,9408663730892821413952),(1295,1387144422915194909),(1296,188023401332809),(1297,188023401357391),(1298,2892057),(1300,8191075032088595030158),(1301,13171551791510713106480),(1302,169328817659957),(1303,3383639),(1304,2810185),(1305,3383607),(1306,279253417023766553),(1307,633898145016036472503902929055),(1308,1396151622304178207),(1310,115457101795693092269465662),(1311,6308495385),(1312,170428463505461),(1313,3383679),(1314,576530577600528439),(1315,576530575452987423),(1316,869283249036984350),(1317,1067452075250319412),(1318,1482872),(1319,141303955062848),(1320,1134995623226376222),(1321,68010047175512486482985096),(1322,32039854985043497118449708),(1324,977347096280104984),(1325,2039860),(1326,12080578612),(1327,463926293265350729),(1328,9150310206077084893214),(1329,22884892742),(1330,188029844054113),(1331,4381456082570165067537778129305630),(1332,141304358969408),(1334,12655042948649678766160),(1335,4722938493354742628384),(1336,2809924),(1337,1639370194458222636),(1338,141295700869184),(1339,2941271),(1340,292766964819337247),(1341,1148557009375518910),(1342,9408668240539762811030),(1343,9445854480807251869865),(1344,1148519072331456662),(1345,3416405),(1346,2892117),(1347,833250047998476328),(1348,833201119059836952),(1349,1044962120432017577),(1350,11843386209406458396704),(1351,11400664334043095466032),(1352,115457138711704185023766583),(1353,571988146213632262875227684999),(1354,9335169515514481582200),(1355,12148080761),(1356,12544236369668858757124),(1357,1121528813467541688),(1358,869296994543542434),(1359,77380144655277889508679840),(1360,67101249760377172994998414),(1361,109409930584156),(1362,77380144799410671112683673),(1364,169328482099236),(1365,59152937987187786304390413185527955492),(1366,1661888742552256582),(1367,16979525684),(1369,4464621008333893271569),(1370,13134545706772720951337),(1375,833250047327371304),(1377,127558852092039),(1378,3416373),(1379,833250050884157480),(1380,833258850064728118),(1381,9445872508949925167261),(1382,2793781),(1383,187470289715236),(1384,37386952523812),(1385,37387086766116),(1386,1535786853340037188),(1387,55531914428452),(1388,12581255972354706243616),(1389,1148522920622260386),(1390,316946805937996533502375698464),(1391,6641553030194527731764),(1394,1044936279962443912),(1395,1153060605445120093),(1397,1860015785242763283),(1399,8590925916),(1401,8590925892),(1402,3383655),(1403,14093889002891899527230),(1404,9445746394416664543325),(1405,77380661308242536426627225),(1407,1040432681274646678),(1408,77077913371508819166044296),(1409,1860047126156558406),(1410,633902378027315072781677568160),(1411,3383390),(1412,2891870),(1413,15348844131025599348809),(1415,126457663250583),(1416,77380587377133459179020441),(1417,65289410566464070132859025),(1418,7121289990348647751840),(1419,2793769),(1420,2531625),(1421,65288783422205409042309253),(1422,1445681871416770568),(1423,3137879),(1424,77380144655275140729553056),(1426,316941969976531219095985848328),(1427,5192923328738667914020240177209492),(1428,262474420308376188456381071364),(1430,188025011970118),(1431,238047824592932),(1432,15033172020),(1433,414375151082700808),(1434,1396149973036736550),(1435,62871706505693199774892168),(1436,13134536697924198768681),(1437,315286062467792934),(1438,10920927384338698674214),(1439,11437553318590417379366),(1440,22817808413),(1441,633898145016018457555637633181),(1442,1026930679088717888),(1443,12581255972354840559648),(1444,9445602264932790042685),(1445,38688024583653881635291168),(1446,68009493773195773224362132),(1447,51680737902630),(1448,4722659249833994616857),(1449,2695465),(1450,77378373727300121617735825),(1451,106390158108042180115562513),(1452,186923755470921),(1453,9445602263833815408807),(1454,633898145016036472505312231584),(1455,38486598393892),(1456,9445818464107210014801),(1457,67102393593621030745907350),(1458,139654956302388),(1459,1026930678283411508),(1461,34155733401264832295206937),(1462,1612349146651181129),(1463,633893309312739995191319216287),(1464,316946806196395083316181991456),(1465,1477236208484032582),(1466,141304358969456),(1467,999920078253449373),(1468,89464680070542517336350758),(1469,3416132),(1470,2150158270771006113740977525415980),(1471,14093889002891697963059),(1472,2695236),(1473,15237587135461690187831),(1474,66497856775238581375606917),(1475,22884327432),(1477,16710443045),(1478,3481897),(1479,1771072098454196133896),(1480,22884384793),(1481,51681744388121),(1482,6174277657),(1483,1585336894332870685),(1484,38486598369318),(1485,1387212592636117028),(1486,5192910949640395843681497596010648),(1487,56631627423780),(1489,945879282025079356971152801845),(1490,1148548761762848927),(1491,1157562006184059030),(1492,1139516821281816738),(1493,4722803383715915939872),(1494,4722803376018663145503),(1495,9187383865151929393300),(1496,1148519072331456665),(1497,14130782483343609790512),(1498,75263048623324056102576276),(1499,77380144799411770624311449),(1500,1121500773102117017),(1502,945894393560854486646461612094),(1503,1540300898461884447),(1504,77380661294708645384437919),(1505,115457138711704186299146334),(1507,9445746394416664543327),(1508,628942455813101224312129699972),(1509,86871620378757),(1510,66497856833787026402869393),(1512,5192891141994123632034088530215056),(1513,22817841225),(1514,1144050652847792159),(1515,770140),(1516,38387195256937462955900969),(1518,9408668240540165488790),(1519,1153061707440439455),(1521,60480052314150),(1522,109413756493959),(1524,1544774809060671496),(1525,633883637721715641268445642897),(1526,76473450290564718738555040),(1527,77380587521266241387438240),(1528,9445881505702342918306),(1532,9445881514498435940514),(1533,1013429776953188487),(1534,1040432681274695839),(1535,70125667467947571359719569),(1536,991326),(1537,8590925918),(1539,855787295844065437),(1540,3137630),(1542,9297875169613139984516),(1543,12101573059248096681992),(1545,72846082535909922618753184),(1546,12101424440460393652241),(1548,111225898279994890608189481),(1549,1040432681274491015),(1551,14093889002893576904751),(1552,770116),(1553,6778765385),(1554,1612349146651205670),(1555,100066162565253),(1558,101167352037439),(1559,77378373727311667563593878),(1562,1612345298226061350),(1563,4722938507098839326751),(1566,572019281995833382),(1567,1135039057156775977),(1568,12101573072442572177416),(1569,6494006103054195196039),(1571,316951037621258201802096492582),(1572,69827109462047),(1573,9445746394413442785373),(1576,12618545838299545108616),(1578,1144052859924390009),(1579,138553767559237),(1581,13577880068937499902000),(1582,1333157302144147492),(1583,22952861790),(1584,108203546837467422882455593),(1585,15053052129185513554001),(1587,1387164214124494853),(1588,1657395039200698416),(1589,3023129),(1590,9150454357554480742416),(1591,4021840617514677665836),(1592,170428463505427),(1593,869295895434485910),(1594,15385134056558467522610),(1596,15385134052158273372197),(1598,2891868),(1599,576514084926357536),(1602,3992170989362809710471791451314379272255111269),(1603,115457138711697588155244575),(1604,911162558709686618665165127717),(1608,74959193782878819228614776),(1609,62871559003799854209179781),(1611,13208440776058035019846),(1612,58337607596435821894566047),(1613,51177428020752459749913283023105130549),(1614,14093889002891697856559),(1615,4132561614353581309996),(1617,277330608654923736974124187664),(1619,454914145268604936),(1620,1153061707239055519),(1621,1153061708514517214),(1622,195720251220004),(1627,8120434713),(1628,1720445434923409502),(1629,1482859),(1632,614085966120610051017088876692),(1635,106115557138606),(1638,1148557008100139167),(1640,1085495069048758447),(1641,316932297389238548562901729288),(1643,519972726879255022191171031727895904370732),(1644,1117012568180719693),(1646,9150670547930928717944),(1647,15348127970173423058976),(1648,38690311993429820636045360),(1649,8560329690579020873862),(1650,8560262142083443769477),(1651,70126110225837986101665990),(1653,1135039056150536257),(1654,1135039060378656865),(1655,1080995317645164735),(1656,1720445434923434075),(1657,74961444515344891086233720),(1658,11437445232199360462895),(1659,869295895434617001),(1660,140204444623079),(1661,98966516703367),(1662,9187564043775398912184),(1663,77379554463060768935116959),(1664,557139212270719285252192338054),(1665,126458804101254),(1666,65289410679069454651039877),(1667,12148080680),(1669,262474420123940274566078980100),(1670,5192923328738372621993826374189200),(1672,9445746397715736297565),(1674,227052842532902),(1675,7969822202789545279623),(1676,27985190941),(1677,6510329885),(1678,111225898279994891748900881),(1679,65288783381672462371586183),(1681,115457138711699237825658942),(1682,995365892903387168),(1683,8560194582591139020881),(1685,68623991745296475396497139308222201900),(1686,4503205020737253030085446568378502),(1687,53199193144132843315724369),(1688,576514083986612253),(1689,12987084341975510949919),(1690,1121496924274548889),(1691,55616491367525793297211525),(1692,9408879915221015519407),(1694,1121527164602982497),(1695,495452590437023814),(1697,77380144848956865694474416),(1698,59380406698052),(1699,111225898279995990119817233),(1700,1603340847884836900),(1701,77380144799411771631280288),(1704,115457138711703636341669943),(1705,153938137980953),(1706,1121523316177100897),(1707,37387422310450),(1710,77077913344508114605703313),(1712,1071984270166843593),(1713,1148545463832142025),(1715,8302034753247350358097),(1718,65289115463598185789964436),(1720,292764215905869849),(1721,544758906216522944908151144581),(1722,3726683693039764258852),(1724,549493034635927602),(1725,75263602133731558665928852),(1726,96718788228421267012976657),(1727,1121523865665151129),(1729,77380661308242536426627217),(1730,96718788372538105765691423),(1731,77379554490089514531528857),(1732,2695238),(1733,1121523315305422983),(1734,77379554490089514531545245),(1736,103372603323447410662047814),(1737,76472860125378542650794137),(1739,68010194893607205894095007),(1740,22952271969),(1741,991324),(1742,1148541614803345562),(1743,1396185707835744309),(1744,111225898279995990119817257),(1746,65289410570967669760229511),(1747,1040432130579177622),(1749,70126220762173494038659208),(1750,65289410679070554162667655),(1753,65289410679062857581273238),(1754,68009493773195773224362134),(1755,14647174191377277050886),(1758,1540300898462081103),(1759,1139543210634780829),(1761,314468809833471633321831620652),(1762,9445854480807251861673),(1763,9335137998564367016093),(1765,2531420),(1766,153933708501017),(1768,1040457421293019305),(1771,2547806),(1772,51681207705653),(1773,1032480077838476149360834330674),(1776,10920711208807335788549),(1779,22952271903),(1782,72846082459332233862955144),(1783,101167351906367),(1784,1261030437799796753),(1785,77380587593332632860598448),(1786,1261023840260202504),(1788,1148557009174143198),(1790,58337681405931214381326496),(1791,187470759501860),(1792,77379554481080115246923921),(1793,633900262407274883261901570200),(1794,34896786080281556538212538895909248156936129527812),(1795,1612349146651205705),(1796,22951829511),(1797,9408979018054733668509),(1799,70124486763719268796407943),(1800,1080994217999343788),(1801,311992929976338370547801489438),(1802,628911624662493794067850821662),(1803,22952075337),(1804,111225861422538290866479152),(1805,170427993604115),(1808,9408884439712303276198),(1811,8264857501485405077600),(1812,77380144799411770892746909),(1813,7121267464103569645718),(1814,77380661308244735383117984),(1815,1148544911525994665),(1816,15385971725539402489897),(1818,7464243680950084911581899065507916),(1820,38387305910391852656607276),(1821,169328817692725),(1824,70124486763723117422649479),(1825,123315156444609938589335584),(1826,9150292209824074612856),(1827,4685909879624235917343),(1828,30829305680793252013326340),(1829,1135008822264774680),(1830,1071983720276615337),(1832,65288783422203759506407569),(1833,16913473636),(1835,2596462900193605425565408629866544),(1836,111225898279995991260733488),(1837,70375254482976),(1838,41210449325424029869817061098728341624),(1839,22952075271),(1840,32039854985043494433767428),(1841,3448926),(1842,1387164214124494889),(1844,70376865177673),(1845,51681408835609),(1853,10920927384338698674184),(1858,262474119257666047147497807878),(1862,7969822190145161552008),(1866,11437445230550093045801),(1870,29058342920),(1872,104465954168871),(1876,8486358059002946240680),(1879,8523817057),(1881,69827109331038)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1652298 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11c37c87850b5d 0x11e2a08361017e 0x121c48f824d002d 0xcc428f8e150a82) (w 0x11c08340179352 0x147c2998557002e 0x228c3e5827913d6 0x225c51788991506)) (q (w 0x82413089910d62 0x1c4bb8a1b0272 0x1acc1528d9b001a 0x5e3588897145e) (w 0x34003814511f9 0xa5c5b24047802e 0x14ec2c286ab04ae 0x158c2af858d0a7a))) (q (q (w 0x3450d8d9b0a3e 0x10943fe40bf802e 0x574284878513b6 0x28543ea8a83145e) (w 0x2acc4518899112e 0x236c2b689cb0d62 0x6fc4df893f123e 0x5cc0e081ab036e)) (q (w 0xc2c00389771b36 0x2fc4f58047002e 0xb742004107801a 0xe244df8847067e) (w 0x4e61768a411216 0x28dc287848f09ed 0x364c2d888870da6 0x26fc4238359067e)))) (q (q (q (w 0x6c50f849705fe 0x2a0c09c893f0202 0x228c44c87d50f96 0x9844c886b105da) (w 0x11c05f89eb020e 0x25dc4af8a1b002e 0x155c6cd8533001a 0xcdc4c9400d800e)) (q (w 0x38bc3324017864e 0x25e4195897a8037 0xb3c0764017802e 0x11e1dc83ff058e) (w 0x1bba006c00d1801 0x2fe21d84b3096a 0x1bcc37884b70b01 0x19f432e84ba81db))) (q (q (w 0x92413986d28203 0x1c4430982d30c76 0x134300843a820f 0x15dc2d1845b08c6) (w 0x576352895c8273 0x269a104c50f14a5 0x1834708424d8e3e 0x22c287845f08b6)) (q (w 0x14e430284fe84c3 0x135c33286ee84f3 0x117c22d86010b46 0x7be17881ee852f) (w 0xa961af81dd05f9 0x1bc215ac4cf1a8d 0x7ec1c385770036 0xdb41fd83b9160a))))) (q (q (q (q (w 0x67200dc21508a2 0x36d44ec419d856a 0x9720fdc0f31c96 0x10647304215875e) (w 0x2a605480c0856b 0x2582168c2c31329 0x32169c0071a0e 0x180454542dd9d5e)) (q (w 0xc9e093847885c3 0xd461fe82cf0296 0x6821aec6a514a1 0x24f44d388d301d2) (w 0xc240f181e90d4a 0x331c67b89a683c7 0x156c0a281e306f2 0x3a8461241e3800e))) (q (q (w 0x142402a8e850c86 0x10b4208818901ee 0x2bd41c084ff047e 0x23643bd8a83145e) (w 0x228c44c8897113e 0x1aac57782a705b2 0x284c62a83b71932 0x1a94609893d13ea)) (q (w 0x15ac2b3856f0daa 0x156353855b001a 0xc9401480cb0341 0xdac6638a9d041a) (w 0x15740ae86a500aa 0x78c1ae80071662 0xb4c16e800d0ade 0xa6003855b028a)))) (q (q (q (w 0x5b202ac0070289 0xa436f4145819a 0x42e08586368053 0x1cb40d8805512f2) (w 0x25ec471898f124a 0xb4c01489451302 0xa6006856f05ba 0xc4436e83a50045)) (q (w 0xcdc36f4023861e 0xb4c014801704f6 0x1cb406d40179802 0x1cb40d8810a8053) (w 0x1ab4713892e80ab 0x96c62a8af281b7 0x2d34352811f18ae 0x7ac0e681e901b6))) (q (q (w 0x1b5400386a90612 0x342b0856f1492 0x2a0c39b84fe81b7 0x96c62a86ab1132) (w 0x27a44ae811f169a 0x292436a80db06f2 0x36e00685610ade 0x42e2ae86a50341)) (q (w 0x68600685610bdd 0x1424301843f0dd9 0x104c208874d05ea 0xe043dc846d09fe) (w 0x15044ec8a83145e 0x143c44c8897113e 0x315453386ab15de 0xec03a80e31426)))))) (q (q (q (q (q (w 0x47c48e884104b6 0x159c36a80070d4a 0x15842b78a490ad6 0x36406980d7001a) (w 0x42c0ae81a101b6 0xb4c06d80d301b2 0x15bc00380170f0e 0xec206bc6df001a)) (q (w 0x36e4ab8407059e 0xdf41b78a9d16dd 0x263c085c72d01b6 0x260456f897b124a) (w 0x15842b780d7128a 0x1c3c382d3001a 0x3acc2f740d7802e 0xed410a415d8382))) (q (q (w 0x5c0ae800c8343 0x3acc006415d81ae 0x1be454f8c5483c7 0x1b6a0f4c6a51806) (w 0x7a41bc82ad1846 0x5740f1800d0daa 0xb4c00b800701ae 0x3436a81e883c7)) (q (w 0x83c03a824083d3 0xc1c4ae8841153a 0x7a41bc836b198e 0x5740f180d301b2) (w 0x1c00b878705a6 0x2b7a0aec6df01ae 0x3acc4c041e39d66 0x292c303868a83d3)))) (q (q (q (w 0x320f5c98b1306 0x7a60ae80d703d2 0x2ea4151841103d5 0x13fc203840512fe) (w 0x14cc54182db0ff6 0x31245eb88311316 0x42c39689250a0e 0x25ec0f1898f03d2)) (q (w 0x1e1c06b815d128a 0x3400382d3002e 0x35e2878dac802f 0x13e413c82bb0859) (w 0x220420b843305ee 0x1ebc3a1876f0ffe 0x71c3cc879d0f3e 0x174c14582f30082))) (q (q (w 0x14246a8830f0626 0x71e2878da482bb 0x78e00686ff1805 0x110400384190c4d) (w 0x7ae208874083d3 0x11b4451877b03d1 0x2a0c27f8aef090e 0x28bc2b585671132)) (q (w 0x3437f86ab112e 0x156c27f81eb03d3 0x226454188a30ef6 0x1bfc3558897145e) (w 0x5720f5c00d002e 0x28bc44c8a83000e 0x227c1c088971486 0x31c42b585670ac2))))) (q (q (q (q (w 0x1aac45187d5072a 0x11aa0aec00d0dfe 0x2a0c36a84ff0e7a 0x5c37f86ab1132) (w 0x7ac079800d0ac2 0x2a0c39e84fe841f 0x85637f86ab1132 0x7ee4f481ab03f5)) (q (w 0x7ea104c08b0411 0x18ca12dc0e50d4a 0xf9c70c8c9706c6 0x2d41618933084a) (w 0x24dc49c838915fe 0x8440738173037e 0x22c6d682ab015e 0x24bc49688271256))) (q (q (w 0x2d619d86ff04b6 0x6ac045850f1a3d 0x266449389971096 0x21e41a48215016a) (w 0x13fc20684870f72 0x83c06980d915de 0x226454188a30fde 0x227c1c0889715ea)) (q (w 0x158400b86ff0d56 0x342b585670ade 0x5740f58a970676 0x5c37f8c03002e) (w 0x16dc2f640b5801a 0xd22069c8631506 0x3662178bc30d7a 0x3400b86ff15e5)))) (q (q (q (w 0x36d43ca8b6683d7 0x2afc2b089810356 0x15bc492897901ca 0x2d40038961001a) (w 0x8dc284420f83d6 0x238c0f4843d16ce 0x225c51781eb041e 0x3400b86ff0d56)) (q (w 0x2d44bc800712c2 0x3400b86ff1806 0x2d40ae81e2816b 0x29245f64017802e) (w 0x24844948939016b 0x27144fa415d927a 0x27fc4a7805483c7 0xcc46d381e99366))) (q (q (w 0x27920f5c0e50dfe 0x26bc4a589e9016a 0x2a1c0858992816b 0x10a457f81e8841f) (w 0x1540e78e2a8423 0x1bec05a41cf851a 0xa340ed89d4842b 0x96e04981f2846f)) (q (w 0x9e647d805511cd 0x9ee39484dd0b61 0xa2e0098b6304b9 0x28bc50f82f11135) (w 0x1aac45188970f96 0x342b380170dfe 0x1cd439489bc851b 0x33ec0098d2c8547))))))) (q (q (q (q (q (q (w 0x1124029811115ca 0x16c425f84dd09e2 0xa7430381e70546 0xab619881ab01ca) (w 0xb4e4aa80551371 0x8440f182ad1426 0x3940d5833101e6 0x10a46e881e883c7)) (q (w 0x84628481e9884a 0x2d1462b894d00a9 0x26e40f3825c855b 0x217c71583c11292) (w 0x1b5c0f585db03ea 0x202c57a88a10d56 0x39414e81e31006 0xcc40f485570356))) (q (q (w 0x225c517821083c7 0xab40f186fb0d56 0x10441a48137051a 0x10342b0801705f2) (w 0x15ac2b384870a66 0x3946da89ab001a 0x273a0f1c3310356 0x9457f87450b7e)) (q (w 0x1f2c50f830505e2 0x1bfc1b086ab1146 0x121c4088017001a 0x78c0fd8349039e) (w 0x15840d580e51b6a 0x26ac2b584870662 0x24ca0e7c00d0ace 0x142470b84251ba2)))) (q (q (q (w 0x1bec3558897145e 0x1044146893102ba 0x121c2b583490662 0x342b785610ace) (w 0x7a660f83e283c7 0x7ae3ec85371c72 0x1a5c17780250fea 0x1f2c5218a1f060a)) (q (w 0x1aac45188970fde 0x24e449486fb06c2 0x24b441382ab1b26 0x73c1a4893d03c6) (w 0x5c29984870f72 0x159c2b785610aae 0x26ac206800d0ad6 0x7342e6895c839f))) (q (q (w 0x734009831e839b 0x736072833103ce 0xab40e682d318a9 0x104457786ff0df6) (w 0x3946da840d0daa 0x26ac0e781ab0662 0x1bec11b41cd801a 0x73457786f90dfe)) (q (w 0x15840d580e51b6a 0x7360e78331001a 0x2bbc37f86fb02b9 0x15bc2b081cf039a) (w 0x3720aec331001a 0x29241db807f028a 0x14544d78a671ada 0x1c354843d051a))))) (q (q (q (q (w 0xcc42ab801705f2 0x15842b7892f01ca 0x277a0a2c137001a 0x9457f874d0b7e) (w 0xd8450f830505e2 0x7420d41cd88da 0x277c42d8643184a 0x5b40fa8213019a)) (q (w 0x2d44d783b71c56 0x225c3e58af5039a 0x1fcc00686ab1146 0xcc46608cfb0f5a) (w 0x4dc354892f01ca 0x85205ac01705f2 0x7344d741cf8dfe 0xd240a280b50352))) (q (q (w 0x159c2ab8017090e 0x1f2c49780e50ad6 0xcc40e786ab1146 0x2bbc00685610ade) (w 0x1584198815d039e 0x2d64d5800d0ade 0x268c465818f05a1 0xa344cb82ab04b2)) (q (w 0x10342ab80170dfe 0x26642b789270356 0x15ac1a48533016a 0x15844d58567090e) (w 0x251c1074145801a 0x514577415d8356 0x26644d3815d0dfe 0x158400380b5124e)))) (q (q (q (w 0x106a05ac00d0ade 0x1a5c177802503d6 0x1f2c5218a1f060a 0x1aac45188970fde) (w 0x5c37f828d06c2 0x121c3d687f30f72 0x51600685670ad6 0x1d020aec8df04f1)) (q (w 0x342b080070ce2 0x226454188a30ef6 0x7363588897145e 0x23b446e8a8902b9) (w 0x121c1a48145039a 0x159c2b78561000e 0x2d44d5800d0ad6 0x121c1a4415d9b36))) (q (q (w 0x5740e688e4839f 0x2ea420040b5816a 0x259414e83b70e5a 0x3940d58941150e) (w 0x5141a4415d92c6 0x15ac2b38561090e 0xdcc0a74145801a 0x5740a284fc839b)) (q (w 0x1ac444c8a8312ea 0x2d40e5896b1246 0x155c2b0856f1356 0x140a05ac00d000e) (w 0x2d4600414597d2 0x5162148144816b 0xdcc6f982990c71 0x294415181da82bb)))))) (q (q (q (q (q (w 0x72e2c48a13127a 0x383c72083c10529 0x1e6c40841db815e 0x39a43f141e3840e) (w 0xc3c3cf86dd101e 0x142417684290046 0x1f5444c8221000e 0x1ac444b8a2f1146)) (q (w 0x79e0068017016a 0x1ffc40785d10865 0xc44187879d0dba 0x79c284856b0046) (w 0x88444c88a30faa 0x28bc003800d05da 0x2d400b86b1112e 0x1b6418740239802))) (q (q (w 0x1ac445187d505da 0x3401180b5002e 0x261c65d800d9802 0x175c4fc4017801a) (w 0x188c31081f50426 0x27b420885c48047 0x187c5b689f91ba2 0x344b686230c42)) (q (w 0x28bc43185f3000e 0x226440782ed133e 0x2bd400b86230c4a 0x3435580b5912e) (w 0x283438985aa83cf 0x24d4339856f097e 0xaac28782391402 0x7ae2ab86210c3e)))) (q (q (q (w 0x11f45068c2d0dc5 0x7ac4798505126a 0xe0452186210c4a 0x2bd44cf8023113e) (w 0x10344b686ab112e 0x24d41e5831c83f7 0x81e2b08563141a 0x15448a816f1269)) (q (w 0x23cc0fd89b50052 0x103410389e103d6 0x254457784ff0a66 0x25b457a80231412) (w 0x203c176899f000e 0x227c1c086230c4a 0x1aac44c8a83112e 0x340f389d1002e))) (q (q (w 0x2d400640239806 0x189c42184668053 0x3ec65b80210316 0x28bc451877b0052) (w 0x2a0c27f8d9b112e 0xcac4da8ac711e6 0x203c176899f0046 0x2264003896d0c46)) (q (w 0x3431280170d56 0x2b1c4798d9b0d1a 0x203c17680070046 0x188c31286ab1132) (w 0x8e601800d002e 0xa62a781b70209 0x18dc50382c713e1 0x245c44b40b5836a))))) (q (q (q (q (w 0x27420b7c2ed0d62 0x2db4479840d0556 0x2bd44fc850509fe 0x225c65589351506) (w 0x28044f08ca91132 0x1c243858a0d0d62 0x25b431186210dfe 0x267c01186f9000e)) (q (w 0x79e006801702de 0x278449a80551411 0x7ae4a885610ade 0x7ac50686311411) (w 0x25b42ab81e7136a 0x5c0b7899f000e 0x27820f5cc01001a 0x79c49a8a0d0af6))) (q (q (w 0x26d428286ff0e16 0x7ac563832b11e6 0x5c011816f133e 0x1e003800d12da) (w 0x3607281ab0229 0x5e07580e9138d 0x8e70b8a771869 0x29720b7c5ff0bd5)) (q (w 0x29fa0f3c007149a 0x144408a41eb8a1a 0x222433c41fb836e 0x38434e8840840f) (w 0xca45ac420f81ce 0x2e5c29e8c7c8423 0x88613489c6842b 0x150420a808f027d)))) (q (q (q (w 0x21bc45d8048811f 0x36ca09fc835106e 0x97c52a42378a26 0x37c07189c684d3) (w 0xa3632c85e684f3 0x137414cc5471189 0xa8e2d985af1c52 0x3092156cb8709fd)) (q (w 0x14c22342d190da 0xb765c884fe85a7 0x31fa179c2d911ad 0x16d217ac563030e) (w 0x10541a442f789e2 0x9ee2bc827a860f 0x2e52097c12f1a01 0xc2647c891b0316))) (q (q (w 0xc4e5ac84cb15b1 0x1d02192c57d1189 0x1f4c5418779106e 0x14f418443298f9e) (w 0x11c42c343379236 0x180421b80348677 0xd8e30089fc86bb 0xdae308872f0d75)) (q (w 0x21020eaca2303a9 0x118a1b8c07f00ea 0x123423784ab0846 0xdde03a816e86eb) (w 0x2d621c3c66b0889 0x7d412243a5950a 0x381a1d7c053075b 0x19045b043b594ee)))))))) (q (q (q (q (q (q (q (w 0xf1e2148e07088a 0x28f21e6c7cf061d 0x20e21e9ce17163e 0x48c06444139d3a) (w 0x10ce5fd85ac882f 0x75221fc1d10489 0x10bc5d541d5945e 0x175a220c55f098a)) (q (w 0x7ca223c6470402 0x7ce135816f0012 0x2e7c01181d10759 0x9140f982468047) (w 0x151c2a6801883e7 0xeb656a84f884d7 0x2312224c6951555 0x8427f444b8252))) (q (q (w 0x11461ee842c889f 0x119e704842b17d1 0x2f8a235c54f1b19 0x22ec5de44738862) (w 0x140c41a883710de 0x11e6217856b0c9a 0xdaa108c5b70421 0x18ac1d6436b8a22)) (q (w 0x2bd420885b7078e 0x2d6441488091046 0x7042758408875b 0xa62204c2ab1002) (w 0x15fc19242998a9a 0x315c1698022864b 0x20d4404842913ea 0x29fa169c9d91c2e)))) (q (q (q (w 0x14f45ca447b8a26 0x10445388e1688ff 0x125e0728afe8917 0x3a1224dc1df15a5) (w 0x141c284856b007e 0xfe3b9883101f6 0x77c019839903d1 0x20b43e583050fb2)) (q (w 0x13fc5bd87e7116a 0x129e0038a1683d3 0x7a43b9805b01f5 0xb8a02dc41105ca) (w 0xfe01f85070b3e 0x17fc109837703e5 0xbe421e848b13fe 0x24f408f8c3685c7))) (q (q (w 0x286c17189d90472 0xe5445242e3934e 0x286c17182ed06ef 0x47c62f845e85c7) (w 0x315c30a82390116 0x28bc41584ff081a 0x144417f87c10f92 0x12d41bb89a6896b)) (q (w 0x286c0f382e30d2e 0x7ec068837085c7 0xdc60db85110232 0x291c49e80e31819) (w 0xdc410789a7072a 0xb8c45681b71636 0xb8e50d81e70a22 0x2ff42f384350ccd))))) (q (q (q (q (w 0x397a1b8c2131516 0xdde5bd81e91062 0x117c23184ab0875 0xddc25dc40d096b) (w 0x2104041837113fe 0x16c4ec80e901d6 0x47c73543779436 0xb4451e44cf927a)) (q (w 0x2e9c190838903ea 0x27fc1bb82d18c86 0x276430a850d06e2 0x1cbc50986f900b6) (w 0x1c640f384cf1436 0xd2402980f486ef 0x325c212842f08be 0x1854286837113fe))) (q (q (w 0x13fc2f6840d18ae 0x5dc3bc882b09fa 0x1f043e387c915ea 0x1a5c34a86bd05fe) (w 0x133c50d858906ee 0x284c17188fb03ce 0x129c38c86f90e5e 0xdde32085e881eb)) (q (w 0xf644ff86e30426 0x142407c82d3084a 0x17fc3bd8a2f1486 0x13fc4ff882d1046) (w 0x117e4ec8c570916 0x13fc56b82fb1045 0x210404184bb05f7 0x16dc16880e901d6)))) (q (q (q (w 0x284c30a837113fe 0x117c38c8a1b0e5e 0x23ec2678a1b0d6a 0x129c38c86f905c6) (w 0x110a168c1e701ea 0x3ec28482b10c96 0x28bc252838114aa 0x208c414862d0ef6)) (q (w 0x315c27f8d45105a 0xebc612444393b2 0x7443bd8af501f6 0x13fc6ba882d1046) (w 0x34fa1d7c6950d2e 0xfa22fc56b085e 0x208c5418749145e 0xd243c184fd0246))) (q (q (w 0x106420a845f08da 0xdc44ff8643075e 0x1624221843d0c2a 0x23ec0f384cf02a2) (w 0x1a5434b8a1305c6 0xd6c1688a1b0d7a 0x1cbc07a836106be 0x79c25386f90e32)) (q (w 0x28b422884fc81eb 0x62c5628a830702 0x28d452287cf0fa2 0x269c168c3951482) (w 0x79c17188fb01ea 0x1cbc50985890df2 0x3d625387191436 0xd144d382d111f5)))))) (q (q (q (q (q (w 0x286c50980f50666 0x1c642c486f903ce 0x3d64fa84a70e5e 0x1d02168c04d1081) (w 0x1f2451787791056 0x84c0b742e38f82 0x9400f82ac82df 0x1a541e942ad9cc2)) (q (w 0x21bc18d8b6d0712 0x385c61e883503ea 0x1a7c25343718c86 0x271a07ac0f5075f) (w 0x3540a181290866 0x2eba066c0cd0356 0x1f0c07c41438366 0x12741478a5487a7))) (q (q (w 0x14d426181590dce 0x22ec1af835b0a76 0xbd40c3839b0f1a 0x24f441c88371c8e) (w 0x10ce2b080e50a0e 0x2762221c43d05a5 0x24f40cf8443046e 0x2882221c3451c8e)) (q (w 0x2f9420543b5876a 0x45c01a80d501a2 0xed44ec85130116 0x110c1af835b0c9e) (w 0x14f429d8535123a 0x15841a289f512ba 0x45c5518034876b 0x297c4ec85130116)))) (q (q (q (w 0x10cc57f89ff076a 0x1ce450d86110ac2 0x27a41ea86f903ce 0x129c1a289f501ea) (w 0x27640a188d8876b 0x21342ce84cb09a2 0x141c48e8a2f01aa 0x9342b1818702f6)) (q (w 0xc2c07280e1127a 0x10a46c48b728287 0xb4231440b8996 0x2f9421d83750956) (w 0x144c0458117006a 0x27fc20589d90c2a 0xed45ba814315fe 0x27d407a89e90df2))) (q (q (w 0x286a016c4a7068a 0x269c07a89e901de 0xf45cc4143805a 0x2df21bac42b08ce) (w 0x202418784c10716 0x20b441481dd0faa 0x14ec29a84ff15a6 0x1aa1dac2ed0822)) (q (w 0x741c583910566 0x1f2c420830f054a 0x66c07180df0faa 0xc4c599893d105a) (w 0xdd41da82f516b2 0x3cc10f84110996 0x2eaa035c1e705da 0x158c46c842509a2))))) (q (q (q (q (w 0x24f40b981b3091a 0x18545da8baf184e 0xb42159c08b0a26 0xacc065803501aa) (w 0x32e04585130c2a 0xbb45a08acd143d 0x1ac06589d88567 0x269c159891d13ea)) (q (w 0xed44d342d183ce 0x2a4c420437583ce 0x385c387842513fe 0x202403288d9088a) (w 0x66c49e8053145e 0x2ccc411882902e6 0xdd45ac831305ea 0xacc48e84110996))) (q (q (w 0x24f2189c1e7134e 0x67c21284d1175a 0x46401a88d902e6 0x144c04581171ca2) (w 0xb4418989d90c2a 0x50c5ba82b3123a 0x1be40f3802d134e 0xd144fa80f513d2)) (q (w 0x10c42de402d894e 0x2104041898913fe 0x3ac2068c57084a 0x1c8c27f850901d2) (w 0x2a0c5178381127a 0x15842af8811158a 0x1dcc3b887770ac6 0x2e5407c8a3f0a76)))) (q (q (q (w 0x79c37c8e5b13ea 0x27a401688fb0332 0x20e253833301ea 0x10440a1ca711441) (w 0x6642b08a3e85a3 0x23ec1daca1b06eb 0x10ae07a89e9005a 0x158c219ca811279)) (q (w 0x110c73584328887 0x129c19980830856 0x3d44f4802d11f6 0x2b143ec8a548107) (w 0x1284215c38b0722 0x28d45ca8773090e 0x3e416e8355147e 0x396c4fa8083134e))) (q (q (w 0x23ec0cc81e70df2 0xb607a89e9005a 0x192041ca310889 0x3ac42040f5833e) (w 0x158c735443381d2 0x129c34f802c8887 0x158c1c98dd8805b 0xd440af814a888b)) (q (w 0xd463248a5482bf 0xb3c1fa83270299 0x27c4106802a864f 0xbc193420d87ea) (w 0xbe106815f07fa 0xb40038a4f142d 0x14540da8e5c864f 0x158c0bd86011236))))))) (q (q (q (q (q (q (w 0x394466893b0056 0x114619582130b12 0x119e2658a6d1441 0x2362245c02d1379) (w 0x51c4578533170a 0x1ae4289820d13b2 0x93449e8b1b01aa 0x1be418580e101ca)) (q (w 0x1cc4509895d0682 0xa12106c1b50ac2 0xa1621e88311506 0x1a7c065448d8d3e) (w 0x2474106848d13b2 0x28bc541884d1682 0x284c37c85071062 0x23ec253848b0e62))) (q (q (w 0x1c0168a750ac2 0x1a5428b40cb864e 0x83611a84291442 0xb1211ac6430ac2) (w 0x99464e86330d7e 0x14ec72c86730dc2 0x16ec69e81470c82 0xa141c0884d1176)) (q (w 0x158441a8a2f106e 0x99611a89ff0996 0x2472142c5610a0e 0xeec0da893d02f6) (w 0x2764289808b046e 0x23ec2b080cb050a 0x1be40038a751426 0x1cc41a08327005a)))) (q (q (q (w 0x2102065c4a70916 0xedc07481a3005e 0x922017c95d0ca2 0x6e406285bb04b6) (w 0x131446c87f505b2 0x2d5c0298021097e 0x2f2c0c080f70b3a 0x13fc30a802f127a)) (q (w 0x2a0c42689d9123a 0x14f429d85350ef6 0x20c451782650a66 0xbe42838bd71072) (w 0x158450980f30682 0x122c39880cb14ea 0xb40f386f9094e 0x22a2017c327000e))) (q (q (w 0x20d441b886f1176 0x14f40c68b4681d3 0x3a428340f79682 0xd040178aff13fe) (w 0x1c53a85611426 0xc9c253848b0e62 0x222017c6f9005a 0x2364188861505b2)) (q (w 0x9940cb87d513b2 0xbb42838a3f1072 0x284c2b0802f134e 0xd0439880cb14ea) (w 0x1be40f380070916 0xb62538327005a 0x2d8a017c3f10639 0x29642044089878a))))) (q (q (q (q (w 0x32e4eb88f913ce 0x1f3211bc3ed0de5 0x139c2da425b8322 0x15d42bc88c50532) (w 0x5f446b42658546 0xa66271869282fb 0x2e54416815308c9 0x23120a9c4fd17ae)) (q (w 0x7446d542a38ae6 0x2bfc075816e858b 0xc9e1a2836a81d7 0x28b46ab841105c5) (w 0xf162868d4a86d7 0x3e21b5c2ed06d5 0xccc07543ed82fe 0xf1c3158d4481d7))) (q (q (w 0x202407589ff0b6e 0x13fc411882915ea 0x1a7c0f589d918ae 0x3ae30883331ca6) (w 0x315c029842508b9 0x3ec28484f1081a 0x20dc2dd88d909fe 0xca40ca8a830ef2)) (q (w 0x290451a87cf0fa6 0x133c07589a7072a 0x23ec308802d1436 0x3ae0f384a7064e) (w 0x35743e785330ea1 0x6541ec88d91482 0x103c21384c6878f 0xd5451f8b950722)))) (q (q (q (w 0xd6c1e38a3505ba 0xf144ec836b06be 0xfc65628a1e878f 0x69407c891d0ee6) (w 0x269c17683c702e6 0xc9c47d857b034e 0x1a7c0f58c56834f 0x28e44d343c78666)) (q (w 0x2a0c51984ff078e 0x5fc07c87730ee2 0x23ec07581a7127a 0xb40f38327137a) (w 0x325c50d40eb894e 0x208c5418af51616 0x27642148c5709fe 0x17fc4ff85b703d6))) (q (q (w 0x144435d860b13ea 0xb450988fb068a 0x7ca0d3c0eb094e 0xccc109816f1586) (w 0xf3c5ef416f8bfe 0x15ec6c641f39466 0x355c34b805a878f 0x10263218e0680b7)) (q (w 0x35120b7c69f02dd 0x16dc2148e07070e 0x2bd4404816f13fe 0x276427f88231052) (w 0x1a7c0f589f518ae 0xf6423243878666 0xdac27f82dd105a 0x149c46c44278822)))))) (q (q (q (q (q (w 0x29140b981950aae 0x11963818395146a 0x29e43e081f31279 0x151c1b441f3945a) (w 0x15ec0d283c70b66 0x119450d81f3115a 0x7ce6b8893d0a1a 0x28fc421848703a5)) (q (w 0xf643db8b9505ba 0xd6c1948a410722 0xdac213836106be 0xe1c4d381f313b2) (w 0x3ac0d389bd1426 0xb40f382f90b12 0xf2c5dc40eb894e 0x141c53b8c24834f))) (q (q (w 0xc742ab864103ea 0x74e1e586f30de2 0xb4a0f9c34508f5 0x27fc1b5c3450c22) (w 0x79c17c81f302de 0xf1e01684a70d3e 0xf1c232c40b1425 0x1a7c0b789f513fe)) (q (w 0x3ac4f481e705f2 0x129c47d81f313b2 0x7cc1b543c7805a 0x16ec01684a711f6) (w 0x284c035831286d7 0x3ac4f4836b00d7 0x7cc4ec8345137a 0x269c01684a711f6)))) (q (q (q (w 0x20c5104313878e 0x286c108858d0b26 0x27a421483130e0a 0x276420889bd01d6) (w 0xb425388fb03e6 0xf1c07789a68107 0xc4e4de80eb13d2 0xc4c50d8cf900d5)) (q (w 0xd144de80eb13d2 0x129c47d81f313b2 0x27fc1e389a7005a 0x33e450d406b8106) (w 0x27fc035870519d6 0x26f407589e90106 0x1ae2538e53094e 0x12a44ff861108c9))) (q (q (w 0x109c4d3833302de 0x129c01682f9087a 0x3cc4de80eb13d2 0xed2041c1e700d6) (w 0x27a4221893d03a6 0xccc4de806b01d6 0x133a0e9c4a7005a 0x91c14a83c30782)) (q (w 0x2a2c18e84531b56 0x37140e989ff0426 0x26f4035802d0666 0x129c04189d90c2a) (w 0x12842ac842a8107 0x28fc51a8773082a 0x269c07c82dd06aa 0x1ac0cc81e70106))))) (q (q (q (q (w 0x394c07589e9137a 0x6ec15c406b894e 0x3ae4f883fa8107 0x74e0da89f1080d) (w 0x1012075c1b501d5 0x3ae07583bd058e 0xd641c481730801 0x21c441b8e16848f)) (q (w 0x182c4ff89f50812 0xc9c6bf8a130bfe 0x16ec169429593b2 0x74c68d891c8573) (w 0xae44ff87270cb2 0x25741a0861105b6 0x7cc14a89e90ac2 0xa16380828483a7))) (q (q (w 0xa1450981d31ca5 0x7cc4ec829513d2 0x129c035802d11f6 0x27fc5df81ca83a7) (w 0x27641ea816f070e 0x28b20e5c34103d6 0x269c52080f9048e 0x1dec3e58a2f0396)) (q (w 0xbe441688230faa 0x1a7c62b41cb8682 0xb40f581cb09fe 0x74c253806b0682) (w 0x2c245ab41cb83ce 0x23645aa893c848f 0x14f40cb8181123a 0xa164ae8bd7147e)))) (q (q (q (w 0x74c0e589e90ac2 0x129c0358341005a 0xd641768d568397 0x20c62b83fb0036) (w 0xf5417c869f0382 0x6e0f9895d0682 0x2d448e853d0421 0xd0417c816f13fe)) (q (w 0x27a40f989d912ba 0x6d407540b58036 0x33e41d689fe81d7 0x64427d41d38c22) (w 0xb6411b88d90aae 0xd6418181d10492 0x21442cc42118a7a 0x8441fd81730352))) (q (q (w 0x31044ff80530bfe 0x74c50984cb0816 0x104405a89a705da 0x1f2c29e81f313b2) (w 0x213c4148809105a 0x3ac48e8b411506 0x6c4f4834112ba 0x5bc70b89fe8037)) (q (w 0x2d61a081eb13b2 0xc4414482670755 0x29045168aa91b9a 0x28bc05a89a705da) (w 0x208c3ea877b0f96 0x315c48e84ff105a 0xf5417c81eb0106 0x27d400d88fb12ba))))))))) (q (q (q (q (q (q (q (q (w 0x72c50d83410d3e 0x79c01684a700d6 0x1c6c1df893c8107 0x27a414285570ac6) (w 0x27d400d88fb0106 0xd040e58a1b0d3e 0x129c01681e700d6 0x10c42178e608037)) (q (w 0x1ae0728da6805b 0x28bc0358de71275 0x16ec30b84ff1046 0x1c4c50c89d70822) (w 0x1c00d89e70e52 0x20e57f89fc80d7 0x13fc4118af50812 0x284450c841101ca))) (q (q (w 0x21b469140b5800e 0x10941bb416f8812 0x28bc52185030dce 0x27f410984ff1046) (w 0x24ec2b7839b02de 0x26ec508806b016a 0x1c4c39687291432 0x104437c801b13ce)) (q (w 0xb42035c00713ae 0x38ac39d40b58ac2 0x2d44fe85fb0426 0x3942c480070daa) (w 0x29f4109861682df 0x3940b78a190e22 0x5be2dd800713ae 0x275c208814313f9)))) (q (q (q (w 0x38457f4143800e 0x72e39d81b51cba 0x145436a81430bf6 0x158c0bd891b0b12) (w 0x6c0b7893b0df2 0x213a0a1c00700d6 0x28442658d3316f6 0x50c50c8a750e22)) (q (w 0x1be400d816f1276 0x1ac00389d70822 0x2d424b89fc8287 0x14c01140b5800e) (w 0x8e2b08411028a 0x130c0d984cd11ad 0x26ec07081871cba 0x72c4eb872b15fe))) (q (q (w 0x5ec48d802313fa 0x1b542b080b51276 0x145400389d70df2 0x102c4fe40238b12) (w 0x388417340b5800e 0x36ac5d581e5084a 0xac0b981b30ac6 0x233472e893b00fe)) (q (w 0x2bfc10980e101ca 0x132c698891b016a 0x29d438a87111422 0x14540a180231432) (w 0x1be400d806b0b12 0x8e00389d711f2 0x192c3c7819d07d1 0x3824724873f0562))))) (q (q (q (q (w 0x28bc1c08b3f18e2 0x20a41b087ef0faa 0x355c0ef882d1046 0xbb42088ad309fe) (w 0x1022015c7a7072a 0x13fc015882315ea 0x1ca450c89bb1422 0x87c4f387130e5a)) (q (w 0x1c37c801b03ce 0x346448d402b8822 0x9e42838b1b1062 0x14c5c08c4080d7) (w 0x1c0d4806b0776 0x1ac3d3893a80d7 0x3bc4dd872b1422 0x1c47c86f90ac2))) (q (q (w 0x1d4648406b8822 0x2c6c13c81191982 0x111448d893b033e 0x14540358a750566) (w 0x8c4d2802b0b12 0x275c47c801b03ce 0x1a8c4f94023800e 0x1c035c01b0057)) (q (w 0x1c011806a80eb 0x18041628aaa8047 0x1a5435e86490c96 0x17841d086e713fa) (w 0x20dc43188bb1a46 0x141c1cd856f1062 0x22c11c893b0ade 0x1f3a05ac0071422)))) (q (q (q (w 0x354187891b07e2 0x6ac1048b4d04f2 0xbb41ca8a471276 0x1ca44dd80b5134a) (w 0x6c0f380070e5a 0x76c4e341438df2 0x67c660806501a2 0xa3c66b414581ca)) (q (w 0x22ec0ac86e7093e 0x120c41c88370f1a 0x158426182f50a0e 0x5661cd818714de) (w 0x271c0578bc91c1d 0x514660806501a2 0x391c1af8158815f 0x1be40a281599276))) (q (q (w 0x79c4f382151236 0xf5439d8613000e 0x26920a2c1430daa 0x279c0a2816f81de) (w 0x78a0a2c0070286 0x117c67884310512 0x34c64b8d230092 0x20c410f85b70c86)) (q (w 0x20dc45d883510de 0xbc228419d8a0e 0x3840ce89fd0426 0x1cac50885610df2) (w 0xbe18580070036 0xbc57f819d13f9 0x279c2b086f90616 0x26ec3958a110286)))))) (q (q (q (q (q (w 0xbe003801b028a 0x134446b82d90fbd 0x57c2998597097e 0x256413c80df01aa) (w 0x180421f415f836a 0x27f434a81f51556 0x2bdc18a86490c96 0x321c1d08d230dca)) (q (w 0xdfc0af893b074e 0x213445d8b411236 0x20dc3ea8a8310c6 0x141c41c8831145e) (w 0x158404580070036 0x2aaa0afc1e705da 0x1afc22387b503ba 0x218c407886f0f72))) (q (q (w 0x20c441a853b0a6a 0x15842838bd708be 0x27f432185b705da 0x19406889c700f2) (w 0x16ec00381e705f2 0x3214124419d82be 0x256c5d4804504ea 0x12fc46b82d9018a)) (q (w 0x213c2cd85970322 0x14f44118a8315ea 0x33040ce891b1682 0x22c4ac801b0352) (w 0x1c4f3815f0ac2 0x6d40ce8cc0808b 0x11449d817b1236 0x284401789a502be)))) (q (q (q (w 0x15840a289bb0e56 0x6c003814313ce 0x9427f402f8df2 0x2b1454183011532) (w 0x6c017802a808b 0x2440e6402f800e 0x235c0d98c930592 0x213469984bf09a2)) (q (w 0xbd42838533145e 0x50e06a856312b2 0x24ec2b1817b1236 0xbfa0a2c0e5119a) (w 0x203c3d9881306b6 0x79c1768ac501a6 0x324c46b415f8b6e 0x19d20cec2a70586))) (q (q (w 0x14241c585d3045e 0x22141878cf50622 0x15640af87cf1062 0x72e0f382ed0abe) (w 0x204c3a285290191 0xe2c102824f0f62 0xc3c67a8311054a 0x20c43ea87cb101e)) (q (w 0x6740e585071072 0x67c00e886908aa 0xacc48d82ed04f2 0x79c00d8145134a) (w 0x1c30089fd0b6e 0x158c6eb890a8397 0x13e43618c74839b 0x163c1ad87b90cf6))))) (q (q (q (q (w 0xfa41f1823f0b22 0x152403e41d39506 0x67446b84e50292 0x1f64ac82a70586) (w 0x28cc1c087e503a5 0x526176830f0fa2 0xe2c1c8868714a9 0x2b1454182a50292)) (q (w 0x8bc62d414985da 0xe241c583910dee 0x5243e78885061e 0x28642ab855f0ab2) (w 0x5260f382ed000e 0xd641ec8d25029d 0x9140e8803105fa 0x1f2c187831103ea))) (q (q (w 0x52428388390faa 0x67c06a807d0396 0xbb40e6893b04f2 0x5144d282b31236) (w 0x1c00d808b03ce 0xc6003801b0056 0x8820ceca811431 0x246c66081cb81a2)) (q (w 0x67449d856302f6 0x74e00389e70062 0x34cc42c87ef1b09 0x235c26882c31bde) (w 0x5ec48d81d30366 0xc40ce893b0ac6 0x246c0a1800713ce 0x67449d856302f6)))) (q (q (q (w 0x279c3888a110062 0x1c53a8a190e26 0x50e37c802f0036 0x79c176815f0799) (w 0x34c2de825682bf 0x6762af81e7158a 0x74e0cd82c307d1 0x5a4052844d00a1)) (q (w 0x2cd40fa81d311ae 0x2960cf81190df2 0x351412e841504d1 0xe2c0b8822f015a) (w 0x1f3c67a80a50712 0x27f42db819d0fce 0x3444e3803b00f2 0x67c07a8cc10112))) (q (q (w 0x158c2af85591276 0x22c4ac82f90aae 0x1be43888a110062 0xacc48d82ed0b76) (w 0x1c4c4f38143134a 0x6c0178a751432 0x2cea052c00703ce 0x1edc21783910402)) (q (w 0x13f41ad834f1bb6 0x203c06982a505fe 0x79c1768ac51506 0x20c428340d38b6e) (w 0x1e44fe80d301eb 0x330403280d1138e 0x1c44508803105f2 0xacc48d85bb0df2))))))) (q (q (q (q (q (q (w 0x1c4c4f38143134a 0x6c0178a751432 0xc6052800703ce 0xc40cf81cd1275) (w 0x269417682b31236 0x279c53a81e70286 0x6c0178a190e26 0x1df43c8402f800e)) (q (w 0xd6c0f085350246 0x13f4001876906be 0x2a0c02282ff0602 0xc615982ed158a) (w 0x8c003802f00d5 0xf8a011c00711f2 0xb941e6402f8eae 0x2b241ca81e705da))) (q (q (w 0x87c3b287131432 0x279c00d88f90046 0x29600389d7000e 0x13fc27e840f0691) (w 0x159c2b581439506 0xe540f382ed079a 0x1c052802a82d3 0x2b2407780a58036)) (q (w 0x87c011876511f2 0xf5c187419d800e 0x141c0f382ed0292 0x20b441187d5145e) (w 0xbb420884ff1aae 0x1c44508802b03ce 0x275c052819d1432 0x87c3b286f90036)))) (q (q (q (w 0x1c47c80231592 0x13fc18384fc814b 0x6765628a83143e 0xf320edc4150569) (w 0x15ac1ca82ed033a 0x943fb41dd8ace 0xc0427f84fd0a12 0x2b145418837143e)) (q (w 0xbb418787cf0fa6 0xe540f3856703ba 0x1c4c50c8395148a 0x1d9437c801b13ce) (w 0x23e40118ac9043e 0x14cc5e64025800e 0x206c27c837304ba 0x57c3e789fd1506))) (q (q (w 0xbb44ac801b061e 0x78e0038a1903ce 0x295409480ab19b1 0xe241c5816d02e2) (w 0x744364827e8157 0xd6c04982fd029e 0x206c52a837304ba 0x1f3c4fe8415158a)) (q (w 0x2ac187815f03c6 0x24ec0cf89590112 0xacc48d82ed039a 0x15642af855703ce) (w 0x235c15882bb054e 0x23e456481490586 0x87c01187650df2 0x158450c87111422))))) (q (q (q (q (w 0x226003801b004a 0x22c044807d04f1 0x73449d819f014a 0x79c159891b05da) (w 0x284447c8ac90292 0x1d9400d8a190e22 0x1584003821f0046 0x27f203ec6f9004a)) (q (w 0x2ac4e3815f06ba 0x43c08180d101aa 0xaec15888d700fa 0x22c37c81490586) (w 0x73449d819f014a 0x2b24159891b05da 0x87c011876511f2 0x15642af855703ce))) (q (q (w 0x158450c87111422 0x16ec003801b004a 0x22620c849a80fb 0x1ae003807d00d5) (w 0x1f638880ef1431 0x74a055c9670a0d 0x40e268819b151a 0x2b24012807d0035)) (q (w 0x87c011876511f2 0x37640f3407d800e 0x23e4011806b1592 0xa9427a41d3800e) (w 0x1f543e580d30622 0x87c28388391062 0x2eaa069c1e705da 0x1043db83d918c6)))) (q (q (q (w 0x1f2c18882a505fe 0x141c29a88390faa 0xe2c1c880d317ae 0x87c3b286f903a6) (w 0x1ac0f38ac905da 0x1f439d86d51422 0x1c47c8023067e 0x1672020c0250b12)) (q (w 0xf643db8e5b18c6 0x59c0f0407d86be 0xbfc180800106be 0xe4407a8ac50062) (w 0x1ac0208dd90716 0x29421e8025039a 0x8c3b28ac905da 0x1c0f3821f11f2))) (q (q (w 0x1cb42b089e68047 0x8ba012c9bb14ea 0xf7433d86790c96 0x6942d684bf01f2) (w 0x246c3bd83810a9e 0xd841ad882d1052 0x146c208805b09fe 0x155c07986f913ae)) (q (w 0x28440f38023004a 0x24ec2b3856b0e52 0x6c3898a190ade 0x105c3a14031800e) (w 0x319c037875d0efe 0x355c416835b0f96 0x1064112404189fe 0x62c0ca8041082a)))))) (q (q (q (q (q (w 0x6743b980f901f6 0x1a5c17d81e88083 0x16e17881db0d32 0x1060f3821f0082) (w 0x1dcc41880fd01f5 0x62c29b877480d7 0x10541a487b906c2 0x2a0c3ec84ff09fa)) (q (w 0x10f4020806b158a 0x8c01286f90062 0x159c2b7856b03ce 0x6c4f387131432) (w 0x37444fe4031800e 0x1062848e17084a 0x269402081431061 0x159c2b5802502d2))) (q (q (w 0x6c4f387131432 0x106003803113e6 0xc1417885410559 0x4dc1b08a1f0612) (w 0x1e4c3ae40a581e6 0x65400f806f03c2 0x28a00fc0f901f6 0x28bc27f84fd0006)) (q (w 0x1dcc3b88a83008a 0xbfc180835f003e 0x112c0b6400385c6 0x10841c484bd002e) (w 0x117451e8663083a 0x374427689fd12b6 0x654029842511ae 0x290c07c80fb0a12)))) (q (q (q (w 0x20b4411877b145e 0x18340d28a111432 0x13fc0e784fc802f 0xbb44d28017003f) (w 0x1044eb80030d2e 0x87c17180a51236 0x79c01180250aae 0x24ec2b3856b0e52)) (q (w 0x279c3898a190ade 0x1c01889f30036 0xc140ad8b508007 0x11b41b0818b0f2e) (w 0x13fc27e8487039e 0x403582e31506 0x15ac2b380310006 0x1c4c3948a191422))) (q (q (w 0x9437c821f13ce 0x79c01180070036 0xbfc1ad81228007 0x10643a682f10ed2) (w 0x2b14541878309fe 0x2e5409b87730b0a 0x664079833701f2 0x15642af81e7002f)) (q (w 0xc2b180250046 0x19ea018c0070036 0xd6c2e18a550562 0x1063ec82ff0602) (w 0x26944fe842505c1 0x104176859f0a12 0xe0427f841113ae 0x16145628a83145e))))) (q (q (q (q (w 0x1dc43bb853b0b16 0x407c8b950ee6 0x79c37c8031000a 0x8c0cc85590abe) (w 0x28643888a11004a 0x1c00d80030ac2 0x20642e4400180ea 0xe0e785430c92)) (q (w 0x205c18284d31911 0x1b9429b83d907b6 0x105400184690d7a 0x22ec3ec84ff0822) (w 0x6543e58a830702 0x20c441a88370316 0x141c5eb8a3f1072 0xd7c5d1400583ce))) (q (q (w 0x121c0e780030c92 0x62c54188bb09fe 0x28fc1718831106e 0x79c001c50717ae) (w 0x26ec3948a11000a 0x279c3898a190e5a 0x1be401180010036 0x39344d24031800e)) (q (w 0x2f0c548864113fa 0x1d02020c6bd19e2 0x22dc3bd8a831066 0xc402088bd116a) (w 0x26ec508800513e6 0x1c4c39687291432 0x1be4003801b13ce 0x28fa018c0010046)))) (q (q (q (w 0x401880418332 0x19243d6406f8046 0xd9c2e187d70ce6 0xbfc18089ef04ce) (w 0x26941c48dfc80eb 0xb6403a82ed16fe 0x5cc0cb859511ae 0xe0445d84ff147e)) (q (w 0x20d441b87cb1506 0x14ec29a88391062 0x246c1bf8bd70a0e 0x1be4011803101ee) (w 0x284453a81e70002 0x6c03789bb0e56 0x1c00d802b000e 0x1fc5808a188003))) (q (q (w 0x2bfc49d88cd0ade 0x28bc70b89fd092e 0x275c20884ff1046 0xc6437940238662) (w 0xdc2b782451432 0x8e415588cd1276 0x8c04586130542 0x8e19885570b76)) (q (w 0x275c07283710105 0xcc42b780b51276 0x1c00080231422 0x246c2a781048063) (w 0x28645d8893b02f2 0x256400d81730062 0xde1988557000e 0x367457f80cf0261)))))))) (q (q (q (w 0x135c27088c50cca 0x14cc4eb8a590b56 0x2ec427f84fd0822 0xf0c1e48df90662) (w 0x23e44f380290de6 0x1a64181406f92b2 0x36d430b407595ae 0x92412082130632)) (q (w 0x169408c407f8662 0x9dc46680c50da6 0x1fc0f2827304ea 0xb0c46b81bf010a) (w 0x20b43f783e7054e 0xa448d836100de 0x2864379838915b6 0x8c50880370062))) (q (w 0x256400d81e70662 0x155c2dd88f90002 0xc3a018c00713ce 0x13fc41687d51362) (w 0x16bc52c8411006f 0x1fe176854f036e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,141303888552042),(1,174245675650128337560385094082194244542489),(2,2596462900193457869628318383874073),(3,121),(6,68010047175525681025196180),(7,119860593524869),(9,860288145685758111),(10,138553096519884),(11,2765455757768239027720566950598167396979253254),(12,119860593524883),(13,16912818282),(15,12544263404465594941468),(17,42540326499454121312363103675159978079),(18,9482766000939929952320),(20,5172640914601322892468917567201433),(21,139104864895076),(22,32040334654432609967423492),(23,316946806196318507278103183408),(24,41209779968752283131556462236893978648),(25,762603102947862041928107343876),(26,70126110225834137407889544),(27,9445881505694624440370),(31,69126792679368884095745581015520919556),(32,53332622712857),(34,126034206367928146957844486),(35,42540468357467920575784676936851398808),(36,945894393597824541485708328998),(37,7969822193993922060423),(39,33249260523574189116170278),(42,626465669077027717390013841567),(45,21270224061052134754815891707013783558),(46,1387137825308483613),(50,55616823422432118175875205),(53,27917492231),(55,31059764635797155056946209990889101424727566319640),(56,93091199090315190665027590),(57,564565947583156974830799167623),(58,11363649250354870525988),(60,69823878703367138647023751),(62,3925105398290748809472283222101536839272144942),(63,23386869886710403710164370340247530551313697251352),(68,55529028624389),(71,3726589113048133509137),(79,5801031618344750597251546052960260),(80,47522051017484428797194651566868766737),(84,62870599701049876713406600),(85,51681207705650),(87,1557201066345961139996653181137807037895278110759183368312),(88,18791800857),(90,22655951774340349721589316530685925571152082411585),(92,14093889002892771729467),(93,27038962370325525408277374165328610927216661938180),(95,1153061707776057478),(100,238047623069715),(101,5192910949639215013315020124127256),(102,337597497026182189376624355941850241212536),(107,68009493773203469805756551),(108,4259616578594999148371789269534631863773618204),(109,5192774760216294470220711923540121),(116,6957322111300870822477046553043038),(117,633902376256387101061167685785),(118,9445881506804203503774),(119,69825498456119),(123,576514084925841433),(128,5192928284428313670220789434302621),(129,38689795628729637213290513),(131,5172640919436952465024179795992712),(133,5132006761079010997804750182015129),(142,20937491106743614484343124846683668484),(143,139654889455711),(144,262466865186095392525568417819),(149,999920078253432979),(151,557139212270719283052967755910),(154,544759509646406076895413289100),(156,42373706459991562006666946836161552520),(159,103670111970456603372273702),(162,2821381861122674891883483854048354253807558721),(163,106390195064589518612693065),(164,337581378189366930958883939836716894314544),(169,414361405844873241),(171,2398324456702026702877),(172,5030428809448340686458878169718837),(174,42540427911504256740588207183569895581),(175,2555846084482005476782074633895991),(178,122607224676495),(183,9150404785519161253953),(187,3481957),(189,576514084925857821),(190,9150233644879191466009),(208,869299743725289634),(211,1148554806459359385),(226,421971238626475815890386589443662727397380),(227,68009493665100585403318407),(228,869295895434485913),(229,41209800285836601254670696219797389432),(231,32040076413534073967386652),(234,1022570512784410072570952564740),(238,314468810239381078182229106741),(243,52),(246,1026919682631073957),(247,1950087777790173203),(248,1026919682362613892),(253,75263934134592488791523476),(259,13023977838921036464176),(261,10847144912193109417990),(262,38690312209630093762084937),(263,1121496922798088324),(266,69825498456093),(269,819750800968704134),(270,1035923583082487942),(273,3456788386828373837507289138230258900228161540),(279,279807396018245097444260397102),(280,38690312250164139675861062),(281,1035925232752582793),(282,4722938502151641243721),(285,11363649245956354228265),(286,2292187139941694766760776815820844),(287,126044094074986223182127152),(289,9445800424966601416864),(291,4685981954812741419025),(294,9297848146915528572982),(296,864795044384989340),(298,66497856775239681491280019),(299,1783483733065326668),(300,68010268698594047796912273),(301,576514083986317329),(302,102266259734690),(304,4868365156464516008258654713487513),(305,22952026143),(306,5192910949640395816626914482954360),(309,1013431426018943123),(317,76473450434699699634307231),(321,1387164214258737193),(323,1139540463197888669),(325,4503148070659668846165739286274198),(326,1085495069048692902),(328,124825649438156246720233486),(331,2854842513307583069908455193471538873542910088),(332,77380144848956864352297136),(334,67102172214685994126139542),(335,131404995559591),(337,77078171598925695356076152),(338,11363649248705133297709),(340,14905446628855839596585),(341,8892344063958235553945),(345,436884901674262557),(347,14610330271413866733609),(358,1085473625552068770),(363,10920688686960572833809),(366,4563664921),(368,1040442028130230441),(369,169881660850201),(370,27985223753),(372,1080969475564830864),(373,139653010940062),(377,9150454352606141546512),(379,77380144799410672119316625),(388,9150287705672744927297),(390,2801887),(395,1121523314164293758),(402,9408956492908697215096),(403,1121528813467279513),(404,170981172477977),(413,1144036914724708510),(420,32040076413534073967443996),(423,1837537925454864445),(424,2576145827664243249198765936328748),(425,316951037621289723150257864752),(426,4697882649),(433,9150634509785375899750),(436,1135030815786934473),(438,631425891714906540893229228086),(441,1139514621251829917),(442,69825498456089),(448,3481969),(450,38688024574643933399998493),(454,14610298723676822274079),(464,14093889002891697938463),(466,194070581051465),(468,14646899455855209553926),(471,2064613),(472,869299742987010207),(473,1148524020670759074),(482,77380440019376194692128928),(487,170437120548917),(489,20736901145),(502,153935990218777),(521,23018545160),(529,125358017388676),(534,7464243680949937319617660530851868),(537,1135007722082852996),(540,113263121064070),(541,126457663250566),(544,4722875446258897117216),(545,53330676277273),(548,59153140828616494639044959235354247204),(551,22817087493),(559,572017632728596559),(563,38689795655752886191358025),(565,77380587521269540660175005),(566,1837526928123871308),(569,60480052051975),(570,932334193106534532),(572,69825901223998),(574,1148557008301383839),(575,53328461668377),(576,8892344073304956797065),(585,594282856124500891624589729940),(588,846783027168961053593396903942),(595,2064632),(598,9445746396616225054880),(600,67103094659984316997820566),(602,70126184012810432111771782),(604,125359158239381),(609,572010484359241760),(612,12987084350772744921120),(618,18777495598732707710880014604138061868),(621,633900261816965561000775581841),(631,14905446628856040955950),(633,39881383643391652943156546327947608200),(652,693321384293004650107967692825),(658,67798092028711659455418278584670265392),(662,9445746396066468855963),(667,14905541226988472623148),(671,197366498385958),(705,68009493773195772754575508),(706,1837526928593756238),(719,1842160270995243012),(741,1603336998922854436),(752,14093889002893577035807),(753,1148557009173881022),(758,1603468391099416653),(762,77078355922229801415622816),(770,3911115107729827995666),(782,186923755470925),(792,1148557008100139191),(793,1639370194458083372),(796,77380587593335931865243849),(799,1080994217999302828),(807,38387490413869084560539692),(809,1261061224729354257),(813,9445881516149314142367),(822,70125999477814051338330248),(827,128453091209504457738551344),(831,633898146713357608616604434592),(845,237502699683890),(864,7261835529744121302002566739337252),(865,1819523526945357882),(869,1540393803033378823),(884,115457101795693092269703230),(910,633901771793477301443631530144),(913,141303955308656),(914,32644723813277031559643172),(915,1121527164670107745),(929,216055242866692),(930,218254266122244),(931,89767428043307229095829545),(933,222652312633348),(934,224851335888900),(936,3416156),(937,11363649248705133223965),(938,3514653),(940,2941225),(941,21761550277852453192908804),(943,32038895677780574146494492),(944,2416905),(945,3350793),(946,833231906056503320),(948,229251530047507),(950,1751958533056086060),(956,3514649),(957,3547417),(958,3186971),(966,3547423),(978,2548009),(981,3547433),(985,1806001730732277836),(986,1819512527466643500),(987,1842030525603495980),(988,1824016129241759820),(993,2531609),(994,19647332235247981995261984),(997,3547445),(1002,3547447),(1004,1387164214929825837),(1006,945824880326154566981942403105),(1012,316951037510537185169835950112),(1015,3547457),(1018,262473514794756239832910438404),(1021,76473450434699699231654041),(1026,109412614594610),(1027,72846304040972138493558980),(1028,3481929),(1030,594283460661206683532781674646),(1036,3318109),(1037,1148544913472086175),(1040,1148524020133732502),(1042,12581255954760372453408),(1045,3514709),(1049,3449175),(1051,3514711),(1056,138548264091780),(1066,3514721),(1067,2150190460838805019490860472279079),(1073,3416421),(1074,7969822190145161576581),(1076,65289410679057909577621637),(1079,3481959),(1081,38689205319400780829237256),(1083,77380661429843023222284383),(1086,77078355922229802355146912),(1093,9187564043226247266488),(1096,13135468948546837192745),(1102,316946806270231605255644512294),(1107,13134568224770857803817),(1109,8892371098750474723463),(1110,1134992872366907445),(1112,3137893),(1113,762603102947862041928107630598),(1122,1117012568181407864),(1126,9150409303414520447096),(1129,869295895434592406),(1140,10921593997897654149137),(1158,2150158270771006113739878013771822),(1193,1387144422915153961),(1207,519972726879255022190654491360937594175532),(1232,901327954361401350216898486313),(1243,77378373745326616365760671),(1251,1116972980930379896),(1252,1824016129577287711),(1254,977365239832772680),(1257,5192928284428129117191315299475606),(1272,869298643609600157),(1283,633883637574137181230851162269),(1287,77380587593328782958895257),(1294,9408663730892821413952),(1295,1387144422915194909),(1296,188023401332809),(1297,188023401357391),(1298,2892057),(1300,8191075032088595030158),(1301,13171551791510713106480),(1302,169328817659957),(1303,3383639),(1305,3383607),(1306,279253417023766553),(1308,1396151622304178207),(1311,6308495385),(1312,170428463505461),(1313,3383679),(1318,1482872),(1319,141303955062848),(1321,68010047175512486482985096),(1322,32039854985043497118449708),(1324,977347096280104984),(1325,2039860),(1328,9150310206077084893214),(1329,22884892742),(1330,188029844054113),(1332,141304358969408),(1335,4722938493354742628384),(1337,1639370194458222636),(1338,141295700869184),(1340,292766964819337247),(1341,1148557009375518910),(1344,1148519072331456662),(1345,3416405),(1351,11400664334043095466032),(1354,9335169515514481582200),(1356,12544236369668858757124),(1357,1121528813467541688),(1360,67101249760377172994998414),(1362,77380144799410671112683673),(1364,169328482099236),(1365,59152937987187786304390413185527955492),(1366,1661888742552256582),(1367,16979525684),(1370,13134545706772720951337),(1378,3416373),(1380,833258850064728118),(1381,9445872508949925167261),(1382,2793781),(1383,187470289715236),(1384,37386952523812),(1385,37387086766116),(1387,55531914428452),(1389,1148522920622260386),(1390,316946805937996533502375698464),(1395,1153060605445120093),(1397,1860015785242763283),(1402,3383655),(1403,14093889002891899527230),(1404,9445746394416664543325),(1405,77380661308242536426627225),(1408,77077913371508819166044296),(1409,1860047126156558406),(1411,3383390),(1415,126457663250583),(1416,77380587377133459179020441),(1417,65289410566464070132859025),(1418,7121289990348647751840),(1419,2793769),(1420,2531625),(1422,1445681871416770568),(1424,77380144655275140729553056),(1426,316941969976531219095985848328),(1427,5192923328738667914020240177209492),(1428,262474420308376188456381071364),(1430,188025011970118),(1431,238047824592932),(1434,1396149973036736550),(1435,62871706505693199774892168),(1436,13134536697924198768681),(1438,10920927384338698674214),(1439,11437553318590417379366),(1440,22817808413),(1441,633898145016018457555637633181),(1444,9445602264932790042685),(1445,38688024583653881635291168),(1446,68009493773195773224362132),(1447,51680737902630),(1448,4722659249833994616857),(1449,2695465),(1451,106390158108042180115562513),(1452,186923755470921),(1453,9445602263833815408807),(1454,633898145016036472505312231584),(1455,38486598393892),(1461,34155733401264832295206937),(1464,316946806196395083316181991456),(1467,999920078253449373),(1468,89464680070542517336350758),(1469,3416132),(1471,14093889002891697963059),(1473,15237587135461690187831),(1474,66497856775238581375606917),(1477,16710443045),(1478,3481897),(1479,1771072098454196133896),(1480,22884384793),(1481,51681744388121),(1482,6174277657),(1484,38486598369318),(1485,1387212592636117028),(1486,5192910949640395843681497596010648),(1490,1148548761762848927),(1491,1157562006184059030),(1492,1139516821281816738),(1497,14130782483343609790512),(1499,77380144799411770624311449),(1500,1121500773102117017),(1504,77380661294708645384437919),(1507,9445746394416664543327),(1512,5192891141994123632034088530215056),(1513,22817841225),(1514,1144050652847792159),(1515,770140),(1516,38387195256937462955900969),(1518,9408668240540165488790),(1519,1153061707440439455),(1522,109413756493959),(1525,633883637721715641268445642897),(1526,76473450290564718738555040),(1527,77380587521266241387438240),(1528,9445881505702342918306),(1532,9445881514498435940514),(1534,1040432681274695839),(1535,70125667467947571359719569),(1539,855787295844065437),(1540,3137630),(1543,12101573059248096681992),(1546,12101424440460393652241),(1548,111225898279994890608189481),(1549,1040432681274491015),(1552,770116),(1553,6778765385),(1554,1612349146651205670),(1555,100066162565253),(1559,77378373727311667563593878),(1567,1135039057156775977),(1569,6494006103054195196039),(1571,316951037621258201802096492582),(1573,9445746394413442785373),(1576,12618545838299545108616),(1579,138553767559237),(1582,1333157302144147492),(1584,108203546837467422882455593),(1585,15053052129185513554001),(1588,1657395039200698416),(1589,3023129),(1590,9150454357554480742416),(1591,4021840617514677665836),(1592,170428463505427),(1593,869295895434485910),(1596,15385134052158273372197),(1599,576514084926357536),(1611,13208440776058035019846),(1613,51177428020752459749913283023105130549),(1615,4132561614353581309996),(1617,277330608654923736974124187664),(1619,454914145268604936),(1620,1153061707239055519),(1621,1153061708514517214),(1622,195720251220004),(1628,1720445434923409502),(1632,614085966120610051017088876692),(1638,1148557008100139167),(1640,1085495069048758447),(1641,316932297389238548562901729288),(1646,9150670547930928717944),(1647,15348127970173423058976),(1648,38690311993429820636045360),(1649,8560329690579020873862),(1650,8560262142083443769477),(1651,70126110225837986101665990),(1654,1135039060378656865),(1655,1080995317645164735),(1656,1720445434923434075),(1657,74961444515344891086233720),(1661,98966516703367),(1662,9187564043775398912184),(1663,77379554463060768935116959),(1664,557139212270719285252192338054),(1665,126458804101254),(1666,65289410679069454651039877),(1669,262474420123940274566078980100),(1670,5192923328738372621993826374189200),(1672,9445746397715736297565),(1674,227052842532902),(1675,7969822202789545279623),(1677,6510329885),(1678,111225898279994891748900881),(1681,115457138711699237825658942),(1683,8560194582591139020881),(1685,68623991745296475396497139308222201900),(1687,53199193144132843315724369),(1690,1121496924274548889),(1691,55616491367525793297211525),(1692,9408879915221015519407),(1695,495452590437023814),(1697,77380144848956865694474416),(1698,59380406698052),(1700,1603340847884836900),(1705,153938137980953),(1706,1121523316177100897),(1707,37387422310450),(1712,1071984270166843593),(1713,1148545463832142025),(1715,8302034753247350358097),(1720,292764215905869849),(1721,544758906216522944908151144581),(1724,549493034635927602),(1725,75263602133731558665928852),(1726,96718788228421267012976657),(1729,77380661308242536426627217),(1731,77379554490089514531528857),(1733,1121523315305422983),(1736,103372603323447410662047814),(1739,68010194893607205894095007),(1740,22952271969),(1743,1396185707835744309),(1744,111225898279995990119817257),(1750,65289410679070554162667655),(1754,68009493773195773224362134),(1755,14647174191377277050886),(1758,1540300898462081103),(1759,1139543210634780829),(1761,314468809833471633321831620652),(1763,9335137998564367016093),(1765,2531420),(1766,153933708501017),(1772,51681207705653),(1776,10920711208807335788549),(1782,72846082459332233862955144),(1783,101167351906367),(1784,1261030437799796753),(1786,1261023840260202504),(1788,1148557009174143198),(1791,187470759501860),(1792,77379554481080115246923921),(1793,633900262407274883261901570200),(1794,34896786080281556538212538895909248156936129527812),(1797,9408979018054733668509),(1801,311992929976338370547801489438),(1805,170427993604115),(1814,77380661308244735383117984),(1816,15385971725539402489897),(1818,7464243680950084911581899065507916),(1820,38387305910391852656607276),(1821,169328817692725),(1825,123315156444609938589335584),(1826,9150292209824074612856),(1833,16913473636),(1835,2596462900193605425565408629866544),(1837,70375254482976),(1838,41210449325424029869817061098728341624),(1841,3448926),(1842,1387164214124494889),(1845,51681408835609),(1853,10920927384338698674184),(1858,262474119257666047147497807878),(1862,7969822190145161552008),(1866,11437445230550093045801),(1876,8486358059002946240680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1652298 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac52c8d1109f9 0x24ec3e484110356 0xe1450f80839aae 0x286403f891b06c2) (w 0xc44d282ed03ba 0x23e4000801b03ce 0xc600389e70aae 0x16cc2a284af1189)) (q (w 0x275c52c8bef0b5e 0x19bc6a2408593ce 0x104417f83e10d32 0x24ec0bc8df9010a) (w 0xd84379838908fa 0x1c0c50c80291236 0x1c4ac88f913ce 0x15c02f874c8147))) (q (q (w 0x91202bc411181e 0xa440fa820306c6 0x1d3404e81550242 0xa5a02fc1d103be) (w 0x1d42068509084a 0x275c52c808b00be 0xb0c047846d00ae 0x97c05181bf11ae)) (q (w 0x1e343e58a2f1012 0xf2456d83610fde 0x15b457586410712 0x208c41481790ad2) (w 0x37e4379891b105a 0x11f4014806f1276 0x8c50887031432 0x256400d81e70662)))) (q (q (q (w 0x279c2ab88f90002 0x20a011c031000e 0x246c1b08a1f14f2 0xbb40ee8a1900fe) (w 0x6c0f38023134a 0x279c2ab88f90002 0x2f5449d4023800e 0x1d940e0810b0bea)) (q (w 0x23e44ac821f1376 0x13fc56680748063 0x33fc2a288c480af 0x275c52c8bef0b5e) (w 0x279c011803080bf 0x2e62011c0070036 0xda018c2050862 0x24ec65489a505da))) (q (q (w 0x158450c85570ac6 0xde00381e70002 0x1b0c09180c90d35 0x57c018838b0e8a) (w 0x1be0f382ed0b6e 0xbfc38684d50291 0x97c18787cf158a 0x28443798bc10712)) (q (w 0x1bc4fe881b1956 0x95c3dc87b30f02 0xacc01b84150832 0xbb42ac855f12b2) (w 0x158450c8ca9134a 0x155c00085631276 0x17d201bc1e7000e 0x87c4dd87650352))))) (q (q (q (q (w 0x286401b88f912b2 0x8c2b185611276 0x2d2011c0070036 0x275c1558a110e06) (w 0x2694564840d0822 0x1f545418d9f09fe 0x286428388391062 0x21201bc1e7000e)) (q (w 0x6c0008df91846 0x23e401189e7006e 0x398c3c5406f800e 0x6fc46b808f0142) (w 0xd840bc825f00de 0x1bcc48d838915b6 0x44ac81e70052 0xdc00d847d1276))) (q (q (w 0x1c4f388f90046 0x275c52c8bee8053 0x33ec21d406f93ce 0x118c22d85830c02) (w 0x6dc610840d0272 0x2964037808b09c2 0x15cc4628c2313ae 0xbe419880290aee)) (q (w 0xdc000801b03ce 0x1c47c802313ce 0x15ec03f891a8053 0xe4c3e5893b143e) (w 0xbb428380ab1072 0x79c01b8029134a 0x8c47c80010036 0x982014c00713ce)))) (q (q (q (w 0x1345888287059e 0x1c7461380f101ba 0x22c5a68db51d1a 0x10444eb80cb14b2) (w 0x20c454184ff081a 0x1d940e0810b0a0e 0xbe410f80291376 0x44ac801b03ce)) (q (w 0x1c4f3802311f2 0x33fc2ba88c48053 0x33040728158806f 0x1c0f387050b12) (w 0x1c140cf8158809b 0x1d650c82151236 0x184c4fe80e91421 0x271c28a80af00f2))) (q (q (w 0x34406a8e5d119a 0x26945648075009a 0x20e448d87d51b3e 0x286428382150e0a) (w 0x16ec0f382f9000e 0x512026c3d50b12 0x40422e40758e1a 0x2c0408380bf17f2)) (q (w 0x39c03a8a110c26 0x1d6045833112b2 0x1d466080650395 0x308c27f89d7081a) (w 0x2f5c41885331506 0xcc42c480070a0e 0x1c341618d1c80cb 0x274c083862b1422)))))) (q (q (q (q (q (w 0x1034045807517ba 0xe0461184ff13ae 0x20c441a85331506 0xcc44ac850717ae) (w 0x1c03281b311ae 0x19600d804d0002 0x19403acd1b1235 0xd3c63c4065800e)) (q (w 0x2f5c17f830109fe 0x1f2c54182a50f6e 0x20e4418838b0722 0x269417685070156) (w 0x1c02686d500ca 0x6145ab404d83ce 0x235c508893b00cb 0xdfc16c82db01b6))) (q (q (w 0x2d0448d81b51622 0x20c45178a83109a 0x1e64ac8a190a0e 0x1d9403c80eb00e9) (w 0x6c10f804d1376 0x1c47c800112b2 0xc92011c0290046 0xa665586550c72)) (q (w 0x279c47c81ab00bd 0x1340378036809b 0x23e40d589d714b2 0x372c50f403793ce) (w 0x136299854f1236 0x1c00d80230055 0x2e54635842c8047 0x235c0ca82c301f2)))) (q (q (q (w 0x146c50884ed0e06 0x155c2358e030b62 0x4dc01180f30002 0x279c0d2801b0a9e) (w 0x574565405f800e 0x146c2ba8613118a 0x256413d82651c06 0x1203cc1a50a9e)) (q (w 0x17c03c8a110e06 0x400d847d1432 0x1c4f3802301e6 0x17e2b78e6a800b) (w 0x1e62b4856d039d 0x1dcc54184ff1cd6 0x24ec0bf80f9172a 0x1c0118137000a))) (q (q (w 0x1edc15783e0800b 0x1fb43ec8e3b0a6e 0xd843b98779158a 0x11b43dc80f90316) (w 0x15ac0c58361011e 0x14cc184407f8ace 0x1fc46b81af09b6 0x1fe48d80f30aae)) (q (w 0x6c23e8a19147e 0x62c0f389e70002 0x8c00380051236 0xb417089fc8107) (w 0x275c20c8509084a 0xb945bd8a2f15d6 0x1dcc3b885410a72 0x20c49d8dcd0612))))) (q (q (q (q (w 0x3cc00380051236 0xdd4002c1e70046 0x20e0118007134a 0x286465485570081) (w 0x1401180010106 0x24ea041c007134a 0x8c00280830886 0x1c0158007134a)) (q (w 0x32a450c40058036 0x73a041c5570ac2 0xd545ca851d0942 0x135c0ca88c505ba) (w 0x16c428d88d709c2 0x3cc2ab846b09b6 0x22e4f381a5026e 0xf6441c87cb1459))) (q (q (w 0xbb451f85070156 0x62c1e98a1e811f 0x134045409d85da 0x35c449d82ed13ce) (w 0x13604e891b011e 0x2b143db835f1459 0x1dcc2c2838b0722 0x354c2af8a35172a)) (q (w 0x14047804d0332 0x8c00080070036 0x18c450c400583ce 0x28fc045c5570ade) (w 0x15438e893b02e6 0x44ac801b0656 0x1c00289bb0046 0x23e1b28a2c80ab)))) (q (q (q (w 0x12845628e131b86 0x28d45ca8773090e 0x62407c82dd06aa 0x231428e8b771236) (w 0x146c46b84e109ae 0x3cc2d784db0b62 0x279c0d881510aae 0xb641c48b48813b)) (q (w 0x1f2c46b8a41145a 0x246c41681890faa 0x14cc2a78b9509fa 0x2764f381b1013a) (w 0x1e426d817d05b9 0x279c07981370376 0x1ed2050c5330aae 0xe741d18ac5011e))) (q (q (w 0x150451a87731392 0x28448d81751b9a 0x23e04e893b02a6 0x4ec1a582670ebd) (w 0xc445168aa90512 0x2ac41c87d50f96 0x23c51f850717ae 0x279c02a89a505da)) (q (w 0x79c01180010036 0x15600380051376 0x20e2b180831275 0xb6c31d81a107fd) (w 0x11c38e408f8656 0x23c36940478656 0x2f5c12385331422 0x6e446b80471432))))))) (q (q (q (q (q (q (w 0x1c740b980f306fe 0x1d404189590656 0x6345ca40478106 0x333450c408f8a7a) (w 0x155c2b185611276 0xe241798402813b 0x28fc0558173032e 0x23c48d837f013a)) (q (w 0x15402389a505da 0x401180051376 0x600d81e7000e 0x16ca00dc01b0d3a) (w 0x190c10640238a22 0x1563808234808f 0xc043e08af50d81 0x27617681d90e8e))) (q (q (w 0x2b42050c1d70389 0x13f2051c1d90822 0x28bc41585071896 0x13f2052c7c10f92) (w 0x20ac5a040af959e 0x179205fc7c9016b 0x113a062c5e7100a 0x8a43e482231056)) (q (w 0xe7c0508301044e 0x1143e787a31d2a 0x11604e81fd05da 0x1a5c178802d0461) (w 0x2861d28596813b 0x133460a40cb8a66 0x36e315889081a7 0x3ae56b86990145)))) (q (q (q (w 0x15e20881d900ad 0x3c637884b70de5 0x3d628986090d75 0x366207ecacf1681) (w 0x4066308871106e 0x28fa082c197147d 0x289432941078302 0x2b5a085c19716ae)) (q (w 0x2b1414141218d32 0x2904098c7cf0652 0x4ee20985068273 0x50e0ec841101d5) (w 0x28fa0a2c56f0275 0x54e2b7814982ea 0x5562b783a70155 0x20a43e581771121))) (q (q (w 0x2d6c754415b905a 0x158c083415d863a 0x57e02e88b2820f 0x4c617681310621) (w 0x1b4c3e5886301b5 0x141c29988391062 0x16403840db97ae 0x2242038c13b05c6)) (q (w 0x218c45d84ff1c0a 0x18402c87cb1506 0x4ec41c8831106e 0x1df409141678a0e) (w 0x3243f982ff069a 0x13fc54c841b05e2 0x1a403080591506 0x14ec29a88391062))))) (q (q (q (q (w 0x2f5c283813b05c6 0xc12064c1070ac2 0x141c1ac88390f96 0x1172091c1d901b6) (w 0x2fc18241698846 0x5d6603825c817f 0x19fa0bec6570d21 0x15240558dc70712)) (q (w 0x195c50c88c50ac2 0x36fc1bf80c50caa 0x337432b8688818b 0x6362a486cd118a) (w 0x3f448d81b50189 0x269419c898d05da 0x12cc67140c5865a 0x15144558bb7118a))) (q (q (w 0x279c0e08aa50a96 0x275a062c32d018a 0x76406281978286 0x25cc47c8339131a) (w 0x65a062c0070002 0x44b980c50bf2 0x1c47c8339131a 0x1dc0b440c58d3a)) (q (w 0x179467184af0012 0x15242a888c5086a 0xd421b89c682d3 0x43406a810f01a2) (w 0x6740b48b26833b 0x1c00085bb065a 0x246c0cb81b506fe 0xcb44d282ed01fa)))) (q (q (q (w 0x25cc19c898d03b2 0xc020b4c0070002 0xbb452c8197814a 0x26340ec832d134a) (w 0x70400089730672 0x1c47c816913ce 0x263400089730286 0x5a600388f90672)) (q (w 0x1bbc1c485570155 0x2ae50c865f01e2 0x27f4055856101b5 0x246c2a48551118a) (w 0x1a740ec82ed01fa 0x246c1bf80ab800e 0xcb44d282ed01fa 0x23e419c898d03b2))) (q (q (w 0x90a0d8c69d000e 0x116c247863f079e 0x10dc27f8a33081a 0xc044e3815b0f82) (w 0x35408780d10c56 0x6c459386d3021a 0x3f448d837f036a 0xcb44d282ed13fa)) (q (w 0xce44c681d90b76 0x43634e800711f2 0x279c52c81c1032d 0x5a430d843d021a) (w 0x269417689fd018a 0x26340ec85bb065a 0x44b988f90672 0x2f5a062c69d000e)))))) (q (q (q (q (q (w 0x2cbc41c410d8a66 0x7641768507021f 0x1a74003800112e6 0x26340628169804a) (w 0x23e419689a50672 0x1c015869d000e 0x43436940c58d3a 0x158449d83b104e2)) (q (w 0x1004588895902aa 0x246c1bf88f9036a 0x1a740ec82ed01fa 0x9c40558e0a8363) (w 0x10040d88a190766 0x246c1bf81b51622 0x256447c82ed01fa 0x2ae0ec869d000e))) (q (q (w 0x34aa07ec1a9136d 0x21342998a830c3a 0x29bc2ce86d3109e 0x614268825f04e2) (w 0x235c1c481a10e02 0x2fb45f584011422 0x20c4ac81b51622 0x20c03a80fd1276)) (q (w 0x1d61bf80748363 0x34320d8c0830362 0x2ea407683ff0a56 0x34e40d481bd14f6) (w 0x28641b686310772 0x23e405589a50362 0x44b989fd12b2 0x1624062869d000e)))) (q (q (q (w 0x65a055c007155e 0x48a0cbc1c105da 0x24ec0cb89a50116 0x23e44f38a59006e) (w 0x26340a181d9000e 0x44b980ab0d4a 0x552055c69d000e 0x2ac015415585da)) (q (w 0x5a4055c69d000e 0x1a74015869d000e 0x192c52a4169800e 0x2bdc3738415098a) (w 0x22ec27c85970742 0x28bc41b8a83109a 0x192422441979062 0xe8437386e50c96))) (q (q (w 0x2440f680388363 0x61420688d705aa 0x246c17c8c7f09f2 0x141c4188a8302f6) (w 0x24403288d68073 0x213401c8533029e 0x141c04080d5145e 0x246c1fe831f119a)) (q (w 0xe60e4893b02f6 0x6c20cbc1970a0d 0x14d469588611812 0x68412f81970a76) (w 0x72449d80390712 0x275c4f386f912b2 0x44b981d90b76 0x5ec49d4039800e))))) (q (q (q (q (w 0x65e0da81a91236 0x1d6396807513cd 0x65c03a80390055 0x31447c8169134a) (w 0x1cac50880250df2 0x2ac53a872d13ce 0x1c55780070d3a 0x94611802a8073)) (q (w 0x1a740558039000e 0x1d62b08bd68073 0xcb4055c1551349 0x25645f680aa818b) (w 0xdc49d80c50382 0x2ae47c89e70e5a 0x158c54184d119bd 0x5a633085e2818b))) (q (q (w 0x1a7401c80071409 0x2e3443786c08073 0x6c617681d90fa2 0x7160fe81b38622) (w 0x72e4d281c985da 0x23e419c832d131a 0x27cc502800112e6 0xbb40d941cd8d46)) (q (w 0x279c0e080848367 0x2d3c2ab85630dea 0x724015408591f2 0x726502800112e6) (w 0x2814000812312e5 0x73407e893b0116 0xac0e489a511f2 0x22e34e8039155e)))) (q (q (q (w 0x26940fe82ed169d 0x23e419c832d131a 0x3f6502800112e6 0x44b981010055) (w 0x349c33c4101940a 0x2cb41538233084a 0xc6c07483fd162a 0x190c2e780e5076e)) (q (w 0x215a074cb071106 0x22ec6128cf10742 0x34fc41a883710de 0x3a449d85b70a0e) (w 0x17b42e3840d0c5e 0x27cc2db81d9156a 0x25cc32185cf0c32 0x208c0cb8a050002))) (q (q (w 0x1a8c5088b0710c2 0x275c47c8101134a 0x284407e872d13ce 0x122074c6f90e56) (w 0x2aba024caf51486 0x22c53a802501d2 0x3a600380390d3a 0xbb417f8d150f81)) (q (w 0x23e419689a503fa 0x2ac2b08d1a81fb 0x1f045198e1a8157 0xbb401882ff008a) (w 0x394617404583fa 0x1c040bd41018352 0x2ca401685dc832f 0x7bc437869905de)))))))) (q (q (q (q (q (q (q (w 0x150429c805d05fe 0x29400e8839106a 0x30bc466850717ae 0x65c4f38a590382) (w 0x2694080893b0ade 0x2ac5088643008a 0x44b980fd11f2 0x2d401b402d940a)) (q (w 0x21417f893b0f92 0x279a022c1fd05da 0x21f42ab81c11a36 0xecc02289a50c62) (w 0x25cc07e802d1432 0xdf41ac80390002 0x25645d488f9140a 0xde44c6837f1236))) (q (q (w 0x34ba016c69d01d2 0x213c46b8597010e 0x24ec63f8a830322 0x279c0cb853d1682) (w 0x941fa83f71422 0x1be4395872d14ea 0x275c48d8ba9005a 0xdfc34e88f912b2)) (q (w 0x25ca016c00701d2 0x15c01540458002 0xd641bc8045131a 0x1a74502802d0116) (w 0x284402a89e680af 0x15c395872d14ea 0x1c01680390d3a 0x1de46fa891a805b)))) (q (q (q (w 0x8b449d87a9024e 0x235c1ab8063028a 0xa9c1f782cd05be 0x41c4f3403992b2) (w 0xedc31d893b1a86 0x24ea02bc9590342 0x6ec0d189e7020e 0x158408288d680bb)) (q (w 0x54c49d8a61035a 0x15c201805d1236 0x1a8c4f981d90072 0xbe41a389fd0bf2) (w 0x1a7401680f3043e 0x24ec6038c6c80af 0x2162b081070216 0x13842d8855701b5))) (q (q (w 0x153c14382430c7e 0x28444eb808513ce 0x1c0407b40858b76 0x6245c7408b8ac2) (w 0x2b9c44840a580c6 0x2b14541886309fa 0x13f4316815a8157 0x15ac2b385331d0a)) (q (w 0x58406d85090b62 0xd5c59e81f50646 0x29446b8c6d09da 0x54c49d808b13ce) (w 0xfbc1fc80851236 0xd1c4eb8a05054e 0x1e8c0ec8a11043e 0xbe4055806b1062))))) (q (q (q (q (w 0x15bc06d408581e6 0x2984045891a814b 0x24ec1db840300ba 0xbe41a38085014a) (w 0x284401680f3043e 0xac34e89d700ae 0x1dec32940578d3a 0x6b45a088d7105a)) (q (w 0x246c0a9893b14c2 0x138459b405d80ba 0x33c46280ed0266 0x2874297816102ca) (w 0x235c63682d506ae 0x8b40fa805300c6 0x18c415383f9167a 0xbe41a383b901e2))) (q (q (w 0x2160ec80f3043e 0x1e8c04280b10805 0x27cc33080ab0ee6 0x286435183b90bc6) (w 0x27f44eb834700ae 0x3cc34e82f9043e 0x18c0a24057805a 0x2fac1db88d71276)) (q (w 0x10041c48139134a 0x2164ac8a0500ba 0x2692045c0b10801 0x22c1c483b91482) (w 0x27cc05587cf0ee6 0x15c0428a190d46 0x202bc69d005a 0x15c0224001940a)))) (q (q (q (w 0x30a022c69d140a 0x13b42a2854b19e6 0x14c03188d709b6 0x114557405781e6) (w 0x279c2ab8056808b 0x1de4047850701f6 0xc143e087c9145e 0xfcc35189f303b2)) (q (w 0x24ec4c6835913ae 0xde41bf891b02a6 0x28b45fe89a480af 0x62407f8773158a) (w 0x15c2028c6d00c6 0x1740a9893b0762 0xdbc1be835913fa 0xdfc48d89591752))) (q (q (w 0x1a740228379131a 0xecc0b44057805a 0x25ca045cba906fa 0x286402b80a58002) (w 0x27f44ac80450116 0x85c0ba40458d3a 0x59c4f940578646 0x1be4502898d0d46)) (q (w 0x1a9453a869d004a 0x1a743958a11005a 0x1a740524045808a 0x7644f94045808a) (w 0xe64c680390d46 0x2634045c0db0055 0x19b446b40b18d3a 0x14240298063084a)))))) (q (q (q (q (q (w 0x1dcc418840d01f6 0x16dc0ec80ab15ae 0x87c2e7861913e6 0x100c01c86a3131a) (w 0x15bc4f3893b076e 0x2141a380b10106 0x2634079821f00ba 0x22a01cc02d0d3a)) (q (w 0x4c2042c6310aae 0x2144d2808b83fa 0xb44c680391432 0xe6352869d140a) (w 0x64b9869d0001 0x32201cc69d0072 0x1be450280f702ce 0x263453a872b1422))) (q (q (w 0x1cb44f38025005a 0x1a744eb80450072 0xe6352869d014a 0x2ea4140812300e1) (w 0x28141ac898d12b2 0x1b44701407186f2 0xbc435f8d78810b 0x28bc0bb803f1556)) (q (w 0x10543e087c7158a 0x76456b83050832 0x7fc239403f8b6e 0x190c01f82e302be) (w 0x15ac2b380851422 0x279c02e80710aae 0x2ea414080f3011e 0xdfc48d898d12b2)))) (q (q (q (w 0xb4502835906f2 0xfe34e80450072 0x11f42ab81491275 0x279c01f8a190c62) (w 0x281404589a5011e 0xdfc48d802d008a 0x1a7401c8379131a 0x279a01fc69d0002)) (q (w 0x1be4396802501ee 0xe41bf891b007e 0x96003802d0d3a 0xaa016c7c30609) (w 0x944c680398286 0x1c34e80010d3a 0x1c4dd40018d4a 0x5f2000c69d0002))) (q (q (w 0x18ec5fc402589b2 0x4e0098056807f 0x1162fb85f913ad 0x140c2ab8b9d00fd) (w 0x28641ba89e70a32 0x24ec20685330052 0x20ac1f684ff09fa 0x1f043e48a2f0ef2)) (q (w 0x281402280f3060a 0x1a2a014c1d90002 0x269202ec63b04da 0xe2402e8bf91bb2) (w 0x32ac32a8a7b0aae 0x21c6f6405d92b2 0xaf401288d7016e 0xe6c0bc87c5054e))))) (q (q (q (q (w 0x22ac49d891b04a2 0xf544f38037141e 0x23e44c68359008a 0x4a404c88c4804b) (w 0x2a54038c14b029e 0x86c01f86d280ff 0x10dc462829b0a56 0x358c2f286390bce)) (q (w 0x32ac32a8a7b00ba 0x14c201fc9590e22 0x195c6b0405d825a 0xd5c1e082ea810b) (w 0x18ec12e812d00ba 0x2b2c0c688c50da6 0x42c482151236 0x21434e8a1912b2))) (q (q (w 0x15d402e408b99a2 0x18ec02f825d1276 0x2b2c47c86d3118a 0x25640008a0f0a9e) (w 0x1094403405d8d3a 0x13fc2b7840d0a06 0xdc517882b1276 0xa43e087c914b2)) (q (w 0x17448d8361060a 0x4668808b13ce 0x21450c8aaf03b2 0x176022869d13ae) (w 0x4e449d80ef006d 0x1744d2839502aa 0x28645578001140a 0xa4c345405d8d3a)))) (q (q (q (w 0x246c1b98659051a 0x1b3c0148025042a 0x114000805d06b2 0x2abc0ec89d712b2) (w 0x3912012c69d1432 0x4c038819d1836 0x5644ac80e5033e 0x85448d8085140a)) (q (w 0x28644f3837511f2 0x1b1c4f3816f0df2 0x286401287290d8a 0x2abc4eb89f3007e) (w 0x9600080450d3a 0x5dc2cf887b1341 0x20b441482f10f96 0x105420c84fd015e))) (q (q (w 0xa60ec85b715ae 0xfe1ca81b11d29 0xdcc1c1865d17f1 0x1761c487c4808b) (w 0x2634042c71101b5 0x1a74388808313e6 0x11405f891a8107 0x7644ac808306b2)) (q (w 0x1c4434e898d13e6 0xfb40558772808b 0x14cc09e40838002 0x1b2c2d58755023a) (w 0x10542ab856d0f92 0xc143d188310832 0x5e40558ad7010a 0x2964507891b06c2))))))) (q (q (q (q (q (q (w 0x4502808311f2 0x13ac38885b703b2 0x279c23e893b13ae 0xc342d540859432) (w 0x1de41f68a590117 0x1b443e087c9145e 0x24ec0428359060a 0x1144f384eb08fa)) (q (w 0x44eb8a190e22 0x944fe898d03b2 0x1c92022c69d13e6 0xbc43a58b290552) (w 0xc144a9830106b6 0x18ac6a488670f96 0x106401485330da6 0x20c436585b715ae))) (q (q (w 0x405587a303b2 0x1b2014ca050cd2 0x117c64f40858336 0x254c448835b0c9e) (w 0x14d43e58863060a 0x141c5eb88391062 0x7640008ad7082a 0x279c052c5610b6e)) (q (w 0x292058c6690e52 0x5cc70140a58cd2 0x3cc28380f90aae 0x235c15e87c4816b) (w 0x24ec0b981bf0736 0x2d447c80370ff6 0x1de441584fd0a66 0xc143e087c9145e)))) (q (q (q (w 0xd640ec800113ae 0x2c401480a513ce 0x27cc01289fd008a 0x752014c69d131a) (w 0x2bc20a87c10a6a 0xbb40448ad30602 0x27f401481ca808b 0x9434e898d13e6)) (q (w 0x1a744b940258d46 0xe44b94025804a 0x9434e8029931a 0xe64a988b2804b) (w 0x290c2b087dd18fd 0xc1405784fd1046 0x1c1427e882d0f96 0x2cf43ac85d8814b))) (q (q (w 0x2fe433083728163 0x7644cd894d13ee 0xe0c17f830505da 0x221433a40b586b2) (w 0x2ae36980ab0c56 0x2de1b0818b16a1 0x11205fca2b1a91 0x7640d881fd1c36)) (q (w 0x32e44588cac808b 0x19e43248e848187 0x2e341c08b2d0d96 0x16543e087c7145e) (w 0x76415f8add060a 0x36f41c78aaa8193 0x1f1c5178d2b02ee 0x18bc04e83010f82))))) (q (q (q (q (w 0x13c05f841903f2 0xafc2db864315ae 0x14d429d85610186 0x46204ec1d9014a) (w 0x2e3a061c33501ca 0x16a067c063032a 0x13f40578a8300d6 0x172a035c5670ad6)) (q (w 0x10b41a4888510c6 0x42b5856700d6 0x7dc3a584ee80d7 0x2cfc63886cb07c6) (w 0x28cc5178b8d0fce 0xc043e087c7158a 0x7641768089072a 0xc0417880ba8113))) (q (q (w 0x2cd205dc7a10f82 0xe440fb8b790f4a 0x1e8c41886ca81b7 0x3b6325835081d3) (w 0x13241c8838b1219 0xf42077c3e907d6 0x4ea04dc09b04a6 0x1da441840f780b2)) (q (w 0x2f5c00185070a46 0xe64459400385e2 0x140a07dc3e312a6 0x3f60ff8431027e) (w 0x318c4298a730ced 0x1f472d8c7f10ea 0xe641ec876d0f6e 0x41ad835f0ac2)))) (q (q (q (w 0x22d42ca87508203 0x190c69183530fd2 0x19247214105857e 0xd7c08083d90f6e) (w 0x41cc838f0ac2 0xe00180008203 0x368433a848518dd 0x66403488728217)) (q (w 0x4763e5895280d3 0x16d2091c19916d5 0x42a093c511036e 0x20a43e5838112a6) (w 0x7c085c2bf105a 0xba00fc56b0ace 0xbe3dc8c6f0a6e 0x19e4017811d1119))) (q (q (w 0xac4277402f857e 0xd840c98824823b 0x157c00b412d9682 0x396c5c780590082) (w 0x1c3415f8a050332 0x5e4b9898d03b2 0x2314192865f1749 0x11d2098c5490aa2)) (q (w 0x53c0388125012e 0x15c10c8e450296 0x67c07289590646 0x139404a80a880af) (w 0x66c19288d7010e 0xd641b98add1036 0x1c60cf870d12b2 0x15e1e5813100ad)))))) (q (q (q (q (q (w 0x141c2c7855f01dd 0x2b1451788550fce 0xc0429a87c10f92 0x15c4d282ed015e) (w 0x76400b88f900e2 0x246c4eb8a0513e6 0x284415f870d025a 0x44c68973004a)) (q (w 0x15e35181510d3a 0x1f2038c563147d 0x21543f583e9072e 0x158c38687a9171a) (w 0xe3203ec35b030e 0x1d6a04bc3971b6e 0xc0427f82f10832 0xfa43f38ac51506))) (q (q (w 0x25a054c70d0206 0x8b401e80a90726 0xd7c038807d16f2 0x61c15f81d915ba) (w 0x24ec01585630e1a 0x284450285cf00ae 0x44c68973004a 0x191411e40578d3a)) (q (w 0x215c58180ba80e3 0xd6c038804f03fe 0xafc72d8add06be 0x2b5c20a84190e1a) (w 0x2ab203ec1d90b6e 0x1c40278da110ae 0x16dc15f835f06b6 0x2de42e98da08153)))) (q (q (q (w 0x28bc5c683810a06 0x2a418287c10f8e 0x1c345eb85350b2a 0x7642db8ad7082a) (w 0x155c4068ba48153 0x67c072807d0152 0x5441e5801711f2 0xafc386812d1236)) (q (w 0x281402289a51422 0x5e4c6897313fa 0x24ec0c3810700f9 0x28444b98a05002e) (w 0x326a00bc9fd131a 0x28bc5628b7b1446 0x396c1f587e50fce 0x1f604a8494808b))) (q (q (w 0x9402b80170055 0x269200bc69d0002 0x401b847d009a 0x1364f38713140a) (w 0x20c3b98ac50169 0x15e2dd800107da 0x16bc0378e2d0545 0x1be47c8a59036e)) (q (w 0x1c4c4eb854f00ae 0x2864026893b13ce 0x118c2ef845a80af 0x1bc42b988c509c2) (w 0x20e38986f301e2 0x1034041817900b9 0xfb427f805314b2 0x2e343bc882b045a))))) (q (q (q (q (w 0xd8418287c70f92 0xafc0ec80571236 0x24ec4f389d70002 0x25cc0158a19009a) (w 0x286400b80251422 0x2e5202bc69d131a 0x1bc0008e6b00f2 0x275c50281370a9e)) (q (w 0xc3202ec9e70e26 0xe243e086f3145e 0x246c1b087c5060a 0x1c4c00082bf00ba) (w 0x2b5c026893b13ce 0x76450889fd0b6e 0x235c2a78e0080bb 0x5e40c18a591236))) (q (q (w 0x279c4eb817302fe 0x1bc02e802a80df 0x1c4c026893b00ae 0x944c6801713ce) (w 0x1a7450c89730002 0xd7c01e8096802f 0xfac1f48b79045a 0x76415f87ef0f56)) (q (w 0xd6c07680aa807b 0x14d4064835906be 0x76405285330a76 0xac0008703057e) (w 0x1cec5088a050b9e 0x41ea86d50b12 0x16546de8e34809b 0x1f1c0228a2f0702)))) (q (q (q (w 0xe429d85350f82 0x4141cc810100ea 0x27f4321809d01fa 0xafc5028561009a) (w 0x1160008a110e06 0xafc09b806b02cd 0x1360ec80010e06 0x246c1b0818b15b9)) (q (w 0x281402288f9009a 0x284400b870312e6 0x1a74000898d004a 0x33413e814c809b) (w 0x116c05685a10516 0x10dc10c840d00a2 0x56c72284ff00ee 0x16ec4ac862b0926))) (q (q (w 0xba202bc0e50356 0x9fc03b81630182 0x1fc04c8e45029a 0x16842bc8575118a) (w 0x14c202ec54f0356 0x9fc462807f0282 0x16b417484e109ae 0x2564009805d04b2)) (q (w 0x15c2a780e50356 0x25cc4c68d7303e2 0x153c07281ab0b76 0x279c4eb83d50d8e) (w 0xafc04489a5139a 0xdc5088703140a 0x5c022804d01e6 0x1a744c689730002))))))))) (q (q (q (q (q (q (q (q (w 0x1d841054013804a 0xf8c20c839900da 0x3a45bc822d09fe 0x2b145c6882b0fce) (w 0xc140c787c70f92 0x4c48d836115ba 0x7642e7804d01e6 0x25cc50282bf0112)) (q (w 0x9450880170e06 0x4e000869d131a 0x192c281823f12dd 0x20e444688bd0fce) (w 0xafc01e83e90fd2 0xd7c1cd856f0e06 0x29c19d403786b6 0x10dc10c805100e6))) (q (q (w 0xf604381131c8a 0xf446680d51709 0x60c46b84ed04b2 0x1b545028359006e) (w 0x24ec4d285bb0b9e 0x2a3c1824037836e 0x246c2a78036807b 0x23e452c803d06c2)) (q (w 0x4c49d805f0736 0xafc50281d90112 0x279c508870313ae 0x25cc0008017008a) (w 0xac34e8025131a 0x1c0c0b340138d3a 0x62c1c78b4a8057 0x1ac71c805b06c2)))) (q (q (q (w 0x23e4015856b0ace 0x13c0fc81ff140a 0x76405f862d0c5e 0x415f86430e06) (w 0x1a745088973131a 0x2e442b402b804a 0x2bd45218c9719e2 0x106401580f30176)) (q (w 0x2b5c0ff862f0c5a 0x7642db804f017e 0x11438182bf140a 0x190c4b9898d0002) (w 0x1a74508801313fa 0x7a015c017004a 0x378200fc0010e06 0x1e844118a9900c2))) (q (q (w 0x7c00180f7160e 0xafc50288f9016e 0x263400080450e06 0x4c4fe864312e6) (w 0x5c012869d1422 0x10bc08540038056 0x28bc521850319e2 0xde32187031046)) (q (w 0x150c3198bb319e1 0x14dc3b6881910ea 0x8aa026c7030732 0x21d4029876d03f2) (w 0x19d4212863308b6 0x1eac41983810a06 0x22f445b88b9097e 0x121c0268d2306a6))))) (q (q (q (q (w 0xdc27f84fd081a 0xd841af835b003e 0x190c0008703057e 0x290c06c8502809b) (w 0x1f0407d4051945e 0x13f424380510fca 0x7c07e803709fe 0x190c0008703057e)) (q (w 0xf40eb87f4803f 0x21c46b403d88f2 0x109425f818f08b6 0x1f9c2818da107d6) (w 0x1f1c5628a2f0702 0xf41cc80390f82 0x13f420684870a72 0x281407e803709fe))) (q (q (w 0x438189d7057e 0x359c01740378c86 0x13fc27e84870a66 0x159c49d810b0356) (w 0xdc2ab856f0ad6 0xc4e6804d003e 0x4c4fe86430056 0x25cc502804513ce)) (q (w 0x5c38189d7131a 0x4012869d1422 0xbfa001c69d0052 0x1f9c5218ac516fe) (w 0x1f92009c3e30fca 0x1cbc1e24017960e 0x963808146803f 0x192014c011025d)))) (q (q (q (w 0x61c261402b8aca 0xde30f822e805f 0x395a01cc62100e1 0x31a4216403d8e02) (w 0x1366348524808b 0xf2028c5130d75 0xa02bc5611aaa 0x1a745028001000a)) (q (w 0x4a40b640018d4a 0x46c25c845a8007 0x16e021845c800b 0x1760fe853f18c1) (w 0x202fc4d71b2d 0x6dc67d4001800e 0xbc41e98300800f 0xc140ef803280cb))) (q (q (w 0x2b1471840338fb2 0x1b6103859c80d7 0x14dc1f2811d07d1 0x1c615d853680df) (w 0xfaa019c4ef0065 0x13ba038c3e500e2 0x1be03780710496 0xc7a00cc12b0031)) (q (w 0x2c6418240718342 0x1ce08c8053045a 0x399203aca8f0475 0xb407f4079958a) (w 0xb60c581d906c2 0x1ee202ec3a700b9 0x15bc5c1407f99e2 0x22616082d68107)))))) (q (q (q (q (q (w 0x33f204ac32f18e5 0x1cbc5094097865e 0x12c42d6409993d2 0x17c42f2409d8af2) (w 0x192c3248036814b 0xe6c35e86bf0dce 0x222a053c5e10ade 0x1cc45a140a98a22)) (q (w 0x12a055c335036a 0xa6c10e8d17000e 0x1444193831f0642 0x183c0284007866a) (w 0x2d61a18731015f 0x2de0cc82bf171d 0x338205cc42516bd 0x6546f840bb8e06))) (q (q (w 0xadc02c83a8817f 0x2cf411482f105de 0x338a060c1d91cca 0x442040c98bfa) (w 0x10d4673400f801e 0x76403240cd8bfa 0x36616589f080cb 0x3b60fe84291731)) (q (w 0x35f2009c8ad0025 0x18f414c40ef8306 0xafc0cc806c81e3 0x3de000898e81e7) (w 0x3ba07dc0d50225 0x2f4437840fd8fde 0x40e06881fa8203 0x22e429b84c500fd)))) (q (q (q (w 0x21bc316862f0cf2 0x311c612889d1106 0x190c2b087050092 0x132c6d040498b6e) (w 0x281c06c8bea80ff 0x14342fe86ba81b3 0x41e2768d82820b 0x17e02f85750029)) (q (w 0x27a2085c56f0fd1 0x284c4ba89d900fe 0x33623780cc80ff 0x1ba067c2bd019d) (w 0x1c34079406f8e06 0x17e02f85ac81e7 0x3a08ec46f0aa9 0xbda007c129024a))) (q (q (w 0x151c6c341258e5e 0xcd405480068257 0x2a61978b42800f 0x212085c39b0215) (w 0x2a0450d40858332 0x4b6253833501ca 0x6a001c19f0005 0x287c4de401b9412)) (q (w 0x2f7c50d412f8686 0x3402098c389072a 0x4ce1b484ed0a5a 0x14cc29c86051b21) (w 0x28244ec84fd09fe 0x4cc67d81c6826f 0x28bc4158c71026e 0x287c3e087c91466))))) (q (q (q (q (w 0x247417682f90356 0x1d1c0fe8b788267 0x17f44fa897513fe 0x2d2a09cc6090c2a) (w 0x6dc4de88ad0e06 0x4ee17681730382 0x293209ec01b12e9 0x28c729413f8d52)) (q (w 0x28e09f898f05da 0xda44ec413f827a 0x4c4099813f0256 0x144457d857b14b6) (w 0x16d42a6891c8263 0x27645628369143e 0xbb451c813f0f9e 0xd0c08489a7137a))) (q (q (w 0x542888a5b066a 0x16d2099c5770ae6 0x4362888557021a 0xe245c68c5d0639) (w 0x55c3e287c7134e 0x26f415e88ad0ea6 0x6fc0e0891d11b2 0x23a20a0c173036e)) (q (w 0x30fc46c8c1516a6 0x139c27489d918ae 0x50408684bf06d2 0x4cc34f8b8b13ea) (w 0x4f42bb8573002a 0x315c075410d94b6 0x33bc2fe89d901d7 0x296c01184af0d02)))) (q (q (q (w 0x27d409e8b8b0d76 0x144437986ef0d3e 0x6ac0a0893c8267 0x1a7c5c589f50266) (w 0x1f12099ca5b027a 0x22b41c48145831e 0x30fc0ec86f3123a 0x13b44fa812b11b2)) (q (w 0x276400f869f06d2 0x269c4de8023027e 0x4cc19a83430212 0x4262888a5b027a) (w 0x4242bd810d1279 0x2e2c0a089f48213 0x29e44d383350d3e 0x247449e89bd06c2))) (q (q (w 0x4f40db81ab0382 0x1c509410d94b6 0x29e403989a7057e 0x144417c813d115a) (w 0x2a6c0438100800f 0x20ac52081370712 0x1f043e48a33145e 0x20844d382ed0602)) (q (w 0x3740638007137a 0x296c17c821f123a 0x4f45c588650232 0x424288810d022a) (w 0x2f4c58b8e7a800f 0x120427489d9187e 0x1c2a6812708ae 0x14c2bb8573002a))))))) (q (q (q (q (q (q (w 0x1aec08c813313ea 0x296c09e821f0d3e 0x1e08681090a22 0x2b1434f8e6513e9) (w 0x26f41768a390f9e 0x1c19a8343134e 0x26f2003ca5b027a 0xcd41a189a70262)) (q (w 0x1c49e857b0266 0xaf40a240078212 0x2e2c231808711b2 0x28cc74a89ff0bfa) (w 0x2474456812f0f82 0x542da854d0922 0xbb4288813d06d2 0x269c1ca833d131e))) (q (q (w 0x286c1a189bd066a 0x30fc05d4073800e 0x7c45684ed1426 0x1cc2ba812b0b66) (w 0x269c0038a1b027a 0x263c1a189bd066a 0x6ac2888cff067a 0xcd409f89a680e7)) (q (w 0x23a45a98c0e8177 0x2364033869f18ae 0x139c2748a13187e 0x394a063c9d9027a) (w 0x23642998067194e 0x31c00a84df095a 0x144409e836913b2 0x2762063c4bf0356)))) (q (q (q (w 0x341442040dd827e 0x294c5ec80e301ee 0x115c4fa89ff1d1a 0x1aec07a8105187e) (w 0x37403984eb09da 0x1c50d8511027a 0x2f405940738356 0xa740b58cfb0167)) (q (w 0xcd4350800d0186 0x14b403989a701ca 0x31c23b85750256 0x2f5a006c1ab0a22) (w 0x16d401185330aae 0x3628881ab001a 0x2c3a039cd030009 0x16d408c80050966))) (q (q (w 0x6fc27680870046 0x1608280f50a22 0x144401180730b69 0x1e22039c10501ea) (w 0x97c04f8d0b00f2 0xd4c38189bd0342 0xc741c48073097e 0x269c02781f5023e)) (q (w 0x21a402e898f123a 0x3a34420801d1a0a 0x3449e895d1412 0x190c07a89f50a22) (w 0x27fc0038a1b1426 0x1461f88d9020a 0x42a00ec13d1536 0x5cc0e089bd0e06))))) (q (q (q (q (w 0x3449e801d00e7 0x1c50d8a130c86 0x1461f810513fe 0x1ca00ec13d1536) (w 0x17412640738c86 0x4400480730232 0x1c50d8511003a 0x3d44fa800d127a)) (q (w 0x30fc509810513fe 0x1609e8a9b000a 0x161a004c05d13fd 0x8c2da852b023a) (w 0x40c5c581410a22 0x244d3820f14b6 0x20422b80771082 0x2a6c4fa8a13000a))) (q (q (w 0x286c09e80f5020a 0x1aec006893d000e 0x3ac4fa40058a22 0x276409e869f1716) (w 0x55452d4005800a 0x296a004c93d134e 0x362c0644005800a 0x1a7c4fa81b113fe)) (q (w 0x142c21289a7043e 0x2ec4ec811f0a22 0x263c52087d3106e 0x286c1d3813d067a) (w 0x269c006893d000e 0x2102002c005066a 0x40c43289ff1836 0x276405d8009008e)))) (q (q (q (w 0x1c6450d86f90a22 0x142d485890132 0x364328840800f 0x269c19a80d70032) (w 0x236407787e50106 0x4f400384e109da 0x162452786f90a22 0x5442d485a10b4e)) (q (w 0x1438c8a1b0ade 0x2945e989f4800f 0x11c3f389ff1506 0x135c46c89d901de) (w 0x1c26f84ab095e 0x1c6450d856f0026 0x293c04c82bf0df2 0x1e09e8589000a))) (q (q (w 0x4646c801701dd 0x29c4fa401789be 0x22ec21c80a51832 0x39c4ff86410702) (w 0x11c1a98835106e 0xafc4ec85070012 0x83a004c56f02a2 0x20c4d3833510d2)) (q (w 0x13b446c80ef0fca 0x4c00380170012 0xafc37c85110ade 0x4f42c48a4f0132) (w 0x1c6450d85a9097e 0x3c0a54007800a 0x22b426b84e101aa 0x4fc67089d906b2)))))) (q (q (q (q (q (w 0x38c06f89a71082 0x1c6450d86f901ca 0x16245278099057e 0x142d485a7027a) (w 0xcd406b800c8013 0x2b404d400d8a22 0xc1ac8aa1029a 0x71c67d8ce10252)) (q (w 0xa417c8a1b1082 0x1adc4324003934e 0x13b4014800d0006 0x1be4288836909c2) (w 0x26415f87330e32 0x169c09e8589149e 0xe00285a90b42 0x210404680bd1451))) (q (q (w 0x3e0218320801b 0x45443289a7001a 0x276405d813f0232 0x4f4288821f0006) (w 0x2400285a90b42 0x2ca001c007127a 0xc6c0b8809d0096 0x39419a80c3053a)) (q (w 0xe541cd89a7127a 0x162452785110712 0x16842d387191436 0x296a003c0050b52) (w 0x4a001c0070006 0x1ec0084007823e 0xe6c00980d50236 0xcd4107893d023e)))) (q (q (q (w 0x286c37c851101ca 0x293c04c82bf0e32 0x296c09e8589000a 0x10945ff4009821a) (w 0x47c077850b11b2 0xdc453400d927a 0x159c2b589f501b6 0x118c285840d0842)) (q (w 0x21046728081084a 0x4e400680e301be 0xc288813f13b2 0xafc670835b072a) (w 0x218c37c813d0132 0x1f943e988370f9e 0x244d38d9f1466 0x293c38c8a1b14b6))) (q (q (w 0x3ea004c589000a 0x10dc420400d8102 0x34089846101a2 0x20c12a893c8023) (w 0x8b442087a104d6 0x34008805300ee 0x76403a8359115a 0x1be428889f5019a)) (q (w 0x24001813d057e 0x4e41ca813b05da 0x1c6450d813f13b2 0x16240028099149e) (w 0xfc72940038d3e 0x293c09e800313fe 0x1438c8a1b0b12 0xcd400781188007))))) (q (q (q (q (w 0x7d458e83e2801b 0x21040688321115a 0x4544328053001a 0x3619a82bf0232) (w 0x340db81ab000d 0xc4d383351bde 0x1c6450d86f90a22 0x145278099057e)) (q (w 0x296c004813d0b12 0x11642488ce68007 0x27d40d98a5a800b 0x1e09e81fd0d3e) (w 0x296c5c580b90191 0x4f410f850d1b16 0x1e00389ff0616 0x4f400380a313b1))) (q (q (w 0x27640a18a5a800f 0x2634f89f5027a 0x2a0c0d28af909f9 0x2fc0168773123a) (w 0x26f4275813d00c6 0x27d4350898f012e 0x284c286860f0d3e 0x162404c8007134e)) (q (w 0x3600188fb0012 0x155c27e842514c5 0x49400f8533000a 0x13ac00688d9035e) (w 0x1434509860f0d3e 0x28bc04540058012 0xfb45ca87710a66 0x26f4002893d02fe)))) (q (q (q (w 0x26430784eb012e 0xc47d85891426 0x242868007134e 0x360908ad0800b) (w 0x13f41ef80450a05 0x2a0c517888d060a 0x1e8c3d087ab158a 0x1094016822d171e)) (q (w 0x1034231845900a6 0x3e15f81d9001a 0x18ac299807d00bd 0x1434541806b09fa) (w 0x4f40ec800d081a 0x3142008c00909da 0x1e8c418822d00a6 0x5fc48e893d0022))) (q (q (w 0x3420681730316 0x33c46c84ed057e 0x23ec286800503b2 0x46004813d0006) (w 0x286c49e8719020d 0x1f9c3b9806f07da 0x143400188fb1412 0x13a009c0050012)) (q (w 0x1f640198d0b0c8e 0xbc43a58013158a 0x27fc00684191412 0x2364276800f0bfa) (w 0x242c4850d019e 0xafc0088b8f00b2 0xc47d81d9000a 0x2b14009400f827a)))))))) (q (q (q (w 0x3c032874b0602 0x23640088b8f00b2 0x3420c82bf019e 0x140ec800311f6) (w 0x290c374400f827a 0xedc3d08a1b023e 0x57406083890772 0x18bc34b83591a16)) (q (w 0x2b140358e65060a 0x27fc0ec821f1412 0x70c5e385068023 0x20c404488d909da) (w 0xcbc08280110f46 0x106400789bd149e 0xc47d8589001a 0x242868007134e))) (q (q (w 0x394c09e81d9000a 0x2ee449e400394b6 0x21da002c3890736 0xc25340078aae) (w 0x2632a87268007 0x1a5c52180050dc9 0x3e27f8ad11046 0x46001837513d1)) (q (w 0x22dc22c883314c9 0x1400786e7081a 0x296c5c586830c82 0x144c19a86bb0e4e) (w 0x27a43828561094e 0xf8006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,253),(1,2064609),(2,76171513938513198334877759),(3,9445881522195016720479),(4,9408961006405808873569),(6,55529901039652),(7,41875570502413331159956646558635139113),(8,138546988458009),(10,138553096519884),(13,2064553),(18,12987079847173117673545),(21,12987079847173117173777),(23,572010484359241759),(24,56628540227591),(26,70126110225834137407889544),(28,34156250045217882449068076),(30,314470926191611300160465256496),(32,53332622712857),(36,2576145826152975343767178453581862),(38,8276134280848591201580243342630960),(39,33249260523574189116170278),(40,9445854489603344892057),(42,572019281996030025),(43,5050891988823104936142200549916720),(45,70125372288515545213755527),(50,3726481016211716120595),(52,316941969976531219095784595481),(54,316946806270182060710733152288),(56,7121271975400181088406),(63,7464550728467428766706203035025473),(66,653661659850430338636724617220),(71,6509797401),(74,1121502422369558678),(80,38689352906871869996138569),(84,633900564638585650286750335133),(85,75264524470949538398707865),(87,9445854494551147217049),(88,255046177085610725577148669990),(90,1121528811856863385),(91,34155733365220092022038536),(96,6247715052584037004448096462356505),(98,103065095523207539039920145),(101,66797874355108026534985801),(105,12101501001654058950673),(108,633883637574137173534135525521),(116,228701170335751),(118,463910897484972073),(120,77380144830927622167199917),(121,279807697917627077078959857689),(126,130870942632534541198417937),(128,5192928280497533648345992797618320),(135,188569801343012),(145,34155733401264833905893401),(150,1135007722082869374),(154,544759509646406076895413289100),(161,55530236583977),(187,3481957),(189,576514084925857821),(211,1148554806459359385),(226,3800484172986658996265),(270,1035923583082487942),(294,9297848146915528572982),(301,576514083986317329),(305,22952026143),(321,1387164214258737193),(335,131404995559591),(366,4563664921),(395,1121523314164293758),(448,3481969),(471,2064613),(537,1135007722082852996),(544,4722875446258897117216),(563,38689795655752886191358025),(566,1837526928123871308),(572,69825901223998),(575,53328461668377),(588,846783027168961053593396903942),(595,2064632),(602,70126184012810432111771782),(612,12987084350772744921120),(631,14905446628856040955950),(633,39881383643391652943156546327947608200),(706,1837526928593756238),(813,9445881516149314142367),(913,141303955308656),(915,1121527164670107745),(929,216055242866692),(934,224851335888900),(945,3350793),(957,3547417),(981,3547433),(988,1824016129241759820),(997,3547445),(1018,262473514794756239832910438404),(1028,3481929),(1045,3514709),(1056,138548264091780),(1073,3416421),(1074,7969822190145161576581),(1129,869295895434592406),(1193,1387144422915153961),(1296,188023401332809),(1297,188023401357391),(1303,3383639),(1305,3383607),(1311,6308495385),(1318,1482872),(1325,2039860),(1332,141304358969408),(1335,4722938493354742628384),(1345,3416405),(1356,12544236369668858757124),(1378,3416373),(1384,37386952523812),(1390,316946805937996533502375698464),(1417,65289410566464070132859025),(1424,77380144655275140729553056),(1426,316941969976531219095985848328),(1436,13134536697924198768681),(1438,10920927384338698674214),(1440,22817808413),(1452,186923755470921),(1454,633898145016036472505312231584),(1464,316946806196395083316181991456),(1477,16710443045),(1478,3481897),(1479,1771072098454196133896),(1480,22884384793),(1481,51681744388121),(1482,6174277657),(1485,1387212592636117028),(1491,1157562006184059030),(1513,22817841225),(1522,109413756493959),(1525,633883637721715641268445642897),(1528,9445881505702342918306),(1548,111225898279994890608189481),(1567,1135039057156775977),(1569,6494006103054195196039),(1579,138553767559237),(1591,4021840617514677665836),(1599,576514084926357536),(1617,277330608654923736974124187664),(1641,316932297389238548562901729288),(1650,8560262142083443769477),(1654,1135039060378656865),(1669,262474420123940274566078980100),(1675,7969822202789545279623),(1690,1121496924274548889),(1691,55616491367525793297211525),(1700,1603340847884836900),(1725,75263602133731558665928852),(1750,65289410679070554162667655),(1791,187470759501860),(1805,170427993604115),(1833,16913473636),(1837,70375254482976),(1842,1387164214124494889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1652298 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x4e4ba8b8b094d 0x141c00982ed021d 0xebc14189f4802f 0x105424c401992ea) (w 0x3a45e982ed15a2 0x1f245628a2f1056 0x27d40ec80190f82 0x5c2af8559075e)) (q (w 0x25d400189e91412 0x7144ba4017931e 0x8454c401985da 0x2e344158e1b0452) (w 0x1f043e387c91466 0xc40fe8ad10602 0x5c4ba801905da 0x5c4ba80ed131e))) (q (q (w 0x2934009898f05da 0x282009c4a70d52 0xaf466940178996 0x45446c805302e6) (w 0x2d0200ccb13022e 0x24f446c853d018a 0x6d40d481bd123a 0x7600189e902e6)) (q (w 0x141a00fc3b90201 0x2d044118a2f000e 0x7400f80d9123a 0xcbc00189e912ba) (w 0x4c4d38a13094e 0x364047891c800f 0xc4f4895d003e 0x4c4d384a7065e)))) (q (q (q (w 0x247200fc00711f6 0xc4f481b908fe 0x129a010c17311f6 0x2e2c5c7402394b6) (w 0x8446c8c3f00c6 0x1c47d801f02e6 0x129c4de897514d2 0x7d40608e52800f)) (q (w 0x284c1978a09063a 0x20e43e587ab076e 0x8c2b084a70a0e 0x27a40c0893d12ea) (w 0x28fc00989a70006 0x1c50d8561137a 0x394a00fc00313d2 0x144c29989d9002e))) (q (q (w 0x21040688d7b029e 0x34dc049837b1886 0x24f416a817b123a 0xcbc04a88d30642) (w 0x158400989a7094e 0x27a45098a1b0e02 0x144c04640178006 0x2c0688d7b0222)) (q (w 0x27d4065814e8017 0x2764038869f06f6 0x21940888513004e 0x129c197895d01aa) (w 0xc4f487010ac2 0x2e00588408043 0x24f462b81851649 0xc6c1c483b700ae))))) (q (q (q (q (w 0x15403389ff0432 0x129c197897513b2 0x1c042b08013134e 0x9e00189e909a2) (w 0xcbc01385131b59 0x9e00989a7094e 0x129c19780210015 0x23642688013134e)) (q (w 0x2472005c00313d2 0x1344013800b04b6 0x25d400b88d9187e 0x27a45098a1b0e02) (w 0x11c4279400b8006 0x53c09a83f508ee 0x144c4ec80250a66 0x1ec04880d90236))) (q (q (w 0x247401580d511b2 0x24f4517817b109a 0x394070824d0a0e 0x129c197895d0016) (w 0x1c042b08013134e 0xc4f48a131436 0x1c00f88fb003a 0x2faa003c9bd1426)) (q (w 0x236434c81bd1736 0x296c5c580d31672 0x20a43e5880902ee 0x247429e8b59105a) (w 0x2d405589d918ae 0x25d400189e912ba 0x1c34f89f50e62 0x129c00989a7065e)))) (q (q (q (w 0x7646ff400b937a 0x263c1ac853d09fa 0x2a45908b5d123a 0x1a7c4fa873112ba) (w 0x98c49e4017865e 0x1dc448e8a2f0346 0x23ec5ca80f90a7a 0x1c005801702e6)) (q (w 0x25d400989a7137a 0x1e00189e9094e 0x1bca005c3cb0de1 0x16c10e40178afa) (w 0x342068323053e 0x394c271897503b2 0x2c32e8017002a 0x1c5c1e5865b0012))) (q (q (w 0x10447d40098c1e 0x2e003800313d2 0x645f280430069 0x34d419081f5043a) (w 0x1a7c19a897501ca 0xd468b40198a26 0xa6c10e8be50086 0x1a7c19a8ba70642)) (q (w 0x3f4651401d8a26 0x141c017853b1072 0x24f40c38a6f18fe 0x27fc00284790032) (w 0x2bc37c8723001e 0x27a4504800b066a 0x19a400989a70006 0x183c21e8975000e)))))) (q (q (q (q (q (w 0x14cc24a400b894e 0x10cc1378b95083e 0x2427180f10c7a 0x23ec32d80150332) (w 0x4b41e58bf1002e 0x158449e8a1b0e46 0x183c00585570ac6 0x269c00189e912ba)) (q (w 0x8c33484a70026 0x7640064009800e 0xebc4fa8c570017 0x264ba80230012) (w 0x8c25381431ca5 0x50c4fa400d92ea 0x21472d400f92ea 0x1d343a1804d0eba))) (q (q (w 0x13bc0428adc802b 0x14d42c287b90ec6 0xc043e4882b09fa 0x288c0fc801505e2) (w 0x20c44428b3d045a 0x106420a81d90f46 0x13a00ac2bf0016 0xbbc68585350072)) (q (w 0x2a0c5628e6509fa 0x7644318d490c5e 0x2c20c8415002a 0x10c40584015857e) (w 0x27fc2db801503fe 0x27d400789d90bfa 0xf5467684a71412 0x284c15f800313d2)))) (q (q (q (w 0x3e4ba80070012 0x27a42b1812d1279 0x5e00989a70006 0x3064322895318dd) (w 0x14ec3e5838100fe 0x119c41c88350a6a 0x48c47d80171442 0x27fc4ec84290996)) (q (w 0x3c2dd85f10c12 0x33b45098975094e 0x27a400383d50012 0x662538a5b0006) (w 0x18244ff805513b1 0x64011800f0be2 0x284c253800313d2 0x7fc024400f8012))) (q (q (w 0x1541d789f5002a 0xafc4f48ced1412 0x1a844c789751426 0xc004800707aa) (w 0x4447d4019894e 0xcd40284011800e 0x269c25389d90022 0x1b5439c800f0026)) (q (w 0xc004800707aa 0x14320803c8023 0x1a447d40058e4e 0x27fc00884cb000a) (w 0x269c25385610032 0x27a41ea8ced0026 0x2450982bf0006 0x16007800712ea))))) (q (q (q (q (w 0x38412680810969 0x5400e840d0076 0x144c4fa86bb0016 0x129c50483350d3e) (w 0xf546768013134e 0x24509800313d2 0x2764007800712ea 0x2e4ff8023001a)) (q (w 0x76400a8059171d 0x1fd2008c199057e 0x216427f8a230992 0x1dc43bd8a83145e) (w 0x2dc07f81d70ee6 0x1fd200ac1991cb6 0x13fc27e853b0882 0x4400a80611722))) (q (q (w 0x2c47d81991cb6 0xf546768a0913fe 0x24509800313d2 0x25d40038023001a) (w 0x3cc2518b928017 0x24509855f098a 0xc4f480070332 0x1943a6401192ea)) (q (w 0x2dc200ac7f508da 0x396c00a853b0912 0x164030801105ba 0x3450982bf1412) (w 0xf540048ced12ea 0xc4f480070332 0x2e2c05b40118046 0x129c00189e90022)))) (q (q (w 0x25d400380091426 0x339425f806c8023 0x3841268317030e 0x69c18f831d127a) (w 0x1aec39386410dd6 0x23ec19a8513002e 0x344ec800b0022 0xafc00780051436)) (q (w 0xf540048a1319da 0x25d400989a7000e 0x6c253800313d2 0x2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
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
  intro h10 h11 h28 h33 h42 h43 h44 h52 h58 h59 h62 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s1652298 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z954,Z4154,Z954,Z954⟩,Z1655,Z2683⟩,⟨⟨Z182,Z3825,Z182,Z182⟩,Z1129,(R u37 Z1906 37),Z2891⟩,⟨⟨Z592,Z3942,Z592,Z592⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3272⟩,⟨⟨Z784,Z4041,Z784,Z784⟩,Z1543,(R Z2430 u107 107),Z3446⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3696,(R u1 Z39 1),(R u1 Z39 1)⟩,Z992,Z1754,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z309,Z3863,Z309,Z309⟩,(R u85 Z1169 85),(R u37 Z1969 37),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z622,Z3962,Z622,Z622⟩,(R (R Z1391 u89 89) u123 123),(R u37 Z2284 37),Z3300⟩,⟨⟨Z805,Z4060,Z805,Z805⟩,Z1569,Z2469,Z3508⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3747,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1036,Z1822,Z2806⟩,⟨⟨Z401,Z3896,Z401,Z401⟩,Z1201,Z2016,(R u57 Z3124 57)⟩,⟨⟨Z702,Z3982,Z702,Z702⟩,Z1438,(R u42 Z2347 42),Z3318⟩,⟨⟨Z822,Z4086,Z822,Z822⟩,Z1591,Z2551,Z3563⟩⟩,⟨⟨⟨Z155,Z3775,Z155,Z155⟩,(R u21 Z1077 21),Z1869,Z2850⟩,⟨⟨Z541,Z3922,Z541,Z541⟩,Z1229,Z2048,(R Z3232 u59 59)⟩,⟨⟨Z763,Z4017,Z763,Z763⟩,Z1512,(R u43 Z2388 43),Z3357⟩,⟨⟨Z906,Z4135,Z906,Z906⟩,(R Z1627 u28 28),Z2630,Z3612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,(R Z4158 u62 62),Z959,Z959⟩,(R u101 (R u65 Z1692 65) 101),Z2687⟩,⟨⟨Z186,Z3829,Z186,Z186⟩,(R u21 Z1140 21),(R u37 Z1911 37),Z2906⟩,⟨⟨Z597,Z3946,Z597,Z597⟩,(R Z1335 u89 89),(R (R (R u43 (R (R Z2194 u11 11) u41 41) 43) u44 44) u59 59),Z3282⟩,⟨⟨Z788,Z4045,Z788,Z788⟩,Z1553,Z2435,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3712,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u52 52),(R u43 Z1773 43),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z334,Z3870,Z334,Z334⟩,Z1187,Z1983,Z3052⟩,⟨⟨Z648,Z3966,Z648,Z648⟩,Z1423,(R u37 Z2296 37),Z3304⟩,⟨⟨Z809,Z4064,Z809,Z809⟩,Z1574,Z2481,Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3754,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1041,(R (R Z1843 u44 44) u52 52),Z2814⟩,⟨⟨(R (R (R Z429 u10 10) u11 11) u41 41),Z3901,(R (R (R Z429 u10 10) u11 11) u41 41),(R (R (R Z429 u10 10) u11 11) u41 41)⟩,Z1214,Z2025,Z3198⟩,⟨⟨Z719,Z3988,Z719,Z719⟩,Z1446,Z2365,Z3323⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4100 u62 62),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1597,(R (R Z2565 u52 52) u58 58),Z3569⟩⟩,⟨⟨⟨Z161,Z3784,Z161,Z161⟩,(R u21 Z1085 21),(R u37 Z1879 37),Z2859⟩,⟨⟨Z550,Z3927,Z550,Z550⟩,Z1233,Z2052,(R Z3237 u59 59)⟩,⟨⟨Z771,Z4022,Z771,Z771⟩,(R Z1525 u62 62),(R u43 Z2395 43),Z3401⟩,⟨⟨Z923,(R Z4139 u62 62),Z923,Z923⟩,(R Z1631 u28 28),(R Z2643 u113 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z4162,Z970,Z970⟩,(R u42 Z1726 42),Z2691⟩,⟨⟨Z284,Z3835,Z284,Z284⟩,Z1154,(R u101 Z1936 101),Z2910⟩,⟨⟨Z612,Z3953,Z612,Z612⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2268,Z3292⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1558,Z2444,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1020,(R u43 Z1785 43),(R Z2777 u62 62)⟩,⟨⟨(R Z348 u69 69),Z3880,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1191,(R u101 Z1988 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z665 u69 69),Z3973,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1428,(R (R Z2325 u105 105) u125 125),Z3308⟩,⟨⟨Z813,Z4071,Z813,Z813⟩,Z1582,Z2485,Z3521⟩⟩,⟨⟨⟨Z139,Z3760,Z139,Z139⟩,(R u85 Z1060 85),Z1852,Z2829⟩,⟨⟨Z486,Z3910,Z486,Z486⟩,Z1220,Z2031,(R u122 Z3203 122)⟩,⟨⟨Z724,Z4007,Z724,Z724⟩,(R u21 Z1461 21),Z2375,Z3331⟩,⟨⟨Z883,Z4108,Z883,Z883⟩,Z1601,Z2610,Z3577⟩⟩,⟨⟨⟨Z172,Z3791,Z172,Z172⟩,(R u85 Z1106 85),(R u101 Z1891 101),Z2875⟩,⟨⟨(R Z564 u107 107),Z3933,(R Z564 u107 107),(R Z564 u107 107)⟩,(R u57 Z1245 57),Z2057,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1532,Z2406,Z3432⟩,⟨⟨Z933,Z4144,Z933,Z933⟩,Z1641,Z2675,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4166,Z982,Z982⟩,(R u42 Z1732 42),Z2695⟩,⟨⟨Z293,Z3859,Z293,Z293⟩,(R u85 Z1159 85),(R u37 Z1959 37),(R u57 Z2927 57)⟩,⟨⟨Z616,Z3957,Z616,Z616⟩,Z1384,(R (R Z2272 u106 106) u107 107),Z3296⟩,⟨⟨Z796,Z4056,Z796,Z796⟩,Z1562,(R Z2457 u44 44),Z3500⟩⟩,⟨⟨⟨Z87,Z3724,Z87,Z87⟩,Z1028,(R Z1813 u107 107),Z2793⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,Z1196,(R u101 Z1999 101),Z3095⟩,⟨⟨Z681,Z3977,Z681,Z681⟩,Z1432,(R u42 Z2336 42),Z3314⟩,⟨⟨Z817,Z4075,Z817,Z817⟩,Z1586,(R Z2511 u33 33),Z3536⟩⟩,⟨⟨⟨Z149,Z3764,Z149,Z149⟩,(R u85 Z1068 85),Z1865,Z2839⟩,⟨⟨Z499,(R Z3916 u62 62),Z499,Z499⟩,Z1225,Z2043,Z3221⟩,⟨⟨(R Z749 u11 11),Z4012,(R Z749 u11 11),(R Z749 u11 11)⟩,Z1500,(R u43 Z2383 43),Z3341⟩,⟨⟨Z898,(R Z4112 u62 62),Z898,Z898⟩,Z1609,(R (R Z2618 u52 52) u59 59),Z3602⟩⟩,⟨⟨⟨Z177,Z3816,Z177,Z177⟩,(R u85 Z1110 85),(R u101 Z1896 101),(R Z2884 u52 52)⟩,⟨⟨(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44),Z3937,(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44),(R (R (R (R Z588 u10 10) u11 11) u28 28) u44 44)⟩,Z1288,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3264⟩,⟨⟨Z780,Z4034,Z780,Z780⟩,Z1539,Z2417,Z3437⟩,⟨⟨Z943,Z4148,Z943,Z943⟩,Z1649,Z2679,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3652,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z955,Z4155,Z955,Z955⟩,Z1656,Z2684⟩,⟨⟨Z183,Z3826,Z183,Z183⟩,(R u21 Z1130 21),(R u37 Z1907 37),Z2893⟩,⟨⟨Z594,Z3943,Z594,Z594⟩,(R (R Z1313 u10 10) u58 58),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3273⟩,⟨⟨Z785,Z4042,Z785,Z785⟩,Z1546,(R Z2431 u107 107),Z3449⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,Z995,(R Z1763 u106 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z326 u5 5),Z3864,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1170 85),(R u37 Z1970 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R Z642 u5 5),Z3963,(R Z642 u5 5),(R Z642 u5 5)⟩,(R (R Z1393 u89 89) u123 123),(R u37 Z2285 37),Z3301⟩,⟨⟨Z806,Z4061,Z806,Z806⟩,Z1570,Z2470,Z3509⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1037,Z1825,Z2811⟩,⟨⟨Z404,Z3897,Z404,Z404⟩,Z1202,Z2017,(R Z3129 u62 62)⟩,⟨⟨Z704,Z3983,Z704,Z704⟩,Z1439,(R Z2353 u62 62),Z3319⟩,⟨⟨Z823,Z4088,Z823,Z823⟩,Z1592,Z2560,Z3564⟩⟩,⟨⟨⟨Z158,Z3776,Z158,Z158⟩,(R u21 Z1078 21),Z1870,Z2854⟩,⟨⟨Z543,Z3923,Z543,Z543⟩,Z1230,Z2049,(R Z3233 u59 59)⟩,⟨⟨Z765,Z4018,Z765,Z765⟩,Z1514,(R u43 Z2389 43),Z3359⟩,⟨⟨Z920,Z4136,Z920,Z920⟩,(R Z1628 u28 28),Z2639,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3658,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,(R Z4159 u62 62),Z962,Z962⟩,(R u101 (R u65 Z1698 65) 101),Z2688⟩,⟨⟨Z187,Z3830,Z187,Z187⟩,(R u21 Z1142 21),(R u37 Z1913 37),Z2907⟩,⟨⟨Z599,Z3948,Z599,Z599⟩,Z1341,(R (R u43 (R (R Z2196 u11 11) u41 41) 43) u59 59),Z3283⟩,⟨⟨Z789,Z4046,Z789,Z789⟩,Z1554,Z2437,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3713,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u52 52),(R u43 Z1774 43),Z2753⟩,⟨⟨Z335,Z3871,Z335,Z335⟩,Z1188,(R u101 Z1985 101),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z651,Z3968,Z651,Z651⟩,Z1425,(R u101 Z2304 101),Z3305⟩,⟨⟨Z810,Z4066,Z810,Z810⟩,Z1577,Z2482,Z3515⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R (R Z1844 u44 44) u52 52),Z2815⟩,⟨⟨(R u65 Z434 65),Z3902,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1216,Z2028,Z3200⟩,⟨⟨Z720,Z4000,Z720,Z720⟩,(R u21 Z1449 21),Z2369,Z3325⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4102,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1598,(R (R Z2567 u52 52) u58 58),Z3570⟩⟩,⟨⟨⟨Z162,Z3786,Z162,Z162⟩,(R u85 Z1103 85),(R u37 Z1885 37),Z2862⟩,⟨⟨Z555,Z3928,Z555,Z555⟩,Z1234,Z2054,Z3246⟩,⟨⟨Z772,Z4025,Z772,Z772⟩,Z1527,(R u43 Z2399 43),Z3403⟩,⟨⟨Z924,Z4140,Z924,Z924⟩,(R Z1632 u28 28),(R (R Z2644 u113 113) u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z971,(R Z4163 u62 62),Z971,Z971⟩,(R u42 Z1727 42),Z2692⟩,⟨⟨Z287,Z3841,Z287,Z287⟩,(R u85 Z1156 85),(R u101 Z1941 101),Z2911⟩,⟨⟨Z613,Z3954,Z613,Z613⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2269,Z3293⟩,⟨⟨Z793,Z4050,Z793,Z793⟩,Z1559,Z2449,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1021,(R Z1788 u33 33),(R Z2778 u62 62)⟩,⟨⟨(R Z349 u69 69),Z3881,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,(R u101 Z1995 101),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59)⟩,⟨⟨(R Z666 u69 69),Z3974,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1429,Z2329,Z3309⟩,⟨⟨Z814,Z4072,Z814,Z814⟩,Z1583,Z2486,Z3522⟩⟩,⟨⟨⟨Z141,Z3761,Z141,Z141⟩,(R u85 Z1062 85),Z1853,Z2830⟩,⟨⟨Z488,Z3913,Z488,Z488⟩,Z1221,Z2033,(R Z3208 u125 125)⟩,⟨⟨Z734,Z4008,Z734,Z734⟩,(R u85 Z1475 85),(R Z2377 u106 106),Z3333⟩,⟨⟨Z894,Z4109,Z894,Z894⟩,Z1603,Z2613,Z3578⟩⟩,⟨⟨⟨Z174,Z3792,Z174,Z174⟩,(R u85 Z1107 85),(R u101 Z1892 101),(R Z2880 u52 52)⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,(R u57 Z1248 57),Z2058,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1536,Z2411,Z3433⟩,⟨⟨Z934,Z4145,Z934,Z934⟩,Z1643,Z2676,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3689,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z983,(R Z4167 u62 62),Z983,Z983⟩,(R Z1735 u33 33),Z2699⟩,⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1166 85),(R u37 Z1960 37),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z617,Z3958,Z617,Z617⟩,(R Z1388 u89 89),(R (R Z2273 u106 106) u107 107),Z3297⟩,⟨⟨Z797,Z4057,Z797,Z797⟩,Z1563,(R Z2458 u44 44),Z3501⟩⟩,⟨⟨⟨Z88,Z3742,Z88,Z88⟩,Z1032,(R Z1817 u107 107),Z2794⟩,⟨⟨Z376,Z3885,Z376,Z376⟩,Z1197,(R u101 Z2000 101),(R Z3103 u123 123)⟩,⟨⟨Z687,Z3978,Z687,Z687⟩,Z1434,(R u42 Z2340 42),Z3315⟩,⟨⟨Z819,Z4076,Z819,Z819⟩,Z1587,Z2541,Z3545⟩⟩,⟨⟨⟨Z150,Z3769,Z150,Z150⟩,(R u85 Z1073 85),Z1866,Z2840⟩,⟨⟨Z502,Z3917,Z502,Z502⟩,Z1226,Z2044,Z3225⟩,⟨⟨Z751,(R Z4013 u62 62),Z751,Z751⟩,Z1501,Z2385,Z3351⟩,⟨⟨Z899,Z4113,Z899,Z899⟩,Z1614,(R (R Z2619 u52 52) u59 59),Z3604⟩⟩,⟨⟨⟨Z178,Z3817,Z178,Z178⟩,(R u85 Z1111 85),(R u101 Z1901 101),(R Z2885 u52 52)⟩,⟨⟨(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44),(R Z3938 u62 62),(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44),(R (R (R (R Z589 u10 10) u11 11) u28 28) u44 44)⟩,Z1293,(R (R u42 (R (R Z2139 u10 10) u41 41) 42) u44 44),Z3269⟩,⟨⟨Z781,Z4035,Z781,Z781⟩,Z1540,Z2418,Z3439⟩,⟨⟨Z944,Z4149,Z944,Z944⟩,Z1650,Z2680,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3653,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z956,Z4156,Z956,Z956⟩,Z1657,Z2685⟩,⟨⟨Z184,Z3827,Z184,Z184⟩,(R u21 Z1131 21),(R u37 Z1908 37),Z2903⟩,⟨⟨Z595,Z3944,Z595,Z595⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R u43 (R (R Z2192 u11 11) u41 41) 43) u44 44),Z3274⟩,⟨⟨Z786,Z4043,Z786,Z786⟩,Z1547,(R Z2433 u107 107),Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1001,Z1765,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z331,Z3866,Z331,Z331⟩,(R u85 Z1171 85),(R u37 Z1971 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z645,Z3964,Z645,Z645⟩,Z1421,(R u37 Z2290 37),Z3302⟩,⟨⟨Z807,Z4062,Z807,Z807⟩,Z1571,Z2472,Z3510⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3750,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1039,(R (R Z1839 u44 44) u52 52),Z2812⟩,⟨⟨Z405,Z3899,Z405,Z405⟩,Z1206,Z2019,(R u122 Z3196 122)⟩,⟨⟨Z705,Z3984,Z705,Z705⟩,Z1440,Z2358,Z3321⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4094,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1595,(R (R Z2562 u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨Z159,Z3780,Z159,Z159⟩,(R u21 Z1080 21),(R u37 Z1873 37),Z2855⟩,⟨⟨Z544,Z3924,Z544,Z544⟩,Z1231,Z2050,(R Z3234 u59 59)⟩,⟨⟨Z768,Z4019,Z768,Z768⟩,Z1517,Z2392,Z3384⟩,⟨⟨Z921,Z4137,Z921,Z921⟩,(R Z1629 u28 28),(R (R Z2641 u113 113) u123 123),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z967,Z4160,Z967,Z967⟩,Z1712,Z2689⟩,⟨⟨Z190,Z3832,Z190,Z190⟩,(R u21 Z1144 21),(R u101 Z1932 101),Z2908⟩,⟨⟨Z605,Z3949,Z605,Z605⟩,(R (R Z1363 u28 28) u59 59),Z2266,Z3284⟩,⟨⟨Z790,Z4047,Z790,Z790⟩,Z1556,Z2438,Z3467⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3715,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u52 52),Z1775,Z2765⟩,⟨⟨Z343,Z3872,Z343,Z343⟩,Z1189,(R u101 Z1986 101),(R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨Z654,Z3969,Z654,Z654⟩,Z1426,(R u101 Z2311 101),Z3306⟩,⟨⟨Z811,Z4067,Z811,Z811⟩,Z1579,Z2483,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3758,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1057 21),Z1849,Z2823⟩,⟨⟨(R u65 Z437 65),Z3905,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1217,Z2029,(R u122 Z3201 122)⟩,⟨⟨Z721,Z4002,Z721,Z721⟩,(R u21 Z1455 21),Z2370,Z3327⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4105,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1599,(R Z2590 u113 113),Z3572⟩⟩,⟨⟨⟨Z163,Z3787,Z163,Z163⟩,(R u85 Z1104 85),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2863⟩,⟨⟨(R Z560 u107 107),Z3931,(R Z560 u107 107),(R Z560 u107 107)⟩,(R u57 Z1239 57),Z2055,Z3247⟩,⟨⟨Z773,Z4028,Z773,Z773⟩,Z1529,(R u43 Z2400 43),Z3408⟩,⟨⟨Z931,Z4142,Z931,Z931⟩,Z1634,(R (R Z2646 u113 113) u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4164,Z972,Z972⟩,(R u42 Z1729 42),Z2693⟩,⟨⟨Z288,Z3854,Z288,Z288⟩,(R u85 Z1157 85),Z1957,(R u57 Z2923 57)⟩,⟨⟨Z614,Z3955,Z614,Z614⟩,(R (R Z1367 u11 11) u59 59),(R (R Z2270 u106 106) u107 107),Z3294⟩,⟨⟨Z794,Z4052,Z794,Z794⟩,Z1560,Z2450,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3721,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1022,Z1797,Z2790⟩,⟨⟨(R Z350 u69 69),Z3882,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1194,(R u101 Z1996 101),(R u122 Z3090 122)⟩,⟨⟨(R Z670 u69 69),Z3975,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1430,(R u42 Z2330 42),Z3310⟩,⟨⟨Z815,Z4073,Z815,Z815⟩,Z1584,Z2487,Z3524⟩⟩,⟨⟨⟨Z146,Z3762,Z146,Z146⟩,(R u85 Z1064 85),Z1861,Z2837⟩,⟨⟨Z496,Z3914,Z496,Z496⟩,Z1222,Z2034,Z3211⟩,⟨⟨(R Z745 u11 11),Z4010,(R Z745 u11 11),(R Z745 u11 11)⟩,(R u85 Z1481 85),(R Z2380 u106 106),Z3337⟩,⟨⟨Z896,Z4110,Z896,Z896⟩,Z1606,(R (R Z2615 u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨Z175,Z3810,Z175,Z175⟩,(R u85 Z1108 85),(R u101 Z1894 101),(R Z2881 u52 52)⟩,⟨⟨(R (R (R Z586 u10 10) u11 11) u28 28),Z3935,(R (R (R Z586 u10 10) u11 11) u28 28),(R (R (R Z586 u10 10) u11 11) u28 28)⟩,(R u57 Z1251 57),Z2059,(R Z3261 u125 125)⟩,⟨⟨Z778,(R Z4032 u62 62),Z778,Z778⟩,Z1537,Z2412,Z3434⟩,⟨⟨Z936,(R Z4146 u62 62),Z936,Z936⟩,Z1647,Z2677,Z3635⟩⟩⟩,⟨⟨⟨⟨Z35,Z3690,Z35,Z35⟩,Z985,Z1750,Z2700⟩,⟨⟨Z305,Z3861,Z305,Z305⟩,(R u85 Z1167 85),(R u37 Z1961 37),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z619,(R Z3959 u62 62),Z619,Z619⟩,(R (R Z1389 u89 89) u123 123),Z2276,Z3298⟩,⟨⟨Z799,Z4058,Z799,Z799⟩,Z1565,(R Z2460 u44 44),Z3505⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1033,Z1818,Z2795⟩,⟨⟨Z386,Z3886,Z386,Z386⟩,Z1199,Z2009,(R u57 Z3117 57)⟩,⟨⟨(R Z694 u10 10),(R Z3979 u62 62),(R Z694 u10 10),(R Z694 u10 10)⟩,Z1436,(R u42 Z2342 42),Z3316⟩,⟨⟨Z820,(R Z4077 u62 62),Z820,Z820⟩,Z1588,Z2547,Z3546⟩⟩,⟨⟨⟨Z151,Z3773,Z151,Z151⟩,(R u85 (R Z1075 u69 69) 85),Z1867,Z2841⟩,⟨⟨(R Z510 u106 106),Z3919,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1227,Z2045,Z3227⟩,⟨⟨Z761,(R Z4014 u62 62),Z761,Z761⟩,Z1506,Z2386,Z3352⟩,⟨⟨Z901,Z4133,Z901,Z901⟩,Z1620,(R Z2620 u59 59),Z3608⟩⟩,⟨⟨⟨Z180,Z3823,Z180,Z180⟩,(R u85 Z1112 85),(R u101 (R Z1904 u69 69) 101),Z2888⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z3939,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3270⟩,⟨⟨Z782,Z4037,Z782,Z782⟩,Z1541,Z2424,Z3441⟩,⟨⟨Z945,Z4151,Z945,Z945⟩,Z1653,Z2681,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3654,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z957,Z4157,Z957,Z957⟩,Z1658,Z2686⟩,⟨⟨Z185,Z3828,Z185,Z185⟩,(R u21 Z1133 21),(R u37 Z1910 37),Z2905⟩,⟨⟨Z596,Z3945,Z596,Z596⟩,Z1331,(R (R (R u43 (R (R Z2193 u11 11) u41 41) 43) u44 44) u59 59),Z3281⟩,⟨⟨Z787,Z4044,Z787,Z787⟩,Z1551,(R Z2434 u107 107),Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u52 52),(R u43 Z1770 43),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,Z1182,(R u37 Z1972 37),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z647,Z3965,Z647,Z647⟩,Z1422,(R u37 Z2291 37),Z3303⟩,⟨⟨Z808,(R Z4063 u62 62),Z808,Z808⟩,Z1572,Z2475,Z3512⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3752,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1040,(R (R Z1842 u44 44) u52 52),Z2813⟩,⟨⟨Z406,Z3900,Z406,Z406⟩,Z1213,Z2021,(R u122 Z3197 122)⟩,⟨⟨Z718,Z3986,Z718,Z718⟩,Z1444,Z2359,Z3322⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4098,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1596,(R (R Z2563 u52 52) u58 58),Z3568⟩⟩,⟨⟨⟨Z160,Z3783,Z160,Z160⟩,(R u21 Z1081 21),(R u37 Z1876 37),Z2856⟩,⟨⟨Z546,Z3925,Z546,Z546⟩,Z1232,Z2051,(R Z3236 u59 59)⟩,⟨⟨Z769,Z4021,Z769,Z769⟩,(R Z1524 u62 62),(R u43 Z2394 43),Z3399⟩,⟨⟨Z922,Z4138,Z922,Z922⟩,Z1630,(R (R Z2642 u113 113) u123 123),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z968,Z4161,Z968,Z968⟩,(R u42 Z1723 42),Z2690⟩,⟨⟨Z262,Z3833,Z262,Z262⟩,(R u21 Z1145 21),(R u101 Z1934 101),Z2909⟩,⟨⟨Z607,Z3952,Z607,Z607⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2267,Z3291⟩,⟨⟨Z791,(R Z4048 u62 62),Z791,Z791⟩,Z1557,Z2439,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1016,(R u43 Z1782 43),Z2766⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,Z1190,(R u101 Z1987 101),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z657,Z3972,Z657,Z657⟩,Z1427,(R u101 Z2317 101),Z3307⟩,⟨⟨Z812,Z4070,Z812,Z812⟩,Z1580,Z2484,Z3519⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3759,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1850,Z2824⟩,⟨⟨(R u65 Z443 65),Z3906,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1219,Z2030,(R u122 Z3202 122)⟩,⟨⟨Z723,Z4004,Z723,Z723⟩,(R u21 Z1456 21),Z2371,Z3328⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4107,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1600,Z2594,Z3574⟩⟩,⟨⟨⟨Z164,Z3789,Z164,Z164⟩,(R u85 Z1105 85),(R u101 Z1889 101),Z2874⟩,⟨⟨(R Z562 u107 107),Z3932,(R Z562 u107 107),(R Z562 u107 107)⟩,(R u57 Z1242 57),Z2056,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z774,Z4029,Z774,Z774⟩,Z1530,(R u43 Z2401 43),Z3410⟩,⟨⟨Z932,Z4143,Z932,Z932⟩,Z1637,Z2674,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,(R Z4165 u62 62),Z980,Z980⟩,(R u42 Z1730 42),Z2694⟩,⟨⟨Z290,Z3858,Z290,Z290⟩,(R u85 Z1158 85),Z1958,(R u57 Z2925 57)⟩,⟨⟨Z615,Z3956,Z615,Z615⟩,Z1372,(R (R Z2271 u106 106) u107 107),Z3295⟩,⟨⟨Z795,Z4053,Z795,Z795⟩,Z1561,(R Z2456 u44 44),Z3496⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1026,Z1801,Z2792⟩,⟨⟨(R Z352 u69 69),Z3883,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1195,(R u101 Z1998 101),(R u122 Z3091 122)⟩,⟨⟨Z671,Z3976,Z671,Z671⟩,Z1431,Z2333,Z3312⟩,⟨⟨Z816,Z4074,Z816,Z816⟩,Z1585,(R u57 Z2490 57),Z3525⟩⟩,⟨⟨⟨Z148,Z3763,Z148,Z148⟩,(R u85 Z1066 85),Z1863,Z2838⟩,⟨⟨Z497,Z3915,Z497,Z497⟩,Z1223,Z2042,Z3219⟩,⟨⟨(R Z747 u11 11),Z4011,(R Z747 u11 11),(R Z747 u11 11)⟩,(R (R Z1496 u89 89) u125 125),Z2382,Z3339⟩,⟨⟨Z897,Z4111,Z897,Z897⟩,Z1608,(R (R Z2616 u52 52) u59 59),Z3598⟩⟩,⟨⟨⟨Z176,Z3813,Z176,Z176⟩,(R u85 Z1109 85),(R u101 Z1895 101),Z2883⟩,⟨⟨(R (R (R Z587 u10 10) u11 11) u44 44),Z3936,(R (R (R Z587 u10 10) u11 11) u44 44),(R (R (R Z587 u10 10) u11 11) u44 44)⟩,Z1256,Z2060,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z779,Z4033,Z779,Z779⟩,Z1538,Z2416,Z3436⟩,⟨⟨Z941,Z4147,Z941,Z941⟩,Z1648,Z2678,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3694,(R u1 Z38 1),(R u1 Z38 1)⟩,Z989,Z1751,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z308,Z3862,Z308,Z308⟩,(R u85 Z1168 85),(R u37 Z1962 37),(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z621,Z3960,Z621,Z621⟩,(R (R Z1390 u89 89) u123 123),(R u37 Z2278 37),Z3299⟩,⟨⟨Z804,Z4059,Z804,Z804⟩,Z1566,(R Z2461 u44 44),Z3506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1034,Z1819,Z2802⟩,⟨⟨Z400,Z3895,Z400,Z400⟩,Z1200,Z2011,(R u57 Z3118 57)⟩,⟨⟨(R Z697 u10 10),Z3980,(R Z697 u10 10),(R Z697 u10 10)⟩,Z1437,Z2344,Z3317⟩,⟨⟨Z821,Z4078,Z821,Z821⟩,Z1589,Z2548,Z3557⟩⟩,⟨⟨⟨Z154,Z3774,Z154,Z154⟩,Z1076,Z1868,Z2849⟩,⟨⟨Z539,Z3921,Z539,Z539⟩,Z1228,Z2046,Z3231⟩,⟨⟨Z762,Z4016,Z762,Z762⟩,Z1511,(R u43 Z2387 43),Z3353⟩,⟨⟨Z903,Z4134,Z903,Z903⟩,Z1622,Z2626,Z3610⟩⟩,⟨⟨⟨Z181,Z3824,Z181,Z181⟩,Z1128,Z1905,Z2889⟩,⟨⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z3940,(R (R (R Z591 u10 10) u28 28) u44 44),(R (R (R Z591 u10 10) u28 28) u44 44)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3271⟩,⟨⟨Z783,Z4038,Z783,Z783⟩,Z1542,Z2428,Z3443⟩,⟨⟨Z946,(R Z4152 u62 62),Z946,Z946⟩,Z1654,Z2682,Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
