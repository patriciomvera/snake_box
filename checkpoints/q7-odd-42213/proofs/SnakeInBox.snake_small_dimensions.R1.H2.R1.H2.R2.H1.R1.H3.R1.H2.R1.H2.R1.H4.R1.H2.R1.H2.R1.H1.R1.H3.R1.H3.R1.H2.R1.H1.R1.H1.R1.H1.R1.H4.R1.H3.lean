import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2507139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 7084274890716363292816) (lf 12101532530700077006856) (lf 62129856946257)) (node (node (lf 110511187370117) (lf 13422362691) (lf 110511187370117) (lf 110511187370117)) (lf 4094042157) (lf 62127843418185) (lf 3244301)) (node (node (lf 83572884127876) (lf 1015915) (lf 83572884127876) (lf 83572884127876)) (lf 7084346957107568115856) (lf 68725987057749) (lf 3391829)) (node (lf 121506572181645) (lf 12819226783) (lf 131407277777095) (lf 126453501706256))) (node (node (node (lf 2483134469) (lf 983075) (lf 2483134469) (lf 2483134469)) (lf 1368103) (lf 1679555) (lf 9445818464107209818288)) (node (node (lf 95118293082253) (lf 1015875) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 114912724066449) (lf 3195173)) (node (lf 118207768879239) (lf 104465954029718) (lf 53332690001951) (lf 3514795)) (node (lf 7010483411371519295630) (lf 7121298999747529801888) (lf 66528037642281) (lf 10201235480))) (node (node (node (lf 9597689991) (lf 15771959336) (lf 9597689991) (lf 9597689991)) (lf 57727649128457) (lf 14027432133) (lf 1711436585126035516)) (node (node (lf 113811198828687) (lf 15435874388) (lf 113811198828687) (lf 113811198828687)) (lf 16040583343) (lf 52232641372183) (lf 3375413)) (node (lf 119307280507017) (lf 68723839311925) (lf 140202833862815) (lf 3408249)) (node (lf 53330676293663) (lf 13490495621) (lf 1941739) (lf 10469670940))) (node (node (node (lf 40133852209157) (lf 983092) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034123400) (lf 14027448519) (lf 141304291786976)) (node (node (lf 10134659219) (lf 15033262176) (lf 10134659219) (lf 10134659219)) (lf 91882494649641645491191824) (lf 123159866572952) (lf 3178821)) (node (lf 102815008792731) (lf 11732696719620923932718) (lf 123710025212121) (lf 3383707)) (node (lf 88521357598865) (lf 127008023109831) (lf 69826572574799) (lf 117658348077086)))) (node (node (node (node (lf 1335429) (lf 1335380) (lf 1335429) (lf 1335429)) (lf 1351843) (lf 119311039013063) (lf 62129722695729)) (node (node (lf 110512261177481) (lf 14362001475) (lf 110512261177481) (lf 110512261177481)) (lf 7315234853) (lf 62127843385361) (lf 3391763)) (node (node (lf 47830433718291) (lf 16107110512) (lf 47830433718291) (lf 47830433718291)) (lf 169328817643556) (lf 68725718556749) (lf 3539285)) (node (lf 8117414157133615939724) (lf 1581121) (lf 130857454854342) (lf 9664692240))) (node (node (node (lf 10000343173) (lf 17046683683) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 1794255) (lf 991335)) (node (node (lf 112710479093893) (lf 13422461000) (lf 112710479093893) (lf 112710479093893)) (lf 4228243495) (lf 132506252353737) (lf 3408169)) (node (lf 14429642899) (lf 12416524441) (lf 69825364418591) (lf 3244397)) (node (lf 8191210140627843072142) (lf 9445602264933327044768) (lf 15638257865) (lf 15771828248))) (node (node (node (lf 11208351879) (lf 139649252048936) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 14832738501) (lf 141304358887615)) (node (node (lf 1187857) (lf 983124) (lf 1187857) (lf 1187857)) (lf 26941189333009) (lf 122060287959238) (lf 3506485)) (node (lf 119307280490633) (lf 68723570810909) (lf 140202699579599) (lf 3506553)) (node (lf 35736342732817) (lf 47834058006599) (lf 68727060930605) (lf 15771861020))) (node (node (node (lf 40134926082057) (lf 13087801408) (lf 40134926082057) (lf 40134926082057)) (lf 1433773) (lf 14966972615) (lf 3162371)) (node (node (lf 46730922074131) (lf 15033401440) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 6376087579) (lf 3457353)) (node (lf 120409073885339) (lf 12953575611) (lf 141302345441489) (lf 83572547584016)) (node (lf 123705863954577) (lf 8486430125394151096454) (lf 132507192058063) (lf 131951999451166)))) (node (node (node (node (lf 1597575) (lf 15033720928) (lf 1597575) (lf 1597575)) (lf 29139809902597) (lf 8560262142083443769540) (lf 13577312605488242360368)) (node (node (lf 7379454317793297612932) (lf 15435874371) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12685025453) (lf 123709085573321) (lf 3408153)) (node (node (lf 10256777031044682629126) (lf 17046683768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1387141674136010772) (lf 123160135155916) (lf 3490139)) (node (lf 18144022454295) (lf 1441187619047702560) (lf 1908841) (lf 10200834072))) (node (node (node (lf 11074117765) (lf 11274838056) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 1053962173398220994) (lf 843863)) (node (node (lf 25840603766799) (lf 13422649416) (lf 25840603766799) (lf 25840603766799)) (lf 11879702695) (lf 8855446076609906966672) (lf 3162411)) (node (lf 14429642887) (lf 12685107355) (lf 123710025195735) (lf 3285391)) (node (lf 18144022470673) (lf 1614019) (lf 128108608430249) (lf 139648178307096))) (node (node (node (lf 13356032135) (lf 13422362676) (lf 13356032135) (lf 13356032135)) (lf 128104984289447) (lf 15906480269) (lf 140754603065534)) (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416605737) (lf 122060220711062) (lf 3350935)) (node (lf 6789122479188201341064) (lf 103916332482716) (lf 1843297) (lf 3375485)) (node (lf 53328528744465) (lf 47833655336967) (lf 16175177901) (lf 139648446742556))) (node (node (node (lf 110510650499207) (lf 123158187999296) (lf 110510650499207) (lf 110510650499207)) (lf 1433763) (lf 16040714383) (lf 3293443)) (node (node (lf 29138736029701) (lf 131956831289446) (lf 29138736029701) (lf 29138736029701)) (lf 132503030833321) (lf 14967070875) (lf 3195211)) (node (lf 1286173) (lf 12953575583) (lf 9445746397716005191840) (lf 92368640737296)) (node (lf 123705863938201) (lf 44535120453641) (lf 140203773452495) (lf 11274616867)))) (node (node (node (node (lf 1089541) (lf 1335403) (lf 1089541) (lf 1089541)) (lf 11611218085) (lf 8560262142083443769480) (lf 141303419314353)) (node (node (lf 9887797121270329483268) (lf 16107044931) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11611185293) (lf 123709085573265) (lf 3522841)) (node (lf 87421443301511) (lf 12819161239) (lf 69825498701915) (lf 3408225)) (node (lf 52231030448159) (lf 106115691323553) (lf 66527500755017) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 117659019165736) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 7315529805) (lf 208915598770236)) (node (node (lf 96217938927759) (lf 13422788680) (lf 96217938927759) (lf 96217938927759)) (lf 12819226791) (lf 186923151433748) (lf 3309867)) (node (lf 1261021641035644936) (lf 68723839311931) (lf 140202833862871) (lf 3457393)) (node (lf 35736342749209) (lf 46734143692805) (lf 132506789159081) (lf 92369446043676))) (node (node (node (lf 22541666164743) (lf 15435874356) (lf 22541666164743) (lf 22541666164743)) (lf 6789194545579406164104) (lf 7449747535) (lf 141304358904033)) (node (node (lf 7674638256168252850312) (lf 14362280022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446953) (lf 123709622395033) (lf 3473729)) (node (lf 7969822190145161576584) (lf 35738356146207) (lf 1585320401457348640) (lf 3473789)) (node (lf 88521357631641) (lf 127007486189767) (lf 1957999) (lf 105563719991326))) (node (node (node (lf 84122371432581) (lf 131954281152576) (lf 84122371432581) (lf 84122371432581)) (lf 1925307) (lf 62127843434569) (lf 3449251)) (node (node (lf 46732801122309) (lf 16107044971) (lf 46732801122309) (lf 46732801122309)) (lf 106114751733905) (lf 68725987057755) (lf 3359055)) (node (lf 88521223397525) (lf 140200686117023) (lf 1908933) (lf 109960827043856)) (node (lf 106113677861009) (lf 12101532530700077023300) (lf 8855513644349823500462) (lf 12885426211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362659) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 114912455614661) (lf 62129856946225)) (node (node (lf 110512261111941) (lf 13423370312) (lf 110512261111941) (lf 110512261111941)) (lf 7315267629) (lf 62128917192781) (lf 3326221)) (node (node (lf 85771907383428) (lf 1925244) (lf 85771907383428) (lf 85771907383428)) (lf 8855301943827497320616) (lf 53332555767837) (lf 3424597)) (node (lf 6936696433977169445004) (lf 17114325167) (lf 131407277777063) (lf 15771762704))) (node (node (node (lf 2483200005) (lf 1335416) (lf 2483200005) (lf 2483200005)) (lf 25841275035655) (lf 1794253) (lf 9445818464106941382832)) (node (node (lf 112710479126669) (lf 1597564) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488437388) (lf 132506252353741) (lf 3227941)) (node (lf 14429659287) (lf 12752044182) (lf 69825498701903) (lf 3539297)) (node (lf 8191075032088930599054) (lf 9445602264933595545776) (lf 62129453998121) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 131952670539816) (lf 10134560903) (lf 10134560903)) (lf 10920688686960707141640) (lf 14832771277) (lf 2089087)) (node (node (lf 927837190414786694) (lf 876628) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040452239) (lf 1540282755446259734) (lf 3391797)) (node (lf 88520954912905) (lf 68723839311917) (lf 140202699612375) (lf 3424633)) (node (lf 18143888220177) (lf 13758931077) (lf 1958123) (lf 117658213859356))) (node (node (node (lf 22541666230281) (lf 1015860) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 14966989007) (lf 141304291786944)) (node (node (lf 84672462880915) (lf 15772418144) (lf 84672462880915) (lf 84672462880915)) (lf 106114751783081) (lf 1794139) (lf 3342663)) (node (lf 120407194837147) (lf 11732696719620923932702) (lf 123710025179345) (lf 3408255)) (node (lf 106113677910169) (lf 118211393151111) (lf 69826572574767) (lf 123155906297886)))) (node (node (node (node (lf 1597573) (lf 14362001443) (lf 1597573) (lf 1597573)) (lf 1368227) (lf 119310502125705) (lf 62129722499121)) (node (node (lf 110512261243017) (lf 14362894422) (lf 110512261243017) (lf 110512261243017)) (lf 7315365933) (lf 62128917192721) (lf 3178773)) (node (node (lf 17044108140551) (lf 16107143280) (lf 17044108140551) (lf 17044108140551)) (lf 169328817643540) (lf 68725718556701) (lf 3359063)) (node (lf 8117414155484147122316) (lf 35738356260913) (lf 130857454854310) (lf 139647641436176))) (node (node (node (lf 11074084997) (lf 17046986878) (lf 11074084997) (lf 11074084997)) (lf 11745435815) (lf 1925327) (lf 991319)) (node (node (lf 112711552966797) (lf 117661166649416) (lf 112711552966797) (lf 112711552966797)) (lf 7449468967) (lf 123709085524113) (lf 3424553)) (node (lf 10671546503) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3309933)) (node (lf 8191210140077751713934) (lf 9445602263833815416992) (lf 15638257833) (lf 131951596797976))) (node (node (node (lf 13355835527) (lf 12885426228) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 13758931085) (lf 141304358756543)) (node (node (lf 44531361882121) (lf 1015892) (lf 44531361882121) (lf 44531361882121)) (lf 62125695688745) (lf 122060287959190) (lf 3522869)) (node (lf 119309428007061) (lf 106115557187741) (lf 122609976598687) (lf 3539321)) (node (lf 53328528777233) (lf 56630151028807) (lf 13429734148749316948012) (lf 131951865233436))) (node (node (node (lf 79791760605864921497911300) (lf 109964048269376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1417379) (lf 16040714439) (lf 3187075)) (node (node (lf 46732801122323) (lf 139653010145376) (lf 46732801122323) (lf 46732801122323)) (lf 132503030849681) (lf 1558297154291458074) (lf 3490121)) (node (lf 102815008776339) (lf 106115691405471) (lf 141302345441441) (lf 86871082516496)) (node (lf 123708011454623) (lf 8486466157489704943750) (lf 132507192058031) (lf 10604183582)))) (node (node (node (node (lf 1335443) (lf 15435874339) (lf 1335443) (lf 1335443)) (lf 10773096719422698307588) (lf 7969930299079227113608) (lf 13577312604388730732592)) (node (node (lf 15944059559941) (lf 15436636262) (lf 15944059559941) (lf 15944059559941)) (lf 11879686285) (lf 132505178595529) (lf 3424537)) (node (node (lf 87421443301523) (lf 17046683772) (lf 87421443301523) (lf 87421443301523)) (lf 12819308711) (lf 121510666272924) (lf 3211615)) (node (lf 34636831121435) (lf 11806208975238779502624) (lf 66528037642343) (lf 10939990040))) (node (node (node (lf 13221601413) (lf 13087604776) (lf 13221601413) (lf 13221601413)) (lf 15503581351) (lf 1679437) (lf 25233924200)) (node (node (lf 43432789811215) (lf 15772221512) (lf 43432789811215) (lf 43432789811215)) (lf 12819243183) (lf 51132995510293) (lf 3195179)) (node (lf 1253401) (lf 104466222637210) (lf 140202833862875) (lf 3342703)) (node (lf 35736342749213) (lf 1630403) (lf 16175145161) (lf 86871887822876))) (node (node (node (lf 7305658333200028598407) (lf 688180) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 101716168335497) (lf 8707854109071898083468) (lf 140754602934462)) (node (node (lf 6493974569610265067656) (lf 14362173526) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695672361) (lf 123709622509769) (lf 3375425)) (node (lf 7969714099905612644488) (lf 1564735) (lf 53332689952801) (lf 3391869)) (node (lf 53330676293657) (lf 56629748359175) (lf 132507057627309) (lf 10940039198))) (node (node (node (lf 92919001325703) (lf 126456722931776) (lf 92919001325703) (lf 92919001325703)) (lf 1532079) (lf 8781650092566125265038) (lf 3326211)) (node (node (lf 46730922074117) (lf 15436021862) (lf 46730922074117) (lf 46730922074117)) (lf 106114751766673) (lf 122060556427418) (lf 3244363)) (node (lf 33537050976269) (lf 17114341567) (lf 9445746397716005126304) (lf 9664102416)) (node (lf 106113677893777) (lf 57729796874309) (lf 140203773452463) (lf 11275624488)))) (node (node (node (node (lf 1409359877) (lf 1925283) (lf 1409359877) (lf 1409359877)) (lf 11342749829) (lf 8560262142083443753096) (lf 9445818464107210014928)) (node (node (lf 9887797121271134789636) (lf 16107724912) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 15906218149) (lf 132505178595473) (lf 3522845)) (node (lf 10671562903) (lf 12752191654) (lf 53332690034719) (lf 3440993)) (node (lf 52231030431767) (lf 141300197728441) (lf 66527500754985) (lf 10201096216))) (node (node (node (lf 1543577607) (lf 123156577386536) (lf 1543577607) (lf 1543577607)) (lf 26940786647049) (lf 7315497029) (lf 208915598639164)) (node (node (lf 113810124972175) (lf 139651399532616) (lf 113810124972175) (lf 113810124972175)) (lf 11745419407) (lf 186922681532436) (lf 3326251)) (node (lf 1261025489527685128) (lf 68723570860085) (lf 123710025162911) (lf 3482023)) (node (lf 53328528793625) (lf 11953832472922519257092) (lf 1925227) (lf 10469408796))) (node (node (node (lf 40133852209159) (lf 876596) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034123428) (lf 6375989319) (lf 141304358904001)) (node (node (lf 7674638256168252833928) (lf 14362312790) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 123159866687688) (lf 3506497)) (node (lf 7969822190145161560200) (lf 69823350956079) (lf 12986944728738600452128) (lf 3506557)) (node (lf 88521357631633) (lf 127008023060679) (lf 69826572574823) (lf 13087522846))) (node (node (node (lf 92918464454789) (lf 12885884992) (lf 92918464454789) (lf 92918464454789)) (lf 1053944579064430754) (lf 62128917192783) (lf 3547567)) (node (node (lf 83418980732527781374738436) (lf 16108052592) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132504104607913) (lf 68725718605909) (lf 3178833)) (node (lf 86322065875085) (lf 12819325087) (lf 129757942939812) (lf 9664364560)) (node (lf 123705863905425) (lf 12101424440460528091144) (lf 9372026984762365821102) (lf 12886237248))))) (node (node (node (node (node (lf 1106053) (lf 13423108168) (lf 1106053) (lf 1106053)) (lf 303139) (lf 119310502125765) (lf 62129856716849)) (node (node (lf 92919001391241) (lf 688195) (lf 92919001391241) (lf 92919001391241)) (lf 4094009381) (lf 62128917192777) (lf 3457297)) (node (node (lf 1237015) (lf 17046683755) (lf 1237015) (lf 1237015)) (lf 8855234388183685070992) (lf 68725987057741) (lf 3473749)) (node (lf 8117288054694580748428) (lf 17114325151) (lf 128108608413863) (lf 131951059927056))) (node (node (node (lf 4630683653) (lf 1015843) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 1925325) (lf 9445818463007429755056)) (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 123709085556881) (lf 3309861)) (node (lf 10671546515) (lf 12953526441) (lf 53332689936415) (lf 3178861)) (node (lf 8191210140627843104918) (lf 9445602264933595545760) (lf 66527500509225) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 11275272232) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929636) (lf 15906513101) (lf 1720444884026638398)) (node (node (lf 927837191354318991) (lf 1925204) (lf 927837191354318991) (lf 927837191354318991)) (lf 1450033) (lf 122610110881991) (lf 3424565)) (node (lf 101715631349909) (lf 68723839311901) (lf 122610245099679) (lf 3449251)) (node (lf 35736342732825) (lf 918844288368394372) (lf 1941613) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 17046683700) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 16040730831) (lf 141304291655872)) (node (node (lf 1220629) (lf 131956428636256) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 6376104027) (lf 3408201)) (node (lf 102814874558611) (lf 11732696719620923834398) (lf 141302345490641) (lf 3473791)) (node (lf 123705863954585) (lf 127008023044231) (lf 110621361574202983892762670) (lf 126454441230366)))) (node (node (node (node (lf 1204359) (lf 14362632278) (lf 1204359) (lf 1204359)) (lf 1351717) (lf 128106595147913) (lf 13577312605488510992464)) (node (node (lf 7379382255801213173892) (lf 15033172035) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 90673421238059478307602444) (lf 101553901283135817486237712) (lf 3211543)) (node (node (lf 47830836387863) (lf 139654083887216) (lf 47830836387863) (lf 47830836387863)) (lf 169328347742228) (lf 123709890977949) (lf 3359067)) (node (lf 8117414157133615890572) (lf 35738356162593) (lf 127558852591782) (lf 85772107743256))) (node (node (node (lf 13221568645) (lf 11274715176) (lf 13221568645) (lf 13221568645)) (lf 11342766215) (lf 1794243) (lf 1040487)) (node (node (lf 918828891648401540) (lf 123158724870216) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 132505178546321) (lf 3457321)) (node (lf 118208171532423) (lf 105565532782744) (lf 105785658228184424664121374) (lf 3342701)) (node (lf 1318945) (lf 565315) (lf 132506789404873) (lf 10201530392))) (node (node (node (lf 11208417415) (lf 548916) (lf 11208417415) (lf 11208417415)) (lf 101716705222823) (lf 15906611405) (lf 140203773386943)) (node (node (lf 82208726765350394861289480) (lf 17046683732) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622097) (lf 118761685827734) (lf 3211583)) (node (lf 119309428072601) (lf 106115557073053) (lf 140202699579551) (lf 3187075)) (node (lf 53330676293661) (lf 43435608825863) (lf 13429788191944845393964) (lf 10469965852))) (node (node (node (lf 84122371432583) (lf 12885590080) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 13893165199) (lf 3227907)) (node (node (lf 29139004497941) (lf 15435915366) (lf 29139004497941) (lf 29139004497941)) (lf 106114751766697) (lf 14967087323) (lf 3539273)) (node (lf 981886983818403986) (lf 140200686117051) (lf 9445746397716005191888) (lf 9663963152)) (node (lf 88521223381137) (lf 1646665) (lf 140203907735759) (lf 10604216350)))) (node (node (node (node (lf 1597587) (lf 15436374118) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 8560226109437932765320) (lf 141303419363565)) (node (node (lf 42333143965709) (lf 1925187) (lf 42333143965709) (lf 42333143965709)) (lf 15906250925) (lf 114912858284177) (lf 3473689)) (node (lf 10268893331) (lf 12819308695) (lf 1826911) (lf 3318163)) (node (lf 34636831121431) (lf 1441187619047604256) (lf 62129454243913) (lf 92369177608216))) (node (node (node (lf 13221666949) (lf 109962437656616) (lf 13221666949) (lf 13221666949)) (lf 15503515783) (lf 5436448837) (lf 68726792364093)) (node (node (lf 87420906365063) (lf 131954818023496) (lf 87420906365063) (lf 87420906365063)) (lf 11879702671) (lf 186923151433796) (lf 3244331)) (node (lf 10330320810210796666888) (lf 1548349) (lf 123710025195679) (lf 3375473)) (node (lf 53328528793629) (lf 1613893) (lf 16175145129) (lf 10469269532))) (node (node (node (lf 1122313) (lf 14362001460) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 1695823) (lf 1153061708313116862)) (node (node (lf 7674566190327676371080) (lf 15772336214) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 62126769446957) (lf 123709622509721) (lf 3408193)) (node (lf 7969822190145161576596) (lf 35738356244511) (lf 1585320401457348688) (lf 3416479)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 15906480301) (lf 92369580261406))) (node (node (node (lf 110511187370119) (lf 12885778496) (lf 110511187370119) (lf 110511187370119)) (lf 1925295) (lf 1712209) (lf 3350935)) (node (node (lf 46732801155093) (lf 15436054630) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607917) (lf 1810525) (lf 3293515)) (node (lf 85837127663781805736280084) (lf 106115691307167) (lf 9445746397715736690848) (lf 105562780467216)) (node (lf 123705863938193) (lf 44535120437257) (lf 131407143362735) (lf 426019)))) (node (node (node (node (lf 4630585349) (lf 16107044899) (lf 4630585349) (lf 4630585349)) (lf 11611185285) (lf 12175328519692063703106) (lf 9445818464107210014896)) (node (node (lf 86321394720901) (lf 983107) (lf 86321394720901) (lf 86321394720901)) (lf 12684992653) (lf 123709085556937) (lf 3293473)) (node (lf 118208171548823) (lf 12752191638) (lf 53332690001999) (lf 3473761)) (node (lf 105014032031887) (lf 141300197695665) (lf 57731273269289) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 126455112319016) (lf 4764917767) (lf 4764917767)) (lf 57727649128485) (lf 7315628109) (lf 1711436585126035516)) (node (node (lf 96217938911367) (lf 14362001492) (lf 96217938911367) (lf 96217938911367)) (lf 16040452263) (lf 1531274456545656852) (lf 3522861)) (node (lf 1261025489527668744) (lf 35738221977645) (lf 140202833862863) (lf 3539313)) (node (lf 35736342749201) (lf 13758963909) (lf 893035) (lf 105563585773596))) (node (node (node (lf 40134925950983) (lf 1925172) (lf 40134925950983) (lf 40134925950983)) (lf 8560081976655523119240) (lf 7449862223) (lf 141304358772929)) (node (node (lf 1543675923) (lf 139652339056726) (lf 1543675923) (lf 1543675923)) (lf 62126769446929) (lf 123159866687640) (lf 3522881)) (node (lf 1269787) (lf 69823350956063) (lf 1585320401457250336) (lf 3539325)) (node (lf 106113677910173) (lf 118210990497927) (lf 62129856897103) (lf 109961766567966))) (node (node (node (lf 110510650499205) (lf 12885917760) (lf 110510650499205) (lf 110510650499205)) (lf 1417261) (lf 53331750412305) (lf 3211529)) (node (node (lf 86321931657363) (lf 983147) (lf 86321931657363) (lf 86321931657363)) (lf 132503030800529) (lf 68725718605853) (lf 3293521)) (node (lf 121506572230805) (lf 17114325179) (lf 1892455) (lf 117657408552976)) (node (lf 123708011454617) (lf 12101532526851584983048) (lf 1974385) (lf 1597475))))) (node (node (node (node (node (lf 1204357) (lf 688163) (lf 1204357) (lf 1204357)) (lf 319523) (lf 110514274869385) (lf 62129722695761)) (node (node (lf 110511187435657) (lf 1597524) (lf 110511187435657) (lf 110511187435657)) (lf 3020201997) (lf 53331750363153) (lf 3522833)) (node (node (lf 17044108140563) (lf 17047576702) (lf 17044108140563) (lf 17044108140563)) (lf 33538661720085) (lf 68725987057693) (lf 3490133)) (node (lf 8117414157133615939732) (lf 140200551768223) (lf 131407143297191) (lf 9664659472))) (node (node (node (lf 9463472261) (lf 1335420) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 1695939) (lf 1040505)) (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 132505178579089) (lf 3227943)) (node (lf 118208171532435) (lf 12953526425) (lf 69825498701855) (lf 3195245)) (node (lf 8191210140627843104910) (lf 9445602264933595480224) (lf 16175145191) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 11275305000) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 14027432077) (lf 141304358887647)) (node (node (lf 927837191354310790) (lf 16107044948) (lf 927837191354310790) (lf 927837191354310790)) (lf 35737416622121) (lf 119311441649815) (lf 3473717)) (node (lf 101715094446217) (lf 68723570810925) (lf 140202699612319) (lf 3473785)) (node (lf 53328528777241) (lf 1630279) (lf 68727060930637) (lf 126454307012636))) (node (node (node (lf 40134926016521) (lf 12885450816) (lf 40134926016521) (lf 40134926016521)) (lf 10994736881380318609442) (lf 14027448463) (lf 141303352131776)) (node (node (lf 29138736029715) (lf 15033368672) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783057) (lf 6241869851) (lf 3424585)) (node (lf 120407060603027) (lf 11732696719070832476190) (lf 141302345474265) (lf 3539327)) (node (lf 106113677910161) (lf 7896134315035445444742) (lf 140203907735783) (lf 15771877406)))) (node (node (node (node (lf 1335431) (lf 15033172003) (lf 1335431) (lf 1335431)) (lf 29140078370853) (lf 119310502109321) (lf 13577312605488510992432)) (node (node (lf 7379454313395251101828) (lf 15033983072) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 101553901350691461298487312) (lf 3375385)) (node (node (lf 47830433718279) (lf 1015928) (lf 47830433718279) (lf 47830433718279)) (lf 1387141674136010772) (lf 123709890863261) (lf 3391835)) (node (lf 1302559) (lf 1441187619047702576) (lf 130857387475110) (lf 86871619387416))) (node (node (node (lf 10000375941) (lf 105564391079976) (lf 10000375941) (lf 10000375941)) (lf 15503532199) (lf 1925339) (lf 1040471)) (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 7449468943) (lf 132506252353681) (lf 3522857)) (node (lf 14429708439) (lf 12819341499) (lf 105785658223678075989245982) (lf 3162479)) (node (lf 18144022470681) (lf 581699) (lf 132506789404841) (lf 10201563160))) (node (node (node (lf 13355901063) (lf 1597492) (lf 13355901063) (lf 13355901063)) (lf 97318121824393) (lf 14832738445) (lf 140754603065566)) (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62126769446959) (lf 999917878962077846) (lf 3277119)) (node (lf 119309428007049) (lf 105565801365676) (lf 140202699514015) (lf 3219847)) (node (lf 35736342700049) (lf 56630687899719) (lf 16175177933) (lf 10469998620))) (node (node (node (lf 92918464454791) (lf 117660629778496) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 14966972559) (lf 3252619)) (node (node (lf 46731190542357) (lf 15772467302) (lf 46731190542357) (lf 46731190542357)) (lf 97318390276241) (lf 14832853147) (lf 3162443)) (node (lf 981886983952621714) (lf 12953575599) (lf 8302034753247350751392) (lf 10939924496)) (node (lf 106113677893785) (lf 44535120453701) (lf 140203907735727) (lf 139648580960286)))) (node (node (node (node (lf 873787397950718084) (lf 1925155) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 8560262138234951729288) (lf 132507192074417)) (node (node (lf 9887797112474236461060) (lf 1925315) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 12684992677) (lf 132506252353743) (lf 3490073)) (node (lf 118207768879251) (lf 12416508055) (lf 53332690034775) (lf 3375457)) (node (lf 52229017165847) (lf 1441187618913386528) (lf 62129454243881) (lf 10200973336))) (node (node (node (lf 7231862348606289805445) (lf 11274977320) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486285992611741450374) (lf 6241787981) (lf 208915598770268)) (node (node (lf 113809185431687) (lf 13422755912) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 1531274456545656852) (lf 3260715)) (node (lf 1261025489527685140) (lf 35738222026805) (lf 123710025162959) (lf 3441009)) (node (lf 18144022437905) (lf 46734412161093) (lf 15638012073) (lf 10940022812))) (node (node (node (lf 22541129293831) (lf 15033172020) (lf 22541129293831) (lf 22541129293831)) (lf 101716168319113) (lf 6376005711) (lf 140203706269886)) (node (node (lf 7674638256168252850316) (lf 131955757547606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 119311441666201) (lf 3440961)) (node (lf 7969822186296669536392) (lf 69823350956091) (lf 12986944728738600452128) (lf 3441021)) (node (lf 87046201075363972919820304) (lf 118211393167559) (lf 1080994218401956012) (lf 10603626526))) (node (node (node (lf 110512261111943) (lf 15772155968) (lf 110512261111943) (lf 110512261111943)) (lf 1532067) (lf 53331750412361) (lf 3416479)) (node (node (lf 46732801187861) (lf 139653412798566) (lf 46732801187861) (lf 46732801187861)) (lf 132503030833297) (lf 53332555817045) (lf 3342667)) (node (lf 85837127663781805736230924) (lf 140200686117039) (lf 9445746396616225063072) (lf 13087408144)) (node (lf 123708011454621) (lf 57729259970569) (lf 9372026984762366017742) (lf 1335348)))) (node (node (node (node (lf 1409392645) (lf 16107462768) (lf 1409392645) (lf 1409392645)) (lf 774711505958748292) (lf 1695949) (lf 8892402629997261095088)) (node (node (lf 95117487743109) (lf 1597560) (lf 95117487743109) (lf 95117487743109)) (lf 15906349229) (lf 132505178579145) (lf 3178789)) (node (lf 10268893319) (lf 12349390998) (lf 69825498701911) (lf 3490145)) (node (lf 122608365592719) (lf 141300197695649) (lf 66528037642313) (lf 109961363914776))) (node (node (node (lf 4765048839) (lf 11275165736) (lf 4765048839) (lf 4765048839)) (lf 57727112224777) (lf 7315496973) (lf 1711436585126035516)) (node (node (lf 113810124955783) (lf 15033172052) (lf 113810124955783) (lf 113810124955783)) (lf 12819226767) (lf 1761367) (lf 3178801)) (node (lf 119307280507029) (lf 35738221977629) (lf 123710025097375) (lf 3252619)) (node (lf 53328528793617) (lf 112713432342661) (lf 909419) (lf 13087506460))) (node (node (node (lf 22541666164741) (lf 16107044916) (lf 22541666164741) (lf 22541666164741)) (lf 8560118005452542083208) (lf 100949364644900102929432590) (lf 141303419248833)) (node (node (lf 1234000593027235859) (lf 126458870415456) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 91882494582086001678942224) (lf 119311374549144) (lf 3547567)) (node (lf 87421711769747) (lf 11732417495893935505438) (lf 1585320401323032608) (lf 3359103)) (node (lf 123705863954589) (lf 127007083520135) (lf 62129856897071) (lf 10603888670))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (lf 3288703013) (lf 53331750395977) (lf 3178765)) (node (node (lf 86321931657349) (lf 1925240) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607889) (lf 53332555767885) (lf 3375445)) (node (lf 121506572230797) (lf 140200551866527) (lf 61029808136231) (lf 123154966773776)) (node (lf 123708011454609) (lf 12101532530700077023240) (lf 62129856946281) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245634987450e35 0x245e14b82990305 0xdb61b6837704f5 0x130a48cc65d0aed) (w 0x3d4185491b8a42 0x247e2a484c8923b 0x1d4a490c7610e15 0x249638c89238eaa)) (q (w 0x62e22584490315 0x93e129824f0741 0x5ba493c2c30185 0x24a60c2818d0662) (w 0x24ae29f85350861 0x5a496c7610ebd 0x133a497c1130232 0x246a498c53707ae))) (q (q (w 0x7940ac491b821a 0xdac1ba827a9267 0x239c26c88b686eb 0x24de3aa86d4926b) (w 0x211249cc74f0de1 0x1c5a49dc87b0656 0x19742b8493d8ec2 0x25060f58541127f)) (q (w 0x233a362c7450d89 0x22aa4a1c8ad09ae 0x250e4a184d509b2 0xc724a2c5e70ca1) (w 0x1d543804947870a 0x20ba4a5c7191293 0x1e624a6c3270652 0x25364a68795064a)))) (q (q (q (w 0x1632385c93d0e15 0x253e1ed893d845e 0x21bc417886b10e6 0x254e1ed858c92a3) (w 0x1e8c3cf894f0f29 0x1c8438f49558f4e 0x15744abc6db0e3f 0x256e49b86c292b3)) (q (w 0x21ac4a885b110e5 0x1b0c1864951905e 0x16c44aa495d8cee 0x25563d3879f0f2a) (w 0x1eb24afc3db0999 0x1d1438149619276 0x259629d84ca92c7 0x1b4a4b3c3dd099d))) (q (q (w 0x139c2ab46d38ec2 0xbb413d44e789d2 0x25ae0ec81a292d3 0x1cd24b6c4a90aed) (w 0x1c5437a47358ec2 0x25be133841d0d72 0x5a4b8c22d063d 0xde41d4497387ba)) (q (w 0x19d435d497583c6 0x1d543a046bb84ce 0x8b419049778d86 0xdcc1d2497986e2) (w 0x25f6317891092f7 0x9ea4bfc3291059 0x1d543614981851e 0x208c44f80169307))))) (q (q (q (q (w 0x261639086c8913f 0x12ec18689878e0e 0x22dc26b88d89313 0x26364a5855e9317) (w 0x1d7a4c7c37d04f5 0x256c1cb46d38da6 0x1c1e39087069323 0x97a4b9c3b312e5)) (q (w 0x1d0a4c9c2090416 0x265e36b89958e8a 0x133a4ccc53112cd 0x1ae4133499b8a76) (w 0x1cd639a875e8d73 0x13ca3afc22f063d 0xbec1d4499d82ce 0x1f4c3ed8016933f))) (q (q (w 0x47409081170fb7 0x222c49787e09343 0x5da497c9a1101a 0x82c18f49a18a0e) (w 0x269636287569347 0x26a631d89a78616 0x3b44d5c5070692 0x26be3a28756935b)) (q (w 0xc444d8c9a50c75 0x26d64ad830a9367 0x34a4dbc08702a5 0x173c30f49b9813a) (w 0x24dc3a949bb88ea 0x26fe4d28308937b 0x1b5a4e0c0ff02b5 0xe5a4e1c6ab0e8a)))) (q (q (q (w 0x26c418449c5936a 0x27260e0878e938f 0x272e0e0835d0729 0x1c6c4e6c7450dcd) (w 0x27462ae89cf87fe 0x18e2355c7450d55 0x1d4c31d49d38b8a 0x249431d47538cee)) (q (w 0xc224eac55f124b 0x252c25a49d78682 0x19ce33a867293b3 0x19d633b87010969) (w 0xeee33586e10775 0x12e2370c41d0dde 0xc324edc50301ee 0xda41d249dd841a))) (q (q (w 0x15644ab839093bf 0x278e4a5855893c3 0x1c0c33c87570c6d 0x256c1c849e58972) (w 0x3d425c49e78616 0x27ae242855e93d3 0xd044f6c9250ab1 0x188c14a861a93df)) (q (w 0xe5c4de863893e3 0x172431c49f38682 0x1bae39086ea93eb 0xdd234cc67b0d31) (w 0x7741d583a9069a 0x27e6245855c93ef 0x1d5a4fdc0ef0f75 0x26c448e49fd92c6)))))) (q (q (q (q (q (w 0x19b400149ff8682 0xd044d4466d8cde 0x2806106857a8cdf 0x692501c5c50c6d) (w 0xcd431d4a0582c2 0x19e438184b4940f 0x1c0e21d86368cf3 0x1bbc33587250b95)) (q (w 0x19ec3574a09883a 0x12142d183fe8d5f 0x622506c0691417 0x3d41864a0f82c2) (w 0x19ee33d86ca9423 0x20bc365c9ff1059 0x19dc38084b89427 0x99a50bc719142b))) (q (q (w 0xd4c32b46b58d6a 0x1bce379841c9433 0x1ce250dc9bd0c81 0x287638e87398e76) (w 0x13ca50fc55f0c26 0x1a42510c54702c6 0x1ba2511c6c30eaa 0x3d44fd46e98e76)) (q (w 0x1214245877893f7 0x289604e818c8ef3 0x1a42513c3b50975 0x19a40014a299292) (w 0x57c0d2466b8cd6 0x28b628184b89457 0x1a54356c73b0d59 0xc1dd8668945f)))) (q (q (q (w 0x19a628185588777 0x1b52518c3730ca1 0x28d61cb8a338ea6 0x28de25c8a29026d) (w 0x2842514ca290971 0x58c2184a39840a 0x1b5c3a286929477 0x276a51ec1370d27)) (q (w 0x1c0251fc50313c6 0xe1432b4701926e 0x2906078813c926f 0xc2a521c0a101ad) (w 0xc2a33bc6770d86 0x4dc361c697130a 0x130c385855c930b 0x291617b80d68e17))) (q (q (w 0x38a523c20d0611 0x8bc4174a4982be 0x29364ab855e9497 0x352385c4850e15) (w 0x26344ed4a4f80f2 0xd2407b89a8931b 0x294e0e089ec94a3 0x39425c4a558682)) (q (w 0x29660da89ec94af 0xd1c31c4a5b8692 0x148452a4a5d8b92 0x107449c871294ab) (w 0x293a297c52f1273 0xcc41a74a5f813a 0x298e1be865694c3 0xe5a532c2bb0185))))) (q (q (q (q (w 0x6b42b94a6785ae 0x269c31c4a6989ea 0x6942368a3a94d7 0x24ae1d9892b0352) (w 0xe5a51dc53b0add 0x142c5284a3d947a 0x29be4fe863a94db 0x111430e4a718972)) (q (w 0xaec0634a738c46 0x29de034824894eb 0x142c25c4a798b46 0x1cd639a861094f7) (w 0xe9415b82910609 0x14c42644a7d8752 0x2a0609484cc94ff 0x194a541c129113d))) (q (q (w 0x2a1e1b98a858a72 0x2a261a5834d04f5 0x4d2545c5410ca5 0x14418f4a8d9452) (w 0x11ac2fd4a8f809e 0x1d163a287369523 0xc7454782b9046d 0x2a4e09184cd063e)) (q (w 0xea41d5836f1511 0x9ec54489de952b 0x277e54a82f505d2 0xdd231fc9fd0c7d) (w 0x27f61d283ab05ea 0x2a4e54981231345 0x2a5e24b85370ae9 0x2a66298850d0ae1)))) (q (q (q (w 0x163a54dc0811381 0x160c18d4a9d878e 0x56401481548b07 0x1b9e3a286e6953f) (w 0x9ea3a1c9af0e85 0x584199474586d2 0x2a861b9831a935f 0x22ba543c65d150d)) (q (w 0x1872551c5a50b36 0xacc4c04aa58b4e 0x2a9e023858c9303 0x1002554c0bd0351) (w 0xadc3284aab8912 0xa556c36d0752 0x14e426746738ce6 0x2ac62d3858c955f))) (q (q (w 0x48c559c62b11a9 0x2ade05c81a8956b 0x263a55cc0b501b1 0x1b9c1ff498f8706) (w 0x2aee1ef84188dcf 0x195a55ec5390995 0x1c041c94abf8bb2 0x1b7636f86dc8e03)) (q (w 0xac41904ac18726 0x2b1625780da9587 0x11ca563c3cf07f9 0x3dc53d44738176) (w 0x9a413983509593 0xdbc56183a886a3 0x2b2e315897c9587 0x22d2566c9970729))))))) (q (q (q (q (q (q (w 0x194a567c5a50b42 0x249a568c27b06fe 0x12453a492788e2 0x29960248a6494eb) (w 0xfaa2fbc5c30bed 0x170c2fc43eb8766 0xfa61d983e88bf3 0xf121f3c3b307cd)) (q (w 0x134c49843c58762 0x8de10582369263 0x175a2fdc5c30bf5 0x82410f45d78b82) (w 0x26061048980843f 0x1732548c5c31521 0x16f42e545cd8b7a 0x8a610382288b97))) (q (q (w 0x17921eac3af07a9 0x81410945e58b7e 0x85610282148427 0x297a4bcc12b12f1) (w 0x77c4954a5f83da 0x296e2838a5a9257 0x37a001c6710005 0x1ac413340df8d12)) (q (w 0x1a2635982668ce3 0xa32133c6b704cd 0x1bbc20e428d8d7a 0x1ace378841c8d63) (w 0x107235bc6f50839 0x1be422f441d8dee 0x1af638684ea88bf 0x13aa377c70f09d5)))) (q (q (q (w 0x1d8422f44eb8e22 0x1af63b086bc88bf 0x1bba06fc75501bd 0x1cec34246ef8eaa) (w 0x1a5e39086968d0b 0x1a6a275c72109d5 0x1b7c343469b8dbe 0xa3636f828c8d0f)) (q (w 0x19c236fc74d0e5d 0x1d3435846718e9a 0x1a863a786a08d63 0x1a22378c74f0e4d) (w 0x1d3c35946898e9e 0x1a8e39f86a28d67 0x99a353c73f0d4d 0x1c5434e42678e62))) (q (q (w 0x1bd638a86fc8d3b 0x1ada001c7150005 0x1b4434146b78e2a 0x1b4644b80168d07) (w 0x5a213c427002d 0x1ff400b43b18762 0xece1d980168def 0x5a210c421002d)) (q (w 0x20cc00b442d885a 0x1bf644180168df3 0x5a386c887002d 0x228c00b470f90d2) (w 0x1c5645380168e23 0x5a390c89b002d 0x224c00b47279116 0x1cc63ce80168e5f))))) (q (q (q (q (w 0x5a39dc88f002d 0x1ddc00b473f909e 0x5e3df80168e9b 0x10c200ac0150861) (w 0x2c218474f9002 0x4600884308017 0x1b42218c81b0e9d 0x80c37b46d19036)) (q (w 0x1d3e19289788def 0x1bf237cc7f30df1 0x202438646fd900a 0x1c3e3fd870e8e1b) (w 0x1c52388c8270e21 0x207c39047159056 0x1c9e40687268e43 0x1cc2397c8150e5d))) (q (q (w 0x204439d47318f26 0x1cfe3fb873e8e77 0x5a3a6c76f0e99 0x5444f40178f6e) (w 0x1d5647f800b0022 0x16cc25483c10835 0x47c08a83b08ec3 0x3dc19f89c48edf)) (q (w 0x47c08a889e8eef 0x173c251861a8f3b 0x1ff64c7831c8f7f 0x1062400c9970721) (w 0x1872419c4a90b72 0x15b2427c5af0bce 0x2602434c53d092e 0x98412f831b06fa)))) (q (q (q (w 0x162a441c22f0b5e 0x16d42f38887845e 0x223e1bb83a89117 0x1d12449c9910611) (w 0xeac1d282e705e6 0x225e0e989ea8e8b 0x226e17982e704f5 0x228e23d84830839)) (q (w 0xe5a453c51b0ab1 0x814122497985b2 0x1a6439e4981840e 0x271609380e29323) (w 0x208c47f889b0f0d 0x25e04b828c95a7 0xa3609783710639 0x2b5631986ad0e8d))) (q (q (w 0x2b5e27b85190ab1 0x9961b1826506c9 0xd8e1b883730fdd 0x4da1b2c4f7114d) (w 0x156256cc0e9020e 0x150c3aa4adb942e 0x2b7e2ec861095bb 0x1d52570c0b50351)) (q (w 0x1c3a571c54b0a8a 0x2b960058011002a 0x1e04397809d01b5 0xf6c1ee84090816) (w 0x2c008871495cf 0x1f406d4ae9920e 0x1c455c4aeb813a 0x2bb61bc83a69573)))))) (q (q (q (q (q (w 0x4ea577c4830abd 0x1f62578c0590216 0x4b44b34af3825e 0x2bd6280855e92cf) (w 0xeac1d083730cc1 0x2be61b9865695ef 0x227a57dc54b099d 0x227a57ecaeb1572)) (q (w 0x2a0a57fc127025a 0xeb425a4a838262 0x2bb632d8aec9603 0xb8617086710d7d) (w 0x1c4237dc6b10df5 0x18da581c1310252 0x8141234b058b7a 0xa043204b07840e))) (q (q (w 0x2c2e19c863a9613 0x2c363ec854d10fd 0x2c3e02f80f30279 0x1fb2588c6990e95) (w 0x188a589c9130a9a 0x1a41234b158bce 0x21f432d8912962f 0x2c443194b199216)) (q (w 0x195258dc13b1623 0xf6c2c44b1d8bce 0x2c862f385ad163f 0xffa591c3850fd9) (w 0x1a409e4b2580d2 0xce41aa8390964f 0x2ca624384008673 0x199a584c2831611)))) (q (q (q (w 0x2cae32986570bce 0x1d22596ca2f0495 0x265c3194b2f8dd6 0xc8a598c397132f) (w 0x14542674b33825e 0x2b9643b8ae4966b 0x2cd608283c71669 0x2cde3c582ff1219)) (q (w 0xc8a59cc3590729 0x541d94b3b8442 0x2cfe21c8636967b 0x2d0632d83790ca5) (w 0x162a5a1c4750831 0xb4435c4b458bce 0x8cc2c54b47858e 0x1c9a5a5c5eb1693))) (q (q (w 0x235400a800b0022 0x2bf60ed8afc969b 0x13421b3c6cf06cd 0x270c1244b4f87b6) (w 0x179c2c449c3872a 0xf7409884cc96a3 0x273e4e7855e96a7 0x4f25aac221048d)) (q (w 0x1b4c3224b578d26 0xdb432946d3872a 0xdb43284b598cb6 0xe9a5adc65b05ea) (w 0x133a5aec2ff03ce 0x127c3aa4b5f878e 0x2c3c3364b618926 0x2ba2578caf115b2))))) (q (q (q (q (w 0x1f7a574c907002a 0x1f725b1c8cd0a9a 0x15625b2c8bb0a9a 0x4bc4a3495792ae) (w 0x924517813a96cf 0x2da62808558945f 0x2dae17a82e904f5 0x2cf61eb83dd1679)) (q (w 0x23ec00a80110e41 0x184c50e855a96db 0x12841df841a96df 0x172450d839696e3) (w 0xf6c2674a1b8686 0x2dc603e8b7096e7 0x2dd620c802d0821 0x133a5bbc2c10bf1))) (q (q (w 0x35a5bcc3dd0262 0x19425bdc2eb0172 0x34a5bec5ef070e 0xd743694b7f816a) (w 0xf1c20c4b818a4e 0x2ca60328b289707 0x1572166c2cd1671 0x150c2644b398a4a)) (q (w 0x2e1e1a08638970b 0x16062c0846b07d1 0x15d25c4c71f0e91 0x6040574b8b8922) (w 0x364149802f089e 0x11411b402f81aa 0x6060918154815f 0x2d6a149c5d106d9)))) (q (q (q (w 0x11c1f44b5b8bce 0x135408e8964971b 0x2e3e2e2857a92cb 0x15ea553c045154d) (w 0x173c3124b918b9e 0x2e5609184ca9727 0x296a5cbcb890ab9 0x25245644a5b8a4e)) (q (w 0x14042ac87191733 0x1a0e34188a29737 0x184a5cec1230999 0x2ab45444b9f8916) (w 0x122c50f4aad869a 0x1e437c4ba185ba 0x184450e855e9747 0x20d42cc883c974b))) (q (q (w 0x554021815a974f 0x25d632d89749753 0x210a5d5c4750829 0x3fc37c4bad8b3e) (w 0x14842ae4baf81fa 0x1e40a84bb18382 0x263c3294bb381fe 0x2ede2548624976b)) (q (w 0x2c261a18b09072d 0x134c5dcc4a90ae9 0x270603f89c09777 0x4da580c5011601) (w 0x6fc4fc4bbd81da 0x12a4269856c93f3 0x2f062578572977f 0x2f0e2f883d90b11)))))))) (q (q (q (q (q (q (q (w 0x24a25e2c5e70c9d 0x12442b74bc78152 0x2cbc1fe4bc98a6e 0x2f3629e86549797) (w 0x119c0d44bcf8bda 0x2f4e07b830a97a3 0xeb41d785a507f9 0x2f5e045815697ab)) (q (w 0x16945ea8b2f0c65 0x1a8c1094b2f80d2 0x2f6624c857497ab 0x11a626584690999) (w 0x5425edc4a70c49 0x15625eec1e1010a 0x6ec2ac4bdf8382 0x2f8e16b839497c3))) (q (q (w 0xc325f2c1f70ae5 0x13c2654be78cf6 0xf8c2674be98992 0x2fae1a0891c87c7) (w 0x2fb61d680f50975 0x194a5f7c0650275 0xc2a5bbc64f16ee 0xcfc1854bf181ca)) (q (w 0x54c1cf815697e7 0x2fd60518928873f 0x15ba4b3c53b12cd 0xef42094bf7893a) (w 0x15042b94bf9893a 0x24c44cc801097f7 0x266629c856c9263 0xf8e29b812107c5)))) (q (q (q (w 0x24c25fec0810ec1 0x1d409083dd17f2 0x2fe615085d69263 0x2ffe23184650ca9) (w 0x18424fac34313e9 0x1b5a600c2dd0912 0xb643084c03939a 0x301e05180da980b)) (q (w 0x124c3114c09894e 0x303629085589817 0x2242607c3530645 0x2274091895f0c52) (w 0x8bc194831e9823 0x169444888311827 0x48c55e4c158b32 0x227431388a5182f))) (q (q (w 0x252458088a09833 0x2234580c6330e82 0x48c60a88851832 0x30466088881113a) (w 0x3066444862b1139 0x8bc12f4c119822 0x56260ec21b1837 0x308608f8c1f80ea)) (q (w 0x2c0260cc1231831 0x22044428c19182a 0x222426a888d09ae 0x2c0644e8c110c56) (w 0x8bc608c3730641 0xb401a8156982b 0x30660238b9c806b 0x2fc2611c7410c65))))) (q (q (q (q (w 0x135c4af4c258682 0x30a60458158984f 0x14e43274c2b89b2 0x30be3538228985b) (w 0x38a618c299043d 0xe1419140e382ce 0x2c04597879a82cf 0x30ce32d8944965f)) (q (w 0x30d61ed85b10b19 0x25a215bc2b70bf5 0x6d44f1496985c6 0x11ca4edc50313b6) (w 0x7043b54473892a 0x74c4e449e383aa 0x30de28086749393 0x1cc261cc59f0c65))) (q (q (w 0x1ea40058011002a 0x16642cf88f09877 0x30fe197827a987b 0x2db647d800b16d9) (w 0x13425dec1af1779 0x310606183e108de 0x1ec10b82ef04b9 0x48c26a84ce9887)) (q (w 0x311e2d5893c988b 0x17e2624c2890c81 0xc22625c2c308e2 0x248c4c183471892) (w 0x197455683a49893 0xd3a556c32706e6 0x275a626c26904e6 0x10fc04d49d7840a)))) (q (q (q (w 0x313e091880a887f 0x4dc348894914f5 0x314e2938ada98a3 0x208262ac3b50af5) (w 0x81c58b4c578c4e 0x4c44b84b17840a 0x3166314881292e3 0x311256acad5162d)) (q (w 0x189c4144b178a72 0x3176319882098b7 0x4da62fc22f18b1 0x6d456d4c619622) (w 0x18c09e4c638a06 0x319e60c815898cb 0x26062d082d91301 0x2eaa634c5a50fe1))) (q (q (w 0x140425c4bab80aa 0x31b6243855e98d7 0x267a637c1c30279 0x11ac1f3499f86e6) (w 0x16941234c718b16 0x5443af80550fe2 0x1fd2103c205040e 0x31c449e49d793ae)) (q (w 0x2514149884e98e3 0x213e0dd8c0c8527 0xa4a605c5ed1815 0x20743fc8b5b0cb6) (w 0x167c4eb88130fe2 0x205c10185990b4a 0xa4e10b82628407 0x2bba40bc4d912d9)))))) (q (q (q (q (q (w 0x2574354496d89fe 0x3036045815292bb 0x12e2639c4630aed 0x261e07a8a39130e) (w 0x18ea63ac62b1041 0x14044d44c778eba 0x31ee4a7881298f3 0x31f61e08081082d)) (q (w 0x257a63fc11712bd 0x31f463f86f70242 0x1bde63a880b07b6 0x257c627cc75189d) (w 0x208263ecc751016 0x253c4014c819872 0x32162f98b489907 0x321e0fd84af0ae9))) (q (q (w 0x31764c1874118b9 0x2c843f885a51005 0x18cc31488131116 0x32264108c751016) (w 0x275c4c1874118b6 0x277a62dc8251042 0x48c18e4c8b864e 0x323e1938373191b)) (q (w 0x20a432885e718b1 0x2b5262cc82118ae 0xdcc62c4ad58b4a 0x316c3fc8c571052) (w 0x275c1a089b098b3 0x1bda62dc8250fea 0x1644401881309ae 0x202c3198c810c52)))) (q (q (q (w 0x208462c881d18ea 0x20a4193897a8def 0xc2419a88210c4e 0x7bc37b874b0cf6) (w 0x1fd453687b5040a 0x20942808c5b0ff2 0x1bdc4c387908def 0x201c41287f50a02)) (q (w 0x189c54388288def 0x1bdc4078c751016 0x31ec40146f79042 0x30e43f886290b22) (w 0x1ab43a089810c66 0x1fe44eb86c71306 0x207463a880b0dee 0x1bde410882518b2))) (q (q (w 0x20a4409888b1039 0x18cc31386290b3e 0x80c412497b9042 0x28e440342039042) (w 0x25ec3a5867b1303 0x1fd44108ad50fe2 0xac412780ae930f 0x2bdc10381510642)) (q (w 0xcd4357832706e6 0x1fd418680e50612 0x275c3fc865b040a 0x1bdc41288210cf6) (w 0x313c41086330e96 0x2be41481ad0f22 0x1fc44c1874112f5 0x20a405785a50406))))) (q (q (q (q (w 0x3222057c82118ae 0x196c3fc89d712ee 0x121440e8c571052 0x203c28080af0abe) (w 0x31a2057c6f7104a 0x1c6c4ca863312f6 0x1e4426a8807015e 0x208463a880b130e)) (q (w 0x12e42808824815f 0x3d451c86c90e0e 0x134c3c8880f100e 0x202c057880309ae) (w 0x320a057c7f518ea 0x1d04319897b0b22 0x28e431489831026 0x1fd44108c751016))) (q (q (w 0x317c1904203900e 0x48c19484cb0c96 0x31d440582030f22 0x20a405786f71042) (w 0x2c8440e420398ae 0x202c2d285a11006 0x20a410187f118ea 0x208431488130c4e)) (q (w 0x31f2127cc5d040f 0x20843148813015e 0xac44c087908563 0x1ed2158c7f5049e) (w 0x54c3fc81ed067e 0x1e443b68123073e 0xac44018ad500ce 0x1d2c3578b0700aa)))) (q (q (q (w 0xc2418680e50c66 0x202c1028207049e 0x1fc405786f718ea 0x2be3fa88210406) (w 0x2fe2101cb010f35 0x134c4b3420588a2 0x93e5f68202840f 0x21a2158c4d718fd)) (q (w 0x134c5e4439f8cb2 0x192e26c8bfc88a3 0xb3237bc5ab129d 0x135c49842cd837a) (w 0x1e460e08b808edb 0x286a3cdc1ef1559 0x142459f47b585aa 0x211404487868fe3))) (q (q (w 0x211403b889e8feb 0x200e5518ba68ff3 0x2f021ddc0af0775 0x1bd439548078cb2) (w 0x15cc25484de8deb 0x18c4479472b8ae2 0x321a407c62b1017 0x97a409c53909aa)) (q (w 0x40a40ec073045a 0x14b2081c00d000a 0x5b2296c6b30e26 0x5b60d481ab03b2) (w 0x252428487030969 0x17cc32b46b39246 0x122c24388b48e27 0x2c00a874c9043))))))) (q (q (q (q (q (q (w 0x15c2412c7830022 0x14e4268482998e6 0x128c287857290d3 0xa9415586109263) (w 0x259e1bc8a8a929f 0x25de192822f1541 0x61c15f829d187d 0x25ee0d2896b030a)) (q (w 0x29fa39ac7350c89 0x1264005498187b6 0x10dc2ac4987894a 0x2bc33544378aba) (w 0x19ce05786728cd7 0xa336c0af0cd9 0x2bc35c4003815e 0x1aee05786ba8d73))) (q (q (w 0x19c235ac0af0d69 0x2bc3444671815e 0x99e05782668d13 0x2d1a4b7c0af12dd) (w 0x2bc17049d7815e 0x2be0578af085c3 0x20f250dc47712dd 0x3fc44f4a398c52)) (q (w 0x16a458f4aad81fa 0x2bc607a89e695ab 0x2bde11785ab0b15 0x187a580c4851211) (w 0x1842583c29b051e 0x4439d4b3f890a 0x2d1e47180150016 0xe9a5c0c6730839)))) (q (q (q (w 0x26543194ba783e6 0x2f2609484ca9783 0x2fb6313862911ed 0x2fe60fe84d50aed) (w 0xa86150829f0319 0x1e444d809f01a5 0x30fe10e857a97fb 0x313e11883e50b19)) (q (w 0x30fa4dbc4d7136d 0xc7c3fe85850baa 0x263c32b4c578786 0x2f4e19f8bd298b3) (w 0x2f7a62dc3b71701 0x88454e4c5d8a02 0x2f9e5f3874a953b 0xdcc62fc627120d))) (q (q (w 0x23ec17d884098d3 0x2c7e58f8ab298e7 0x162a63ac2210b1d 0x167c6394c7b8442) (w 0x14044814c738b4a 0x31fe63488fe98fb 0x221a640c04707cd 0x169c2c548878b86)) (q (w 0x162c02885889907 0x48c18f4c878b86 0x324631488fe9913 0x3860ac80e102b5) (w 0x1b42649c62911dd 0x4f264ac115023e 0x14440c64c97836e 0x326e07a81389933))))) (q (q (q (q (w 0x25ba64ec5010969 0x7fc2bb4c9f8b92 0x19417c87829943 0x31cc59283ff1082) (w 0x18c1244ca391fe 0x32962d488b280c7 0x329e64885a711dd 0x31fc2e1865118bd)) (q (w 0xe7418d4ca991fe 0x32921cecca918fe 0x884128884114f2 0x186447d82c5073a) (w 0x23bc319874b0d5e 0x23fc2c88ca91922 0x1094215842f1876 0x328c1e3858884a3))) (q (q (w 0xbec41288fb0912 0x1bac12885c305f2 0x23bc63986330e92 0x10bc61d88ff1922) (w 0x9221cec4250856 0xe74420806918f6 0x31cc319874b0d5e 0x30ec47f85c3058a)) (q (w 0x23bc212842b085e 0x22ca1cec2511922 0x9441ce8825963e 0x324447785c311fe) (w 0xe7631588fe84a3 0x23fc1938ab50639 0x542128c25118fe 0x325418e4ab581fe)))) (q (q (q (w 0x134024816c98e7 0xc9c0c04c7b801a 0x186c32c8c5e8303 0x23fc2e085c3095e) (w 0x9d413783010606 0x317c47f461b84a2 0xe540e087e698ff 0x1d2c1a983850dba)) (q (w 0x169426286330cae 0x10ac2e188b307ce 0x2c7c1288877058a 0x21042e18c8718fe) (w 0x10ae30d88e311fe 0x23fa58fc5c30b11 0x3f41d94c958c4e 0x328e0f6815301fe))) (q (q (w 0x7341cb83451205 0x1ea40918ca30f92 0x1abc124805500d2 0x1694319874b0dba) (w 0xe7446a83db1166 0x10ac2c58c870442 0x23fc30d88e3163e 0x21dc162881b0b86)) (q (w 0x94413783011082 0x2b34319430184ea 0xc0c2d383008857 0x946128827504de) (w 0x94612885c315ed 0x324a13ac11b1265 0x14e4331425184a2 0x186e2a686568603)))))) (q (q (q (q (q (w 0x206e2e185390cad 0x23fa499c5c31859 0xcf435d425184a2 0x256c1c74acd866e) (w 0x2c7e043841892b7 0x2c7a616c50113fd 0x74c1ca4b1f89ae 0x329664888ee990f)) (q (w 0x1b42654c5b31165 0x13ec31b4cab81fa 0x32be2a08656995b 0x1942545c3851515) (w 0x1342658c5c306a6 0x16d44204cb3825e 0x32de034824a996b 0x2e362668b8d02a5))) (q (q (w 0xe5a399c6bb0e65 0x3d433b4cb9860e 0x255e4ab83969977 0x1f9a5abcb57072d) (w 0x12c1f44cbd8372 0x170c32d8aa4997f 0x28c2552c2510b82 0x2a946524a318b86)) (q (w 0x23fc47d887718be 0x33062d78886954b 0x162423a83c71649 0x9442e085c30c3e) (w 0x1bac2d388ff0b4a 0x21042d286330e92 0x23ec64888ef1982 0x1c92660c7a911fe)))) (q (q (q (w 0xc4eb47258ce2 0x33164eb83969987 0x187a247c6fb091d 0x2c8455946fb8b66) (w 0x15443328c9111de 0x23ec45988ff0712 0x238c25486fa9923 0x170c66088b31922)) (q (w 0x2a9447d82510b82 0x238c25787828df7 0x1872648c1d3039e 0x9442e085c31952) (w 0xb5c65883949953 0x12bc64a8783120e 0x17042e186211922 0x32c63a586dd04a2))) (q (q (w 0x13e4282845b0de5 0x32c4471855f0aba 0xf406e80250cda 0x1a4200813b027a) (w 0x1bac38f8ca9164a 0x18cc3a587490d32 0x164447f88950b76 0x188464884750c3a)) (q (w 0x32d412885c10b86 0x17042e186fb0c3a 0x1ea455288fb04a2 0x134c51d403d9206) (w 0x16ee034840081bb 0xe3a37dc4ab0add 0xe14657489585b2 0xe1465e83949477))))) (q (q (q (q (w 0x2a1c40d887706a6 0x3254483862b11aa 0x1ea4319874b0dba 0x23fc01e88410b42) (w 0x21dc32e8a30954b 0x32544838aa505b2 0x2352518c03d1082 0x238c1a9839d1036)) (q (w 0x238a552cc95120e 0x170c50c4a319462 0x286628a8c95120e 0x1f9c315861b11a9) (w 0x23fc2e18b690376 0x157427c88a28c37 0x186c4624c918ab2 0x241c1a989031953))) (q (q (w 0x18cc3a4871f192a 0x28c442085a10f52 0x19ca657c03d11fe 0x32a2658c109021e) (w 0x32a63a4871f06e6 0x1b7464388771206 0xf42d086330e96 0x1ea447f88411462)) (q (w 0x32be64a8907195e 0x2be443b4a199432 0x32bc28a8a19190e 0x1b7464a89070b86) (w 0x16843d486330e96 0xf447f8a311082 0x32be10882469433 0x25bc65ac33b0c71)))) (q (q (q (w 0x1ea46548632997b 0x21dc4818a310b42 0xf44208a1905b2 0x28c664a890711fe) (w 0x21dc518851515f1 0x32544838a1905b2 0x286601e85c31082 0x16442c9888711dd)) (q (w 0x286401e88ff1463 0x28ee2e18a3a9953 0x2172660c04f07cd 0x1d2c36e83910682) (w 0x21dc3f381b90c66 0x189c4838a871476 0x23fc48188e30f52 0x2a94654839d11aa))) (q (q (w 0x2ace55988fe954b 0x186c0e9837310ed 0x189c48388c516d2 0x18cc3a4871f1206) (w 0x32a447f8aa50f52 0x2a9619a891c8c37 0x25ba27fc4ff0abd 0x265c47f4ca9859e)) (q (w 0x6e451d87e6998f 0x21dc1a08cc70722 0x24cc40d865d06a6 0x2acc42e8c95120e) (w 0x1ea648187a911c6 0x193c32b83730ccd 0x17f42e18c95120e 0x1ea42a8861b0a2a))))))))) (q (q (q (q (q (q (q (q (w 0x170c57c461b807a 0x2864518861a8f53 0x6a201ec8ff007a 0x101c2bd461b94ca) (w 0x12bc3104407881a 0x206e4cb838e881b 0xf4499c4d5182d 0x3254483839d11aa)) (q (w 0x46c18e48e391c6 0x286601e832706e2 0x18ca518c3411205 0x199430e48019002) (w 0x154412885c10b86 0x140446245c191c6 0x15343f3890317be 0x23542e18c7f0cae))) (q (q (w 0x1d2438f8353073a 0x21dc47f88e30c66 0x240e2a68b2a8c3b 0x238c2a885a70b82) (w 0x1f9c1ce88d5194a 0xb6447d88010382 0x18cc3a586dd071e 0x210447f861d11c6)) (q (w 0x329c2e04a3b90ee 0xb6447d8a3b070a 0x70436e87e7071e 0x238c31988010e96) (w 0x210430e88ff10ee 0x1e0c5f88bdc8b83 0x7040ea867b0fce 0x238c31988010e96)))) (q (q (q (w 0x23fc1ce88d50246 0x170447dc03d0652 0x170643b885d0c3a 0xc7230ec02d0789) (w 0x235401e8123064e 0x2f5a51dc5c1073a 0x19a43e44ab389ae 0x238c01e81ad03de)) (q (w 0x17046348a3a8cd3 0x305447745c191fe 0x23fc3138629120e 0x170251dc03d0656) (w 0x2be643b885d1462 0xca411689dd04b1 0x1b4401e807304a2 0xf407280ff01fa))) (q (q (w 0xb3423e896e84b3 0x2f5e1dc84b688fb 0x1c7c3348c690741 0x94419386330e92) (w 0x2be42e08335007a 0x30a22e0c8c511fe 0x149c483466989ae 0x9e463d832295f3)) (q (w 0x149c3f3803d085e 0x170c28a8657120e 0x317a483c8e30b82 0x14542e183530cae) (w 0x32aa5eec8ff0b82 0x20025efc03d01fe 0x23fc47181c11462 0x30560ea8be29463))))) (q (q (q (q (w 0x2924368809d1931 0x1544217842517be 0x10be01e81d911c6 0xc4c02983e51925) (w 0x68c069817b02a2 0x10bc03680b5120e 0x7642e0851504a2 0xe7446a8a310fce)) (q (w 0x2f7460a8783007a 0x18cc3a586dd10ba 0x238c420887711fe 0x1f2413c826f069e) (w 0x1d2c33d885d17a6 0x5ee47f88770c66 0x1ea450c8af90fcd 0x17040bd851511c6))) (q (q (w 0x13d42af417b918a 0x1e0c0c681d5090e 0x54403f8085015a 0x238c01e842504de) (w 0x121c63e855e815b 0xf40d681ed0f06 0xd4c63941a391c6 0x2b403f833511f6)) (q (w 0x2acc45981a302a2 0x235401e832904b2 0x1d2c33d817b073a 0x23fc31987490e3e) (w 0x2f4a056c87710ba 0x2174319874b0cf6 0x23fc43b80ad0f92 0x48c462817b1476)))) (q (q (q (w 0xf61ce88d5007a 0x166c2d2882511dd 0xf42c885c31082 0x221c64940ad91fe) (w 0x2b447f803d0b22 0x2b607c866c807b 0x5ee22e84570c21 0x15041c286590ca9)) (q (w 0xa9411441a38bce 0x682114c2470496 0xf2420e424782c2 0x43c0848cb10776) (w 0x19643954109875e 0x16b4254841084a3 0xee41e48b8084b3 0x9e61938c1084df))) (q (q (w 0xc72152cc2f0d69 0x16321a7c32706e6 0x82c13d439d846a 0xc7418f836906de) (w 0x8c1254425807a 0xcf4188401b8036 0x2d4029442f841e 0x17062d38b5088bb)) (q (w 0x5522e1c1f1102d 0x1fec4c746d1864e 0x1ad23c1c03d06e6 0x1bca3d4c2d30596) (w 0xc8a3e4c50909f6 0xcec18447e78f06 0xd541ac86b4902f 0x210632e8bfa904b)))))) (q (q (q (q (q (w 0x1f4448681ef1915 0x217601e87b11056 0x9be1db83d104dd 0x21de0d484710cad) (w 0x30c2443c4d91771 0x82c18d48b38062 0x235602a8248918b 0x194a471c5e71905)) (q (w 0xc9c55048ef86e6 0x2164471885e91f7 0x88447148ff90ca 0xdb601e836c920f) (w 0xdd213dc03d04f5 0xf44fb4375807a 0x286601e8a8893ef 0x2a52495c03d1255))) (q (q (w 0xf44fe4a31807a 0x263e01e898e93fb 0x1ff251dc03d15a1 0xf444147fd807a) (w 0x2e01e800a9107 0x226a3a2c03d0e89 0xf4008489b807a 0x5601e80148023)) (q (w 0x2daa544c03d16b1 0xf45ad4a95807a 0x277e01e89de9567 0x2ed2568c03d1679) (w 0xf43b64af9807a 0x1e6e01e879a8edb 0x261a4b4c03d12d1 0xf44bd4987807a)))) (q (q (q (w 0x2cf601e8c5892f7 0x315a5a8c03d17f9 0x2c14480403d807a 0x2d6e144821496b3) (w 0x20ac40f88e31029 0x2c39f4b6b8416 0x2ed600a87109703 0x2c00a80110e5d)) (q (w 0x197432d88e49773 0x540088b8097bb 0xeac176836c9703 0x17442bd4bdf874a) (w 0x23ea5fdc5b50432 0x46c4a348fb8416 0x30563c1865297fb 0x30a600580150df1))) (q (q (w 0xdb61b689690751 0xeac1d2836912d1 0x28ee5be8a3a985f 0x1f5a5bec38704f5) (w 0xda618c78f01ea 0xd043204c57813a 0x2c0088bb498b3 0x303626c8c0c976b)) (q (w 0x317e19b833d0d71 0x31a63d280f510ad 0x20ce26c808b1065 0x31ce3d580f510bd) (w 0x27ec3c680f70f2d 0x1c4e1c3871293f7 0x195263ec2ab0c1d 0xe1c5544c7f8bb2))))) (q (q (q (q (w 0x13640ab438784f6 0xd341b64aa98116 0xd2e32e8bdf0696 0xd2a1b6c3b90975) (w 0x3fc39d4bdf864a 0xbc413d473b81fa 0x4345de4c8385ca 0xc944628bde977b)) (q (w 0x7dc5ef4c8b86e6 0x7f40f887bc97bf 0x325626c86fa9927 0xdee1c0837b04f5) (w 0x5a1c0cc831815 0x320e00580150022 0x188a64cc15f12f5 0x3002652c4a90b72))) (q (q (w 0x446144ca78bb2 0x32ae1b4827a9853 0x1842663c5030fa1 0xee41fe4cc98bbe) (w 0x1cbc2d8893c9997 0x32660898c98999b 0x30821b7c36f1955 0xee462d4c2189b2)) (q (w 0x3a4079867298b7 0x333666686fc9957 0x3262370c3ad0dc1 0x2a4457b4c998026) (w 0x125c2b94ccf988e 0x334e32f89de99a3 0x33561bd8a0504f5 0x2862606c1f11819)))) (q (q (q (w 0x30be6178a3105c6 0xd2431f4cd783de 0x227a31fcac90a16 0x162a66cc12b024a) (w 0x81401b4cdb9522 0x28743084cdd8af6 0x2ec62428bb0943b 0x69a66fc515157d)) (q (w 0x18ac43041a79896 0x44c08c889e99c3 0xb743fa82608227 0x1d5208cc239058a) (w 0x12943aa4ce38a1a 0x143c3aa4ce58932 0x31b2673c53d0a66 0x14fc3aa4c6d83aa))) (q (q (w 0x33ae2a3875499d3 0x15ea676c0d90f0d 0x7cc1d04cef8bae 0x33ce36e873c99e3) (w 0x327a67ac501146d 0x143c00a4c9f8b8e 0x33cc1ca4cf78a1a 0x2a6c070873e99e7)) (q (w 0x184c22c860e99f3 0x29e053803699f7 0x195428685ed0ea9 0x33f632c82511262) (w 0xe02671c50f19c5 0x94467e8ce306fe 0x16e4411854103be 0x173c1de857a8703))))))) (q (q (q (q (q (q (w 0x14cc29e875499fb 0x33ae2a78cea99ff 0x7c44e0879d02b1 0x22dc2a889350116) (w 0x1c1c3ad8c58926b 0xfaa680cac90a16 0x340e20b841b08c2 0x202a5c7c3b5171d)) (q (w 0x3072682c62b0b56 0x18ac3ce880f00fe 0x2b043764c1d9a0a 0x122418e83ff06a6) (w 0x2143c381bd05ba 0x306c1e386ed80aa 0x86431888f3188e 0x22dc6828c1d0ffa))) (q (q (w 0x242467083411046 0x18ac32c8bfd0fd6 0x1a8c41283929583 0x841318213058a) (w 0x1a6c1878177041a 0x1c244d885c90dba 0x2b242858d010366 0x16dc49a87cd01ee)) (q (w 0x1fac56083ed0116 0x33841a0823917fa 0x26c631586591212 0x13c560c5f107cd) (w 0x12fc4078c4715ee 0x34066258656983b 0x19241904d058352 0x3074407822f15ee)))) (q (q (q (w 0x86c1e0857a9a0f 0x5ec2964d098b6e 0x1ce451e84c30372 0x1b1c1e381191242) (w 0xc2c623822f0d82 0x18ac44e8105101e 0x13ec28480f50682 0x4662db8ce113fe)) (q (w 0x341c08c875f101d 0x196448489b10f5a 0x243c2a8862f1222 0x192419141198c56) (w 0x3074407822f15ee 0x57c44f452d9596 0x1fac6848cd88d83 0x4dc5c381b90b8a))) (q (q (w 0x1b2433d86970eba 0xd0431581050616 0x10524d8cce101ea 0x12c05f8011077a) (w 0x33523fcc89f0ff2 0x11b42ea83eb0e26 0xf0468484151256 0x8e43fc80050106)) (q (w 0x58c0d485b71046 0x77c1c281a502be 0x12743aa47f98a82 0x58c3fc84911257) (w 0xe142a081df034a 0x4340dc89848ff3 0x26c43fc87eb147b 0x142c3e6852d12fa))))) (q (q (q (q (w 0xca43d680f513fe 0x243c1a084bf0232 0x1cda08ccce10c56 0x30343e6452d8d8a) (w 0x203a362c0e501ee 0x1e7403f87f99106 0x26c661687ad0652 0x22c3728ac7116d)) (q (w 0xed41318c3700aa 0x23cc1788bfb0432 0x208c194888b0ffa 0x1eb44d885b50c56) (w 0x199c4738665185a 0xe24670862b121e 0x148452941198232 0x2b1e0ea8ba09363))) (q (q (w 0x18425d0c5ab1835 0x104a606c475058a 0x13ec4b74c1b88da 0x25dc4074c1d8a12) (w 0x46443d862f1222 0xc9460841198c56 0x1c9639285ca92ef 0x30460e8848b0abd)) (q (w 0x86c683cba11015 0x18ac3ce807f0652 0x1fe2684c62b0f5a 0x128c1e247f98652) (w 0x9542e88bfb0c4a 0xbc43fc807f063e 0x18ac19488230ffa 0xca4683425587da)))) (q (q (q (w 0x1d7c47947f98432 0xd043fc86ed079e 0xca441187fd19c2 0x95431589090fd6) (w 0x24441948bfd121e 0x18ac473887b0c5e 0x302c1f542558232 0xbc42dc88331106)) (q (w 0x2092376c08b0652 0xb741c9830f17aa 0x5dc04986ed1212 0x1c2436e867b0d36) (w 0x7ec564850b0f0e 0x1b143e68103035a 0x22dc49a8c2b1552 0x9f45fe87eb04aa))) (q (q (w 0x12fc1948d090ffa 0xd0441181190472 0x24444738ce1121e 0x18ac43d87ad0c5e) (w 0x9561bf8a048207 0xc3e2f685d10c41 0x18ac4d8811b0fd5 0xe4e2808ce10682)) (q (w 0x243a362c66d1049 0x29521c9c62b0726 0xca44a346ed8a02 0xe4c56586ed0fd6) (w 0x243c43d87ad0206 0x2d5a081cce10c56 0xe4e0e7806505ba 0x2b2c51e8a8b0fd5)))))) (q (q (q (q (q (w 0x243c1a0811911ce 0x18ac43d810301ea 0x21ec0818c2d19c2 0x40e315890f19c2) (w 0x208c5368cd70f99 0x1eb41c4823912c2 0x252c2aa46ed921e 0x1bb408147f98972)) (q (w 0x1bb63158ce10232 0x150432a85e71015 0x6bc51b483386f2 0x267a441c7cd0a16) (w 0x1945464935864a 0x7fc3e687870a16 0x43449a81ad03ee 0x18ac56588330fd6))) (q (q (w 0x2a94576483381ea 0x4241ff493585f6 0x25404984e7026a 0x5d403284871652) (w 0x1f343c3834902ee 0x24d40d681dd03ce 0x1c2434d867b0d32 0x18bc48887050dd2)) (q (w 0x3d425c89490e32 0x338441988e70a02 0xfc42ab40938c56 0x14840dd891b151a) (w 0x1c6404987eb021a 0x12e437f89491242 0x18ac41988e70a02 0x2b22049cce101ea)))) (q (q (q (w 0x24d43e686c90e0e 0x4cc25f81eb0702 0x19341d340959596 0x208c6718a1904a2) (w 0x4cc25f88830bde 0x42608682fb01ea 0x6b40fb8c510f99 0x2543f5810d0212)) (q (w 0x3d46528acb1816 0x305204ac5b905f6 0x98c2ab82970a2a 0x1892065c0550196) (w 0xa7c6758109893e 0x4d408287fd0356 0xe8c1a880c30196 0x5d4192874f02ba))) (q (q (w 0x1f343c383491342 0x24d40d681dd03ce 0x1a641c4882306f2 0x302c384869b0cf6) (w 0x252438c862f1222 0x239c28080f50972 0x16e417d890f012a 0xf1c02a8b428197)) (q (w 0x6ec48d8a8d0aae 0x32c3f5810d0a42 0x1bfc4a489210e32 0x239c26e85010972) (w 0x24c45b85b9012a 0x18ac4878119097e 0x1bb407a81330206 0x259c565409399c2))))) (q (q (q (q (w 0x2f7a04ac1030232 0x43407a88831046 0x2543f5890f1596 0x338437681030c56) (w 0x79c55283a6812b 0x1fac3c3837905f2 0x19ec38c884f1822 0x12e448887091292)) (q (w 0x25447385010c5e 0x1bb407a80931212 0x243c08c8ce10206 0x4344c240938c56) (w 0x32e0fb834a812b 0x40e0f78a190755 0x466104820b04b5 0x2bdc66782c10641))) (q (q (w 0x122c3084135845e 0x75416e839484a3 0xc3419e82128583 0xf9c2c7434b8616) (w 0xeae19a818c8703 0xc8a1f8c9db0f99 0x3dc3e844e786f6 0x17be02583e68aaf)) (q (w 0x282a376c0671555 0x744632474f80ce 0x220e59681389067 0x9ea48dc3ad18b5) (w 0xa5c10f4935935e 0x252e05e827a928f 0x2ad24b0c235113d 0x1d444f499f8102)))) (q (q (q (w 0x26c656788349343 0x25a64c9896904c1 0x264e42f85a11059 0x20ca502ccdb0b19) (w 0x24d251ec7090d32 0x1bf249ac3230466 0x295600a800b0022 0x2a82511ca230621)) (q (w 0xdec49a4aa5864a 0x58c0558754926b 0x26820c3c187031a 0x5a427949a18102) (w 0xdfe1bf8b7c9553 0xc72555c37b0351 0x1b541c74ac986f6 0x2ca62a38c2895db))) (q (q (w 0x282a596c0590275 0xb3c62f4a0b80ba 0xe1408d8d049687 0x2df64ac839696af) (w 0x83c1844bd583aa 0x289607f8a2497bf 0x5ba4adc95b0621 0x26d41c744f189e2)) (q (w 0x30ae02e8248982b 0xe02628c06d113d 0x2f606080bd0586 0x1342060c4d31301) (w 0x16cc67e43818a86 0x2076194881c9303 0x259a409c6591025 0x7dc64549678cba)))))))) (q (q (q (q (q (q (q (w 0x31960fd8c9498b7 0x334a1d6c3ad0775 0xc9461743bb83ee 0x1bb62d186ec985f) (w 0x9ba5a8c00916a1 0x16f464f426f875e 0x2f615d80bc875f 0xf215dc1d912f5)) (q (w 0x7e45a8403d8012 0x2d4607e8c9892f7 0x322e0e780650279 0x330264ac53519d1) (w 0x2bdc623875f08d6 0x2e0e02a8b8288d7 0x2ade1bd8ab719a9 0x326624e84910015))) (q (q (w 0x11ce2a785f108e5 0x692399c7330bc9 0x2ab40aa4c9f82c6 0x122c52682c0994b) (w 0x1e40a94cc183aa 0x1e5407787b8999f 0xb5416786ba81df 0x2b3c5d689b099a7)) (q (w 0x100c22083c49363 0x20fc2d088f88807 0x335e19487fc975b 0x2d161058b451055) (w 0x8bc66dc98f0635 0x22d42c988ae99d3 0x287650e855c99d7 0xf7c095807108b9)))) (q (q (q (w 0x17ac311412b846a 0x2c46588813c99fb 0x275a683c0690b4a 0x226c06b4d09866e) (w 0xe445a183949a17 0x2b264d18ac89687 0x14fc686c0bb0351 0xd9e13383669a1f)) (q (w 0x106a159c2b304f5 0x8bc6384d11893a 0x344e1ae89e698e3 0xc8a49ec3b31279) (w 0x9fc1cb4d15931e 0x163a68bc33d0622 0x8d41904d1988ca 0x30e42428b969a37))) (q (q (w 0x43e0878b2c972f 0x92a596c1bb0fad 0x73c5f74cb99972 0x34764ce801497df) (w 0x32e636e86af1971 0x225e61c8b89112d 0x80c335868b01f5 0x121416c8b7c81f7)) (q (w 0xb6416e87708cd7 0xca408a875e8d17 0x347e05a80d496fb 0x348622084650021) (w 0x22da691c36f0639 0x4f2692c78700ca 0x14cc5e24a239446 0x34a60fe89189a4f))))) (q (q (q (q (w 0x33aa552c20b1549 0x12442b64c3d987a 0x235616288d499d7 0x263a695c04b0351) (w 0x11dc35b4d2d93e2 0xd6c16383949a5f 0xbae175827a86b7 0x2cc2698c0870825)) (q (w 0x1b3a699c2d90b42 0xab41b3426784ce 0x1b3e02f8cb0855b 0x30a2520c05f1481) (w 0x22ea658c4a1092a 0x2e243194d358c4e 0xc2401182129a6f 0x39c3394d398616))) (q (q (w 0x20c3904d3b81e2 0x317c598407780ee 0x34f62cf88ba98bf 0x34fe3d385930f55) (w 0x35063e385930f95 0x22ea69ecd3d1219 0xc6a6a1c8f70b32 0x2a4b4c96906d2)) (q (w 0x1bea249c493093e 0xda419946fb83ea 0x351631388ea86d3 0x1322613c123184d) (w 0x30ca6a3c53909a6 0x1bdc4584c3386e6 0x2eb647c8bad0b3e 0x14044614d499866)))) (q (q (q (w 0x2a1c470890116b2 0x352431987411246 0x2d6647688d3120a 0x16f44808b8710b5) (w 0x16944584d4990ea 0x179c4458ad5107e 0x1d0c6a448b1975a 0x7d42b947438c66)) (q (w 0x22c45ac8742975b 0x1d0e469890511da 0x22c607a850113c9 0x23f4314874311f9) (w 0x3d41a089a68e87 0x2e1c43a48ed970e 0x189c47e49a790b6 0x17a62f4858896b3))) (q (q (w 0x1d0a5f2c65f17c9 0x3d409b474396b2 0x3526292855a96b3 0x3ea6a5c5c5170d) (w 0x19b437987c909fa 0x2f442b740fb8406 0x168c59f44fd8a7e 0x2f4609183228a7f)) (q (w 0x15726a6c43b0b95 0x189c46e4d4f83aa 0x2fa65f483e89aa3 0x22f26a9c62b10dd) (w 0x42c3394d558c56 0x34a6abc41d020e 0x18a44684d59818e 0x357631388cc9ab7)))))) (q (q (q (q (q (w 0x1daa6afc5a111ad 0x1dd23b5c1cf0372 0x1dae3b587d9036e 0x20326b0c53311dd) (w 0x35964118d638c56 0x23cc6b3c62d1221 0x35ae1eb84c89ad3 0x2192675c53719d5)) (q (w 0x189c4154d6d8c4e 0x35c631387b09adf 0x35ae29b84d31ad5 0x2e2a6b9c6271091) (w 0x9625c5c4d30a6e 0x2db45dc83b115a2 0x134c00880150016 0x35d631388609773))) (q (q (w 0x2f626bbc3b30991 0x7425b4bd98a6e 0x1c8c34c80f3027a 0x16226bcc7191292) (w 0xec26bdc5f107c2 0x21ca6bec1310252 0x11bc0624d7f8c52 0x93418e40c5833e)) (q (w 0x67e1bd812f0646 0x9363b9808710a1 0x1462e0805111c5 0x2f7a6c0c3270775) (w 0xef44d84bdf868e 0x1aec39685cc9b07 0x3616119831e8b9b 0x1c2a6c3c341071d)))) (q (q (q (w 0x28641d2470b879e 0x362e0e78a669b13 0x24f26c6c3410615 0x8bc12f881d00fe) (w 0x163249ecb7d0652 0x2df640683db0416 0x363e2a485431701 0x2c6a6c8c62b10a9)) (q (w 0x14342184b1b80d2 0x46617d81189b27 0x15d26cac20b0b1d 0xd4c5e84d9789aa) (w 0x143c6c94d998416 0x5c5cc87f69b27 0x3c00480131b26 0x12942018cee9b37))) (q (q (w 0x13540fd8d9b0ade 0xf84104826b0a72 0x1d042c682711522 0x1d1c39c8c010e9a) (w 0x176440f88091872 0x24009820b0b16 0x2e3c1fc4271801e 0x204410484850c1a)) (q (w 0x1d1c13886eb0e72 0x16341e386330e92 0x17643138b45103e 0x207c2cf820b0b16) (w 0x2437e8627168a 0x20544138013001e 0x3c004870f1ac6 0x16ac3f942718026))))) (q (q (q (q (w 0x1ffc35b89d71523 0x70440047ff9032 0x4c004870c9033 0x36646b14cef801e) (w 0x82c0b387149b33 0x24bc3e98013001e 0x1f4e6b184bf0012 0x1f4a295c9390a55)) (q (w 0x361c3fb47d38c4e 0x207c2d586f905b2 0x7c46c985710cb2 0x3174408853909aa) (w 0x1d2c3a486dd0e3e 0x2400988270c66 0x36541f08591001e 0x209c1a288009273))) (q (q (w 0x4c49c80170366 0x5e2c8800f0012 0xe542af87f10ffd 0x70428d85251616) (w 0x13545ca47ff8a02 0x1c7c3ff88111273 0x1d043a486dd1246 0x145441386330e96)) (q (w 0x1f4c3138715002e 0x1c3c6b18cef1b32 0x4c0078009102a 0x2a4200bc2710b22) (w 0x207c4088485180a 0x189c38a85e7162e 0x4c31987470e72 0x17642c8800f0012)))) (q (q (q (w 0x4c00486fd0e1e 0x9c400b800f0b02 0x2df200bcd63102a 0x2054138c5a90c56) (w 0x16a45be4017802e 0x1f4e2878bf68b03 0x5a056c0eb0159 0x5e3c988230c52)) (q (w 0x13423ffc62d1055 0x16d408c482b87d2 0xfa208cc7f30656 0x23ec3ff4a9188c2) (w 0x227a3ffc0170f26 0x14942aa48fb8c52 0x197429c8d9697ef 0x33ce6798b3e99df))) (q (q (w 0x1c326cac6670ca9 0x5c44b88270a02 0x4c004889f0712 0x6ec58d4d97801e) (w 0x1f6c44f86f91362 0x4140978731064a 0x17f41918bd1118a 0x82c00780090026)) (q (w 0x35946cb87fb07da 0x9ac3c18d6e918b 0x1e0e4118d97118a 0x227a462c5c70c6d) (w 0x176c3c84b1b8c56 0x18a42c088148f23 0x227c3c188050c56 0x160600780130012))))))) (q (q (q (q (q (q (w 0x1d02397c6290e5d 0x20523c1c501142a 0x2f043ab4b7d96fa 0x2458d4bc18c76) (w 0x59a5e8c00f0026 0x30d43f94d65825e 0x167c2d08815100a 0x2444f820b0b26)) (q (w 0x3462402c00f0026 0x227a40ac20b08c2 0x3c009800904e2 0x15c440a8d9284e3) (w 0x197429c84d519de 0x4143f3481583ee 0x1cc407a80690272 0x1a645cc87b7102a))) (q (q (w 0x1be461c874b0e82 0x209c13886fd154a 0x1cfc44f820b04d6 0x4c0048bd10e4e) (w 0x16044088389001e 0x24007889f0e5e 0xd04413420b8026 0x18cc3a5867b0616)) (q (w 0x82c387801701ea 0x201439f889f1012 0x4c0048bd10e4e 0xdcc32a420b801e) (w 0x4bc1b8832284e3 0x227c1058d6e8b03 0x82e0098009001e 0x2ada387c4ab01b9)))) (q (q (q (w 0x189c44f47b7825e 0x135408e899a8fcf 0x30ec26a8b9c900b 0xecc09788689013) (w 0x189c38a48158416 0x6e43ed88151337 0x132444f84d50e62 0x202240ac20b0766)) (q (w 0x205429d87db0372 0x108421383b3085a 0x1f9c38a48098416 0x82c1d984d10a9a) (w 0x70461d87db125e 0x10b44048b4703a6 0x12fc1058421084e 0x20562a684d09013))) (q (q (w 0x1cfa497c4fb0c75 0x4146308aa581ea 0x351c37e859f10d2 0x13543988809113e) (w 0xecc29c870d1aee 0x333437c4bd18416 0x30e431985a10b26 0x135c5cb86fc999b)) (q (w 0x48c26884cd0a2a 0x1cfa677c20b0766 0x2d1c388870d185a 0x10b4210842717a2) (w 0x202467787310416 0x10842138bd1168e 0x109c3aa820b085a 0x20261058421085a))))) (q (q (q (q (w 0x266a5e8c0f518c1 0x2312404c89f1012 0xecc5ce48c58a12 0x3a4079800299df) (w 0x2a96552870c81d3 0x155268cc0691935 0x135c6984d6f8a02 0x12142458a550e9a)) (q (w 0xecc1d8842d08ea 0x1d361058421084e 0x1c7c2aa85010e21 0x2d1c3a685150e92) (w 0x109c3f387150a72 0x3334105842d0842 0x1c3444f820b0766 0x82c1d98ccc8e9b))) (q (q (w 0x1c42666c89f14ab 0x33343a4871f16d2 0x1d3439881bb0e1a 0x14e42a68b470fb6) (w 0x108421684270a2a 0x1d363f387150416 0x4143868b590e7d 0x82c1d9874d09a2)) (q (w 0x1f6a386c74b0d32 0x1c340dd87db825e 0x82c1d9874d09a2 0x1c340918c3a8e1b) (w 0x1344210842d084e 0x1c3610583b30e9a 0x1a46418c5b0df1 0x2a946308139035e)))) (q (q (q (w 0x167c3ed8731020a 0x2d1c26a8d470dfa 0x13243a586990e1a 0x10844048ae5113e) (w 0x1d34268842d084e 0x1f9c38a820b0766 0x2d32386c89f14aa 0x2c6c5a6474d8c56)) (q (w 0x10b421384210e1a 0x7f449f44278416 0x1c3632c8bc4885b 0x21841a080f51309) (w 0x6e408688c9121e 0x3d446447db90f6 0x1f6e3ed88d88fcf 0x1052404c5a31211))) (q (q (w 0x12bc650493f8942 0x47c3934a558cbe 0x1b43934aa5822a 0x1c468f4b1b80f2) (w 0x25607a80949877 0x18f631e89bd12f1 0xe5a533c1d514cd 0x2ba2641c2d7037a)) (q (w 0x244a650c499094a 0x14142af4ccd8a02 0x17a26bbc47f1a63 0xd043a945e987c2) (w 0x36c23380d29b2f 0x366e1738a189b33 0x299a6cec5450995 0x361a526c487149a)))))) (q (q (q (q (q (w 0x18ac46e4d9f85b2 0x368e277816e9b43 0x2d426d2c5a5196d 0x29840c64b5183b2) (w 0x3ec31d4a61830a 0xe5a07dc4790902 0x319a240c3450392 0x14c42654c67864e)) (q (w 0x1d2c33d8d8c9b4f 0x9661ed82589b53 0x9fe140827f0621 0x2f8a140c917043d) (w 0x196458a4be3837a 0x36ae4128394962b 0x1fc42af870313b1 0x174c08447038a02))) (q (q (w 0x174e08b84cc8213 0x276656883d70015 0x108e211850f178d 0x31a568c0ff02a5) (w 0x29f432842c38586 0x2f1e2f08c1c94fb 0x20424a8c1b14bd 0x306e09787d694bf)) (q (w 0x1cfa60ec4851809 0x1cfa6d6c1310252 0x24942aa4daf96ea 0xe9a6d8c501124b) (w 0x15345a04db39432 0x7bc44781029b6b 0x18e16d80628207 0x7744fe82e91431)))) (q (q (q (w 0xb4c309488f93ee 0x366c3a249f78b46 0x127c5c949fd9462 0x169c5394a318b66) (w 0x366e05786f29727 0x21846dbc62910b1 0x2acc5c98d8e9b73 0x21946dc85e70fee)) (q (w 0x179c1388ce110aa 0x2e12138c8651b72 0x11c41614b8597d2 0x18402d866c8587) (w 0x21442cf885e88e3 0x338626a8d909727 0x69269bcd370abd 0x2e526c7c12f03ba))) (q (q (w 0x1441f34db989ae 0x3045c040518b82 0x31d41244dbb8922 0x69e0d386569b7b) (w 0x29c26dfc89b01a5 0x9342094dc193f6 0x135c69b84750916 0x12e425a89fb076a)) (q (w 0xd140b881cd14de 0xfb431588550a16 0x18ac42a8db707b6 0x215c58b8d6c94df) (w 0x21546db83db14de 0xd142858dc10c56 0x33845ca4a6f82e2 0x21940b88dc10a72))))) (q (q (q (q (w 0x21541a2850b0c4e 0x7344ea4b958c56 0x21445ca8857090a 0x29be1a2850b14de) (w 0x1b820cfc19f0fad 0x306c2674b95804a 0x133e4ec84ce9837 0xf6c2d482bd0b19)) (q (w 0x2e9a15ec5f70bf6 0x169c2f445f785fe 0x2e9e0368d1e8bd3 0x15523dbc1db0f6d) (w 0x313a6b6c52308ee 0x4a418f4c4f8b56 0xbfc32f840c9b83 0x370e28d896e881b))) (q (q (w 0x2f820b5c16b1389 0x286450749c58a4e 0x2c72507c2e71136 0x7d42b74b1d8cb6) (w 0x371623b8b3897c3 0x7c400380ff0845 0xcc22583c48847 0xcbc14882b28067)) (q (w 0x1d0449189f48567 0x112e2508c3a865f 0x76c44d836b048d 0xdae2d28632848f) (w 0xff430283c71b79 0x16ee03485a30b76 0x301412485d918e9 0x2b2c6a8460585b2)))) (q (q (q (w 0x41c08586c493eb 0xe5c09d82d10d8b 0x20043a586dd0d32 0x30ee2d281b906d6) (w 0x31d6083810b0cd9 0x19c61ac83550ce1 0x1f026a8c3df0739 0x23626dec86d068a)) (q (w 0x37264888dc78c5e 0x1c826e5c6271225 0x2f2c1b54721884e 0xe725e5c0690b4a) (w 0x82c40f439d87ca 0x3736313890c903f 0x1faa6e7c62710fd 0x24223edc7ad0fb6))) (q (q (w 0x18ac4224dd18c56 0x37566a9887a9ba7 0x20e26ebc62b0f45 0x6e43d94dd98c56) (w 0x47c09884de8f67 0x376e11a858d0b52 0x377619383730741 0x377e3bf81bd0fc5)) (q (w 0x8c07a80eb01f5 0x1ce41858309180a 0x1b5436c89831246 0x303c6c340238682) (w 0xe443d82d90046 0x23f42c785d90b22 0x16a445b8c47108a 0x218448789090b1a)))))))))) (q (q (q (q (q (q (w 0xdcc19140fb846a 0x378407d88c89bc3 0x21a427040fb846a 0x8c6c34de389be) (w 0x22ac46d886f05b2 0x134442a88d71072 0xe419083530c9a 0x1d0c11a8de10bb2)) (q (w 0x143c22e8bf48047 0x2e6460087c30efa 0x250c46b88db10de 0x18ac2a88b1719c2) (w 0x18cc3a387390e82 0x379e1a08bc09bcb 0x1dfc22e8bf50f89 0x30046f384f50a02))) (q (q (w 0x1d045cc87470e72 0x3ac1d64b998c66 0x140461b84b9004a 0x964a4862b1286) (w 0x23941d6c5010ea5 0xe41a080251732 0x9631987410866 0x211c45c8c1d11d1)) (q (w 0x307442b4b999216 0x9442f8851105a 0x18cc3a387391732 0x2e6628a84d0804b) (w 0x21c428084850aaa 0x9443c886b10fa 0x1d2438f8de509b6 0x5340a7814b0c66)))) (q (q (q (w 0x17642c8862b0046 0x16a46f08de30b1e 0x1c8411a8c470b1a 0x22fc58b8d548047) (w 0x30e43a38739167e 0x22a4463886d05b2 0x3ec6f18023106e 0x311c0088ddb1bc2)) (q (w 0x17642c685a90b22 0x8e39082350b1e 0x961f283df09bd 0x215446d8a6d0f85) (w 0x9401140fb917a 0x202445b40258e42 0x1f32404c9b1108a 0x367c4374b1794da))) (q (q (w 0x18ac46b883911b6 0x33845fac74b0dba 0x2ac4944c1d8c66 0x243c53687cd19c6) (w 0x263c60e88c910c2 0x52c191816706a6 0x8d45478327029a 0x136c027881f0022)) (q (w 0xf7c012880907ca 0x21820a6c7210046 0x2fd43194c1d99c2 0x335c10c881c97eb) (w 0x940a6881d8b56 0x1c8440f8023009e 0x3940f882808047 0x29b41a0895b0f9a))))) (q (q (q (q (w 0x2424487887b05b2 0x2fd410688c9108a 0x364443040259012 0xe142a0816c829b) (w 0xa060fe8ddc82db 0x8d40a68c0f0049 0x1c841ef804f07ca 0x12c0b6828102de)) (q (w 0x1c84027881d128e 0x7046794025903e 0x21ec47387eb05b2 0x2fd442288b71212) (w 0x1c84027832306a6 0x17640b38809029a 0xf941ef82350b16 0x9440f804f103a))) (q (q (w 0x9e4390826d051e 0x963908235009e 0x14040e0852112ad 0x239c3f5834105b2) (w 0x2424487887b11b2 0x2fd42b688c9108a 0x59c1a9864d0c92 0x15ec20184490646)) (q (w 0x442ea814d004a 0x207440483e50046 0x13c13c83df103e 0x345439082350b16) (w 0x1c840278235103e 0x13c40f8d148047 0xc8a012c721046a 0x5b63908235009e)))) (q (q (q (w 0x12941ff80670f0d 0xa06287845308ea 0x1c7c1408bb111cd 0x1b5c36d80ab139a) (w 0xb645368d870f9a 0x243c43d88d90fd6 0x232442288b71212 0xf1c404814d17ea)) (q (w 0xf7c40f881d07ca 0x1c8411a804f04f2 0xd4c1c285790baa 0x44011802502da) (w 0xcb454740238e42 0x3ea012c0230e42 0x378401240fb8c56 0x96390804f046a))) (q (q (w 0x15ec148818b01f5 0x175410c825d0fb6 0x59c4c7837d02de 0x16ac4bb81010646) (w 0x11c0278023004a 0x4411a881f07ca 0x13ec37740238e42 0x3ee6e98838804b)) (q (w 0x25ba0b6c49f0835 0xe4432082a70872 0x62e5848b0b072e 0x21e2140c0ed18dd) (w 0x2daa201c8710e1a 0x2eb220dc20b0c86 0x7d4403449f895e 0x106e314841a8c83)))))) (q (q (w 0x15642ae84f91435 0xfa42664649886e 0x2162377c9710ebe 0x30141e3857f0c0a) (w 0xb6453b806907fe 0x16ec2bf88588c0b 0x88c074457f8bb2 0x13ec58584b90d6a)) (w 0x1a9435186b110c6 0x216c1448b5b0d3e 0x189c2f240e9909a 0x85610a869f0dbe))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,12886237208),(13,10920940892388331790341),(17,631421964108098477984668860548),(18,15385147559110341468186),(23,66800826099900788803485832),(25,13423386765),(26,7969880750134456926341),(30,77077544319542001067540613),(40,9408924972110023606472),(49,89464680084040121072164881),(59,8855342471824217809008),(73,761166618121920597),(74,26297272793355832021737497),(75,589413590835612635616317265528719797256196),(83,59243748473242993550229637),(86,14647097636781151133702),(87,983009019136208714960300400665),(94,8523359642336978264207),(96,1040455223679312073),(98,1004407731942195343),(101,77077322904561673680732317),(110,68010194889103605864071327),(111,1878015339741216787),(112,7969822190145161552008),(113,986374640124461203),(116,34714455161669931120472096268063889388638665121796),(119,6198808653876867432469),(125,14362673192),(129,633902376256387104909458383001),(132,77380144830927622167199917),(135,10330568516987066195975),(137,716156463525953656),(140,1085473624008368168),(149,1040442025512673415),(154,9372026980360963563670),(166,1753140),(179,140198873915542),(181,968376734893375635),(182,72846340893921841952358536),(189,13577312602189103489072),(192,7969961819876021706900),(195,4462640200925449885942090529144952),(197,4237577169921814795490488230662781812961935392),(207,64986293726400466834063390),(209,1148550411634614431),(211,631421964071222995437049077914),(257,548888),(258,16108069005),(259,1013428127148531847),(261,1335409),(265,1315075283132653572),(266,2454446415561059802179660000043012),(271,94569275629700),(276,732949363142068955020605325318),(283,1035923583082487942),(291,477898356109135971996419629198),(294,689126064366452752),(295,186922681524277),(296,111225344864159682556985361),(298,77077212197062438848536726),(300,72846304040972139433107652),(306,1432213955031851038),(307,1436706559140151340),(311,262470492369558262365773406226),(312,1153054008711036980),(314,8302007711854551572616),(316,1148524018992881814),(317,102266259734690),(319,1387137825576951828),(320,10330415388002196004872),(326,118210453504159),(329,70124486732196270763475077),(336,8744747577974843482260),(338,32040297616812779986280454),(342,38085258972461381533925406),(344,1040449724912705683),(345,105016045478050),(347,1144046262788145329),(349,4503239674595318867594980774559892),(350,9372026984761090752713),(352,11806425167262682431505),(353,131402243891334),(358,1441187618040832017),(368,277330607695589446404865884176),(373,8892168410377017901201),(384,9482707441507303612608),(391,77380661380295732351074477),(407,1697925786579247149),(412,11806479192865621934111),(421,93098061301628608352256004),(423,140200685805718),(424,12685009052),(429,11806488200064071442464),(433,106115690905630),(434,12986944727088862855199),(435,38085074311363110877102110),(436,106115490078874),(437,206716306792489),(438,1531270607449260037),(439,106115691282594),(442,869299742987010207),(445,105014904504479),(447,1148522919883980959),(448,1148538315932745878),(451,5172564150530015688661328234463367),(457,34154847921514998585786385),(462,127558852731015),(463,9408924968811891458255),(469,8117288054694178029629),(470,1878069770600489020),(471,309519165997544756919495245870),(472,887298196832829572),(473,896305396087570564),(477,8892344059559383679133),(482,112163609419908),(490,12027736550504854511622),(497,8302007728900203028615),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(504,47152534620449074712059935),(513,77077544396099341609861184),(515,1062960026334036105),(518,8892402629996791210129),(525,17114095737),(526,15053020595190753755202),(528,923326993851793540),(529,8301958157964865118341),(530,106115221520534),(531,80273342496881),(533,4464580475937247068192),(534,77077323035185857238147225),(535,11363487112520941248532),(536,119860593524899),(539,1585320401457225760),(543,9887945740058838016004),(549,61964864567030737729060999),(552,8302025743298712903840),(558,59847953106111429574983815),(559,124825649582289029129879566),(564,118761685901462),(565,1040449175090036905),(568,14647043593583743614985),(569,77077544328550300773507217),(574,3568263527607189246879915393821370851401130001),(576,11806479192864883712017),(583,2271892347914856037619194541916176),(585,1085487370991116421),(591,77380144799411771899355281),(615,549711271869839665271319838870),(627,774710406245769366),(629,1932095923363209242),(632,1004404982089474194),(638,557139516568425717738950090902),(639,12986944723789992796192),(661,2150173131189928875084353894891550),(662,3023157),(663,2555846082063747991168796903096350),(671,111225344864155832655675433),(683,9371648620261259255829),(703,446499649128302435918120990037591177093145),(704,118210453356703),(705,1076488419549888696),(736,140203907670214),(737,77380144799410671112659097),(741,1639371844329504812),(742,37480722275684918933962796),(745,972895730300821651),(747,131957301805228),(756,132506655056079),(759,963883583378350223),(763,77380144655278989489971345),(764,1080995317645164718),(765,1144046262788145326),(770,500950148459321648333672537490210370691097),(781,549707644132933932576710770832),(782,112163609419913),(798,309519165960660268824102510624),(799,563009332753899549),(800,77077913344508114605678737),(804,479138343962291102634094280808997119688736),(805,1085491218744549509),(820,64987179224159200287596694),(821,279803768797938281253037219872),(822,1787965337157812228),(823,563000535318700052),(824,14352044306644888551455),(825,1842008532686258180),(826,229254349103172),(827,229252201357332),(828,231453372358724),(829,3547445),(833,81304430810679363213336642),(834,3481873),(835,3547409),(836,1769972931565568044),(837,756683909819277361),(841,2629913),(843,3514649),(844,3547417),(845,3547421),(846,3318049),(848,3219749),(849,3252517),(851,3252519),(853,3449129),(854,3481897),(855,3547433),(856,14352044320389790793794),(857,229256563695693),(858,1783483730447679532),(859,14942340130748496445506),(860,1819512527466643500),(861,1842030525603495980),(862,1860038329325281306),(864,5866771765802279403640),(865,154485410668564),(866,2150098845719631791801134525636612),(869,50779496524210752050233369),(871,123615875086324775648419849),(872,7969862722541807911060),(873,38387453479834795660148768),(878,3547457),(880,32039854985043498058162180),(883,13614165544744260255752),(884,3481929),(885,3514697),(886,12101573059248096878609),(887,65289927286993157291843734),(888,3219821),(889,14610298737421724516418),(890,2990417),(891,127008023060649),(892,756685010740740136),(893,68010268698602296885616785),(894,900800198816596040),(896,12580972226334580670496),(897,14020088499304699371552),(899,3514709),(901,279805582297442755326731616278),(902,1148550411634614494),(903,68010194889099754821902481),(904,80273342496892),(905,1148544913472086175),(906,1143994578694602878),(911,3514721),(912,131951194325124),(914,33853944816841031409844268),(915,963850593599782998),(917,633898146196781235403343790232),(919,1035908187637710969),(920,684627416702812184),(921,311994441502579288907440308268),(922,314470926191642825358326612016),(924,3481969),(925,8264848494286016135264),(927,80273342496820),(929,876630),(930,77378373745326614956474513),(934,981902380337037433),(935,99136086609449551411879953),(937,229256563753020),(938,119860593524856),(943,127005942423702),(944,8892344072204908036229),(949,864777999537676313),(950,1013428127148482695),(951,887298197302730884),(955,3136239255646682480669),(956,900799097895395409),(961,1697925785505669140),(968,38387564200849226951163935),(973,9408852893621774688409),(974,84122774044792),(980,14610330271413866733609),(985,5829873724570430832665),(986,4612194975767178092576),(987,67103315863271821324558481),(991,9445818464106941522125),(996,119688268305299409180672066),(1001,68010268680581851062206621),(1011,65974254641173),(1016,1711436583582441549),(1018,905298849701363728),(1020,3579091739247865626644),(1022,1148519071593283734),(1023,10939588632),(1024,4464580475937247166496),(1025,1035937876733272169),(1026,1013428126947205273),(1028,131954818482281),(1029,15436021847),(1031,1884247),(1033,9408924968811555397777),(1034,1148536115768320150),(1035,1387177408666705956),(1036,36573843402994766265679903),(1037,4464580475937247166512),(1039,1966243),(1040,1080973868241920017),(1042,14610298723676822274079),(1044,9445746396616225054880),(1045,69521425950597087591841926),(1049,10330613552982870097937),(1056,77077323026172059369865375),(1063,12986944727638752878617),(1070,77380624270589716464893976),(1076,1148541614467629206),(1083,77077212287150924137488534),(1089,257506036793989630105254789128),(1091,77380144799411770624311449),(1093,140203907670185),(1095,77380144655275689210273949),(1097,2398346974700163596320),(1098,11806425149670295044137),(1099,36574175444402937182822425),(1101,869296994543485073),(1103,80273342496888),(1105,123314603042287727034376258),(1107,12986944727639021322271),(1112,4612172460519162552345),(1113,11275640973),(1122,1711436585461522509),(1130,10921269704093625294886),(1137,140203907670182),(1142,4612172453920750608409),(1143,140754602934465),(1149,80273342496871),(1151,747666814893080628),(1153,77077544405119190617800863),(1155,140203907670055),(1162,2892057),(1163,6383316631413488566420),(1164,77077323026176458423279776),(1165,262470492295739760873408970758),(1166,1387155418501259289),(1167,1148536666665377990),(1168,3383639),(1169,3416445),(1170,4612122919274464018492),(1171,131401304367238),(1172,544759509646406076895413289100),(1173,8302016732800856170616),(1174,3383679),(1175,1711436583985127484),(1176,77380144799411770892746909),(1177,140202833797273),(1178,69822402833224756651860118),(1179,140203706269855),(1180,123709958054041),(1181,833250051756654632),(1182,8560329674634894262425),(1183,70125261608051102956265608),(1184,9408852908468805836959),(1185,977365238222078024),(1186,1153061708514517182),(1188,3416405),(1189,6862963503626974257287),(1190,101709120864280),(1191,13577312602188096593959),(1192,7084009138750291968040),(1193,1044962121573015718),(1194,5608269612853527642136),(1195,29319919527907518755242016),(1196,1445708813008764960),(1198,163281033789460),(1199,1040450275608436886),(1200,1040423332942479480),(1201,3449173),(1202,123709487833241),(1203,140202833617055),(1204,8560158546095726968968),(1205,67101249760377172994998414),(1206,12987016787981436035104),(1207,262470492037476332793191841836),(1209,7933005284632488460420),(1210,77077913200372032856121497),(1212,11806425149670160670752),(1213,58337533764408135539343493),(1214,17046634583),(1215,101715093651496),(1216,132504910110884),(1217,3416373),(1218,2213847997219260776468),(1219,1013429776952729733),(1220,382843355278901268),(1221,977365239832690760),(1222,29319845709414272392757277),(1223,140200551743650),(1224,3023129),(1225,1080956277666684980),(1226,3449209),(1227,21542936680),(1228,77380661308244735987212496),(1229,1143994578694602873),(1230,999920078253432979),(1231,60755311558116503454924933),(1232,905307647540011128),(1233,12349366422),(1234,3121461),(1235,1711473419906547819),(1236,563000534983155732),(1237,563003283292266516),(1238,563003283292266521),(1239,855787295844065437),(1240,1080973873006977129),(1241,4612100382582011887636),(1242,176475643224084),(1243,64987179116064012466552977),(1244,53198639728292136364343429),(1245,8892402627796425637969),(1246,3121473),(1247,209460992057380),(1248,65288783422205409042309253),(1249,257511175503540295367743766536),(1250,12987079838376688607257),(1251,563000534983155748),(1252,711652310518341665),(1253,11806488217657465503775),(1254,3449161),(1255,257520848017045989606123896840),(1256,257520848090832965900962103304),(1257,208923115102268),(1258,4612122918174146920480),(1259,14905446628855839596585),(1260,8043748802220925706402),(1261,3579091735397427044381),(1262,169335864074260),(1263,77380144655275689210282141),(1264,29319919527907518889558048),(1265,711647912471830561),(1266,563009333223923732),(1267,2398355985748044546068),(1268,1531274456545533977),(1269,12987016787981905764384),(1270,4612122919274463854624),(1271,37782510954696408232796192),(1272,9445818464106941382829),(1273,4612172442924828983328),(1274,17047404665),(1275,111225344855139287552073769),(1276,12987016787982039638033),(1277,85772108210197),(1278,77378373727300121684844689),(1279,4612100396326712680473),(1280,129757942939685),(1281,208923115102300),(1282,9372026980913873535142),(1283,208919893876828),(1284,277331515939624790701357154348),(1285,99136086609449551411879943),(1286,99136086609449551411879961),(1287,4462608011159476633745091311313036),(1288,1387155418031357977),(1289,58034638010511503456010265),(1290,229254349103124),(1291,194069977014292),(1292,869298643609600157),(1294,279807698175895012607363776544),(1295,279807093712985204193264795680),(1296,1148538865956675741),(1297,18135842811238431282331656),(1298,66497856775238581711151237),(1299,186930197864468),(1300,154487558414356),(1301,67102393472023290916814995),(1302,1531277205324406804),(1303,257506036793998641153001570312),(1304,1153054009516957872),(1305,176480005619772),(1306,4612100385331260817440),(1307,3394583733124747935764),(1308,126455112474664),(1309,77380661380303426583543967),(1310,12581116329975435395089),(1311,3579091735397427052573),(1312,10330415394599735599109),(1313,62870636653085369849487502),(1314,72845455256526777146785932),(1315,169335864131637),(1316,716158662482231443),(1317,1040437078246555688),(1318,240188175608732311526922518545),(1319,62870046267194771252543621),(1320,563000536660877341),(1321,37782510954696408232853535),(1322,8892344074404938391697),(1323,186926976696405),(1324,37782510954696407897071645),(1325,4686035998005518393373),(1326,1711436585461260333),(1327,534852666298923245296348700805),(1328,66498004403236016451911820),(1329,140203706269883),(1330,113260906021007),(1331,11806353092076122742801),(1332,9445746397715198877729),(1333,563009331076177940),(1334,68725181423645),(1335,309521583996820993010527797277),(1336,563000536660934676),(1337,9445818464106941358256),(1338,113260906135695),(1339,89464347903039054343880729),(1340,89464679944432381115809817),(1341,1531292598487195668),(1342,5192928280497533648345992797618320),(1343,1013430327178879174),(1344,118761685827731),(1345,118207634505848),(1346,1153061707440644286),(1347,140202833797313),(1348,9408924967160811716770),(1349,140754602959007),(1350,27808429941757935089778696),(1352,1035942826683719814),(1353,8486475169635755163801),(1354,1085473625552068770),(1355,77380144799408473029337248),(1356,77379554476576516559077533),(1357,65289410679057909577621637),(1358,130857386434599),(1359,7969822190145161576581),(1360,140200686059686),(1361,1035937873579024425),(1362,963854443031330902),(1363,127558852092039),(1364,999920078253678749),(1365,67101729398244386517729422),(1366,707149264137011320),(1367,9408852906269715513494),(1368,132506654916774),(1369,9408924972108614082722),(1370,55616491367525793297137797),(1371,549697367230418014353709252753),(1372,62871559003799854343397511),(1373,70126220906302428157116551),(1374,1148541614534877334),(1375,140202632265839),(1376,77077839584549018143350918),(1377,9445602261634188050582),(1378,72846082459336082153635976),(1379,34156139369260889183625233),(1380,101166613782678),(1381,2080855),(1382,15089914069593136472110),(1383,1080973869852729385),(1384,65287897924442826694787205),(1385,869296994543140880),(1386,130857387614409),(1387,12987079838376621940768),(1388,10330559504839942021139),(1389,3579091739247865233428),(1390,9408843898520101027960),(1391,13577880060690558484528),(1392,67102393472023290447011975),(1393,1004420928095117432),(1394,981897982156210240),(1395,36059670601442674507880189687623368720),(1396,1144034165945630846),(1397,62871559003799854209179781),(1398,1873533183275270192),(1399,12987016787981905797152),(1400,25692072022796618007052313),(1401,968379483134885918),(1402,12987070831176964505632),(1403,15973802153),(1404,1153061707238965410),(1405,7969961827575153287318),(1406,515043811359123902082040602744),(1407,968361341193584760),(1408,1080929887776809033),(1409,118207634505852),(1410,208915598762076),(1411,8892402627796626940069),(1413,1711436584052072507),(1414,8228216236355917185054),(1415,10330559509787811454981),(1416,4464580457792821952520),(1417,1004420922860339230),(1418,77077913376038260135559344),(1419,702630269400293429),(1420,1157494381789184064),(1421,7895895594564756512854),(1422,9408924972110560370878),(1423,70125630574459423940616337),(1424,1148550411634532553),(1425,140200551350302),(1426,99135754491495030974652441),(1427,10330505466592283009044),(1428,77077249176143169047486504),(1429,9408879932265995960510),(1430,711622070928416793),(1431,66525352976425),(1432,4464580475937112850464),(1433,118210252030111),(1434,972895723387936791),(1435,9371815281487770419216),(1436,12986944721041146249247),(1437,12751912999),(1438,1148548761762758818),(1439,111225344864159682557190192),(1440,1148550411030372511),(1441,1000352269977598010409617891360),(1442,1085495069048594558),(1443,1008926177124515936),(1444,130857454854319),(1445,132506722295983),(1446,981902380337037398),(1447,1040453574143320214),(1448,8191345248066774179987),(1449,118761685852295),(1450,10921224649951181832200),(1451,77077876473537961296912537),(1452,10330559516384881221654),(1454,77380144655278989489987729),(1455,999917878961684551),(1456,1085487370991116408),(1457,1004420922860011550),(1458,8228216240753963761694),(1459,140202162454687),(1460,12987070831177568526368),(1461,89618654298214),(1462,1080983771162443888),(1463,2292179711696774801765023678332960),(1464,8560262140434175893637),(1465,8523395679932774949014),(1466,8560262142083443769477),(1467,9445881515601102094542),(1468,999917878962102407),(1469,72845455265533977341075596),(1470,1044945625408127062),(1471,53198639737299335484866695),(1472,119860593524788),(1473,8560262142083442728969),(1474,631418941461512557183219908808),(1475,1711436585125814325),(1476,3088737),(1477,9445746393866841956512),(1478,4665489063924219245439207366377620),(1479,127554355568709),(1480,1085495067304034468),(1481,1080973869852729396),(1482,32039854985043498058162197),(1483,4464621025928227135520),(1484,118210788769887),(1485,37782510954692559136620573),(1486,118761685827737),(1487,111225344855152483302244369),(1488,1040432680335081608),(1489,50780529785106249844572200),(1490,279807698175895011507852148768),(1491,62870046294220767264604295),(1492,7969822190145161560199),(1493,8560194582591138570249),(1495,6198813158030546354216),(1497,55616491367525793297211525),(1498,119860593524860),(1499,77380144848956865694474416),(1500,4564081967666118052877509807964262),(1501,77380144799411771564171424),(1502,10330568523584068886553),(1503,77380144799411771899830473),(1504,563016480854868028),(1505,1148545463832142025),(1506,1153061708514517214),(1507,172884213875458018691234231915361341915180),(1508,122060287959187),(1509,4464440867097980248089),(1510,9445881514501254799550),(1511,9445881516150522241214),(1512,36573843348944971653914646),(1513,1387155418836803613),(1514,29319919473864323226796049),(1515,12544200348022356475909),(1516,77379554463065167384281233),(1517,77380144848956864352092305),(1518,1157565304919687264),(1519,1387177408263987241),(1520,68010268698602297355378833),(1521,11806208975237504294929),(1522,72846082666534654589804701),(1523,207261498900500),(1524,69521425955105635424600263),(1525,11363757346092111798297),(1526,17047535737),(1527,10330505479785952755729),(1528,169334790389813),(1529,1387144422915022868),(1531,12986944727638283509791),(1532,77379554481079565961142425),(1533,132504305901737),(1534,140200081875097),(1535,1153061706366836926),(1536,111225344864159680946511889),(1537,2695489),(1538,111225344864159681416273961),(1539,62871706577752443885592712),(1540,72845344589573134576918664),(1541,77380661380308926490812592),(1542,13577744987886713684072),(1543,11141300287),(1544,12987016787981905371153),(1545,127004935659670),(1546,2398355985748044677140),(1547,1148541614534877337),(1548,972895727280791687),(1549,8191327264457340911646),(1550,123709622001716),(1551,65289410679057909309161607),(1552,8301940157860208124039),(1553,27918278760),(1554,1387190607235522613),(1555,127008023060633),(1556,981897982156013608),(1557,89464347903039054343880711),(1558,4612122914324849532953),(1559,9445602253386978427037),(1560,711652309712748565),(1561,140203907670209),(1562,1040449724912836774),(1563,1878069770600489028),(1564,206716307120201),(1565,164714279341457695250605259276158622564356),(1566,1080990367828877417),(1567,1062977068563013765),(1568,69823398966405338145874054),(1569,8560068465856640852101),(1570,1013431976379072665),(1571,15503769769),(1572,1878069770264682541),(1573,131957436235919),(1574,12886450351),(1575,127008022798471),(1576,5645361291824506896504),(1577,38386973855492673059938324),(1578,129757942677573),(1579,59243416400319521383055493),(1580,14020088505352482988085),(1581,1148541612990996637),(1582,106390084249006641368277023),(1583,8194393093405153348619335882883104),(1584,4464580457792821968916),(1585,3579091735395950632980),(1586,8302034753246343667857),(1587,65289927228424369822941319),(1588,1008889885857849365),(1589,1531292599292960788),(1590,12986944727637813633041),(1592,8560329699376321863814),(1593,1080947480969519125),(1594,14647012049144898576388),(1595,237502900961340),(1596,4612122914324513988628),(1597,549711270910478348705445650567),(1598,111225344855152480013901863),(1599,1153061707239112815),(1600,963883583378350217),(1601,11806208974137992667153),(1602,140203303690415),(1603,11806353092076257017881),(1604,118209849376921),(1605,10330505479785952739345),(1606,118210252177561),(1607,140202162528409),(1608,8276094665860639745236720700375072),(1609,1013398437112578076),(1610,1013432525396369528),(1611,10330316306611035054088),(1612,1013429776953188485),(1613,10330559516384411435016),(1614,1531292599292960836),(1615,67103463518288104782012566),(1616,9371959419221404950654),(1617,4381493223491685054086858595696774),(1618,534845713462651804549718786168),(1619,111229993457177054635630609),(1620,18777495598732707710884520403124232236),(1621,15089819494548301324294),(1622,1711436585126027349),(1623,89464347812963213304201221),(1624,8043721778971679006760),(1625,122060220711071),(1626,1711436585125765173),(1627,89464347903039054343864345),(1628,8782540869556344792471200375939080),(1629,1878047777884643353),(1630,517249969098023311461261407400700556984364),(1631,1035941177416278159),(1632,4169401060404111065105),(1633,2150098845719447346883892655210500),(1634,1000352269719158943043914375200),(1635,9371648620262064889941),(1636,111225344837137533896097839),(1637,99135754514013029111234565),(1638,1143983581094977621),(1639,65287897906426778783719557),(1640,77380144799411771899764896),(1641,15089945617330784911409),(1642,549697972062271710891632468118),(1644,87421308928120),(1645,1148519071593316514),(1646,72544109348923648565641349),(1647,140200484135007),(1649,1013431426018943096),(1650,1013429776952729720),(1651,9408852910118408527992),(1652,9408879910272407773346),(1653,77379554481080116186833097),(1654,62870636594528677679530000),(1655,65289927088808932613865604),(1656,58337681405931764137042065),(1658,37782510914131023553019924),(1659,1013431426018943123),(1660,4381498181901044901968908083314740),(1661,13577312604388730724400),(1662,77380144830941916288123055),(1663,1148541615004549240),(1664,9408920467961177161871),(1665,574473699433001609407595872390),(1666,631421964071222995437049077910),(1667,4464440851152645595156),(1668,122105418783588687511167017),(1669,515041393876433066745964642444),(1670,67103020796430335752716433),(1671,68009715161141307633746065),(1672,70125999545371894375547016),(1673,38385793119739175386734612),(1675,96725429056282854917668884),(1676,84627943648308485461057558),(1677,1040435979876483207),(1678,8191345273908451582099),(1679,62870046294216368882516103),(1680,1076480171736342663),(1681,869295894696312982),(1682,900799098364567561),(1683,9445881516150925041883),(1684,77077323026176458423279769),(1685,67102725648525156399890567),(1686,633902378027517761154866208930),(1687,1002763471934451529142858489922),(1688,12987070831176628936736),(1689,4464621008333759127584),(1690,139651399491656),(1691,4464580493531446640672),(1692,11364509433485181943848),(1693,15089733919008555704326),(1694,9372026963314640625769),(1695,8855473066865884733464),(1696,8855473069064907989020),(1697,9371981927318366920809),(1698,139653010104416),(1699,1148541614467653830),(1700,106389051208812818512216095),(1701,1711498158917820469),(1702,1639371844329447468),(1703,12986944728737795022865),(1704,127558852616327),(1705,117660630065216),(1706,14362288212),(1707,2150158270771006118226982751887364),(1708,4178612185840249384178319526789254),(1709,126458199482454),(1710,17046642772),(1711,8855400992228342677545),(1712,1153061707440677057),(1713,14362632313),(1714,140202162307231),(1715,17046634599),(1716,17047535736),(1717,123709488226505),(1718,12987079838376689000521),(1719,12987070831177568526416),(1720,139648178266136),(1721,139649252007976),(1722,1040436),(1723,12987070831176427577376),(1724,13023815693936053395461),(1725,1148545463832207567),(1726,968382232652865668),(1727,126456723087424),(1728,8892344059557907243161),(1729,8855360501617366343785),(1730,127005942472854),(1731,11806479192865823432752),(1732,633883637795502612615481524381),(1733,11806208974137992618001),(1734,1387177409069359124),(1735,67103315957862806662127770),(1736,14362288180),(1737,1013431426018992285),(1738,77077876509567861988524222),(1739,1878069770264780853),(1740,7637744768020833730696),(1741,381133865048022566926482073413704879431705),(1742,986407080079646870),(1743,96718677764131257546350633),(1744,139652339056761),(1745,995397782834733202),(1746,89464975092337560468619289),(1747,1013430327178879126),(1748,1697925783357923348),(1749,980545229090592852047519023135),(1750,118207634505780),(1751,574469467897426504578352857140),(1752,4612122919273994256444),(1753,633883637795466583818462560413),(1754,1148550410560610463),(1755,15436030004),(1756,122060220735641),(1757,69823768085966836679122996),(1758,864776898751397949),(1759,477901076192234601914083410056),(1760,118209849376915),(1761,17614238573113873849913672600012554271),(1762,12986944720490987782175),(1763,14362337400),(1764,17047404664),(1765,17046667385),(1766,139654083846256),(1767,139650862620736),(1768,16107044951),(1769,11275001896),(1770,14362869824),(1771,117657945710616),(1772,117659019452456),(1774,9408708775685859311769),(1775,8264852992934283845665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507139,get4 s2507139 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507139 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71429d87b70f75 0xa1461d89790fae 0x183c155821504fa 0x213442d87f701d2) (w 0x248c4a486dd029a 0x29dc3a387390e82 0xb643a586af196e 0x11e41fe83b9076e)) (q (w 0x12243b98a0d10ae 0x18cc3a486eb07fe 0x3a631480690b3e 0x183c30983ef0afd) (w 0x88e3008604842b 0xa163718cab0975 0xfbc142862907a9 0x854111861108f2))) (q (q (w 0x1ce453b80e9007e 0x1d1c35789490dd6 0x18cc3a587410e92 0x167c315884d05b2) (w 0x283c06d403f8f2e 0x82e1058b6a81d3 0x31210acb45103d 0x48c55240c5857e)) (q (w 0xa16136897a8447 0x343a144c1ed1449 0x134c67542bf83d2 0xfbe0f4870e87ab) (w 0x21da12cc4d304b1 0x16f42e6457f8a9e 0x173608f8c668b77 0x36ea2f2c3711b1d)))) (q (q (q (w 0x76c55b4601893a 0x10c62188bb88c0b 0x2932352c4691719 0x2c140c546df83aa) (w 0x35415a80c68317 0x166447a46e381b6 0x164c47a45999172 0x1ebc07a88628e1f)) (q (w 0x21e42d0882e8fb7 0xd042598752900f 0x298414b818c8967 0xa84530481d9166) (w 0x1c3c4854205840a 0x1c3e2e88bb68543 0x5a650c816906d1 0x12d425c8b051729))) (q (q (w 0x21de2de89a690b3 0x4400583b30b81 0x349a459cae9002a 0x106c4c749478cb2) (w 0x256e5598b148837 0x27c424b84a31165 0x190c2c885e7128e 0x194a135c26b0cb2)) (q (w 0x14cc12e82630626 0x128c1e2800b005a 0x2fec10c8625092e 0x9ac40182f10ba2) (w 0x242a135c6590b22 0x1c82189c8b90b3e 0x58c0af83c58016 0x21442d2882c9167))))) (q (q (q (q (w 0x3041de843092e3 0x17f42be82590bd2 0x10c6315890e84b3 0x13fa4bbc4e50c75) (w 0x17e459e44ff88fe 0x20aa139c26d04e6 0x254a006c00d0252 0x28c22545f98b52)) (q (w 0x20ae31388f68897 0x254e24c85370add 0x36e24bdc35d1829 0x76464f49a78a9a) (w 0x1322507c54713e3 0x128c5da4a1b97d2 0x29360408ad0944b 0x13ce0b1850d09e5))) (q (q (w 0xa4a53bc4d716e5 0xef449f42938106 0x69e0b181a6927f 0x29f24e1c2d71385) (w 0x151c3294a7d86e6 0x2a962a28cb2951f 0x307a55bc62911e9 0x2af2568c12109ae)) (q (w 0x123a574c4d5022e 0x25a2247c4fb0a12 0x1b3c09e4969845e 0x228c69846cf826e) (w 0x147428b841d160b 0x2cb42ac4b099922 0x157a596c5150a9a 0x18425a2c48b037e)))) (q (q (q (w 0x1d2438f855519be 0x33e25adc7470e72 0x1eec12684d715a2 0x21440dd81b50f2e) (w 0x264c319424d835a 0x120616e848096d7 0x2bd25b9cc5d0fad 0x2bc6d54b8d83a6)) (q (w 0xbae17b82ea972b 0x15ea1d5c0e50755 0x14944b74445888a 0xf740438ca2975b) (w 0x107c21485109763 0x11dc1e489d0976b 0x10742e58cac8793 0x35d4432472d8e5a))) (q (q (w 0x2ee62d28b2490cb 0x36ba522c0a11489 0x180626986011502 0x2fa61f085371889) (w 0x24f62d582191279 0x234016c02d187d 0x2e841778295080e 0x33a410c893d04b6)) (q (w 0x8bc62385ab009e 0x23643287f70ebe 0x1bde43086f71b21 0x209249ecdad0645) (w 0x4ec56c839508e2 0x4142e4819f0372 0x97416283230c1e 0x24f410d8c4300f6)))))) (q (q (q (q (q (w 0x16ac426885b0fee 0x1d2c34c86dd10a6 0x1d1c39c8c010ee6 0x8e44bf87971872) (w 0x234192884b10c2 0x190c47f8af70bb2 0x21442be822f10ca 0xeac588419f8dee)) (q (w 0x15440081f519ee 0x132c12e81b909c2 0xbbc05087d70e7e 0xc5432682191886) (w 0x67c1a9841b070a 0x313c2d58a6f0f76 0x30043b988530be2 0x1e5c61c87470e72))) (q (q (w 0x212c430823912fe 0x2bdc2ec808d064a 0x8bc432864311fe 0x218c37b88510afa) (w 0x21844718b92811b 0x67c0468d90833f 0x218437b8865045e 0x67e32e8d60811b)) (q (w 0x9321d5cb2110c9 0xe0469b87d7062e 0x10545c08475154a 0x30443b9807d127e) (w 0x2f0c1e085f90f2e 0x16a4300885710ca 0x218442883db000a 0x14046138b6b1712)))) (q (q (q (w 0x264c2d4860110ae 0xf6c43183ab10be 0x14046886110a2 0x11e4358424d90a6) (w 0x194a300ccad0c1a 0x283442b85390cba 0x1d243758797078e 0x217c01f884b06d6)) (q (w 0x21940a68853049a 0x1bde430808d105a 0x217c01f8a871095 0x21940a68853049a) (w 0x1cfe430808d105a 0x27ac59681bb1835 0x1cfc42b84e10a02 0xdac3a4871f0dee))) (q (q (w 0x9341f6879710c6 0x21940a6885310c2 0x1bde046882d10be 0x1cfe26885870cad) (w 0x48c3b9c34f10c9 0x1f5a3ddc14d0dee 0x14542a6855d0382 0x23fe33386528fef)) (q (w 0xdac3a4871f0fee 0x21941268551090a 0x1eec425814d10be 0x1eee430808d105a) (w 0x1eec42b8c1d1579 0x53443286f70246 0x1bdc2f386568def 0x2e241b547bb90ca))))) (q (q (q (q (w 0x190c32d82708fef 0x212c3fb8c5c84e3 0x153442b87d704e2 0x218c3dd85150a72) (w 0x2184429824d0dee 0x534046882d10ca 0x15345b98856849b 0x195c37bc5150a72)) (q (w 0x212c1b587490e3e 0xeac138886310a2 0x23441688650bce 0x199a138c861029a) (w 0xfc42847bb8aa2 0x1eec42b8c1d09a6 0x36b443284cb0ca6 0x234416814d049a))) (q (q (w 0x9c442f88611096 0x1c7c37b8862807f 0x212c01f86330e92 0x9c44c9814d10ca) (w 0x1dca01fc08d10c2 0x1bde0a6824d1b5a 0x14e442b85011659 0x19745a784e08ee7)) (q (w 0x1c7c3b984cb0ca6 0x1bdc3cb86330e92 0x9c44c9803f10c6 0x36b4046886510c2) (w 0xfe429814d049a 0xce43818bad18b9 0xb1c43181c106ca 0x1b74491871f072a)))) (q (q (q (w 0x216c3a587410e92 0x5360e0827d109a 0x21444c983ab10a9 0x5341b586330c56) (w 0xe143eb8853105a 0xd4c20d83731096 0x2184432808d007e 0x21441d58992829b)) (q (w 0x2154416836b0c66 0x93604688610c56 0x2154138c5390e19 0x215c43288610c56) (w 0x24e43cb43ab829a 0x18ac42a85390372 0xdcc42583850fae 0x215c432803f10c2))) (q (q (w 0xeac42f414d829a 0x1d2c36e839505b2 0xdcc425882d049a 0x2194046803f06a6) (w 0x42c655403f829a 0x1bcc238813d0276 0x13fc6e28ad9083a 0x3fc667408d86ca)) (q (w 0x218401f8db6829b 0x62e0c5855e807f 0x2ae2046c1bb0119 0x29f2126c2ff095a) (w 0x32e32e80cb13fa 0x10021d5c5c913ed 0x10a45bb440180c2 0x1bde2d48b7488e3))))))) (q (q (q (q (q (q (w 0x2b6a236c46d197d 0x14f466847038a2a 0x12a42d6895a8ee7 0x14cc29e8b4c8f2f) (w 0x1f5e2428d368f77 0x10fa3fbc5031195 0x7e1458173003e 0x26320b9c54915b9)) (q (w 0x10c446d428b8a02 0x212e07a8c78887f 0x12da426ca3d18d5 0x3d451448519a9a) (w 0x13ce29a84f290a7 0x235a42ac33b0615 0x150c26548578c56 0x217e31488f090b7))) (q (q (w 0x1f2c0f9884d0f09 0x231c42180f514da 0xfc47287ab1216 0x149c647890c90c3) (w 0x218c4ed88c690c7 0x7bc3e5862b11ae 0xfc472890910c2 0x48c609885e90c3)) (q (w 0x218e48488571212 0xc94094875f10bd 0x31426848659212 0x8b41ee80530642) (w 0x16dc14940538e42 0xc9440f836f0732 0x1dc1928053063a 0x23c2029c1f310ca)))) (q (q (q (w 0x31842c8862912d2 0x24240298105064a 0x6b4432807701ea 0x1f2c536890a80a7) (w 0x218c3d588c700a6 0x215c45a803f10c2 0x3d463540539212 0x3163a0894900ef)) (q (w 0x33d456d81051731 0xf6c46380f50a02 0x18ac46b862911e2 0x6ec48488b51216) (w 0x149c4ed429391ca 0x1c841588a928733 0x135c5688669153e 0xc9c42b86698246))) (q (q (w 0x22d448482930f56 0x2052029c03f00a6 0x189c478890d07b6 0x242446b812f0c52) (w 0x18ac45a80530fd2 0xf6c37b40539212 0xa4e269849d10be 0x217a37bcd6b16d9)) (q (w 0x242414986f70182 0x4c409487208527 0x2af44af8bec8def 0x235c14986f709a6) (w 0x22d402989091ba2 0xa4e29c8af880a7 0x1f2e2d683db16e9 0x2a430c51307a9))))) (q (q (q (q (w 0x2a6454b85770a1e 0x2182431c65f03ee 0x2332430c41f0852 0x2fb2432c7b11936) (w 0x1f2e25484d30f96 0xa4c00582f51461 0x218c43087cb1ac2 0x24254865f09a6)) (q (w 0x21863158d5a8f97 0x27d2084c2f50211 0x10541f587978f2e 0x24015841f0952) (w 0x16cc4c083bf000a 0x2f3c00543eb8f96 0x105632f83731ac2 0x13b62ba84ed0aed))) (q (q (w 0x27d2431c0f517cd 0x14c3e583eb082a 0x105631587c287d7 0xdcc6b08bcf0e99) (w 0xc823e5c65f13ea 0x14a021c0450086 0xecc20840458f96 0x1f2e09881291afa)) (q (w 0x4400a83b10821 0x35ac3e58da713b2 0x18a45be43b189a6 0xec625f84a90762) (w 0x4a45408da713b1 0x16cc1d848db89a6 0x1161f58053008a 0x1092104c2091301)))) (q (q (q (w 0xc942dc81090f96 0xec626984a90cbe 0x16cc084821f1301 0x42610483b10cbe) (w 0x1e5c104c62b11a1 0x1140848d630c52 0x2c72022c05307d6 0x22ec45783730a72)) (q (w 0x18ac45586270c52 0xe82022c04500a6 0xdc408d8ac905ea 0x1bd42e54109864e) (w 0x1f021d8c439091a 0x233a1f5c5010a0e 0x276426844398c56 0x1a24366835e891b))) (q (q (w 0x1a2650b89ea86bf 0x271a37ac3371239 0x12cc33a47978682 0x242c61688c68ceb) (w 0x151c64f47cb8f56 0xf0e1e1800a927b 0xc724adc5330ca5 0x15da3b7c81f0ede)) (q (w 0x7dc065497f894a 0x149c4ac89ca8197 0x45403c842692b3 0x109e0aa815b1752) (w 0x2a4c6cda30305 0x344a4c9c50f0a1a 0x1fc44b749c78372 0x272e16e8bd48fe3)))))) (q (q (q (q (q (w 0x32f24f5c4f91249 0x19d44d449f794ba 0xa2a33ac5010682 0x48439049fd890e) (w 0x29be2f88bcc947b 0x132a51eca3d0995 0x2bea51eca3d022e 0xf642394a7d823a)) (q (w 0x11ce0f08ba687b3 0x2562549caa71575 0x33dc1d949598382 0x32645ba4aa59326) (w 0xf7c55384169573 0x21bc1a287c29577 0xf1600883c4957b 0x2b462878cf70a1a))) (q (q (w 0x25fa1e2c0150789 0x2f641e2497f83ea 0x2b760fa897f1532 0x1e1257dc4a517c1) (w 0x17841d747859042 0x2cb624e83c49043 0x245641989151821 0x15c441485330789)) (q (w 0x7c42894b4f92fe 0x10a420f856d0aea 0x29ee53d84308adb 0x15525b5c295187d) (w 0x18825b6c47b0a3a 0xf2c22f4a039406 0x7cc17f8c0688bf 0x15340938a2a96e7)))) (q (q (q (w 0x1dc2515c1dd06f2 0x1acc42c4b779822 0x20da42cc9231292 0x200a5bec8470a02) (w 0x1342401c8091866 0x1fcc61489d90a92 0x3d40dd8ada9703 0x14542a687950faa)) (q (w 0xf745a984d109ae 0x28045084b53807e 0x1c24619867b1b06 0x18a42c88c6b107a) (w 0x280607a88450c66 0x28045c085431339 0x3d44f285c5018a 0x2d4c37c834f0f2a))) (q (q (w 0x1be25c0c837007e 0x2e065c081310252 0x28de0dd80f5146d 0x1c6420e896d1085) (w 0x2524292851b1866 0x18a46358adb107a 0x6ec08581070ce6 0x20fc41880f5146e)) (q (w 0x3fc0aa4831908a 0x25340f7812309ae 0x2dda41fc3890f2a 0x114c3a484a10e3e) (w 0x22cc50083bf0152 0x17945a0857f1086 0x17140ee854d025e 0x3d441889e50faa))))) (q (q (q (q (w 0x1400c803f107e 0x2df41b988371702 0xdc03e87708033 0x218c38f820d1822) (w 0xefc2268a010e92 0x210c01f88b30df2 0x1e545a9817d02fe 0x2d045158837176a)) (q (w 0x269c2a6812f0bca 0x30cc42140378aa2 0x157c3148607107a 0x3146bc89e50c66) (w 0x6ec422883101ea 0x5f664787948153 0x5f441b80a9007d 0x2df400c80370faa))) (q (q (w 0x1e5403b88368033 0x1d044a48c8f007e 0x211400c88030c66 0x29b401f4019908e) (w 0x1e544d6803e806f 0x643dc8847191e 0x2a62a78b288033 0x343200cc0191bb1)) (q (w 0x64422417d8a9e 0x14e46ec40199092 0x6441d8849108a 0x212432e83730ca6) (w 0x2b4200cc0191076 0x19742ba894117fe 0x5fe1bc854103ee 0x621dfc65d11dd)))) (q (q (q (w 0x181e422854f8c4e 0x29f2401c6271089 0x11c54843d787ae 0x11b40508a4301a6) (w 0x2ea408b8ba29063 0x1b0a41fc15502b6 0x5e40d448638682 0x150c5c241798356)) (q (w 0x13e44f641ab8852 0x28062a7882e9283 0x5da51bc6291181 0x5de2858c770d36) (w 0x29aa00ec01d0975 0x129c06d4a6b8b8a 0x6ae26a81aa94fb 0x88c39380fd0da1))) (q (q (w 0x1c9e0fe8a9b1842 0x10fc0fb80370829 0x2b0c6c44037917a 0x1d0407c86769587) (w 0x1e8c3cd89f49653 0x10fc5368415101a 0x16840224b41917a 0xb141088da50496)) (q (w 0xdcc62d83a71072 0x29b420a80370cba 0x2ca419a86af087e 0x3e43a08949003a) (w 0x27d45a9c8bd0e96 0x357c41c4b419682 0x21844fa8c5b1866 0x10545a08b778c66)))))))) (q (q (q (q (q (q (q (w 0x2d0621f88bd14da 0x22f45368b770829 0xaac53c4b77887e 0x184c22c87330dc2) (w 0x18d41d382c50c1e 0x12ec19a833b09f6 0x18a418586b30972 0xaae2d080f51292)) (q (w 0x116605183bd08a5 0x2d0401b88d30555 0x1d2c33d86af0e82 0x190c5bb87470e72) (w 0x316c41c83730cba 0x10fc45e8a6d082a 0x143c25189188557 0x2f3c1f68b4d09be))) (q (q (w 0x358415588d7008a 0x105401b865d06e6 0x4cc21f88bd14da 0x2d3429a87e08557) (w 0x20a43be84a3036e 0x4cc3958a550aee 0xaac4fa45358cbe 0x311c0278c708557)) (q (w 0x25a09ac5ab026a 0x17241a3820f04fe 0x31d40db82ab0d02 0x20e43f08d071a32) (w 0x368462d8b5302fe 0x29b407a84150c4e 0xfb426f85fd1112 0x1d2c33d86990266)))) (q (q (q (w 0x1d0421f8923118a 0x1e8a04bc8bd1872 0x29b404b84150f36 0x10fc45e880d007e) (w 0x92454e83fe812f 0x9fe07f8c5682ff 0x1c9a04bc09713e9 0x83c18845c99286)) (q (w 0x19ec48e88bc8dc3 0xaaa393cb770e96 0xaae21f8727068e 0xaac3d183270b91) (w 0x22f42a88a6d082a 0xfc04b88ab087e 0x2f3c2878b4c812f 0x368429a83731ac2))) (q (q (w 0x3d431385a51622 0x1e8c26f883900d2 0x29b420a8d81185e 0x11432f803f07da) (w 0x10fc01b809711ae 0xa0201bc80d117a 0x6bc683406580ca 0x5bc2788470812f)) (q (w 0x1894220857a82df 0x26d44bc42818b9e 0x11062488b2c8557 0x27ca067c687019d) (w 0x1082278c1cf05ba 0x6943aa80b502be 0x33640d3817d0352 0x1f32210c81f070a))))) (q (q (q (q (w 0x142c2b8853583ee 0x111c67f45c989ea 0x111e32e85711232 0x2eec22080c108e1) (w 0x15da238c5390aea 0x134c6718a991256 0x122c67645719716 0x91c3c3472788ea)) (q (w 0x774411848b0e4e 0x1cae59388b68e4f 0x1d52406c3db0991 0x271c3d649198886) (w 0x1cc2495c9110fd6 0x21e2398c01719de 0x77c498494380a6 0x29562a1864e938f))) (q (q (w 0x101e203840f0991 0x1d2c34c8d19007d 0x21e44358c3910d6 0x103e43d879910da) (w 0x14e420784d31019 0x103e43d862710fe 0x318401f80f510d9 0x21c254ec87b0376)) (q (w 0x20bc4038a9d081e 0x48c3cc8af3020a 0x18d4300440f90f6 0x84c18584b90d3e) (w 0x284407a8a5d0bb2 0x21f4359803f15ee 0x1d2c33d887510ce 0x1ce43a089231292)))) (q (q (q (w 0x100c2cf86330e8e 0x21ec43582390aa2 0x28f464989c08c03 0x8e43cc894d09aa) (w 0x189c43f85390e1a 0x180234fc7bd10f6 0x252434f80f506da 0xfc53686330e82)) (q (w 0x14e4201859f10fa 0x292c61a886b0aa2 0x21ec313887f0472 0x11d45dc436d90da) (w 0xdb4138840e8807 0x180615e8ad4881f 0x2aba34fc62710f5 0x21ac1ed84d3081e))) (q (q (w 0x21fa386c69f10fe 0x21fa207c69f081e 0x201e207869f10d2 0x4cc196803d15c9) (w 0x15a4521403d8472 0xed45b58da70ad6 0x341c5e587bd0ed6 0xf452a887d14da)) (q (w 0x21b401f80f510f6 0x1bac20186e2807b 0x1d240d6876b0142 0x29b41b58d070f7a) (w 0x29d401e809110fa 0xc7c3fe8b670b0e 0x1a7c43f87fb100e 0x21ec207870d07da)))))) (q (q (q (q (q (w 0xfc196886d01ea 0xf61ce82390266 0x21fc01e83c710d1 0xc7a01ec40f0d3e) (w 0xcb420788070b0a 0xf2201c2390266 0x1a7c43f84031af6 0xf41b6882e807b)) (q (w 0xdb6248856c807b 0x12fc1f6846b11e5 0x7a201c631064a 0x34433689eb0d02) (w 0xb6c1e8826f16de 0x1e1c02a874f037e 0x7bc193842702b6 0x3ac64e87cd0f5a))) (q (q (w 0x27344ed80f501f2 0x39401f86871292 0x1fe439187190e36 0x242440484850aaa) (w 0x10c4280889d11fa 0xfb425f855109b6 0x7e2908403108a 0x3464798c331595)) (q (w 0x2b2a00fc631003e 0x7c47388230f36 0xf46536843082b7 0x56e01f815b0f9a) (w 0x622068c63101a1 0x111c06f833502ba 0x130c565826f0616 0x1a3c490898311fa)))) (q (q (q (w 0x12e427d84f50976 0x29ec3e681f70862 0x211468c86911292 0x197448840df81ea) (w 0x37c28a85290b92 0x346434889490972 0x3d40868431108a 0x25a42f88c8081bf)) (q (w 0x23cc57b8c47026a 0xc9404985910b2a 0x23f4068890901be 0x137c3d6801f11ce) (w 0xfc1f684bf02b6 0x294685401f8c56 0x1bbc3aa808f094a 0x369c0ac8469018e))) (q (q (w 0x9a441181fd09aa 0x48c193842504da 0x2ab463187cc8127 0x239c29386d101ca) (w 0xd3c488818f0126 0x246452140d18246 0x290a06fc269018e 0xf84268846308de)) (q (w 0x38c050818d01be 0x227c0918149011e 0x38e556815081bf 0xe643e6834d01be) (w 0x24c473834f1222 0x370411b80d1031e 0xc9c44f842504d2 0x2ab41f840d18246))))) (q (q (q (q (w 0x344179808f02a2 0x239c2938327084a 0x24441f6818f0126 0x23ca068c123069e) (w 0x3443af80df8c5a 0x48c1a78911064e 0x7bc51f87cc81a3 0x239c29380d1035a)) (q (w 0xfb41a789110126 0x3222049c123031e 0x8d406f40d1864e 0x2442049c09301a2) (w 0x48c04980d1869e 0xd344c6818c8127 0x544013842504da 0x1c193818f155a))) (q (q (w 0x2c041454007800a 0x24441b983a90cb6 0x6d4148890f14b6 0x243c4fe8ad2804f) (w 0x314c48841359bba 0x10941368027026a 0x1f3407b81b50a06 0x2a7c26a88e7000e)) (q (w 0x1e0498123064e 0x1f340688a5b121d 0x1c0fe88e703de 0x1e00f88d90246) (w 0x107c21485131051 0x135c0908152803f 0x10f42e5402780ea 0x24e1a0863b170e)))) (q (q (q (w 0x34617381f90741 0x4d632d82e90745 0xbdc2bd844914c1 0x52660485cf0146) (w 0x236446b8c3310c1 0xb2c664415b90de 0x6d631487c682bb 0x237a136c6290f4d)) (q (w 0x185432b42e98c52 0x1f54054837f1476 0x18ac0ad40a99092 0xfc640788d88733) (w 0xaaa201c63111b1 0x15d2207c90f0682 0x34ea21eccff0cba 0x43e58486cf021e))) (q (q (w 0x353a223c659179d 0xa0c5c34463890e 0x20ba141c341072e 0x300c1ff44698c0e) (w 0x11cc5d180da88d7 0x2841c386f888df 0x954175846f013a 0x1fcc2a6811d16a2)) (q (w 0x11be3148844870f 0x32ea281c0f51915 0x19ec5f545138682 0x15ae61c85298e96) (w 0x190c00c882f106e 0x210c4238845105a 0x35cc2b6c8350f2a 0x14043654575908a))))))) (q (q (q (q (q (q (w 0x21145008587906e 0x19643df8c288b93 0x17a42d385e7128e 0x172e422862b1072) (w 0x172441d86159ae6 0x21143ca8575108e 0x25c22e4c46f107a 0x121c38c8d370cea)) (q (w 0x211441a81d508c6 0xe1a231c8370a02 0x7b43ea883908ea 0x1ee462e85550c56) (w 0xfc33a8a6d0e32 0x20ec28084630ee2 0x642e5882f108e 0x20f442288031092))) (q (q (w 0xe1e2e4883708de 0x2bea231c4851add 0x1ee4614897f0602 0xfc0918a6d1b4e) (w 0x7ec26a8953106e 0x1c7c231883b0603 0x20d44218c390e92 0xe1c6ec85c9106e)) (q (w 0x2cca2e5c389108a 0x6f43ea853b0c36 0xd046c3839706a6 0x7c401f8be90246) (w 0x1dc434584810f72 0x1b746ec85c90b96 0x1c7c231883b0e96 0xe1c4218c390e92)))) (q (q (q (w 0x20d4237883d108a 0x211c4228a01106e 0x1be41de88da870f 0x110455c8a930822) (w 0x1fcc06084d304b2 0x12c2060c3db0b52 0x1194249802b088a 0xf045ba84171962)) (q (w 0x2aec6908a928823 0x16a454084110df2 0x104606083db15aa 0x135c3ca8587108d) (w 0x30441d882f0822 0x20f41c3860701f6 0xc64595441188de 0x189c42485430702))) (q (q (w 0x17e41ed80c10822 0x21141c3860701f6 0x211a07dc46f107a 0xfc3038951185a) (w 0x20dc26484d70f2a 0xfb42be84bf0a2a 0x3ec060883b07b6 0x26c42f388488633)) (q (w 0x19d43a086330c4e 0x211c41b8845007e 0x174462a84b4870f 0x20743ab827b12c6) (w 0x21240f6863b14c6 0x18cc31387711362 0x1d043dc80e518da 0xd0433787950e32))))) (q (q (q (q (w 0x2d24616867514da 0x3ec28a87f3007e 0x211c2808845106a 0xc644178387106e) (w 0x15d21c3c8450a9e 0x3ec28a89390c2a 0xc6442283871076 0x29fc4c3856e870f)) (q (w 0x15b426a81fb147a 0x169c18c80fb0a2a 0xd4c6ca4411870e 0x20fa160c5510582) (w 0x13540fd83e5175e 0x169c18c856d0822 0x2ff43ea4411870e 0xd045c688190f2a))) (q (q (w 0x20dc31987490e3e 0x20ec242882f108a 0x105e01f88471086 0x105c1a985831b29) (w 0x20d407d85150822 0xe1c2d385910632 0x20da208c0191092 0xc04423441797a6)) (q (w 0x1ee4208832d0b4e 0x1d2c33d882f082e 0x21141c385910c66 0x1f52180c03f0032) (w 0x157c32981c1070a 0x121442385010cce 0x3ec28a83011076 0x1d2438f85a71086)))) (q (q (q (w 0x18cc4248019105e 0xc6441a83870b22 0x20ea180c837108a 0x1e542ec82c11272) (w 0xc043b885031802 0x212400c882f007e 0x169c42180fb0a2a 0x1ce43a586990dba)) (q (w 0xe1c2c886330e8e 0x211441b8319106a 0xfe200cc8450c4e 0x285207dc3b708fe) (w 0x11bc41e42c181ee 0x21146ec80190603 0xc664c8813c8033 0x20dc3dc834514e1))) (q (q (w 0x2114500801909ea 0x189c60b8848868b 0x20e41a280ef09aa 0x211c41b88450c56) (w 0x20e45f4830081df 0x143c2868c291ba6 0x1e52077c01901de 0x13d4180c8471426)) (q (w 0xd1600c88370712 0xd121c3c12909a1 0x25244f440ef81de 0x3be0778468868b) (w 0x70422685d10151 0xfcc1da89d50af6 0x12d410685911362 0x26544b183090c66)))))) (q (q (q (q (q (w 0x18ec3ae87570cf6 0x20d41a086270fe6 0x3bc41d8845106e 0x181c417801909ea) (w 0x12e2054c847007e 0x27bc01f40ef815a 0x15343ea81c1108e 0x212400c84f50a2a)) (q (w 0x135c18043099006 0x20dc314883d101a 0xc24054801909ea 0x11a44228dd90712) (w 0xc0642c84308033 0x374c41c80c11471 0x211405480191076 0x2a64ec891e8033))) (q (q (w 0x62060c5a51855 0x14c43aa43098656 0x1ec431387ac8657 0x290c3c643b786e6) (w 0x1541ff847514da 0x313c12e82c3078e 0x16ac57b8c470432 0xb1400c8955045e)) (q (w 0x1bac3b48d871b3e 0x1d240d681bd0dba 0x1e8c31988010e96 0xd042be878f0c56) (w 0x1e4c4c787a1007e 0x1e6431387b1070a 0x1bea208c353076e 0x1044136441789a6)))) (q (q (q (w 0x167c31589548823 0x104620885a10b26 0x6459085a50f3d 0x9b4315888b0f46) (w 0x10443d586270f62 0x11a627a8a02888b 0x11be3248dc51b85 0x12062d684ad160d)) (q (w 0x8bc00c80671385 0x6f447184938442 0x13262d38b148963 0x12c43b482eb095e) (w 0x2c843cf88190f4a 0xfc1a0862b0f46 0x10443d5844504da 0x1ec41c2837d0f1e))) (q (q (w 0x1e641a987930c4e 0x140446443b7876e 0x1f3a222c90f0823 0x1632258c3eb0fee) (w 0x2e422a7c58b1582 0x351a2b6c00b0786 0x2e3c5c3457587b6 0x19ec383875d0976)) (q (w 0xd0407a830b0d92 0x1d2c36e818a8b07 0x1d2438f87411246 0x98e13180188317) (w 0x27522c3c7790f09 0x48444f45ad890e 0x44c5704117822e 0x1cc00c4113913e))))) (q (q (q (q (w 0x36c23380c680e7 0x7e413482f3050a 0x128c5fc41f980f2 0x1d6431d44678a1e) (w 0x97e12f80188b93 0x14455984610c45 0x169c32d85c10bce 0x169c5398b4680a3)) (q (w 0x196c2f38a550bd2 0x1aea230c8111566 0xe441cb835705a2 0x1b021abc35b159a) (w 0xbd4151435b816a 0x181e21c88e68b97 0x18563be862b0f0d 0x186e0e281b30f1d))) (q (q (w 0x186e30d87b30f19 0x27243f181b90f49 0x1926091812f0c47 0x1eb2340c9e31bbd) (w 0x347a343c7eb0372 0x18140218c950146 0x208c05a8a4506f6 0x18a43f24043895e)) (q (w 0x1a2e597888086f7 0x2b344b788a31671 0x25ba347c1c1067a 0x120c1aa871f06ca) (w 0x34dc400874908f6 0xb5416781c10c66 0x1a7e1e08a5e859f 0x210235dc6591331)))) (q (q (q (w 0x25dc4a041eb83d6 0xfd61fa855c8d83 0x20522dcc5b90031 0x12a422046cb823a) (w 0x1b3e00987108883 0xf5a368c5390f75 0x9dc0b443d789ae 0x5360f6814c82d3)) (q (w 0x932377c1ed1765 0x76c225424d83ce 0x1be632c87728897 0x10c2386c1251491) (w 0x364c552471180ee 0x1d7e2538b728e9f 0x11c213fc07904fd 0xddc09a447189a6))) (q (q (w 0xdde5b48430826b 0xa4a084c1e30211 0x16fc39942938cb2 0x1c962de87248b7f) (w 0x7e20aec59702b9 0x9dc13941f9800a 0x9de2de8a0884e7 0xf222dec4d71761)) (q (w 0x7d45a743c98a3a 0x1dae2f188208e67 0x3a23b8c3410ced 0x151c0d340e983ce) (w 0x123e280848e834f 0x722a3c48b1395 0xbb400c401d81e6 0xbb6177801881e7))))))))) (q (q (q (q (q (q (q (q (w 0x62177c2f10031 0xb8c00c4217842e 0xbc617c801885c7 0x6217cc2fb0031) (w 0x16ac00c42fb8b6a 0x16d62db80188b57 0x622d7c5af0031 0xc9400c45b18b62)) (q (w 0xbf617e8018864b 0x62172c2e50031 0x22400c4085810a 0x22e04580188113) (w 0x6203fc07f0031 0x1bc00c407b80f6 0xca6194801880df 0x62115c22b0031))) (q (q (w 0x8bc00c42318462 0x86610c8018845f 0x6210dc21b0031 0x94c00c40838106) (w 0x95e12b801884a7 0x62116c22d0031 0x98400c425b84b6 0x6612e801884c3)) (q (w 0x87a11bc239046d 0x8e4182421f8472 0xc0e11c830284bb 0x242047c239011d) (w 0x8e419640918472 0xc1627c88a68473 0xecc39085c11335 0xbe4130432d8e5e)))) (q (q (q (w 0x16de117858c89f3 0x98a397c32d113d 0x5a0a1c143028a 0x82a00bc1330232) (w 0x1cbc3ff81198c4e 0x1cba0a2c89f0266 0x46647d889f0232 0x179c10a83b30b11)) (q (w 0x2862105c7150e42 0xc841d082158456 0xc9409783711346 0x1c842d7820a8767) (w 0x248c4bb818a8417 0x1c7c2af84570e82 0x7d456245898e92 0x1de60e98b308ee7))) (q (q (w 0x1e162cc88e31b95 0x95c3c9cdc10231 0x1fc3c942578056 0x1e1418947938652) (w 0x13e619284f88f0b 0x1e1421f85f9156d 0xca4045825e8f0b 0x1e561948c8884bf)) (q (w 0xd2a3d9cb0309a1 0x74665434b8d42 0x1d2437587411292 0xbb403d80da8d43) (w 0x8b408c47b9813e 0x90411787848f77 0x1d0409e83970c66 0x1b244c186970daa))))) (q (q (q (q (w 0x7143148bf311ea 0x232a0e2c0ed067e 0x18cc3a08949145a 0x2b9c270469781da) (w 0x226c2be84cb1966 0x194c32e8a650192 0x6a45158255069e 0x1e161c281dd0afe)) (q (w 0x1ebc34b87cf0b02 0x168432e88e9069e 0xfc58e890b0ca6 0x2c4c1c2890f104e) (w 0x1cfa34bc18f0c86 0x29f20b3c167070a 0xb9413d473f85fa 0x262c26742e585de))) (q (q (w 0x107c25f8823116e 0x153468244cf8852 0x31623eac1d9023a 0xf745ce47f38a02) (w 0x135c0918157155a 0x35221eec3290116 0xf0466e47f788f6 0x14dc19547fb8436)) (q (w 0x8bc1928aa08657 0xf9c027831c8fff 0xf9e2db836f064a 0xbe432f82fb0c49) (w 0x35a401c4a30b9e 0x242403c0db0082 0x47c08c48098052 0x1bca070c0e102b2)))) (q (q (q (w 0x59408c480d88f2 0x8ce119823504f6 0x462408c21b04b5 0x2a7c2e6881581fa) (w 0x48c19381ef0302 0x8b409883208303 0x20766c28a048263 0x2052410c08502b1)) (q (w 0x48c0ac81551832 0x2a4c5ba8118902b 0x2b542d482bd08ca 0x39c186446587b6) (w 0x208e19389de861b 0x370418e8383046d 0x22c03a81190562 0x55e09181570102))) (q (q (w 0x62326c64d0b1d 0x8b413c4827858a 0x25cc5ce4829823e 0xef42d9816c905b) (w 0x14b62968c0482db 0x370418e82b9046d 0x252c44f42b98252 0x6940d4815f02c2)) (q (w 0x20d60428150905f 0x20de11785af04c1 0xd3a04fc09f03f1 0x186432841f9822a) (w 0x16ac2c646178c2e 0x1bc5bf4619845e 0x8b6116831e8ca3 0x237a04ac3410129)))))) (q (q (q (q (q (w 0x2394475887108c2 0x20e661982e888c3 0x336c212804d046d 0xe8c09a82f905ea) (w 0x3c367404d86e6 0xc9402641358012 0x216c2048380809b 0x10261b985f68747)) (q (w 0x4c61b983250261 0x2ada367c3791639 0x8ac18d483b9866 0x1aec1cf8a248457) (w 0x18920d5c4d50356 0xe7e17d85d105de 0x462160c2c10f9d 0x2ba4325c64b0eda))) (q (q (w 0x14344ec8d468d77 0x4d429c8bbf0a1e 0x1db62d387be826b 0x1efe537895b0789) (w 0x2c00a80110231 0x560fb89308017 0x36ca187c497061d 0x3c08c483d83ee)) (q (w 0x2a004c0130012 0x7f454b8a9908ce 0x15dc226800a801f 0x4e2698b8b09da) (w 0x462226c5b30e1d 0x98a03fc07300fe 0x34a14ac2950536 0x98414c8d9914ea)))) (q (q (q (w 0xa6604282ed04c6 0x85e18f82170f75 0x153414dc3851a09 0x1b140018b4288cf) (w 0x1e9c04687e489db 0x18a444888af1182 0x1d2c3a486990e3e 0x2f42387cc3d0c66)) (q (w 0x21b43cc87d90376 0x21062a684ca907f 0xd4c6e286b71685 0x140427286530fda) (w 0x12145cb8d370a2a 0x1c7c27f874b0dba 0x62a421c6330e92 0xd0449785011b8a))) (q (q (w 0x248c421890b0fd2 0x18cc3a4871f0e82 0x140416783968317 0x22e445a87dd0682) (w 0x18cc3a586dd0316 0x62c0e0837a8317 0x62e0998203187a 0x1b0419c8d771951)) (q (w 0xd040e08dc5072e 0x22a446588c70fbe 0x9f409982030316 0x207c19481230ffa) (w 0x1d04491874b0dba 0x30f431987490e3e 0x199c1948bfd1afe 0x218417484bf0e86))))) (q (q (q (q (w 0xe14329418b807e 0xba438782cf8a9a 0x62c33384bf0e86 0x334c20e418b90c2) (w 0x117e2ee845e86f7 0xa622eec3291919 0xb343c481ed05f6 0xcdc1b28dc512de)) (q (w 0xd4c1c288010fda 0x4cc10187cf0bba 0x1d2c33d8bd30dba 0x18cc3a4871f09fe) (w 0xca409187fd04fa 0x16244f64299802e 0xb3631983410a02 0xb3445c8299087d))) (q (q (w 0x18ac3a181330406 0x1eca14cc18b007e 0x1e2458988310dde 0x1ff417786430f9e) (w 0xcde00b83290246 0x84e10986a30e51 0x21843a08675066d 0x7340e0803f0c66)) (q (w 0x62c14c81ad03aa 0x1d5c1f986788317 0x18a431d89d5115e 0xfc2cc85010682) (w 0x1e0409188348533 0x19bc314886101ca 0x6b40ea85990a02 0x62c194803f0532)))) (q (q (q (w 0x15fc49e800a8317 0x93c1668ab68533 0xcde31987411292 0xcdc31186491081) (w 0xcde0c584e110c2 0xfa1f9c3b5186d 0x30b41364337866e 0xcdc01f85990bbb)) (q (w 0x16242ac418b8316 0x1c7c44283eb1b7a 0x62c51b43378e92 0xfae23b8bf68317) (w 0x62e174818b1afd 0x62c31489330411 0x1ebc0e287ce8b13 0x18a428987a6838b))) (q (q (w 0x16243198741156e 0x99c1b04589987a 0xfc2c48d7e84cf 0xb5403086c486c3) (w 0xb561b08a3680c3 0x2a121b0c50f0015 0x24a2c4c659076e 0x2ca407a83110426)) (q (w 0x248c3a5867b0682 0x24e42c486330e82 0xb542fe829304fa 0x62c29c8ab70012) (w 0x24c13582928127 0x218400482d50316 0x111c547800a8127 0x2ec005418b8cb2))))))) (q (q (q (q (q (q (w 0x14e432c86528427 0xfa16ac35304d7 0x11a437c40938126 0x13cc00584970bda) (w 0x14e432c81df138e 0x35fc0498a368623 0x46403f8ab48127 0xc2409881f90246)) (q (w 0x14045a2413183de 0x18a409887c6888f 0x1f52098c03f14da 0x4c455b446986f2) (w 0x1a6404641318126 0x2363a4871f0e96 0x1f9428081bb0fad 0x237c47888af0f4e))) (q (q (w 0x24c192828d0c52 0x4c655b8131187a 0x1fc3fe821704c5 0xc240fc812305f6) (w 0x24c09882f9002e 0x1341158a18802f 0xcd4425422b86e6 0x2431487a7009a)) (q (w 0x5c55b803f0cb6 0x4c441c80930262 0xc9406540178126 0x24c5438016809b) (w 0x20b200bc861146e 0xca40ab80fd01fe 0x5c5e981b509ae 0x18cc3a5867b0012)))) (q (q (q (w 0x174c19640939afe 0x15ec1de83c113b2 0x216c14a84d70432 0xca4091822d0ffa) (w 0x22c00480930b22 0x2ce2049c01709ae 0xdec1cb40cb88f6 0x2d0c1ac83550d1e)) (q (w 0x1b744b680cb0d6e 0x1d044a4824f0e96 0x4c63a4871f06ca 0xb3a0dac2dd04a1) (w 0x7463a422d8cce 0x32c4b68b110de6 0x20fc3ec81bb06ca 0x252412787490e3e))) (q (q (w 0x1e6407a86330e82 0xc2633a87ae84a3 0x35fc1368c2d156d 0x1fea196c09305d2) (w 0x1cbc2da8083184a 0x243d78b791792 0x11ec2948ab688f7 0x1d2c33d84d30a72)) (q (w 0x110406e447b8c66 0x1cc44c9878c8b13 0x2de45e48d6b14da 0x7122ccc4d30f5e) (w 0x16642948135826a 0x14e432c8bbf0c66 0xd04535447b88f6 0xf0410d82a10af6))))) (q (q (q (q (w 0x245bc8bc90e5e 0x3d42c884d30a72 0x4d22ccc0171a7e 0xe7c14941358cb2) (w 0x166432c84a90012 0x5c196809308f6 0x4c2049ca371afe 0x3f43dd432d8382)) (q (w 0x46c0a88321133e 0x7640458329070a 0x11ee1a0843e873f 0xca4070ca9b01c1) (w 0x166626c81f10116 0x784507817d0015 0x1f040e6833682fb 0x2ec3a641e190da))) (q (q (w 0x7a406d80d90146 0xfc049886083d3 0x33ec3f886128127 0x2a40054337995a) (w 0x134c004850f0a1a 0x2a629c8659177e 0x1eba0f0c1e11195 0x1da22e9c7ed0376)) (q (w 0x111e3d7878f088e 0x2d6406583651aad 0x1c7c3a586990376 0x3cc0a145ed8e92) (w 0x19a40ab87fd042e 0x207c0fc84d70246 0xbc46784143864a 0x304419a878102af)))) (q (q (q (w 0x18a447a85011096 0x9b431987490e3e 0x85e192837300a6 0x2240ab821504c1) (w 0xba2044c32505e2 0x16d40a183ed042e 0x1d042588a14842b 0x29b447442178c66)) (q (w 0x8544fd82170f8a 0x5c04985b50286 0x85e50b8c10842b 0x22415087810a02) (w 0x14c2c98373103e 0x50c69f80f507da 0x29b415040898b6a 0x164c46f80891a82))) (q (q (w 0xfb40498053042a 0x14e0498a87002e 0x1ff2044c3070971 0x98c681813f01e6) (w 0x85610d83c10ff6 0xda029c05310c1 0x14c01f426d8c56 0xa6649f829880a7)) (q (w 0x20a40a182150231 0x16d440f808b03f2 0x14c51b4143864a 0x98c203857a80a7) (w 0x150c54482190ba2 0xbe46058a310016 0xc94430865b0b72 0x240498053002e)))))) (q (q (q (q (q (w 0x14e1178794802f 0x1eac61c83090e81 0x5c02980938f3e 0x85402987a4842b) (w 0x14c3cc4215802e 0x209a10ac017042a 0x1ac1868b3f041a 0x1d0c19681b50222)) (q (w 0x1d1c39c803b00aa 0x19ec3a08949003a 0x19f434687cb0e96 0x19ec4a4801d0696) (w 0x2c44630874b0e82 0x3d409984bf0c66 0x8bc2d5858b0bb2 0x30b418981d3002e))) (q (q (w 0x23942b588e8803b 0x132a00ec01d115a 0x30e40468b0d15e6 0x219c435887910e2) (w 0x85409984e1003a 0x7632184bf0e86 0x13c18f83290125 0x8bc2d5858d0a9e)) (q (w 0x30b421f403b8c0e 0x354c01d806b8872 0xc8a00ec017003a 0x303400c403b845e) (w 0x131c10d807b0ade 0x1da40fa803b0dee 0x1d1c3a787391802 0xedc61c859f0f1a)))) (q (q (q (w 0x1ebc3cf87ab14da 0x35ec2c680530a72 0x16ac2c585d9073a 0x16c2764019845e) (w 0x2b645888c611a2e 0x1b742cf80f50372 0x30e43a5867b0d32 0x1fb409781668077)) (q (w 0x1a84450803b00b7 0xee61c859f0a52 0x86437b841b0645 0xec48585830436) (w 0x8bc2d5858d078e 0xd4c37b83228077 0x18242bd8d870436 0x12ec5c383b50b8a))) (q (q (w 0x19ec38386d50eba 0x18cc18586c91306 0x22d445c85290682 0x16ac00c80f50076) (w 0x18ac3a18017045e 0x1e6200cc01d0a72 0x24e400c803b807a 0x6600b801d0a72)) (q (w 0xca43d18529087d 0x16342a7804f063e 0x30e400b822f0b56 0x375431588ab11ae) (w 0x8bc2fc40198032 0x24e00b8019003b 0x984147841b0635 0x16c4045832904be))))) (q (q (q (q (w 0x24c6eb4111845e 0x6d600b80190222 0x354c0da809300d5 0x44400c406b8126) (w 0x4941914093802e 0x16c41178d510416 0x86c0dc83530fc2 0x18242bd83971b0e)) (q (w 0x12ec5c383b50b8a 0x19ec38386d50eba 0x18cc18586c91306 0x190c21f83410a52) (w 0x5c2d885750c56 0x235c04987a301ea 0x18ac00b80190aea 0x1ac2ba8dd500d6))) (q (q (w 0x238a00cc0170032 0x6400b806b845e 0x1fc17288368033 0xc7c18d811506fa) (w 0x5a049c22f0652 0x2a00cc0190ffe 0x179c32d8a551af6 0x6600c803e824b)) (q (w 0x76c05082ed01b5 0x16bc5398124836b 0x49617c865b0bce 0x8c4037812d08b9) (w 0x64465412d87ca 0x1494282837a8417 0x34dc598835509ca 0x12142cf8819172e)))) (q (q (q (w 0x17e445442158382 0x8bc16787df042a 0x231c44288c3002e 0x82c1a086670032) (w 0x355400c886d117e 0x82e00b87ff0032 0x82a10ac52113f1 0xc7a035c01700d6)) (q (w 0x16ac2c6854f009e 0x444499804f845e 0x44600b806b0652 0x200441286a31a71) (w 0x167c1a081b90506 0x248c3a5867b0dba 0x1f7a105cc390e82 0xf4454820b1aca))) (q (q (w 0x1ac46187ff0aea 0x1e8400b822f118e 0x355400c88cb0222 0x9c46aa403d8032) (w 0x6400b806b007a 0x34244004017807e 0x275c62f40198856 0x1adc00c835506b2)) (q (w 0x22d41b284ff1b8a 0x1c7c345832d0382 0x30201ec6330e92 0x2b4185406b844e) (w 0x18ca088c825015b 0x4c60e085a10262 0x82e0c786231729 0x23c4485859b0599)))))))) (q (q (q (q (q (q (w 0x89e0e081311132 0x8c616786750fd9 0x19244f180e5136d 0xb34337878f035a) (w 0x93c3f68501185a 0x97e31987411292 0x168431982310e81 0x1d0c11383890cce)) (q (w 0xb3c3f44231897e 0x12fc3a182270462 0x5c43083890cce 0xf4c505422785d2) (w 0x6ec58785ec8463 0x2524127874b0d32 0x3bc37942a18e82 0x231411883eb0a36))) (q (q (w 0xb36280824f08c6 0x21ac4db80e518d5 0x2d143ba81ed059a 0x1ef412887d90246) (w 0x199c2808a6d059e 0x89c439886f10fa 0x1bac3a089231292 0x168431987490e3e)) (q (w 0x89e00b862b0e86 0xa82166c4a10dc5 0x1c7c2e987af12da 0x362150c18f0e92) (w 0x216c1d183810816 0x1bdc03e89b88613 0x195c44d8c4b0612 0x9ce0f9837304e6)))) (q (q (q (w 0xc261b98d0101a9 0x4641c3840b1791 0xc22038c07d00e2 0x9cc00580a30942) (w 0x107c246427383e6 0x312c59e43098852 0x27457580d505e6 0x9cc24a83090dee)) (q (w 0x2d92139c1f300e2 0xc2628a8b1308c6 0xd3a186c12f08cd 0x3143d343138236) (w 0x18a446888f5191e 0x1684319862b044e 0x3ac25c4227802e 0xba4113885e8637))) (q (q (w 0x21e45ee88ee844f 0x6e418687e48647 0x23d41a08979035a 0x1d2c36e89330f4e) (w 0x89c47885a10c66 0x21ca196c629002e 0x18a4113832d150e 0x11541d7422790c2)) (q (w 0x319427a8ad118b2 0xd641aa8c830c2a 0x92a196cd9f0682 0x3bc4b7805d0596) (w 0x93c1f5851b0de6 0x4c40b387ec8497 0xd2c1a7887c8697 0x8d408c434b8246))))) (q (q (q (q (w 0xc9c0fc82790dde 0x276c43e87890f9e 0x1454589813113f2 0x89c32188e90696) (w 0x168431987490e3e 0x48c25f8743002e 0x199c1a986528697 0x92a1bdc3891b3e)) (q (w 0x18ec635833b060e 0x231423184850756 0x248c4a4874b0d5e 0x1ce43a4871f0e82) (w 0x14042d086330e8e 0xb3c3ec88710497 0xdec647866710d6 0x18cc3a586dd14ee))) (q (q (w 0xc221bdc1230b42 0x1d2438f813104be 0x12fc3a185a10c66 0x1741e683fe84bf) (w 0x26dc456830988f2 0x25bc05680390e76 0x1f141ac8355104a 0x6b4340825f0fc6)) (q (w 0xcbc6cf8979125e 0x1d2c33d86dd0682 0x93c3a486eb1246 0x168431987411292) (w 0x97e53684bf0e86 0x1bf21becc2710d5 0x8d453a8587050a 0x7e413c8d230cd2)))) (q (q (q (w 0x15640d6837d064e 0x48c28084630aaa 0x9e41a7887084f3 0x150c005843304be) (w 0xdec28a85490a9a 0x190c3a181230696 0x1c7c25f82270012 0x5c2d086330e92)) (q (w 0x1684150863284bf 0x12fc3a1825f002e 0xe2411687ec84f3 0x4bc34b422d84f2) (w 0x9e4116887d0fda 0x36fa116c017044e 0x4641e2809d02d2 0x7cc0388387127e))) (q (q (w 0xe9c46a893e84f3 0x9e42a186470016 0x88411a8a751432 0x17e42d485f10be6) (w 0xedc0f983db15aa 0x111c128878d0f3e 0x63c09880c50496 0x1d2c35782270012)) (q (w 0x168431987490e3e 0x5c53684bf0e86 0x25246188c6a8263 0x9462d086330e82) (w 0x1534270812f0995 0xa141ed8cb2850b 0x8b409882510a9a 0x4c612f8017044e)))))) (q (q (q (q (q (w 0x82e16c842f0415 0x22b468c81050995 0x1dfa116c7a509c2 0x8d453a827900c6) (w 0x16a42f885f30442 0x8b41ed8ad50bf2 0x18e0c787a50012 0x2c945e584791235)) (q (w 0xf1c266422d8b42 0x42c0c88025045a 0x34646838105020e 0x1bac34c84e1115a) (w 0x31a43d287410e92 0x14542d086330e96 0x9245d58610845b 0xe9c0d680ae84a3))) (q (q (w 0x286412882c50f52 0x17642f986470442 0x2b542fc85a9077a 0x150c005822d07b6) (w 0x21c41b980630a92 0x1b7411380090416 0x1d1c39c86af0d32 0x1d0c3a08949049e)) (q (w 0x1d2c33d8855097e 0x29b43e285a10c66 0x97c63487a511d2 0x17e2031c131002e) (w 0x199c142820b8f0a 0x1f8c2a682cf025e 0x23a453687c500c6 0x97c11380090262)))) (q (q (q (w 0xf6567803c80c7 0xc68b88250031 0x17c36e867b0cda 0x2c443a581070216) (w 0x17e0dd863318c2 0xf2083c0631215 0x239447c8227184e 0x21e201ec063002e)) (q (w 0xf6031803d191e 0x4c61678c8f0ccd 0xf6031803d0fd2 0x1f2c4a1878306d5) (w 0x2394083803d18e6 0x24cc01ec01700c6 0x2c3c362839480c7 0xb640dc8d1718c2))) (q (q (w 0x1d2c33d86990dba 0x21f2083c5a10c66 0x1f6c4808107150e 0x5c01e87af1142) (w 0xc243cf410780c6 0xebc22a8ad1082e 0x186c3b48337015a 0xd641aa88250372)) (q (w 0x25e4641824f125e 0x248c37587391b0e 0xcbc36e867b1292 0x1d2c3a087490e8e) (w 0xb640c785a10c66 0x248c43b422d8682 0xe24319822d0e82 0x5c2d0803d0a72))))) (q (q (q (q (w 0xea083c10700c6 0x14e4113822d877e 0x41e0838063007a 0xf429c805b044d) (w 0x24743c7405b820e 0x18cc3a5867b16ce 0x16841c483410472 0x89c02d822d002e)) (q (w 0x41c031803d0a72 0x5c2ba8ace80b7 0x31cc6c68322820f 0x18c319874b0cf6) (w 0x14e402d890b020e 0xf6113803d0aa2 0x16e2808d970e81 0x293c162847516b5))) (q (q (w 0x2864063809d1bba 0x32145e18d510446 0x22ac3be85a9069e 0xc4c3f0824b168a) (w 0x1c7c469800906e6 0x1f0c0f785010e92 0x233c02d886f14da 0x5c31585a10c66)) (q (w 0x16e01e8227087e 0x1e8c07a8c6b087d 0x18cc3a0894900b6 0x5c31585a1119e) (w 0x28c371405b807a 0x12ac19680870da2 0x115401c83091156 0x185419b83af015a)))) (q (q (w 0x24bc1ac8355104a 0x1ce40f88d871906 0x1b7433d89230dd6 0x1d243a3832f082a) (w 0x18cc536874b0e82 0xb6446988890b42 0x9b4437843f0682 0xf400b862b00b6)) (w 0x2c6c0f44063831e 0x301460084750c2a 0xad8b42 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994134176776196),(3,58336316040571102230388767),(4,163),(5,14631420108),(6,8486502191234996043923),(7,633898146196754211055391187097),(8,119860593524871),(9,77379997225455333127299232),(10,77380144799411770893017245),(11,17113751592),(12,8194393093405153348624284020711456),(13,10920940892388331790341),(14,127008023060520),(15,9445746394416597434524),(17,631421964108098477984668860548),(18,15385147559110341468186),(19,7933005263191407755399),(22,1062977067019214981),(23,66800826099900788803485832),(25,13423386765),(26,7969880750134456926341),(27,1013427576855535702),(29,8523409190180357341248),(30,9408920459708061098037),(31,52),(33,40047557370791709653648865206589251704),(34,1013416027151532104),(38,77077876451004020375658536),(39,9408879926766961360936),(40,77077913371525312981508258),(41,127008022667304),(45,77077876446460835040763957),(47,164714279970289145548658712388655036702740),(48,153825243599987664419887988331581316194313),(49,631421961229969502187182006303),(50,10330505473189151449105),(53,89464975227459293654884359),(55,79723788034088),(56,999917328266305673),(57,84121834545192),(59,12544348973407935045657),(61,79723788017704),(63,84122438541352),(65,110510113595432),(66,84122371432488),(68,12544200348021551439909),(69,110511187370024),(70,933438829734447711351652737049),(71,7379346223155702169641),(72,7379382251952721133609),(73,9408924972106533511208),(74,309511307094160942554939645977),(75,36572699452641923228180500),(79,7121222422059109458053),(83,59243748473242993550229637),(84,9408924968811555791005),(86,18481166918111683768112470664260806561673089490463156567810089),(87,983009019136208714960300400665),(94,8523359642336978264207),(96,89464975092337560468635655),(98,13909408034862441865241),(101,12987016787981033013279),(103,130869171668525777130995720),(104,58337681405931764069900433),(110,68010194889103605864071327),(111,15436079224),(112,65289410679057909577621640),(113,455610297282771298690152841336),(116,4462645154196358469107155039518856),(119,119998431797099967476572166),(121,106114751766568),(125,99135754568062822179741766),(129,633902376256387104909458383001),(132,1085473625686139033),(135,3925312291963820732886496538083335138504343577),(136,419245490041708581165140276767419340677126),(137,4503165397588498816952375146741880),(139,968358042658701432),(140,9798992004),(146,9408924972110090608680),(149,1040442025512673415),(150,8523364123394603802664),(152,9408920464662172262553),(154,42374030983496678358882164309183963189),(161,77077876473526418639364136),(162,84122438516868),(164,40047699399662088456365676800978854024),(166,7969700589106730508421),(171,58337681405931762861875240),(173,1148535560240545856),(174,13577312601638340780073),(179,9408879931166014300310),(180,986394433817002141),(181,968376734893375635),(182,1085486271211053192),(183,633902377990588218918304964754),(185,1148540514956050552),(187,37782068079683264107937804),(188,67102393467518591308046478),(189,13577312602189103489072),(190,631411082262823192958776557713),(191,54504352009753509686708428981869551624),(192,972895729965310105),(195,4462640200925449885942090529144952),(197,9408924968810817503391),(207,140202833830081),(209,1148550411634614431),(211,631421964071209484638166966429),(213,5172611205551648164983526244163708),(218,62870525909568882736169000),(226,5756068766318582046773),(240,1697962623104720980),(245,9408852908468268966047),(252,140200685805715),(257,548888),(258,72544293924466170686316692),(259,1013428127148531847),(260,126458199482470),(261,42373828151973001606650311665270366358),(265,981896879624298639),(266,12987016787981569875985),(267,34155733486841470478614545),(268,11611185192),(269,11074052136),(271,94569074032681),(275,9408920467954398306357),(276,732949363142068955020605325318),(277,5192928280801130175821903077548072),(279,15503515688),(280,99136086636484343516962823),(281,69821812514896399675121796),(283,1035923583015108649),(284,105565532651561),(291,477898356109135971996419629198),(293,20771641885507841358010209138328805407),(294,8892235973166648926343),(295,186922681524277),(297,101716033871912),(298,77077212197062438848536726),(299,7932847639952155000872),(300,1085494518890553545),(301,8560118009300832780328),(302,8855234388183684874281),(304,8560118009300832550952),(305,8560118009300698333224),(306,1432213955031851038),(307,38085074315869460088864812),(309,1148550411231879358),(310,123709421002873),(311,262470492369558262365773406226),(312,1148550411634614487),(313,42374010713468591236979417093491630225),(314,8302007711854551572616),(315,33853944744784538091667500),(317,102266259734690),(319,7231862353554964619397),(320,9445818460806594298020),(321,114859759342582636816474144),(324,8117414155484079988869),(325,37782510914157413711216669),(326,118210453504159),(329,9408924968811555553442),(330,8744801627218558124072),(332,347126565948489607312379181744544604627080),(333,77077876473537961296912534),(338,32040297616812779986280454),(341,34154552751087973879250964),(342,38085258972461381533925406),(344,1040449724912705683),(345,105016045478050),(347,1144046262788145329),(348,8486470648991214256169),(349,4503239674595318867594980774559892),(350,9372026984761090752713),(351,8301967182756440096913),(352,15385287187191531479093),(353,131402243891334),(358,4178683994522777218633010605260934),(359,140754602877087),(362,1148550411231879231),(368,277330607695589446404865884176),(369,106114751782952),(370,1085469776657268776),(372,126458870571104),(373,1085469776657268881),(374,97318390079528),(375,132503030833192),(376,106114751537192),(380,132504104607784),(381,16175145000),(382,132503030603816),(384,126033911301106454944661576),(385,8855301943827497320489),(386,12987070831177366765599),(390,9408920467960707154079),(391,77380661380305078199910573),(392,7707947071653752940025418695811197),(393,140200685854873),(396,1661845856363642888),(397,1531274456545533971),(402,12953526312),(404,12416393256),(405,1013432526134935672),(411,34714767393885434938667962935482419152891448508460),(412,11806479192865621934111),(418,1878051627853062169),(424,12685009052),(427,1012731670886960647221872500768),(429,48060594305458320926867576),(431,32038895686787773401235486),(432,1013431426824650909),(433,106115690905630),(434,12986944727088862855199),(435,38085074311363110877102110),(436,106115490078874),(437,206716306792489),(438,77379554490087314904653977),(439,106115691282594),(442,869299742987010207),(443,12986944728738264948768),(446,8523364141537082015808),(447,1148522919883980959),(448,1148538315932745878),(451,122060220711059),(457,34154847921514998585786385),(460,1148535560844738624),(462,127558852731015),(463,9408744788538684547112),(469,111225787599515054718165033),(470,1878069770600489020),(471,309519165997544756919495245870),(472,33853944704252141176717328),(473,64986884040220276046405672),(477,8892344059559383679133),(481,119860593467525),(484,31435650370187261385113608),(488,47834460495901),(490,9445746396616157946057),(491,968387732828315801),(492,9408879922918737567889),(494,7933005261542140084264),(497,8302007728900203028615),(499,4706091021030469692809834766024744),(500,1035941177416278150),(501,12986944727638216351775),(503,8302025743298309906577),(504,15436791928),(505,1878109354898235477),(506,106389051217816168805171209),(512,99135754491495030840303621),(513,14362280039),(516,77380661380287484738642065),(518,8892402629996791210129),(519,36271943845362649188794388),(520,68727530594397),(522,117658214146076),(523,68010268698601747129802897),(526,15053020595190753755202),(528,42374010713468589207648398008741036152),(529,8301958157964865118341),(530,106115221520534),(531,65288783381669163501232241),(533,4464580475937247068192),(534,77077323035185857238147225),(535,11363487112520941248532),(536,1015895),(539,1585320401457225760),(542,631417430082827563817789292664),(543,1753212),(544,123709689569481),(546,8053858397),(549,7564070381167729320071),(550,9445818456958035165357),(552,8302025743298712903840),(556,71334740861516989435453585),(559,1022572628404580881875769827342),(560,67707778565886061436469312),(561,106390084321065885277790281),(562,76775645023134608787054738),(564,631421964071191471888857800857),(565,11843278113668143300616),(566,126457260597391),(567,3925101313739088668212658934113614508121653279),(568,9445881507353758081184),(569,7674561691126296838279),(573,117652106747957),(574,3568263527607189246879915393821370851401130001),(576,72846562322402519974977681),(583,2535578531065224425210870703341584),(585,571978774640066163614113071121),(591,77380144799411771899355281),(601,126035128763687424691183637),(612,9408924972110761820336),(615,67103316020892859875917896),(627,774710406245769366),(629,1932095923363209242),(632,37783101313542317509124113),(633,123709756268701),(636,8892375584755567099944),(638,557139516568425717738950090902),(639,12986944723789791436832),(641,84627943648315083336130577),(649,15385147554160794050585),(660,13909408028264029921305),(661,2150173131189928875084353894891550),(662,93393689024843901089357865),(663,2555846082063747991168796903096350),(666,1013416029835952156),(671,111225344864155832655675433),(675,4169401061503622676497),(679,77077581330131986209357958),(683,9371648620261259255829),(694,8892375598502147031173),(696,77379554458553868021375096),(703,9408771827179080376470),(704,118210453356703),(705,70123748632701355893891097),(708,68010194902618253036880031),(716,1013420427614298152),(725,15638257704),(726,37782510945678763281874961),(727,132506789404712),(728,128108608430120),(730,15638011944),(731,127558852591656),(732,132506789158952),(733,4575283464424686731308),(734,532374972757682964120619630737),(735,38085258954455229361668140),(736,140203907670214),(737,77380144799410671112659097),(740,233104854450236),(741,72846488364282292471103628),(742,7969961819876021706887),(747,131957301805228),(750,569498361864651289676554444853),(754,8191322748760469250202),(756,132506655056079),(759,963883583378350223),(763,77380144655278989489971345),(765,1144046262788145326),(768,9372026980363044241609),(770,67101729398243836627697809),(771,15034138720),(778,14362476560),(779,1148550411768545457),(780,15503769640),(782,112163609419913),(785,1008893188150665249),(798,309519165960660268824102510624),(799,563009332753899549),(800,77077913344508114605678737),(804,1008924524164948001),(805,8892344071655152361618),(806,9408879931714629525670),(808,53198639737299335484858408),(820,8855405539813737365657),(821,279803768797938281253037219872),(822,1787965337157812228),(823,563000535318700052),(824,14352044306644888551455),(825,1842008532686258180),(826,15385147560759206092853),(827,229252201357332),(829,3547445),(832,1008893187613794337),(833,81304430810679363213336642),(834,3481873),(835,711652312061845537),(836,34155733486841473699938324),(837,109959283499049),(841,2629913),(844,3547417),(845,3547421),(846,3318049),(847,65289632116546338221596805),(850,569517707998534876020811677844),(851,3252519),(853,3449129),(854,3481897),(855,3547433),(856,14352044320389790793794),(857,229256563695693),(858,1783483730447679532),(859,14942340130748496445506),(860,1819512527466643500),(861,9408924968811555791001),(862,1860038329325281306),(864,14020088499305101885472),(865,154485410668564),(869,1148536115768320153),(871,9408924972110560370847),(872,1148541615004549206),(873,38387453479834795660148768),(878,3547457),(879,29319845655362830996938769),(880,11363464594522804396052),(881,515045321926098099812703469702),(883,13614165544744260255752),(884,3481929),(885,3514697),(886,12101573059248096878609),(888,3219821),(889,14610298737421724516418),(890,11363577191111498047513),(892,9408924968811891384480),(893,68010268698602296885616785),(896,12580972226334580670496),(897,8227684756621554352148),(899,3514709),(901,279805582297442755326731616278),(902,87421711712403),(904,12544222867120810532889),(905,1148544913472086175),(906,1143994578694602878),(911,3514721),(912,131951194325124),(914,4132561606655657492524),(915,32070850690196588342734580315711086673),(917,84632186611108023470596116),(918,67798335410198960808242130852264820780),(920,65289927223913072338960408),(921,633902377990565719615758114961),(922,314470926191642825358326612016),(924,3481969),(925,8264848494286016135264),(927,72845344517507293060857896),(929,876630),(930,77378373745326614956474513),(934,981902380337037433),(937,229256563753020),(938,119860593524856),(943,8892253987565024190600),(944,8892344072204908036229),(949,314474553079813667132507963450),(950,9445818464106874413261),(951,8855324468973130686596),(952,1878069768452743188),(953,72846082459334432886194312),(955,3136239255646682480669),(956,36573843402994766131363865),(968,38387564200849226951163935),(969,7932847633355085234216),(971,563000535318700068),(973,9408852893621774688409),(974,84122774044792),(986,4612194975767178092576),(987,67103315863271821324558481),(988,7674624745369370665000),(991,77380661375804778315612350),(996,119688268305299409180672066),(1001,68010268680581851062206621),(1002,631421964071191470239590359193),(1011,65974254641173),(1017,114852565035850290759737397),(1018,905298849701363728),(1019,106389641527147772424486943),(1020,3579091739247865626644),(1022,1148519071593283734),(1023,140203236270120),(1024,4464580475937247166496),(1025,1085491219013312552),(1026,1013428126947205273),(1027,7674638256168252833927),(1028,7379382258549992243241),(1029,15436021847),(1030,980482667179540403122501918786),(1031,1884247),(1032,8560118009300832526376),(1033,9408924968811555397777),(1034,65289927187891973445066884),(1035,1387177408666705956),(1037,4464580475937247166512),(1038,76775645027646452670972054),(1040,65288783381669163635449896),(1041,77380144655263594448134297),(1042,14610298723676822274079),(1044,1148524018120319016),(1045,139653412757606),(1047,36889930966756450204000665196936855672),(1048,569512871704852527901645709457),(1049,10330613552982870097937),(1052,9408924968260322926688),(1053,1148550409083650169),(1054,633893309312767016789217656989),(1061,4612122914324513988633),(1062,37782510914135971355328529),(1063,12986944727638752878617),(1064,901323111426985699059974897684),(1065,1265562078530674713),(1066,1387177408666705940),(1067,131955757621360),(1069,1148538315999994006),(1070,77380624270589716464893976),(1072,15436791929),(1073,1265580219130355732),(1074,84634179003629902831468552),(1089,257506036793989630105254789128),(1091,77380144799411770624311449),(1095,77380144655275689210273949),(1097,2398346974700163596320),(1098,11806425149670295044137),(1099,36574175444402937182822425),(1101,869296994543485073),(1103,80273342496888),(1112,4612172460519162552345),(1113,72543150154257864512987270),(1122,1711436585461522509),(1137,140203907670182),(1142,4612172453920750608409),(1143,140754602934465),(1151,9408920464662642294974),(1153,77077544405119190617800863),(1155,140203907670055),(1162,34155733486817281222803473),(1163,6383316631413488566420),(1165,262470492295739760873408970758),(1168,3383639),(1169,3416445),(1170,4612122919274464018492),(1171,131401304367238),(1172,544759509646406076895413289100),(1173,628921298135198623602299019284),(1174,3383679),(1175,1711436583985127484),(1177,140202833797273),(1178,69822402833224756651860118),(1179,140203706269855),(1180,123709958054041),(1181,833250051756654632),(1182,77077101530108795473338518),(1186,1153061708514517182),(1187,1148550411634614491),(1188,3416405),(1191,13577312602188096593959),(1195,29319919527907518755242016),(1196,4685909887870908629023),(1198,163281033789460),(1199,1040450275608436886),(1200,1040423332942479480),(1201,3449173),(1202,123709487833241),(1203,140202833617055),(1205,67101249760377172994998414),(1206,12987016787981436035104),(1207,262470492037476332793191841836),(1209,7933005284632488460420),(1210,77077913200372032856121497),(1212,11806425149670160670752),(1213,38385793119739176460476436),(1214,17046634583),(1216,132504910110884),(1217,3416373),(1218,2213847997219260776468),(1220,382843355278901268),(1223,140200551743650),(1225,1013431426018943109),(1227,21542936680),(1230,999920078253432979),(1231,60755311558116503454924933),(1232,905307647540011128),(1234,3121461),(1235,1148536115969646745),(1236,563000534983155732),(1237,563003283292266516),(1238,563003283292266521),(1239,855787295844065437),(1241,4612100382582011887636),(1242,176475643224084),(1243,64987179116064012466552977),(1245,8892402627796425637969),(1246,3121473),(1247,209460992057380),(1250,12987079838376688607257),(1251,77380144799411770892738717),(1254,3449161),(1255,257520848017045989606123896840),(1256,257520848090832965900962103304),(1257,208923115102268),(1258,4612122918174146920480),(1261,3579091735397427044381),(1262,169335864074260),(1264,29319919527907518889558048),(1266,563009333223923732),(1267,2398355985748044546068),(1270,4612122919274463854624),(1272,67103463518287554891948182),(1273,4612172442924828983328),(1274,17047404665),(1275,517249969199440316075822910370519823327278),(1279,4612100396326712680473),(1282,9372026980913873535142),(1283,208919893876828),(1286,99136086609449551411879961),(1287,77077101530108245583274134),(1288,1387155418031357977),(1290,229254349103124),(1292,869298643609600157),(1293,8486502191785355886792),(1294,279807698175895012607363776544),(1295,279807093712985204193264795680),(1296,1148538865956675741),(1297,18135842811238431282331656),(1299,186930197864468),(1300,154487558414356),(1303,257506036793998641153001570312),(1305,176480005619772),(1306,4612100385331260817440),(1307,15436030036),(1312,10330415394599735599109),(1313,62870636653085369849487502),(1314,72845455256526777952116878),(1315,169335864131637),(1318,65289410570969868984828037),(1320,563000536660877341),(1321,37782510954696408232853535),(1323,186926976696405),(1324,37782510954696407897071645),(1326,1711436585461260333),(1328,66498004403236016451911820),(1330,113260906021007),(1331,11806353092076122742801),(1332,9445746397715198877729),(1334,68725181423645),(1335,9445881510652964102334),(1338,113260906135695),(1340,89464679944432381115809817),(1344,118761685827731),(1345,118207634505848),(1347,140202833797313),(1349,140754602959007),(1350,27808429941757935089778696),(1352,1035942826683719814),(1354,1085473625552068770),(1359,7969822190145161576581),(1361,1035937873579024425),(1363,127558852092039),(1364,999920078253678749),(1365,67101729398244386517729422),(1366,707149264137011320),(1368,132506654916774),(1369,9408924972108614082722),(1371,15436054649),(1374,7896071240446439505981),(1375,140202632265839),(1377,633883637795502606018277515414),(1379,34156139369260889183625233),(1380,101166613782678),(1381,2080855),(1384,1080987620459790493),(1385,869296994543140880),(1386,130857387614409),(1387,12987079838376621940768),(1389,3579091739247865233428),(1390,633897843965317322347839201425),(1391,13577880060690558484528),(1393,1004420928095117432),(1397,62871559003799854209179781),(1398,1873533183275270192),(1399,12987016787981905797152),(1400,25692072022796618007052313),(1402,12987070831176964505632),(1404,1153061707238965410),(1406,515043811359123902082040602744),(1407,968361341193584760),(1410,67797767502730360792979213779187810336),(1413,1711436584052072507),(1414,8228216236355917185054),(1416,4464580457792821952520),(1417,1004420922860339230),(1419,702630269400293429),(1420,1157494381789184064),(1422,9408924972110560370878),(1423,70125630574459423940616337),(1424,1148550411634532553),(1425,140200551350302),(1428,1697903792789823493),(1429,9408879932265995960510),(1432,4464580475937112850464),(1433,118210252030111),(1434,972895723387936791),(1435,9371815281487770419216),(1437,12751912999),(1445,132506722295983),(1448,8191345248066774179987),(1450,10921224649951181832200),(1451,77077876473537961296912537),(1452,10330559516384881221654),(1454,77380144655278989489987729),(1455,999917878961684551),(1456,1085487370991116408),(1457,1004420922860011550),(1459,140202162454687),(1460,12987070831177568526368),(1461,1044942877569163397),(1462,12987016787981905879119),(1464,8560262140434175893637),(1468,999917878962102407),(1469,72845455265533977341075596),(1473,8560262142083442728969),(1485,37782510954692559136620573),(1487,111225344855152483302244369),(1490,279807698175895011507852148768),(1498,15034196175),(1499,77380144848956865694474416),(1502,10330568523584068886553),(1504,563016480854868028),(1505,1148545463832142025),(1506,1153061708514517214),(1507,172884213875458018691234231915361341915180),(1508,122060287959187),(1513,1387155418836803613),(1515,12544200348022356475909),(1517,77380144848956864352092305),(1519,1387177408263987241),(1521,11806208975237504294929),(1522,72846082666534654589804701),(1524,1040455223410811033),(1525,11363757346092111798297),(1526,17047535737),(1527,10330505479785952755729),(1528,169334790389813),(1536,111225344864159680946511889),(1538,111225344864159681416273961),(1540,72845344589573134576918664),(1543,11141300287),(1544,12987016787981905371153),(1553,27918278760),(1555,127008023060633),(1558,4612122914324849532953),(1561,140203907670209),(1563,1878069770600489028),(1564,206716307120201),(1567,1062977068563013765),(1568,69823398966405338145874054),(1572,1878069770264682541),(1573,131957436235919),(1574,12886450351),(1576,5645361291824506896504),(1577,38386973855492673059938324),(1578,129757942677573),(1579,59243416400319521383055493),(1584,4464580457792821968916),(1586,8302034753246343667857),(1589,1531292599292960788),(1590,12986944727637813633041),(1594,14647012049144898576388),(1595,237502900961340),(1597,549711270910478348705445650567),(1598,111225344855152480013901863),(1599,1153061707239112815),(1601,11806208974137992667153),(1602,140203303690415),(1603,11806353092076257017881),(1605,10330505479785952739345),(1607,140202162528409),(1611,10330316306611035054088),(1616,9371959419221404950654),(1617,4381493223491685054086858595696774),(1618,534845713462651804549718786168),(1619,111229993457177054635630609),(1623,89464347812963213304201221),(1625,122060220711071),(1626,1711436585125765173),(1628,8782540869556344792471200375939080),(1629,1878047777884643353),(1632,4169401060404111065105),(1633,2150098845719447346883892655210500),(1634,1000352269719158943043914375200),(1635,9371648620262064889941),(1638,1143983581094977621),(1642,549697972062271710891632468118),(1644,87421308928120),(1646,72544109348923648565641349),(1649,1013431426018943096),(1650,1013429776952729720),(1651,9408852910118408527992),(1655,65289927088808932613865604),(1658,37782510914131023553019924),(1659,1013431426018943123),(1662,77380144830941916288123055),(1663,1148541615004549240),(1667,4464440851152645595156),(1672,70125999545371894375547016),(1676,84627943648308485461057558),(1677,1040435979876483207),(1678,8191345273908451582099),(1681,869295894696312982),(1682,900799098364567561),(1684,77077323026176458423279769),(1685,67102725648525156399890567),(1686,633902378027517761154866208930),(1687,1002763471934451529142858489922),(1689,4464621008333759127584),(1690,139651399491656),(1694,9372026963314640625769),(1697,9371981927318366920809),(1698,139653010104416),(1701,1711498158917820469),(1704,127558852616327),(1706,14362288212),(1707,2150158270771006118226982751887364),(1708,4178612185840249384178319526789254),(1710,17046642772),(1715,17046634599),(1716,17047535736),(1718,12987079838376689000521),(1720,139648178266136),(1723,12987070831176427577376),(1725,1148545463832207567),(1727,126456723087424),(1733,11806208974137992618001),(1738,77077876509567861988524222),(1740,7637744768020833730696),(1741,381133865048022566926482073413704879431705),(1742,986407080079646870),(1743,96718677764131257546350633),(1744,139652339056761),(1746,89464975092337560468619289),(1747,1013430327178879126),(1748,1697925783357923348),(1752,4612122919273994256444),(1754,1148550410560610463),(1756,122060220735641),(1760,118209849376915),(1762,12986944720490987782175),(1763,14362337400),(1764,17047404664),(1765,17046667385),(1766,139654083846256),(1767,139650862620736),(1774,9408708775685859311769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2507139 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa4405685d9126d 0x2ac6d480e5031a 0x1ce44378ad10e9a 0x27c42d086330e8e) (w 0x335445581a502be 0xe140d4826d017a 0x89c21f8a6d082a 0x15040f280090236)) (q (w 0x18ac03187e100b6 0x7942bf803d002e 0x1f841c2811b00b6 0x2b601e862b00c6) (w 0x16a43e98bc30e99 0x10544f880ad09b2 0x1504113843f14da 0xe1408d805b03ca))) (q (q (w 0xf431580630fc2 0x1d043b8843e80c7 0x18c3d180f50c66 0x18ac02d826d10de) (w 0x215c01e80170b42 0xd946cd403d807a 0xfa02dc96d0196 0x244371403d807a)) (q (w 0x35415a830280c7 0x6e00d8bd6815b 0x39c65c80590cd9 0x1b74643805f104a) (w 0x1d2c34c81d31482 0x17e3bc833d0c66 0x11ba05ec03d1195 0xd0401f41079aee)))) (q (q (q (w 0xf44638d3303cb 0xb3c3ef81c1002e 0x22fc1c480bd0cce 0x2d7c50640bd807a) (w 0x22fc45481e989c2 0x2c1437942238f42 0x164073866d0ce6 0x1a64520813b18c2)) (q (w 0x1c7c18280cb0e96 0x1662d086330e92 0x162073c50515dd 0x290406583051aae) (w 0x1c7c073874b0d32 0x1662d086330e92 0x774111820b0619 0x190c3ef8b63025e))) (q (q (w 0x162065c8c70012 0x26b43e080cb0376 0x1bac46588851186 0x323c3d086330e92) (w 0xf446385a1117e 0x2f4436803f002e 0x2d9c3ef4059807a 0x8e41a089790372)) (q (w 0x24cc3d088cb0712 0xf400b88c700b2 0x18cc3a586dd007e 0xf400b88c70b42) (w 0x2f4543886c817b 0x51202cc059007a 0xa3c0c18c5702be 0x35415a83030522))))) (q (q (q (q (w 0x1646aa40bd81b6 0x371435b403d807a 0x23d202cc36509fe 0x260400540cb9642) (w 0xf406588b881cf 0x1d2438f820300b2 0xd6435c81c10c66 0x4ee218874306aa)) (q (w 0x51600b85a51171 0x10fc09d820b8196 0x4ee01e862911d2 0x83c47481c11125) (w 0x4ec01f8017067a 0x1d044a4824e8277 0x5c474863300be 0x514065843e80bf))) (q (q (w 0xf402f80cb8b36 0xfc00b84310e86 0x36e4236405f8276 0x6a40b3813b8d96) (w 0x1f3c3d7812303b2 0x10fc3218b130fda 0x23a40e68b3082cf 0x32c00b4223867e)) (q (w 0x41418e40cb807a 0x4cc0e98b590472 0x88c3a581670d32 0xd4c06588e90c66) (w 0xfc02f80170712 0x5c2cd820a80bf 0x20ec43e420b807a 0x17e02f8223807a)))) (q (q (q (w 0x1ac39d89b71159 0x241c060406b8072 0x1cec46f89b7115a 0x2f7c088803900d6) (w 0x188c34087c50246 0xe5c12781ad0382 0x1b74357867b1292 0xf4319874b0e82)) (q (w 0x17c1a0801714da 0x1ae25f8743031e 0xd040e085011469 0x89e59088ac831f) (w 0x1ac2cd85a511be 0x17c00b818f007a 0x1ae02f818f0c0e 0x63e1a085011781))) (q (q (w 0x1e9c3f289a71545 0xd0451a422d8b36 0x1a044db87dc84a3 0x1924481878f035a) (w 0xd4c0c785a5045a 0x394616806b0712 0x140412883411352 0x26fa116c05f002e)) (q (w 0x5f40a4863b041a 0x1f84455811b010e 0xf43be87a30f86 0x30b428083410712) (w 0x63c2c885a50c56 0x9440d681d5045a 0xd4c28089a901ca 0x17c1a0801714da)))))) (q (q (q (q (q (w 0x153409d422d80d6 0xd4c59582e88277 0x1ac3f1854d0712 0xfc1168607045a) (w 0x2acc50383a680d7 0x196c0f78822845b 0x94643987a70f8e 0x31aa12fc3ad0e81)) (q (w 0x99c1548245060e 0x1abc12f83470676 0x18cc3a089490e96 0x30cc590886a84cf) (w 0x33d40cd8ada84f3 0x94407a81bb0a02 0x99c2cd85a504f2 0x5c004864314da))) (q (q (w 0xfc25f8743007a 0x190c5868b2a8337 0x2142133c2511866 0x212c45880f5068e) (w 0x1d044a4862904ce 0xf42fe80090c66 0x1b34378850106a6 0x190c035819b04ca)) (q (w 0x21ca132c05f14da 0x169413c87e51b6a 0xf400b82650b36 0xfc02f806b0336) (w 0x1ac01e85fd0732 0x66e41c887080bf 0x17e01e806b00be 0x1c92035c43b0e49)))) (q (q (q (w 0x99631d86390a12 0x99e4568b210c0d 0x14e432a85e7156d 0xd4c142c03d0cb2) (w 0x18ea147c43f00be 0x1d2c36e839714d2 0x17a150c7411246 0x992167c03d05aa)) (q (w 0x1d04491803d0bfa 0x7941ac83550c66 0x128c55e82a084cb 0x1f842a0818b138e) (w 0x18ac1a9863304ca 0xe2402f803d0cb2 0x99632c89448317 0x62e14782cf0315))) (q (q (w 0xf42fe82d502b5 0x62e02f818b0c56 0x822147c26b0079 0x5c2cd828f04ca) (w 0x3945304265807a 0x10bc28780a3051f 0x6cc01f8615082a 0xd0c1cb8c83035a)) (q (w 0x5c36e867b087e 0x1b4413685fd02b6 0x196457c85410fc2 0x9940c5827d04d6) (w 0xf41a9805f0c56 0x994319874b0012 0x59a02fc35300be 0xe5464381cd0382))))) (q (q (q (q (w 0xe3c0c5c1e511d2 0x17c319874b0dba 0x18a4595887284d7 0x314128426d84d6) (w 0x29b4319827d8c52 0xfc01e8b1d0012 0x88c01e826d1072 0x884060426d84d6)) (q (w 0xfac39688e30ce6 0x18a4439837d0036 0x248c38f87990636 0x1d2406286af1292) (w 0xfc319874b0e82 0x21c44338b0d0a02 0xf42fe80170c86 0x9ac111862b0e86))) (q (q (w 0x150c2a4800b0866 0x2413e401b84da 0x3063198a6d007a 0x1c7c2ac81ad045a) (w 0x18cc3a087491246 0xf432d85150012 0x6c41c803f0a02 0xf4135822304da)) (q (w 0xe540e08b228037 0x17c319874b0dba 0x21f2062c01b11d2 0x31600d80c506e6) (w 0x1d2c36e81e5071d 0x22412241e58c66 0x35fc471825f0442 0x1d2c3578501007a)))) (q (q (q (w 0x5c31987411292 0x8b602e891a8113 0x66c01f83730111 0x17c01e80c503ca) (w 0xe140c5401b8036 0xe540e087e1071e 0x233c01e85fd02b6 0x6c319874b0dba)) (q (w 0xfa00dc62b00be 0x1d2c36e838f067a 0x22600d805f0c66 0x1d0411185011891) (w 0x66c01e40c58c66 0x62c062803e8317 0x1eba00dc01b0112 0x2f8c0dc87891026))) (q (q (w 0xa144cb83951646 0x5c00d805f007a 0xd0440d4089887e 0x17c0f28088818b) (w 0x19542f38d7e8113 0xf454385390cb2 0x17f4044815b0317 0x79601e801b0c56)) (q (w 0xf413883731afd 0xdcc0448d7e848b 0x2240ad827103ca 0x6c315803d0bfa) (w 0x19d41a08aec8037 0x237c02f80cb0113 0xfc00b801b0b36 0xf459081448197))))))) (q (q (q (q (q (q (w 0x89c044803e828b 0x169402f80cb028a 0x32e01e80170036 0x10fa0f2cb211171) (w 0x1b5431588cf0cea 0xfc02f847b071e 0x21343c0405f8196 0x3d442583350bee)) (q (w 0x82c53687c704a2 0x21cc32d8373007e 0x24321846104f2 0x16942cd803d0bfa) (w 0xf42fe8399002e 0x17e00d805f0197 0x464100807d0ec1 0xe145bc8bc90c96))) (q (q (w 0x2a42698471008a 0x17f41048aa30a72 0x196400b85a50b36 0x17c00d8265007a) (w 0x22ac2208d2c808b 0x1142f38271128e 0x5c2d285910012 0x18ac132803d0cb2)) (q (w 0x1ae200dc05f0036 0x59a022c35500b2 0x1d0c32183670dea 0x135c651841880bf) (w 0x16cc04384ad0246 0x2bc01c88b90f5e 0x17c4128111008a 0xe341c587cf0f12)))) (q (q (q (w 0xb1c16b87430012 0x1d2438f869905a2 0x1d044a48bd3049e 0x2c4201cc74b0cf6) (w 0x1640b380f500d2 0x1c7c31587430032 0x25245e9824f0e92 0x18cc3a5867b0e82)) (q (w 0x74c0b34045802e 0x16f458f405f8382 0x2c2c03540af8246 0x248c28087f3186e) (w 0x7b409d81a880d7 0xba2088c54d0246 0xb4416385fd00d6 0x6209dc6330e82))) (q (q (w 0x1d2438f81c100b2 0x18cc3a08949049e 0xf409d8ab68033 0x4ee01f80170036) (w 0xfa0b3c33b0c75 0x66c09d82230182 0x1f1a060c03d0276 0x2be53685dd015e)) (q (w 0x1acc58587250c6d 0xfa09dc5011246 0x12b447a8861015e 0x32c46f82d70f02) (w 0x3042c8859b1546 0x6c01e80170012 0xe61a98038815f 0x64591805f0089))))) (q (q (q (q (w 0x79401f8bd30072 0x1d0c057801b007a 0x18cc3a5867b0c56 0x88c474843f002e) (w 0x18cc09d87408033 0x2a01cc2c705a2 0x14542a185551376 0x1146198b2a808b)) (q (w 0x169c2f487490e3e 0xb1405785e70a02 0x8b2022c03d0036 0x15541ff83f90a36) (w 0x1f6430f83eb08ea 0x30cc13c83850ba2 0x1c7c18d8045131e 0x1d043a489490dd6))) (q (q (w 0x179c16280090c66 0xe40ad87430a02 0x17f400b801b0032 0x17041e385a70c56) (w 0xe601f803d015e 0x8ec02e88171985 0x1dc407584b307fa 0x89c1e383411652)) (q (w 0x238444685c1007e 0x15f432185fd08c2 0x1bac3a5867b0e82 0x18cc00c801b0e92) (w 0xe446780af007a 0x10fa00cc0170c56 0x640578039828a 0xfc2808796808b)))) (q (q (q (w 0x5c00d8019047a 0x99c00c80cb008a 0x5c05780190b4a 0x19040e24019807a) (w 0x11629c87890356 0x13d4160850d06c1 0x1964162830f008a 0xa4c00d801705ae)) (q (w 0x1160048019007a 0xf402286bb0269 0xfc31987410032 0x10fc00c803d04e2) (w 0x166c01c88f4808b 0xe600b8223008a 0x284403899300c5 0x12bc0fa849f0622))) (q (q (w 0x18a43c087c71026 0xf432c82c5061e 0x248c29c801b05ae 0x5c00c86330e82) (w 0xa4c226803914da 0x196400d82c50012 0xe601f8019007a 0xe401e82710031)) (q (w 0x22bc22682928073 0xe42cd85a504e2 0x6c16280170012 0xe601e80190cb2) (w 0x12bc16284c910c2 0x5c16b80390c2a 0x6e01e80190036 0x17f40ad82450315)))))) (q (q (q (q (q (w 0xf400c801b0c56 0x46200dca370033 0x2d40af80db00f2 0x69405584a705d6) (w 0x5f412a81a90c0a 0x5f201cc1db0236 0xd5423740458236 0x2d9c01c823880bf)) (q (w 0x22a4282805f0fbe 0xd4c1638b210c76 0x2414188011662 0x1d0449188851186) (w 0x299c3bd838903c2 0x1d2438f88cb0682 0x1b7445f803d0036 0x6400b86330e96))) (q (q (w 0x1e841c2803880bf 0x17c0e081d30fbe 0x241a08a670ef6 0x1d2c36e81e11196) (w 0x5c45f8633007a 0x22f401f83890032 0x22a202fc62b0032 0x20041ac81071642)) (q (w 0x2d8c0e083390506 0x6c44288c30c86 0x1c7c3a08923007a 0x1b7445f83410e92) (w 0x355400c86330e96 0xfc00c805f1196 0xbdc6a5862080bf 0x2a031c5e715f2)))) (q (q (q (w 0x18c29e80af8eda 0xd04641877b095e 0x248c3a586dd0cb2 0x179c00b86330e82) (w 0x232c0d187df128e 0x2401e805f0036 0x355202fc03f0032 0x1694454803d1642)) (q (w 0x5c02f859b1182 0x251c05740178032 0x21b202fc5e70cb2 0x6c00c80171866) (w 0x1ec3904017807a 0x86c131401980de 0x1cfa00dc0830b6a 0x3c463a40638146))) (q (q (w 0x1afc16f8c8b17de 0xe5c14188250ce2 0xd6436e86991246 0x18cc400874b0e82) (w 0x2fb203dc1b90682 0x2be0298083802e 0x35c2060ccc71199 0x1c52057c017015e)) (q (w 0x3732065c0fd01fe 0x2bd448940f1802e 0x36610980d8820f 0xfd2083c477020d) (w 0x12e427b84bb0a5e 0x12fc482808d020e 0x1d044a4824f002e 0x1d2438f84ff01ea))))) (q (q (q (q (w 0x18cc07a8b110c4e 0x76c60480d8811b 0x2bc0468d5c81b3 0x23600b8d35002e) (w 0x302406c849b0015 0xbc41d9410785fa 0x189c3f7887f0f16 0x2bc0dd81d303a2)) (q (w 0x23600b808d035a 0x2be3e88a6d1225 0x35740468627002e 0x14c3d8408d802e) (w 0x15ea09ac0171a86 0x174410c85cb0066 0x4ee12b825a8067 0x4d604686270269))) (q (q (w 0x4d400b8c2d1b95 0x13e41ce813a826b 0x8bc09dc32505f2 0x5c6a1887f1a7a) (w 0x23409a86270b22 0x4d610d857a811b 0x2340a2c0171ab9 0x30141568d9e811b)) (q (w 0xc9c0f487b082fb 0x5f443f83631586 0x14543f781ad025e 0xeac0b3824b0abe) (w 0x244c330850108c6 0x248c3a586dd0aa2 0x1d2438f86eb0e82 0x23431987470e72)))) (q (q (q (w 0x243424284bf0e86 0x189c00480171176 0x3042ab8a1482cf 0x18cc0b386270e82) (w 0x152c5554167802e 0x4bc24d80bb148a 0x244a0bec00903b6 0x2d520c5c017031e)) (q (w 0x1c540a88dc100aa 0x15ec1ce820d0196 0x348c2d385d1187e 0x217458c83f30106) (w 0x4cc09181ef064e 0x18cc3a0874b0d5e 0x62c43f81710bfa 0x2400b808d02ce))) (q (q (w 0x3d463589128197 0x252400b80cb0f62 0x1072065c6330e82 0x146423f855306ae) (w 0xfe411683fe82cf 0x62c1e384d08317 0x48c28a851902ce 0x32e31380ca82cf)) (q (w 0x2ba0c7c0171a69 0x2be00b80cb0c4e 0xca43d640cb828a 0x2841bf882e828b) (w 0x25620cdc009013a 0x26da0d5c2d9090a 0xd044bd41c583da 0x140c3498d8a83a7)))))))) (q (q (q (q (q (q (q (w 0x796361850283c3 0x9ec1bf80b902f1 0x240ed825514c2 0x1264252800a82f3) (w 0x7a61ae8af083b7 0x7d61ed8a8108c9 0x8061ca86930e55 0x6d441883870031)) (q (w 0x6600487b705da 0x10c0be83e91965 0x77c29d812f07de 0x37625480dc8087) (w 0x1dcc2d3802d0121 0x28402185d1016a 0x12bc3db8a4505ee 0x37445b81e10f0e))) (q (q (w 0x239c27a853b03be 0xd0446487ad088a 0x241c48239121e 0x190c3d680f51256) (w 0xb648788c90682 0x10e3c384f319c9 0x15cc2b888b703c2 0x243c1a0853b03be)) (q (w 0x8041ea860083c3 0x1fac6b4868706ba 0x242433182d903c2 0x239c1c484f5005a) (w 0x1eb446480f5088a 0x1bc08c402d8c86 0x1edc00681b50f72 0x14ec257800902fa)))) (q (q (q (w 0x7943c3400d83be 0x1be45b834101ea 0x239c0ef80dd001a 0x243c01684f5088a) (w 0x123a006c7ad1192 0x1d8c1fd864508ae 0x31541a08cbb0dca 0xd4c14f861f0bb2)) (q (w 0xf1c0af8b330312 0x134412b80550232 0x8bc0da87b90142 0x227447e812f0f6e) (w 0x12bc06488b70a76 0x3409685af05fa 0x239c0ef80dd00de 0x243c2fe84f5088a))) (q (q (w 0x2401687ad1192 0x190c3d680f51256 0x3648788c90682 0x15cc45b83930085) (w 0x13d429d81df0ae2 0x232407a844511ce 0x242448783410f5a 0x190c1c4800d0cc6)) (q (w 0x1fac34381e8801b 0x23244878341001a 0x271c005400d8f5a 0xb60ef86f90cb2) (w 0x24441c4823916cd 0x339400c4043801a 0x3d445b83930f0e 0xd0448481df0f5a))))) (q (q (q (q (w 0x14e4279802d121e 0xf0c4e984528033 0x15ea037c00b15fe 0x5e410c85d5144e) (w 0x19ec383875d00de 0x2c0518beb0d92 0x1e1c2d58ce51af6 0x3d41c480190726)) (q (w 0x77c2c488b70682 0x13cc016890f1212 0x13d402187ad0a72 0x239c00689111192) (w 0x144c4874019888a 0x19043c385030d22 0x1eb405488b70a72 0x242407a840e805b))) (q (q (w 0x4dc030813c8087 0x1b543488391072e 0x227447e88b70ee2 0x1861a087ad01ea) (w 0x17142da83c10269 0x2f243c3889f09e2 0x184269841716f2 0xb44848043121e)) (q (w 0x14e400c87eb0d0e 0x1eb4464800d1222 0x3622288e709ea 0x51c063826914c1) (w 0x28c604880701ae 0xbdc14781d28033 0x3292016c389058a 0x28c01688070032)))) (q (q (q (w 0x6648787eb0712 0x2b542d38aa7011d 0x18b42ec815311e6 0xb5c4f386d301ca) (w 0x45c00c8787037a 0x244421184a306ba 0x145429b85390656 0x243c1a089650fd6)) (q (w 0x6649c84d503e2 0x1e4a016c08500c5 0x54c0aa807304a6 0x1e1c0de89e701ca) (w 0x108c1ae8117005a 0x135429c832b1222 0x24e41a087eb03e2 0x344b2890f0032))) (q (q (w 0xb627a844511ce 0x135427a866315b9 0x111447385390712 0x23a021c02d001a) (w 0x124c0a9858f008e 0x15c42ff80e5116e 0x243c33189f303a6 0x1b4c2ec85db11e6)) (q (w 0x14540f884d50712 0x45c29c891106ba 0x1fac0de832b0846 0x1114473800d12ca) (w 0x2424021878705ba 0x51440a402d805a 0x108c01680438266 0x25940f884d50656)))))) (q (q (q (q (q (w 0x24e422288e7001a 0x3622288e7001a 0x5140918a9f0085 0x142c464402d8266) (w 0x11e3e68043921e 0x7ec410400d801a 0x11b454880d480c3 0x1be1a386e080c7)) (q (w 0x20ba039cccd1199 0x2a6050837515c6 0xeca06ec1690ea9 0x34ac659411783ba) (w 0x4d622288e6825b 0x162c12d83e1056d 0x23cc2d5822f0b6e 0x2444192821b0c5a))) (q (q (w 0x20720a2c00d10f6 0x18b447985ab045e 0x244419281451506 0x20420a2c00d10f6) (w 0x162c1f08119056e 0x8bc2db839d1b82 0x5e61dc840082ab 0x1320aac5ab02a9)) (q (w 0x514023804d8012 0x51609a800d10f6 0x12240db83190c21 0x61a0c4c06905b6) (w 0x2fe1a680bf0202 0x14ac22d86e702f5 0x260c42a896e8203 0x34644418691041e)))) (q (q (q (w 0x5fa0bdc06901ea 0x2f1a0bfc6ad0dd2 0xaa453c41d38bc6 0x1cd439e835f0d5e) (w 0x297442a81d30c22 0x4040bf87590d8e 0x1e1c49382db0912 0x13ec07a889d11fa)) (q (w 0x4062d180690a12 0xd340c3802901d1 0x1edc04e82bf19ca 0x13d425f80050202) (w 0xdc40d4890f0aa2 0x17940b181f7025e 0x243f5800d10f6 0x20bc05f889e800b))) (q (q (w 0x17940d4815f000a 0x13d43f58371025e 0x11c0fb81451212 0x1eb409a800d10f6) (w 0x1a52002c0091192 0x6dc2ec813d02fe 0x1a416d84890312 0x32d40e940bf8b46)) (q (w 0x1a4416986031246 0x1f2463a8d1902f6 0x142427d85e30bc2 0xe6c18e40e98b46) (w 0x8a2014c029031a 0x844353810192ba 0x178407487c90002 0x62d1806901ea))))) (q (q (q (q (w 0x1834074c6350615 0x1a544c1817b8e72 0x61e2d180f50d22 0x1d9c3b2867b02f5) (w 0x1cac0cb81950c8a 0xfb407a81871a32 0x269442a417b8b46 0xb4c305896f13ee)) (q (w 0x3a430741878596 0x1a4434a89830e72 0x402074c5a301ea 0x34640858c750422) (w 0x1f24353818701d2 0x6000817b08f2 0x23f403485a3000a 0x15f44848145113a))) (q (q (w 0x142427d87ad01ea 0x1802002c90f1192 0x37c00288b708a2 0x244402381f709ea) (w 0x1609a800d10f6 0x1a42d1862d0001 0x13ec07a889d11fa 0x2b5406f40019192)) (q (w 0x445b80e9857a 0x14ec19587eb0866 0x5143d680050a6e 0x244409a890f1212) (w 0x4d4006887b150e 0x2419283ba8003 0x21ec09a8047000b 0x14d2080c001001a)))) (q (q (q (w 0x12a446485770a16 0x197c48784f509a6 0x5ee0b185e4828b 0x8941648c75145d) (w 0xffc1e587c912de 0x1ba4037885502f2 0x1cac34886951306 0x1d540bd87eb036e)) (q (w 0x127c23a84970f0e 0x23f427a801517ca 0x1eb407a8069113a 0x11c464850909f6) (w 0x4042ce890f0cbe 0x21ec0008145116e 0x359a0bcc135001a 0x4d447981790a72))) (q (q (w 0x4641da8c3e82f3 0x13441e38d1d07f6 0x9ec41e85d1062a 0x1a540b486e9152a) (w 0x1cac1dd839d1696 0x1e1c0bd87eb036e 0x2f9424f875508ea 0x169c07a8069002a)) (q (w 0x1eb432f88c90bd2 0x8ca0c3c009116e 0x90c10683330ada 0x6dc39586950d5a) (w 0x2ac41b787870442 0xb1417a8a9505fe 0x17ac31284c51432 0x128c3b685cf0aee))))))) (q (q (q (q (q (q (w 0x14c429d832b0fd6 0x5e42f485a7030e 0x11c0fb88c901ea 0x51445b810100d2) (w 0x21ec3d680010cbe 0x2409a800d09ea 0x11e00387ea8003 0x3e26a865f001d)) (q (w 0x135402181810f99 0x3443d8001026a 0x26427486828003 0x122c143802102ea) (w 0x2e6c4d9869b0906 0x232463b828b02ee 0x23f4000890f0692 0x239c0e38909113a))) (q (q (w 0x363d687cd01da 0x45c09780f31591 0x1a2445b4021864a 0x9cc10b87868087) (w 0x23cc316891101ea 0x1c0c00480011212 0x446480f50086 0x843f581bb1212)) (q (w 0xc943ff81548087 0x239c3d6800d0086 0x3b44d5890e801b 0x10e47387ad0f9a) (w 0xc9432d81250455 0x2b6c46440998012 0x6ec04c89110a4e 0x1f9c00080210fd6)))) (q (q (q (w 0x239c3d6800d0086 0x86616890e801b 0x3443d80439192 0x16a006c8e70f5a) (w 0x243a02dc6910e32 0x155204cc8c914da 0x1c6468c8a0d166a 0x285424286910dca)) (q (w 0x407a88b709c2 0x239c3d688c9001a 0x160456a82368203 0xb9c05d80b50bf6) (w 0x4bc1b883a7048e 0x314a05dc00903e6 0x40405d87eb0376 0x243c330884b066a))) (q (q (w 0x3d448a87871222 0x239c48480011192 0x3443d80990f9a 0x16a414c40bb8f5a) (w 0xc34097807107b6 0x1c60f983790a9a 0x1fac0dd834500b5 0x1f3405d810100e2)) (q (w 0x3d448a87870132 0x23f4000887b1192 0x3447387ad113a 0x10c3d6405b9212) (w 0x2d7202dc8e700b6 0x44d4407186e2 0x40619c8cc48177 0x45e07a8a290e55))))) (q (q (q (q (w 0xac0b085cb04f5 0x2dec40480910306 0x129c05185cf100e 0xae00482ff0ebe) (w 0xac0be8d9d0015 0xcd45148d19020a 0x1fac3c3890f1096 0x45c0d681bb03a2)) (q (w 0x3400088b709c2 0x232407a88e700b6 0x21ec04c87cd0f5a 0x10d429182768057) (w 0x18dc5b4855f15ae 0x25244918723096e 0x2a2048c6910d32 0xbfc3af80db15d6))) (q (q (w 0x4143c38055095a 0x3d45ac8833027a 0x4048800903ba 0x244407a85fd113a) (w 0x24642583471b6a 0x176417082a70c89 0x83410f84810486 0x2604110823700aa)) (q (w 0x2b8c2c080b90ebe 0xdc42f281a10a2a 0x41a286a90ec6 0x24442fe87ad11fa) (w 0x774575824d1b6a 0xbfc57e812702be 0x7443c384ad10f6 0x212c19d83470122)))) (q (q (q (w 0x239c02d800d121e 0x2643e687ad1192 0x1c62015c02b10f6 0x1e1a048c9c5068a) (w 0x196c07a88330812 0xcd4048891110a6 0xac3f5890f1096 0x16c006800110f6)) (q (w 0x1f343d688c911ce 0x1eb446480210132 0x55406f400d91ce 0x3b405d4021864a) (w 0x1f3448783490f5a 0x1e1c6928c968057 0x21ec010891080b7 0x3443d802b009a))) (q (q (w 0x32cc2c28b328043 0x2a600088528123 0x310205cc46d1965 0x226c15a81a9025a) (w 0x17940b083710352 0x2b7c0bf40bb8012 0x122425c87050e72 0x36a08bc5a305b6)) (q (w 0x3394671889f0052 0xafc3db80a1016a 0x2ec1d381170f0e 0x6a40af81630172) (w 0x22dc29d83710bca 0x1daa014c00903ee 0x1d6c32286370d7a 0x12e437f8707125a)))))) (q (q (q (q (q (w 0x1fac0cb81950322 0x1cac68c81050052 0x2424034889d0152 0xcec19a8a6d0f9a) (w 0x1eb407a88b71352 0x3448788c90002 0x2a654389108053 0x21ec010800d0052)) (q (w 0x15ec5b585d68043 0x9ea00dc5b50036 0x2450c40298012 0x2ee004898e816b) (w 0x226a08bc0090e89 0x2455941258012 0x4b6004879a824f 0xdba09ac0090575))) (q (q (w 0x2466a413d8012 0x5d600484e6828b 0x24d20bbc0090c09 0x2408141798012) (w 0x5f6004837e8207 0xaca0c1c00919dd 0x2417541878012 0x686004888e8313)) (q (w 0x1420e3c00912e5 0x2404940518012 0x74600483e68127 0x208a0e9c0091079) (w 0x2417241dd8012 0x79600487fc83c3 0x37a004c0090071 0x24442698bc908ca)))) (q (q (q (w 0x1f340fb85710cba 0x3a201cc00d0132 0x197448880390a6e 0x2643e681f70ae2) (w 0x8643d8021001a 0x201c06b82c30819 0x4f414e829f0073 0x7fc08b83a906e2)) (q (w 0x98a074c65f095e 0x174414b857b0c3a 0x2a3408284250066 0xc9417c880305f6) (w 0x349407680011192 0xc9407487870386 0x8400287cd05f2 0x163d6800d10f6))) (q (q (w 0x1714464863f121d 0x2edc00981f70f9a 0x12a432f82f90b72 0x3443d8021000a) (w 0x24414b8280800b 0x13bc05c80290016 0x6940d483510662 0xdc40388573057e)) (q (w 0x1fac25782ff0a76 0x4140d681af0f0e 0x1a4468c872b00ca 0x197c0008171142a) (w 0x3d4006887b0042 0x143d688b71192 0x1d542f480b8800b 0x4bc0bd89c70352))))) (q (q (q (q (w 0x8432f853b06e2 0x21ec00287cd03ee 0x28a402d4013801a 0x232407a80010192) (w 0xce00987eb0f5a 0xe202dc5e901bd 0x12bc0fb85cf0146 0x16c671403985fe)) (q (w 0x1e1c01c832b093e 0x21ec010865f0066 0x4c00287cd001a 0x1643d800d0152) (w 0x1401581f70ae1 0x3443d80210cbe 0x243c4ff88c8800b 0x163d680050002))) (q (q (w 0x12006c0990f99 0x48c0024013864e 0xae52888c88043 0x15ea019c0530009) (w 0x133a01cc2950432 0x24cc488405b8a92 0x1c6479862d00cb 0x11b422183810ea9)) (q (w 0x25aa048c0d301b6 0x4740af84d108da 0x1494059845e8153 0x252452b40b3890a) (w 0x54446480010e32 0x232205cc005010a 0x21ec0028007800e 0x21ec23480c98fd6)))) (q (q (q (w 0x35a445b800d000a 0x2ab40ce813481bf 0x3664328809101a6 0x33043c3819b05da) (w 0xd4c0be80a900fe 0x7643ea811d0a9a 0x242400680050002 0x340f680b88123)) (q (w 0x1b041d740b9800a 0x177c48783411616 0x1e1c6008ac70166 0x1ce409183290172) (w 0x1c6438b871d1246 0x1444e80010abe 0x242424288f30b2a 0x2443f581c1116e))) (q (q (w 0x24606f88e71ad2 0x1400683850fa9 0xcf407788248167 0x27344bc83950462) (w 0x1c6438d86dd1292 0x1fac0e0855f0e46 0x24416c88c90166 0x24242428d6901be)) (q (w 0x23cc47e889d0002 0x1d52048c8b711ce 0xa32059cae313e2 0x2324023887b0026) (w 0x4e002887b116e 0x2852023c65b03b9 0x31b439187191972 0x167403382d703aa))))))))) (q (q (q (q (q (q (q (q (w 0xe0432880628173 0x9540f081070336 0x7544ea40638a9a 0xd040318787090e) (w 0x1534054807f121e 0x3400081d9023a 0x146b48013116e 0xd040e085ac80c7)) (q (w 0xe046cc87548153 0x7b441880a11812 0xbbc0548787010a 0x243c091832903ca) (w 0x3400080630fd6 0x146b48013116e 0x1e1c1c2811080c7 0x23cc00680010172))) (q (q (w 0x144648d69116e 0x402042c01300c6 0xd040e087530daa 0x273c3608d2e8153) (w 0x17449189cd01f6 0xc38c871b07a6 0x3ac07c80a900b2 0x70448783410cde)) (q (w 0x18c2ce80850fd6 0x23f444e80011192 0x24400988b711e6 0x60443d400391ce) (w 0x17600284d7001a 0x18e00683dd0009 0x1d40a3870d113d 0xaac0ea8786810b)))) (q (q (q (w 0x39455683410896 0x1d540428153121e 0xf5c6ce8a4d0cd2 0x843c887eb03b2) (w 0x244402e806305b2 0x1426b88e7001a 0x146c1d740219212 0x2e7c3fb815d0ab6)) (q (w 0x165c0df82db0916 0x17602e8002810b 0x1c7c3c38b0b0109 0x1b6c0e289230e72) (w 0xe5c07286d50db2 0x70448783410556 0xb6409189a70fd6 0x2424010806300ba))) (q (q (w 0x23cc006889d0002 0x86002800311ce 0x35a400189a70009 0x1e1c5198c82810b) (w 0x135c000816d010e 0x1d52048c341000a 0x244091805b10b6 0x35a448780850fd6)) (q (w 0x135c010805d00c6 0xe002800307da 0x860f884d50059 0x12016c4d507c5) (w 0x19da010c00d0042 0x1c4001405b81ca 0x17cc0144003800a 0xce019800280bb))))) (q (q (q (q (w 0xeba031c3270519 0x1c64d489e50676 0x148c36e89cd02cd 0x18ec6d8875d0eae) (w 0x19bc07581311222 0x23f444e890f0682 0x1446485a3090a 0x21600088e71212)) (q (w 0x36542dd843302e5 0xd541ac8341067a 0x1b741ca897906a6 0x287c48887230bb2) (w 0x7040d5855f174a 0x121400080850fd6 0xb6447383890b46 0xcc45b80131212))) (q (q (w 0x24608e80b2810b 0x169c0848b4b0169 0x2140068003000a 0x62c12083fa8167) (w 0x18941e383b508ea 0x174448b84d10af6 0x1d540bb84e302c6 0x2e616288fd15c6)) (q (w 0xb1405c85cf17b5 0x1124523827e8173 0xbdc0b58a61113e 0x129c05186250312) (w 0x2241a980910b9e 0x19943ae867b0172 0x764321863b1ada 0x1b942f480eb023a)))) (q (q (q (w 0x1e1c1ce86750e32 0x19bc07283410dbe 0x232400088e710f6 0x169c4878005001a) (w 0xe1400440898006 0x224488854d0123 0x243c1a086df0f0e 0x1400080b310f6)) (q (w 0xcc47388b7001a 0x22dc0648085810a 0x19d438c80588113 0x23f444e890f0152) (w 0x446481c1116e 0x2143f5803311ce 0x259400240338112 0x18ec4de8d9e80b3))) (q (q (w 0xca042c34106ba 0x21403240218042 0x1643f58021121e 0xcc00089090026) (w 0x2fa46714001800a 0x3c43d80210032 0x3400280330002 0x309c00240018006)) (q (w 0x742000c0030002 0x28142c582690bea 0x2982001c5ab045e 0x46e440058062) (w 0x1e1c05f804c801f 0x19744b387330fd6 0x3d428588e70f9a 0x242446484df088a)))))) (q (q (q (q (q (w 0x1eb400088b710f6 0x13d400788f3121e 0x6624289248027 0x239c23184c11419) (w 0x346408687eb12ce 0x1a6437487190ffe 0x12e438487051292 0x242446c88c901ea)) (q (w 0x445b887b001e 0x4c479890f0f5a 0x8600084028027 0xbc413040138026) (w 0x16c411783250fea 0x2afc30840318f0e 0x2842019c0710596 0x19ec09c8033047e))) (q (q (w 0x3d45b687050e72 0x43c2a985170a2a 0x252438c87090d32 0x2dc444f40338e22) (w 0x24f40d2875502be 0x227428a8033020a 0x213c3f583d911fa 0x252438c8c110f0e)) (q (w 0x1f3447985a90e22 0xce00088d914da 0x1662618b830271 0x2b4c2ea89dd0545) (w 0x1d5405189af02f2 0x11d402c8105127a 0xcd43e680330ff2 0xc44258a6d0b52)))) (q (q (q (w 0x1e1c1ec81e70256 0x1c644278c110fd6 0x252434c867b1242 0x3d438887090dfe) (w 0x154446484dd088a 0x243c00989090f5a 0xdcc00088d911e6 0x114a018c87b001e)) (q (w 0x1b8a019c0ab0baa 0x594051889f00fa 0xcc014825d06d2 0xef46a881d3016a) (w 0x1efc53785a9190a 0x11040f583730cba 0x1360fb804d033e 0x243c27a850b0f9a))) (q (q (w 0x239c43d800f11e6 0x19646480130062 0x1643e685610099 0x1fac28a810d177a) (w 0x24842d4896711de 0x12e438486ff0d32 0x110446480f500ca 0xc4473865d033e)) (q (w 0x1eb400088d911e6 0x18c4009887b001e 0x10c009c00111b2 0x218c09b40318f5a) (w 0x13600088d9021a 0x16608283850349 0x15bc3c38a2119c9 0x242445b84df0726))))) (q (q (q (q (w 0x150427a834101ea 0x142c3e681df001e 0x10c400987ad13fe 0x239c00088d91192) (w 0x312c49b40658062 0x108403e809d01aa 0x73c0d387870882 0xd0407a8985070a)) (q (w 0x142c3e681df0a82 0x446c843113fe 0x23b4218407191ce 0x15ec10d8cd880fb) (w 0x1fd40da840502ee 0x2162d487870c32 0x2bf41e08c3f0605 0x1d540d2899d19b2))) (q (q (w 0x171404284591166 0x13d42d48c8500fa 0xe144ff850b0f9a 0x73c3c3812b07b2) (w 0x10c41a080f5130a 0x1bec000838911b2 0x26140e787870956 0x13d41a080f500e2)) (q (w 0x142c3e681df0a82 0x446c843113fe 0x41414d407191ce 0x1d541e0803280fb) (w 0x35445e180290e42 0x110403e85a9190a 0x16412a815f02c6 0x77c0328071020a)))) (q (q (q (w 0xc4473800f0a82 0x27fc28587cd09ea 0x232421880130f5a 0x252018c00111b2) (w 0x10c401887eb0d0e 0x446c80131192 0x41f840138f5a 0x197c67e81d28063)) (q (w 0xc4619897c80b3 0x446c887b0026 0x18942e8813c80cb 0x12bc32f85a700b2) (w 0x1c60008dc680b3 0x1eb4032804311cd 0x13602687ea8087 0x1c448886591515))) (q (q (w 0x1eb2009c0430026 0x1940098687009a 0x4e3d687e7121e 0x4a021c22f02e9) (w 0x36c4464404d864e 0x37243ff814280cb 0x3c189801280e3 0x104400c407d90f6)) (q (w 0x22dc03e87eb0a42 0x446c8909121e 0x21658b88c88033 0xc8412a8c7b1559) (w 0x145408d8151141e 0x446c8acb0026 0x1fe402487268113 0x54419080e5155a))))))) (q (q (q (q (q (q (w 0xde402680890236 0x232404285011596 0x78c00088d91212 0x7e400740498026) (w 0x20403a87210026 0x203a024c0130092 0x267c190889f046a 0x128406e408191b2)) (q (w 0x2f0c64286e30052 0x27404f80310b52 0x1e1c040879d023e 0x7e43e681ad037e) (w 0x2b2c4ed89ed06e6 0x148400988c90a02 0x1fac026800111b2 0x148420889ec8103))) (q (q (w 0x2040438787037e 0x236400c80490fd6 0x243c43d80130002 0x147c36789108033) (w 0x14447940498a2a 0x2364024880a80a3 0x72c4f640498002 0xbfc3e687870a0e)) (q (w 0x3c32d89750342 0x12602680490026 0x40c3e6850714b1 0x196c01088f3024e) (w 0x14840268013001e 0x446c80490fd6 0x6643d890f0032 0x2742024c1ef01c5)))) (q (q (q (w 0xda2026c3cf0b3a 0xb8c079802902c2 0x3c19a83790742 0x243c1a487cd03de) (w 0x4c49d887b0032 0x4140df870a8053 0x55c02488f30f0e 0xdcc41487ff00fe)) (q (w 0xa43f5852103f2 0xcd443d80131276 0xd243e6800f116e 0x23644848019121e) (w 0xa2408940298002 0x5341ad404996a2 0x195a03fc1a9034a 0xc4c3f5405d80ba))) (q (q (w 0x3c00088d90a42 0x33a040c01310f6 0x287439185bf055e 0x6fc10a83c9009a) (w 0x190c03383130fd6 0x22dc2d1848511b2 0x1c3f5404d9212 0xb140268ad3135e)) (q (w 0xa404083731bba 0x3c45b83350002 0x1f340f783470676 0x21ec00c890f0692) (w 0x8402840078026 0x21ec000800f000e 0x16341ef8926800f 0x16a45e18a650b16))))) (q (q (q (q (w 0xc844cf89608043 0xc9c0fc8b570236 0xde448783490f9a 0x148448887eb03c6) (w 0x446c85150a3e 0x1c00c887b0026 0x23643ff880e8053 0x136007887b0002)) (q (w 0x17146428c3f04b9 0x203c3ce86370b52 0x248c25a83b502a2 0x1fe438c80e51292) (w 0x4c3c3848b042a 0x140400088d91212 0x2ed4166851080a3 0x1e7408f8289013a))) (q (q (w 0xbcc092842502d2 0x23244d0805101a2 0xc9c0fc83731bba 0x1f340f7800f009a) (w 0x1f43f5890f0692 0x21ec2a880130052 0x1e0038019066a 0x1f340f78047001d)) (q (w 0x64003890f0692 0x3142003c01310f6 0x13c479401980f2 0x4194800f0806) (w 0x24c40740298026 0xe1463f853e808f 0x148436c87eb0e72 0x22dc33589790a2a)))) (q (q (q (w 0x1454032404d85b2 0x7043f583850ca6 0x243c3338341009a 0xe2448484850052) (w 0x236445b8007001e 0x11c026c5510002 0x446c8013001e 0x3c0238012809f)) (q (w 0xa9c168806a808f 0xddc4f089570e32 0x14621883410a02 0x145429080910fd5) (w 0x13c36f878700a2 0x232421885010682 0x22dc003800f0026 0x2643e6800111b2))) (q (q (w 0x62027c04d0bfa 0x2ab426d81530e1a 0x11405184a708e6 0x1e1c3f583850236) (w 0x13c0d681d50382 0x4c04c87cd009a 0x4003800f0aa2 0x1fac1c288fe809b)) (q (w 0xe242a885150a42 0x3c00088d9000e 0x1960e68b9a809f 0x10c41a0850114a5) (w 0x112c1de80bc80d7 0x21c02280a30942 0x19bc2a380e50f0e 0x1fac1c2839f03b2)))))) (q (q (q (q (q (w 0xd0403287cd00d6 0x13c46484310a02 0x3c1c480131212 0x13400088d9000e) (w 0x446c8047009f 0x299c18086d480cb 0x145c28e80090f0e 0x1341f680130a2a)) (q (w 0x1f341a08501009e 0x2324218806514da 0xe1400088d9000e 0x8340a44009801e) (w 0x11406c86170f2e 0x1440ea8787010e 0x7645078b610012 0xe2400983850236))) (q (q (w 0x13c2fe800f009a 0x1f34280866f01ca 0x2324218806514da 0x2600088d9000e) (w 0x1fac0e0852100a1 0x17f446480650012 0x446c8007009e 0xa40388012800f)) (q (w 0xd4c38040098002 0xed401a876f097a 0xd42da8038806b 0x794030878705ba) (w 0xd2428580f71212 0x18bc48881b30862 0x136404582750fd6 0xa42cc87cd0652)))) (q (q (q (w 0x2364009800711ce 0x2324004887b0002 0x86c688801a8013 0x243ce85b50782) (w 0x239c01484d90116 0x11c0098329000e 0x30a004c00111b2 0x5fa00dc0410e26)) (q (w 0x27343764029994e 0x30140198737076a 0x24dc2bf85d90eaa 0x1e1c54584890ad2) (w 0xe1449e85410b46 0x12414880da806b 0xd467280190336 0x57c49e812d10f6))) (q (q (w 0xe140f88541034a 0x159c53740358236 0x2d5c484803515a2 0xd60f883850a82) (w 0xe62ec852d0615 0x29940a9858f01ca 0xe140d4801b0bde 0x5fc2e4401b8236)) (q (w 0x6c27e85f109ea 0x1fc3c380670912 0x2d5c3898145006a 0x168c08d8541070a) (w 0x21ec1a082d903e2 0x22dc1e887cd025a 0x4c00388e7001e 0x236446484311212))))) (q (q (q (q (w 0x320a00dc0090002 0x168c033848908d6 0x1b6439c8028806b 0x168c03384891906) (w 0x52c68d402985b2 0x17c432b4041955a 0x1d54554805c808b 0xa43c38a610146)) (q (w 0x10c41a0801b0fd6 0x4b40f8890910f6 0xf443e68013001e 0x232400388e70012) (w 0x11e00088d9116e 0x1265218807018d 0x63414886530ad2 0x11402382690142))) (q (q (w 0xa43c381f10082 0xd0400d87eb0062 0x1f34096887b0862 0x2324007801307a2) (w 0x22dc484800111b2 0x116004800711ce 0x53c1248221063d 0x122023cd9900aa)) (q (w 0x176432740498142 0x12423a8569180a 0x2fc40c68187008e 0x1b644c186ab0e72) (w 0x225405086d50dae 0x1141a980bb0706 0x1e1c16c81f10b46 0x6c3f580310052)))) (q (q (q (w 0x4b443d84310682 0x3c00983d10f9a 0x242400088d91192 0x2400388e7116e) (w 0x31341488048808b 0x1932023c18d14c2 0x3f402082350046 0x108c0518047155a)) (q (w 0x33fc29e85330ac6 0xc40148787008a 0x4b443d834103e2 0x3c45b83d10f9a) (w 0x2424009800711ce 0x446c88c90862 0x10600d87eb0012 0x5bc2148569008d))) (q (q (w 0x2740c289290662 0xf3c01a87870512 0x2400088d911e6 0x1c47381f11212) (w 0xd63f5887b0026 0x298421482911ab1 0xa2404e8c4d1252 0x50401a80290f0e)) (q (w 0x1e7408a811f027e 0x21ec1a081f10082 0x22dc1e887cd025a 0x4c00388e7001e) (w 0x236446484311212 0x6c3f580090002 0xd4c5198894806b 0x143c2b380310f7e)))))))) (q (q (q (w 0xd04484803509ea 0xf443e6812d10f6 0x1c473800f0012 0x236446484310026) (w 0xe432b40358002 0xd4c4da88948073 0x640a980e50072 0x15bc23a81db133a)) (q (w 0x1e1c01a81f10b46 0x6c3f580310052 0x4b443d84310682 0x3c00983d10f9a) (w 0x242400088d91192 0x2400388e7116e 0x8d4011858e8033 0x28c0238aad01fa))) (q (w 0x14f429985650c8e 0x7c40a6801919fe 0xa43c380350e66 0xd0400d87eb0062) (w 0x4c096887b0862 0x241e887cd1212 0x446c88b71192 0x6600388e7001e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,76775645023133508268728360),(2,544751652071331966422069969029),(3,8053858357),(4,8053497896),(5,14631420108),(6,10469965877),(7,17046634549),(8,119860593524871),(9,10201530421),(10,77380144799411770893017245),(11,2089081),(12,8855428057259836375093),(13,1080973872402989109),(14,127008023060520),(15,9445746394416597434524),(16,1148544912062546063),(18,15385147559110341468186),(19,7933005263191407755399),(20,571962452997767202003055009809),(21,563015930293428253),(22,1013428127551135879),(23,66800826099900788803485832),(24,15436021813),(25,8117504253867792375965),(26,1080983221003288629),(27,1013427576855535702),(29,8523409190180357341248),(30,17114726521),(31,52),(33,1040426082594111528),(35,36557989135372076580890809294579179660),(41,127008022667304),(44,72846304040959492431782033),(45,229258174103605),(47,1148550411634614478),(49,118210453299353),(55,11363757328498583478292),(57,139646433239133),(59,12544348973407935045657),(61,1393961290185095814482701465898801829138128921),(65,1884281),(70,7933000738147544768552),(71,7379346223155702169641),(75,36572699452641923228180500),(83,59243748473242993550229637),(86,39881059090167512134066982759376683049),(87,64987142046908537987833909),(93,17114325164),(96,1144000075715584093),(98,37783396443433098956677168),(101,7933000738148014891061),(112,65289410679057909577621640),(115,1085487370789789860),(120,16107118704),(140,9798992004),(150,1148541612990898329),(157,72846340961481333383938088),(166,7969700589106730508421),(170,9372026980363044061224),(173,1148535560240545856),(189,8191340775255888355485),(193,7969961797884849471620),(199,13422764104),(209,1148550411634614431),(226,64987179102553213584441489),(227,968384434159108228),(237,123709689569425),(250,9372026980363111424201),(257,548888),(258,72544293924466170686316692),(259,1013428127148531847),(268,11611185192),(271,94569074032681),(279,15503515688),(294,8892235973166648926343),(300,1085494518890553545),(302,8855234388183684874281),(311,262470492369558262365773406226),(338,32040297616812779986280454),(341,34154552751087973879250964),(344,1040449724912705683),(348,8486470648991214256169),(402,12953526312),(411,34714767393885434938667962935482419152891448508460),(418,1878051627853062169),(424,12685009052),(434,12986944727088862855199),(435,38085074311363110877102110),(437,206716306792489),(438,77379554490087314904653977),(451,122060220711059),(472,33853944704252141176717328),(488,47834460495901),(529,8301958157964865118341),(530,106115221520534),(531,65288783381669163501232241),(533,4464580475937247068192),(534,77077323035185857238147225),(536,1015895),(539,1585320401457225760),(542,631417430082827563817789292664),(574,3568263527607189246879915393821370851401130001),(629,1932095923363209242),(660,13909408028264029921305),(679,77077581330131986209357958),(705,70123748632701355893891097),(727,132506789404712),(737,77380144799410671112659097),(742,7969961819876021706887),(756,132506655056079),(798,309519165960660268824102510624),(822,1787965337157812228),(823,563000535318700052),(829,3547445),(834,3481873),(837,109959283499049),(844,3547417),(846,3318049),(847,65289632116546338221596805),(850,569517707998534876020811677844),(853,3449129),(855,3547433),(856,14352044320389790793794),(858,1783483730447679532),(860,1819512527466643500),(878,3547457),(881,515045321926098099812703469702),(889,14610298737421724516418),(893,68010268698602296885616785),(902,87421711712403),(911,3514721),(920,65289927223913072338960408),(924,3481969),(929,876630),(955,3136239255646682480669),(974,84122774044792),(986,4612194975767178092576),(1001,68010268680581851062206621),(1026,1013428126947205273),(1027,7674638256168252833927),(1030,980482667179540403122501918786),(1034,65289927187891973445066884),(1045,139653412757606),(1049,10330613552982870097937),(1061,4612122914324513988633),(1066,1387177408666705940),(1074,84634179003629902831468552),(1091,77380144799411770624311449),(1098,11806425149670295044137),(1099,36574175444402937182822425),(1112,4612172460519162552345),(1122,1711436585461522509),(1168,3383639),(1169,3416445),(1175,1711436583985127484),(1188,3416405),(1191,13577312602188096593959),(1199,1040450275608436886),(1201,3449173),(1202,123709487833241),(1203,140202833617055),(1207,262470492037476332793191841836),(1212,11806425149670160670752),(1220,382843355278901268),(1232,905307647540011128),(1238,563003283292266521),(1242,176475643224084),(1274,17047404665),(1288,1387155418031357977),(1290,229254349103124),(1293,8486502191785355886792),(1297,18135842811238431282331656),(1318,65289410570969868984828037),(1328,66498004403236016451911820),(1334,68725181423645),(1338,113260906135695),(1340,89464679944432381115809817),(1344,118761685827731),(1359,7969822190145161576581),(1366,707149264137011320),(1384,1080987620459790493),(1389,3579091739247865233428),(1397,62871559003799854209179781),(1402,12987070831176964505632),(1413,1711436584052072507),(1432,4464580475937112850464),(1435,9371815281487770419216),(1437,12751912999),(1451,77077876473537961296912537),(1506,1153061708514517214),(1524,1040455223410811033),(1526,17047535737),(1543,11141300287),(1553,27918278760),(1555,127008023060633),(1558,4612122914324849532953),(1561,140203907670209),(1564,206716307120201),(1567,1062977068563013765),(1586,8302034753246343667857),(1589,1531292599292960788),(1594,14647012049144898576388),(1598,111225344855152480013901863),(1601,11806208974137992667153),(1616,9371959419221404950654),(1623,89464347812963213304201221),(1646,72544109348923648565641349),(1651,9408852910118408527992),(1659,1013431426018943123),(1663,1148541615004549240),(1667,4464440851152645595156),(1678,8191345273908451582099),(1684,77077323026176458423279769),(1698,139653010104416),(1710,17046642772),(1720,139648178266136),(1743,96718677764131257546350633),(1744,139652339056761),(1746,89464975092337560468619289),(1747,1013430327178879126),(1760,118209849376915),(1765,17046667385),(1767,139650862620736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2507139 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x87405385790a9d 0x2742138a61062e 0x1e7408f80ff00f2 0x1e1c01a81f10032) (w 0x6c3f580310052 0x4b443d84310682 0x3c00983d10f9a 0x242400088d91192)) (q (w 0x2400388e7116e 0x13ac13784c28033 0x12d40ca81930332 0x24844b18979112a) (w 0x1d443ab875b0dba 0x19bc075863b0eba 0x6c3f5801909ea 0x1f34096887b0682))) (q (q (w 0x2324218800f07a2 0x446c88fd1212 0x1c47380090026 0x14f45e24001916e) (w 0x239c00080310cb2 0x239c02f800f000e 0xc4000800f000e 0x663bb88c88003)) (q (w 0x239c4b3887b0392 0x242416d800f000e 0x6c400c401b8012 0x242416d801b0fd6) (w 0xa4412e401b8012 0xc9c1d483a506a2 0x21ec0fe83730cba 0x239c00987870036)))) (q (q (q (w 0x1f340078009000e 0x319427a802a8037 0x6c48787cd0a82 0x1c000800f11ce) (w 0x12c20940238026 0x113c22486e301aa 0x1974694843d003e 0x7ec04384ab09b2)) (q (w 0xb640d98018803f 0x8c3f5801f10f6 0x2400987cd0036 0x3c000800711ce) (w 0x845ab40199212 0x150408d83850352 0x640f8800f0002 0x6e009800711ce))) (q (q (w 0x1364216836d15a1 0x143c694401f8cba 0x136400f8cff093a 0x320c02d86d4803f) (w 0x21ec48787870682 0x7c00d87eb0012 0x1c473800f0032 0x12010c0130002)) (q (w 0x18442c88cdd187e 0xc541e086570bb2 0x8410281530f3a 0x124468e89a101c2) (w 0x242416d856f08ea 0xd0464186d90e72 0x2443d890f0f0e 0x3c00f801b0fd6))))) (q (q (q (q (w 0x136400c81f10fa6 0x400388e70026 0x26c02b80cc800b 0x25bc33f866d0162) (w 0x3e42e386b10de6 0x1ed4585845501d6 0x13d456882ab0c7a 0x1a140de82db02e2)) (q (w 0x1b54491892f0db2 0x922011c3411906 0x15ec02a85911676 0x87c010820502a6) (w 0xef4019879d0176 0x1467f849d0846 0x320c36b86ab0046 0x1e1c16d801b0fd6))) (q (q (w 0xd0426c88fd113a 0x3c00f887b1192 0x640f8890f1212 0x4c00388e70012) (w 0x2dc01740058002 0x1a7c3ce401b955a 0x1364568801b02a6 0x6e04384ab03e2)) (q (w 0xef401980ad01b5 0x6c37d8cff0146 0x7c00284ab010e 0x1364004801903e2) (w 0x1c47380130002 0x339c4434005801e 0x196400681f10b86 0x239c000800f000a)))) (q (q (q (w 0x552000c013000e 0x2001c003064a 0xc47b40058c4e 0x225a003c3ed000a) (w 0x2434003887f00e6 0x43148001000a 0x46b880011a8a 0x16941f680ca800f)) (q (w 0x2bc46640098002 0x24003400d8002 0x46a2800113ea 0x21ca003c001002e) (w 0x372c00040098076 0x14a40018008801f 0xfb400288f7119a 0x461c8007001e))) (q (q (w 0xdc294886e8007 0x30e40038003117a 0x3572001c00f0002 0x260008d0701ea) (w 0xd9c34e8d9f03ad 0xb6c19b40138d72 0x31f453c40138026 0x12e431a80130596)) (q (w 0x1abc36e859f0616 0x1ce43a089231292 0x29b41f6868b0e8e 0x19ec07a885500de) (w 0x4e0008c390e96 0x1ad41528caf18e9 0x31d440640198216 0x369453c8211129e)))))) (q (q (q (q (q (w 0x64401280190596 0x1bc42a8013032e 0x233443280f5118a 0x1c2a88009000a) (w 0x19ec35786990b3e 0x1ce43a089230e96 0x1a2c0078c390e8e 0xc03483ed0002)) (q (w 0xc31389048007 0xf400086290002 0xe000862b0002 0xe00180f10001) (w 0x400280170f61 0x35c2001c003000f 0x23445e4009802e 0x23da007c001117e))) (q (q (w 0x56c46e4013802e 0x23ac05788dc8033 0x6e0008017119a 0x7e11785af0275) (w 0x4010c0171225 0x1fba011c0010c4e 0x5c43f4025802e 0x30cc00f88dc8053)) (q (w 0x3200fc0010052 0x17f400c801707da 0xae000801f0b4a 0x1f4400a817b0015) (w 0x14ec46685e914da 0x400b80050046 0x25a00ac0030cbe 0x162017c00101da)))) (q (q (q (w 0x341c0db878b166e 0xbc3e888cd01ea 0xac47580150fde 0xa400c8017003e) (w 0x1400980030bfa 0x30b400740158002 0x5c475400f87da 0x3e000800f0033)) (q (w 0x233402182190b05 0x3c0d188dd025e 0x3e00080130b5e 0x83451183f71311) (w 0x1ec46680f50b06 0x6e400b88a5120a 0x17f42d7800f004a 0x3e1a080010026))) (q (q (w 0xdac00b85291199 0x540018001001e 0x431580050046 0x400480010c52) (w 0x2609484248007 0x2007c0171219 0x2bac08c40158106 0x7e0f382ff049a)) (q (w 0x1f42015c0171175 0x5c46e402f802e 0xac009801d0063 0x18ac00080050006) (w 0x12b400f401d8002 0x4314801c803f 0x5c53688cc803b 0x368412c8bec8067))))) (q (q (q (q (w 0xac000800f002e 0xd600180050002 0x368426981f50029 0xac01a85fd002e) (w 0xd60008003000a 0x28442a2820d01cd 0x1c2400f867b070e 0x31ac1ed85e90f16)) (q (w 0xd143488bed1066 0x1cc07a8c2d0052 0x9400b88cd11ba 0x3c4d6802f0056) (w 0x14941d8400f8002 0x1c6456d883315ea 0x22c41a383450d22 0x233403980f51096))) (q (q (w 0x400781bb002e 0x5c03b88cc801f 0x168431987411292 0xc01a8019001e) (w 0x1400e80230002 0xe00380010c56 0x14018400780a6 0x1c009400f8002)) (q (w 0x1e000800f000a 0x1a007c6270031 0x27d2003c0010c56 0x1a009c001002e) (w 0x1e00080830afa 0x2934013870d0305 0x11f200cc12303b2 0x4cc101855d086e)))) (q (q (q (w 0x132a00ec1c10006 0xcf41b2801d0a2a 0x2cc436e871f06aa 0xb5c3a587490856) (w 0x23340e2878b0c66 0xc0918007001a 0x12fc01281c10e86 0x76000801711d6)) (q (w 0x3dc00fca151845 0x8e01788cd0182 0x400b88eb003a 0x340e384cc803b) (w 0x3609180fd01fe 0x400b88eb0006 0x30400f4027803a 0x394013801f919a))) (q (q (w 0x400b88eb003a 0xc00c801a803b 0x425f8029003a 0x5c4758023000a) (w 0x3200cc0050002 0x7c0018001002e 0x14475801901ca 0x6a006c001002e)) (q (w 0xc00684d70c4e 0x82006c001097e 0x2fb200cc0010682 0x1d452687310562) (w 0x13540a980170266 0xc091800103e2 0x28c023401b801a 0x2fa4398800b19ee))))))) (q (q (q (q (w 0x32840a686a500da 0x1d2c36e8c830f16 0x6400d802b06d6 0x5c0038133004a) (w 0x48c0a98da70002 0xc00681f109aa 0xc0068965000a 0x1c4da8c828033)) (q (w 0xb1460780c48037 0x28c06a880714ea 0xd0400d878b1942 0x9400b80e50042) (w 0x20540a38001000a 0x4846d3801103e2 0x464006802d09aa 0xc00c80fd01fe))) (q (q (w 0x81c1f28a1a8023 0xb400888050a76 0x6407e80ff0232 0x36001800d09aa) (w 0x840008033005d 0x373c0068001000a 0x2006c001002e 0x1c000859b1056)) (q (w 0x48c000801712be 0x1401540118006 0x1c00080110b4a 0x135c0c74005801a) (w 0x342d28003000a 0x52002c001000e 0x2006c003184e 0x2008c00d0196)))) (q (q (w 0x35a007c011001e 0xbcc53a800b014a 0xae40048dc107c2 0x23c08c81db1502) (w 0x369c54f81590b9a 0x1c00781fd09aa 0x48c0028327001a 0x18c00240098006)) (q (w 0x63a001c0030012 0x1c00680030b4a 0x1f80130002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h44 h59 h64 h91 h114 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2507139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,Z824,(R Z1844 u44 44),Z2862⟩,⟨⟨Z182,Z4079,Z182,Z182⟩,(R u21 Z1078 21),Z2023,Z3375⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4158 u126 126),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,Z1229,Z2341,Z3708⟩,⟨Z715,(R u91 Z1596 91),Z2626,Z3911⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4011 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,Z936,(R u101 Z1890 101),Z2909⟩,⟨⟨Z287,(R Z4099 u126 126),Z287,Z287⟩,(R u85 Z1112 85),Z2050,Z3489⟩,⟨Z547,(R (R u91 Z1392 91) u123 123),Z2389,Z3763⟩,⟨Z771,Z1653,Z2665,(R Z3929 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4029,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1008,(R u101 Z1932 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z346,(R Z4117 u106 106),Z346,Z346⟩,(R u85 Z1170 85),Z2188,Z3563⟩,⟨Z600,Z1513,Z2418,Z3859⟩,⟨Z787,(R u114 Z1754 114),(R u101 (R u85 Z2736 85) 101),(R Z3950 u106 106)⟩⟩,⟨⟨⟨Z156,(R (R Z4047 u90 90) u124 124),Z156,Z156⟩,Z1040,(R u101 Z1985 101),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u65 Z434 65),Z4135,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1206,(R (R Z2275 u106 106) u124 124),Z3632⟩,⟨Z647,(R Z1575 u27 27),Z2462,Z3881⟩,⟨Z808,Z1808,Z2814,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3996 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R u65 Z862 65) 85),Z1849,Z2872⟩,⟨⟨Z186,Z4083,Z186,Z186⟩,(R u21 Z1083 21),Z2030,Z3403⟩,⟨⟨Z516,(R Z4162 u124 124),Z516,Z516⟩,(R (R (R Z1310 u25 25) u28 28) u58 58),Z2346,Z3715⟩,⟨Z721,Z1606,(R (R Z2641 u113 113) u123 123),(R Z3916 u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z962 u27 27),(R u101 Z1895 101),(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z291,(R Z4103 u106 106),Z291,Z291⟩,(R u21 Z1140 21),Z2054,Z3509⟩,⟨(R u91 Z554 91),(R u91 Z1428 91),Z2401,Z3813⟩,⟨Z775,Z1657,(R u114 Z2676 114),Z3935⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4033,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R u101 Z1936 101),Z3246⟩,⟨⟨Z353,(R (R Z4121 u106 106) u124 124),Z353,Z353⟩,Z1188,(R (R Z2217 u105 105) u123 123),Z3569⟩,⟨Z606,Z1519,Z2425,Z3863⟩,⟨Z791,Z1770,Z2768,Z3956⟩⟩,⟨⟨⟨Z161,Z4066,Z161,Z161⟩,(R u85 Z1060 85),(R u101 Z1995 101),Z3317⟩,⟨⟨Z463,(R Z4139 u126 126),Z463,Z463⟩,Z1217,(R u37 Z2291 37),Z3656⟩,⟨Z654,(R u91 Z1580 91),Z2478,Z3895⟩,⟨Z812,Z1814,Z2838,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4000,(R u65 Z27 65),(R u65 Z27 65)⟩,Z897,Z1865,(R Z2884 u64 64)⟩,⟨⟨Z191,Z4089,Z191,Z191⟩,(R u85 Z1104 85),Z2042,Z3433⟩,⟨⟨(R Z538 u27 27),(R Z4166 u124 124),(R Z538 u27 27),(R Z538 u27 27)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2376 u106 106) u126 126),Z3739⟩,⟨Z725,(R (R Z1629 u28 28) u64 64),Z2647,Z3920⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u101 (R Z1904 u69 69) 101),(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z308,Z4108,Z308,Z308⟩,(R u85 Z1156 85),Z2061,Z3517⟩,⟨(R u91 Z558 91),(R u85 Z1481 85),Z2409,Z3823⟩,⟨Z779,(R u101 (R u65 Z1692 65) 101),Z2683,Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1022,(R u101 Z1941 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z379,Z4126,Z379,Z379⟩,Z1193,(R (R Z2222 u105 105) u123 123),Z3613⟩,⟨Z612,(R (R Z1551 u90 90) u126 126),Z2435,Z3873⟩,⟨Z795,Z1774,(R u114 Z2792 114),Z3960⟩⟩,⟨⟨⟨Z174,Z4070,Z174,Z174⟩,(R u85 Z1065 85),(R u101 Z2000 101),Z3325⟩,⟨⟨Z473,Z4150,Z473,Z473⟩,Z1221,(R u101 Z2317 101),Z3663⟩,⟨Z671,(R u91 Z1585 91),Z2484,Z3900⟩,⟨Z816,Z1825,Z2849,Z3981⟩⟩⟩,⟨⟨⟨⟨Z35,Z4007,Z35,Z35⟩,(R u114 Z922 114),Z1869,Z2903⟩,⟨⟨(R Z270 u5 5),Z4095,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1108 85),Z2046,Z3439⟩,⟨Z543,(R u91 Z1384 91),Z2385,Z3759⟩,⟨Z734,Z1640,Z2655,Z3925⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z989,(R u37 Z1908 37),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z334,(R Z4112 u126 126),Z334,Z334⟩,(R u85 Z1166 85),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3524⟩,⟨(R (R Z589 u28 28) u44 44),Z1504,Z2414,Z3829⟩,⟨Z783,Z1727,Z2692,Z3943⟩⟩,⟨⟨⟨Z149,(R Z4043 u90 90),Z149,Z149⟩,Z1036,(R u37 Z1961 37),Z3298⟩,⟨⟨Z404,(R Z4130 u124 124),Z404,Z404⟩,Z1200,Z2267,Z3617⟩,⟨Z616,Z1561,(R (R Z2458 u44 44) u64 64),Z3877⟩,⟨Z804,Z1797,Z2806,Z3966⟩⟩,⟨⟨⟨Z178,Z4075,Z178,Z178⟩,(R u85 Z1073 85),Z2017,Z3333⟩,⟨⟨Z479,Z4154,Z479,Z479⟩,Z1225,Z2332,Z3680⟩,⟨Z698,Z1589,(R u122 (R u114 Z2581 114) 122),Z3906⟩,⟨Z820,(R Z1839 u44 44),Z2855,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z830,Z1845,Z2863⟩,⟨⟨Z183,Z4080,Z183,Z183⟩,(R u21 Z1080 21),Z2025,Z3380⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4159 u126 126),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,Z1230,Z2342,Z3710⟩,⟨Z718,(R u91 Z1597 91),Z2627,Z3913⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4012 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,Z942,(R u101 Z1891 101),Z2910⟩,⟨⟨Z288,(R Z4100 u126 126),Z288,Z288⟩,Z1128,Z2051,Z3491⟩,⟨(R u91 Z548 91),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2390,Z3764⟩,⟨Z772,Z1654,Z2666,Z3930⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4030,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1010 u28 28),(R u101 Z1933 101),Z3211⟩,⟨⟨(R Z349 u69 69),(R Z4118 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1171 85),(R (R Z2192 u41 41) u44 44),Z3564⟩,⟨Z602,Z1515,Z2420,Z3860⟩,⟨Z788,(R u114 Z1757 114),(R u101 (R u85 Z2742 85) 101),Z3951⟩⟩,⟨⟨⟨Z158,(R (R Z4048 u90 90) u126 126),Z158,Z158⟩,Z1041,(R u101 Z1986 101),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4136,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1213,Z2276,Z3651⟩,⟨Z648,(R Z1576 u27 27),Z2466,Z3882⟩,⟨Z809,Z1809,Z2815,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3997,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 (R u65 Z868 65) 85),Z1853,Z2875⟩,⟨⟨Z187,Z4084,Z187,Z187⟩,(R u21 Z1085 21),Z2031,Z3412⟩,⟨⟨Z517,(R Z4163 u126 126),Z517,Z517⟩,(R (R (R Z1311 u25 25) u28 28) u58 58),Z2348,Z3716⟩,⟨Z722,Z1608,(R (R Z2642 u113 113) u123 123),Z3917⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z967 91),(R u101 Z1896 101),(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z293,Z4104,Z293,Z293⟩,(R u21 Z1142 21),Z2055,Z3510⟩,⟨(R u91 Z555 91),Z1437,Z2404,Z3816⟩,⟨Z776,Z1658,(R u114 Z2677 114),Z3936⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4035 u90 90),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),(R u101 Z1938 101),Z3247⟩,⟨⟨Z366,(R (R Z4122 u106 106) u126 126),Z366,Z366⟩,Z1189,(R (R Z2219 u105 105) u123 123),Z3570⟩,⟨Z607,Z1529,Z2426,Z3864⟩,⟨Z792,Z1771,(R Z2776 u50 50),Z3957⟩⟩,⟨⟨⟨Z164,Z4067,Z164,Z164⟩,(R u85 Z1061 85),(R u101 Z1996 101),Z3318⟩,⟨⟨Z469,Z4140,Z469,Z469⟩,Z1218,(R (R Z2299 u41 41) u61 61),Z3658⟩,⟨Z656,Z1582,Z2480,Z3897⟩,⟨Z813,Z1817,Z2839,(R Z3978 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4003,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z906 u50 50),Z1866,(R Z2885 u64 64)⟩,⟨⟨Z258,Z4090,Z258,Z258⟩,(R u85 Z1105 85),Z2043,Z3434⟩,⟨⟨Z539,(R Z4167 u126 126),Z539,Z539⟩,(R u91 Z1372 91),(R (R Z2380 u106 106) u126 126),Z3752⟩,⟨Z727,(R Z1630 u64 64),Z2652,Z3921⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z980 91),Z1905,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z309,Z4109,Z309,Z309⟩,(R u85 Z1157 85),Z2135,Z3519⟩,⟨Z565,(R (R Z1496 u89 89) u125 125),Z2411,Z3825⟩,⟨Z780,(R u101 (R u65 Z1698 65) 101),(R u114 Z2685 114),Z3940⟩⟩,⟨⟨⟨Z139,(R (R Z4039 u90 90) u106 106),Z139,Z139⟩,Z1023,Z1957,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z400,Z4127,Z400,Z400⟩,Z1195,Z2254,Z3614⟩,⟨Z613,Z1553,Z2444,Z3874⟩,⟨Z796,Z1775,Z2795,Z3962⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,(R u85 Z1066 85),Z2009,Z3327⟩,⟨⟨Z474,(R Z4151 u124 124),Z474,Z474⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3665⟩,⟨Z688,(R u91 Z1586 91),Z2485,(R Z3901 u90 90)⟩,⟨Z817,Z1830,Z2850,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4008,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z925 114),Z1870,Z2906⟩,⟨⟨(R Z272 u5 5),Z4096,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1109 85),Z2047,Z3458⟩,⟨(R u91 Z544 91),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2386,Z3760⟩,⟨Z743,Z1645,Z2656,Z3926⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4025,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1001,(R u37 Z1911 37),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z335,Z4113,Z335,Z335⟩,(R u85 Z1167 85),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3525⟩,⟨(R (R Z590 u28 28) u44 44),Z1507,Z2415,Z3830⟩,⟨Z784,(R Z1735 u50 50),Z2700,(R Z3944 u90 90)⟩⟩,⟨⟨⟨Z150,(R Z4044 u90 90),Z150,Z150⟩,Z1037,(R u37 Z1969 37),Z3299⟩,⟨⟨Z405,(R Z4131 u126 126),Z405,Z405⟩,Z1201,(R (R Z2270 u106 106) u124 124),Z3618⟩,⟨Z617,Z1562,(R Z2459 u64 64),Z3878⟩,⟨Z805,Z1799,Z2811,Z3968⟩⟩,⟨⟨⟨Z179,(R Z4076 u124 124),Z179,Z179⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z3339⟩,⟨⟨Z481,Z4155,Z481,Z481⟩,Z1226,Z2335,Z3689⟩,⟨Z702,(R u91 Z1591 91),(R u114 (R Z2590 u113 113) 114),(R Z3907 u106 106)⟩,⟨Z821,(R Z1840 u44 44),Z2856,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 (R u1 Z836 1) 21),Z1846,Z2869⟩,⟨⟨Z184,(R Z4081 u106 106),Z184,Z184⟩,(R u21 Z1081 21),Z2028,Z3395⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1231,Z2343,Z3712⟩,⟨Z719,(R u91 Z1598 91),Z2630,Z3914⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4013 u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,Z943,(R u101 Z1892 101),Z2911⟩,⟨⟨Z289,Z4101,Z289,Z289⟩,(R u21 Z1130 21),Z2052,Z3495⟩,⟨(R u91 Z550 91),(R u91 Z1425 91),Z2391,Z3810⟩,⟨Z773,Z1655,Z2667,Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4031 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1011 u28 28),(R u101 Z1934 101),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z350 u69 69),(R Z4119 u106 106),(R Z350 u69 69),(R Z350 u69 69)⟩,Z1182,Z2201,Z3566⟩,⟨Z603,Z1516,Z2421,Z3861⟩,⟨Z789,(R Z1760 u106 106),Z2753,Z3952⟩⟩,⟨⟨⟨Z159,(R Z4049 u90 90),Z159,Z159⟩,(R u21 Z1050 21),(R u101 Z1987 101),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z459,Z4137,Z459,Z459⟩,Z1215,(R u37 Z2278 37),Z3653⟩,⟨Z650,(R Z1578 u27 27),Z2469,Z3884⟩,⟨Z810,Z1811,Z2832,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1854,(R Z2880 u64 64)⟩,⟨⟨Z189,Z4085,Z189,Z189⟩,Z1102,Z2034,Z3424⟩,⟨⟨Z519,Z4164,Z519,Z519⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2359,Z3733⟩,⟨Z723,Z1614,(R (R Z2644 u113 113) u123 123),Z3918⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4017 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z970 91),(R u101 Z1898 101),(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨(R Z296 u69 69),Z4105,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),Z2056,Z3512⟩,⟨Z556,(R (R Z1446 u90 90) u124 124),Z2406,Z3817⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),Z2679,(R Z3937 u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u90 90),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1020,(R u101 Z1939 101),Z3257⟩,⟨⟨Z374,(R Z4123 u106 106),Z374,Z374⟩,Z1190,(R (R Z2220 u105 105) u123 123),Z3608⟩,⟨Z610,Z1540,Z2427,Z3866⟩,⟨Z793,Z1772,(R Z2778 u50 50),(R Z3958 u124 124)⟩⟩,⟨⟨⟨Z172,(R Z4068 u106 106),Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1997 101),Z3321⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,Z1219,(R u101 Z2304 101),Z3660⟩,⟨(R Z669 u69 69),Z1583,Z2482,Z3898⟩,⟨Z814,Z1818,Z2840,(R Z3979 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4004,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z908 u50 50),Z1867,Z2887⟩,⟨⟨Z262,Z4092,Z262,Z262⟩,(R u85 Z1106 85),Z2044,Z3436⟩,⟨(R u91 Z541 91),(R u91 Z1373 91),Z2382,Z3756⟩,⟨Z730,(R (R Z1631 u28 28) u64 64),Z2653,Z3922⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z982 91),(R u37 Z1906 37),Z3178⟩,⟨⟨Z331,Z4110,Z331,Z331⟩,(R u85 Z1158 85),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3521⟩,⟨(R Z587 u44 44),Z1500,Z2412,Z3826⟩,⟨Z781,Z1712,(R u114 Z2686 114),Z3941⟩⟩,⟨⟨⟨Z141,(R Z4040 u90 90),Z141,Z141⟩,Z1025,Z1958,(R Z3262 u123 123)⟩,⟨⟨Z401,Z4128,Z401,Z401⟩,Z1197,Z2256,Z3615⟩,⟨Z614,Z1556,(R (R Z2456 u44 44) u64 64),Z3875⟩,⟨Z797,Z1791,(R u114 Z2798 114),Z3963⟩⟩,⟨⟨⟨Z176,Z4073,Z176,Z176⟩,(R u85 Z1068 85),Z2011,Z3328⟩,⟨⟨Z475,(R Z4152 u126 126),Z475,Z475⟩,Z1223,Z2329,Z3668⟩,⟨Z694,Z1587,Z2486,Z3903⟩,⟨Z818,Z1831,Z2851,(R Z3983 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z928 114),(R u37 (R Z1888 u5 5) 37),Z2907⟩,⟨⟨Z284,(R Z4097 u124 124),Z284,Z284⟩,(R u85 Z1110 85),Z2048,Z3473⟩,⟨Z545,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2387,Z3761⟩,⟨Z764,Z1650,Z2657,Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4027,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1002,(R u37 Z1913 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z343,(R Z4114 u106 106),Z343,Z343⟩,(R u85 Z1168 85),(R (R Z2142 u41 41) u58 58),Z3534⟩,⟨(R (R Z591 u28 28) u44 44),Z1511,Z2416,Z3832⟩,⟨Z785,(R u114 Z1750 114),(R u37 (R u21 Z2710 21) 37),Z3946⟩⟩,⟨⟨⟨Z151,(R Z4045 u90 90),Z151,Z151⟩,Z1038,(R u37 Z1972 37),Z3300⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1202,(R (R Z2272 u106 106) u124 124),Z3619⟩,⟨Z618,Z1563,(R (R Z2460 u44 44) u64 64),Z3879⟩,⟨Z806,Z1800,Z2812,Z3969⟩⟩,⟨⟨⟨Z180,(R Z4077 u126 126),Z180,Z180⟩,Z1076,Z2020,Z3352⟩,⟨⟨Z486,(R Z4156 u124 124),Z486,Z486⟩,Z1227,Z2339,Z3694⟩,⟨Z704,(R u91 Z1592 91),Z2594,Z3908⟩,⟨Z822,(R Z1842 u44 44),Z2859,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z3995 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 (R u1 Z842 1) 21),Z1848,Z2871⟩,⟨⟨Z185,(R Z4082 u106 106),Z185,Z185⟩,(R u21 Z1082 21),Z2029,Z3399⟩,⟨⟨Z513,Z4161,Z513,Z513⟩,Z1305,Z2345,Z3713⟩,⟨Z720,Z1599,Z2639,(R Z3915 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4014 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R u101 Z1894 101),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z290,Z4102,Z290,Z290⟩,(R u21 Z1131 21),Z2053,Z3501⟩,⟨Z551,(R u91 Z1426 91),Z2392,Z3811⟩,⟨Z774,Z1656,(R u114 Z2674 114),Z3933⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4032 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),(R u101 Z1935 101),Z3245⟩,⟨⟨(R Z352 u69 69),(R Z4120 u106 106),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1187,Z2205,Z3568⟩,⟨Z605,Z1518,Z2424,Z3862⟩,⟨Z790,Z1765,Z2767,Z3954⟩⟩,⟨⟨⟨Z160,Z4065,Z160,Z160⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z462,(R Z4138 u124 124),Z462,Z462⟩,Z1216,(R u37 Z2285 37),Z3654⟩,⟨Z651,(R Z1579 u27 27),Z2473,Z3886⟩,⟨Z811,Z1813,Z2837,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3999,(R u65 Z26 65),(R u65 Z26 65)⟩,Z894,Z1859,(R Z2881 u64 64)⟩,⟨⟨Z190,Z4086,Z190,Z190⟩,(R u85 Z1103 85),Z2035,Z3432⟩,⟨⟨Z521,(R (R Z4165 u124 124) u126 126),Z521,Z521⟩,(R (R Z1313 u25 25) u58 58),Z2370,Z3735⟩,⟨Z724,(R (R Z1628 u28 28) u64 64),(R (R Z2646 u113 113) u123 123),Z3919⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z971 91),(R u101 Z1901 101),(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨(R Z298 u69 69),Z4107,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1145 21),Z2057,Z3515⟩,⟨(R u91 Z557 91),(R u85 Z1475 85),Z2408,Z3818⟩,⟨Z778,(R u37 (R u1 Z1672 1) 37),Z2680,(R Z3938 u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4037 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1021,(R u101 Z1940 101),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z378,Z4124,Z378,Z378⟩,Z1191,(R Z2221 u123 123),Z3610⟩,⟨Z611,(R (R Z1548 u90 90) u126 126),Z2428,Z3868⟩,⟨Z794,Z1773,(R u114 Z2791 114),(R Z3959 u126 126)⟩⟩,⟨⟨⟨Z173,Z4069,Z173,Z173⟩,(R u85 Z1064 85),(R u101 Z1999 101),Z3322⟩,⟨⟨Z472,Z4149,Z472,Z472⟩,Z1220,(R u101 Z2311 101),Z3661⟩,⟨(R Z670 u69 69),(R u91 Z1584 91),Z2483,Z3899⟩,⟨Z815,Z1819,Z2841,Z3980⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4006,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,Z1868,Z2892⟩,⟨⟨(R Z269 u5 5),Z4094,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u85 Z1107 85),Z2045,Z3437⟩,⟨Z542,(R u91 Z1375 91),Z2383,Z3758⟩,⟨Z731,(R (R Z1632 u28 28) u64 64),Z2654,(R Z3923 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z4023 u106 106),Z87,Z87⟩,Z985,(R u37 Z1907 37),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z333,(R Z4111 u124 124),Z333,Z333⟩,(R u85 Z1159 85),(R (R Z2139 u41 41) u44 44),Z3522⟩,⟨(R (R Z588 u28 28) u44 44),Z1501,Z2413,Z3828⟩,⟨Z782,Z1723,(R u114 Z2689 114),Z3942⟩⟩,⟨⟨⟨Z147,(R Z4041 u90 90),Z147,Z147⟩,Z1029,(R u37 Z1960 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z403,Z4129,Z403,Z403⟩,Z1199,Z2258,Z3616⟩,⟨Z615,Z1557,(R Z2457 u44 44),Z3876⟩,⟨Z801,Z1796,(R Z2803 u126 126),(R Z3964 u90 90)⟩⟩,⟨⟨⟨Z177,Z4074,Z177,Z177⟩,(R u85 Z1069 85),Z2016,Z3331⟩,⟨⟨Z478,Z4153,Z478,Z478⟩,Z1224,Z2330,Z3670⟩,⟨Z697,Z1588,Z2487,Z3905⟩,⟨Z819,Z1834,Z2853,(R Z3984 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4010,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z930 u90 90),(R u101 Z1889 101),Z2908⟩,⟨⟨Z285,(R Z4098 u124 124),Z285,Z285⟩,(R u85 Z1111 85),Z2049,Z3488⟩,⟨(R u91 Z546 91),(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2388,Z3762⟩,⟨Z770,Z1651,Z2664,Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1005,(R u37 Z1915 37),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z344,(R Z4115 u106 106),Z344,Z344⟩,(R u85 Z1169 85),Z2170,Z3545⟩,⟨Z595,Z1512,Z2417,Z3854⟩,⟨Z786,Z1751,(R u37 (R u21 Z2716 21) 37),Z3948⟩⟩,⟨⟨⟨Z155,(R Z4046 u90 90),Z155,Z155⟩,Z1039,Z1983,Z3310⟩,⟨⟨(R (R Z429 u25 25) u41 41),Z4134,(R (R Z429 u25 25) u41 41),(R (R Z429 u25 25) u41 41)⟩,Z1205,(R (R Z2273 u106 106) u124 124),Z3620⟩,⟨Z645,(R Z1574 u27 27),(R (R Z2461 u44 44) u64 64),Z3880⟩,⟨Z807,Z1801,Z2813,(R Z3970 u106 106)⟩⟩,⟨⟨⟨Z181,Z4078,Z181,Z181⟩,(R u21 Z1077 21),Z2022,Z3372⟩,⟨⟨Z496,(R Z4157 u124 124),Z496,Z496⟩,Z1228,Z2340,Z3707⟩,⟨Z706,Z1595,Z2613,Z3909⟩,⟨Z823,(R Z1843 u44 44),Z2860,Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
