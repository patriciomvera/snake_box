import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2743003 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 10603642910) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 56629748359175) (lf 9298226494919463764140)) (node (node (lf 110511187370117) (lf 12080472116) (lf 110511187370117) (lf 110511187370117)) (lf 1532077) (lf 14027448463) (lf 141304224686305)) (node (node (lf 12147925125) (lf 1032278) (lf 12147925125) (lf 12147925125)) (lf 132503030833297) (lf 14967087323) (lf 3424567)) (node (lf 88521223397525) (lf 106115557073053) (lf 9445746397715736690848) (lf 3473791))) (node (node (node (lf 4630814725) (lf 442403) (lf 4630814725) (lf 4630814725)) (lf 88255274414894044026257412) (lf 128107132035271) (lf 13577312605488510992464)) (node (node (lf 87420906365063) (lf 16912449590) (lf 87420906365063) (lf 87420906365063)) (lf 11879686285) (lf 62127843385361) (lf 3350935)) (node (node (lf 87421443301511) (lf 16912449638) (lf 87421443301511) (lf 87421443301511)) (lf 103366442524820) (lf 139103053766813) (lf 3539273)) (node (lf 86441664369572614550765582) (lf 69823350956063) (lf 1612349146718330918) (lf 123154966773776))) (node (node (node (lf 9597689991) (lf 1925155) (lf 9597689991) (lf 9597689991)) (lf 56627600613383) (lf 1925325) (lf 1024101)) (node (node (lf 7674638256168252850316) (lf 704579) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819243183) (lf 132505178546321) (lf 3424537)) (node (lf 101715631349911) (lf 12416622745) (lf 69825498701911) (lf 3440993)) (node (lf 53328528793625) (lf 106115557105825) (lf 132506789388489) (lf 13087473688))) (node (node (node (lf 40134925950981) (lf 125355600674856) (lf 40134925950981) (lf 40134925950981)) (lf 101716168319113) (lf 14832738501) (lf 141304224522429)) (node (node (lf 10182728842672787832836) (lf 13422477384) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416572945) (lf 188022797295686) (lf 3506473)) (node (lf 102815008792731) (lf 35738221977645) (lf 12986944728738600452128) (lf 3375473)) (node (lf 106113677910173) (lf 55530236715013) (lf 68727060930661) (lf 105563585773596)))) (node (node (node (node (lf 1597573) (lf 10603905054) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 109964519030918) (lf 62129856897071)) (node (node (lf 110512261177481) (lf 12080627764) (lf 110512261177481) (lf 110512261177481)) (lf 1925295) (lf 16040845519) (lf 17248952513)) (node (node (lf 47830433718291) (lf 15772418144) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607889) (lf 1810525) (lf 3375425)) (node (lf 103914654638229) (lf 139100905971885) (lf 13134568226422339960868) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 1335363) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 128106595131529) (lf 13577312604388730732592)) (node (node (lf 113810124972175) (lf 109964048269376) (lf 113810124972175) (lf 113810124972175)) (lf 15906218149) (lf 114912858284177) (lf 3547567)) (node (node (lf 1253401) (lf 16912449643) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 139103322218701) (lf 3293515)) (node (lf 122608365592727) (lf 106115691405471) (lf 1908841) (lf 131951059927056))) (node (node (node (lf 10134610055) (lf 16912449571) (lf 10134610055) (lf 10134610055)) (lf 88858040197222780681601030) (lf 1794243) (lf 2105561)) (node (node (lf 1812111379) (lf 15301640259) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 8855378520966094717072) (lf 3293467)) (node (lf 101715094446217) (lf 12416524441) (lf 69825364451415) (lf 3539297)) (node (lf 18143888220177) (lf 9445602264933595545776) (lf 128108474212521) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 128105521225897) (lf 14832738445) (lf 140754468700348)) (node (node (lf 10268876947) (lf 13422649416) (lf 10268876947) (lf 10268876947)) (lf 91882494649641645491191824) (lf 1540282755446259734) (lf 3309867)) (node (lf 120407194820755) (lf 68723839311917) (lf 141302345490653) (lf 3482023)) (node (lf 123705863954585) (lf 112713432342661) (lf 62129722466349) (lf 10469687324)))) (node (node (node (node (lf 1335443) (lf 15771877406) (lf 1335443) (lf 1335443)) (lf 1368227) (lf 12101532530700077023300) (lf 69826438291503)) (node (node (lf 86321394720901) (lf 13422362678) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 53331750412361) (lf 3162371)) (node (node (lf 47830433718279) (lf 15301656676) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 53332555702301) (lf 3506497)) (node (lf 8117288054694580748428) (lf 9298023808194401632412) (lf 130307497435301) (lf 92368640737296))) (node (node (node (lf 13221666949) (lf 704547) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 7969930299079227113608) (lf 141303419347121)) (node (node (lf 26939175854089) (lf 12885737536) (lf 26939175854089) (lf 26939175854089)) (lf 1433647) (lf 123709085556937) (lf 3522833)) (node (node (lf 10330320810210796666888) (lf 138554572243056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170427993604118) (lf 14832738461) (lf 3424599)) (node (lf 8191210140627843104910) (lf 11806208975238779502624) (lf 62129454243913) (lf 86871619387416))) (node (node (node (lf 7305658333200028598407) (lf 98967321215016) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26940786647049) (lf 6241787981) (lf 17248887001)) (node (node (lf 84672462880915) (lf 1925187) (lf 84672462880915) (lf 84672462880915)) (lf 1450033) (lf 14564237461) (lf 3522847)) (node (lf 7969822186296669536392) (lf 12685107355) (lf 123710025097375) (lf 3457383)) (node (lf 53328528777233) (lf 1597507) (lf 15638012073) (lf 131951596797976))) (node (node (node (lf 110510650499207) (lf 105565196386356) (lf 110510650499207) (lf 110510650499207)) (lf 8560081976655523119240) (lf 7449747535) (lf 210015244632158)) (node (node (lf 99516339658901) (lf 13422805064) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783057) (lf 1777865) (lf 3309873)) (node (lf 981886983818403986) (lf 106115557187741) (lf 123709890961569) (lf 3449251)) (node (lf 88521223381137) (lf 15369609413) (lf 132507057823949) (lf 15771861020)))) (node (node (node (node (lf 2483101701) (lf 11274616867) (lf 2483101701) (lf 2483101701)) (lf 29139809902597) (lf 12101532530700077023240) (lf 132507191861423)) (node (node (lf 918828892453732493) (lf 835638) (lf 918828892453732493) (lf 918828892453732493)) (lf 4094009381) (lf 62128917192781) (lf 3260675)) (node (node (lf 47832446984199) (lf 15301853284) (lf 47832446984199) (lf 47832446984199)) (lf 103916265447573) (lf 139103322218715) (lf 3375433)) (node (lf 8117414157133615890572) (lf 35738356211759) (lf 129757741613220) (lf 9664225296))) (node (node (node (lf 1006706695) (lf 15301640227) (lf 1006706695) (lf 1006706695)) (lf 30239724216359) (lf 12175328519692063703106) (lf 8892402629997261095088)) (node (node (lf 114909770817673) (lf 138551351017536) (lf 114909770817673) (lf 114909770817673)) (lf 7449468967) (lf 123709085556881) (lf 3277079)) (node (lf 1261025489527668744) (lf 106115288703129) (lf 1826911) (lf 3277149)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 62129454227497) (lf 98966247473176))) (node (node (node (lf 40133852209159) (lf 13087604776) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331913224) (lf 14027432133) (lf 140753059381432)) (node (node (lf 15944596496389) (lf 16912449603) (lf 15944596496389) (lf 15944596496389)) (lf 35737416605737) (lf 14497120404) (lf 3375401)) (node (lf 32437673631771) (lf 35738222026805) (lf 1843297) (lf 3342701)) (node (lf 53330676293657) (lf 1630403) (lf 909419) (lf 10940022812))) (node (node (node (lf 84122371432581) (lf 12080300084) (lf 84122371432581) (lf 84122371432581)) (lf 385069) (lf 100949364644900102929432590) (lf 1720444884026638398)) (node (node (lf 12147957909) (lf 876630) (lf 12147957909) (lf 12147957909)) (lf 97318390276241) (lf 123709622395033) (lf 3506485)) (node (lf 51131384569877) (lf 139100906021021) (lf 141302345375905) (lf 3416479)) (node (lf 123705863938193) (lf 47834058006599) (lf 139104127590605) (lf 10603487262))))) (node (node (node (node (node (lf 1106053) (lf 105563719991326) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 56630687948871) (lf 1957999)) (node (node (lf 110512261111941) (lf 15772057652) (lf 110512261111941) (lf 110512261111941)) (lf 1925293) (lf 14966972615) (lf 141304224686273)) (node (node (lf 6641530511650192507012) (lf 125359358771296) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106114751733905) (lf 14832853147) (lf 3473719)) (node (lf 121506840682651) (lf 139101174472877) (lf 9445746396616225063072) (lf 3506559))) (node (node (node (lf 9463472261) (lf 1335350) (lf 9463472261) (lf 9463472261)) (lf 99517413531813) (lf 114912455614601) (lf 13577312605488510992432)) (node (node (lf 96216999387271) (lf 1032246) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 62128917192721) (lf 3449251)) (node (node (lf 86871620378770) (lf 1032294) (lf 86871620378770) (lf 86871620378770)) (lf 101167217803412) (lf 15101305037) (lf 3195211)) (node (lf 122606352326811) (lf 69823216705591) (lf 1612345848116068390) (lf 125353990062096))) (node (node (node (lf 10134560903) (lf 1925283) (lf 10134560903) (lf 10134560903)) (lf 30239724199943) (lf 1695939) (lf 1024053)) (node (node (lf 7674638256168252850312) (lf 1597526) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879702671) (lf 132506252353681) (lf 3473689)) (node (lf 101715094462601) (lf 106115288604825) (lf 53332690001951) (lf 3473761)) (node (lf 35736342749201) (lf 141300197728433) (lf 132506789388457) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 11275124776) (lf 22541666230281) (lf 22541666230281)) (lf 128105521160357) (lf 15906480325) (lf 139104127525053)) (node (node (lf 10182836931262867980292) (lf 123158724870216) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62126769446953) (lf 188022797295638) (lf 3522857)) (node (lf 120407194837147) (lf 35738221977629) (lf 1585320401457250336) (lf 3408241)) (node (lf 123705863954589) (lf 11953940561512599404548) (lf 62129722662989) (lf 10469531676)))) (node (node (node (node (lf 1204359) (lf 123155906297886) (lf 1204359) (lf 1204359)) (lf 303139) (lf 113263053914246) (lf 69826572574799)) (node (node (lf 110512261243017) (lf 12885426230) (lf 110512261243017) (lf 110512261243017)) (lf 1532067) (lf 14966972559) (lf 17248821441)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 7084346957107568115856) (lf 68725987057755) (lf 3408193)) (node (lf 121508719763613) (lf 139100905971869) (lf 130307766132933) (lf 86871082516496))) (node (node (node (lf 11074117765) (lf 1597603) (lf 11074117765) (lf 11074117765)) (lf 125906229502117) (lf 128107668971721) (lf 132507057856721)) (node (node (lf 113811198713999) (lf 12885606464) (lf 113811198713999) (lf 113811198713999)) (lf 12684992653) (lf 132506252353743) (lf 3383707)) (node (node (lf 13745439023113) (lf 16913358972) (lf 13745439023113) (lf 13745439023113)) (lf 1396149973036613654) (lf 123709890863261) (lf 3342667)) (node (lf 7010483411371519295630) (lf 106115691307167) (lf 62129454243941) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 96218610196615) (lf 1925339) (lf 2105529)) (node (node (lf 10134659219) (lf 15302418532) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 8855446076609906966672) (lf 3391773)) (node (lf 6789122479188201341064) (lf 864792845361676440) (lf 69825364418639) (lf 3539301)) (node (lf 35736342732825) (lf 9445602264933595545760) (lf 16175145161) (lf 10201382936))) (node (node (node (lf 79791760605864921497911300) (lf 138549740404776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289417) (lf 1695823) (lf 139104060407996)) (node (node (lf 10537312403) (lf 15772221512) (lf 10537312403) (lf 10537312403)) (lf 106114751783081) (lf 15101272265) (lf 3326251)) (node (lf 837756402579759250) (lf 68723839311901) (lf 123710025212065) (lf 3506545)) (node (lf 106113677910161) (lf 15369576645) (lf 110016824881924623630434348) (lf 123155772080156)))) (node (node (node (node (lf 1597587) (lf 131951999451166) (lf 1597587) (lf 1597587)) (lf 1351717) (lf 12101424440460528091144) (lf 110620845065368920025317422)) (node (node (lf 95118293082253) (lf 704566) (lf 95118293082253) (lf 95118293082253)) (lf 3288703013) (lf 62127843434569) (lf 3187075)) (node (node (lf 47832447000599) (lf 15772450916) (lf 47832447000599) (lf 47832447000599)) (lf 33538661720085) (lf 68725987057693) (lf 3522881)) (node (lf 8117414157133615939732) (lf 1564735) (lf 129757943210180) (lf 98965710602256))) (node (node (node (lf 13221798021) (lf 1335382) (lf 13221798021) (lf 13221798021)) (lf 8412526037914533249156) (lf 8560262138234951729288) (lf 141303419117745)) (node (node (lf 82209907429036952849072136) (lf 12885778496) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 4228259887) (lf 132505178579145) (lf 3178773)) (node (node (lf 1261025489527685140) (lf 16107159664) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1396149973036613654) (lf 16980353181) (lf 3473751)) (node (lf 8191210140627843072142) (lf 1441187619047702576) (lf 62129454243881) (lf 10200834072))) (node (node (node (lf 1122313) (lf 11274731560) (lf 1122313) (lf 1122313)) (lf 10920940892388331929636) (lf 7315529805) (lf 17248886969)) (node (node (lf 1220629) (lf 1925315) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 14832672917) (lf 3178789)) (node (lf 7969822190145161576584) (lf 12819325083) (lf 123160269373598) (lf 3506535)) (node (lf 53330676293661) (lf 565315) (lf 1080992018976014504) (lf 138548666662936))) (node (node (node (lf 92919001325703) (lf 12080144436) (lf 92919001325703) (lf 92919001325703)) (lf 8560118005452542083208) (lf 6375989319) (lf 210015244632126)) (node (node (lf 10537345173) (lf 15033172054) (lf 10537345173) (lf 10537345173)) (lf 132504104607919) (lf 14564270233) (lf 3375413)) (node (lf 981886983952621714) (lf 139101174472891) (lf 141302345474257) (lf 3187075)) (node (lf 106113677893785) (lf 15369543813) (lf 132507057823917) (lf 131951865233436)))) (node (node (node (node (lf 2483134469) (lf 11275624488) (lf 2483134469) (lf 2483134469)) (lf 55528894308389) (lf 12101532530700077006856) (lf 131407344681134)) (node (node (lf 918828892453707908) (lf 876598) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315365933) (lf 53331750395921) (lf 3293443)) (node (node (lf 84023517438318590189256710) (lf 876646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101716973625493) (lf 123709890977949) (lf 3424585)) (node (lf 1302559) (lf 35738356211743) (lf 1062977070777794724) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 56628003282983) (lf 1695949) (lf 9445818464107209818288)) (node (node (lf 6493974569610265067656) (lf 12885934144) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243471) (lf 132505178579089) (lf 3293463)) (node (lf 84122774184073) (lf 12953526453) (lf 53332690034775) (lf 3318163)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 57731139051561) (lf 10200989720))) (node (node (node (lf 13745036271621) (lf 109962437656616) (lf 13745036271621) (lf 13745036271621)) (lf 92919941079177) (lf 14832771277) (lf 2072701)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 14765555860) (lf 3408169)) (node (lf 50029859676187) (lf 35738222026781) (lf 53332690051153) (lf 3211631)) (node (lf 53330676293649) (lf 1613893) (lf 1941739) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 123157382692916) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 14027448519) (lf 17249050865)) (node (node (lf 99516339626117) (lf 1925206) (lf 99516339626117) (lf 99516339626117)) (lf 132503030833321) (lf 15101272217) (lf 3522869)) (node (lf 85835946946058649289785356) (lf 106115557138605) (lf 9445746397716005191888) (lf 3359103)) (node (lf 123708011454621) (lf 56630151028807) (lf 139104127590573) (lf 10940039198))))) (node (node (node (node (node (lf 1204357) (lf 10603749406) (lf 1204357) (lf 1204357)) (lf 7084274890716363292816) (lf 56630687883271) (lf 69826572574823)) (node (node (lf 92919001391241) (lf 131953475846196) (lf 92919001391241) (lf 92919001391241)) (lf 1433763) (lf 16040714439) (lf 141304224555201)) (node (node (lf 1237015) (lf 15033221216) (lf 1237015) (lf 1237015)) (lf 132504104607913) (lf 14967070875) (lf 3506487)) (node (lf 121506572230805) (lf 139101174472861) (lf 1876069) (lf 3539327))) (node (node (node (lf 10000343173) (lf 12885426211) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 119311039013061) (lf 13577312605488510795824)) (node (node (lf 113809185431687) (lf 12885450816) (lf 113809185431687) (lf 113809185431687)) (lf 12684992677) (lf 123709085573321) (lf 3482023)) (node (node (lf 86871620378758) (lf 16107044971) (lf 86871620378758) (lf 86871620378758)) (lf 103366241058964) (lf 16980386013) (lf 3244363)) (node (lf 122606218076311) (lf 69823216672815) (lf 13208364209916567142438) (lf 9664512016))) (node (node (node (lf 11208302727) (lf 16107044899) (lf 11208302727) (lf 11208302727)) (lf 56628540203047) (lf 1794255) (lf 827445)) (node (node (lf 7674638256168252833928) (lf 15033172035) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040468655) (lf 8855446076609906966728) (lf 3490073)) (node (lf 119307280507017) (lf 12953526441) (lf 69825498701903) (lf 3490145)) (node (lf 53328528793617) (lf 141300197728417) (lf 15638241481) (lf 10201251864))) (node (node (node (lf 40133852274697) (lf 11275165736) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 13758931085) (lf 140754468831452)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 62125695639569) (lf 188022327394326) (lf 3162411)) (node (lf 102814874558611) (lf 68723839311925) (lf 1585320401323032608) (lf 3441009)) (node (lf 88521357598865) (lf 13758963909) (lf 68727060930637) (lf 13087506460)))) (node (node (node (node (lf 1335431) (lf 125354929586206) (lf 1335431) (lf 1335431)) (lf 319523) (lf 1646665) (lf 69826572574767)) (node (node (lf 6198790635083801870468) (lf 548918) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1925307) (lf 8781650092566125265038) (lf 141303419248833)) (node (node (lf 47830836387863) (lf 138553498501216) (lf 47830836387863) (lf 47830836387863)) (lf 8855301943827497320616) (lf 53332555816989) (lf 3440961)) (node (lf 121508719730829) (lf 139100905906333) (lf 130307766132901) (lf 9663963152))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 125906229436549) (lf 119311039013001) (lf 132507057856689)) (node (node (lf 113810124955783) (lf 123158187999296) (lf 113810124955783) (lf 113810124955783)) (lf 15906349229) (lf 123709085573265) (lf 3178761)) (node (node (lf 18143619768329) (lf 1032299) (lf 18143619768329) (lf 18143619768329)) (lf 170428463505446) (lf 139103322218653) (lf 3359055)) (node (lf 8191075032088930599054) (lf 105015844126878) (lf 57731273498697) (lf 9664708624))) (node (node (node (lf 13355901063) (lf 1032227) (lf 13355901063) (lf 13355901063)) (lf 95668720124038) (lf 1053962173398220994) (lf 1908921)) (node (node (lf 10403094675) (lf 835651) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 14832836805) (lf 3522845)) (node (lf 7969714099905612644488) (lf 4228341787) (lf 69825364418591) (lf 3359079)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 16175145129) (lf 10201423896))) (node (node (node (lf 84122371432583) (lf 11275321384) (lf 84122371432583) (lf 84122371432583)) (lf 6789194545579406164104) (lf 5436465223) (lf 1153060608667254972)) (node (node (lf 12147925139) (lf 131954818023496) (lf 12147925139) (lf 12147925139)) (lf 97318524493969) (lf 1843417) (lf 3457327)) (node (lf 981871590655615122) (lf 33538661785629) (lf 141302345490641) (lf 3539313)) (node (lf 123705863954577) (lf 13490495621) (lf 110016824868412175078228012) (lf 125354795368476)))) (node (node (node (node (lf 873787397950718084) (lf 138549069316126) (lf 873787397950718084) (lf 873787397950718084)) (lf 29140078370853) (lf 99135754491495030974873608) (lf 110621361578709332567638062)) (node (node (lf 112710479126669) (lf 15033172022) (lf 112710479126669) (lf 112710479126669)) (lf 4094042157) (lf 62128917192783) (lf 3227907)) (node (node (lf 47832446984211) (lf 131956697071716) (lf 47832446984211) (lf 47832446984211)) (lf 1387141674136010772) (lf 12839492372788972978204) (lf 3547567)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 129757943210148) (lf 9664118800))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 8560262142083443769480) (lf 9445818464107210014928)) (node (node (lf 114908697059465) (lf 15772155968) (lf 114908697059465) (lf 114908697059465)) (lf 7449485359) (lf 114912724066449) (lf 3227925)) (node (node (lf 1261021641035644936) (lf 16912466044) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1396149973036613654) (lf 139103053652125) (lf 3490135)) (node (lf 1318945) (lf 1441187619047702560) (lf 57731273269289) (lf 10939990040))) (node (node (node (lf 13745036271623) (lf 105564391079976) (lf 13745036271623) (lf 13745036271623)) (lf 10920940888539839889416) (lf 5436448781) (lf 17248755897)) (node (node (lf 15944596496403) (lf 16107044931) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622097) (lf 14765719748) (lf 3227941)) (node (lf 7969822190145161560200) (lf 104466222637210) (lf 123160269275294) (lf 3539303)) (node (lf 35736342700049) (lf 581699) (lf 1925227) (lf 10201579544))) (node (node (node (lf 110511187370119) (lf 13087703092) (lf 110511187370119) (lf 110511187370119)) (lf 8560118009301034123400) (lf 5302181903) (lf 210015244501054)) (node (node (lf 99516071190661) (lf 15301640278) (lf 99516071190661) (lf 99516071190661)) (lf 132503030849681) (lf 1777817) (lf 3391797)) (node (lf 1286173) (lf 103916399665309) (lf 123709890896033) (lf 3219847)) (node (lf 123705863938201) (lf 8412634141899923931268) (lf 139104396091597) (lf 138548935098396)))) (node (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 55528088969221) (lf 128106595147973) (lf 1974385)) (node (node (lf 1171471) (lf 1925174) (lf 1171471) (lf 1171471)) (lf 11879686309) (lf 62128917192777) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 1925222) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103915996881045) (lf 16980353243) (lf 3457353)) (node (lf 86440483642843358226989070) (lf 69823350956087) (lf 61029808136231) (lf 109960827043856))) (node (node (node (lf 2617434119) (lf 835619) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 1679555) (lf 9445818464106941382832)) (node (node (lf 7674566190327676371080) (lf 13422362691) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 91277957943850287122137102) (lf 132506252353737) (lf 3375385)) (node (lf 101715094462613) (lf 101716973658265) (lf 69825498701915) (lf 3375457)) (node (lf 18144022437905) (lf 141300197744817) (lf 62129453998121) (lf 105563317338136))) (node (node (node (lf 22541666164741) (lf 11274993704) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402149) (lf 15906513101) (lf 68726792364093)) (node (node (lf 29138736029701) (lf 1032259) (lf 29138736029701) (lf 29138736029701)) (lf 35737416605713) (lf 120960776175764) (lf 3424553)) (node (lf 10404369013426501148690) (lf 68723839311931) (lf 1585320401457348688) (lf 3285391)) (node (lf 88521357631641) (lf 55530505183301) (lf 1958123) (lf 98966515908636))) (node (node (node (lf 110510650499205) (lf 125356405981236) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 14966989007) (lf 17249050849)) (node (node (lf 10537312389) (lf 16107044950) (lf 10537312389) (lf 10537312389)) (lf 106114751766673) (lf 14564270233) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 8302034753247350751392) (lf 3383707)) (node (lf 106113677861009) (lf 56630687899719) (lf 8855504637150434525356) (lf 92369580261406))))) (node (node (node (node (node (lf 1335429) (lf 109961766567966) (lf 1335429) (lf 1335429)) (lf 8265006124671624773776) (lf 113812943986823) (lf 62129856897103)) (node (node (lf 110511187435657) (lf 138550545711156) (lf 110511187435657) (lf 110511187435657)) (lf 1532079) (lf 13893165199) (lf 17248952545)) (node (node (lf 30238247673875) (lf 15033262176) (lf 30238247673875) (lf 30238247673875)) (lf 132503030800529) (lf 122060556427418) (lf 3522871)) (node (lf 121508719730843) (lf 103915996946589) (lf 59930162274341) (lf 83572547584016))) (node (node (node (lf 11074084997) (lf 12886237248) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 128107132035269) (lf 13577312605488242360368)) (node (node (lf 96217938927759) (lf 13087801408) (lf 96217938927759) (lf 96217938927759)) (lf 11611185293) (lf 132505178595529) (lf 3514795)) (node (node (lf 86871553228934) (lf 16108052592) (lf 86871553228934) (lf 86871553228934)) (lf 846777897163456660) (lf 15101304989) (lf 3260747)) (node (lf 122606218076303) (lf 69823216672799) (lf 1612349146650951718) (lf 15771762704))) (node (node (node (lf 13355786375) (lf 16107462768) (lf 13355786375) (lf 13355786375)) (lf 56628540137479) (lf 1925327) (lf 2105577)) (node (node (lf 1543675923) (lf 15033983072) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 8265082710607389065360) (lf 3522841)) (node (lf 101715631349909) (lf 12953526425) (lf 69825498701855) (lf 3514795)) (node (lf 53330676293663) (lf 7121298999747529801888) (lf 15638241449) (lf 123155503644696))) (node (node (node (lf 40134926016521) (lf 15771959336) (lf 40134926016521) (lf 40134926016521)) (lf 101716705222793) (lf 15906611405) (lf 140754468831420)) (node (node (lf 99516071190675) (lf 13422608456) (lf 99516071190675) (lf 99516071190675)) (lf 62126769446929) (lf 1540282755446259734) (lf 3244331)) (node (lf 102815008776339) (lf 35738221912093) (lf 123710025212113) (lf 3457393)) (node (lf 106113677910169) (lf 125907840344261) (lf 68727060930605) (lf 109961632350236)))) (node (node (node (node (lf 1597575) (lf 10604036126) (lf 1597575) (lf 1597575)) (lf 1351843) (lf 57729796874249) (lf 69826438291535)) (node (node (lf 7379454313395251101828) (lf 1597494) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064430754) (lf 1712209) (lf 1157563658807279808)) (node (node (lf 30238247673863) (lf 15033417824) (lf 30238247673863) (lf 30238247673863)) (lf 8855301943827497320592) (lf 68725987057741) (lf 3473729)) (node (lf 6936696433977169445004) (lf 7084401006900703232156) (lf 128108474179749) (lf 10939924496))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 6641602578041397330052) (lf 8560262142083443769540) (lf 141303419347153)) (node (node (lf 1187857) (lf 125357211287616) (lf 1187857) (lf 1187857)) (lf 8707709976289488437388) (lf 132505178595473) (lf 3293455)) (node (node (lf 10330320810210796666888) (lf 1925246) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 170428463505430) (lf 16980353229) (lf 3359063)) (node (lf 8191210140627843104918) (lf 1581121) (lf 57731273498665) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 1335422) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 5436448837) (lf 1777849)) (node (node (lf 10403111059) (lf 1597542) (lf 10403111059) (lf 10403111059)) (lf 8781505959783715618958) (lf 14832836757) (lf 3490079)) (node (lf 7969822190145161576596) (lf 12819341499) (lf 123710025195679) (lf 3424615)) (node (lf 35736342732817) (lf 9445602263833815416992) (lf 132506789159081) (lf 15771828248))) (node (node (node (lf 92918464454791) (lf 12080037940) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034123428) (lf 6376005711) (lf 69826438225983)) (node (node (lf 86321931657349) (lf 138551887888456) (lf 86321931657349) (lf 86321931657349)) (lf 132503030849705) (lf 15101272217) (lf 3178801)) (node (lf 981886983952629915) (lf 106115557187765) (lf 141302345490593) (lf 3252619)) (node (lf 123708011454623) (lf 125907571875973) (lf 139104396091621) (lf 10469818396)))) (node (node (node (node (lf 1409359877) (lf 10604232734) (lf 1409359877) (lf 1409359877)) (lf 24741763391493) (lf 12101532526851584983048) (lf 110621361574202983892762670)) (node (node (lf 918828891648401540) (lf 15301640246) (lf 918828891648401540) (lf 918828891648401540)) (lf 7315267629) (lf 53331750395977) (lf 3252619)) (node (node (lf 47832447049751) (lf 138553766936676) (lf 47832447049751) (lf 47832447049751)) (lf 103916265447589) (lf 15101305051) (lf 3178821)) (node (lf 8117414155484147122316) (lf 69823350956091) (lf 127558718357668) (lf 105562780467216))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 8560262142083443753096) (lf 9445818464107210014896)) (node (node (lf 97317584773257) (lf 131954281152576) (lf 97317584773257) (lf 97317584773257)) (lf 3154436111) (lf 132506252353741) (lf 3277077)) (node (lf 1261025489527685128) (lf 106115288703145) (lf 9298167940976811278492) (lf 3539287)) (node (lf 18144022470681) (lf 11806208975238779502624) (lf 62129454227529) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 11274838056) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929608) (lf 7315628109) (lf 15638143161)) (node (node (lf 29138736029715) (lf 16107724912) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446959) (lf 14765719700) (lf 3309863)) (node (lf 1269787) (lf 1548349) (lf 122610177917086) (lf 3309933)) (node (lf 53328528744465) (lf 1614019) (lf 893035) (lf 86871887822876))) (node (node (node (lf 110512261111943) (lf 109963242962996) (lf 110512261111943) (lf 110512261111943)) (lf 8560118009301034107016) (lf 7449862223) (lf 1720444884026638398)) (node (node (lf 10268876933) (lf 835670) (lf 10268876933) (lf 10268876933)) (lf 106114751766697) (lf 15101272265) (lf 3473717)) (node (lf 51129505521685) (lf 139100906021045) (lf 141302345474209) (lf 3391869)) (node (lf 106113677893777) (lf 1630279) (lf 139104396091565) (lf 10470015004)))) (node (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 88255274378863047984037892) (lf 110514274869385) (lf 62129856716849)) (node (node (lf 9961593105864873598982) (lf 16107044918) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12685025453) (lf 53331750363153) (lf 3326211)) (node (node (lf 87421443301523) (lf 16107044966) (lf 87421443301523) (lf 87421443301523)) (lf 103366442524836) (lf 14832853149) (lf 3490121)) (node (lf 86441664369572614550798358) (lf 69823350956079) (lf 1612349146718330950) (lf 9664380944))) (node (node (node (lf 4764917767) (lf 1335398) (lf 4764917767) (lf 4764917767)) (lf 56628540153895) (lf 1794253) (lf 9445818463007429755056)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702695) (lf 123709085524113) (lf 3408153)) (node (lf 88520954929289) (lf 12416622761) (lf 53332690001999) (lf 3408225)) (node (lf 35736342749209) (lf 106115557171361) (lf 16175145189) (lf 10201096216))) (node (node (node (lf 40133852209157) (lf 123156577386536) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 14027432077) (lf 1711436585126035516)) (node (node (lf 29139004465157) (lf 1597566) (lf 29139004465157) (lf 29139004465157)) (lf 62126769446957) (lf 52232641372183) (lf 3457321)) (node (lf 87421711769747) (lf 33539064504349) (lf 1585320401457348640) (lf 3342703)) (node (lf 88521357631633) (lf 42336097181701) (lf 1941613) (lf 10469425180))) (node (node (node (lf 92919001325701) (lf 12080431156) (lf 92919001325701) (lf 92919001325701)) (lf 1417379) (lf 16040730831) (lf 17249050817)) (node (node (lf 12147990677) (lf 16912449622) (lf 12147990677) (lf 12147990677)) (lf 132504104607917) (lf 6376104027) (lf 3408183)) (node (lf 85837127663781805736230924) (lf 139101174472885) (lf 9445746397716005191840) (lf 3441023)) (node (lf 123705863905425) (lf 47833655336967) (lf 9298240007368015970476) (lf 98966650126366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed2215c42b0989 0x24e60dc89378736 0x1d0249dc3fd09c1 0x157c49ec6c10ee2) (w 0x3ec1138326927f 0x25061d3867481f7 0x1af4355872f09cd 0x25162a18943826e)) (q (w 0xc824a3c54309cd 0x1cba4a4c37d0672 0x253638c894b8efa 0xff42da841709ce) (w 0x1a943a885a2929f 0x8fc27386a58e66 0x1bf24a8c3fd0b6a 0x255635e89538efa))) (q (q (w 0x25660998957865e 0x1dda4adc5471281 0x174000495d8ef2 0x8e4196495f80ae) (w 0x87c13d8961874a 0x1a4c34b86d30dce 0x258e00086910d2a 0xfd24b2c6050ce5)) (q (w 0x135426b85ef0062 0x3340b549678cca 0x252c35e41818302 0x19d24b5c4e312d3) (w 0x1a8e39886a30efe 0x25b62a8854f0899 0x1dea4b7c117065d 0x48400a49718efa)))) (q (q (q (w 0x45c2724973823e 0x25de35184e292eb 0x4044bcc3ed09b1 0x251e086894692f7) (w 0x22b24bec34910a9 0x22e24bfc67f0cfa 0x26064bf890d0d16 0x243445c81ef1029)) (q (w 0x26160f481529307 0xeae1d483ab051d 0x21da4c3c1e702a5 0x13c4454498989e2) (w 0x13d427887c29317 0x263e1a18986931b 0x135a365c7790d95 0x199c49a499181f2))) (q (q (w 0x26563bc870a9327 0x24ca4bec34712f9 0x265e32c88f10b96 0x266649a867f1175) (w 0x19924cdc97d0cb1 0x79c405499d8bde 0x13bc42f499f8402 0x268e3be873c9343)) (q (w 0x269e2b189a58ef6 0x26a63a887690e65 0x10ca4d5c5d10cb1 0x17bc2c949ad87d6) (w 0x26c62e48592935f 0x13844d1c9a30e5d 0x1d163a387449367 0x26de2b189b58e22))))) (q (q (q (q (w 0x25f43db83450f79 0x26e61f284d492fb 0x26ee1a0834910a1 0x88c1148913051d) (w 0xe7433a49bd841e 0x270619f89aa937f 0x1c224e1c5250af5 0x12f421a49c58efa)) (q (w 0x27264a98708938f 0x27361dc89cb865a 0x1f6a4e7c5cb0cb1 0x3e43ee49d18692) (w 0x275617b828e93a7 0xade15d82b70659 0xf3a4ebc3e509b9 0x7740d649d9860a))) (q (q (w 0x277625e858293b7 0x1d824efc0f910a1 0x278e3a689e18efa 0x1aea336c5ef0cd9) (w 0x3e40a8469d8d3a 0x279607c88868d77 0x9da4f3c0f91111 0x3e444249e98452)) (q (w 0x27b639e856293d7 0x10e4374873b0e51 0x3b419049ef84f6 0x27ce076801493e3) (w 0xc9a23ac47509c1 0xdfc33449f58446 0x9ec35086ea93ef 0x27e61c586688dd7)))) (q (q (q (w 0x27ee2b089a51281 0x135a4e9c0f313a5 0x7743fe49fd8a66 0x10cc22c843493ff) (w 0x280e3bc86f49403 0x158a502c4fd11c1 0x14cc4fc4a078a82 0x3fc1c5832093f3)) (q (w 0x27164e2877a9413 0x8044384a0b8772 0xc1413b4a0d90f6 0x28462b78668941f) (w 0x284e0fa81dd1015 0x2856107821104e5 0x1d3250bc2a3051d 0x1ba413d4a198efa))) (q (q (w 0x1dee4f0877a8dd3 0x19ca4f0c5030afd 0x118c31a4a1b8ef6 0x1404230844c943b) (w 0x287e2c085830906 0x138a510c9c512c9 0x1cf4511c6ab0e5e 0x7cc0788154944b)) (q (w 0x230c4b98808944f 0xc1413a49739066 0xe141e74a298b9e 0x27241da4a2b83e6) (w 0x28be32088e4945b 0x28c635586fd0661 0x27ca519c64511c9 0x14c44eb49f38202)))))) (q (q (q (q (q (w 0x28d60e8856093af 0x1f22195c9c90655 0xd044374a378c82 0x190c3e94a398f76) (w 0x28f61ce89cc9477 0xcb251fc39d0659 0x1dda520c39d145a 0x1de436d4777932a)) (q (w 0x3bc0aa49958dea 0x1b743b8870c81df 0x291623185fe9487 0x1c1c27486a90e6d) (w 0x29261f58596948f 0x1382525c6450f91 0xcb438286a70e6a 0x1cc2353c39d0a82))) (q (q (w 0x29363bf87318ee2 0x1cbc2704a4f89c2 0x1dc438d472f8d56 0x1064529c74114a3) (w 0x1c0252bc56314ab 0xcb4380c77f0ee2 0x19c3c34a598cea 0x165c15485fe94b7)) (q (w 0xe241474a5d8b26 0x1b763b886dc94bf 0xddc52f4a618eca 0x298e2a084e094bf) (w 0x14860b185210a0d 0xc82532c39d0771 0xe341474a6786ae 0x269433a437986f2)))) (q (q (q (w 0x1a7e350869e94d3 0x165c15186311489 0xcfc114859504ee 0x29163a2855c8d43) (w 0xf6c2c94a6b8f06 0x1cd63a3873494db 0x86c1294a6f8e0a 0xe7452c4a718b72)) (q (w 0x151c1d38a5894e7 0x29de4da83b494eb 0x26cc2af4a798abe 0x29ee24e85649367) (w 0xa8e31e82a30c69 0x180253ec9a30abd 0xcc253fc6350546 0x44c2738a8194de))) (q (q (w 0x2a16278885a9507 0x1c7a4a2c10d1289 0x2a263708a878e8e 0x1274545c2570832) (w 0x1b1a546c2e30b7a 0x2a3e09c86c78d52 0xf3c1e683810755 0x128c2b14a9183c2)) (q (w 0x1a5c34a80009527 0x131e2638634952b 0x180254bc93f0271 0x2a6631b863d08ba) (w 0x18f254dc5bb082d 0x18c09b4a9d891e 0x2a6e0348a9a953f 0x95c371c6a90dc5))))) (q (q (q (q (w 0x1c1e35487069543 0x2a8e2b28a530825 0x2a9624e85bd0831 0x1aa437d4aa780d2) (w 0x1b9e373827a8df7 0x2452554c069082d 0x1c9421c4aab8b76 0x2ab61b7828e8e4b)) (q (w 0xe1e1c38375051d 0x1d9a557c49f0f59 0x2ac63a187678ed2 0x24ca559c5650c52) (w 0x141a55ac9350cf6 0x1de435f4ab782c6 0xb8c53846f58dea 0x18a4354876c8ef3))) (q (q (w 0xa9419046a98e26 0x1c763b4871c94e3 0x2aee09c8ab98d86 0x1aae35586fd147d) (w 0x2af60ec85630e7a 0x2afe24e84a30f39 0xee2560c3571481 0x1943c84ac38e1a)) (q (w 0x2aec5524ac580d2 0x24f42b24aa580d2 0x1a544af4ac78272 0x42c19946958d2e) (w 0x7640e687e08d2f 0x2b264aa813692bf 0x1a4634986910001 0x1b7a349c3a70d2d)))) (q (q (q (w 0x2b2e36186df8ed2 0x1392566c1cd0abd 0x2b3e0898a819502 0xed2568c0630f3d) (w 0x29d44044ad386d6 0x2b5e087813695ab 0x251256cc1eb078d 0x1dc436049458382)) (q (w 0x4cc56dc70d0d83 0xcca56fc3b915bb 0x29f45314ae18736 0x4344004ae38a82) (w 0x2b9e02f813895cb 0x25a409b4ae981ba 0x187c2b14aeb94c6 0x2bb632288968c3f))) (q (q (w 0x19144574aef90de 0x2bce320886095e3 0x165a57ac73d0abd 0x2b6c09b4af787e6) (w 0x1a457dc3bb15f3 0x2bfe034813695fb 0x2bd60e6851315e9 0x952580c0dd0271)) (q (w 0x2662581c21b0b76 0x268c2b14b058c86 0x2ae409b49a389ce 0x2c261f984dc960f) (w 0x19d2585c645122d 0x15044364b0d8a8e 0x57c0684b0f90ba 0x2a3e54787489623))))))) (q (q (q (q (q (q (w 0xfac589c64110f9 0x2c5e3be8718962b 0x30c05d845f0989 0x2c663be86d888bf) (w 0x19ec31e46fd8dfa 0x2c761a486589637 0x21b258fc39b0659 0x2c860aa87ad010a)) (q (w 0xd24591c08b02a9 0x29bc2724b2589fa 0xdec5564b27866a 0xcae19583b8955b) (w 0x19f4594c6431269 0x118c2ca4b2b921e 0x2a2420b4b2d8b2e 0x2cc65308256965f))) (q (q (w 0xeea56ecadd0775 0x19d2599c36b0396 0x4e259ac54d0742 0x16f412b8b379596) (w 0x1a412b4b3980d2 0x188a59ec5bd1677 0x15342734a1b9436 0xbc45564b3f87fa)) (q (w 0x19625a0c3cd0796 0x163418f4b4389da 0x4c25a2c6590cce 0x18143384b4781a6) (w 0x5640ad89ee9693 0x56e3bd862682b3 0x1dc43bf4b4b8ce2 0x1a4031879c969b)))) (q (q (q (w 0xdfc4958aac969f 0x2d4e3a3875296a3 0xe061b88381051d 0x1c7a5aac3db0b31) (w 0x8c418f471f96a6 0x1a2c5a14b538502 0x183c30889ee96af 0x27ce1ec89f296b3)) (q (w 0x278e31189e30b3d 0x188c5adc7710ec9 0x15244f74b5d8e9e 0x114c2f383a3074a) (w 0x188c339867108de 0x1dc43b0877f0c4e 0x16943a6874f0efa 0x189a229c605047e))) (q (q (w 0x2d742d0446f8ec2 0x1140a94b5d8bc2 0x2d763028b5c96bf 0x3d40aa80270645) (w 0x25062a6894096c3 0x19e219ac7030669 0x2d8e3a787710efe 0xcd61d381170669)) (q (w 0x16825b2c0f90645 0xe9c2a68b6796c6 0x2dae258858296d3 0x172c4934b6d8a52) (w 0x2d343a74b6f91d6 0x220c4b687fe969b 0xbfc1d5496d90ea 0x1d425b8c3cb079e))))) (q (q (q (q (w 0x12ac2c047518ed2 0x2c6658c874c96e7 0x160a5bac08101dd 0x153440a4b77891e) (w 0x53a5bcc8ff126a 0x13625bdc153004a 0x3dc0aa8b7d8052 0x2e0601484dc96ff)) (q (w 0x1c6a5c1c0f90641 0xafc1e6471b96b6 0xdec55683ab16b7 0xf3c17e83aa970b) (w 0x29c1674b878796 0x2ab45c283ab05e2 0x168a5c2cb8706f6 0x14943344b8987ee))) (q (q (w 0xc9a5c6c6851717 0x199a5c7c025004e 0xff44764b918bde 0x3e426c4b9391fa) (w 0x2e5e22e8582972b 0x1eb234fc69f0001 0x2da25ccc93305ca 0x45c4094b698c0a)) (q (w 0x2840614b9b913e 0x2e7e1438390973b 0x19da5d0c22d0645 0x18141db8ba3938a) (w 0x189c38d8418974b 0xc8a38dc4a10c0a 0xc0934a7194e2 0x1cd42744ba7800a)))) (q (q (q (w 0x14a42fe4ba98f06 0x199c3348b450552 0xe845d24bab863e 0x18143114ba58a9a) (w 0xb8c17087a8975b 0x1c4e38a8712975f 0xeda5d8c785076e 0xff42d143b78742)) (q (w 0x13641f582309767 0xb944984bb58646 0xb943d24bb78f56 0x2c0914bb9923e) (w 0xeac1e64123824a 0x2c5c20b412583de 0x1dc43a7474d8e9a 0x1dc61078b648e9f))) (q (q (w 0xa3a58bc52509ad 0x10da5ddc38306e6 0xb9445b4bbd88f6 0x2ec459a4bbf8f2e) (w 0x1c543684bb18742 0x2f062c586648da3 0x1f7a5e1c4f7139d 0x1fba5e2c8a106d6)) (q (w 0x1f9a5e3c92106d6 0x26425e4c8ef06d6 0x282a5e5c4ef0a4a 0xf3a5e6cb350742) (w 0xc825e7c37b05fe 0x153433a4bd186fe 0xac153823097a7 0x177430d402b841e)))))) (q (q (q (q (q (w 0x102e1ec840a8c37 0x9321fac3d707e9 0xf64204424d8422 0x17f62ed85fc8813) (w 0x18022ffc5db0bfd 0x83c11846018bb6 0x8be107822e8463 0x8d2119c20f0465)) (q (w 0x1a1c5e14235841e 0x252607889489787 0x17aa2f6c5d70bd9 0x83412445eb8bae) (w 0xf8e1e983e28493 0x185a30ac5d90c29 0x176430946178bb2 0x87e105821e8c27))) (q (q (w 0x289a110c20b0441 0x16b45d94a278672 0x2cfe0868b3e97ab 0x287a5ebc11715c1) (w 0xa2c5a94a1f87ae 0x2e1e0f58b8696a7 0x259a5aec5ab16b9 0x152c23a49678892)) (q (w 0x2d662ec8b5888eb 0x1c6a5c2c1eb1709 0x16cc229471b8b62 0x258e105896288a7) (w 0x234dc69b0001 0x1b9413d40018d32 0xaf637682bc84f7 0x10e234cc7230871)))) (q (q (q (w 0x1ca421c46e58e4e 0x10e639584388ddb 0x11e63be872d08f1 0x1b1215ec7690579) (w 0x1d1c36746c58e8e 0x1b3638a86cc8d9f 0x9ea358c7150d61 0x1dd434c427b8ee6)) (q (w 0x1ad63b786b48d33 0x236ac76f0da9 0x1d7437240018eba 0x1abe39d86ae8dcb) (w 0x1a6a364c73b0d91 0x1cec376469b8e76 0x1c5646980148ddb 0x52221c4430029))) (q (q (w 0xf4400a43d787ae 0xf661ec801487a3 0x5221ec43d0029 0x216400a44498892) (w 0x1c9e46580148e47 0x52394c8bf0029 0x236c00a472b914e 0x1cee46f80148e5b)) (q (w 0x523a3c8d70029 0x223c00a475d9186 0x1dbe46780148ed3 0x523b9c7c10029) (w 0x21d400a4775918e 0x1e6e3cd80148efb 0x113200ac7e50029 0x20ac22640138026))))) (q (q (q (q (w 0x26004844c8f83 0x1f02007c00f0899 0x210c38a444d9086 0xf4641483d08e2b) (w 0x1c9a391c81b0e45 0x20bc39447279076 0x1cae413872a8e53 0x1cea396c84b0e59)) (q (w 0x211c3a3473b909e 0x1d76419875c8e8f 0x1dba3b4c8230ed1 0x1ed43b9476f907e) (w 0x1dd641b87748ee7 0x1e6a3bec81f0ef9 0x1f6400a478f8f1e 0x1e6e21f8966802b))) (q (q (w 0x1fd2350c5c70d41 0x10da3e0c36306ca 0x1f9625e85c107d6 0xc8c53880270461) (w 0x21661cd896e9057 0x1e1443ac707065d 0x45c1d38941111f 0x22fe1148322914f)) (q (w 0x230e2fe82ad0cd1 0x231e139829d0469 0x1c8a465c3a712dd 0x10d2467c0e901ee) (w 0x21fa469c4bd0b9e 0x21fa46bc87707fa 0x228a46dc8850c0a 0xc8a46fc3a10736)))) (q (q (q (w 0xdac3ee4941844e 0x230c332496786ca 0x199426a84631187 0x2f6e284856097b3) (w 0x29ea5eec5330cd1 0xbc18f4bdf83b2 0x106a5a9cb5317c3 0xaa42fe4be3893a)) (q (w 0x199c334831f08ce 0x2d4e5a9832097cb 0xbc617e82f1051d 0x16825f3c1071529) (w 0x2fae3028be9847e 0x10e25f6c53d0ce9 0x4e25f7c4950932 0xca412b4bf181b2))) (q (q (w 0x19bc2b14bf3826e 0xb8c1dd466f8c4e 0x175c2ec862297eb 0x834105825297ef) (w 0x1b8c3638bf297f3 0x1d243b6866e97e7 0x47400086b88cdf 0x1d5c2f6411d807a)) (q (w 0x15c34f46b98dda 0x26942af4bfb80ba 0x178c305843897fb 0xcba2f1c6290c4e) (w 0x8f434f8bff820e 0x2fec12c8257043a 0x14f42af4bfb97fe 0x2fb45f785e29803)))))))) (q (q (q (q (q (q (q (w 0x435b45e397f6 0x1ade2868c008003 0x10c423282fd0135 0x26a17ec0bd0186) (w 0x36408e446588ca 0x4e409b825701aa 0x168208ec6e30d8e 0x3540994c018c0a)) (q (w 0x1a543734c03820e 0xee41ca839917e6 0x2fe438983bb06ce 0x1a563638c030dc6) (w 0x19da601c23f0b45 0xf42602c3a70a8e 0x10c2603c0ed0202 0x1b8c5fd4c09880e))) (q (q (w 0x3fc26b4bfb8e0e 0x26e2606c5331817 0x40426b4c0f8a5e 0x304e06a869a9823) (w 0x1caa60ac6050b3d 0x305e004800f0026 0x106c12c85870c51 0xcc22c3c069093a)) (q (w 0x3c39d423d847a 0x31260cc92f0012 0x2e72048c09100fa 0x43c5f34b9d80e2) (w 0x306e085832e97cf 0x19d260ec6d1033d 0x34c26b4c1f92e2 0xacc15a86729843)))) (q (q (q (w 0xba413d86ee9847 0x17741648a5e8ddf 0x82c12a4c258422 0x40714c27841a) (w 0xfe01f85a28003 0x11ce23984770b3d 0x4e409b80c70d3d 0xfa128c251043a)) (q (w 0x1244392403f807a 0x1ce406a85149853 0x30ae39286e5152a 0x19c2616c5d90ce1) (w 0x30be2a2856308e2 0xf5a618c0c70001 0x127c20d4c338066 0x30de2fb8230986b))) (q (q (w 0x95256bc05715ad 0x3c3934c39803a 0x96261dc0090026 0x30c261ec21d00ba) (w 0x95c09b8139007a 0x404396403d97f2 0x4e456582589863 0xdfc4258b50987f)) (q (w 0x30ce1078c3296a3 0x305a01ecc3d0079 0x118429b4c17916a 0x12bc0604c3d89b2) (w 0x1d7c3094c418152 0x1d7e24784348c27 0x1ba2621c93d026d 0x1d72622c2d305b2))))) (q (q (q (q (w 0x23ec0098009001e 0x294e529841a988f 0x307c3844c498ac6 0xee45218256983f) (w 0x3b45388bb49897 0x1c4c1da4bb592f6 0x295652a8564989b 0x26fa627cc1f0769)) (q (w 0x2b6c09c4c5192e2 0x314e4b8867695b7 0x2fa262acba30771 0x254c1974b6396c6) (w 0x316658c825698af 0x316e361871d0835 0x19a262ec3e1082d 0x8fc12a4c5f8a12))) (q (q (w 0x2b26564833298c3 0x1a4a631c6030ce1 0x2556085813712aa 0x1a4c632c70112b5) (w 0x2e2650c8b8898cf 0x135c26c846107e9 0x31ae00280ed18d3 0xfd25fecbfd0ce9)) (q (w 0xe741974c6d8012 0x31c6383875498df 0x14f43764c73865a 0x94412a4c758a8a) (w 0x1b1c3718bfb15ae 0x151429e872484a3 0xf745f38a5917f7 0xf861ce8ac907c2)))) (q (q (q (w 0x1c8463bc7070659 0xe742dd84970836 0xa6c5204c7987c2 0x8743a585890bd6) (w 0x10e43ab8be704a2 0x14f463c8c7517f6 0xe7456485bb0a8a 0x8761ce8a5907c2)) (q (w 0x3062128ca430761 0x1cf214dc92f0026 0x26d42af43e198a6 0x8fc62c85a28b13) (w 0x1b1409745eb8b5e 0x16f4555474b8e0a 0x2aae56581368eaf 0x1d9c2c34acb84ae))) (q (q (w 0x1c3438786dd14a2 0x2fce5f983b88b0f 0x2fca60cc5090abd 0xb8c2b187490e26) (w 0x314e18c866897e7 0x2e145a082cd1559 0x157a5c2c1eb170e 0xbcc1474c598a26)) (q (w 0x83c18f42ff85fe 0x31ee0fb83ce98f3 0x4e463ec93d0ac5 0x294e529855c98ff) (w 0x320607f81010029 0x23ac4038b850f39 0x2e143d14c83905e 0x3c3a34c859226)))))) (q (q (q (q (q (w 0x1c22643c9270026 0x19044884c8998ae 0x323655885609917 0xfa625a83e9086d) (w 0x3202647c6410e4d 0x19043964c8181da 0x324e1ce8c569923 0xfa2561c6c11585)) (q (w 0x130421a43e980fa 0x10ba64bc071192b 0xee264cc4350052 0x326e1ce8c930e12) (w 0x136264ec23f0655 0x8fc6254c9f81da 0x2f865f083209943 0x2462651c1050665))) (q (q (w 0x28841dc4ca58c82 0x32a66388332994f 0x26962af89a50ce1 0x24d2655c48f0ac1) (w 0x32be48c8cad8c82 0x23fa658c3a7111d 0xc82659c8f50c82 0x23d265ac0ff070e)) (q (w 0x8fc47b4cb78c82 0x23e44608831043a 0x76447a80690c3a 0x24044708cb71126) (w 0x47401e421d9156 0xe8433786c70dc6 0xb8c2c383b9073a 0x240410e88fd093a)))) (q (q (q (w 0xc4447080690b76 0x76447a88c11062 0x28405d403d9156 0x8763a7870c823b) (w 0xc6426b45878b42 0x19be27886590cd2 0x8c421784d30649 0x2c6c2fb8663090a)) (q (w 0x19ec4bd866f0c7e 0x10d265cc4a709e2 0x1d5402985a307ee 0x32e416886951896) (w 0x23dc25385af047e 0x240462387e9073a 0x19bc297851d0a66 0x23e4460824f09e2))) (q (q (w 0x22ac0ec867b11ea 0x1a566598893007a 0x25c436e87670bc5 0x1c24386870f12a6) (w 0xb8c480839d0772 0x20c434a88fd0b72 0x76447a88f91182 0xee22f1c8931156)) (q (w 0x24041ce8beb043a 0x172c47e88f705c6 0xf444985e30b52 0x202201ec8ab03b2) (w 0x30dc18f421d8216 0xdfc2f1c66717c2 0x93c3448cb711fe 0x2f9234ac03d0676))))) (q (q (q (q (w 0x32dc47f867f06fe 0xf601e833b0d2a 0xcba34ac0651869 0xfd261ac10b0736) (w 0x11cc2b14c3788c6 0x42c1cd81a088e7 0xe64122832c9967 0x2f9c12383309973)) (q (w 0x32ee37486e70d36 0x11cc238846d0b3d 0x1bc03d872a88db 0x11ce3ad861488e3) (w 0xf541e984111179 0x2b860858ae08c2b 0x196265ec3eb0461 0x273a65fc5cb0d12))) (q (q (w 0x127c2b149cf89e2 0x136a661c1d71983 0x8c04d4cc58b22 0x552011c0c10186) (w 0x1602663c08101ee 0x53a664c551094a 0x120c2054ccb81d2 0x333e2698430999b)) (q (w 0x55250dc5e11435 0x1c8a668c08101ea 0x2842669c11f0242 0x1a043324a118ad6) (w 0x335e29284dc99ab 0x295a66cc3fd0e35 0x28942af4cdb87fa 0x337e03c815499bb)))) (q (q (q (w 0x794670c12102a5 0x181433b4ce380da 0x339e1d0854719cb 0x33a63138ab10ac9) (w 0x8c22f1c5e317c9 0x552675c0330b1e 0x32f2021c14f0086 0x29c41184cbd87da)) (q (w 0x150c2b14ced8646 0x2d342d04cef838e 0xdc41788a9099e3 0x33ce08984e286e3) (w 0x182c1fc847508f1 0x26a42cf44759296 0x188267ac4e708f3 0xdc45c34cf78ef6))) (q (q (w 0x33e65388cea86e3 0x13ac67dc3eb09a9 0x33660328cd899fb 0x106267fc94b09c9) (w 0x12f431f4d018e32 0x34165268b489a07 0x3372683cb4d0ce5 0x1602684c50b0a76)) (q (w 0x8341964d0b897a 0x343e08984e49a1b 0x104c688c0650f31 0xf4c1ea848f0986) (w 0x344668881369a27 0x23724ecc33713b1 0x1a2c2bf4d15873a 0x135401884d69a2f))))))) (q (q (q (q (q (q (w 0x346e1008d169a33 0x1e1436883a7033d 0x3ba68ec95b0a8e 0xc0c3cc40ef80fe) (w 0x347e029806504ea 0x348600288bf07e9 0x29c2e6842b017d 0x30cc0b5802d04ee)) (q (w 0x297c1768d2107a2 0x20a4190838b06a2 0x5ae21f844511a2 0x10ae3f181631009) (w 0x5aa691c0db10b2 0x136c6918873067e 0x34c42b879909ae 0x4cc029806900ca))) (q (q (w 0x44c28181d9026e 0x343c39b86c70e0e 0x5ae2ac83d5117a 0x734692c0db0265) (w 0xdfc1c288730fc6 0x5ac452867f0cd2 0x1cdc36381130a06 0x4ca0b5c3d51a1e)) (q (w 0x7342154d2783b2 0x1a442b442b8382 0x2322694c33f026e 0x34b61f98d2b8c82) (w 0x1a442b8d2107a2 0x1b1c6948c07026e 0x22f41ea8d0f0e6e 0x10ac60384db0226)))) (q (q (q (w 0x5ac46c864310e6 0x5ae4608503087e 0x10ae2768c0709ad 0x348606984ed09ad) (w 0x34be68b8d151149 0x348409981b509da 0x1b1c0b588c5065e 0xf5468787370e0e)) (q (w 0x230408985030a0a 0x348635184e882d7 0xf42698c4f11a31 0x34c426b8d33819a) (w 0x1a8a698c50309e2 0x5aa69ac541073a 0x300c42b416b9a62 0x127446a85cd119a))) (q (q (w 0xf4c1ea85a90822 0x34ca698c7510e3a 0x140c27a84d71a32 0x5ae446816b0f7e) (w 0x45c59a854d1751 0x21d439b4ba987aa 0x34e633f89f69a6f 0x34ca68dc4fb1a35)) (q (w 0x3d41e84d3381ee 0x34f627789909a77 0x137269fcd0f1181 0x22f26a0c0fd07da) (w 0xf544ba4d43897a 0x298c2a086a292eb 0x307439b4d4587aa 0x25d42a18117183b))))) (q (q (q (q (w 0x7d40f4816c9a8f 0xf5460e84e89a93 0x352e1ea84e4983b 0x3536009800907a1) (w 0x234422d8d4f8956 0x160424081b29aa3 0x7cc0f3816c9aa7 0x355e154822e9aab)) (q (w 0x1f8a6acc08b02a1 0xf546014d5b82be 0x357e1c286689abb 0x34ea6a7c4b71a9d) (w 0xfac26c4d3b819a 0x358e65e84d89ac3 0xf42335c5330cd5 0x350a6b2c0cd01fa))) (q (q (w 0x341c2cf4d139a26 0x44c69b4d438c0a 0x35a61148a489acf 0x20126b5c5ef0b29) (w 0x35144604d5b9ab6 0x34626b6c8dd073a 0x35be1e884ed0a4a 0x22346b78d6d1189)) (q (w 0xcec5f04d6d914a 0x35ce33f86689ae3 0x35b46bac533070a 0xc142e385fc9aef) (w 0x35e61a283c90cb2 0x4ca6bdc6451191 0x35fe6878d7d92d2 0x360606d88c10226)))) (q (q (q (w 0xf2a6c1c3d5039a 0x360c3df83471aaa 0x35c44398d6f118a 0x1f8c0b8835106a6) (w 0xf446b6867f1aee 0x23a6aac16b111a 0x35e426c80b70852 0xf241e5865902a2)) (q (w 0x251a6b6c34709ea 0x21cc46080db1afa 0x6ec1ea8321128f 0xcec4a34d6f8216) (w 0x35b43df810b1ade 0xf5429288c50376 0x20143f184670cfe 0xa041a9816702ca))) (q (q (w 0x59606780cd000a 0xf2c1e782c1142d 0x5ba0b3c8d11052 0xd1c0b381f303ce) (w 0x60c6c087e2928f 0xc840b38873036a 0x59e4a387bf07aa 0xf540e68d7d09c9)) (q (w 0x35b629288c4942f 0x285e08980db142e 0x230450b85330fc5 0x1efc0b3833b10e6) (w 0x19a43338165128e 0xc820b2c0cd0cfe 0x2b8c46e41678682 0x74c6ad494787aa)))))) (q (q (q (q (q (w 0x14244a38a17838e 0x251e06684d71ada 0x44c6adc4f50f7d 0x356a43ac73710ea) (w 0x34541ea88751a1e 0x59445288c1128e 0x21d62768b1682cb 0xc824a3cd7d09d1)) (q (w 0x21d44624d5b8676 0x1cdc383896e9adb 0xbac0474d6f89d2 0xf340a584fd05e2) (w 0x5bc1d581e7029e 0xe141c18bbb068e 0xd4446888290cfe 0x285c1ea8ae28297))) (q (q (w 0x2c5c26b88c50a12 0x229446e80cd09ea 0x334002814b1182 0xed2067c165019e) (w 0x72c1ab87131a2a 0xf543f18d0f0e6e 0x13b46a388c48297 0x201426b839b037e)) (q (w 0x23040a5815f030e 0x35fa0a5c0cd02ae 0x35b408983d5039a 0x1f8c43988c101b6) (w 0x52c452838506fe 0x3340b280cf0f7e 0x33e0b5888d1aaa 0x52e26b846109b1)))) (q (q (q (w 0x347c16883bb1149 0x34a4034885704ea 0x59609b80531a62 0x13c40b7cc3d09ad) (w 0x1ccc11b8165117a 0x1cdc08986c70e26 0x301c46083d51a1e 0x73446c864310e6)) (q (w 0x44c54087e3118a 0x22920b2c8c107aa 0x5941ab836b1ab6 0x23643218873180e) (w 0x190c43941658fc6 0x34cc27a816e88c3 0x11820b2c1650f7e 0x34b426c4a178682))) (q (q (w 0x359406788d909ea 0x34b446c4ae387a2 0x33c0b28d6509b2 0x301e1e8888d02d6) (w 0x21ca61ecd5d10ad 0x34b63218d159ab6 0x34b6696837d08c1 0x9cc13b82bf070d)) (q (w 0x20a4694822701f6 0x1a442b846111a2 0x22940ec813700a6 0x1ccc3638d311a5a) (w 0x22f40898d0f0e6e 0x1efc60384f11182 0x23641ea83d115c6 0x33c0b28d65118a))))) (q (q (q (q (w 0x2372571c88d02d6 0x1efc08981c11a3a 0x301e46284f51182 0x7041cd8d471181) (w 0x59c6ad87bf114a 0x135c0c3864310e6 0x2b8c0af8805180e 0x55c44681651aca)) (q (w 0x231406788d902d6 0x2b8e2da8d5c82cb 0xed2603c1d91149 0x173461e4d2d9912) (w 0x71c2af4c3d8b52 0x355617083b89a8f 0x215a6a7c8d11a9d 0x16cc0fa88bd164a))) (q (q (w 0x23341a883910b62 0x34ec46a816714e2 0x190c32c88730d0e 0x13ec46c83af142e) (w 0x1a2c32c4d658b52 0x35c627d83471adb 0x16a46b88d651149 0xe6c08b8d6e9acb)) (q (w 0x7d40c3857e9adf 0x59c53883510722 0x2d342cf4d7789f6 0x350e1ea8d429af3) (w 0x1a1c46a8d7d919a 0x190c4398d3b1aee 0xebc6b288dd073a 0x33c46c8165142e)))) (q (q (q (w 0x6940934d3b911a 0x22c5928153019a 0x16c42d988bd10ae 0x16a432c856f119a) (w 0x59450b84fb1afa 0x33c46c8d3b073a 0x30f446640cd911a 0x33446a86870cb2)) (q (w 0x13ec4df877f0e9e 0x33c46c8165142e 0x237469d8539111a 0x6961c983cc819b) (w 0x1e04313867305a2 0x167c50c87510ec2 0x354446a88cd0c0a 0xf5468d8581091e))) (q (q (w 0x804345834709f6 0x2d222b7cd710b52 0x285e1ea86051af2 0x148c26c8b7f07e9) (w 0x2f0c2df85831a66 0x233450b88d51a9e 0x804345834709f6 0x15bc29c8d710b52)) (q (w 0x5ac06688a511ba 0x2a1c54d40cd82ca 0x215c4648d5d0ea6 0x172c2e685bf117a) (w 0x11822b7c3d307aa 0x26fc54dc8a50676 0x118261ec7510f02 0x357442b8d33867e))))))))) (q (q (q (q (q (q (q (q (w 0x15bc5a18539187a 0x1d322b7c8cd0d0e 0x233442b8d5d00d2 0x22f427686590b9a) (w 0x1a1c1e983d51786 0x290411f88cc8e9b 0xcec42b88a506d6 0x1f8c3218873067e)) (q (w 0x16042bd81b50306 0x1d3427681838d0e 0x30722b7cd4f0ade 0x352a3a6c3a70a9a) (w 0x2334089860508f2 0x2bda23cc3d51182 0x57c1e88c3d845a 0xdac0df87e3100a))) (q (q (w 0xe7438983b30772 0x15bc23c88d487a3 0x5ac0b280cd0f7e 0x15be44680cf11b2) (w 0x2d0a69dc11309d1 0x10ac4394d4b8b52 0x10ae6a585690c86 0xb8c2dc83d11191)) (q (w 0x1e1419f885707a3 0x16a432189bf10e6 0x23326a5c42b0a72 0x22941a288570b66) (w 0x34fa215c42b1a96 0xf5469d4d3f87aa 0x306e1d38c1a9a97 0x2d0a6a8cd4b1181)))) (q (q (q (w 0x26fc4528d658676 0x21cc6a887350f06 0x10ac46a86870c86 0x60a215c5a90a72) (w 0xf4446a4d519a9e 0x229442b84ed1aa2 0x10ac2d4833b067e 0xf4632188730e6e)) (q (w 0x2354466839d12c9 0x19643458687114a 0x1e0c2d483d109da 0x148c26e43d18e6a) (w 0x15bc1e88d3e8857 0x1efc0b580cf11b2 0x3364468165019a 0x343a067c64311b1))) (q (q (w 0x23720b2c7530e6a 0x7b42c040cd819a 0x1e6457084c3100a 0x174c3aa82e10e0e) (w 0xf546ae823f0bd6 0x5ae464824f0b52 0x350a1e8c5b111a9 0x1b3c382456f8b66)) (q (w 0x30d41cd819f1a7f 0xe746a14d518216 0x30741cd88a49aef 0x307608b81b503f6) (w 0x15fa4a6c94d1a1d 0xcec6034d7983c6 0x13b44624c079a52 0x22942d88d769a53))))) (q (q (q (q (w 0x1a1c34588dd11aa 0x19a418c8b169aef 0x3a6bfc5250cb2 0x160c282847d096e) (w 0x4840d94d818afe 0x4da6a4c00b1a92 0x7b46884d8380ca 0xf442084d11836a)) (q (w 0x160424784ab07a3 0x1ccc363871d1a22 0xf4c1ea8d0f0e6e 0x35243df81130aa2) (w 0x5c42a880ad06a6 0x148c293800f02da 0x34a400588d10a06 0xf426a4c8c51aee))) (q (q (w 0x34442c18d81091e 0x1cdc39986c70e3a 0x23441ea81131a1e 0x16c450b4d1187a6) (w 0x360429c88d511ba 0x34443df81e90afe 0x11f42ab4a1791a2 0x34462bf85830a0a)) (q (w 0x36064528ba911b9 0x5b26c2c8050402 0x55c29c8505183a 0x344c1e84c1d900a) (w 0x1c7460e857b091e 0x36143df8d0f0e66 0x35dc6a48a171a22 0x231400583d307aa)))) (q (q (q (w 0xf4646088cd1a52 0x34440da874d11b9 0x45c69488c502ae 0x22923a6c8c1100a) (w 0x23745d486431a2a 0xd44296818511b2 0x1d34281817302da 0x230440288c50016)) (q (w 0x5b43458d8082db 0x5b646288c1100a 0x16ac03b86a11191 0x21cc2b78d4310ae) (w 0x23544528643073a 0x1a1c34588dd11b2 0x34820b9c8d10cfa 0x1efc08981830a72))) (q (q (w 0x235425e8bc30682 0xf544e088570ade 0x23220c1c461073a 0x235411f82e516ba) (w 0x2f0c42b87990b8a 0xcec4e08b850cb2 0x60c452864310e6 0x2eaa0c1c8d11052)) (q (w 0x61619d837f1786 0x35fa230c39d0add 0x229423088d50b96 0x23444e08857030a) (w 0x10d450f84368e9b 0x270a50bc07503d2 0x234c21b8a1f0346 0x12f450b834b00ee)))))) (q (q (q (q (q (w 0x33ea50bc0cd11a2 0x16ac4648a1f8a4a 0xcbc38187510b3e 0x215c1a487bf0226) (w 0x285c46a860508c2 0x1d341ea83af073a 0x5b40c188d90cb2 0x34a41e888bd02e6)) (q (w 0x33446088cd118a 0x140c68b474d911a 0x33245b6800f0a0a 0x118442b450383de) (w 0x1d342e585d111aa 0x60c46c8503114a 0x22f40b9816d11a2 0x23344628d2907a2))) (q (q (w 0x5b644680cd1182 0x5ce46c85c51a55 0x2a6a0b6c16d11b9 0x29620c1cd45073a) (w 0x2b3a1e8c39d047e 0xd143df8857047e 0x164a281c3d5068e 0xe746a2474d87d6)) (q (w 0x196446e8503114a 0x2a6e1ea8d0e942f 0x2eae452877910e5 0x307611f85030682) (w 0x5444c380f91755 0x1efc03a8121183a 0x1d4c37187351536 0x215c11f8d5d0eaa)))) (q (q (q (w 0x172c2e888c911aa 0x33450b85a90b8a 0x5b4466888d1182 0x140c5eb88a49757) (w 0x8fc6ae85a90cb2 0x1ccc3a887370e0e 0x45c1ea854309d2 0xd1442c88a4983b)) (q (w 0x1c1c60e88571356 0x45c2a184e90e6e 0x23041ea8bab100a 0x13c40b688cd111a) (w 0x307653188dc9757 0xf5457187530e6a 0x30761ea8c1c9a23 0x1e6446a83070c79))) (q (q (w 0x123c24f849d0c06 0xf4c1ea84110b3e 0x76408981369a27 0x140c1a488a50f7e) (w 0x180c2d3823704ea 0x1e64183806f0c7a 0xf54247840f093e 0x16c446a87370d8e)) (q (w 0x1c743a88d311a26 0x9d2207cc1d0e66 0x169c46c82371a66 0x18f431f86030bde) (w 0x281c46e450387aa 0xc143cc88a503b6 0x281e2d888d5060e 0xd4c51f83c91149))))) (q (q (q (q (w 0x92c112828f06a2 0x9d413b88dd046e 0x232446888290692 0x8dc5674d158b5a) (w 0x34861ea83451a3e 0x348c4398c0713d1 0x3c69088a51a4e 0x1943cc84bb095e)) (q (w 0x140c68a87bf0226 0x103c2098053140e 0x16b42d888c911aa 0x1d44698873d1a26) (w 0x252c38386c70e3a 0x215c60e87370e66 0xf545d588bd1a22 0x230406683d311a2))) (q (q (w 0x3360b688cd111a 0x2294207c541137d 0x298c526868911ba 0x2d22281c3d511ba) (w 0x298c52689e98a82 0xf5428188d511ba 0x2304466816d019a 0xd0c13a40cd911a)) (q (w 0x1724524416d80e6 0x29360eb8a92940f 0x135a5d5c0f313f9 0x6fc6a84c0781e6) (w 0x34460e583b4983b 0x64a282c50513c1 0x6fc1da49e186fa 0x353a68ac39b1a27)))) (q (q (q (w 0x1a044ce4d21801e 0x34a61f584dc9a47 0x25d43df81e91009 0x35324bac3d51a1e) (w 0xb1c1e64d2b801e 0x23446904d3384de 0x351622d8d218956 0x2304402811709d1)) (q (w 0x352629c83d50aa2 0x1602695c8d11a55 0x35166a28d2b1a92 0x34aa6a4c5510af9) (w 0x232a6a6c5510a9e 0x160a465c117148e 0x116426a4a4788b2 0x10bc03a840a9a9f))) (q (q (w 0x23020b9c173086e 0x229446e88051752 0x148c2be8d1b03d2 0x160c0f485569a37) (w 0x5ca6a8c43f0876 0x16ac45e88c907ce 0x10ec6be88cd1aee 0x22941ce868711aa)) (q (w 0x346c2918d510d16 0x346c6a8867d11ba 0x19f406741738a46 0x23046b38d4a9a37) (w 0x1efc46e8d51873a 0x52a6aec539111a 0x160c0da813301a6 0x44c39b86c70a46))))))) (q (q (q (q (q (q (w 0x23040b987bf1a96 0x35444524d4b8a72 0x14e46a5868b11ba 0x6526a5c1730f7e) (w 0x1e6429581f9012a 0xd5c1b582e70fc6 0x23640668d150772 0xe7434388d50cfa)) (q (w 0x22940df888d11ba 0x254c61a4d158d16 0x1a2c4528d150e12 0x78c2be4c35911a) (w 0x25944664d158a56 0x72c1da870912e2 0x201468a87e306d6 0x2354452839d186a))) (q (q (w 0x1a1c34588dd11b2 0x352c0b987bf0cfa 0x2b8c4664173911a 0x34562e588bd186b) (w 0x352c0b985230af5 0x30544664173911a 0x28641ea85a911ba 0x35460898c6e9a97)) (q (w 0xd241a287bf114a 0x169c11f88571acf 0x237446088cd0c0a 0x28646a5865907aa) (w 0x270a2d3c88d12a6 0xd241a288a51aba 0xf542cf85b310ae 0x1efa6a5c8cd0cb2)))) (q (q (q (w 0x229419883470226 0x359c42b8461047e 0x23646a587550e0e 0x230444686590c86) (w 0x22926a5c8cd0c0a 0xcfc19d885708c2 0x19646a58d5d90e6 0x352e46e888d119a)) (q (w 0x35de6a585c71af5 0xd1c3df81131181 0x118411f88a50662 0x1d543838d7710ae) (w 0x16a446e86050b3e 0x357444683d51a96 0x16026aec8dd111a 0xcd440281ef1a9a))) (q (q (w 0x1186230823f114a 0x229417384a10c4d 0x35360ff82010f32 0x34ac08b85511009) (w 0x160c29c850109d2 0x11e43df8d4d0b02 0x118442b89ab117a 0x1d4439a8d5d1182)) (q (w 0x2374302859f0ea6 0x1d840b9888d07aa 0x23346a585a90b4e 0x2374465880488c3) (w 0x14e41ea854f08f3 0x34ac2a884788b4f 0x230429c83d50b4e 0x5ac03488bc88f3))))) (q (q (q (q (w 0x1f8a0b5c5cb0b7e 0x2904402836b03c6 0x23046bf88d91752 0x229411f816b11ba) (w 0xd0419d88570f7e 0x33a0b5c1b5067e 0x16040b588730a4a 0x235446684790af6)) (q (w 0x33e446817308c2 0x16042c1854f1a89 0x237419a880512ea 0x1d4c3a887351182) (w 0x22f442b8ae3047e 0x33c32c8bc30b9a 0x223423088d5119a 0xab42ff40cf82e6))) (q (q (w 0x8a42ca831f02d7 0x16ac42b88c9067e 0x23546a1856f0b52 0x11e628b850688c3) (w 0x21cc1ce84611199 0x1a2c68d88dd114a 0x5cc067867d0d0e 0x286461a40cf911a)) (q (w 0x16f403384150e32 0x12b446a88bd0f32 0xf546958d21094a 0x11e20b9c48f07a6) (w 0x33c4468173019a 0xf4e2d38d2a82e7 0x22340b9847d1182 0x2a1c30a4173819e)))) (q (q (q (w 0x10562d8859f0ea6 0x237430283d5081a 0x146446c456f919a 0x21cc69586430a0e) (w 0x15bc45e89c1094a 0x215c067848f019a 0x11e4690417382e6 0x33c066817311aa)) (q (w 0x34bc2308872819b 0x1a1c2b985791a36 0x33c44680cd0cfa 0xf4a066c8cd11ba) (w 0x223446080cd08fa 0x123c2b740cd819e 0x12dc46a84b1117a 0x353a066c0cf019a))) (q (q (w 0x13b406640cf88b6 0x5ce27889aa819b 0x19621e9c2e30c4d 0x27a44664461868e) (w 0xf5427087350f06 0x237406688c50a82 0xf54302841488f3 0xe743394415917a)) (q (w 0x15e64d386768adf 0x10ca23cc4791181 0x22c41545a784c2 0x3e40a88d610c2b) (w 0x13a43df81050682 0x26fc3bf87311536 0x21cc27888dd0a82 0x33446283d50c86)))))) (q (q (q (q (q (w 0x23323ccc88d1182 0x334462888d142e 0x235433d88c10b96 0x193c19047e388f2) (w 0x236427887e2900b 0x19623ccc7990fc7 0x231444684f10306 0x1a2446085cb019a)) (q (w 0x11e446a8799114a 0x24ea0c1c7e311ba 0x1cd446088dd0a82 0x215c4668d150ea6) (w 0x1a241a386590b9a 0x235406688c5111a 0x1e660c188bd08f2 0xf5446086a711b9))) (q (q (w 0x1e6445280cd118a 0x215c44688cd047e 0x1f8e23c88d50b9a 0x231444685031181) (w 0x20ae23c88d5019a 0x2334464c23f0d4d 0x231444683d511ba 0x215c3cc88a5019a)) (q (w 0x1f8c41586590692 0xc8a3ccc4f51182 0x8a43f1c59709a2 0xf340da89429057) (w 0x34d445283051a3e 0x2b3c11b88dd0a82 0x1c1c197839307aa 0x2a6c3998d310e6e)))) (q (q (q (w 0x22f423c88d50a06 0x44c06688c50306 0x3363cc87bf111a 0x11e625d80950189) (w 0x1c1c0668d6711b9 0x1e643df8a9b0e6e 0x30d442b40cd911a 0x2a6c3998751019a)) (q (w 0x22f43cc87bf111a 0x10ba066c8c10306 0x74c1da418387d6 0x1e662a1855e8a07) (w 0x1efe04584f302a9 0x22362cb8d570b25 0x3582452c4bd086d 0x149426a48d581d2))) (q (q (w 0xa4018815091b3 0x285e16883b292eb 0x2a6e11480e70645 0x165a30ac61502a1) (w 0x1f42184acf89a2 0x14ac04a819095c7 0x275617589d49753 0x10dc24280470815)) (q (w 0x13fc21c4c35885e 0xe944f7445788ae 0xcc11744ff8746 0x346e33d899c9a2b) (w 0x75c44581131b05 0x9dc15f82729a3f 0x168c15c82489a43 0x4c3b942498b3e))))) (q (q (q (q (w 0x34ae3e78009001e 0x5c2068c0ed01a1 0x12c4007435386a6 0x44c1974d2f894a) (w 0xa3a6a1c9531a63 0x19941568d45869e 0x246434d4b8cd2 0x6dc6924c87924e)) (q (w 0xbc012826c9a9b 0x35761a981ac9aaf 0x359e27a80e909b1 0x87a4dcc5231371) (w 0x1a6c36a8119047a 0x138a6bbc6e90dce 0x1cd44268d7b8a82 0x28fc4264d7d8e0a))) (q (q (w 0x361636c89531b03 0x361e42282e317f2 0x362610685a90b96 0xfdc4228c950f19) (w 0x168c5f582e100a6 0x1b7c3a88bf904aa 0x20f451f85af0e06 0x82c1068d89109a)) (q (w 0x2064410833b104a 0x2fe264ac4f1067e 0xff417185a31632 0x16a42df883d108a) (w 0xff43534d8b841a 0x3636106884d107a 0x36366c684ed1069 0x20726c7c73d0ab9)))) (q (q (q (w 0x1c241d94d918c86 0x25926cac9531b27 0x20e26cbc7070f0a 0x25c459a4d998c82) (w 0x1e0c59a4d9b8e12 0x26a42734d9d8e6a 0x16826cfc3fd17aa 0x17146cc4da19632)) (q (w 0x36966cc88489b47 0x369e03483fd1289 0x2eca6d4c4f50f65 0x36ae41e8bb3841a) (w 0x13d45ca4dad9432 0x250608089409b5f 0x138a6d8c2e517f1 0x15043384db38a72))) (q (q (w 0x36de07c8bd09b6b 0x16826dcc6fd147d 0x21126ddc7030ea2 0x18146dec82d0b96) (w 0x16a410685a11766 0x370629286649b7f 0x20c26b4cd691071 0x20626e1c3310226)) (q (w 0x19f46b24d699ad2 0x13dc6c6882c9acb 0x20f26c6c6591062 0xcfc40c882d0b6a) (w 0x16a46b288251b1a 0x21126e2c8210cfa 0x2e4441e8dc78b66 0x20646e28c951072)))))))) (q (q (q (q (q (q (q (w 0x35944128d8d067e 0x3716410867d0b52 0x165441e85ef1b8d 0xcfc40c8c951072) (w 0x20946c68dc5062e 0x208433e85a91aca 0x21146b588389b8f 0x371c41685bd0b76)) (q (w 0xcfc40c8dc5062e 0x16a46b288251b1a 0x9526e2c67d1042 0x3714105820d1b0a) (w 0x20946c6833f1032 0x3616410867d1aca 0x1a441684f71afd 0x363419f88191b0a))) (q (q (w 0x1ecc4108d65104a 0x20926b2c67d1796 0x210427b81851b12 0x6164108d650cfa) (w 0x370a6c2c1130661 0x1a412a86d912a6 0x82c1068185105a 0x37145e587b31042)) (q (w 0x2f541fe8164830b 0x20b441c883d1062 0x61440c85d10b8e 0x8345e587b31aca) (w 0x15046cf41659042 0x616106884d107a 0x171c11487e30cb1 0x208408981851072)))) (q (q (q (w 0x20c40b28835067e 0x20b427889c08fc7 0x13c441647e38fc6 0x14c27a86ba9797) (w 0x4143a98a870832 0x6145ea83fd093a 0x20b441c883d108a 0x16a42e885c70b9a)) (q (w 0x20c40b28835041a 0x1aee19f87e30f66 0x1aec6b2c4f50cb1 0x1aee19f87e30f66) (w 0x1cd427381131b51 0x16d41fe8bb30ea6 0x20c441e8bcb0a82 0x35823f1c659109a))) (q (q (w 0x4cc0698bcb89e2 0x44c19887050d8a 0xcec41281d9041a 0x325441c83410f66) (w 0x20d435d88190fc6 0x3256418882102ca 0x286451f8bb31201 0x1a412a86d912a6)) (q (w 0x20f464a882d0b6a 0xd043d9820b041a 0x20643f1833b104a 0x20840b288350d76) (w 0x20f46df884c992b 0xcc438187511b13 0x208464a820d0226 0x150c05881a09b7f))))) (q (q (q (q (w 0x7f43fc878d022e 0xf3c1c981b503ce 0x20d4410837f0792 0x20b2058c2d102ca) (w 0x21142e5883d1766 0x2fe4058882505c6 0x1b7c3a886cf04aa 0x82c10687030e0a)) (q (w 0x32542d486bb1032 0x2c66df87b30682 0xf2a35dc20d1b01 0x20941bf8c9583ce) (w 0x45c1c987f90d76 0x83405883311a1a 0x36fc3d983411042 0x35a441640b19062))) (q (q (w 0x2c633f80b09ad3 0xe7452c85411061 0x20d4410820d109a 0x2c441281651b03) (w 0x25943028cf08163 0x19ec6c3882482cb 0x189a678c20d0cfe 0xb8c6de4a6194c2)) (q (w 0x19ca6c3cbf900d2 0x2c46d24dbd8e02 0x36fe2e38d989b4b 0x45c3c68b850ff1) (w 0x1c1c37183311b62 0x20f44168bb30eaa 0x8342e385c51032 0x16a434588410412)))) (q (q (q (w 0x3664410883116ae 0xf32104c0b11092 0x1a416887b30402 0x34346138bf90726) (w 0x20643aa87070dc6 0x2d5c2d485cd1766 0x21145e1882d107a 0x20c4410868b0412)) (q (w 0x209435d88208413 0x181441e46bb8412 0x19cc6c68687108a 0x1e146c4884d073a) (w 0x1aec38187070ea2 0x20c44108209104a 0x292418d8d608413 0x16d42d7882d1072))) (q (q (w 0x14c4e3882c8d77 0x168c6138bb307ee 0x20f44b288450d76 0xcfc40c839d09da) (w 0x1d4436f833b104a 0xcc438387850e06 0x20c41a087b30226 0x213410688210412)) (q (w 0x16a46c38c268d77 0xcc438186df0d76 0x206441287b30226 0x82419f833b0682) (w 0x8264188821041a 0x1aee0588da31091 0x16a438187511b55 0xcec27a89869083)))))) (q (q (q (q (q (w 0x1fe408987b3020a 0x20841068331022e 0x36b436c47f99062 0x21043fc805304aa) (w 0x16a4418820b041a 0x36923fcc6bb105a 0x20b43fc88251b16 0x206235dc8310d76)) (q (w 0x2c442486bb1b7e 0x21344f4883c8163 0x1fe61068d848d77 0x213441e820d1801) (w 0x20d435d877f0e9e 0xcc235dc8310412 0x35a2420c7850e0e 0x20f42d985b10b56))) (q (q (w 0x29ca35dc6bb0162 0x2084106884d0a82 0x27a61048d80938f 0x1ecc0898d7d0ff1) (w 0x309e34489ce96af 0x27a44128d698676 0x20e26bec6bb108a 0x20b408981851056)) (q (w 0x206432c88311afa 0x1aec42286890fc6 0x2c410488350676 0x1a2432c8da91042) (w 0x1aec42280b10676 0x2c44f488248163 0x6160e481388163 0x1e62104c0b11b21)))) (q (q (q (w 0x28c436c46bb8382 0x20ae22e85928fc7 0x19624f4c4fb0cb1 0x13e44ee4d7d89ee) (w 0x2c8e27c8b2293bb 0x1eca6c0cd8b1059 0x28fc3fc88251ae2 0x34c18a86f312a6)) (q (w 0x135c410884d06ae 0x19f427685250cd2 0x2c440e820b041a 0x2082105c2091092) (w 0x82c41a834716ae 0x15041fe8a8296af 0x213441e882d0f66 0x196427884f51042))) (q (q (w 0x2d5c1058835041a 0x83610488490cfe 0x209410589c71069 0x191441c420b841a) (w 0x2c4322881c841b 0x213669a8d7a906b 0x171c10649c78226 0x2c610580b1103a)) (q (w 0x83610585c51b01 0x1e341a381fd0799 0x36c43d9839305a2 0x1b8c3fc8d0d17f2) (w 0x20945d987550e0e 0x834422883d105a 0x20d441c85bf0b8a 0x2084058881919e2))))) (q (q (q (q (w 0x824424820b0b52 0x8261a18c948163 0x160a105c4ef162d 0xe841da420d88fa) (w 0x1ece22885148f1b 0x1fe625e84eb0b05 0x552058c0b11061 0x186a40cc34300fe)) (q (w 0x207631b863f08fe 0x1602410c05304a9 0x2d345a448258986 0x20c627988d4905b) (w 0x2ea23f2c4eb0fc9 0x175c22b483583f2 0x20e619e8a9a88af 0x1e6a41ec34116c9))) (q (q (w 0x13ac58b479b8a3a 0x21262d98bea908b 0x2ed246ac5ab1829 0x6fc6594a9b8022) (w 0x2ea633e8d7e96af 0x1ae25d9c33b17a1 0x20ec64246b98bae 0x2fae1758d32976b)) (q (w 0x11d25b1c5af16c5 0x11142aa44758a96 0x16bc5f445538aa6 0x2ea62768ba88aab) (w 0x2fca23ac49308e9 0x3646094be983b2 0x296c3e14bf38162 0xc0431f4a5b969e)))) (q (q (q (w 0x150445d4b4f8bee 0x304e11f833097f3 0x106260ac67b13f1 0x14e4543857b091e) (w 0x44c5ea89510ea6 0x222c03483fd047e 0x222a543c4ed0a4a 0x257c5fc89430226)) (q (w 0x16a460a8a87115a 0x16fc45583fd115e 0x22a403488b10cf6 0x1ef42e688550b96) (w 0x2e5467c8b64950f 0x321627a834101f2 0x22c2543c5cd150e 0x2ea44568bf912a2))) (q (q (w 0x2a1c44588ab0226 0x8c43318324992b 0x12145a786351ac2 0x18c06984350f2e) (w 0x1af409b813300a6 0x22c4253823f1462 0x14bc28e8c1712f6 0x3254454898b0cde)) (q (w 0x22b460a895f10aa 0x1ef445581131752 0x19be33d8a871116 0x8dc1148bd5115d) (w 0x2a724c5c27504ee 0x33d420c8a9d8c06 0x3b445f88af0b5a 0xc1c4c5805308e2))))))) (q (q (q (q (q (q (w 0x1c743a88d1f0f2e 0x139c39b87330d8e 0x273c45488b107fa 0x2fe4089866f067e) (w 0x222c5d488ad1156 0x11c63de867b150e 0x3592337c9691a1d 0x19ec54384710682)) (q (w 0xff408484e488e3 0x262e15a85a092d3 0x2a1e019858f07e9 0x2d3e07c8b950296) (w 0x4d22cfc3fd0b3d 0x244c61d4ba98226 0x12f4275857a97f3 0x305e08484e2982b))) (q (q (w 0xcc2272c3fd09c9 0xae430b4c3b822a 0x32ce1498220992b 0x243266fc0f519bd) (w 0x8040aa4cf18c82 0xce44a04cf989de 0xf5c29b84da9a1b 0x24aa68fc43d0892)) (q (w 0x150c4804d338c82 0x150440b4d7f8a8e 0x347a6bfcd7f1012 0x1dd268fc20f01f2) (w 0x2d3a6c0c121023e 0xf1413a826d1382 0x2e0a5a7c3390782 0x2d3c0aa4d858672)))) (q (q (q (w 0xce407c825d04ca 0x347a12ec4f51b0a 0xdf41bf8d0d02da 0xf0412f815482db) (w 0x5b40458c6a84cb 0x13d4132822904ea 0x266a0b6c0f90672 0x5b412d8155078a)) (q (w 0xce41d780f904ba 0xc8c27a8d85049e 0x2d920b6c33901f2 0x7443eb425b8672) (w 0x7143c4425d8f16 0x1e7212ec25d0376 0x127425188eb05e2 0x128c24f88ec84cb))) (q (q (w 0x24009878e8783 0x15fa5a7c7a7001e 0x269c5a4420d841a 0xe7464483b2934f) (w 0xb2c1558d449a1b 0x6bc4ed81910326 0x3b445f8c6a8323 0x56e0ad867693b7)) (q (w 0x347e1d381170665 0x19c2571c3ed15c5 0x6fc09b4d458a92 0x157a6c4c10d1b0f) (w 0x5626c5c56308a2 0x2c422941598162 0x2d660588b5888a7 0x1a7a348c0b10d21))))) (q (q (q (q (w 0x2c454a469f8162 0x1a6e058869a952b 0x1baa374c0b10dd1 0x2c437346eb8162) (w 0x9ee058827a8dcf 0x31124f7c0b113dd 0x2c43774c458162 0x30ae0588c2a8ddf)) (q (w 0x2f9a000c0b10001 0x2c465d4be78162 0x13fe05884fe9977 0x344a058c0b11aed) (w 0x13d43e24d138742 0x363627a87d09aef 0x10e2586c3a11619 0x1b9439c4d919b16))) (q (q (w 0x217239cc7b30dcb 0x1eaa3d9c8f50436 0x18e26ccc8ef093e 0x31343c24da38c36) (w 0x71c1d08b0d189b 0x18142d58b66961b 0x1ac34886ac9b4b 0x1ab624e862680d7)) (q (w 0x1dd26d4c5410ced 0x24240098009001e 0x36b634f84389b57 0xed41dd83951889) (w 0x31660e98c589b63 0x65e0cb81a30331 0x68e13a802704dd 0xe3a6dfc33919a1)))) (q (q (q (w 0x1c926e1c27d050e 0x24e26e2c53f0a76 0x24e61cd832f1392 0x1dfa6e3c4f309b9) (w 0x8fc33982530dba 0x199a6e4c6050b66 0x32c0aa4dcb8bb6 0x8fc1964dcd82a6)) (q (w 0x177418484c69b9f 0x131e2ed84470882 0x1d3234bc23f0d2d 0x181450d474d8bb6) (w 0x23ac2e285949437 0x176c1298b3d0426 0x109427684c6967b 0x18d468a833b0cb2))) (q (q (w 0x1a242df85930b2a 0x10962ed85dd0506 0x1652263c21316a9 0x176c12982130c8e) (w 0x2d5643389270b66 0x22726e8c74d11d5 0x10941688b55047e 0x311a5aac8671226)) (q (w 0x36ac49786051b6a 0x2d5436c89710d16 0x249c22584470882 0x1d325aac913084a) (w 0x2d2c132874d8b8a 0x210c16888fb0a82 0x179c4f74265851a 0x219c2d982649087)))))) (q (q (q (q (q (w 0x244c21289270c0a 0xcc437e8b3c84cb 0x34ac44e8113047e 0x112c2238441068e) (w 0x17146be46fd8b66 0xff4229889c967b 0x23ec37e8b3d11d6 0x175416882651212)) (q (w 0x249c5aa886711a2 0x3702132c913084a 0x29143b546fd8bb6 0x23aa3b5c6ad093a) (w 0x36ac2a0876b0e9a 0x142422584470882 0x18142d986fd0e9b 0x24ac62385db0cca))) (q (q (w 0x111c22082d104ca 0x109449388670896 0x996497891316aa 0xcec212c6451105) (w 0x2d74495476b84ca 0x2d56344867f124e 0x1104223844b188d 0x321664286589afb)) (q (w 0x219c44e823f16aa 0x374e1688265125e 0xa244958b511b95 0xff403485ea96a3) (w 0x19646e98d2b16de 0x35f422584470882 0x24bc5aa8b5116ba 0xb44433889d047e)))) (q (q (q (w 0x1f8c12b4dd384ca 0x8fc2d7811300c6 0x1f8c27a87ce8fc7 0x249c1848b4f1ba6) (w 0x8fc5aa8b5116ba 0x111c22082d1113a 0x24bc13288670896 0x1b146a647e39afa)) (q (w 0x374e27888ea96ab 0x1dac13287e30849 0x2422212c34504cb 0x14943a6476b8a4a) (w 0x244a3a6c6451226 0x16a42d585b11ba2 0x1f8c3a688fa8fc7 0x19fc3328b511106))) (q (q (w 0x18142ed82d11256 0x9941828927125e 0x37463208bf88e9b 0x111c22086590b8e) (w 0xff42084dd58896 0x171c2c983db11f6 0x1d945288dd10bb6 0x11042d884a10c4e)) (q (w 0x374c302844b088e 0x3e45914dd19baa 0x2d3c1688dd09bab 0x110422584470606) (w 0xc14493874d084a 0x311a212c92f04ca 0x36ac2518b4b0a82 0x112c22384410d16))))) (q (q (q (q (w 0x24bc49387e30c0a 0xc0c1828b4f084a 0x111c22082d104ca 0x190c49542658896) (w 0x11060898a30884b 0x1fc2223c06304ad 0x164a335c92b0cd6 0xa0c3a6c5951a2a)) (q (w 0x45427147e38bb6 0x996132891c9697 0x18d2025c04b16bd 0x2d3e48486870986) (w 0x2d7e0ec81131935 0x326e2a08d3509cd 0x1652355c6ab0e11 0xa341448913137a))) (q (q (w 0xd8c33549bd8bb6 0x19ae1ab85db06ca 0xcca68ac04d0815 0x13b44844d3589be) (w 0xd641b086ea9ba3 0x37664a5893a9baf 0x2d7c44e4ddb8e12 0x242427a88fb0f9e)) (q (w 0x99445a82d109da 0x16ac50d4ddd925e 0x19f4493892b1437 0x34340898d7c9bbf) (w 0x227416888830cd6 0x377a686c265116a 0x23ec5af89090d0e 0x343419f89bd0cb2)))) (q (q (q (w 0x22d4168889d073a 0x9944978ddd123a 0x19840c583909a1b 0x264412f81550642) (w 0xa34141883d01f2 0x62e1a4865904ca 0x249c48486051b51 0x190c495867b0cfa)) (q (w 0x19ac1d9870912e2 0x22741ce818b1106 0x247445a82d111f6 0x1f3c1a4865904ca) (w 0x62e4978ddd1a1a 0x1f3c47580870869 0x1a9c5af83f707fa 0x1a1c319890911f6))) (q (q (w 0x99445a82d10cb2 0x150455e428d923a 0x18d424784c31212 0x1f3c353c64b11f6) (w 0x1914441828d0682 0xc2c2ed85dd1226 0x8fc1448283061a 0x219c13288b5123a)) (w 0x157b 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,19949194611137382822494212),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(17,515044718053547161499015979150),(21,125355601207437),(30,8412530502476195242009),(31,1612345848115683335),(33,7969822190145161560199),(37,7969822193993922060423),(53,178283314408939000453610389508),(72,62871559003799854209179781),(88,3456759802112935745219127549122165059881156612),(102,67),(103,14497226957),(104,99516138307731),(119,65288783422205409042309253),(125,6936804533563372576901),(142,53198639737299335484866695),(145,10604445847),(146,5192876282482411811793592086970527),(165,14497194132),(172,2150128559605231334346751075393563),(173,314470926191642825358326612016),(178,4685981958661636341798),(179,103366240968852),(181,1135039063399170237),(182,1008912431551160473),(183,9298167939327409225876),(185,140750978744489),(192,837758051981418645),(193,8560320693277115883718),(194,10330307299411780313096),(197,129208186970281),(200,318541185977412686956187226029941211709588),(203,67405731857672160349945996),(209,8560118009301034123397),(210,9445602261634255159359),(260,77378373754336013704224921),(261,139103321661588),(262,9445746396616225054880),(270,711616023815725079),(271,10773348923201055662084),(272,10773348927599370608644),(279,810742502202318980),(280,1026915284316102788),(281,1026919682362613892),(282,1026919682631049348),(286,1396146123806261255),(292,886453928013460628651850924038),(294,11678310534),(296,10957658747848140128288),(301,106115020128409),(302,711654512695975969),(306,15772164273),(317,1751958533056086060),(326,40047760313746915825651488805901230118),(333,119860593524862),(337,9445818464106941382829),(347,170427993677839),(350,128452426897000134244352014),(376,8633945523490613641361),(382,294038529024835853171168382757583314813060),(383,8892384591956164354210),(405,19647332212727234408218646),(410,15643410979490822930463),(425,981889732597473426),(440,633896029395834120409508454545),(444,9335106447525364908189),(448,8633945525139679756445),(451,8633927506343123763357),(469,8633945526239057166495),(475,96718751334932020552007711),(480,1080973868241920017),(488,4685936917165254303785),(489,111225344864159681416273961),(491,887298196832829572),(492,896305396087570564),(496,1589840494832894014),(497,1459221259950268420),(500,8560262140434175893637),(506,1026932878649892996),(516,13423403142),(517,13826056326),(519,14093884482798926438455),(522,7379269648765816537155),(530,16913358901),(533,1013428677173084308),(540,15053020595190753755202),(542,923326993851793540),(544,1860034478551121945),(545,932334193106534532),(547,89464347790445215167488017),(548,986377388634980484),(550,119860593524899),(553,172884213875445638383925584918761343156265),(555,15053034108739421585474),(559,4868332964281059952614886513688712),(560,1153049062452764825),(562,887303695062114436),(566,108211847831768195266109472),(567,15200626083974682902576),(568,1139543209762267200),(569,14462814868921438027822),(570,15237582624165011775561),(572,72845344589573134576918664),(611,129757740572709),(626,1540287703248609302),(639,2576128490155799620174094440783916),(641,11806353092076257116189),(642,9445746396066468855963),(656,1139532766213562525),(681,15034212510),(682,13208364209366676987945),(695,1720444884026400823),(700,38387453493361538668937248),(707,1445715960505622566),(708,1445708813008863264),(719,13208364209916567281737),(723,574469467639158575650642927781),(753,77380587534761645697310888),(757,31133566412661804285370376),(758,13429788191944442740780),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(777,15053047628335000698926),(778,564565947324812474808181899412),(779,13503584176538181550126),(781,16040706222),(783,106389641590200916993515552),(821,129196978839605),(822,9445872508951536042172),(823,1265559328744988697),(840,1751936540138848260),(841,11437553313091718209561),(842,99135754568056224505602065),(843,93695551328666361425813529),(844,14499618272979467206722),(845,1823994134176776196),(846,3318039),(847,1842008532686258180),(848,77682782123221293123051656),(849,188574767759422),(850,1544791853705510950),(851,2687563784453241638344243975393736905919348761),(852,11843318661460032880688),(853,1445725303736819750),(854,111225344864159682557190192),(855,3318031),(856,3547409),(858,3252501),(859,12987079838376621506589),(860,307042076661112988414421516332),(861,12986944727638752878617),(864,3449113),(866,3514649),(867,3547417),(868,3318043),(869,3416349),(870,3547421),(871,3514655),(872,3547423),(874,3252517),(878,3449129),(879,3481897),(881,3547433),(882,12876304794493026664514),(883,1783483730447679532),(884,1819512527466643500),(885,1842030525603495980),(886,14942340130748496445506),(887,277330607695589446404865884176),(890,2531609),(893,3547445),(894,140754468823265),(896,3137847),(899,3547447),(905,3547457),(906,129202415255684),(909,314470925933248783541657018376),(910,3481929),(911,2941257),(913,756685010740740136),(914,14610298737421724516418),(915,1026900988382969956),(916,900800198816596040),(917,864771401797632064),(918,1134987379439861884),(919,227055460081734),(920,3449175),(922,3514711),(924,2515281262251981717995589676318748),(925,80273342496894),(930,3514721),(931,1080944183911415920),(933,11474018942780788867080),(934,8707908163810620702888),(935,3449191),(936,3481959),(939,1080989261941514281),(942,80273342496854),(943,8560262138234951237713),(947,3481969),(948,80273342496822),(949,139103993307232),(951,80273342496870),(952,101167217795225),(953,684627416702812184),(954,1008886589873487968),(955,3121473),(956,89464680070542517336350758),(957,3137905),(958,810728206269186100),(966,11806488200064943783967),(967,657604719426961424),(972,12986944727638752886815),(973,9445872508950864920776),(985,1026913079789002789),(991,7416419872882147139732),(992,1134992872366907445),(1009,1058473471150293160),(1010,1085493419378811016),(1020,9445818456959310438560),(1026,119309629563028),(1036,65289115463598735545761925),(1038,9445818463007429492910),(1040,10921089541962360733732),(1042,77380144799411771630944401),(1045,1044961021658767556),(1046,1616862092798517342),(1048,125907571515539),(1050,8301958157414907936913),(1052,1031423831812808851),(1054,12148048025),(1056,210560168017942),(1057,20771479616327491572077834781940203566),(1058,139103322054804),(1060,13208440776058034642985),(1062,4685909891719199383574),(1068,1396163717603188767),(1082,16980385940),(1094,8560320682280120287364),(1095,210560637919254),(1106,72846340934460285912645768),(1107,69824827285535),(1119,1031425481885687956),(1121,9445872508401713119436),(1123,4706083584322330999130647692378244),(1124,314467903397401868480129982505),(1125,4685896380920652816415),(1127,756688860038086696),(1129,72846082639502610793832584),(1130,13208440776058035019846),(1131,900818887359651892),(1132,139103322177732),(1133,1080962875139153972),(1135,4362592287),(1179,11806208974138932199455),(1180,2398346975798534316054),(1181,1540287703718486089),(1182,2892057),(1183,1265564827914043424),(1184,101167217844357),(1185,28412966809682178847457288),(1186,3579060201952221798408),(1187,28412966809682178847457300),(1188,106115020071065),(1189,3383639),(1190,1481732110858772505),(1191,255044061059611549399232200712),(1192,31133308234815862091358230),(1193,3383607),(1194,38385424085766964454301704),(1195,154485544902678),(1196,2287643980713353723924),(1197,1720444883153903647),(1198,3416445),(1199,864776896871931929),(1200,1396185707164590121),(1201,3456788386828941772213592848973544889067290628),(1202,1720444884228038718),(1203,810733703222796349),(1204,12618036865012607426579),(1205,154487692648470),(1206,8302039248048467902494),(1207,1396163717401862175),(1208,3383679),(1209,689133764974657566),(1210,7969880750134456926341),(1211,572008835561537558),(1212,118760745894021),(1213,118760746164357),(1214,101709120864280),(1215,141304223498304),(1216,141295566454848),(1217,9297884160865784561694),(1218,68010047175512486482985096),(1219,65289115531152180200521864),(1220,119309091799092),(1221,13208337187765423038502),(1222,14563213336),(1223,65289115463598185789964424),(1224,120960776052889),(1225,1153051259596423292),(1226,2531625),(1227,9445705844422328844360),(1228,141295700901952),(1229,9445777919610364362792),(1230,1153060609002873052),(1231,869283249036984350),(1232,977373488384573480),(1233,29319919505397767626555414),(1234,4685968444013859799072),(1235,38387564200849228897583136),(1236,2941271),(1237,1153040265353035945),(1238,8560320693276646097032),(1239,1139543212447015108),(1240,1062975419631304873),(1241,3579091739247999762464),(1242,2892097),(1243,1445708813008764960),(1244,123709555318985),(1245,101715093651496),(1246,1058473467928977508),(1247,1720444882952658999),(1248,1153040265353011369),(1249,9445872500154973225168),(1250,3137857),(1251,4685909891719199383577),(1252,2629943),(1253,176475777458214),(1254,2398355982998929981472),(1255,140753663238328),(1256,833251703238492188),(1257,84122639171612),(1258,8633945523490613698722),(1259,972890232944042132),(1260,77380144655277889508679840),(1261,7969894260935218241683),(1262,77380144799410671112683673),(1263,756688860037414952),(1264,66498041337256560517398676),(1265,34156213174255431560249392),(1266,1134991228737126452),(1267,84122639777844),(1268,1153049063056670873),(1269,1080948033208582196),(1270,1855536379099480096),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,896315842521899142),(1274,6936804533563641110676),(1275,1153060607593291957),(1276,140754468380829),(1277,314466089898014505589134327839),(1278,139102717714580),(1279,6198831174628346757150),(1280,8560262140434176327816),(1281,3416373),(1282,119307279974472),(1283,125907571646628),(1284,139100570427549),(1285,1724914395571945504),(1286,6641553030194527731764),(1287,72846340790327503502999688),(1288,1139534415749677217),(1289,725165861937872926),(1290,1044936279962443912),(1291,1441249191900201020),(1292,3383655),(1293,38388006967746293205024816),(1294,77380144857964063808397509),(1295,1139536614907379913),(1296,1445725306958438462),(1297,227055460081686),(1298,194070111248406),(1299,7969862734086948462728),(1300,72845197092194933510815880),(1301,77380587377133459179020441),(1302,1400655222401368096),(1303,125357748363336),(1304,227052842434582),(1305,125357747929141),(1306,106389051217826614903808017),(1307,125354527137816),(1308,101708449873944),(1309,138548666081304),(1310,4685765758937796493344),(1311,1396185707835744294),(1312,4685765761687045324832),(1313,2629929),(1314,1932097572764876880),(1315,77379554481080115515662496),(1316,127558718398628),(1317,125354526547992),(1318,12987016787982039588881),(1319,210562785665094),(1320,3449161),(1321,257520848090887012944982867976),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1324,572008833883758630),(1325,900803498021822473),(1326,76171182126846890114384068),(1327,9335106447525834768546),(1328,10957874947021486030896),(1329,1540300898059345990),(1330,11806488200064608370720),(1331,101167217672253),(1332,194072325898302),(1333,1724931989905834064),(1334,129757943210053),(1335,2810167),(1336,101167217877140),(1337,572008834085085222),(1338,572010482681298975),(1339,1589806406750928928),(1340,29319919527907518889558048),(1341,12987016787981905764384),(1342,1544788004811014176),(1343,5192920853161189796119410466488524),(1344,391851654179504150),(1345,3468379737511575207961),(1346,119308286492712),(1347,1049450876786745509),(1348,2695465),(1349,257515709381291302889053274120),(1350,279803768023161519357078847496),(1351,1589788262325714952),(1352,633896029395834128106291191965),(1353,12987016787982039646225),(1354,1787965337157812228),(1355,29319919527889374464344072),(1356,5192920853161189796119410466226348),(1357,7969898764534845603987),(1358,9445818460804647608401),(1359,10330361346455935041553),(1360,15975348768584749072392),(1361,240188175867022762855245283336),(1362,279803768023161506162335227924),(1363,99136086609449551411879961),(1364,99135754459968184181399577),(1365,1337586683192983560),(1366,8633945525140149616802),(1367,648587622084124745),(1368,3023201),(1369,279807093712985204193264795680),(1370,141295700902000),(1371,999920078253449373),(1372,2695449),(1373,1481701871268823048),(1374,581901944574354550143843295287),(1375,900799097895395409),(1376,6973441252752705765408),(1377,1265547233580154912),(1378,756683907134595081),(1379,29319845686869884097691656),(1380,18740379517029239962648584),(1381,257506036793998641153001570312),(1382,12986944728738600034329),(1383,1044961022195302549),(1384,648565628093014025),(1385,11806479192865823260701),(1386,5829743137776980123686),(1387,10330424401798990340103),(1388,58337681405931764137058449),(1389,1445673074249859080),(1390,19647258394216945212899348),(1391,19647332181193240051105812),(1392,11437274089914821238809),(1393,7969930299079226695813),(1394,711616573504430103),(1395,10330505461644010881029),(1396,10330505473189352775685),(1397,314466089639660982975106039816),(1398,15301263413),(1399,15302295606),(1400,125357210992693),(1401,125355600879656),(1402,15200680120022714261529),(1403,127558718095493),(1404,1445673074249875464),(1405,19647258394216945212899336),(1406,180758892994059742028757147670),(1407,10330505466592283009046),(1408,10330415389651463372805),(1409,89464237222577360865640456),(1410,141295700410421),(1411,1481701871268839432),(1412,1031445275443626117),(1413,138553766936629),(1414,572010483352567839),(1415,92365487071272),(1416,716158662482231443),(1417,125356406186036),(1418,905331839077425204),(1419,139103322177684),(1420,2941225),(1421,9335137999664684073136),(1422,1153049062452568217),(1423,1396151622304055327),(1424,534845713462633787400818851856),(1425,68009493773195773224362132),(1426,905316444572688532),(1427,3210048754887929675798),(1428,16912465973),(1429,141295700672565),(1430,127558718431396),(1431,10957834394281592782856),(1432,13614165527149926465544),(1433,11806479192864883712025),(1434,1720444882482896927),(1435,1337586683192967176),(1436,279796513545776008663348224020),(1437,89464347903039054343880729),(1438,1153047413789368504),(1439,103367843513964111937658905),(1440,5192876272810894574414864539975825),(1441,140753059455160),(1442,77380587539280638755930293),(1443,10330847735215691055112),(1444,1720444884228038750),(1445,1540282755446136851),(1446,3137895),(1447,72846562344939213768761440),(1448,1153050710176604284),(1449,8412562077158187901096),(1450,15827545123067422515222),(1451,86441664383096057816621070),(1452,314470321470415540720478142508),(1453,77378373754333815083688096),(1454,38388006967746293204910118),(1455,38386973832963681350451225),(1456,7969822201690503454853),(1457,314470019239010186554421731369),(1458,101167217803417),(1459,38387453524891684802379814),(1460,314470925970277389024216006687),(1461,77379554481080115515695264),(1462,77380587521266241387438240),(1463,129208253546568),(1464,5192893616363044919269152202686623),(1465,77380144799411771631329440),(1466,65289410679057909577621637),(1467,9445746396616224669777),(1468,138549069316191),(1469,7969822190145161576581),(1470,118757189034117),(1471,972878685320454277),(1472,990910675210543237),(1473,103366442524825),(1474,633896029395834130855070261393),(1475,633896029395852146902847185041),(1476,1860096054491144230),(1477,140754468741308),(1478,139103321989308),(1479,846777897163235461),(1480,1153060609002873020),(1481,1080973869248733255),(1482,118760410620057),(1483,77379997225458082443272352),(1484,1080943083862237225),(1485,1080950779504418839),(1486,62871559003799854343397511),(1487,9298023808193663434908),(1488,1031425481885515909),(1489,1445725306757038142),(1490,2576145825245690521095919175467039),(1491,10604437637),(1492,10330568524683177787400),(1493,139102717714585),(1494,111225861386506744800010288),(1495,1080943079768596521),(1496,38386604799000266108305439),(1497,139101174407316),(1498,633894216007104708911106392080),(1499,9298239956233342033961),(1500,1080943082251624489),(1501,9335106449725394895010),(1502,70125667463443971799810184),(1503,8855301925678172479529),(1504,9445872504553489531077),(1505,132506252288184),(1506,1134992872366907446),(1507,1134992874849968189),(1508,9298059818841827450941),(1509,15369576596),(1510,4685864843627156733983),(1511,77380144655275690485457056),(1512,1139516820946329748),(1513,1720444882482872351),(1514,13208332683068834390054),(1515,11437373174605322436639),(1516,9445872508401713119448),(1517,12987503176741796053024),(1518,140754468438173),(1519,106389641527147772022104089),(1520,103366442524805),(1521,99136086640987943144554504),(1522,77380587588826831726772405),(1523,14647012062339038109700),(1524,18777455051249496808386898365258080264),(1525,633895424932924320242417828000),(1526,1720444883154198590),(1527,123314603042287727034376258),(1528,10330320812410021150725),(1529,14942159953224739758086),(1530,11806425149670160670752),(1531,1657386792460812336),(1532,1026940575633997924),(1533,119688342092277903713206338),(1534,4685909895569302077472),(1535,1396149973036507155),(1536,13208440776058102145062),(1537,13208337187766832390185),(1538,14093884489946423025695),(1539,120960775856281),(1540,65289669037080275546341511),(1541,120960776052893),(1542,139102717911197),(1543,139102718107849),(1544,120960776052869),(1545,1396172513025007638),(1546,9445818456959444811977),(1547,1540282755445891091),(1548,1585388571379613728),(1549,1396185707164459033),(1550,3468280650071825137689),(1551,176480139853886),(1552,14765719573),(1553,210015244132399),(1554,1139542110049312935),(1555,132504641609912),(1556,980480551227314684194674253890),(1557,168797668150216573936684183442075429158916),(1558,210015244607582),(1559,14094897809208430420000),(1560,9297974246605583335548),(1561,108312969494662),(1562,8818588621107931717828),(1563,1067478469435760772),(1564,89464347758918367367462917),(1565,1396163716931960851),(1566,127558718234757),(1567,257506036793989633953746812936),(1568,72845418376549429549342860),(1569,1589788262325731336),(1570,14905446628855839596585),(1571,119860593524822),(1572,257520848090832965900827885576),(1573,257511175503540295367743766536),(1574,1724914395572043808),(1575,4685896368825488080928),(1576,1860056471401144375),(1577,9445872497403710840981),(1578,38387453479834795660148768),(1579,227053312335894),(1580,12987070831177568362525),(1581,10367538587771379154952),(1582,99135754586070623149162501),(1583,140754468438109),(1584,89464348038150891455676424),(1585,210022760964190),(1586,1400689309610598431),(1587,4685909874125201203225),(1588,1026939475719258244),(1589,1026939475719528595),(1590,70730573144651400432124101),(1591,1396185707835744278),(1592,2941239),(1593,197366498385958),(1594,122408425186410819356295234),(1595,238048428613670),(1596,103366442524835),(1597,77378373745326615895974033),(1598,1265564827913945120),(1599,29319919473846178935898120),(1600,99515802632220),(1601,633885753526367406501044404240),(1602,9445705844426020290713),(1603,1080983771162443888),(1604,176475777458198),(1605,15301845094),(1606,13614134027244725207072),(1607,1026900988382969981),(1608,1134987379439861861),(1609,1860056469454905366),(1610,13503584176538181550119),(1611,72846340893919642727358599),(1612,8560262142083443769477),(1613,38386973832966430800666646),(1614,255035295425001063863829135382),(1615,118760410620051),(1616,2109625634075198725154377962881032),(1617,1396198901773951014),(1618,15301853309),(1619,38387564200831634563792928),(1620,1616826354777767958),(1621,12987449133546267705376),(1622,16912466021),(1623,16913301630),(1624,1724948479962505238),(1625,10773348927599706152964),(1626,8633904988344986910877),(1627,15301845078),(1628,1396172513696210991),(1629,421967749342159459622661945971799740268548),(1630,905331838540906661),(1631,1085486270942552248),(1632,12986944728737324990481),(1633,12986944728737324933137),(1634,1067479020533489812),(1635,7969898764533436194949),(1636,77379554463060768935116959),(1637,7969822190145161576595),(1638,14966907014),(1639,66801121464007341129244808),(1640,65289410679069454651039877),(1641,6198822165229935296552),(1642,1139543212715417820),(1643,1139534415279980692),(1644,314470925933311835585707712529),(1645,2109625643747786017824911181217800),(1646,3579091739247999451158),(1647,65288783476248604302254213),(1648,65288783381672462371586183),(1649,7969822189595405721735),(1650,14093884491596093440062),(1651,115457101755155197662339103),(1652,279807698175895011507852148768),(1653,1049447026616762533),(1654,8412544059460069523588),(1655,12986944724889504325663),(1656,138553498312800),(1657,1540282755446136857),(1658,33249297426092078395867158),(1659,14130714927699797540944),(1660,8301904129062719357064),(1661,125908847100105),(1662,125909182677193),(1663,227054990180374),(1664,15200585535083281694728),(1665,77380144848956865694474416),(1666,1544804498760589406),(1667,197370860912702),(1668,4612122917624860639254),(1669,77380144799411771631280288),(1671,1540278906014588953),(1672,11806208975238779346969),(1673,11806488200064943775769),(1674,13826056343),(1675,8302034753247350628512),(1676,14765719685),(1677,139104396026076),(1678,38386973688830349721944086),(1679,11437553330685045162015),(1680,8560118008751278293128),(1681,1139543212245655772),(1682,10330415389651731947542),(1683,10330613566177009647636),(1684,1031445275444060308),(1685,981897982155882520),(1686,2398355985748178763798),(1687,8634089656273023344775),(1688,1396163717401862169),(1689,16913358949),(1690,93695256293359970259755046),(1691,188570405363734),(1692,139102986444981),(1693,12617996332615760011289),(1694,123709823557785),(1695,2547999),(1696,990910678767476869),(1697,1860034479021023257),(1698,1720444884026613847),(1699,12986944728738600329247),(1700,68010194893607205894095007),(1701,77380587561800836117282978),(1702,10330415389101976133654),(1703,120960776282317),(1704,11437553330685716389913),(1705,5192853998655858964055549866664086),(1706,11806208975237504303121),(1707,6789194545579406041221),(1708,65289410679062857111486612),(1709,106115490029716),(1710,4503234731599910820776388678795406),(1711,1153060607593291933),(1712,125908578541716),(1713,7969898757936903397524),(1714,140753059119257),(1715,13154590867),(1716,132504641609909),(1717,1139543212447015076),(1718,1044958823105175736),(1719,3468379737512246435871),(1720,127558449897625),(1721,139102986444988),(1722,16980123805),(1723,14563328024),(1724,77379554490089514531545245),(1725,1540300898059345942),(1726,1925206),(1727,10603995231),(1728,8264857501485405077600),(1729,10330505461644010897425),(1730,106115490029721),(1731,10330469432297236119560),(1732,10330568530181138620424),(1733,1585320401457225760),(1734,131955958874136),(1735,1855536379099578448),(1736,8276094660117651752209828521984032),(1737,1855518784765788208),(1738,1400655222401368112),(1739,1400689310684733502),(1740,9298059812248247607377),(1741,1445725305213296671),(1742,1544804497015447583),(1743,31133566520765789206003734),(1744,1337629569448730662),(1745,72846488539933675269521582),(1746,38387564200851427920691238),(1747,31133418915280303409061913),(1748,14093884489946423287870),(1749,1008926177124515936),(1750,262470492037476332790507159556),(1751,13154820249),(1752,1000352269719158943043713048608),(1753,188031454339094),(1754,1720444884026662999),(1755,1139516820946329753),(1756,1337638912679927846),(1757,1400679964231917606),(1758,170982581846078),(1759,65289410719601851297374341),(1760,140754468831457),(1761,864795044384989340),(1762,119687567288493311217205314),(1763,990902432094691476),(1764,314470925933199235699418931236),(1765,140754468823228),(1766,7969822190145161552008),(1767,1396172513494884393),(1768,15772360800),(1769,15772360776),(1770,68009493773202370898165913),(1771,15089914069593136472110),(1772,1860043277261791305),(1773,1445712111543705673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743003,get4 s2743003 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743003 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3c2ed85dd0d4d 0x2af43f1828d0682 0x219c48e88b5047e 0x994141830d0616) (w 0xa360c5889d0512 0x1f8c353c6451225 0x150466d4abd9106 0x99445a81d911f6)) (q (w 0x23ac034891d0b6a 0x18d266dc4f50f9e 0x177466d848f0c92 0xc3414688670bb6) (w 0x99414482830316 0x17745a7828d09e2 0x62c186830b0bb6 0x62e14482650506))) (q (q (w 0xa361ae836913dd 0x24ba5a7c6110dcd 0x7641dc418b8316 0x3c607887f099b7) (w 0x373467180ef0e29 0x1c5636a86e681df 0x34360df810d1285 0x220c03483410f9d)) (q (w 0x247416886450bd6 0x16fc4898867113a 0xc3430e8b6f07fa 0x62c14482650506) (w 0x328c0a94ddd923a 0x1f3c38384fb03fe 0x2f5402980690eaa 0x227411f839d0bd6)))) (q (q (q (w 0x24bc45a82d11bba 0x16fc489830b10ce 0xc3430e8b6f07fa 0x62c14482650506) (w 0x232444e430b923a 0xff418589091947 0xa0c186861d16de 0x24bc433818b0512)) (q (w 0x35f413288b5123a 0x24ac33e86fc84cb 0x1ab431189090bc2 0xb442cf8a190ec2) (w 0x244c2e888eb0b52 0x173449386050b8e 0x2474497818b04ca 0x1c1c69a418b9afa))) (q (q (w 0xa0e27588d284cb 0xeea144c60913dd 0x176c2ca430b8626 0x2864424891c861b) (w 0x36c10d83150de6 0x219c3e787f11226 0xd1c1c288830fc6 0x18dc4938b51068a)) (q (w 0x22742ed85dd0316 0x24ac4978dcb06ae 0x219c6e7891c8627 0x15046be45e18692) (w 0x249c48e86050cee 0x176c2ee818b0c6e 0xed438489710ed6 0x176c3328dcb06ae))))) (q (q (q (q (w 0x227418988b5073a 0x364a3f1c92b125e 0x1784433895305c6 0x178645a83570692) (w 0x72c484852d0fe1 0x1f8c2f087cf03b2 0x24bc18988b5073a 0x249c4958dcb0cca)) (q (w 0x176c2ee818b0c6e 0x190c4414313913a 0x34c23f1c33b0bc3 0xe7449748d3945a) (w 0xc4c19f85e0945b 0x244c109830c96a3 0x8fc4978b5d1b92 0x2d4443382e3123a))) (q (q (w 0xc4c3f188b5145a 0x17740c58637124e 0x3594189c89d0bb6 0x139c1fe8dd28fc7) (w 0x44c6da877f0e62 0x24bc47d86050a82 0x62c31b8927123a 0xc4c32c85db0bba)) (q (w 0x19646e887e30f9e 0x5ba189c89d0626 0x178407c84f51292 0x1a2c33f892b0896) (w 0x22720b7c7cf0626 0x36d43bf873119e6 0x5bc49785410c0a 0x24243448927123a)))) (q (q (q (w 0x5be6be83130d16 0xd5c3358b831105 0x1e140e98713076a 0xe745d586770fe2) (w 0x5bc45a84f5113a 0x19ec493891d0c0a 0x242449788fb0a82 0x2af2225c3130cfa)) (q (w 0x112e22583490682 0x17862a0849d134d 0x44c1ce888f0ced 0x181444e866b8a82) (w 0x24bc33d8927123a 0x5bc45a844b0f9e 0x35f4189867d1212 0x1f8e17188668897))) (q (q (w 0x135c3c185091489 0x13d407c889d137e 0x1a3c31c848f116a 0x5bc18985590896) (w 0x15042ed85dd0316 0x10924a4c92f11f6 0x10964a488830896 0x19041d989bd0fc5)) (q (w 0xdac07881668fc7 0x24ac321888306ae 0x1f8c0b788b50896 0x1e1438986431106) (w 0x247444e839d12ca 0x1a1c493816f116a 0xc4c2128909125e 0x1392078c44b1256)))))) (q (q (q (q (q (w 0x1a6c36b44259296 0x167452c42498492 0xe7433585411936 0x8a418646d78226) (w 0x8fc489888310ce 0x1c1c19986410c86 0x1a1c49389650f0a 0xe7408986d71212)) (q (w 0x24bc48e889d11f6 0x24ac0b788b50626 0x3c607887cf0896 0xc520b7c49d13d9) (w 0x1274522430d8426 0x169448487530a82 0x8fc30283fd0dfa 0x1714433892711d6))) (q (q (w 0x3c42d485c70b7e 0x1a9c2ed86650a12 0x2474497889d11f6 0x19fc6e5837f1106) (w 0x112e1c989648627 0x692353c3131a65 0x1e043d3896503d6 0x114c408875105ca)) (q (w 0x8fc1fe8b690b4a 0x24bc44e88fb0c0a 0x16a40c588d10baa 0x171c43383131256) (w 0x23ac48e85bf124e 0x3c435389130b8a 0x1dfc398893a834b 0x692189c5411b6a)))) (q (q (q (w 0x269a0d2c0f10c8e 0x1572353c5470382 0x1d143b5849d0a82 0x1814284859f0ea6) (w 0x176c332892f1afa 0x1744475891d0b52 0x34cc07885cd124e 0x1bf607885c71226)) (q (w 0x135426c80f30a6d 0x1fc404280ee8ed7 0x74c3e787a71022 0x6d40ec81db038e) (w 0x3bc2f08d7c81df 0x24240d288b50ca2 0x249c37e892f0cfa 0x24742e888eb0b9a))) (q (q (w 0x244c69980f110ce 0x3be07888670b8e 0x1bf611f8c7317a9 0x69445a8ca3125d) (w 0x2dbc47d83fd01de 0x22723e7c0f1123a 0x1e9c03382e10bd6 0xff43e789090986)) (q (w 0x3bc0d288b511f6 0x16fc489891d16de 0x249c2ee863b01e2 0x34ca0c5c18b0bb6) (w 0x16fc489818b0cf6 0xeea0c5c0f1124e 0x282c4df45898b12 0x177656d83ba8bb7))))) (q (q (q (q (w 0xe74089888f137d 0x1e9e5278b488bd7 0x1c4c3e7c3570765 0x220c3aa892b17ca) (w 0xe7432288491436 0x3c4323891d113a 0x22d40c582e30c3a 0x244c49780ef034a)) (q (w 0x1e9e1fe87a68fc7 0x24ac38987cf1b95 0xff42d284530eaa 0x227447d839d047e) (w 0x247447586050c8e 0x175449787e30b8a 0xb8c07885a911a2 0x3bc0d288b50316))) (q (q (w 0x3282077c0f10c9a 0x290c12c40f1873a 0x2a3c53d418b8776 0x17566cb8dce834b) (w 0x1f3e4b289c50765 0x8ba3f1cbe70dcd 0x150469d47f1805e 0x151430786709023)) (q (w 0xff42a484e08ce3 0x106e034841a90cf 0x2fba25fc4bf0af9 0x220e2af85630a16) (w 0x227608481110d3d 0x22d61b482df0765 0xcc2468c5131599 0x1ba2475c1130076)))) (q (q (q (w 0x18ea47dc39f072e 0x25c45a449098986 0xb741ca89ee9227 0x1acc07042dd8566) (w 0x76c6aa40e18d22 0x247608c869e8d67 0x249e12a8cb304ad 0x1cb2495c1610355)) (q (w 0x5c61c492f80ea 0x5c00e82589293 0x8541b08314803b 0x86c10a8962937b) (w 0x146050805092c7 0x27163ef83851115 0x27a505c6630b31 0x7a43eb409f8576))) (q (q (w 0x8541b683148577 0x28b611f85a49437 0x8ba521c115065d 0x5dc1da4a458bf6) (w 0x3bc147417782f2 0xa3e07783aa82f3 0x1a821d5c0ef1521 0x3bc54c46a181de)) (q (w 0xde60778378949f 0x29721c3c0ef070d 0x3bc5564a5981de 0xe06077838094bb) (w 0x2dc253fc0ef14fd 0x3bc5c34a8f81de 0x49607781249523 0x297a54cc0ef1775))))))) (q (q (q (q (q (q (w 0x3bc5a04a5f81de 0x260778008955b 0x3a178c0ef05e1 0x3bc009400f81de) (w 0x2af60778c6c8027 0x2e12566c0ef1969 0x3bc17f4b4181de 0xdc6077837085ff)) (q (w 0x27525a8c0ef1a95 0x3bc69749d581de 0x3be077819096bb 0x1df20c8c11f0e59) (w 0xb8c3144b6f8012 0x2e161cc86e896e3 0x2e1e00480130ed1 0x245ddc0130e59))) (q (q (w 0x30e625884a516ba 0x31b625884a50535 0x24009800f0edd 0x22dc0f087f298e7) (w 0x209610188249943 0x2dbe009800f16dd 0x166a651c105029d 0x17ce2e182250be6)) (q (w 0x32ce1148beb14b9 0x32d614789d5078d 0x33ce00480130e45 0x6ca697c9d50799) (w 0x2b609080ad1aba 0x6ce004800f1775 0x2eee1ac83610dd1 0x1e22699c36b0fb5)))) (q (q (q (w 0x83c1914d3583aa 0x284c15d87ea9a77 0x7740f287888577 0x1f5c0f8878a9427) (w 0x173c6814a139426 0x27fe4ff87da9a97 0x357617782fb02f1 0x5e26a6c10d1a99)) (q (w 0x64c0498d6582c2 0x20026bec3790332 0x13e425f4d9383de 0x3ba6cbc79110b6) (w 0x173c31e40ef82be 0xe641964dc9897a 0x33ca30bc617192a 0x3c5c34c95801e))) (q (q (w 0x5860b08cb4970f 0xc0c04b4cb58326 0x32d40c783c708d2 0x225204bc161051e) (w 0x47c07741619b26 0x63e17b828e81df 0x492104c209079e 0x11a61c1837313aa)) (q (w 0x32d6125807304d9 0x170c11a4cf393aa 0x3ba6c9c26d04ea 0x15445b740ef8022) (w 0x26a42724dcb8a9e 0x374e27b89aa9ba3 0x33a26eecab10c4d 0x2d2443f4ce98946))))) (q (q (q (q (w 0x3ec4fa80969bbf 0x1a94687409786fa 0x1a96089813281f7 0x18ea4fac4c30b05) (w 0x170c2ca463b8c32 0x47c3b44de18bde 0x379634386589bc7 0x1cc39d4de78b9a)) (q (w 0x1fc039872c9bd3 0x37b6389876c9bd7 0x19624d4c9a90b3d 0x37c62e68def8cf6) (w 0x14fc24a84031345 0x37d60e08cdc9be7 0x165c2ca83e702d5 0x8a42e88bc3063e))) (q (q (w 0x182412285a09bef 0x17962f288428c13 0x1df2421c67d1ba5 0xa941e74df9823e) (w 0x9d26fdc1ef024a 0x37b41dc48c7918e 0x37d62a18df49bdb 0xee2561cac3026d)) (q (w 0x316c09b4dfd85ae 0x37fe2968d7898b7 0x1af2700c4fb1bcd 0x2e9c4ba4425884a) (w 0x380e27e89aa92eb 0x2dba69bcd3709c9 0xa3a702c5190a52 0x381e33383cb0bf6)))) (q (q (q (w 0x642704c11f0e8d 0x11ec20541918242 0x2352705c433086e 0x4846f14e0d87fa) (w 0x48408f873a9bc7 0x15944da83ba9c1f 0x384668385a0936b 0x93249dc9a91275)) (q (w 0x9dc13989a9857e 0x123c16886269c27 0xff467f8d009c2b 0x385e2a087a69a03) (w 0x75403282e70bb9 0x386625b85828bbb 0x380256dcadb0769 0x13dc6854e018692))) (q (q (w 0x386e0df81329a17 0x9ba701c3491c05 0x239270ec20f0422 0x196270fc7c91c06) (w 0x100c6d64e218b8e 0x2d346724dad880a 0x389625186269c47 0x389e0ed82e70771)) (q (w 0x389a714c0a90185 0x38ae25181db136e 0x2a0216ac2d518a9 0x2e12716c247080a) (w 0xa3c6974b85872a 0x79c104838306e6 0x34be1d08ce48413 0xb9c6ee81db1525)))))) (q (q (q (q (q (w 0x13ec2c04a938946 0x169e2d385969c5f 0x19a270dc10d1c35 0x63c1e5437986f2) (w 0x63e0f78469079e 0x38b2234c21912c5 0x16fc44f49638232 0x171444b4e2d912e)) (q (w 0x171432c4e319122 0x1d9c3564e3389fa 0x2a7e0eb8a9e9c6b 0x178a5c3c54f170d) (w 0x178e33f833b06fe 0x372c6648e051a2d 0x7bc27b867f16da 0x345e19d886e96db))) (q (q (w 0x8ba702c3830469 0x11c44384e37854a 0x164c52285969c73 0xfbc1168596948b) (w 0x28544ea82749c77 0x28566dd833093ab 0x4c004800f0e51 0x44c08681609c7b)) (q (w 0x1bd637a831482c3 0x2e426a9c5511aa5 0x17bc2ca874d054a 0x39062fa863e9c7f) (w 0x18d215fc2bf0c6d 0xb2415f4e438c32 0x16fc33d8e3e857f 0x38fe0e587ea8593)))) (q (q (q (w 0x230a722c3fd1191 0x15ea5cbc665172e 0x39262528e478aa2 0x1992725c69b1775) (w 0x339229ac5f90a6a 0x393e6e78e4d8e02 0x138a728c6051131 0x15c09b4a6f94de)) (q (w 0x2a960ec8aa49ca7 0x160a72ac45d1185 0x199272bc4fb03ea 0x1dec5fb4e559caa) (w 0x182c237477b985a 0x2eea237c49308ea 0x350c35e447585ae 0x745448be28927))) (q (q (w 0x14b41bc401d802e 0x38bc2948dca8c17 0x7a427d867d0b06 0xa2630382888a53) (w 0x76c303c9b70775 0xb601684649513 0x3752232c6871a15 0x210c6fb4bf7867a)) (q (w 0x342e1078dfa9087 0x22fa104c3430411 0x2c0564dd5867e 0x25e19b8096815b) (w 0x17922d3c5c90b4d 0xf546d645e58bae 0xa262ec82889b5b 0x32ca4c5c2451315))))) (q (q (q (q (w 0x3fc1904cb3866e 0xab44e785fc9bef 0x162c68c83f50cd2 0x13b426a84630cb2) (w 0x162e33e85250cca 0x210a6fdc5ad0b3d 0x11140564843867e 0x3be07280ee815b)) (q (w 0x63a04bc1e1012d 0x4346fa418f8d0a 0x2ea60348ba89beb 0x15ea72cc1b91749) (w 0x19625c3ce49170e 0x39761a08e5b89fa 0x240a72fc60516cd 0x16d448f4e619c8a))) (q (q (w 0x12b464a4e638b7a 0x75403281389ccb 0x27a61a489e89ccf 0x39a647885c51231) (w 0x1c04735c54d1a5d 0x35c445d4e6d92de 0x39b61ce8e6c9cdf 0x31c61968c710b45)) (q (w 0x4ca738c5b304a5 0x28c435e4e738396 0x333e66781549ceb 0x39de0e981d90f5d) (w 0x32a611f8ca91091 0x2b0e03181d51585 0x53a73cc7010665 0x183462a4e7b9bc6)))) (q (q (q (w 0x31de63b87368c1b 0x39f666d8d430e11 0x1b0473fc8eb026d 0x1c243868e8192a6) (w 0xb7c16b86ea9d07 0x3a1e52f83209d0b 0x3a2628c854f0afd 0x37e2745ca5f0cd1)) (q (w 0x28cc43b4df98242 0x3a3632289029467 0x3a3e41d8645103d 0x2462748c96b0265) (w 0x18343744e938c8a 0x424748460d91f6 0xd641b0860c9d2b 0x1914430460d88ea))) (q (q (w 0x3a6632289149d2f 0x21ba74dc3570cd1 0x14bc64a4e9d8c8a 0x15043ea4e9f8a3a) (w 0x37742b14ea18ac6 0x3a8e07589fc9bbb 0x3a96457864510e1 0x1372753c93d0265)) (q (w 0x14cc6af4ea9805e 0x3aae32287269abf 0xee2531c3d514c5 0x11d647d83b508ea) (w 0x17e62fc83f10b31 0x9bc0d182a90469 0x3abe2a08cdc9d5b 0x2bb2160c2c102f1)))))))) (q (q (q (q (q (q (q (w 0x14e47484eb187d6 0x366e6cd8d129d67 0x5e275ac2df11f5 0xd9c3744eb7854a) (w 0x3ad41dd4eb986b6 0x252c6bd4eb5876a 0x3ad413c8bba9d77 0x1bc028427988ea)) (q (w 0x15040898a2288eb 0x1c1c3c286749d6b 0xb3c6b281b09d7b 0x1af20d8c47f08fa) (w 0x3af46984d659d6a 0x3afe75d86bc9d7b 0x3b0610680cf16dd 0xf5a694c4eb1a51))) (q (q (w 0xfc4226800f0026 0x2af426d4ec387e6 0x3b1632287ec957b 0x250a270c3d509c1) (w 0x394a763c05907fe 0x4447634e538222 0x35ee0898d7a9d8f 0x2c2764c5251a45)) (q (w 0x962058c21b042a 0x1b7c388830b8616 0xb8c09b86c30d8a 0x23b42dc88e49d97) (w 0x27145ee47578eae 0x7546c14bdd8fbe 0xed41cb8c449d9b 0x3340584c458776)))) (q (q (q (w 0x1a42de8eca8163 0x2b960898ae49d97 0xc2e38986e30615 0x1d2455384df0ac5) (w 0xb8c765830b0e42 0x16f4034849d03b2 0x3b2e63e813689bf 0x35f2070c0cd01c1)) (q (w 0x1adc6144d7d83be 0x72614cd8b0ac6 0x27ba00ec5bd003e 0xb8c303401f8a22) (w 0xb9c3c84607893a 0x28405e4ecf85c6 0x28e05180ba9da3 0x25de1d3811712ed))) (q (q (w 0x8f2769c3631271 0xf5c46c423d8232 0x3c0048013089a 0x160c106879b096e) (w 0x1a04277852513ba 0x184e3758612889b 0x265612c89950629 0x54c0a7805301a6)) (q (w 0xf3c1638a9893bb 0xd044384ed5879a 0x147426a4ed7868e 0x3b6e07487469db3) (w 0x4ca76ec23f1461 0x44c11f8edf9cea 0x87e00d821e9dc3 0x28a2771c0db0fbd))))) (q (q (q (q (w 0x3a421a1c3430116 0x3b9608981cd01b6 0x1af2773cdd90e79 0x3bae09c8ee99bb2) (w 0x3b72776c54112ed 0x22413a4edd822e 0x34c45aa87049ddf 0x7347704b55822e)) (q (w 0x13342c94d3181b6 0x3bc60898a9e9dc3 0x36da42cc95310b1 0xa041d64db78672) (w 0x191441d428184fa 0x3260648c1c875b 0x307608b81130f61 0x199468c8c3709a9))) (q (q (w 0x3bd61fe88ca9de7 0x3bb64918eed101d 0x24644068ef511c9 0x2bb46bf8eed0c8a) (w 0xbfa776c347139e 0xeb41474ef5875a 0xe0c1b98ef5079a 0x199c31683ce875b)) (q (w 0xb2477681e7075a 0xeb627a83470cb2 0x4ca5aac3a716a9 0x36c0e681131aca) (w 0x3bb632289109acb 0x73475fcebf0265 0x191448c87ed01b6 0x2bb46af8a4b0226)))) (q (q (q (w 0x2c0a1d6c2c9075a 0x4e2581cbd51632 0x381433346f58dea 0x3816756826f0346) (w 0x3ab62f78ee11a35 0x3bd627a83491be1 0x106277bc64f1de5 0xc0c3d64b07960e)) (q (w 0x8fc5404ef984ea 0x321277dc3fd1503 0x1f54642c4f50682 0x3bfe266859a9dfb) (w 0xdfc19d8b450bc5 0x178c2df8eac9e03 0x356a238c4711e02 0x3c041bf8669099e))) (q (q (w 0xdfc19f8be48bc7 0xefc3fc8c369e07 0x335433488d91a32 0x4c0814cd58a4a) (w 0x3c1e100844c9e0b 0x12dc55e80091e09 0x1fe42c1820d0f36 0x3c1c2928385077e)) (q (w 0x2a6417f863a957b 0x1a46c4463b86e6 0x3c1e4e48dce9e0b 0x36aa784c23f17a9) (w 0x360a785c51d0a5e 0x15344654f0d8392 0x3c3e204848c9197 0x303a788c113160d)))))) (q (q (q (q (q (w 0x3b0c46c4f1389e6 0x3c5e11f80fa9e2b 0x3c6611f83fd01f5 0x28e224806d0145) (w 0x155e2bd81ef0aad 0x3c6e27584a50af5 0x15ea065c0cb0205 0x362278ec4eb0962)) (q (w 0x118278fcd430d7a 0xd140b9446189ea 0x2c7627a8b1c9e43 0x3bda791c147172d) (w 0x19a2792c58b0a4a 0x160a55ec525157a 0x2af43348e55077e 0x12ac7234abd8a4a))) (q (q (w 0x314e2928c529c8f 0x2672793c5251ca9 0x2f0476c4f298a4a 0x2dde0da8b769783) (w 0x124e1cd84931c35 0x398c47685b311cd 0x216c2d888629c37 0x32a2795ce1b10d2)) (q (w 0x2fc1024ca9874e 0x153468640bf8916 0xd141828e049a1b 0xc1c13a4e058b9a) (w 0x3cbe2da8f189e5b 0x1f2a798c2f31531 0x36c2799c7ef039a 0x14442b24db19d72)))) (q (q (q (w 0xee279bc4971e6b 0x36c41cc8f3985a6 0x3cee27984d69b63 0x1ee46af81cd0fb9) (w 0x1e660e387989e7b 0x3cee07985331e75 0x1e6642c873d0f31 0x8a79cc39f1e71)) (q (w 0x2dba79fc0c10556 0x18ee1bf881f0c76 0x5e27a0c8590e79 0x36461542f585ea) (w 0x1a960e686a49e87 0x13527a2c1131121 0x207a7a3c3eb09e6 0x13cc6b04c7998f2))) (q (q (w 0xed416f8b849e93 0x126479a4f4b8776 0x2445ce87229e9b 0x1b9428a409183be) (w 0x1b9602e889c8a2b 0x13862708b4b1239 0x247624c85110ab9 0x2c025cec05d17e1)) (q (w 0x25c46174bf180ba 0xd9c16c83ba985f 0x1c5e34887169e9f 0x3d4625a84a90535) (w 0x157a7a9c5411225 0x1ca27aac53b0a1a 0xfac6e34f5780f2 0x3d662888c2a9b8f))))) (q (q (q (q (w 0x158c2af850d17dd 0x3d763028d449eb7 0x37f276dc0f71db5 0x37f67a58eb90732) (w 0x172421b4f5f8dda 0x3d861f584f30116 0x246a6acc4f31ab1 0x11ca7b1c5d91bf6)) (q (w 0x37ec5ea86990572 0x3ae47a542b99ec6 0x2f5619e832288e7 0x13927b1cf4d1ebd) (w 0x44c69244e58226 0x37406b869e9a4b 0x126e24d8f349ecb 0x3d8a714c4a91c51))) (q (q (w 0x3fc04b4f359eaa 0x2c06580869a812f 0x3a7aac84d1245 0x10cc23d840b1e26) (w 0x13cc0458f611db2 0x3b0c2c94f1387d6 0x21f478488769ec3 0x3d9e428886f10fe)) (q (w 0x1eec3e58f090f91 0x2aa27b4c7c30f6e 0x28642cf4aa987fa 0x3db629c87a69ed7) (w 0x3daa7b7c6050b3d 0x2fcc75c4f6b8c0a 0x10dc023842e9ee3 0x37a60748de89ee7)))) (q (q (q (w 0x3dd625384b30011 0x11ca62ec05f18b9 0x11ce0e58e7317e6 0x9261fe89690491) (w 0x16927bbc1f9097d 0xca650c8cff0652 0x167a5eac0f917a9 0x252c272459f969a)) (q (w 0x2d3673f847289cb 0x1e4256cc30315b1 0x2b9c34d4e7f9e1a 0xa1c7454ae797e6) (w 0xc5c13a4f798516 0x11847524f7b84e2 0x22da7bec67b1d4b 0x15047be8f7f8f4e))) (q (q (w 0x22c432d899912fe 0x19fc4548ea50cfe 0x3dfc4544ea59d4a 0x19fc7bec5411162) (w 0x19ec32d899912fe 0xe741b18a789eff 0x2c3c43687db03a6 0x19147304f8190be)) (q (w 0x3e0e7498eed1cc3 0x39144444f819f02 0x21fc43d88511f0b 0x2eac2848a331f02) (w 0x3a9427a86591dee 0x3e1e3d3886c9f03 0x217c4318b0f10d2 0x3c2458c87789f13))))))) (q (q (q (q (q (q (w 0x398411f8919156a 0x3e1443d47799dda 0x3e243bc8e6190fe 0x3c261ce8e4e8ef3) (w 0x216c47888ed0a82 0x19ec3bc88e711c6 0x2bbc752865b1f02 0x19ec1d68af08ef3)) (q (w 0x2bbe74687790ba6 0x1574331848f0c75 0x142429781e7151e 0x1d1419a8ef30ffe) (w 0x8fc3a987510a82 0x21c476b8f671112 0x21fc43d881f10a2 0x19ec27a879b15de))) (q (q (w 0x21ba19ac7790ba6 0x19ec4458895075a 0xcd63bc85d3066a 0x22221d6cf831d2d) (w 0x21ec42888d71192 0x28cc19a83ad10fe 0xcd474e8e2c866b 0xcd63bc85d30c3a)) (q (w 0x3bb42da8f191495 0xeb619a8e971466 0x1ee443b8f2f10a1 0xcd619a83ad10fe) (w 0x227c1d6ce171145 0x252c50c82488c77 0x158c02c805f0e7a 0x2a92124c3fd14ae)))) (q (q (q (w 0x385c3e844df89be 0x2bb2519c7d50ef3 0x19ec5194aef866a 0x15c20289429467) (w 0x14344d940578222 0x3bac06c889d0872 0xcd4577886e9c5b 0x19f477b858a866b)) (q (w 0x1eda577c3350a4a 0x23243dd4e9d990a 0x321423887c71dfa 0x232657783fd1d3a) (w 0x21b442981131935 0x326e23883fd10be 0xff42da8f171145 0x226c71687de9d3b))) (q (q (w 0x12444a18f17019a 0x16d42a08a57092e 0x3a7403481d907fa 0x3c5c44a8aef13f2) (w 0x232464d83fd0b6a 0x3a82464caef08e2 0x12740e987530e8a 0x1f1c3d787bd1ed2)) (q (w 0x178c64289f90fa2 0x14ec7ac475395de 0x295c52a801d0a7e 0x2a3424e8aa50482) (w 0x227c3ef81d905c6 0x3c5c44588951136 0x3343a98f8900d2 0x27e44648f2b0bc6))))) (q (q (q (q (w 0x1d4e1fe8aef0cb6 0x198426b48c98cf6 0x3e427a83410642 0x28ce51987c6951b) (w 0x22541fe8f170c75 0x3e245468a331e2e 0xff43a988c91e56 0x44c7aa463b95de)) (q (w 0x226464287cb0ea7 0x3d7a464c90508e2 0x1b141ee8a338e22 0x4dc62d853f0a76) (w 0x22c444c811317d2 0x232448f85e3093a 0x3ccc3f787cb00d2 0x233457789f9190a))) (q (q (w 0x24442dd89051236 0x2262464c63b10c6 0x2a3417187cb16be 0x3dfc33d8923123e) (w 0x18ec48288631192 0xe5c4f7463b95de 0x326e36b88909193 0x32143e1847111e2)) (q (w 0x1af4239447191c6 0x39f451883990e12 0x8fc0898f17080a 0x178c454889105c6) (w 0x1f9c3e1847111da 0x238c57789f9190a 0x23942d788bd11d2 0x11c631d885b11ce)))) (q (q (q (w 0xb8c3e18b5f1121 0x19ec47888ed151a 0x238c42d84711efe 0x3c94238caef0c76) (w 0x33ba238c4710cfa 0x76c3c444739e82 0x3e40b345e383a6 0x21b41ce885282cf)) (q (w 0x282432a8c0c8c77 0x22f634f8f5a8cab 0x5540a780791c11 0x2bbe0f28ce31db6) (w 0x278a629cc53162d 0x24c24f1c2e30b66 0x21aa677c90d0d0e 0x16f43564e098c86))) (q (q (w 0x254c6e789209c5b 0x190c5854e7d8e12 0x245c3f288ee9d43 0x76c2b14ea5921a) (w 0x3bae1b782fe9db7 0x3bce5e78a8f024a 0x13225adc2c716b5 0x3bf621f84450f36)) (q (w 0x3bf425e8cfd1ca9 0x15fc0f6857b0a32 0xd440c04e558a32 0x19a428c8b170a0e) (w 0x60672a85190afe 0x22ec40b89371145 0x24de1688cd88a33 0x23d272ac64511e9)))))) (q (q (q (q (q (w 0x6dc4034efd8bde 0x23c0aa4f418fce 0x3d6606784c89eab 0x4ca621c0691885) (w 0x3ea00bc137002e 0x62a7b3c247080a 0x62e0ec82d906d2 0x1a7a7b4c39d1a59)) (q (w 0x254c3608bff002e 0x2f5a7bfc7090e1a 0xe401d8b571a7e 0x5c09b80010073) (w 0x216424986bd0192 0x21da5abc1130a86 0x1e3a69fc793010e 0x21c040878b023e))) (q (q (w 0x1e7408f8f569f03 0x53c0218f81100e 0xe0c1474f5782aa 0x141429383529f03) (w 0xd441c843538afe 0x142c21c4187830e 0x1bac3ac85ec8a0b 0x1d661b18b0c8bdb)) (q (w 0x962586c3651619 0x946170806704a2 0x367a7c1c2e30f9d 0x12843d04f85846e) (w 0x11646d14f898c4e 0x109473944598876 0x17345074da381b6 0xcdc52e8320941f)))) (q (q (q (w 0x22362df888c9f17 0x387272dc5cb1cb5 0x190c4254e1d860a 0x384c042830e9f1b) (w 0x83c006827f04de 0x20f27c7c2850422 0x19143be4f91841e 0x340038f911f27)) (q (w 0x443b44f958022 0x3e327cbc00d000e 0x20ec2df85950bde 0x3e443be820f1f2a) (w 0x3e360088007001a 0xd247c785c71d55 0x1c0068f910efa 0x1c8a7c7cf8d0022))) (q (q (w 0x3e5c1ce8f8f0baa 0x44003800d0e56 0x4439d8f8d108e 0x17563da800d000e) (w 0x3e361fe849d1345 0x2f522eac5d5107d 0x52c1fa4bd5841e 0x83c2f785989f1f)) (q (w 0x33060e88cc08b33 0x3400380110eb9 0x1ca470b88469f23 0x38cc42788370b7e) (w 0xd1c33f858b08c2 0x1914321883b1096 0x1ed400680070022 0x2daa7cacf910baa))))) (q (q (q (q (w 0x1a2472d4b6b8a46 0x29227cdc3471f33 0x3e7e41d8f9d8b8a 0x1dc27d0c6411095) (w 0x31e23b8c81f0672 0x207a7d1c81f06fe 0x1ed41078f9504b6 0x83c596425b8baa)) (q (w 0xe743c08964965b 0x37b66f686ac9f2b 0x2cb62ca8b2d0bfd 0x31e419180ff0721) (w 0x20fc70b884e8723 0x3400380110eba 0x83c13f8b2c98f3 0x3e9612d883e965b))) (q (q (w 0x3e9e40f8c810649 0x2cb27d4c3a30ce5 0x196c6478fab8b8a 0x3400380110c3a) (w 0x3e7a7d6cc79105e 0x191463c882f041e 0x3e761078f9c98f3 0x213c3b786d70ed1)) (q (w 0x440038f911f3f 0xcec7d14f91801a 0x31e440f8f91104e 0x30fa63ccfad1096) (w 0x3e9a61fc1d905c6 0x3e461ab836506d6 0x374a63ccc791f49 0x3e4a6e9c68b068a)))) (q (q (q (w 0x162c7d04f938676 0x443938c79106e 0x13727d1c00d000e 0x3e4c7d14fa78a4e) (w 0x3400880070e4e 0x38861a28e209f27 0x38843918f190eb9 0x1dbc3b485b104b6)) (q (w 0x31e441b868b09da 0x1c7c98f9d0e52 0x1f6212dc011001a 0xe6c1b587fb03c6) (w 0x1f660da83b90776 0xa2c107827f0721 0x347c8427f903e 0x17944f1428b841e))) (q (q (w 0xe5c1cf846f0a92 0x18143e783fd0f4e 0xb8c145884f1066 0x1ca42d485c70e46) (w 0x3e8441d8fab165a 0x1cac414861d1096 0x1c008876f04b6 0x19f4629428b801a)) (q (w 0x3db42bf439189da 0x40c0c4884f1066 0x175409488751716 0x1c008876f04b6) (w 0x1494276867d001a 0x20dc145858b0722 0x3e74747425b98f2 0x2e2c18c825b105e))))))))) (q (q (q (q (q (q (q (q (w 0x19f42c584ed162e 0x96e63c88370516 0x4d2145c5170afd 0x1c1c637403b8076) (w 0x11be2e38c8e8723 0x152638387851691 0x296233ac88f0ce9 0x149c26a47fb8b8a)) (q (w 0x2fe42e28a449053 0xf5c321872d0c8a 0x10f4221824f0622 0x112471e825b0892) (w 0x20de12d843d0886 0x10bc21980890995 0x132c2e48eaa8997 0x38f41ec83d70c3a))) (q (q (w 0x96c21e84430892 0x1cb2265c8370e46 0x20de46c85c98c86 0x13c412d83d70996) (w 0x10f422184491c7a 0x1fec64744cb84b6 0x112471e83d70c3a 0x196c12d843d0886)) (q (w 0x223e27884d49077 0x1d242af85410e75 0x7343b486a50d8e 0x320428487731b56) (w 0x223c5ca88d901a6 0x20ec39684f109b2 0x112471e8c4707ae 0x1df412d843d0886)))) (q (q (q (w 0x16c43b744cb8996 0x2964647483b8996 0x96c21e83d70c3a 0x11be396846f0e5a) (w 0x162c6d58e170e75 0x132c3b7833f08de 0x112421e8443188e 0x3c643b4446f84b6)) (q (w 0x11bc41d876f0e46 0x132c1eb8daf0ee6 0x112421e8443188e 0x13b441b446f84b6) (w 0x11bc3be825b07ae 0x1cec70b876e906f 0x110c41b8dab188e 0x132c12d8449087a))) (q (q (w 0x1dae27a876a906f 0x2b241dc4ef1f4d 0x2962056c55103d2 0x278e217882b9056) (w 0x1d72596c0f709b1 0x1d725fcc0e701ea 0x1d72629c07900da 0x3b4263cc07300fe)) (q (w 0x1ddc5fa4c8180e2 0x3c6445147778cbe 0x13626d5c9011246 0xa6a543c14b150e) (w 0x138a747c4ad0972 0x38454a81131b8a 0x13d454689c09da3 0x14bc1fa8dae9e33))))) (q (q (q (q (w 0x8a41138f1909ae 0x154c2464f1989ea 0x3c645468c849edb 0x3c6601984d8951b) (w 0x3e4627a834119da 0x1c647078d7f1bb1 0x12741e28411029e 0x24cc1fe890f0d1e)) (q (w 0x1b644a98bd69f27 0xb8c7078253102e 0x3e4c2bb8e6f029e 0x8fc48085b51266) (w 0x383c6bf895097af 0x2cbc12a4e6f820a 0x243c737815100a6 0xff411f8bd70d0e))) (q (q (w 0x23c42da89011146 0x36bc6b083db19d6 0x84c7c8822d1246 0x21b454684f50682) (w 0x135c0b382a5190a 0x3e3c6d7416789ea 0x8a46524b2f89ea 0x279c546893502ce)) (q (w 0x174463441679112 0x135c3308cac93cf 0xcfc4f386590642 0x1d2479a49e79232) (w 0x39cc36286c70e22 0x162c0e5890f1be6 0x190449a8999156a 0x24b448088a30226)))) (q (q (q (w 0x32b2546c92311ba 0x2a3432c85cd17ca 0x34c07f831d0fee 0x2464113833f13ce) (w 0x139448049e78452 0x19447818cac951b 0x2b62328c9190b9a 0x29740bc8d7f0752)) (q (w 0x9d411b824b1b3e 0x1943d683030ca2 0x349c09888bb00a6 0xcfc4278a8d0d7a) (w 0x44c27888f11232 0x13b448781cd1202 0x24641bf8cac95b3 0x349c54686bc97af))) (q (q (w 0x3b41908bd71176 0x243c19f8ad90e76 0x44c27888f109da 0x32b2546c9010faa) (w 0xcfc54687f71412 0x33d2546c9191112 0x18f45a086031afe 0x24cc3d685cd0d12)) (q (w 0x213c247849d093e 0x2b6648083fd067e 0x3ec11b865113a9 0x24642d6833f00a6) (w 0x13c4478890107fa 0x34c4278f8b050e 0xa1c4a68418850f 0x22ec7c582eb15b2)))))) (q (q (q (q (q (w 0x13b44878889109e 0x23c41fe89190b5a 0x34c480811309e2 0x14ec50c82b8850f) (w 0x127424884970d7a 0x16b458381371286 0x173479642b987fa 0xf7432085148ca3)) (q (w 0x1cf47b1841117be 0x14ec27287090e32 0x24cc24e8f8d1be6 0x14c03287ad0ca2) (w 0x76407d82370572 0x24b40898a8d050e 0x222419f87d511ba 0x24642d684ed121e))) (q (q (w 0x13c4478890107fa 0x88c4f389231146 0x1f544448229044e 0x33ac26c428782ce) (w 0x16d46d542b98cb2 0x136465e83dd91e2 0xa9418e87d510da 0xf72272c9230c92)) (q (w 0x139415c83dd89e2 0xa9418b831d1246 0x21b215cc86d0faa 0x2aac12c431787ba) (w 0x1396287856487bb 0xc5c4914651892e 0x1a476543178faa 0x279e6b088f0929b)))) (q (q (q (w 0x21b42d98ca51b56 0xaa440e4a8d9246 0x23c240ec27d053a 0x207465e8aab9e5e) (w 0x193426c8a8d1266 0x21b449a89230c96 0x1936451831b1202 0x21b4546cf2f1245)) (q (w 0x94c22086d895b3 0x2f5e11f85b305c6 0x2ad42e5881d1ac5 0x23c44918bd71266) (w 0x2404326865b15b2 0xcec18d88bb1146 0xc5c43687d50426 0x248a326c88902ce))) (q (q (w 0x4cc35e89531826 0x2224089832101a6 0x1f5448088a310da 0x59c14382b90c9a) (w 0xcec6fb464d9112 0x7640e688bb0fee 0xa1c15c87d50c9a 0x39a2326c88902ce)) (q (w 0xa7479782310b0a 0x2404451892317c2 0x21b419d868b079e 0x6642c7802a853b) (w 0x1fdc29380ff09ba 0x6d414e88bb0396 0x3b0c7478d48853b 0x6640c9802b02c6))))) (q (q (q (q (w 0x1eb429380ff09ba 0x6fc0ea87f7102e 0x35b2015c1b50396 0xa7401588bb0676) (w 0x3cbc3208e688057 0x240445189351246 0xcec345858b0cb2 0x1c3c5fa419390da)) (q (w 0xa763fb86df06d6 0xc6c43a8d61195d 0xb8c14e825295b3 0x228c11f85b301fe) (w 0x24d449183211266 0x84c56c858b1786 0x64c45d802b10da 0x248a015c7d5062e))) (q (q (w 0xa7648081939d3a 0x23c2546ca8d1201 0x243c0158ad9853a 0xa1c43682b90c9a) (w 0xae44481670faa 0x8ca0b3ca8d10d9 0x228a143c0330b1e 0xcc119416782ce)) (q (w 0x8ca15cc4dd1a52 0x13b415c802f19fa 0x163e1f582328573 0x23c415c85251651) (w 0x59e18887d502ce 0x240215cc6451cd1 0x1fdc45189231a62 0x21b432189350a66)))) (q (q (q (w 0x59e0b3890f0faa 0x163e26a8d190b1d 0x2b62326c0331d51 0x21b418881670b1e) (w 0x120405d41678faa 0x17c42c940bb818a 0xc5c0b3458f8b7e 0x1634152866682cf)) (q (w 0x136407b8233045e 0x13d433f8461050e 0x2ad2143c3111652 0x3dc78c43178c86) (w 0x17c632189928b1b 0x168c01f83fd0235 0x17c201fc315018e 0xc4411782a9054a))) (q (q (w 0x46e1718e70818f 0xc5401f80d313cd 0x66201fc86d047e 0x1fdc29980f303ba) (w 0x205c34e803f06c6 0xcb41988b1f170a 0x1b6450189531432 0xb8c2d982530db6)) (q (w 0x4a449689330d1e 0x21b411f88bb09ea 0xfc30e8316807f 0xa9c06389230ab2) (w 0x8cc1178291054a 0x228c14383110426 0x31a01fc4f50b1a 0x13d433e85250c9a))))))) (q (q (q (q (q (q (w 0x59c594803f121e 0x54c6f4814e807f 0x162c59440c79c1e 0x3b4c3fb41678692) (w 0x13d44808bab022e 0x8ce2e38e928333 0x66640b81991145 0x24d2143c5431f19)) (q (w 0x2c720ccc6430332 0xfc0cc8233160a 0xff42848aa28333 0x240424f84d707b6) (w 0x23c40748d67036a 0x22c39d80c70f5a 0x14c0398027010a 0x9e1a484f51246))) (q (q (w 0x54426c80331c1d 0x14ec29f82dc8067 0x158c24d83bb076a 0x1be450187450e16) (w 0x22ec3fb8363062a 0x237449681e703ba 0xeec17383168523 0xd8c18a8a030e16)) (q (w 0x22ec67187ad0bc6 0x3cc70787f7130e 0x34c07480f70e76 0xd2427a82130066) (w 0x9e0b3890f004e 0x338c0da82910f59 0x3dc24e873b018e 0x2a1c49980d301d2)))) (q (q (q (w 0x240447885cd1146 0x6640138173163a 0x13d41a48167121e 0x4ca013c03f0426) (w 0x33143324033884a 0x190c48c89350a66 0x36c3fb80c78c8a 0x5cc478803301a6)) (q (w 0x240445181131246 0x23c46b08e9282cf 0x44c06387f71b46 0x6661f58e92818f) (w 0x116c081851f0535 0x10cc21b800b080e 0x23c40cc84d51c16 0x31c069802f0066))) (q (q (w 0x98c32782611176 0x228c0898167068a 0x1f5418889011246 0x14fc24889a2818f) (w 0x66673a813682cf 0x2c9a123c059048e 0x98e08982450732 0x1fdc3d6834506e1)) (q (w 0x7640e681d71176 0x353c14d4291909e 0x15fc2c1820d0a9e 0xa4448784ed036a) (w 0xd141818d0a854f 0x72c0e488bb0f5a 0x243c15385270fee 0x31e3ea80c70522))))) (q (q (q (q (w 0xa4601f8027160a 0x31a153c1d91655 0x3a4c01542dd9656 0x12642f48624884b) (w 0xcc46878ed10b3a 0x1c3c4a9894b0ece 0x2e147a582df0e12 0x2ad449189630d36)) (q (w 0x190c06b80db01ba 0x234c46e892d062a 0x3d2c18b449b8faa 0x5c06b88eb0d36) (w 0x1b143858133026e 0x1bcc37c8a0312a6 0x237449681130936 0xa9c10989010faa))) (q (q (w 0xa4416e87d5018e 0xac01f88a3004e 0xfac01988f085bb 0x14cc26b84d501a6) (w 0x126e45189010226 0x98c06b80dd1c95 0x44c1fe82470066 0x23c4278849a848f)) (q (w 0x1fdc4808923048e 0xb741b28363126a 0xa4415384251146 0xfc46e892d018e) (w 0x31e01580270faa 0x37435e806b1b11 0x2164715803701ae 0x228c46f873b0926)))) (q (q (q (w 0x23c4278864d1d46 0x4342a18923050e 0x6fc299824f11ba 0x243c32d8ab50faa) (w 0x234a035c9010cfa 0x240445188df1d36 0x14cc3ea81bf00d6 0x35e4cc8d5e80d7)) (q (w 0xfc32d806b1176 0x3be2035c817004e 0x2a0c0298065046e 0x13b44878d7f128a) (w 0x248c1fe88170cb2 0x24041a2817311e2 0x1ae0358b28848f 0x1c2c40b81b70a31))) (q (q (w 0xebc1b183151406 0x91a131c0db0426 0x228c58287d50466 0x1fdc3ea82631176) (w 0xfc01380c700d6 0xbc52240278056 0xfe0348c608057 0x36c2035c5231c31)) (q (w 0x77407740c797e6 0x8ce017881881df 0xeea123c44f07c5 0x1962131c36b039e) (w 0x2af2148c6870b7e 0xc1413742a78d0a 0xfb459642dd866e 0x109607987f687c7)))))) (q (q (q (q (q (w 0x20ea227c51f09ad 0x3b426b449b81e6 0x243c2c589348a33 0x8fc63b84e88b1b) (w 0xff408b854d10d6 0x380473689308bc7 0x23bc49083a10bc6 0x191444345e98b16)) (q (w 0x16342f488a08be3 0xb9c62a45e98b16 0x2f0c49089310c0a 0x2de43d5839d0bd2) (w 0x7a40ff88b9102a 0x16342c581b50402 0x39f41d845e98ab2 0xe743e082e1039e))) (q (q (w 0x2c6451643b18fea 0x24c45db860504ae 0x8fc58189170522 0x35c42d4892107fa) (w 0x23bc3d583b11172 0x37ac03a806d10d6 0x3a44f280f30e5a 0x54c0a78b7b00a6)) (q (w 0x16342c584fb0bd2 0x38cc48b45e98ab2 0xe9c2f188ef0c8a 0x24c47118e0c8c4b) (w 0x388470088ef122e 0x2de41d386251ba6 0x17a44908121102a 0x13ec45c898111fe)))) (q (q (q (w 0x1cb44f285590b1a 0x19362c580f701d2 0x31bc47f81050bd1 0x181433987850e0e) (w 0xe7470089211262 0x1934327c5590b1a 0x41449c469d8b16 0x7fc036881502a6)) (q (w 0x21ac1d887ab19c6 0x1fd432687c10d3a 0x3dc4f280f30e5a 0x16342c584fb01d2) (w 0x1bf447f43b18ab2 0x23bc48b892110d6 0x33bc4e782911bce 0x19362c585591262))) (q (q (w 0x1a761718e7d0765 0x135a327c58b0c9d 0x1f0434e46db8a4e 0x193c36d864d10d6) (w 0x163427d83b1073a 0x162c450858b0ab2 0x2c942bb89c08c9b 0x135c5ca894107ea)) (q (w 0x221c27d8dd50296 0x193e2c5864d13ca 0x16cc1ce85870765 0x22841ab823f0c0a) (w 0x27942c683211242 0x221c6428cef05c6 0x193c43585590c9a 0x189444343b38b16))))) (q (q (q (q (w 0x47c2e38323102a 0x10a41eb8c69150e 0x13644908cf90086 0x22845bf83b10bd2) (w 0x26046b8820111fe 0x163442583b31172 0xec627d85590b16 0x14da1d9cc750dd1)) (q (w 0x60a2c3c43b088a 0x116c5b741838b8a 0x135a280c50108fa 0x1636284851313a6) (w 0x1f3a215c3f10855 0x73c62545e9873a 0x17a4444462580ce 0x12ac28b8b6e8c9b))) (q (q (w 0x1ac6e58e2f0afe 0x14a47448ec08c9f 0x7a427a867d0a4a 0x7a427d864e8a53) (w 0x112c1e6464f8d0e 0x1c54110444b8f02 0x6414c8cb906ba 0x257412b82530cbe)) (q (w 0x1db43b187070dc6 0x16cc11f82e316e2 0x1b4c304827a8533 0x95c12980190442) (w 0x1db43b086e31432 0x662d9823f05c6 0x88625c84ad16dd 0x641e986051111)))) (q (q (q (w 0x16cc2c2888106ba 0xa642f3864d091e 0xb8c2c28881091e 0x397c444401990fe) (w 0x14ac29c896d0736 0x16cc00c8e571c5e 0x7d4437887f047e 0x9ee2e389e88033)) (q (w 0x2cd414cc7011a3d 0x193c3ff888910f2 0x21bc13d8851047e 0x142400c45e790fe) (w 0x6d44b385390afe 0xe7465385e91cbe 0x214411f82e31112 0x13ec43f886f04f6))) (q (q (w 0x662df88850b52 0x28b416887510895 0x21e446d88d708a6 0x21c45068ed71112) (w 0x156444088730032 0x9ec428886f10fe 0x16fc44285c50b52 0x112e76b83b08033)) (q (w 0xd5c4e98e591111 0x14a45c588750ffe 0xb8c443887f10f2 0x9ec42880190896) (w 0x1e1200cc5bf110a 0x259472f845304ca 0x179c44285b305c6 0x214411f888110e6)))))))) (q (q (q (q (q (q (q (w 0xe7443c887f04f6 0x35c4438886f1112 0x153472f42658032 0x221429485b30ffe) (w 0xe7413288870592 0x35c4444887110f2 0x21bc428823f0032 0x1fea00cc27b10fe)) (q (w 0x21da132c9b907d6 0x13ec43c82651ede 0xe744b2877f0e9e 0x222434588710cfa) (w 0x112e00c8687110a 0x112c2d8826510ed 0x19f4343888509f6 0x6643f886f0032))) (q (q (w 0x1552225c641110d 0x6458945299a0e 0x21f4292844a8bcf 0x7fc4fa444b8032) (w 0x11340a384d68c13 0x221c1d8844b09f6 0x3c8c43a464d8bce 0xec4225801909f6)) (q (w 0x19342f388870cfa 0x112e32083b08033 0x9d413982f90469 0x36946fc8237040e) (w 0x13645d5839d07da 0x174433f886f10e2 0x640b9808b0f7e 0x221c444858510fe)))) (q (q (q (w 0x5640cf45e789ea 0x8ec24c849502b3 0x36940ad83670da2 0x39ac1d08ba50f0a) (w 0x7c40f287dd0ffe 0x21cc0438155036a 0x18142a085ab1102 0xe74437419f85c6)) (q (w 0x1e4c251815b0c9b 0x15042d58105033e 0x21ba0cfc2e30c0a 0x5440da805301e2) (w 0x21c4171819f029e 0x16ac00c887b0cfe 0x21c20cfc4f51112 0xe7466787ff03ce))) (q (q (w 0x10742138429074e 0x196443784d916c6 0x21ec2a0819f09ae 0x13d444486050032) (w 0x21442f38d58833f 0x221c4448541033e 0x21da0cfc01910f6 0x22242a0819f0f4e)) (q (w 0x36920cfc01910f6 0x22242a0841d873a 0x26ec76b8a39047e 0x6443d8129033e) (w 0xe74294419f90fe 0x74c4e645e78c0a 0x3b5c0cf82e313a6 0x26ec11f801910f6))))) (q (q (q (q (w 0x1c245c484348c9f 0xb4407883b900a6 0x14745b784a71636 0x74c52083570cd2) (w 0x2eac5b187dd0c06 0x172c4448541181e 0x3b5c32788850cf6 0xd2419a887b09ea)) (q (w 0x16bc44385850032 0x222219ac9bb047e 0x3b5c19a83b9873a 0x1cf460c84d6866b) (w 0x73476f8a3101a6 0x357c43d85410fba 0x8fc2788cd51112 0x21c41a2885108e2))) (q (q (w 0xee6089867b0772 0x193e6a1873d0d75 0x21e234ec2cd02f1 0x22142d98e5f0a82) (w 0x8fc00c887b073a 0xcd443e46bb90fe 0x21fc35d82c910f2 0x21c44288889110e)) (q (w 0xcd61a581291472 0xcc235dcc510e11 0x204237ec23f0a92 0x1f7406a850d1b5a) (w 0x5c2af8d8b0d46 0xb241dc8d5f1dbe 0x1cf437e88851e7a 0x21ec2a084410d7a)))) (q (q (q (w 0x8fc444888116da 0x214443b867f10fe 0x345c43c8113110e 0xee619a83470f72) (w 0x21e41dc88a70ffd 0xcd644483351a2e 0x15041dcc82d1091 0x273c4378879110a)) (q (w 0x21ec42888890cfe 0xcd443f88870b16 0x3c24437471590ee 0x1c54438887f10a2) (w 0x162c43d88890a82 0x273a38ac887066a 0x1c5443c47638cf6 0x221c19a8763110a))) (q (q (w 0x25dc437433590ee 0x1ffc44488790a9a 0x25b460a88c28e2b 0x19f42928c0f19fa) (w 0x66c43b8989110e 0x1b5c43847158e2a 0x3bd43fdc3450f72 0x262443788891be2)) (q (w 0xcd4443887910fe 0x1fea40cc71510f6 0x231a3fdc24f1376 0x10740cf823701ee) (w 0x1ee40458f1310fa 0x5cc33f88710cd6 0x206444288db0ff6 0x21fc38a887b0a82)))))) (q (q (q (q (q (w 0xcd42e8886f10f2 0x67e444888710ee 0x3bd419ac6d70f71 0x222443f8e17110a) (w 0x21fa20ec887033e 0x222420e88511c8a 0x385c43f441d833e 0x3e147024715910a)) (q (w 0x1ee40898ead10fa 0x22146f88ef50b9a 0x15040cf887f1c2e 0x1074438867f1112) (w 0x1c5220ec88710de 0x222420e84710592 0x1076443819f081a 0x222470b82c91109))) (q (q (w 0x67c206888708e2 0x1fec43f471590fe 0x222420e871510de 0x12ec720441d90f2) (w 0xe00181028977 0x2dba38ac23f1481 0x3c923fdc4ab096e 0x19f40cf840d0b0a)) (q (w 0x206620e887b110e 0x1e4c43882e719b1 0x15ec2bf8221077e 0x22143d385390302) (w 0x14942c58f291716 0x67c444887909da 0x643dc88870cfa 0x206443e841d10f6)))) (q (q (q (w 0x1076589819f90fe 0x21dc40ccf2f10dd 0x1ee4428841d0b8a 0x20ee43f88790032) (w 0x67c41d85c71625 0x1a2c1a28b429077 0xa8c3f848c79076 0x19e43018a491ac2)) (q (w 0x153434987070f0a 0xf9c2c742a3874e 0x1ffc0f7846512da 0x643dc84bd0546) (w 0x99434584f710de 0x13dc11f819f0cb6 0x20ec4378f2f10ee 0x21fc00c87b910a2))) (q (q (w 0x67c58988c710f2 0x18f4156869c8547 0x21e2156c34f0c7e 0x25c46ef43e79c2e) (w 0xf9c43f458f8e7a 0x2a9c38f85a487cf 0x3a426546798b6a 0x1a4e5bd814f00ea)) (q (w 0x144c251858f0ac1 0x7cc0fe87dd0f26 0x54a34ec19f036a 0x37e2349c8770d26) (w 0x7443ff87dd16ea 0x1c7e2518561038a 0x3dc0dd8df90ffd 0x12417e47f193a6))))) (q (q (q (q (w 0x1584265848f009a 0x5543f880f301ee 0x1c7c3c98d3f1b9a 0x150434e86930b1e) (w 0x13f47cd888510f2 0x371c589404990ee 0x124284851313a6 0x31f2024c19f10ee)) (q (w 0x1360eb8a9f0946 0x36d217ec2e5088d 0x130431e86031082 0x172c54f87930612) (w 0x1bf422088850d7a 0xd14428887f047e 0x345c08988890a82 0x377a223c3470f72))) (q (q (w 0x138c2a087350f06 0x15042238689110a 0x1ee468b81131112 0x3cbc43f4447868e) (w 0x214468b844710ee 0x21e41a387b9068a 0x1246bd87b8888f 0x21e42a083131a0a)) (q (w 0x1264448447110a 0x32fc43b831310f1 0x12644484470092 0x1a2432c85bf1625) (w 0x111c0cf804911b6 0x126437887f1112 0x252c289848f1b1d 0x180c40887dd0c7a)))) (q (q (q (w 0xc4c1fe83ab0f72 0x25dc4c487ff09ea 0x21bc43f88790a82 0x1240cf8889103e) (w 0x173418283450d12 0x214440c887e888f 0x21e427a87b9088e 0xbcc1c044478092)) (q (w 0xeac0f084cb951e 0x12422389888b1f 0x22141f38888888f 0x1260248989088e) (w 0x21ea1f3c5411d79 0x12644480490546 0xa8e1798a991721 0x1592179c17513a5))) (q (q (w 0x16454a44479d4e 0x57c29b405980be 0x1df46fc81ad02d2 0x2d403c80b900da) (w 0x27ea05ac45b0a02 0x336443f40b98a8e 0x22143c9887705ce 0x2dbc3fd8221094a)) (q (w 0x21c400c87b908b6 0x222443c85170092 0x103c437416990f6 0x1a4e39e89710a03) (w 0x1f7234ec56510f2 0x222434e81d30a3e 0x21c40b48509091e 0xfcc3b5469d8092))))))) (q (q (q (q (q (w 0x5346fc864110fa 0x77407984f5016a 0x5a42ac869d0a6e 0x2d60cf865b08b6) (w 0x21c4349c6931111 0x76c2b281690092 0x1244388509091e 0x1e643ff469d82d2)) (q (w 0x142434e8793016a 0x1ee4437804910e2 0x222205ac87902d2 0x1a4c2b245018a02) (w 0x123c05a81d910f2 0x12443881690a12 0x5a67b58888816b 0x1a4e05a8cfd1625))) (q (q (w 0x16ac43b8cfd10f9 0x2c54447469d8b62 0x10fc22280b5098a 0x5a438c44458c3a) (w 0x21dc43c88d70822 0x13541ed848f0d26 0x111434e80b509da 0x25c44b24169816a)) (q (w 0x5a60b4819e8823 0xa8a222c4a31469 0x7042b142a38d06 0xaac04d46938a8e) (w 0x160405a857e8557 0xc2434689088d3b 0x1df607b8b7c8e3f 0x351a3ccc0f71701)))) (q (q (q (w 0x1aa3f8c54714d2 0x147c55b47fb8d1a 0xe00580029033 0x360a005cbe70e49) (w 0x2fec614481f83ae 0x21060fc857c9077 0x135a428c39d0d65 0xe740b2487d9aee)) (q (w 0x21ac1a487d282cb 0xd3c14f82c0918f 0xb0625a8c80853f 0x77c17883a91255) (w 0x1f1406d87e88753 0x24c246bc87911a7 0x27cc6b048db9d4a 0x34246fc183080e))) (q (q (w 0x2940ce872d02ae 0x2b8c2468123013a 0x15542d1860307ee 0x1c0c38287510d9e) (w 0x22e41cd8ae10216 0x6d40f68203102a 0x145c0d985750ad6 0x16bc450823f0a46)) (q (w 0x32143e9892110d6 0x48e2bb85711382 0x44c199839d1269 0x95c36c895311fe) (w 0x18c2d7823f05c2 0x24c20cec7d30f56 0x42c61389351952 0x67445c89830676))))) (q (q (q (q (w 0x21ac64287d30246 0x15c42ac89c11142 0x48e2f885771242 0xf5a0cec0ed0649) (w 0x1d1a246c59715ee 0x1234116856b906e 0x96e12d8846891b 0x31522b8caf917e9)) (q (w 0x2ebc5df45758a9a 0x3a407b84428b47 0x145c2918c948be3 0x98e17082628d9f) (w 0x1d1e1f284b3086d 0x2a520c2c0db0309 0x3d5a423cb9d1ca6 0xec19948eb931a))) (q (q (w 0x1ad45f38a9501c6 0x38e2cc825a8077 0x96a2ccc5251e15 0x148c78e46b59c3a) (w 0x24ae33e8b8a9213 0x283a49cc4eb1371 0x13b44144945868a 0x60e27881829053)) (q (w 0x3b524b1c6831721 0x14745e0496d8422 0x260e3418d5e92ef 0x2aa22ebc5d70bd9) (w 0x16c47b745ed8b6a 0xa7e14f82ac9313 0x3bda156c5d90c25 0x1a0c4ce46138c96)))) (w 0x26e63468ef29327 0x2cba22cc46308b1 0x13c413249cd81f2 0x4cb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,810733705035423879),(4,119860593524869),(5,2150158270771006118240176891420676),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1261025489527685125),(12,123707138973748),(14,34155733401252737667211269),(15,17614238568165740544017971682778382365),(17,515044718053547161499015979150),(19,1351806),(21,626467786025431657844351213717),(22,108313439338637),(25,31133049917325893372657684),(28,232759023920552554471440326663),(29,540419911934525061317946868104186550173700),(30,8412530502476195242009),(31,732891939128613175295111102489),(33,7969822190145161560199),(36,12953485364),(37,7969822193993922060423),(38,34155733495824480477560849),(40,59847953106111429574983815),(43,31133308234798268361678855),(44,14647043593583743614985),(53,9445818456959042035872),(72,4219238902654275056262650025615400),(75,7121258456904046469277),(79,9961593115210722435078),(81,36391186522030295863961056291794813060),(86,8301967165713808564359),(88,421967749017621098016838501415330152333316),(90,121510062096436),(92,38386973855489925824380959),(93,7637744768020833730696),(95,303566435420301727351683638885278209376392),(99,435579043268545366038795617218795504050182),(100,28412155085388391460806675),(101,6641530511650326749316),(102,67),(103,14497226957),(104,99516138307731),(107,9334921782345235136576),(112,1033125766064871882756),(113,139103590449315),(119,8191345248066774179987),(120,2576123542324171682469133957726216),(125,31435871731111196889497625),(141,89464680079549715785760804),(142,53198639737299335484866695),(145,76170628665960836677730405),(146,633893309312739995191319216287),(165,14497194132),(172,26125523834744543262775689672621798926481331822614),(173,314470926191642825358326612016),(176,7121168344774290382871),(178,38387564205356125113475110),(179,29319661214948090383171606),(180,8080615255570534686772),(181,1135039063399170237),(182,1008912431551160473),(183,15200626076827186176032),(185,140750978744489),(187,11806335077677747380245),(188,102266259734690),(192,9445872500154973249752),(193,125908041670854),(194,10330415388002196004872),(195,9298154414233064145051),(197,2535558721303479567159450793091080),(199,76472859994754359093379231),(200,9297875169613139968124),(201,567501386703773721),(203,67405731857672160349945996),(204,2029313002487754702856),(206,103366241058963),(207,12080611380),(209,8560118009301034123397),(210,279803768724151286813908172808),(216,284510456374389121731173684360022534103182),(217,1135026966690889852),(260,77380587377125211902304409),(261,139103321661588),(262,9445746396616225054880),(270,711616023815725079),(271,10773348923201055662093),(272,8302016732799110881332),(279,810742502202318980),(280,1026915284316102788),(281,65289115463601484794634373),(282,1026919682631049348),(286,1396163716931985415),(291,1459221260285812740),(292,1159778962777560040827400522064850776775458841),(294,11678310534),(296,2109551357672841624852033526038545),(301,1966243),(302,711654512695975969),(305,11806479192864413949969),(306,1135039062862471369),(316,1000352270494138392211066626080),(317,1153047413789106329),(319,1135012671562997812),(320,12819210398),(321,8892344063958369771656),(323,279805582297411222430007156758),(324,279808000370424893023302664236),(325,9445746397715938082976),(326,2535563670948496279326200072478766),(327,869299742987010207),(328,1085493419378933944),(332,14130777965446639697951),(333,119860593524862),(334,69274131832857),(335,77380144830929270763659426),(337,9335137994714264248482),(339,76472970819351583223390388),(341,918838238302544004),(342,33854018585804027250196524),(347,170427993677839),(348,128101560942645),(349,725163659088871452),(350,128452426897000134244352014),(351,9445818463007429484711),(352,61964864567030737729060999),(356,1139543212245287080),(362,314470018906806646047871598609),(366,72846340790325854235574436),(376,869296994543485073),(377,86321931657268),(378,8892168410377017901201),(382,89464680084040121072164881),(383,1085473625552068770),(389,8782540869556344792471200375939080),(390,1387199398966370324),(393,4685968447312595968073),(395,141295700803637),(404,1022571721747150195295640870967),(405,19647332212727234408218646),(410,3651210100816438670854732003074100),(417,8892235973167320187033),(425,633893310382795274900080910482),(440,77378373727300121617735825),(444,9445872497402972487837),(448,869298643609600157),(451,851279847053607069),(456,1950128462002315286),(468,477898356109135971996419629198),(469,77378373727307818400473245),(470,4169428084752130842678),(472,123707407409276),(473,2576128492272046993798201285656620),(475,96718751334932020552007711),(476,4685981958111276490793),(480,1080973868241920017),(488,4685936917165254303785),(489,111225344864159681416273961),(491,887298196832829572),(492,896305396087570564),(494,257506036793989633953746829320),(496,1589840494832894014),(497,118760745934981),(499,4685909891718998056985),(500,8560262140434175893637),(506,1026932878649892996),(516,13423403142),(517,13826056326),(519,14093884482798926438455),(520,1860056472676524094),(522,7379269648765816537155),(525,99135754491495030840434713),(526,15302295604),(530,84122639777820),(533,1031448024223162516),(540,15053020595190753755202),(542,923326993851793540),(544,1860034478551121945),(545,932334193106534532),(546,106389641527148872808505361),(547,29319845686869884097708052),(548,986377388634980484),(549,123707407409253),(550,1139543211976687769),(551,120411020042388),(553,172884213875445638383925584918761343156265),(555,15053034108739421585474),(556,8892375591354717569198),(559,4868332964281059952614886513688712),(560,140753059192985),(562,1085491220154228896),(564,421971238626495623837783361260723659489286),(566,108211847831768195266109472),(567,815231805896556657),(568,1139536063473451095),(569,3579060207452061884447),(570,59848063818106017361830023),(572,72845344589573134576918664),(582,72544109497551783057309830),(585,3210026233039891406868),(589,123708212748441),(605,77380587593332631518183569),(607,68010268698602296885641361),(611,129757740572709),(613,5192893603971223177274185726812317),(623,2292152471877090238220027570757657),(624,123625283051928447866822660),(626,12987070831176628936736),(639,2576128490155799620174094440783916),(640,14094123173579177074740),(641,11806353092076257116189),(642,1010196854899879905402200621122),(650,307041169708493860410606764060),(652,120960776052883),(656,1139532766213562525),(660,38387453520386983515840553),(666,1153060608197370013),(676,1400689310684733534),(681,15034212510),(682,13208364209366676987945),(683,5192853998051469881766825455788193),(693,131951194325124),(695,1720444884026400823),(696,279794096136858633875023380488),(698,314470018648552229016004984863),(700,38387453493361538668937248),(707,1135030266232430748),(708,29319919527907518755242016),(709,16980385976),(710,7969682559311501041716),(711,77380144655275689210273949),(716,139103053660256),(719,14130701413602044862537),(721,1080969473349263401),(723,69218973071709752685699241),(740,1134987379439861813),(746,12886237208),(747,37480722248663321169739820),(749,38386863053418398023548960),(750,34154847921514998585786385),(752,38387564200849228427763744),(753,41874089626512513956416921353924829215),(754,309519165997544756919495245870),(755,38387564200851425974476841),(756,38387564200831634429632560),(757,4685896380920317272089),(758,99135717629532080812924953),(760,932334193576419462),(761,1085493417432424617),(764,139103590523044),(766,1080994217999302828),(767,1135039063399170220),(768,1135037413527748780),(771,279803768797938281253037219872),(772,77380144799410672119259281),(773,9445872500151751557277),(774,8194407950801318875095517702299680),(777,1139536064815890617),(778,564565947324812474808181899412),(779,906265805156997957200971833399),(781,16040706222),(783,106389641590200916993515552),(786,2109551357672841570808838131785745),(797,92363339325480),(806,810717756277645364),(807,29319845718411576177057817),(808,12987070831176427577376),(810,141304224194717),(821,38387453493357689371549721),(822,9445872508951536042172),(823,1265559328744988697),(824,1720444883556900943),(826,572008833883758614),(828,2292184663154700393794776561139737),(840,1751936540138848260),(841,12987079838375883300889),(842,99135754568056224505602065),(843,93695551328666361425813529),(844,14499618272979467206722),(845,1823994134176776196),(846,77379554490087313092378676),(847,1842008532686258180),(848,9482761486899036364936),(849,188574767759422),(850,84628386433217747979804692),(851,38387564200849227957657625),(852,11843318661460032880688),(853,1445725303736819750),(854,111225344864159682557190192),(855,3318031),(856,3547409),(857,11806353092076256960529),(858,1044941228771451043),(859,12987079838376621506589),(860,307042076661112988414421516332),(861,1445725305683058743),(864,3449113),(866,3514649),(867,3547417),(868,3318043),(869,3416349),(870,3547421),(871,1013431426019033128),(872,3547423),(874,3252517),(875,38387195238940657437827097),(877,123709554925716),(878,3449129),(879,3481897),(881,3547433),(882,123615875086324775648419849),(883,1783483730447679532),(884,1819512527466643500),(885,1842030525603495980),(886,14942340130748496445506),(887,277330607695589446404865884176),(890,18135842811238431282331656),(893,3547445),(894,38387564200847577012576278),(896,3137847),(899,3547447),(905,3547457),(906,38387195094810625283792928),(907,1463706163987136516),(909,314470925933248783541657018376),(910,3481929),(911,8892402629996791210129),(913,756685010740740136),(914,14610298737421724516418),(915,1026900988382969956),(916,900800198816596040),(917,864771401797632064),(918,1134987379439861884),(919,227055460081734),(920,3449175),(922,3514711),(924,2515281262251981717995589676318748),(925,80273342496894),(930,3514721),(931,8892375597402568597640),(933,11474018942780788867080),(934,8707908163810620702888),(935,3449191),(936,3481959),(937,3763572688033721802777),(939,1080989268317118505),(940,4685909879623765975069),(942,80273342496854),(943,8560262138234951237713),(945,139104395796664),(947,3481969),(948,80273342496822),(949,9298167939326604247193),(951,80273342496870),(952,106113812078644),(953,684627416702812184),(954,1008886589873487968),(955,309519165960660268824102510624),(956,594257162724064806676216750104),(957,4685981960310971154480),(958,118757524578437),(966,11806488200064943783967),(967,657604719426961424),(972,990910675546087557),(973,9445872508950864920776),(979,4685981958111276752969),(985,1026913079789002789),(991,7416419872882147139732),(992,1134992872366907445),(999,38387564200831634563891248),(1004,792349633234360415119676465200),(1009,2150098843603716468584700197396484),(1010,1085493419378811016),(1016,4685909894467978510367),(1020,9445818456959310438560),(1021,8892344072205176938656),(1026,119309629563028),(1032,103367843486942513972305945),(1036,122060488827037),(1038,1153054011328667813),(1039,10330613570575056158737),(1040,10921089541962360733732),(1042,77380144799411771631214737),(1044,15101100189),(1045,9298240004618901397700),(1046,1616862092798517342),(1048,125907571515539),(1050,8301958157414907936913),(1051,80273342496881),(1052,1031423831812808851),(1053,65803925514002631188444720421774032925),(1054,12148048025),(1056,68010268698602297355378833),(1057,1031448023216332969),(1058,139103322054804),(1059,8052809885368284702762095335383058),(1060,13208440776058034642985),(1062,4685909891719199383574),(1064,96718751479049957876768785),(1068,1860034479222349855),(1075,12618144960200965808201),(1082,16980385940),(1086,120956211871768),(1089,8276094665860639745236720700375072),(1094,8892362075606892216452),(1095,14765596868),(1102,15089828501747556081668),(1106,72846340934460285912645768),(1107,69824827285535),(1114,11806479219254303899693),(1118,479136350120297425260026517543042636890116),(1119,1031425481885687956),(1121,9445872508401713119436),(1123,1135008819244761112),(1124,21103644591356310488466182758950354988),(1125,572004986129932319),(1127,756688860038086696),(1128,12987070831177568067609),(1129,702645110525304853),(1130,13208440776058035019846),(1131,810733705034907669),(1132,139103322177732),(1133,76167344708617620161298504),(1135,69218973103239898215129250),(1141,455610297135174785214271651856),(1149,14905541226988472623148),(1156,1153045214564819145),(1161,1860056472676524126),(1166,12987016787982040014877),(1171,6004316231099598000573751083728900),(1173,16980385980),(1175,76169742915970285777748092),(1179,438269161471225461044219682833),(1180,15101173961),(1181,4058752127208505663561),(1182,2892057),(1183,1265564827914043424),(1184,101167217844357),(1185,28412966809682178847457288),(1186,1085473624411111560),(1187,28412966809682178847457300),(1188,10920940888539839766533),(1189,3383639),(1190,240188780329932554224498057238),(1191,255044061059611549399232200712),(1192,31133308234815862091358230),(1193,3383607),(1194,38385424085766964454301704),(1195,154485544902678),(1196,2287643980713353723924),(1197,1720444883153903647),(1198,3416445),(1199,864776896871931929),(1200,1396185707164590121),(1201,1139543212245393596),(1202,1720444884228038718),(1203,810733703222796349),(1204,12618036865012607426579),(1205,154487692648470),(1206,77380587377133459179102368),(1207,1396163717401862175),(1208,3383679),(1209,689133764974657566),(1210,7969880750134792495237),(1211,9445872504553489522904),(1212,118760745894021),(1213,118760746164357),(1214,101709120864280),(1215,141304223498304),(1216,141295566454848),(1217,139104395731101),(1218,68010047175512486482985096),(1219,65289115531152180200521864),(1220,13208440776058034905161),(1221,13208337187765825708079),(1222,14563213336),(1223,65289115463598185789964424),(1224,120960776052889),(1225,1139543212245614785),(1226,257509664014224383754369138696),(1227,9445705844422328844360),(1228,141295700901952),(1229,9445777919610364362792),(1230,1153060609002873052),(1231,869283249036984350),(1232,977373488384573480),(1233,29319919505397767626555414),(1234,4685968444013859799072),(1235,38387564200849228897583136),(1236,11879637126),(1237,1153040265353035945),(1238,8560320693276646097032),(1239,1139543212447015108),(1240,1062975419631304873),(1241,3579091739247999762464),(1242,29319845686888028388589600),(1243,1445708813008764960),(1244,596755108134178589692453453983),(1245,101715093651496),(1246,11363487112520941248532),(1247,1720444882952658999),(1248,1153040265353011369),(1249,9445872500154973225168),(1250,1139514613868970012),(1251,4685909891719199383577),(1252,2629943),(1253,176475777458214),(1254,1026930678351208580),(1255,140753663238328),(1256,833251703238492188),(1257,84122639171612),(1258,70124818818631641123307656),(1259,972890232944042132),(1260,77380144655277889508679840),(1261,7969894260935218241683),(1262,294034540509158277072276471140157080543268),(1263,756688860037414952),(1264,66498041337256560517398676),(1265,623994323909329229576287076548),(1268,1153049063056547993),(1269,1080948033208582196),(1270,1855536379099480096),(1271,262470492037476332793191841836),(1272,103366442524819),(1273,896315842521899142),(1275,1153060607593291957),(1276,140754468380829),(1278,139102717714580),(1279,6198831172421740118044),(1280,8560262140434176327816),(1281,3416373),(1282,119307279974472),(1283,125907571646628),(1284,139100570427549),(1285,9335083947120890716324),(1288,1139534415749677217),(1289,725163654659670032),(1290,4058752127205888016406),(1291,1441249191900201020),(1292,3383655),(1293,11363433064927097757716),(1294,77380144857964063808397509),(1295,1139536614907379913),(1296,1445725306958438462),(1297,227055460081686),(1298,194070111248406),(1299,7969862734086948462728),(1300,72845197092194933510815880),(1301,77380587377133459179020441),(1302,108202919607636518030991401),(1303,125357748363336),(1304,227052842434582),(1305,582582189664245382157008212443590100779037),(1307,125354527137816),(1308,101708449873944),(1309,138548666081304),(1310,4685765758937796493344),(1311,1396185707835744294),(1312,4685765761687045324832),(1313,1396163717401862163),(1315,77379554481080115515662496),(1316,127558718398628),(1317,125354526547992),(1318,12987016787982039588881),(1319,633901471333153050184327233708),(1320,3449161),(1321,257520848090887012944982867976),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1324,9298240004618901356740),(1325,900803498021822473),(1326,869298644079460514),(1327,1139514621721690274),(1328,10957874947021486030896),(1329,1540300898059345987),(1330,11806488200064608370720),(1331,101167217672253),(1332,194072325898302),(1333,1724931989905834064),(1334,129757943210053),(1335,170980367065110),(1336,101167217877140),(1337,572008834085085222),(1338,572010482681298975),(1339,1589806406750928928),(1340,29319919527907518889558048),(1341,12987016787981905764384),(1342,1544788004811014176),(1343,633901471333153050184327495884),(1344,3800421130838347161622),(1345,3468379737511575207961),(1346,119308286492712),(1347,1049457473856250004),(1348,29319919473864323226796049),(1349,257515709381291302889053274120),(1350,567493688914419737),(1351,633898145016036472503902929055),(1352,77378373745326614956466321),(1353,34156213156237184156049425),(1354,1787965337157812228),(1355,29319919527889374464344072),(1356,1139516821281816738),(1357,7969898764534845603987),(1358,9445818460804647608401),(1360,15975348768584749072392),(1362,279803768023161519357078741012),(1365,60450940024156627608608793),(1366,633883637795502616463772221585),(1367,648587622084124745),(1368,3023201),(1369,279807093712985204193264795680),(1370,141295700902000),(1372,2695449),(1373,1481701871268823048),(1375,900799097895395409),(1376,6973441252752705765408),(1377,19647332181198187853430801),(1378,756683907134595081),(1379,29319845686869884097691656),(1380,18740379517029239962648584),(1381,257506036793998641153001570312),(1382,828761848916754589),(1383,1044961022195302549),(1384,648565628093014025),(1385,11806479192865823260701),(1386,5829743137776980123686),(1387,10330424401798990340103),(1389,19647332235236435579535368),(1390,19647258394216945212899348),(1391,19647332181193240051105812),(1393,7969930299079226695813),(1394,86867257270295),(1395,8215069157966257656968425051930630),(1396,10330505473189352775685),(1397,314466089639660982975106039816),(1398,15301263413),(1399,72543518999067345888092272),(1400,125357210992693),(1401,125355600879656),(1402,15200680120022714261529),(1405,19647258394216945212899336),(1406,180758892994059742028757147670),(1407,10330505466592283009046),(1408,8215069155850157857294708054753286),(1411,257515709381291294091886379016),(1412,1031445275443626117),(1413,138553766936629),(1414,4686035998006323879967),(1415,92365487071272),(1416,716158662482231443),(1417,125356406186036),(1419,139103322177684),(1421,9335137999664684073136),(1422,140753058996377),(1424,534845713462633787400818851856),(1425,68009493773195773224362132),(1428,16912465973),(1432,13614165527149926465544),(1433,11806479192864883712025),(1434,1720444882482896927),(1435,1337586683192967176),(1436,279796513545776008663348224020),(1437,89464347903039054343880729),(1438,1153047413789368504),(1439,103367843513964111937658905),(1440,77378373727310567179542673),(1442,77380587539280638755930293),(1443,10330847735215691055112),(1444,1720444884228038750),(1445,1540282755446136851),(1446,239480747976776573400703100599740962307555846994993174),(1447,119688342114800850189107244),(1448,9445872497404113436834),(1449,8412562077158187901096),(1450,38386604753960420403027993),(1451,16118654181955354913900530910475026457),(1452,314470321470415540720478142508),(1453,9445602261634188107936),(1454,1013429776953188487),(1455,38386973832963681350451225),(1456,7969822201690503454853),(1458,101167217803417),(1459,38387453524891684802379814),(1460,314470925970277389024216006687),(1461,9445746394416463552672),(1464,111225344855152482161532969),(1465,77380144799411771631329440),(1467,9445746396616224022561),(1468,138549069316191),(1469,7969822190145161576581),(1471,972878685320454277),(1473,103366442524825),(1474,14905446628856175190060),(1475,5192853998051396058759534239539254),(1477,140754468741308),(1478,139103321989308),(1479,846777897163235461),(1480,1153060609002873020),(1481,1080973869248733255),(1482,118760410620057),(1483,633901773527669425849100861600),(1484,1080943083862237225),(1485,1080950779504418839),(1486,10330361346456203501573),(1487,9298023808193663434908),(1488,1031425481885515909),(1489,1445725306757038142),(1490,2576145825245690521095919175467039),(1491,10604437637),(1492,84628017435285879810891796),(1493,139102717714585),(1494,111225861386506744800010288),(1495,1080943079768596521),(1496,38386604799000266108305439),(1497,139101174407316),(1498,633894216007104708911106392080),(1500,1080943082251624489),(1501,14905446628856040955950),(1502,70125667463443971799810184),(1505,132506252288184),(1506,1134992872366907446),(1507,1134992874849968189),(1508,9298059818841827450941),(1509,15369576596),(1510,4685864843627156733983),(1511,77380144655275690485457056),(1512,1139516820946329748),(1513,1720444882482872351),(1514,99517145047193),(1516,9445872508401713119448),(1517,12987503176741796053024),(1518,1153060597123170332),(1519,106389641527147772022104089),(1521,99136086640987943144554504),(1522,77380587588826831726772405),(1523,14647012062339038109700),(1524,18777455051249496808386898365258080264),(1525,633895424932924320242417828000),(1526,1720444883154198590),(1527,123314603042287727034376258),(1528,10330415394599735599109),(1529,14942159953224739758086),(1530,11806425149670160670752),(1531,8301940156211544719513),(1532,815235655193903190),(1533,119688342092277903713206338),(1534,4685909895569302077472),(1535,1396149973036507155),(1536,13208440776058102145062),(1537,13208337187766832390185),(1538,14093884489946423025695),(1539,120960775856281),(1540,65289669037080275546341511),(1541,120960776052893),(1542,139102717911197),(1543,139102718107849),(1544,120960776052869),(1545,1396172513025007638),(1546,9445818456959444811977),(1547,1540282755445891091),(1549,1396185707164459033),(1550,711652309847171095),(1551,176480139853886),(1552,14765719573),(1553,210015244132399),(1554,1139542110049312935),(1555,132504641609912),(1556,65803925514002631188525785215066701853),(1557,168797668150216573936684183442075429158916),(1558,210015244607582),(1559,15238595941778422620192),(1560,9297974246605583335548),(1561,108312969494662),(1562,8818588621107931717828),(1563,1067478469435760772),(1564,9298172442926567202940),(1565,1396163716931960851),(1566,127558718234757),(1567,2292169806059659504054935750869000),(1568,72845418376549429549342860),(1569,13023730101353877544982),(1570,1000352270494106844473351020576),(1571,119860593524822),(1572,257520848090832965900827885576),(1573,257511175503540295367743766536),(1574,1724914395572043808),(1575,4685896368825488080928),(1577,689131017068421206),(1578,38387453479834795660148768),(1579,227053312335894),(1580,12987070831177568362525),(1581,257515709381282286892631638024),(1582,99135754586070623149301765),(1583,140754468438109),(1585,210022760964190),(1586,1400689309610598431),(1587,4685909874125201203225),(1588,1026939475719258244),(1589,1026939475719528595),(1590,1013429776953188478),(1591,1396185707835744278),(1592,3837386676580274069542),(1593,119860593524838),(1594,122408425186410819356295234),(1596,761192459464155222),(1597,77378373745326615895974033),(1599,29319919473846178935898120),(1601,633885753526367406501044404240),(1602,140749636436121),(1603,1080983771162443888),(1604,176475777458198),(1605,15301845094),(1606,13614134027244725207072),(1607,1026900988382969981),(1608,1134987379439861861),(1609,1860056469454905366),(1610,981897982156013608),(1611,72846340893919642727358599),(1612,8560262142083443769477),(1613,495214402909391050617557360665),(1614,255035295425001063863829135382),(1615,118760410620051),(1616,8855162322339282550812),(1617,7969822190145161560087),(1618,15301853309),(1621,12987449133546267705376),(1624,1724948479962505238),(1625,5192871331931180512407868379775136),(1626,55617081744409742328144007),(1627,15301845078),(1628,1396172513696210991),(1629,421967749342159459622661945971799740268548),(1632,12986944728737324965905),(1633,12986944728737324933137),(1635,7969898764533436194949),(1636,77379554463060768935116959),(1637,7969822190145161576595),(1638,14966907014),(1640,65289410679069454651039877),(1641,6198822165229935296552),(1643,1139534415279980692),(1644,314470925933311835585707712529),(1645,11806353092076257017881),(1646,3579091739247999451158),(1647,65288783476248604302254213),(1648,65288783381672462371586183),(1649,7969822189595405721735),(1650,14093884491596093440062),(1651,115457101755155197662339103),(1652,279807698175895011505704534033),(1654,8412544059460069523588),(1655,1157563651021733984),(1656,138553498312800),(1657,3914965622816431377181330203943047),(1658,33249297426092078395867158),(1659,14130714927699797540944),(1660,8301904129062719357064),(1661,125908847100105),(1662,125909182677193),(1663,227054990180374),(1664,31435871731116695655464968),(1665,77380144848956865694474416),(1666,1544804498760589406),(1668,4612122917624860639254),(1670,38386604821521011883319304),(1671,1540278906014588953),(1672,11806208975238779346969),(1673,11806488200064943775769),(1674,13826056343),(1676,14765719685),(1677,139104396026076),(1678,38386973688830349721944086),(1679,11437553330685045162015),(1680,8560118008751278293128),(1681,1139543212245655772),(1682,84628017354219986402648089),(1685,981897982155882520),(1686,2398355985748178763798),(1687,115457101755155197461012511),(1689,6198808639032118452264),(1690,5756032705080064180249),(1691,3800421132488084480022),(1692,139102986444981),(1693,101167217795220),(1694,123709823557785),(1695,6641516992599805034512),(1696,990910678767476869),(1697,1860034479021023257),(1698,1720444884026613847),(1701,77380144848953015792959657),(1702,10330568523584068886553),(1704,11437553330685716389913),(1705,633893310161393813069164175510),(1706,11806208975237504303121),(1707,6789194545579406041221),(1708,7416419872881677353108),(1709,106115490029716),(1710,1085469776657326242),(1711,140754468479133),(1712,125908578541716),(1714,38386973832958183657938969),(1715,13154590867),(1716,132504641609909),(1717,1139543212447015076),(1719,3468379737512246435871),(1720,127558449897625),(1721,139102986444988),(1722,16980123805),(1723,14563328024),(1724,77379554490089514531545245),(1725,12618144956902162227225),(1726,626464157218677831915835392145),(1727,10603995231),(1728,8264857501485405077600),(1730,106115490029721),(1731,10330469432297236119560),(1733,1585320401457225760),(1734,131955958874136),(1736,8276094660117651752209828521984032),(1737,4888516330822665503396764843049092),(1738,1400655222401368112),(1739,4564091872696187459703615619661840),(1740,9298059812248247607377),(1741,4685864843627962032153),(1742,1544804497015447583),(1743,31133566520765789206003734),(1744,1337629569448730662),(1745,255041944922882352690147565590),(1746,38387564200851427920691238),(1747,31133418915280303409061913),(1748,14093884489946423287870),(1751,13154820249),(1752,1000352269719158940293994381341),(1753,188031454339094),(1754,1720444884026662999),(1755,139101174407321),(1756,1337638912679927846),(1757,1400679964231917606),(1758,170982581846078),(1759,65289410719601851297374341),(1760,140754468831457),(1761,864795044384989340),(1762,119687567288493311217205314),(1764,77380144857960215047700649),(1766,7969822190145161552008),(1767,1396172513494884393),(1768,1616848896913907734),(1769,123708548587689),(1770,125906229469332),(1771,15089914069593136472110),(1772,1860043277261791305),(1773,1445712111543705673),(1774,279807698175895012607363776544),(1776,1139543212245196964),(1777,716156463525953590),(1778,1085495068646375608),(1779,1085491219751436457),(1781,9297920205609078169724),(1782,2292184663456931848695686485114912),(1783,1139543212446908600),(1784,1139543211372904617),(1785,34155954870289456265691158),(1786,436899747228540953),(1788,6641544022998964535348),(1789,13208364209366677250121),(1790,1000352269977598010409147957277),(1791,77380587521269540660175005),(1792,132506252026009),(1793,140750978621593),(1795,5192923325412830493877463313285279),(1796,138549739823144),(1797,8560262138234817020038),(1798,108203546837467422882717769),(1800,4685968447862754230310),(1801,8560118005452407636102),(1802,13577744987886713684072),(1803,4685981958111478079561),(1805,131954817966121),(1807,9445759879369774923800),(1808,1153047413185323177),(1810,111225344864159682556985361),(1811,11806425167262682431505),(1812,62569327548896197049720968),(1813,4169401061503622692881),(1814,111225344864155832655675433),(1815,9445746397715199426713),(1816,128099816112182),(1817,1153047412178616473),(1818,128452537793668148296753200),(1819,851279296895164548),(1820,1139543209761308724),(1821,1044961021121699973),(1822,981897982156275784),(1823,8264843959344669401113),(1825,77380144848956864553672879),(1826,314467903397401870129397424169),(1827,77380144799410672119701663),(1828,77379554481080115649912991),(1830,11474446833129337110590),(1831,38387564200847577482453033),(1832,69826572574774),(1833,10330568516987066195975),(1834,15301525557),(1837,1153054009248383129),(1838,1153049061446033561),(1840,554651542471795288803748773929),(1841,131948442361897),(1842,68010121075103512023670824),(1843,10330505479785952739345),(1845,115457101755155196991250463),(1846,38387564200843729393082399),(1849,10330469431197724491796),(1851,702645111263600673),(1852,1724912745834659862),(1853,534845713462660811748839292982),(1855,693297202197227846362175053846),(1856,1042470337879146586326182313991),(1857,97019507005258390101475335),(1858,15089945617330784911409),(1859,9334881263145949872276),(1860,77380587521267891392741535),(1861,9445872497403442348194),(1862,125359358738485),(1864,3468379716618840883220),(1865,15301853237),(1866,3468379716618840866835),(1867,125355600289832),(1868,131956697071669),(1869,140754468700221),(1870,4649043425170081259545),(1871,1139532215585407016),(1872,16913301557),(1873,139102717714579),(1877,1026900988382969909),(1878,1139543212447015129),(1879,4685909894469454659606),(1880,110514139480117),(1881,8227639687635905200148),(1882,15237582615368918556697),(1883,851282595832701090),(1884,14905446628856040898589),(1885,1860056471602651158),(1887,38386973832945537395114004),(1889,125908712800453),(1890,125354794983452),(1891,3468379739159299039239),(1892,139104396026081),(1894,10330505479785952755729),(1895,756683909819277361),(1900,139102919524548),(1901,12986944728737795022865),(1902,15237474523478155927583),(1904,1062977070777999577),(1905,702591232240721941),(1906,29319919505384022590332953),(1907,1589827299619561545),(1908,1265568126448885833),(1909,8892199942172083364002),(1910,15301656629),(1911,70125113957525223174881425),(1912,84628386433217748785111057),(1914,139104395534489),(1917,3800421132487614603286),(1918,1139543212781502550),(1919,8707908163813372534948),(1920,9445872495205224456360),(1922,84628017435291377369079833),(1923,1445712109395959849),(1924,38387564200847577683779625),(1926,10330505459994743455761),(1927,71939277558301698305409158),(1928,2109586024527819312467904303407112),(1929,9335097462318154719385),(1930,9335083949321390588110),(1931,31435871731111196889522201),(1933,9445746397716005118153),(1935,26296534932601182338883592),(1936,140750978818217),(1939,9445872508401713160401),(1941,131954818482281),(1943,3800421132487614603289),(1944,9335137974922786513058),(1945,702645111599407137),(1947,12986944719391476154397),(1948,11806488200064071442464),(1949,139101711081625),(1951,515044718533180521813973803150),(1952,7379409283991684259865),(1953,168797668150216573936684183444274720972806),(1954,900767759061950487),(1955,125908846977177),(1956,125907571515540),(1957,1000352269977598010409483690016),(1958,12987016787980898795549),(1959,11806208965891655467037),(1960,981899631221940350),(1961,15237582624166085664855),(1962,35893212823726174147578571369611313284),(1963,534845713462633787397194891280),(1964,8855410047812887969936),(1965,8276094662233603991441753449431069),(1966,14093884491596093415511),(1967,435580207154399965940830382033066233430045),(1968,1062977070777974990),(1970,15089733919008555704326),(1971,3837386685925652897799),(1972,4685765761687045275670),(1974,71939351345277993009528974),(1976,2150098845719558013830939430526982),(1977,8560262142083443753095),(1978,1085487370991116421),(1979,68010268698602296885616785),(1980,1153060607593242805),(1981,70124671222156655263531144),(1982,72542928739268188256788544),(1983,8296300305348318085153005750108166),(1984,9334921801041160978591),(1985,38387564200831634563891241),(1987,50779053851897528201060392),(1988,7464481374806913532116191987441712),(1990,279805582297442755326731616278),(1994,15643410993787695538231),(1995,1335350),(1996,1085478024068399257),(1997,132504641609881),(1998,15369576611),(1999,403612583543771843819116961817),(2002,1335320),(2004,1720444884026351671)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743003 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa0b3c3f902cd 0x16c4680403f8b6a 0x279e1708ac293cb 0x23aa39cc4510e71) (w 0x12040d848eb8252 0x27d650e8a7e8363 0x2e7a4fdc0090ad5 0x44c44b4a0d84fa)) (q (w 0x28763218920941f 0x20a4213c4270b05 0x7ee34581fb0a4e 0xb02213c42709a9) (w 0x12e471e42c1812a 0x25044e64a35895a 0x9ee43b834104f6 0x23bc07c8dd5145d))) (q (q (w 0x239a522c8770cfa 0x1b6c5e488910bd2 0x19f447884fb01f2 0x1a2c454885b05c6) (w 0x21dc522868711da 0x291413d8c84948b 0x31342b7427b90ee 0x135a522c1cb073a)) (q (w 0x73c6aa4a9f81d6 0x2a8e3208896839f 0x22c41ab8d9b0f95 0x19a4491880f1756) (w 0x15fc639854f1abe 0x19f4276852d041a 0x6244954aa791ee 0x33c55388751553)))) (q (q (q (w 0x2aa42c14aa789da 0x13b4296867d154e 0x2a9e29684ed09ae 0x1e361d08c1f0f19) (w 0x2aa60ec8c4317bd 0x105a2bac3a10ae9 0x6ca123c419048e 0x153c1454ab78a2e)) (q (w 0x24c478489208517 0x14e40d98935096e 0x23a25bc57f041a 0x6b40a68353000a) (w 0x12b46a980ad0be2 0x159c22d81b30902 0x7a41458c39096e 0xd2445084fb1096))) (q (q (w 0xd1c45c8129118e 0x354447f40058762 0x1c1439a8db2835b 0x180413e861a86a7) (w 0x99c53f8d4b0912 0x24e425e82830306 0x44c1a944818b9a 0x22820d6c7d3035a)) (q (w 0xec43e983538226 0x37446fd44b791fe 0x23fc32c85c7122e 0x159e49089350c0a) (w 0x228455ec39d1a6d 0x24d447f85671302 0x1e042b745679242 0x1c1c6a84ac38ea2))))) (q (q (q (q (w 0x2b643c2856e95b3 0x23bc6e988b91142 0x248449a86050ace 0xec46f387d31262) (w 0x23fc435855909da 0xb9c53244b7896e 0x3084099456783aa 0x34b43e0852709da)) (q (w 0xcfc44383451172 0x228447f88c70226 0x6ca3e0c86b096e 0x15f425c84ad1032) (w 0x20540da84ed0a4e 0x1f040e587f5037e 0x254c38485670f56 0x6b46a887050d8a))) (q (q (w 0x22841ce88ff0692 0x12dc1a288b9118e 0x35e23e0c93510d6 0x2cfc3fa88150a4e) (w 0x98450348199b46 0x3054091891711b6 0x1cd440c88ef08ca 0x24840d68d510e0a)) (q (w 0x22e41a484ed126a 0x44c19f8887068a 0x12dc45088c711fe 0x1f04498855919de) (w 0x1a478f412390d6 0x178c49041ad8736 0xe74091824f102a 0x142c144b7926a)))) (q (q (q (w 0x10ac24d813d0c96 0x221c322891707e2 0x6cc1d885230682 0x12dc0f4854f0aa2) (w 0x285c060400589f6 0x14ac0cb81a706ae 0x1fd425c8095106a 0x7540e581b30f56)) (q (w 0x153c2a880d3036a 0x1af440a8ba9026e 0x1a46a181ad0e12 0xe7400287d30226) (w 0x2482002c123126a 0x24c209ec7d31e5e 0x148c30281b30956 0xa2c717857f0b4a))) (q (q (w 0x205438181e90ea2 0x16d41fe85e31b9e 0x93c3258921047e 0x4f41ce80050246) (w 0xec409e40058246 0x162768123000a 0x22e209ec5230365 0x65e1a388a1000a)) (q (w 0x24d461c88ef0762 0x7a427d828b11fe 0x153c2a8813c834f 0x7a40d385831c5e) (w 0x5246b0413d89f6 0x1914477891711b6 0x1c1c3c289211a5e 0x23fc5bc819712de)))))) (q (q (q (q (q (w 0xd1c45c84fb0ab2 0x4f440a8935074e 0xec41a088871142 0x52611f8164827b) (w 0x192c1d841978b66 0x65c490413d827a 0x99448b41a78246 0x24c449086050a52)) (q (w 0x24d41ce81231786 0x2a3400288fe835b 0x1609e87d30246 0x29fa0d3c1a71269) (w 0x6ce2c285550c06 0x245c46f8ab719f9 0xccc38187510366 0x24841ce823f1272))) (q (q (w 0x33bc2e584bd126a 0x212c08981a71262 0xd2c27687d30ab2 0xebc00288ef035a) (w 0x23fc091824f027a 0x18c0ea8aca800b 0x1f4c79788fe834f 0x48a0d6c123027a)) (q (w 0x212449841b39826 0x6b447781231786 0x6cc3818751126a 0x23bc30e82648367) (w 0x221c3228917035a 0x1445c81b30676 0xfac012888c84cb 0x245c47788db1ac2)))) (q (q (q (w 0x221c32282651262 0x93c2ac81b30676 0x13dc00288b90246 0x23fa002c1ad11de) (w 0x4f43e980050226 0x1c5c12340059242 0x4f62d98bac8247 0x141a002c0051141)) (q (w 0x33f20b1c1630a36 0x276c6f541ad8a2e 0x1b1c3a48c2e8367 0x150437e42478d7a) (w 0x20449742658226 0x141e1708c4a896f 0x146e4908e1711dd 0x81c26083070c71))) (q (q (w 0x18042c381910c36 0x52c4c886150f7e 0x28341118227139a 0x173445f8321107a) (w 0xcf427a800502da 0x155634781728a57 0x155447785e11269 0x24840e9852b1262)) (q (w 0x14486816d1172 0x2e0a295c33d0fea 0x32140a78555878a 0x32122d2c52b09ea) (w 0x1cb22aac52b0aaa 0x13cc54d8cd10086 0x15043d389208bc7 0x260434489991262))))) (q (q (q (q (w 0x15542f188ef190a 0x1cb22aac52b075e 0x34f2036c07900da 0x8fc63846fd8a2e) (w 0x1f06002890c8e2f 0xcf43df81b302a9 0x253c49041b381f2 0x327c40a854307b6)) (q (w 0x23bc396819111fe 0x178c082805316c2 0x3e40a7804302aa 0xd040d9886b0f82) (w 0x356454d84b68367 0xd0425bc0f902a2 0xd5c4f8806c8bc7 0x1f0435983b50f56))) (q (q (w 0x1c2442c88fe80db 0x6cc0da839b00da 0xd040a8886b102a 0x169447f406d81f2) (w 0x169607c81b303e6 0xd042d2806d1171 0x276c6f5815080db 0x22822d2c0f9067a)) (q (w 0x1b62f185a500da 0x3e46448a670769 0x6d445c839b020a 0x6cc0368141102a) (w 0x155447f45a59142 0x50407c85a5144e 0x1b60d9806d027e 0x36c405986af013d)))) (q (q (q (w 0x1d2438986b10d66 0xb844d1856307fe 0x24d204fc06702ce 0x23bc6cc809f0a82) (w 0x1eac45c87f51252 0x66c0da87c112f2 0x22840c8810503ca 0x3e447f852b10d6)) (q (w 0x6cc03681e703ba 0x24847228934813f 0x27c3e084b711de 0x14ac43581e71172) (w 0x6cc03681dd01f2 0x13d447f88a10682 0x27e6bf855e80db 0x2a5a059c2e11595))) (q (q (w 0x1b9409c414180d2 0x2fbc27241918266 0x220c29f853b0872 0x12de0898f688367) (w 0x34b2272c23f1c21 0x3dfc0d9452b86ba 0x1c4412185558e8a 0x44c16b8cdb0656)) (q (w 0x1554388424383b2 0x5c01d45558226 0x1d2438386c71486 0x1b9c375836b0366) (w 0x76429588b5076a 0x21c443782430226 0x2204439819f0092 0x1c3474085548077))))))) (q (q (q (q (q (q (w 0x22040ec803b0e12 0x124438819f10e6 0x3a0a01dc86f0226 0x13b436d41b38226) (w 0x255c09980d312ce 0x44c0cf803b10f6 0x34b4024887110de 0x21bc089804910e2)) (q (w 0x8840b4887e8487 0x5a627685270afa 0x22240b485390bd5 0x7540e587930fba) (w 0xec43d8243036a 0x1ee4024887110de 0x1934444403b8032 0xee01d804910e2))) (q (q (w 0x3da20b4c4a1160d 0x1a740f181b512ce 0x17ac45385390ffe 0x13b443788890226) (w 0x1ee40248871033e 0xec44286870032 0xee18082f48033 0x1fc200cc01910f1)) (q (w 0x1c4c42842218742 0x2d426a42438f0a 0x271c44440b5886e 0x6443d887910de) (w 0x30ba17ac04910e2 0xc0638487110e8a 0x2d20c5c2170315 0x67c58985c507d6)))) (q (q (q (w 0xdac28989b4816b 0x90c207421783a6 0x21ec69f88890487 0x28e402488710032) (w 0xbd43dc89bb10f2 0x398205ac877016a 0x21e402488710032 0xbd451c87b91376)) (q (w 0x37e40a740b5816a 0x2ff41f987ff036a 0xe742c684d90fe2 0x274c444886f0a82) (w 0x6443d80b5083a 0x21e40248871033e 0x316205ac2f50f72 0x1e0c44487450a82))) (q (q (w 0x124438819f0a02 0x2d443c801910f6 0x67e1ce8502816b 0x295a05ac4f50169) (w 0x26ca17ac49107f2 0x2d419a43f98a76 0x21bc444887f10f2 0x6443d804910e2)) (q (w 0xd61f680348033 0x932024c4910ac5 0x149c42040b5808a 0x6ec05c8892866b) (w 0xf2c77583cc87db 0x2d4c17f441d8d12 0xbfe182837f0546 0x2764280c20102d9))))) (q (q (q (q (w 0xc146598a4e8aab 0x31ac63c45a586f6 0x3e40b68cf909de 0xb341a185a50b86) (w 0x297428083cd16b6 0x36dc19c88330aaa 0x1a340b642cd860a 0x297400c42cd859a)) (q (w 0x14061bf80188687 0x13922aac6430031 0x385421a45a5873a 0x235411b83f704ea) (w 0x3e543a887670b42 0x14a442e808b0ba2 0x14a62d58605073a 0x30c22f1c6450031))) (q (q (w 0x6dc4ac464d81da 0x1abe0da81ae8d3b 0x1ac62918a4709a9 0x2532359c6051429) (w 0x2bfa372c1c10a86 0x2b3c193479392d6 0x1efe26786688f73 0xfd23eec37f17a2)) (q (w 0x1fc626b84db09e2 0x2d823ffc1d91a59 0x22ba09fc145027e 0x3e6447841458c82) (w 0x201a40cc3471266 0x20d61a388131f32 0x62265c4cb0755 0x21be3228841990a)))) (q (q (q (w 0x19642df88e50b9a 0x13d447683470d12 0xd1c7198e9890e3 0x1d467048739f36) (w 0x19fc321893090ef 0x21c47cd887310f3 0x21ee08f856a90e7 0x20c4093487f90ee)) (q (w 0x19044f589150086 0x3e6c00c8cd110fe 0x2d145f24881868e 0x54a441c37f0cfe) (w 0x220c49880751102 0xd1c27a88730032 0x53a442c8711f36 0x22142b580e71102))) (q (q (w 0x64441893119a2 0x3e6c1a384f510e6 0x32c44ad487390e2 0x221632089149103) (w 0x20d44408b9b11f9 0x21cc10081e71216 0x20644388f9b113e 0x1f9c07f89e09033)) (q (w 0x2ff40ab85090a26 0x35fc47781c11a3a 0xe4c27687dd11c6 0xa3c403810b11e2) (w 0xcec3448bcf083a 0x34c19147dd8f86 0x6f412a812f0426 0x180438f879d14b6)))))) (q (q (q (q (q (w 0x1b1447186030ff6 0x1c146338b670dbe 0x3c0434b823f0e06 0x17342df854d10b6) (w 0x1f7432c88e10b52 0x239c47888070216 0xa3c1c987c31122 0xcec3448bcf083a)) (q (w 0xdfc17f83ce825f 0xcec613812e837b 0x4bc613882e825f 0xdf46ad412f8676) (w 0x23443f982ff81fe 0x107611f84410e7a 0x252c220859d1021 0x144c46889a50e7a))) (q (q (w 0x21a404b87f3039a 0x96c4538813083a 0x24cc48f88fd0a82 0xcec27888831262) (w 0x347c0db874a812f 0x3324218881300a6 0x2d7464385810906 0x15ac269851701a6)) (q (w 0x1ac42138ced0fe6 0x44c11f81fb12f6 0x23f44348a9b0cb2 0x242c6e9868b167a) (w 0x13c448f8933012e 0x4bc47687d1113e 0x4be40c80190676 0x24543218a1f0009)))) (q (q (q (w 0x4bc0dbc4f70c8a 0xac4f141fb91da 0xfdc1f58d611492 0x24542e289331022) (w 0xcc438286450e6a 0x44c4348311047e 0x1f4447e889f123e 0xac1a289aa8057)) (q (w 0x15aa015c90b09e2 0x25e220ec0fd01d6 0x21e4015442781fa 0x4bc40c88ed03f6) (w 0x25141638eb68057 0xd3c14f842d1452 0x1ad44d583cd079e 0x172c3448345060a))) (q (q (w 0x9c5248e9283f7 0x44c2a08a6e853f 0x2924017888c858f 0x13c42e583eb1ac2) (w 0x283c1638c12869f 0xc441a788971222 0x172c14f8645058f 0x3a5c097802b03f6)) (q (w 0xc4401581fb069e 0xc441a78e55025e 0x10b6097802b03f6 0x3bc238fc64311dd) (w 0x1d2e0898a310d7a 0x1f9a3eec643025d 0xf3c1c288e11aca 0x23c43448345060a))))) (q (q (q (q (w 0x18fc23f8e3c8ff7 0x17bc28e852f0c6e 0x11c42df89930546 0x2384417c82f0d12) (w 0x1f7447787fb106b 0xac097842d1122 0xc441a787c8885b 0x10b43e181fb025e)) (q (w 0x4bc322802b1032 0x1f761a28de6885b 0x14943fdc6430009 0x1a2427b84bd0b06) (w 0x19141a7890290e3 0x10b40fd88710622 0x1c7a0fdc12f0056 0x238c27687dd105e))) (q (q (w 0x4bc015842d03f6 0x3b82015c1fb11c2 0x190c477899d0bde 0x173432c864511ca) (w 0x306a097c689068a 0x4bc41a41fb98ca 0x23d2097c64311de 0xa7c3228903058e)) (q (w 0x24fc69242c78b96 0x217458788530fb6 0x142429282c710be 0x273c1df86691abe) (w 0xc441648689036a 0x4bc188834e858f 0x4bc01582c71d42 0x4be344812f1e42)))) (q (q (q (w 0x292a163cc270f85 0xefc32187d312c6 0x2064097802b058e 0xb1e19d82c6825f) (w 0x3aba1a7cd690031 0xdfe344837f18be 0x10b60f088a7100d 0x10b43f3851319b9)) (q (w 0x6d4089837f11de 0x224427688e30a82 0x7bc3a588e286ff 0x296a216c8071906) (w 0x319c4aa88e30406 0x216c11f81b5085a 0xb1c32c88910b9a 0xdfc19d868911ce))) (q (q (w 0xac1a788f1058e 0xb1e09780191032 0xcec16389cf11c1 0x4be344812f0032) (w 0xb1e6e980971215 0x33b204bc0970fa1 0x1c144bd86c5168e 0x247c1d380630d2e)) (q (w 0x2cf44cb88130f52 0x1a2c27b81ef0406 0xb1c43480971216 0x23b401581b50226) (w 0xcec40c812f0fa2 0x4bc44f812f11fa 0xd1443c8172812f 0xcc411f891e8407)))))))) (q (q (q (q (q (q (q (w 0x6469286bd12a6 0x247a163c7d10226 0x1ea477886bd1dba 0x1fcc65081f71026) (w 0xebc0db890b058e 0x227c1018869036a 0x20643e880970032 0x23f4097802b11da)) (q (w 0x153c0b1402b825e 0x9144c582bc812f 0x58e1d282b70c22 0x6aa0dbc407085d) (w 0x18020d7c1af0916 0x1b43e941f788ce 0xade19f85548407 0x36d215ec5431001))) (q (q (w 0x2eec62242c792e2 0x190c3e0434f9e72 0x10b653e84e686ff 0x20da233c33f0bc5) (w 0x211a245cd41153e 0x1504451454f982e 0x1c7e1b486ea8d2f 0x623a5c64110d5)) (q (w 0x43437247dd807a 0x23fc6ba88d68dcb 0x190c47f482f9156 0x21c60328c7e906b) (w 0x2b2a439c6410fd9 0x13d426b487980c6 0x220e29d84e29103 0x155201ec03d0bc5)))) (q (q (q (w 0x44c73945e38676 0xdac0348570910f 0xa5c1dd45718396 0x1b144ae87110cbe) (w 0x14aa32fc3690d7e 0x21ec0a7452b872a 0x22261738a8890f7 0xffe08c83ff09cd)) (q (w 0x22d63e28d7111e5 0x2e5a45fc9710add 0xd5c6ca48d78a4a 0x5545d78b8f065e) (w 0x4842b580f519be 0x6246dc105023e 0x6ec5fe48df8642 0x21ea497c547074e))) (q (q (w 0x21ee0f28ce319be 0x11ca07cc0f90031 0xb8c2ed4473893a 0x14cc3f445db873a) (w 0x187e534861e927f 0xfa61f482c10e55 0x291210ec1130439 0x34cc435494f86d6)) (q (w 0x1fa44a788aa92ab 0x255e1718b32929f 0x106e5d48ab90835 0x1fa24aac95510a9) (w 0x26a4aec8ab06d6 0x26e06180bd0542 0x1af205ec00f13f5 0xdac52042a19926))))) (q (q (q (q (w 0x76475749678396 0x4c05e496b8226 0x21a42db8860817b 0x42c6c345b78eae) (w 0x72c1b58d2c8eaf 0xbfc3ed496f8226 0xf061e087a885ff 0x25e6206856514f6)) (q (w 0x33724c5c0ff0031 0x4ca4c9c53b0a1a 0x1c244cbc6bd02ee 0x274e27888e0936b) (w 0x23ba1f0c3e10abd 0x1b1409a49d989e2 0x14bc05e49e18e0a 0x1c1c60d49e38a3a))) (q (q (w 0x12c405e49fb8f0a 0x283e01588a88963 0x132e0f086890995 0x291250ac4ed1c41) (w 0x1a2c18f88a906ae 0x8a43e184ed0cb2 0x190c00c827b067e 0x224432088e50b8e)) (q (w 0x239c47688f10c0a 0x287e19f8018942f 0x155250bca170fcd 0x285c5518a279086) (w 0x15540024a29800a 0x290e27b89909463 0x22403b85190f1d 0x13a41fb84351932)))) (q (q (q (w 0x28dc2b3894f0226 0x1cc43c287130c0a 0x290c64589bf0efe 0x210c2b68569028a) (w 0x174429c8a311382 0x1450b84f71ba6 0x289c48c44e99452 0x1450b84e90c82)) (q (w 0x344452187d089d3 0x190c00c89c10ad2 0x26fc1b587850e26 0x22dc49987f3073a) (w 0x374c27b8a2909d2 0x13a60028539142e 0x188c31484510511 0x13b42938c0a8513))) (q (q (w 0x13a4321801908a3 0x354447044e9800a 0xe7433b87850e0e 0xd1444887c31152) (w 0x23c4302858b0692 0x13a429c88e711da 0x33f460788c28adb 0x39346a846238a4a)) (q (w 0x13dc3114629873a 0x13a433e856d0c47 0x37242a8861a89d3 0xa0c0448267040a) (w 0x6240018dc3199a 0x149426b86690ff2 0x13dc4e08bc31c02 0x180468142058d0e)))))) (q (q (q (q (q (w 0x2292141c2c504fa 0x12f431e89f504ce 0x99c141861a84cf 0x120c49c80770fca) (w 0x2f0c1028481199a 0xac34385cd09ee 0x2242102c4e90c3a 0x23c429c88e10bd6)) (q (w 0x8144548e010f86 0x816274861d0056 0xd2413d858b0ff5 0x23b4384856684cf) (w 0x1e746a884ab12a6 0x33c51a88e11c7a 0x19f429281810af6 0x224445482b70f82))) (q (q (w 0x23c41028559068a 0x2f24688428389da 0x1e1438984510fce 0x23b4302856f073a) (w 0x162c47384ed1bce 0x155444888f10506 0xb16141858b000a 0x22a43458e21145d)) (q (w 0xa0c2c58005058a 0x99c3e1428389da 0x15dc5fb42678506 0x387c32180191322) (w 0x99c32084f70f92 0x34aa141c267144e 0x6044f489091e36 0xa0c3e0867d0a4a)))) (q (q (q (w 0x13dc2e882050ab2 0xb9c1db428384ce 0xede28b84d4858b 0x13dc2e8843718da) (w 0x19f44e1445184ce 0x13dc2ac86410f82 0x60633e81808903 0x604241c6410009)) (q (w 0x246424084f718da 0x99c102845107d6 0xcfc076832288a3 0x149467e89188903) (w 0x6432187c10c8a 0x1dc39d80270902 0x99c2ac84510106 0xe845108d1288a3))) (q (q (w 0x934187827489d3 0x107c50682a50136 0x110c26c83210902 0x155419f894113e6) (w 0x196c27b8dd30ba2 0x101c252852704b6 0x145c05e848704ce 0x27042aa409b8a46)) (q (w 0x13dc04d8577049b 0x72c69a409b84ce 0x514190cf69061f 0x61c06881051546) (w 0xcfc4f88a7106ae 0x134c22186430032 0x60c64c808900ee 0x196c2e88435085e))))) (q (q (q (q (w 0x2f4252809b04b6 0x374c29385230a2e 0x99c228828309ee 0x25c44b288848137) (w 0x322c1ce83b50e12 0x6d425f830e81a3 0x3441b588728307 0x51427b8aa30306)) (q (w 0x1552068cdd319fa 0xa0c04d80d11816 0x81413384f708a2 0x26c343824c8137) (w 0x2f204dc26709ee 0x6044848f1b182a 0x26c3e0867d0a4a 0x99c27b82050ab2))) (q (q (w 0x34611f811a8137 0x3d2408dc64313bd 0x1ff40df88548307 0x218c6ce8b3e830f) (w 0x1e9c42e420590b6 0xdf400c424d8a72 0xc3e19d80188507 0x16fc3a6881d0b29)) (q (w 0x44c0e6842c867f 0x214c3db8b0f07fa 0x218c2df846110ba 0x218430e812f0d12) (w 0x1f6c42f85130c82 0x1034238885c86fb 0x1874097858510d6 0x18dc23f8e9e883f)))) (q (q (q (w 0x26742f782a30c7e 0x21ac20f88610b7e 0x132a151c6891036 0x217445387fd0bc6) (w 0xdf4436881b10a6 0x267415342a38546 0xcec34484ed0a4a 0x6470482a306fb)) (q (w 0xa44579441f8676 0x107c2c5886b09da 0x1c6c43642a38546 0xeac3c88ac505a2) (w 0x21a4431881b06e2 0x39fa20fc68b0546 0x160435e86cf095a 0x93467f87db0afe))) (q (q (w 0xff40f78113083e 0x21b4431885309da 0x107e15188690d16 0x2b441b808f1b99) (w 0x15fc2c086cf095a 0x1b3c76184d4815b 0x154429380ac88a3 0x1edc5bf8451041a)) (q (w 0xa2c32c85d3083e 0x1a2c151886909da 0x3822056c40d03de 0x21b220fc57f0a4a) (w 0x64276841f049a 0x21a443180ad0676 0x21740f7868b0546 0xa2c5b58c94815b))))))) (q (q (q (q (q (q (w 0x2b442d84f71992 0x230a056c68b03de 0x229c42e424d887e 0x2b43fe886d0677) (w 0x29ac5a440ad90a6 0x2a1470b885c883f 0x21a4056885f10c6 0x1552228c86d0546)) (q (w 0xdec18f42ff85fe 0x5d417f422b8456 0x128c587841e85ff 0x217c151886910c6) (w 0x3d5a20fc86d015a 0x25f470b8ce3119e 0x1f6c0e6885d0f6e 0x218c1d7819b05fe))) (q (q (w 0x21a4056885f08a2 0x1e440da886d0546 0x214a20fc509083e 0x21043db433b8676) (w 0x107c3fe447f8c86 0x6219dc86d0676 0x2f2c579441f9706 0x218c42e8e1710b6)) (q (w 0x1e64669448790d2 0x338c467814f02aa 0x1edc4be87fd0f22 0x1f6c0e681bb03a2) (w 0xebc0da833b05fe 0xbfe22880ad10be 0x144c19dcb0f1349 0x218c302885f0fb6)))) (q (q (q (w 0x142419d44bf90da 0x21b4431860510be 0xa8c43480ad05fe 0x217416386bc8677) (w 0x242163c1050266 0x128c3c880a10752 0x17844d3885b091e 0x218c40d885d161e)) (q (w 0x2b442f82a310d2 0x218c30282c710da 0x1c8c07987b701a6 0x217c436848701fa) (w 0xbfc25f833b153e 0x11441518869015a 0x1ff40fd88528123 0x121c07987b70122))) (q (q (w 0x217c43682ff097e 0x2461518869015a 0x301207ec51d0499 0x385c43642c793f6) (w 0x3b6412683eb10b6 0x216a17fc86910c6 0x32544368e17181e 0x21a443189e305fe)) (q (w 0x19fc056885f0546 0x244435885d08a2 0xcee67d88c285ff 0x218c70b885b10d6) (w 0x7344d243a990d2 0x38cc74b44878a82 0x1f6c24387b712fa 0x216c1d485090a66))))) (q (q (q (q (w 0x21a41d786051c2e 0x64056885f0546 0x218c228867f1e02 0x10ec048886b10ba) (w 0x1eda048c86d05fe 0x2b606989df0d4a 0xa8e1e68f310795 0x15f417fc44f1cc9)) (q (w 0x149c07989a107e2 0x1e443ed87b70936 0x6d40e181b9037e 0xd944c541bf90be) (w 0xea642a865b12aa 0x21b4434860510c5 0x1b04352885288a3 0x234224dc85d0e1a))) (q (q (w 0x197c4f787490a7e 0xe5405689930d8e 0xeec15988530226 0x39dc289849b076a) (w 0x277c07f87b70fb6 0x219442b80d30752 0x6442e809110aa 0xace0898852815b)) (q (w 0x1221fcc50b07f1 0x46c435449b8a7e 0x159422a80ac8237 0x764289864302fe) (w 0x24406983a910aa 0x1b1c3a486bf0d96 0x190c00c80ff0fb6 0x2b41598132815b)))) (q (q (q (w 0x21540ec80d310ba 0x21ac08d87b70122 0x216c1fe89b2815b 0x60c57940ff90c6) (w 0x71c440850901fe 0x3fe2a1809110aa 0x37d42898b5710a5 0x71c42b80ff0f6e)) (q (w 0x1ff4321809110aa 0x2c3c2f5885281ff 0x24442a886d0237 0x2b444087b710ba) (w 0x1b5c43641838a12 0x53c66f8cd288ab 0x13d470480191376 0x21ac056885d01fe))) (q (q (w 0x1edc0ed8791036a 0x12fe048885503b2 0x5540a7877d19a5 0x13d4321850b9376) (w 0x15560ba819b13fe 0xacc42e8b0f19b9 0x217407f85550f6e 0x12fc0c1886b015a)) (q (w 0x24431d8854815b 0x3fc60f850281ff 0x24442a886d161e 0x24405689550fb6) (w 0x3fe19c8018815b 0x620c1c2230031 0xc7c00c42238682 0xc8e1918018863f)))))) (q (q (q (q (q (w 0x6219cc36f0031 0xc9400c434186f6 0xc9e1938018864b 0x62081c3110205) (w 0x3b400c40e781ce 0x3d607a801881db 0x6218cc3190031 0xc6c00c41018202)) (q (w 0xcde19b80188637 0x6219ec33d0031 0xc441c74227844e 0xdd61ba801886df) (w 0x621bbc3770031 0x8b400c42298452 0xd2e188834a845b 0x8d2117c311045d))) (q (q (w 0xc7400c42358622 0xdee1c58018863b 0x621c4c3890031 0x1a8400c438b9322) (w 0xe1e1c38018871f 0x6225fcb450031 0x29c400c4555972a 0x15be52f80188adb)) (q (w 0x622bbcba10031 0x303400c45e3955a 0x186e5f280188c03 0x6232fca9b0031) (w 0x309400c467792f6 0x1c6e56680188d43 0x62391cb410031 0x334400c474d976a)))) (q (q (q (w 0x1fee6ad80188fcb 0x6240dc9f70031 0x2ecc00c48439a7a 0x22164a0801890e7) (w 0x62452cb650031 0x20e400c46158c2a 0x201640280189073 0x6241ec83d0031)) (q (w 0x337c00c416d82da 0x233e4fc80189187 0x62484c9db0031 0xc446e149419b7e) (w 0x25ee1888d92929f 0x624c8cd3b0031 0x282400c49a19a72 0x270e72e80189383))) (q (q (w 0x62164c3110591 0x361400c49db9c76 0x27a6780801893bf 0x624f9ce8b0031) (w 0xc4415349f59d0e 0x27de7bd8018854f 0x624fccf790031 0x26e400c49fb987a)) (q (w 0x2236188888c9373 0x32a4ffcbd50031 0x195400c40cb8622 0x27364e680188cab) (w 0x6228cc5190031 0x36bc00c446f88de 0x285e1888e369413 0x6216ec2dd0031))))) (q (q (q (q (w 0x27c400c4a21993e 0x1236246801893e3 0x62001c3110005 0x1b400c46fd8dfa) (w 0x20be188882e80db 0x62101c2030031 0x36dc00c41bd837a 0x28a65fc8018944f)) (q (w 0x62166c2cd0031 0x67400c47b98f72 0x4fe09f8018833b 0x62326c64d0031) (w 0x21ec00c48db91b6 0x28be608801890f7 0x62518cc0b0031 0xc4419f44818902))) (q (q (w 0x6611580188623 0x28a2115c68b1c5d 0xcfe0a7815300ea 0x31e20c2c0650309) (w 0x14c405e4a3581d2 0x1a40d24a438a3e 0x16fc2e288fd11c2 0x191447a85090b36)) (q (w 0x23cc18a82130cc6 0x1bba0d2c3570a4a 0x95c5f18695069a 0x1b7c38e817d065a) (w 0x1af436186cb12a6 0x16d403481390d7e 0x6941ed83eb11c2 0xac429288f3039a)))) (q (q (q (w 0x20cc47c83571532 0x286c28488f7047e 0x234c32288f50fd2 0xc3c1d788930252) (w 0x2f8a0bec34510ba 0xd360e681a59576 0x166e19889610fc5 0x258c47e85b31801)) (q (w 0xd1442e8893047e 0x23d4381875111ee 0x95234ac30f0c8a 0x1afe2d986051b42) (w 0x17435f896311f9 0x240447b823f0432 0xc3c449864511ea 0x166a377c34510ba))) (q (q (w 0x230447c835f0d2a 0x240450d88f7047e 0xd1442e830f1126 0x3ea42cd46958dde) (w 0x1d543a887070f02 0x23f42d986050b42 0x5f448086ef1722 0x234c50d864511ea)) (q (w 0x4a446088f90fd2 0x2174449823f061e 0x5f633f88f7068a 0x16cc2d086051201) (w 0x1d440be8d1b11fa 0x1bfc3818d751406 0xc3c32288f5047e 0x23dc1a2885d1126))))))))) (q (q (q (q (q (q (q (q (w 0xb6c02e859a82fb 0x11a2377c25304aa 0xd5c34a46ff8746 0x35d43f488d3062a) (w 0xcb41d184690252 0x230447c81071202 0xc3c0be8331021e 0x23dc1a2885d047e)) (q (w 0x16cc37746959126 0x1bdc36f803f0056 0x41c08784690d2a 0x5f419683310746) (w 0xc3c46088f91202 0xd1442e8893047e 0x5f6187883511ee 0x166a234c9e10661))) (q (q (w 0x86410a832d0746 0x24043028dbb0b37 0x16cc11f88c111f2 0x19fc41a469591ee) (w 0x1c0e16488348ddf 0x93c3d9869511fa 0x1f8e16488f48d2b 0x23f4321864511fe)) (q (w 0x2b4435f4961849e 0xc5440483571522 0x357c30288d3058e 0x8fc09488331202) (w 0x23cc33f896111ee 0x20d434a817d0b16 0x1afe1d7882e8d2b 0x7343108ab112f1)))) (q (q (q (w 0x1fa42ef85091522 0x357c33386691012 0xd5c48086050d4e 0x12742d886bf062a) (w 0x162c0b988f311c2 0x20cc32188ff0cfe 0x21740be88f70252 0x2a62353c61d0d2a)) (q (w 0xd3433480531a42 0x171c2cb83db099a 0x23cc72a867f1c42 0x21740be88330b16) (w 0x16c435382130d2a 0xa5c1d9434d91ee 0x189c7d48f370ac6 0x1d9c0b187450c42))) (q (q (w 0x7344a98a1912e2 0x1bcc37b86f9093a 0x23e42c5834d11e6 0x18142d8817d1182) (w 0xfa14bc8f71202 0x1bdc4a986df0b36 0x23e411f86950de6 0x2e421a6c8f71182)) (q (w 0x207437a823506ae 0x9bc0d180530426 0x3bf415f41a384ea 0xe4c1e48a990c8a) (w 0x61435e8953065a 0x8dc4b681eb0f3e 0x63c47981cd0346 0xc14419864311fe))))) (q (q (q (q (w 0x21742e6817d0d12 0x1fa44708901069a 0x1a720c2c12911a6 0x614404821d074e) (w 0x240409487e911a6 0x13b40fd88f2830b 0x163c2e688090cb2 0x10341a6818510ba)) (q (w 0x20cc47e802b0d12 0x23fa0c2c90102fa 0x21720c7c6431aea 0x2cf4470834d142a) (w 0x24040be864111ea 0x68c2c588fe8347 0x17465d41a382fa 0x94c12a810705b6))) (q (q (w 0x58c2cd83311f52 0x254c50c89710dbe 0x1a542d986f30dee 0x181446088f9047e) (w 0x58e48088f7030a 0x234c3f4829711c1 0x6160948185031e 0x5f420689d31355)) (q (w 0x6140b1885d0dde 0x278a0b1c64311fe 0x223c2d38261177a 0x6162e283eb140e) (w 0x63e12282d71479 0x171430e81850cb1 0x190c47f89d311ea 0x65c42e418591c2)))) (q (q (q (w 0x19620c2c645030a 0x33dc67241fb8c26 0x15fc2c18539091e 0x29143f442538c0a) (w 0x19942ef82530312 0x21d449584ed06ae 0x23fc292839d0c0a 0x23cc2d888ab0c86)) (q (w 0x190c47f88f30cfa 0x17c1ef81a484a7 0x3ea465d89ef01ba 0x16c44a9897117fe) (w 0x12742bc853d0a8a 0x375c22b40dd8c0a 0x1d841da8bdf0c42 0x151406e87090e7a))) (q (q (w 0x63c6f6857905be 0xe7430285b103b2 0x129425840dd893a 0x6961ba8324831f) (w 0x10bc21b80470919 0x13bc36d40479442 0xafe1ae871e852f 0x2c221aec2011281)) (q (w 0x1b042a743b381ee 0xf7e384870d1296 0xf7c2818f4f11f5 0x15040e986ed0e4a) (w 0x3a521efc5110a1a 0x1b9c7298a9517e6 0x3ce45ce839711f6 0xc0412385031e9e)))))) (q (q (q (q (q (w 0xc062a081d307be 0x32a1efc0d51d29 0xac45b40cb9a32 0x3c617080f088af) (w 0x3d607a833d064d 0x1f9443f80f9029d 0x123607f81e7067b 0x12961a38d77029d)) (q (w 0x3692258c1ff1185 0xc8a266c547074e 0x394629453d81a6 0x34b22a7c14f02a6) (w 0x259447b458f86c6 0xe741da870912e2 0xbc154822e8b37 0x169e2cb859309b2))) (q (q (w 0xd941b1893f11fd 0x5f41a387c48c27 0x5b463c8cf88d2b 0x1a7607f80f91072) (w 0x23ca353c9df1155 0x1afe28485131086 0x129446183ed12e5 0xfb607f812903fa)) (q (w 0xfcc1e280431ea9 0x23cc47e849d07da 0x2824420868b0d12 0x3e409486bf1aee) (w 0x1fa4480869d01fe 0x238428088ff0506 0x3e47a488ab0d4e 0x17047ba843687db)))) (q (q (q (w 0xa8c7c08a8e894b 0x88c19142a38d06 0x5440f48ba68d3b 0x88a353c4fb02aa) (w 0x15da353c6a70c8a 0x1a9c47a86430446 0x15de07b887511fe 0xa401284fb09b1)) (q (w 0x112c47a45778aee 0x8aa225ce550446 0x1db429c8627091e 0x95c36c86e31226) (w 0x25cc168898500a6 0xe4c1d383cd1012 0x8042bb84fb1c22 0x22d42d4868b0d2a))) (q (q (w 0x1564449823f0252 0x23f447b860510ba 0x13ec34a82911202 0x594480422b8896) (w 0x2cf447e8e1b0aef 0x224c11f84fb0522 0x16cc2bb46a791ee 0x217411f82c911fa)) (q (w 0x1a9c111883511ee 0x15de455885d1126 0x16cc30285a51125 0x15dc343890111fa) (w 0x23dc42e822b1156 0x31e41c7422b8896 0x23fc1c7c6431072 0xd242e386590cfa))))) (q (q (q (q (w 0x8ae27d844b0456 0xe3e65b865b071d 0x2c74225ca870d39 0x380c0948d7701f2) (w 0xe3c353c6430aef 0x55407b875c871f 0x2140f28ce31b9a 0xb9c0ed8dec8d7f)) (q (w 0x7c4082854e8dc7 0x1d643c287e90722 0x1e7c35f880919ce 0xe7411588f30dc6) (w 0x16c41a489010c0a 0x23dc47f8ef511fa 0x32d41148c688723 0x1afc1768127174e))) (q (q (w 0x3e44848c7902a2 0x28bc33080f48a9f 0x81c0cd8973044e 0x31e40aa81510a9e) (w 0x3e42bb890913ea 0x20cc20683911382 0x4a46bb88ab0456 0x3d61c788ff0692)) (q (w 0x1744789852911e9 0x23f448080f511c2 0xe3c47f8d771dea 0x22ac1a488f70252) (w 0x17344cd40f59126 0x81e1d7824f0d12 0x177c0dd8bdb0cc9 0x1d1451586210fd2)))) (q (q (q (w 0x1e043c182d10ece 0x181424e8ce502b6 0x23841a488f70b62 0x8ac4798d7f1c06) (w 0x19fc1048809074e 0x2404449883301ea 0xe3c77a88fc871f 0x4a46bb8206871f)) (q (w 0x1a9c47f420781ea 0x28d40a74391871e 0x192407a8349131e 0x8cc70945298722) (w 0x47c4b9812118f2 0x3d41a4819b0a52 0x8ce1c886470c92 0x28a2294cba716f5))) (q (q (w 0x54c0a780730c86 0x2e4284887c8a9f 0x4ec3cf8abf038a 0x23f4094808b010a) (w 0x224c404854f040e 0x23fc1c886490466 0x23cc1a48901071e 0x71468e413b8456)) (q (w 0xc0c1aa879f02ae 0x9d44ea83bd0786 0x4ec6e6875d0096 0x2024294854f020a) (w 0xe4432486470466 0x8ac479838f11fe 0x224c48080f50692 0xb3425188fc8277))))))) (q (q (q (q (q (q (w 0x2e628986430172 0x202405c838f11fd 0x7f40f387e90f3e 0x224c09d81b503e6) (w 0x8ac47980f51202 0x23d42f783108173 0x19fc05c8a270c8a 0x128c172815a81eb)) (q (w 0x214209dc5b30c0a 0x23f407a88ab1396 0x8fc11588f30276 0x4ee47b80b910ba) (w 0x23f40abc67b1081 0x22ac3f48f090eb2 0x4ec3cf81fd03e2 0x2e442e88f7074e))) (q (q (w 0x224c11588f30a8e 0x56e1728ddc8277 0x4ee47f813b1201 0x158424f812f11f9) (w 0x1fa43cf8513088a 0x35fc0da81f303fa 0x256c3c187450336 0x23cc480813b1126)) (q (w 0x7c44ae41c58456 0x22ac4288a410f3e 0x256c3c28713038a 0x4ec4808893047e) (w 0x217411588f311ee 0x214209dc1b50172 0x23dc449823f0d56 0x7943cf822b11e6)))) (q (q (q (w 0x79c45580b910ba 0x4ee480813b1012 0x59447e86450fc5 0x23dc449823f1202) (w 0x71641a80b910ba 0x16bc47e870311e9 0x217447b81c50b66 0x3d3c46441c58172)) (q (w 0x7ce0e985031e72 0x71405c815711fd 0x18647b6415791fa 0xec62084af0156) (w 0x4fc0478409188e 0xdd41c38531031a 0x135c0a781550086 0x20cc6bb841f089e))) (q (q (w 0x4ec05c822b0252 0x23f40e282f30446 0x1c5444941fd881a 0x1fa44ae81d31202) (w 0x8ac47988f703fa 0x55c1d780b910ba 0x256c11f8e7882af 0x4144b988930742)) (q (w 0x281419f87e51202 0x23cc47b815711c2 0x4ec05c885d0456 0xcaa0abc1c50446) (w 0x7f60828973038e 0xbcc62581d30fd1 0x4ec0a9814f00a6 0x23cc2d981c50446))))) (q (q (q (q (w 0x8fc0ab82e30456 0x81e05c88f710ba 0x81c46d852903f9 0x18740e282230276) (w 0x55c171822b11e6 0x224c47b885d047e 0xe7448041578172 0x4a46bb889302ae)) (q (w 0x55c51388aa82af 0x19041f688f4838b 0x7160ab81c511fe 0x3d447f41fd8c86) (w 0x3d60ab88ab03fa 0x1ecc0d5897702e1 0x53c4ee82c301d2 0xb441ab8a9906e6))) (q (q (w 0xf341e5880912e6 0x18142728393074e 0x224c2d480f511fa 0x23fc33f846116fe) (w 0x20cc6bb890103fa 0x2e442e88f70252 0x55c45586950276 0x240207ac1c502ea)) (q (w 0x224c404823f14ea 0x23dc41988fd0996 0x2e442e822b11e6 0x1fa40ab88ab0d2a) (w 0x2b54480413b81ea 0x8ac47988330756 0x1fa40ab88ab0d2a 0x23dc42e823f01ea)))) (q (q (q (w 0x19c55041ab8172 0xdc4356879f0eda 0xe9c719880911c2 0x181432284e511ea) (w 0x1a5411588f31066 0x3d43f481571156 0x217411f813b0b66 0x6ac16880b911ee)) (q (w 0x55c45586ef1202 0x217205cc893038a 0x3d60158893069a 0x22aa09dc1ef1371) (w 0x143400f41578c26 0x15046468626803f 0x45c19541ab8c0a 0x12a460441c5847e))) (q (q (w 0x11ec4f18a5883fb 0x3d1c22d83eb0842 0x81c2e28432840f 0xf8c418856b00ea) (w 0x10da103c3eb09e6 0x15ac03a82070b8a 0x13cc1f183eb1062 0x10bc03a83d8840f)) (q (w 0x22c4464233886e 0x20c47ce83d90866 0x13cc1f183eb0aaa 0x25ea161c2070b82) (w 0x17cc70183490c66 0xf8c11985550b4e 0x10cc0278f9d1062 0x81c2e084f300ea)))))) (q (q (q (q (q (w 0x3d82027c2c307d6 0x5ca103c5370bde 0x26c4524862f04c2 0x9404683eb0b82) (w 0x10cc21784c11ac2 0x8ce2e0804f07d6 0x2de2c080b70c79 0x169a012c0251ac1)) (q (w 0x17041f5840d0136 0x17bc33d86348587 0x108c24282c30b0e 0xfac1198e0b0816) (w 0xc6b042338b82 0xfac26a804f0466 0x3c25381b68007 0x23413089ce836f))) (q (q (w 0x29242c984c10c5e 0x3ac1ec8433085e 0x6dc0278f9d1ac2 0xc67d85310a3e) (w 0x1292075c3eb0b82 0x33ec28f80eb004a 0x3582001c3eb0006 0x81a012c0031316)) (q (w 0x110c21784d5097a 0x17047ce83d9087a 0x941f580031442 0x6dc2598f72804b) (w 0x276c1f5802501d7 0x224a012c5c10006 0x273a0dbcae5043a 0x29242c9831b0c5e)))) (q (q (q (w 0x942248d611ee6 0x3e740018a2113b6 0x15ba001c5c107d6 0xa012c6611c86) (w 0x186431c400389e2 0x7f603881fc840f 0x1b0442380d50321 0x14fc201872e81ab)) (q (w 0x8763758f5a8323 0x280c0bd801b0629 0x351428a401b8d96 0x1cf439a8d8b0f06) (w 0x181451184e319ba 0xcf20bdcdf30a82 0x1edc42d89bb03ca 0x17843c88363131a))) (q (q (w 0x21b471383b50dae 0x74c43188530c76 0x8ce30e809110aa 0xb5c3a2835b0439) (w 0x15d43c183b5052a 0x21b43028e6b0742 0x74c431885710ca 0x1ff42a1809110aa)) (q (w 0xa5624f8eda84c3 0x1f6c161c98b0db5 0x1edc4298a450c86 0x1814276809110aa) (w 0x3e428542cd90c6 0xb3427681e90c86 0xb5e07c8880859b 0xbce0e58c4d12c9))))) (q (q (q (q (w 0x34c2098ab91ccd 0xff426a84d707b6 0x216c3db8791158a 0x30540f481ed091e) (w 0x2154431857f0af6 0x1a1c276885d0122 0xacc19088528637 0x16040f481ed0f6e)) (q (w 0xc6c36785270956 0x215416688690d0e 0xace276885d0122 0xacc4aa83650585) (w 0x196c276809110aa 0x336443642b390da 0x3b3c3db879110b6 0x21a40f481ed031e))) (q (q (w 0x60418d857f0af6 0xacc002867d0a4a 0x2174048885510c6 0x2b1458342b389da) (w 0x216c79584ad07fa 0x123c067818f192a 0x218c33e81810af6 0x1ff442e810d09da)) (q (w 0x2b140b442cd8566 0xe6c4b741698f22 0x5a40fc87db10a6 0x218c42d8f2b07fa) (w 0x4340da809110aa 0x5a6435886910ba 0x3ddc4aa84e910d9 0x7e6048885510c6)))) (q (q (q (w 0x7e47678bcd10d9 0x215443482cd02d2 0x1ff4276885d0122 0x21b20b4c1b50566) (w 0x5a43438c15040a 0x1ff442e809110aa 0x45c2c741698566 0x1f6c42981f98736)) (q (w 0x5a43db82d703ea 0x21740488855036a 0xbfa0b4c2b30ffa 0x3b3c1d489550972) (w 0xe842768575076a 0x217459a87850e26 0x7d6048885510d6 0x1edc4308e0d1b2d))) (q (q (w 0x7d40c381bf0386 0x21a459a877f0e9e 0x19f4343845110da 0x218c0b4857d0afe) (w 0x156442e809110aa 0x5a615987fd09da 0x61e59a83a11899 0x6e442e895510da)) (q (w 0x24442a85270fb6 0xacc3fe81690a4a 0x215408d885c82d3 0x8cc130411b8122) (w 0x218c67287850e26 0x217c587886d10ba 0x24442a863b02d2 0x21041648e96837f)))))))) (q (q (q (q (q (q (w 0x1edc0df88690cf6 0x217c056886d0236 0x13d4603411b82d2 0x46c3ed81bf8a66) (w 0x46e0b4885f015a 0x214c08d86d70f6d 0x2174048885510c6 0x46e0b4885f10da)) (q (w 0x1edc436862910a5 0x24442a8863009e 0x5a608d853910ba 0x51c1a583191421) (w 0x21d407e818f0b06 0x2442c5867d0a4a 0x5a4278861d0236 0x88c07c887a82d3))) (q (q (w 0x140c71383630f22 0x1e1479d87130fb6 0x1b5c2a98ce50f6e 0x24442a8863073a) (w 0x187408d853910ba 0x5a442f885309e2 0x3e1c431416990da 0x5a442d811b0a72)) (q (w 0x1154431416990ba 0x7d642e809110aa 0xd2c334831910e9 0x7d442f858b0a4a) (w 0x21a433d809110a6 0x18d20fac7b702d2 0x267474f847d0912 0x19ec08d85bf0bde)))) (q (q (q (w 0x7d2102c16910d2 0x19ec102886110de 0x21b20b4c16910d2 0x14e404888550bd6) (w 0x11fc42e88530236 0x33f2048c16910d6 0x2b442f80910ad2 0x1d2a0fac11b02d2)) (q (w 0x1e9c42d420582d2 0x21a4102886103ea 0x217c048868710da 0x46c29c8169015a) (w 0x223a048c86310ba 0x191448c80ad87d6 0x13ac04d89e90237 0x5a620686850a4a))) (q (q (w 0x206a0fac2810791 0x26a102c5250d0a 0x155c2c14233881a 0x149434280fd031e) (w 0x1874015426189d6 0x393c4884281881a 0x14e4322880d074e 0x115c1308f1b1c92)) (q (w 0x103434283af0502 0x814275852502d2 0x149467e82330122 0x19a41df858a82d3) (w 0x13b43428525041a 0x99c1be8f2a8467 0x162a130c1690b16 0x5a42db8267868a))))) (q (q (q (q (w 0x2854795428184c2 0xa0614081690d0a 0x2442dd847111e9 0x9841408ec904ce) (w 0x348c238426182d2 0x68c3e242818a4a 0x5a434282810456 0x3c5446b41a384ce)) (q (w 0xa0634a858a84cf 0x162c27683bf04cd 0x8cc21f8b8d0d0a 0x106c7a042678346) (w 0x25443e542b39d22 0x307424782b30f86 0x160c29c809107b6 0xd141df83b70516))) (q (q (w 0x162c276818101a6 0x2f46af866910ea 0x5a4342828104ce 0x14940d182610466) (w 0x2c5c07480a28303 0x132415580bd05e2 0x235c2c183b3019e 0xdcc1c28a9909de)) (q (w 0x6041008525171a 0x1a1411981a304b6 0x5e2051c20502d2 0x8e21d80230156) (w 0x1f52055ca1f0b15 0x5a629c87d10f4e 0x5a4102c113128d 0x3a420b4c53907fa)))) (q (q (q (w 0x14e40b487cb0226 0x235c069857b036a 0x7ec2e68b171e4e 0x19f42c584ed0692) (w 0x11320b4c525081a 0x5a472a423383d2 0x391c05f40ab8156 0x311c01485830af6)) (q (w 0x118c61b862d0c56 0x1e6c66b8665005a 0x174c46783890632 0x13b40fd8b8b0696) (w 0x1494238867d0b16 0xa6055840d0146 0x103401484710455 0x44c55e40298156))) (q (q (w 0x2ae0dc81f8805b 0x11c205fc82d11a9 0x2562043c085010e 0x42e0e0810b074e) (w 0x5a65f8869b069d 0x41e083810f0d21 0x43e2f785bf0b29 0x8ae47b819711f9)) (q (w 0x2c5c29283190cd1 0x23843228bc309ee 0x3b2433d802911ea 0xf447a42619126) (w 0x98447985bf04cf 0x1962155c0b90f8a 0x19ec5c842b38696 0x274a164c3571caa)))))) (q (q (q (q (w 0x23cc0ec86f500d2 0xb3615987c504c2 0x234c2998d1b1ca9 0xaac16642d78172) (w 0x2e433d83af049e 0x346a164c2d70592 0x84c3d985ef1dfe 0xebc33d82b30592)) (q (w 0xb2615580b9049e 0x2e43e28d6b0fb9 0xaac164826111e6 0x1a459b803e8557) (w 0x1f1400187dc859b 0xb2413088f30172 0x14cc06387e885af 0x1b7c362870f15ae))) (q (q (w 0x238401f82cd0dc2 0x224c155821305ae 0x23e416487dd1a36 0x1f140ec88f71182) (w 0x31e13088f30172 0x7640698ac111bd 0x17c5f3883a8557 0x1d1409c81331e6e)) (q (w 0x1c1451f405f8d8a 0x4ce0ec82ab00be 0x4da155c7bf1009 0x3cdc23680d90016) (w 0x1d1402f805317da 0x27dc50c89710d82 0xbbc384870d0e22 0xaac1ab856f033e)))) (q (q (w 0xe742d68133046e 0x240447a87e913a6 0x287c11488cf0cb2 0x19ec41988c111f2) (w 0x173413088f303b2 0x31c048889311ee 0x19a2005c0b90f8a 0xebc33d835702ae)) (w 0x1338016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,16175112393),(2,16913277052),(4,119860593524869),(5,9335137959522710593588),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,1261025489527685125),(12,1031430429889372212),(13,1032460128606800371649442119685),(14,34155733401252737667211269),(15,2150175606465101724096830399414301),(17,4219253760957356236317245979197585),(18,42041724011790268927789950927698673716),(19,1351806),(20,1139536065150394423),(21,12952928328),(22,38387195193896964582727705),(25,31133049917325893372657684),(26,7416329789343385321605),(28,232759023920552554471440326663),(29,1085469776657268881),(30,8412170214506005602329),(31,89464311009554755215458329),(33,7969822190145161560199),(35,4868352778273602421431492846829620),(36,12986944728737727979552),(37,7969822193993922060423),(38,34155733495824480477560849),(39,15369576601),(40,59847953106111429574983815),(43,31133308234798268361678855),(44,14647043593583743614985),(47,583945645280939089262663028902021004730388),(53,9445818456959042035872),(54,138548733771828),(67,9335079406134445023319),(72,1376296),(75,123709756268701),(77,15100878920),(79,1585353936763322400),(81,139103321989175),(85,3210026233041367851037),(86,15369732297),(88,421967749017621098016838501415330152333316),(89,2109531543377772571254735434293256),(90,11678310537),(91,42540184515161372684907407608437153929),(92,1253462),(93,7637744768020833730696),(94,131956026753228),(95,4685981958111746572358),(99,1139543202647777321),(100,28412155085388391460806675),(101,66498889774889562023305269),(102,67),(103,14497226957),(104,89464680079549716725309476),(106,8539907198078586317027548869140505),(107,9334921782345235136576),(110,172882219891467664330413567687934874132505),(112,1033125766064871882756),(113,139103590449315),(115,84122639949876),(117,72846340902935088521052295),(118,10000425012),(119,8191345248066774179987),(120,2576123542324171682465285062926344),(122,58336869474433355187920921),(124,10268876852),(125,31435871731111196889497625),(126,1153060608935755995),(127,106115288473652),(128,10000310324),(129,5756068780064155664437),(131,14351864157159685283844),(133,4685909874124731392020),(135,139104396026020),(141,120959768969269),(142,53198639737299335484866695),(145,54500457445390403898905619738776354820),(146,633893309312739995191319216287),(151,132504104075336),(153,9335137959522710593597),(157,72846082535910471099473972),(158,111225861386506744732450857),(159,6789090952890425581620),(160,240188780772654411993527296020),(162,125357211492416),(164,38387564205356125113475113),(165,14497194132),(171,995401076537008181),(172,26125523834744543262775689672621798926481331822614),(173,2292184663456931943279523587686417),(176,7121168344774290382871),(177,869242010773921817),(178,38387564205356125113475110),(179,3579060206902842753046),(180,3568500369119495685656052648375407914512433158),(181,1135039063399170237),(182,1008912430745722932),(183,15200626076827186176032),(185,140750978744489),(187,11806335077677747380245),(188,102266259734690),(189,172884047721946165269810483385545120776214),(190,106115287924761),(192,9335065917326264557621),(193,95119098552372),(194,5192611329460760935861933794844725),(195,4685864843627962040351),(197,2535558721303479567159450054754309),(199,1080987620258488521),(200,1860043277463117903),(201,567501386703773721),(203,4685981958109330333737),(204,2029313002487754702856),(206,103365100068916),(207,96718751479049958212427805),(209,9335137992515239993397),(210,842263300809064500),(211,257511174986999934456344789009),(213,21103786602893413711402746301108322336),(214,125909182669001),(215,7637807818416556556438),(216,34730280319139297086324912641604313245),(217,11843201538727830822919),(219,10603405335),(222,633901773564405265465680855092),(223,16979828889),(226,2089303610390289922561633939619871),(231,11806208975237504278545),(249,3568292112821534100119627774984186879459794973),(250,77378373745326615896105118),(251,1135037413527888044),(252,26296534901074885502820381),(253,77380587552798036855554248),(254,7969925795479465107591),(257,138546787024920),(258,28412966809694823700963348),(259,72846488539933675336630447),(260,77380587377125211902304409),(261,139103321661588),(262,9445746396616225054880),(267,4612122911576070422557),(270,479136350120297425260026634645980542402589),(271,10773348923201055662093),(272,572010485164548127),(273,12416393268),(275,92919806599220),(276,125905424130100),(277,8855009159816623349801),(278,125905155432500),(279,774711505958502453),(280,1026915284316102788),(281,1139543211976679577),(282,1026915284114505781),(286,1396163716931985415),(289,38386973832963681350393873),(291,1265581320789680160),(292,1159778962777560040827400522064850776775458841),(294,9445872508401713119451),(296,2109551357672841624852033526038545),(297,31904048044663226972348441432145960985),(301,1966243),(302,711654512695975969),(304,139104395993174),(305,11806479192864413949969),(306,314470925933356879279032705049),(307,1026874047126118425),(316,1000352270494138392211066626080),(317,1013419877589385268),(319,1135012671562997812),(320,139103321989206),(321,106115556941876),(323,279805582297411222430007156758),(324,500914421643819640010615308132436888911916),(325,9445746396066468855967),(326,2535563670948496279326200072478766),(327,869299742987010207),(328,1085493419378933944),(330,12986944728737325260817),(331,123705595469972),(332,14130777965446639697951),(333,119860593524862),(334,69274131832857),(335,127556838735925),(336,1265581318641999894),(337,76473450290564717329252511),(339,76472970819351583223390261),(341,1153060607391924276),(342,33854018585804027250196524),(345,77379812717469552316973109),(347,12416524413),(348,128101560942645),(349,725163659088871452),(350,711622073814540342),(351,15089999660526313381934),(352,61964864567030738534408327),(353,123709554925620),(354,792320012706673068033370742801),(355,4685968444011242053657),(362,314470018906806646047871598609),(366,72846340790319256964464692),(376,869296994543485073),(377,314470925933212750347396947993),(378,257520848090864494397089906696),(382,89464680084040121072164881),(384,172881056634404904272801227475779668123673),(389,8782540869556344792471200375939080),(390,1387199398966370324),(391,12953526324),(392,9445818463007228100661),(393,4685968447312595968073),(395,141295700803637),(396,103916265185332),(398,103914923008052),(399,103366442385460),(401,101166076821556),(402,103365100077108),(403,846777896022474804),(404,1022571721747150195295640870967),(410,8302034751047790207121),(411,106115288604724),(412,106115557187636),(413,77380587588822435559473353),(416,106115557072948),(417,869298643609600052),(421,864792844556238901),(425,1134975281656963095),(430,68010047252092371845816372),(439,7084401006900166230069),(442,103916399468596),(443,139100906020916),(444,9445872497402972487837),(445,139100905775156),(447,16912220213),(448,869298643609600157),(451,851275997957562420),(453,120960775823412),(469,77378373727307818400473245),(470,4169428084752130842678),(472,123707407409276),(476,4685981958111276490793),(480,8855337954478413062225),(488,4685936917165254303785),(489,111225344864159681416273961),(491,887298196832829572),(494,257506036793989633953746829320),(495,3468379716619109343251),(496,38387453493361539474243616),(497,118760745934981),(499,4685909891718998056985),(500,315817929816908765501308214031454087290944),(506,1026932878649892996),(508,4612122917624860950560),(511,12617996332615961337863),(519,14093884482798926438455),(520,1860056472676524094),(522,7379269648765816537155),(526,131951932645510),(527,103366442295348),(530,84122639777820),(531,118760745967749),(533,1031448024223162516),(534,29319919527919614054105110),(540,15053020595190753755202),(542,923326993851793540),(544,1860034478551121945),(545,932334193106534532),(547,29319845686869884097708052),(548,986377388634980484),(549,8597155625829594726452),(550,1139543211976687769),(551,120411020042388),(553,172884213875445638383925584918761343156265),(555,131948912115776),(556,8892375591354717569198),(559,4868332964281059952614886513688712),(560,140753059192985),(562,1085491220154228896),(563,12416524389),(564,2029312998639262662664),(566,108211847831768195266109472),(567,657599221734449204),(568,1139536063473451095),(569,34155733464316877956636703),(570,59848063818106017361830023),(572,72845344589573134576918664),(576,92919739605044),(577,16913277029),(579,38387453493360439626801177),(581,8117540280463170519153),(582,72543519075647231653781556),(585,3210026233039891406868),(589,12986944724889437282336),(600,68010047175509187411091508),(603,38386604799000266578067481),(605,77380587593332631518183569),(607,77380587539280638755930164),(611,129757740572709),(613,8892199939422029078685),(614,314470925933374899175100301343),(623,2292152471877090238220027570757657),(624,123625283051928447866822660),(626,38387453524891682654838825),(639,2576128490155799620174094440783916),(640,139101174472756),(641,11806353092076257116189),(642,1010196854899879905402200621122),(643,257511175503508768520681955336),(652,120960775774260),(653,76169705905376451808206935),(656,1139532766213562525),(660,7969822190145497145477),(661,4611978784842451255318),(666,1153060608197370013),(670,101166076035093),(676,1400689310684733534),(691,96718751551107551914565649),(693,131951194325124),(694,101166680801332),(695,1139514621251829812),(696,309519164669266573278274854934),(700,38387453493361538668937248),(707,1135030266232430748),(708,29319919527907518755242016),(709,16980385976),(710,7969682559311501041716),(711,19647332212729982784610326),(716,139103053660256),(717,38387564124270440764334112),(719,14130701413602044862537),(721,1080969473349263401),(722,38387453524891682856165417),(740,1134987379439861813),(746,12886237208),(747,37480722248663321169739820),(749,38387564160299237447639072),(750,34154847921514998585786385),(753,633883637795502606018277417012),(754,309519165997544756919495245870),(755,38387564200851425974476841),(756,38387564200831634429632560),(757,4685896380920317272089),(758,99135717629532080812924953),(760,932334193576419462),(764,139103590523044),(766,1080994217999302828),(767,1135039063399170220),(768,139102717714484),(771,279803768797938281253037219872),(772,77380144799410672119259281),(773,9445872500151751557277),(774,8194407950801318875095517702299680),(778,564565947324812459414817767476),(779,906265805156997957200971833399),(781,77380587588826831726772276),(783,314470926228504788307146055712),(785,1153060608935731401),(786,2109551357672841570808838131785745),(788,314470925933343368480821796889),(806,1134989028707237940),(807,29319845718411576177057817),(808,12987070831176427577376),(810,141304223998004),(815,7969898764533973016628),(821,38387453493357689371549721),(822,9445872508951536042172),(823,1265559328744988697),(824,1720444883556900943),(826,572008833883758614),(827,118760745771060),(828,2292184663154700393794776561139737),(841,12987079838375883300889),(842,12953526358),(843,53332690001974),(844,14499618272979467206722),(845,1823994134176776196),(846,90170222346292),(847,1842008532686258180),(848,1139542110049198132),(849,188574767759422),(850,84628386433217747979804692),(852,11843318661460032880688),(855,8191210140077751713825),(856,1153045214162165920),(857,38387564205356124442247190),(858,1044941228771451043),(859,12987079838376621506589),(860,307042076661112988414421516332),(861,1445725305683058743),(864,3449113),(866,3514649),(867,3547417),(868,3318043),(870,3547421),(872,3547423),(874,3252517),(875,38387195238940657437827097),(878,3449129),(879,3481897),(882,29319661219451688064376857),(883,1783483730447679532),(884,1819512527466643500),(885,1842030525603495980),(886,14942340130748496445506),(890,18135842811238431282331656),(893,3547445),(894,123709756219444),(895,421971238626495625348940635779010127872006),(896,3137847),(899,3547447),(905,3547457),(906,38387195094810625283792928),(907,3837386676580274069545),(909,828757999820709940),(910,3481929),(913,77378373727300121617637428),(915,1026900988382969956),(916,900800198816596040),(917,864771401797632064),(918,1134987379439861884),(920,3449175),(922,3514711),(924,307041169708493862060008423452),(925,80273342496894),(930,3514721),(931,8892375597402568597640),(934,633894216007104696812518670352),(935,3449191),(936,3481959),(937,3763572688033721802777),(939,10330469445491778330632),(940,4685909879623765975069),(942,80273342496854),(943,8560262138234951237713),(945,139104395796664),(947,3481969),(948,80273342496822),(949,9298167939326604247193),(951,80273342496870),(952,106113812078644),(953,684627416702812184),(954,1008886589873487968),(955,309519165960660268824102510624),(956,594257162724064806676216750104),(957,4685981960310971154480),(958,118757524578437),(966,4685896368825353633823),(967,657604719426961424),(969,28412966823197926001680406),(972,990910675546087557),(979,4685981958111276752969),(985,1026913079789002789),(988,70126147123818736689381428),(992,16912449632),(999,38387564200831634563891248),(1004,792349633234360415119676465200),(1016,1026941675010949252),(1020,9445818456959310438560),(1021,106115489759284),(1023,29318849481640505665331222),(1026,119309629292596),(1032,103367843486942513972305945),(1036,106113140654152),(1038,1153054011328667813),(1039,10330613570575056158737),(1040,10921089541962360733732),(1042,77380144799411771631214737),(1044,15101100189),(1045,9298240004618901397700),(1050,16912138293),(1051,80273342496881),(1053,65803925514002631188444720421774032925),(1054,11007107124),(1056,140748763897908),(1058,139103322054804),(1059,8052809885368284702762095335383058),(1060,13208440776058034642985),(1062,4685909891719199383574),(1068,1860034479222349855),(1075,12618144960200965808201),(1080,240188780329932549276225929233),(1081,139101174136884),(1082,16980385940),(1083,65289410679057909711839367),(1084,257506036793998641153001570321),(1085,594276507640359697515453489204),(1089,1540284404982276118),(1090,101166412242996),(1091,84628017399257081986621460),(1092,34155733495845923638968337),(1094,8892362075606086615093),(1095,14765596868),(1102,15089828501747556081668),(1106,101166076862516),(1107,69824827285535),(1118,479136350120297425260026517543042636890116),(1119,1860056472474886199),(1123,1135008819244761112),(1125,572004986129932319),(1127,140754468184116),(1128,12987070831177568067609),(1129,702645110525304853),(1130,13208440776058035019846),(1131,77380587588826834210062496),(1132,139103322177732),(1135,103366442254388),(1141,55616491349508640773226512),(1149,14905541226988472623148),(1156,7969894260934412754996),(1161,1860056472676524126),(1166,12987016787982040014877),(1171,6004316231099598000573751083728900),(1173,16980385980),(1175,4685909894467307167773),(1179,438269161471225461044219682833),(1180,15101173961),(1181,4058752127208505663561),(1182,2892057),(1185,28412966809682178847457288),(1186,1085473624411111560),(1187,28412966809682178847457300),(1188,10920940888539839766533),(1189,3383639),(1190,240188780329932554224498057238),(1191,864795044049289269),(1193,3383607),(1195,96718677764131256136867865),(1196,2287643980713353723924),(1199,864776896871931929),(1202,1720444884228038718),(1203,38388006751547118584045593),(1204,12618036865012607426579),(1205,38386973855493774786355225),(1208,3383679),(1210,7969880750134792495237),(1211,9445872504553489522904),(1214,101709120864280),(1215,141304223498304),(1216,141295566454848),(1217,139104395731101),(1219,65289115531152180200521864),(1220,13208440776058034905161),(1221,10537312308),(1222,14563213336),(1224,101166009712692),(1225,3579078225696647258134),(1226,257509664014224383754369138696),(1227,8357145066439554520052684552347670),(1228,141295700901952),(1230,1153060609002873052),(1231,869283249036984350),(1232,139102986444852),(1233,29319919505397767626555414),(1234,4685968444013859799072),(1235,38387564200849228897583136),(1236,11879637126),(1238,8560320693276646097032),(1239,1139543212447015108),(1241,3579091739247999762464),(1242,1020090702294815356998461366294),(1243,1445708813008764960),(1246,11363487112520941248532),(1247,1720444882952658999),(1248,139100570230836),(1249,1153049061445804084),(1250,1139514613868970012),(1251,4685909891719199383577),(1252,2629943),(1254,1026930676471988276),(1255,140753663238328),(1256,833251703238492188),(1257,14563328072),(1259,972890232944042132),(1260,138553028739144),(1265,139104328851662),(1266,34155954825249611298553864),(1267,2398355975300804952081),(1268,9445872495205224349748),(1269,1080948033208582196),(1270,1855536379099480096),(1272,103366442246196),(1273,9445872497402972487732),(1276,1153060607593242676),(1277,127558717841460),(1278,139102717714580),(1279,92919672545332),(1280,8560262140434176327816),(1281,3416373),(1284,13154590772),(1285,9335083947120890716324),(1286,1135012671898640540),(1287,109958679560256),(1289,725163654659670032),(1291,851272699623800885),(1292,3383655),(1293,11363433064927097757716),(1294,16912269365),(1295,12416524340),(1296,118760410341428),(1298,194070111248406),(1302,108202919607636518030991401),(1304,120960775856180),(1305,582582189664245382157008212443590100779037),(1307,125354527137816),(1308,101708449873944),(1309,138548666081304),(1311,1396185707835744294),(1313,131956228079773),(1314,38387453349227657217417241),(1316,127558718398628),(1317,125354526547992),(1318,12987016787982039588881),(1319,633901471333153050184327233708),(1320,3449161),(1321,257520848090887012944982867976),(1322,257520848017045989606123896840),(1323,257520848090832965900962103304),(1325,900803498021822473),(1328,10957874947021486030896),(1329,1540300898059345987),(1330,11806488200064608370720),(1334,129757943210053),(1337,572008834085085222),(1339,1589806406750928928),(1340,29319919527907518889558048),(1344,3800421130838347161622),(1345,3468379737511575207961),(1349,257515709381291302889053274120),(1350,567493688914419737),(1352,77378373745326614956466321),(1353,34156213156237184156049425),(1354,1787965337157812228),(1356,1139516821281816738),(1358,9445818460804647608401),(1361,15301845046),(1362,279803768023161519357078741012),(1363,139103321694310),(1364,279803768724151304956923813910),(1365,60450940024156627608608793),(1367,648587622084124745),(1369,279807093712985204193264795680),(1370,141295700902000),(1375,900799097895395409),(1377,1616862092596879415),(1379,29319845686869884097691656),(1380,18740379517029239962648584),(1381,257506036793998641153001570312),(1385,11806479192865823260701),(1387,10330424401798990340103),(1389,19647332235236435579535368),(1390,19647258394216945212899348),(1391,19647332181193240051105812),(1393,7969930299079226695813),(1394,86867257270295),(1395,8215069157966257656968425051930630),(1396,10330505473189352775685),(1397,314466089639660982975106039816),(1398,15301263413),(1399,72543518999067345888092272),(1400,125357210992693),(1402,15200680120022714261529),(1405,19647258394216945212899336),(1406,180758892994059742028757147670),(1407,10330505466592283009046),(1408,8215069155850157857294708054753286),(1411,257515709381291294091886379016),(1413,138553766936629),(1414,4686035998006323879967),(1416,716158662482231443),(1419,139103322177684),(1421,9335137999664684073136),(1424,534845713462633787400818851856),(1425,68009493773195773224362132),(1428,16912465973),(1432,13614165527149926465544),(1436,279796513545776008663348224020),(1437,89464347903039054343880729),(1439,103367843513964111937658905),(1445,1540282755446136851),(1446,239480747976776573400703100599740962307555846994993174),(1447,119688342114800850189107244),(1448,9445872497404113436834),(1450,38386604753960420403027993),(1452,314470321470415540720478142508),(1454,1013429776953188487),(1455,38386973832963681350451225),(1460,314470925970277389024216006687),(1461,9445746394416463552672),(1464,111225344855152482161532969),(1465,77380144799411771631329440),(1467,9445746396616224022561),(1471,972878685320454277),(1474,14905446628856175190060),(1475,5192853998051396058759534239539254),(1477,140754468741308),(1480,1153060609002873020),(1481,1080973869248733255),(1484,1080943083862237225),(1485,1080950779504418839),(1486,10330361346456203501573),(1489,1445725306757038142),(1490,2576145825245690521095919175467039),(1493,139102717714585),(1496,38386604799000266108305439),(1500,1080943082251624489),(1505,132506252288184),(1506,1134992872366907446),(1507,1134992874849968189),(1508,9298059818841827450941),(1509,15369576596),(1513,1720444882482872351),(1516,9445872508401713119448),(1518,1153060597123170332),(1519,106389641527147772022104089),(1523,14647012062339038109700),(1524,18777455051249496808386898365258080264),(1525,633895424932924320242417828000),(1526,1720444883154198590),(1527,123314603042287727034376258),(1529,14942159953224739758086),(1530,11806425149670160670752),(1533,119688342092277903713206338),(1535,1396149973036507155),(1537,13208337187766832390185),(1543,139102718107849),(1545,1396172513025007638),(1546,9445818456959444811977),(1547,1540282755445891091),(1550,711652309847171095),(1553,210015244132399),(1555,132504641609912),(1556,65803925514002631188525785215066701853),(1557,168797668150216573936684183442075429158916),(1558,210015244607582),(1561,108312969494662),(1562,8818588621107931717828),(1563,1067478469435760772),(1565,1396163716931960851),(1567,2292169806059659504054935750869000),(1568,72845418376549429549342860),(1572,257520848090832965900827885576),(1575,4685896368825488080928),(1578,38387453479834795660148768),(1579,227053312335894),(1580,12987070831177568362525),(1581,257515709381282286892631638024),(1582,99135754586070623149301765),(1585,210022760964190),(1587,4685909874125201203225),(1588,1026939475719258244),(1591,1396185707835744278),(1593,119860593524838),(1594,122408425186410819356295234),(1597,77378373745326615895974033),(1605,15301845094),(1607,1026900988382969981),(1608,1134987379439861861),(1609,1860056469454905366),(1611,72846340893919642727358599),(1613,495214402909391050617557360665),(1614,255035295425001063863829135382),(1617,7969822190145161560087),(1618,15301853309),(1621,12987449133546267705376),(1628,1396172513696210991),(1632,12986944728737324965905),(1633,12986944728737324933137),(1635,7969898764533436194949),(1637,7969822190145161576595),(1638,14966907014),(1649,7969822189595405721735),(1650,14093884491596093440062),(1651,115457101755155197662339103),(1652,279807698175895011505704534033),(1656,138553498312800),(1657,3914965622816431377181330203943047),(1658,33249297426092078395867158),(1660,8301904129062719357064),(1666,1544804498760589406),(1668,4612122917624860639254),(1670,38386604821521011883319304),(1671,1540278906014588953),(1672,11806208975238779346969),(1674,13826056343),(1677,139104396026076),(1679,11437553330685045162015),(1682,84628017354219986402648089),(1685,981897982155882520),(1686,2398355985748178763798),(1697,1860034479021023257),(1702,10330568523584068886553),(1704,11437553330685716389913),(1707,6789194545579406041221),(1710,1085469776657326242),(1711,140754468479133),(1715,13154590867),(1717,1139543212447015076),(1719,3468379737512246435871),(1721,139102986444988),(1722,16980123805),(1725,12618144956902162227225),(1726,626464157218677831915835392145),(1727,10603995231),(1728,8264857501485405077600),(1734,131955958874136),(1736,8276094660117651752209828521984032),(1740,9298059812248247607377),(1743,31133566520765789206003734),(1745,255041944922882352690147565590),(1746,38387564200851427920691238),(1747,31133418915280303409061913),(1748,14093884489946423287870),(1756,1337638912679927846),(1758,170982581846078),(1760,140754468831457),(1762,119687567288493311217205314),(1771,15089914069593136472110),(1772,1860043277261791305),(1773,1445712111543705673),(1774,279807698175895012607363776544),(1776,1139543212245196964),(1777,716156463525953590),(1778,1085495068646375608),(1783,1139543212446908600),(1784,1139543211372904617),(1785,34155954870289456265691158),(1790,1000352269977598010409147957277),(1791,77380587521269540660175005),(1795,5192923325412830493877463313285279),(1797,8560262138234817020038),(1800,4685968447862754230310),(1803,4685981958111478079561),(1805,131954817966121),(1808,1153047413185323177),(1810,111225344864159682556985361),(1811,11806425167262682431505),(1812,62569327548896197049720968),(1813,4169401061503622692881),(1814,111225344864155832655675433),(1815,9445746397715199426713),(1816,128099816112182),(1818,128452537793668148296753200),(1820,1139543209761308724),(1823,8264843959344669401113),(1826,314467903397401870129397424169),(1827,77380144799410672119701663),(1828,77379554481080115649912991),(1831,38387564200847577482453033),(1832,69826572574774),(1834,15301525557),(1837,1153054009248383129),(1841,131948442361897),(1846,38387564200843729393082399),(1851,702645111263600673),(1853,534845713462660811748839292982),(1858,15089945617330784911409),(1860,77380587521267891392741535),(1862,125359358738485),(1864,3468379716618840883220),(1865,15301853237),(1866,3468379716618840866835),(1869,140754468700221),(1870,4649043425170081259545),(1873,139102717714579),(1877,1026900988382969909),(1878,1139543212447015129),(1879,4685909894469454659606),(1880,110514139480117),(1881,8227639687635905200148),(1882,15237582615368918556697),(1884,14905446628856040898589),(1885,1860056471602651158),(1887,38386973832945537395114004),(1889,125908712800453),(1890,125354794983452),(1891,3468379739159299039239),(1892,139104396026081),(1894,10330505479785952755729),(1900,139102919524548),(1905,702591232240721941),(1906,29319919505384022590332953),(1907,1589827299619561545),(1908,1265568126448885833),(1910,15301656629),(1911,70125113957525223174881425),(1914,139104395534489),(1917,3800421132487614603286),(1922,84628017435291377369079833),(1923,1445712109395959849),(1924,38387564200847577683779625),(1926,10330505459994743455761),(1927,71939277558301698305409158),(1928,2109586024527819312467904303407112),(1931,31435871731111196889522201),(1943,3800421132487614603289),(1945,702645111599407137),(1947,12986944719391476154397),(1948,11806488200064071442464),(1949,139101711081625),(1951,515044718533180521813973803150),(1953,168797668150216573936684183444274720972806),(1954,900767759061950487),(1957,1000352269977598010409483690016),(1958,12987016787980898795549),(1960,981899631221940350),(1961,15237582624166085664855),(1964,8855410047812887969936),(1965,8276094662233603991441753449431069),(1966,14093884491596093415511),(1967,435580207154399965940830382033066233430045),(1970,15089733919008555704326),(1971,3837386685925652897799),(1972,4685765761687045275670),(1976,2150098845719558013830939430526982),(1977,8560262142083443753095),(1982,72542928739268188256788544),(1985,38387564200831634563891241),(1988,7464481374806913532116191987441712),(1990,279805582297442755326731616278),(1995,1335350),(1998,15369576611),(1999,403612583543771843819116961817),(2002,1335320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743003 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec4ce8e550015 0x1c2c0cf89008593 0x234c3f483151406 0x2c09982c90a66) (w 0x224c13088f30426 0x119c6f8400b8172 0x2440058de111ea 0x378472a4133818e)) (q (w 0x84e06380910016 0x133c1098a1f0645 0x2c06380910266 0x9bc125875c8267) (w 0x27e44f98d5d110a 0x19ec4198a1f0902 0x2c0998e550b9a 0x4cc4ce80c70122))) (q (q (w 0x19ec334400b8cf6 0x1ecc03486f4818f 0x58c44941338122 0x22ac06385010427) (w 0x31e05c87c50016 0x224c267816310e5 0x2e43e2817d1be2 0x5f6063800b1156)) (q (w 0x198c46983110265 0x4bc33d83570a02 0x31c30e800b1156 0x23cc3f481cd02fa) (w 0x4be05c87c504c2 0x187405c80f50f89 0x3d415589e881eb 0x22ac480867b025e)))) (q (q (q (w 0x31c299817d0016 0xbc40f583cc8017 0x2e410987c4818f 0x4be6b9850101eb) (w 0x4ce05c81630f89 0x20246bf83a707c1 0x1e7c1728ce882c7 0x240430281630e46)) (q (w 0x2442d988330266 0x19fc47b800b11fa 0x1fa447981cd0d2a 0x142405c87c51aea) (w 0x4be4498281025e 0x4e42ce8e350d85 0x16cc0348aa51672 0x2402099c1d905c6))) (q (q (w 0x22ac44981638456 0x4be0058091025e 0x186c0bec229063d 0x140452288aa8427) (w 0x2404449860506ae 0x23f447b89c10fd2 0x1f140978a1f0016 0x287c00582130172)) (q (w 0xe744494213825e 0x18146de832e8457 0x240411588f711fa 0x19fc455800b1126) (w 0x27c42b542618426 0x8dc1fb8d5708ea 0x168446a82d10f3e 0x1c4c3a78a650ace))))) (q (q (q (q (w 0x76430287850efe 0x5f2140c8fd0b56 0xa04339417d943e 0x1f141158a1f0c0a) (w 0x237c47e88f70172 0x4140db817d11ea 0x2e43e2889304c2 0x4bc50f89010016)) (q (w 0x19f4479867f1156 0xe74179417d8426 0x1fa405c87c511ee 0x22ac0be835706f6) (w 0x23f448082130cfe 0x224a0bec8930016 0x3d40be421384a6 0x23dc0c2889281eb))) (q (q (w 0xb44777879e830b 0xe740ec8a651c4e 0x8ac45f87088457 0x23843028165046e) (w 0xfac0ab84d482cb 0x6140ec86490b36 0x23cc0b285ab11ea 0x22ac47085d10136)) (q (w 0x4bc480817d01ea 0x23f447b80b90f8a 0x22ac0c2864b0016 0x23f4480817d01ea) (w 0x224a097c8930016 0x5f447c88c101ba 0x240407a88ab025e 0x1f1400588fd11ee)))) (q (q (q (w 0x3d409782130172 0x2c47e890102fa 0x2e47b80b90f8a 0x24206ec2770121) (w 0x2afc1e040f58452 0x55e34181bc825f 0x1fcc409892f1265 0x1cc2b54165913e)) (q (w 0x61607f88de82fb 0x242c3f9851302c9 0x6f611f8b6882cb 0x243c40588a71129) (w 0x197c09342138172 0x4ea114c4f901fe 0x4ee07f82290ee2 0x53c09d865f0ad5))) (q (q (w 0x804591804306ba 0x3cfa09dc4f901fe 0x13640a58ec3095a 0x12c437e88a50462) (w 0xd0c17885e30596 0xd0414181270022 0x53c02181850672 0xf320a5c20101fe)) (q (w 0x21ec41283090352 0x80407f814f0296 0x10c047414b89de 0x3fc67c84ef0efa) (w 0x4ec0a581a98402 0x6a609d81a88297 0x10ac2b980230179 0x1bf403c8c690716)))))) (q (q (q (q (q (w 0x96c0d48cf909de 0x3fc0a583c30d1a 0x61419c83410506 0x5f2011c13b0402) (w 0x33e427789090efa 0x8c09d868d01fe 0x49e484812680f3 0xd04107825f024a)) (q (w 0x1ad45f583428297 0x49e07f812682fb 0xf3409389ff051d 0x53c0a5817d04d6) (w 0xd0407f804302aa 0x4ec01180790402 0x240a011c4ef030a 0x16cc0de4079809e))) (q (q (w 0x8c0b68840824f 0x52e01182128277 0x22420bec02302d9 0x386c47588e7037a) (w 0x127452941a98c3a 0xf6c01380af0352 0x28844528e1b011e 0x11bc02985090cbe)) (q (w 0x10c0aa852909ae 0x3fc0b684f50122 0x2e40a58d7f078a 0x61409d80230c3a) (w 0x2bc3448164815f 0x614280806d0506 0x23a011c13b0046 0x21ec02181550efa)))) (q (q (q (w 0xf1407f84f5091a 0x4ec3448023030a 0x79c43b402382fa 0x1ce03980908087) (w 0x242011c0f90045 0x8fc545408f9df6 0x3fe3228022815f 0x23bc09dc04f122e)) (q (w 0x2e434489311c2e 0x52e49a87c11242 0x385c49885bf1615 0x52c230813b11de) (w 0x8c49087c1126a 0x4bc20c413b8172 0x261c577871900a6 0x15040828b9b1bb2))) (q (q (w 0x2e4c48589331df6 0x2e41a38819123e 0x20840a9414b89ea 0xcc40f386ff020a) (w 0x23a4403823d1876 0x150470b86d90a92 0xe9c11f80cd1ea6 0x596011860509ca)) (q (w 0x286417887611f11 0xf2c51682d106e6 0x238c4cf83fd079a 0x13941c983a702ca) (w 0x13d40948fa50c0a 0x2e423885bf0296 0x19fc23085a90122 0x5961a383b10276))))) (q (q (q (q (w 0x3a41478171035d 0x381c0a7838306e6 0x41408b881703ce 0x23c42fc829b011e) (w 0x4a47d28165004e 0x11c44bb8bab068e 0x19fc23084f50172 0x282c26a408f8276)) (q (w 0x7440338c4907b6 0x285c14780c70f4a 0x381c5bf838306e6 0x1274453880f03ce) (w 0x241447387ef0a82 0x16fc0a5808f1246 0x3e94011809108e2 0xd1c1d880b90252))) (q (q (w 0x11842d484f51756 0xfd2047c13b0cfe 0xbdc0fa414b92ea 0x33ca0b2c6630bfa) (w 0xe0c1b98a99046a 0x3dc2f881650cce 0x278c297814b09b2 0x3bd41048e2117b2)) (q (w 0x4a47d283470046 0x52e09d867f09ea 0x22540b2ce171131 0x16fc44888a3113e) (w 0x2e40a58471011e 0x19fc23083470762 0x3fc44b408f8276 0xae207fc08f009e)))) (q (q (q (w 0x123c2b0873d1226 0x7f46bf843104ba 0x15ac03a8043080e 0x11845d580231ace) (w 0x2f4206881907c6 0x2f6428480fd181e 0x23c27a8c27009e 0x10e09d867f068e)) (q (w 0xcc46bf85491d25 0x5440aa810503ce 0x118402184d30852 0x13c5ec840d1032) (w 0x8fc01184f5184e 0x23c0b9809101fe 0x3a3409d867f068e 0x23c02783b10046))) (q (q (w 0x23c0278eed068e 0x13c44840438046 0x3cc14b408f912e 0x8c321804281fb) (w 0x147426980ea8087 0x3fe139809081d7 0xeec1cb82d90dd5 0x4ee79c8dd7076a)) (q (w 0x1f5a0a5c1d915f9 0x1f1a0b6c1d3038e 0x1e820b8ce771c7e 0x1f1a0b9c78703b2) (w 0x1e9a0bec1d503b6 0x170c4d741858a9a 0x1ca4797883e8353 0x1f620d7c3d70122))))))) (q (q (q (q (q (q (w 0x180c232863d05a2 0x1e144df86730a72 0xccc4a987070e12 0x209c11f873b073a) (w 0x1a1c01585cb0ede 0x44c0d7840d097a 0x24441b856b0eba 0x28c3b441af87ae)) (q (w 0x32440148f96837b 0x1c9c1eb83e50e52 0x190c16e41d587e2 0x7d60d7882283cf) (w 0xf5a100c5bf0ad5 0x79c0de872d03ea 0x15ac1eb82111866 0x3e940de872d0402))) (q (q (w 0x103401541e787ae 0x75441b81e707ea 0x19a418c8b1683cf 0x2f0c2e5809b0566) (w 0x323c42586810a4a 0x15ac1fa840d09d6 0x79c2ea812903aa 0xadc0d741d587ae)) (q (w 0x16fc6b5872d0ed2 0x1754619856b0522 0x13b40ea83d703ce 0x17543228770835f) (w 0x75639383d70f6a 0x79e20688370055 0xf5c0f38f9f104d 0x1d740d7877503aa)))) (q (q (q (w 0x1dbc7978f9683cf 0x1ca40ea875d07ae 0x1b5c42741e783ce 0x14c4a288270ed2) (w 0x1d740d787751866 0x79c048856b03aa 0x330a0fac3d70ede 0xc1c38e878f0e86)) (q (w 0xfd41fe8459082e 0x75414283db0e52 0x79c048856b0b9a 0x15040fa83d70ede) (w 0x79e3ae81af0eea 0xac3b486d7104d 0x20dc0f3840d03eb 0x7543ae81af0eea))) (q (q (w 0xf5c42783d70ede 0x1dbc2d681f483cf 0x1c9c0d78775106e 0x79c42781d50eba) (w 0xd1435a41d587ae 0x1dbc36b875c83cf 0x2440f388271f2e 0x1ca47d2876f0b6a)) (q (w 0x6bc3ba83d71f3a 0xf5c42781d50b52 0x16fc6b585c8835f 0x7d62b58c3303aa) (w 0x264434484d10cb1 0x8fc048420184fe 0x80450f876901f6 0x1d741fe8fa5035e))))) (q (q (q (q (w 0x15ac2df8c331ad6 0xf5c7ce87290ede 0x1dd20d7c1f503aa 0x23643b4850912d6) (w 0x11c4278873b09aa 0x209c0d780e30eba 0x26a0eac72d0baa 0x1cec36b87750052)) (q (w 0x7543ae876f0ed2 0x6bc07185d5104e 0x17340f3409b8e5a 0xf20eac09b0ad6) (w 0x38c393840d08e2 0x6f43ba8091035e 0x1ed201ec8370056 0x1cb40ea803d0086))) (q (q (w 0x260c2b5403d8136 0x44c3b4409b8e5a 0x14242a083fd085a 0x1cec0d784db0eba) (w 0x110c224802b18e6 0x73441b803d087a 0x6f43ba809b002a 0xaac6f840158e5a)) (q (w 0xc3c5c8875d08e2 0x26c00a81030a02 0x20dc094802b081a 0x562b5872d0d06) (w 0x110c00a80431a55 0x5601e843d0892 0x6bc2b581a91119 0x6bc504872d1d56)))) (q (q (q (w 0x1da436b873a8137 0x5439584ed0eea 0x1124639809b0ee6 0x38e01e843d0886) (w 0x16643b4896b0e75 0x6bc07184d50a12 0x26c3b980150e56 0x1d7401e84430e5a)) (q (w 0xf62e78090802b 0x5ca04dc4bd031d 0x77c16040e382fa 0x4fe0a1813e8207) (w 0x233a0a1c4eb16d5 0x16b449d41738caa 0x63e1ce87fe82fb 0xb120d4c53f05e9))) (q (q (w 0x37c00d41bd8386 0x70e25188888037 0x9205bc4c3016d 0x86405840258cc6) (w 0x7560ef83e88163 0x19640f3c3490121 0x8062e6809083eb 0x242104c2f70121)) (q (w 0xbec048420f85f2 0x60e0c180908423 0x242109c2eb0121 0xc1404842298606) (w 0x8f62e380908457 0x242129c5d10121 0xd14048425b8b86 0x97e19b809084bb)))))) (q (q (q (q (q (w 0x242130c3070121 0xbb4048426b85de 0x9a6134809084e7 0x242042c0850121) (w 0x22c04840898112 0x1fe03f80908117 0x24203dc07b0121 0x1dc048406f80de)) (q (w 0x89e113809080ef 0x242125c24b0121 0x20c0484225844a 0x9de50f80908107) (w 0x242137c26f0121 0x9d4048426d84da 0x246138809084eb 0x8ba118c24f0461))) (q (q (w 0x93c2e9422f849e 0x236127808c84e3 0x165a127c24f0695 0x190c00a427f81ea) (w 0x165c154822e8503 0x13c45442858b26 0x13d46f24297915e 0x9fe12d827e8537)) (q (w 0xa6e0f382010535 0x196c0d7856b0ed6 0x3e94224843d002a 0xa1475542ab8252) (w 0xa1615581af0446 0xa1432c86870ed5 0x5432d81af0ad6 0x4a47d28449087a)))) (q (q (q (w 0x16fc647428589ea 0xa1600a856b050a 0x10bc0468ccd016d 0x13dc13b8437186a) (w 0x6bc2e58bc3097a 0x15ac3438281050a 0x293c154826e811b 0x367c30182370c6e)) (q (w 0x8ac01586890626 0x1cec36b85410e56 0x80413b827f0e4e 0x196c0d7856b106e) (w 0x44c3b78281002a 0x1cea00ac2850ee6 0x3cbc015872b138e 0xa143b98837002a))) (q (q (w 0x9dc32c40158ede 0x2343948f2f0402 0x543ba84ed0d0e 0xa0414287730ad6) (w 0x563ae87690ede 0x2363e580431161 0x10d205bc67b0cd9 0x48a0d7c08b007a)) (q (w 0x2cec12c82410042 0xff439886dd12d2 0x48e52885ed00d2 0x10606280410181) (w 0x306090811f0029 0x32e406883950161 0x254c36f832d1876 0x2c611f86f30dee))))) (q (q (q (q (w 0xfac2e2882b008d 0x3e4225865884ff 0x8040fa42a98446 0xb4413a42ab8cf6) (w 0xace07a883c84eb 0x327215bc6610715 0x1a3c32c42b985c6 0x26243028ac28583)) (q (w 0x10c456890f058b 0xb2648288e3112a 0xb2448582ab19e1 0xb1448542c99206) (w 0x190c48682ab121e 0x225402188ad120a 0xacc16442c591c6 0x26a407f42c5858a))) (q (q (w 0x84406e42c981ba 0xb1627a82c48423 0x198467842cb809e 0x240c322841f0716) (w 0x94c0fa81e70596 0x73a162c2c509fa 0xaec0f287a11e0e 0x73e405839d02a6)) (q (w 0xfbc0188e8d0645 0x48408f8e0b1866 0x229c40581cf1b02 0x22b4482890f112a) (w 0xc627e82c50086 0x172c48585e7121d 0x240c1628043115a 0xc444a89050b8a)))) (q (q (q (w 0x191407386148063 0x360403c84fd0b0a 0x5448788a71016 0xc403a8081112a) (w 0x88c32280788063 0xe7438b40318062 0x225448283fd0b6a 0xb1401888e3121e)) (q (w 0x472018c043115a 0x1844339407580de 0x8644ca4079873e 0x23ec3e7408180ba) (w 0x4b40b440e785c6 0x1b7c362870b04b2 0x26f437b86f91406 0x20434d80e7042a))) (q (q (w 0x372040c2e30b66 0x92c02281790306 0x36c6af87f681cf 0x3c0098014823b) (w 0x3cbc45040098012 0x39c137400f9242 0x39e03580088027 0x48614585510011)) (q (w 0x16042bf85170135 0x8942ca412d89d6 0x1fc14041798bf6 0xc4479407380e6) (w 0x8967428438839f 0x30c04a80a50179 0x2a400440418082 0x1c0068014812b)))))))) (q (q (q (q (q (q (q (w 0x3b2401440078022 0x460c18210801b 0x29640a81c10fa5 0x2a6114808901b9) (w 0x131205ec1cd1e99 0x31405d82af08ba 0x73c3e340bb8126 0x55408f8072818b)) (q (w 0x4ac3698926823f 0x1eea083c949020e 0x15aa0c1c88b0046 0x2203dc06f00f6) (w 0x96c04841c18a3a 0x190c3fa421181ea 0x3de07b828484b3 0xa0601e808b0e8d))) (q (q (w 0x5b43f081bb1005 0x11e404a80c28377 0x12bc004409583be 0xa161308479012a) (w 0xa12157c1bf1141 0x1d54236428583be 0xad415642bb8e92 0x1cf44b88670855b)) (q (w 0xad624885450ac6 0xb161b186bb033d 0xb2e3f780f30f95 0x5a2166c4250fa9) (w 0x24120b4c7130d8e 0xbc05d42d7954e 0x1d40af807b002a 0x9f40ef8d7d032a)))) (q (q (q (w 0x1c049820f071a 0x12b425c8008805f 0x17a41d088008177 0x1f7a0afc2e31f06) (w 0x135a0cac7f3032e 0x75c43840cb8196 0x97432c420f893e 0xb76344820104fb)) (q (w 0xbae02c8be7026d 0xbb6298851f0011 0xeaa147c007051d 0x1c1c342ef800e) (w 0xbce003834285e3 0x2a4217ac0070701 0x1c09242f7800e 0xbe60038a98824b))) (q (q (w 0x1c6a17dc0070add 0x1c5a842ff800e 0xc16003860a8607 0x35f2183c00706f1) (w 0x1c0d84309800e 0xee003803a8363 0x132a0abc00702ad 0x1c3914311800e)) (q (w 0xa8e00382a28637 0x92023c007008d 0x1c0634025800e 0x9fe003827e818f) (w 0x38b2003c0070025 0x16f4302823f1662 0xc8614783ca8027 0xcae03382e50025))))) (q (q (q (q (w 0x54c0a780e500e5 0x54e32285d681cb 0xbbc0f082090641 0x8ec61182568413) (w 0xcb6051824e8643 0x3892197c363033d 0x3a4a19bc7970b46 0x2d406e433d832e)) (q (w 0x1d643f740b584de 0x152c05f433f901e 0x48c3b243418806 0x158a1a1c2e307a6) (w 0x12544f643459dce 0x1aa41dd41918322 0x207c49e8cc2868f 0x1647738c288693))) (q (q (w 0x7642a08ee90272 0xd2e6d1810901b6 0x1ce421c8f650281 0x5a439b434d892e) (w 0x295c084834d10ce 0xff42a08ec71286 0x76403485b50352 0x23ec30882d482d3)) (q (w 0x16c54a869b0dce 0x3d944418d9080b7 0x91c202894b0e92 0x4dc4a186bd0d8e) (w 0x15602a805a848f 0xbbc104821305e9 0xf3410982f880b7 0x16d452b42098796)))) (q (q (q (w 0x26dc19742d587fa 0x150416242ef83a6 0x76c53b829485eb 0xd361ce8c4e85f3) (w 0xd3e2a08ddb0a05 0xb5207bc0e901ed 0x10e2033c067093e 0x4ec79b86b70936)) (q (w 0x4ee0e987090e7a 0x19a1aac5330611 0x14340bf435d83b6 0x1b5418a821f02ba) (w 0x1b9c06f86450036 0xe641ca82df0d36 0xeec5a583ff0d92 0x1b344a58f4b0a06))) (q (q (w 0x1cfc39e87130df6 0x74c24e85630e92 0x34430b401b86c6 0x1a6435c875b042a) (w 0x1d9c3a28e2d1e6e 0x85c1a389530dba 0x1c24386870f0e22 0x2fd432282e30b7a)) (q (w 0x3461b181d3093a 0x5760e985131365 0x5fe67180f702a9 0x3dc039804b04d9) (w 0xff4057404b81d2 0x6e40c340af8b6a 0x3de70b893481d3 0x23fc49889d91242)))))) (q (q (q (q (q (w 0x19425089e4830f 0x394444f416182c2 0x2340898898842b 0xb7e6928898843f) (w 0x385c3f34315811a 0xd963f987ef0fee 0x242c47181611209 0x349444f4161818a)) (q (w 0x3d143e143718fa2 0xdc41bcce171d76 0x1d2439e86c7062a 0x1e7218ac5410ac6) (w 0x1e943d687a11c2e 0x42a1b8c79f0f52 0x23444c880f01b6 0x227c5aa88128217))) (q (q (w 0x2244163880686f7 0xdee1bd8e170c0a 0xdec3e88e170f85 0x2b94143410b8216) (w 0x248c49988f1102e 0x42e1b2810b0faa 0x1fac44a8b551015 0x2c08580c5121e)) (q (w 0x22441a588988217 0x150406682c51136 0xb1417a87ba858b 0x44c6d1437b9efa) (w 0x23c445d88a306fb 0xd941bd87d51246 0xe06016889486f7 0x238c48788ad120a)))) (q (q (q (w 0xdee005837b018a 0x42c18a81eb025d 0xebc0058365036a 0xff42d88f10862b) (w 0x1eb4451812f00ca 0x1f54491893311e2 0xebc085831503d6 0x42e1bd800b036a)) (q (w 0x202c0f5816106e1 0x243c48587a70a9a 0xdec005890511c6 0x146c498410b8216) (w 0x58659488350c86 0xdc2085c10b06fe 0x385c19f81e50386 0x10c7be83630a82))) (q (q (w 0x42c05c803106ca 0xdc47738294862b 0xc5448f881303ca 0x10c7be87590a82) (w 0x42c05c803106ca 0x4bc1778890862b 0x1d6418a880703ca 0xd9402185411efa)) (q (w 0x4be08580b90062 0x177c48c823d0b29 0xd1c32280d1062b 0x70c173853b0a7e) (w 0x7e440b81e506e2 0x127449680cd036a 0x24cc2d880b90062 0x22ec1b1892311e2))))) (q (q (q (q (w 0xd9401388a30086 0x42c09780b90062 0x1d2436382de8217 0x385c24e87cb0ac6) (w 0x227a097c00b0a82 0x1f445c980db040a 0x2c2a0812f123e 0x7343bc8f32825f)) (q (w 0x4be0058365025e 0xde444886bd1a49 0x239c47687c3039a 0x4be0058365025e) (w 0x256412e83930411 0x228c33f8f2f0226 0x36c478810b06f6 0x248c1b287d5039a))) (q (q (w 0x3492097c00b025e 0xff444a82df8cde 0x2c48288e3018a 0xbdc1c1828e86f3) (w 0x2252104c25d0412 0x1e84104837b9e5e 0x72c0e488ad12fe 0x1e9c2a6880b06f2)) (q (w 0x238c48789050fd6 0x2c09780c51216 0xdfc0b0812f8216 0xbbc44c412f825e) (w 0x2e42a08e17093a 0x58417a889e82c3 0x58605c80431efa 0xd8c1a386450629)))) (q (q (q (w 0xb9c0258b2085df 0x3440f382ef05a2 0x24b4066853b0a7e 0x16c424e80431176) (w 0x6a025c4f51246 0x3340fc804b0c0e 0x10c45d8363125a 0x58449980271146)) (q (w 0x22ea00dc0b906ca 0xbd405c404b9efa 0x74c00d88f11122 0x2e41b280430096) (w 0x42c09780b90062 0x79c27a817e8037 0x42e0f280d1810a 0x9f2097c00b1069))) (q (q (w 0x94c7af88bb1332 0x1c443a48c131e9a 0x1af436286c712a6 0x248c06681131a4a) (w 0x58627888a3125a 0x5843ea804f1d25 0x14ec29f85411266 0x5fe607833a82c3)) (q (w 0x142432280ad112d 0x228c44c8605134a 0x13c77641f99dca 0x191414b42e78f96) (w 0x196433f87bd05df 0x94c206898d12fa 0x205c08587ac862b 0x2e8c197410b8faa))))))) (q (q (q (q (q (q (w 0x70c0858605073a 0xc5617383150156 0xcbe3e680431165 0xe941d18a1b0439) (w 0x244c72786f30e7a 0x22ec02187d4843b 0x37c2708f5a8677 0x341410e873d0662)) (q (w 0xcbc19d89130a92 0x1f5206fc23f019a 0x37c0cb833d009e 0x13fc1228da481bf) (w 0x24742af86b7003e 0xa5c1a08f530e7a 0xcec32c867f0f7a 0xd7c1b6897d065e))) (q (q (w 0x37c129831506c6 0x10344c680cd05ce 0x79c12982c0843b 0x24843e980df0086) (w 0x10344c68161043a 0x1eec322808e81bf 0x7e420680df043b 0x37e00d812f02c2)) (q (w 0x24cc44f83630699 0x10340b080df08ae 0x1e5a06fc12f0036 0x19fc3de81bb01a2) (w 0x10c45c40d1836a 0x34432c41618fa6 0x222a068c25312fa 0x3441dc87bb0086)))) (q (q (q (w 0x115c19d854102c2 0x74c0e8898d011a 0x6c20680df039a 0x10c45740d1825e) (w 0x13c48b40df8f92 0x13c48841bb8fa6 0x94c0fa41d18f96 0x190c06841f989fa)) (q (w 0x9f6129827c81a3 0xa5e3f782650fed 0xa5c13e867f04b1 0xa5e3f087df09e2) (w 0x1fbc3ef86d70fed 0x86461f4297852e 0x204306869b00ba 0x16cc75f8e950222))) (q (q (w 0xa5c3f9405d8a82 0x1ebc0278ec48103 0x3443f4801b0102 0x2604278827c8103) (w 0x1af44a986431826 0x34608988ad120a 0xfdc48185c51359 0x13c42d98f170c8a)) (q (w 0x24143e089810412 0x14c3d08643115a 0x4d40da81c91016 0x44c0688d251a9a) (w 0x243a068c89501b6 0x22540898959073a 0x31447980db01a2 0x23cc3f580d102e2))))) (q (q (q (q (w 0x2040e780c51216 0x1abc401401b8036 0x229c1a8853905be 0x22ec181836f0f4e) (w 0x8f44a781790196 0x22c401483fd1256 0x4a412e88a91116 0x162c27685251302)) (q (w 0x6c2ac87c1025e 0x14e43d388a28103 0x226449583bf0afe 0x20412781811122) (w 0x162c29289810252 0x15643e0812f09da 0x28c45b40818036 0x15643e08081113e))) (q (q (w 0x8f455140818036 0x97434584ed0cb2 0x160c29181208147 0x20632180808197) (w 0x1f0402181810f75 0xee445b40d18ab2 0x51c2bf85390676 0x25f4068888b0f7a)) (q (w 0x13b4292858b10ea 0x2342ac87c11302 0x86605c87c482f3 0x6c040864302f1) (w 0x25c419489648103 0x10c3e841798c0a 0x2c1bf4297916e 0xe7449142c18ab2)))) (q (q (q (w 0x72c44c81130b1e 0x160c067812085bf 0x7b427685250afe 0x177408981b70f2a) (w 0x19f406d83631b46 0x163c1ce88f08607 0xb7c18188910226 0xb040e585590f82)) (q (w 0xb06321801b0102 0x23f4476837d113d 0xb0604082c1123e 0xb7e3e581e70b15) (w 0x1d841da8b770c41 0x18141ce84110e12 0x1eec33287d50bbe 0x13b4292858b03ce))) (q (q (w 0xb7e16f85b10cfa 0x83406780bb0991 0x203c0a38e890b06 0x2ac292858b10ea) (w 0x8643e5889909f6 0x244c40b43038cfa 0xd1c5b881b90ec2 0x14e409086650bbe)) (q (w 0x160c2bf848f019e 0x162c43a824f028e 0xd8c1d784ed0a4a 0xc0c067c2e30cfa) (w 0x15643e082df1c36 0x32c71742df86c6 0x7a4276828b0176 0x6c32182de8197)))))) (q (q (q (q (q (w 0x33a16fc2c10102 0x1f042c581e71c36 0x1f0c32188e70ab2 0xb04040801b05be) (w 0x8340658f58819f 0x2ac0a388130b06 0x227c292858b10ea 0x13ec2ac87c10cfa)) (q (w 0x86406787d10c86 0x20600d80810582 0x15643e0867d0c45 0x9f2040c0810036) (w 0x202055c4f70d16 0x6043ef40818c86 0x1fda065c04304b2 0x1f7c3f787e9005a))) (q (q (w 0x33c0bf87e6819f 0x162c33e89d10f5e 0x15643e084ed0a4a 0x1fbc0ca87f6819f) (w 0x6c06587e1019e 0x23fa00dc6430102 0x2894349400b8016 0x16c2a0880f021a)) (q (w 0x127433f825d1246 0x239c490808d1162 0x357a02dc00b120a 0x2c70b87c11302) (w 0x2046ba88ee8103 0x20406b89348103 0x12c456405b80b6 0x6c005805b0103)))) (q (q (q (w 0x14cc33f817e80b7 0x13c449088b10197 0xfac0498234819f 0x290c245888f00ea) (w 0x22405482291c52 0x1cf40f08a4d0f56 0x44c1638ebb102a 0x22843028541084e)) (q (w 0x260433f899902c2 0x33c278827d04ba 0x7f4004407584a6 0xfac57840939db2) (w 0x29343cb81d50126 0xb1c75d88030e7a 0x181445c8ea30226 0x2eac3de40a98a82))) (q (q (w 0x14cc24588bb0152 0x1d445688b91116 0x16c12984f1019e 0x248202dc00b0036) (w 0x23ba03ac01b1aea 0x2c00d8d75001e 0x385c19d40a980b6 0x2a406287c301af)) (q (w 0x204005804300ea 0x33c00d40758016 0x2a66ba801a8103 0x1f0449a82651141) (w 0x16c03a80810152 0x32c0b0405b8016 0x1d4278801b00b6 0x1d40568af080b7))))) (q (q (q (q (w 0x16c00d88b90a66 0x22dc6ba893080b7 0x1a6a02dc01b00b6 0x252c13c8c1715d2) (w 0x1d2439e87130d8e 0x7642a08ec70ac6 0x246c4668923093a 0x2063a9889880eb)) (q (w 0x204054c1bf0f95 0x2242040c9051242 0x238a065c6d71c2e 0x32e04080cb0702) (w 0x8f418382730121 0xe4c0d8845e819f 0x10744ac80410142 0x9a432b84d701a6))) (q (q (w 0xbe299802f03be 0x242020c273060d 0x14cc020826d005e 0xc240698032805f) (w 0x44c0ec853304e6 0x9b432980908067 0x14841b8802f0066 0x14e4013805300ca)) (q (w 0x3e345838817046e 0x32c089847301f6 0x2042d883fd03b2 0x127400d800b00b6) (w 0x2c00d80cb1146 0x6c06588f100b6 0x32c487805b0016 0xbe005801b00b6)))) (q (q (q (w 0x204019c0f711dd 0x1f0400d800b00b6 0x5d40bd402f805e 0x1b1c02a8b008083) (w 0x1d241b083590c1a 0x1560ec8a4d0386 0x1e540818eb10125 0x226c020810900aa)) (q (w 0xdc06686d70a82 0x94c14f403783b2 0x226c572804080ab 0x76402a86d7006e) (w 0x13c4299848b019a 0x1062548008806f 0xfdc3d084351402 0x1cd43848d0f0ace))) (q (q (w 0x14e438289530a42 0x39b43148d511016 0x1dc01b890f112a 0x94c00585330916) (w 0x2b4585403789e2 0x111c2478f7280ab 0xfac5e580d3083a 0x142458580a189e2)) (q (w 0x22840ec811300aa 0xbc12980370f82 0x6c005805b0102 0x7740398154805f) (w 0x205c0f384f501de 0x14cc0ba87d5059a 0x71c0ed810a806f 0x26345d587c280e7))))))))) (q (q (q (q (q (q (q (q (w 0xda065c02f0036 0xd1201bc5390a86 0xdc03980ef893a 0x1c046d440379c2e) (w 0x1eea039c39d18de 0x181403940f79756 0xfdc46a87c880e7 0x40c049805107d6)) (q (w 0x389c51f8787046e 0x1dfc38987070e9e 0x1ec46d481050f0a 0x1814736839d00e6) (w 0x1dc07b8bab0faa 0xdc4c680cb0916 0x6c00580810a66 0xde02d802f018a))) (q (q (w 0x1460ee811f01c9 0x1f4c039c68f03f1 0x24c07788ee8127 0x14440a81c70a86) (w 0x1f4c46380f309ea 0x20401780c5006e 0x16c1d7800b0036 0x239c0568eec805f)) (q (w 0x137a01bc53300ea 0xd840a9407587fa 0xe7c1cb8bf5027a 0x315438487610932) (w 0x18142a08ebb1bba 0x2062d981d905c6 0x14cc040811b11e1 0x3d72040c03700ea)))) (q (q (q (w 0x3d941858bef0f0a 0x3774088805d0256 0x16cc2a081d90c0a 0x3414531405d85c6) (w 0xb8c2a0877b00ba 0x2b4749805d8b66 0x1d4040805d11e2 0x2c00d8533006e)) (q (w 0x23ba01bc05b005e 0x156490807500aa 0x142458585c50141 0x23bc0ec801b00aa) (w 0xd4c005892100ea 0x16c017800b006e 0x1561bd8904806f 0x15447180ad1d19))) (q (q (w 0xdc3e085330016 0x6a01bc02f0036 0x6fc3ea405d8152 0x2b479d8a4a80eb) (w 0x6c29981971122 0xdc02d802f00ba 0x2045d587d48103 0x20601b801b131a)) (q (w 0x1a6c4de8b850e2d 0x454058806101c2 0x3341718119015e 0x24e24e83fd0b66) (w 0x1740408e1700e9 0xdc062800b0036 0xff454088a080bb 0x24c45040759242))))) (q (q (q (q (w 0x24a4490817500ea 0x23bc32281ba80eb 0xdc062805d00ea 0x16c005801b005e) (w 0x247c36b8932805f 0x2c02d890b113e 0x36345d54037805e 0xbc49880370fa2)) (q (w 0x37fc401402f8036 0x22ec3d388a70a72 0x974445817f1152 0x19f42ac82d70a5a) (w 0x24aa01bc58b09da 0xdc1968005138a 0x4a400d800b02ea 0xde01780050b16))) (q (q (w 0x16e5c5818911ad 0x13242c8807b019d 0x8342c185351052 0xc140c4824b0cca) (w 0x14b40bf805b1256 0x10742768ea30cfa 0xebc127405b90ea 0x16c2c58129006e)) (q (w 0x227c00d802f000a 0x6c2c5805b065a 0xde094802f000a 0x16c06880f3049d) (w 0xdc002858b10ea 0x5200dc01b005e 0x2952017c08300ee 0x6a01bc50f092e)))) (q (q (q (w 0x79c028401b8c86 0x1f2c165880f09ea 0x10c454405b82ea 0x23c3dd405d8f86) (w 0x1de555892280eb 0x15f424784150685 0x1ee30287a70a72 0x20640180430f61)) (q (w 0x1c32041c7511805 0xc443f440938246 0x357c3f740a19012 0x150433d8ee50153) (w 0x241449088b11132 0x4d2056c12f0036 0x2be08983fd0cde 0x97415181b50409))) (q (q (w 0x1eac3cb878b0a82 0x2c6097801b0f42 0x8dc37d830d0121 0x15044088a830e6e) (w 0x32e0f582088123 0x2443e088ad1016 0x14c03280b104c2 0x6c10088cb015e)) (q (w 0x24609780ad07fa 0x6dc065820f0f29 0x357c3ef81cd1d22 0x228444a888b0a82) (w 0x2baa048c091025e 0x1e243f5806503ae 0x2c612e8310815f 0x150403281d7048d)))))) (q (q (q (q (q (w 0x4bc45688b30f2e 0x2c46af8814819f 0x6c06680af019e 0xff4465811301b6) (w 0x32c3fa40af825e 0x318c16740cf8162 0x29c11b87830726 0xd5454187350d46)) (q (w 0x22e43f085411022 0x4bc1fe80cf115a 0x31ea067c01b04c2 0x1f5c401838504ba) (w 0x2bc13080cf102a 0x4bc1fe801b1196 0x1f7a057c0db01a6 0x2f7445040cf9abe))) (q (q (w 0x2b404880db015e 0x19ec34488b88123 0x226410f8958815b 0x396089895881c3) (w 0x251c2fb828f036d 0x228444a86970cce 0x2b407083fd01ca 0x3861c9812f0036)) (q (w 0x2282054c0a91241 0x36c05480af019e 0xf3c1e481b501c2 0x2441ab822b04ba) (w 0x22ba054c01b015a 0x257c2998645016e 0x15041fe80af040a 0x22b445c88b11116)))) (q (q (q (w 0x4bc04883570152 0x29b2048c01b015a 0x294444b84130bde 0x330452b87410b5a) (w 0x1960e68065093e 0x44c029823708d1 0x228c08e80dd04de 0x8ac12e8935004e)) (q (w 0x22ec097801b0402 0x24600d8091015a 0xac454800315e1 0x6c30e80910153) (w 0x9744ce8af08123 0x244002858b0a4a 0x246321801b015a 0x1bc30c84af1e1d))) (q (q (w 0xc1c1428009014e 0x14cc13084bb0a42 0x202c3d085390f82 0x3b3427386430fd6) (w 0x10341fe8da3167e 0x1b14089801b0402 0x1c1439a8d7b120a 0x29e048812f1aa2)) (q (w 0x29c47180031d19 0x354438287351af6 0x29e09780910036 0x1fdc299899d1d25) (w 0x44c6d1801b126a 0x29c4918091025e 0x23c40018e92815f 0x29c057801b016f))))) (q (q (q (q (w 0x267444b40a78c86 0xd2c3ef85330c8a 0x226c44c80cd0036 0x2be09788950122) (w 0x33e448800315d9 0x2284451801b015e 0x3aca053c643014e 0x34c3fc8c15036a)) (q (w 0x14944ce887503f6 0x6c100812f09da 0x4bc08980a7000a 0x1e3440040af8c86) (w 0x30545c381b50a72 0x7ec1ab84bd0ff2 0x37044ce86690bea 0x13b445180910a4a))) (q (q (w 0x39a06dc01b0402 0x149c0f180971c8e 0x156406d837e812f 0x1f02053c0a7015e) (w 0x19ec32188a1138e 0x4bc048801b014e 0x6c053861d062e 0x24410f87928123)) (q (w 0x225a053c12f0a82 0x50432285091a36 0x4bc0488f2f0036 0x2bc4c18ee2815f) (w 0x3c0538f2f1116 0x4bc2a080910036 0x260c79940a78c86 0x260c3ef40af9162)))) (q (q (q (w 0x4a40578f2f1116 0x190c00740af839a 0x6c05380af01b7 0x1874054812f0122) (w 0x68c44c40a78036 0x2a600d89051162 0x162c2928d1b054d 0x3cbc445889509da)) (q (w 0x244097801b0152 0x24409780a701b6 0x4845b980088153 0x1ae276806b0516) (w 0x22a41278bc31159 0x187405380a90056 0x29e04881290036 0x226444d864302d1))) (q (q (w 0x103406682c5138e 0x24142c58a1c8153 0x2a409483af049e 0x36e0978091014e) (w 0x38644a858b0f81 0x2a406d8f2f0c86 0x24405383af049e 0x239a054c12f0252)) (q (w 0x36e00d8a1d0ec6 0x4bc00d86d7019d 0xebc12780a901b6 0x33e04880a70252) (w 0x19ec2c589cf11c5 0x33c32180db8f82 0x29c1d7824f0152 0x29e00d81290122))))))) (q (q (q (q (q (q (w 0xc443ef40a99246 0x2440538e9c819f 0x2462048c0a9025e 0x2da054c8f10006) (w 0x24600d8091014e 0x346a053c1e300d5 0x30b2072c01b0a66 0x2032073c5d90b3e)) (q (w 0x52077c90300d6 0x3de2608ae3192e 0x3da053c687014d 0xbd43f740f787ee) (w 0x234491805b1132 0x196202dc0910432 0x3cc02841039d5a 0x6c32180ac80a3))) (q (q (w 0x1e1c7738cc08213 0x2c43d785410196 0x13d43de864302c2 0x25f419d81090cb2) (w 0x66c02d801b0402 0x7d202dc0910432 0x267452540b189ea 0x80405887af0a66)) (q (w 0xbd451d80910036 0x80405887d50f76 0x24410c805b0036 0x14417a87f48197) (w 0x1f4c46384f51142 0x24410c861d156a 0x32c321801b0cf6 0x2c43dd405180b6)))) (q (q (q (w 0x16c344888a80b7 0xcec04083fd1196 0x8040488219011a 0x229c44c40cb8036) (w 0x2132084c923101e 0x864058805b183a 0x42e00d82010122 0x4363d88b0d0fa5)) (q (w 0x44640a88a71141 0x864085867b0c86 0x228a085c01b0122 0xff408588171ade) (w 0x1440658d7f0212 0x8ba028c0910432 0x16542c9881d07e6 0x24405681610bde))) (q (q (w 0x37c321801b0b7e 0x2b602880910c8a 0x1ebc065cdd90275 0x15043e680cd01ca) (w 0x42604882190f96 0x42e3e58e450f75 0x2b402880910432 0x13743cc8c368237)) (q (w 0x14cc0ee814d0cca 0x4143f782cb01ca 0x19ec44c884d05ea 0x864056840d0036) (w 0x287408d84f50122 0xabc06587de81cb 0x16d40738e45019a 0x190c04882190a82))))) (q (q (q (q (w 0x46c056805101ca 0x3cc4fe89208197 0x203c19f84f5161a 0x292a072c0910f96) (w 0x39e048810d0212 0x20043ac8bab0fbd 0x44410c40f389ea 0x39c07986430122)) (q (w 0x14406580e51c8a 0x1460488219015a 0x24d4322810f1231 0x190c056c0270036) (w 0x180c0be405180a2 0x6c2a080b68197 0x1f0c00187c8816f 0xaac0dd88ee81cb))) (q (q (w 0x6c048864501ca 0x244028898d0c86 0x24405b821881cf 0x19ec1278658816f) (w 0x2443e187d30b96 0x3ce00d861d0056 0x6c30e802b05dd 0x24417388e68213)) (q (w 0x14453980a8821b 0x191400d80e7047e 0x26340798109021a 0x14407380b70122) (w 0x190c0488051043a 0x190c00687c080a3 0x31400d829b0f76 0x244525400d8122)))) (q (q (q (w 0x94205bc01b1d92 0x225c0da83a10436 0x182422688010f2a 0x222c05680b70466) (w 0x7ec01483570b52 0x3442928ec91716 0x13b400d86870f82 0x190c04880c5081a)) (q (w 0x392006c051001a 0x244062829b0c8a 0x51c58b40ad8036 0x1f0406d80f3089a) (w 0x24406284ed0036 0x340288643015a 0x3340e6805e801b 0xe0c14780c68037))) (q (q (w 0x30a2028c2f706e6 0x124376405f80b2 0x12679b86b718ea 0x14bc0e0409183a6) (w 0x10625a8040815b 0x13ac09681430241 0x31e2878504816f 0x7ca05bc1ef016d)) (q (w 0xaca048c0911d72 0x19ec15440d1801a 0x13c073c00d09ea 0x23b478488e681e7) (w 0x38ac43d87a48213 0x3914453891f101e 0x342a0839d0212 0x23c0b2889e8213)))))) (q (q (q (q (q (w 0x3cc27a82230212 0x34402780f90b0a 0xadc193408f801a 0x13d411182a9004e) (w 0x2e402780f9011e 0x82c0e7408f801a 0x23e00680f9011e 0xa5c0188e171331)) (q (w 0x38e443a82a9011a 0x2e404788a909ea 0x3e4011806d009e 0x11a011c00d0252) (w 0x1934191406d9056 0x8ac13780dd008a 0x3412f80f504b6 0x92c0378210811f))) (q (q (w 0x1802037c00d04d6 0x3419240b9801a 0x1adc79b809081e7 0x1c443a482bb0642) (w 0x1b1436389710dbe 0x2462da86bd0d86 0x5ba086c00d11bd 0x1444519410f9d6a)) (q (w 0x44c35284470d8a 0x14c07f411183b2 0x46e07d8b07046e 0x1f0449086d71269) (w 0x61c13f8032823b 0x47445c808f1262 0x8c3e9800b1142 0xce00689210f82)))) (q (q (q (w 0x1f4c00586d71141 0x22e449087c10046 0x23bc4ec827e811f 0x3c015411d801a) (w 0x385c08e411f8c3a 0x24d4047811f1262 0x1f4c3e089210066 0x40a019c00b0046)) (q (w 0x3411e82770cf6 0x385c52487c2811f 0x3143ea808f0fa2 0x3d413b823d0b16) (w 0x1ef208ec00d0f96 0x31451c830f1c8a 0x19ec2df8ec90206 0x4743e5858501ca))) (q (q (w 0x3c2403a40e5801a 0x47e3e585411c2e 0x21d42c583191255 0x19fc25f4121801a) (w 0x26343de8501061e 0x3943e88e17023e 0x2c08e87cb0b0a 0xcc09080c50046)) (q (w 0x39601187d5001a 0x3411e80f51491 0x22a428489a0823b 0x181444886d7090e) (w 0x23b447388e30fce 0x1cf402f411f801a 0x2044089894b1286 0x1e9c1fe8925113e))))) (q (q (q (q (w 0x15040e683df019a 0x2264087891e80bf 0x15041b281cd00be 0x14043dc865880bf) (w 0x225401688ad1302 0x47408f805f120a 0x9dc11e808f1382 0x48400580e501ea)) (q (w 0x238a016c00d0066 0x2e42087c8e71936 0x18fa08fc00d06ee 0xb543ca848f0076) (w 0x4ae0348f2f00ce 0x44c096c2a115fd 0x1542a0812b1132 0x38e40b8810f023e))) (q (q (w 0x16fc08188cf061e 0x4842f780030cf6 0x99422b4103801a 0x56c3ca411f8dae) (w 0x123c3ef8041039a 0x11c2d980b91db2 0x85444f84f107d6 0x47c2a0800d1122)) (q (w 0x4ae2c2811f1c62 0x104089804d0f49 0x17140238ed91132 0x239c48f84f107d6) (w 0x13600685410256 0x1e840e482e510f1 0x22540208113047e 0x11c05c8ed90fd6)))) (q (q (q (w 0x16cc27883eb0b8a 0x13448588e3120a 0x227a020c00d0242 0x1362a087a71e5e) (w 0xdc4187867f00a1 0x44c5f483490096 0x12740348e63081a 0x1b944078899001a)) (q (w 0x1504026891f093a 0x40c02080550097 0x2c0728023005a 0x23c2011c0330242) (w 0xc047802d8326 0x13608e88f08083 0x2e643d685b310f1 0x1fdc7a88933039a))) (q (q (w 0x171402380b91db2 0x23c400684f107d6 0x1340208113047e 0x156090890e809b) (w 0x228c02a804d1245 0x16c424e811a809b 0x27043fb8933039a 0x3cbc07a8277047a)) (q (w 0x341fe80410226 0x394011804d1146 0x484487800b0066 0x8c49180330046) (w 0xce7be88ac8047 0x1061b581d30e29 0xcd2026c00d1149 0x71c14340558176)))))))) (q (q (q (q (q (q (w 0x10e406c869e811f 0x39607683228173 0x2fb41da86510519 0x25c4388874900f2) (w 0xad435e86c50d8e 0x39600680e480f3 0x41a081c4a118b5 0x1e456481391b72)) (q (w 0x1a4066823f0b6a 0x1e6006839d03b2 0x1d143288bfb11a1 0x2e740838be70dc2) (w 0x73403480cd0272 0x41e00685b5047e 0xa4c24f86f105d1 0xfc12b85650092))) (q (q (w 0x25c436f87490642 0x33435e86c30d8e 0x16d411f81cd00d2 0xfc0838136807f) (w 0xfe28981cd00d2 0x40a024c23f12cd 0x11400a41038392 0x8ac06e826f13f6)) (q (w 0x3407a80e504b6 0xb840498262808b 0x2e40a040938b6a 0xfe401b805707be) (w 0x7342898541056a 0x15e1fe85b500d2 0x1eec3e581490fa1 0x1e42ec85a48173)))) (q (q (q (w 0x18c405a40798b6a 0x262c1f88a0d02d6 0x196419185970b2a 0x3d413b823d063e) (w 0x37600680230cb6 0x1fa403c82c311e5 0xc47089010092 0x3447b80230b0a)) (q (w 0x8c32d827e8093 0x1240b14107801a 0x86444983af01ba 0x16429e8ada8093) (w 0x1d145ff865117f6 0xed4384871112a6 0x23e4480839d189e 0x3d413b81d90046))) (q (q (w 0x5ac2ca4059801a 0x8c32d859707e2 0x1ee41ab80588237 0x33407a8277047a) (w 0x13b447989d31126 0x16600682190092 0x23cc02c80791201 0x23dc02489d309da)) (q (w 0x86401185851126 0x9dc02288aa8093 0xfc0504059801a 0x196427688f318ce) (w 0x238411f830f0d12 0x23e447b88ab1202 0xc2df80591126 0x86401185850c3a))))) (q (q (q (q (w 0x1a01fc00d0092 0x196418f83c30672 0x1a02cc00d04ee 0x1e619c82f30426) (w 0x27ec00a80590f72 0x9dc11e80e51156 0x2b1a050c00d01ea 0x31c3f481cd17e6)) (q (w 0xf1c37486eb0506 0x100416882db03d6 0x19e4009879f07f6 0x1a447c849d0656) (w 0xe941d1839311c2 0x181470883a71012 0x4e006823f0b66 0xb442508a6105f9))) (q (q (w 0x7bc18d83cd0f3e 0x202400988f30d16 0x18147088393074e 0x196c13f890111c2) (w 0x16cc187823f0046 0x4ae00688f711fa 0x13c447980131201 0x23f4187812b09da)) (q (w 0x28444988f71156 0x8c10c8049007e 0xbc2009c00d019a 0x36343d7878700de) (w 0x385c2a0834f05f2 0x27ec0728015073a 0x8f407a87b906ae 0x4743e187cb04ee)))) (q (q (q (w 0x3427680c501a2 0x34400987bb0faa 0x46a01fc3af01ba 0x5c407182f100de) (w 0x3d4072801501a2 0x3413b823d13f6 0xdd413580068093 0x85a037c00d05e2)) (q (w 0x2d41688261155e 0x243c03787f7141a 0x8c32d85850152 0xebc06e84ed0f72) (w 0x27ec07a80e5002a 0x46c0068277047a 0xd5c00984b70143 0x1ee42768049007e))) (q (q (w 0x8f41d780dd01ea 0x1f7a01fc00d04ee 0x150444f815d00de 0x225405083fd1c2e) (w 0x5401f88991122 0x3943dc89fb09da 0x9dc11e811d01ba 0xebc009802301ea)) (q (w 0x284c475403f801a 0x347c3e182230093 0x286006823f1c8a 0x88c0f88ca30ce9) (w 0x262c05087cb0f4a 0x1504121839d02ea 0x3420787850e0e 0x391402087e68143)))))) (q (q (q (w 0x1fbc5e3819e8153 0x1e1438980a10152 0xb0a050c65b081e 0x296c07840a9801a) (w 0x1ac0da81ed0f0e 0x1ebc1b580e90f62 0x1f2c3e185b50152 0x28406286870552)) (q (w 0x2a408740f1801a 0x29c407411d8006 0x4747978905114e 0xfc00180f107ce) (w 0x4761ce80130046 0x2f2419989c91a21 0x44c797823f0fce 0x11dc16c82ac8257))) (q (w 0x291457d86750a56 0x1fbc5e380690396 0x44c08e812b11ce 0xfc009865b01e2) (w 0xc30e839d0046 0x1e3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,19949194611137382822494212),(1,16175112393),(2,16913277052),(3,574460400068223070638363279400),(4,14631420108),(5,1015894),(6,53),(7,9297717507337063047193),(8,72846340749789057327202344),(9,1876054),(10,9798992004),(11,1261025489527685125),(12,1031430429889372212),(13,8701468188776658315394179276152852),(14,34155733401252737667211269),(15,2150175606465101724096830399414301),(17,1876092),(18,626470506219318860588716105780),(19,1351806),(20,1139536065150394423),(21,12952928328),(22,900789200545456153),(23,110510717607976),(24,123155570753623),(25,72543814219048259475398720),(26,7416329789343385321605),(27,309516445471670216691156254728),(28,232759023920552554471440326663),(29,132503634845841),(30,132506789158952),(31,15368462376),(32,314474552710815711071928918045),(33,1581209),(34,1085493417231188008),(35,594281345004101858084899029044),(36,55616233072531826442207248),(37,5132043908647261408101559674675225),(38,12349374617),(39,15369576601),(40,9445872482560236576913),(42,8302034752147838705809),(43,172884213733461341704739463758335369781273),(44,8560262133834623017000),(45,1153049051579875352),(46,109955995140120),(47,594271670903919424892524109849),(50,2821372338365536818223563562540286810381295633),(51,255044968012293730546609291281),(53,1153054010858799263),(54,623994323909329229576287060020),(55,596757223606788953357648191528),(57,76171182081793848927002664),(58,54980413669400),(59,7379265130869316460569),(60,574462515872910865773533495336),(61,1379410630056231321716079861562244271255094297091866173465),(63,84121834528808),(64,86865713807384),(65,15680200893643912306729),(66,84122371432488),(67,9335079406134445023319),(68,110510650499112),(69,110511187370024),(70,6845628440),(71,279805582297411222432221749270),(72,3133427581450308660646952202471494805883166728),(73,170158299299371346520885109735572604395537),(74,596752993067360545410701729928),(75,9445818456959041659037),(77,123709689569481),(79,1585353936763322400),(80,35893212682588011391897326268967100440),(81,1013416027419492392),(82,9297870665461944557601),(83,132506251944093),(84,15101264029),(85,123708548587560),(86,16980353230),(87,5132046346142469358472698823712793),(88,140753058865192),(89,2109531543377772571254735434293256),(90,8560118009301369651240),(91,1153045213155434655),(92,72541157559090489829171224),(93,123709689569425),(94,12987016787980898770969),(95,4685981958111746572358),(96,87421443301508),(98,15033171992),(99,123315045764145496264917058),(100,28412155085388391460806675),(101,8818007593526430982217),(102,67),(103,8892199939421826891804),(104,15369183272),(106,8539907198078586317027548869140505),(107,34155954870289455863300120),(109,1085468673588330568),(110,125908578467880),(111,125351036977176),(112,101163392041014),(113,1008889889078911009),(114,12349374611),(115,139104395788441),(116,4685864843627962032157),(117,626470506219318864986359636103),(118,10000425012),(119,77380144812888477867442206),(120,8892362086598450880567),(121,12617810068),(122,125905154768936),(123,72846340893919639237697607),(124,10268876852),(125,31435871731111196889497625),(126,15100780697),(127,8560118003803140194344),(128,10000310324),(129,2292169798806215212782359916191752),(131,131956765032649),(132,2676383461023126704661074240893804347493113897),(133,376372158916588571649401757720),(134,12617973908),(135,67707225168053703868424217),(136,10323037385189537927884459151956447897041645019156),(141,1080991469287219364),(143,4868092772779798303616919279050777),(144,2072801),(145,69952732903825852033627907305339428889),(146,77379554359465331444252831),(147,38387564200843728721879071),(150,314458835273019006910699085846),(153,279805582297348167637781389332),(159,689133765310586932),(162,125357211492416),(164,38387564205356125113475113),(165,240182432915918712263783161878),(171,9335137974922450829364),(172,26125523834744543262775689672621798926481331822614),(174,37782510954693659789369373),(175,47757255856735961731268649),(178,4685981954812271992886),(179,3579060206902842753046),(182,711654509541597217),(184,1008892088639037473),(185,16979828788),(187,11806335077677747380245),(188,1022576860013929463193266602039),(193,35187996393496),(194,4685981958110806876191),(195,1135039062056337505),(197,2535558721303479567159450054754309),(199,38386973733881740769042454),(200,34155954870293305093644320),(203,4685981958109330333737),(204,2029313002487754702856),(206,103365100068916),(210,842263300809064500),(211,257511174986999934456344789009),(212,31435650370187261385113608),(213,21103786602893413711402746301108322336),(214,125909182669001),(215,72845750562080487002808360),(217,11843201538727830822919),(222,96718751551107552250159121),(226,2089303610390289922561633939619871),(232,110507764514840),(251,1135037413527888044),(256,16175145000),(257,138546787024920),(259,72846488539933675336630447),(267,4612122911576070422557),(272,572010485164548127),(273,12416393268),(274,2292174755704676234238833057022001),(275,90718635196456),(277,132504104607784),(278,125905155432500),(280,1026915284114505769),(286,15638241320),(289,38386973832963681350393873),(292,1159778962777560040827400522064850776775458841),(293,96218475716648),(294,9445872508401713119451),(297,15638011944),(302,12953526312),(304,132503030603816),(306,314470925933356879279032705049),(307,1026874047126118425),(309,132503030849576),(311,8560118009300832780328),(312,1080992018976014377),(314,8560118003801260433448),(315,12415565864),(317,1013419877589385268),(319,9298240002968761475124),(320,8892303533760947888168),(321,106115556941876),(324,500914421643819640010615308132436888911916),(328,1085493419378933944),(330,12986944728737325260817),(331,131948912050200),(332,14130777965446639697951),(334,69274131832857),(340,1153040265285673012),(346,4685936918815461416992),(348,279805581116707001826910928918),(350,711622073814540342),(351,15089999660526313381934),(356,8560118002701749501992),(362,2089328377956710272180613495914504),(366,132505648242728),(373,8052809881137044397161287738605572),(374,14832746653),(381,139100905914420),(383,101166747983924),(384,172881056634404904272801227475779668123673),(391,12953526324),(393,4685968447312595968073),(396,103916265185332),(397,9445602261633114185780),(398,103914923008052),(399,103366442385460),(401,101166076821556),(403,846777896022474804),(407,7181172760),(411,61149356059823507139028638123241766953),(413,8456241176),(419,279807093712908628154850344992),(420,3579091728798478155793),(430,255044968012293730548219977745),(443,139100906020916),(445,67703646360091815833837593),(453,120960775823412),(470,4169428084752130842678),(488,4685936917165254303785),(494,257506036793989633953746829320),(495,3468379716619109343251),(496,38387453493361539474243616),(499,4685909891718998056985),(508,4612122917624860950560),(534,29319919527919614054105110),(540,15053020595190753755202),(544,1860034478551121945),(547,29319845686869884097708052),(551,120411020042388),(553,172884213875445638383925584918761343156265),(555,131948912115776),(577,16913277029),(579,38387453493360439626801177),(585,3210026233039891406868),(605,77380587593332631518183569),(611,129757740572709),(614,314470925933374899175100301343),(640,139101174472756),(643,257511175503508768520681955336),(652,120960775774260),(661,4611978784842451255318),(694,101166680801332),(696,309519164669266573278274854934),(700,38387453493361538668937248),(707,1135030266232430748),(708,29319919527907518755242016),(709,16980385976),(710,7969682559311501041716),(721,1080969473349263401),(722,38387453524891682856165417),(749,38387564160299237447639072),(754,309519165997544756919495245870),(755,38387564200851425974476841),(757,4685896380920317272089),(758,99135717629532080812924953),(767,1135039063399170220),(778,564565947324812459414817767476),(781,77380587588826831726772276),(783,314470926228504788307146055712),(786,2109551357672841570808838131785745),(807,29319845718411576177057817),(821,38387453493357689371549721),(826,572008833883758614),(827,118760745771060),(846,90170222346292),(847,1842008532686258180),(848,1139542110049198132),(856,1153045214162165920),(857,38387564205356124442247190),(859,12987079838376621506589),(864,3449113),(867,3547417),(872,3547423),(875,38387195238940657437827097),(883,1783483730447679532),(885,1842030525603495980),(886,14942340130748496445506),(894,123709756219444),(899,3547447),(905,3547457),(930,3514721),(934,633894216007104696812518670352),(935,3449191),(939,10330469445491778330632),(943,8560262138234951237713),(945,139104395796664),(955,309519165960660268824102510624),(957,4685981960310971154480),(979,4685981958111276752969),(988,70126147123818736689381428),(992,16912449632),(1016,1026941675010949252),(1021,106115489759284),(1026,119309629292596),(1053,65803925514002631188444720421774032925),(1054,11007107124),(1058,139103322054804),(1059,8052809885368284702762095335383058),(1060,13208440776058034642985),(1068,1860034479222349855),(1075,12618144960200965808201),(1082,16980385940),(1083,65289410679057909711839367),(1085,594276507640359697515453489204),(1091,84628017399257081986621460),(1102,15089828501747556081668),(1107,69824827285535),(1118,479136350120297425260026517543042636890116),(1127,140754468184116),(1128,12987070831177568067609),(1130,13208440776058035019846),(1149,14905541226988472623148),(1179,438269161471225461044219682833),(1180,15101173961),(1185,28412966809682178847457288),(1190,240188780329932554224498057238),(1193,3383607),(1195,96718677764131256136867865),(1199,864776896871931929),(1202,1720444884228038718),(1205,38386973855493774786355225),(1216,141295566454848),(1221,10537312308),(1222,14563213336),(1225,3579078225696647258134),(1227,8357145066439554520052684552347670),(1228,141295700901952),(1232,139102986444852),(1233,29319919505397767626555414),(1234,4685968444013859799072),(1235,38387564200849228897583136),(1242,1020090702294815356998461366294),(1247,1720444882952658999),(1248,139100570230836),(1249,1153049061445804084),(1251,4685909891719199383577),(1254,1026930676471988276),(1255,140753663238328),(1259,972890232944042132),(1267,2398355975300804952081),(1269,1080948033208582196),(1272,103366442246196),(1277,127558717841460),(1287,109958679560256),(1289,725163654659670032),(1292,3383655),(1304,120960775856180),(1307,125354527137816),(1308,101708449873944),(1318,12987016787982039588881),(1322,257520848017045989606123896840),(1340,29319919527907518889558048),(1350,567493688914419737),(1353,34156213156237184156049425),(1358,9445818460804647608401),(1361,15301845046),(1364,279803768724151304956923813910),(1369,279807093712985204193264795680),(1381,257506036793998641153001570312),(1385,11806479192865823260701),(1387,10330424401798990340103),(1390,19647258394216945212899348),(1391,19647332181193240051105812),(1394,86867257270295),(1395,8215069157966257656968425051930630),(1399,72543518999067345888092272),(1402,15200680120022714261529),(1411,257515709381291294091886379016),(1416,716158662482231443),(1421,9335137999664684073136),(1446,239480747976776573400703100599740962307555846994993174),(1447,119688342114800850189107244),(1452,314470321470415540720478142508),(1454,1013429776953188487),(1455,38386973832963681350451225),(1490,2576145825245690521095919175467039),(1496,38386604799000266108305439),(1500,1080943082251624489),(1505,132506252288184),(1506,1134992872366907446),(1507,1134992874849968189),(1513,1720444882482872351),(1519,106389641527147772022104089),(1524,18777455051249496808386898365258080264),(1527,123314603042287727034376258),(1529,14942159953224739758086),(1530,11806425149670160670752),(1535,1396149973036507155),(1537,13208337187766832390185),(1550,711652309847171095),(1557,168797668150216573936684183442075429158916),(1568,72845418376549429549342860),(1575,4685896368825488080928),(1578,38387453479834795660148768),(1579,227053312335894),(1580,12987070831177568362525),(1582,99135754586070623149301765),(1588,1026939475719258244),(1605,15301845094),(1609,1860056469454905366),(1618,15301853309),(1621,12987449133546267705376),(1635,7969898764533436194949),(1637,7969822190145161576595),(1650,14093884491596093440062),(1651,115457101755155197662339103),(1658,33249297426092078395867158),(1668,4612122917624860639254),(1670,38386604821521011883319304),(1674,13826056343),(1686,2398355985748178763798),(1697,1860034479021023257),(1704,11437553330685716389913),(1734,131955958874136),(1740,9298059812248247607377),(1743,31133566520765789206003734),(1746,38387564200851427920691238),(1747,31133418915280303409061913),(1762,119687567288493311217205314),(1772,1860043277261791305),(1777,716156463525953590),(1783,1139543212446908600),(1785,34155954870289456265691158),(1790,1000352269977598010409147957277),(1800,4685968447862754230310),(1803,4685981958111478079561),(1805,131954817966121),(1816,128099816112182),(1820,1139543209761308724),(1826,314467903397401870129397424169),(1828,77379554481080115649912991),(1837,1153054009248383129),(1853,534845713462660811748839292982),(1869,140754468700221),(1879,4685909894469454659606),(1882,15237582615368918556697),(1885,1860056471602651158),(1891,3468379739159299039239),(1917,3800421132487614603286),(1922,84628017435291377369079833),(1924,38387564200847577683779625),(1926,10330505459994743455761),(1931,31435871731111196889522201),(1943,3800421132487614603289),(1945,702645111599407137),(1947,12986944719391476154397),(1953,168797668150216573936684183444274720972806),(1965,8276094662233603991441753449431069),(1967,435580207154399965940830382033066233430045),(1971,3837386685925652897799),(1972,4685765761687045275670),(1976,2150098845719558013830939430526982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743003 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26343e58e450189 0x43c7978904823b 0x13b408e83e70257 0x4c00180f109ea) (w 0x1f42078c39d007e 0x15040508f09009e 0x6b404d404f8046 0x341f585c5008e)) (q (w 0x1ea42d18624808f 0xdac074881315de 0x9ec11180fd0fe6 0x11c70d80b90292) (w 0x4c11f804f018a 0xe74011803f075e 0x302027c00d01e2 0x7a40a78155027e))) (q (q (w 0x1fbc5e380e9101e 0x3e4018822301fa 0x13c0e887cb0142 0x4c011865b0b0a) (w 0x472027c00d007e 0x4c02784f509da 0x11c485404f807e 0x1c1c3c2896511da)) (q (w 0x44c797823f0666 0x113c02a409b87ce 0x14e43f787a51316 0x239c2f5857113ce) (w 0x26c48f8905008e 0xe7401183e70226 0x13c40954055801a 0x13c1f3805509da)))) (q (q (q (w 0xfc009839d01e2 0x1f54013883c809f 0x26e0278055801a 0x13c01f800300ed) (w 0xa2205cc0130136 0x1d845fa855f06d2 0x8fc22087090e7a 0xae41cc85e505c6)) (q (w 0x3a60ec81131be6 0x156c06382bf068d 0x2acc15f8bee81e3 0x179407480f10eee) (w 0x41c03b40e98732 0x4c04d80b9009e 0x3424074404f807e 0x764201852b0572))) (q (q (w 0x23a44718f1705c6 0x13b42788e1b11da 0x3340118f2f009e 0x4c04d8113007e) (w 0x8e407840e98172 0x59c5658be90cba 0x1a4554849d0296 0x241470d88e703b2)) (q (w 0xb8c02784ed09e2 0x2e4074891b123e 0x334011809b0226 0x2002027c03f0026) (w 0x5741108a131cf6 0xc42a0858d06ba 0x16fc02a829113f6 0xff407c8a390046))))) (q (q (q (q (w 0x13d444c858500ea 0xb5204dc00d0f76 0x14c0da81dd057a 0x13205cc151029e) (w 0x23c4008de3045a 0x85c3ef80b9020a 0x28e444c8023093a 0x13d407c858500ea)) (q (w 0x26c44f82e30f76 0x3401f804f0026 0x55409f8de2809b 0x2f140af81e9029e) (w 0x13406280fd1146 0x3e427a809b113e 0x8c32d87bb1472 0x13c44c803f0026))) (q (q (w 0x62c47d404d801a 0x10e444e82bf189e 0xdc4a186110dda 0x150418982b507f2) (w 0x16d41fe806903b2 0x7b40498794806f 0x1a1c053806b0fbe 0x34344008037112a)) (q (w 0xff4034889b019a 0xc44888a31132 0xfc00980230b0a 0x1b201bc04d009e) (w 0x16144488e3107d6 0x13c01b80230cb6 0x2274063406b801a 0x6a452a801d160e)))) (q (q (q (w 0x1a41fe8133093a 0x760ec85b305c6 0x7444884f100d5 0xfc00980cd0046) (w 0x227c02688991136 0x228a00ec04f006e 0x3c1440081e300f6 0xf6c2f687210d8e)) (q (w 0x1f7c4c5852709ba 0x2244091870d12ae 0x7444a84ed008e 0xdc44f82e30b66) (w 0xfc0278899009a 0x4c06680230b0a 0x1143de401d801a 0xde00680d104ee))) (q (q (w 0x18412a8021082d 0x1cca010c7190db2 0x125c21c88670106 0x8434f80c70aba) (w 0xc4c6ec860f0e7a 0x16d411f83fd0a82 0x3bec02a81150232 0x8c001805d006e)) (q (w 0x2341978013019a 0xc3c3de4021803a 0x263413f805c806f 0xfe00680230cb6) (w 0x234010829701ae 0x1f82010c01d0026 0x15040378ebb15ea 0x37445d80150f72)))))) (q (q (q (q (q (w 0x9dc02280e513f6 0x44c00e802301ea 0x342df80130042 0x203c18d87a4809b) (w 0x248c2a088a70692 0x3cbc458830f0d12 0x1874001804d141e 0x4c0108113003a)) (q (w 0x16406e404d801a 0x27ec07a80e5002a 0x13e006823d04ee 0x8f4027811b0f71) (w 0x3402680f504ee 0x196c278827e80b3 0x1dc02ec00d0046 0x4c0108f2f023e))) (q (q (w 0x1fea030c059009a 0x2534799898b0506 0x127408981290a82 0x1744738a8d001a) (w 0x164030891f1162 0x740098021009a 0x13c27688ac8043 0x1360068277008a)) (q (w 0x1a1c14882a9006d 0x3400180c509da 0xc3c2768290806f 0xdc79788b1120a) (w 0x18740018a0f009a 0x21ec2d14037801a 0xcec09384530102 0x8c3de80f90446)))) (q (q (q (w 0x2341fe8297065e 0x13600684ed007e 0x6404082d10249 0x1a2c19d812708a6) (w 0x13b4027804d061e 0x31414b803f07fa 0x334011832f011a 0x22b201fc00d006e)) (q (w 0x27ec276801500f2 0x8f402780e50f72 0x13600680f504ee 0x16cc02e86b311e1) (w 0xdc797823f08ae 0x134009803f0226 0x131a027c01d0042 0x72408183dd0bfe))) (q (q (w 0x1fbc3d28bb90d62 0x2a400c831b03de 0x248c03488a7101e 0x11c3458e1b11ce) (w 0x22c4482830f09da 0x44c026804f123e 0x196c0108037007e 0x3400e80130046)) (q (w 0x15c06788008043 0x11450788a31b4e 0x334011861d0006 0x222c18788991136) (w 0x7401081830026 0xeb44484003801a 0x4c001889f00ba 0x1e52001c0211132))))) (q (q (q (q (w 0x200418d8125126e 0x228c3d3854d0032 0x11c345889f1122 0xc44a84ed0522) (w 0x22640c1888b061e 0x34009801d0042 0x734289842c8007 0x660e987ee8027)) (q (w 0x76038807d0029 0xc8a010c00d063d 0x341874023801a 0xfe0068326806f) (w 0x3b2022c00d1315 0x3418c4047801a 0x13e0068100809b 0xc7202bc00d06ed))) (q (q (w 0x342804059801a 0x186006838a80bb 0x28e2035c00d13d5 0x342b6406d801a) (w 0x1c600682fa80df 0x19da03ac00d0c35 0x340004079801a 0x1ee00686a08003)) (q (w 0x1d3203ec00d05fd 0x3430a4083801a 0x24e0068804811f 0x233a04dc00d1079) (w 0x3471c40a7801a 0x2e600689a08153 0x5ca063c00d1385 0x344e640cf801a)))) (q (q (q (w 0x35e006851881a3 0x27c206ec00d0b19 0x3410140e9801a 0x3c6006815681db) (w 0x28c207ac00d0339 0x344e04101801a 0x41e00686fc8207 0x88a07cc00d01f1)) (q (w 0x3443d4115801a 0x46e006831a8233 0x1a7208fc00d0505 0x340d24123801a) (w 0x960068024824b 0x89a095c00d04ed 0x34154412f801a 0x4600680108267))) (q (q (w 0x2f4a003c00d000d 0x332c00a400d8532 0x4d643b8cc70182 0x196208fc11f0219) (w 0xd209bc68b006e 0x7940608099025e 0x4d40a8801103ba 0x13cc045803d0502)) (q (w 0xbac41d401181f2 0x1d1400d8f3701b2 0x11c02780148037 0x13c0978022802b) (w 0x1b045ff801a806b 0x1c24386871112a6 0xf600181448037 0x2a027c045023d))))))) (q (q (q (q (q (q (w 0x26600188f50c82 0x1f2c3d780410f75 0x141a020c7bd01da 0x1f1c3d080e300c6) (w 0x1f242f387ca80c7 0xcda06cc0030f7a 0x2864401876103ca 0x16944578849099a)) (q (w 0xc30e8605047e 0x47e32080ec81c7 0x4e609582011bdd 0x31c086866100c1) (w 0x16413740c784a6 0x12ec58d87f100f6 0x123c3c3866904c2 0x157c2b182950a12))) (q (q (w 0x1f2c0b88dd90e7a 0x4e4058898d006a 0x1504100867b0152 0xc09581030132) (w 0x54404588ec80b3 0x3abc39e81051bb2 0x74c03085090abe 0x1f4403587f31b1a)) (q (w 0x40c02c891f116e 0x264095854101da 0x22e436b892080b3 0x246c00d899680d7) (w 0xe74649810f0fde 0x2a44e786d712d6 0x26408980cd0cf6 0x22da00dc10312be)))) (q (q (q (w 0x1ac00d891f0dae 0x6e095809900b2 0x3b4100867b00b5 0x32c58d4059913e) (w 0x194247879504c2 0x43c2d683fd0492 0x273c06688970fbe 0x19ec054895f1132)) (q (w 0x150410088a10206 0x227c00180990256 0x81a00dc01b00b2 0x9ac17681f7094e) (w 0x1f4080806f18d2 0x1660018035008a 0x16e28980dd0f5d 0x23c0d785871a29))) (q (q (w 0x18600180f900c2 0x32aa032c003146d 0x344008806102da 0x26fc3c1874500ca) (w 0x16c01a80990a82 0x804095865b00b2 0x13d451b40118006 0xc0a280030022)) (q (w 0x1cc34781328023 0x196c00887d11b1a 0x271c0a240118036 0xc00d80990022) (w 0x26c09780d08023 0xc55140358006 0x46008801b00b3 0x162200dc5f70461))))) (q (q (q (q (w 0x150416c83670602 0xd6c5a7405b83b2 0x3152030ca7907c2 0xd6c5ac86e705a6) (w 0x150428883010a1a 0x7642a0806103b2 0x3ac334406180b6 0x39c3e14065809a)) (q (w 0xf4444f406f91da 0x150408a8763123e 0x1f2c1e887ba80e7 0x227a039c54100e6) (w 0x39c27a80f90212 0x1cc037810b022a 0x1be008809901da 0x63c284867b1d35))) (q (q (w 0x1ce089896b00d6 0x94333801b01e5 0x1e426b80ad094e 0x19400a401b8006) (w 0x228433d87630036 0x9627885cb00e6 0x9448f86d7113d 0x44c096810e804b)) (q (w 0x182032c1d90132 0x244573884711f6 0x1a476383df00b6 0x224444d88990fbe) (w 0x29c0ec8541019a 0x12c47640618cf6 0x9403288a100c2 0x96008809900de)))) (q (q (q (w 0x9445b80a91171 0x12e08a810c804b 0x18615280790461 0x3e4278809b0096) (w 0x1963dd804b8006 0x11458880f71805 0x1043c38c1d0b5e 0x172c02587c90f96)) (q (w 0x106001810509e2 0x1f4408a80f90091 0x1d3c3a28c590082 0x1dfc3c18675114e) (w 0x19412189bf073a 0x4404c8541081a 0x472020c0250cb6 0x16404c80a109ea))) (q (q (w 0x4601280110082 0x4404c89c700b1 0x46012803d004a 0x1cf42af85090171) (w 0x150407881b51bb2 0x47c1d7808d006e 0xa5c00183af01be 0x24a012c02b075e)) (q (w 0xf602e80b9099e 0x245448b804185ba 0x2a7467a40498006 0x2941fe85ad1346) (w 0x36644d140659242 0x1941fe81cd0236 0x13c01e89210fea 0x1a2416e822b0402)))))) (q (q (q (q (q (w 0x10e20680370086 0x10c49880cf00bd 0xac20685410092 0x1e92021c0250226) (w 0xd2433f880f00a2 0x10c0078f2f114e 0x44c01580370a82 0x3e0088099004a)) (q (w 0x24443f683fd0025 0x150402786410006 0x94089802b006e 0x3e04c8011001e) (w 0x227c16e803d1141 0xf600188968027 0x1adc6cf82411855 0x2b9404f813118ba))) (q (q (w 0x14435e87190e7a 0x19c24b87951bb2 0xff43ef81a905aa 0x226c44c8103015e) (w 0xebc2a080cd1142 0x1a2401b85bb00d2 0xac009889f007a 0x3c04c8011004a)) (q (w 0x19aa007c00f00b2 0x15040ec8b5f0c3e 0x461ce800f0132 0x45407c8f09018d) (w 0x22bc3e4891111ca 0x4ac06340138006 0x642ed402581f2 0x4d404040198bce)))) (q (q (q (w 0xcc11f80e3099a 0x4a00cc0191162 0x1f2448884f51c2e 0xd2009c0030a82) (w 0x2243af4035804a 0x1e1c12985790087 0xfdc01a87c302e2 0x2a4c3bf874f11aa)) (q (w 0x16ac3028ce5131a 0x33c04c85411c2e 0xd2024c39d001e 0xd602487cb09ea) (w 0x1ef401984f50049 0x2640768013006a 0x10d201ac00f0c3a 0x158c06b848f005e))) (q (q (w 0x33d439e850907ee 0x94c4af87e1090e 0x16ac3028ebb09e2 0x22bc4588033019e) (w 0xd4089801100d6 0x3c30e80990a82 0x16e400c40358006 0x33c009811509ea)) (q (w 0x2642a080ed01b2 0x4e01a800f0c3a 0x4c00882651161 0x460078099006a) (w 0x1eec4c680251121 0x1b440ac401382ca 0x36943c283670476 0x4141d08ce7174a))))) (q (q (q (q (w 0x21c08c81511002 0x11ac24c84a30f2a 0x135c28480ad0356 0x22643ef82e303a6) (w 0x150407c888b1136 0xc2dc861d019e 0xf403680cd0f76 0x385c3e540138026)) (q (w 0x3b400984f5131a 0x1e5402189a68027 0x385c549889104a6 0x2fc1fb86050b56) (w 0x224200cc541007a 0x226470b801909e2 0x2284067895f1116 0x26400780110026))) (q (q (w 0x16c00f89a48033 0xe7c1cb87df0a82 0x1504171877b18aa 0x2fc1ea888b019e) (w 0x16cc3028191007a 0x2264067895f0a82 0x4445080190026 0x1f0a008c00f0132)) (q (w 0x263432c82530266 0x13d409940138256 0x662068e170f96 0x4cc09180610219) (w 0x4c06c811501f2 0x660018019131a 0x13c4129812b0cb1 0x271c458803304ca)))) (q (q (q (w 0x196c34780990032 0x164007861d0022 0x385c00940118022 0xebc076808d0cfe) (w 0x1fd40e685628027 0xfdc21a804f091e 0x1eac05f82530112 0x187448b818711de)) (q (w 0x4c5268e1704ba 0x1d200cc0030a82 0x6400fc05d0cfe 0x97430e8ebb0e7a) (w 0x4e00180130226 0x1874009801f1241 0x2282009c00304ba 0xc12e8019803e))) (q (q (w 0x3c30e80990026 0x5c45e40138022 0x3ad435e873d15ae 0x334089854107be) (w 0x7c0764025839a 0x7e00180370c3a 0x246c06780250fdd 0x7c00982651242)) (q (w 0x6404c800f0022 0x44007861d006e 0x190406f400f8006 0x1fb200cc0030027) (w 0x3aec39e88d1009e 0xebc01b80190a82 0x6408986410006 0x2640078059075e)))))))) (q (q (q (q (q (q (w 0x3dc4443400f8022 0x34b47b386bd048a 0xff42d68c5701f6 0x11c07b40118226) (w 0x8fc00d8f1700c6 0x13c42e5812b0b5e 0xe7400888e301b6 0x241c46280c51206)) (q (w 0xc40b887eb120a 0x243404c867b014e 0x3c44a8003001e 0xac1bd80408033) (w 0x3144858019115a 0x3c04c8905121a 0x2b7c01782748033 0xd5c7b8825301d2))) (q (q (w 0x3da44718237048a 0x447088f670256 0x3142f38113073a 0x16ac3028907118a) (w 0x5c43f589051206 0x243400c80cf0062 0x2254001800f0132 0xdc03a4011801e)) (q (w 0x44456898100ba 0x3c48680190c3a 0x3c48186410006 0xc47a400f8006) (w 0x19a402688748023 0x1a042c580198a4a 0xc48a800f122e 0x55403f80c08037)))) (q (q (q (w 0x396c099401f829e 0x1a1c3e4811509f6 0x1962012c003001e 0x1fb2018c12b0402) (w 0x25c0da870915a6 0xccc40680ef12a6 0x13b4018823f001a 0x244400786870ab2)) (q (w 0xc0128113073a 0xc00d89150022 0x225a006c003112e 0x244427682dd1e5e) (w 0x34457802b0006 0x3c48a8011004a 0x2112006c6410006 0x3e400f4011802a))) (q (q (w 0x19a200dc1e909de 0x120a00fc525009a 0x48400740198032 0x940068004804b) (w 0x65c488400d801e 0xc6001800d112e 0x7fc05d80850185 0x68416887a3013a)) (q (w 0x6e408b8bb1037a 0x1fb4406836b0a9a 0x26407e81070036 0x25943c286d10e26) (w 0x3c095858b000a 0xc006839d1222 0x6c6a887c88037 0xc44b287850e0e))))) (q (q (q (q (w 0x3444b839d1222 0x162a00dc0030132 0x190400d40318256 0x19f400f401b8f82) (w 0x7e2c5800f10ea 0x3c2ac80250035 0x156401887c08037 0xc0098025801e)) (q (w 0x6c0a280248027 0x1af478640318006 0xff440681790106 0x3447287ed030a) (w 0x190400180990226 0x1a2c02781370b52 0x4ac01280310156 0x6c009800f09da))) (q (q (w 0x4e00180251916 0x3c00980a31115 0x1f02009c01b004a 0x7e0078559003e) (w 0xc00f801b0289 0x2444093880c804b 0x19040018099001a 0x13b409b8271016e)) (q (w 0x94345800d0c3a 0xc009801f001e 0xdc32080e0801b 0x6c006888b112e) (w 0x36001800f0ab2 0x2164249870902ed 0x2007c39b0c9e 0x124c35e80c9002e)))) (q (q (q (w 0x44c2a1800f10b2 0x1264088400183b2 0x7646fe8f5f17e6 0x1af401c8756801f) (w 0x62a1800110b2 0x4e0898d431369 0x1c4c38386c71699 0x3d0a00bc1130e92)) (q (w 0xd9c56e801b8366 0x125437582251ebe 0xe5400b85631eb6 0x44c4c980130732) (w 0x442009c51103b2 0x156c29f8f5f0036 0x44c4c985110026 0xe646a1401383b2))) (q (q (w 0x7642af873d002e 0x7e00680548037 0x3fc010824b00e1 0x394129802f0592) (w 0x9ac00340258256 0x8400a807100ae 0x1e09582010046 0xac4009801717bd)) (q (w 0x24b401f80711202 0x4a408181710fee 0x3449a858b121e 0x44c00984468043) (w 0x127401080d30132 0x9447880071266 0x40c48787f702e2 0x33409589350b16)))))) (q (q (q (q (q (w 0x24b4451801f0252 0x24640138641001a 0x3292003c003001a 0x24ca010c003001a) (w 0x96006890f1786 0x22ea017c05d00e9 0x52018c00d000e 0x8c05a826f0496)) (q (w 0xc409582010456 0x26640178934802b 0xc409580070047 0x54320800d0006) (w 0xc00680271232 0x1f5402588f0800f 0x71200ac007001a 0x3d2017c0070736))) (q (q (w 0x7462080d7031a 0x113c4eb80950012 0x49401d81df0982 0x2cc3d6401d808a) (w 0x129c21a801d00a6 0x400483f7102e 0x16bc11f8f1703b2 0x248c45d844f13ae)) (q (w 0x11401584f10b96 0x9c478891911ba 0x5413381131266 0x6001800d000e) (w 0x7600382e1034d 0x130421a80530331 0x3c5c1fb801d0f5a 0x248c45d85af047e)))) (q (q (q (w 0x73401584f10b96 0x99c08980010fee 0x24cc4788919002a 0x228c0018007001a) (w 0x1a1c00c4001801a 0x243c4998919004a 0x3400188f10002 0x7c03b82668003)) (q (w 0x34451890f081a 0x560008003000e 0x228c014802101d9 0xc00680150002) (w 0x3414e8006802b 0x1c32000c0150002 0x2f46e28bef01aa 0x5c00d8565001e))) (q (q (w 0x33c3fb80131326 0x3d9c6f9892d126a 0xae41cc89190b72 0x99c089892303b2) (w 0x1904001800d000e 0x246448788a3003e 0xc00680cd0002 0x247248816801f)) (q (w 0x228c4918939005e 0x9345ae8583036a 0x2c29280110cfa 0xb8c30e84eb000a) (w 0x23c40038003001a 0x840078001001a 0x1c006802c800b 0x14206801f0132))))) (q (w 0x1e00688bb000b 0x14000861d0045 0x19040068003006e 0xc00680071232) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h106 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743003 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3965 u91 91),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z822,Z1775,Z2804⟩,⟨⟨Z182,Z4044,Z182,Z182⟩,(R u85 Z1062 85),(R u101 Z1988 101),Z3304⟩,⟨⟨(R u106 Z505 106),(R (R Z4132 u107 107) u127 127),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1224,(R u101 Z2304 101),Z3575⟩,⟨Z698,Z1540,Z2486,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3985 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,Z908,Z1850,(R Z2880 u64 64)⟩,⟨⟨Z331,(R Z4063 u91 91),Z331,Z331⟩,(R u85 Z1105 85),Z2030,Z3328⟩,⟨⟨Z543,(R Z4152 u115 115),Z543,Z543⟩,(R (R Z1337 u89 89) u122 122),Z2365,Z3660⟩,⟨Z749,Z1563,(R (R Z2616 u49 49) u59 59),Z3909⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R u65 Z115 65),(R u65 Z115 65)⟩,Z946,(R u101 Z1892 101),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z403,(R Z4083 u107 107),Z403,Z403⟩,(R u85 Z1157 85),Z2056,Z3434⟩,⟨Z597,(R u124 Z1436 124),Z2388,Z3760⟩,⟨Z784,Z1646,Z2685,Z3927⟩⟩,⟨⟨⟨Z157,Z4026,Z157,Z157⟩,Z1029,(R u101 Z1936 101),Z3200⟩,⟨⟨(R Z481 u42 42),(R Z4104 u107 107),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1199,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3514⟩,⟨Z647,Z1511,(R Z2459 u64 64),Z3826⟩,⟨Z806,Z1728,Z2764,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3971 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,Z830,(R (R Z1815 u107 107) u115 115),Z2813⟩,⟨⟨Z186,(R Z4049 u127 127),Z186,Z186⟩,(R u85 Z1068 85),(R u101 Z1998 101),(R u124 Z3308 124)⟩,⟨⟨Z516,Z4136,Z516,Z516⟩,Z1228,Z2329,Z3614⟩,⟨Z709,Z1544,(R Z2564 u49 49),Z3896⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,Z1860,(R Z2885 u64 64)⟩,⟨⟨Z335,Z4067,Z335,Z335⟩,(R u85 Z1109 85),Z2044,Z3339⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,Z1358,Z2369,Z3668⟩,⟨Z769,Z1582,Z2647,Z3914⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4013,(R u65 Z125 65),(R u65 Z125 65)⟩,Z957,(R u101 Z1898 101),(R u124 (R u123 Z3084 123) 124)⟩,⟨⟨(R u1 Z411 1),Z4087,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1168 85),Z2060,Z3447⟩,⟨Z605,(R u124 Z1440 124),Z2394,Z3764⟩,⟨Z788,Z1654,Z2689,Z3932⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,Z1033,(R u101 Z1940 101),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u106 Z489 106),Z4108,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1206,(R (R Z2196 u41 41) u59 59),Z3524⟩,⟨Z657,Z1515,Z2464,Z3830⟩,⟨Z810,Z1751,Z2769,(R Z3951 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3976,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 (R u65 Z868 65) 85),(R Z1839 u44 44),Z2824⟩,⟨⟨Z284,(R Z4053 u91 91),Z284,Z284⟩,Z1076,Z2016,Z3317⟩,⟨⟨Z521,(R Z4141 u115 115),Z521,Z521⟩,Z1288,Z2344,Z3618⟩,⟨Z719,Z1550,Z2586,Z3900⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3997 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,Z1866,Z2900⟩,⟨⟨Z359,(R Z4072 u115 115),Z359,Z359⟩,Z1129,Z2048,Z3399⟩,⟨⟨(R Z587 u44 44),Z4163,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u106 Z2373 106),Z3719⟩,⟨Z774,(R Z1627 u28 28),Z2653,Z3919⟩⟩,⟨⟨⟨Z139,Z4017,Z139,Z139⟩,Z1001,(R u37 Z1907 37),(R u124 Z3095 124)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4092,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1182,(R u106 Z2158 106),Z3467⟩,⟨Z615,(R u85 Z1481 85),Z2417,Z3789⟩,⟨Z792,Z1659,(R u124 Z2693 124),Z3936⟩⟩,⟨⟨⟨Z174,Z4035,Z174,Z174⟩,Z1038,(R u37 Z1961 37),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z497,(R Z4113 u127 127),Z497,Z497⟩,Z1216,(R u124 (R u106 Z2263 106) 124),Z3550⟩,⟨(R Z669 u69 69),Z1529,Z2474,Z3861⟩,⟨Z814,(R u106 Z1755 106),Z2791,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3981,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R Z1843 u44 44),Z2842⟩,⟨⟨(R Z297 u69 69),(R (R Z4058 u91 91) u115 115),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1081 21),Z2025,Z3323⟩,⟨⟨Z532,(R Z4147 u127 127),Z532,Z532⟩,Z1326,Z2358,Z3652⟩,⟨Z723,Z1558,(R (R Z2592 u113 113) u122 122),Z3904⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4001,(R u1 Z89 1),(R u1 Z89 1)⟩,Z941,(R u37 (R Z1888 u5 5) 37),Z2908⟩,⟨⟨Z397,Z4077,Z397,Z397⟩,(R u21 Z1142 21),Z2052,Z3427⟩,⟨(R (R Z591 u28 28) u44 44),Z1432,Z2382,Z3746⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),Z2660,Z3923⟩⟩,⟨⟨⟨Z150,Z4021,Z150,Z150⟩,(R Z1015 u28 28),(R u101 Z1932 101),(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨Z470,Z4099,Z470,Z470⟩,Z1193,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z3508⟩,⟨Z621,Z1501,Z2435,Z3817⟩,⟨Z796,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3942⟩⟩,⟨⟨⟨Z178,(R Z4040 u107 107),Z178,Z178⟩,(R u21 Z1044 21),Z1983,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u106 Z501 106),(R Z4127 u107 107),(R u106 Z501 106),(R u106 Z501 106)⟩,Z1220,Z2267,Z3569⟩,⟨Z690,Z1536,Z2481,Z3875⟩,⟨Z818,Z1770,Z2796,Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3966,(R u65 Z19 65),(R u65 Z19 65)⟩,Z823,Z1782,Z2806⟩,⟨⟨Z183,Z4045,Z183,Z183⟩,(R u85 Z1064 85),(R u101 Z1995 101),Z3305⟩,⟨⟨Z506,Z4133,Z506,Z506⟩,Z1225,(R u101 Z2311 101),Z3577⟩,⟨Z701,Z1541,Z2487,Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3986 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,Z920,Z1851,(R Z2881 u64 64)⟩,⟨⟨Z332,(R (R Z4064 u91 91) u127 127),Z332,Z332⟩,(R u85 Z1106 85),Z2031,Z3333⟩,⟨⟨(R (R Z561 u91 91) u107 107),(R (R Z4153 u115 115) u127 127),(R (R Z561 u91 91) u107 107),(R (R Z561 u91 91) u107 107)⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z2366 106),Z3663⟩,⟨Z754,Z1566,(R (R Z2618 u49 49) u59 59),Z3910⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R u65 Z116 65),(R u65 Z116 65)⟩,Z953,(R u101 Z1894 101),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z404,(R Z4084 u107 107),Z404,Z404⟩,(R u85 Z1158 85),Z2057,Z3436⟩,⟨Z599,Z1437,Z2389,Z3761⟩,⟨Z785,Z1647,Z2686,Z3928⟩⟩,⟨⟨⟨Z158,(R Z4027 u115 115),Z158,Z158⟩,Z1030,(R u101 Z1937 101),Z3204⟩,⟨⟨(R Z484 u42 42),Z4105,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1200,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3515⟩,⟨Z648,Z1512,(R (R Z2460 u44 44) u64 64),Z3827⟩,⟨Z807,(R Z1737 u42 42),Z2765,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 (R u1 Z836 1) 21),(R (R Z1817 u107 107) u115 115),Z2814⟩,⟨⟨Z187,(R Z4050 u91 91),Z187,Z187⟩,(R u85 Z1069 85),(R u101 Z1999 101),(R u124 Z3309 124)⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,Z1229,Z2332,Z3615⟩,⟨Z713,Z1545,Z2579,Z3897⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3992,(R u65 Z67 65),(R u65 Z67 65)⟩,Z927,Z1861,Z2897⟩,⟨⟨Z336,(R Z4069 u107 107),Z336,Z336⟩,(R u85 Z1110 85),Z2045,Z3341⟩,⟨⟨Z567,Z4159,Z567,Z567⟩,(R (R Z1362 u25 25) u28 28),Z2370,Z3670⟩,⟨Z771,Z1587,Z2648,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,Z968,(R u101 Z1901 101),(R u124 (R u123 Z3085 123) 124)⟩,⟨⟨(R u65 Z434 65),Z4088,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),Z2061,Z3452⟩,⟨Z612,(R Z1441 u91 91),Z2399,Z3783⟩,⟨Z789,Z1655,(R u124 Z2690 124),(R Z3933 u115 115)⟩⟩,⟨⟨⟨Z164,Z4032,Z164,Z164⟩,Z1034,Z1958,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z492 106),Z4109,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1213,(R u106 Z2260 106),Z3525⟩,⟨(R Z665 u69 69),Z1516,Z2465,Z3831⟩,⟨Z811,(R u106 Z1752 106),Z2777,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3977,(R u65 Z32 65),(R u65 Z32 65)⟩,Z883,(R Z1840 u44 44),Z2829⟩,⟨⟨Z287,(R (R Z4055 u91 91) u107 107),Z287,Z287⟩,(R u21 Z1077 21),Z2017,Z3318⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,Z1305,Z2345,Z3619⟩,⟨Z720,Z1553,(R (R Z2588 u113 113) u122 122),Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,Z933,Z1868,Z2905⟩,⟨⟨Z378,Z4073,Z378,Z378⟩,(R u21 Z1131 21),Z2049,Z3412⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4164 u127 127),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2374 106),Z3721⟩,⟨Z775,(R (R Z1628 u28 28) u64 64),Z2654,Z3920⟩⟩,⟨⟨⟨Z141,(R Z4018 u91 91),Z141,Z141⟩,(R Z1011 u28 28),(R u37 Z1908 37),(R u124 Z3096 124)⟩,⟨⟨Z459,Z4094,Z459,Z459⟩,Z1187,(R u106 Z2161 106),Z3488⟩,⟨Z616,(R u85 Z1487 85),(R (R Z2431 u107 107) u127 127),Z3791⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),(R Z2696 u115 115),Z3938⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,Z1039,(R u37 Z1969 37),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u106 Z498 106),(R Z4124 u107 107),(R u106 Z498 106),(R u106 Z498 106)⟩,Z1217,(R u106 Z2264 106),Z3563⟩,⟨(R Z670 u69 69),Z1530,Z2475,Z3866⟩,⟨Z815,(R u106 Z1758 106),Z2792,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,Z898,(R Z1844 u44 44),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R Z298 u69 69),(R Z4059 u91 91),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1085 21),Z2026,Z3325⟩,⟨⟨Z534,(R Z4148 u115 115),Z534,Z534⟩,Z1328,Z2359,Z3654⟩,⟨Z724,Z1559,(R Z2593 u122 122),Z3905⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,Z943,(R u101 Z1889 101),Z2909⟩,⟨⟨Z400,(R Z4078 u127 127),Z400,Z400⟩,(R u21 Z1143 21),Z2053,Z3428⟩,⟨Z593,(R u124 Z1433 124),Z2383,Z3756⟩,⟨Z781,(R (R Z1632 u28 28) u64 64),Z2663,(R Z3924 u91 91)⟩⟩,⟨⟨⟨Z152,Z4022,Z152,Z152⟩,Z1018,(R u101 Z1933 101),Z3158⟩,⟨⟨Z471,Z4100,Z471,Z471⟩,Z1195,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3509⟩,⟨Z622,Z1503,Z2437,Z3820⟩,⟨Z797,Z1712,(R u101 (R u85 Z2736 85) 101),Z3943⟩⟩,⟨⟨⟨Z179,Z4041,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u124 Z3301 124)⟩,⟨⟨Z502,(R Z4128 u107 107),Z502,Z502⟩,Z1221,(R u124 Z2268 124),Z3570⟩,⟨Z692,Z1537,Z2482,Z3880⟩,⟨Z819,Z1771,Z2797,Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z824,Z1785,Z2811⟩,⟨⟨Z184,Z4046,Z184,Z184⟩,(R u85 Z1065 85),(R u101 Z1996 101),Z3306⟩,⟨⟨Z512,(R Z4134 u115 115),Z512,Z512⟩,Z1226,(R u101 Z2317 101),Z3578⟩,⟨Z704,Z1542,Z2541,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3987,(R u65 Z63 65),(R u65 Z63 65)⟩,Z922,Z1855,(R Z2883 u64 64)⟩,⟨⟨Z333,Z4065,Z333,Z333⟩,(R u85 Z1107 85),Z2042,Z3335⟩,⟨⟨(R (R Z563 u91 91) u107 107),Z4154,(R (R Z563 u91 91) u107 107),(R (R Z563 u91 91) u107 107)⟩,(R (R Z1339 u89 89) u122 122),(R u106 Z2367 106),Z3665⟩,⟨Z763,Z1571,(R Z2619 u59 59),(R Z3911 u115 115)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4009,(R u65 Z117 65),(R u65 Z117 65)⟩,Z954,(R u101 Z1895 101),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z405,Z4085,Z405,Z405⟩,(R u85 Z1159 85),Z2058,Z3437⟩,⟨Z600,(R u124 Z1438 124),Z2390,Z3762⟩,⟨Z786,Z1648,(R u124 Z2687 124),(R Z3930 u107 107)⟩⟩,⟨⟨⟨Z159,Z4028,Z159,Z159⟩,Z1031,(R u101 Z1938 101),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1201,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3517⟩,⟨Z650,Z1513,(R (R Z2461 u44 44) u64 64),Z3828⟩,⟨Z808,(R u106 Z1749 106),Z2767,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R u1 Z842 1) 21),Z1818,Z2815⟩,⟨⟨Z188,(R Z4051 u91 91),Z188,Z188⟩,(R u85 Z1073 85),Z2009,Z3310⟩,⟨⟨Z519,Z4139,Z519,Z519⟩,Z1230,Z2333,Z3616⟩,⟨Z717,Z1546,Z2580,Z3898⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z929,Z1862,Z2898⟩,⟨⟨Z344,Z4070,Z344,Z344⟩,(R u85 Z1111 85),Z2046,Z3351⟩,⟨⟨Z570,(R Z4160 u127 127),Z570,Z570⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2371,Z3680⟩,⟨Z772,(R (R Z1605 u91 91) u127 127),Z2650,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4015 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z988 u91 91) u115 115),(R u101 (R Z1904 u69 69) 101),(R u124 (R u123 Z3087 123) 124)⟩,⟨⟨(R u65 Z437 65),(R Z4089 u115 115),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u106 Z2154 106),Z3458⟩,⟨Z613,(R u21 Z1461 21),Z2401,Z3784⟩,⟨Z790,Z1657,(R u124 Z2691 124),Z3934⟩⟩,⟨⟨⟨Z172,(R Z4033 u127 127),Z172,Z172⟩,Z1036,(R u37 Z1959 37),(R Z3210 u122 122)⟩,⟨⟨(R u106 Z495 106),Z4110,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1214,(R u124 (R u106 Z2261 106) 124),Z3540⟩,⟨(R Z666 u69 69),Z1517,Z2469,Z3832⟩,⟨Z812,(R u106 Z1753 106),Z2778,Z3953⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3979,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,Z1841,Z2830⟩,⟨⟨Z288,(R Z4056 u91 91),Z288,Z288⟩,(R u21 Z1078 21),Z2019,Z3321⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,(R (R Z1309 u25 25) u28 28),(R Z2354 u42 42),Z3620⟩,⟨Z721,Z1554,(R (R Z2589 u113 113) u122 122),(R Z3902 u91 91)⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,Z934,Z1869,Z2906⟩,⟨⟨Z386,Z4074,Z386,Z386⟩,(R u21 Z1133 21),Z2050,Z3415⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4167 u127 127),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1367 u25 25) u59 59),Z2375,Z3722⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),Z2657,Z3921⟩⟩,⟨⟨⟨Z146,Z4019,Z146,Z146⟩,(R Z1013 u28 28),(R u37 Z1909 37),(R u124 Z3097 124)⟩,⟨⟨Z460,Z4095,Z460,Z460⟩,Z1190,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z3491⟩,⟨Z617,(R (R Z1496 u89 89) u125 125),(R (R Z2433 u107 107) u127 127),Z3792⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),Z2700,(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z176,Z4037,Z176,Z176⟩,Z1040,(R u37 Z1971 37),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z499,(R Z4125 u107 107),Z499,Z499⟩,Z1218,(R u124 (R u106 Z2265 106) 124),Z3564⟩,⟨Z671,Z1532,Z2476,Z3868⟩,⟨Z816,Z1761,Z2793,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,Z1847,Z2859⟩,⟨⟨Z300,(R Z4060 u91 91),Z300,Z300⟩,(R u85 Z1103 85),Z2028,Z3326⟩,⟨⟨Z538,(R Z4149 u115 115),Z538,Z538⟩,Z1331,(R u106 Z2361 106),Z3656⟩,⟨Z745,Z1560,Z2613,Z3906⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4003 u115 115),(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,(R u101 Z1890 101),Z2910⟩,⟨⟨Z401,Z4079,Z401,Z401⟩,Z1154,Z2054,Z3432⟩,⟨Z594,Z1434,Z2385,Z3758⟩,⟨Z782,Z1641,Z2666,Z3925⟩⟩,⟨⟨⟨Z155,(R Z4024 u107 107),Z155,Z155⟩,Z1019,(R u101 Z1934 101),Z3178⟩,⟨⟨Z473,(R Z4101 u127 127),Z473,Z473⟩,Z1196,(R (R u106 Z2169 106) u122 122),Z3510⟩,⟨(R Z644 u5 5),Z1504,(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z804,Z1724,(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩,⟨⟨⟨Z180,Z4042,Z180,Z180⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u124 Z3302 124)⟩,⟨⟨(R u106 Z503 106),(R Z4129 u107 107),(R u106 Z503 106),(R u106 Z503 106)⟩,Z1222,(R u124 Z2269 124),Z3572⟩,⟨Z694,Z1538,Z2483,Z3881⟩,⟨Z820,Z1773,Z2802,Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,Z827,Z1798,Z2812⟩,⟨⟨Z185,Z4048,Z185,Z185⟩,(R u85 Z1066 85),(R u101 Z1997 101),(R u124 Z3307 124)⟩,⟨⟨Z515,Z4135,Z515,Z515⟩,Z1227,(R (R Z2325 u105 105) u125 125),Z3579⟩,⟨Z707,Z1543,Z2560,Z3895⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3988,(R u65 Z64 65),(R u65 Z64 65)⟩,Z923,Z1856,(R Z2884 u64 64)⟩,⟨⟨Z334,Z4066,Z334,Z334⟩,(R u85 Z1108 85),Z2043,Z3337⟩,⟨⟨(R (R Z564 u91 91) u107 107),Z4155,(R (R Z564 u91 91) u107 107),(R (R Z564 u91 91) u107 107)⟩,(R Z1340 u122 122),(R u106 Z2368 106),Z3666⟩,⟨Z765,Z1572,(R (R Z2620 u49 49) u59 59),Z3913⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R u65 Z118 65),(R u65 Z118 65)⟩,Z956,(R u101 Z1896 101),(R u124 (R u123 Z3083 123) 124)⟩,⟨⟨(R u1 Z408 1),Z4086,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1166 85),Z2059,Z3439⟩,⟨Z603,(R u124 Z1439 124),Z2392,Z3763⟩,⟨Z787,Z1653,(R u124 Z2688 124),Z3931⟩⟩,⟨⟨⟨Z160,Z4029,Z160,Z160⟩,Z1032,(R u101 Z1939 101),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z488,(R Z4107 u115 115),Z488,Z488⟩,Z1202,(R (R Z2195 u44 44) u59 59),Z3521⟩,⟨Z656,Z1514,Z2463,Z3829⟩,⟨Z809,Z1750,Z2768,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R u65 Z862 65) 85),Z1837,Z2823⟩,⟨⟨Z190,(R Z4052 u91 91),Z190,Z190⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R Z3314 u127 127)⟩,⟨⟨Z520,(R Z4140 u127 127),Z520,Z520⟩,Z1232,Z2343,Z3617⟩,⟨Z718,Z1547,Z2583,Z3899⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,Z930,Z1865,Z2899⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,Z1128,Z2047,Z3388⟩,⟨⟨(R Z586 u28 28),(R Z4161 u127 127),(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u106 Z2372 106),Z3716⟩,⟨Z773,Z1606,Z2651,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4016 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,(R u37 Z1906 37),(R u124 (R u123 Z3088 123) 124)⟩,⟨⟨(R u65 Z443 65),(R Z4090 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1180,(R u106 Z2156 106),Z3465⟩,⟨Z614,(R u85 Z1475 85),Z2412,Z3787⟩,⟨Z791,Z1658,Z2692,Z3935⟩⟩,⟨⟨⟨Z173,(R Z4034 u91 91),Z173,Z173⟩,Z1037,(R u37 Z1960 37),Z3231⟩,⟨⟨Z496,Z4112,Z496,Z496⟩,Z1215,(R u106 Z2262 106),Z3545⟩,⟨(R Z668 u69 69),Z1527,Z2471,Z3854⟩,⟨Z813,Z1754,Z2790,(R Z3954 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3980 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R Z1842 u44 44),Z2832⟩,⟨⟨(R Z296 u69 69),(R Z4057 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1080 21),Z2022,Z3322⟩,⟨⟨Z531,Z4146,Z531,Z531⟩,Z1325,(R u106 Z2356 106),Z3632⟩,⟨Z722,Z1557,(R (R Z2591 u113 113) u122 122),Z3903⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,Z936,Z1870,Z2907⟩,⟨⟨Z396,Z4075,Z396,Z396⟩,(R u21 Z1141 21),Z2051,Z3417⟩,⟨(R (R Z590 u28 28) u44 44),Z1431,Z2379,Z3724⟩,⟨Z778,(R Z1630 u64 64),Z2659,Z3922⟩⟩,⟨⟨⟨Z149,Z4020,Z149,Z149⟩,(R Z1014 u28 28),(R u37 Z1913 37),(R u124 Z3098 124)⟩,⟨⟨Z462,Z4096,Z462,Z462⟩,Z1191,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z3505⟩,⟨Z618,Z1500,(R (R Z2434 u107 107) u127 127),Z3816⟩,⟨Z795,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3940⟩⟩,⟨⟨⟨Z177,Z4038,Z177,Z177⟩,Z1041,(R u37 Z1972 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u106 Z500 106),(R (R Z4126 u107 107) u115 115),(R u106 Z500 106),(R u106 Z500 106)⟩,Z1219,(R u124 Z2266 124),Z3568⟩,⟨Z684,Z1533,Z2477,Z3874⟩,⟨Z817,Z1765,Z2794,(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z906,Z1848,Z2869⟩,⟨⟨(R Z326 u5 5),(R Z4061 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1104 85),Z2029,Z3327⟩,⟨⟨Z539,(R Z4150 u115 115),Z539,Z539⟩,(R (R Z1336 u89 89) u122 122),(R u106 Z2362 106),Z3658⟩,⟨Z747,Z1562,(R (R Z2615 u49 49) u59 59),(R Z3908 u107 107)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4004 u115 115),(R u1 Z103 1),(R u1 Z103 1)⟩,Z945,(R u101 Z1891 101),Z2911⟩,⟨⟨Z402,Z4080,Z402,Z402⟩,(R u85 Z1156 85),Z2055,Z3433⟩,⟨Z596,(R u124 Z1435 124),Z2387,Z3759⟩,⟨Z783,Z1644,(R u124 Z2684 124),Z3926⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,Z1027,(R u101 Z1935 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z476,(R Z4102 u127 127),Z476,Z476⟩,Z1197,Z2188,Z3512⟩,⟨Z645,Z1506,(R (R Z2458 u44 44) u64 64),Z3825⟩,⟨Z805,Z1725,Z2753,(R Z3945 u91 91)⟩⟩,⟨⟨⟨Z181,(R Z4043 u115 115),Z181,Z181⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u124 Z3303 124)⟩,⟨⟨(R u106 Z504 106),(R Z4131 u107 107),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1223,(R u37 Z2278 37),Z3574⟩,⟨Z697,Z1539,Z2484,Z3883⟩,⟨Z821,Z1774,Z2803,Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
