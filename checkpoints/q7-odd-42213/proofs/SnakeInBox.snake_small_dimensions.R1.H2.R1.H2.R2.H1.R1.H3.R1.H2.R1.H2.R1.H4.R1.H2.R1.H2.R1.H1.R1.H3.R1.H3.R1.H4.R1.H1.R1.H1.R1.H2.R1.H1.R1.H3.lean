import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 100067638165556) (lf 106113677910169) (lf 106113677910169)) (lf 139100905906333) (lf 1843297)) (node (node (lf 92918464454791) (lf 3277145) (lf 92918464454791) (lf 92918464454791)) (node (lf 10920688686960707141640) (lf 15301640264) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 680003) (lf 136904835899561)) (node (node (lf 10537312403) (lf 85771570872336) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 7449747535) (lf 1007715)) (node (node (lf 102815008792731) (lf 98966650126366) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 104576584825608357357961242) (lf 141304224751841))) (node (node (node (lf 4630585349) (lf 3391797) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 12214362166) (lf 1335331) (lf 1335331)) (lf 69823216672799) (lf 1153045214564941984)) (node (node (lf 918828891648401540) (lf 3391845) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8560118009301034107016) (lf 139652339056726) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687948871) (lf 62129722662957)) (node (node (lf 47830836387863) (lf 131951059927056) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 62127843434569) (lf 2089143)) (node (node (lf 85837127663781805736230924) (lf 11275624488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 106115288604825) (lf 139103322218715) (lf 3227907))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 117660629778496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1581121) (lf 129757943210148)) (node (node (lf 927837191354310790) (lf 3211631) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7315234853) (lf 15772467302) (lf 7315234853) (lf 7315234853)) (lf 745549) (lf 1957999)) (node (node (lf 100615582834823) (lf 123155503644696) (lf 100615582834823) (lf 100615582834823)) (lf 7084346957107568115856) (lf 132506252353681) (lf 14020088513050675347516)) (node (node (lf 86441664369572614550765582) (lf 15033720928) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 35738222026805) (lf 1826911) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3162443) (lf 11208417415) (lf 11208417415)) (node (lf 30239321546759) (lf 15301640259) (lf 30239321546759) (lf 30239321546759)) (lf 106115557171361) (lf 57731273269289)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (node (lf 4228243495) (lf 16913465468) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 13577312605488510992464)) (node (node (lf 101715631349911) (lf 10469531676) (lf 101715631349911) (lf 101715631349911)) (lf 103916265447573) (lf 5839052823) (lf 1720444884831944766)) (node (node (lf 53328528793617) (lf 17046986878) (lf 53328528793617) (lf 53328528793617)) (lf 95509714816837451367415836) (lf 140202833862875) (lf 3375389)))) (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 123708011454623) (lf 12080185396) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 6510223393)) (node (node (lf 92919001325701) (lf 3178845) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920940892388331913224) (lf 16107044936) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 1613893) (lf 1117020816129425576)) (node (node (lf 10537345173) (lf 92368640737296) (lf 10537345173) (lf 10537345173)) (lf 62126769446959) (lf 100949364644900102929432590) (lf 811059)) (node (node (lf 981871590655615122) (lf 13087522846) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 122060556427418) (lf 141304224555201))) (node (node (node (lf 78582687194285503361908741) (lf 3522869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 811043) (lf 123157516910646) (lf 811043) (lf 811043)) (lf 106115691405471) (lf 6913040483)) (node (node (lf 25840603766799) (lf 3359079) (lf 25840603766799) (lf 25840603766799)) (node (lf 1532077) (lf 15772418144) (lf 1532077) (lf 1532077)) (lf 1035945575865442498) (lf 68726792429613)) (node (node (lf 47832446984211) (lf 85772107743256) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607919) (lf 62128917192781) (lf 17249018089)) (node (node (lf 103914386186389) (lf 12215148598) (lf 103914386186389) (lf 103914386186389)) (lf 7084382990303170461848) (lf 139103053766813) (lf 3318163))) (node (node (node (lf 2617368583) (lf 3506497) (lf 2617368583) (lf 2617368583)) (node (lf 125906229469349) (lf 12885778496) (lf 125906229469349) (lf 125906229469349)) (lf 1441187619047702576) (lf 1892455)) (node (node (lf 82209907429036952849055752) (lf 3375473) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 1794253) (lf 69826572574799)) (node (node (lf 118208171532435) (lf 15771828248) (lf 118208171532435) (lf 118208171532435)) (lf 3557187603) (lf 6107586579) (lf 14020088509751603462204)) (node (node (lf 8191075032088930599054) (lf 15436374118) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 68723570860085) (lf 69825498701903) (lf 3391763))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 56628540137479) (lf 1925187) (lf 56628540137479) (lf 56628540137479)) (lf 141300197728417) (lf 62129453998121)) (node (node (lf 15944596496403) (lf 3416479) (lf 15944596496403) (lf 15944596496403)) (lf 7449600047) (lf 100344827939109294114897932) (lf 141303419347121)) (node (node (lf 101715631349897) (lf 123155772080156) (lf 101715631349897) (lf 101715631349897)) (lf 103366241058964) (lf 12617996332616565440534) (lf 141304358887615)) (node (node (lf 53328528777241) (lf 11274838056) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665309) (lf 123710025162911) (lf 3359007)))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 126455917625396) (lf 106113677893777) (lf 106113677893777)) (lf 35738356211743) (lf 123710025212065)) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 128104984289445) (lf 123159664394326) (lf 128104984289445) (lf 128104984289445)) (lf 15369609413) (lf 909419)) (node (node (lf 99516339626117) (lf 9664225296) (lf 99516339626117) (lf 99516339626117)) (lf 62125695672361) (lf 14027448463) (lf 8389566517)) (node (node (lf 1286173) (lf 125354929586206) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 68725987057741) (lf 141303419248833))) (node (node (node (lf 13221568645) (lf 3473719) (lf 13221568645) (lf 13221568645)) (node (lf 29140078370853) (lf 15772074038) (lf 29140078370853) (lf 29140078370853)) (lf 106115691307167) (lf 107598678076773038304280644)) (node (node (lf 87420906365063) (lf 3506535) (lf 87420906365063) (lf 87420906365063)) (node (lf 1532067) (lf 139653010145376) (lf 1532067) (lf 1532067)) (lf 4899528773) (lf 132507057823917)) (node (node (lf 47832446984199) (lf 92369177608216) (lf 47832446984199) (lf 47832446984199)) (lf 132503030833321) (lf 62127843385361) (lf 8523849851)) (node (node (lf 121508719730829) (lf 1597475) (lf 121508719730829) (lf 121508719730829)) (lf 4228358203) (lf 139103322218701) (lf 3449251))) (node (node (node (lf 4765048839) (lf 3227973) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 138551351017536) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187618913386528) (lf 13208364209916567142438)) (node (node (lf 7674638256168252850316) (lf 3482023) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 15906218149) (lf 2031851) (lf 15906218149) (lf 15906218149)) (lf 1925327) (lf 110620845065368920025317422)) (node (node (lf 7896026205551422750854) (lf 139648178307096) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 33538661834789) (lf 1605780) (lf 140754468831420)) (node (node (lf 1318945) (lf 1925283) (lf 1318945) (lf 1318945)) (lf 68723839311925) (lf 69825364451359) (lf 3277079))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 22541666164741) (lf 22541666164741)) (node (lf 100617059377319) (lf 2031683) (lf 100617059377319) (lf 100617059377319)) (lf 9445602264933595545776) (lf 132506789404901)) (node (node (lf 29139004497941) (lf 3359103) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 14832738501) (lf 8892402629997261095088)) (node (node (lf 828750302635278472) (lf 15771861020) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579116744491030) (lf 6510272537) (lf 141304359002337)) (node (node (lf 35736342700049) (lf 123156577386536) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138589) (lf 140202699612375) (lf 3178789)))) (node (node (node (node (lf 873787397950718084) (lf 3440943) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863905425) (lf 16644472884) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148511) (lf 141302345474209)) (node (node (lf 95118293082253) (lf 3514795) (lf 95118293082253) (lf 95118293082253)) (node (lf 8560118009301034123428) (lf 15772336214) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1630279) (lf 1958123)) (node (node (lf 6641530511650192507012) (lf 123154966773776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 62126769446953) (lf 14966972559) (lf 2040023)) (node (node (lf 51129505521685) (lf 16644292638) (lf 51129505521685) (lf 51129505521685)) (lf 136902151184565) (lf 12839366271999406604316) (lf 9482770506746634698944))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 55528088969221) (lf 139650191573046) (lf 55528088969221) (lf 55528088969221)) (lf 105015642808479) (lf 130307766132901)) (node (node (lf 113810124972175) (lf 3178861) (lf 113810124972175) (lf 113810124972175)) (node (lf 3288703013) (lf 16644866148) (lf 3288703013) (lf 3288703013)) (lf 4899512329) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 10201096216) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 123709085573265) (lf 8523833403)) (node (node (lf 8117414157133615890572) (lf 1335368) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107355) (lf 14832738461) (lf 3383707))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 14362001475) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 141300197744825) (lf 57731273498697)) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 17047576702) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 10330320810210796666888) (lf 92369446043676) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11363716799950764785684) (lf 6376054867) (lf 2089087)) (node (node (lf 53328528793629) (lf 2031779) (lf 53328528793629) (lf 53328528793629)) (lf 33538661785629) (lf 69825364353055) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3539287) (lf 40134926016521) (lf 40134926016521)) (node (lf 8486322024707295297670) (lf 17046683715) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9445602263833815416992) (lf 132506789404841)) (node (node (lf 86321931657363) (lf 3473791) (lf 86321931657363) (lf 86321931657363)) (lf 12819226767) (lf 15906480269) (lf 1007733)) (node (node (lf 32437673631771) (lf 139648446742556) (lf 32437673631771) (lf 32437673631771)) (lf 1396149973036613654) (lf 189122443018264) (lf 141304358904033)) (node (node (lf 88521357631633) (lf 131952670539816) (lf 88521357631633) (lf 88521357631633)) (lf 139101174472861) (lf 9371954918371161194654) (lf 3162407))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 155653) (lf 155653)) (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (lf 7084401006900703232156) (lf 6510338141)) (node (node (lf 92919001325703) (lf 3293529) (lf 92919001325703) (lf 92919001325703)) (node (lf 10920940892388331929636) (lf 15435874376) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 811075) (lf 136905372803241)) (node (node (lf 12147925139) (lf 86871082516496) (lf 12147925139) (lf 12147925139)) (lf 35737416622121) (lf 7449731143) (lf 1007699)) (node (node (lf 120407194837147) (lf 100066161770526) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719541) (lf 14967087323) (lf 141304224751809))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (node (lf 303139) (lf 13087719478) (lf 303139) (lf 303139)) (lf 69823216607263) (lf 9445746397716005126304)) (node (node (lf 918828892453707908) (lf 3424613) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 385069) (lf 125359358771296) (lf 385069) (lf 385069)) (lf 56630687883271) (lf 68727060930637)) (node (node (lf 30238247673863) (lf 16644177936) (lf 30238247673863) (lf 30238247673863)) (lf 97318524493969) (lf 62128917192783) (lf 1892567)) (node (node (lf 88521223397525) (lf 12080021539) (lf 88521223397525) (lf 88521223397525)) (lf 136902151184553) (lf 123709890977949) (lf 3252619))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1543577607) (lf 1543577607)) (node (lf 99517413531813) (lf 123158187999296) (lf 99517413531813) (lf 99517413531813)) (lf 35738356260913) (lf 127558718357668)) (node (node (lf 1187857) (lf 3244399) (lf 1187857) (lf 1187857)) (node (lf 7315365933) (lf 131956831289446) (lf 7315365933) (lf 7315365933)) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 118207768879239) (lf 125354526933016) (lf 118207768879239) (lf 118207768879239)) (lf 8855301943827497320616) (lf 1080978823360118928) (lf 14020088513050675216444)) (node (node (lf 122606218043535) (lf 15301640227) (lf 122606218043535) (lf 122606218043535)) (lf 35738222026781) (lf 69825498701915) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3195211) (lf 13355901063) (lf 13355901063)) (node (lf 56628540153895) (lf 15302418532) (lf 56628540153895) (lf 56628540153895)) (lf 141300197728441) (lf 62129454227529)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (node (lf 3154436111) (lf 17047683198) (lf 3154436111) (lf 3154436111)) (lf 7315497029) (lf 13577312605488510992432)) (node (node (lf 101715094462601) (lf 13087506460) (lf 101715094462601) (lf 101715094462601)) (lf 103366442524836) (lf 52232641470535) (lf 1720444884026638398)) (node (node (lf 53330676293663) (lf 98967321215016) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 123710025195679) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 88521223381137) (lf 117659824472116) (lf 88521223381137) (lf 88521223381137)) (lf 35738356244535) (lf 12986944728738600452128)) (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (node (lf 92919941079177) (lf 2031688) (lf 92919941079177) (lf 92919941079177)) (lf 55530505183301) (lf 1117024664621465768)) (node (node (lf 99516071190661) (lf 98965710602256) (lf 99516071190661) (lf 99516071190661)) (lf 62125695688721) (lf 14027448519) (lf 679987)) (node (node (lf 981886983952629915) (lf 10603790366) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288719513) (lf 1810525) (lf 141303956250849))) (node (node (node (lf 9463472261) (lf 3359031) (lf 9463472261) (lf 9463472261)) (node (lf 1351843) (lf 125356540198966) (lf 1351843) (lf 1351843)) (lf 140200686117051) (lf 106993846205060452603936802)) (node (node (lf 43432789811215) (lf 3408231) (lf 43432789811215) (lf 43432789811215)) (node (lf 1925293) (lf 131956428636256) (lf 1925293) (lf 1925293)) (lf 1035941177349128326) (lf 110016382146554406048989228)) (node (node (lf 30238650327047) (lf 86871619387416) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849681) (lf 53331750395921) (lf 17249018041)) (node (node (lf 121508719730843) (lf 12885426211) (lf 121508719730843) (lf 121508719730843)) (lf 9150449853405433594024) (lf 15101305037) (lf 3326211))) (node (node (node (lf 4764852231) (lf 3522881) (lf 4764852231) (lf 4764852231)) (node (lf 99517413499013) (lf 15772155968) (lf 99517413499013) (lf 99517413499013)) (lf 1441187619047702560) (lf 13208364209916567371846)) (node (node (lf 114908697059465) (lf 3408241) (lf 114908697059465) (lf 114908697059465)) (node (lf 15906250925) (lf 16107044971) (lf 15906250925) (lf 15906250925)) (lf 1925325) (lf 69826572574767)) (node (node (lf 100615985488007) (lf 131951596797976) (lf 100615985488007) (lf 100615985488007)) (lf 3959873587) (lf 14832672917) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 876579) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 69825498701855) (lf 3490067))) (node (node (node (lf 22541666164743) (lf 3457357) (lf 22541666164743) (lf 22541666164743)) (node (lf 88858040197222780681601030) (lf 1925315) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 141300197695665) (lf 13282160193960349040712)) (node (node (lf 29138736029715) (lf 3441021) (lf 29138736029715) (lf 29138736029715)) (lf 7449468943) (lf 14027432133) (lf 141303419314353)) (node (node (lf 720660063086346376) (lf 125354795368476) (lf 720660063086346376) (lf 720660063086346376)) (lf 846777897163456660) (lf 14967038151) (lf 1153061708313116862)) (node (node (lf 35736342732817) (lf 13087604776) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021045) (lf 140202833862863) (lf 3473695)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 123705863938193) (lf 12080472116) (lf 123705863938193) (lf 123705863938193)) (lf 69823350956087) (lf 141302345490641)) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 128105521225897) (lf 125358687682646) (lf 128105521225897) (lf 128105521225897)) (lf 13758931077) (lf 876643)) (node (node (lf 10537312389) (lf 13087408144) (lf 10537312389) (lf 10537312389)) (lf 35737416605713) (lf 16040714439) (lf 7852564533)) (node (node (lf 33537319477275) (lf 126454441230366) (lf 33537319477275) (lf 33537319477275)) (lf 136901614297241) (lf 53332555702301) (lf 9482770506747171700960))) (node (node (node (lf 10000375941) (lf 3506487) (lf 10000375941) (lf 10000375941)) (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117039) (lf 107598678076773038304280612)) (node (node (lf 96216999387271) (lf 3539303) (lf 96216999387271) (lf 96216999387271)) (node (lf 1925307) (lf 126459138850916) (lf 1925307) (lf 1925307)) (lf 40136939708425) (lf 139104396091597)) (node (node (lf 84023517438318590189256710) (lf 98966247473176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766673) (lf 62128917192721) (lf 8389615707)) (node (node (lf 6936696433977169445004) (lf 1335363) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4094124083) (lf 123709890863261) (lf 3457285))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526040113757855906) (lf 139650862661696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115691421881) (lf 13208364209366475784230)) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12684992653) (lf 16912449643) (lf 12684992653) (lf 12684992653)) (lf 1794243) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 86871887822876) (lf 1253401) (lf 1253401)) (lf 33538661720085) (lf 14765555860) (lf 140754468700348)) (node (node (lf 18144022470681) (lf 16107044899) (lf 18144022470681) (lf 18144022470681)) (lf 35738221912093) (lf 69825364418639) (lf 3293463))) (node (node (node (lf 40134925950981) (lf 3424599) (lf 40134925950981) (lf 40134925950981)) (node (lf 96218610196615) (lf 2031811) (lf 96218610196615) (lf 96218610196615)) (lf 9445602264933595545760) (lf 136904835916005)) (node (node (lf 29138736029701) (lf 3383707) (lf 29138736029701) (lf 29138736029701)) (lf 11879702671) (lf 15906480325) (lf 9445818464107209818288)) (node (node (lf 828750302635262088) (lf 131951865233436) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396149973036711974) (lf 5839069209) (lf 141304358969585)) (node (node (lf 53330676293657) (lf 125355600674856) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 122610245099679) (lf 3195173)))) (node (node (node (node (lf 1089541) (lf 3457327) (lf 1089541) (lf 1089541)) (node (lf 123708011454617) (lf 138550545711156) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705591) (lf 141302345375905)) (node (node (lf 112710479126669) (lf 3539297) (lf 112710479126669) (lf 112710479126669)) (node (lf 8560081976655523119240) (lf 131955757547606) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630151028807) (lf 1941613)) (node (node (lf 1237015) (lf 125353990062096) (lf 1237015) (lf 1237015)) (lf 62125695639569) (lf 16040714383) (lf 2039991)) (node (node (lf 51131384602653) (lf 138549069316126) (lf 51131384602653) (lf 51131384602653)) (lf 101716973658265) (lf 12839492374438441861148) (lf 3162371))) (node (node (node (lf 13221666949) (lf 3178813) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 12885450816) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751548590) (lf 128108474179749)) (node (node (lf 113811198713999) (lf 3309933) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094042157) (lf 138553766936676) (lf 4094042157) (lf 4094042157)) (lf 7047094345) (lf 8855504637150434525356)) (node (node (lf 87421443301511) (lf 13087473688) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607913) (lf 132505178595473) (lf 8255135803)) (node (node (lf 1302559) (lf 14362001443) (lf 1302559) (lf 1302559)) (lf 12819325083) (lf 16980353181) (lf 3490055))) (node (node (node (lf 13355786375) (lf 3424585) (lf 13355786375) (lf 13355786375)) (node (lf 1368103) (lf 14362894422) (lf 1368103) (lf 1368103)) (lf 106115691323553) (lf 57731273498665)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 16644964464) (lf 3288719399) (lf 3288719399)) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 84122774184073) (lf 98966515908636) (lf 84122774184073) (lf 84122774184073)) (lf 11363716796102272647188) (lf 5839151127) (lf 69827243663455)) (node (node (lf 18144022437905) (lf 16912449571) (lf 18144022437905) (lf 18144022437905)) (lf 68723570810925) (lf 105784551419033653416149022) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3178841) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 17047249022) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 136904835915945)) (node (node (lf 99516071190675) (lf 3506559) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 1695823) (lf 958563)) (node (node (lf 50029859676187) (lf 10603487262) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 1794139) (lf 141304358904001)) (node (node (lf 106113677910173) (lf 16644374568) (lf 106113677910173) (lf 106113677910173)) (lf 103915996946589) (lf 9371954918371161129118) (lf 3227943))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 106113677910161) (lf 12080144436) (lf 106113677910161) (lf 106113677910161)) (lf 9298023808194401632412) (lf 6510338081)) (node (node (lf 84122371432581) (lf 3342681) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940888539839889416) (lf 876616) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 1614019) (lf 1117024664621465828)) (node (node (lf 86321931657349) (lf 9663963152) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 7449862223) (lf 1007667)) (node (node (lf 102815008776339) (lf 105563719991326) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 14832853147) (lf 141304224686305))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (node (lf 319523) (lf 12214403126) (lf 319523) (lf 319523)) (lf 96114251527134608856825886) (lf 1153045214564843680)) (node (node (lf 1171471) (lf 3457381) (lf 1171471) (lf 1171471)) (node (lf 10994736881380318609442) (lf 126458870415456) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 98530627489893313900199942) (lf 68727060930605)) (node (node (lf 47832447000599) (lf 138548129792016) (lf 47832447000599) (lf 47832447000599)) (lf 132503030849705) (lf 53331750395977) (lf 1892535)) (node (node (lf 121506840682651) (lf 12080930868) (lf 121506840682651) (lf 121506840682651)) (lf 136902151184537) (lf 16980353243) (lf 3260675))) (node (node (node (lf 4764803079) (lf 3440961) (lf 4764803079) (lf 4764803079)) (node (lf 125905692598437) (lf 125357211287616) (lf 125905692598437) (lf 125905692598437)) (lf 35738356260897) (lf 129757741613220)) (node (node (lf 82209907429028706310520840) (lf 3285391) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7315234829) (lf 16644882534) (lf 7315234829) (lf 7315234829)) (lf 1695949) (lf 62129856897103)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 3691421747) (lf 6107619411) (lf 14020088513050138345532)) (node (node (lf 122608365592727) (lf 15302156388) (lf 122608365592727) (lf 122608365592727)) (lf 68723839311931) (lf 69825498701911) (lf 3457297))) (node (node (node (lf 13356032135) (lf 3244363) (lf 13356032135) (lf 13356032135)) (node (lf 56627600613383) (lf 15435874371) (lf 56627600613383) (lf 56627600613383)) (lf 106115557105825) (lf 62129454227497)) (node (node (lf 84672462880915) (lf 3375485) (lf 84672462880915) (lf 84672462880915)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 13577312605488242360368)) (node (node (lf 101715631349909) (lf 10469572636) (lf 101715631349909) (lf 101715631349909)) (lf 103366442524820) (lf 52232641470487) (lf 14093884496544365527102)) (node (node (lf 18143888220177) (lf 100066832859176) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 123710025162959) (lf 3440925)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 106113677893785) (lf 123157382692916) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956091) (lf 123710025212113)) (node (node (lf 684626317392527492) (lf 3293533) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101716705222821) (lf 16912449608) (lf 101716705222821) (lf 101716705222821)) (lf 55530236715013) (lf 1925227)) (node (node (lf 10268876933) (lf 100065222246416) (lf 10268876933) (lf 10268876933)) (lf 35737416605737) (lf 14966989007) (lf 13651140117477859147826)) (node (node (lf 981886983818403986) (lf 117658348077086) (lf 981886983818403986) (lf 981886983818403986)) (lf 136902151184567) (lf 68725987057755) (lf 141303956250817))) (node (node (node (lf 10000343173) (lf 3408183) (lf 10000343173) (lf 10000343173)) (node (lf 1368227) (lf 126456051843126) (lf 1368227) (lf 1368227)) (lf 106115691372719) (lf 1876069)) (node (node (lf 9961593105863934074886) (lf 3424615) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1532079) (lf 16644833376) (lf 1532079) (lf 1532079)) (lf 1035945575395639430) (lf 110016824868412175078228012)) (node (node (lf 47830836371463) (lf 10200834072) (lf 47830836371463) (lf 47830836371463)) (lf 106114751766697) (lf 62128917192777) (lf 16712016057)) (node (node (lf 103914654638229) (lf 12886237248) (lf 103914654638229) (lf 103914654638229)) (lf 9150449853405433495704) (lf 16980386013) (lf 3350935))) (node (node (node (lf 2617434119) (lf 3547567) (lf 2617434119) (lf 2617434119)) (node (lf 125906229502117) (lf 131954281152576) (lf 125906229502117) (lf 125906229502117)) (lf 11806208975238779502624) (lf 13208364209916567371814)) (node (node (lf 6493974569610265067656) (lf 3441009) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12684992677) (lf 16108052592) (lf 12684992677) (lf 12684992677)) (lf 1695939) (lf 69826438291535)) (node (node (lf 118208171532423) (lf 16644243480) (lf 118208171532423) (lf 118208171532423)) (lf 3691405331) (lf 1802436) (lf 139104127525053)) (node (node (lf 8191210140627843104910) (lf 1925155) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221977645) (lf 69825364451415) (lf 3178773))) (node (node (node (lf 40134925950983) (lf 3457359) (lf 40134925950983) (lf 40134925950983)) (node (lf 88859811084653856798556166) (lf 16107044931) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197630113) (lf 13282160193960348811304)) (node (node (lf 29139004465171) (lf 3473789) (lf 29139004465171) (lf 29139004465171)) (lf 91277957943850287122137102) (lf 14832771277) (lf 9445818464107210014928)) (node (node (lf 828750302635278484) (lf 126454307012636) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 122060220711062) (lf 141304359002361)) (node (node (lf 53328528777233) (lf 11274879016) (lf 53328528777233) (lf 53328528777233)) (lf 139100906021021) (lf 123710025097375) (lf 3490079)))) (node (node (node (node (lf 1335443) (lf 3326251) (lf 1335443) (lf 1335443)) (node (lf 123708011454621) (lf 15772057652) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956079) (lf 141302345474257)) (node (node (lf 9887797121271134789636) (lf 3408225) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 128104984289417) (lf 126458199326806) (lf 128104984289417) (lf 128104984289417)) (lf 15369543813) (lf 1007723)) (node (node (lf 12147990677) (lf 9664266256) (lf 12147990677) (lf 12147990677)) (lf 62126769446957) (lf 13893165199) (lf 2089209)) (node (node (lf 51129237069845) (lf 15771877406) (lf 51129237069845) (lf 51129237069845)) (lf 106115288703145) (lf 68725987057693) (lf 9482770506747171700928))) (node (node (node (lf 11074117765) (lf 3522871) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902597) (lf 16644489270) (lf 29139809902597) (lf 29139809902597)) (lf 140200686117023) (lf 107598678058756990325784612)) (node (node (lf 113809185431687) (lf 3178857) (lf 113809185431687) (lf 113809185431687)) (node (lf 1053944579064430754) (lf 15772450916) (lf 1053944579064430754) (lf 1053944579064430754)) (lf 5436416071) (lf 139104396091565)) (node (node (lf 87421443301523) (lf 100065759117336) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 101553310987325458780586000) (lf 8389615675)) (node (node (lf 8117288054694580748428) (lf 1597603) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665754) (lf 139103322218653) (lf 3514795))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 589891) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421873) (lf 1908841)) (node (node (lf 7674638256168252833928) (lf 3359091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 15906349229) (lf 16913358972) (lf 15906349229) (lf 15906349229)) (lf 1925339) (lf 140203907735759)) (node (node (lf 18143619768341) (lf 10469269532) (lf 18143619768341) (lf 18143619768341)) (lf 11363464594523139899412) (lf 14765555860) (lf 139104060407996)) (node (node (lf 18144022470673) (lf 16107462768) (lf 18144022470673) (lf 18144022470673)) (lf 68723839311917) (lf 52232641437727) (lf 3375385))) (node (node (node (lf 22541666230281) (lf 3473751) (lf 22541666230281) (lf 22541666230281)) (node (lf 100616656707719) (lf 16912449603) (lf 100616656707719) (lf 100616656707719)) (lf 9445602264933595480224) (lf 128108608659625)) (node (node (lf 29139004465157) (lf 3408255) (lf 29139004465157) (lf 29139004465157)) (lf 12819226791) (lf 13758931085) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 16644276252) (lf 1269787) (lf 1269787)) (lf 1396149973036711958) (lf 6510157849) (lf 141304358969569)) (node (node (lf 53330676293649) (lf 126455112319016) (lf 53330676293649) (lf 53330676293649)) (lf 106115557073053) (lf 140202699612319) (lf 3227941)))) (node (node (node (node (lf 1409359877) (lf 3178801) (lf 1409359877) (lf 1409359877)) (node (lf 123708011454609) (lf 139650057355316) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705567) (lf 1153045214564942032)) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 8560118005452542083208) (lf 16644751446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 68727060930661)) (node (node (lf 30238247673875) (lf 126453501706256) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446929) (lf 8781650092566125265038) (lf 2089191)) (node (node (lf 85837127663781805736280084) (lf 139648580960286) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 136901614280873) (lf 12839492374438441746460) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3277117) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 13087801408) (lf 55528894275589) (lf 55528894275589)) (lf 9371810785588751483038) (lf 130307497435301)) (node (node (lf 113810124955783) (lf 3342701) (lf 113810124955783) (lf 113810124955783)) (node (lf 7315267629) (lf 139653278580836) (lf 7315267629) (lf 7315267629)) (lf 5436416009) (lf 9298240007368015970476)) (node (node (lf 100615985504407) (lf 10201137176) (lf 100615985504407) (lf 100615985504407)) (lf 132503030800529) (lf 132506252353741) (lf 2072701)) (node (node (lf 86441664369572614550798358) (lf 14362632278) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637210) (lf 139103053652125) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 30239724216359) (lf 15033172035) (lf 30239724216359) (lf 30239724216359)) (lf 141300197744817) (lf 62129454243913)) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 6241787981) (lf 1974385)) (node (node (lf 101715094462613) (lf 100066027552796) (lf 101715094462613) (lf 101715094462613)) (lf 93091568025196665124454420) (lf 6376054855) (lf 1720444884832075870)) (node (node (lf 35736342749209) (lf 16912769148) (lf 35736342749209) (lf 35736342749209)) (lf 68723570810909) (lf 105785658228184424664121374) (lf 3162395))) (node (node (node (lf 79791760533807327459983364) (lf 3211609) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 14362001480) (lf 26940786663461) (lf 26940786663461)) (lf 565315) (lf 136905372803301)) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (lf 16040452239) (lf 5436465223) (lf 958547)) (node (node (lf 10404369013426366930962) (lf 10940039198) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819292327) (lf 6376104027) (lf 141304358772929)) (node (node (lf 123705863954589) (lf 138549740404776) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 9371954918370892693662) (lf 3309863))))) (node (node (node (node (node (lf 1106053) (lf 3506473) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 13087703092) (lf 123705863954577) (lf 123705863954577)) (lf 9298010295745849426076) (lf 6510321697)) (node (node (lf 92918464454789) (lf 3359067) (lf 92918464454789) (lf 92918464454789)) (node (lf 10920940892388331929608) (lf 1925192) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 1630403) (lf 1080992019110461608)) (node (node (lf 99516339658901) (lf 10939924496) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 7449731087) (lf 811091)) (node (node (lf 837756402579759250) (lf 10603749406) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 14967070875) (lf 141304224686273))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (node (lf 417827) (lf 117659958689846) (lf 417827) (lf 417827)) (lf 106115691405495) (lf 1153045214430625952)) (node (node (lf 17043571204103) (lf 3539301) (lf 17043571204103) (lf 17043571204103)) (node (lf 1433773) (lf 15033262176) (lf 1433773) (lf 1433773)) (lf 118211393151111) (lf 68726792429645)) (node (node (lf 47830836371475) (lf 139647641436176) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783057) (lf 62127843418185) (lf 1761463)) (node (node (lf 86322065875085) (lf 12214255651) (lf 86322065875085) (lf 86322065875085)) (lf 136901614182553) (lf 14832853149) (lf 3293443))) (node (node (node (lf 1543626759) (lf 3473729) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063557) (lf 126456722931776) (lf 99517145063557) (lf 99517145063557)) (lf 11806208975238779502624) (lf 1062977070777794724)) (node (node (lf 82209907429036952849072136) (lf 3342703) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 90673421238059478307602444) (lf 138553901154406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1679555) (lf 62129856897071)) (node (node (lf 100615985488019) (lf 10201423896) (lf 100615985488019) (lf 100615985488019)) (lf 3959857203) (lf 5839151123) (lf 114852565098911132447113276)) (node (node (lf 7010483411371519295630) (lf 15435874339) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 33539064504349) (lf 53332690001951) (lf 3490065))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 56628540203047) (lf 15436636262) (lf 56628540203047) (lf 56628540203047)) (lf 141300197728433) (lf 57731139051561)) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (lf 4228243471) (lf 7315496973) (lf 13577312604388730732592)) (node (node (lf 101715094446217) (lf 117658213859356) (lf 101715094446217) (lf 101715094446217)) (lf 101167217803412) (lf 52232641372183) (lf 17249067199)) (node (node (lf 35736342732825) (lf 105564391079976) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 140202833862871) (lf 3490077)))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 123705863938201) (lf 125356405981236) (lf 123705863938201) (lf 123705863938201)) (lf 35738356211759) (lf 141302345490653)) (node (node (lf 756683911430455428) (lf 3211615) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121808009) (lf 17046683720) (lf 97318121808009) (lf 97318121808009)) (lf 11953832472922519257092) (lf 893035)) (node (node (lf 12147957909) (lf 105562780467216) (lf 12147957909) (lf 12147957909)) (lf 26941055115281) (lf 16040730831) (lf 8389566565)) (node (node (lf 981886983952621714) (lf 123155906297886) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107875993) (lf 68725718605853) (lf 141303956119745))) (node (node (node (lf 11074084997) (lf 3424567) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 12214689846) (lf 1351717) (lf 1351717)) (lf 106115691372703) (lf 59930162274341)) (node (node (lf 9961593105864873598982) (lf 3457383) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1925295) (lf 138553498501216) (lf 1925295) (lf 1925295)) (lf 44535120453701) (lf 139104396091621)) (node (node (lf 47832447049751) (lf 10939990040) (lf 47832447049751) (lf 47832447049751)) (lf 97318390276241) (lf 53331750363153) (lf 140754200363192)) (node (node (lf 121508719763613) (lf 548899) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 15101304989) (lf 3416479))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 16644571200) (lf 125906229436549) (lf 125906229436549)) (lf 1441187619047604256) (lf 13208337187768711561254)) (node (node (lf 7674566190327676371080) (lf 3457393) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11611185293) (lf 2031723) (lf 11611185293) (lf 11611185293)) (lf 1794255) (lf 69826438291503)) (node (node (lf 118209782210711) (lf 138548666662936) (lf 118209782210711) (lf 118209782210711)) (lf 1482805) (lf 1802388) (lf 140754468831452)) (node (node (lf 8191210140627843072142) (lf 1335403) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 35738221977629) (lf 52232909938719) (lf 3211543))) (node (node (node (lf 22541129293829) (lf 3211601) (lf 22541129293829) (lf 22541129293829)) (node (lf 88859811120685952352403462) (lf 16107724912) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 7121298999747529801888) (lf 13282160193960214593576)) (node (node (lf 15944596496389) (lf 3539325) (lf 15944596496389) (lf 15944596496389)) (lf 11879702695) (lf 15906513101) (lf 9445818464107210014896)) (node (node (lf 828746454143238280) (lf 10469859356) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638307680295) (lf 6510272585) (lf 141304359002353)) (node (node (lf 53330676293661) (lf 117659019165736) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 140202833862815) (lf 3522847)))) (node (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 106113677861009) (lf 131953475846196) (lf 106113677861009) (lf 106113677861009)) (lf 69823350956063) (lf 123709890896033)) (node (node (lf 86321394720901) (lf 3490145) (lf 86321394720901) (lf 86321394720901)) (node (lf 6789194545579406164104) (lf 14362173526) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1026932878448541828) (lf 1941739)) (node (node (lf 12147925125) (lf 117657408552976) (lf 12147925125) (lf 12147925125)) (lf 35737416572945) (lf 16040845519) (lf 2040039)) (node (node (lf 51131384569883) (lf 131951999451166) (lf 51131384569883) (lf 51131384569883)) (lf 106115288703129) (lf 68725718491165) (lf 9482770506747171569856))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 55528894308389) (lf 138550679928886) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 130307766132933)) (node (node (lf 96217938927759) (lf 3260777) (lf 96217938927759) (lf 96217938927759)) (node (lf 1417261) (lf 131956697071716) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 139104127590605)) (node (node (lf 100615582834835) (lf 105563317338136) (lf 100615582834835) (lf 100615582834835)) (lf 132503030833297) (lf 132506252353743) (lf 8523833435)) (node (node (lf 8117414157133615939732) (lf 589859) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12819341499) (lf 16980353229) (lf 3547567))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1597512) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691389105) (lf 62129454243941)) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 15906218125) (lf 17046683755) (lf 15906218125) (lf 15906218125)) (lf 1053962173398220994) (lf 132507191861423)) (node (node (lf 18143619768329) (lf 10940022812) (lf 18143619768329) (lf 18143619768329)) (lf 11363716799950764785700) (lf 1761367) (lf 1153060608667254972)) (node (node (lf 35736342749213) (lf 2031651) (lf 35736342749213) (lf 35736342749213)) (lf 68723839311901) (lf 69825364418591) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3490135) (lf 40133852274697) (lf 40133852274697)) (node (lf 8486285992611741450374) (lf 16913031292) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933327044768) (lf 136905372803303)) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11745419407) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 17044376608787) (lf 138548935098396) (lf 17044376608787) (lf 17044376608787)) (lf 1396146124410372118) (lf 189121771929624) (lf 141304358969537)) (node (node (lf 88521357631641) (lf 15771959336) (lf 88521357631641) (lf 88521357631641)) (lf 139101174472877) (lf 122609976598687) (lf 3309861)))) (node (node (node (node (lf 2483101701) (lf 3375413) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624773776) (lf 105565330604086) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216672815) (lf 1013431976714698912)) (node (node (lf 112710479093893) (lf 3375461) (lf 112710479093893) (lf 112710479093893)) (node (lf 8560118009301034123400) (lf 138552827412566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 56629748359175) (lf 62129722662989)) (node (node (lf 30238650343447) (lf 15771762704) (lf 30238650343447) (lf 30238650343447)) (lf 91882494649641645491191824) (lf 1712209) (lf 2089175)) (node (node (lf 85837127663780156267462668) (lf 11274616867) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 136901614280857) (lf 15101305051) (lf 3195139))) (node (node (node (lf 7231862348606289805445) (lf 3277119) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 12885491776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 129757943210180)) (node (node (lf 927837190414786694) (lf 3162479) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 4094009381) (lf 15435915366) (lf 4094009381) (lf 4094009381)) (lf 99135754491495030974873608) (lf 9298226494919463764140)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607889) (lf 123709085556881) (lf 14020088513050675347548)) (node (node (lf 86441664369572614550798350) (lf 15033172003) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 1548349) (lf 9298167940976811278492) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 56628003282983) (lf 15033983072) (lf 56628003282983) (lf 56628003282983)) (lf 106115557171377) (lf 62129454243881)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 7315529805) (lf 62129856946225)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 11363716799950764670996) (lf 6376054807) (lf 1720444884832075838)) (node (node (lf 35736342749201) (lf 17046683683) (lf 35736342749201) (lf 35736342749201)) (lf 95507501207548606221221916) (lf 123710025195735) (lf 3244315))) (node (node (node (lf 84122371432583) (lf 3227993) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128485) (lf 15033172040) (lf 57727649128485) (lf 57727649128485)) (lf 581699) (lf 132506789388457)) (node (node (lf 99516339626131) (lf 83572547584016) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715618958) (lf 6376005711) (lf 958515)) (node (node (lf 87421711769747) (lf 92369580261406) (lf 87421711769747) (lf 87421711769747)) (lf 12819292311) (lf 8255152219) (lf 141304224751857)) (node (node (lf 88521357598865) (lf 139649252048936) (lf 88521357598865) (lf 88521357598865)) (lf 139100905971869) (lf 9371950412022486253726) (lf 3375401))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2b9e0eb84110895 0x1d54574c5bb12e9 0xdaa575c3bf079e 0x92e088824b07f6) (w 0x1d82576c24706d5 0x2bc62108aef8e62 0x10ae21584330569 0x189a579c7030ec1)) (q (w 0x23a44504af58efa 0x28257bc8cb1143 0xe5c1b240a189ea 0x23cc4384af987e2) (w 0x2bee479882a90e3 0x239a57ec5cb15e1 0x225644a8aff91d2 0xa9420f825d06e5))) (q (q (w 0x1e8c3f8880f047e 0x143cd87a10f3a 0x2c0e361875e9603 0x153c357803b092d) (w 0x61a582c74f0a9a 0x63a0d1c1a301c2 0x63e0da81b90772 0x1d84583c70506e9)) (q (w 0x1ed447b88331613 0x1ec643988770f62 0x20c491831713f5 0x178c26b4b0b80fe) (w 0xd141ba4b0d8bda 0x23c2588c12f161f 0x2c564728b1391e6 0x1cc42eb87430ec2)))) (q (q (q (w 0x4d409d8018962f 0x2c6e57f88ca9633 0xd6258ec6e10e7e 0xe9c4f34b1f81e2) (w 0x1e045214b21949e 0x1e3c5284b238f06 0x5c2592cb23155e 0x10c415a4b278406)) (q (w 0x8040b844298852 0x2cae314864a9653 0x1f8a596c3a11651 0x43c2a747e391d2) (w 0x26641048a4e965f 0x1d445724b31955a 0x208c46f87e49667 0x2cd647488428fcb))) (q (q (w 0x2a3a59bc3a51641 0x2cdc3974b398e2a 0x2cf6357874e9677 0x27ea59fc8e310c5) (w 0x2c865908b370742 0x2cde10d8201131d 0x224a5a0c3a102e2 0x1c325a1c8f111e6)) (q (w 0x188246ac7b911aa 0x8242f78b458efa 0xe6c1cf89fa968f 0x208e46f88229693) (w 0x2d064f88b411485 0x2d0410d82031309 0x2bec40f4b4182e2 0x225e44c88969697))))) (q (q (q (q (w 0x25325a6cb351041 0x2c8449889370746 0x278c1d38a18969f 0x2ad415a4b499692) (w 0x2d4611582430492 0x18725a9c4130ec1 0x23cc4204b558b5a 0x2d663b8875296af)) (q (w 0x23925adc20d12a5 0x2bec4204b5d91e6 0x25d41d3895896bf 0x2d8e087895a96c3) (w 0xdca5b2c32d0569 0x11e2171c2e705c6 0x7dc0e44b678676 0x2dae415837296d3))) (q (q (w 0xd525b6c34506a9 0x2a821aac35f0dfe 0x2dbe38a835f8e32 0x23225b8c10f13c5) (w 0x2dd64548b7391e6 0x1f4a5bbc10f1431 0x2d7c22747a98f52 0x1ed63da87e68fa7)) (q (w 0x28723f3c10f1435 0x22444334b79821e 0x2dee15284c31026 0x2a2c5bec71914f9) (w 0x2e06081801896ff 0x1d4a5c1c3f30ea5 0x1eb440a4b85877e 0x9d41c04815854a)))) (q (q (q (w 0x2e263848634970f 0x2d0e3058b4315e1 0x153a5b1c10916c5 0x23a44104b8b8b76) (w 0x27645398018971b 0xe3c1d38a3494e7 0x9c61388380971f 0x113c5abcb5711e1)) (q (w 0x2e4e5a684509723 0x2e56506821b1405 0x2e5e548821b1481 0x2e66107820d1485) (w 0x2e6e10781f7131d 0x2e76115822d0539 0x5aa5cfc69b0ead 0x17a42b64ba1841e))) (q (q (w 0x2e9647988a89747 0x1cdc3b04ba7913e 0x2eae5d3864e9753 0xa925d6c5b10c39) (w 0x16b45ac48139026 0x80c2f78624975f 0x27c41d38aac9763 0x2dce5b988f09767)) (q (w 0x1d7a5dac5850c41 0x2d5c5814bb796e6 0x25f44c480189773 0x4fc0a1813912fb) (w 0x296c58c898c9313 0x11e24c4c989137a 0x112a58cc20d07f2 0x208c4754bbb96be)))))) (q (q (q (q (q (w 0xf743a18359177b 0x2efe38880f10b2a 0x1d0a5e0c8df11d5 0x45c5c04bc3977a) (w 0xc645c983549703 0x16543a14b93846e 0x2f1e0f6860a978b 0xdc25e4c58b0e85)) (q (w 0xdc62088ae716be 0x1d0a5e5cafb11c9 0x2104472844b0c0e 0x104c1b9882b11e6) (w 0x2f2c1b94bcd8e62 0x2f2e39884130e86 0x2f3e49983891269 0x2f3c1c9839f1401))) (q (q (w 0x2f462098372979f 0xdca5e9c8410895 0x239a5eac4131776 0x2f5e2258b35966a) (w 0x2f6641088e91001 0x21125edc10502e5 0x1af25eec80311be 0x1edc43c4bdf89e6)) (q (w 0x2f325f0c8350ad2 0xd5a5e6c3d10e22 0x1c441ee85951786 0x130c59f88c097c7) (w 0x237c43948c18da2 0x216e46f885a90e7 0x20be47b88df105d 0x23fa5f2c76106e6)))) (q (q (q (w 0x23743d04be780f2 0x1af25f4c005101e 0x2fae31f864305a2 0x200a5f6c3fd0569) (w 0x2fbe466880391be 0x1d0a5f6c3eb17d9 0xd5a5f8c7af11ce 0x239c3a04bf3868a)) (q (w 0x2fde380863297eb 0x16a60c185a90b11 0xdca5fcc413089d 0x100415a4bfb868a) (w 0xeec21d43ed87da 0x1eaa200c1cf0392 0x1ba45ef443b8f5a 0x190415086430596))) (q (q (w 0x21da3d5c39d0492 0x3fc1b247ad9132 0x2f7e11b828290ef 0x2f925fec41317f5) (w 0x1cc43a14bff8826 0x172c2108be49803 0x199c31a4c038e62 0x109c2394c05846e)) (q (w 0x30264728742980f 0x302e515869d1465 0x112a606cbd70e85 0x30461ac8c0f969a) (w 0x304e37a82cb0dd9 0x1d0260ac6ed0d7e 0x1c442288c17966a 0x1a943a04c1987a2))))) (q (q (q (q (w 0x2fd63d78bf49837 0x1d0242fc89910bd 0x1edc3ed4c1d8dbe 0x307e1a28bd48fb7) (w 0x11e423b83f50851 0x7ec2394c2183f6 0x1e8c3d080049847 0x1e8e3dc8b6a8f43)) (q (w 0x1bbc37a84ef0d7d 0x6060c081ca8f73 0x20225b5c4e30e7d 0x309614388098f6e) (w 0xdcc613c7b71069 0x30ae3db88289853 0xd8a5f4cbe90549 0xe241b34c2d849a))) (q (q (w 0x203e40782a4985f 0x18c2618c70906e5 0x21942614c338e02 0x30d61f182b490cb) (w 0x30de1fd83e90569 0x233a61ccb350e91 0x60c2c448cf91a2 0x20022fac5f51877)) (q (w 0x1edc4694c3d9142 0xd923dbc84b0dce 0x234442e4c3f859a 0x14b4299891490bb) (w 0x310e1df8bd49883 0x1d82622c11f06f1 0x1e6c0024c478e0a 0x1084622479b8f3a)))) (q (q (q (w 0x3126438881e8f3b 0x245a402c8d11009 0xf5c2254c4b80ea 0x313e2088378989b) (w 0x3146520838d144d 0xdda090c1211305 0x162c2a74c53868a 0x190a62bc0e718ab)) (q (w 0x108458b4c59892a 0x104c37f8c0c98b7 0xa1262ec73117aa 0x2fea62fc2370cce) (w 0x2640684c619776 0x3196382874298c7 0x1ebc41088e706b2 0x1f7647087dc8f5f))) (q (q (w 0x1552410c33701a1 0x1ec62f48e7892a 0x31a60bf80e498cf 0x20ac635c8f30ffd) (w 0x31b61d3872e9057 0x5b2637c0e702d9 0x303c1ab4c7183a2 0x31ce34e873e981f)) (q (w 0x1d0263ac3451805 0x223a63bc6a507b6 0x113259fc4c3167e 0xfbc61a4c79863a) (w 0x1d745b986e2986b 0x31f65a5835898f7 0x113c63fcb5f06f1 0x320e2f4861e9903))))))) (q (q (q (q (q (q (w 0x1552642c5731541 0x162c3188c878912 0x142c30f4c898e02 0x32362b98a7e9917) (w 0x1d82647c8f3113d 0x18ca648c5d7082e 0x32561ad8c938e12 0x213446f88291146)) (q (w 0xa1a414c8ef11d6 0x1b8a64bc66900f6 0xc9c61a4bb7976e 0x153264cc47708e6) (w 0x18e41b14c9b8b5a 0x1d4231cc72f0ea2 0x1b0c3ae4c9d8596 0x5e40bd8b7a993f))) (q (q (w 0x23c664788f09943 0x1d74647cb730dc9 0x329646f88f69947 0x10f615382a90879) (w 0x1d045e0cbc11145 0x32a63988ae2994f 0x32ae03d80751229 0x32b61f98ad51869)) (q (w 0xfd61f283f50569 0x19343a08b5d1151 0x2d7638786290d3a 0x32be154825506c5) (w 0x1cba658c21508f1 0x1b3c5bd4cb38f1e 0x1c1c3274cb58d9a 0x2e062438b80996f)))) (q (q (q (w 0x22b437188df1199 0x107c2e68b7a919b 0x13fc26f86a50836 0x1b94371875f0eba) (w 0x23cc46f88c911ee 0x98c32888a9115a 0x15a265cc6c30e62 0x23343264cbb8e0e)) (q (w 0x1640b848cd8d3a 0x1cc43618b5c997b 0x18a436188cc997f 0x5cc0178366919b) (w 0x175c5784cc18216 0xdec38585689987 0xdea662c83110ea 0x23dc41887650e0a))) (q (q (w 0x22b445788df11a2 0x332657b86e2998f 0xfd2665c32908ed 0x333623b8479085a) (w 0xca415a83f5180d 0x192a603cccd066a 0x175c6624ccd8e02 0xd9a662c421025e)) (q (w 0x20d41bd4ccf821e 0x23f4326884d0e12 0x4bc2eb8cc3198e 0x331c32648358842) (w 0x16060bd8580998f 0x189a451c8df1145 0x1a6c3a84cd18b5a 0x221c47987e099a7))))) (q (q (q (q (w 0x15140bd8581033a 0x160665288ac82f7 0x328a3f0c5c10c49 0x2c344c048878e62) (w 0x10a2586ca07142a 0x328e2398479066a 0x1892457c8d1115d 0x17a43124ca58a6e)) (q (w 0x14dc2f2862499ab 0x33662d1862099af 0x31ac4544cdb8bbe 0x15a4624835c9153) (w 0x31262a3834901da 0x2fa2635c0a91941 0x5e40bb80a70152 0x5e60ea81bd0382))) (q (q (w 0x189a66ec69d0e81 0x175c4cd4cdf8a3e 0x2292670ca9f15ca 0xb40b648a591a2) (w 0xc42a84ce382e2 0x339e086817319cb 0x1cba674c0310aa9 0x43c1b24ceb8cee)) (q (w 0x10a4177847699db 0x10a2677c3ef186a 0x33c623984790666 0x10a419380b705fd) (w 0x33c41f78c3519de 0x10b419a82b485ff 0x33be2398479084e 0x1e24679c5ad0ea5)))) (q (q (q (w 0x33de21382b499eb 0x32f267cc5ad0ead 0x86c0b64cbd80c2 0x33f6357875099f7) (w 0x33fe54d849d1511 0x1b9a680c10f0aa1 0x189a681c73f1636 0x13e40514d0589de)) (q (w 0x10ee21d80049a0f 0x6740d080911941 0x1cc46814d0983aa 0xefc20484729a07) (w 0x34361948c349a17 0x11e423b842d1869 0x2b7c18d89269a1f 0x20d636188349a23))) (q (q (w 0x344e519812f132d 0x2c5a68ac0b7039d 0xab42024d17882e 0x34661278366855b) (w 0x1d8a68dc51f0c49 0x1b0c2268d1d96ae 0x3486314864c9a3f 0x54261fcc3f06cd)) (q (w 0x15a2691c009000e 0x347a692c8fb0f5a 0x2482693c5d7082e 0x212a694c319062e) (w 0x23f4226884b909a 0x34b620b844c9a57 0x6e2697c5310dcd 0x18a43274035806a)))))) (q (q (q (q (q (w 0xc6c4a54d31893a 0xc6c56e4d3391fe 0x15cc5454d35924a 0x2a2418d89149a6f) (w 0x82421484769a73 0x34f62c087629a77 0x34fe24e86c30ca2 0x333a456c8df1159)) (q (w 0x16b42a74d418456 0x35162e086209a87 0x351e1fb83e70569 0x3526487831b1499) (w 0x105c3988d2b1921 0x1fbe42687ee9a97 0x1d3a426c13d02d9 0x1cc43af4d4d8c6e))) (q (q (w 0x35463988c909a9f 0x354e51b83d712b9 0x355656383d712d9 0x355e54683d712c9) (w 0x2e426acc5ad165d 0x33ba5c8cd51082e 0x11e2677cd0f1a1a 0xd92686c3ef066a)) (q (w 0x175c5774d0f87e6 0x28601b80a09ab7 0x1b6236dc6990db5 0x121c25446d98d32) (w 0x12ae24384aa8953 0x9e224bc485092d 0x8b413b4279845a 0x9de24384ac845b)))) (q (q (q (w 0x1af2243c6970d75 0x1a5c35f44ad8d2e 0x95611582548d77 0x95a128c22b04a1) (w 0x8ac12c42578456 0x94e115825284b3 0x1ab235ec10715f1 0x1a3c35546ad8d1e)) (q (w 0x9ae112826a8d57 0x9b2137c22504dd 0x11fc252426d844a 0x123e23e848e894b) (w 0x1b4235fc6910da5 0x1a4c31546d18d22 0x8fe111823e8c57 0x34c2120c2230481))) (q (q (w 0x1c4c60246d38cb2 0x30160978c4e95f3 0x20a264ec3fd1939 0xac465748298e26) (w 0x32be1028cf08563 0x32fa466c6571199 0x134c5824cbf8cae 0x5ee2e7817a960b)) (q (w 0x32d2678c65d1a7d 0x81417f4cb58d22 0x2d7632b8b5c85ff 0x2c0265cc65f1971) (w 0x1e9c0024b018446 0x1e7e3cf80048f4f 0xa2002c7a50009 0x1eec02940298f66))))) (q (q (q (q (w 0x1e963e480dc80a7 0xa9206ec7cb01b9 0x203415247b39016 0xa9640882a48f77) (w 0xbb2163c817058d 0x206417647c99036 0x1f2e41b83b485db 0x130a1dac8390769)) (q (w 0x218c261480b90c2 0x204643384c2901b 0x13a2261c8690985 0x21b428444e990d6) (w 0x18ae44e862a8a13 0x1c3240bc8d70e19 0x236c386481991b2 0x1fa647987e88e1b))) (q (q (w 0x1e923e5c8f30f95 0x23a416347a591d2 0xed647483b4858f 0x1f1240bc8e9102d) (w 0x234401447c591a2 0x1f2646887c88053 0x1422274c8d109d1 0x237c40c450991a2)) (q (w 0x1f1e44c87c69033 0x1fb23ecc8990fb1 0x226402947ed9132 0x37644c80dc80a7) (w 0x22fa3fcc8e10ff1 0x23843d9481b91c2 0x202e470880a8f67 0x1e7a3f9c8e30fe5)))) (q (q (q (w 0x238c3dd479f91c6 0x2036471880c8f77 0x1fea3fac8dd0fe9 0x237442847fb91ba) (w 0x20e646e8856906f 0x22da428c8dd10fd 0x23140024857918a 0xa9646282a4800b)) (q (w 0x220a429c89110a5 0x224444648619122 0x1e9e44887a690c7 0x62408c8911021) (w 0x133400c486794d6 0x12162428018899b 0x62434c9b10031 0x131c00c447b88f6))) (q (q (w 0x134e2698018898f 0x62435c9eb0031 0x295c00c486d94c6 0x220e51e801890ff) (w 0x62446ca770031 0x29bc00c489194f6 0x227652d80189133 0x6245bca230031)) (q (w 0x24ec00c48bf94ce 0x234652f8018918b 0x6246bca070031 0x258c00c48d99226) (w 0x5e00b84d68033 0x135a46dc9b509ad 0x4c26b400d801a 0x135e4e888da8027)))))))) (q (q (q (q (q (q (q (w 0x21a2433c9d110cd 0x26cc23d48698442 0x18ae114862a88f7 0x21b2435c9a110d5) (w 0x26e443f486d938a 0x220e4d6888290ff 0x2242446c9dd1119 0x275444c489193c2)) (q (w 0x22764de889c9133 0x22fa45bc9a9116d 0x24bc46248bf9392 0x23464e088d0918b) (w 0x236246bc9a511ad 0x255c00c48d9920e 0x236e2648b048033 0x32523d5c6810f55))) (q (q (w 0x2d7c22348dd846e 0xd5a46fc4111622 0x25da470c2371712 0x2fa2471c3cf07a2) (w 0x8d4474c349068e 0x952479c35506b2 0x241e1b38c3f005e 0x1c4c5c688a111c1)) (q (w 0x4c00b8a7291c3 0x1212489cad1001a 0x29ca49dc141026e 0xd5a4abc141026e) (w 0x23ac61588a31926 0x199434e874111de 0xdd24b1c711046e 0x33724d4c411025e)))) (q (q (q (w 0x309c1ba49ad8e1e 0x108466188fd1363 0xd9a4dac12f068a 0x17ac00949eb8492) (w 0xb543a94a078bc2 0x1cfa51ec4871447 0x2bfc0de89ad032e 0x330c47e88f50fde)) (q (w 0x1a7439885d70842 0x296e164825894af 0x34ba52fc4211621 0x2842531c31d0d3a) (w 0x2842533ca09093a 0x28e2535ca170d86 0xd9a537c4170822 0xf5c4ad4a77848e))) (q (q (w 0x28f43a74a7b87a2 0x2c1629b861c947b 0x13cc51e4b898bd6 0x16b4649c74f0a9a) (w 0x295e3878a56992b 0x2bfc3a48c891359 0x298c34e88cb1142 0x31ac0e04c898e1e)) (q (w 0x31ae0e080ab037a 0x2c4246fc3cf11bd 0x104463ec34518fa 0x2094452863299bb) (w 0x19944b183570e02 0x34be34e82370e26 0x11da698c5bb0ead 0xccc67b44338866))))) (q (q (q (q (w 0x33de23c8473064e 0x34ba69fc58b0c15 0xa0a4b1c9630e0a 0x15d45454d2f97ba) (w 0x357e01c83629abb 0x213c24742b18562 0x18cc318880b0472 0x1ccc2c8852d0a46)) (q (w 0x26b43a486e70e02 0x211c4508aff119e 0x1c3c33284511086 0x121a6b0c3190d3a) (w 0x1d4c1b184f705a2 0x9945f44d638ea2 0xac41b24d6584be 0xccc19382b48563))) (q (q (w 0x359e08e87a08667 0x18a436182630c99 0x2ea62e18ba89ad3 0x148e29185290985) (w 0x34826b5c69f0dc1 0xc642284d6d84c6 0x1a3c34886e29adf 0x89411182829ae3)) (q (w 0x16a62f985a89ae7 0x5fc6bac14901c9 0x22ec3564d7781fe 0xd341ba4d799022) (w 0x2ae26bec11d1af7 0x1c2c1ba4d7f8cca 0xf84152883c9b03 0x20f6164825487c3)))) (q (q (q (w 0x193a6c1c4f50145 0x172c3b14d8584c6 0x45c23d4d878842 0x4542a74d898206) (w 0x153a6c6c5bb1b17 0x17cc4894d8f822e 0x1c141b94d918bee 0x365613083769b27)) (q (w 0x2b6400680131121 0x366634d86e09b2f 0x18a46cdc6c30c95 0x2c404c80cc9b3b) (w 0x107620e87609b3f 0x88c11486331385 0x359e0918d669b43 0x6f26d1c11f06e9))) (q (q (w 0x2c4c5844da58fde 0x2c2644d8893184e 0x29d46d3c69d0c61 0x36a623e848314c2) (w 0x1a3c34a874115a5 0x36ae39889ac95a7 0x20fa1efc83b07bd 0x10961d88425054a)) (q (w 0x20ee27a8037092d 0x20fe08a81b90aa6 0x1d0a6d6c5f70ad9 0x29ca1e5c3cb0e6a) (w 0x20720a4c149029a 0x215218fc31f0f66 0xd9240ec48f0876 0x1a4c31948558706)))))) (q (q (q (q (q (w 0x36c6384864e9b5f 0xa126d9c2dd06e5 0x193a6dac2250446 0xb6c690404f809e) (w 0x1340274db785be 0x36e626d848e809f 0x112a6ddc6290c61 0x1fe41374dbd877e)) (q (w 0x1a3c6d747f99172 0x1aa415d87409b5f 0x30ce61987409b7f 0x9526e0c03d0909) (w 0x8c14246b58d6a 0x5c009886c9b87 0x1c41444dc5801a 0x20141434dc78472))) (q (q (w 0x277465647d78fae 0x8ac6e04cad87e6 0x12642e0856c9b83 0x372e39c875e9b93) (w 0x16fa6e6c11f06ed 0x3426e7c55109e2 0x1aaa6e8c0b90a76 0x22726e9c8111176)) (q (w 0x2a6400b800d0026 0x375e5ee82869bab 0x212c2254dd9889e 0x3776422844a9bb7) (w 0x15b268ecd1d089d 0x2d4a6efc1491b22 0x2bec58983750e0a 0x378e45482869bc3)))) (q (q (q (w 0x1d826f2c5b71225 0x98c1424de79626 0x1cfc5e086309bd3 0x2f0638786a709b6) (w 0x196c6b685030c9d 0x2bf2281c2630c52 0x125a6f5c79d105e 0x37b62a7855109e2)) (q (w 0x30026f7c0090206 0x37c62098bd797ae 0x13c46f9c00d092d 0x22ca6fac54f0aa2) (w 0x37e61b98df7984e 0x30362ca83d71819 0x204260bcc170895 0x1ffa6fdc5c90b86))) (q (q (w 0x2f7422347a38f46 0x2b6400b8d9697bb 0x98c6f1864e9b2f 0x5626f1c65b0c52) (w 0x37fe4198dfd8fb2 0x30d2700c7191ab9 0x32bc17f8c9905f6 0xca415a42ff840a)) (q (w 0x8ac1b14335866a 0x262c17f89149c07 0x342702c9b9150e 0x2bec1ba4e078656) (w 0x172c6f04e099082 0x30e42284e0b8822 0x378261cc3d50d4a 0x21042274de18826))))) (q (q (q (q (w 0x3202706c4131bc2 0x98c6ec4e0f84c6 0x35861df8d609c23 0xde26afcd5f06c9) (w 0x2ee42274e138236 0xefc6694bb98e62 0x348413e86e299a7 0x1d7270ac8cf0c66)) (q (w 0x16dc3a74e178e62 0x2dc0684e198d66 0x30dc1b24e1b8656 0x15d453e4e1d822a) (w 0x3472700ce011c3f 0x1cba710c5cb082e 0x47c4c64e238732 0x357c35a83629c4b))) (q (q (w 0x1a9c31846b58ea2 0x125a713c70f0916 0x1442524e2989e6 0x103c1338372894b) (w 0x38b613483769c57 0x204c40787a71ace 0x34c01580d09c5f 0x38ce27589129c63)) (q (w 0x1d02627c11f189d 0x1e343974e3587a2 0x34c01580a29c6f 0x14ac305402b81a2) (w 0x38ee08681729c73 0x2c7636187311639 0x72c0e482f9017d 0x38f640b88f4817f)))) (q (q (q (w 0x31ee361873118f5 0x38fe47a8aff1359 0x295a720c0fd02d9 0x1cc45db4a57825e) (w 0x4ec4354bb78d3a 0x1e143a74e43826a 0x391e2d685549c8b 0x12aa5e4c3bf1791)) (q (w 0x22543054e4980b6 0x1cc45f888f4912b 0x16541ee8aef17e3 0x393604281729c97) (w 0x4ec0b84e4f820a 0x192a728c07f03fe 0x1d8a24dc6c50936 0x105c2e58e538d86))) (q (q (w 0x343421584729cab 0x1ad635a8d629caf 0x396601e863b04a9 0x396e0b6805702e5) (w 0x39761b38c3f04a9 0x397e17b87250459 0x3986358824d0c81 0x27ba731c6730c7d)) (q (w 0xccc6104e658e32 0xc043714e6787ca 0x1b0c38b89f49cd3 0x18a43878da69cd7) (w 0x2dce5b986e09b4f 0x32ba736c6c3193e 0x30fc72c4e679cce 0x39c6177822c9cdf))))))) (q (q (q (q (q (q (w 0x30b2739c5810ebd 0x175c67843fb87f6 0x195c3194c2d882e 0x89c1b94e758c52) (w 0xe545b34e77844a 0x39e62098a7896cf 0x188273dc3d112c5 0xec2a74e7d8f1e)) (q (w 0x86c73e4e7f8a9a 0x1fbc21081bc9d03 0x3a0e57e85cb11fa 0x28ea5edc08917b5) (w 0x188473e87751cf2 0x3a162b98a549cf3 0x3a1e2eb87b10ad1 0x153c744c0e108f5))) (q (q (w 0x1882745c5851cfe 0x30743af4e8d82ca 0x210c47a88e50892 0xd141e8881711aa) (w 0x104c39884830902 0x35442eb8d24983b 0x3496240847f025e 0x3a3e3c082030c41)) (q (w 0x3a22748c5731271 0x42c23d4e89821a 0x104c46a8bd29d27 0x7443bc8a790e62) (w 0x120c240861f0c3a 0x21e25e9c3d1068a 0x23546044da59b4a 0x120c240834507a2)))) (q (q (q (w 0x322e2f28c8a9813 0x62204fc09f031d 0x3a1a74ac20f0406 0x3a1e097848108fe) (w 0x120423f8da50ad1 0x5c006847a9b4b 0x13b474cc5371d2f 0xf5c6004e9b94d2)) (q (w 0x3a7e24a85509d3b 0x3a863128511039d 0x5b2751c20102d9 0x8040c44ea5841a) (w 0xb441284ea7841a 0x3aae1fc87569d53 0x2582756c3a11d45 0x11fc6c24eaf82fe))) (q (q (w 0x14f474c4eb18906 0x3a4e0708e929d33 0x1d52759c5ef0ed5 0x44c23d4eb58b76) (w 0x26c443c4eb781c2 0x3abe75789869363 0x39fa75cc57514a9 0x3af623d8ebb8b5a)) (q (w 0x369609785c71b49 0x296475fc56f14a9 0x3b0e0868b8a9d83 0x46c4f483a702dd) (w 0x2bec450837515f2 0xf3c22588411086 0x29541b48a05068a 0x12540188dc114c2))))) (q (q (q (q (w 0x11ec086848308fa 0xee453c84130aa2 0x25840c6871503de 0x3ae449c810d1d86) (w 0x3b0e23d8ebd14ba 0x2882762c7ed0379 0x28ec5388e8b1d86 0xfe43c187529d87)) (q (w 0x29c47618ec78b76 0x3b2e29c86249d93 0x11ca766cc2b114d 0x3ae449c83a51d4e) (w 0xee41dd8ebd14ba 0x3b0c3c18ec9031a 0x24e2753ca711d16 0xe9467d4ebd9d72))) (q (q (w 0x3b0e2d68a5c99f7 0x3aba764c39f06c9 0x672757c1e303de 0x3b0a0cec3590fca) (w 0x2964070854f1d7e 0xd146d140e18e32 0x368e40082888fcb 0x38653880e11d4d)) (q (w 0x1c441ee80f10339 0x13c42a8419d868a 0x373e6e7854e9d4f 0x373a753cea70a9d) (w 0x7a40ce8a051b12 0x29d44b08a5d0b2a 0x3a246e7419d82ea 0xd5a0cec19d1272)))) (q (q (q (w 0xf4411b8af91d9a 0x28ec4f48a05068a 0x1c3c1d283a7073e 0xc45308a5502e6) (w 0x153c2a881a5092a 0x29d4510848308fa 0x11ec75b8a7101c2 0x11ee38a8a7883d3)) (q (w 0x3840ce81e91d79 0x7a652e8a211d16 0x296257cceb113d1 0x10446d28d898e32) (w 0x5b41d28a3b1d5e 0x38c0ba8eb91272 0x5fc4c3854f034a 0x28840ce8eb703d2))) (q (q (w 0x29740708a711d16 0x6963308eb0833b 0x2be20f4ce090895 0x3a9257cc6550d06) (w 0xc5c2274da5874a 0x3a665348e989b9f 0x2d4a752c5af0c41 0x3a645e94eaf8e62)) (q (w 0x30746048a6d0b16 0xe7c5028bd38e22 0x1cc45e94eb78e62 0x299432e8a5497a7) (w 0x1e2c5368eb98e2e 0x195453a8eb70e5e 0x3afe1d28cb29d7b 0x3afc51d8ebd08f5)))))) (q (q (q (q (q (w 0x2f845884ebd8caa 0x261c52c8411025e 0x120423f85ef0bce 0x38f47574ec38b82) (w 0x17047618a790e62 0x1c441a284830902 0x38f475b847a9c7b 0x29c271ec39f140a)) (q (w 0x6ac3104eb78e2a 0x30fc1dc8405041e 0x16043254c3f9d92 0x11fc3618b031d9f) (w 0x1c5c5324ed18906 0x29b476aced11da7 0x28147498c3f0f16 0x29e4398841317a6))) (q (q (w 0x38f42208ebd1d6e 0x29c40708a75033a 0x3b525e9ca211d16 0x29c475c8a750e62) (w 0x30fe51080e10826 0x1c5c3978af914c9 0x22b461f8a6d0f16 0x38f43988b5311ee)) (q (w 0x29c40708a75033a 0x2f4c2e08a211d16 0x11da57cca7108f6 0x1d7c1808bd38812) (w 0x22bc46488f90dca 0x2994361864b174a 0x147c74d8a6d0e2e 0x120c23f8e810c4a)))) (q (q (q (w 0x195410d878f074a 0x30fe53a87311d7e 0x11fc3618ecf193d 0x125a71ec7310906) (w 0x3a242d5855119ce 0x29b474c867d0c4e 0xe9438b8a651c7a 0x3afc32a821b0f1e)) (q (w 0x1c5453c8c3f0b82 0x29c47458af91476 0x3860ce80e114ea 0x67638c857314b1) (w 0x93c62c4af994aa 0x38457c8938987f 0x4942b440e194e2 0x1f9257cc48108fe))) (q (q (w 0x16ac2aa4c598842 0x3a2e2d7854e9d13 0x15044c382070c49 0xc5c6138911189e) (w 0x98c6f186871166 0x195423f86491d62 0x15b2749ca6104f6 0x3a6e0a684a7894e)) (q (w 0x3ac620881e3089d 0x20ca75bc65f1da1 0x104c7684eb98fda 0x3b3e35786409d7b) (w 0x1b82742ce851271 0x307257bc63115ee 0x7f43104c1d8e22 0x1cc432e8ebc9dab))))) (q (q (q (q (w 0x29e453a8a6d1476 0x1dd43c0878b0f1e 0x1d4c1b08d429d7b 0x1d3a76bc5ad0e5e) (w 0x67449c4ed98b5a 0x3b6e52e8d43021e 0x326c24b84f30e9d 0x161c7474edd8b5a)) (q (w 0x6a40c681870232 0x1c00787530772 0x16b45328edb1d7a 0x61e52e8d4314ba) (w 0x6a635786b3092d 0x161c286853d0025 0x73a747c6210c4e 0x3a440078e950276))) (q (q (w 0x6342f680bd0776 0x16ac2d780130312 0x29740078a690b0a 0x29e432e8e3c8313) (w 0x3a3c2e085ef14da 0x15cc49c82030c42 0x1c542ff4e3d94d2 0x188431385870a1a)) (q (w 0x28ec692847a9d1f 0x3a3c74889870436 0x61c53a81891c7a 0x29645328a5d1d7a) (w 0x22cc6138bd0830f 0x3adc32987050313 0x98c241847f0d86 0x61c52a4e3d8826)))) (q (q (q (w 0x1c5c510871901c2 0x38438c8ec081c3 0x61e2e28eae81c3 0x3a3e1a2871106b1) (w 0x3a5604183a1053d 0xd62760c1091715 0x16142a74edb87ba 0x6f475c83749dbf)) (q (w 0x3b860f3844a9d73 0x2ed2771c1091d15 0x3845384bb58b0e 0x3b960ee844a81c3) (w 0x39274cc0131d31 0x3a5a773c13901f6 0xbd423b4e978026 0x29a474c42f58532))) (q (q (w 0x3ba62768e998a6e 0x29644c3812f0ad1 0x120423f8cd70bda 0x29a474b4eeb8b82) (w 0x3a5c77586249d2f 0x50c2534ee99dd2 0x3bae16b84ac894f 0x3bb62ef85e51d2d)) (q (w 0x1daa777c5e10b11 0x2fa778c50d0a1e 0x5ac02a85110196 0x1cc460440cb8392) (w 0x4bc5f08a5e9813 0x3bce1df875497c3 0x362277ac4eb0a99 0x29e453a89871a4a))))))))) (q (q (q (q (q (q (q (q (w 0x1dd43c082031476 0x3bde30e861f1d02 0x3bda77cc21b0c49 0x80c2ff4ef78b56) (w 0x131431387190bff 0x295277dc7150992 0x3bec38b8a651d7a 0x28ea75ecef70b56)) (q (w 0x29e453a8a6d183a 0x1dd43c0878b0f1e 0x2be409289b09def 0x29e42098d89068a) (w 0x288453889391d86 0xc6470649b18b82 0x362475e8e849d87 0x306e1ea8c1a9d0b))) (q (q (w 0x3a165108e8514e1 0x3af610782150751 0x1c5c53c8d9b14c9 0x120c23f86550e2a) (w 0xdd26cdcba514e2 0x3bf61a28efb8826 0x281451d8eff824a 0xe9c1ce83a31272)) (q (w 0x1b0c329826313d2 0x1c5c53c8a5914ca 0x120c23f87150e32 0x2e946cd872f0ca7) (w 0x366e5388a2115f6 0x194a780c71714e1 0x1c3440b8c271156 0x120c24087110e62)))) (q (q (q (w 0x26c45aa4653868a 0x27a41d383a31476 0x120c23f864b0cbe 0x29c47808a650e5e) (w 0x28ec0928efa9363 0x2d561d383a31272 0xddc1d281251271 0x27a471e82631476)) (q (w 0x26c44598c2716aa 0x1cbc1a2865314ea 0x29c438c8a591442 0x194e7808a650d86) (w 0xe644f48e3d1475 0x1cbc3298a05073a 0x28847808a6514e2 0x29c2329ca7108f6))) (q (q (w 0x14c437249b188f6 0x244451d8b55863a 0x261a71ec2190436 0x15a474b812f0bda) (w 0x189431385c10b06 0x29540ce89391c7a 0x22c43d6871914b2 0x11fc4d886c30c96)) (q (w 0x29c451084830902 0x19546cd88c91d0a 0x6765388ed30ca6 0x194e53c8be1130d) (w 0x120423f85e10bc6 0x17ac32949b18b82 0x11fc4d88e970bda 0x3bb452c85c10902))))) (q (q (q (q (w 0xde4209847a8903 0x49457c8879184e 0x27a449c8a3b04c6 0x28141ce839f0732) (w 0x17047768a590902 0x3a4c03d8a5488f7 0x7f44b044818cfa 0x349462e898707ae)) (q (w 0x29e452c8ed714ea 0x98c24087150e32 0xe644f489391476 0x12060e8839d073e) (w 0x1d46e6811f1bfd 0x2584488898701e2 0x3af4131821d0412 0xd140e889e90752))) (q (q (w 0x194e49c8a21140a 0x29d453c87111811 0x28ec2c585ad0e2a 0x29c432983a312c3) (w 0x2582329ca21140a 0x28145388653074a 0x18942c584811442 0x1c5c532847b0c3a)) (q (w 0x29c4742819d14da 0x80c748447b9442 0x189c2f18ee88903 0x33144c384810c4a) (w 0x1c6438a8a5914f2 0x98c45888af0f5a 0x1a0c52a89e9034a 0x1c5c532847b0e5e)))) (q (q (q (w 0x288423f819d14da 0x12b20cece8514e2 0x19041b1847b85aa 0x27a4530839d0492) (w 0x3b4475b86550cae 0x120653a873114da 0x3b4a329c59f0b11 0x28ec50284130902)) (q (w 0x1e2c3c78ef714f2 0x3a140ce87750f02 0x3b4a0ceca711442 0x12fc42c8ba5034a) (w 0x2954488866900f2 0x3a5c74c853914da 0x69628f847d08fe 0x28840d280e10ca5))) (q (q (w 0x3a1a0d2c19d14e2 0x178c53c89870842 0x143452c8e970bc2 0x67451081a51dda) (w 0xe744d88a04834b 0x28143898da890b3 0x1a040878edd14c2 0x38f4397817319ce)) (q (w 0x15cc0348939074e 0x228442f88c9097e 0x192c45588b1174a 0x120c23e847f0cba) (w 0x29e4361871914b2 0x11f638b8a650e2a 0x27a40ce851f14aa 0x3a6223fca71034a)))))) (q (q (q (q (q (w 0x38423f8a6d0ca6 0x120450240e1833a 0x185430d8ef71cf2 0x288407087810f16) (w 0x299438a8a79033a 0x29b2070ca710e2e 0x1cbc3418a5508fa 0x14343098e9710b2)) (q (w 0x27a438c8a5901c2 0x147c5388a21034a 0x13b477a40e1833a 0x3860ce80e1034b) (w 0x38452e856f1b11 0xc6437240e194aa 0x11f61d2872e833b 0xdd223fc3d106ad))) (q (q (w 0x4242a744818236 0x1bdc28786ee8c27 0x194e13d86888c37 0x29c242cc1ef0895) (w 0x4340b740e181c2 0x190c754863e9223 0x29c438d80e09273 0x261e2d5854c92c3)) (q (w 0x26c62d687710e9d 0xee018803b02dd 0xd9a510c4c90bf5 0x9ba51dc24901f6) (w 0x3645f4426f8ff6 0xdcc71583770816 0x2996124836294c3 0x130a536c32116c9)))) (q (q (q (w 0x2dea53ac4e50afa 0x94253cc41b083e 0x18fc1668af9807a 0x1dfc59e4b658c82) (w 0x193c172826a97c3 0x197424d4c098c96 0x7d40f189028937 0x362637f83749a4b)) (q (w 0x3400980171189 0xeec0c64d9b9292 0x36a61db82b48777 0x1d04011843b14e9) (w 0x38f61ab874306b2 0x722474c8e906b1 0x3f42a84e798776 0x1cc41ee8bc49d0b))) (q (q (w 0x4c46ca823e978b 0x204c40787a70fea 0xbf428d86d89d0f 0x2f444158d728db3) (w 0x193c4548d729d23 0x271c4e9849d0632 0x89432a86730cfa 0x89c23f4e938452)) (q (w 0x300c4d3447f8446 0x4fc0a2897b1d2f 0x26da74cc227044a 0x3ade4dd8ea98ade) (w 0xc6c1404ebd9d32 0x5b2768c99f100a 0x241275ec20d1d7a 0x21404488311da2))))) (q (q (q (q (w 0x269c434806906ee 0x4f409a813b02e6 0x88c11382250402 0x11a46604ed18236) (w 0x50409b885510d2 0x3b444bd8c03134e 0x25545f189a3044a 0x88c11387311d7a)) (q (w 0x25ec38d8e9690ab 0x274c42a816d0402 0x1e344ef89bf13b6 0x1ddc3c78783074a) (w 0x269a42ac227044a 0x1c644dd4be38e36 0x3a4618c8e909d2f 0x113c03481d102d5))) (q (q (w 0x2bec40288410502 0xc645e884131062 0xe9c1c9899f134e 0x3af61118227044a) (w 0x8946138bd117c5 0x22c4cf4ed1844e 0x3b4e18e8319120a 0x277a75bc7191d6d)) (q (w 0x1c5c4e34ed78e2a 0x105c47e8b031dbb 0x5b4101897b1da2 0x276c4ef87311d7a) (w 0x1e2c3c0877513a6 0x21544d58eb7137e 0x21042244eb781ce 0x25ec61689b69d7b)))) (q (q (q (w 0x8940a2813d1376 0x309c47e8b02985b 0x30b44d38bd10826 0x89c1128717138e) (w 0x1dd44e989df0e62 0x78c5c84c2d8f16 0x4f45ff89a69da3 0x17147688bff92f6)) (q (w 0x8943988e991376 0x20141404ed1844e 0xddc0448831133e 0x4f409a89a710d2) (w 0x46c1118227044a 0x1f4a140c05700d2 0x3b5a3e9cc050822 0x30b661689bf1da2))) (q (q (w 0x3b464dd8145134d 0x172c0f18ea91c1a 0x1db43c089df137e 0xa044bd8c2d13b6) (w 0x30bc4d142818236 0x21a4225802f07a2 0x269c47e81371096 0x78c20b8c031922)) (q (w 0x1cc402b8227044a 0x17145ff8e991376 0x277c3988e991376 0x1e2c3b989db137e) (w 0xa0476989d30efe 0x21544d58227044a 0x11fe388847e8503 0x5cc23f839f1345))))))) (q (q (q (q (q (q (w 0x26fc3c0820313b6 0xddc4168b8d1d52 0x4f409f89a71376 0x21544d58227044a) (w 0x3b0a5ffc2810236 0x26fc4e985cb03c6 0x1db43c0877f13be 0x20b45c6847f13b6)) (q (w 0x267c4d3841106f2 0x30b611283a70726 0x274c105831d1209 0x276c1e7877f12aa) (w 0x210423f844f0896 0xde44168afb171a 0x2f8c0e882250822 0x25ec616828102e6))) (q (q (w 0x21544d5811b17fe 0x3b2462189a6985b 0x310e11382250e36 0xc641df8aed133d) (w 0x26fc0f18c4295db 0x26ac3b6878113be 0x268c5ff897b10aa 0x2bb42274c43985a)) (q (w 0x2bec4e988410896 0x277c20883790ee6 0x4e474c89a710d2 0x26ac11281450286) (w 0x2ffc4bd811b10aa 0x276c61689a3073e 0xf5c4aa4aed9886 0x2104482844b0416)))) (q (q (q (w 0x30143e98afb063a 0x1f4e0e882250822 0x3b244e18d61133d 0x30bc434824f048e) (w 0x1f4c4d38141026e 0x1f4e0e889cb135e 0x23f44258dbd1d91 0x1dcc4ef84171aa2)) (q (w 0x2bb44dd87d313a6 0x2ffc4bd88551356 0x310c4ed8c2d1346 0x2e4476847d383a2) (w 0x24141eb831d06e2 0x8644e989df12aa 0x26fc3c58775041e 0x89c11281d10fa6))) (q (q (w 0x25ec08d88551356 0x5cc62189db17fe 0xa0461689a3073e 0x26da140c0e71d6e) (w 0x1f4e4dd83718ae6 0x1932434c571137d 0x127432749af9152 0x2bb611482251397)) (q (w 0x36825ffc69d0c65 0x1c3c34e8d73187a 0x19cc4cf89c30632 0x1932616c6550cf6) (w 0x45c53b4c2f8d86 0x310e18d8d72987b 0x34a648c1d70895 0x275a6b0c5410432))))) (q (q (q (q (w 0x22bc3264da18e36 0x2bb44db4dbd9062 0x1d4274cc6551c1b 0x3b5a75bc5b1090e) (w 0x4941bb4ec397a2 0x275c38c87d29da3 0x26fa3e9cd59125a 0x26ec3e98ea99d52)) (q (w 0x15c449647d38e32 0x89c1128ec29da7 0x3b5e10084729d87 0x274a3e9c7d313ad) (w 0x1dfc4d589df1d22 0x89c11287830eda 0x34f669e864c9d23 0x274a5f7cbef0dc9))) (q (q (w 0x26da616c677185a 0x20bc3af4ee98cc2 0x3bde34d86409ddb 0x1cbc780ce99138d) (w 0x3b72781cba50e2e 0x1a74781889f1cea 0x25ea781c2230e1e 0x310c097890505fe)) (q (w 0x22cc613880906ee 0x267c4e389b715da 0x89c11286810ce6 0x19543c789cd0442) (w 0x269c38c89bb1966 0x3c0c4e142219b42 0x26ec3e989db0442 0x11da110c78f0e32)))) (q (q (q (w 0xc0449689cd8436 0x36d46b9840900f6 0x22cc61388091cee 0x19543418aed133e) (w 0x1c5c4db89c71966 0x269c3c7822113a6 0x88638c89bb1b42 0x26ac6d08ec3134d)) (q (w 0x30b47804cb38442 0x274c3618edc985b 0x104c3af872f0f16 0x30b438a89df0e62) (w 0x20c461388af11fa 0x269c11089ab1966 0x26ec3e989db1b42 0x3ba470642218e32))) (q (q (w 0xe744cf8717138e 0x4941bb8831115e 0x1c644dd839f125a 0x8946d089a70442) (w 0x171464f4221844e 0x1c5c4ef89c70e62 0x89476847d38e2a 0x2bb476e4c2d844e)) (q (w 0x30ba659c831115e 0x1d72706c229044a 0x3aa276ec7310b8a 0x88638c89bb0442) (w 0x26ee1ca83e314c9 0x343461a842b1995 0x8844eb4a659cae 0xd741ee89548443)))))) (q (q (q (q (q (w 0x88c11380e70212 0x332e11089a30e22 0x46c32a8cb306ed 0x89442a8da50e5e) (w 0x21564d589d7044e 0x2154659c3a513ad 0x36844d348559356 0xd5c1ee895510aa)) (q (w 0x88c66589b708fe 0x8844d18711171a 0xdc4496447f844e 0x1f4c4e9437188fe) (w 0x269a23fc78d137e 0x89c1128da11da2 0x275a3e9c371105a 0x26ac5fe89df0e2a))) (q (q (w 0x20b44d382211346 0x24b4659822506e2 0xe4c4eb48558fa6 0x21563e9892d10aa) (w 0x1c5c4ef8e0d138d 0x275c1b888ab0e2a 0x269c5fe89aa9967 0x3a64397871b0f1a)) (q (w 0x1c544ef8717138e 0x268c1128cb313a6 0xdc4455882d0442 0x11fa659c9d710aa) (w 0x277c5fe89ab1d7e 0x1cbc38d8715134e 0x32cc32a87d3125a 0x20b447a885513ae)))) (q (q (q (w 0x8844d1822506e2 0x11fe1df8b9e86e3 0x24b23e9ce93136d 0x2ff461689ab1d7e) (w 0x39c1aa881f15f6 0x153c4d389df077e 0x16b438d87150ea6 0x268c11182250f02)) (q (w 0x21561b889db0442 0x1d4c4aac5bb12a9 0x26fc1d28ed2973f 0x276c3c1872f10aa) (w 0xf3c5cf4cb386e2 0x2e3437c8357077e 0x2f44209882d17ca 0x1c544d389df0b8a))) (q (q (w 0x88c11382250e36 0xdc44ed82211346 0x32cc4d58855137e 0x332e0738c86973f) (w 0xd6a434c85510d1 0x20b45f28b8d0df2 0x89c1128bd10826 0x2f8c11089a30446)) (q (w 0x1714434892d0502 0x276c5cf876d13be 0x26ac42a89bf06e2 0x1f4e3e982819966) (w 0x3c41df89550ead 0x18cc1ad83570d36 0x39c244855090ab 0x30ac450835b0c6a))))) (q (q (q (q (w 0x1c4c36988b31156 0x19ec4db89c3138e 0x88c11382250d02 0x195411089a30452) (w 0x8044d548698502 0x110c073897b02d6 0xd5c08d812f00d2 0xddc6da8d7306b6)) (q (w 0x309c4048c2b1cee 0x268c1118227044a 0x1c6c4d386550442 0x2556434899f0502) (w 0x26ac1d2820108ed 0x4bc180897b1d86 0x39dc1bb8d730812 0x207c4128afb100a))) (q (q (w 0x12242a880e706b6 0x8944aa88a70c6a 0x3a441148223044e 0x1c6c4d38869133e) (w 0xa0432a837113b6 0x89611089a30e26 0x20b45c688a110a9 0x1c4c112892d185a)) (q (w 0x268c1148223044e 0x21a44cf8e910442 0xdc44ed871b134e 0x11da110c2810caa) (w 0xc0448283a5042e 0x35cc621892d0812 0x309c4048c2d1cee 0x26dc4d58aed1166)))) (q (q (q (w 0x19cc3e989d3138e 0x3a4411089c30cfa 0x1c6c4d38869133e 0xdc44ed82810caa) (w 0x88e1d08ed68443 0x189a110c22113ad 0x88474b42258a1a 0xe8404481728443)) (q (w 0x88611089d6844f 0x1bbc37b850f0db5 0xa0603482848453 0x8641b8c5410c49) (w 0x21560738d428fa7 0x21a618083bf08f1 0x18aa482c581193d 0x13e477544838906))) (q (q (w 0x24b63bc8b888c57 0x28ea4aac68f14e9 0xe7c667497b8736 0x236e2d288da933f) (w 0x36724d1c65f1ad1 0x75c46f49a78cae 0x26ae3318a6291bf 0x343a4dbc70f1b7d)) (q (w 0x1c445e249bf8732 0xe0e1c18cee9387 0x35e24e3c7711929 0x7bc60649d38d1e) (w 0x276e26e8bc093af 0x29924efc1e31c41 0xc8417a477b8ef6 0x237638988dc85eb)))))))) (q (q (q (q (q (q (q (w 0x30e251dc70f1865 0x133c2fe4a63862a 0x196c6b645f98bf2 0x29963888e4a8bfb) (w 0x18a411b87130c69 0x32ac5f3893c94eb 0x3640278be895db 0xd6c1ab82dd0762)) (q (w 0x30ac5fd83770506 0x98c1a28c271012 0xaec1ab4b898442 0x20246158b890506) (w 0xa0a15dc263068a 0x196c6db82e90f46 0x1e9a174c5fd04c6 0xddc012804f01b2))) (q (q (w 0x228457d835b0c6a 0x1c4c40087ff171a 0x18a41b680e1068a 0x884131865b046e) (w 0xaec00e835a8f47 0xdb407083451856 0x12cc271848e8577 0x229c31a86330042)) (q (w 0x214c3d182850576 0x196c32787131026 0xd14174862904c6 0x8842fe8691046e) (w 0x1cec2a4870c90a7 0x219441b848e8a93 0x152440e448f89c6 0x138c15e8853091e)))) (q (q (q (w 0x229c31a86330966 0xdb407087130576 0xa0c2fe86910a06 0x196c3278285008a) (w 0x116110862904c6 0xa1215dc23d06b5 0x333a035c26500d6 0xe7c0878d011cde)) (q (w 0xd6c7668634891f 0xecc1b944b38e26 0x30c432645038762 0x1c3616f82dd0a93) (w 0x1cee01e863b092d 0x20760878d011d4e 0x18a441bc49d0c95 0x2e7e55a8dc49713))) (q (q (w 0x2f0604182750539 0x1776406888f0bb9 0x20363698df706ed 0x223e094834d06ed) (w 0x39325e2c2b90481 0x86c0b94be38216 0x2fa61cb8c3c97cf 0x134c24285bf0aa5)) (q (w 0x171c5504c0d898e 0x17144ce4c2d8b96 0x3032616cc2d131a 0x26b2606c22b021e) (w 0xe5c6764c3197ee 0x2fa474a8c0c9867 0x5ca606c3f107e6 0x3032232c465051e))))) (q (q (q (q (w 0xe5c23282491bde 0x37bc5394465821e 0x5bc23480611676 0x2074232828b02e6) (w 0xe5c220810f0492 0xd9c5f48c3304f6 0x333a145c397021e 0x7b44a94465872e)) (q (w 0x78448041ed9206 0x24520f6c1ed03b2 0x14b42998a870666 0x14cc2978a88903b) (w 0x2f361a28bcc97d3 0x4c006801711b1 0x89431048d9923e 0xb6c17286e4844b))) (q (q (w 0x3036704844885b7 0x36a261cc413068a 0x6d40db82f905a6 0x4ca0dbc1cb16d2) (w 0x2da61ba8373009a 0x310e08189eb1bdd 0x18603080650ad9 0x16e02b805b0ad9)) (q (w 0x2dea032cc8f0ec5 0x18d431984e30d42 0x4bc1bc44e38442 0x17343ae4c8f8842) (w 0x81c0e44c958e6e 0x17342e98b7a9957 0x212c2244cb38442 0x14e40064cef91de)))) (q (q (q (w 0x1ae43a74d0f8a7e 0x8840bc4d69947a 0x32861108ca082f3 0x32e2684c2211a11) (w 0x88465a4cb98442 0x23ce11088f2996b 0x1e6a6b2c2211ac9 0x884002479b8442)) (q (w 0x1e7e110879e800b 0x1e8221dc2210875 0x8843d347a18442 0x204e11088128f4f) (w 0x2052635c22118d5 0x88440748158442 0x1ece11087b2901f 0xa923ddc2210f75))) (q (q (w 0x8845bd42a58442 0xc7e110831e96f7 0x10921f0c22107c1 0x8846b344258442) (w 0x35b61108e2e9acf 0x29e2530c22114c1 0x8844744a798442 0x35ce1108e3c91d3)) (q (w 0x3b92110c2211d0d 0x1c6c56d4d79882e 0x9d414f4d9d9466 0x1c9c54e4da18106) (w 0x36a6545856f1b4b 0x1c5c5164db5946a 0x164c3054db78e36 0x1b9c2728b7a9b7f)))))) (q (q (q (q (q (w 0x2ae4296823b0c16 0x1b2456286751516 0x19543488d1f0d96 0x212444b8847119e) (w 0x13943054dc5889a 0x2dec24585250c62 0x2ae436686cf0476 0x19e433f8ac51516)) (q (w 0x228444b8dc515b6 0x1a4422688431092 0x78c608448b8caa 0x172c3b086f9188e) (w 0xc042454679882e 0x2ff412d829d052e 0x2ea43b18da9146a 0x1d8439c87010df2))) (q (q (w 0x210457d822f0b96 0x25840f184170896 0x371662a860a9b53 0x22c4918a8b0a5e) (w 0x1b0c7678ada9c13 0x8ec136848b1572 0x1e9c40787fd0572 0x36409582e50f42)) (q (w 0x36a45c78de117fa 0x1a444a68ae11c12 0x1be45d48aef0ec6 0x172c3b087390e02) (w 0x8c117827b01ce 0x212444b884115f6 0x78c20b86790896 0x2e2c4ba448b92c2)))) (q (q (q (w 0x2bbc24580f115c2 0x19e407384170b96 0x6fc023843a8917 0x3d40ca80ed037a) (w 0x6f402381be9b53 0x122c41183569c13 0x172c62387610df2 0x105c0f18ddd082e)) (q (w 0x208e2b78a8a8917 0x378406c812b1601 0x208c54e8727146a 0x25844fd82370462) (w 0x1ce43b18691188e 0x2bec20b85cb0ec2 0x2e341ab80231082 0x78c245844b1086))) (q (q (w 0x172c3b086f9188e 0x2572245c679082e 0x1f945468b8b0e36 0x39c20b80f10aea) (w 0x377638c8a9e8fcb 0x311c38d8a371352 0x204a706c5cb082e 0x1c6c51b4e218f4e)) (q (w 0x383657d8e0c9c5f 0x5f42bb852f1b7d 0x1f7c4328885015a 0x1f7e3d0843b0f86) (w 0x15dc33788571101 0x36fe38d8a26910b 0x21444324e3d8e32 0x392e29685290aee))))) (q (q (q (q (w 0x36da726c3a71269 0x39343974e579caa 0x36743bf86830e36 0x38f42b78e5713da) (w 0x36406d81bc9b3b 0x5f43ee87cc81b7 0x8c46ce417d81ee 0x1d8439c86910f66)) (q (w 0x1d8c0f181c105d6 0x36da3eec5cb082e 0x12ec25a80490c9e 0xbac34885770fbe) (w 0x14ac05640498a0e 0x12c3d087c310ca 0x1f7443d80490ad2 0x141c0be81950c16))) (q (q (w 0x382c0de81c105d6 0x8c380869115e6 0x78c06d8ba510e2 0x1fa457d87e51c1a) (w 0x1d8439c87631752 0x12620b85cb15de 0x8ec118866f1811 0x230c348880f0da2)) (q (w 0x8fc33582868097 0xbae45a87f1015b 0x19ae11b866d0c61 0x1b3c16f82e505d6) (w 0x14ac03e804b0546 0x36e4291886509be 0x213c3de86910a02 0x141c0df404b916a)))) (q (q (q (w 0x164c0ca886505d7 0x10ec3fe804b0c16 0x158409687a10f4e 0x1a4462389a90ade) (w 0x1c0437c8ba90ec6 0x1f3407b87610e72 0x105c2e581e301b6 0xbac261404b8046)) (q (w 0x1a442c981951b52 0x4ac0278db685d7 0x12ec29288650f42 0x15dc175860b0a02) (w 0x1f3443d80f70096 0x1f9401187010d22 0x1d8c5778ba90ec2 0x105c2e581e301b6))) (q (q (w 0xb7c33580ac8097 0x13a056c2a30d9e 0x1b4411d8231110a 0x1fcc42b80ad101e) (w 0x15dc43e888110a2 0x202c26f852509b6 0x65430585011c96 0x10c02381bf02fa)) (q (w 0x206c3cd812d009a 0x1be434880490096 0x36c5d280230e02 0x1fa457d87e503c6) (w 0x1d8439c87631752 0x258420b85cb15de 0x21244508803112e 0x112c4208843108a))))))) (q (q (q (q (q (q (w 0x122c33c841703c6 0x1be462381e3181e 0x10e20b85cb0ec2 0x2532024c49f0c9d) (w 0x8dc4f7404b9aba 0x1b6c378404f9526 0x36e6ed88fc815b 0x10e0f184170086)) (q (w 0x18a436186571a79 0x4b63cd87bc8257 0x5f611f87a70fed 0x8fe40787fb04d5) (w 0x1b92135c5d30ec5 0x17143b142df8a5a 0x1c5438b8ac885d7 0x3400988d08917))) (q (q (w 0x130a25dcaa9002e 0xfd465844db8876 0x1496384864c8a47 0x14ae6138ba506ee) (w 0x1b3c20f8eed17f5 0x8dc1ad459384ce 0x19b610d86268cd7 0x19be40588890b31)) (q (w 0x19e639184ab0ad9 0xd5c1ac802302f9 0x13fe27f86e082fb 0xdd4368cb5f15cd) (w 0x200c47b46db8822 0x197c131875f0506 0xdd23dec7310d86 0x1d423e1c345024a)))) (q (q (q (w 0x1c5c56847dd8d2e 0x115422b8cec8fbf 0x5c406f817288ab 0x1fce41582868fcb) (w 0xa544fb826317f6 0x1fde32a830100d2 0x219c09d8715087d 0xdb43fb81710fca)) (q (w 0x116c20482b3055e 0x115450a87df1582 0x117422b8ad10e5e 0x4dc0a088668ffb) (w 0x206e38d8a309017 0x338a3fecad10ffa 0x115c22d87fd06fe 0x1fde3fb8e3a86ff))) (q (q (w 0x28c43fb872f15a1 0x115c20487fd06fe 0x1f7c560845d08b6 0x2fea1bfc455142a) (w 0x98c622445584c6 0x1fde3988b0288b7 0x37523fec6c3176d 0x2a1c2b9884f8e32)) (q (w 0x366c26a84d10996 0x132c26884d506fe 0x19f4397437f95a2 0x19047118af890af) (w 0xaac3c6867d0c7e 0x2b42433cad10d2e 0xa0c11786410e52 0x27dc566865f0d2e))))) (q (q (q (q (w 0x5cc086880a90e3 0x27dc543807b1292 0x98c518838100d2 0x3752405c25b13ee) (w 0x172c2e28995029e 0x2b6440e86c3110e 0x1e3c3bb8ad50976 0x2744180868b0f06)) (q (w 0x135426884cb0566 0x27dc566865f0c92 0x202c144822f0c82 0x96c1318a310702) (w 0xdfc34b830110e2 0x2ad44338acd0cbe 0x53e236846b13ee 0x2b64361881d0dc9))) (q (q (w 0x2b443c787770976 0xc040a7880911a6 0x134426582b313a2 0x219c566865f09aa) (w 0x2dea0a7c9f7156a 0x32e440d437f8d4a 0x1c6454c8a87093a 0x27dc534868d0602)) (q (w 0x2ad44338acd15a2 0x202e34b8ed888db 0x12ec40ec56f150d 0x219e26a84d10996) (w 0x11b456a884f1016 0x53c26a84d10996 0x1c5456c414f95a2 0x53e568814f08db)))) (q (q (q (w 0x5b2438c71515a1 0x204a43dc0fd0272 0x1e8c17482c30792 0x22845d283570c66) (w 0xa0c40087ff171a 0xd1456a8713046e 0x28c43ee8a1504c6 0x11ac1c6845f0732)) (q (w 0x196c314868d0602 0x214a174c9f7029e 0x11541ab841b0586 0x2e9457d8b8d068a) (w 0x200445086330ffe 0x117e32d8629046e 0x132c26884d5109d 0x2b523d1cad108d7))) (q (q (w 0x1e343c18acd119a 0x123e247872e90fb 0x1c6c518826310fa 0x53c4388ad913ee) (w 0x32b43ee487d8602 0x378a440c2af15aa 0x366c543849d00f6 0x135426884cb10fa)) (q (w 0x27dc38d8a310f46 0x1e8e568814f0602 0x2b4243ec10d17cd 0x117c14148858e36) (w 0x221451882631113 0x1e8c50a8713046e 0x27dc0a7865b0602 0x2b420a7c87115b2)))))) (q (q (q (q (q (w 0x2b420a7c14f05d2 0x2aa2174c14f0746 0x16b443347a38b5a 0x221632e8a8690cf) (w 0x1d3c38c88671531 0x2b5456888678f06 0xec440a48b58d2e 0x26b424d84c3057e)) (q (w 0x2e942be8e270c66 0x2c7417088a115fe 0x1ff434e88cb1192 0x1b94314870f119a) (w 0x1a042988b9f110e 0x132c3978a870caa 0x29a434684d509a2 0xc0456887310d86))) (q (q (w 0x1354268833911b2 0x2b3445a82e90996 0x21c456c814f0676 0x221c2e2884e85d3) (w 0x2b443c784bb0a66 0x134419c88d90602 0x2b6436184cb09aa 0x53c19d8acd10e2)) (q (w 0x2b3444282e9116a 0x2a1a0a7c14f0676 0x87431342e98aea 0xa245ec83568987) (w 0x1c4c11b83450997 0x135603a828689a3 0x213e56a8eb512e1 0x125a442c22f0c81)))) (q (q (q (w 0x2be431f48b58062 0x1a5c15588c38c82 0x191624a864491b3 0x2b024e8c13502d9) (w 0x5ba0a7c14f0fbe 0x333a573c13901fa 0x2d443204af3870e 0x1a5c15982af156a)) (q (w 0x2c4c623837295f3 0xf441e7884e96a3 0xde2427c3bf0d2e 0xb0c3194bb78ace) (w 0x16bc6c542c3857e 0x2d365a684489813 0x2b543fec6570ff9 0x2aa43c58781159a))) (q (q (w 0x1d2c0d78404988b 0x2cbc147817306ca 0xacc155899f021e 0xace1d3872f029e) (w 0x1c4475785d31ae5 0xd14534868d0e62 0x2aa436182ea880b 0x2b543bf8781159a)) (q (w 0x2c4c5c68aff080a 0x210442181290262 0x285442784491872 0x2a6451884130566) (w 0x292c18087190e36 0x1cbc0a787df1582 0x2b444388ad9074e 0x25242b88c448567))))) (q (q (q (q (w 0x1c642098a990566 0x2be4397871b1462 0x53c5258301073a 0x2b044388ad915a2) (w 0x213c61c42eb8fbe 0x53c5258301024a 0xacc4a4881b08d6 0x2854568887115b2)) (q (w 0x207454c42b385d6 0x101638c8aa905d7 0xd0c40ec72f0f16 0x31160a782af0556) (w 0x1bb42b885411551 0x1a6438c872b1532 0x32b61cf89490d2e 0xd0c1a088d9188a))) (q (q (w 0x31160a782af0556 0x98c11b87131111 0x32b41a048898cb6 0x285415782ab0686) (w 0x53c6228ab51112 0xc043ef8ac113ee 0xabc1558343103a 0x2b44159881b029e)) (q (w 0x1f6096807c8567 0x4b6159887115b1 0x203a083c10712e1 0x36c41b942b38fea) (w 0xe4c2b989488feb 0x1ec1cf8948903b 0xc044448de3142a 0x28c2622c7df1582)))) (q (q (q (w 0x21c456c8c45103a 0x127433e8ab513ee 0x53c1558343150e 0x1f7c560812d055e) (w 0x8647098170903b 0x1ec4598949184e 0x104c6f186d300d2 0x207438d8a3104c6)) (q (w 0x21c456c8a4b0602 0x19f455a834113ee 0xaac1a18a87093a 0x2b0409682af029e) (w 0x15bc554414f8fbe 0x53e2358a87029e 0x1a7456a87811015 0x232416f86e31552))) (q (q (w 0x19541808837174a 0x1a0455a8629150e 0x53c3418acd0d86 0x2b044388ad9025a) (w 0x4b6568846b0fbe 0x231a0a7cc27176d 0x1b1c5bd42ab902a 0xd0634b8640855f)) (q (w 0xd0e5ef88a91a41 0x268c3efc7171581 0x8dc1aa881f174a 0x25244b88ab501e2) (w 0xfe450a88d913ee 0x2b3444083a3074a 0x1a5c34c812d0dde 0x1f741df871b1462)))))))))) (w 0x202e56a871515b2 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,128450877253388956818538501),(21,515044718053547161499015979150),(26,66497856797758229383905413),(29,887310291930628229),(33,4685909879624235917343),(34,59488956659663841706005026728650768388),(36,108202698242201285311119367),(37,16644243553),(39,8412679160296561352741),(41,129659876868988179732037639),(45,122060220211335),(48,122060220457095),(50,314470926191642825358326612016),(53,89464348038143194538647559),(62,178283313818643190094904737796),(79,4462669916623847844076646281920645),(80,108313439240333),(86,5152328797761643523430703074508974),(95,549707643026093256057979797638),(101,549708549720457967030062203028),(109,1724914395572043808),(110,129660319644891343849947155),(112,1491011),(131,1058445428503257116),(144,6715326459403781218327),(149,38387564200851427920691238),(150,1925297),(164,1117010915759415428),(167,130869725246509817381969958),(188,389300641935207681905832873525591345864708),(189,2474681780119004701627357191184404),(190,419247151880939454853230208444748456411142),(192,67102393593621030745907350),(195,115457101809195093984813111),(196,13245334237813953413158),(199,544759509646406076895413289100),(206,111225344864159681416273961),(209,837758051981418645),(210,1712333),(212,1139543212782297220),(219,318541185977412686956187226029941211709588),(244,19647332235249081641074710),(246,711654512695975969),(272,28317776298909169624835092882556359134184931999748),(273,77378373754336013704224921),(274,1153045214430617760),(275,7121204408760111628421),(276,633902075796053850299794063534),(278,1035923583082487942),(287,262460819745340580137078677510),(288,10773348927599370608644),(293,828761848849604741),(296,810742502202318980),(297,1026919682631073957),(298,1026915284316102788),(299,1026919682362613892),(300,1026919682631049348),(309,14093884489945752133694),(310,10847144907794660253702),(311,14647174191377277050886),(312,7010591510958125162646),(315,126458200121478),(316,1035927981531652230),(320,10921089541962360733732),(325,1008912431551160473),(338,1806001728584532012),(341,1652879341253935148),(342,9298023808193663434908),(343,18777597050402363529304283675741339692),(344,8412562077158187901096),(345,1319612968828518444),(349,93091568209844249846513669),(353,107598678058756990325727277),(355,126034501461787381667758092),(365,13577312602188096593959),(367,111225344864159682557190192),(369,1396146124410445839),(372,15771377689),(373,15772336225),(374,126941269622481847775969294),(378,633895424932924320242417828000),(383,633896029395834130855070261393),(399,277330607695589446404865884176),(409,8633945523490613641361),(410,8892384591956164354210),(416,129208187396260),(417,272378244514577812723161440294),(426,1387141674136010772),(431,139654687866966),(440,9445818456959444320401),(447,20771479616327491572077834781940203566),(449,633898146528692003997742284960),(474,126035017979635242799349786),(477,981889732597473426),(485,14020088509750529450013),(495,117268165960611931365933084),(496,307041168527758110209454997532),(502,9335106447525364908189),(506,8633945525139679756445),(509,1031425481885720733),(512,5152281742740121736583994464714894),(514,16712032480),(526,14093884496543291498527),(530,311992928795602618697247981598),(532,8633945526239057166495),(533,9408893426020367302818),(537,77380661164109754017374368),(541,1842008532686258180),(542,1144019871287582878),(554,11437445230550093045801),(557,93695551328666361425813529),(559,735374771010397199157640470569),(562,106115020128409),(565,16712032342),(566,16712032382),(573,1135039063399170237),(574,1153058409375342745),(575,1153060607592603709),(576,1396198901773951026),(577,222108194734179),(578,887298196832829572),(579,1080994217999302828),(581,16711139430),(583,9445854463213723517081),(587,125358017388676),(589,13208377720165357969481),(594,12027664488512367419431),(595,999917328669024391),(596,126458200178887),(597,126457663250566),(598,1135039063399170220),(601,257522057164172478927826354196),(605,1008926177124515936),(609,9445746396615688069265),(611,923326993851793540),(613,2353017023687608002572683399430152),(614,932334193106534532),(616,257522055762161382530610438152),(617,986377388634980484),(618,89464347790445215167488017),(619,119860593524899),(621,262470492037476332790507159556),(625,32519705027659348935003224510071125509804759826468),(628,128452353245149422426816524),(639,111225344864161882050388047),(641,1396149423549374502),(644,128452427041132916653998094),(657,5192876282482411811793592221188253),(658,13208364209916566986790),(661,1072180899670766655730818007062),(676,886458763938104537795170590758),(704,3137895),(713,4686022490505305563183),(724,1139531116677685405),(750,2555846082366163931527589801771038),(762,1148538865956675741),(764,1144037465621446814),(766,13208364209366676987945),(767,628941550262556261794629034137),(777,14765236377),(781,9445818463007429746864),(789,138554573168781),(796,77380587629359778128920757),(802,129757741351045),(809,1117020816129425449),(821,93091568209844249846685716),(822,9445746396615688069273),(823,262472305979671133941301526556),(828,999917328601890950),(853,13429734148748914294828),(854,13429788191944442740780),(858,77380587534761645697310888),(861,1135037413527748780),(862,106115020071065),(863,13503584176538181550126),(872,11474167580812160262173),(873,13208332683068834390054),(876,131957436235919),(877,19647258425752038611853334),(902,886458763716739078921877053478),(925,128106796458149),(957,631422266450121243997699850400),(973,1751936540138848260),(974,11437553313091718209561),(975,1769950938648330244),(976,1787965337157812228),(977,139103993307232),(978,126033542186047456325828627),(979,1823994134176776196),(980,3318039),(981,636377351706853699862547210376),(982,3514711),(983,126035128903311657187844116),(984,12655038443398636167190),(985,1751958533056086060),(986,3514653),(987,11843318661460032880688),(988,5192920853161189796119410466226348),(989,1769972931565568044),(990,2576175538829538201555900735758372),(993,11437373172956055117849),(994,3481873),(995,3514641),(996,128452426897000134244352014),(997,124826092160020613624643610),(1001,9445818456959444263057),(1003,10367538570177045381128),(1004,3514649),(1005,3547417),(1006,140754468823228),(1007,16712032358),(1008,1153045213624926303),(1009,3416349),(1010,828750302635253896),(1011,1134991228737126452),(1012,3383583),(1014,3514655),(1015,3547423),(1017,11474343214599618478088),(1018,886458763716739087169086742566),(1019,14093884498193834369086),(1020,13466582570659865747462),(1021,3252519),(1022,38388006967746293205024816),(1025,3449129),(1026,3481897),(1028,3547433),(1029,77380439992358443272315004),(1030,255046176679795867854066466838),(1031,1783483730447679532),(1032,14942340130748496445506),(1033,1819512527466643500),(1034,1842030525603495980),(1035,15385134060406556999730),(1036,15532708012996233412658),(1037,16712032310),(1040,72845455256526777146785932),(1041,16643792983),(1044,115154169283443240294711316),(1045,2548009),(1047,3137847),(1050,2576175538829575279709225532833823),(1051,108202919607636519910301769),(1052,3252551),(1053,15302434957),(1054,1026918033095172228),(1055,8412706192895818072221),(1061,3547457),(1062,6789226065828525580436),(1063,129196978839605),(1064,3252569),(1065,886396201694690895436865437737),(1066,16980385813),(1067,1153058409979617464),(1068,11806353092076257116189),(1069,3449161),(1070,3481929),(1071,3514697),(1072,3318105),(1073,3318109),(1074,14610298737421724516418),(1075,1139547610762010817),(1076,9445602261633180606513),(1077,756685010740740136),(1078,1026900988382969956),(1081,3449175),(1083,846777897163399315),(1085,968375085693083795),(1086,8301904129062719258757),(1087,80273342496840),(1089,864771401797632064),(1090,129757943210021),(1091,314474553079809160784370073648),(1092,38387195256937462955900969),(1094,1134987379439861884),(1095,1396163716931960851),(1096,1143994578694602878),(1098,14056855885013754445856),(1099,3514721),(1100,1080944183911415920),(1102,963850593599782998),(1104,3416421),(1105,3449189),(1106,3481957),(1108,2941225),(1110,3449191),(1111,3481959),(1114,125358017388681),(1115,819735405523927094),(1119,1035908187637710950),(1120,2271904730338006202848682145497134),(1121,8707908163810620702888),(1122,684627416702812184),(1126,38388006967746293204910118),(1127,3481969),(1128,1008886589873487968),(1130,15237560107816880586802),(1131,810728206269186100),(1132,1058473471150293160),(1133,140754468872411),(1134,881506399244266231986032812052),(1135,26296534901074886576562205),(1136,126034354072493372836585513),(1137,1134992872366907445),(1139,125908846542981),(1140,419247152002633912475140212974032112369668),(1144,3137893),(1145,419247152002633912475140212974033521770502),(1154,13245334269153927553118),(1155,8412544059460069523593),(1160,828746454143139973),(1161,136354073264332),(1174,1148550411231920335),(1180,8560320682280120287364),(1181,7268841412844082880644),(1194,15053034108739421585474),(1195,1116993323170717828),(1200,67),(1201,4612194980714644938793),(1213,1031423831812808851),(1214,711649014467035166),(1219,15101173956),(1220,689133764974657566),(1231,136901345706137),(1233,108203546837467422882455593),(1235,13208440776058035019846),(1236,11437373174605322534943),(1237,111225787599526599590420497),(1238,14020088513050473963580),(1239,10957861432924002074662),(1240,140204713017569),(1242,4686035992508094652447),(1243,14020088513049668231213),(1245,1031430430090764457),(1247,1139547607875887252),(1249,14020097521897922011165),(1251,1148557009308385505),(1253,108202698242201286250930214),(1254,77379554359468630516039833),(1256,6789122482486937550995),(1257,307042076661112988414421516332),(1259,37783433390982034291671069),(1261,37783433336941040001228877),(1263,4685968444011913281567),(1269,1031425481885687956),(1283,9408893443614701092999),(1296,9371954918370355814558),(1297,1153060608734363821),(1309,940942028867007175288410374204),(1310,9445872508401713119436),(1323,2576175538829464527169595507990557),(1325,1026919682966593668),(1327,11437553330685045284895),(1328,3456759802610970310560007358970267057571020804),(1329,37783212016539602115731488),(1330,38388006895683748747452445),(1331,1035926876180766772),(1333,8855473082259450224692),(1334,8633945523490613698722),(1335,1144014365272825887),(1337,136349240836228),(1338,107598235332395619655786537),(1339,828761848581095557),(1340,2576128490155799620174094440783916),(1341,810733703222796349),(1385,1711506404651393084),(1395,968375085223272584),(1396,139104865722396),(1397,9335169523751355654197),(1398,83572547723273),(1399,1720444885033271358),(1400,14093884498192558907423),(1401,100617461989529),(1402,9408852908468268966048),(1403,2353039321721917269672125079879748),(1404,1058473467928977508),(1405,3383607),(1406,14093884498192760234015),(1407,3416445),(1408,28318010464902690997973752619012672195767316824068),(1409,14093884496544566927422),(1410,9445818456959444811983),(1411,1396183508611162134),(1412,13023973324872827199510),(1413,9150274186628532019249),(1414,8302039248048467902494),(1415,1396149973036736534),(1416,11437373172956055117855),(1417,3383679),(1418,3137917),(1419,314474553190408551085338230815),(1420,77380587377133459179020441),(1421,3121521),(1422,2576175539736601708340871393149008),(1423,93091568025196665124397081),(1424,101715093749800),(1425,1157564209166024768),(1426,1157562001754161216),(1427,8301863582922177691784),(1428,7121271962204766388360),(1429,13208364209916567396422),(1430,7121204408210355830920),(1431,14765432985),(1432,1116981224716894238),(1433,9445877009799632109692),(1434,3121473),(1435,869283249036984350),(1436,16711139400),(1437,9445854489600122683432),(1438,1153060609002873052),(1439,12950091770787864870978),(1440,455608181404255965171851526174),(1441,2576175533993503016825790451154975),(1442,9408852909568585900192),(1443,1148541614803132575),(1444,101715093651496),(1445,2548021),(1446,1391648023146627120),(1447,101709120864280),(1448,124833028428544996094173222),(1449,14093884496543291547703),(1450,111225344864159680946511889),(1451,3137857),(1452,1148557008301686972),(1453,7121168378863580069916),(1454,309521886228302928163606331430),(1455,2629943),(1456,833251703238492188),(1457,84122639171612),(1458,8707908163811224748200),(1459,77380144655277889508679840),(1460,6288235297788053268561628361850898),(1461,114852565098911131373248581),(1462,11363464595622852853780),(1463,16711139414),(1464,756688860037414952),(1465,14130714927699797540944),(1466,3023207),(1467,136349710721076),(1468,1143998427991883828),(1469,262470492037476332793191841836),(1470,16710811720),(1471,704584),(1472,896315842521899142),(1473,1153060607593291957),(1474,140754468700221),(1475,7010591510957722353799),(1476,108202919607636520111628361),(1477,16979828884),(1478,3416373),(1479,101716168220726),(1480,38388006850631808615448607),(1481,279804976653788186213557207060),(1482,6641553030194527731764),(1483,7895931627206777421888),(1484,725165861937872960),(1485,725165861937872926),(1486,1044936279962443912),(1487,1026940575633997924),(1488,8301741982433502462088),(1489,1013428126947205270),(1490,3383655),(1491,2941285),(1492,1720444883154198590),(1493,13171443699621292458022),(1494,9445872500154973159629),(1495,140204712927420),(1496,9445881507353287975065),(1497,1008908031625003048),(1498,1153045214363123867),(1500,314474553079777614144353992736),(1501,1400655222401368096),(1502,3121461),(1503,37783433305389451108917273),(1504,70124486763719268796407943),(1505,11400650854583918886972),(1506,10773348927599706152964),(1507,106389051217826614903808017),(1508,14020520895449146540148),(1509,2576175539735826751410799137669158),(1510,38388006895667805359087654),(1511,1121498015665127448),(1512,11437553318590417354790),(1513,9445602261634255159359),(1514,38385793119740276106379296),(1515,314474553190408538990710325280),(1516,2531625),(1517,6789163015433608175749),(1518,10957658747848140128288),(1519,89464348029142593159110694),(1520,1139547611097506012),(1521,6789217058628868120709),(1522,38387896201690914952200230),(1523,8301904129062719357064),(1524,131947905556497),(1525,76171182126846890114384068),(1526,9335106447525834768546),(1527,10957874947021486030896),(1528,14130777986341454708796),(1529,11363716799950899028004),(1530,15385147574505182167100),(1531,107598936367221066481573924),(1532,11806488200064608370720),(1533,1396149973036736550),(1534,11437553318590417379366),(1535,881451091183207301929778298916),(1536,14020097521899197399100),(1537,38388006895662307465281567),(1538,11437373174605322436639),(1539,5192893616363044901254203937390749),(1540,15100977309),(1541,8855464076159572877366),(1542,19647332235249081641205782),(1543,287221736446443471758726299680),(1544,287221736446443471758726266900),(1545,9445818464106941382829),(1546,5192920853161189796119410466488524),(1547,309521886338974364513270726688),(1548,37783433354935644281241632),(1549,114852565098911132782436397),(1550,38388006967726499579748405),(1551,38385793119740276307705888),(1552,633896029395834128106291191965),(1553,77378373754336014710857885),(1554,15975348768584749072392),(1555,3547447),(1556,1950092727203282982),(1557,3547445),(1558,1144031963700273247),(1559,108203546837467972772839462),(1560,63145550647122476797166260155119534116),(1561,106115490029721),(1562,8633945525140149616802),(1563,8633927506343123763357),(1564,38385793119740276307787798),(1565,999920078253449373),(1566,101167217844357),(1567,127558718234757),(1568,79172421296209),(1569,101167217844371),(1571,1720444882952634419),(1572,19275712700806748665472476677243322387),(1573,7895855029175781105673),(1574,11806479192865823260701),(1575,11437274089914821238809),(1576,9187442420738211446838),(1577,1396146124611698710),(1578,1212509),(1579,761877),(1580,11437553313092724842521),(1581,314474553190408551085203972127),(1582,314474552304843223513463832608),(1583,89464237222577360865640456),(1584,19647332235249081842450464),(1585,62870636653085369849487502),(1586,14020088509750529458227),(1587,89464237222577360865640473),(1588,716158662482231443),(1589,3189150858733424164177580376726053472253952017),(1590,1153058409375146137),(1591,828750302635278357),(1592,828746454143238177),(1593,114852565098911132782731356),(1594,38388006895662307666608159),(1595,114852565098911132782338093),(1596,96718234826099057001496593),(1597,314474553079800153585719427120),(1598,287228385538451353318900097044),(1599,1445689568937689110),(1600,19647332212727234408218646),(1601,8302025743298779676831),(1602,1144031961552592921),(1603,14765162565),(1604,3002106140506260349597222644973585),(1605,8302025743298712887456),(1606,123151745474585),(1607,11437553330685045162015),(1608,11806208975238779363357),(1609,1153060608935755996),(1610,1720444884026613847),(1611,89464679944432381115809817),(1612,5192876272810894574414864539975825),(1613,16980385988),(1614,1153060604975915181),(1615,14093884496544566927454),(1616,2150128559605231334346751075393563),(1617,5192893616363044919269152202686623),(1618,9445818456959444705440),(1619,13171538285660035973180),(1620,139654620749947),(1621,68010268423848631332905102),(1623,633896029395852146902847185041),(1625,2576128491667288936085707345477676),(1626,314470321470415540720478142508),(1627,13208337187767704928294),(1628,172884213875445638383925584918761343156265),(1629,12618018854463328534550),(1630,828754151395762311),(1631,38388006967746293205008422),(1632,828761847977156741),(1633,14093884498192089145375),(1634,128150822743997068924469279),(1635,21103725755664602793293956060455157782),(1636,13171484235866900856880),(1637,14764515349),(1638,13208422760010325221446),(1639,101167217803417),(1640,1153060607928959136),(1641,140754467790909),(1642,9445746393866908729503),(1643,9445818456958974943392),(1644,9445746397715937624221),(1645,9445746396066401747101),(1646,287228385649131817761157406740),(1647,1153045214430232657),(1648,9372081014208897974367),(1649,828750302635278469),(1650,9933234309),(1651,101165808427141),(1652,120956212289669),(1653,1153058409979633848),(1654,103366442524825),(1655,1715907196317302832),(1656,314470925933343368481358725158),(1657,140754468741308),(1658,139103321989308),(1659,5192876272810820787439669213397137),(1660,1153060608667295932),(1661,9187491964736656031892),(1662,1153060609002873020),(1663,1080981565830127687),(1664,13154820249),(1665,2576175539736601708340870654853168),(1666,9445800442560800989344),(1667,1067447680156934276),(1668,3166850113202627131669033295454382120826470417),(1669,9445602261633180622909),(1670,77380144655275690485457056),(1671,8634089656273022886021),(1672,9372026932528314458153),(1673,8855256897381701705751),(1674,67102393539577835217404049),(1675,314474553190408551085539557407),(1676,1031425481885515909),(1677,1153045214564450385),(1678,38387453479834795660148768),(1679,2576145825245948775514051426254880),(1680,13208364209916567396390),(1681,963870386419851397),(1682,711647912471830561),(1683,2576145825245690521095919175467039),(1684,1080943079768596521),(1685,14130498728526183006240),(1686,96718751334932020552007711),(1687,11843278096073809510436),(1688,1153060608666992797),(1689,8855121781692070961176),(1690,9298239956233342033961),(1691,16643711001),(1692,1080943080238358569),(1693,5192876282482411811793592086970527),(1694,314470019275912684102266372134),(1695,12987503176741796053024),(1696,101167217795225),(1697,16980385940),(1698,1153045214430232671),(1699,9335106449725394895010),(1700,8855301925678172479529),(1701,314474552120375782775898505247),(1702,9445872504553489531077),(1703,1720444885033402430),(1704,14093884498192089227295),(1705,9297978754048064987190),(1706,9298194926832661831741),(1707,1134992872836702269),(1708,139103321890969),(1709,14093884498192089202719),(1710,16643792921),(1711,103366442524805),(1712,72846082459332233862955144),(1713,77380587588826831726772405),(1714,2150190453584585897409895756611588),(1715,14647012062339038109700),(1716,9445872508401176117421),(1717,111225344864159682825683021),(1718,3456759802610970293228846808983953707041439748),(1719,11806425149670160670752),(1720,1657386792460812336),(1722,968361341395042451),(1723,968373436358566035),(1724,11806488200064943775769),(1725,1396149973036482579),(1726,1396149973036507155),(1727,1117018059497611305),(1728,1396161518378606614),(1729,887303695062114436),(1730,108202698242201285109932073),(1731,14093884489946423025695),(1732,1396180210076278806),(1734,16980025501),(1735,14765432965),(1736,1117015317564457119),(1737,1396183508611162150),(1738,11437229051169969717255),(1739,1144034165945630846),(1740,13577871053491706593360),(1741,981897982155882520),(1743,435807185773826451725500874887),(1744,70124486763723117422649479),(1745,15348159470078624301064),(1746,16644497494),(1747,107599010140684363347304516),(1749,14020097521898996146236),(1750,968387732626989206),(1751,13134604256868827963428),(1753,11437229051170506792998),(1754,16643792950),(1755,16710942774),(1757,107598678076773038438522948),(1758,11474370266987869519910),(1759,136903559659574),(1760,108312969494662),(1761,89464347758918367367462917),(1762,12987174413968998006816),(1763,89464348029139843910148101),(1764,118207567093831),(1765,1720444884026376251),(1766,11437229051169768464409),(1767,11806208975237504303121),(1768,72845418376549429549342860),(1769,2271899778577775274351287710793772),(1770,981902380337037398),(1771,11843278096073809510408),(1772,257511175503540295367743766536),(1774,138555176222806),(1775,9150553446643297149060),(1776,15237582613718174720022),(1777,31133566412661804285370376),(1778,1139547059999424718),(1779,1860056473280430142),(1780,89464348038150891455676424),(1781,38388006895662306659917849),(1782,15302033540),(1783,15302303891),(1784,314474553190408538990576066592),(1785,8634103167071704154309),(1786,1053967671761682580),(1787,2941239),(1788,1616826354777866278),(1789,122408425186410819356295234),(1790,15827450544176243048456),(1791,11474018942780788867080),(1792,6510264345),(1793,103366442524835),(1794,77378373727310561138688016),(1795,72845455265533976401526924),(1796,86441664369572614550798343),(1799,255035295425001063863829135382),(1800,2109625634075198725154377962881032),(1802,4739395698190187053206497946864706519367958569),(1803,1720444885033402462),(1804,140754468872397),(1805,72845455265533977341075596),(1806,8633904988344986910877),(1807,117654254436377),(1808,262463237744553761983627837444),(1810,7895918079571503816727),(1811,107599010100150317097787465),(1812,130307430326404),(1813,11437445232199360462895),(1814,11437445226701466550279),(1815,138555176222774),(1816,7674638256168252850309),(1817,1117012568382750917),(1818,114852565098911132446892085),(1819,1121528813937238200),(1820,106389051217826614702506001),(1821,828750302635163781),(1823,14130768977492731273276),(1824,828750302635278483),(1825,6198822165229935296552),(1826,1139543212715417820),(1827,139103322013844),(1828,126457663250569),(1831,6789122481387425898629),(1832,828749752879423623),(1833,14093884491596093440062),(1834,115457101755155197662339103),(1836,1049447026616762533),(1837,828750302635262087),(1838,8412544059460069523588),(1839,824251101993885830),(1840,1085495068914524333),(1841,1121526065091354820),(1842,136900472651816),(1843,633896029395834120409508454545),(1844,13577600837514064396392),(1845,9187235223271327522856),(1846,314473646385435442613838397520),(1848,1035925232349929606),(1849,1616862093402554430),(1850,107598678099293235598630948),(1852,4503234731599910820776388678795406),(1853,4612194980714980483113),(1854,9187491980684071280800),(1855,1802373),(1856,9187491980684071280793),(1857,314474552489265612859512143894),(1858,13154590867),(1860,123708817047700),(1861,15100780692),(1862,77379554490089512451121301),(1863,11363757332347545362452),(1866,70124818773587398310961287),(1869,999917328669073543),(1870,114852638899398225093468189),(1871,15369142405),(1872,633893310382754741953678794902),(1873,7121271962204766388372),(1874,1153045214564450461),(1875,1679508),(1877,9445872506202152771741),(1878,7121204408210355830932),(1879,14093884498192558989367),(1880,11806353092075787255839),(1881,9445881514501254660255),(1883,633901773527669425849167741100),(1884,232751467765222564116929134614),(1885,16980385925),(1886,1855518784765788208),(1887,1121523865665151129),(1888,16979828889),(1890,129660762420795607546544150),(1891,139104932602013),(1892,1121499673456222356),(1893,9445746397715132317841),(1895,1139543212447015076),(1898,9445746397716004724893),(1901,93091900318791571029073940),(1902,14093884498193632993367),(1903,14698111124),(1904,11806208975238779346969),(1905,15100780697),(1907,968373436022988947),(1911,1148541614803345562),(1912,1153061706366836926),(1913,139104060407869),(1914,14765662413),(1915,127558718095469),(1916,9445746397715199697049),(1917,11437553318590417354774),(1918,11437553318590417379350),(1919,93696436884977388666396697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27dc50a84550fbd 0x11aa3efc3a7073e 0x2b0436187630b8a 0x4b43778acd0e2e) (w 0x2c4c3d186970d32 0x1f741df844b1082 0x292c20986970e9e 0x2b6438d8a311016)) (q (w 0x3af240ecad50e2a 0x1f7c4fb8afb0632 0x1f7e52583bf074e 0x79c55485b512e1) (w 0x20743ef894903e6 0x2b644058a4b0826 0x2b543ee874f0e2a 0x1a6409686ef159a))) (q (q (w 0x1f7e38d8a310d2e 0x8dc73a8ba710a5 0x1a744b183db0792 0x2b0446c8ab50e22) (w 0xe8c50a89f70e2e 0x1f0a405ca310732 0x104c236481d9776 0x21c640e846a88db)) (q (w 0x2524518846d03e6 0xe7450a83d1074e 0x1c6c3ef880b1496 0x1a6409686ef159a) (w 0x11b443848818d2e 0xf4451883a71292 0x202c525839d142a 0x1bbc566871b0fbe)))) (q (q (q (w 0x21c634b8699025a 0xd141ac80e71d15 0x28541e887111462 0x25c44408aa9073a) (w 0x202c525887103ce 0x1bbc566871b0fbe 0x252434b8699025a 0x1f0c2354871874e)) (q (w 0x2854438881f15f6 0x11b41d3839d1292 0x2b343ef880b1496 0x1a5c34c812d0dde) (w 0xd023e1c71b1462 0x23343de8ab5045e 0x2b04131871515b2 0x1f0c4fb87170632))) (q (q (w 0x1f7c4058a4b08da 0x1a6409686ef159a 0x1cbc38d8a310d2e 0x1ef638c82ea88db) (w 0x1016236878f0809 0xefc4278ced1429 0x23f40f7884b0896 0x104c760876312e2)) (q (w 0x1014525871b1462 0x2b3438b8ac10d86 0x1c6454c85c50efe 0x1e04554876d15b2) (w 0x222455a47c388da 0x27dc46c8a150632 0xe4c1d3839f1462 0x2b642028a4b0f86))))) (q (q (q (q (w 0x2b043bf8acd0eda 0x27da3e1c46d0e2e 0xba455447df8632 0x1f0c4a4846d0f02) (w 0x1f0e117829885d3 0xdd406cc0d902f9 0x9a41a2845506b2 0xf445fe8c1b135a)) (q (w 0x30ac61387310e22 0x1fdc47a8aff11fa 0x2be43ef480b8826 0x3b223efc9ad0892) (w 0x28541df83d7020e 0x2b0438d8a311016 0x2b343ba8ad90e2e 0x2b543de8aa90f16))) (q (q (w 0x11b42028a4b05d2 0x202c50a87df14d2 0x23f447a884b15fe 0x2b0451884130fee) (w 0x292c53487170e36 0x1cc43c58acd080a 0x1ef4554877515b2 0x41e1748ad508da)) (q (w 0xc644fb87c30c65 0x18a434e86570ffa 0x23d4450812d0e1e 0xd023e1c7311606) (w 0x2ad450a89f70492 0x96c3e1880b04c6 0x2c0c47e8c2706f2 0x15c4554878b159a)))) (q (q (q (w 0x28c454c8413024a 0x1c5c38d87191582 0x29a438a8ad90e62 0x2b542028a4b08da) (w 0x1cac083894905d2 0x1a5c433410788da 0x2e944518e1485d3 0x18a447288eb11da)) (q (w 0x122468089488683 0x317c25f8a150ae6 0x22cc458880910be 0x98c48f864f00f2) (w 0x12744fb851f0a82 0x2b3454386830de6 0x195409686970d32 0x29e2202c629020e))) (q (q (w 0x1fdc64a82b90a42 0x389c73a86e10dc6 0x22bc45088c911f2 0x2a1c5c488ab174a) (w 0x2aa4202869d0d86 0x28c454c86290f7a 0x1c6c38c8ad91582 0x1c3c38a87170e52)) (q (w 0x41c32a8a690d1a 0x2f4a202c2e915aa 0x23e448f87f7040a 0x32e44ca88af0636) (w 0x98c24e88350ca2 0x2b645188a990d86 0x1a3438a871b0e32 0x2b5432a812d14d2)))))) (q (q (q (q (q (w 0x2b3434089f705d2 0x2a1c3398ac10cfa 0x1ca40838405156a 0xc6c4434205820e) (w 0x10246fd8be485d3 0xefc1e4846f1026 0x11ac2b787a2880b 0x11b654386970e9e)) (q (w 0x26b437184431605 0x22bc57f88c911f2 0x1b0c34e88ab174a 0x2e2423544438e62) (w 0x1c5456c86c30886 0x292c32a846d15aa 0x1a0c5668a87040a 0x19ec5608681156a))) (q (q (w 0x2dd441b446b820e 0x154408485be88db 0x1ca423547a38a9a 0x206a235c10713ee) (w 0x247c03c83171bc6 0x12741758aa90a82 0x11ac1028a4b1532 0x2ad433b8ac1150e)) (q (w 0x1a6437981070cfa 0x1c640968697159a 0xbae084816c825b 0x4b608387290259) (w 0x1a5e350869f16f5 0x212c34cc3bf0891 0x28544598ad51ac6 0x104c44489a30ffa)))) (q (q (q (w 0x1ca438d8ac11462 0xc6436e81070e2e 0x11ac1028a4b025a 0x1ef655a871515b2) (w 0x1f723e1c07f02e1 0x22cc56a884b0d32 0x98c24e86511972 0x1c645188a990826)) (q (w 0x2a1c36187290e36 0x2b643de86731582 0x1954534868d0e2a 0x292c0968319020e) (w 0xd5a096c46b040a 0x4b2102c2370e26 0x3842083c1070e5a 0x20bc3fb412d8826))) (q (q (w 0x1a3667789ac88d7 0x1a663fb8b570891 0x2ffa02fc05f0955 0x1ef63888629046e) (w 0x6e23eecd67101d 0xd1c1ab446388c6 0x1724366875c8fbf 0x206e2d78c828b93)) (q (w 0xa22427c7b31171 0x372a42fc233061a 0x9843d04867881a 0xc642244261901e) (w 0x1ccc2be873e90e3 0x1cd41e487409103 0x231e3988c9e9173 0x204a1dac3470769))))) (q (q (q (q (w 0x137437048d98612 0x103440944dd8e7e 0x3334581491f882a 0x5ca4b8c6c31293) (w 0x44c47349958062 0x28562a086f293ef 0x327c518c7010c99 0x16345bd4a4b8d86)) (q (w 0x29a609887a08b1b 0x3de3cd87cd01ed 0xd5a083c10715a1 0x30ac2248bfb04fa) (w 0x1f423e6c84b184e 0xbaa002cb69000a 0x7d46e747d1841a 0x20441198812950f))) (q (q (w 0x1cd639a87409533 0xa1a554c6e11595 0x2f141434ab58632 0x8ec1aa4ac1850a) (w 0x9f46904acd879a 0x2b461a5881284fb 0x11e239ac3c50e69 0x203a56ac3f30f12)) (q (w 0x746e1426f84de 0xe5c10d8ad495b3 0x8c41e6835495f3 0x107639c841c96d3) (w 0x1d8a5bac2bd0511 0x8c45804bb78d96 0x19a580c237068a 0x120c46a4bc58162)))) (q (q (q (w 0x25741fc8a1e8907 0x2ffe1c5816c97a7 0x31161888305101d 0x2ba3efc3c90fbd) (w 0x1c1439f42e785ce 0x32c61018952995b 0x33be11883d906a9 0x372165c2cb08dd)) (q (w 0x98c3284d638252 0x5dc09380dc9ae7 0x1d6c361848281bb 0x17602e8e5e824f) (w 0x10aa0bbc1291af5 0x41c15a442b820e 0x10a60838428856b 0x1eaa241c1071841))) (q (q (w 0x41c3dc475b820e 0xfb608383ec8f57 0x2faa3dcc107186d 0x41c61a4beb820e) (w 0xfd608383f49843 0x328a60ac1071829 0x41c1c14c35820e 0x30de0838cae8707)) (q (w 0x351a651c1071a75 0x41c5f64caf820e 0x32660838c9897db 0x33da006c1070019) (w 0x41c1994cf7820e 0x4e08380128667 0x281a00bc107002d 0x41c6fa4a07820e))))))) (q (q (q (q (q (q (w 0x351e0838df29a77 0xbfa6bdc1071c39 0x41c19a42ff820e 0x1dee083877a866b) (w 0x399a603c107180d 0x41c5364d8b820e 0x343e0838d0e94db 0x148a0dbc107036d)) (q (w 0xc041414107820e 0x8244954523845e 0x25a26cecb371282 0xe0a6d4c20d0436) (w 0x3446b43838f22 0xe0402e81ce9b63 0xe0202ec13d085e 0xc643734db98296))) (q (q (w 0x376e20788129b87 0x17721efc7b307bd 0x177653c8b7b0832 0x22fa6f9c0171119) (w 0x37d600680170026 0x36c21b8c21d06e1 0x382e00b8db18026 0x3082706c08304f1)) (q (w 0x13a2709c24905ea 0x5c43544e98126 0x29b423b4e15801a 0x2d6e1008b5a9c3b) (w 0x29b43a989bb1d6d 0xfcc56a8b67193a 0x2b5631486329377 0x4ec05e8e79039d)))) (q (q (q (w 0x32761e88748817b 0x37ca711c70506ad 0x11226f9c00d0026 0x5f61ab817d0572) (w 0xf061e083cd1025 0x18d271ec3d712b1 0x32c44b44e4b8c52 0x7fc4804b9b9736)) (q (w 0x82c4814cb183ee 0x5ca658ccb112a6 0x5045c34e4d8116 0x395e1048982970f) (w 0x10de21c84370569 0x3400b80130031 0x6de0bf81b69cbf 0xad270ac0131c29))) (q (q (w 0xb841364427884e 0xb8672b8a2884db 0x36e24ddc7891375 0x4d40db4db984ea) (w 0x395e1968428836f 0x109a111c22308f2 0x380c4dd4427885a 0x9cc0418296885b)) (q (w 0x1d7a701ca6d1377 0x540db4e678d96 0x39be3808b02836f 0x382a138c43904e1) (w 0xad273bc5e30bda 0x1b8a0c0c4370302 0xc841fa4e798d96 0x4f4101816c9d0f))))) (q (q (q (q (w 0x52c0a38a729d23 0x52e107816c828f 0x18ae323862b007d 0x732749c5810ca1) (w 0x2c6c4d641cd8db2 0x26b61a58cb28db3 0x3a5e09a813b14e5 0x3a6629c853f1225)) (q (w 0x244a754c5410c4d 0x13bc3114eb58bda 0x1dc42f78a3d0e9e 0x3af60418a729d6f) (w 0x2cf26cfc0811b3d 0x1b0c6664ec38f0a 0xbc617881ce999b 0x2c9a766c135116d))) (q (q (w 0x1cba768c0830276 0x3b5e3418ed38f16 0x223276cc0831121 0x1872772c0890106) (w 0x132427786270bfe 0x17fe51e874f098a 0x2d52774c84b11a5 0x20b41ba4eeb9192)) (q (w 0x3c063bf872e9ddb 0xae43714f038d06 0x367e1978d9e8573 0x3c1636382670c99) (w 0x11e21bfc6a306fd 0x16cc00b4f07859a 0x3ba42274f098b46 0x3c36172875e9e17)))) (q (q (q (w 0x140637385010dc5 0x244a787cd230075 0x2b7a788c5e10bd6 0x3c246d84f138e2a) (w 0x16c47054db18b46 0x4d444c4f158b42 0x39e61848e789e2f 0x5f278cc49d134d)) (q (w 0x5c278dc84b1856 0x83c08280f91db2 0x3b320a5c3a70296 0x4d44484ecd8276) (w 0x39cc6904f1d8276 0xa7417782789e3f 0x213c3554f218542 0x3c8e29b8912909f))) (q (q (w 0x3c966008b15030d 0x189a0e6c71d0399 0x2ed40e64f278a7a 0x18942768ef11226) (w 0x17bc3b582090c42 0xe9c76b41cd886a 0x3cae45586d29e53 0x6d276ac5ef1da9)) (q (w 0x19ec5614f2d8306 0xfd423c467b8d06 0x1a043974f2f841a 0x3cce29986e49e63) (w 0x112279ac6b71225 0xc8c15a4f378f6e 0x16c44894f39865e 0x103c7104f3b8b42)))))) (q (q (q (q (q (w 0x102c6ed4e218816 0xf9c2148e1c9bb7 0x88e100822307ee 0x347a70ec4171ca5) (w 0x4ec4414d1f863a 0x23243704f3d826a 0x105418a823e9e7f 0x395c2394f41881a)) (q (w 0x11272bc1fb0906 0x8d45804f43974a 0x3d1618082831603 0x3d1e33b867d1565) (w 0x3d26515867d1465 0x229c44f88091e85 0xd1431482370c66 0xe641f986b49e87))) (q (q (w 0x33bc47946b58f06 0x23727a5cc2b11e7 0x25fa46ec35508fe 0x198c56d4f4d8412) (w 0x29b414f4f4f9572 0x2c4c5254b9d973a 0x36f41bb4f51974a 0x21fa6dec6ff0df6)) (q (w 0x3d4e00b800d0026 0x2b52750c5ed1d41 0x1b5c3764ad58cb6 0x311e5ab8c469eab) (w 0x3d5e2098bd50896 0x1dfc3578b6519f9 0x103465a4b658cfa 0x2d4a3aec7610eba)))) (q (q (q (w 0x19c43204f599626 0x1d3c6828a3c9eb7 0x33266648e749a0b 0x5c27aec5ed0c39) (w 0x21327afc393027a 0x16f43a7484d8726 0x20bc72945bd8d6e 0x13bc51e4f6188aa)) (q (w 0x3d8e1078626947b 0x100a1f6c3ed0ea5 0x28f43a74f65876e 0x35c42368abe947b) (w 0xf02236c6910d26 0x16d41f643c18612 0x18942d88e768d27 0x16c610187810c4e))) (q (q (w 0xd5a157c6c5055d 0x311c6084d718462 0x3d9e0368286988f 0xd142098b4d06b1) (w 0x3dae03f8a729ed3 0x2e1a6c1c0371b05 0x4f47664b87871e 0x2f061c78bc09d9b)) (q (w 0x368253ac65b14e9 0x7f440d4da1871e 0xaee38982ba9037 0x1f2221c6570885) (w 0x1c4463b407d92c2 0x358e1a68d6298ef 0x3723dec6570f79 0xe5421640dd8a8e))))) (q (q (q (q (w 0x38d63888e34885b 0x31ca64ec7111939 0xe841114c738e1e 0x27ae1ce89ea8447) (w 0x17205ec00f0179 0x1a3c1bf405d8716 0x1a5e347869686ff 0xaba0e6c77d0399)) (q (w 0x99c38642af8d22 0xd0e32d83428e1b 0x3d0a709c3951c25 0x195c6644f438cb6) (w 0x11611b80449993 0x31aa1a0c65f0681 0x36bc2714c6b83aa 0xffc08a836489c7))) (q (q (w 0x18dc73f84969edb 0x1d3c2a684f30e5e 0x2e227b7c7810b5a 0x151c6b14b898cb2) (w 0x10b61f9842c8a8f 0x117a6b1c1f91b3d 0x133c05e445f8e26 0x176100805c817b)) (q (w 0x3d0a0dbc0f9036d 0x75c6934d9f8e26 0x35160e88d449a4f 0x34f447e87091851) (w 0x2b0a614c6c31ca6 0x385269ec6690cc2 0x102422a4f438a72 0x3dce2eb8e1c9ee3)))) (q (q (q (w 0x11527bacb11105e 0x20140224b4b9696 0x3afc5294f77974a 0x15843274f798e2a) (w 0x3dee41688ab06f2 0x3ad27bac4131ee9 0x34540c04eb58bc6 0x197c1414181886e)) (q (w 0xaae15586be9a2b 0x112a35fc23506b5 0x15844d34c47988e 0x23dc61388ad1dfa) (w 0x37dc77e4f7d91fa 0x394c2ae855f0c96 0x18a436186571efa 0x2bec5a84f7d8826))) (q (q (w 0x3dfe042816a96a3 0x3e0624e86c31ae5 0x1fd2178c2f10801 0x21e443a8c27115e) (w 0x21d65188b028feb 0x18827c1cbed06c9 0x3bf27c2c5a10bc6 0x228446e4f878236)) (q (w 0x23a246ec237171a 0x1c4c5668355047a 0x3e262b7893c959b 0x38527c5c5390c3d) (w 0x28327c6c5a50b6e 0x3e465048f8f8ade 0x2e2a7c9c56f1281 0x15cc51f4b8b8202)))))))) (q (q (q (q (q (q (q (w 0x3e5e2b98a249f2b 0x1552755c5bb1d55 0x34dc4a64f998072 0x1d3a7cec7171f37) (w 0xf042274a239446 0x44c0dc43c18896 0x2e40e74f9f812e 0x37927d1c5ed1f43)) (q (w 0x1c6c5564de58b4a 0x3e9e29386e09f4b 0x397a063c2e7018d 0xb9e2dd85a50b6e) (w 0x397e1e183d31025 0xf661e383d91025 0x311a7d4c4eb092d 0x1c6c4a64fab882e))) (q (q (w 0x10440ee881c9f5b 0x19ae389866a903b 0x382a7d7c5711919 0x12127d8c225034a) (w 0x124426b8013002e 0x351c2a94fb3892a 0xfe42dd87528aa7 0x8dc11882209a8f)) (q (w 0x115c63184288443 0xd141104fb58422 0x482110c36d01c2 0xee42014121824a) (w 0x3de4b080f68807 0x3ede20f825d17f5 0x3ee618c831d1211 0x3eee07e810d11a1)))) (q (q (q (w 0x3af27dec0b1019d 0x2cc0664ebd8112 0x4c60988d948167 0xdd43b08565024d) (w 0x1e9c20d87391b96 0xd140988b131602 0x135c2428c9a824f 0x4c00684d7802e)) (q (w 0x189c11288db0a7a 0x23822b2c7850b5a 0xd5246ec8dd1996 0x1e9a470c8e11996) (w 0x326a665c0ed01ea 0x2f641aa4d95892e 0x5b403480e70512 0x332c1ec4bd982e2))) (q (q (w 0x2d365a6820487b3 0x1d4a665c3450409 0x2ba61df83cf15d2 0x214a7dfc3d90cd5) (w 0xe7c5014fc1974a 0x16942a64fc3874a 0x3f1e07e88989f8b 0x22bc33580f50089)) (q (w 0x20b44188b8d100a 0x1dc5454fc9868a 0xaa421f40779246 0x38a42a642a9854e) (w 0x19aa7e5c74f1cfe 0x229c4048c2b15b2 0x196c11b8d9f15aa 0x229e13183450e26))))) (q (q (q (q (w 0x203c18f806f0f41 0x4c47db82bd0836 0x229c5fd8285111e 0x117c444865b1f92) (w 0xdb4070834504c6 0x334c102406f846e 0x317a669c345114e 0x3c0a6cfc6d31152)) (q (w 0xe7c2474f03874e 0x3f362798554891f 0xfcc1cc86390d69 0x1ad600b81188c73) (w 0x23727e7c21b0ac9 0x23762d68b850b5a 0x14f42a9800d0d69 0x1184313822511b6))) (q (q (w 0x154e7e785ad07f2 0x18d235ac2630da5 0x18d63338239091a 0x2e162d285b70975) (w 0x36527e8cc3d092d 0x2bd26cac5ad1cfe 0x3ecc64d4fd38436 0x2cbc76084029fab)) (q (w 0x100e2d68b591dde 0x2ca2ffc5ad0bfd 0x3bbe26980b380fe 0x3d927ebc21b0449) (w 0x18741078ef1165e 0x136a7ecc5eb044a 0x1c2441b44db8a8a 0x3f6e06f81188a8b)))) (q (q (q (w 0x3f419380b30909 0x153c73f8caf1b06 0x3f143a98d691a8e 0x189c0d285431226) (w 0x27642d6821b1fae 0x1d9438185688167 0x106c7a28476864f 0x1c6c50f47038812)) (q (w 0x3d160b28d049ad3 0x1d4a7eec5ad1f95 0x189a2a9c5ad0aa6 0x154c3a98a3d08c2) (w 0x22bc66245538b5a 0x27b44538a089fbf 0x3f8e18b88de9fc3 0x2a0a7f2c57313d9))) (q (q (w 0x14dc7ae4fe78ae6 0x28f62d68a3c9ebb 0x337a6a6cd4d1f89 0x197c5414cdf83a2) (w 0x27d269ecd3d1512 0x34f44fc89ed0cba 0x28fc32e8a469fd3 0x30ac6694feb949a)) (q (w 0x17b43124fed9166 0xcf414f4fef8a6e 0x3fce1948cae9fe3 0xaa5a5cb4b19a5) (w 0x113a669c2a70656 0x2e40154ff58606 0x3fd620a8ff49fef 0x3fe606882d30055)))))) (q (q (q (q (q (w 0x3d42195c32b0569 0x12845954ffb84c6 0x2dc6694ffd8d8a 0x3ffe084855499a7) (w 0x3252800c08510fd 0x108c3b150038d86 0x3f1e0868fc68847 0x2aa2534c12914d1)) (q (w 0x192a554c68f0d22 0x22422b1c7070ac6 0x9c31850058162 0x40267ce8944a00f) (w 0x28fc4b287871d55 0x3d367a689e6a017 0x2bd2806cb7912a1 0x1e2410d85ff147a))) (q (q (w 0xf3c6484af58b5a 0x1e9c5348e2c9923 0x38b62058ddb101e 0x403e2eb812f1bc1) (w 0x40464d3855d1ca5 0x404276cc0fd1db1 0x3f52808cba51626 0x2d643b88fd90806)) (q (w 0x100e4d886b90b5a 0x2e945898e6f106d 0x93c32246b98d86 0x2b144538a188c8b) (w 0x11f451f4b599572 0x1e1c5274e6f9516 0x229c5014fd98efe 0x27ea809ca47148a)))) (q (q (q (w 0x404c59d4b5996b2 0x15bc51f501388fa 0x2c8e5918783202b 0xf625accb592026) (w 0x2f7c335820505ba 0x2024615806d08aa 0x22cc6cf8975184e 0x1ad413183451d56)) (q (w 0x2b1450c8a4f0cb6 0x1ad216ecab913f6 0x29145018bdf9fda 0xb7423e8b3b148e) (w 0x2ab216ec9611cde 0x2c8e5918b3b9046 0x2d64347869b05b9 0x11f450f42dd9646))) (q (q (w 0x2c8c16e8b3b0e36 0x2a0c7f08a8085bb 0x2a3c2098b4a9647 0x2a0c54089ed1412) (w 0x27c45ef8a0c9697 0x2d2c2b78aa51546 0x2d6616e8b3b0e2a 0x2a242e284131ec1)) (q (w 0x29fc4f68a09151e 0x3df45554e6f9506 0x2a945518a0d1562 0x1db43bf8e6f0ade) (w 0xb7616e8b591676 0x28a43b6c56f1449 0x2cec737c71b16b3 0x15bc4f842dd85ba))))) (q (q (q (q (w 0x2a945ef8aa29d57 0x1a1c3bf8eab0ade 0x402a5efc2dd0d12 0x2a3c591806f0d36) (w 0x2a0c5408a8513da 0x1a1c38a86dd17be 0x2822037c2dd0d12 0x1bc7c84b238ade)) (q (w 0x1be16e86891cde 0x2f7e16e87150d11 0x98c35a8df717f9 0x15bc5528aa31562) (w 0x2f7c0378f8f1d56 0x1a1c3bf8bdf1696 0x2d6403782dd0d12 0x1be16e86890e36))) (q (q (w 0x3e4a16ec56f1549 0x15c449e46898ae6 0x1bc3448a7f1697 0x2f7e646894080df) (w 0x237418b80791b45 0x1e1455c8923046e 0x32363c28fdc91bb 0xa2453a84b70339)) (q (w 0x2e9440488a11192 0xc6478c88b31156 0x2b8c56d82370d86 0x1e0455c89fb149e) (w 0x155c57a89c70bfe 0x1e047e544b79fd2 0x323425b894d0bff 0x12de2b9806f0b5a)))) (q (q (q (w 0x16b425b85ff1589 0x17fc54544b780de 0x12de03785ad096e 0x16b425b85ff1431) (w 0x123c7c9406f80de 0x12de2b9806f1676 0xe7c1b2874b0a9d 0x2cec3448da3821e)) (q (w 0x2d2a25bc06f096e 0x29fc545806f091e 0x368c5a54689896e 0x12dc5458a7f0d12) (w 0x12de7ee806f80de 0x1122344c5731299 0x1a84408891f1de6 0x325429385210d36))) (q (q (w 0x232447c819d0dc6 0x22cc5d288af1096 0x2b8c18c86c31e32 0x2b145278fe915b6) (w 0x2b3c5458ab913f6 0x1e243c2877114e2 0x1bc2d684b70f02 0x12de2b78b4a80df)) (q (w 0x3b22290c56f12c9 0x15bc43f4527821e 0x27fc20989e49697 0x39be2b78a8e9b47) (w 0x5cc0b680851e2d 0x3aae0ff8e511f8e 0x5cc72d803110fd 0x1bc38b8b3a9d93))))))) (q (q (q (q (q (q (w 0x3c5e38b806e9de7 0x7445c94f7d9f36 0x2864073862715d2 0x35646a18a3d149e) (w 0x155c56d8f7d15ea 0x27ec55c8ef30b5a 0x237450c4a3d9e2e 0x159452782191ab2)) (q (w 0x27ec55c86671f9e 0x2a2c7798a3d0d12 0x35647be46899e2e 0x1c9451a48dd9de6) (w 0xf3c574cf69147b 0xc64073810912ea 0x237450c8d430e26 0x293c56d8ae31efa))) (q (q (w 0x1a243c487850ee2 0x3bcc78b8ab913f6 0x106c3b0406f80de 0x14b455446898e72) (w 0xf4460b48dd9596 0x284c71a8a489553 0x237646e8a8495eb 0x2aa25c9c2151cf9)) (q (w 0x36ba554c1dd082e 0x196c11b8b2b174e 0x9825d3c6910e26 0x163c07b426184ba) (w 0x3de4b087a110ca 0x36be557878b15b9 0x23bc3af86df1c69 0x3da440f8c2b1626)))) (q (q (q (w 0x1cc4388834506b2 0x30ac11083568dbf 0x153a73ec345184e 0x167c30f4ef38b3e) (w 0x17b47c54f178bc6 0x3bde1178ef69efb 0x11547c5c717158d 0xa0a7c7c84115f6)) (q (w 0x1b8a7c8c805110a 0x3c7a7c9c69d0cca 0xcd278fc41f04ce 0x30d46518fdd87c6) (w 0x236c2a14fe19a1a 0x81c30e84c9099e 0x68a7f6c5a10c42 0x16846a185890772))) (q (q (w 0x3fb42d086210ea6 0x7c40ee89028347 0x26140ed890e8773 0x177c0d143b98772) (w 0x243e38d8d368b43 0x1e244a68fcf0165 0x1c6c487894c8167 0x154e3c48552921f)) (q (w 0x243e487871b1b49 0x1bca6ddc8a11b75 0x54c0594fed8a26 0x5ca059c90f0e36) (w 0x4c255490f811e 0x4c26b500b8a16 0x150a26bc53f1a1e 0x135c2b28d0f834a))))) (q (q (q (q (w 0x19b431082250bbe 0x19b610d87890b5a 0x32b2765c5e51d95 0x1be43a44cad8dfe) (w 0x169c2fa47458e8a 0x112c5af8d888beb 0x32ca3a4c41317ae 0x3032809c3d5078a)) (q (w 0x9f43194c0d9bb6 0x23d447b88a1115a 0x18a446386c318f6 0x286213ec69d0e1e) (w 0x4d48004ddb9f86 0x5b472d898b122a 0xfdc214500182e6 0x261e7d98986a02f))) (q (q (w 0xf6c6b850199ea6 0x2ed42d783ba9ae3 0x135c66843bb8c42 0x1cc43464bb59d96) (w 0x22f4356468d8826 0x14a46b54815902a 0xf5c5b18364917b 0x2102668c34f077e)) (q (w 0x112c37c8d6b9bce 0x406e1e780429bcf 0x10a603c78d180d 0x2f74144501d87a2) (w 0x301a5eec31700f2 0x1a62603c393041a 0x14c448c501f8632 0x13ac05650218dca)))) (q (q (q (w 0x19f449c40ad898a 0x408e115899e9273 0x1154812cdf70d69 0x3ca42b789c0a04f) (w 0x268620990271342 0x2c00a871b116d 0x26844dc50298022 0x26f444189e12052)) (q (w 0x4481188d70e32 0x268638a80150016 0x2684815c7171391 0x9a40be49a193b2) (w 0x30ac5fe817708aa 0x1d04477884b184e 0x40a42098731068a 0x1c5c45f871513c2))) (q (q (w 0x1abc4ee871107a2 0x271433e86410d36 0x220c4d9822b1342 0x408c46b8719137a) (w 0x54005801113b2 0x3dbc5a589c082fb 0x277438c89bd074e 0x26cc44190291016)) (q (w 0x444ec902311ae 0x5f44ea80150016 0x22bc47e88749343 0x115432f8831184e) (w 0x104c4d0886b04c6 0x235c44186c32052 0x5400580112046 0x5f64ec817d13aa)))))) (q (q (q (q (q (w 0x22424d0c3d10891 0x27640be89c58e2a 0x24bc00a800b0022 0x176a0bec9d92056) (w 0x162c3a245db967e 0xe6c6674b3f8aaa 0x18bc59f4b4b8456 0x3a9c24b462f8912)) (q (w 0x408e36685da967f 0x40ae134849f0ca1 0x15b405f85150391 0x40b628584aa817f) (w 0xc046138f7108ed 0x12746b98cb91166 0x26cc4358719137a 0x21fc32a821b139e))) (q (q (w 0x1e3c75f8f6f13ba 0x2c497817d074a 0x275436180150022 0x23e42ac88c69367) (w 0x3c6445588af102e 0x22722acc6290e62 0x21b42ac89cf8e32 0xd144ea89b30d02)) (q (w 0x3dbc4ee887f0e22 0x24bc0be83a51d7e 0x26ce00a80110016 0x12e425980e702e5) (w 0x117c62f823700d2 0x21ac43682630c52 0x21fc4d986830cfa 0x5475f821b0caa)))) (q (q (q (w 0xe941a280110016 0x273a25cc92f02fa 0x4400580150ade 0x278425c89c11372) (w 0x9f225cc9d90e2a 0x40a4539427d8cb6 0x4400580150972 0x26941cb8d408973)) (q (w 0x12e423289a49367 0x11960be892f0456 0x258a25ccf0b05bd 0x106c6e5492f87ba) (w 0x1934252864a9383 0x192e20487f6894b 0xd1440f8f771049 0x11942b989ce93ab))) (q (q (w 0x16bc2aa49e1917e 0x35061d18f3098bf 0x2c43f871713c1 0x3d824f0c0150022) (w 0x13b43104dcb8842 0x3cc62b9887e9e17 0x1b0c39886d90dc5 0x188236cc69d0cae)) (q (w 0x3dde2ef8f718b3e 0x40a618e81f108a1 0x2824f0c9e114e5 0x2c4f040a18116) (w 0x2e8a005c011002a 0xf440f44011827e 0x12bc3184ba3868a 0x40be64d84ba8c63))))) (q (q (q (q (w 0x1292818c71914e5 0x197c7fd44a59072 0x22bc47e8a4a9073 0x1532525c831184e) (w 0x8ec7114ffb8b5e 0x388e3898c7707b6 0x2312819c68117d5 0x21fc2428d010ae6)) (q (w 0x131c26690311baa 0x1d0281ac00b09a6 0x2bfc40b8e7506a2 0x1cc478c88ab1142) (w 0x21b4314869d0e22 0x22444469033117e 0x12ec38a8c9b0e2e 0x375424286dd0ade))) (q (q (w 0x134c26384cd2062 0x40d446b887f0016 0x40c42ac8dd486a3 0x2c26984c7099a) (w 0x271443f86fd0e16 0x40cc436888d06a2 0x1b740058485098e 0xd4438b88be86a3)) (q (w 0x40c42b78dd486a3 0x134c26384cd0ab3 0xd44817887f0016 0x131c266848509a6) (w 0x15141ac43518016 0x23bc4728c2b174a 0x224439886c30e86 0x2fac33988bf0e2a)))) (q (q (q (w 0xf743888963173e 0x642c580e7111a 0x3fec2a685511936 0x40c46ea84850dba) (w 0x2c26984c7099a 0x21ac334903511ae 0x12ea1a8c87f06a2 0x131c26683510ab2)) (q (w 0xd4643f800b09a6 0x29ca25dc6c3106d 0x80c05e435186a2 0x86c5a245458bda) (w 0x19ce0ef8b908ab3 0x68a37ec66915b5 0x1504261470b8ee2 0x42c44e44c38f22))) (q (q (w 0x50444e40fb81f6 0x1fc44e486b826e 0x22444e4963810a 0x22b417649c58106) (w 0x1dd476a42ed8c9a 0x2e4657f8744968b 0x2cd46b74b9f9086 0x1cec2a84beb8e8a)) (q (w 0x3194102473b9d4e 0x1142632cb8d15fe 0x3ffa817c31703be 0x365c2d98f6309d6) (w 0x3ffe75285e30bda 0x17b43068ef51b2d 0x193c3808742a067 0x20043ff8aff174a))))))))) (q (q (q (q (q (q (q (q (w 0x2b2424e8263050e 0x2b9438883dd0e2e 0x40cc310858b0b5a 0x19a44938d1100f2) (w 0x365a327cadf151e 0xd7a819c5390a7e 0x1c6c50e8a390c9e 0x9ec7ff8979091e)) (q (w 0x39bc558435fa066 0x17e62fc851c8c9f 0xe7c72e803d1a01 0x40ce2b78ab09fff) (w 0x26743ff8afb1809 0x5b418c8f1d0506 0x2b7c81986191ef2 0x40d61318b6f0cc2))) (q (q (w 0x28e481a878b2065 0x3964547871b16de 0x1c5c1278ac91a02 0x27fc1cf822f1ffe) (w 0x153c29382cd091e 0x2cfe59f8d008a4f 0x2de42938249048e 0x32145474527943a)) (q (w 0x39664a88b798e32 0x2dba293cae30a4e 0x39645714fff8ae6 0x40de2b98a8ea06b) (w 0xa9c16482d10451 0x321638c8c84a073 0x19a438883d10995 0x294c56f8ae50632)))) (q (q (q (w 0x132e3c7878b0f02 0x314a81dc71b1471 0x40f60928c5384c6 0x40e27ccc03d1f31) (w 0x1444066503f8cfa 0x39bc5b7504181aa 0x9441648f069cdf 0xe943c7821b19ce)) (q (w 0x410e7378ab09e0f 0x25e2783c34f1e0e 0xf441e78ae51a62 0x2fcc3888b329a63) (w 0xb441668d31045e 0x3c1c529834f04a2 0x345618c8d149667 0x2094402903f15be))) (q (q (w 0x1c5c56482631666 0x3c1c52989ff045e 0x95e1a7825104ae 0x5ac06680fd2009) (w 0xf446074b3383fe 0x3e6412b4c0f8e22 0x39bc55887810b5a 0x1e459989269a63)) (q (w 0xb2416784cb00d2 0x2a3c12882571e3a 0x27fc1a7822f1f32 0xb261a28e6f1562) (w 0x3c74448872b1c81 0x365c2a2820304ae 0xb242d7859f0b56 0xd7a12bce6f1562))))) (q (q (q (q (w 0x5cc39586250a6e 0x17b412b810d005e 0xb242d5859f1b2e 0x2bec4d4899d0406) (w 0x1c441e88bf3103e 0x8bc1a28d3115ca 0x2ac47838a5313fe 0xc644d042579cde)) (q (w 0x40ec12b8b6e8593 0x52a12bcae3206a 0x207c4bc8afb0902 0x29bc6078bf303ae) (w 0x28e41a2871107a2 0x339c16682588297 0x86c340829108f2 0xe9c5298f790f1e))) (q (q (w 0x5c476c816c86bf 0xbc0b944819e3a 0x12061018481021a 0x52a265c71b1a45) (w 0xe9c7b78ae50e36 0x8bc1af8481133a 0x95c82183a7069e 0x1e34636414b95c6)) (q (w 0x3a1c72b42578d06 0x52c72c435f8906 0x15b20a5c52715c6 0x37a2240c5130a2e) (w 0x18a4259451380f6 0x2cce2d58f268a4f 0x37e06f80e30365 0x89a071c1f7036d)))) (q (q (q (w 0x7ac22841b38072 0x1e2c42b41b787ae 0x149e11b85269a63 0x2b8a2f9c5f31f65) (w 0x169c2a74d979cde 0x29d41318baa9bd3 0x27525d5c65b0c52 0xd141028bab091a)) (q (w 0x2eae0848c5e840b 0x304262fc39302d9 0x395e1a281e701e2 0x3dc75785050ebd) (w 0x8c076804d1626 0x30440f485971082 0x2f546f8844b181e 0x104c72b8731068a))) (q (q (w 0x2c4272bc3d70e22 0x3dbc5724e598822 0x15a2737c7151562 0x33143fa88af196e) (w 0x175c4fe82630cc2 0x2aea65bc49d025e 0x1f9c45689eb1e32 0x3dcc7ba88f71436)) (q (w 0x105c65b8f2915ba 0x3a1e7b78a8d1f16 0x39fc2a886191329 0x39bc7438e2e8c33) (w 0x80c528899b1ede 0x26563008f6f0436 0xc5c0f58f8f088d 0x3a1e4bb841311c6)))))) (q (q (q (q (q (w 0x1b0c14388a91ae5 0x2aec6988add1a6a 0x2b1c24e82631b3e 0x294475f86550e2e) (w 0x27f454689251d0e 0x4244468ee500fe 0x338c03480fd0fce 0x3dbc4ca817102da)) (q (w 0x2a32454c6011cde 0xc9a4cac421196e 0x22c445787ad11f2 0x2b7424e8f190d86) (w 0x35047948a8d1576 0x266c6708421132a 0x22a4563811b0276 0x2c9438c8a9f0e2e))) (q (q (w 0x1804737871514a2 0x3dbc08680fd111a 0x2494728899a864f 0x3da4608831d03ae) (w 0x22a2670c413068a 0x1c6477e8a9f0236 0x1be43af88fd184e 0x2b1c56e86c319c2)) (q (w 0x223407387171e52 0x104c4bb810d01fa 0xc9c47186011cde 0x33867b781090fce) (w 0x266c0b8811b0db5 0x2494728821900fe 0x238c67089fd1d0e 0x22341a28977064e)))) (q (q (q (w 0x3f408687e70212 0xc9e3008e6f1ede 0x2b1c4fe9027153d 0x3b5c38c8a8d1576) (w 0x3dbc56e8d310e2e 0xc647c78448924b 0x80c772817292ef 0x22a47ba899b026a)) (q (w 0x39bc2098925064e 0x3dbc38b8ac70c02 0x25da670cf6f1bba 0x3a2c49289fd11c6) (w 0x39bc193841319c2 0x3dbc7178f6f0c02 0x3a9c7e88d00924b 0x24943f38a1b13d6))) (q (q (w 0x3e4442349779ede 0x98c32f84130892 0x28dc1df847b1cba 0x1ca47538619158e) (w 0x39bc38b871b06ca 0x36bc18c878b0fce 0x18044928a1b091e 0x18667b7897713fa)) (q (w 0x4d434089951335 0x2b1c72d84851bda 0x1c5c19388a90aa2 0x86c54f8a3719ce) (w 0x294438c871b1d7e 0x3dbc73789dd0c32 0x77c6e743278c02 0x360c27c86468c33))))) (q (q (q (q (w 0x29ec5f547e78146 0x24966fd88129153 0x25de26284cf0b7d 0x28424cac5731415) (w 0x2d8c2a74beb8e2e 0x3a22670c58b0b2a 0x104c34c4d838922 0x1e40f58dd88d33)) (q (w 0x14e4204890b1b5f 0x16ac2cf8e0b1de2 0x17bc5d886211412 0xc6432f8699143a) (w 0x1c5c50882630406 0x14dc2cf8e0a9b9f 0x2ccc73b86250c42 0x1cac6e78a171bf7))) (q (q (w 0x2d244ad820314f6 0x16c47c28fb09b9f 0x16c610187810b5a 0x342e36c8d0b0ff9) (w 0x1d04717cb150fed 0x11e423b83bf0812 0x1c3c34e8d0b0602 0x14dc0094d0b8e62)) (q (w 0x153431288d70b3e 0x37b424b8e7701fa 0x28446858a171666 0x1e3c38b8ce7143a) (w 0x80c5018ddb0e2a 0x80c6fd4e5d941e 0x2fc47574dfb8f16 0x3f0c5e78bf194f6)))) (q (q (q (w 0x104c7174e6f82a6 0x1cc45078e5d18e6 0x23e432584769c5f 0xc644578a031cbb) (w 0x278c65c8d730602 0x29ac717868114ce 0x1c5c5008a1d1422 0x282c38d8715064e)) (q (w 0x281439787190caa 0x37ec50b82031426 0x360c73b86209c5f 0x80c6e781090b5e) (w 0x286c0a98bcf1f86 0x16bc7b14dcf8b62 0x1a346818a7b0a3e 0x232a73bc69d0e1e))) (q (q (w 0x370c53d8b919722 0x2ec4310851f0b5e 0x199473b8a1d0bde 0x286c6e78a0f0d3a) (w 0x54c5e782030b62 0x37ec50b8fc30632 0x9026e7ce2f1692 0xafc71583c50566)) (q (w 0xa0c6568745003e 0x309c4048aff050e 0xc646e188d31196 0x38aa159c65f04c6) (w 0x1fc43d98f050e12 0xa1c141801f0482 0x23246138809174a 0x197c131831911a6))))))) (q (q (q (q (q (q (w 0x14fc29c8e0a803f 0x2bc0238378857f 0x32406281df088a 0x1ffc4038afb0f8e) (w 0x11e12080950506 0x186438489cb0265 0x256131837306f2 0x2542088445018d)) (q (w 0x2bec5d287c7108e 0x43ff8807100a 0x1e402382870006 0x1fc450482bf1216) (w 0x1ecc3e087cf0f7e 0x1b14363857b0f76 0xf1400f819d055e 0xc643168a13140a))) (q (q (w 0x628f865f04c6 0x10244c086c11d65 0x234c224902f033a 0xa1c4028809108e) (w 0x3362001c31900f2 0xc48582bf0bc2 0x434c8a1d1412 0x147c15986a30d4a)) (q (w 0xc640c8862d1426 0x1c5c508865f04c6 0x17ac6148a1c8003 0x17045868e0b0822) (w 0x3d8c31285b30b46 0x54c131865f0002 0x1c6c50087171422 0x1a046364001841e)))) (q (q (q (w 0x7e4178c8e8007 0x1c6450e8a0b1aa2 0x98c6fd89810e2a 0x1c6c500800313c6) (w 0x2023c7171422 0x29ec2e086210b16 0x2ee434c8c2903a2 0xc6438a8a1d0826)) (q (w 0x280400189e304c6 0x195438b8a110e36 0x3972000c67d142e 0x32e46b98301115e) (w 0x28745058a6b14ce 0x2e546ed87150e32 0x284c50280011406 0x280438b8a110c02))) (q (q (w 0x195400189e30e36 0xc9a000c67d142e 0x349c50e40959bb6 0x100c4c083bf16c6) (w 0x282c2d88cf31a86 0x110450d87171422 0x278c00080950632 0x2be33e8a170006)) (q (w 0x129c312902d0ad9 0x1adc3a740c58bca 0x31e50d8f151c16 0x4b2120c50b0ad9) (w 0x287448582b380f2 0x31438f81d10432 0x285c18c8a091422 0xde403c87f2818b))))) (q (q (q (q (w 0x260476584111216 0x31408d813f02c2 0xc9c05785a1018e 0x450d80950632) (w 0x195433e8a171412 0x280400189e304c6 0x638b8a110e36 0x30a465c814f11f9)) (q (w 0x285c32f83190fee 0x98c5098a05008e 0x1c5c508800313c6 0x287420987191416) (w 0x280c38d8a010e2a 0x30a2023c0011d7e 0x16c432f89810bae 0x11c50d8b65142e))) (q (q (w 0x28745018a0b0826 0x438a8ebf0e32 0x284450089e304c6 0x638b871b0006) (w 0x98c32f852517a1 0x137c65940478d86 0x1b9437183af0ad2 0x5c41808f390236)) (q (w 0x8640458c1b053e 0x1bec383825b04ce 0x2d5425d86511216 0x28144d28a0914ce) (w 0x1b0c32487311426 0x233c43988f515fe 0x2d2438c8a0b11f2 0x22b402389e30d02)))) (q (q (q (w 0x1fdc47e8c2711ee 0x280c3c08a1b0826 0x285c3ba8a1d0f1e 0x2822023c0010f16) (w 0x1e2c50b80470cba 0x1c6c50040018002 0x27a000c001008f 0x2faa04ac4c90b66)) (q (w 0x8640b940018002 0xc74150890b0072 0x30201cc0890602 0x1bd428c809f85fa) (w 0x15043e980851ac2 0x1c18083171216 0x30673985fc815f 0x13e43138165007d))) (q (q (w 0x1bb412984f309ee 0xaca01fcc151826 0x15044858a0903be 0x13dc0b48626818b) (w 0x31460a86ed007e 0x1cf46fd8981015e 0x304360865b074e 0x2d240a98bcf0826)) (q (w 0x28743988ebf1406 0x283c38b8a110e2a 0x304535878b0002 0x54c5a48bcf0826) (w 0x1c5c5088001141e 0x280c38a8a1d0e62 0x98c023403f9d7e 0x3afc50184431a42)))))) (q (q (q (q (q (w 0x1cbc3c58a170cae 0x3322057c001141e 0x22401c829d045e 0x348412d80af13c6) (w 0x29ac34e86570886 0xfc397878b142e 0x283c3878715143a 0x284475f8a030002)) (q (w 0x3aec50d40398e2e 0x1cb401cc039007f 0x41404a8db0815f 0xcc06a40958012) (w 0x864042854102e6 0x3ca44f183171216 0x86471d40338602 0xc744f1890b0112))) (q (q (w 0xce0198a170632 0x340c062c7151439 0x5cc042890b0a62 0x282405780330e1e) (w 0x162c507869d021a 0x401c8655007e 0x29ec5c889aa8073 0xe410c820f1216)) (q (w 0xfc0008a0f0d3a 0x6da01cca090b16 0x105c5eb40c7973e 0x29ec38a8a1d020b) (w 0xfc38781d1041e 0x26042c58001141e 0x53e01c8a171bf6 0x2540ef8a7b17ad)))) (q (q (q (w 0x18943e985371216 0x4507803f0e1e 0x37ec4c084170b16 0x393c53d40958f16) (w 0x212c30c84491216 0x2542e0876111fa 0x278c01f8731082e 0x3146fd89811e52)) (q (w 0xcc01c8a17029e 0x373c2654033815e 0x162c38c8a030f1e 0x18040198b9519c6) (w 0x2c546394033815e 0x1fda01cc73115e2 0x1c64505403f91e2 0xce0198e7e812b))) (q (q (w 0x2822057c3d70209 0x4161318c8f204a 0x295c68581d71405 0x4144f18f29142e) (w 0x1c3c73787171422 0x286c4ad8b0d1402 0x16b42d785ab0e36 0x3142e08001141e)) (q (w 0x53e308860f0b16 0x160c2f285ab1c15 0x38fa0a7c14f1416 0x5863988eaf14f6) (w 0x376c3c78d0b17d5 0x18040b08a03172a 0x3142e08001141e 0x53c3094161808e))))) (q (q (q (q (w 0x864754416182c2 0x94e18b867282d3 0x282c38b81051421 0x89429e8e0b0bbe) (w 0x3140008a0f0c4e 0x37ec4c08f2913c6 0x53c0b08a170f16 0x3abc5ab86188567)) (q (w 0x180421082b3172a 0x3ca44f180c50b82 0x5a44858dfb1302 0x53c0b08a170f16) (w 0x5942a74047808e 0x286c193814f0aca 0x3d146a140c5808e 0x1e04193814f0002))) (q (q (w 0x11e06280471436 0x256c53d831d018d 0x2e5410c820f1216 0x4507869d0c02) (w 0x16b47468d42818b 0x29ec2088f36829f 0x80c107851f1302 0x26020b0c6210c3a)) (q (w 0x373c4ad88a903ae 0x1a740b0858b0b5e 0x199418c814f1436 0x45078b491f86) (w 0x1c6c5008a17008e 0x31468d8b1c829f 0xc9c34e870f008e 0x195450b8001141e)))) (q (q (q (w 0x284438a8a1d0e5e 0x1532062c14f0e2e 0x162c30e814f9f52 0x11c0198001018a) (w 0x58609c88d6818b 0x1c5450081051439 0x284438c8a0b0e36 0x278c0008a0f0e2e)) (q (w 0x3146fd89811e52 0x4160a18160818b 0x28440b0c443134d 0x4142b687230932) (w 0x110c5338b2a820b 0x282c5088a6b0cae 0x280c3c08a1b020a 0x11c3c58a170f1e))) (q (q (w 0x28740008a0f0066 0x638b80c50eea 0x6f2019cb090c15 0x104c09540479942) (w 0x41677486e2818b 0x302095c4a5101d 0x22cc61382631b26 0x98c61440c18bfa)) (q (w 0x4620dec65f0826 0x2c8c04a42b3800e 0x309c4568548812b 0x282438c8994857f) (w 0x25450680011266 0x228c3188b2a8003 0x18a447288eb174a 0x23bc29588e4812b)))))))) (q (q (q (q (q (q (q (w 0x100e1a5826085fb 0x10ce10684331e5d 0x1352222c0e702b1 0x107c1ef44a58636) (w 0xafc47b43df8836 0x33aa15fc75f11fa 0x1a0c39744d58f1a 0x30d419483f489bf)) (q (w 0x19a418886e687eb 0x14962c5874689f3 0x14ae1948caf19f9 0x2d8a2a4cd2b15dd) (w 0x146c04f457b8322 0x146e2e58b42813f 0x1d7a1efc41307bd 0x2c4c4a445b18826))) (q (q (w 0x2f1a2fec6c3174a 0x1e1c29546118a66 0x18c658385b08a57 0x2882339c5c314f1) (w 0x1fc7de46f5898a 0x1dbe3b78e188e5b 0xe2051c2d30145 0x1e4450a40398bae)) (q (w 0x43467247b3867e 0x1efe0868ce88f77 0x378a3e0cdbb1195 0x4245d047c7862e) (w 0x1fce0c28d748f9f 0x30ea403c7911665 0x3c15948a98b4e 0xace2d38f2c801f)))) (q (q (q (w 0x2a1a46bc2130c3d 0x2bfc51d48f18826 0x1f04371490b9142 0x2d523e0c6c30cae) (w 0x16044d349338cc6 0xe9c4a749499c3a 0x4fc594495b93fa 0x24fc07889669303)) (q (w 0x22c1d38ff0932b 0x1674260859a934b 0x166e1a888988983 0x32aa2cecf9b1539) (w 0xda244cc1830bc6 0x2a721fec24d07fa 0x2ad454d49cb9a6e 0x175c68e49e393de))) (q (q (w 0x3fc088859a9403 0x280e6948d4881ff 0x281648c81df131d 0x1bf64fd86fd1515) (w 0x282e07e810d0999 0x28362cf85ab1c29 0x3b2a507c317036d 0xaf43a04a11843a)) (q (w 0x244a509c3d50892 0x300250ac59f0b56 0x104c1eb8449166a 0x28762d68b84942f) (w 0x1c2a0a2c14510d5 0x81c7d1470b8bc2 0x28863c08cf290d7 0x269245cc7111171))))) (q (q (q (q (w 0x307440549a58d06 0x28ee2d28d4c9017 0x205226bc53909ad 0x1c446b848158d1e) (w 0x12ee32e84ba94cf 0x602022c3450089 0x1cac7e5418183f2 0x1ae632e86b883f3)) (q (w 0x3f82535c7871679 0x13cc0564a7b8f22 0x2a1e0878b3e815b 0x149a289c6610a25) (w 0x1c3c63245278cb6 0x25632c8094956b 0x2aa2063c3d7018d 0x1a3c57a4aa98e22))) (q (q (w 0x2c1e29b851c95eb 0x5fc584c00d0b35 0xa9c1564b0d8306 0x2c8e3bc8bb0855b) (w 0x2cae399857d0e85 0x2cfe6a88b571af1 0x31ca5a1c78b1d51 0x36cc1414b578e62)) (q (w 0x1c441ee8b1e96c7 0xecc1d88374963f 0xece3c38cfc8763 0x12ca5c2c5af1689) (w 0xa144ea8021003a 0xd14131845f17e6 0x2a1a00ec2370c52 0x28241cf8003187a)))) (q (q (q (w 0x219c2d8823e8007 0xc2418a80511626 0x2d7436c816111ca 0x27ac6ab8a811b56) (w 0x2a0c361810f1d16 0x28fc542827b0e2e 0x1cc43c58a890f1e 0x1c545478781151a)) (q (w 0x1a6454140519412 0x355c38d8a250e2e 0x1c54547810f1d16 0x27b418c8781151a) (w 0x1e2c544878f147e 0x123a028ca0900a2 0xe50480510006 0x16c2028c78519f1))) (q (q (w 0x8fe0f3841301b6 0x11ca4f5c1010a9d 0x28261cc83f10f1e 0x2d762f48f0b19a9) (w 0x28e450f81611455 0x15047034b91946e 0x280620b8a00972b 0x2e7e209871515c9)) (q (w 0x2aea5d0c5e31ee1 0x6f45638b4d1cc6 0x14fc2758add1a6a 0x37cc57284ef0a7a) (w 0x188411285c10bde 0x2404744ef868a 0x282c0e4816b0776 0x144429c8ea10a8a)))))) (q (q (q (q (q (w 0x13bc30684ed1be6 0x27741018b9f1742 0x256c1d3871b146e 0xe7c50d88e302a6) (w 0x13be19383a514a2 0x209a288c5731519 0x13b4312460d9bfa 0xc9c4a748e38c42)) (q (w 0x2a7c54689dd8ae6 0x309c47c8630973f 0x18c620988b3115e 0x2a7a5dcc573129d) (w 0x17f44204bc78ae6 0x2e7e38c8b9e97af 0x2fe25f5c2191c99 0x256a609c1f1063a))) (q (q (w 0x2e7c38c8a9f0a22 0x266c65b8f8a8a23 0x2b94209851104f6 0x409c7c5495b8e2a) (w 0x189a5cfc4130a22 0x2eac0ae872b09de 0x2e7c55d84911b06 0xc9c2d5839f1436)) (q (w 0x80c2f185ed1be6 0x2ee438a8ae512b6 0x37cc29b8adc82bb 0x188432885ab0d86) (w 0x80c4578ba10c4a 0x32dc22a899b1062 0x2b1c1318661093a 0x144413d872b0e2e)))) (q (q (q (w 0xe7c50d841302ba 0x28dc52889dd1772 0x2a341938393074a 0x1c6454f871515ca) (w 0x253c38c8bc682bb 0x30520aeca8d02ba 0x1b0c06044ef8d82 0x256e36182be8a23)) (q (w 0x3cc022499b84c6 0x20144168b8d0cd6 0x29da4eec831115e 0x168c2c44a1b870a) (w 0x98c1a141838306 0xa0c18d807c8687 0x38ac716407d850a 0x29de2b78a8c94a3))) (q (q (w 0x2cba56ec15d155e 0x5745704ae58b3e 0x15bc6ee4b9f955e 0x2ee65468b9f15c2) (w 0x19320dbc31d036d 0x7a25e3c6c704be 0x155260ac3c50696 0xcdc19544938926)) (q (w 0x23f442588f08657 0xb60168550866f 0x216219bc337030d 0x26441048598826) (w 0x60008a188133 0x341a27cc6a509f1 0x16413c42d785ae 0x20862d788d684f3))))) (q (q (q (q (w 0x235e0588459039d 0x289a02fc51500bd 0x11da28ac1d90a36 0x28663c684731fba) (w 0x10b429582b10669 0x86c1cb83f315f2 0x1e1c2478a9c8563 0xac64de82b10516)) (q (w 0x2d9c216c21b0515 0xcec70987aa95f3 0x37bc4e247ab87de 0x19fc087828b17ce) (w 0x10b423b82fb0f56 0xe5c4de8af91842 0xa2a17dc33b0562 0x2d8a17dc2fb0f22))) (q (q (w 0x10b612e8c271012 0x26323d5c5eb1949 0x17842ac4af983b6 0x2d9e610800096c7) (w 0x8cc1878091058d 0x24645086a90586 0x2daa161c3f30001 0x19c473042c789c2)) (q (w 0xfce2ba8a8c861f 0x3682270c7851759 0xeaa338cbc114b6 0x296e0b5816d0116) (w 0x374a5b5c5731501 0x327a184cb7b0612 0x3f42cd4bad999a 0x30766a18ebb1783)))) (q (q (q (w 0x3302249c5ab0925 0xd34201415f82be 0xfd61fa8482869b 0x8345fd8fc912c9) (w 0xefc23884790812 0x22243898301003a 0x2201c9ed04c6 0x2a0c2018c21891e)) (q (w 0x2a04341865509aa 0xe943c6872f0cfa 0x2a2438d8a251672 0xaf435384048807) (w 0x229c00e85930602 0xd14444865b04c6 0x166a202c7110e62 0x39c1b344d5826a))) (q (q (w 0x76c1428159045e 0x1aec3d9891515da 0x1f6453f86c1100e 0x20cc6f58cc7100a) (w 0x98c54686291062 0x27b431c8a8108b6 0x1954341867d0bae 0x262c08f872f16fe)) (q (w 0x24f45128a83151e 0x10a4204877b19d6 0xe643c68d0d1432 0x438d8a891372) (w 0x1d418f477b8806 0x44c080859a9433 0x3edc2818a188203 0x74142868f057a))))))) (q (q (q (q (q (q (w 0x229c444845f13ba 0x98c1a282370cb6 0x10c435882288227 0x3d4a114c4570852) (w 0x16dc37786f70a1e 0x29ac29586af0b4a 0x26e43c6806f0cfa 0x2a0438981128863)) (q (w 0x115e33b867d1506 0x24f4281c57116f9 0xe8c76b46778806 0x178c0ed898a8def) (w 0x2bb480c80e702b2 0x130c112854f122a 0x2c7c4b285af1726 0x20cc5408b8d0fb2))) (q (q (w 0x1c441bb8113105a 0x10c45418a8d04c6 0xd143c681250e2e 0x2ce453f86f713da) (w 0x2a242018677127a 0x44e5be84410ef6 0x44c0edc71b1449 0x1e341d184de8227)) (q (w 0x2ce422b8a2489bf 0x137c4f684410e36 0x183222bc78d0e5e 0x2bb40788b1f023e) (w 0x82410e89651316 0x18361a281d1042a 0x2894306850314fd 0x137c4f68457071a)))) (q (q (q (w 0x2df222bc4030226 0x115c54684df0862 0x115e7478a268863 0x10c620184311279) (w 0x5e4142802302b1 0x24440287d90fda 0x323c7bd88311066 0x245457685d70842)) (q (w 0x82410e89651316 0x1c3c2b88a7f042a 0x2a041318a8d0c52 0x19f409289ed0c72) (w 0x1cbc51286550d06 0x29540e8893d0e36 0x1e346758a83150a 0x10c40008b390732))) (q (q (w 0x8e5be84030226 0x178c0c140919512 0x99c38687c88227 0x60e20f82e30d9e) (w 0x2bc2171c2151d49 0x1562218cc59105e 0x309c6c044df8b3e 0x13de27b86ba8a07)) (q (w 0x15e02c80570701 0x183609b80fd17fd 0x73a33bcd971561 0xfcc4a7406380c6) (w 0x1bde70f893e87e7 0x2aba386c7051c69 0x14fc313477b82ba 0x1d5e2da87568f93))))) (q (q (q (q (w 0x27ba386c70d06b1 0x15cc520482f9fca 0x8dc5c688e09373 0x2484755899691c3) (w 0x23842c58ab49433 0x29ae2b78a8894ab 0x15bc4f74ab59556 0x29f25bfc9ed16fb)) (q (w 0x2a7a614c5750ae2 0xd4261dca411cf6 0x5cc72d8137010a 0x317e084820b18be) (w 0x1c3c4508aff1861 0x1c645484c318d3a 0x31ce0ee8faa98cb 0x1aea650c3191f25))) (q (q (w 0x8dc25946bb85aa 0xf4474744b3868a 0x30562058c149957 0x5b2656c3dd0e89) (w 0x3afc54844d589aa 0x10440f44cb7927e 0x332620986de998f 0xaaa578cb1315e1)) (q (w 0xde2155c413081e 0xdb40708375069a 0x6dc77489aa869b 0x1f361a287cc9357) (w 0xa8c1818b4d0d55 0x141440888c11176 0x3abc3af857d09ca 0x1aae2d68d048547)))) (q (q (q (w 0x300456982a31c69 0x1cc43e688ef11fa 0xf441a2836d01c2 0x33042cd42a38e22) (w 0x245dc1350276 0x4fc6d6436586ca 0x242c3178c309183 0x1cb2317caff0d3a)) (q (w 0x104c151472d83fe 0x1f340988e208547 0xd141b680e1184e 0x39445f184d495a7) (w 0x4244ac44d583fe 0x43e0878000969b 0x2fde3878bf71c69 0x2a62151c73d0545))) (q (q (w 0x1c0437386330a52 0x2d4c34486970df2 0x2c4c45088cf1752 0x211c34886cb0d92) (w 0x113c68e88411086 0x104c18c836d01c2 0x2a660928e248d13 0x27f2438c3d710e1)) (q (w 0x3e545204c319c7a 0x11163ed84449983 0x1f6e4b2857312cd 0x2a22666c57312c9) (w 0x30c44f34cd58ae6 0x29041eb89669863 0x2c260098b0899b3 0x168e2d98f090b46)))))) (q (q (q (w 0x1f222d9c0171611 0x3b2c2d947c98426 0x2c2610987c919b6 0x150a082c10517f1) (w 0x1c58681b5012e 0x2c3657d834c836b 0x2672cbe91241 0x104c4eb4ce9822a)) (q (w 0x259c52087310e1e 0xdfa4ebca93153e 0x16dc2d94ceb8d92 0x15d40484cf98b4a) (w 0x2ed610e8bb49a07 0x341647e8c2718b1 0x28fa414c82916ad 0x1b2453c4d078122))) (w 0x68dc6a30b1e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1474612),(1,1121520012541624372),(2,421964425521710937570674693505602948218884),(5,163),(6,119860593524869),(7,810733705035423879),(8,1013428126947205273),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,2576153253188748146221171624812585),(15,14130777965446639697951),(17,1121528811319328840),(20,128450877253388956818538501),(21,515044718053547161499015979150),(22,13154459781),(25,2576106208444534829790038247866390),(26,66497856797758229383905413),(28,314474553079768621790184005663),(29,887310291930628229),(31,13171547294508356788286),(33,4685909879624235917343),(34,886454532439467932373360123908),(35,26125523834744543262775689672621798926481331822614),(36,108202698242201285311119367),(37,16644243553),(39,8412679160296561352741),(40,1139543212715417788),(41,129659876868988179732037639),(43,855785096552194183),(45,122060220211335),(46,8191223664071712956569),(47,15436669071),(48,122060220457095),(49,67102725648525156399825031),(50,314470926191642825358326612016),(53,89464348038143194538647559),(55,139103523110999),(59,136349105725449),(62,402913099889380477215662886066372529405956),(72,136902150586440),(74,943345372842998735326683996233),(76,72845455256526777952116878),(79,131402243891334),(80,7268791877096472420489),(81,918838238302544004),(86,628946386297930151885222052014),(87,314474553190408538988696821789),(89,139103321989303),(94,67103020661321796974485639),(95,549710363109187388973622886534),(96,38387453520386983515840553),(98,314470925933374897526504087590),(99,37782916774043986040168465),(101,549708549720457967030062203028),(108,3434472668208656014157661867579379355255742470),(109,1724914395572043808),(110,129660504112334830194294803),(111,6936696433976968110220),(112,1491011),(113,8191345248066774179987),(123,20771337599837721755763337266649415684),(125,7896021699202881994838),(127,1080963426908545158),(128,131951932645510),(130,2576145827362085644315750748782624),(131,633893309312739995191453434013),(135,10268876852),(137,123709756268701),(144,819741999438700567),(147,2531914614652288398279967414757634433193747661024521240580),(149,3991983132392807325053002493891056829720805420),(150,2576123542324171682469133957726216),(152,11437373169107428777991),(162,824242854582845526),(163,1116993323573371012),(164,1117010915759415428),(165,17047003262),(167,125359091228804),(174,138555177050236),(175,6789217054780443140229),(176,38388006967746293205090369),(180,9445818456959310045329),(187,1396163717401862163),(188,389300641935207681905832873525591345864708),(189,2474681780119004701627357191184404),(190,12886237208),(192,549700692145365843257385468049),(193,8620910540316525224013882622099503),(195,115457101809195093984813111),(196,13245334237813953413158),(199,544759509646406076895413289100),(206,111225344864159681416273961),(209,1153060607929073883),(210,1712333),(212,1139543212782297220),(217,7121204411509360500869),(218,39881302521181483182598833949612605573),(219,11806479219254303629329),(222,38387564200847577683779625),(230,9408956502255955615903),(237,16710697014),(244,19647332235249081641074710),(246,711654512695975969),(252,1139547610225017017),(258,255046176163273525740431646761),(272,421967749017621098016838501415330152333316),(273,77380587377125211902304409),(274,1153045214430617760),(275,7121204408760111628421),(276,348491351604542345845425388429815682711711),(278,1035923583082487942),(287,314473646274561299195126587417),(288,999917328803684502),(293,828761848849604741),(296,810742502202318980),(297,38388006850631808145678353),(298,1026915284316102788),(299,1121528811319795865),(300,1026919682631049348),(304,2150098843603716459575852614696964),(309,14093884489945752133694),(310,10847144917140509089798),(311,262474118076966323544475885574),(312,6789226074075533926550),(315,126458200121478),(316,1035927981531652233),(318,38388006967746293205286953),(320,10921089541962360733732),(325,1008912431551160473),(337,314474553042879622396837797929),(338,1806001728584532012),(340,1144019320927789214),(341,2251609940124150302693580440264748),(342,1135012671898640540),(343,279808000370424893023302664236),(344,76473450385145258581368918),(345,8080394567646874599564),(346,102266259734690),(348,111225344864161882049978405),(349,11363649242107861958661),(351,314473646274736963220564008998),(353,139101174472756),(355,14020088513050675093573),(356,96718677764131257546350633),(357,71635976111166526131118240),(363,130302598029444),(365,13577312602188096593959),(366,1035951066443341897),(367,111225344864159682557190192),(368,7121262956101197283358),(369,1153045214564720797),(371,139103053660188),(372,2576175538829796645145559643267089),(373,828750302903738518),(374,2231322579063310801896093310566414),(376,5152281742740121750094793346826382),(378,633895424932924320242417828000),(381,72845676707539200691609686),(382,115154243070420634778779670),(383,77378373727310567179542673),(388,148380726276937133354443399985792811409452),(391,1085494519158710445),(399,277330607695589446404865884176),(403,1121520014622662780),(405,1085469776657268881),(409,869296994543485073),(410,1085473625552068770),(411,314474552489409746191140593681),(416,943345372953688209717109497897),(417,33249260523575288963399721),(422,767554863178799545422083964932),(424,80273342496881),(426,1387141674136010772),(431,77378373727303970109776029),(434,103366442254388),(440,9445818456959444590737),(447,309519165997544756919495245870),(449,72846082535909922618753184),(472,1396149423549374486),(473,1139543212245393596),(474,126035017979635242799374362),(476,864777999537676313),(477,77379554490073567854813330),(480,1000352269977598010409617891360),(485,14020088509750529450013),(492,262463237855265752723526688774),(495,314468808837270880602240155676),(496,307041168527758110209454997532),(502,9445872497402972487837),(505,138548666663009),(506,633898145016018446010631315613),(509,1031425481885720733),(510,1139536611954237588),(512,5152281742740121736583994464714894),(513,1121502420355907656),(514,17631415386664100127558346615117182143998875574313),(526,1720444882952609823),(529,14093884489946221633567),(530,311992928795602618697247981598),(531,869299743725289634),(532,869299742987010207),(533,1148524020670759074),(534,130870057143776410199203876),(536,38388006882151508784439321),(537,633902376256387104909458383001),(539,860288145685758111),(541,1842008532686258180),(542,1144019871287582878),(545,108505778346419773397311553),(546,15975551421770813849608),(554,11437445230550093045801),(555,762635748446321472065432363028),(557,93695551328666361425813529),(559,89767428043307229095829545),(561,636367678234040732257176682636),(562,10939588632),(565,11474446839727078039614),(566,69517404073944176476626992),(573,1135039063399170237),(574,1153058409375342745),(575,1153060607592603709),(576,131406069620886),(577,77378373727307818400473245),(578,887298196832829572),(579,1080994217999302828),(581,16711139430),(583,1153058405952585881),(585,123708816654469),(587,125358017388676),(589,13208377720165357969481),(594,89464680084040121072164881),(595,999917328669024391),(596,126458200178887),(597,126457663250566),(598,1135039063399170220),(601,257522057164172480027539349524),(603,10201342039),(604,2292184663456931848695686485114912),(605,108203546837467422681391177),(608,1567320846489067548),(609,1085491220019945617),(611,923326993851793540),(613,1121513965563863173),(614,932334193106534532),(616,257522055762161382530610438152),(617,986377388634980484),(618,72542338393935829594701969),(619,1139534415414304913),(621,2150150844642001512495151921020932),(622,63145794036039534116643755205296193613),(623,9408852909568518791321),(624,9335137992517187403981),(625,3969690555134157295794631275832246199942234148),(628,1052281677784264068520481103889),(631,633901471333126026386197807215),(635,1135037413527888044),(636,111225787599515054718165033),(639,111225344864161882050388047),(640,13577312604388730724400),(641,1950104272545177622),(644,128452427041132916653998094),(648,38387564200851425773150249),(649,89464311009554755215458329),(650,35560540600268916693626272998060449821),(653,314474552489432272435614580767),(656,85768417239068),(657,10921269719486788083750),(658,114856106887287382635020348),(659,31133566403653505653219348),(661,9335137994714264248482),(674,8301967165713808564359),(675,15827698258648691277843),(676,314474552378630200908149293088),(681,9335079445720085242036),(684,9408852909568585900185),(689,108202919607636519708975187),(690,139104395993248),(701,86321931657268),(704,3137895),(710,20771337609745775615891122542405337132),(713,4686022490505305563183),(717,131951194325124),(718,16644751512),(720,1153060607929049303),(721,1080987620459790493),(724,1139531116677685405),(728,14093884496544365289527),(729,131956026753228),(734,1153060608197370013),(740,14093884496543895789647),(749,2150173131189928875084353894891550),(750,144295676237479092629783422816950273032236),(761,8449613206687204286623),(762,140202430685341),(764,5152321366493966170438770516803726),(766,124826276857169123924820030),(767,1139547610225058012),(774,869295344135118995),(776,106389641527148872808505361),(777,14765236377),(780,11806208975237504294929),(781,9445818463007429746864),(789,5111761501465224958596606862622853),(791,126035977494082992298827836),(792,13245334262553636167702),(794,107598678045244540498288645),(796,9445872513347166314664),(802,129757741490309),(805,14094172729670303096935),(807,139653010145367),(809,1117020816129425449),(821,11363649242107862130708),(822,1139534415212847257),(823,262472305979671133941301526556),(824,574473093752453553245775782020),(825,21103644608692609047026881622398394412),(827,17047486590),(828,999917328601890950),(829,1121524411662205030),(836,21103786602892809248501934089470025760),(838,314474553079768606944965091376),(841,9445872500151751557277),(843,279807395833728110513388732462),(844,314474553079777614144219832368),(853,9445872508401713160352),(854,13429788191944442740780),(858,108202661339699891323461673),(860,124826276857168573095288894),(861,1135037413527748797),(862,106115020071065),(863,93091567993669817861308421),(872,11474167580812160262173),(873,13208332683068834390054),(876,38388006967746293205008432),(877,19647258425752038611853334),(879,2576175538828136249009048058765332),(890,1144037465621373086),(891,117657945514070),(894,136355549347945),(897,127541468938722734328576618061584176521195572192530504481247477766),(901,140204712927451),(902,7708078258235046549356053585633300),(918,7674561691126296838279),(922,14020088509751603241019),(925,15637717140),(930,1711436585126035516),(932,314474552304843223513463783446),(939,9445872506202488275101),(941,77682782190775287533609096),(942,63473212966837899587181743815665393708),(950,100062068400182),(951,140204713058509),(957,138555176222816),(973,1751936540138848260),(974,11437553313091718209561),(975,1769950938648330244),(976,1787965337157812228),(977,9298167939326604247193),(978,126033542186047456325828627),(979,1823994134176776196),(980,3318039),(981,9445881516150522241184),(982,3514711),(983,126035128903311657187844116),(984,12655038443398636167190),(985,8892402629996791210129),(986,3514653),(987,11843318661460032880688),(988,851279847053607069),(989,10268778629),(990,107599010140683813456879657),(991,120956547833989),(992,314471832996706020120186093616),(993,6789122479188201316487),(994,3481873),(995,255046176052570540550318596104),(996,9445746396615486447761),(997,124826092160020613624643610),(998,1072091135268264128056886992937),(999,1013396238090027144),(1000,869295893689606294),(1001,9445818456959444263057),(1003,10367538570177045381128),(1004,3514649),(1005,117658213384217),(1006,2150098843603716468584700197396484),(1007,11363757363134139375652),(1008,1153045213624926303),(1009,3416349),(1010,828750302635253896),(1011,70126146921143557438939268),(1012,3383583),(1014,3514655),(1015,3547423),(1017,968376734893375635),(1018,103669226418631032005124134),(1019,14093884498193834369086),(1020,13466582570659865747462),(1021,3252519),(1022,38388006967746293205024816),(1025,3449129),(1026,3481897),(1027,1085491219013312672),(1028,3547433),(1029,38388006967746290789048373),(1030,255046176679795867854066466838),(1031,1783483730447679532),(1032,14942340130748496445506),(1033,1819512527466643500),(1034,37480722248663321169739820),(1035,15385134060406556999730),(1036,15532708012996233412658),(1037,1013428127618293917),(1038,26296534923593984560586777),(1040,1013431975908974737),(1041,16643792983),(1044,21104030014093089654154149078323462164),(1045,2548009),(1047,117659018788889),(1050,2576175538829575279709225532833823),(1051,108202919607636519910301769),(1052,124826276857168573564903465),(1053,15302434957),(1054,1026918033095172228),(1055,8412706192895818072221),(1061,3547457),(1062,9187302795410767290516),(1063,277331515939669825596911108140),(1064,3252569),(1065,886396201694690895436865437737),(1066,16980385813),(1067,1153058409979617464),(1068,96718751479049958212427805),(1069,3449161),(1070,3481929),(1071,89464348029149190027550728),(1072,3318105),(1073,3318109),(1074,14610298737421724516418),(1075,1720444884026400827),(1076,9445602261633180606513),(1077,8301967182756440096913),(1078,1026900988382969956),(1080,96718677764131257546252317),(1081,3449175),(1082,7748766872050630666602952947908646),(1083,846777897163399315),(1085,968375085693083795),(1086,8301904129062719258757),(1087,80273342496840),(1088,14020088509751603486811),(1089,864771401797632064),(1090,129757943210021),(1091,314474553079809160784370073648),(1092,38387195256937462955900969),(1094,1134987379439861884),(1095,1396163716931960851),(1096,1143994578694602878),(1098,14056855885013754445856),(1099,3514721),(1100,68010157743385838343037070),(1102,963850593599782998),(1104,3416421),(1105,3449189),(1106,3481957),(1107,3984960646211910934569),(1108,122060488827037),(1110,3449191),(1111,3481959),(1114,125358017388681),(1115,819735405523927094),(1116,1711436585125765173),(1117,72542338393936379753210007),(1118,111225344864159682825822285),(1119,1035908187637710950),(1120,968387732626989209),(1121,8707908163810620702888),(1122,684627416702812184),(1123,14093884498193834369118),(1126,38388006967746293204910118),(1127,3481969),(1128,1008886589873487968),(1130,15237560107816880586802),(1131,5213128971853418820172990626537607),(1132,122105677222655503525879852),(1133,140754468872411),(1134,1657456611449176161),(1135,26296534901074886576562205),(1136,126038633730647414276530217),(1137,1153045214564819104),(1139,125908846542981),(1140,419247152002633912475140212974032112369668),(1144,96718751479049957876768785),(1145,419247152002633912475140212972383449022470),(1154,13245334269153927553118),(1155,8412544059460069523593),(1157,126035128867289459990233148),(1159,455612715245090991291784806532),(1160,828746454143139973),(1161,136354073264332),(1167,14905541226988472623148),(1170,2576128492272046993798201285656620),(1174,1148550411231920335),(1175,4612194980714175078429),(1177,111225344864158031679070225),(1180,75264524633086273017675908),(1181,7268841412844082880644),(1188,314470925933374897526839713823),(1194,15053034108739421585474),(1195,1116993323170717828),(1197,314473646385417427662821318694),(1200,67),(1201,7895895594564756512854),(1208,945894393560867997995703517246),(1211,1135030266232430748),(1213,1031423831812808851),(1214,711649014467035166),(1216,7932969247588931018888),(1219,1031448024357388493),(1220,689133764974657566),(1226,7895909108658213396501),(1229,314473646385417427662821318697),(1231,136901345706137),(1232,11806479192865823432752),(1233,108203546837467422882455593),(1234,9187564009137426866321),(1235,13208440776058035019846),(1236,11437373174605322534943),(1237,37783101282021518969380881),(1238,21103644603738430964414112925221240876),(1239,10957861432924002074662),(1240,140204713017569),(1241,106113812078644),(1242,4686035992508094652447),(1243,14020088513049668231213),(1244,963875878273024025),(1245,55617081744409742328144007),(1247,1139547607875887252),(1248,1720444884026351671),(1249,14020097521897922011165),(1250,7895967656007152246870),(1251,1148557009308385505),(1253,16644751385),(1254,77379554359468630516039833),(1255,1121476580557750358),(1256,6789122482486937550995),(1257,307042076661112988414421516332),(1258,93393320049403090404974596),(1259,5111731785462750681978394007748663),(1261,37783433336941040001228877),(1262,770029838001851637697752670233),(1263,4685968444011913281567),(1264,89619996655748),(1265,6004187518583481351833409825325064),(1269,14765236371),(1275,125908846616709),(1280,38387453448309597328900127),(1281,1080969473349263401),(1282,8264852992934283845665),(1283,1148541615004549255),(1284,75263934175143029258846365),(1285,932334193576419462),(1286,1013431426019033128),(1287,11806479192864413949969),(1288,9445746393866841890961),(1289,940931148534693700615275003949),(1290,136354543149262),(1291,314474553190408538990240464925),(1292,8855265901832176910352),(1293,824258248953725061),(1294,139103053660256),(1296,139104932864188),(1297,140754468700333),(1304,13208422760010325221414),(1309,1153060608466002139),(1310,16644890678),(1317,93998668456996079970009126),(1320,3456759802611396243640586916833859183545827332),(1322,126035128849273409461723177),(1323,2576175538829464527169595507990557),(1325,5030513005693466192156705556693137),(1327,11437553330685045284895),(1328,3456759802610970310560007358970267057571020804),(1329,37783212016539602115731488),(1330,38388006895683748747452445),(1331,11363757328498919055401),(1332,14647106643980540108804),(1333,131948912320599),(1334,869296994543542434),(1335,1144014365272825887),(1337,136349240836228),(1338,13134545706772720951337),(1339,138546787393623),(1340,2576128490155799620174094440783916),(1341,596755108134178589692453453983),(1347,125356473524356),(1356,963857185367072791),(1364,314474553411841525468658655257),(1370,131956428636247),(1376,6004316231099598000573751083728900),(1382,51177428023221085793878941840464576518),(1384,14905446623357811671084),(1385,4828269244114166900325524046922763820886802436),(1386,107598678076772488547999780),(1388,10920940888539839766533),(1390,138555176222807),(1394,123709756448921),(1395,968375085223272584),(1396,5030609548391438820982463312298004),(1397,9335169523751355654197),(1398,83572547723273),(1399,1720444885033271358),(1400,15237582630762551107615),(1401,100617461989529),(1402,14020390286112150470763),(1403,2353039321721917269672125079879748),(1404,7895918079570027421713),(1405,3383607),(1406,14093884498192760234015),(1407,3416445),(1408,421971238626495623837783361260723659489286),(1409,14093884496544566927422),(1410,9445818456959444811983),(1411,72846562295392469364818062),(1412,77380107905922524633079953),(1413,9150274186628532019249),(1414,1022570511271587882051303555076),(1415,1396149973036736534),(1416,11437373172956055117855),(1417,3383679),(1418,3137917),(1419,314474553190408551085338230815),(1420,77380587377133459179020441),(1421,3121521),(1422,2576175539736601708340871393149008),(1423,11363757328498918924313),(1424,101715093749800),(1425,9408924968811085684889),(1426,1157562001754161216),(1427,8301863582922177691784),(1428,7121271962204766388360),(1429,14020088509750731038780),(1430,7121204408210355830920),(1431,14765432985),(1432,1116981224716894238),(1433,1153054010859167904),(1434,3121473),(1435,869283249036984350),(1436,16711139400),(1437,16644833367),(1438,1153060609002873052),(1439,38388006850631809420746777),(1440,455608181404255965171851526174),(1441,9187564039927376380049),(1442,9408960997608909955229),(1443,1148541614803132575),(1444,101715093651496),(1445,99517145047193),(1446,756688860037316636),(1447,101709120864280),(1448,15237582613717973393446),(1449,14093884496543291547703),(1450,111225344864159680946511889),(1451,14020097521898996146268),(1452,123157516836918),(1453,869283249036443676),(1454,9445746393866707402911),(1455,2629943),(1456,833251703238492188),(1457,9408852908469007163545),(1458,9335174030110768922792),(1459,869298643609600052),(1460,11363487112520941248532),(1461,125351037165593),(1462,11363464595622852853780),(1463,16711139414),(1464,756688860037414952),(1465,14130714927699797540944),(1466,89464532510089730620424200),(1467,136349710721076),(1468,139654687866905),(1469,262470492037476332793191841836),(1470,963862685744177192),(1471,117659019255848),(1472,896315842521899142),(1473,1153060607593291957),(1474,1148554809277931677),(1475,855784545856987271),(1476,13208364209366677250121),(1477,16979828883),(1478,3416373),(1479,101716168220726),(1480,5152356030023180206816579912515638),(1481,9187491980684071280797),(1482,72846082454832482526281868),(1483,7895931627206777421888),(1484,725165861937872960),(1485,725163659088871452),(1486,70124818818631641123307656),(1487,16912449632),(1488,1153045214363123871),(1489,37781330218940160975044630),(1490,3383655),(1491,3948067158065498464297),(1492,1720444883154198590),(1493,123708212748441),(1494,945894393560867997995703713862),(1495,140204712927420),(1496,9445881507353287975065),(1497,1008908031625003048),(1498,77380587521267341570089105),(1499,14093884491595489198127),(1500,2064508),(1501,1400655222401368096),(1502,3121461),(1503,37783433305389451108917273),(1504,1080948033208762500),(1505,11400650854583918886972),(1506,59847953106111429574983815),(1507,108203030288100962167283753),(1508,14020520895449146540148),(1509,2576175539735826751410799137669158),(1510,38388006895667805359087654),(1511,1121498015665127448),(1512,11437553318590417354790),(1513,9334903781686459678748),(1514,38385793119740276106379296),(1515,97020983006032652906577982),(1516,30575489467444639920810319109345845284),(1517,6789163015433608175749),(1518,2109551357672841624852033526038545),(1519,123155503644759),(1520,1139547611097506012),(1521,6789217058628868120709),(1522,38387896201690914952200230),(1523,8301904129062719357064),(1524,131947905556497),(1525,8301863588419735814289),(1526,1139514621721690274),(1527,10957874947021486030896),(1528,3651220004337564696208417439096887),(1529,11363716799950899028004),(1530,15385147574505182167100),(1531,7708197100478522779962657584095268),(1532,11806488200064608370720),(1533,1396149973036736550),(1534,11437553318590417379366),(1535,7121267459154894831764),(1536,14020097521899197399100),(1537,38388006895662307465281567),(1538,11437373174605322436639),(1539,75264524470949538398707865),(1540,15100977309),(1541,8855464076159572877366),(1542,8194355942810861777645007886712854),(1543,37781330218939061262123040),(1544,287221736446443471758726266900),(1545,96718751551107551914565649),(1546,4611978784842451255318),(1547,309521886338974364513270726688),(1548,37783433354935644281241632),(1549,114852565098911132782436397),(1550,1139542662220816518),(1551,38385793119740276307705888),(1552,1153058405080047668),(1553,77378373754336014710857885),(1554,15975348768584749072392),(1555,3547447),(1556,14362091545),(1557,3547445),(1558,1144031963700273247),(1559,108203546837467972772839462),(1560,9298023796647515365416),(1561,106115490029721),(1562,633898145016036472503902929055),(1563,77378373745326614956466321),(1564,38385793119740276307787798),(1565,623986464415239727803475075113),(1566,101167217844357),(1567,127558718234757),(1568,79172421296209),(1569,101167217844371),(1570,14610330271413866733609),(1571,2576153250165031468994611160285204),(1572,19275712700806748665472476677243322387),(1573,7895855029175781105673),(1574,11806479192865823260701),(1575,11437274089914821238809),(1576,9187442420738211446838),(1577,11437445226701668032534),(1578,1212509),(1579,761877),(1580,11437553313092724842521),(1581,314474553190408551085203972127),(1582,314474552304843223513463832608),(1583,75262421497074844980879473),(1584,19647332235249081842450464),(1585,62870636653085369849487502),(1586,136904230830166),(1587,89464237222577360865640473),(1588,716158662482231443),(1589,389300641935232441916208542080267184160785),(1590,1153058409375146137),(1591,828750302635278357),(1592,828746454143238177),(1593,2576153250165031459983562138394644),(1594,38388006895662307666608159),(1595,14020088513050473570349),(1596,96718234826099057001496593),(1597,314474553079800153585719427120),(1598,287228385538451353318900097044),(1599,1445689568937689110),(1600,19647332212727234408218646),(1601,8302025743298779676831),(1602,1144051203006079001),(1603,14765162565),(1604,3002106140506260349597222644973585),(1605,8302025743298712887456),(1606,139104396017889),(1607,11437553330685045162015),(1608,11806208975238309601309),(1609,1153060608935755996),(1610,1720444884026613847),(1611,89464679944432381115809817),(1612,633883637795502616463772221585),(1613,16980385988),(1614,14020088505352482988085),(1615,14093884496544566927454),(1616,111225787599531549271793705),(1617,633893309312739995191319216287),(1618,9445818456959444705440),(1619,13171538285660035973180),(1620,139654620749947),(1621,11363757335096324431892),(1622,14020088505352482889757),(1623,1139516821281816738),(1624,725163654659670032),(1625,2576128491667288936085707345477676),(1626,314470321470415540720478142508),(1627,75264192524137296929931288),(1628,172884213875445638383925584918761343156265),(1629,12618018854463328534550),(1630,828754151395762311),(1631,38388006967746293205008422),(1632,117660629598233),(1633,14093884498192089145375),(1634,128150822743997068924469279),(1635,19647258425752038678978582),(1636,314474553079606474609265123348),(1637,11363649245956488470569),(1638,85767745667097),(1639,101167217803417),(1640,6789217054778697719869),(1641,596749970605233053198351302801),(1642,131948912238617),(1643,9445818456958974943392),(1644,7896071240446439505981),(1645,9445746396066401747101),(1646,287228385649131817761157406740),(1647,1153045214429585441),(1648,689119468974743604),(1649,828750302635278469),(1650,1080943082923106385),(1651,101165808427141),(1652,10537312308),(1653,2576175538829833561149505236582446),(1654,103366442524825),(1655,11363433064927097757716),(1656,314470925933343368481358725158),(1657,140754468741308),(1658,139103321989308),(1659,633883637721715641268445642897),(1660,139104328851662),(1661,9187491964736656031892),(1662,1153060609002873020),(1663,1080981565830127687),(1664,13154820249),(1665,1121502417604321305),(1666,14130777947854319378457),(1667,136896714440768),(1668,3166850113202627131669033295454382120826470417),(1669,5192774759006483017719016221106277),(1670,77380144655275690485457056),(1671,131955422773392),(1672,9372026932528314458153),(1673,8855256897381701705751),(1674,89464680079549715785760804),(1675,314474553190408551085539557407),(1676,1031425481885515909),(1677,1416267480067752096550160367624577235917570077),(1679,2576145825245948775514051426123793),(1681,963870386419851397),(1682,711647912471830561),(1686,96718751334932020552007711),(1687,11843278096073809510436),(1688,1121528813736173752),(1689,8855121781692070961176),(1691,16643711001),(1692,1080943080238358569),(1693,125358956986516),(1694,131956831232041),(1695,12987503176741796053024),(1696,1153058409174016169),(1697,16980385940),(1698,1153045214429700129),(1699,140754468479133),(1701,314474552120375782775898505247),(1703,1720444885033402430),(1704,14093884498192089227295),(1705,9297978754048064987190),(1706,9298194926832661831741),(1707,1134992872836702269),(1708,139103321890969),(1709,14093884498192089202719),(1710,16643792921),(1711,103366442524805),(1712,72846082459332233862955144),(1713,6383334645262242160775),(1714,2150190453584585897409895756611588),(1715,14647012062339038109700),(1716,136902083084342),(1717,1445725307562344510),(1718,3456759802610970293228846808983953707041439748),(1719,11806425149670160670752),(1721,108202919607636518030991401),(1723,968373436358566035),(1724,11806488200064943775769),(1725,828761848916754589),(1726,1396149973036507155),(1727,1117018059497611305),(1729,125909182554260),(1730,108202698242201285109932073),(1731,14093884489946423025695),(1732,1396180210076278806),(1733,77378373727300121617735825),(1734,16980025501),(1735,14765432965),(1736,1117015317564457119),(1738,139103523578060),(1739,17046683745),(1740,13577871053491706593360),(1741,981897982155882520),(1742,869283245211238424),(1743,255046176679795866753950859272),(1745,9371765736939972976680),(1746,16644497494),(1747,107599010140684363347304516),(1748,869283249036984348),(1749,14020097521898996146236),(1751,2109551357672841570808838131785745),(1754,16643792950),(1755,16710942774),(1756,7010591510957722427527),(1758,35365138975855109248172054),(1759,136903559659574),(1760,108312969494662),(1761,111225344855152482161532969),(1762,12987174413968998006816),(1763,89464348029139843910148101),(1764,118207567093831),(1765,314470925933343350887830331423),(1766,11437229051169768464409),(1768,72845418376549429549342860),(1769,2271899778577775274351287710793772),(1770,981902380337037398),(1771,11843278096073809510408),(1772,257511175503540295367743766536),(1775,9150553446643297149060),(1776,15237582613718174720022),(1777,31133566412661804285370376),(1778,139104865722574),(1779,38387711734251827593969696),(1780,14698127508),(1782,15302033540),(1783,15302303891),(1784,314474553190408538990576066592),(1786,1035947774888738918),(1787,2941239),(1788,1616826354777866278),(1791,11474018942780788867080),(1792,6510264345),(1793,3914965622816431377181330203943047),(1794,77378373727310561138688016),(1796,86441664369572614550798343),(1798,69519950026403262925840521),(1799,255035295425001063863829135382),(1800,2109625634075198725154377962881032),(1802,981897982156013608),(1803,1720444885033402462),(1805,72845455265533977341075596),(1807,117654254436377),(1809,114859316620751259287593005),(1811,107599010100150317097787465),(1812,130307430326404),(1813,11437445232199360462895),(1816,7674638256168252850309),(1817,1117012568382750917),(1818,14020088513050138124341),(1819,1121528813937238200),(1820,106389051217826614702506001),(1821,828750302635163781),(1824,828750302635278483),(1825,6198822165229935296552),(1826,1139543212715417820),(1827,139103322013844),(1828,126457663250569),(1829,107598678058758090038738980),(1832,828749752879423623),(1833,14093884491596093440062),(1834,115457101755155197662339103),(1835,314474552821352054828417941533),(1836,11437373174605322559519),(1837,828750302635262087),(1839,14905446628856040898589),(1842,136900472651816),(1843,14093884496544566591535),(1844,13577600837514064396392),(1845,9187235223271327522856),(1846,314473646385435442613838397520),(1848,1035925232349929606),(1850,107598678099293235598630948),(1852,111225861386506744799698991),(1853,4612194980714980483113),(1854,4828269244114166887945519191159154856819834884),(1855,1802373),(1856,9187491980684071280793),(1857,314474552489265612859512143894),(1858,13154590867),(1861,15100780692),(1863,11363757332347545362452),(1864,8301863596116719902868),(1865,14130701413602044723238),(1866,70124818773587398310961287),(1867,1116980129031184516),(1868,1117016417277452433),(1869,999917328669073543),(1870,114852638899398225093468189),(1871,15369142405),(1872,77379554422519023688474774),(1873,7121271962204766388372),(1875,1679508),(1877,8855265905133464199280),(1878,7121204408210355830932),(1879,14093884498192558989367),(1880,11806353092075787255839),(1882,1117016417612955807),(1883,631425893449098665299302154399),(1884,232751467765222564116929134614),(1885,16980385925),(1886,1116985626589282441),(1887,1121523865665151129),(1888,16979828889),(1889,1139543212245655772),(1890,129660762420795607546544150),(1891,139104932602013),(1892,59546385738499674921386056),(1894,716156463525953590),(1895,1139543212447015076),(1896,8301863588420138508423),(1897,1121528813937500344),(1898,9445881507354093281437),(1901,93091900318791571029073940),(1902,14093884498193632993367),(1903,14698111124),(1904,11806208975238779346969),(1905,15100780697),(1907,968373436022988947),(1909,124523528879920601868279825),(1910,1873531533537984534),(1911,36391186522030295863961056291794813060),(1912,1153061706366836926),(1913,15101288596),(1914,14765662413),(1915,127558717644837),(1916,9445746397715199697049),(1917,11437553318590417354774),(1918,11437553318590417379350),(1919,93696436884977388666396697),(1920,1139547611097530552),(1921,1139547611097014425),(1922,108203030288100962167349295),(1926,14093884496541143916583),(1927,64684800195310100008870021),(1928,1148554259522642124),(1929,136905304817776),(1931,1013430326641557663),(1932,108203546837467422882717769),(1933,4828269243116819972885765104543256983550181382),(1934,9371662145907978174590),(1935,314473646274736963223181254703),(1936,574473698252265855907775185030),(1937,9150670551779823460556),(1938,2576175539736011340463570250334263),(1940,1121528813467279513),(1941,15348154995619142377510),(1944,657599221734236185),(1945,111225344864159682556985361),(1946,9335169524312118608078),(1947,279807093712908628154984661040),(1949,1139547060267884750),(1950,7084265880767993774144),(1951,15200626083974951534672),(1952,21103786607833687818708173732050165766),(1953,68010121075103512023670824),(1955,1121528814003601508),(1956,9187527987483609169974),(1957,589388335463103144206827516688267554750470),(1958,8301791526421677801502),(1959,1117024664284897353),(1960,124826276857169123925016614),(1962,77380144848956864553672879),(1963,38386863053417298511839264),(1964,15237582629113283747895),(1965,1085497268072390820),(1966,9445818456959310487711),(1967,9187302795410767290504),(1968,314470925933343354736255344681),(1970,7084410015749225414812),(1971,89464347903039054343880711),(1972,314471831225602389870454898708),(1973,9150274191577006022788),(1974,139100570427549),(1975,139104932864184),(1978,314470925933311831188131192863),(1979,1153045214363574432),(1981,1029997548557217048855180664870),(1982,8302025738897511932049),(1983,5903647236803349586053),(1984,7261417109033268289162141384499241),(1985,9334881263145949872276),(1986,9445872500154771439775),(1987,11437661439067005837365),(1988,83569393983512),(1990,1139532215585407016),(1994,105558955261977),(1995,100061397041177),(1997,16644243543),(1998,15503392855),(1999,8117414157133615865989),(2000,67103020796430335752716433),(2002,15033884768),(2003,111225344864161882050240585),(2004,125358352932996),(2006,12282167320),(2007,15033098265),(2009,125908712800453),(2010,4219219100147745516543516301467790),(2011,11437553313092724973609),(2012,756683909819277361),(2013,1008890439170834528),(2014,62870046294216368882516103),(2015,419245490366227133614272204014627229769734),(2016,1022569606016082725675769102377),(2018,16980336836),(2019,1080948033208762480),(2020,93997782959210404992327709),(2022,130306893521044),(2023,1139543211976958105),(2025,9408852908468268966041),(2026,1139536614907396302),(2027,9445746396615620960409),(2028,141304224686144),(2029,6641530511650326749316),(2031,108505778175259344835493919),(2033,215421213909605466986906886161),(2035,126450683011097),(2036,131956831748201),(2037,1080990367291875392),(2038,77380144848943670346965168),(2039,9445818456958437687455),(2041,9335137974922786513058),(2042,11806488200064071442464),(2043,4219253766397522424581977686638737),(2044,515044718533180521813973803150),(2045,15101100189),(2046,108203030288100962368938063),(2047,136897653973017),(2048,55616491349508640773226512),(2049,14093884491596093415511),(2051,881448370804924729788666781701),(2052,83569729527832),(2053,1035947775090065607),(2054,1143996227424518168),(2055,15237582609869884022815),(2056,124826276857168574034927678),(2057,21104029996757999467943174895263260718),(2058,105559626539072),(2059,9334921801041160978591),(2061,4685909879623765975069),(2062,4686035998006323879967),(2063,314474553079777614144354091049),(2064,7464481374806913532116191987441712),(2065,172881887584468717800025651669693069017118),(2067,255046176679795871702692831273),(2068,11806425149670160539665),(2069,108202919607636518232317959),(2070,126457864577158),(2072,118207298977924),(2073,1144037459110846537),(2075,139646433157145),(2076,77380624486820780614983845),(2077,139654687866934),(2078,93695551441256352915464217),(2080,7637744768020833730696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd60fd878d07e9 0x30ac45288ef17ed 0xf443888357104a 0x33261e88cc897ef) (w 0x1c4460b8ef7181d 0x10445d14c0f87a2 0x1b2c5b98e669a3b 0x15d45484d21883e)) (q (w 0x34a62b88a7e9a4f 0x188411285e10b65 0x1e3c6a04d2b8f92 0xe761ce80009a6b) (w 0x231c6a4cb151b55 0x30040cc83589a9b 0xf5c38883451cae 0x302660480009ae3))) (q (q (w 0x342a6bac7311831 0x192a6c0c78f0436 0xc74696464b9626 0x364e2cf854c9a5b) (w 0x27aa0d1c7810345 0x10842354da18b5e 0x104c5d1446b98b2 0xd142098c109747)) (q (w 0x36c62518f409b5b 0x34526d9c1e10c15 0x1c544ff4d1584c6 0x373e1098b429b77) (w 0x25c647e88b312e1 0x21f8c3f10001 0x40e43204ddb8732 0x230e38b867d1186)))) (q (q (q (w 0x1b74011871916f9 0x2cf42a94b7d93e2 0x2df41cc878d0b5a 0x201c7f78e149bbb) (w 0x11044bf8f4d1742 0x335c4038e149bd7 0x25644f7821519b6 0x20b45c68b1f0ae6)) (q (w 0x37744fe8deb18b2 0xe644f28001068a 0x1e34220838d169e 0x1c544ff86dd0046) (w 0x39c63e438d96fa 0x339c0008ded07ba 0x25642b98931091e 0x8c21082250b5e))) (q (q (w 0x27bc38a89ff0dba 0x37ac38d89e50e32 0x34c44f9870f0f1a 0x2df41c68f6f13fa) (w 0x189c73f814e8733 0x34c43c68399141a 0x24c21c6cb7d071a 0xe3410d83998ae6)) (q (w 0x1b74011871913de 0x23c3f2438d96fa 0x14e42a2835116fb 0x336e3108625141a) (w 0x28346eecfb30a99 0x17b42d78cda9bd7 0x24c46738deb044a 0x2e8439786870ae6))))) (q (q (q (q (w 0x1e3c1c689f90e2e 0x15cc5a74cdb8412 0x39942208cdb1bd7 0x140c2b44cdb93da) (w 0x140e3fb87b111fa 0x140c4fe8deb1edd 0x27d424e812f0bae 0x27fc73284210e2e)) (q (w 0x25fc1c689f90882 0x27b438d89e519b6 0xfbc1b1438d8e2a 0x309c5fd424d849a) (w 0x1ec667680008a07 0x2dfa66dc6571b4d 0xe344f88ced8e32 0x34166828d86871b))) (q (q (w 0x26d3c13f1d45 0x1df41714d5f9abe 0x2d1c77885a29bd7 0x17bc10a877d0c4a) (w 0xe344fd4435886a 0x11dc7f98472968f 0x1a8415c86329be7 0x37ee6f48f428573)) (q (w 0x16bc08484910c3e 0x24244ac89311756 0x7440ef81d703ba 0x1c644fd490993e2) (w 0x30c459f89ef1bfb 0x47c5d18001022a 0x36b208ac4410e7a 0x24c45b8871107a2)))) (q (q (q (w 0x24c208ac0e7022a 0x4540ee81d7169a 0x4545a389e6822b 0x33a208ac9fb1b76) (w 0x279c39e8c3107a2 0x27e47358794967f 0x14f42704b4793fe 0x2d3638d89e489c3)) (q (w 0x1c443d74115822a 0x2dc60ff8f7e8f5f 0x123e0008773091d 0x5cc0b687bb1c85) (w 0x4342494ba39692 0xe5e1cb80008927 0x2619cc330001 0xe7c00042438486))) (q (q (w 0x1af635e8000873f 0x21b1c3630001 0x92c000436786ce 0xe261c480008497) (w 0x21f1c3e30001 0xda400043ef87de 0xdae1b5800086d3 0x208cc34f0231)) (q (w 0x40c00041118222 0x42e08580008207 0x21b0c3610001 0xe540004117822e) (w 0xe6e1cd8000872b 0x2123c2470001 0xe1c0004385870a 0x101e1a78406870f)))))) (q (q (q (q (q (w 0x21f4c3e90001 0x92400043eb87d6 0x93e12780008493 0xeaa1d4c34f0751) (w 0xd3c12843ab869e 0x9661a7825884a3 0x21ffc3ff0001 0x1d6c0004b2f965e)) (q (w 0x1ee63dc80008eb7 0x2686cd0d0001 0x2fb40004d019a02 0x346668c800097db) (w 0x264ccc990001 0x35dc0004d8d9b1a 0x241e48380009aef 0x241fc83f0001))) (q (q (w 0x35ec0004def9bde 0xbfe17f80009af7 0x2702ce050001 0x2e0c00043fb87f6) (w 0x381e77380009707 0x24dfc9bf0001 0x30f40004d599ab2 0x333e6678000987b)) (q (w 0x24bdc97b0001 0xa2c000499f933e 0x2f8e5f180008517 0x2621cc430001) (w 0x21dc0004b819702 0xe0e1c1800090ef 0x2d92705cf6d0001 0x18e40004b65869e)))) (q (q (q (w 0x384e1a78f648c73 0x154a70acf830001 0x19140004553869e 0x334666880008c8b) (w 0x261fcc3f0001 0xd3c49c4a7b94f6 0x2d2e5a580009273 0x270cc34f1fb5)) (q (w 0xd3c5f84a87950e 0x2bd61a78af497e3 0x21fec3fd0001 0xd3c00740ff81fe) (w 0x2b965728000801f 0x2504ca090001 0x2bcc0004a1b9436 0xac6158800095e7))) (q (q (w 0x207dc0fb0001 0xd3c52d42fb85f6 0x57e0af800094b7 0x19c2187c30f0001) (w 0x22ec0004671869e 0x135626a80009177 0x230a6c7cd8f0001 0x934000434f869e)) (q (w 0x9360978d1c8003 0x176a461c78f0c49 0x3f44e24d1d8a0a 0x147c17489169c3b) (w 0x350431387c913de 0x1c5c54a86c30f1e 0x1f2670f8a9085d3 0x3edc3ee4e1f8b5a))))) (q (q (q (q (w 0x1e923eec34506ee 0x359c3d081590326 0x1ec64b902b188a 0x1b0c326870714fa) (w 0x8d41d98a9b0cbe 0x98c1a28a59152e 0xe8c4f7844118a2 0x376c1e38717152a)) (q (w 0x20c44578805105a 0x30ba0c9c8330fb2 0xd6c04886fb0cbe 0x2a5413181930a26) (w 0xd143358a930e2e 0x27bc6ed844118a2 0x20c445788050746 0x1b0c4d782848327))) (q (q (w 0xecc54d47a58cbe 0x1c41ad86fb0f4a 0x1c5c54a8263046a 0xd143358a9316de) (w 0x27bc6ed844118a2 0x64c3ee43b38746 0x98c52c8a97078e 0x2dbc6778717152a)) (q (w 0x27bc6ed844118a2 0x1f720c9c3b30746 0xa0c142831100e2 0x20142898a7c8767) (w 0x106c58043c7904a 0x64e1df8192935f 0x1b0c32686fb06b2 0x387c59e8a9b0cbe)))) (q (q (q (w 0x2a4c7638967132a 0x20c44ee8b8d115e 0x376c1a28153105a 0x27bc2208c5104c6) (w 0x1e0c38b8a950746 0x64c1aa49dd96de 0x54c7638967132a 0x2dbc5fd841b1602)) (q (w 0x48c52c8a97023a 0x376c1a289dd06ee 0x2a541d189ef04c6 0x64e2208c510e2e) (w 0x144c048865f0765 0x2c040c98825100a 0xddc20d811d0246 0x2a5c5b789dd17f6))) (q (q (w 0x98c6ed834514b2 0xe8c4f7844118a2 0x27ba0c9c717152a 0x1c5c54a83a3078e) (w 0x2dba1d9c44118a2 0x47409183b3135e 0x207c57d8bfb06ee 0x376c1a28a59152e)) (q (w 0x27bc2208c5104c6 0xece38b8a950746 0x106c1ad80f31ad9 0xd145fd8fb7135e) (w 0x48e091811d04c6 0xf1e1ac8c570e8d 0x190423a869b077e 0x144c143822f0602))))))) (q (q (q (q (q (q (w 0x20b44188aff100a 0x2dbc11487310246 0x26f454b867d0e2a 0x299c388826314b2) (w 0x2a543308a9b0f1a 0x27bc048807b0e2e 0x259c54c81fb0746 0x64c54f83b3163e)) (q (w 0x11046288ddb068a 0x1f7c7e087fe8247 0x98c549804f18ce 0x27bc1a28a670e22) (w 0xf1e38883c68453 0x2d0c2148af9122d 0x74454884750b5e 0xefc1a981590aea))) (q (q (w 0x1cc434d86b1078e 0x259c4de8b6f0c82 0x2a6c33e878d163e 0x144c117882d15fe) (w 0x20c440282870602 0x20cc3ec866100f6 0x48c131834506ee 0x64c54f83b30452)) (q (w 0x1c5c54a844118a2 0xe8c4f780911bb6 0x17044638aa08247 0x1e3c2d78b931a56) (w 0x245c10885751522 0x2c7c4b38c970636 0x1b740c98a9f0766 0x23f441888050246)))) (q (q (q (w 0x376c1a28377184e 0x27bc2208c5104c6 0x29f438b8a950746 0x259c2d78d268423) (w 0x64c54f83b3163e 0x11046288ddb068a 0x2a8417480128453 0x178c21a82250b82)) (q (w 0x15d4548878f1726 0x8a44f589f7113a 0x84454c81fb14fa 0x2a7c1d98b1f12ce) (w 0x31446ed83450326 0x48c32f86dd0882 0xe8c4f78717152a 0x3ce07986be8453))) (q (q (w 0x1b1c1a182291525 0x2a5c6b38c45101e 0x2a540918a6714b2 0xe8c4f780f30e2e) (w 0x64c54f87110fbe 0x31446ed83450766 0x13a091c2110882 0x376c1d181230452)) (q (w 0x11ec16584ac8247 0x64e321864109e6 0x120c53e8301192d 0x20c440281930e52) (w 0x102420d81fb0fba 0x11ac4b382bf131a 0x2a5c39e8b1f0e62 0xd140918a59137a))))) (q (q (q (q (w 0x8d4118822f04c6 0x197c36e827b009e 0x1c5c54a8b6f0d86 0x2fec20d87dc8327) (w 0xd620fdc2350462 0x8461df83f9132a 0x197c1318409057d 0x8a638b8a950d86)) (q (w 0x1a6c1148e6908e1 0x1bec38082110ea2 0x20c445788cf0c9a 0x64c54f878303f6) (w 0x296454b8b6f0d86 0x98c1a2812302a6 0x64e38b8a950cbe 0x64c54d878d10ad))) (q (q (w 0x64e13d8123009e 0x2a7c108cb651525 0x259c4ca8b1f0cd6 0x2bec6e6898d07ea) (w 0x2a6c04885130ffe 0xd140918153137a 0x1c5c54a826304f6 0x312c3d242298326)) (q (w 0x26341df86fb186e 0x2654682835506b6 0x26f45b78d470d86 0x2a54131834502a6) (w 0x2a443c182290e2e 0xb2e0c981231ede 0x203c402806b0f41 0x1cc43ee85931062)))) (q (q (q (w 0x296454b87771542 0x1ae38b8a9504c6 0xafc4c684091845 0x2dbc361873108d6) (w 0x259c1df80eb00d6 0x1f7c079835706b6 0x2a7c3888b1f14ce 0x64c114865f0596)) (q (w 0x48c38b8a9504c6 0x3dbc3e4406b868a 0x48c7b78d2681d7 0x20140fd851281e7) (w 0x64e40f882515f6 0x296454b826300d6 0x38da114c717152a 0x8a44f786830246))) (q (q (w 0xb2e54d809116de 0x26f41af878f0f91 0x1cc45df42e98246 0x8a46a089ee8687) (w 0x8246858a9314fa 0x1c5c54a846b131a 0x8a61658b6f0246 0x48c1148f6f153d)) (q (w 0xc440388d6c8453 0x27041418285023a 0x20140c181fb06ee 0x209457d8ba51626) (w 0x98c035865f103e 0x1b0c1a28a59152e 0x2dbc38b8a950596 0x2a7c0798a7c80e3)))))) (q (q (q (q (q (w 0x27bc17489670686 0xd14682898d00e2 0x1c5c54a82cb0d86 0x1e3c114407196de) (w 0x2492038c0711522 0x3ce36188c71382 0x170428f8b731ca5 0x47636186210c4e)) (q (w 0x36b44b386f9047d 0x1a6c08e81d1035a 0x288407383bf0e9e 0x16b420986c31a86) (w 0x272c520880b153e 0x272c3c08a910cba 0x29044058a9f1522 0x3f465e889c823b))) (q (q (w 0xe2c0a28bff0702 0x7ee38d8a9c8307 0x6da141cd6f13f5 0xbdc06942cb9086) (w 0xba63dc821305de 0x15220c5c5850315 0x3772177c417063a 0xbde26484c5142a)) (q (w 0x15d44a68fb31a01 0x131417b8aad14ca 0x2bfc6d58ab90992 0x361217bcaef11ea) (w 0x17147a84343974a 0x9847b387a686a7 0xd7e6ff8c5884c3 0xece2c184ed1225)))) (q (q (q (w 0xf1e2ca88951385 0x3bc221ac26318b9 0x288c35b89131c26 0x2ebc4d8870b0c3a) (w 0x43447344758ee2 0x2c4c5a98a3c89db 0x15f42bf84511082 0x2ba2289cae3079e)) (q (w 0x113442087cb032a 0x1a5c48f8739068e 0x1c4c5388acf1022 0x144c35084e5079e) (w 0x2bfc386451395c6 0x272a2bfc711171a 0x178e57185858e3e 0x176a01fc03f19b5))) (q (q (w 0x4b22edc5970afa 0x163c811464d862e 0xdcc3848d848d7f 0xe6c1b5470d974a) (w 0xe940b647398216 0x3aec0d48c9a8e8f 0x8645f1405180a2 0x5c407c89628353)) (q (w 0x8c45ba47a182da 0xa8470682988f4b 0x3bf41d883e08f93 0x104c4258c270896) (w 0xd141e781e88763 0x7a4382823e87c3 0x1e0c54f47cb8826 0x48c1d2893e8fbb))))) (q (q (q (q (w 0x144620985108247 0x1e043c58c3b1535 0x215e1318bcc8fbf 0x225654e89ef1b7e) (w 0x239e54a87171539 0x1c5454e4895912a 0xa2c4e28be6923f 0x24961cb810f12f6)) (q (w 0x2cba4b1cc331481 0x14544c449958b16 0x85c3a38be3028a 0x396c4874515872e) (w 0x14b428a849508d2 0x1e3c3c68a911536 0x265454e8d011842 0x2a844928397021e))) (q (q (w 0x2a7c1f88967123e 0x29044b18a7d0586 0x243e7b08a9a8a2b 0x11f46a0867d13de) (w 0x289c54f84210f06 0x30b4492c71b078e 0x1c5c38a8a951542 0x259c48b852f153a)) (q (w 0x8345cb8217131a 0x290472d81d10402 0x24924caca7d0a2a 0x30b44b389170a5e) (w 0x8345cb8217131a 0x2a5428a81d10402 0x290438a8aa10e2e 0x146c3ee8d40924b)))) (q (q (q (w 0x1f7606181e1011e 0x31d454f8b65121d 0x1c5c54a89ef04c6 0x1f72487c5cb0842) (w 0x22c3c6891717d2 0x27ba3eec90f1a82 0x1a043988a9b1336 0x32dc1938d310caa)) (q (w 0x289c21087dd1522 0x1d1c0b981451312 0x1c5454a8aa1124a 0x29f40a98a410e2e) (w 0x14544ca854f0b16 0x30d20a2ce9f153a 0x1d1e3c38df3202e 0x38ea3c3c39f06cd))) (q (q (w 0x18045208b970246 0x243e34086428fbb 0x5cc0b782030995 0x24961d3810d0997) (w 0xf444b38757153d 0x332c3abc3bf079e 0x1f7c45389d50d36 0x132c1c9839f144e)) (q (w 0x110400d8717152a 0x132e49289ef0fba 0x132e2658e9f1525 0x132a3eec7151541) (w 0xc401644cb821a 0x29d2018c4cb005b 0x201445282850042 0x1d5c665882513aa)))))))) (q (q (q (q (q (q (q (w 0x196c13188a70d36 0x27bc02787df1b7e 0x11045498717152a 0x2a6c4058b6e8043) (w 0x289c38b8a951e52 0x841d383270e36 0xc45434021953a 0x8654e80210997)) (q (w 0x22223abcd490fed 0x1c4c4f7801d10d2 0x2a6c6c083268fbf 0x2a5426587df1e52) (w 0x48c5cb8a930e2e 0x19540fd8a270f1e 0x18040108a41196e 0x2a745b78a9d02a6))) (q (q (w 0x1b9428f88c28043 0x202441c88d30b82 0x2c9c03482870ffe 0x11dc4c689890602) (w 0x1cc415f84090842 0x1e3c091821b0062 0x98c0a98cb70caa 0x27bc30081fb144e)) (q (w 0xc9c38b8a950d86 0x1c546988aa11536 0xc654e80210246 0xafc38281891461) (w 0x2a8436181898826 0x34c438a8a9b1a7a 0x2a5438d8a2704c6 0x22bc51844cb8e2e)))) (q (q (q (w 0x1b0c3efc831057e 0x2dbc434c41317fa 0x98c5b28a9b0cbe 0x249638b8a9513de) (w 0x2f545f2858b1a89 0x1f7420987311796 0x249454f83d10e22 0x98c265839f068a)) (q (w 0x1c5c54a871b144e 0xafa265ca4113de 0x36fc492c2630826 0x2a6c398865f0d86) (w 0x1dd43c58a9f1542 0xc452084cb0f02 0x8438b8a9513de 0x27143ad4031953a))) (q (q (w 0x2a7c40584cb92f6 0x1cbc5138a410f02 0x1c6c54d8aa1196e 0x3ca41d387150d02) (w 0x54c30080210062 0x8654e8717152a 0x96c0fa89a5122d 0x2a441a28bcd181e)) (q (w 0x1a0c39884130042 0x1cf454e84cb153a 0xe9c61e8a868063 0x1d6401087990062) (w 0x132e54e8a410e7a 0x7dc0848bdb1bd9 0x132c80e89d7131a 0x8454887990062))))) (q (q (q (q (w 0x1cf45208a9d074e 0x1a0c63640318eb2 0x1c5c54a880b1536 0x1cec3c344cb953a) (w 0x25ee0878c6d0eb7 0x290454e80310996 0x2272018ca9d16de 0x39443f28173021a)) (q (w 0x12e2265c08b03fe 0x1e8225cc31d03ea 0x259c1d8820b0236 0x10c80d88fd079a) (w 0x132c4c681e31caa 0x21a413384b9122e 0x104c0108a91152e 0xe9c38a8aa10d86))) (q (q (w 0x2a7c7818a9b0cba 0x10e54e8717152a 0x348c4dd82491bd9 0x5bc265832302a2) (w 0xec60878c43138a 0x91c6c7874b0e71 0xec410f81bb1312 0x38544e2817302de)) (q (w 0x382c087897b1886 0x290401089bd0086 0xc454f83a706da 0x2a746df8a7d153a) (w 0x76469f874e8063 0x2c6437089670d36 0x23ec18088cf112e 0x14b4729806511f2)))) (q (q (q (w 0x1c5c54a865d0d86 0x1c546168a7d074e 0x263421080211522 0x26f401887830446) (w 0x2a745b7871b144e 0x10c7818a9a8087 0xc21d8ca9d0087 0x11f21e6ca9d04ae)) (q (w 0xe9c6858a930d02 0x2a6c1d88a9f0062 0x2dbc38b8a95079a 0x38740b644b9953a) (w 0x2a7401883a7165a 0x27140d98f208997 0x132c09a89890276 0xc41d387170376))) (q (q (w 0x2a7425c87290e36 0x132e6918ce28367 0x3ec07c8a6512cd 0x5c40b68083138a) (w 0x78462a851a81f7 0x22c0ad89171882 0x108407d83cd1536 0x30b438d8a27131a)) (q (w 0xec454f87150366 0x2a4454e83a716de 0x784741415b8042 0xce41de891702ea) (w 0xa7c5ce845d08ce 0x56c3f2889d197a 0x108426580fb0236 0x1ca40d9898d185a)))))) (q (q (q (q (q (w 0x2a441d88a9f0972 0x2dbc01883a70042 0x2a7438d8a270e2a 0xbec2998a9a81f7) (w 0x10842ca8a650a36 0x56c0218a9e82b7 0x259c48b898d185a 0x74410682170402)) (q (w 0x2dbc38a8a2701f6 0x2a4454e80310e36 0x1abc1a740318042 0xac422a8fc91526) (w 0xc44f78717152a 0x192021ca9d0f06 0x197c36185330636 0x834021896681f7))) (q (q (w 0x23c45a8884082b7 0x3ec54d815b1482 0x98c3ac80211522 0x1c5c54a803113de) (w 0x1dfc61040fb953a 0x6f480d8a9b02b7 0x85c1058a4112ce 0x2a5421080fb122e)) (q (w 0xc44f78a9d0e2e 0x36fc0108a910b96 0x2a7454f8b6f153a 0x6ce1e88c6081f7) (w 0x182c29780231535 0x259c48b85950c22 0x74454e820d042e 0x23ec44b81bb185a)))) (q (q (q (w 0x3ec0fd8a2715fa 0x84548891f1542 0x245c1058cd883c3 0x78452088f11eae) (w 0x98c57e88fd1096 0x2a8461681fb144e 0x2a540dd80fb123e 0x845488a9d0e2e)) (q (w 0x3ee0e8803113de 0x1c54550812d1b7d 0x804520831703a2 0x2a7438b8a950cc2) (w 0x26340ff891700f2 0x29f401889ef01f6 0x7865b78a9c81f7 0x19ac53a80250089))) (q (q (w 0x22bc1088025868a 0x2a6c5c688a1100a 0x2ff4434882d1062 0x7ec513826303c2) (w 0x27bc54e8717152a 0x102c42940458062 0x207c57d8ba517f6 0x98c4538ccb0d52)) (q (w 0x2a7c44a8b6e8423 0xc40108a91008a 0x198453e4045953a 0x2a7438b8a95008a) (w 0x2a7a022c03113de 0x2a74022803102b6 0x3384548415b9536 0x1b5c2fc42b18042))))) (q (q (q (q (w 0xcac6e8853b0176 0x57c04782771baa 0xfa43dc85b90362 0x5b40b98e5b0ee6) (w 0x30843d88de90a9e 0xc40108717137a 0x15ec54e839f01f6 0x2a6a0d8ca9b008a)) (q (w 0x2a740188045091e 0x7ec21a8a2685f7 0x33640f782fb1542 0x1c5c54a81b112ce) (w 0x27bc0108a91153a 0x56c15884410062 0x78c640415b808a 0x259a0d8c11b1312))) (q (q (w 0x1a42bd8dd903de 0xe7c07d817102da 0x84548865f008a 0x27bc131815b0632) (w 0xc454e8717152a 0x22ec26581b085f7 0x1141cf80fb05f6 0xc640108a910dba)) (q (w 0x2a544f7826302b6 0xc45138a9d0e2e 0x56c2098b6e82b7 0x2a7438d8a27153a) (w 0x290408789be82b7 0x258a0d8ca9d02b6 0xc461042fb82b6 0xc44079434f953a)))) (q (q (q (w 0xdfc58e86e30a52 0x170c02e8a271382 0x231c2e485c1185a 0x23944768b13119e) (w 0x2a4452c8a970e86 0xac40ad8a410042 0x1b0c0d88a9f0e62 0xc44f7865f1542)) (q (w 0x17654e8717152a 0x17438785151525 0xd3c3bb878d1536 0xbec1df8b6705b2) (w 0x2a744de81b1153e 0x3ce0ad805d9482 0x39c086818308ad 0x1ef42048a93028a))) (q (q (w 0x27bc38b8a950fee 0x1c5455080fb0062 0x2a740ad8a410246 0x19f42028a928307) (w 0x1e3438d847d144e 0x2c4c45181831536 0x23bc47288eb1856 0x296454b83dd1386)) (q (w 0x845488717152a 0x3cc07d803113de 0x290409187151542 0x37ca0c1ca9d02b6) (w 0x3ec4de80430812 0x289c3c181230e2a 0x29040c18a9f0e36 0x1152021ca9d02b6))))))) (q (q (q (q (q (q (w 0x6320d8c2630fbe 0x3f402781c71476 0xf9c0b68bd905e6 0x262418083bf195e) (w 0x108423b8473131a 0x2a6c36181b10812 0x339c51386550086 0x2a7c3c1871b08fa)) (q (w 0x26f438a8aa10306 0xc44f78717152a 0x56c520812301f6 0x10e0798191153a) (w 0x10243ff8afb08a9 0xf9403c8473050e 0xc0419f8335122e 0x13e1318661137a))) (q (q (w 0x10cc54f8c751541 0x98c35e804f1632 0x301c1fa8a27131a 0x26f454d80230f1a) (w 0x845488717152a 0x48c07d803113de 0x259c54e815b1482 0x31d44c640238086)) (q (w 0x10cc2418a9f1542 0x8454889bd1632 0x259c0ad8a410246 0x2a544f782630086) (w 0x13e0188a9d0e2e 0x245c46980791849 0x263453e8d8b05be 0x26f436181b10842)))) (q (q (q (w 0x290409180211522 0x197c021896702b6 0x2a544f782630046 0xc040188a9d0e2e) (w 0x8e54e8b6f009e 0x290409181090289 0x10c4b38a9d02b6 0x2a8454f84051526)) (q (w 0x2a5c01187770f06 0x3ec0108a9114b2 0x27bc0ad8a410246 0x2a7438b8a950062) (w 0x8e0fd8a2701e6 0x29ea018c57b02e5 0xc6c65c40438412 0x2b1451a892315c2))) (q (q (w 0x307a027cacf153a 0xf7451b40f384c6 0x3a3c51a40fb92ba 0x2f1c47441458716) (w 0xd6411882350e12 0x2a64513415b86aa 0x3d545f641218242 0x1f5c0ac41838e96)) (q (w 0x18920c6c12504c6 0x19ba118cf110efa 0x187a158c5d10bb2 0x30244ac42df840e) (w 0x1c6c4f2823f1016 0x1cc41c689e71262 0x27ec38b89f50d86 0x202c0878ba285e7))))) (q (q (q (q (w 0x27d438d820313ca 0x27ec1c689e70e2e 0x1c6c4fd42f385e6 0xcd61cc89ec85f7) (w 0x27bc1a7c6210406 0xec64fd878b1bfa 0x24c41decdfd105d 0x14dc3128203079b)) (q (w 0x27e43c583b1141a 0xcd2179c9fb05e6 0x30c41e885af165e 0x27bc1c689e705e6) (w 0x36ec39e89fb1bfa 0x16b41a742f393f6 0x27bc179815d0f02 0xf82179c9fb1bfa))) (q (q (w 0x2d3419ac411025e 0x24c4597820f12b2 0xe344f381d1077a 0x25fc4fd8dfd13de) (w 0x14fc6fd434f85e6 0x112c7dc8b3f1862 0x23f442584171402 0x27f46fe89ef1aa2)) (q (w 0xec64fd838d13ce 0x24244f98f1913d9 0x354447b88ad0762 0x2d1c4fe89ff13f2) (w 0x18843c087750f16 0x1c5c4fa834f0c3e 0x37f44f7838d13ce 0xbcc4bf89fb0c02)))) (q (q (q (w 0x354420b80da869f 0x27fc38a89fa81b7 0x75c6fe89ef01b6 0x27f44fd838d13ce) (w 0x16b42d789591862 0xe34179897f069e 0x37f45bf42f393f6 0xd62179c2f313e2)) (q (w 0xefc25d83450df6 0x2884456839f01ce 0x30ac47b8f6f1a86 0x15bc4b88e5313e2) (w 0xe344f389ff1b46 0x1b747f482f30b82 0x37f44f789ed093a 0x27944fd871713ea))) (q (q (w 0xe644fd871505f6 0xbee6fe89ef13da 0x3e3428685170dd9 0xbcc33e86af167a) (w 0x27ec17d89f90efe 0xbee6fe89ef00de 0x309c40b855b1df9 0x1cc457788fd11ea)) (q (w 0x37f44f789ff1b46 0x18a438782f30b82 0xe344f3871713ea 0xd1417d89fd13f6) (w 0x1c6c610871513ca 0xd3e1e689f313f6 0x9a461381771e35 0xd147578be511fa)))))) (q (q (q (q (q (w 0x27946d1871107a2 0xef4498871b1842 0x27d44f489ff0e62 0x27ec1c689e70e2e) (w 0xbcc2e08dfd13de 0xd3c31682fb13fa 0x3ecc08a85548733 0x17ac2f0897f141a)) (q (w 0xbcc1a783990bde 0xbec67689f113fa 0x2cfc643411593f6 0x27e43078d4d19b6) (w 0x2d1c70b88f51142 0x1dd44ff878b071a 0x170467689f1022a 0x27d417d89fd05e6))) (q (q (w 0xd621a7c9fb0e2e 0x2cbc02683d101b2 0x1c1c4988c1b0ad2 0x15cc32887090df6) (w 0x27b47f4849d106e 0x2bfc43988ad069e 0x23f447a88f71856 0x27fc4fc8e170e62)) (q (w 0x1dd43c58b470c1e 0x27f467689f1022a 0x27bc17985c105f6 0xe344fa89e71bfa) (w 0x1364f489fb0e2e 0x219a06cc415176d 0x4566e9884f0a0a 0x272a179c2a908e1)))) (q (q (q (w 0x272a17dc4611ede 0x179417dc2fb1442 0xd3e3c485ad044a 0xbec75d8e190ad9) (w 0x3f5c1a7861d0a16 0x1e242d68225042a 0x288217dc5ad0a9e 0x1e247b7822508c2)) (q (w 0x3f5c17d894d0b5a 0x13217dc7890b5a 0x1c5c6fa434f8742 0xe8c7b7438d9226) (w 0x16b4761806e8733 0x84114893e8743 0x863c483a1153a 0x8a601083991395))) (q (q (w 0x8a44a68b4f1edd 0x3f3c010827b0882 0x8a62ef89128043 0x168448986b30e9d) (w 0x8417d87891e76 0x1aaa010c0210e32 0x48c7b743999faa 0x11841cc43b1953a)) (q (w 0x33d47cd87891ede 0xec401082fb0992 0xef67cd83b08733 0x24ac4a88dcb2011) (w 0x372c4c543cd9296 0x15cc0488a83151e 0x2e842e0804d079a 0x68c38a83a308c2))))) (q (q (q (q (w 0x16cc3a983bd1ede 0x1e241d88f9d0732 0x68e2d6802105f6 0x253403b811f06bd) (w 0x3dbc0738ae31332 0x350c4e381d10412 0x3f545da86ab0aa6 0xbec3c481a30b42)) (q (w 0x3f477741a38042 0x28c2d983331a86 0x189c27681a50a86 0xf9c1fc8caf0d56) (w 0x68c10d85ad19ea 0x1e2417d80210016 0x1e242d68b828043 0x2ec15a40218042))) (q (q (w 0x204a05dc4c50056 0x9861b680e104c2 0x1ec217dc39d1edd 0xbec4a6435f8736) (w 0x1dbc496891285f7 0x80c2b243998b5a 0x25d42da86128737 0x272c527894d079e)) (q (w 0xef61df8cf30f02 0x272c1de835f05f5 0xefc0108cf30f02 0xd7e2ff8a9c85f7) (w 0x21541ac43bd8b5a 0xf361a28843171a 0x2c4069853f1b29 0x153c08680fd14e6)))) (q (q (q (w 0xc0418e89230116 0x2b6c57184130892 0x2664101839b1d6e 0xe9c7b743e58b5a) (w 0xf9438983cc87eb 0xf361fa8ab91ab2 0x36846f4883b031d 0x39c4ba81d11c8e)) (q (w 0x1c4c66e86db03d2 0x6ec55c85ad068a 0xf34597812f0822 0xef41fa85ad05f6) (w 0x63e01083f5149e 0x25347b785ad03f1 0x63e1de8573031e 0x63c2d6806f06bd))) (q (q (w 0x1c2c1128f34831f 0xbee2d687711362 0x83c7888475165d 0x16b44d882fb0d6e) (w 0x16b459e818e85f7 0xd7e59d85570f0a 0x33ca1decd431675 0xe845c3843d1c26)) (q (w 0xef408680fd14e6 0xe641af8a35165e 0x1e142b288db041e 0x15cc4a68fcf0736) (w 0x34221afcb3b0b5a 0x2b8c36586c90a26 0x24cc34284d90dce 0x19c46ca8f4f138e))))))))) (q (q (q (q (q (q (q (q (w 0x39c5678a711572 0x210c3f1831d0a62 0x2b6c63c8847119e 0x2cbc0848975079e) (w 0x29cc5c384090b5a 0x2cc527810d01fa 0x2b8c35c8ac48733 0x21041cc82fb0e4a)) (q (w 0x74410c892318f2 0x102476881711332 0x2b6c5c38b8f1d7a 0x3f4539895706be) (w 0x4244ba83cf021a 0x28d40598b2f149e 0x2cec2b9894d0b5a 0x2da427388148733))) (q (q (w 0x3cdc20e80d90192 0x1e45898b8d0f8a 0x211c20b85d70a62 0x266449188411086) (w 0x74410182190506 0x1ab21d0c04d0632 0xb6c04986c30ff2 0xa1c0648b550dce)) (q (w 0x200c3e288cf16d2 0x210c4228847171a 0x7ac29880790506 0x24e0268319079e) (w 0x1be420685cd0ec1 0x1b24479881513a6 0xf3c37386e50d96 0x233c4208b130632)))) (q (q (q (w 0x210c5c68b69108e 0x1be420687608193 0x3645d688f304de 0x12f430f82870b82) (w 0xc641e7851f096a 0x200c4208b13174a 0x210c5c68b69108a 0x139427381a081b3)) (q (w 0x233c06c86e70192 0xa0c42188470fc6 0x13418c8acf14e2 0x15cc4a683cf0742) (w 0x5d40e441a19676 0x13942738eb5033e 0x233c37380c909b2 0x210c42380d90fc6))) (q (q (w 0xf3c59d8acf14e2 0x161c6ee40c98632 0x112420481c7039e 0x26642a280b10192) (w 0x24c49181a103ae 0x18b417d8ae30742 0x13403786fd0632 0x29cc1e780410732)) (q (w 0x42407e895712ea 0x2b6c39e80e7021a 0x25342d68b2f06be 0x28d40598a4f0ae6) (w 0x2e3c5f540939676 0xc6418e804d1246 0x2cec0498d428193 0x28c16b87548127))))) (q (q (q (q (w 0x28e06980cd0a7e 0x3d62066c1d70669 0x157c06cc8410df2 0x104c0f4844b1b5a) (w 0x14fc396419f868a 0xcbc17887e71d6a 0xeac0518293051a 0x248c03f8e510162)) (q (w 0x80c74b819f03d6 0x29cc1e780cd1332 0x2ddc08480fd12ea 0xbec57183bd01ce) (w 0x840c78a4f09da 0x25342d6809306da 0x24e2ab85731676 0x2fea0d0c905134d))) (q (q (w 0x107c57d8b131e1a 0x2b0c3c6847c8393 0x1c5c33d8a47128a 0x21dc6af8a7284df) (w 0x36e44ec82710f72 0x44450d4271870a 0x150a138c271028e 0x3542141c4cf0992)) (q (w 0x1d72146cdab162a 0x2c4c43a4293822a 0x1d0a16dc6c3174a 0x359402442fb98ae) (w 0xd1c1a4823502b6 0x19841ac83550e12 0x56e1ee87428093 0x36842a789750b16)))) (q (q (q (w 0x122197c71101fa 0x3af44ba804d07ba 0x43c07e810918ee 0x29c40b8816d01ce) (w 0x2d544914335959e 0xd1e10d8219149e 0x35cc19783871469 0x22c03f804d14e6)) (q (w 0x3b6c087432f810a 0x1f3c0b5897501ce 0x2d3c5ff804e8693 0xcbc4918b55149e) (w 0xd1c19a834902ce 0x1bec38385690236 0x22b446784bb0e12 0x23e46158aff10e6))) (q (q (w 0x231c47e88f511ee 0x19740498ae10e62 0x2b143618a71093a 0x13e54e8ae3129a) (w 0x2fe44f181570c61 0x249442087ff1462 0x197c18c86c305b6 0x24fc38b8a951536)) (q (w 0x55e13d84130046 0x2f82197c18f14f9 0x36fc19783358b5a 0xd2601186f6868f) (w 0x36fa1a3c3471522 0xd7e011893f00e2 0x18e40118071127d 0x2dba038cdbf0f06)))))) (q (q (q (q (q (w 0x1c5c54a826302ae 0x1c4520804d068e 0x24fa038c71b144e 0x1c41ce802301d6) (w 0x3ae5b9875e80e3 0x1c20abc6810c81 0x4746df435f86be 0x1c41af8a7d0692)) (q (w 0xd1c54d87151542 0x1c5c54a8023127e 0x176405581be80e3 0xd1e0ff8fa0823b) (w 0xe5c6f6803d06cd 0x381a1afcd01021e 0x12141f883e30316 0x340459789b306ca))) (q (q (w 0x62e08783971b4e 0x160c1b282c30b7d 0x5bc3e8821b00b6 0x43c1cb81431cb6) (w 0xe165978d0109e2 0xe140c5849506bd 0x1320c5c0231a02 0x92402642a18542)) (q (w 0x1e4419484788493 0xd7e23289c88653 0x166a1c2cc4119c9 0x37dc6c243998106) (w 0xef63938a348743 0xf3609c814314e5 0x23221f2c2170f85 0x104c131819d05b6)))) (q (q (q (w 0x1c145fa419d8d86 0x112c0f488430dfe 0xfd659d818a83d3 0x2a0a1fcc39706c9) (w 0x98c41a44058e2e 0x5cc017859a883b 0x14e47fc402f9cb6 0x9542a88ea71f66)) (q (w 0xbe40d48ae5199e 0x545b383331932 0xfc40c5855702a2 0x396c1fc83e307de) (w 0x5610d839702da 0xdc419f81c508ed 0xe5c0b6801509aa 0x396c04740158436))) (q (q (w 0x86c1cb8be70f76 0x16ca00ac0150353 0x2cbc6c186150176 0x2f9c57280851bda) (w 0x119c3c8800b0352 0xfbc1f88397002a 0x5610d83f907c6 0x2f9c62187bb0731)) (q (w 0x2ee00a8791072e 0x328c0a8cc4302a1 0xfbc2ab822b051e 0x2c17a8b668353) (w 0x155c1cb8150838b 0x2d2c21441518316 0x71414a847702a2 0x396c0b9816d0352))))) (q (q (q (q (w 0x86c1f783970316 0x561fc80150176 0x541458c211675 0x197c20e40bb8316) (w 0x1341318cf082a3 0x2a9455a828b14fe 0x28a421087170f1a 0x2cec0c5898f0bae)) (q (w 0x6a600a80bb0316 0x2ac40e2c77707e9 0x6a600a80bb0352 0x71605d80150389) (w 0x4004541841d1449 0x30c2b786dd1a7a 0x132c667808f0296 0xa2c0268e5b02e6))) (q (q (w 0x6a42348bb9072e 0x1e4c38b818b0aae 0x71405d80150dba 0x2cea0d4c3f90586) (w 0x62c0d48ab50f1a 0x23a0d4c0bb002a 0x135472d81730f76 0x6a41fc8469072e)) (q (w 0x541fa80bb0f1a 0x1c6c00ac0150516 0x62c2b78a8b0177 0x2f9a05dc0bb155a) (w 0x5042cd839702be 0x86c4d98383026e 0xe5c0b680bb002a 0x13200ac0bb0436)))) (q (q (q (w 0x43c00a40bb8106 0x25e4685896a802b 0x16046b9418b92da 0x6a6361865f118e) (w 0x2ac20e2c5cb078d 0x265a115c78f0eee 0x1c5c4c9898f1b02 0x2b74011428b874a)) (q (w 0x15bc555428f8e32 0x5c214ac0230806 0x8044d7811b0502 0x262c098888f06ee) (w 0x15bc3ff8a4b150a 0xd144b083530b8a 0x1b0c0d8842104c6 0x23248104281802a))) (q (q (w 0xc041f38ba50666 0x127423b84731ae6 0x10841408a7f166e 0xd7c36181b10812) (w 0x19f414a81530e2e 0x13400a802300de 0xa3c3c1847d0caa 0x193c38c83a5064e)) (q (w 0x8c38a83a5064e 0x15bc541406f8e32 0x1c5c0378aa50503 0xe9419387190046) (w 0xa56787849680df 0x1d34243832d05e5 0x32bc12c8e028587 0xb0c3a883f707ce))))))) (q (q (q (q (q (q (w 0xa542a8810d1416 0x35046498cf90b6e 0xe9400a8f030446 0x1c640a9871706be) (w 0xa3c38a87830e36 0x88c0378b588447 0xe9419387190046 0xc7c130406f8e36)) (q (w 0x1e41e48809085a 0x814459812900e6 0x127435a880d1b3e 0x8dc1318659068a) (w 0xd6a039c8a70d52 0x223c4d7807d15b2 0x292c3ff881f0946 0x15bc2e283530352))) (q (q (w 0xafc1a2871112c2 0x197c36182630e62 0x39c747407d809a 0x24541c28db28253) (w 0x4d42c5808b1316 0x424764854f02e6 0x18fc4b2820d0fa2 0x1a0457f88971386)) (q (w 0x3b7454088f511f6 0xe9400a856f0b8a 0x1a7434d86c30dba 0x1c64011422380de) (w 0x189a111c22304c3 0x264462d858b029e 0x21b40c58ed107ba 0x302c6f680fd0212)))) (q (q (q (w 0x86c3c7871b19ce 0x5438887171546 0x8c36e83a50e2a 0x53e037869d0e32) (w 0x325413385d30bb9 0x2c4c32887f7118e 0xd720c5c6c3174a 0xa3e388874318ae)) (q (w 0xbc0b980a101bd 0x36a44b487d10212 0x207c14783bf07ba 0x8bc122818b11ca) (w 0x18fc32e849d068a 0x1e3c53f8a2902ae 0x53c38d8d410d02 0x1a9411187190046))) (q (q (w 0x2584347869b0d46 0x1b7439883a5002a 0x1e3c23c402f80de 0x14b41808da912d2) (w 0x259432e86e10dc6 0xf742c5854f0212 0x23243a0873f077e 0x1bc38883a511ca)) (q (w 0x1a044c840a1802a 0x4ec4c7828b1d7e 0x8c0418edd1682 0x3f408687190b36) (w 0x9ec03783a50882 0x263c69a8dec81bf 0x396c0b6859b026a 0xe940a98d9d044e))))) (q (q (q (q (w 0x53c2e28260829f 0x2c4c46386dd01be 0x1cc4361802f0142 0x175c13040df80de) (w 0x28458988c701be 0x1b0c0378731005e 0x3d7c02b8fba805f 0x286514898f109a)) (q (w 0x167c2d98ecd1d41 0x3a044718ce71306 0x3674050878f0e36 0x170438c80230bae) (w 0x54c3fb88c70812 0x37e36e806f074a 0xb8c2c580fb0e85 0x1cf43c7871b1d02))) (q (q (w 0x55e00a806f0e22 0x28a44c7842f0141 0x17042eb8d9d02ae 0x1bc39883a502a6) (w 0x55e38d8a288143 0x33ec07d80e70091 0x1c1c2b4811b0fa2 0x2894517849d106e)) (q (w 0x258405081570e36 0x1b0c388873d074a 0x21cc47e8c2b0cbe 0xbc02688f7115a) (w 0x37c47a8aff18ee 0x98400a806f0e62 0x2bfc46484dc8143 0x2e94188837f16f6)))) (q (q (q (w 0x32e42e985cd1156 0x29fc24e81a90ca2 0x1b0c3988961154e 0x3a3a06fc2630cbe) (w 0x1c445c68aff05f6 0x35cc2b388c68317 0x20b445588f506ee 0x88e131865f0d86)) (q (w 0x1e3c23983bf0316 0x367438c802301be 0x6c420484210836 0x54c05083450b26) (w 0x1cc400a8711074a 0x13432f86c300de 0x1a3c63d40a1805e 0x13432f85c500fa))) (q (q (w 0xefc237830104c2 0x1cc41d281530316 0x197c36181b10812 0x31d457f89c316b6) (w 0x1bc017804d04c6 0x98203ec0150142 0x541a2807d0446 0x1f6017804d00de)) (q (w 0x317c1c28d39110d 0x2bfc4e18a2512ca 0x3b742e2856f11ea 0x28403e87190046) (w 0x1b0c017804d0cbe 0x1b7403783a5002a 0x1f62b78022805f 0x1c5c54180a18e32)))))) (q (q (q (q (q (w 0x3b445e040df805e 0x86c1d28ce7029e 0x88e4c3838c829f 0x2f429c8b7d0b35) (w 0x8942f685af0c4a 0x2e840a786870446 0x8c67389b51326 0x1c6410d8ebf0f1e)) (q (w 0x1c6c51680df154a 0x1c5c00a86dd005e 0x297a017c06f074a 0x151440f899315f6) (w 0x39c6fa88bf0cd6 0x37b45d58d931d0a 0x86c5998ce7092e 0x11040a9826f009a))) (q (q (w 0x19f41d287190046 0xd143c6847d1e8e 0xbc561871b145a 0x8c16e80150e2e) (w 0xbc20187170e32 0x53e6738dec81bf 0x19f41d2820d0212 0x100a111c78d08fa)) (q (w 0x25aa050c02f0142 0x21b2113c95d040a 0x246a122c8b7040a 0x4a130c90d040a) (w 0x9be5998ba10a8a 0xa2e51482051545 0x3d244c8842118f9 0x34243d98260852b)))) (q (q (q (w 0x2b54713825f0d36 0x2e9445287b50da6 0xd5440f8825104e 0x7411b8ba71306) (w 0x230c28b82950c52 0x9bc00984fb0a6e 0x153407382450b16 0x125c6f68d931d0a)) (q (w 0xa2c10d8b3319ce 0x1bc3888961044e 0x88c38d80a1002a 0x19f432a8257009a) (w 0x1c64011849d08fa 0x100c06f83a50f1a 0x25bc0394227805e 0x89c1ee80fb12d6))) (q (q (w 0x11f402680230cfa 0x1c6c12b82230e32 0x1cf400a84410f1a 0x37c017840300de) (w 0x15a43838d8481f7 0x108466287f5115e 0x1344cb82630bae 0x166c08d8d41026a)) (q (w 0x1e3c72d816d1bda 0x37c38c8cff0046 0x19541d2821b19ce 0x2aac38d8a331d7e) (w 0x88e01780fb0142 0x201422a888f0e05 0x3a3c40f882515f6 0x2b2c06f896104c6))))) (q (q (q (q (w 0x1c64011878f0436 0x1c6c5198ebf0caa 0x2aac771897307ba 0x5403783a50142) (w 0x88c7e3804101ce 0x1b4a113c02f01f6 0x136c46a425f9fbe 0x392c624881f091a)) (q (w 0x5ea130c62906ba 0xebc0ea8cb50b1e 0xa5c19c8a6d1242 0x1b34130822f0476) (w 0x22944578e271712 0x2b2c398871112c2 0xd1432a840319fe 0x3b8c4b983dd1466))) (q (q (w 0x1bc0a9871706be 0x32f402080e7002a 0x1c6c68980830436 0x3f1c76889970bae) (w 0xe9438c80230446 0x1343408ab70c52 0x2845558ebf044e 0x37e06f802f01f6)) (q (w 0xa5c0bc83391241 0xd74117823d0476 0x108406f87eb104a 0x265c6898ab70bae) (w 0x13476886810106 0x39c7e38cbd044e 0x3b8c4b983dd0446 0x1c6c0118a33068a)))) (q (q (q (w 0x2aac38c821b1d7e 0xbc05080fb1596 0x1bc38883a512c2 0x1cc55e402f802a) (w 0x11f451c804d0cfa 0x2b7c3c6871b04ae 0x1bc00a84410806 0x1c5c0178ac915ae)) (q (w 0x4a40b640738e2a 0x26744bc820107ba 0xddc08d812f0fa2 0x1bc00a834504c6) (w 0x1c5438b802f1592 0x1344128831074a 0x37e2b7822a8143 0x3ee01787152075))) (q (q (w 0x12b4153832d0f91 0x1a0448784910c82 0x1c5c07d836d0142 0xbc0a5806f0e7a) (w 0x1cc36e83a50e2a 0x162c65689788143 0x4a62a8854d0212 0x1c540178ebf2065)) (q (w 0x23b409480148447 0x28455e806f0d3a 0x4a60398715005e 0x37b47d4854b0c4d) (w 0x40cc1d2821b19ce 0xbc05087290252 0xbc54782230e2a 0x31bc02440a18e2a)))))))) (q (q (q (q (w 0x4bc4ce84250402 0x11541bb8a670236 0x25842208c271856 0x98c1a28ad70e22) (w 0x22bc07d8d730d8e 0x1bc547849d0cbe 0x1cc02680a1002a 0x1c5438b802f1592)) (q (w 0xf946884049874a 0x1a407e82871122 0x1b745948ce302da 0x1cc32f80a1100a) (w 0xbc56480fb04c6 0x1341d287150e2e 0x339c78e41298402 0x1c5401782010252))) (q (q (w 0x56c4bc4129874a 0x2ac474082e30b16 0x15a42b785c10456 0x23bc094899d025e) (w 0x1c04383804910f2 0x2a3c24e80fb1b0a 0x1bc388804d0cbe 0x1c5c0178ac9002a)) (q (w 0x28445780730e2a 0x2dec399817a8093 0x29b449383af03aa 0xf7404182970672) (w 0x4342c589791122 0x15442a680e70212 0x122412d823b1d0a 0x3ff47138f050c66)))) (q (q (q (w 0x18a434e8cdb0da6 0xd7c4b08d41157a 0x54037871102a6 0x22bc4528ad70296) (w 0x1cc32e80490142 0x1c5438b802f1592 0x1c544ce80df074a 0x1c540178a8f005e)) (q (w 0x2ca40868f1c80df 0xbc1d2871502e6 0x3f475640738402 0x20c04488911e3a) (w 0x12407d806f00e6 0x2dba024c02f0e2a 0x1bca017c049005e 0xbc1de40498d62))) (q (q (w 0x1ce7ec88da80df 0xc0414b863b1d29 0x1b0c32e804d00ca 0x10840398adb1ec2) (w 0x13242f8849715c6 0x26044cc80150882 0x86c5568a8b0a5e 0xf94017892302e2)) (q (w 0x17ec7e285c10286 0x2b844c080670a32 0x25d438f8ae3078e 0x2ab4545852f0fa2) (w 0x17041f289230436 0x50c0b881d1002a 0x67805e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1031430429889372212),(1,1121520012541624372),(2,421964425521710937570674693505602948218884),(5,163),(6,119860593524869),(7,702645114753835061),(8,1013428126947205273),(9,119860593524871),(10,12953264180),(11,119860593524883),(12,702641815212294172),(14,2576153253188748146221171624812585),(15,14130777965446639697951),(16,139103321989175),(17,14362550358),(18,7261984144513478249273217291558953),(20,128450877253388956818538501),(21,515044718053547161499015979150),(22,1122437),(23,16711688345),(24,6789122481387425824820),(25,2576106208444534829790038247866390),(26,66497856797758229383905413),(28,314474553079768621790184005663),(29,887310291930628229),(31,38388006967746293205073982),(33,72846082535910471099473972),(34,963854438668705845),(35,26125523834744543262775689672621798926481331822614),(36,77380144857962414540718253),(37,16644243553),(38,1376296),(39,5152346127108546462805747609182232),(40,139104395993276),(41,129659876868988179732037639),(43,855785096552194183),(45,122060220211335),(46,963854438668697652),(47,15436669071),(48,122060220457095),(49,67102725648525156399825031),(50,314470926191642825358326612016),(51,2486825765374024343702094240173928793982689335),(53,6247598716748930789887573974392857),(55,118210453250102),(56,139104932773974),(57,139104395944000),(59,136349105725449),(62,117658012622921),(72,136902150586440),(73,139104864624713),(74,943345372842998735326683996233),(76,72845455256526777952116878),(79,131402243891334),(81,42041399453605602031719395905256882308),(86,628946386297930151885222052014),(87,314474553190408538988696821789),(89,139103321989303),(93,84121834545192),(94,67103020661321796974485639),(95,549710363109187388973622886534),(96,38387453520386983515840553),(98,314470925933374897526504087590),(99,37782916774043986040168465),(100,614086267208272220667785953329),(101,549708549720457967030062203028),(102,3210026233041367851037),(108,11843381716801947181111),(109,38388006850631809420754975),(110,129660504112334830194294803),(112,1491011),(113,8191345248066774179987),(117,314473646385444452012183388222),(121,314467902216688642325637046304),(123,20771337599837721755763337266649415684),(127,1080950232232017972),(128,131951932645510),(129,10000425012),(130,2576145827362085644315750748782624),(131,633893309312739995191453434013),(133,84122639835188),(135,10268876852),(136,86321663090740),(137,123709756268701),(138,34894767841060027128888498719814821849828503699500),(139,10000310324),(140,5756068780064155664437),(142,708140088780875086135868735505),(144,963870386418819095),(145,1121513967912951894),(147,2531914614652288398279967414757634433193747661024521240580),(149,3991983132392807325053002493891056829720805420),(150,2576123542324171682469133957726216),(152,11437373169107428777991),(162,6247596234521696820024700066766868),(163,1116993323573371012),(164,1117010915759415428),(165,17047003262),(167,1026921880848900244),(168,314474553079777626238512078879),(171,136904230830134),(174,138555177050236),(175,6789090952890425581620),(176,38388006967746293205090369),(180,9445818456959310045329),(187,1396163717401862163),(188,389300641935207681905832873525591345864708),(190,12886237208),(192,549700692145365843257385468049),(193,42041724011790268927789950927698673716),(195,115457101809195093984813111),(196,38387453524891682856165414),(197,15385147574501423636533),(198,17282053248811273806551123588829839368),(199,9335079445721493610551),(201,420610109158903482080714641909616730226713),(206,314470925970277385176596537385),(207,314463066513410183808938147860),(208,38387896287281850947977286),(209,9335065917326264557621),(210,1712333),(212,314474553079777630087809523753),(216,314470019275912664308439752745),(217,37781330218940160975093792),(218,39881302521181483182598833949612605573),(219,11806479219254303629329),(222,38387564200847577683779625),(226,314474552489378214395135647773),(228,15237582629110666403887),(230,9408956502255955615903),(237,16710697014),(240,14362329174),(244,309517653216830649460676886550),(246,711654512695975969),(252,1139547610225017017),(253,14362796118),(258,255046176163273525740431646761),(264,309516143387735215280178503721),(272,421967749017621098016838501415330152333316),(274,1153045214430617760),(276,9150598493086072553676),(278,1035923583082487942),(280,77078171598917448884560032),(287,314473646274561299195126587417),(288,999917328803684502),(289,95119098552372),(290,310367761530363595476730972761572304658473),(291,92919806599220),(292,125905154768936),(293,828757449729155124),(294,37782141889190203077427231),(295,125905155432500),(296,774711505958502453),(297,38388006850631808145678353),(298,1026915284316102788),(300,1026915284114505781),(303,2576121065840441939717401652543519),(309,14093884489945752133694),(310,10847144917140509089798),(312,74960411403106669674340404),(315,126458200121478),(316,1035927981531652233),(318,38388006967746293205286953),(320,126450683093079),(321,131956093886608),(326,314474553079768619039928582175),(327,940927521757234825940619903012),(329,285857938265471552119492961168991994482789004662390828),(336,8560118009300698333224),(337,314474553042879622396837797929),(338,1806001728584532012),(340,1144019320927789214),(341,2251609940124150302693580440264748),(342,1135012671898640540),(343,279808000370424893023302664236),(344,2576128491969815615461235752165404),(345,8080394567646874599564),(346,102266259734690),(348,7464808182514804135206361469042733),(349,11363649242107861958661),(351,314473646274736963220564008998),(355,14020088513050675093573),(356,96718677764131257546350633),(357,15348254081406537539601),(363,130302598029444),(365,124826276857169123924754470),(367,8302034753246813479057),(368,7121262956101197283358),(369,1153045214564720797),(371,139103053660188),(372,4564057201005875482563798098837556),(373,828750302903738518),(374,2231322579063310801896093310566414),(375,2576175538829206173676120551186449),(376,5152281742740121750094793346826382),(379,41210226077775693732192014200958582813),(382,115154243070420634778779670),(383,77378373727300121617637428),(388,148380726276937133354443399985792811409452),(391,1085494519158644788),(403,1121520014622662780),(404,72846082535912671599255712),(405,1085469776657268881),(407,9335079445721493717047),(410,1139547611097506017),(411,314474552489409746191140593681),(416,943345372953688209717109497897),(417,124825428261902436262141993),(419,67103020796429785594249361),(420,14362091606),(422,767554863178799545422083964932),(423,106115288473640),(424,80273342496881),(426,1387141674136010772),(431,15436374040),(432,103916265185332),(433,103366442385460),(434,103366442254388),(435,101166076821556),(436,103365100077108),(437,846777896022474804),(447,309519165997544756919495245870),(450,131951059804241),(451,101717107744820),(452,136901614297140),(454,119860593524838),(458,106115288604724),(461,1139543211976679577),(462,136901614182452),(463,136901614051380),(464,93997819861729392307134505),(468,7084382990302365024309),(469,9150449853405433495605),(472,1139534415145738326),(473,1117015317967151310),(474,126035017979635242799374362),(476,864777999537676313),(477,77379554490073567854813330),(478,16644759606),(480,1000352269977598010409617891360),(483,314474552489441279634735104029),(485,14020088509750529450013),(486,1117010915356762244),(492,262463237855265752723526688774),(495,314468808837270880602240155676),(496,19647332212729982784610326),(497,106115557187636),(498,7121271958906030137479),(500,103916399468596),(501,139100906020916),(502,9445872497402972487837),(503,106115557072948),(504,106115556941876),(505,138548666663009),(509,1031425481348718644),(510,1139536611417161780),(511,139100905775156),(512,5152281742740121736583994464714894),(514,16710942792),(515,9298010295745312423989),(529,14093884489946221633567),(531,869299743725289634),(533,1148524020670759074),(536,38388006882151508784439321),(537,633902376256387104909458383001),(538,2576175535806817837663254319800352),(539,860288145685758111),(541,1842008532686258180),(542,1144019871287582878),(545,108505778346419773397311553),(546,15975551421770813849608),(554,11437445230550093045801),(557,93695551328666361425813529),(559,89767428043307229095829545),(561,636367678234040732257176682636),(565,314474553079777608646191734809),(566,69517404073944176476626992),(573,1135039063399170237),(575,1153060607592603709),(576,131406069620886),(578,887298196832829572),(581,16711139430),(585,123708816695429),(587,125358017388676),(589,13208377720165357969481),(594,89464680084040121072164881),(595,999917328669024391),(596,126458200178887),(597,126457663250566),(601,257522057164172480027539349524),(603,10201342039),(605,108203546837467422681391177),(608,1567320846489067548),(609,1085491220019945617),(611,923326993851793540),(614,932334193106534532),(616,257522055762161382530610438152),(617,986377388634980484),(618,72542338294853338922098740),(619,1139534415414304913),(623,9408852909568518791321),(624,1139543211977195725),(625,3969690555134157295794631275832246199942234148),(628,1052281677784264068520481103889),(630,125908846583941),(631,633901471333126026386197807215),(635,1135037413527888044),(636,111225787599515054718165033),(639,111225344864161882050388047),(640,13577312604388730724400),(641,1950092727203307558),(644,128452427041132916653998094),(648,38387564200851425974476841),(653,314474552489432272435614580767),(656,85768417239068),(657,10921269719486788083750),(658,114856106887287382635020348),(659,31133566403653505653219348),(661,9335137994714264248482),(674,8301967165713808564359),(675,15827698258648691277843),(676,314474552378630200908149293088),(684,9408852909568585900185),(689,108202919607636519708975187),(690,139104395993248),(701,86321931657268),(703,126035128867268016761905172),(706,17114791961),(710,20771337609745775615891122542405337132),(713,4686022490505305563183),(717,131951194325124),(718,16644751512),(720,1153060607929049303),(721,1080987620459790493),(724,1139531116677685405),(728,14093884496544365289527),(729,131956026753228),(734,1153060608197370013),(740,14093884496543895789647),(749,20771337607270500553677534112361201693),(750,144295676237479092629783422816950273032236),(753,16644030489),(761,8449613206687204286623),(762,140202430685341),(766,124826276857169123924820030),(774,869295344135118995),(777,14765236377),(780,11806208975237504294929),(781,9445818463007429746864),(789,5111761501465224958596606862622853),(791,126035977494082992298827836),(794,107598678045244540498288645),(802,129757741097012),(805,15237870862240295297127),(806,2576123542324171682465285062926344),(809,1117020816129425449),(822,1139534415212847257),(823,262472305979671133941301526556),(825,21103644608692609047026881622398394412),(827,17047486590),(828,999917328601890950),(836,21103786602892809248501934089470025760),(838,314474553079768606944965091376),(841,9445872500151751557277),(843,279807395833728110513388732462),(844,314474553079777614144219832368),(853,9445872508401713160352),(858,108202661339699891323461673),(860,124826276857168573095288894),(861,1135037413527748797),(863,11602063193991935350354824634216382410221104119837),(872,11474167580812160262173),(873,13208332683068834390054),(876,38388006967746293205008432),(879,2576175538828136249009048058765332),(890,1144037465621373086),(891,117657945514070),(902,8377402720568368475406257415856166),(918,7674561691126296838279),(922,14020088509751603241019),(925,15637717140),(930,1711436585126035516),(931,76473450290564717329252511),(932,314474552304843223513463783446),(939,38388006967746293205024828),(941,1121524410588758068),(950,100062068400182),(957,138555176222816),(963,1121486477437599796),(973,1751936540138848260),(974,11437553313091718209561),(975,1769950938648330244),(977,9298167939326604247193),(978,89464532510094128935411720),(979,1823994134176776196),(980,3318039),(981,9445881516150522241184),(982,3514711),(983,15385147558008749203476),(984,103366442295348),(985,8892402629996791210129),(987,11843318661460032880688),(988,851275997957562420),(989,10268778629),(991,120956547833989),(992,314471832996706020120186093616),(995,255046176052570540550318596104),(997,2576138386119663353243921593606166),(998,1072091135268264128056886992937),(999,1013396238090027144),(1000,869295893689606294),(1001,9445818456959444263057),(1004,3514649),(1005,117658213384217),(1006,136903559987286),(1008,1153045213624926303),(1010,828750302635253896),(1012,3383583),(1014,3514655),(1015,3547423),(1017,968376734893375635),(1018,103669226418631032005124134),(1019,14093884498193834369086),(1021,3252519),(1022,38388006967746293205024816),(1025,3449129),(1026,3481897),(1027,1085491219013312672),(1029,38388006967746290789048373),(1031,1783483730447679532),(1032,14942340130748496445506),(1036,15532708012996233412658),(1037,1013428127618293917),(1038,26296534923593984560586777),(1040,1013431975908974737),(1041,16643792983),(1044,21104030014093089654154149078323462164),(1045,2548009),(1052,124826276857168573564903465),(1054,1026918033095172228),(1055,8412706192894408761396),(1061,3547457),(1062,9187302795410767290516),(1064,3252569),(1066,16980385813),(1067,314474552710815711071929016361),(1068,96718751479049958212427805),(1069,3449161),(1070,3481929),(1071,89464348029149190027550728),(1072,3318105),(1073,3318109),(1074,14610298737421724516418),(1075,1720444884026400827),(1076,314470925970277376929588224038),(1077,8301967182756440096913),(1078,1026900988382969956),(1080,96718677764131257546252317),(1083,846777895552704564),(1085,968375085693083795),(1086,8301904129062719258757),(1087,80273342496840),(1088,14020088509751603486811),(1089,864771401797632064),(1090,129757943210021),(1092,38387195256937462955900969),(1094,1134987379439861884),(1095,1396163716931960851),(1096,1143994578694602878),(1099,3514721),(1100,68010157743385838343037070),(1102,963850593599782998),(1104,3416421),(1107,3984960646211910934569),(1108,122060488827037),(1110,3449191),(1111,3481959),(1114,125358017388681),(1115,819735405523927094),(1116,1711436585125765173),(1118,111225344864159682825822285),(1119,1035908187637710950),(1120,968387732626989209),(1122,684627416702812184),(1123,14093884498193834369118),(1126,38388006967746293204910118),(1127,3481969),(1128,1008886589873487968),(1131,5213128971853418820172990626537607),(1132,122105677222655503525879852),(1134,1657456611449176161),(1135,26296534901074886576562205),(1136,126038633730647414276530217),(1137,1153045214564819104),(1139,14362132566),(1144,96718751479049957876768785),(1154,13245334269153927553118),(1155,8412544052311901675572),(1157,126035128867289459990233148),(1160,828746454143139973),(1161,136354073264332),(1170,314473646274736963220765335593),(1175,4612194980714175078429),(1180,75264524633086272212074549),(1181,7268841412844082880644),(1188,314470925933374897526839713823),(1194,15053034108739421585474),(1195,1116993323170717828),(1197,314473646385417427662821318694),(1200,67),(1211,1135030266232430748),(1214,711649014467035166),(1216,7932969247588931018888),(1229,314473646385417427662821318697),(1231,136900204765236),(1232,11806479192865823432752),(1233,108203546837467422882455593),(1235,13208440776058035019846),(1236,11437373174605322534943),(1237,37783101282021518969380881),(1238,21103644603738430964414112925221240876),(1242,4686035992508094652447),(1243,14020088513049668231213),(1244,963875878273024025),(1248,1720444884026351671),(1249,14020097521897922011165),(1253,16644751385),(1254,77379554359468630516039833),(1255,1121476580557750358),(1256,6789122482486937550995),(1261,37783433336941040001228877),(1263,4685968444011913281567),(1264,89619996655748),(1275,125908846616709),(1281,1080969473349263401),(1282,8264852992934283845665),(1283,1148541615004549255),(1284,75263934175143027849535540),(1285,932334193576419462),(1287,11806479192864413949969),(1288,9445746393866841890961),(1289,940931148534693700615275003949),(1290,136354543149262),(1291,314474553190408538990240464925),(1292,8855265901832176910352),(1294,139103053660256),(1296,139104932864188),(1304,13208422760010325221414),(1317,93998668456996079970009126),(1320,3456759802611396243640586916833859183545827332),(1322,126035128849273409461723177),(1323,2576175538829464527169595507990557),(1325,5030513005692728290866910381350965),(1328,3456759802610970310560007358970267057571020804),(1329,37783212016539602115731488),(1330,38388006895683748747452445),(1331,11363757328498919055401),(1332,14647106643980540108804),(1333,131948912320599),(1335,1144014365272825887),(1337,136349240836228),(1339,138546787393623),(1340,2576128490155799620174094440783916),(1347,125354594304052),(1356,963857185367072791),(1364,314474553411841525468658655257),(1376,6004316231099598000573751083728900),(1382,51177428023221085793878941840464576518),(1384,14905446623357811671084),(1385,4828269244114166900325524046922763820886802436),(1394,123709756219444),(1395,968375085223272584),(1397,9335169523751355654197),(1398,83572547723273),(1399,1720444885033271358),(1400,15237582630762551107615),(1401,100616321048628),(1402,14020390255875379257397),(1403,2353039321721917269672125079879748),(1405,3383607),(1406,14093884498192760234015),(1407,3416445),(1409,14093884496544566927422),(1410,9445818456959444811983),(1411,72846562295392469364818062),(1412,77380107905922524633079953),(1413,9150274186628532019249),(1414,1022570511271587882051303555076),(1415,1396149973036736534),(1416,11437373172956055117855),(1417,3383679),(1419,314474553190408551085338230815),(1421,3121521),(1422,2576175539736601708340871393149008),(1423,11363757328498918924313),(1424,101715093749800),(1425,9408924968811085684889),(1426,1157562001754161216),(1427,8301863582922177691784),(1428,7121271962204766388360),(1429,14020088509750731038780),(1431,14765203508),(1432,1116981224716894238),(1433,1153054010859167904),(1434,3121473),(1436,16711139400),(1437,16644833367),(1438,1153060609002873052),(1440,455608181404255965171851526174),(1442,9408960997608909955229),(1444,101715093651496),(1447,101709120864280),(1449,14093884496543291547703),(1450,111225344864159680946511889),(1451,14020097521898996146268),(1454,9445746393866707402911),(1455,2629943),(1456,833251703238492188),(1457,9408852908469007163545),(1459,869298643609600052),(1461,125351037165593),(1462,11363464595622852853780),(1463,16711139414),(1464,5866753748655930482821),(1467,136349710721076),(1468,139654687866905),(1469,262470492037476332793191841836),(1472,896305396288897076),(1474,1148554809277931677),(1477,16979828883),(1478,3416373),(1480,5152356030023180206816579912515638),(1481,9187491980684071280797),(1482,72846082454832482526281868),(1484,725165861937872960),(1485,725163659088871452),(1487,16912449632),(1488,1153045214363123871),(1490,3383655),(1492,1720444883154198590),(1493,123708212748441),(1494,945894393560867997995703713862),(1496,9445881507353287975065),(1497,1008908031625003048),(1500,2064508),(1501,1400655222401368096),(1502,3121461),(1505,11400650854583918886972),(1506,59847953106111429574983815),(1507,108203030288100962167283753),(1508,14020520895449146540148),(1509,2576175539735826751410799137669158),(1511,1121498015665127448),(1512,11437553318590417354790),(1513,9334903781686459678748),(1514,38385793119740276106379296),(1515,97020983006032652906577982),(1516,30575489467444639920810319109345845284),(1518,2109551357672841624852033526038545),(1519,123155503644759),(1520,1139547611097506012),(1521,6789122479187865673780),(1522,38387896201690914952200230),(1523,8301904129062719357064),(1526,1139514621251829812),(1527,10957874947021486030896),(1528,3164370372722851003696804773945397),(1529,11363716799950899028004),(1531,309517654655852330344134361124),(1532,11806488200064608370720),(1534,11437553318590417379366),(1536,14020097521899197399100),(1537,38388006895662307465281567),(1538,11437373174605322436639),(1540,15100780596),(1542,8194355942810861777645007886712854),(1543,4706086042368613403800877134135328),(1544,287221736446443471758726266900),(1545,96718751551107551914565649),(1546,4611978784842451255318),(1547,309521886338974364513270726688),(1548,37783433354935644281241632),(1550,1139542662220816518),(1555,3547447),(1556,14362091545),(1557,3547445),(1564,38385793119740276307787798),(1567,127558717841460),(1568,79172421296209),(1571,2576153250165031468994611160285204),(1574,11806479192865823260701),(1575,11437274089914821238809),(1577,11437445226701668032534),(1578,1212509),(1580,11437553313092724842521),(1581,314474553190408551085203972127),(1583,75262421497074844980879473),(1585,62870636653085369849487502),(1586,136904230830166),(1588,716158662482231443),(1589,389300641935232441916208542080267184160785),(1592,828746454143238177),(1593,2576153250165031459983562138394644),(1595,14020088513050473570349),(1596,96718234826099057001496593),(1598,287228385538451353318900097044),(1599,1445689568937689110),(1600,19647332212727234408218646),(1601,8302025743298779676831),(1602,1144051203006079001),(1604,3002106140506260349597222644973585),(1605,8302025743298712887456),(1606,139104396017889),(1607,11437553330685045162015),(1608,11806208975238309601309),(1613,16980385988),(1614,14020088505352482988085),(1615,14093884496544566927454),(1616,111225787599531549271793705),(1617,633893309312739995191319216287),(1618,9445818456959444705440),(1619,13171538285660035973180),(1620,139654620749947),(1621,11363757335096324431892),(1624,725163654659670032),(1625,2576128491667288936085707345477676),(1626,314470321470415540720478142508),(1628,172884213875445638383925584918761343156265),(1629,12618018854463328534550),(1630,828754151395762311),(1631,38388006967746293205008422),(1632,117660629598233),(1633,14093884498192089145375),(1635,19647258425752038678978582),(1636,38388006967725399397015572),(1637,11363649245956488470569),(1638,85767745667097),(1639,101166076862516),(1640,6789090938591941992500),(1641,596749970605233053198351302801),(1642,131948912238617),(1643,9445818456958974943392),(1645,13134644792563942072388),(1646,287228385649131817761157406740),(1647,1153045214429585441),(1648,689119468974743604),(1649,828750302635278469),(1651,101165808427141),(1652,10537312308),(1653,2576175538829833561149505236582446),(1656,314470925933343368481358725158),(1657,140754468741308),(1659,633883637721715641268445642897),(1660,139104328851662),(1662,1153060609002873020),(1664,13154590772),(1665,1121502417604321305),(1667,136896714440768),(1669,5192774759006483017719016221106277),(1670,77380144655275689948479540),(1671,131955422773392),(1674,89464680079549716725309476),(1675,314474553190408551085539557407),(1676,1031425479670800436),(1677,1416267480067752096550160367624577235917570077),(1678,2251609938311388875172779078991902),(1679,2576145825245948775514051426123793),(1680,314473646385435442612294574127),(1682,711647912471830561),(1684,123151141371929),(1685,633902377990565719612000018577),(1686,792320012706673068033370742801),(1687,11843278096073809510436),(1688,1121528813736173752),(1689,8855121781692070961176),(1691,16643711001),(1692,1080943080238358569),(1693,125358956986516),(1694,131956831232041),(1697,16980385940),(1698,1153045214429700129),(1701,314474552120375782775898505247),(1702,38388006967746293205286972),(1703,1720444885033402430),(1704,14093884498192089227295),(1705,9297978754048064987190),(1706,9298194926832661831741),(1707,1134992872836702269),(1708,139103321661492),(1709,14093884498192089202719),(1710,16643792921),(1711,103366442131508),(1712,72846082459332233862955144),(1713,6383334645262242160775),(1715,14647012062339038109700),(1716,136902083084342),(1717,1445725307562344510),(1718,3456759802610970293228846808983953707041439748),(1719,11806425149670160670752),(1720,7708078258839841491549495354630173),(1721,108202919607636518030991401),(1722,38388006945207401125904416),(1723,968361341596360756),(1724,11806488200064943775769),(1725,828757999820709940),(1726,1396149973036507155),(1727,1117018059497611305),(1729,125909182554260),(1730,108202698242201285109932073),(1731,14093884489946423025695),(1732,1396180210076278806),(1734,16979828788),(1736,1117015317564457119),(1739,17046683745),(1740,13577871053491706593360),(1741,981897982155882520),(1742,869283245211238424),(1744,15100780691),(1746,16644497494),(1747,7932969247588931018900),(1749,14020097521898996146236),(1750,314471831225602389870454767636),(1751,2109551357672841570808838131785745),(1752,1416251145350903081435342660979653779625672743),(1754,16643792950),(1755,16710942774),(1758,35365138975855109248172054),(1759,136903559659574),(1760,108312969494662),(1761,111225344855152482161532969),(1762,12987174413968998006816),(1763,89464348029139843910148101),(1764,118207567093831),(1765,314470925933343350887830331423),(1767,9187564039927376355473),(1769,2271899778577775274351287710793772),(1771,11843278096073809510408),(1772,257511175503540295367743766536),(1773,136902151184436),(1774,125908847116494),(1775,9150553446643297149060),(1776,15237582613718174720022),(1777,31133566412661804285370376),(1778,139104865722574),(1779,38387711734251827593969696),(1780,14698127508),(1781,1148541614937350301),(1782,15302033540),(1783,15302025268),(1784,314474553190408538990576066592),(1788,1616826354777866278),(1792,6510264345),(1794,77378373727250636412796944),(1796,86441664369572614550798343),(1797,139100570230836),(1799,255035295425001063863829135382),(1800,2109625634075198725154377962881032),(1804,5756068781163868618805),(1805,72845455265533977341075596),(1809,114859316620751259287593005),(1811,107599010100150317097787465),(1812,130307430326404),(1813,11437445232199360462895),(1816,7674638256168252850309),(1817,1117012568382750917),(1818,14020088513050138124341),(1819,1121528813937238200),(1820,106389051217826614702506001),(1821,828750302635163781),(1824,828750302635278483),(1826,1139543212715417820),(1827,139103322013844),(1828,126457663250569),(1829,107598678058758090038738980),(1832,828749752879423623),(1833,14093884491596093440062),(1835,314474552821352054828417941533),(1836,11437373174605322559519),(1837,828750302635262087),(1839,14905446628856040898589),(1846,314473646385435442613838397520),(1848,1035925232349929606),(1850,107598678099293235598630948),(1852,111225861386506744799698991),(1853,4612194980714980483113),(1854,4828269244114166887945519191159154856819834884),(1855,1802373),(1861,15100780692),(1863,11363757332347545362452),(1864,8301863596116719902868),(1865,14130701413602044723238),(1867,1116980129031184516),(1868,1117016417277452433),(1869,999917328669073543),(1870,114852638899398225093468189),(1871,15369142405),(1872,77379554422519023688474774),(1875,1679508),(1877,8855265905133464199280),(1879,14093884498192558989367),(1880,11806353092075787255839),(1882,1117016417612955807),(1884,232751467765222564116929134614),(1885,16980385925),(1888,16979828889),(1890,129660762420795607546544150),(1894,716156463525953590),(1895,1139543212447015076),(1897,1121528813937500344),(1898,9445881507354093281437),(1903,14698111124),(1904,11806208975238779346969),(1905,15100780697),(1909,124523528879920601868279825),(1910,1873531533537984534),(1912,1153061706366836926),(1913,15101288596),(1914,14765662413),(1916,9445746397715199697049),(1917,11437553318590417354774),(1918,11437553318590417379350),(1919,93696436884977388666396697),(1920,1139547611097530552),(1921,1139547611097014425),(1922,108203030288100962167349295),(1928,1148554259522642124),(1929,136905304817776),(1931,1013430326641557663),(1932,108203546837467422882717769),(1935,314473646274736963223181254703),(1937,9150670551779823460556),(1938,2576175539736011340463570250334263),(1941,15348154995619142377510),(1944,657599221734236185),(1945,111225344864159682556985361),(1950,7084265880767993774144),(1951,15200626083974951534672),(1957,589388335463103144206827516688267554750470),(1959,1117024664284897353),(1960,124826276857169123925016614),(1963,38386863053417298511839264),(1965,1085497268072390820),(1966,9445818456959310487711),(1968,314470925933343354736255344681),(1972,314471831225602389870454898708),(1973,9150274191577006022788),(1975,139104932864184),(1978,314470925933311831188131192863),(1979,1153045214363574432),(1981,1029997548557217048855180664870),(1982,8302025738897511932049),(1984,7261417109033268289162141384499241),(1986,9445872500154771439775),(1987,11437661439067005837365),(1988,83569393983512),(1994,105558955261977),(1995,100061397041177),(1997,16644243543),(1999,8117414157133615865989),(2002,15033884768),(2003,111225344864161882050240585),(2004,125358352932996),(2006,12282167320),(2007,15033098265),(2009,125908712800453),(2010,4219219100147745516543516301467790),(2013,1008890439170834528),(2014,62870046294216368882516103),(2015,419245490366227133614272204014627229769734),(2020,93997782959210404992327709),(2022,130306893521044),(2025,9408852908468268966041),(2028,141304224686144),(2033,215421213909605466986906886161),(2035,126450683011097),(2037,1080990367291875392),(2038,77380144848943670346965168),(2042,11806488200064071442464),(2043,4219253766397522424581977686638737),(2045,15101100189),(2046,108203030288100962368938063),(2047,136897653973017),(2048,55616491349508640773226512),(2049,14093884491596093415511),(2051,881448370804924729788666781701),(2053,1035947775090065607),(2054,1143996227424518168),(2055,15237582609869884022815),(2056,124826276857168574034927678),(2057,21104029996757999467943174895263260718),(2058,105559626539072),(2061,4685909879623765975069),(2062,4686035998006323879967),(2063,314474553079777614144354091049),(2067,255046176679795871702692831273),(2068,11806425149670160539665),(2070,126457864577158),(2072,118207298977924),(2075,139646433157145),(2078,93695551441256352915464217),(2080,7637744768020833730696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e3a784690ea9 0x1b0c32e8f511e7d 0x20c34d86af15b6 0x2b8c545854d092e) (w 0x182c281889a8143 0x14bc57189990842 0x96c01780151516 0x19c12d80a10b16)) (q (w 0x1bd457183c715c2 0x542e0856b0e3e 0x1f444ba81d100de 0x14bc4c08723158a) (w 0x5c410d8aad1516 0x50c1f2802f1246 0x37e14e804c80cf 0x28431b863d04c6))) (q (q (w 0x153404184f31c52 0x172c5328ae11bca 0x1842538ae30842 0x2a2c29780670e3e) (w 0x2b144cc8923155a 0x2604017801512ea 0xf943e8872300de 0x19e0a181710436)) (q (w 0x2c72037c18b1059 0x2b12041c6a30b22 0x24ec5d540a18cba 0x57c09b81410032) (w 0x7bc0f1895281f7 0x7ac04289028253 0x24020adc95312fa 0x75c0ef8019010a)))) (q (q (q (w 0x396c0b9813702b6 0xe1c08781d102da 0x640878e908033 0xe1c6384019870e) (w 0xe1c07d80190af6 0x644220815302fa 0x15ec0e881730032 0x25f200cc3870032)) (q (w 0x281207dc8d103c6 0x3ec5f1815b9a4a 0x74409e8141026e 0x5b200cc019070e) (w 0x43c0e88019070e 0x69c29f8fbc8033 0x16443581c70026 0x3ee058811306fa))) (q (q (w 0x647d281f31f59 0x14fc2d181b482f7 0x25c7188b950a72 0x33a0bec0b70222) (w 0x44468c8097120e 0x44c0a38e9904e2 0x2de21c80b70e36 0x2de05b800b1af5)) (q (w 0x33e4cc81dd1299 0x7440bd80b70e36 0x647d640b78032 0x7c438d8922828f) (w 0x2de05b81a7828e 0x15c75a809b1f79 0x2c404c84370302 0x244a04cc54113b2))))) (q (q (q (q (w 0x8b40898e1b0136 0x1c941c0886b04e2 0x29ca0c0c0990a82 0x10dc3dc824b10ee) (w 0x2640c081b58872 0x27640da409993b2 0x31a40be8a728303 0xe04138822d1ce2)) (q (w 0x26407f81810e4a 0x3ec17483648133 0xd8a07dc38100ae 0xfec6b18c63107a) (w 0x3ec21c84370f72 0x1c05888991d32 0x1c6c4cc89d90132 0x2dc0d3814703ba))) (q (q (w 0x253204cc1d102f6 0x1c6c05bc97503ce 0x2da04cc0190132 0x302404c83890032) (w 0x641c48aac8033 0x6604c814703e6 0x86c5b18ba10551 0x8445b40998b3e)) (q (w 0x278424240fb8166 0x23441a88d0281ff 0x3ee539888d01f6 0x3ec6cd802f14e5) (w 0x2c26384d3099a 0x3f245fe889081f7 0x21b438a82e704c6 0x13449c854d116e)))) (q (q (q (w 0x244c1c68f030e36 0x134c26680ff0b36 0x220c446800b098e 0x3ee07f8d0101f6) (w 0x3fc2a685711439 0x133444680fb118a 0x40c444e40fb8016 0x17dc74d40fb81f6)) (q (w 0x5ee28683b2828f 0x2bd20bec6571ff9 0x85450441818d2a 0x57e0b1815e834f) (w 0x2f1a0dac2071ef9 0xe4c62f41c78cbe 0x7c61e88cd083ab 0x374a0f9c6cf1e3d))) (q (q (w 0x1c445f842238d1e 0x8ae34882aa844f 0x33aa116c2131a55 0xf442bf424b8d96) (w 0x9860ef8d2c84af 0x2aa212fc49d04bd 0xf4436f426f8e62 0x7632d801c84e3)) (q (w 0xbba0a2c02f0289 0x1d340c1428b83be 0x88611a82208307 0x303214ac2bd0611) (w 0xe9c026429d868a 0x132155c72f054f 0xcb402642bd8d06 0xb76198804c8587)))))) (q (q (q (q (q (w 0x132121c2430099 0xcec02642e78642 0xbbe340804c85d3 0x132179c67f0099) (w 0xe4402642f58cea 0xbee1d1804c85f3 0x132184c3950099 0xc94026431f867a)) (q (w 0xc8e191804c8643 0x132148c2910099 0x224026408b8116 0x21e043804c8113) (w 0x132040c0810099 0xe3c0264247848e 0x9ce139804c864b 0x13213ac2750099))) (q (q (w 0xa64026432d873a 0xa5e14b804c8533 0x13214fc29f0099 0x9ec12a404d8536) (w 0x94613d825084ab 0x1a2a14dc27b0759 0x9ec343433184f6 0x23e13d808e8667)) (q (w 0xeaa19cc27b0751 0x3fec08c427b84f6 0xb4412841198aa2 0x52a168c63f0c86) (w 0x3b4c3d1433b8e42 0xbb613382ec867b 0x3b4a1a8c3870f61 0x1e8c1a9c2a7057a)))) (q (q (q (w 0x3ec39e80ff0b36 0x1c5c1af84d3098e 0x21b21aec15314e6 0x22dc16883d10422) (w 0x3fc07d8393073e 0xbc4418717117e 0x166c19e835d14e6 0x131c07d873d01fe)) (q (w 0x29cc38b835f09a6 0x3fc680421182a6 0x127438d824485a3 0xf4443f8717117e) (w 0xb44017888301f6 0x166c108867d06ba 0x1c6402240fb94e6 0xbc44182d101f6))) (q (q (w 0x3fc08c404594e6 0x15d443f40fb808a 0x11446280fb11a2 0x3fe2b9809081f7) (w 0x273c0228f311189 0xc24238411994e6 0x25140178a468423 0xc8415a42458e2e)) (q (w 0x22c45d642d185ba 0x179411442dd91f6 0x35402a80d08453 0xc863c789ca80ab) (w 0x1a6c17a8885051d 0x1cc46d587411572 0x26d400a428f8e22 0x28d4570899915c6))))) (q (q (q (q (w 0x1df43c48a9d129a 0xdfa17ac3210f1e 0x22443e43218b1e 0x5c40a08118867b) (w 0x15c08c41418fca 0x2ec08c40578282 0x24421afc14106bb 0x2ec03343718112)) (q (w 0xdf6059893480cf 0x4621c1c0fd0231 0x384209dc13b026a 0xe2632e807b0632) (w 0x36121c6c7151559 0x2bec5d283770ac2 0x29a414e438f84c6 0x1ccc35188651022))) (q (q (w 0xf4438887430e8a 0xe462058220853b 0xe4e2dc84910aa9 0xd14665838f103d) (w 0x34521c7c65b0c52 0xdcc4478e2b0722 0x207c4128afb100a 0x87a1c8c263068a)) (q (w 0xe560b7816d0116 0x38621cbc7191559 0x45c74f43999cfe 0x153c5e48364873b) (w 0x2ab42b98c648747 0xd3c5a043a594fe 0xd1c04743a78176 0x17c0e743a98f76)))) (q (q (q (w 0x19a1d6c56d0757 0x1152003c007069e 0x3eec0b940678742 0x25040178aac8743) (w 0x24621d7ca43074a 0x2e6c10584170c32 0xebc1c68ab112d2 0x394c6e485fc8417)) (q (w 0x125468043b39626 0x5c413d810a878f 0x196453f43e582d6 0xf9e5568717154a) (w 0xe34558819f021d 0x67e0e880e7075e 0xf441eb857b12d1 0x5c438c8a91033e))) (q (q (w 0x1c6c51483af02de 0x39c655419f955a 0x20b40e88b8d02d6 0xe7c13184550366) (w 0x1c5c552819f054e 0x2ab438d8a290826 0x67e1d7838d1562 0x30e45c6827f17e5)) (q (w 0x11541e88711105a 0x9fe20982a7073e 0xebc1e8806f1df9 0xfd61c68ab10e62) (w 0xc0c7ab84e51965 0x98c21a830d03d2 0x9241df8e0f182a 0x5cc1b3836503a2))))))) (q (q (q (q (q (q (w 0x2a441fa810f0826 0x67c08d827f0e32 0xe345588aa714ba 0x28a438b8aa5075e) (w 0x2ab41f38aa30e36 0x2aac3bf82aa833f 0x1c5c552865d0cc2 0x67c5578a7f0caa)) (q (w 0x38ec0a0419f955a 0x43c3ad872e8283 0x148c377427f873e 0x19f435788051d9e) (w 0x115455186c11062 0x2a4413f90270362 0xe34558841314fe 0x1c6c5148263075e))) (q (q (w 0x1c6438b8aa50efe 0x12f43ff82868607 0x104c131819d05b6 0x2aac0ab819d8632) (w 0xebc5528a7f05b7 0x2abc181838d1562 0xc365568717033e 0x55a16dc30305b5)) (q (w 0x2ac41d786b90826 0xc0e38b8aa5071a 0xecc382811b1df5 0x1c9c51484130b62) (w 0x2bec58983031522 0xe3455886c3075e 0xe821f3c717154a 0x28a21d0ce5103fe)))) (q (q (q (w 0x37c38d82491eea 0x33c4551825b05de 0x263c2eb84171292 0xe5c548849d0742) (w 0xf9c4648b551232 0xebc1c68ab10d86 0x2ab40cf8717154a 0xaaa06fc30d1766)) (q (w 0x29fa1d0c77f057a 0xc341d08aab01be 0x2bda06fcaad155e 0x58434e84b1096a) (w 0x29fc55186290e1e 0x1b0c3cc82ab05de 0x1cf438b8aa50dba 0xebc220838d1562))) (q (q (w 0x62c08783a28557 0xc0414f430d95fe 0x3dec22483e784b6 0x2a440f8830d1086) (w 0x1c6c51487190826 0xe345588731075e 0xaac55582bd1766 0x1c5c5528629033e)) (q (w 0xaae06f870f155a 0x2bba1fac249133d 0x20b447a8efb0abe 0x7c41fa818b068a) (w 0x1c6c5488a290826 0xebc1558aa30e32 0x2ecc1c68ab10e62 0x82a155caad01be))))) (q (q (q (q (w 0x5bc0b9811b18fe 0x2ac420989690af6 0x28a413183af071a 0xaac38b8aa51f4a) (w 0xde2105caad073e 0x5cc08d81d11776 0x82c1eb810f02de 0x2ac420980df073e)) (q (w 0x28a413183af071a 0x2ab438b8aa51f4a 0x139408a420b8556 0x2cac4208e351426) (w 0x2f2c57d88ef11fa 0x115400e87cd17ca 0x82c1e88711068a 0x98c49286cf0d86))) (q (q (w 0xaac7d28a290826 0x29740cf80df0e62 0x1c5c55283af154e 0x37e1c68ab1155a) (w 0x42e085824706d5 0x25020cfc74b165d 0x37e06f820b874a 0xdca155c3b31081)) (q (w 0x1ffc1868afb0dfe 0x7c411782851002 0x88a0f8c39f133e 0x210471a8a1309ca) (w 0x2f9457d88ef0afa 0xd1422a87cd1796 0x1b340f8871107a2 0x104c131819d124a)))) (q (q (q (w 0x37c03483af14ba 0x19841c68ab10e62 0x2ab438b8aa514fe 0x2ab40ab83a51282) (w 0x29fc33082da82af 0x1c5c5528157155e 0xebc1c68ab1155a 0x1ffa0abc3a51282)) (q (w 0xa1c2ae85611bc2 0x676131865b1bc6 0x29fc46890271bdd 0xc5c48c808500fe) (w 0x2ab438b8aa5033a 0x18b47d28a290826 0x2ac41d2894102ae 0x37c03483af071a))) (q (q (w 0x2f7a03fc3971522 0xe5c54880df0116 0x3eec6f6415780fe 0x1fc06f80bb0112) (w 0x56a0cec62d0416 0xd1460781d113a2 0x2ecc1778fbb07ea 0x2ec04488d11676)) (q (w 0x1cc40ce8aa30416 0x1fc1cb8a9101be 0xe34558841302ae 0xc0c77540df875e) (w 0x2aac53f865d0d86 0xebc1c68ab10742 0x2a940ab891900fe 0xe5c5488aad0e2e)))))) (q (q (q (q (q (w 0x2a4406f8aaf17be 0x1c6c59d407f872e 0xe5c548807f1452 0x1fdc3618e9280ff) (w 0x1b3c6a740df8cba 0x98c4344157882a 0x8ec319415b8cbe 0x1aa465387110d52)) (q (w 0x3fb20cec71107b6 0x90c15041f18a16 0x1661398059056a 0x3400980170231) (w 0x90e2f28b048417 0x1bb4379865305a1 0xd3c10d847885a3 0xc0e1a789cc85b7))) (q (q (w 0x3400b801301f5 0xedc20380990f56 0x10cc16d83031666 0x541a7821b0016) (w 0x9cc046400d85d2 0x5e02c82988027 0x1662cf85e10c45 0x82a046c5370415)) (q (w 0x167c10540999666 0x3be459986210a6e 0x335c105430d8436 0xdce1048b5d1742) (w 0x18341c58ce700ad 0xe2c19e835e871b 0x2621afc21b0c1a 0x82a1cbccd71eee)))) (q (q (q (w 0xd321d2cba10bda 0x22407d43af8466 0x2d42d940fb8176 0x2d602a80d30136) (w 0x2d429f85390b65 0xdf61be894e87eb 0xc21fbc31d1e65 0x4d407d4031841e)) (q (w 0xd41b4413582e6 0x338c02b40358222 0xb2400c844e80af 0x287c00a89348223) (w 0xfe61a28a668593 0xfee52280151285 0x166a201c3d10f99 0x82a040c081010e))) (q (q (w 0xbcc02640878b4a 0x18c255441d8492 0x434022406380be 0x22c5738173008b) (w 0x3a9a0f6c1d103da 0x7644c24425821e 0x962094c12912be 0x8043a341d985e6)) (q (w 0x2dea12cc00b069e 0xa121a7ccb50846 0x12a132c06d04ca 0x197449e44239d82) (w 0x1c642114429928a 0x1c4c6d683bc8847 0x3644248842d9572 0x10de1178ece8867))))) (q (q (q (q (w 0x2e3455c8b6d05e6 0x21646d688430e26 0x7bc1e78727146a 0x1c7c571854f01ce) (w 0x1c7c571443992ea 0x21642098bd688af 0x1c9c2b68a350932 0x1c8c5628433079e)) (q (w 0x26640a481ef079e 0x153c2a680e72036 0x10e456d84571cfe 0x284545443392ea) (w 0x10e456d872308bb 0x108e211858b0866 0xf3c11f86f91b59 0x216406c8dac8867))) (q (q (w 0x1c6421140d9879e 0x10e6309894c8847 0x47c663446192ea 0x11866ae846088cb) (w 0x108c57085950b16 0x11961a284648847 0x23d2211c7190845 0x1c6423044698316)) (q (w 0x17ca230c58b0b2a 0x98c5ea446f8bee 0x1c9c0798a3488e7 0xf3c0f7871f15c6) (w 0x2b145708ec112ea 0x253423084230e46 0x28aa079c7191aba 0x3e1c1d944238e36)))) (q (q (q (w 0x112a230c41315f6 0x14fc10544759ad6 0x105c4c144798a72 0x11f618c901f0d32) (w 0x2572241c6b31c89 0x11d2242c97302b6 0x6b41cb4487882e 0x1466a180510f0a)) (q (w 0x9bc23a84e50561 0x2b3c4cc80cf082e 0x1cc41e8894d14e2 0xac63918ac484df) (w 0x33c64185a909ad 0x248c1e0848d83a2 0x118420988411826 0x2845628727146a))) (q (q (w 0x2b8c56d88630e46 0x1cf438f80510982 0x25340c88acf0b16 0x1c640798aad1516) (w 0x14dc45489128783 0x9bc2f4881b0a7a 0x2b840798aad0322 0xef2137c7190782)) (q (w 0x248c81488430316 0x9bc56d87951612 0x11042c587590e62 0xf440798aad129a) (w 0x115c38c83c115c2 0x25c08c426f8e32 0x204109904107ea 0x35404d820a812f)))))))) (q (q (q (q (q (q (q (w 0x2041098e99012e 0x26e5898d4e812f 0x3562c5861304dd 0x266420b8de718e5) (w 0x17042f385e915c6 0x253407880b7079e 0x395c1de421392ea 0x90c105426f959e)) (q (w 0xf063c284e10b42 0x9be4ba80b704dd 0x2b8422b871901aa 0x2ab406a82130782) (w 0x84e2c5871901e6 0x10ca1ccc3990a9d 0x1c8c51a8ac50d86 0x253407880b70e4e))) (q (q (w 0x2b6c06a83f592ea 0x1c6422b87190426 0xf0424182288427 0x326c7d9842c8867) (w 0x75c2ef85e5079e 0x248a216c5e91332 0x2d540e883010146 0x2104464844b0892)) (q (w 0x104c230805f0d86 0x28d42b68ac508ba 0x2a2c0a1805b0e46 0xf3c60e87271d76) (w 0x10cc42a842d15b6 0x3542c580a392ea 0x3cc38c8aad0426 0x1d8c28380f6885b)))) (q (q (q (w 0x1fa458981bf1c12 0x3b407a81951082 0x75c20b8c471922 0x2ab42e085e91332) (w 0x54c1e78acf01e6 0x2b842cb87110426 0x1c6406a8975085a 0x187c2a0892281ef)) (q (w 0x28d472b81d103d6 0x2b3c2c580f70e4e 0x10b457080f3155a 0x3de38c80d512ea) (w 0x8a44cc841705ed 0x2a2c1e785c10bd2 0x74472b41bf95b6 0x6fc3938621146a))) (q (q (w 0x10b457080f70f2a 0x2b3c220858b0eb2 0x1c6455680d512ea 0x35638c845701e6) (w 0x1e3415e82fb0e5d 0x3de131819281e7 0x1c4c453847f0039 0x1b0c20481b08327)) (q (w 0x3ae36180ea837f 0x2cf2109cd5d1559 0x65c1ac42f79fb2 0x10844168eb9171a) (w 0x3c41a28c59023e 0x10b60258aac832f 0x2cc51a44338e32 0x11ac598447f8042))))) (q (q (q (q (w 0x28d433c8ac51916 0x1c9c00787230ada 0x18042c5854f0732 0x293c23f8ae1129a) (w 0x3772241c43301aa 0xef2247c5df0bca 0x17a44cc81d3032e 0x2b840cbc7110b82)) (q (w 0x120c06a8a4f08fe 0x2b6c2198975129a 0x377c089900a8907 0x2b142358999092f) (w 0x1c9c2488a350e46 0x129e56d89f70a9a 0x2bfc71188b90549 0x1b8446988cb1856))) (q (q (w 0x19bc2cc86c91116 0x39b415842a58d3a 0x1c8c24b44ab8afa 0x12ac15284d91cfe) (w 0x18043938a351a42 0x6443988a71159e 0x8542c5861f0a3e 0x293c23f8ae10d3a)) (q (w 0xac2152cadb01aa 0x26643938a3508d6 0x129c55c8f4f054a 0x2b8456d858b0c3e) (w 0x354527821508fe 0x10c41de42a59516 0xa942e085e91332 0x354527847f15c2)))) (q (q (q (w 0x10cc571894d0906 0x17645bd42a58e3e 0x11ae253861e8863 0x153c1cc800f0cf1) (w 0x10cc3c8858b0486 0x3e15280d5149e 0x3c121c215072d 0x35452784330f22)) (q (w 0x65c4ba400f854a 0x2b8c4a6847f15c2 0x3545278433001e 0x293c15287910486) (w 0x1c6438f843301aa 0x39fc0038382801f 0x22c14f41978a9e 0xa9612d83011246))) (q (q (w 0x65a1c1c0890799 0x293c00783998b16 0x6fc031443381aa 0x51c2378ddf15c6) (w 0x1174562871f0402 0x12443938a3515b6 0x6fe2e58dca80c7 0x2ae4031899908ae)) (q (w 0x1c9c51a83450a4e 0x1c8c2448119158a 0x39fc2a680e701fa 0x293c007858b0a9e) (w 0x2ab42198adb01aa 0x3f642c58b3c80c7 0x196c2598a3488bb 0x122456287270c52)))))) (q (q (q (q (q (w 0x153c2a680e70e46 0xe6422e8ab90b16 0x293c0078ae100c6 0x4e407d406381aa) (w 0x165430989748733 0x3c2c58aad00c6 0x2b6c1258d7280c7 0x1e4424c841b0e82)) (q (w 0x23bc310856d08aa 0x30ac2478afb174a 0x747478ab9103e 0x2b8c3308a350e62) (w 0xf3438f8ac50e4e 0x162c073810d0e46 0x10cc388821b12c2 0x2b84545858f07ba))) (q (q (w 0x354527800f0cda 0x1e441cb406380c6 0x162c031854e81ab 0x25d42c5861280c7) (w 0x3e38c800f00c6 0x3792031cf050255 0xbdc17986af0c36 0x4ae2208fd905d2)) (q (w 0x92e3888bc31d1d 0xbde2dc85a70415 0xf261e483db101d 0xf6e1e887111be1) (w 0x1cc4219c24b0779 0x2534078800f15c6 0x10b423f8ae107ba 0x189a22ec9750e3e)))) (q (q (q (w 0x28447bb8a151d32 0x123c2354483843a 0x2c74020826c88d7 0x147c0808b0f06ee) (w 0x320c2a787fb1ace 0x72415d89990792 0x2b3c1a28c590496 0x3d3c398871114e2)) (q (w 0x309c472869d1516 0x2ae45ab88ef1856 0x10b42d7894d08d6 0x3ea20e4c00f15b6) (w 0x320c2aa826d9cfe 0x31640e4899901ce 0x23bc6138727146a 0x3c2358ab916ae))) (q (q (w 0x2b6c23f8ae1129a 0x117421685af042a 0x2b8c2f38dea8393 0x293c22e842d0392) (w 0x3c1ee84328393 0x1a7441442bb8e62 0x16bc2358ab9046e 0x3c15d8975042a)) (q (w 0x10b423f8ae1129a 0x3a2c4ba42bb95b6 0x253415d80e701e2 0x10b45458adb0cd2) (w 0x72652781c908ae 0xad215dc00b0855 0x2c5b342b58016 0x10ae0058ca28793))))) (q (q (q (q (w 0x33da219c00b17d9 0x2c5c0445d8016 0x41e005810688d7 0x1a4a213c00b084d) (w 0x2c1f644978016 0x129e0058fb487db 0x282a255c00b0a55 0x2c19544ad8016)) (q (w 0xbfe00582fe8657 0x1d1a021c00b0085 0x2c0c144b18016 0x5e00580168307) (w 0xe5a005c00b05a1 0x1e443008c591662 0x2c7c40f8afb0392 0x293c23f8ae1068a))) (q (q (w 0xb4622b894d085a 0x1e44168824312e9 0xef42168a4f0392 0x34404f87b28393) (w 0x109c16982d500aa 0x87422e8477085e 0x2b8a02ac7910a82 0xfd40e4409f8e42)) (q (w 0x2baa068cadb08ae 0x2084225851f1b32 0x23246098923091a 0x28436184611082) (w 0x28d43918413158a 0x1c7c2478ae30e4e 0x16d456d894d0392 0x90e0688a8b085a)))) (q (q (q (w 0x350c0738aeb1b59 0x33c1de81c9085a 0x326c7148fa91036 0x2ae4389842d1d76) (w 0x115c12180d10392 0x1c7c654824a8487 0x153c39380e7146a 0x16bc0e483d1001e)) (q (w 0x90c168cae1085a 0x123c1e040d181a2 0x34421682438b5a 0x115c13781c885a7) (w 0x9be16981c995c2 0x9bc0e48c8d0859 0x14416841c981a2 0x1460e480d1085a))) (q (q (w 0x28d458986c31b0d 0x1c8c3938893158a 0x1c7c57185cb0c16 0x369c4cc81ed15b6) (w 0x65c0038cf9095a 0x2a2c2968a4f001e 0x2ab40288b2115b6 0x33e4237854c81a3)) (q (w 0x72609f88c10ada 0x10240e4856b0755 0x1c8c56286c30362 0x2b6c334813f0402) (w 0xac20d8c0511516 0x2ab40d88999037e 0x3efa0d8c3bd15b6 0x99445983051856))))))) (q (q (q (q (q (q (w 0x744d1888908be 0xd1411b87130cd2 0x2a2c5388acf0562 0x6c41de8ab915b6) (w 0x293c4ba80d108ae 0x6c607e80fa81a3 0x6fe09f8b291b4e 0x26640f681c508ad)) (q (w 0x25d40288007037e 0x2ab45708a8b0a5a 0x293c0288b2115b6 0x19cc51a41c581a2) (w 0x20c64f87f70b92 0x29c45678ac50e4e 0x1c8c3988a8b0a5a 0x270c4728b130e22))) (q (q (w 0x19a45568ae112ea 0x270c47688cf09f2 0x2ab4545852d15c2 0x43474f408392ea) (w 0x71404184568393 0x2162041cadb01a2 0xef41e784611082 0x25d422b80a1158a)) (q (w 0x2ab456d8a8b0106 0x4fc1d540838e46 0x28d421089990022 0x231c20485c10e4e) (w 0x1d0c4728b130fee 0x2b1438f8ae30e62 0x2b84388821b001e 0x2b6c39180510cda)))) (q (q (q (w 0x293c3368ae107ba 0x16b4051401180a2 0x20c56d880b15c2 0x20c008845700a2) (w 0x1c8c1de8ac512ea 0x20e428880e8023 0x1fb4725823b02f1 0xdec41688331142)) (q (w 0xa5c10b825b1246 0x122401e81730236 0x154400d87bb06e2 0x12b438986591bda) (w 0x379455c85cb0842 0x9640cb812b1332 0x2b3c59082e9000e 0x2a2c008897514e2))) (q (q (w 0x1e0288345149e 0x73c55c845319f9 0x15b424c805f040a 0x12c409f8ac51516) (w 0x2ae2068c0510402 0x16dc0c9854d0922 0x5ac67e88b48257 0x2f425683bf0aa2)) (q (w 0x4fc1008d9101a2 0x1bca05ec0510022 0x1d3c240856d02f6 0x12ac35783cd03e2) (w 0x11547e48ab90392 0x244c05e89990842 0x3f6403980070256 0x2ab4527801112ea))))) (q (q (q (q (w 0x1e0288ac5146a 0x3922039cb21037d 0x153c0b58ddf12ee 0x2ae407381c91d4e) (w 0x804039801d1d1e 0x2c4c57e8999027e 0x270c47788e51856 0x1c570871107ba)) (q (w 0x2ab4527897500a2 0x1c8c22b8ac5146a 0x86c06a40078e4e 0x440288a4f000e) (w 0x2e3421b8354800f 0x1ce1e788591086 0xd1407680f50009 0x2ae41798072800b))) (q (q (w 0x2bec5c68005159a 0x2104421826904ce 0x406c209885917aa 0x2b3c2ab871f15c6) (w 0x44028815314e2 0x25d40f78345079e 0x2b3c72b84568023 0x11cc571407383de)) (q (w 0x1cc570871f0022 0x25d40f78345079e 0x28c5714011800e 0x1ce028871f0b5a) (w 0x309c61580051955 0x2f2c0eb88ef04d2 0xf3c2098e571802 0x2b8422b8711068a)))) (q (q (q (w 0x2b3c007855700e6 0x1c4ba815314e2 0x1445628011155a 0x2b8a002c723077a) (w 0xe640b940078e3a 0x14106810905d6 0x1440a98b4f00a2 0x3e407d400f949e)) (q (w 0xd1a008c17102da 0x23c02f900b094e 0x36443dd88c1028e 0x5ac2d385b91226) (w 0x266409f8da70872 0x3b040848ae11806 0x28d4131820d02a6 0x28d41a28ac50e4e))) (q (q (w 0x293c00280510e4e 0x2fa007c457001e 0x3ec05d8d9102fe 0x1c9c0b585b914b6) (w 0x26640fb813f0872 0x3b040848ae1203a 0x1104002805102a6 0x2b8442b83bc80e7)) (q (w 0x2b1400280511d82 0x1c7c0078ae300e6 0x38e41a7400f955a 0x1b3458988971752) (w 0x18644ef88411092 0x105c2e581e3062e 0x14771800e80e7 0x172c019400580a2)))))) (q (q (q (q (q (w 0x1c643918004801f 0xce23c8624800b 0x92c0c581551dd9 0xd1439883db0826) (w 0x25458e405187a2 0x25634e8b570d86 0x28e1b680210671 0x3002007c421001d)) (q (w 0x104c1e8840311de 0x2fe155844e817b 0x2f2068c3cf10b1 0x9e415040bd8e22) (w 0x1c045f240d58532 0xa8c56340f980ce 0x2c7c5de8daa8257 0x142ce415587ba))) (q (q (w 0x12842e981a082ff 0x3ad416f41938e62 0xc7404b8922832f 0x114204bcadb0602) (w 0x146450a41bf8f6e 0x144118a9c838b 0x5cc0868e968393 0x13e20f6c2011652)) (q (w 0x3e20f8cc771636 0xd1424e866104c6 0xa1c12e822081f3 0x19a403c831b0512) (w 0xc646b581108403 0x3f402242058e62 0x3daa106c0b1008b 0x14ec7fb4217810a)))) (q (q (q (w 0x39440228172846f 0x114459a829c8497 0x834069425987a2 0x99609e81ff02d6) (w 0x3a5c1d3804502d9 0x2ab419e821b0376 0xa3a137ca4f1642 0x23f447a8c2b15fe)) (q (w 0x2b8c2eb8cc3009e 0xd140a98005153a 0x724556847f15c2 0xa5a027c99902fe) (w 0x3f402280fb197a 0x28415782ec84f3 0x2a4185871d158a 0x1d1438086a306fe))) (q (q (w 0x2a653883cb0e86 0xa6432a855d097d 0x309c42d837b04b6 0x122405488ef11d6) (w 0x9e45f3855100d2 0xadc16182db059a 0x3bc449184090576 0x167c50a851f1d32)) (q (w 0x17542ac8ef90b16 0x2c841a285c10b9e 0x266409787110436 0x1417a804f153a) (w 0xf740bf826f1516 0x724556847f15c2 0xaea144ca35149e 0xc0c16d8279059a))))) (q (q (q (q (w 0x3bd478842798436 0x293c10d86270c42 0xa3e0bf81c9155a 0x2a63a187330151) (w 0x1fbc63586a309d1 0x122405488ef11da 0xadc16182790aa2 0x3bc449184090576)) (q (w 0x13ec118851f1d32 0x162c2cf8a150b56 0xbd40278289051e 0x2c845678a711516) (w 0xf7456d87110436 0x2ab4527847f15c2 0x7241378999025e 0x1454e8a3502fe))) (q (q (w 0x3b8c556404f92ea 0x5fc0e4804f0153 0x101c13782a8809f 0xb6c23f8303076e) (w 0x5fc027879105d2 0x3452781c9155a 0x5fc027879108fe 0x2a452781c9155a)) (q (w 0x150a006c1c902fe 0x189c11281a51d32 0x11e43f0404f8b5a 0x7ac0cc8923044e) (w 0x13c5708e5704e2 0x80c56d8acf1742 0x2a744ba80cd1332 0x7245568413000a)))) (q (q (q (w 0x24c3ca40a982fe 0x2a7454580a9044f 0x2a657180050882 0x962137ca35001a) (w 0x10246088a6301ea 0x3bc438881eb063a 0x162c570892309f6 0x2ec40278e991226)) (q (w 0x29c45d088e30c42 0xf3c56d8345159e 0x3344cc85ef0406 0x7245568005153a) (w 0x1d9c0e7404f82fe 0x210c0db89230162 0x39c0228cab171a 0x2b8451a800d02d6))) (q (q (w 0x3a5c10185ef0ee2 0x5fc0e48aad09da 0x73c0b3854e839f 0x3a7c74b416782fe) (w 0x3d43d7427182d6 0x6dc531884304b2 0x22c49181eb063a 0x13ec2a2804504e2)) (q (w 0x29c40b3858b142a 0x80c1e78adb159e 0x5fc54e80cd1332 0x13c3b88ae10e22) (w 0x28d4002800d12ea 0x59e0e48aad04de 0x1b9c3d3873511b1 0x30ac465854711de))))))))) (q (q (q (q (q (q (q (q (w 0x32ac12b8041104e 0x153c38880e7008a 0x147c23c858902ea 0x8ec2f782030c3e) (w 0xd1434e8bf7047a 0x102c528822a84af 0x32ac22486e301da 0x309c61588cf0602)) (q (w 0x23bc47680d31096 0x185464e84fb0172 0x22c12b858b142a 0x2fdc491823b047a) (w 0x2ae47a7869d1356 0x2b6c1a28acf14e2 0x3344cc8203079e 0x2b8454e8a8b02fe))) (q (q (w 0x344ba804f0ee2 0x2ab41378a35000a 0x390407d423b8392 0x80c27681cf1d2e) (w 0x73e0bf81c9155a 0x9c40b680891d2d 0x73c50a8545008a 0x2b6c027823b02ce)) (q (w 0x25d406689990406 0x140068a9d146a 0x9bc0e48aad02fe 0x189c1128e3282cf) (w 0x3a5c3e741cf9742 0x63c5c589f701f6 0x28d400281cf0f2a 0x16bc107800d0882)))) (q (q (q (w 0x72455681671756 0x3abc570423b82fe 0x175c613809311fa 0x2b8c11d89991cb2) (w 0x140068a35153a 0x2ae47a78c888477 0x3a641e882711246 0x38c30f8ae101f6)) (q (w 0x17d476a85ef0ee2 0x16bc545820f15b6 0x5fc08481c9155a 0x189c2758f1081c7) (w 0x37a404b423d8c42 0x1dc457089a11b42 0x104457d8841047a 0x8ec07189991cb2))) (q (q (w 0x2a742d78bab0212 0x83c002800d146a 0x5fc0e48aad02ce 0x83452d40979516) (w 0x80c18f808b1ac2 0x2ccc5d08f2281c7 0x59e10187791646 0x70c05c8a150c3d)) (q (w 0xc7c0458d6101c6 0x395c0f589230a82 0xe6c570816715c6 0x110451a8acf0406) (w 0x7245568097001a 0x3344cc40e382fe 0x340028a9d01c6 0x3c8c30f40e3946a))))) (q (q (q (q (w 0x124c01b8eb50566 0x4245d585af041e 0x1f3c6d080fa8387 0x72455681c31d2e) (w 0x1de411e41c382fe 0x309c47e8d5115c6 0x2b840e189991cb2 0x83c2d78bab0aca)) (q (w 0x1454e80e312ea 0x28d40e48aad02fe 0x502006c097001a 0xc941018e910362) (w 0x140498a9c812f 0x27a0d8ca8b01c7 0xf3c0e1cae11a96 0x50410c8923063a))) (q (q (w 0x26640eb8a9d15b6 0x2ab41af8a4f012e 0x5fc00683250392 0x8364ba81b1000a) (w 0x3f40648d430385 0xf3c0eb820d01f6 0xdb40028a9d12ea 0x26641af8a4f15b6)) (q (w 0x724556800d012e 0x4dc07d40c982fe 0x32410780110282 0x3419281c9155a) (w 0xd7c0bf40c982fe 0x70e00681c9155a 0xc0414b81d9053d 0x2a74571843d1a96)))) (q (q (q (w 0x5fc0068325000a 0x1c844cc8a4f0192 0x5bc02282750702 0xf3c0e8809706e2) (w 0xc940a0820f12ea 0x5fc0e48aad001a 0x31aa064c1c3149e 0x23f42cb83130fde)) (q (w 0x35442eb8d171a96 0x32408d809f082e 0xf3c0d88ae10e22 0x864107892312ea) (w 0x2b3c538814103a2 0x293c1928005153a 0x3404b89990386 0x3260bf81c9155a))) (q (q (w 0x1fbc08e83b516f5 0x163c2cb83070626 0x1cc46a588fd11ea 0x77c20b8d511a2e) (w 0x25d404f83d10e22 0x5b45708175041e 0x4dc4918d4301ca 0x32407d808b01fa)) (q (w 0x2b3c53880971332 0x7245568005153a 0x293c0bf800d064a 0x19a47c0400d8386) (w 0x3c5c46b8282812f 0x12440e78fb31d6a 0x28542a680c9942a 0x266410d80450a8a)))))) (q (q (q (q (q (w 0x2ae40c88a35136a 0x11fc570800d125e 0x2ab40028a9d15b6 0x23a07dc17f0392) (w 0xea4489411d8f76 0x4de0b581cb1dbe 0x32c04780090775 0x11645d0862508f2)) (q (w 0x3ad410d816b026e 0x3242aa40099b06 0x3ec0048545142a 0x86c0c8892f1572) (w 0x2b844da899902fe 0x340e48aad08fe 0x1454e8a3515b6 0x32677189748013))) (q (q (w 0x724556817f0012 0x1d0c68d81768013 0x8d409386e50dce 0x7c457d88cf11de) (w 0x207c4128c2b17b2 0x248c747831b0a62 0x25d410b892f07ba 0x5b43e880e701fa)) (q (w 0x2a745678a7103da 0x86c0068669000a 0x2b84398871102fe 0x240e48aad08fe) (w 0x11fc57089b51332 0x2a2c0e48aad153a 0x2656d8a35000a 0x2a4065c20f05d5)))) (q (q (q (w 0x2b8c0048a4f04f6 0x340e48aad02fe 0x14fc7e94009946a 0x3ee38e8ac48153) (w 0x51440f8afb18a6 0x5fc0e68999025e 0xf740028a9d146a 0x3413d847f15c2)) (q (w 0x47209bc1c9155a 0x4760bf800d0186 0x18943b5850f1429 0x5163be821b0ab2) (w 0x11e2054c5ab0151 0x86c05482311de6 0x12fc2ae817882df 0x20cc244885d0fda))) (q (q (w 0x2c4415b85511062 0x5d60a284090576 0x134455c8d83140e 0x248c18d8531023a) (w 0x3d40b5806902de 0x29c41ee813701ce 0x2a2c56d8669159e 0x4bc23f8ae10436)) (q (w 0x3413d81cd1332 0x5fc0e48aad0012 0x4760028a9d146a 0x4de2d7823d1755) (w 0x1df408e816f92ea 0x24006827b0436 0x4760bf81c9155a 0x2bec40280dd0401))))) (q (q (q (q (w 0x207c41288271246 0x31f474782170832 0x39c07e871107ba 0x5b4570899912ea) (w 0x11fc0e687d102e2 0x1454e8acf0436 0x2ab456d8345001a 0x248a0e1c17f0392)) (q (w 0x32ac10b8b8d0596 0x2b840b680e701fa 0x26643b88203164e 0x2b6c54e80cd009e) (w 0x293c0bf81c9155a 0x28d4004811d0386 0x25d2004c0051516 0x5fc08e80090196))) (q (q (w 0x49a004c1c9155a 0x30ac5f98e8f01da 0x1d0c47788e5184e 0x24bc55c84ed0b16) (w 0x2a745678a7107ba 0x1cc4388800d000a 0x7b200dc17f0036 0xb8c3df803708c6)) (q (w 0x6c4ba85af1756 0x86c249810d1d6a 0x2ab423f8ae102fe 0x26d44cc8e970392) (w 0x5fc51a8005153a 0x724556847f15c2 0x3c4405489228037 0x201406e81450402)))) (q (q (q (w 0x209c204841915f6 0x3a3c63e881f104a 0x5fc0028a9d159e 0xf743888345001a) (w 0x724556847f15c2 0x360c7888174806f 0xc6c29884d11572 0x2b3c538892300f2)) (q (w 0x343348005153a 0x39c23f8ae107ba 0x7344cc803701ea 0x2b6c0e48aad02fe) (w 0x137c23c40379516 0x86c05482311e22 0x13c01b816e809f 0x2ab43be817f0436))) (q (q (w 0x28d400d8ae30392 0x6e004811b15b6 0x26641018ce71d2d 0x2451a8a9d019a) (w 0x6c13d8005149e 0x5fc0e48aad001a 0x724556817f0192 0x1240e2802a8013)) (q (w 0x1b0419f85410986 0x5e43b28ab91246 0x1fb447e8ccb07f2 0x20cc61380f5171a) (w 0x10845888c7d105a 0x170475a8999025e 0xc34388873107ba 0x11fc3c8880715c2))))))) (q (q (q (q (q (q (w 0x2a745678a710436 0x724556800d000a 0x248a00dc97502fe 0x80c10c89991fc6) (w 0x2ab40bf8005153a 0x3da2015c00d0392 0x39c02287111616 0x15940b8816d15c2)) (q (w 0x293c13d83cf0056 0x28d400689750036 0x3b8c0bf81c9155a 0xde0bf81c9155a) (w 0x2b845c68aff1ae1 0xac77d8565105a 0x2b3c4ba801b149e 0x3b8c1a281c9155a))) (q (q (w 0x2451a80370236 0x6e0bf81c9155a 0x86c4038f110619 0x1f4c49140378ef2) (w 0x237c59983171e22 0x340028a9d0056 0x293c0b389990ef2 0x5fc0e48aad006e)) (q (w 0x25d410781368057 0x6c57187790056 0x28d40e48aad02fe 0x1b2c7a540098012) (w 0x175c6ad806511fa 0x102421780411332 0x5b402b808f01ce 0x2a745678a7119c6)))) (q (q (q (w 0xe2c10d8669000a 0x2b841ee87110012 0xc6c0e48aad08fe 0x85c4918531001a) (w 0x255a00dca8b02fe 0x18340a0801b0f76 0x2ab4004821b0716 0x2b8200dc17f0392)) (q (w 0x266406d802b81c6 0x1454e81d10406 0x2b8c0e48aad02fe 0x1e540e7854c806f) (w 0xdc0e48aad0362 0x2b8c00d8a4f079e 0x442020ca8b15b6 0x3a8447784091096))) (q (q (w 0x2b843ca87111802 0x1042c58a150b5a 0xc640e48aad0012 0x293c1e78037001a) (w 0x2a2c56d8ae30036 0x175c102802a806f 0x24545800d082e 0xae0028a9d15c6)) (q (w 0xac4cc813d006d 0x240bf801b149e 0x29ca00dcae315b6 0x18345f38e5b0f7e) (w 0x4242d7820f0716 0x2a7411381ce806f 0x2eac2d7820f1516 0x7245568009006e))))) (q (q (q (q (w 0x2b82020c00502fe 0x1044cc40498126 0x25d401b8a4f0056 0x724556817f0036) (w 0x243908adb0012 0x248c12980488037 0x80c10c8a4f1332 0x5fc0028a9d0436)) (q (w 0xae0e48aad001a 0x88c05586cd0a11 0x238431387410a3e 0x162c2c7859715fe) (w 0x2c5c15b88f511f2 0xe34204842715de 0x201c2e08eb51332 0x245388791061a))) (q (q (w 0x1c44330849d0dba 0x1594570873107ba 0x6c0028a9d001a 0x2a2c4ba8ac50056) (w 0x2b8c0bf81c9155a 0x163c2cb8292806f 0x200c0ab8c010f4a 0x21145898aff14aa)) (q (w 0x283c6ba88411086 0xdc527831703d6 0x2b8438883dd0e62 0x2ab45678a710aca) (w 0x198400d86dd0392 0x25d45718ac50056 0x248c545800d00f2 0xe2c19f8054806f)))) (q (q (q (w 0x2ae44708f2a8083 0x96c37582510c8e 0x99416b809d09ea 0x11410b872d178a) (w 0x240028a9d01fa 0x5a4545800d0cc2 0x6c2a081970926 0x1260e48aad02fe)) (q (w 0x2b407281850655 0x13d432982171c36 0x1242aa8d8302d6 0x140da81970952) (w 0xf7401b8541001a 0xac00d856515c2 0x2ab45458ae3158a 0x364ba817f0392))) (q (q (w 0x353a024c1d701b5 0x1024589851d0d82 0x21ac05c88e504ee 0x285460085450bda) (w 0x266409e800d0b16 0x2b8438883dd0092 0xac0028a9d0aca 0x1504545897515c6)) (q (w 0x6c01b8041149e 0x5fc0e48aad0012 0x343928008801b 0x343908008801b) (w 0x2ccc78887d28013 0x22006c2190ef2 0x242d7817f0c26 0x293a004c1c9155a)))))) (q (q (q (q (q (w 0x395a00dcae108fe 0xf641ad402b83d6 0x15bc48a403786ae 0x1bda020c9171232) (w 0x156002804f896e 0xbbc320405780fe 0x347c20981da80cb 0x17144c581ff0082)) (q (w 0x28fc54783cf2036 0x7442b78a831512 0x8c03f8521005e 0x2438b800500ae) (w 0x1a6c0328abc8083 0x1f6002807c80cb 0x39c68f82a72001 0x2406c841302b6))) (q (q (w 0x8c2e281ef079e 0x2a3c0ed901b000a 0x405403e8a831512 0x140118521005e) (w 0x15c03f80090e2e 0x10600487150082 0x1f604582a70495 0x25444ce892703fe)) (q (w 0x251c0178a488127 0x294c0178950813b 0x35cc37c89048153 0x223c1108561006e) (w 0x107c20d83770262 0x20e47b08a4b103e 0x197c361834504c6 0x250c0178a44806f)))) (q (q (q (w 0xbbc0aa8a928157 0x1c454f872f16de 0x48c1a28009000a 0x2b6004878f000a) (w 0x2a64180820908ed 0x115462982870812 0x2014056807b04c6 0x3a3c40f882515f6)) (q (w 0x1c5c54a865d01e2 0x48c0388a9f07ba 0x36fc004878f000a 0x1454d8a7d1482) (w 0xbec7ca40ad8012 0x1dec05680c99ede 0x32e00480410c02 0x32c19c81a31f2d))) (q (q (w 0x1dec0568f6f02a6 0x32e00480410c02 0xd1454781551501 0x1c5439782ef0ae6) (w 0x3667ca878f05f6 0x3762eb82e11a15 0x3f9a06cc0d91f2d 0x3a3c40f8afb18a6)) (q (w 0x16ac1d240e3824a 0x38c7cb40fd8c4e 0x2438b80ad01e2 0x36466a40e387ba) (w 0x2b400480cb01c6 0x2cc7ca40ad8082 0x22059c6010ef6 0x2b605680cb8e36))))) (q (q (q (q (w 0x1dec01781a306f9 0xdc52640d98c02 0x17040d28a070152 0x59402286210c4e) (w 0x2d3c06c8a1f126e 0x1c42d68f6f1a86 0x1804002877b164a 0x2404e824512c2)) (q (w 0x3c6011893e81c7 0x17342cb819d14f1 0x25431481930eae 0xbbc39880ab0342) (w 0x2d3c38a872f0152 0xf74388809d12c2 0x91400280f1093a 0x2e8401940ab8012))) (q (q (w 0x24ac6ce85c11a66 0x18040a880371972 0x1c54054403392c2 0x2740558033006f) (w 0x127438b84290f1e 0x14078802f127a 0xbc49a8009048a 0x10405680e30012)) (q (w 0x1d042e9837e8067 0x23bc46390031382 0xd6440f8c2b1626 0x1b0c1a287110b26) (w 0x3c44b080ab8e62 0x4360048245000a 0x5cc0b680891e79 0x65476241118406)))) (q (q (q (w 0x316c09782dd0332 0x4444c285d70842 0x1c54054810d01ce 0x12741ee8711169e) (w 0x24dc122800501e2 0x106c73e410d8012 0x164c45980ed01ea 0x1cc404b80ab01be)) (q (w 0x98c24e83dd0e22 0x2744b0810d006e 0x3c451f87171fd6 0x240568245000a) (w 0x38c0198a1f0082 0x252a019c041015a 0xca055ca4d005e 0x2405680ab0196))) (q (q (w 0x1dec40587dc8067 0x140388a95144e 0x2b630080090e2e 0x4941f084131671) (w 0x2b40f38573144a 0x2b600480410066 0x2a6a071c80b1671 0x32c00280ad19aa)) (q (w 0x25141538f6e815b 0x337c370410d8e2e 0x17f442088c90896 0x254434d86c30826) (w 0xa9c49a87150e9e 0x19743c085ad1ede 0x436086849d021a 0x8940d284790a85)))))))) (q (q (q (q (q (w 0x264c0b28f850c4e 0x3342d68f6f1a86 0x3c438b89451b6e 0x4460048781000a) (w 0x23244c188391339 0x1a6c0df8dc303ae 0x17041d28a070e9e 0x189c310851f034a)) (q (w 0x350c19c8165008a 0xf3c22085ad1ede 0x44408ec3190f02 0x1c5c3bd810d1a7a) (w 0x3c41e786010012 0xac564410d800a 0x80c03e8715123a 0x251451680cd1326))) (q (q (w 0x11203ec717157e 0x3b34593816d0176 0xf9a05dc20319ce 0x243467885490116) (w 0x175c1458a6f03ae 0xbbc15380bb1306 0x1d644058b91126a 0x127439e83cf0882)) (q (w 0x1940df40bb80fa 0x14c418e81eb1356 0x33438a80930296 0x1c5451c4065879e) (w 0x197405d80650127 0x66472b406580fa 0x28b424580bd1992 0x32cc5d6407d8e2e)))) (q (q (q (w 0x1a943518ba51626 0xc646b78c191082 0x407c20a840d0e62 0x11e407e86248177) (w 0x3b3205ec2031742 0x1140b68173010a 0x243405e872b1ca2 0x24d410180bb03d6)) (q (w 0x25841e7880b08fa 0xdfc20581b2810b 0x1d0c71a858f0332 0x35cc38086c50d8e) (w 0x2b4c45988ef1b0a 0x299c1ac80ed01ea 0xf3c1a282630722 0x127404280930e22))) (q (q (w 0xc64236896100fa 0x4340328d3d0e2e 0xcc02080090e2e 0x19600280ad01e2) (w 0x3dbc1538d3d0239 0x1c5c54186010ef6 0x289449e80e30012 0x2438b80651506)) (q (w 0x32c05680330082 0x89405e8d0e80cb 0x3340b289970c4e 0x28cc2d68f6f1a86) (w 0x18043bd87810e36 0x12450c407d8012 0x2b2c1e78f130056 0x1e46eb8a0e8057))))) (q (w 0x265c05e89211406 0xa9c1318441019a 0x34f438b8ac30056 0x1c5c01582a70e56) (w 0x252c03e80091512 0x1405680f100ca 0x15c0410066 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1031430429889372212),(1,1121520012541624372),(2,1761333),(3,16644890750),(4,2031669),(5,5192910949640875522083311016607930),(6,9408956502805711102097),(7,314466089824173472353328816150),(8,55616491367525793296457768),(9,52896666505286962776145960),(10,12953264180),(11,574460400068223070638363279400),(12,100609676443681),(13,136354542354496),(14,314471832627739589806016340009),(15,14130777965446639697951),(16,139103321989175),(17,14362550358),(18,7261984144513478249273217291558953),(20,128450877253388956818538501),(21,1080949676167307293),(22,1122437),(23,16711688345),(24,8301863581822665949236),(26,8117414157133615767604),(27,136897653899288),(28,314474553079768621790184005663),(29,887310291930628229),(31,38388006967746293205073982),(32,131956428996661),(33,8892344059559383654452),(34,10268876934),(35,26125523834744543262775689672621798926481331822614),(36,38388006850631809420746781),(37,16644243553),(38,8560081975006121230376),(39,14362542177),(40,38388006873149807222235161),(41,129659876868988179732037639),(42,10201342005),(43,15033630773),(44,9445881507354026573984),(45,122060220211335),(46,963854438668697652),(47,15436669071),(48,122060220457095),(49,32702359277124525600797663009032324197346728927276),(50,1080949680059621405),(51,257522661627091298389806456873),(53,6247598716748930789887573974392857),(55,11474437830874998693941),(56,139104932773974),(57,1416241616946047114659289559685935325293830161),(59,136349105725449),(63,1835104),(64,1080944184649654312),(65,1553800149451784236),(67,139103053660364),(68,84121834528808),(69,84122371432488),(70,1085491219885859020),(71,648593671881523241),(72,136902150586440),(74,2576175539736601690325922993635401),(75,886403455692533120557702897705),(76,9445818456959176261792),(77,1860056473481887806),(78,136896378830872),(79,16644497534),(80,1117019159009239113),(81,76472859958707962237067305),(84,1144051203006005272),(85,1121528256127303704),(87,314474553190408538988696821789),(89,75263934130070742792405017),(90,4868318109604165922084120947654791),(91,1116978479695929377),(95,35726045062631087805130783762785108000),(96,38387453520386983515840553),(98,314470925933374897526504087590),(99,37782916774043986040168465),(100,76473745582531751866335257),(103,1116979579207557153),(104,96718751479049957876867101),(106,574473698252265859756737200168),(108,9187491964734709080088),(109,38388006850631809420754975),(110,23386178469684169463282470294964488780612375339062),(111,314474553079777618542937489446),(112,1491011),(117,314473646385435442613838282814),(120,14362001432),(121,136905372475432),(123,51344007465686460214930986561232511001),(124,2576121063724821755387402550419497),(125,17114792038),(127,1121502417604239385),(128,131951932645510),(129,10000425012),(130,2576145827362085644315750748782624),(131,77379554359465331444269213),(133,6936804518167793008680),(135,10268876852),(137,123709756268701),(138,34894767841060027128888498719814821849828503699500),(139,10000310324),(140,9798992004),(144,963870386418819095),(148,864778000343506977),(149,5111736710925819524601047968817193),(150,2576123542324171682469133957726216),(152,11437373169107428777991),(154,455610297356558275535551504424),(157,87421443301508),(163,118211392823431),(164,1117010915759415428),(165,17047003262),(167,1026921880848900244),(168,314474553079777626238512078879),(171,14093884498193162969135),(174,138555177050236),(175,689133765310586932),(176,38388006967746293205090369),(179,9408956502805711151257),(180,9445818456959310045329),(187,1396163717401862163),(189,136354408931537),(190,13208377720165559361615),(192,1711473419906539573),(193,626470506219318860588716105780),(195,115457101809195093984813111),(196,38387453524891682856165414),(197,15385147574501423636533),(198,17282053248811273806551123588829839368),(199,9335079445721493610551),(201,38388006967746293205229647),(207,1157564205139959860),(208,38387896287281850947977286),(210,1712333),(211,9187491964739139117108),(212,314474553079777630087809523753),(217,37781330218940160975093792),(219,11806479219254303629329),(222,38387564200847577683779625),(227,13208377720165357707305),(234,9187302793761097130097),(237,16710697014),(240,14362329174),(244,309517653216830649460676886550),(249,38387896246749454301323311),(252,1139547610225017017),(253,14362796118),(261,14631420108),(264,77378373754336014173110312),(265,16644833305),(267,1116976830026489993),(274,1153045214430617760),(276,1117016417613045964),(277,274853519207739438184538759212),(278,77380661375801479444799633),(283,4888573283318027548572236979077265),(287,314473646274561299195126587417),(288,999917328803684502),(289,1139543212245655767),(290,136896043286552),(291,90718635196456),(292,125905154768936),(294,37782141889190203077427231),(295,125905155432500),(297,38388006850631808145678353),(298,1026915284114505769),(300,93546427826556170156982220211697970054173009748688900),(303,314467903544975822718402609183),(304,96718751551107552250159121),(309,14093884489945752133694),(310,125359091228869),(313,96218475716648),(315,126458200121478),(318,38388006967746293205286953),(319,140754199715892),(320,126450683093079),(326,314474553079768619039928582175),(328,128104984256552),(330,18112881625602677411431079099828224049),(331,6789194543930004275240),(332,8560118009300832780328),(333,9150449853405433364521),(334,284361177800778518173198787046958210091618364102639620),(336,8560118009300698333224),(338,614088383972177161650920808464),(339,136901614051368),(340,1144019320927789214),(342,1135012671898640540),(344,16644759654),(346,12483674284),(348,7464808182514804135206361469042733),(350,136905372803112),(351,314473646274736963220564008998),(355,14020088513050675093573),(356,819690320177823768),(371,106114751782952),(372,132504104607784),(375,136904835899432),(376,5152281742740121750094793346826382),(377,132506789388328),(379,14832746653),(380,136901614297128),(381,136902151184424),(382,115154243070420634778779670),(383,9445602261633114185780),(388,106115287646248),(391,1085494519158644788),(399,132503030603816),(400,2535581007851997329148947311476765),(401,97318524297256),(403,1121520014622662780),(404,72846082535912671599255712),(406,136901613223976),(407,9335079445721493717047),(408,1117024664621465641),(409,1080992019110461481),(410,1139547611097506017),(411,314474552489409746191140593681),(412,7084382990301290471465),(413,12282273918),(416,943345372953688209717109497897),(417,124825428261902436262141993),(420,14362091606),(422,767554863178799545422083964932),(424,103366375186484),(425,1121528813467148328),(430,689131016531509288),(432,103916265185332),(433,103366442385460),(434,103366442254388),(435,101166076821556),(436,103365100077108),(437,846777896022474804),(441,9445818456958974828703),(447,309519165997544756919495245870),(449,9150553418602596343848),(450,131951059804241),(451,101717107744820),(452,2292167322926026110192649513467929),(455,31133566489225747199598633),(456,6267544374017579297857590547357737),(457,125907839983764),(458,4543735175809477337035644383428648),(459,1153054010859249824),(462,15369019444),(463,136901614051380),(464,1139547611096883240),(465,114854741931810369227882548),(466,9445746398264686805151),(470,69521425950588288814538902),(471,6287809450948010921296975135686660),(472,1139534415145738326),(473,1022603457747123634779745738814),(476,864777999537676313),(478,16644759606),(483,125904350126132),(484,106115557081140),(486,1117010915356762244),(495,314468808837270880602240155676),(497,106115557187636),(498,5030513005692728290866909575946281),(500,103916399468596),(501,139100906020916),(502,1153060607593136285),(503,106115557072948),(504,106115556941876),(505,138548666663009),(507,111225344864159682557124625),(508,11363757329598632009769),(509,1026875694917255192),(510,1139536611417161780),(511,139100905775156),(512,5152281742740121736583994464714894),(514,16710942792),(526,72846230033291969760231464),(529,136904499298358),(530,13758570548),(533,77379554359465331444252831),(536,21103644603739337658778825546034151455),(537,139100905914420),(538,2576175535806817837663254319800352),(541,1842008532686258180),(545,108505778346419773397311553),(546,15975551421770813849608),(554,11437445230550093045801),(555,16644759678),(557,93695551328666361425813529),(562,19647258425753687946420249),(564,14130768977489174126645),(565,109411407282228),(570,38387896201692564689485856),(572,123709689569425),(573,1135039063399170237),(574,3691789775305025165071558646399017),(575,139104865755329),(576,131406069620886),(577,9445849982156366422161),(578,4868228962203493682039162933682204),(579,38387896201692564555038751),(583,1031448024693047511),(587,1153060607928680605),(589,13208377720165357969481),(594,89464680084040121072164881),(603,10201342039),(605,108203546837467422681391177),(618,72542338294853338922098740),(625,3969690555134157295794631275832246199942234148),(631,633901471333126026386197807215),(635,1135037413527888044),(639,111225344864161882050388047),(640,13577312604388730724400),(648,38387564200851425974476841),(653,314474552489432272435614580767),(658,114856106887287382635020348),(674,8301967165713808564359),(689,108202919607636519708975187),(701,86321931657268),(706,17114791961),(710,20771337609745775615891122542405337132),(713,4686022490505305563183),(718,16644751512),(724,1139531116677685405),(728,14093884496544365289527),(734,1153060608197370013),(749,20771337607270500553677534112361201693),(750,144295676237479092629783422816950273032236),(753,16644030489),(780,11806208975237504294929),(789,5111761501465224958596606862622853),(791,126035977494082992298827836),(794,107598678045244540498288645),(802,129757741097012),(805,15237870862240295297127),(806,2576123542324171682465285062926344),(809,1117020816129425449),(827,17047486590),(836,21103786602892809248501934089470025760),(838,314474553079768606944965091376),(843,279807395833728110513388732462),(853,9445872508401713160352),(858,108202661339699891323461673),(861,1135037413527748797),(863,11602063193991935350354824634216382410221104119837),(872,11474167580812160262173),(873,13208332683068834390054),(876,38388006967746293205008432),(902,8377402720568368475406257415856166),(925,15637717140),(930,1711436585126035516),(932,314474552304843223513463783446),(939,38388006967746293205024828),(950,100062068400182),(957,138555176222816),(963,1121486477437599796),(973,1751936540138848260),(974,11437553313091718209561),(975,1769950938648330244),(980,3318039),(981,9445881516150522241184),(982,3514711),(984,103366442295348),(989,10268778629),(992,314471832996706020120186093616),(995,255046176052570540550318596104),(997,2576138386119663353243921593606166),(1004,3514649),(1005,117658213384217),(1006,136903559987286),(1015,3547423),(1017,968376734893375635),(1018,103669226418631032005124134),(1019,14093884498193834369086),(1022,38388006967746293205024816),(1025,3449129),(1026,3481897),(1029,38388006967746290789048373),(1036,15532708012996233412658),(1038,26296534923593984560586777),(1040,1013431975908974737),(1041,16643792983),(1045,2548009),(1055,8412706192894408761396),(1061,3547457),(1062,9187302795410767290516),(1067,314474552710815711071929016361),(1068,96718751479049958212427805),(1071,89464348029149190027550728),(1072,3318105),(1075,1720444884026400827),(1077,8301967182756440096913),(1080,96718677764131257546252317),(1085,968375085693083795),(1088,14020088509751603486811),(1099,3514721),(1104,3416421),(1110,3449191),(1111,3481959),(1118,111225344864159682825822285),(1123,14093884498193834369118),(1126,38388006967746293204910118),(1127,3481969),(1134,1657456611449176161),(1139,14362132566),(1144,96718751479049957876768785),(1157,126035128867289459990233148),(1161,136354073264332),(1170,314473646274736963220765335593),(1194,15053034108739421585474),(1197,314473646385417427662821318694),(1200,67),(1229,314473646385417427662821318697),(1231,136900204765236),(1233,108203546837467422882455593),(1235,13208440776058035019846),(1236,11437373174605322534943),(1238,21103644603738430964414112925221240876),(1243,14020088513049668231213),(1244,963875878273024025),(1261,37783433336941040001228877),(1281,1080969473349263401),(1283,1148541615004549255),(1289,940931148534693700615275003949),(1290,136354543149262),(1291,314474553190408538990240464925),(1296,139104932864188),(1304,13208422760010325221414),(1323,2576175538829464527169595507990557),(1328,3456759802610970310560007358970267057571020804),(1329,37783212016539602115731488),(1333,131948912320599),(1335,1144014365272825887),(1337,136349240836228),(1339,138546787393623),(1347,125354594304052),(1376,6004316231099598000573751083728900),(1384,14905446623357811671084),(1394,123709756219444),(1398,83572547723273),(1399,1720444885033271358),(1400,15237582630762551107615),(1401,100616321048628),(1405,3383607),(1407,3416445),(1409,14093884496544566927422),(1411,72846562295392469364818062),(1414,1022570511271587882051303555076),(1417,3383679),(1421,3121521),(1431,14765203508),(1432,1116981224716894238),(1433,1153054010859167904),(1436,16711139400),(1437,16644833367),(1438,1153060609002873052),(1442,9408960997608909955229),(1444,101715093651496),(1449,14093884496543291547703),(1451,14020097521898996146268),(1455,2629943),(1456,833251703238492188),(1461,125351037165593),(1463,16711139414),(1464,5866753748655930482821),(1467,136349710721076),(1468,139654687866905),(1474,1148554809277931677),(1477,16979828883),(1478,3416373),(1481,9187491980684071280797),(1484,725165861937872960),(1487,16912449632),(1488,1153045214363123871),(1490,3383655),(1493,123708212748441),(1496,9445881507353287975065),(1500,2064508),(1509,2576175539735826751410799137669158),(1511,1121498015665127448),(1512,11437553318590417354790),(1513,9334903781686459678748),(1514,38385793119740276106379296),(1518,2109551357672841624852033526038545),(1520,1139547611097506012),(1527,10957874947021486030896),(1529,11363716799950899028004),(1532,11806488200064608370720),(1536,14020097521899197399100),(1538,11437373174605322436639),(1540,15100780596),(1545,96718751551107551914565649),(1546,4611978784842451255318),(1547,309521886338974364513270726688),(1555,3547447),(1556,14362091545),(1564,38385793119740276307787798),(1567,127558717841460),(1568,79172421296209),(1574,11806479192865823260701),(1575,11437274089914821238809),(1577,11437445226701668032534),(1578,1212509),(1586,136904230830166),(1596,96718234826099057001496593),(1600,19647332212727234408218646),(1602,1144051203006079001),(1606,139104396017889),(1607,11437553330685045162015),(1613,16980385988),(1616,111225787599531549271793705),(1618,9445818456959444705440),(1621,11363757335096324431892),(1624,725163654659670032),(1628,172884213875445638383925584918761343156265),(1629,12618018854463328534550),(1631,38388006967746293205008422),(1632,117660629598233),(1638,85767745667097),(1639,101166076862516),(1641,596749970605233053198351302801),(1642,131948912238617),(1645,13134644792563942072388),(1646,287228385649131817761157406740),(1648,689119468974743604),(1649,828750302635278469),(1652,10537312308),(1657,140754468741308),(1664,13154590772),(1667,136896714440768),(1669,5192774759006483017719016221106277),(1670,77380144655275689948479540),(1674,89464680079549716725309476),(1675,314474553190408551085539557407),(1678,2251609938311388875172779078991902),(1684,123151141371929),(1687,11843278096073809510436),(1688,1121528813736173752),(1691,16643711001),(1692,1080943080238358569),(1693,125358956986516),(1694,131956831232041),(1697,16980385940),(1698,1153045214429700129),(1701,314474552120375782775898505247),(1702,38388006967746293205286972),(1703,1720444885033402430),(1704,14093884498192089227295),(1705,9297978754048064987190),(1706,9298194926832661831741),(1707,1134992872836702269),(1708,139103321661492),(1709,14093884498192089202719),(1710,16643792921),(1711,103366442131508),(1716,136902083084342),(1718,3456759802610970293228846808983953707041439748),(1719,11806425149670160670752),(1723,968361341596360756),(1724,11806488200064943775769),(1726,1396149973036507155),(1727,1117018059497611305),(1729,125909182554260),(1730,108202698242201285109932073),(1732,1396180210076278806),(1734,16979828788),(1736,1117015317564457119),(1739,17046683745),(1742,869283245211238424),(1746,16644497494),(1749,14020097521898996146236),(1751,2109551357672841570808838131785745),(1752,1416251145350903081435342660979653779625672743),(1754,16643792950),(1758,35365138975855109248172054),(1759,136903559659574),(1760,108312969494662),(1762,12987174413968998006816),(1763,89464348029139843910148101),(1767,9187564039927376355473),(1771,11843278096073809510408),(1772,257511175503540295367743766536),(1773,136902151184436),(1775,9150553446643297149060),(1776,15237582613718174720022),(1780,14698127508),(1782,15302033540),(1784,314474553190408538990576066592),(1788,1616826354777866278),(1792,6510264345),(1794,77378373727250636412796944),(1797,139100570230836),(1799,255035295425001063863829135382),(1811,107599010100150317097787465),(1812,130307430326404),(1816,7674638256168252850309),(1819,1121528813937238200),(1827,139103322013844),(1833,14093884491596093440062),(1836,11437373174605322559519),(1839,14905446628856040898589),(1850,107598678099293235598630948),(1852,111225861386506744799698991),(1853,4612194980714980483113),(1855,1802373),(1864,8301863596116719902868),(1867,1116980129031184516),(1868,1117016417277452433),(1870,114852638899398225093468189),(1877,8855265905133464199280),(1879,14093884498192558989367),(1880,11806353092075787255839),(1882,1117016417612955807),(1885,16980385925),(1888,16979828889),(1894,716156463525953590),(1904,11806208975238779346969),(1905,15100780697),(1917,11437553318590417354774),(1918,11437553318590417379350),(1919,93696436884977388666396697),(1920,1139547611097530552),(1928,1148554259522642124),(1932,108203546837467422882717769),(1938,2576175539736011340463570250334263),(1959,1117024664284897353),(1963,38386863053417298511839264),(1965,1085497268072390820),(1966,9445818456959310487711),(1975,139104932864184),(1988,83569393983512),(1994,105558955261977),(1995,100061397041177),(1997,16644243543),(1999,8117414157133615865989),(2003,111225344864161882050240585),(2004,125358352932996),(2006,12282167320),(2007,15033098265),(2022,130306893521044),(2035,126450683011097),(2042,11806488200064071442464),(2045,15101100189),(2047,136897653973017),(2048,55616491349508640773226512),(2051,881448370804924729788666781701),(2053,1035947775090065607),(2054,1143996227424518168),(2055,15237582609869884022815),(2056,124826276857168574034927678),(2057,21104029996757999467943174895263260718),(2058,105559626539072),(2062,4686035998006323879967),(2070,126457864577158),(2075,139646433157145),(2078,93695551441256352915464217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194015871b1465 0x3334494402b8012 0x144b3802f0067 0x1f6c49440658012) (w 0x18043bd8f6f16c2 0x25e40d28a0680fb 0x11424286270c42 0x1c5c4b6871b02ca)) (q (w 0xcc6a18f6f0f02 0x18043bd85ad00fa 0x257c004800512ce 0xce015804100ca) (w 0x2574405871512f1 0x257c38b896d0e36 0x25cc019800900ca 0x1c454f402b8056))) (q (q (w 0x1062b7807e8067 0xca022d0151485 0x15cc05540658ae2 0xfb4191804c80e3) (w 0x14032407d85de 0x24f2032c07f0012 0x15bc032802b1d82 0x1403f80090066)) (q (w 0x7dc09a801080cb 0x1fc0328a768023 0x19600280090066 0xa02042c1f71099) (w 0x42404240938e2e 0x21649e8a251316 0x2b6629882b1a29 0x5740598bd31441)))) (q (q (q (w 0xcc0c880c90146 0x3dbc0a9802b000a 0x28e004806502ba 0x2ce67981ad0d55) (w 0x150c31e808100f9 0x89431385bd1ff6 0x125c0d682730e9e 0x1e042da80b31442)) (q (w 0x1f66a181011716 0x1104059c71b0671 0x1f47b781530146 0x24015806502ba) (w 0x36408480b28147 0x5747b78d4300fa 0xac00480650146 0x1f60028c2880cb))) (q (q (w 0x28e7d780051522 0x2ce0c08b1b11b9 0x262c08482a70021 0xbc51f4011927a) (w 0x407459c40bb927a 0x15bc0178011147e 0x3c40158009096e 0x14051807f00ca)) (q (w 0x15c01790148023 0x14051807f01e2 0x4c453040bd8012 0x32614e88ef184e) (w 0x298c056823504b1 0x180c2af8605010a 0xc644b087110b8e 0x16442c640ad8ade))))) (q (q (q (q (w 0x6cc12c840b081e 0x32c30380c88197 0xfe46558bf3046a 0x1c441a282630722) (w 0x3712064c31907a2 0xe146b78849112e 0x289404281d503c6 0x82c27d80ad0192)) (q (w 0x37a42b78a810726 0x2cc04980550212 0x2f422083d11cf6 0x2401587171a7a) (w 0x1fc03280f112c2 0x4600880050146 0x1403f8a6b01e1 0x3302008c0a30022))) (q (q (w 0x16bc00480051726 0x1cba042c02b0022 0x9b47fd409385de 0x16bc10a878f0c4e) (w 0x24e3c782fb0126 0x24c51f80051371 0x2b6004802b0022 0x2b4059cee3126d)) (q (w 0x2401580110126 0x26341dc8464815b 0x2a843ba8b85045a 0x1c5c0028a951016) (w 0xac00885af0012 0x2a3a05ec06507a2 0x2a0c4c5880b168a 0x1c5c05e881d0ae6)))) (q (q (q (w 0xac00880930b5e 0x19405683d10012 0x240028dbe8127 0x3242b981da8193) (w 0x24e00480930193 0x24ac47f81df0499 0x25443ba8b85045a 0x1c5c4a285af1016)) (q (w 0x33638d89348197 0x24c0788ee30196 0xac0048005015a 0x1f72049c01100ca) (w 0x29f4520806b01ee 0x1c5c0028a97152a 0x1ae1b680e10012 0x2438b80931fce))) (q (q (w 0x2bb469c8286815b 0x1e3c4638a8f045a 0x309c51f880511fa 0x98c81e85731062) (w 0x2142e0806b015a 0x4401585af00ca 0x2438b80931a7a 0x30e481b408582a6)) (q (w 0xc6405e81250e2a 0x194042844107a2 0x22042c0930012 0x3e9a042c0850192) (w 0x106c2ee837f1192 0x17342e98ba50622 0x164c04b8cb901be 0x98c39886c30352)))))) (q (q (q (q (q (w 0xbc4954097893a 0x2e6449b40ad930a 0x15a42e08b930c42 0x22bc3d68d850e0e) (w 0x4bc62988311066 0x2a43ba8b85015a 0x16bc300849d012e 0x25e122809d12c2)) (q (w 0x2cc05ec02f0199 0x32a04bc0bb012e 0x1c5c69e80971dc6 0x2140788ee3019a) (w 0x2403280050126 0x252a032c02b0022 0x2a6c771808599aa 0xac0088065000a))) (q (q (w 0x140798a408023 0x3aba015c0090022 0x210c47a844b1a8a 0x104c028818b0b16) (w 0x2a443c5871b144e 0xf44008873100fa 0x1401580090066 0xae00480050fba)) (q (w 0x24002806b1b7d 0x7454940518056 0xce438a8d311542 0x1c5c54a801106da) (w 0x1400480330e22 0x110401983d11b7e 0x1f4548815300a2 0x7601580050012)))) (q (q (q (w 0x2cf40fc402b8ae6 0x574028cf6f0b5a 0x44079800880cb 0x1ba035c01d1f2a) (w 0x24e1e88eff0e62 0x28c00480650021 0x1c540498a8e80cb 0x742b9800900d6)) (q (w 0x3d7404c406580ca 0x1ae2d781fd0226 0x1c6c0328f970039 0x1e2c7d740658012) (w 0x74008800900ca 0xe94652820a80cb 0x341a04bcb331742 0x4436e80090056))) (q (q (w 0x28a47b7877a8133 0x2ce20280088147 0x3263bd8f6f14fd 0x1f406480931449) (w 0x26422083390056 0x2400e815300ca 0x76004802b1672 0x4400485bb17c1)) (q (w 0x2a8c04b89908057 0x2a04015896480cb 0x1f63c5806a8057 0x76004871b0039) (w 0x3abc1e8873108d1 0x24f41d08a8c8127 0x32600e893c8133 0x32e00e80bb0011))))) (q (q (q (q (w 0x2438b812b1591 0x2a3a06cc0110dba 0x1cf406580d910ae 0x37e3c580508197) (w 0x443c580510ef5 0x6ca028c07f0012 0x2f2c07c858b1a8a 0xf441a287110826)) (q (w 0x80c04b40e384c6 0x2400e80cc81db 0x3b63c580ec819b 0x7403f83531279) (w 0x2f4207ac0090022 0xd14547873100de 0x1cf406c826307a2 0x367404b406f81ea))) (q (q (w 0x32ea07bc78d015a 0x175c21080670fea 0xdc07cc12f04c6 0x198403f80bd01ee) (w 0x244079856f093a 0x3c400886dd126e 0x740048245000a 0x3ce2b780ba817b)) (q (w 0x3c4008835300fe 0x2400e80bd000a 0x3c4079800881fb 0x3e2080c005003a) (w 0x2b451f849d0cc2 0x9140788d6901da 0x2405480bd005e 0x74080807f0022)))) (q (q (q (w 0x2438a80fd000a 0x3c943038474805f 0x63a05ec73107a2 0x157c77e40f9866a) (w 0xf440c58093105a 0x3d407c877b0e62 0x2544017800501e2 0x1cbc17c89350c02)) (q (w 0x4415e80570f16 0x26202bc01d0012 0x241a9807f0ade 0x1400e80f10022) (w 0x24c38880bc8127 0x1fc2e2802f0826 0x3c4008800906a6 0x365c0ed8005003a))) (q (q (w 0x15c1a9807f0ade 0x7407880110012 0x38c0664057800a 0x254402b802f00a2) (w 0x1e2c0788717128a 0x1400e805500fe 0x15606480110012 0x94068802b1519)) (q (w 0x228440288af1082 0x20b44188afb171a 0x15bc02b80b308aa 0x104c002801d01e2) (w 0x15bc0ed8d97005e 0x24002801d01e2 0x9406581da804b 0x7407880090ade))))))) (q (q (q (q (q (q (w 0x144012c057000a 0x1c04292854e8057 0x20b403380e715fe 0x39642088cdd0d36) (w 0x52c4ce867d0c82 0x127433080e3157a 0x1e2c02b80d9071e 0xf44388873d01e2)) (q (w 0x15401580ed005e 0x1400e802500fe 0x2432028c0090022 0x345c129858b02d2) (w 0x3b40288a391306 0x3c4015871107a2 0x1e2c38d802f00ae 0x1400e802500fe))) (q (q (w 0x1600480550022 0xac002802500dd 0x2400281db005e 0x2902002c0090e2a) (w 0x232004ca9f0762 0x16dc04340118a7a 0x2ccc3d5820a803b 0x963bc82031742)) (q (w 0x1eac59980590415 0x8642a0802b8ef2 0x1466698400805f 0x43c1248b4906cd) (w 0x34bc7584055800a 0x248c29d86f10602 0xda4039822f0e76 0x3d5c1df83d30786)))) (q (q (q (w 0x19841318acf0b96 0x15e00281ef1516 0x3204096806d0265 0x1ea439d86f10602) (w 0x98c1df8e5f06d2 0x16600284130cc2 0x216438483431081 0xad416c805917aa)) (q (w 0x40b453980d70fe6 0x26646ef81470932 0x155c4b081ef00ae 0x2a2c3308263159e) (w 0x12041fe8a4f158a 0x25d457183cd146a 0x54c357871f0e32 0x3b042128015021e))) (q (q (w 0x7439180550b16 0x15e00283c7165e 0x2b6c18c8413017d 0x25d40f78a3500ae) (w 0x2ab400a8a4f1d82 0x15454586611ab2 0x1c7c5718723158a 0x1438c83c7079a)) (q (w 0x9fa02bcbb90e4e 0x1454580598efe 0x1402c40678ade 0x2a240de8a8280b3) (w 0x1db2036c5c50ade 0x1c5c036806f8e36 0x19e02a80671046 0x8a036c6451d2d))))) (q (q (q (q (w 0x67c1b540739046 0xe7c13f87150296 0x8c087806700e6 0x350c03f4067800a) (w 0x19e002810f00ce 0x19c51f8d430081 0x545dc80570046 0xeca02bc005021e)) (q (w 0x152c1b440678236 0xfca039c0050eaa 0x21e570877b00ae 0x15c046c7191299) (w 0x1c6404ccd5d0127 0x13418081048167 0x14124869b0c6e 0x1f2c0338840809b))) (q (q (w 0x13403983bf0896 0x1c8c56280a10d86 0x293c57181e70826 0x25d402d806115b6) (w 0x1c7c0818a73091e 0x302464d82430042 0x2ab46a18ebb0b5a 0x1c645458a350166)) (q (w 0x21c12487270126 0xe24562404d800a 0x2b6c57184130e46 0x90c38f80b7146a) (w 0x2645568c090e4e 0x21c02b8a8b149e 0x1c640028093009a 0x253423f8212809b)))) (q (q (q (w 0x1c64043804d00ae 0x13402b859c809b 0x3dbc1b08a2080cf 0xca039c0051a86) (w 0x1cc03f80571f12 0x3ebc026808700ce 0x19c039804d0066 0x8740094033810e)) (q (w 0x30fc14c80d50542 0xbcc1748791072e 0xc2402a82490e46 0x1544a64013800a) (w 0x7d410b8922809b 0x6ac21a816b01ca 0x43c1b483bf035e 0x15e0028ce1165e))) (q (q (w 0x19e1eb81ef0869 0x18f4376817b0481 0x25d417b80570e76 0x198415f86c100ce) (w 0xf343918ac504c6 0x104c08787311516 0x33841e38d01165e 0x249202bc0050066)) (q (w 0x19a415880738d86 0x1cc402b8a8b15b6 0x1e5c02680230066 0xcc39e87590c02) (w 0x1444cc4057949e 0x7440f581d71246 0x17c56d83d7086a 0x198403989752016)))))) (q (q (q (q (q (w 0x2b146048ae50ada 0x2a2c5568229079a 0x10941e3858b0e46 0x1cc43ac836d165e) (w 0x13401180050066 0x248a011ca4f00ae 0x2c1c21a80b903d6 0x151430f82770b16)) (q (w 0x1244cc82031d6a 0x1b04771897507ae 0x155c3988ac5124a 0x14572820b0a6e) (w 0x8bc34d8f5a80a3 0x7ac18b8bdd018e 0x1ba4036405787ae 0x2e411b8cd30802))) (q (q (w 0x187c2c580571246 0x26641018eb50c4a 0x3b8c4ba83d70092 0x1d641b68051061e) (w 0x14dc54584130066 0x43c6c18ae50416 0x146002882300fe 0x1a6c0b58645011d)) (q (w 0xc5c3a480c70236 0xf5c08780c303d6 0xbc202bc0050066 0x2e411b86e900da) (w 0x187c2c580571246 0x80c75a85450c4a 0x25d41eb80491332 0x1984562830f1dc6)))) (q (q (q (w 0xdb4019853700a2 0x360c572820b0eb2 0x2a2c411807f021e 0x16bc1124051800a) (w 0x15c491405f841e 0x894312858b1d32 0x26641018eb50a8a 0x17c4ba83d70092)) (q (w 0x1d6439e80510f2a 0x360c572820b0066 0x14411807f021e 0x25340268023149e) (w 0x13600a894c8047 0x1340114051800a 0xb9c1e44023800a 0x16c0308363052e))) (q (q (w 0x1254315404d800a 0x16e38f80f080af 0x208456d887112e9 0x1864491800d1d32) (w 0x145728015149e 0x301413180fa801b 0x1044006884115f6 0x2cec6c18ae31e22)) (q (w 0x43c0198015149e 0x2bec386400d800a 0x6dc03c8dd680bf 0x15a030c3190cd2) (w 0x21ac74b8163049e 0x2e45d8851d0ed2 0x1844918e9909aa 0x1924131833104ee))))) (q (q (q (q (w 0x293c54580330e7a 0x59c56d8eb5002a 0x244c771854512ea 0x14572810f1b06) (w 0x344cc8b3b01f6 0x154571805b0aae 0x2b42006c94d0046 0x8e1bc837504ba)) (q (w 0xd9a02ac10306cd 0x15e002856d08d6 0x313a030c0050739 0xc7c20e406d8da2) (w 0x1a6002806900ee 0x1d1203cc2130019 0x47c320869b0bb6 0x18041b680e10066))) (q (q (w 0xb041628028810f 0x10ec034848901ce 0x9a42a6854f022a 0x163c2cb895504b6) (w 0x1d240f483790b16 0x2c4c57f8d7d010e 0x2104421884715f6 0x112c23a86cd0d9e)) (q (w 0x18b43988413047e 0x9241798acf01c2 0xf5c0068153016e 0xcc1b68013149e) (w 0x2b1403c8c0912ea 0x1454e8adb0e46 0xac2009ca9d08ae 0x34398823f0d86)))) (q (q (q (w 0x30244ba803307ae 0x2a7403c8457000a 0x13402b40298026 0x46c08f89990bd2) (w 0xeb2026c0050612 0x266459885e90292 0x15e30084090842 0xefc3a183210e81)) (q (w 0x1c241a583630936 0x2bfc45683751b12 0x23d447b8267184e 0x15c3fb82bf11fa) (w 0x2b8c39886c3009a 0x1c8c0508ac50e3e 0x4c0148a4f0612 0x1e4604806112ea))) (q (q (w 0xdb40708033153a 0x145458249001a 0xa600280548027 0x4e0068d370025) (w 0x84a026c0051811 0x1400689751812 0x1a66ae800c80ab 0x165c2be8295182d)) (q (w 0x376437f834b0a0a 0x2f5449284351eae 0x3841eb81e70826 0x1e6398826306da) (w 0x1e6c053849f00a5 0x3a40778ac10fe2 0x20cc40287d902b2 0x74408f879d1062)))))))) (q (q (q (q (q (q (q (w 0x120c1cb89991246 0xdb4070879106e6 0x14330826300f6 0x14c4ad8ada80a7) (w 0x1cc403c8a4f00ae 0x98c324807b159e 0x18b422b8a8b0cc2 0x154009800d0066)) (q (w 0x2a740348aad00c2 0x3469b8a9d0562 0x1fa009cdb5001b 0x36c4cc80131d22) (w 0xd441df83870066 0x54527801915c6 0x43c3908727153a 0x144a6800d146a))) (q (q (w 0x662e584868027 0x34dc0068da51469 0x1cc4a5400d8026 0x3c2009c935128a) (w 0x15600680538e32 0x32030cd5308f9 0x1ba406a40698e32 0x33a424882ad08f6)) (q (w 0x1cbc1b386430c82 0x92419682ef06c6 0x3438b80330e7a 0x30245484087800a) (w 0x198403c89671852 0x1c5453e8aa100f6 0x2a5454b80330c5a 0x21c002800d0e2e)))) (q (q (q (w 0x1540348a270882 0x29046ed8e3680f3 0x1e4006867d00d2 0xf8c00b408f800a) (w 0xcb4397836308ce 0x30fc08c8017800a 0xcb417780291482 0x1400682490e32)) (q (w 0x14c45f784a48127 0xbfc23b89170602 0x30a4548878f0412 0xafc2048421131a) (w 0x2a8453e87310d86 0x376c13180330e2a 0x1c5c54a8a9b0cbe 0x289c5208005001a))) (q (q (w 0x1e4047809300d2 0x1104043405580aa 0xe7c658900080d3 0x98c2b78c8f127a) (w 0x6446748281000a 0x23f461383370e2e 0x19a03cc005030e 0x19e2b789650b2a)) (q (w 0x19c4b68d5510b1 0x61c47e884b00f2 0x1932033c7170e7a 0x74410388ff15da) (w 0xf5c024892b012e 0x24f4330804d1252 0x1fc3c5827f128a 0x1e6002871700ce))))) (q (q (q (q (w 0x1e42b9804d1a51 0x154019800d00d2 0xde45af8ee0811f 0x15cc13189651aae) (w 0x23c7f38093824a 0x1c5c02a873d00f2 0x34209803300d2 0x34033803280f3)) (q (w 0x24845018dae811f 0xf5c02489971d56 0xc1cf8ee312e6 0x1fc69e801300e6) (w 0x3438b8263011e 0x1cc4034844100aa 0x1403c84130066 0x5cc0af813a80e7))) (q (q (w 0x1244c9820302da 0xe7c771896d1aaa 0x2514033810f00fe 0x1c5c019873d00e6) (w 0x140348055001a 0x23f43fb8a8880e7 0x15cc1318379184e 0x1c5c7f38033024a)) (q (w 0x1e40398413001a 0x267a039c06900aa 0x3438a89510296 0x40da03cc073000a) (w 0x1cc006808f8e2a 0x102039c05500f2 0x345128bcf1a62 0x1db402a4041800a)))) (q (q (q (w 0x57c766407980e6 0x11f4101816d02e6 0x1c547718a391aa6 0x104519807900fe) (w 0x1cf449a8bcf021e 0x28b403480550066 0x14006871700e6 0x1cc7cb80548083)) (q (w 0x3cc02a40418082 0x24da034c00d0082 0x2ec00640739bb6 0x1542b8806880f3) (w 0x46400b808680d3 0xcb461f82490052 0x5e002800d05de 0x1e2c698827f00e5))) (q (q (w 0x15cc002800d00fe 0xa600686dd1a0e 0x32e405684d51405 0xe7c38a80a902a2) (w 0x2740198937021e 0x1e4122849d0156 0x10aa039c005001a 0x32e400080ad0602)) (q (w 0x1e3c38a80a902a2 0x127400b80731bb6 0x91403f80ab00f2 0x3840068033013a) (w 0x632000c0050052 0xc6c4b280e703ca 0x381402683a300ea 0x1b0c0a88dbd05fa)))))) (q (q (q (q (q (w 0x1c543c78a8f0e62 0x197c51f8ddb14fe 0xcc2b982631512 0x40928029001a) (w 0x104034801700aa 0x1a40008fe7000a 0x10402a800d0e2e 0x47cb82c88003)) (q (w 0x1c6c00280550082 0x7bc4b64001801a 0x1402e893e801b 0x141f48362802f) (w 0xce00283628053 0xd92020c00506cd 0x146ed4055800a 0x1a600283ee80bb))) (q (q (w 0x33a2039c00506d1 0x141b04075800a 0x21e002811680f3 0xffa04cc00507d5) (w 0x145bb409d800a 0x29e0028bce8143 0x3402054c0051a19 0x1421940ab800a)) (q (w 0x2f60028d768167 0x357a05fc005107d 0x1466740c3800a 0x3260028b2e818f) (w 0x4032065c005133d 0x146c640cd800a 0x35600287b081a3 0xf7a06bc005150d)))) (q (q (q (w 0x1467040d9800a 0x38e00281a681b7 0x2bca001c0050005 0x1470540e5800a) (w 0x3b60028d5881d3 0x43a077c00515c9 0x141c340f3800a 0x3ee002839e81eb)) (q (w 0x15ea07ec00509a9 0x141f84101800a 0x10e00280428207 0x60a082c0050f0d) (w 0x141964109800a 0x560028014821b 0xc22087c0051691 0x141234111800a))) (q (q (w 0x456002827e8227 0x842085c0050215 0x140184117800a 0x47600283fa8063) (w 0xd2091c0050591 0x142124035800a 0x7e00f8d5a800b 0x10a02fc26300bd)) (q (w 0x2d7c22d412780ba 0x10a095c4131af2 0x2c417840438222 0x24f40018a8a8163) (w 0x1c146fc8a308007 0x1c64562412d857e 0x1e3c02e872e8263 0xc41c1816c8267))))) (q (q (q (q (w 0xc60878101041e 0x2d2080c1eb18f1 0x3e7c08c814d0162 0x16a404e85b508f2) (w 0x81c2f480bd0102 0x1cc29d81088103 0xf432983e5043e 0x746f6802d0156)) (q (w 0xb600080f30192 0x3e28f800f1469 0x162c007810900e5 0x266400086490ca6) (w 0x37b401e802d0236 0x324055810f003a 0x4324812901e6 0x1b5c29d800a801f))) (q (q (w 0x2643a5874d043e 0x1eec08581730166 0x32400e80f31bda 0x14ec10f400b8002) (w 0x1543dd810902e6 0x740058ded0ca6 0x2e00080f30192 0x3fd456780830aed)) (q (w 0xf541e288fd1096 0x29bc2e5801915de 0x76398875903c6 0x146c31484b51b09) (w 0x23dc51a8ab9115a 0x172c00e8aef0cc2 0x1d644cc81e314de 0x1c8c5628a4f0002)))) (q (q (q (w 0x16ec016cbb9003b 0xf6064858b021e 0x25d2007c00f0561 0x66398801907ae) (w 0x162c01e800f0059 0x3e4a680c9021e 0x1eec08581af02e5 0x406480f31bda)) (q (w 0x6600c8998805b 0x6201ec70f1d39 0x7401640198252 0x293a00ec0c90b16) (w 0x665dc801d0032 0x6476087230015 0x3c456d800f129a 0x2e03f8d5d00fe))) (q (q (w 0x2ac09f803b1bd9 0x37b2007c00101e6 0x2104478892316e2 0x2b1424c865b00be) (w 0x364408787230ada 0x3cc002813f001e 0x28d455c894d0826 0x357452780f10002)) (q (w 0x952002c07f0016 0x44c020400b8186 0x1c9c0024019810e 0x43c1ca4005953a) (w 0x4e46e080c6803b 0x2ac079801d0286 0xb2007c10f001e 0x3e4a6800f021e))))))) (q (q (q (q (q (q (w 0x28d400785110561 0x146ae80011572 0x1c9c527807f153a 0x2c0144005953a) (w 0x54025400b8002 0x1c64002caad000a 0x160028c650692 0x1afa007c0751bd9)) (q (w 0x4ac0968f570d4e 0x1c3c1eb8c17086a 0x98c209865b0e62 0x250c2888944803b) (w 0x622014c001126e 0xc4406c402d84c6 0x196c131899b119a 0x1a741a08dab0e62))) (q (q (w 0x1201dc70f0d86 0xaf4780404b9676 0x2ee42b78a89021a 0x3a02fc0050096) (w 0x24a2007c0010032 0x24a2041c59501b6 0x35c0008943007a 0x171475788f515fe)) (q (w 0x3c0418019000a 0x15bc05d8001021a 0x3ebc02f804b000a 0x1bc002400f800a) (w 0x2a02007c00f0096 0x16449e403d8002 0x145dc856f1512 0x1660028faf0096)))) (q (q (q (w 0x142b7806703b5 0x3ebc02c804b001e 0x3e0029015000a 0x3c0028faf00a1) (w 0x142b7809080b3 0x2ae2007c00f00b2 0x8bc08240598002 0x3cc808889f1cea)) (q (w 0x155c02787171506 0x11c4c5405f8ade 0x31044b2804781fa 0x15843048315150a) (w 0x3ac0be86e3117a 0x1b742e286c30342 0x2a0c73c810d0ade 0x3442b7871701e6))) (q (q (w 0x1fbc45688cf009e 0x2d4c47e88f711f2 0x17142ab805f0df2 0x17e209836d01c2) (w 0x269c2b080471229 0xfdc3f788ad02fa 0x99c46488fd11ee 0x1b0c06290111ca6)) (q (w 0xdb407086dd0b8a 0x2a0c0f784130ade 0x15bc38b80f312ca 0x1a84027810d01a2) (w 0x155c02f868f0d3e 0xf42028657008a 0x14007804b0ade 0x14440068688808f))))) (q (q (q (q (w 0xf402380450cca 0x17142b78bb901a2 0x12c38b800f000a 0x36025800500de) (w 0x15c42b781151279 0x1cf43cc804b000a 0x1d6400786dd001a 0x147d78f88801b)) (q (w 0x1603f800d002a 0x1c6455c400d81da 0xf60008a93001f 0x16b43a980791a85) (w 0x2aec3c280591ede 0x1160008ab7000a 0x5b40b980890275 0x1e2c08a8942808f))) (q (q (w 0x1cba025c001000a 0x25aa027c10d057a 0x1ac0e88841189a 0xde44c8806515f6) (w 0x18040278263003e 0x1c5c55980050f16 0x402581250826 0x11455b803d1572)) (q (w 0x455c84230002 0x11407f8a44808b 0x2ae455b803d0096 0x338c1ae403d8002) (w 0x80c09f887b02e2 0x345dc4045821e 0x37c42c580c88097 0x26644ba83d703ae)))) (q (q (q (w 0xc600280450062 0x11601e870f0e32 0x11402fc7190779 0x75c21a40458096) (w 0x25d42c58ac507ae 0x1402680c90e46 0x1eec6f640658e32 0x4fc00080a102d6)) (q (w 0x1c6403289990406 0x116022804b000a 0x17a025c71915b5 0x116078808d008a) (w 0x17e03482a9022d 0x23400a8719149d 0x41a00bc045002e 0x1e4410a81030652))) (q (q (w 0x3232022c2e90222 0x143008b9f0002 0x19e026800480cb 0x163c35482e50861) (w 0x1b411f84750b2e 0xf5c6f88069982e 0x47c60a806712ea 0x5c0a98999019e)) (q (w 0x38401e870f0e62 0x104c0328acf06da 0x2b142cb86be80d7 0x1c8c6f8823f08ea) (w 0x19c4ba80b707ae 0x14300806b0376 0x384387873102a6 0xf400b8acf06da)))))) (q (q (q (q (q (w 0x26a035c41300ca 0x56437987d50d82 0x39fc0738e291f52 0x1b6000854d0a9e) (w 0x353c6f6844511f9 0x185c37986c10032 0x47c39e806d09ee 0x141cb89990842)) (q (w 0x44424180770002 0x1e441b682e900be 0x1144ba81d30eb2 0x6600280431332) (w 0x18743ea85c115e1 0x39fc0738fa902b2 0x1408f854d0a9e 0x13bc06040438002))) (q (q (w 0x185c3918ac50ca6 0x1ec39e80430b56 0xe5c0e884211516 0x143c88001000a) (w 0x293c4cc803d0032 0xdcc00b806500d6 0x140358a4f0f22 0x6638c83bd0e32)) (q (w 0xf5c0578c1500d1 0x47c0e9870f0e62 0x163c68e40438842 0x37c411f84750b2e) (w 0x180405b83d70826 0x2b3c3988153000a 0x17e51a897514e2 0x2a74034c78b009d)))) (q (q (q (w 0x373a035c0050032 0x383c18b89170b5e 0x5c00281dd00d6 0x108400c88e7153a) (w 0x2a4005843e80d7 0x40c02280e30652 0x1ac520805d042a 0x5c3ac8a270242)) (q (w 0x26340028a9d0f16 0x2a7438d807d0032 0x102005c0050032 0xa140ac822f01ce) (w 0x20c441988050fb2 0x13c131845b00f6 0x10c520805d0122 0x263409081d30842))) (q (q (w 0x2a5c52c803d00ca 0x1c6c51388e70f16 0x259c0028017153a 0x12020c0190016) (w 0x79c00e404580d2 0x290200ec0050c02 0x104022801d024e 0xf4032800b12ce)) (q (w 0x289c4738a9714b2 0x1400b8a9d0e36 0x196453e400b8032 0xf400c88e70016) (w 0x2c0258a9a8017 0x80c07980468017 0x661eb8048802f 0x391c3a78e7f1c51))))) (q (q (q (q (w 0x407987850b5a 0x7400c8bb8803b 0x3b8c00b89751332 0x54527810f000a) (w 0x2a2a00ec00b129a 0x2a020ca35031e 0x25d200ec01d1a6e 0xefc1eb805500ea)) (q (w 0x3cc101814e808b 0x544af40478002 0x3d4023404b9252 0x1cc1678254809f) (w 0x403a81b9006a 0x218431a8578806b 0x26a41a680230e12 0x239444f8c271426))) (q (q (w 0x403c09788fd1082 0x2c00286011aa2 0x104c01e870f0e62 0x2bfc62a8c008047) (w 0xf5c0798aef11ea 0x38c202ac015149e 0xc5c6f689230172 0x162c50a8a170602)) (q (w 0x4402a85c10c3e 0x2664101806712ea 0x1407980ef0046 0x345dc870f159e) (w 0x293c209803d003a 0x28d4000894d002a 0x26640248974803b 0x140278ee3008a)))) (q (q (q (w 0x8e07a8015149e 0x25340068bb9003a 0x760058d370016 0x26b2024c00500d2) (w 0x284c5e88eaf02ae 0x23e4398870f1c4e 0x212c61388a115fe 0x22cc45588af02ba)) (q (w 0x1ad4131841301f2 0x25144a389350c52 0xf400181150cce 0x1e2c38b800b0aae) (w 0x3840248005003a 0x97c07b8936809f 0xf43008003022a 0x98c002878b0016))) (q (q (w 0x48c024801d048a 0x1f44c5403d809e 0x2a0c1318093003e 0x1406f815d0e2e) (w 0x2c7cb85730826 0x7e01e8049003a 0x7400585731a0d 0x7438d801f007a)) (q (w 0x7e0288a4e803b 0x664cb801912e5 0x6201ec01d15b5 0x3ec1938ee3008e) (w 0x1401e801d0016 0x12603c8cf28033 0x2c00e80190109 0x2a24038800a8033))))))))) (q (q (q (q (q (q (q (w 0x2e01e801d0032 0x6600586c30059 0x253200ec001065d 0xac2006cbb9001a) (w 0x3d3c018802d8032 0x1455c80030e1e 0x3c4000800b0dba 0x3651a894d001a)) (q (w 0x36006872701e1 0x451580191565 0x646aa868c8063 0x3200cc00b0632) (w 0x38a43aa400d80a6 0x42d68ebb1936 0x2e7c6bc803d877e 0x3b82027c0050c02))) (q (q (w 0x26640408975007a 0x1d646098923009e 0x18045cf84410dba 0x28d40058413000a) (w 0x1a5c8038d6c807b 0x1be439b82b909c6 0x126c58188670e0a 0x2c4c45088cf1afa)) (q (w 0x210c4238afb174a 0x4b4133803d1082 0x38400586c30c52 0x28d42098acf1572) (w 0x3415880011516 0xf43318a8a807b 0xf60008ab90016 0x28d401e8d7f0059)))) (q (q (q (w 0x17a016c0010016 0x38400689750086 0x2ae43878a35159e 0x14016804d0002) (w 0x62006c7190e4e 0x7454f402d809a 0x2a7200ec00d000a 0x12bc66d403d801a)) (q (w 0xf1427e88a100c6 0x1d5c075831511ea 0x58422187fd0fee 0x2a5436186570c52) (w 0x1cc434e803d0e2e 0x2a5c549800b003a 0x289c0008413001a 0x3600681fb001a))) (q (q (w 0x2438c80050036 0x3a004c005001a 0x15c01f400f8002 0x162c2a68e7f0912) (w 0x19243878a8b012a 0x2c002800f0cae 0x4c2007c719001a 0x1c6451a800f0e46)) (q (w 0x13fc2ee400f8012 0x2d5c4db88c90b2e 0xd044668881174a 0x9f44d181f30076) (w 0x1804361899b04c6 0x1a743878731000a 0x3a00ec00b0cca 0x10846df400f8e4e))))) (q (q (q (q (w 0x1a74398853101d6 0x263410e89170cae 0x243c78d0b0412 0x174473800b1526) (w 0x140068a41153a 0x3c53e8001001e 0x2c364826a8013 0x66c01c400d8012)) (q (w 0x3e004800b14ae 0x2acc005865f0061 0xc60008ab90e2e 0x86423c808b01a5) (w 0x704180891b014a 0x75c0978d4b04c2 0x25ac4c883d70bae 0x2477180ef002e))) (q (q (w 0x1fdc47e87ef1096 0x140868f6f02ba 0x104c55c87171566 0x2a0201cc0010016) (w 0x49477d87090976 0x309c45680391286 0x5743fb88fd11ee 0x2acc018810d1ede)) (q (w 0x2ae451587170826 0x4004800b000a 0x434087894c8063 0xee7b780408073) (w 0x242ab810d0081 0x1401d8001000a 0xee00080090aae 0x18cc43780270f3d)))) (q (q (q (w 0x228429a817719b6 0x23d418e89db184e 0x16c43fe80eb11fa 0x1cc400286010826) (w 0x1b0c0c9869d0e1e 0x128c2218f190c52 0x9e004800b02c2 0x2c2218f190005)) (q (w 0xec5cf80310012 0x264a01ec0050c02 0x3b8c00b8d55051a 0x240058717128a) (w 0xe40028601173e 0x75c52b8a34807f 0x5c771899912ea 0xc4004800b129a))) (q (q (w 0x14300803b173e 0xf401f40418072 0xf601d80310082 0xf401fcd370011) (w 0x35540f381e88083 0x195c013404392da 0x2420981250086 0x143008b9f0d3a)) (q (w 0x36c43ab40278016 0x28b465f86d902c2 0x19c0138d53145e 0x2e7c01e80410e2e) (w 0x2c00286010076 0x9e01880e10012 0x155c51a818f0005 0xe00080050012)))))) (q (q (q (q (q (w 0x1c5c07d8029014d 0x83c01a40298016 0xefc1eb89750b5e 0x25340018b9f0d1a) (w 0x140188601146a 0xe00580270632 0x6402380611459 0x2e7c39880670026)) (q (w 0xc38b80291ede 0x1422086dd0c02 0xc400580270cca 0x350c3c080488007) (w 0x138a009c0050536 0x371c384834b075e 0x362477d800d0b9a 0x2c4c6f088a11006))) (q (q (w 0x210c422825d15f6 0x4945fc8c811082 0x2b3c51a80b70826 0x240098f6f01d2) (w 0x1994002844101c2 0x2c01383190062 0xb2006c00302a6 0x18045cf800b0cca)) (q (w 0x404a00cc0050e2e 0x1b641a081c7058e 0x18a422187c104fa 0x645178a2d0d86) (w 0x1c3c39880e10e2e 0x345cf80310d3a 0x2400583190c02 0x1a3200cc005004e)))) (q (q (q (w 0x6451a829b008a 0xc0a9800d173e 0x180401880270632 0xe220800b000a) (w 0x2e7c00d810d1edd 0x2062006c0050c02 0x23ac1b78ba50ac6 0x1d5c6a68cbf11ca)) (q (w 0xfc00f40199b56 0x3c6a640278006 0x3e004800b0bae 0x24dc3c78d9d1a15) (w 0x12c00780ad002e 0x180408e824500ce 0x434006800b000a 0x15cc004400f8002))) (q (q (w 0x1cc400c80088053 0x2c32b870f0d86 0xa451f40198c52 0xc013800f0006) (w 0x45b580088053 0x11c4325889e805b 0xcc11782911cea 0x1c3c34e8019077e)) (q (w 0xa43c78133005a 0x14086800d0016 0x3f9c0018027001e 0x1c5c0018009001e) (w 0x3e5c091400d804e 0x360018009001a 0x847b780f30025 0x18045cf801b1a86))))) (q (q (q (q (w 0x3e0068003000a 0x2914524801d148d 0x3c006800301c2 0x3e00080270e2e) (w 0x2c36e83330265 0x9c0078717001a 0x9f2007c001000a 0x1e3c51680a301ba)) (q (w 0x287c515871700ba 0xc006800f146a 0x2400580050c02 0x3247cd40038002) (w 0x143008b9f0b5a 0x8c7cd40058012 0x1c6c00280030012 0x115c07840038006))) (q (q (w 0x3346a140058006 0x350c59d80048013 0x165dc894d0142 0x2a72005c10f01a9) (w 0x360018ae30e3e 0x2532002c0051a6e 0x13dc7e6400f9dc6 0x4e00086bb05aa)) (q (w 0x457186d51a75 0xa4406340198006 0x4400c86ed0de6 0x3bc01c8ae30ef2) (w 0x1b4a00cc003129a 0x22ac2268101054a 0x2b6c342862f1086 0x4c20881d70032)))) (q (q (q (w 0x5c00583d71332 0x196400780a112ea 0x1643248a8b1676 0x28d400680050e7a) (w 0x34dc000894d0072 0xcec0724005801a 0x12005c0031f5a 0x2b12002c003013e)) (q (w 0x160018005000e 0x1e001814b0195 0x1c540018951000a 0xc547400f800a) (w 0x3c5bc80048027 0x1600287150006 0x7a007c00315c5 0x3e00780050b0a))) (q (q (w 0xda00bc0031672 0x3214001800f000a 0x1c54001800f002e 0xc33b4005801e) (w 0x4c38a8a8a801f 0x1fc2b7805a8027 0x6600080be802f 0x3e00780170025)) (q (w 0x3c03f85711c01 0x5e38a801e801f 0xc38f857303c1 0x3340828ae28037) (w 0x76001814b12a2 0x210411982391619 0x25d41eb844717ba 0x199c18b812f0822))))))) (q (q (q (q (w 0x248c4cc81d1041e 0x2b3c55c8a3515c2 0x946a180110056 0x3cc0778715005e) (w 0x1f1a008c001000a 0x25c10388ff15da 0x22cc6138c051256 0x251413186b5093a)) (q (w 0x250c49a894d0e2e 0x743bc805b0022 0x4002800f0026 0x5452940118016) (w 0x5c00ac00312a2 0x3ffc57140118022 0x6c00880130006 0x2b6a008c0110026))) (q (q (w 0xc0088adf0e2a 0x197c38b8ab28023 0x40028d7f0cca 0xc0038950802f) (w 0xc00440078e2a 0x40c78a348013 0x438f80088003 0x12f442f40019772)) (q (w 0x1b9c280840b0456 0x232c22486b51942 0x2642188011156 0x6424483bf1216) (w 0x5c2d78bab041e 0x66002869d0632 0x25d41eb862f0011 0x1a7418c80170032)))) (q (q (w 0x253451a800501e6 0x44000800d00b2 0x32000c00f0026 0x4c00080058ae6) (w 0x600980050016 0xc5b74005800e 0xc04740078002 0x400280070013)) (q (w 0xc2f1801f0003 0xe0018b6f000b 0x52003c7150009 0x1400080070012) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h28 h44 h60 h64 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,Z4034,Z809,Z809⟩,Z1546,Z2435⟩,⟨⟨Z173,Z3729,Z173,Z173⟩,⟨(R Z1010 u28 28),(R Z4106 u100 100),(R Z1010 u28 28),(R Z1010 u28 28)⟩,(R u37 (R u1 Z1677 1) 37),Z2688⟩,⟨⟨(R u106 Z492 106),Z3896,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1182,(R u37 Z1961 37),(R u57 Z2923 57)⟩,⟨⟨Z647,Z3964,Z647,Z647⟩,(R Z1388 u89 89),Z2299,Z3302⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z830,Z4051,Z830,Z830⟩,Z1572,(R Z2484 u108 108)⟩,⟨⟨(R Z296 u69 69),Z3776,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1041,Z4132,Z1041,Z1041⟩,Z1782,Z2766⟩,⟨⟨Z519,Z3914,Z519,Z519⟩,Z1213,Z2017,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z697,Z3982,Z697,Z697⟩,Z1437,Z2358,Z3321⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z908,Z4069,Z908,Z908⟩,Z1606,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z352 u69 69),Z3820,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u21 Z1083 21),Z4149,(R u21 Z1083 21),(R u21 Z1083 21)⟩,(R u37 Z1875 37),Z2806⟩,⟨⟨Z546,Z3931,Z546,Z546⟩,Z1229,Z2057,(R Z3180 u64 64)⟩,⟨⟨Z749,Z4000,Z749,Z749⟩,Z1501,Z2382,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3661,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z944,Z4087,Z944,Z944⟩,Z1644,Z2657⟩,⟨⟨(R u65 Z437 65),Z3866,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u21 Z1140 21),(R Z4165 u60 60),(R u21 Z1140 21),(R u21 Z1140 21)⟩,(R u37 Z1910 37),(R Z2880 u64 64)⟩,⟨⟨Z597,Z3947,Z597,Z597⟩,Z1326,(R u44 Z2179 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z786,Z4016,Z786,Z786⟩,Z1525,Z2411,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z813,(R Z4038 u100 100),Z813,Z813⟩,Z1553,(R u44 Z2453 44)⟩,⟨⟨Z181,Z3742,Z181,Z181⟩,⟨(R Z1015 u28 28),(R Z4110 u100 100),(R Z1015 u28 28),(R Z1015 u28 28)⟩,Z1712,(R Z2697 u100 100)⟩,⟨⟨(R u106 Z498 106),Z3900,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1191,Z1983,(R u57 Z2927 57)⟩,⟨⟨(R Z666 u69 69),Z3968,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1424,(R (R Z2325 u105 105) u125 125),Z3306⟩⟩,⟨⟨⟨Z61,Z3570,Z61,Z61⟩,⟨(R u21 (R u1 Z849 1) 21),Z4056,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1582,(R u57 Z2490 57)⟩,⟨⟨Z308,Z3784,Z308,Z308⟩,⟨(R u85 Z1062 85),Z4136,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R Z1812 u100 100),Z2771⟩,⟨⟨Z528,Z3918,Z528,Z528⟩,Z1217,Z2025,(R u123 Z3083 123)⟩,⟨⟨Z703,Z3986,Z703,Z703⟩,Z1441,Z2365,Z3326⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3618,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z924,Z4073,Z924,Z924⟩,(R (R Z1628 u28 28) u64 64),Z2594⟩,⟨⟨Z379,Z3826,Z379,Z379⟩,⟨(R u85 Z1103 85),Z4153,(R u85 Z1103 85),(R u85 Z1103 85)⟩,(R u101 Z1891 101),Z2814⟩,⟨⟨Z551,Z3935,Z551,Z551⟩,(R u57 Z1245 57),(R u57 Z2083 57),(R Z3184 u64 64)⟩,⟨⟨Z772,Z4004,Z772,Z772⟩,Z1507,Z2390,Z3403⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z956,Z4092,Z956,Z956⟩,Z1648,Z2666⟩,⟨⟨Z460,Z3875,Z460,Z460⟩,(R u21 Z1144 21),Z1931,Z2900⟩,⟨⟨Z608,Z3952,Z608,Z608⟩,(R (R Z1339 u89 89) u122 122),(R Z2196 u59 59),Z3246⟩,⟨⟨Z790,Z4020,Z790,Z790⟩,Z1532,Z2415,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z817,Z4043,Z817,Z817⟩,Z1559,Z2465⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1028,Z4124,Z1028,Z1028⟩,(R u106 Z1755 106),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z502,Z3904,Z502,Z502⟩,Z1195,(R u101 Z1988 101),(R u57 Z2953 57)⟩,⟨⟨Z671,Z3973,Z671,Z671⟩,Z1429,Z2343,Z3310⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3577,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z894,Z4060,Z894,Z894⟩,Z1587,Z2562⟩,⟨⟨Z331,Z3791,Z331,Z331⟩,⟨(R u85 Z1069 85),Z4140,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u44 Z1820 44),Z2792⟩,⟨⟨Z532,Z3922,Z532,Z532⟩,Z1221,Z2030,(R u57 Z3106 57)⟩,⟨⟨Z717,Z3990,Z717,Z717⟩,(R u21 Z1449 21),Z2369,Z3333⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,Z4077,Z930,Z930⟩,(R (R Z1632 u28 28) u64 64),(R Z2619 u59 59)⟩,⟨⟨Z403,Z3830,Z403,Z403⟩,⟨(R u85 Z1109 85),(R Z4157 u60 60),(R u85 Z1109 85),(R u85 Z1109 85)⟩,(R u101 Z1896 101),Z2829⟩,⟨⟨Z564,Z3939,Z564,Z564⟩,Z1293,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z777,Z4008,Z777,Z777⟩,Z1513,Z2398,Z3427⟩⟩,⟨⟨⟨Z155,Z3716,Z155,Z155⟩,⟨Z967,(R Z4097 u60 60),Z967,Z967⟩,Z1654,Z2674⟩,⟨⟨Z471,Z3880,Z471,Z471⟩,(R u85 Z1157 85),(R u101 Z1936 101),Z2908⟩,⟨⟨(R Z616 u108 108),Z3956,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1362 u28 28),(R u44 Z2230 44),Z3293⟩,⟨⟨Z794,Z4025,Z794,Z794⟩,Z1538,Z2420,Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3539,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z821,(R Z4047 u60 60),Z821,Z821⟩,Z1565,Z2477⟩,⟨⟨Z287,Z3763,Z287,Z287⟩,⟨Z1037,Z4128,Z1037,Z1037⟩,Z1765,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z506,Z3909,Z506,Z506⟩,Z1200,(R u101 Z1999 101),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z684,(R Z3978 u60 60),Z684,Z684⟩,Z1433,(R Z2351 u42 42),Z3314⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z899,Z4064,Z899,Z899⟩,Z1596,Z2580⟩,⟨⟨Z335,Z3810,Z335,Z335⟩,⟨(R u21 Z1077 21),(R Z4145 u60 60),(R u21 Z1077 21),(R u21 Z1077 21)⟩,(R u44 Z1833 44),Z2797⟩,⟨⟨Z542,Z3926,Z542,Z542⟩,Z1225,Z2046,(R u57 Z3118 57)⟩,⟨⟨Z723,(R Z3994 u100 100),Z723,Z723⟩,(R u85 Z1481 85),(R u106 Z2373 106),Z3341⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z934,Z4083,Z934,Z934⟩,Z1639,Z2650⟩,⟨⟨(R u1 Z408 1),Z3837,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1129,Z4161,Z1129,Z1129⟩,Z1905,Z2855⟩,⟨⟨(R Z586 u28 28),Z3943,(R Z586 u28 28),(R Z586 u28 28)⟩,(R Z1311 u28 28),(R u44 Z2171 44),Z3211⟩,⟨⟨Z781,(R Z4012 u60 60),Z781,Z781⟩,Z1517,Z2402,Z3437⟩⟩,⟨⟨⟨Z160,Z3724,Z160,Z160⟩,⟨Z988,Z4101,Z988,Z988⟩,Z1658,Z2680⟩,⟨⟨Z486,Z3884,Z486,Z486⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R u57 Z2915 57)⟩,⟨⟨Z621,Z3960,Z621,Z621⟩,(R (R Z1366 u28 28) u59 59),(R (R u44 (R Z2249 u42 42) 44) u60 60),Z3298⟩,⟨⟨Z805,Z4030,Z805,Z805⟩,Z1542,Z2431,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z810,Z4035,Z810,Z810⟩,Z1547,(R u44 Z2436 44)⟩,⟨⟨Z175,Z3730,Z175,Z175⟩,⟨(R Z1011 u28 28),(R Z4107 u100 100),(R Z1011 u28 28),(R Z1011 u28 28)⟩,(R u37 (R u1 Z1678 1) 37),Z2691⟩,⟨⟨(R u106 Z495 106),Z3897,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1187,(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨⟨Z648,Z3965,Z648,Z648⟩,Z1421,(R u101 Z2304 101),Z3303⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4052,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1573,Z2485⟩,⟨⟨(R Z298 u69 69),Z3778,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u21 Z1044 21),Z4133,(R u21 Z1044 21),(R u21 Z1044 21)⟩,Z1785,Z2767⟩,⟨⟨Z520,(R Z3915 u60 60),Z520,Z520⟩,Z1214,Z2019,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z698,Z3983,Z698,Z698⟩,Z1438,Z2359,Z3322⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z920,Z4070,Z920,Z920⟩,Z1608,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z353,Z3821,Z353,Z353⟩,⟨(R u21 Z1085 21),Z4150,(R u21 Z1085 21),(R u21 Z1085 21)⟩,(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨Z547,Z3932,Z547,Z547⟩,Z1230,(R Z2060 u100 100),(R Z3181 u64 64)⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,Z1503,Z2385,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3663,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z945,Z4088,Z945,Z945⟩,Z1645,Z2659⟩,⟨⟨(R u65 Z443 65),Z3868,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u21 Z1141 21),(R Z4166 u60 60),(R u21 Z1141 21),(R u21 Z1141 21)⟩,(R u37 Z1911 37),(R Z2881 u64 64)⟩,⟨⟨Z599,Z3948,Z599,Z599⟩,(R (R Z1336 u89 89) u122 122),Z2181,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z787,Z4017,Z787,Z787⟩,Z1527,Z2412,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z814,Z4040,Z814,Z814⟩,Z1554,(R Z2459 u64 64)⟩,⟨⟨Z184,Z3746,Z184,Z184⟩,⟨Z1018,(R (R Z4111 u60 60) u100 100),Z1018,Z1018⟩,Z1724,(R Z2698 u100 100)⟩,⟨⟨Z499,Z3901,Z499,Z499⟩,Z1192,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨⟨(R Z668 u69 69),(R Z3969 u100 100),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1426,Z2329,Z3307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4057,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1583,Z2511⟩,⟨⟨Z309,Z3786,Z309,Z309⟩,⟨(R u85 Z1064 85),Z4137,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R Z1814 u100 100),Z2776⟩,⟨⟨Z529,Z3919,Z529,Z529⟩,Z1218,Z2026,(R u123 Z3085 123)⟩,⟨⟨Z707,Z3987,Z707,Z707⟩,Z1442,(R u106 Z2366 106),Z3327⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3619,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z926,Z4074,Z926,Z926⟩,(R (R Z1629 u28 28) u64 64),(R Z2615 u59 59)⟩,⟨⟨Z386,Z3827,Z386,Z386⟩,⟨(R u85 Z1106 85),Z4154,(R u85 Z1106 85),(R u85 Z1106 85)⟩,(R u101 Z1892 101),Z2815⟩,⟨⟨Z555,Z3936,Z555,Z555⟩,(R u57 Z1248 57),(R u106 Z2161 106),Z3200⟩,⟨⟨Z773,Z4005,Z773,Z773⟩,Z1510,Z2392,Z3408⟩⟩,⟨⟨⟨Z149,Z3675,Z149,Z149⟩,⟨Z957,Z4094,Z957,Z957⟩,Z1650,(R Z2668 u60 60)⟩,⟨⟨Z462,Z3876,Z462,Z462⟩,(R u21 Z1145 21),(R u101 Z1932 101),Z2903⟩,⟨⟨(R Z613 u108 108),Z3953,(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1340 u122 122),(R u123 Z2213 123),(R Z3261 u125 125)⟩,⟨⟨Z791,Z4021,Z791,Z791⟩,Z1533,Z2416,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z818,Z4044,Z818,Z818⟩,Z1560,Z2469⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1033,Z4125,Z1033,Z1033⟩,(R u106 Z1756 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u106 Z503 106),Z3905,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1196,(R u101 Z1996 101),(R u57 Z2955 57)⟩,⟨⟨Z674,Z3974,Z674,Z674⟩,Z1430,Z2344,Z3311⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3578,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z896,Z4061,Z896,Z896⟩,Z1588,Z2563⟩,⟨⟨Z332,Z3792,Z332,Z332⟩,⟨(R u85 Z1073 85),Z4141,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z1822,Z2793⟩,⟨⟨Z534,Z3923,Z534,Z534⟩,Z1222,Z2031,(R u57 Z3111 57)⟩,⟨⟨Z718,Z3991,Z718,Z718⟩,(R u21 Z1452 21),Z2370,Z3334⟩⟩,⟨⟨⟨Z113,Z3639,Z113,Z113⟩,⟨Z931,Z4078,Z931,Z931⟩,Z1633,(R Z2620 u59 59)⟩,⟨⟨Z404,Z3832,Z404,Z404⟩,⟨(R u85 Z1110 85),Z4158,(R u85 Z1110 85),(R u85 Z1110 85)⟩,(R u101 Z1898 101),Z2832⟩,⟨⟨Z565,Z3940,Z565,Z565⟩,Z1305,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z778,Z4009,Z778,Z778⟩,Z1514,Z2399,Z3428⟩⟩,⟨⟨⟨Z157,Z3719,Z157,Z157⟩,⟨Z968,(R Z4098 u60 60),Z968,Z968⟩,Z1655,Z2675⟩,⟨⟨Z473,Z3881,Z473,Z473⟩,(R u85 Z1158 85),(R u101 Z1937 101),Z2909⟩,⟨⟨(R Z617 u108 108),Z3957,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1363 u28 28) u59 59),(R u44 Z2232 44),Z3295⟩,⟨⟨Z796,Z4026,Z796,Z796⟩,Z1539,Z2421,Z3489⟩⟩⟩,⟨⟨⟨⟨Z35,Z3540,Z35,Z35⟩,⟨Z822,Z4048,Z822,Z822⟩,Z1566,Z2481⟩,⟨⟨Z288,Z3764,Z288,Z288⟩,⟨Z1038,Z4129,Z1038,Z1038⟩,Z1771,Z2753⟩,⟨⟨Z512,Z3910,Z512,Z512⟩,Z1201,(R u101 Z2000 101),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z687,Z3979,Z687,Z687⟩,Z1434,(R Z2352 u42 42),Z3317⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3598,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,Z4065,Z901,Z901⟩,Z1601,Z2583⟩,⟨⟨Z336,Z3816,Z336,Z336⟩,⟨(R u21 Z1078 21),Z4146,(R u21 Z1078 21),(R u21 Z1078 21)⟩,(R u44 Z1835 44),Z2802⟩,⟨⟨Z543,Z3927,Z543,Z543⟩,Z1226,Z2047,(R u57 Z3124 57)⟩,⟨⟨Z724,Z3997,Z724,Z724⟩,(R u85 Z1487 85),(R u106 Z2374 106),Z3347⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z936,Z4084,Z936,Z936⟩,Z1640,Z2651⟩,⟨⟨(R u1 Z411 1),Z3841,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1130 21),(R Z4162 u60 60),(R u21 Z1130 21),(R u21 Z1130 21)⟩,(R u37 Z1906 37),Z2858⟩,⟨⟨Z593,Z3944,Z593,Z593⟩,(R Z1312 u28 28),(R u44 Z2174 44),Z3225⟩,⟨⟨Z782,Z4013,Z782,Z782⟩,Z1518,Z2404,Z3439⟩⟩,⟨⟨⟨Z161,Z3725,Z161,Z161⟩,⟨Z989,Z4102,Z989,Z989⟩,Z1659,Z2682⟩,⟨⟨Z488,Z3885,Z488,Z488⟩,(R u85 Z1170 85),Z1958,(R u57 Z2916 57)⟩,⟨⟨Z622,Z3961,Z622,Z622⟩,(R Z1367 u59 59),Z2276,Z3299⟩,⟨⟨Z806,(R Z4031 u60 60),Z806,Z806⟩,Z1543,Z2432,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z811,Z4036,Z811,Z811⟩,Z1550,(R u44 Z2442 44)⟩,⟨⟨Z178,Z3732,Z178,Z178⟩,⟨(R Z1013 u28 28),(R Z4108 u100 100),(R Z1013 u28 28),(R Z1013 u28 28)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2694 u100 100)⟩,⟨⟨Z496,Z3898,Z496,Z496⟩,Z1189,(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨⟨Z656,Z3966,Z656,Z656⟩,Z1422,(R u101 Z2311 101),Z3304⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4053 u100 100),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1577,(R Z2486 u108 108)⟩,⟨⟨Z300,Z3780,Z300,Z300⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4134,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,Z1787,Z2768⟩,⟨⟨Z522,Z3916,Z522,Z522⟩,Z1215,Z2022,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z701,Z3984,Z701,Z701⟩,Z1439,(R u106 Z2361 106),Z3323⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3616,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z922,Z4071,Z922,Z922⟩,Z1609,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z376,Z3823,Z376,Z376⟩,⟨(R u21 Z1086 21),(R Z4151 u60 60),(R u21 Z1086 21),(R u21 Z1086 21)⟩,(R u101 Z1889 101),Z2812⟩,⟨⟨Z548,Z3933,Z548,Z548⟩,(R u57 Z1239 57),(R u57 Z2076 57),(R Z3182 u64 64)⟩,⟨⟨Z769,Z4002,Z769,Z769⟩,Z1504,Z2388,Z3395⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z946,Z4089,Z946,Z946⟩,Z1646,Z2660⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3873,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R u21 Z1142 21),Z4167,(R u21 Z1142 21),(R u21 Z1142 21)⟩,(R u37 Z1913 37),(R Z2884 u64 64)⟩,⟨⟨Z603,(R Z3949 u100 100),Z603,Z603⟩,(R (R Z1337 u89 89) u122 122),Z2183,(R Z3237 u59 59)⟩,⟨⟨Z788,Z4018,Z788,Z788⟩,Z1529,Z2413,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z815,Z4041,Z815,Z815⟩,Z1557,Z2463⟩,⟨⟨(R Z189 u100 100),Z3747,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1026,(R Z4112 u100 100),Z1026,Z1026⟩,Z1728,Z2700⟩,⟨⟨(R u106 Z500 106),Z3902,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1193,(R u101 Z1986 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R Z669 u69 69),Z3971,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1427,Z2332,Z3308⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4058,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1584,Z2541⟩,⟨⟨(R Z323 u5 5),Z3787,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u85 Z1066 85),(R Z4138 u60 60),(R u85 Z1066 85),(R u85 Z1066 85)⟩,(R Z1815 u100 100),Z2778⟩,⟨⟨Z530,Z3920,Z530,Z530⟩,Z1219,Z2028,(R u123 Z3087 123)⟩,⟨⟨Z709,Z3988,Z709,Z709⟩,Z1445,(R u106 Z2367 106),Z3328⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3620,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z927,Z4075,Z927,Z927⟩,(R Z1630 u64 64),(R Z2616 u59 59)⟩,⟨⟨Z400,Z3828,Z400,Z400⟩,⟨(R u85 Z1107 85),Z4155,(R u85 Z1107 85),(R u85 Z1107 85)⟩,(R u101 Z1894 101),Z2823⟩,⟨⟨Z556,(R Z3937 u60 60),Z556,Z556⟩,(R u57 Z1251 57),(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3204⟩,⟨⟨Z774,Z4006,Z774,Z774⟩,Z1511,Z2394,Z3412⟩⟩,⟨⟨⟨Z151,Z3684,Z151,Z151⟩,⟨Z959,Z4095,Z959,Z959⟩,Z1652,(R Z2672 u60 60)⟩,⟨⟨Z465,Z3877,Z465,Z465⟩,Z1154,(R u101 Z1933 101),Z2906⟩,⟨⟨(R Z614 u108 108),Z3954,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1341,(R (R Z2218 u105 105) u108 108),Z3291⟩,⟨⟨Z792,(R Z4022 u100 100),Z792,Z792⟩,Z1536,Z2417,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z819,Z4045,Z819,Z819⟩,Z1562,Z2475⟩,⟨⟨(R Z272 u5 5),Z3759,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,(R u106 Z1758 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u106 Z504 106),(R Z3906 u100 100),(R u106 Z504 106),(R u106 Z504 106)⟩,Z1197,(R u101 Z1997 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z678,Z3976,Z678,Z678⟩,Z1431,Z2345,Z3312⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R Z4062 u60 60),Z897,Z897⟩,Z1589,Z2565⟩,⟨⟨Z333,Z3793,Z333,Z333⟩,⟨(R u85 (R Z1075 u69 69) 85),Z4143,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,(R u44 Z1823 44),Z2794⟩,⟨⟨Z539,Z3924,Z539,Z539⟩,Z1223,Z2033,(R u57 Z3112 57)⟩,⟨⟨Z719,Z3992,Z719,Z719⟩,Z1470,Z2371,Z3337⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z932,(R Z4079 u100 100),Z932,Z932⟩,Z1634,Z2647⟩,⟨⟨Z405,Z3833,Z405,Z405⟩,⟨(R u85 Z1111 85),Z4159,(R u85 Z1111 85),(R u85 Z1111 85)⟩,(R u101 Z1901 101),Z2840⟩,⟨⟨Z566,Z3941,Z566,Z566⟩,(R Z1309 u28 28),(R (R (R u106 Z2169 106) u108 108) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z779,Z4010,Z779,Z779⟩,Z1515,Z2400,Z3432⟩⟩,⟨⟨⟨Z158,Z3721,Z158,Z158⟩,⟨Z970,Z4099,Z970,Z970⟩,Z1656,Z2677⟩,⟨⟨Z476,Z3882,Z476,Z476⟩,(R u85 Z1166 85),(R u101 Z1938 101),Z2910⟩,⟨⟨Z618,(R Z3958 u60 60),Z618,Z618⟩,(R (R Z1364 u28 28) u59 59),(R u44 Z2241 44),Z3296⟩,⟨⟨Z797,Z4027,Z797,Z797⟩,Z1540,Z2424,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3545,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z823,Z4049,Z823,Z823⟩,Z1569,(R Z2482 u108 108)⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨Z1039,(R Z4130 u60 60),Z1039,Z1039⟩,Z1773,Z2764⟩,⟨⟨Z515,Z3911,Z515,Z515⟩,Z1202,Z2009,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z694,Z3980,Z694,Z694⟩,Z1435,(R Z2355 u42 42),Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3602,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z903,Z4066,Z903,Z903⟩,Z1603,Z2586⟩,⟨⟨Z344,Z3817,Z344,Z344⟩,⟨(R u21 Z1080 21),Z4147,(R u21 Z1080 21),(R u21 Z1080 21)⟩,(R u44 Z1836 44),Z2803⟩,⟨⟨Z544,(R Z3928 u100 100),Z544,Z544⟩,Z1227,Z2051,Z3158⟩,⟨⟨Z747,Z3998,Z747,Z747⟩,(R (R Z1496 u89 89) u125 125),Z2375,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,Z4085,Z941,Z941⟩,Z1641,Z2653⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨(R u21 Z1131 21),Z4163,(R u21 Z1131 21),(R u21 Z1131 21)⟩,(R u37 Z1907 37),Z2859⟩,⟨⟨Z594,Z3945,Z594,Z594⟩,Z1313,(R u44 Z2175 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z783,Z4014,Z783,Z783⟩,Z1519,Z2406,Z3441⟩⟩,⟨⟨⟨Z163,Z3726,Z163,Z163⟩,⟨Z990,(R Z4104 u100 100),Z990,Z990⟩,(R u37 (R u1 Z1666 1) 37),Z2684⟩,⟨⟨(R u106 Z489 106),Z3886,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u85 Z1171 85),(R u37 Z1959 37),(R u57 Z2917 57)⟩,⟨⟨(R Z643 u5 5),Z3962,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u123 Z1385 123),(R u37 Z2278 37),Z3300⟩,⟨⟨Z807,Z4032,Z807,Z807⟩,Z1544,Z2433,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3514,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,Z4037,Z812,Z812⟩,Z1551,(R u44 Z2448 44)⟩,⟨⟨Z179,Z3733,Z179,Z179⟩,⟨(R Z1014 u28 28),(R Z4109 u100 100),(R Z1014 u28 28),(R Z1014 u28 28)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2696 u100 100)⟩,⟨⟨Z497,Z3899,Z497,Z497⟩,Z1190,(R u37 Z1974 37),(R u57 Z2926 57)⟩,⟨⟨(R Z665 u69 69),Z3967,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1423,(R u101 Z2317 101),Z3305⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4055,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1580,(R Z2487 u108 108)⟩,⟨⟨Z305,Z3783,Z305,Z305⟩,⟨(R u85 Z1060 85),Z4135,(R u85 Z1060 85),(R u85 Z1060 85)⟩,Z1809,Z2770⟩,⟨⟨Z525,Z3917,Z525,Z525⟩,Z1216,Z2023,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z702,Z3985,Z702,Z702⟩,Z1440,(R u106 Z2362 106),Z3325⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3617,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z923,Z4072,Z923,Z923⟩,(R Z1627 u28 28),(R Z2593 u122 122)⟩,⟨⟨Z378,Z3825,Z378,Z378⟩,⟨Z1102,Z4152,Z1102,Z1102⟩,(R u101 Z1890 101),Z2813⟩,⟨⟨Z550,Z3934,Z550,Z550⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3183⟩,⟨⟨Z771,Z4003,Z771,Z771⟩,Z1506,Z2389,Z3397⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨Z954,Z4090,Z954,Z954⟩,Z1647,Z2663⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,(R u21 Z1143 21),(R u37 Z1915 37),(R Z2885 u64 64)⟩,⟨⟨Z605,Z3951,Z605,Z605⟩,(R (R Z1338 u89 89) u122 122),Z2188,(R u123 Z3244 123)⟩,⟨⟨Z789,Z4019,Z789,Z789⟩,Z1530,Z2414,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z816,Z4042,Z816,Z816⟩,Z1558,Z2464⟩,⟨⟨(R Z190 u100 100),Z3752,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1027,(R Z4113 u100 100),Z1027,Z1027⟩,(R Z1734 u42 42),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u106 Z501 106),Z3903,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1194,(R u101 Z1987 101),(R u57 Z2951 57)⟩,⟨⟨(R Z670 u69 69),Z3972,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1428,Z2339,Z3309⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,Z4059,Z883,Z883⟩,Z1585,Z2560⟩,⟨⟨(R Z326 u5 5),Z3789,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u85 Z1068 85),Z4139,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z1819,Z2790⟩,⟨⟨Z531,Z3921,Z531,Z531⟩,Z1220,Z2029,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z713,Z3989,Z713,Z713⟩,Z1447,(R u106 Z2368 106),Z3331⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R Z4076 u60 60),Z929,Z929⟩,(R (R Z1631 u28 28) u64 64),(R Z2618 u59 59)⟩,⟨⟨Z401,Z3829,Z401,Z401⟩,⟨(R u85 Z1108 85),(R Z4156 u60 60),(R u85 Z1108 85),(R u85 Z1108 85)⟩,(R u101 Z1895 101),Z2824⟩,⟨⟨Z557,Z3938,Z557,Z557⟩,Z1288,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z775,Z4007,Z775,Z775⟩,Z1512,Z2395,Z3424⟩⟩,⟨⟨⟨Z153,Z3690,Z153,Z153⟩,⟨Z962,Z4096,Z962,Z962⟩,Z1653,(R Z2673 u60 60)⟩,⟨⟨Z470,Z3879,Z470,Z470⟩,(R u85 Z1156 85),(R u101 Z1934 101),Z2907⟩,⟨⟨(R Z615 u108 108),Z3955,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1352,(R u44 Z2228 44),Z3292⟩,⟨⟨Z793,Z4024,Z793,Z793⟩,Z1537,Z2418,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z820,Z4046,Z820,Z820⟩,Z1563,Z2476⟩,⟨⟨Z284,Z3762,Z284,Z284⟩,⟨Z1036,Z4127,Z1036,Z1036⟩,(R Z1761 u100 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u106 Z505 106),Z3908,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1199,(R u101 Z1998 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z681,Z3977,Z681,Z681⟩,Z1432,Z2349,Z3313⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z898,Z4063,Z898,Z898⟩,Z1591,Z2579⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,⟨Z1076,Z4144,Z1076,Z1076⟩,Z1831,Z2796⟩,⟨⟨Z541,Z3925,Z541,Z541⟩,Z1224,Z2045,(R u57 Z3117 57)⟩,⟨⟨Z720,(R Z3993 u100 100),Z720,Z720⟩,(R u85 Z1475 85),(R u106 Z2372 106),Z3339⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z933,(R Z4080 u100 100),Z933,Z933⟩,Z1637,Z2648⟩,⟨⟨Z406,Z3835,Z406,Z406⟩,⟨(R u85 Z1112 85),Z4160,(R u85 Z1112 85),(R u85 Z1112 85)⟩,(R u101 (R Z1904 u69 69) 101),Z2842⟩,⟨⟨Z570,Z3942,Z570,Z570⟩,(R Z1310 u28 28),Z2170,(R Z3210 u122 122)⟩,⟨⟨Z780,(R Z4011 u60 60),Z780,Z780⟩,Z1516,Z2401,Z3436⟩⟩,⟨⟨⟨Z159,Z3722,Z159,Z159⟩,⟨Z985,Z4100,Z985,Z985⟩,Z1657,Z2678⟩,⟨⟨(R Z481 u42 42),Z3883,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u85 Z1167 85),(R u101 Z1939 101),Z2911⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,(R (R Z1365 u28 28) u59 59),(R (R u44 (R Z2247 u42 42) 44) u60 60),Z3297⟩,⟨⟨Z804,Z4029,Z804,Z804⟩,Z1541,Z2426,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3563,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z827,Z4050,Z827,Z827⟩,Z1571,(R Z2483 u108 108)⟩,⟨⟨Z291,Z3775,Z291,Z291⟩,⟨Z1040,Z4131,Z1040,Z1040⟩,Z1775,Z2765⟩,⟨⟨Z518,Z3913,Z518,Z518⟩,Z1206,Z2011,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z696,Z3981,Z696,Z696⟩,Z1436,(R u106 Z2356 106),Z3319⟩⟩,⟨⟨⟨Z87,Z3610,Z87,Z87⟩,⟨Z906,(R Z4067 u100 100),Z906,Z906⟩,Z1605,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z349 u69 69),Z3818,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u21 Z1081 21),Z4148,(R u21 Z1081 21),(R u21 Z1081 21)⟩,Z1841,Z2804⟩,⟨⟨Z545,Z3930,Z545,Z545⟩,Z1228,Z2052,(R Z3179 u64 64)⟩,⟨⟨Z748,Z3999,Z748,Z748⟩,Z1500,Z2379,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z943,Z4086,Z943,Z943⟩,Z1643,Z2654⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1133 21),Z4164,(R u21 Z1133 21),(R u21 Z1133 21)⟩,(R u37 Z1908 37),Z2863⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R Z1314 u28 28),(R u44 Z2177 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z785,Z4015,Z785,Z785⟩,Z1521,Z2409,Z3445⟩⟩,⟨⟨⟨Z172,Z3727,Z172,Z172⟩,⟨Z1002,(R Z4105 u100 100),Z1002,Z1002⟩,(R u37 (R u1 Z1672 1) 37),Z2686⟩,⟨⟨Z491,Z3895,Z491,Z491⟩,Z1180,(R u37 Z1960 37),(R u57 Z2918 57)⟩,⟨⟨Z645,Z3963,Z645,Z645⟩,(R u123 Z1386 123),(R u37 Z2284 37),Z3301⟩,⟨⟨Z808,Z4033,Z808,Z808⟩,Z1545,Z2434,Z3508⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
