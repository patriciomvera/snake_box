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
private def s2741924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117657408552976) (lf 57349) (lf 57349)) (lf 56628540137479) (lf 581699) (lf 1957999)) (node (node (lf 112710479126669) (lf 11274616867) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 16040714439) (lf 14020088513050675216444)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 846777897163456660) (lf 123709890977949) (lf 3309861)) (node (node (lf 35736342749209) (lf 139653278580836) (lf 35736342749209) (lf 35736342749209)) (lf 1564735) (lf 127558718357668) (lf 3375457))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 56630687948871) (lf 62129856946281)) (node (node (lf 82209907429036952849072136) (lf 15033720928) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189333009) (lf 132505178595473) (lf 1720444884832075838)) (node (node (lf 88520954929289) (lf 138551351017536) (lf 88520954929289) (lf 88520954929289)) (lf 101716973658265) (lf 69825498701855) (lf 3178801)) (node (lf 123705863954585) (lf 96111964126363120197550110) (lf 57731273498665) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 98966515908636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118005452542083208) (lf 1925325) (lf 9445818464106941382832)) (node (node (lf 29138736029701) (lf 11274838056) (lf 29138736029701) (lf 29138736029701)) (lf 106114751783057) (lf 6376054855) (lf 1157564759124213952)) (node (node (lf 837756402579759250) (lf 16912449603) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311931) (lf 122610245099679) (lf 3277117)) (node (lf 303139) (lf 9371810785588751548590) (lf 132506789404901) (lf 3375481))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 15906513101) (lf 2089175)) (node (node (lf 12147990677) (lf 117659824472116) (lf 12147990677) (lf 12147990677)) (lf 3959857203) (lf 6241869907) (lf 3293455)) (node (node (lf 52229017165851) (lf 14362173526) (lf 52229017165851) (lf 52229017165851)) (lf 106115557187741) (lf 1153045214564843680) (lf 3244363)) (node (lf 125905692598437) (lf 141300197744817) (lf 62129722662957) (lf 3408255)))) (node (node (node (node (lf 9518817198302440767492) (lf 15771762704) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059377319) (lf 1630403) (lf 69826572574799)) (node (node (lf 25840603766799) (lf 12214255651) (lf 25840603766799) (lf 25840603766799)) (lf 4228243495) (lf 1712209) (lf 141304224522429)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 1396146124410372118) (lf 16980386013) (lf 3375401)) (node (node (lf 35736342732817) (lf 138553901154406) (lf 35736342732817) (lf 35736342732817)) (lf 35738356211743) (lf 61029942616103) (lf 3309923))) (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 92919941079177) (lf 118211393151111) (lf 13577312605488510992464)) (node (node (lf 7674638256168252833928) (lf 15436374118) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416605737) (lf 1080987069898670284) (lf 1153061708313116862)) (node (node (lf 828746454143238280) (lf 14362001475) (lf 828746454143238280) (lf 828746454143238280)) (lf 864792845495894168) (lf 69825364418591) (lf 3424565)) (node (lf 88521223381137) (lf 140200686117051) (lf 7047274569) (lf 3285391))) (node (node (node (lf 2617434119) (lf 13087506460) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 1794243) (lf 958515)) (node (node (lf 99516071190675) (lf 123156577386536) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 14967038151) (lf 3195139)) (node (node (lf 1286173) (lf 14362001480) (lf 1286173) (lf 1286173)) (lf 35738221977645) (lf 9371950412022486253726) (lf 3408193)) (node (lf 1351843) (lf 35738356260897) (lf 128108541542568) (lf 3473785))) (node (node (node (lf 22541129293829) (lf 10603749406) (lf 22541129293829) (lf 22541129293829)) (lf 4094009381) (lf 15906480269) (lf 1761463)) (node (node (lf 30238247673875) (lf 12080472116) (lf 30238247673875) (lf 30238247673875)) (lf 1482805) (lf 14967070875) (lf 3293461)) (node (node (lf 86441664369572614550798358) (lf 139652339056726) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 106115557138605) (lf 1876069) (lf 3490125)) (node (lf 125906229502117) (lf 141300197728417) (lf 68726792429613) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 85772107743256) (lf 1597573) (lf 1597573)) (lf 8486322024707362447522) (lf 11953832472922519257092) (lf 110620845065368920025317422)) (node (node (lf 96216999387271) (lf 1597475) (lf 96216999387271) (lf 96216999387271)) (lf 7449600047) (lf 53331750395921) (lf 140754468700348)) (node (node (lf 118209782161559) (lf 12885491776) (lf 118209782161559) (lf 118209782161559)) (lf 106115288719541) (lf 139103322218653) (lf 3522857)) (node (node (lf 53330676293649) (lf 16912449643) (lf 53330676293649) (lf 53330676293649)) (lf 69823350956063) (lf 13208364209916567371814) (lf 3457381))) (node (node (node (lf 10000343173) (lf 15771828248) (lf 10000343173) (lf 10000343173)) (lf 97318121808009) (lf 4899528773) (lf 141303419347121)) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 12470404365078690807826) (lf 141304358904033)) (node (node (lf 32437673631771) (lf 15301640259) (lf 32437673631771) (lf 32437673631771)) (lf 94905178124558541550665754) (lf 140202833862875) (lf 3408183)) (node (lf 123708011454621) (lf 106115691307167) (lf 62129454227529) (lf 3441009))) (node (node (node (lf 10134560903) (lf 125354795368476) (lf 10134560903) (lf 10134560903)) (lf 1417379) (lf 6241787981) (lf 13651140117477859147826)) (node (node (lf 86321931657349) (lf 131952670539816) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607913) (lf 712729) (lf 3293443)) (node (node (lf 88521223397525) (lf 876616) (lf 88521223397525) (lf 88521223397525)) (lf 68723839311917) (lf 6510321697) (lf 3227973)) (node (lf 29139809902597) (lf 1441187619047702560) (lf 909419) (lf 3219847))) (node (node (node (lf 84122371432583) (lf 123155906297886) (lf 84122371432583) (lf 84122371432583)) (lf 12685025453) (lf 7449747535) (lf 8389615675)) (node (node (lf 30238650327059) (lf 139650057355316) (lf 30238650327059) (lf 30238650327059)) (lf 11363716796102272647188) (lf 68725718605853) (lf 3522841)) (node (node (lf 8191075032088930599054) (lf 15772418144) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 139101174472877) (lf 107598678076773038304280612) (lf 3211609)) (node (lf 8412526040113556504708) (lf 7121298999747529801888) (lf 132507057823917) (lf 10939924496)))) (node (node (node (node (lf 1335443) (lf 92369177608216) (lf 1335443) (lf 1335443)) (lf 22542605918217) (lf 1630279) (lf 132507191861423)) (node (node (lf 113810124955783) (lf 1335368) (lf 113810124955783) (lf 113810124955783)) (lf 12819226791) (lf 62128917192721) (lf 69827243663455)) (node (node (lf 1253401) (lf 126456722931776) (lf 1253401) (lf 1253401)) (lf 106115288719513) (lf 9298167940976811278492) (lf 3260715)) (node (node (lf 106113677910173) (lf 138554572243056) (lf 106113677910173) (lf 106113677910173)) (lf 34638307647519) (lf 1908841) (lf 3457383))) (node (node (node (lf 13221601413) (lf 86871887822876) (lf 13221601413) (lf 13221601413)) (lf 128104984289417) (lf 12175328519692063703106) (lf 9445818464107210014928)) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (lf 91882494582086001678942224) (lf 1605780) (lf 141304224686273)) (node (node (lf 120407194837147) (lf 1925187) (lf 120407194837147) (lf 120407194837147)) (lf 104466222637210) (lf 123710025162911) (lf 3522871)) (node (lf 123708011454609) (lf 140200551866527) (lf 57731139051561) (lf 3391859))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (lf 1925295) (lf 7315628109) (lf 8389566565)) (node (node (lf 10268876933) (lf 105565196386356) (lf 10268876933) (lf 10268876933)) (lf 8855301943827497320616) (lf 598041) (lf 3416479)) (node (node (lf 8117288054694580748428) (lf 17046683720) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570810909) (lf 1153045214564942032) (lf 3227975)) (node (lf 55528894275589) (lf 141300197744829) (lf 1958123) (lf 3441021))) (node (node (node (lf 92919001391241) (lf 15771877406) (lf 92919001391241) (lf 92919001391241)) (lf 12684992653) (lf 14027448519) (lf 2072701)) (node (node (lf 47832447049751) (lf 12214403126) (lf 47832447049751) (lf 47832447049751)) (lf 103366442524836) (lf 68725718491165) (lf 3522847)) (node (node (lf 1318945) (lf 126459138850916) (lf 1318945) (lf 1318945)) (lf 139100905906333) (lf 128108474179749) (lf 3211615)) (node (lf 30239321546759) (lf 9445602264933327044768) (lf 139104127590573) (lf 105562780467216))))) (node (node (node (node (node (lf 155653) (lf 123154966773776) (lf 155653) (lf 155653)) (lf 88858040197222780681601030) (lf 680003) (lf 69826572574823)) (node (node (lf 918828892453707908) (lf 11275624488) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228259887) (lf 13893165199) (lf 14020088513050138345532)) (node (node (lf 100615582834835) (lf 12214689846) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 16980353243) (lf 3211559)) (node (node (lf 35736342749201) (lf 15435915366) (lf 35736342749201) (lf 35736342749201)) (lf 35738356244535) (lf 129757741613220) (lf 3490145))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929608) (lf 56630687883271) (lf 62129856946257)) (node (node (lf 6493974569610265067656) (lf 15301640227) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 132506252353741) (lf 1720444884831944766)) (node (node (lf 6789122479188201341064) (lf 139650862661696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 69825364451415) (lf 3211569)) (node (lf 106113677910161) (lf 96114251522628260181950494) (lf 7584161895) (lf 3342701))) (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 8560118009301034123400) (lf 1695939) (lf 9445818463007429755056)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 132504104607919) (lf 6376054807) (lf 1157564758318907584)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 33539064504349) (lf 122609976598687) (lf 3211583)) (node (lf 319523) (lf 9371806279240076607646) (lf 128108608659625) (lf 3408249))) (node (node (node (lf 13745036271623) (lf 98966650126366) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 14832738501) (lf 2089143)) (node (node (lf 12147925125) (lf 123157382692916) (lf 12147925125) (lf 12147925125)) (lf 3557187603) (lf 6376087579) (lf 3440913)) (node (node (lf 52229017165847) (lf 15772336214) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472891) (lf 1153045214430625952) (lf 3260747)) (node (lf 99517145063557) (lf 106115557171377) (lf 68727060930637) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 131951059927056) (lf 1106053) (lf 1106053)) (lf 96218610196615) (lf 1613893) (lf 69826572574767)) (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 3154436111) (lf 62127843434569) (lf 139104127525053)) (node (node (lf 118208171548823) (lf 139650191573046) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036613654) (lf 15101304989) (lf 3408169)) (node (node (lf 53330676293661) (lf 139653412798566) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956087) (lf 61029808365607) (lf 3375461))) (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 101716705222823) (lf 127008023044231) (lf 13577312605488510992432)) (node (node (lf 1204243) (lf 1925155) (lf 1204243) (lf 1204243)) (lf 26941055115281) (lf 1008921229322190992) (lf 141304359002353)) (node (node (lf 828750302635278472) (lf 14362894422) (lf 828750302635278472) (lf 828750302635278472)) (lf 1531963) (lf 69825364353055) (lf 3473717)) (node (lf 106113677893785) (lf 106115691372719) (lf 7047274537) (lf 3342703))) (node (node (node (lf 4764917767) (lf 10469572636) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 1925339) (lf 1007715)) (node (node (lf 10268876947) (lf 125355600674856) (lf 10268876947) (lf 10268876947)) (lf 106114751766673) (lf 122060220711062) (lf 3227907)) (node (node (lf 51129505521685) (lf 15033172040) (lf 51129505521685) (lf 51129505521685)) (lf 35738221977629) (lf 1843297) (lf 3440961)) (node (lf 1368227) (lf 35738221944865) (lf 131957033582760) (lf 3506553))) (node (node (node (lf 22541666230281) (lf 13087522846) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 1695823) (lf 25233883240)) (node (node (lf 30238650343447) (lf 15772057652) (lf 30238650343447) (lf 30238650343447)) (lf 11363464594523139899412) (lf 122060556427418) (lf 3227927)) (node (node (lf 86441664369572614550798350) (lf 125359358771296) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 106115557138589) (lf 59930430971941) (lf 3342673)) (node (lf 125906229436549) (lf 106115288670369) (lf 110016382146554406048989228) (lf 85771570872336)))) (node (node (node (node (lf 1204359) (lf 86871619387416) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 15369609413) (lf 140203907735783)) (node (node (lf 96217938927759) (lf 1335363) (lf 96217938927759) (lf 96217938927759)) (lf 91277957943850287122137102) (lf 62128917192777) (lf 139104060407996)) (node (node (lf 118208171532435) (lf 117660629778496) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974313) (lf 16980353229) (lf 3162411)) (node (node (lf 87046200935750735069642768) (lf 16913358972) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638576148511) (lf 13208337187768711561254) (lf 3539301))) (node (node (node (lf 11074084997) (lf 131951596797976) (lf 11074084997) (lf 11074084997)) (lf 128104984289445) (lf 40136939708425) (lf 132507057660081)) (node (node (lf 10403094675) (lf 16912449571) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 14832672917) (lf 141304358904001)) (node (node (lf 50029859676187) (lf 15302418532) (lf 50029859676187) (lf 50029859676187)) (lf 12819341499) (lf 123710025195679) (lf 3424567)) (node (lf 106113677861009) (lf 140200686117039) (lf 62129454227497) (lf 3457393))) (node (node (node (lf 11208302727) (lf 126454307012636) (lf 11208302727) (lf 11208302727)) (lf 1532077) (lf 7315529805) (lf 1024117)) (node (node (lf 99516339658901) (lf 138549740404776) (lf 99516339658901) (lf 99516339658901)) (lf 132503030800529) (lf 794697) (lf 3318163)) (node (node (lf 103914654638235) (lf 1925192) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311901) (lf 12986944728738600452128) (lf 3293509)) (node (lf 55528894308389) (lf 1441187619047604256) (lf 876643) (lf 3375485))) (node (node (node (lf 92919001325703) (lf 125354929586206) (lf 92919001325703) (lf 92919001325703)) (lf 12684992677) (lf 6375989319) (lf 8523833435)) (node (node (lf 47832446984211) (lf 105565330604086) (lf 47832446984211) (lf 47832446984211)) (lf 93091568025196665124454420) (lf 68725987057741) (lf 3244315)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139101174472861) (lf 107598678058756990325784612) (lf 3227993)) (node (lf 1368103) (lf 9445602264933595545776) (lf 139104396091597) (lf 92368640737296)))) (node (node (node (node (lf 1597587) (lf 98966247473176) (lf 1597587) (lf 1597587)) (lf 57727112241189) (lf 56630151028807) (lf 140203773255855)) (node (node (lf 927837190414786694) (lf 14362001443) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 101553310987325458780586000) (lf 69827243663423)) (node (node (lf 18143619768341) (lf 12885778496) (lf 18143619768341) (lf 18143619768341)) (lf 101717107875993) (lf 1826911) (lf 3309867)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 69823216672815) (lf 62129454243941) (lf 3539303))) (node (node (node (lf 11074183301) (lf 10469269532) (lf 11074183301) (lf 11074183301)) (lf 6789194545579406164104) (lf 1695949) (lf 9445818464107210014896)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 91882494649641645491191824) (lf 14765555860) (lf 141304224555201)) (node (node (lf 102815008776339) (lf 1925315) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 140202833862863) (lf 3391803)) (node (lf 7084274890716363292816) (lf 105015642808479) (lf 7584161865) (lf 3473779))) (node (node (node (lf 13355901063) (lf 139648446742556) (lf 13355901063) (lf 13355901063)) (lf 1532067) (lf 100344827939109294114897932) (lf 8389566517)) (node (node (lf 12147957909) (lf 12080144436) (lf 12147957909) (lf 12147957909)) (lf 8855234388183685070992) (lf 1549291054145536024) (lf 3482023)) (node (node (lf 8117414157133615939732) (lf 123159664394326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570745373) (lf 1013431976714698912) (lf 3293511)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 1941613) (lf 3539325))) (node (node (node (lf 684626317392527492) (lf 131951999451166) (lf 684626317392527492) (lf 684626317392527492)) (lf 15906349229) (lf 14966989007) (lf 68726792364093)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 103366442524820) (lf 12839366271999406604316) (lf 3293473)) (node (node (lf 18144022470673) (lf 15772450916) (lf 18144022470673) (lf 18144022470673)) (lf 7084401006900703232156) (lf 130307497435301) (lf 3244383)) (node (lf 56628540153895) (lf 9445602263833815416992) (lf 8855504637150434525356) (lf 9664225296))))) (node (node (node (node (node (lf 155655) (lf 125353990062096) (lf 155655) (lf 155655)) (lf 88859811084653856798556166) (lf 811075) (lf 62129856897103)) (node (node (lf 1171471) (lf 12080021539) (lf 1171471) (lf 1171471)) (lf 3288719375) (lf 16040845519) (lf 14020088509751603462204)) (node (node (lf 118207768879251) (lf 15772074038) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711974) (lf 14832853149) (lf 3227943)) (node (node (lf 53330676293663) (lf 15772467302) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956091) (lf 1062977070777794724) (lf 3514795))) (node (node (node (lf 4630585349) (lf 10201137176) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331913224) (lf 98530627489893313900199942) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 15302156388) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622097) (lf 123709085556881) (lf 1720444884026638398)) (node (node (lf 720660063086346376) (lf 589891) (lf 720660063086346376) (lf 720660063086346376)) (lf 864792845495992488) (lf 69825364451359) (lf 3375413)) (node (lf 123705863954577) (lf 106115691405495) (lf 62129454243913) (lf 3211631))) (node (node (node (lf 2617319431) (lf 105563585773596) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034107016) (lf 1794255) (lf 1007733)) (node (node (lf 10182728842672787832836) (lf 11274879016) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132503030849681) (lf 52232641470487) (lf 3162371)) (node (node (lf 981886983952629915) (lf 17046683715) (lf 981886983952629915) (lf 981886983952629915)) (lf 68723570860085) (lf 140202699514015) (lf 3277119)) (node (lf 417827) (lf 1581121) (lf 132506789404841) (lf 3424633))) (node (node (node (lf 40134925950983) (lf 100066161770526) (lf 40134925950983) (lf 40134925950983)) (lf 4094042157) (lf 15906480325) (lf 1892567)) (node (node (lf 6641530511650192507012) (lf 125356405981236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 14967087323) (lf 3522833)) (node (node (lf 52231030431767) (lf 131955757547606) (lf 52231030431767) (lf 52231030431767)) (lf 139100906021045) (lf 6913040483) (lf 3293515)) (node (lf 125906229469349) (lf 106115557105825) (lf 68727060930605) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 138548129792016) (lf 1204357) (lf 1204357)) (lf 127005338443943) (lf 55530505183301) (lf 69826438291535)) (node (node (lf 9961593105864873598982) (lf 12885426211) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449468967) (lf 62127843418185) (lf 140754468831452)) (node (node (lf 100615582834823) (lf 12885450816) (lf 100615582834823) (lf 100615582834823)) (lf 12819292311) (lf 139103322218701) (lf 3424553)) (node (node (lf 35736342700049) (lf 16107044971) (lf 35736342700049) (lf 35736342700049)) (lf 35738356146207) (lf 61029808136231) (lf 3391845))) (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 97318121824393) (lf 963883583311200390) (lf 13577312605488242360368)) (node (node (lf 1543675923) (lf 1925283) (lf 1543675923) (lf 1543675923)) (lf 62126769446957) (lf 1080978823360118928) (lf 141304359002337)) (node (node (lf 828750302635262088) (lf 15033172035) (lf 828750302635262088) (lf 828750302635262088)) (lf 4228358203) (lf 105784551419033653416149022) (lf 3522869)) (node (lf 123705863938201) (lf 106115691372703) (lf 57731273269289) (lf 3375473))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 1007667)) (node (node (lf 10537312403) (lf 126455112319016) (lf 10537312403) (lf 10537312403)) (lf 132504104607917) (lf 794711) (lf 3252619)) (node (node (lf 33537319477261) (lf 15301640264) (lf 33537319477261) (lf 33537319477261)) (lf 68723839311925) (lf 53332690051105) (lf 3522881)) (node (lf 1351717) (lf 11806208975238779502624) (lf 1925227) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 10603790366) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 5436465223) (lf 8523849851)) (node (node (lf 30238247673863) (lf 131953475846196) (lf 30238247673863) (lf 30238247673863)) (lf 11363716799950764785700) (lf 1810525) (lf 3277079)) (node (node (lf 86441664369572614550765582) (lf 126458870415456) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 139101174472885) (lf 59930162274341) (lf 3227987)) (node (lf 6641602578041397330052) (lf 141300197695665) (lf 110016824881924623630434348) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 10200834072) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 15369543813) (lf 132507192058031)) (node (node (lf 113810124972175) (lf 1597603) (lf 113810124972175) (lf 113810124972175)) (lf 11879702695) (lf 53331750363153) (lf 1153060608667254972)) (node (node (lf 118208171532423) (lf 123158187999296) (lf 118208171532423) (lf 118208171532423)) (lf 101717107974297) (lf 14832738461) (lf 3195179)) (node (node (lf 88521357631641) (lf 17046683755) (lf 88521357631641) (lf 88521357631641)) (lf 69823216705591) (lf 13208364209916567142438) (lf 3359079))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 128104447385737) (lf 5436416071) (lf 141303419314353)) (node (node (lf 10403111059) (lf 16912769148) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 1802436) (lf 141304358772929)) (node (node (lf 10404369013426366930962) (lf 15435874371) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12685107355) (lf 123710025162959) (lf 3473719)) (node (lf 123705863905425) (lf 140200686117023) (lf 7047258185) (lf 3482023))) (node (node (node (lf 13355786375) (lf 15771861020) (lf 13355786375) (lf 13355786375)) (lf 1925293) (lf 6241755205) (lf 958565)) (node (node (lf 10537345173) (lf 139649252048936) (lf 10537345173) (lf 10537345173)) (lf 132504104607889) (lf 6510157849) (lf 3326211)) (node (node (lf 103914654638229) (lf 16107044936) (lf 103914654638229) (lf 103914654638229)) (lf 33538661785629) (lf 123710025212065) (lf 3342661)) (node (lf 55528088969221) (lf 1441187618913386528) (lf 1007723) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 126454441230366) (lf 84122371432581) (lf 84122371432581)) (lf 11611185293) (lf 7449731143) (lf 8523833403)) (node (node (lf 30238650327047) (lf 12214362166) (lf 30238650327047) (lf 30238650327047)) (lf 11363716799950764670996) (lf 53332555702301) (lf 3293467)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 139100905971885) (lf 107598678076773038304034852) (lf 3178845)) (node (lf 30239724216359) (lf 9445602264933595545760) (lf 139104396091565) (lf 98965710602256)))) (node (node (node (node (lf 873787397950718084) (lf 100065759117336) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 56630687899719) (lf 9372022478413690945710)) (node (node (lf 1187857) (lf 14362632278) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 132506252353743) (lf 69826438225983)) (node (node (lf 2214797321) (lf 15772155968) (lf 2214797321) (lf 2214797321)) (lf 106115288703145) (lf 69825498701915) (lf 3326251)) (node (node (lf 88521357598865) (lf 139654889193596) (lf 88521357598865) (lf 88521357598865)) (lf 69823216672799) (lf 7047274597) (lf 3178861))) (node (node (node (lf 13221666949) (lf 10940022812) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034123428) (lf 1679555) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 100066832859176) (lf 29139004465171) (lf 29139004465171)) (lf 106114751783081) (lf 14765555860) (lf 141303419248833)) (node (node (lf 120407194820755) (lf 16107044931) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026805) (lf 123710025097375) (lf 3440955)) (node (lf 8265006124671624773776) (lf 140200551768223) (lf 7584161833) (lf 3539315))) (node (node (node (lf 13356032135) (lf 10603487262) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 14027432133) (lf 7852564533)) (node (node (lf 99516339626117) (lf 13087703092) (lf 99516339626117) (lf 99516339626117)) (lf 8855301943827497320592) (lf 1794139) (lf 3547567)) (node (node (lf 8117414157133615890572) (lf 125358687682646) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95509714830349899919622172) (lf 1153045214564941984) (lf 3162443)) (node (lf 88255274378863047984037892) (lf 141300197744825) (lf 68727060930661) (lf 3359103))) (node (node (node (lf 756683911430455428) (lf 138549069316126) (lf 756683911430455428) (lf 756683911430455428)) (lf 15906218125) (lf 16040730831) (lf 14020088513050675347548)) (node (node (lf 84023517438318590189256710) (lf 123157516910646) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 101167217803412) (lf 15101305051) (lf 3178789)) (node (node (lf 35736342749213) (lf 131956697071716) (lf 35736342749213) (lf 35736342749213)) (lf 9298023808194401632412) (lf 129757943210180) (lf 3277151)) (node (lf 56627600613383) (lf 1597507) (lf 9298240007368015970476) (lf 13087408144))))) (node (node (node (node (node (lf 286739) (lf 126453501706256) (lf 286739) (lf 286739)) (lf 88859811120685952352403462) (lf 1614019) (lf 62129856897071)) (node (node (lf 17043571204103) (lf 12080930868) (lf 17043571204103) (lf 17043571204103)) (lf 7449485359) (lf 14966972559) (lf 141304224653533)) (node (node (lf 87421443301511) (lf 131953610063926) (lf 87421443301511) (lf 87421443301511)) (lf 1396149973036711958) (lf 15101305037) (lf 3309863)) (node (node (lf 35736342732825) (lf 131956831289446) (lf 35736342732825) (lf 35736342732825)) (lf 35738356211759) (lf 1892455) (lf 3539297))) (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (lf 97318121824421) (lf 127008023109831) (lf 62129856913457)) (node (node (lf 7674638256168252850312) (lf 15435874339) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 62126769446959) (lf 132506252353681) (lf 17114718399)) (node (node (lf 828750302635278484) (lf 1597512) (lf 828750302635278484) (lf 828750302635278484)) (lf 833265998702641304) (lf 69825364418639) (lf 3391797)) (node (lf 123708011454623) (lf 106115691405471) (lf 62129454243881) (lf 3244399))) (node (node (node (lf 4764803079) (lf 10469531676) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1925327) (lf 958563)) (node (node (lf 86321931657363) (lf 117659019165736) (lf 86321931657363) (lf 86321931657363)) (lf 106114751766697) (lf 52232641372183) (lf 3187075)) (node (node (lf 981886983818403986) (lf 17047249022) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 9371954918371161129118) (lf 3375425)) (node (lf 811043) (lf 35738356260913) (lf 132506789388457) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 105563719991326) (lf 13745036271621) (lf 13745036271621)) (lf 7315267629) (lf 13758931085) (lf 1892535)) (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 14832853147) (lf 3178773)) (node (node (lf 86440483642843358226989070) (lf 138552827412566) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 139100906021021) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 125905424130181) (lf 141300197728433) (lf 68726792429645) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 100616656707719) (lf 55530236715013) (lf 69826438291503)) (node (node (lf 87420906365063) (lf 12886237248) (lf 87420906365063) (lf 87420906365063)) (lf 4228243471) (lf 62128917192781) (lf 140754468831420)) (node (node (lf 118207768879239) (lf 13087801408) (lf 118207768879239) (lf 118207768879239)) (lf 855785096552431766) (lf 123709890863261) (lf 3457321)) (node (node (lf 53330676293657) (lf 16108052592) (lf 53330676293657) (lf 53330676293657)) (lf 69823350956079) (lf 13208364209916567371846) (lf 3424613))) (node (node (node (lf 9463472261) (lf 10201423896) (lf 9463472261) (lf 9463472261)) (lf 101716705222821) (lf 1035941177349128326) (lf 13577312604388730732592)) (node (node (lf 5570224147) (lf 16107044899) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 6107586579) (lf 141304359002305)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 4094124083) (lf 123710025195735) (lf 3359031)) (node (lf 123705863938193) (lf 140200686117047) (lf 7584161893) (lf 3408241))) (node (node (node (lf 9597689991) (lf 123155772080156) (lf 9597689991) (lf 9597689991)) (lf 1433773) (lf 1679437) (lf 811059)) (node (node (lf 12147925139) (lf 15771959336) (lf 12147925139) (lf 12147925139)) (lf 106114751733905) (lf 712777) (lf 3260675)) (node (node (lf 51131384602653) (lf 15435874376) (lf 51131384602653) (lf 51131384602653)) (lf 35738221912093) (lf 6510338129) (lf 3547567)) (node (lf 29140078370853) (lf 1441187619047702576) (lf 893035) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 117658348077086) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 6376005711) (lf 8389615707)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 11363716799950764785684) (lf 68725987057755) (lf 3293463)) (node (node (lf 122608365592727) (lf 15033262176) (lf 122608365592727) (lf 122608365592727)) (lf 106115557073053) (lf 107598678076773038304280644) (lf 3277139)) (node (lf 8412490009117514285188) (lf 141300197630113) (lf 139104396091621) (lf 9663963152)))) (node (node (node (node (lf 1597575) (lf 10939990040) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 1026932878448541828) (lf 140203907735759)) (node (node (lf 113811198713999) (lf 589859) (lf 113811198713999) (lf 113811198713999)) (lf 12819243183) (lf 62127843385361) (lf 2089087)) (node (node (lf 7896026205551422750854) (lf 125357211287616) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288719529) (lf 16980353181) (lf 3244331)) (node (node (lf 88521357631633) (lf 17047576702) (lf 88521357631633) (lf 88521357631633)) (lf 69823216705567) (lf 1071984270166769830) (lf 3424615))) (node (node (node (lf 11074117765) (lf 139648178307096) (lf 11074117765) (lf 11074117765)) (lf 128105521225897) (lf 4899528713) (lf 132506789224625)) (node (node (lf 84672462880915) (lf 17046683683) (lf 84672462880915) (lf 84672462880915)) (lf 91880723694654925561987088) (lf 1802388) (lf 141304224686305)) (node (node (lf 87421711769747) (lf 15436636262) (lf 87421711769747) (lf 87421711769747)) (lf 12819325083) (lf 140202833862871) (lf 3506487)) (node (lf 123708011454617) (lf 105015911309471) (lf 7047258153) (lf 3359091))) (node (node (node (lf 13355835527) (lf 131951865233436) (lf 13355835527) (lf 13355835527)) (lf 1532079) (lf 7315497029) (lf 958517)) (node (node (lf 99516071190661) (lf 100067638165556) (lf 99516071190661) (lf 99516071190661)) (lf 7084346957107568115856) (lf 794649) (lf 3350935)) (node (node (lf 121508719763613) (lf 16912449608) (lf 121508719763613) (lf 121508719763613)) (lf 68723570810925) (lf 141302345474257) (lf 3211591)) (node (lf 55528894341157) (lf 106115691421873) (lf 1941739) (lf 3416479))) (node (node (node (lf 92919001325701) (lf 10604077086) (lf 92919001325701) (lf 92919001325701)) (lf 15906218149) (lf 7449862223) (lf 8255135803)) (node (node (lf 47830836371463) (lf 13087719478) (lf 47830836371463) (lf 47830836371463)) (lf 103916265447589) (lf 68725987057693) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 139100905971869) (lf 130307766132933) (lf 3277149)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 139104127590605) (lf 100065222246416)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 56629748359175) (lf 1974385)) (node (node (lf 82208726765350394861289480) (lf 15033172003) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 35737416622121) (lf 123709085573265) (lf 1720444884832075870)) (node (node (lf 10330320810210796666888) (lf 131954281152576) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115288703129) (lf 69825498701903) (lf 3457327)) (node (lf 106113677910169) (lf 69823216607263) (lf 57731273498697) (lf 3260781))) (node (node (node (lf 13221798021) (lf 92369446043676) (lf 13221798021) (lf 13221798021)) (lf 8560081976655523119240) (lf 1794253) (lf 9445818464107209818288)) (node (node (lf 29139004497941) (lf 105564391079976) (lf 29139004497941) (lf 29139004497941)) (lf 132503030849705) (lf 1761367) (lf 1157564759124345024)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 35738222026781) (lf 140202833862815) (lf 3522875)) (node (lf 1335331) (lf 7084410014100092207262) (lf 7047028777) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 10940039198) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1053944579064430754) (lf 14832771277) (lf 2089191)) (node (node (lf 10537312389) (lf 12080185396) (lf 10537312389) (lf 10537312389)) (lf 3691421747) (lf 6376104027) (lf 3383707)) (node (node (lf 1302559) (lf 126458199326806) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 9445746397716005126304) (lf 3195211)) (node (lf 99517413531813) (lf 106115691323553) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 86321394720901) (lf 139648580960286) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 14027448463) (lf 14020088513050675347516)) (node (node (lf 84023517546408279781031942) (lf 125356540198966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 103366241058964) (lf 139103322218715) (lf 3227941)) (node (node (lf 53328528793629) (lf 138553766936676) (lf 53328528793629) (lf 53328528793629)) (lf 9298010295745849426076) (lf 129757943210148) (lf 3318163)) (node (lf 56628540203047) (lf 565315) (lf 9298226494919463764140) (lf 9664266256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x267e0be838907a1 0xe744d0c66d0d45 0xea41d9825e9347 0x269e35a8562934b) (w 0xbea3c6c7d70f19 0xc224d4c36b063e 0x1cba4d5c5930c9e 0x14844d149ad8fbe)) (q (w 0x26c63eb87d4935f 0x9341cd81f50609 0x1b3437e871703ba 0x2436286cb0d8e) (w 0x26d630186a09367 0x12dc2f7803d082d 0x5024dbc68d096a 0xc1a0a8c1510166))) (q (q (w 0x26ee35189b98c9a 0x3e44dec2df060d 0x27063ef87dc937f 0x14a434086a30fa6) (w 0x41c00e49c38cda 0x26c43d749c58202 0x23bc2f788e48f5f 0x68409549c791da)) (q (w 0xc8418f88be9393 0xe9c1d8825e9397 0xec60cf812a874f 0x1f024e6c5650b1d) (w 0x1a424e7c7dd0fbe 0x36c25b49d18d5e 0x27563eb874893a7 0x1d7a4ebc5ef0d19)))) (q (q (q (w 0x1ea43cf49d98fa2 0x6dc0cf88708f3f 0x2776191812b13b7 0x1ede36f87b70ca1) (w 0x14fc4efc6b50ab9 0x1f1c39449e1834e 0x278e2d1862c8e53 0x24524f2c6470cd5)) (q (w 0x219a4eec8c913ba 0x4ac4ee81b70342 0x279e4d6872493bb 0xc6c47949e9860a) (w 0xc8c45e49eb917e 0x207a4f5c9eb0632 0x27ac40e8819062e 0x27b636f872493d7))) (q (q (w 0x1c9a3c1c7850f05 0xc7440f49ef93aa 0x97a4f8c9cb1032 0x7240ef81e512f6) (w 0x27d61c586a293e7 0x1a424fbc7df0e8d 0x6ac41c49f98d5a 0x27f64d6874693f7)) (q (w 0x97a4ffc0db1081 0xa2c1824a01858e 0x6540b8428b851e 0x280e3978304851f) (w 0xbaa502c2df05e1 0x22ea175c2f50c92 0x1f7c3d642f581b6 0x17bc34a47ad8f2a))))) (q (q (q (q (w 0x1b4e36986ee940f 0x272c46c83231175 0x272e06d88f08ddf 0x10e438d877f0ec9) (w 0x33c17d4a09849a 0x2836067801c9417 0x5d2507c36d0d21 0xcec3484a11833e)) (q (w 0x93436b871c9427 0x27a64f48a048e3b 0x285639387d70f85 0xc3a4f4c2df13d1) (w 0x193c2b94a17841e 0x286e0ca81249433 0x27fa375c7bf0dd5 0x145c25b49ff81aa))) (q (q (w 0x287e137825e943b 0x1f72510c7d70e4d 0x288e1e989f793ee 0x289647181b711b1) (w 0x289e4ad81b71225 0x28a60d6819510e1 0x28ae0e481cb0481 0x1f12516c5db0d29)) (q (w 0x28c63a58a2f8f8e 0x28d61e98a338cd6 0x212a51bc1ad0249 0x14e42654a398696) (w 0x1e563ef87949477 0x156251ec6730d45 0x1c6c1264a3f8a1a 0x290628489f88e37)))) (q (q (q (w 0x290e0d0853f0ac1 0x291619982990785 0x1f22523c4e70ab9 0x1b6e3d9866b0db6) (w 0x4b230ec4810c39 0x72524c1ab01a6 0x414435c85f10d6 0x21ba525c10b021e)) (q (w 0x292c44e892b138a 0x2936334888a938b 0x1f62527c9fd07a1 0x1f1c3ec4a518e52) (w 0x28360718a0c94a7 0xf5252ac4f70d01 0x1840964a5782f2 0x296e276868094b3))) (q (q (w 0x1a0252ec9ad0fa5 0x1d1c3e983d10aa2 0xe2c182872f0fbe 0xe2c18245518cda) (w 0xe2c527830494bf 0x27564ea87d4949f 0x1f5c3854a6187a2 0x4b2531c21f0e4e)) (q (w 0x1f1c3a54a6581a2 0x196c2a84a678e1a 0x27643d24551869a 0x29ae3088a698872) (w 0x29b60c2839107a5 0x1cce3f187c70e65 0x1b2a537c6a3060a 0x29c600487170f7e)))))) (q (q (q (q (q (w 0x1c32539c37504bd 0xd94539470d8f8e 0x29d616f82ec94e7 0xc1253bc64b0ae1) (w 0xde412f4a7985be 0xcdc1e0437986ce 0x1b5253dc17502e2 0xe2c53c46d58dae)) (q (w 0x29f633686808daf 0x1a0253fc3a507e9 0x17744834a818fa6 0x29843404a8391fe) (w 0x2a1e4f783d0950b 0x275433f4a8985de 0x2a362f2867e9517 0x1bc2547c6250cfd))) (q (q (w 0x1b2c00446f18dba 0x1b7c50146cb8d9a 0x12ae25586388d9b 0x18ec32084610bfd) (w 0x25342ee89548dbf 0x2a4622b867c9407 0x1ce2388c6dd0e21 0x83412f47398dba)) (q (w 0x1b7636e872c9527 0x932396ca710499 0x193c18247178e2e 0x2a56325856e94e3) (w 0x97a3b0c7610871 0x1ed43d94a9786be 0x2a6613982fa8f67 0x2a6e24984990ffd)))) (q (q (q (w 0xc2a54ec5f90afd 0x19343514a9f81d6 0x1b1c36280089543 0x1b1e1ce8a9e8d8b) (w 0xc2a387c7b50e1d 0xb7c1844aa38712 0x2e427684b6954b 0x2aa620a8580954f)) (q (w 0x10b2555c39d10f5 0x4dc0ad442d8812 0x2abe3268680955b 0x1b6439387d505de) (w 0x1c9e20a84bc8db3 0x1cbe39787df0e11 0x49a09cc13902b5 0xe2453c47d582f2))) (q (q (w 0x2a1e54382ec8fbf 0x19fa558c5dd0cf9 0x1de2559c5e506ae 0xf523bcc43913b2) (w 0xd6442249d9855e 0x2a5e1b48a96956b 0x156a55bc9e705dd 0x102c25e4ab98a72)) (q (w 0x2af623c855a9577 0x2afe29483910d45 0xbc4560c64f0ae1 0xfd41608a969587) (w 0x142425a4ac587f2 0xfec16589a4958f 0x180c34f4ac987ea 0x4c40998a089597))))) (q (q (q (q (w 0x2b363e387e28267 0x2b3e1fc81b106fd 0x2b461fd826f0601 0xd861b0836f04bd) (w 0x2822569c1cd0601 0x283256ac60d0c1e 0x14c0954a0d8812 0x4b401982fc95af)) (q (w 0x14a44d1403381ae 0x2b6e16183f895b3 0xfe41fd83ab06c1 0x97c1b08a7e95bb) (w 0x29fe56e82cd0586 0xbf256ec64b0b1d 0x1f1c3c74adf81b6 0x1f764f687dc8f1f))) (q (q (w 0xe9a4f6cacd0f2d 0x2b361fa83fb059a 0x15823ccc7b50f31 0x14e42b04ae1893a) (w 0x127429a856095c7 0x4ce044813295cb 0x1e42573c5dd0cfd 0xc409347918f6a)) (q (w 0xd425c4ae98256 0x2bb606c812d15d7 0xbea577c0350979 0xb3412f4af181b6) (w 0xfd41fd83a50756 0x1f1652987c495e7 0x14243484a538d02 0x97a57bc6bb15eb)))) (q (q (q (w 0x142434a4af9874a 0x2b5e02c8ad695f7 0x2bf62df85ab129d 0x1f257fc1b7024d) (w 0x1a3a580c083014a 0x1a3c4c94b038bde 0x287e14b8a1e960b 0x18ba583c0db0971)) (q (w 0x158a3d7c67d0f5e 0x1b540044b0988c2 0x2c2e29784ca8dab 0xfd2586c5370995) (w 0x2a5a587c33b0702 0xeac54b4b118586 0xbf2589c3fb07f2 0x12242b04b1583d6))) (q (q (w 0x2c664fb86a4962f 0xbf258dc5650b21 0x2c08b4a999532 0x180c3154b1d801a) (w 0x2b4e19d8ad2963f 0xc3a3a6c74f0e99 0x125c3174295852a 0x2c8e01b815c9643)) (q (w 0x1074592c5650b25 0x69c1d383f8964f 0x1e5e3e387969653 0x2b7a3e3c3031499) (w 0x142425b4a4d8392 0x2cb628d855c9657 0x2cbe1b8836304bd 0x2cc6127825706fd))))))) (q (q (q (q (q (q (w 0xa561d5829507f1 0x1a3237cc74f0df1 0x19b43504b338aee 0x2cde3368abe966b) (w 0x2ce648483531085 0x2cee4c4835310a5 0x2cf64ab83531095 0x288a59fc50913a5)) (q (w 0x2552511cb370722 0x2bca5a0c5bf0b7a 0xfea588cb131622 0x2682589c369059a) (w 0x9d40f74b438a52 0x84201bc1c9006e 0x102421742118396 0x105e2038416885f))) (q (q (w 0x17ea109c1cb0425 0x175c2fe45fb8bae 0x17fe2eb85fe8bfb 0x7b20f7c1c903dd) (w 0x7240f841ed8392 0x18762ec861c83e3 0x26a250fc1c9143d 0x173c2f649a981a6)) (q (w 0x17ae2e785ea8bdb 0x81a101c1c30405 0x70c10242078386 0x12c620184b0840b) (w 0x76a212c4010849 0xffc20841db8382 0x18462e886108823 0x7722b3c5d30acd)))) (q (q (q (w 0x195c50241dd8382 0x292618f8a48940b 0x27a22cfc59f164d 0x3e455149e98cae) (w 0x26de22489b69547 0x26ca56ac5d115a9 0x1b4400449b38382 0x1b2636480088da3)) (q (w 0x932004c6cf0011 0x1c5412646cf8e26 0x93638c824c8e27 0xcc2149c71f0525) (w 0x1cf419847158e76 0xcc639f83308e33 0x10e238fc75d0871 0x1d8c21c473b8ebe))) (q (q (w 0x1cfe3b284388e7b 0x116a21cc7670871 0x1db4258445b8ed2 0x12c63b784b08ebb) (w 0x19422b3c7890acd 0x1ef4328475f8f72 0x19463dd86508ec7 0x1d7a38ac7d70e29)) (q (w 0x1ed4149475f8fae 0x1bde3c286f68527 0x1b9222dc78508b5 0x1d3c19846e58e9e) (w 0x1b3e3e786ce8663 0x1b2238fc7cf0e3d 0x1f4438946c98fa2 0x1cee3e8873a8e27))))) (q (q (q (q (w 0x1c1237fc7bf0dfd 0x1efc3a847058f7e 0x1d463df87588e9f 0x1d723acc7bf0ee5) (w 0x1ea4004475d8f7e 0x9363d4824c8013 0x1b8239ec7a90e79 0x1dfc37446e18efe)) (q (w 0x1bd63bf86f48dd3 0x1d4a37dc77f0df5 0x1dfc3ad47538efe 0x1b463bf86d08eb7) (w 0x7239fc77f0e7d 0x110c00e47659276 0x101e203801c8887 0x723b3c8910039))) (q (q (w 0x102400e43fd87fa 0x10f621e801c8813 0x72224c4490039 0x24cc00e47699186) (w 0x1dbe493801c8edb 0x723b9c90f0039 0x251c00e477f9286 0x1e2649f801c8f0b)) (q (w 0x723d4c92b0039 0x24dc00e47b591ee 0x1eee411801c8f73 0x723dec92f0039) (w 0x1ff400e47bf91ba 0x76424801c8f9f 0x113200dc01b0899 0x4422647d1912a)))) (q (q (q (w 0x5e00b844c8023 0x1d92226c8ad0fa1 0x6fc3b34765915a 0xff644983fc837f) (w 0x1da22b3c1c70acd 0x22943b647679106 0x1db644c876e8ed3 0x1dfa3b7c88f0ee5)) (q (w 0x22e43c24773916a 0x1e1645887888eff 0x1ed23c4c89d0f51 0x22a43dc47a99116) (w 0x1ee640b87ba8f6b 0x1efa3ddc8a10f79 0x1fc43e747bd910e 0x7641e801c8f7f))) (q (q (w 0x2b0a3e7c43f136d 0x28cc1ea47d183a6 0x26fc4fe83cc8faf 0x74c2ba43cd8712) (w 0x74c50c82ec8fe3 0x208e1c88a348ffb 0x20f61a5834d10b1 0x21262df85b71299)) (q (w 0x74417182e10e59 0x1ff2447c2eb05de 0x1ff632e8a210f1a 0x22460868103080d) (w 0x1b743c78ac105d9 0x177433f87db0fb2 0x224e32d81d30b66 0x22561c480f9060d)))))) (q (q (q (q (q (w 0xc1a452c65915cd 0xe7456c87e90e72 0xbf2461c0f905be 0x9ec34848dd83ca) (w 0x26fa2fdc5fb11ef 0x2854177490f873a 0xf42493c2df0cd6 0xd2c3eb492b9462)) (q (w 0x24ae495866a925f 0x3643b349338722 0x177459049378196 0x184c31d493b856a) (w 0x180c47346138b8a 0xe24485493f91da 0xad451a49438722 0x26de519899e928f))) (q (q (w 0x241a50ac1e305f9 0x260250cc8ff0b5e 0x21b2519c9590b6a 0x253251ac8730b6a) (w 0x23e2560c5af0b76 0x2662561c8ff0b6a 0x2102573c97f0b5e 0x1a32590c34d06a6)) (q (w 0x19544bf45fb8bf6 0x12742ac4b278ca6 0x23e25a3c53b168b 0x23925a4c86d0712) (w 0x17ea5a5c6550cae 0x142434684b508ca 0x237c2da88e4969b 0x5a4099816c969f)))) (q (q (q (w 0xf32045c16d0116 0x2adc4df41338696 0x15c21e6c38905be 0xbb4325872b0f22) (w 0x74c32e85b31126 0xecc1fc45b38bba 0xb041658af8956f 0xfe257cc3fb07ea)) (q (w 0x2cbc1608b518756 0x19342d94af995f2 0xec17c45b39126 0xc0401b815c8077) (w 0x15c4325867c806f 0x224e32c878d1362 0xb2e16582c104bd 0x1642074c0e90d95))) (q (q (w 0x2d4e2b2860303f6 0x2c6a51ec51d1479 0x3ac4dd4b5583f6 0xac41ea4b57873a) (w 0x173c2e8862a96b3 0x4dc08980b696b7 0x2d7e173830696bb 0x164a5b0c31105f1)) (q (w 0x2d962b28b6383f6 0x2d9e1ce85210d49 0x145c5b4c0e1096d 0x5c00d876e96d7) (w 0x19341824b6d8022 0x2dc60fc830896df 0x265c00880170efd 0x2dd61da83f696e7))))) (q (q (q (q (w 0x15945bbc6030b1d 0x2dee1cb86a296f3 0x2df62e785d10c51 0xc1a074c0ed01d1) (w 0x27044dd4b7f81d6 0x1e063c387810e72 0x24c44a085dd0add 0x26423c3c3ff080a)) (q (w 0x26ee2e785d50cfe 0x105a5c0c66d1149 0x57425d84670072 0x175433e4b8381c2) (w 0x2e1e2a184ca970b 0x1a825c4c6710d01 0x1a3a5c5c283050e 0x2dbc5c54b8d8d5e))) (q (q (w 0x2dd25b7c2830502 0x1b3c3904b758d66 0xac2ba42bb8576 0x104436a8754971f) (w 0x2e4e18882fa9723 0x164a5cac5d30ae1 0xa0c1824b978c9e 0x2e162e78b849733)) (q (w 0x2e6e0e181c10441 0x2dd25cec3411711 0x12c2c941a38346 0xa1c1408b1a973f) (w 0x1e463c887c89743 0x15ba5cfc049173d 0x4d40b54ba38aca 0x2e3e0ea8b8e82d7)))) (q (q (q (w 0x2e9622a84590ae9 0x2e9e2ea85d10d3d 0x2ea61c286750d45 0x2e525d5c5db0d19) (w 0xe141e84b958b9e 0x2ebe54a867e975b 0x5aa5d8c03f080d 0xa4110416b850a)) (q (w 0x2ec60e48bb0850b 0x2db25d9c51b0995 0x10645d94b6d923a 0x27a5dac0e71767) (w 0xe341e9408d811a 0xe3633a86a0813f 0x2ede25c84630a31 0x18425dcc7990f91))) (q (q (w 0xd045d64bbb8f56 0xa7c154871a975b 0x4400b8788977b 0xe8a5dfc9630036) (w 0x299c11143a38e8a 0x1d341e8474587a6 0x2f0e3a583d09783 0x27d258ccb1907a5)) (q (w 0x26b44e083070c9a 0xdac0708b92978b 0x2f1e4e086a29727 0x16845aa84750b25) (w 0x132a5e4c1fb0aca 0x105a5e5c0e70832 0x2f3625b84b908c6 0x29f25e7c00d019e)))))))) (q (q (q (q (q (q (q (w 0x2f461c58a6194c2 0x2f4e43e85211339 0x118c5eac011082d 0x1e6a5ebc4b70972) (w 0xd4c542479b8e72 0x2a2c1e84a8589ee 0x147c28e873e9517 0x147c28e876097b3)) (q (w 0x1b36366870897b7 0x2dce4cb801b16e5 0x2f762a0854316d9 0x2f7e16682c304bd) (w 0xc1a5edcbdb0d3d 0x2f125f0c747135a 0x33c25c4bc58716 0x1d160fd874497c7))) (q (q (w 0xc2a01dc03b05f5 0x1a7a5f2c4cb01ce 0x2040ae4be78cda 0x17cc289868c8103) (w 0x2fae25982fe97d3 0x15ba04fc2a5013d 0x2fb632c840d0bce 0x2fbe0758389060d)) (q (w 0x10925f8c465082d 0x7fc1824bf3809a 0x8041844bf5870e 0x1c5c36880e917ef) (w 0x11b42c740e98e36 0xd3433f446d88e2 0x2fe63c187ca88e3 0x20a5fdc0fb0409)))) (q (q (q (w 0xbe05280a7005e 0x4b25fec0d305f5 0xa6c04d4bff81b2 0x1114299817302e2) (w 0x300e3af87e09803 0x2b42602c0cb024d 0x2b4635a89a506d2 0x12f2603c6b70d19)) (q (w 0x2f7c5a84c098a12 0x302e5798363165e 0x296a606c335028d 0x176c2b74a5b8676) (w 0x302e35c8c0a981f 0x4aa608c0750259 0x304e038819d020e 0xfd260ac6030d49))) (q (q (w 0x233260bcb13134a 0x4a260cc8c50b52 0x1440964c1b821e 0xfa41804c1d824e) (w 0x307e01a803f025a 0x15fa54cca9903dd 0x2342610c5f103d2 0x124c3174c238b76)) (q (w 0x309e304869e984b 0x1a82614c1cd1125 0x6e457c4c2b93da 0x15942cd857095f3) (w 0x70c0e28304985b 0x30c64d687c0985f 0x30ce25a803d096d 0x12dc61ac0b307f9))))) (q (q (q (q (w 0x1a8261bc4e71866 0x36461a4a8f951e 0x249261cc4b7186b 0x13644924c3b89a6) (w 0x1e463c8856e987b 0x30fe27386b70f9d 0x16bc3c8c7910cd5 0x310620283ff0caa)) (q (w 0x3102621c5bb1249 0xd4c4db4c458bba 0x312661d892c988f 0x230449885b70ae5) (w 0xbfc19081cd03d6 0x10141ff83fd05f6 0xd343db8a8087ff 0x2a06202840305be))) (q (q (w 0x2af2625c4890ab5 0x6840a14abd8a6a 0x133c4924c4d835a 0x1aa2628c929189f) (w 0xcdc30b8c538a76 0x31560a181450036 0xff262bc5091281 0x127462cc01b0022)) (q (w 0x317649c845f18b7 0x290c283850b18a9 0x20a62ac9390d62 0x25453d80a5049e) (w 0x3600680b50036 0x146c0068c0d07fd 0x1e3c1e789a1053a 0x21a43fd874d1382)))) (q (q (q (w 0x236c3ed87d30fb2 0x1a040bc817d0312 0x19b41a98a611502 0x142c4a088470ca6) (w 0x13b449c85090a0e 0x317462a89450716 0x243461b8c491872 0x105425c400d91ea)) (q (w 0x1e3e267892887ff 0x29f44a28a818cc2 0x16ec33587c31362 0x25044238353124a) (w 0x30e427685090a16 0x3449e890d1892 0x30363298c56801b 0x30e46068c350019))) (q (q (w 0x11fc0ba400d9892 0xcd41b5814688ff 0x315618f8c3505f6 0x51462bc19f024d) (w 0x2d417d89a9066a 0x26a661a831f18aa 0x2d409381b71891 0x6ac0cf8142816b)) (q (w 0x142c269892c98ab 0x2ba408589250286 0xff462a8c4f1252 0x30dc0068c35016a) (w 0x23042df8924816b 0x31763e1866a986b 0x251462fc66d0ebe 0x24b428486611282)))))) (q (q (q (q (q (w 0x1014201892509a6 0x26a446d865705be 0xc8c47a8c37186a 0x36628800d016a) (w 0x2d6202840116c5 0x30e24d4c3730d21 0x128c62d400d801a 0x1af4622893c986b)) (q (w 0x30e629f86a8986f 0x34622cc3d1041 0x185c2a286a8801b 0x316e28b86928a8b) (w 0x31862fc83710d1d 0x1f9433586450d41 0x163c3ca87990f82 0x199449a85a30c06))) (q (q (w 0x101420084d11252 0x31962848c3298c7 0x1e4a633c49f0ac1 0xb7c5bf4c698dba) (w 0x67403c812298d7 0x31be23184b898db 0x12da5dbcbb7096d 0xb4c0544c6f98de)) (q (w 0x16b62d680b48153 0x31c63af82df11b5 0xf4a5f0cbe107a1 0xd344864c73855e) (w 0x30d649c8c3498eb 0x27d263bc50b0ab9 0x27b42c74c798cda 0x100430189b513db)))) (q (q (q (w 0x19643c34c7b880a 0x5e458b47879262 0x31fe0f58aa898fb 0x12f2640c39d18d5) (w 0x142c25b4c838a0e 0x321e21484ca990b 0x14340a18017022a 0xf4a644c0130a22)) (q (w 0x1cda645c389030a 0x2fbc1c481690dee 0x17bc2bf473781d6 0x32360cd855c97df) (w 0x105a647c5090d19 0x5a648c5ef0be6 0x158c274847b0946 0x196c1774c938aba))) (q (q (w 0x2e425c4c9585be 0x2e41774c9785de 0x1cc19182429933 0x32761a582ee9937) (w 0x315250ec0d51439 0x36c4e9812709ce 0xd641774c55863e 0x32861688c9a993f)) (q (w 0x1572651c4e7096d 0x14444d44ca5834e 0x14e40a149a98d76 0x1aec6524ca789d2) (w 0x50419a8690994b 0x4c65386bb194a 0x32962738c888283 0x24e44d48ca70282))))) (q (q (q (q (w 0x329c65241418026 0x31044984ca58026 0x176c00b893d0bee 0x1a4434984290d6e) (w 0x51c08a83350996 0x32940098ca70286 0x318c49e4ca59272 0x19844a28c3f0716)) (q (w 0x20840a0890d194a 0x19ac5dc858e987f 0x195c49a85a30c06 0x24f45b588db0cca) (w 0x100435686b7128a 0x318e494892d080a 0x14442ae81530d21 0x313c4948c3f18c6))) (q (q (w 0x23d40068c3b125a 0x19343f389f482a7 0xe240b487370dee 0x21a44a280eb0302) (w 0x54c28d85390a6e 0x4bc4108141121a 0x30ec49688f5001a 0x324a097cc4f1252)) (q (w 0x2c2434a41418d6e 0x4c50e8ca682a7 0x163c3d689e282d3 0x25143fd8603056a) (w 0x1224252893d121a 0x156c0a086bb0d5a 0x313464480170aba 0x4c20289390802)))) (q (q (q (w 0x10ac49a85a90852 0x50608784cb124a 0xe2c4da86450cd5 0x1aec0db855c8def) (w 0x195c1a589268e6f 0x328c46d88470172 0x1cdc48689d3143a 0x24d42d4814109ce)) (q (w 0x5a4265842b124a 0x313c494812f021e 0x30ec49688f5001a 0x274c63887c2825f) (w 0x19b449285a90cd6 0x19843328945126a 0x314432984050806 0xf420a0c4e71282))) (q (q (w 0x5046224169830e 0x1e3e087878e8283 0x32123d6c2df05dd 0x132c65387e781aa) (w 0x329c251855a8ff7 0x31ec06a8507127a 0x24d409280170b52 0x1fec21580550852)) (q (w 0x19844a2866d0716 0x313449c84cf1252 0x30f4410878f0026 0x4bc4a08141124a) (w 0x30ec49688f5001a 0x133c3fd89288283 0x1e3e009805500a2 0x19b432887990b59))))))) (q (q (q (q (q (q (w 0x251416f89351182 0x198446d842b0646 0x43c62a87fb0256 0x101420184cf1252) (w 0x194c3c781b70026 0x13a62748a468857 0x2434622842b1249 0x24b409789410282)) (q (w 0x3647a800d1876 0x190a097c18107a1 0x5c61a414185a2 0x30f44e988208857) (w 0x19463e0866a8b5b 0x32405b478f8f2a 0x5c62c47fb820a 0x8f414c83f8948f))) (q (q (w 0x127449c842a8533 0x24e4523442b88be 0x30d6606878e948f 0x133c61dc6651251) (w 0x30d405a8935124a 0x23d449888c10b6e 0x1dc20b40b58b5a 0xc845838507025a)) (q (w 0x249426c882101b6 0x21a462389409183 0x684284890d108e 0x136441081b7035a) (w 0x2d446089250b6a 0x16b460688f51262 0x23060878c86816b 0x10541fe8c0d8a6a)))) (q (q (q (w 0x141c58387fb148e 0x133c410892909fa 0x16b405a892509b2 0x9f42fe40b5801a) (w 0x16b629784ea84fb 0xf3a2fec6bb141d 0x14c42754c358716 0x11ec23e86a8987b)) (q (w 0x25145408924987f 0x19ac3e1875f0cda 0x195c16f84050806 0x2a0662185091282) (w 0x16a42678c3b1269 0x100c62f4c3b924a 0x26dc4864c43880a 0x208452181b710d2))) (q (q (w 0x14ec2b0892909a2 0x310c4a286b10cc2 0xd64540893d1876 0x141c4a08a47108e) (w 0xb7c28484fd0a16 0x2a0449e4c3b8cae 0x10ae61d84fd0856 0x43c0828c3307f9)) (q (w 0x133c41089290996 0x11ec23c892509b2 0x16a4332893487fb 0x2434434834b136e) (w 0x6b40db81a1108e 0x208449485350ab6 0xff432b84d9099e 0xff646d89250856))))) (q (q (q (q (w 0x100c3368c031345 0xcec3494821880a 0x24c42da8657124e 0x12d405c84650826) (w 0x2504423cb2b124a 0x21a44a28a471042 0x24a429c85370a5e 0x195c16f851b189e)) (q (w 0x2d41fe88db0856 0x117425a482191ea 0x24362758a4690d3 0x16d461b8c75124d) (w 0x104c49285591262 0x12dc25a80b908ba 0x20842758a470cae 0x2d446d842b07fa))) (q (q (w 0x12d2498c00d11ea 0x10ac42349358826 0x20844988941121a 0x236c215800d07fa) (w 0x1582006c8f5016a 0x6842a440b5836e 0x10ae1a88a8c87fb 0xb7c410c38b060d)) (q (w 0xad424b862c908f 0x21a622f886891eb 0x18b23c3c7871281 0xd34176490d8562) (w 0x25061c081729263 0x18ea4a2c0d5096d 0x8542e44a478c32 0x2a360c583d09503)))) (q (q (q (w 0x3122601c39d1389 0x39c184400d801a 0x30ee06c8128986f 0x12d2503c6b7140d) (w 0x19a44944c438a0e 0x31160068925099e 0x1424623c6ad0d19 0xd401e81289893)) (q (w 0x313e21f8546989b 0x31460f280c905f9 0x3156202840116ed 0x280262cc34d07a1) (w 0xafc1214a01857a 0x137c21c420d841a 0xe6c5044c5f88b2 0xfc0f64c63872a))) (q (q (w 0x31d62be827318e3 0x163c2c9828d0405 0x6440c287ec98f7 0x32263248306990f) (w 0x4400b801b0f71 0x13fc2d64c939062 0xcde19b81468b5b 0x32962d485bb130d)) (q (w 0x317a653c33304bd 0xbbc33f80290daa 0x286a62fc2ed0d02 0xcdc0b84a1b820e) (w 0x19b41ac8a54866f 0x3ec5b881dc94ab 0x1c6c38b86d10dfe 0xbb413586849953)))))) (q (q (q (q (q (w 0x32ae4d88a2106ae 0x196c0e081c51261 0x32b626788969263 0x180c2c84caf9136) (w 0x28560718a149963 0x2054659c4d9112d 0xd4c0be892a996b 0x32e62698896996f)) (q (w 0x32ee38787c90cd5 0x2ee63358bb90b21 0x29a65ec17d07a1 0x32ba053c4a7036a) (w 0x30c43354cbf8cd2 0x330e2da88969983 0x331645785bb112d 0x4400b801b037d))) (q (q (w 0x332659f8cb4998f 0x227a665c19f07e9 0x33266648ccd9972 0x6fe0878105037d) (w 0x39c45b84191619 0x1e541848a5f0b26 0x71c0e281c3135a 0x333e39986a0961b)) (q (w 0x32c2668c1b707f1 0x31b2658c1c70386 0x2c343e04c6d8642 0x332445986530cd6) (w 0x32b444d8cbf1112 0x2c342d48896961b 0x226c33288a7199a 0x194c3354b0d995a)))) (q (q (q (w 0x32ba669ccc91166 0x134c44f4cd58cca 0x6dc0df812699af 0x105444b84d3113e) (w 0x36c586888d160e 0x32d20dfccb5195e 0x2c3444681bf063e 0x2a5c4d28ada837f)) (q (w 0x334a56dcc171626 0x229c0df88a30b3a 0x102c5834b0d99aa 0x2c343e1878d0ae6) (w 0x228c2ce8cb3102a 0x194c66a88a7037e 0x71c0e08cc91166 0xbcc1ac883a837f))) (q (q (w 0x7040e280b901aa 0xbce0df88850cb6 0x228e0df89311109 0x19aa498c0e7024d) (w 0xcec5164b0d8b7a 0x2aee05c8aba945b 0x332a60bca2118b9 0x11ec2b14caf8646)) (q (w 0x33262848a129967 0x4b2665c39107a1 0x33661918cd380ee 0x32c2455c8ab198d) (w 0x6fc44286570f1e 0xc24444478f8b46 0x7140e180e70222 0x19aa658ccad1136))))) (q (q (q (q (w 0x6fc4428cc78cae 0xbb266dc5bb0f9a 0x195c0e08cc99992 0x335c0e281bf110a) (w 0x22bc44b8cdb0dba 0x18465d8b9a912f 0xe7442e819f024a 0x305e60b82f09737)) (q (w 0x2e409381b71999 0x198445b4cd78646 0x67c42e839d19b7 0x335c4f4838107f2) (w 0x7040e1832305a2 0x32b444d81bf110a 0x27a665f8889112e 0x195c0e081c5182d))) (q (q (w 0x2e6a60bc1bf110a 0x16ac0df88850cae 0x2e4656889b19b6 0x29e25cdc5ab182e) (w 0x22042d58b9b1982 0x222466a88a713d2 0x221432b81c3197e 0x287441d49e9837e)) (q (w 0x714176834b1737 0x6fc44286570382 0x20ec1a58a8c982f 0x32fe0df8885143a) (w 0x1fbc42e84a715c5 0xf440bc818902fa 0x226c0df88850696 0x32fc44f8b9b195a)))) (q (q (q (w 0x223460b8a210e92 0x22223f7c89713d2 0x22dc1c5885d8cd2 0x27a444687ef0cc2) (w 0x33223f7ccad1136 0x221432b81c11442 0x1cc466681c5037e 0xfda3f7c7ef1962)) (q (w 0xa741e3888d0356 0x32d244bc3810676 0x128c32147ef8fde 0x14340a946438be6) (w 0x27a6253856082a7 0x2e45954c17836a 0x7040e282f1197f 0x33260df88850cae))) (q (q (w 0x17aa3f7c7ef1165 0x1384258879f1986 0x19ac33f87b708b2 0x1c0e2866d14fa) (w 0x195c6568249038e 0x6fc442834d0c3e 0x1f6c51087c30e4a 0x336c3f788a30dba)) (q (w 0x30ba003ccad1136 0x2204444821d112e 0x49c03083230632 0x7040e18cb1024a) (w 0x1fbc1ac883b0362 0x22aa0e3c1bf110a 0x22aa10ec50709fa 0x15742b1852f0946))))))))) (q (q (q (q (q (q (q (q (w 0x874656889b15ca 0x227c656889b15ca 0x6dc65a421d9972 0x223465c889f043a) (w 0x33143354007800e 0x1c0df88850cae 0xbcc0e3888c800f 0x1c4436e88a305da)) (q (w 0x71400387cd0e72 0x6fc44286570382 0x32d465c889f0fde 0x1e3c33288a6800f) (w 0x32b444d86bd115e 0x22ca003cccd000e 0xbb4451834b1736 0x195c0e081c50e4a))) (q (q (w 0x1c44681bf110a 0x26b452f885c837f 0x7140e181bf0383 0x1c4468cad1136) (w 0x7140e181c0837f 0x706656889b111a 0x22cc26b8cc9113d 0x20540e087251146)) (q (w 0x1e003888d037e 0x22dc65686611135 0x10142b34007800e 0x706234827c837f) (w 0x2d1a0e1c6af18c1 0x167459241c58d62 0x8762ce8b1a838f 0x8320d1c2d50345)))) (q (q (q (w 0xc84628420d8b8a 0x9f628187ce8493 0x2de2179c5a716a5 0x19743f844698b36) (w 0x4ce0be81328963 0x27a270c5b11275 0x196c52a409f8306 0x16c61888b108acf)) (q (w 0x2a123c7c6ad1699 0xf460f479f8316 0x1fbe3598ada8f9f 0x1bda14cc2bd0531) (w 0x1aec57c46f78b46 0x205632b892e8fe3 0x2eba3e8c65d0fa1 0x16845aa483b8cb2))) (q (q (w 0x220632b892690bb 0x15ca3e7c31f0f9d 0x22162b281d30cba 0x1cb2444cafd1831) (w 0xa0c19680ad173e 0xc2410f82f105da 0x1ce438886dd14f2 0x1cb600381fb05be)) (q (w 0x1cb410f826505d9 0x7ec16f87110dba 0xa44366821e8e5b 0x21740fd85a11742) (w 0x2e7c05686d08d9b 0xbc42b983090056 0x1c24510878d135a 0x3416f865d0e16))))) (q (q (q (q (w 0x16840e985650606 0xbc2446c00703f6 0xb7c36e872d0042 0x1042396c303001a) (w 0x15c4012843308ae 0x88439687930ae6 0x197438d8753111a 0x15940fd85a10b26)) (q (w 0x17440e982df0d9a 0x1d8a366c00710ba 0x1042257c677095e 0x19de22b87610e9e) (w 0x1b3433b84af1721 0x15c4219845704ce 0x197439687930ae6 0x17445e48303001a))) (q (q (w 0x884023821f10ba 0x15940fd85a10b26 0x119434a4047800e 0xbc463485728867) (w 0x29c42c844af8cba 0xa0e14382830cef 0x1d3e01f8579082d 0x1d8e2fa83750d29)) (q (w 0x1dfa42ec32117f9 0x51a446c10f020a 0x225e0ba8177032a 0x49a44dc0d71821) (w 0x2b7a44fc1050192 0x4b2451c0db1532 0xc7c50a48a7836e 0x101c28c84ba9157)))) (q (q (q (w 0x255225dc43d0892 0x22be560897d0b6a 0x22ce0e480db0975 0x2f3a45bca771149) (w 0x133c4a549278492 0x43c49dc95b125f 0xc7c06d80730252 0x249e45589270f76)) (q (w 0x22ca50ac31f15e1 0xdac1b688ab1936 0xf94118812c9167 0x7945e788b287cb) (w 0xf9606d831f07ca 0x12ea459c31f15bd 0x22ac1b684bb979e 0x16452481e50392))) (q (q (w 0x36c45982290252 0xc7c06d82fb063e 0x133426989488453 0x4a4493810f1493) (w 0x8a450a83e5046a 0x12ec18f80db1166 0x79450a836d06d6 0x36c45588b30392)) (q (w 0x126424a89548453 0xf9616f8550846b 0x5c008801b0f7d 0x32cc2ae44959012) (w 0x154628886928977 0x22ae251850f0abd 0x249e140828d0c59 0x329a52ac78d0fa1)))))) (q (q (q (q (q (w 0x5640ad829b04f2 0x3f20acc173051e 0x56e18383050092 0xa3e06788dd179d) (w 0x16602c805d0995 0x17602880550995 0x268c4e7c9cf0cd5 0x115c2f08a0894e3)) (q (w 0x115e00385730ae2 0x29de33985230d3d 0x1c29185271411 0x1f6c3a683ce950b) (w 0x4254cc42b055a 0x2b5256dc4a5093e 0x1c4474ad5800e 0x1b1600386c4911f))) (q (q (w 0x1b22004c0070011 0x1c36a46c9800e 0x1b2e00386ca8dab 0x1c6a368c0070da1) (w 0x1c045471b800e 0x1c76003871c8117 0x1b3a38bc0070e2d 0x1c38946cf800e)) (q (w 0x936003824c8e27 0x2ef2504c0071411 0x1c15d4af9800e 0x3a600380e88577) (w 0x317a588c00718c5 0x1c6544b25800e 0x4be1c8812e800f 0x2a225a3ca1d10a5)))) (q (q (q (w 0x1a8c3228aa1030a 0x8125a6c3910a42 0x1624383c6d10e0e 0x1b5c05680f5051a) (w 0x2d4e4d68521178a 0x134c412831b11f1 0x49c03c81bc96ab 0x292450e81110252)) (q (w 0x209426988f90a96 0x2d4c5aa895709a6 0xf14622866b09a6 0x19144d086a502be) (w 0x85405c85210d46 0x1d2c51787470052 0x6141c88b4d07a2 0x1ca41764b5589ae))) (q (q (w 0x2a84351864516aa 0x6145e183910a42 0x13942a347298722 0x2de633488bc96ab) (w 0x19ac2668b53118e 0x19a44a44b53988a 0x29e426988f909a6 0x2d4c33584cd0436)) (q (w 0x148435186450d4a 0x28bc3a389ad0722 0x288417680290e96 0x61439483d10e92) (w 0x148435186451542 0x1c6a10dcb4d0722 0x1d643b047298da2 0x184436587a68eb3))))) (q (q (q (q (w 0x25740e988c68f4f 0x2d4e5e087e8969b 0x86e0c283910436 0x9be13b826f0c79) (w 0x2e460ee86d10e01 0x1b2c38d86f302d5 0x1c14101416b8da2 0x5c3dd42038e2e)) (q (w 0x1bce4b8801b0022 0xf441ea838315f1 0xe6c6678a789737 0x10ca5d0c1ff0c1e) (w 0x74c178443388c6 0x2ef60db8562975f 0x165c0e5c1cb1525 0x43c02e81249527))) (q (q (w 0x1c7c3ba84fa9783 0x199421784ca9787 0xbbc0148b9097fb 0x11bc3144b9185da) (w 0x1f044e086090d3e 0x1842608c7c90f66 0xc5458a4c19850e 0x27f44cf4c1f81ae)) (q (w 0xc1a617c389060e 0x233a077c2df01de 0x16dc628c98f05a2 0x175c3474c5f8b5e) (w 0x318e168898e98c3 0x324a634c4d312a5 0x1bca653c95309b2 0x11042238ca998d2)))) (q (q (q (w 0xd6442a4cad8896 0x142c4d886811963 0x2d0c2ae87e109da 0x265c43c85490cda) (w 0x112c22383af075a 0x10b2659c9630702 0x32c4440442d80aa 0x39c09380b901aa)) (q (w 0x1ce407783071062 0x241416f866b0f9a 0x195c1c084bf1966 0x3bc3328bbe81df) (w 0x32b422584470882 0x31844c983df07b6 0x318a077c3e107ae 0x15f44a98c710b76))) (q (q (w 0x166462f897b0afe 0xba42eb825501de 0x317e05c8a0481df 0x258a5a1cb4310f1) (w 0x13644a94c6389a2 0x112c5788ca69967 0xf6c1eb8441088e 0x2bc2077c0ef11d6)) (q (w 0x215265ac3d707b6 0x31844c9835901aa 0xc143988a2105de 0x2e432b82df03f6) (w 0x133c4b14cb9983a 0x2414661c9530cd2 0xc1a65cc3811972 0x43448282df1982))))))) (q (q (q (q (q (q (w 0x263c09585a301ce 0x32e446782d100e6 0xf841ef83db0702 0x195c077898507ae) (w 0xbba65cccb511d6 0x49c05c80c71962 0x1ce436e830701ce 0x31844c9866b0f9a)) (q (w 0x26142d1865705be 0x30160818c049963 0xb444c78cb1120a 0xf841ef83db0702) (w 0x32d447580ef07ae 0x4b21f0ccb90eca 0x184658c12b0162 0x29e439a870f0446))) (q (q (w 0x16ac602890503f6 0x32e43b283e1119e 0xf7c1ed8381053a 0x32d447580ef130a) (w 0x1cbe397822287c3 0x8e446781fb14f2 0x30162cc829d00c2 0xb7c0fd872f060d)) (q (w 0x40c08687648e5f 0x331626789529973 0x2ba2664c07717fd 0xf6c1ef83e1061a) (w 0xf6c1ef8cc8861b 0x30145ff4cc987c2 0x25ec01e8584980b 0x1840e681d3025a)))) (q (q (q (w 0x30142d5872f043e 0x7ec18387350e1e 0x241416f8cc9119e 0xf8457480e7061a) (w 0xf6c1c085d7053a 0x23ac077898507be 0x298c178403d996a 0x29e2077c2df03f6)) (q (w 0xb54255430d83f6 0x175c22384410bb2 0x168c2d58c5087b7 0xf860fd8a9e87bf) (w 0x329a255c66d1369 0x1104223844b007a 0x26842928ad4807b 0x30745d8472f8d42))) (q (q (w 0x2efc0db80db113e 0xf6c26c84cf1062 0x1104225844712a6 0x31c42eb857f0afa) (w 0x175c12a857d0afe 0x110426986f287b7 0x1a3a531c44b088e 0x195c4c988eb06da)) (q (w 0x19aa54fc5d70ca6 0x30163368a5394a6 0xcec29b8993132e 0xfd42b084ed0a12) (w 0x20c45df81b7177a 0x298c54f84d9099e 0xf41ed863712a6 0xf7c220844b088e))))) (q (q (q (q (w 0x135c578883087b7 0xf6c35e8ca898a3 0xf6e220844b088e 0x1b4653ccbb0449) (w 0xa742c181cd12a6 0x111c16a84950bae 0x32a654f84410896 0x21e44cb8a711209)) (q (w 0x146c29c85370632 0x133c2b08831177e 0x112c223844109b2 0xc7c638857e996b) (w 0x136465a88310c6e 0x32a4634897112a6 0xf8c54f8c611326 0x9541ed83ed07d6))) (q (q (w 0xf6e1ef88cf0bae 0x32c4095810f0ec9 0x15fc2c385ca87c7 0x175c10f83eb839a) (w 0x32a6467898f0b4e 0x20c409680d91971 0x184467895300de 0x233c0fd8905061e)) (q (w 0xfac1124cb583e6 0x175c14e8ca9196a 0xf6c4c785a7007a 0xfbc1f688cf12f6) (w 0x1aec62886f2807b 0x194c32b899311d6 0x112c22384410cd6 0xf438787c907d7)))) (q (q (q (w 0x25ec1ed898f0b4e 0xf61f683e7119e 0xfbe2eb85cb0afd 0x7ec628ccbb043d) (w 0x32a62d38663120a 0x193424786cb17b5 0xbb431681fd017a 0x27043d9821f05d6)) (q (w 0x1f043e487110dba 0x7c379866b0f9a 0x215447581ed0a12 0xdcc1b6868d0676) (w 0x111c220825518c2 0x24e42eb85cd0896 0x73454f88cf0b4e 0x153c31641fd8c06))) (q (q (w 0x1f244e087b30d3e 0x19b430185a70f82 0x18b428d8b16891f 0x1f244e087b30d3e) (w 0x2a7c0dc866b0f82 0x153e4c9866d131e 0x153c379848f0cd5 0x265c30181fd1326)) (q (w 0x2a7c1f781cd1952 0x112c2238441053a 0x96412a82db0b0e 0x25ec1ed898f0b4e) (w 0x282201ec03d119e 0x175c64741fd8bca 0xf6e662896285b7 0x41409343ef8cc2)))))) (q (q (q (q (q (w 0xe74185448f8196 0x44443c890503f6 0x88a2a7c0e70216 0x1bc4a94b1783f6) (w 0x2c5c482406f919e 0x3ba5edc5a10cd2 0x35c48288eb03a6 0x4b41f181110172)) (q (w 0x1bc41881b70256 0x233c2d0829d00c2 0x2f6a077c03d0caa 0x31a44b880ef1976) (w 0x2efc46785a1053a 0x195422084470896 0xc4447540ef807a 0x2c5c112890503a6))) (q (q (w 0x1bc33587cd0e22 0x195446785a1053a 0x3142037c0ef007a 0x241447581fb03a6) (w 0x1bc4188319063e 0x168414e865501de 0x1b3201ec8cf007a 0xc34176839504da)) (q (w 0x1e544d68a2105be 0x1c2c3c685710e12 0x1be2d0856503a6 0xf2077c6691209) (w 0x364453403d998a 0xf8e037821e8623 0x1ecc4f1849712a5 0x195c301866b0f92)))) (q (q (q (w 0x265c3308c628d9b 0x324c47583df0d9a 0x125414e8323063a 0x11042258447059e) (w 0x1b3601e82d1131e 0x278a385c50912e1 0x126438546db8db6 0x19ac3e487b313c6)) (q (w 0x175c14e8a9f0d1a 0x112c22382cf092a 0xf7c4c986030882 0x265c01e82d1131e) (w 0x28bc1f5470b87de 0x1bcc24c89e30f62 0xf7c38583e70d76 0x111c1678495053a))) (q (q (w 0x180c36684410896 0xb444c783ef132e 0x254a1efc993007a 0x137c50443eb8b4a) (w 0xa7424b86da8933 0xb3c24a89530c06 0x263c220844b088e 0xfbc4cb803d05a2)) (q (w 0x194c168898f07d6 0x19f201ec03d07be 0x316c42a42cf8cda 0x7342bf43df9326) (w 0x15fc638857c87d7 0x169605c8880892b 0x1b3606480d70ec9 0x4c02d8057112d))))) (q (q (q (q (w 0x34c06481468db7 0x1b6e36d887881a7 0x1c2e662866512c5 0xf601e87b1930a) (w 0x4a244bc17d1045 0x29ea4f1c1050196 0x51a54fc05b00ae 0x15c54f8177032e)) (q (w 0xf04225801300b6 0x208a0bbc25904ba 0xc5456f41978302 0x25ec4f9857e953f) (w 0x27ce2eb825d04b2 0x1ce44e08aa10609 0xf7a5edc7cd0f82 0xcec2eb834d0696))) (q (q (w 0x31462a8885487bf 0x316e4c782d31011 0x263c36184ab1609 0x25c40c8880905a6) (w 0x261401e891d0bae 0x2822361c6970e16 0x114c136846d17ea 0xe34326864b0ce6)) (q (w 0x180c4da8b1f0c5a 0xa7449c85cd0b46 0x1e544d6870b130a 0xf448e838b1382) (w 0x264c1a688ea88a7 0x2154418855110ba 0xb4c4048189031a 0xcec3618453131e)))) (q (q (q (w 0x175c1c58c3507a6 0x270401e891d053a 0x1f243d987cd0e9a 0xc6c084830e88db) (w 0x131e263830a8aa3 0x1b0e134826d0ae1 0xa7461a8661132d 0x1d9242ec03d123a)) (q (w 0x2c1a582c073113e 0x11062208077082e 0x1104630ccb31061 0x2da62858b688883) (w 0x278c06d8c1b0ec9 0xc8412081e307b6 0x15a42208cb31062 0x16a44a9444193e6))) (q (q (w 0x1d3442e80ee93e7 0xf7c4f9866b0f9a 0x23ac32b870b130a 0xf6c01e891d0882) (w 0x21764f783ce8883 0x7ec0e9865d07c5 0x2e5c52f43e38b42 0x1e543e6873903f6)) (q (w 0x2c5c21b89ef8f82 0x133c4b18669120a 0x1f34388829d12a6 0x1adc4c986530cd6) (w 0x175c16b84a70c72 0x96412a82d90bb2 0x261446785ab12e2 0xf448e84410e16)))))))) (q (q (q (q (q (q (q (w 0x1ac431c443798d2 0x298c2eb85d9094e 0xb5c16c8437132e 0xf412c82550882) (w 0xd4c42a42d992a6 0x110632a866a886f 0x1f02531c5391959 0x11b61f7899708da)) (q (w 0x171c506817705b9 0x132c475897b05fa 0x11b433586570caa 0x22b412a823314c6) (w 0xfbc16c859904b2 0x10ba119c03d0606 0xfbc385844702ee 0xf412a82d70606))) (q (q (w 0x8cc0bbc4cb04b2 0x19243228a6e85bb 0x146c236cbdb0cd6 0x233c0fd82dd115b) (w 0x261416c85990466 0xfbc4cb838b0e16 0xf4a119c03d123a 0x1c3c3a38b17023a)) (q (w 0x7ec1858735135a 0x25c46328992823b 0xb7633584d70ca6 0xf4c229818d18b5) (w 0x1f243a687b3186a 0x233c16e87cd0f82 0x4544188765023a 0x8cc073810b0226)))) (q (q (q (w 0x261416c8599053a 0xfbc4cb838b0e16 0x2f6a08ec03d123a 0x1584467851b03f6) (w 0x202431a863705a6 0x5e40c18971131e 0x30d41e98a6d08a6 0x1f043e4874d0f66)) (q (w 0x261416c829d0f9a 0xfbc4cb838b0e16 0x233a119c03d123a 0x1bdc0fd898f0b8e) (w 0x1d1c4d689c114be 0x2dac42a817d07a6 0x19544c988eb12f6 0x19ac32486530cae))) (q (q (w 0xb642cc829d0466 0x265c1c5870b130a 0x8ce01e891d07de 0x1914537851b02ed) (w 0xe2c2cc866b0c92 0x42c48e83ef132e 0x7ec181803d0652 0x21e408e8237119e)) (q (w 0x1c2c4c282d90466 0xb765d98bda82ef 0x42c0fd817713de 0x47411b8329119e) (w 0xc0c1c5823310f2 0x1c2c4c282d90b32 0xfbc4cb803d123a 0x131a077c3db01de))))) (q (q (q (q (w 0x1f344f78bdb0e72 0x84a08ec1fb0716 0x5de0958ad70222 0x842119c66912c5) (w 0x3bc38582591986 0x2cfc1be83008423 0x215440a88eb01b6 0x25c40bb8179035a)) (q (w 0x16a426784d312c6 0xa7412e825904aa 0xf448e870b130a 0x8ac1168cb31062) (w 0x254c0778211044e 0x3be336867e807b 0xfca0bbc4170969 0xf412e8255159e))) (q (q (w 0x89e03c88088423 0x2822115c0d5024d 0x18ba116c5e10bbe 0x1c40954237891a) (w 0x74c32e82ec85b3 0x114e1c5874487b7 0x10ba263ca670449 0xb84176463580ae)) (q (w 0x147c306869e8e17 0x1a7e2858ab88a3f 0x2be23a2c6cf0f39 0xe141c6479d8da2) (w 0x1c5c0fc86ca9063 0x298e15883ce941b 0x299e33784df0cf9 0x29b633883450cfd)))) (q (q (q (w 0x2822537c6bb05b5 0x19b45654acf84ca 0x194c4e789a095f3 0x2e5e4e78af896d7) (w 0x1c0a60dc31707f1 0x11443174c5b8e26 0x19f4228862898c7 0x1ecc3e189b10bc6)) (q (w 0x19944c244518f92 0x316e62d820498e3 0xe1438d4c8f8c16 0xeb460d4ca9871e) (w 0x32b620e89529837 0x261465686030b29 0x32ce56e89b4995b 0xb6a65ac18907a1))) (q (q (w 0x318216dc98f0d6e 0x32b265dc993167e 0xc54187866703e6 0x318c33e4cad98c2) (w 0xf3c1a08a850bc6 0x1f343a689390b9a 0x26c421587c90f66 0x19b4350860b0f86)) (q (w 0x194c33587c11382 0x19f4276855c98c7 0x187c35f8c630c4a 0x1f0c4d886790d2e) (w 0x270433686a1123a 0x146c329866b0f82 0x1d942e08bce98c7 0x26c25380750c7a)))))) (q (q (q (q (q (w 0x176406d8125009e 0xf42eb844704b2 0x68412c8a7b18c2 0x7c3d345d998c2) (w 0x1d9417381f503f2 0x40408383070616 0x4744c285d901ce 0x1f3439c86971272)) (q (w 0x19b435084770a36 0x21e40d08c63131e 0x270463c8c6115b2 0xe2c329866b0f82) (w 0x32ec48e8cc3120a 0x48c039809a8bb3 0xc84223825918da 0x29ec0b980d318c2))) (q (q (w 0x9741e08c610896 0x78c11d409b84b2 0xc2c3b281f300ee 0x26c0738101020e) (w 0x6842ec88cf0642 0x318401e8ad910f2 0xe2c3e687390d2e 0x330c4828c790a36)) (q (w 0x19ac3e089c1123a 0x31c2069ccbb0ca6 0x233c2ecc41913de 0x42c0d0809b0996) (w 0x241463c851b0d2e 0x1f044e0891d1986 0x258c65d86530cd6 0x132a04dcc6101a6)))) (q (q (q (w 0x247463c851b0bb2 0x330c48280d312c6 0x194c33587c11382 0x2ba458245d99976) (w 0x176446783210256 0x176663080d312c6 0x1c5c30883511531 0x7e436a86cb0f56)) (q (w 0x194c49c85cd0a9e 0xc1c17382e50cda 0xe2c073830b051a 0x43c0828765003e) (w 0xc84669454f98c2 0x1b343b2854f119e 0x1ce42ec810f020a 0x1a8463c84770f9a))) (q (q (w 0x247466189050716 0x19ac3e089c10cda 0x34c4b18cbb0ca6 0x10dc66540d398c2) (w 0x21e40698179035a 0x1d34630891d0136 0x32ec329866b0f9a 0x32b435e898e8137)) (q (w 0xc7c0db803d07f2 0xeb45a140d398c2 0x307c4bd44378702 0xcec65c898f114a) (w 0xfe41f880d30d7a 0x6dc336803d086e 0x34e1198c61063e 0x17945888a85184d))))) (q (q (q (q (w 0x19fc42a84f10bc6 0xcec1b5898f0d02 0xe6c1fc83f10d7a 0x24e42e68381072a) (w 0x6dc3368653007a 0x31822a7cc61063e 0xc7c57f45d981b6 0x2292366c5d918c2)) (q (w 0x24e42e6845715a6 0x17a450444578ca6 0xcec4a9867f17da 0x115c4c786bd07f6) (w 0xb941468b1512f6 0xc1c18587650c9e 0x1b340738101020e 0x1a8423b85230bb2))) (q (q (w 0x2b6443c854f16d6 0x19b401e89390b9a 0x6dc3c687cd0e72 0x34c4828c61063e) (w 0x1f043ca89c10136 0x194c33587c31362 0x268c43c44579976 0x1d922a7c51b0a72)) (q (w 0x31840958ae900ba 0xfe43e78b068bb3 0x42c08783c30eca 0x258c44f854f0bb2) (w 0xc7c069890508ae 0x1e544e0809b036e 0x19ac3e187c11362 0x97412c8cbb0ca6)))) (q (q (q (w 0x26e34b8c61007a 0x21e440482b51045 0x31840bc81a1036a 0x34e04d88eb0cae) (w 0x2e415a82270249 0x1d346308881186a 0x1ce41c5830701ce 0xb7c32b866b0f9a)) (q (w 0xcec1a58c50844f 0x115e64786a484b3 0x23ac2eb8259044d 0x30d2069c0d30136) (w 0x34c46782b107be 0x247433587cd0e9a 0x23ac33489050cae 0xcec2d240d38136))) (q (q (w 0x258c06982da844f 0x34e4b88993198a 0x9663b280cb18c1 0x11dc26f814b1785) (w 0x31e444086a107a2 0x116466189050716 0x19b41a6867f14fa 0x1d344d889c101a6)) (q (w 0x19ac3e687c30f82 0x195c49c85cd123a 0x34e4b8809b11d6 0x2ba40938ad704b1) (w 0x1c9a12ccc61061e 0x96465c82db81be 0x1a0445284ed12f6 0x1af419d837f131e))))))) (q (q (q (q (q (q (w 0x95421b821107e2 0x19b40db803d04ba 0x1f044e087c31362 0x195c53789930cd6) (w 0x318418c809b11d6 0xe7443c403d8466 0x3184073810b060e 0x2e45e08bfc8423)) (q (w 0x31840db84471102 0xe041ce86da8467 0x19943b28985061a 0x112c12e80d1018e) (w 0xb7c10884cb18c2 0x2f042238bfc84ab 0xb7c1088c6104aa 0x195c33587cd0e72))) (q (q (w 0x176212ac09b11d6 0x233c1918127018e 0x8cc1ac885504aa 0x33144b1854f0422) (w 0x270401e890505be 0x19ac3e687c10e72 0x34c0db8a6f1326 0x318404d88eb0cae)) (q (w 0xfbc4cb403d92e2 0xf63d889f3007a 0x164204dc2af1029 0x180c56580d38c96) (w 0x8ce07d86ca8423 0x31212ac3830e2d 0x164212cc6c50dce 0xf212ec2890522)))) (q (q (q (w 0x85c176403d98d2 0x1ce436e83cf14f2 0x2437643df8e9a 0x1cb4110415b82b6) (w 0x8aa1f7c1d30aca 0x644639422b8356 0x11dc237862c886f 0x112e2f4867e888f)) (q (w 0x1a42035c06b0449 0x18a44c6446f8d76 0x6640d888708a9f 0x173615a862e8333) (w 0x175e33386631315 0x74c2ecc34b05d5 0xd7412687408d8b 0xd240eb82ea86bb))) (q (q (w 0x112e1a8844a8d9b 0x282236dc2b116b5 0xa12373c42103ee 0xc5448442858042) (w 0x6d43f6472d906a 0x19d45bd47418342 0x1e9e30586a48ecb 0x74c16f81cf1365)) (q (w 0x6fe0df87b68f57 0x1c2a3d8c319024d 0x29c3fa470b868a 0x20d459789d08f9f) (w 0xc02404c03d102e 0x68441c4855863e 0x1adc35c891490f3 0x233e35d8976913f))))) (q (q (q (q (w 0x23ae35786ad1229 0x233e47588cf1245 0xbaa475c0610445 0x1eda482c1cf06aa) (w 0x7ec2ca491d85c2 0x238c35b88ec9273 0x1a6430181be92a7 0x1a661358224837f)) (q (w 0x258e48486631339 0xfd24b8c0f316bd 0xf418f81b715a2 0x261601e89a492f7) (w 0xe9a12fc03d04bd 0xf436f43a7807a 0xde601e83788dbf 0xd824c7c03d152d))) (q (q (w 0xf45664361807a 0x16c601e85b09327 0x2bca4cbc03d143d 0xf459449a5807a) (w 0x274601e8b2e9367 0x2b124f9c03d14e5 0xf40084a1f807a 0x29be01e8ac88023)) (q (w 0x5a165c03d0595 0xf400d4017807a 0x29ce01e8bd68037 0x2b4254bc03d17a9) (w 0xf45ef4a99807a 0x1fbe01e87ee958b 0x29fa564c03d1815 0xf43f84a7f807a)))) (q (q (q (w 0x280601e8a008fe3 0x562566c03d15b5 0xf45494159807a 0xf601e81ca9527) (w 0x1dca0e5c2e50f6d 0x19c40e547b78202 0x20a40d388128397 0x6dc4274ad193b6)) (q (w 0x1af42d84ad38356 0x2b6e00887bc95af 0x1c6a579c2b10c5d 0x6c3b94aff870e) (w 0x1df6126877c960b 0x4400d80170f69 0x2c561688c1a9623 0x26124f4c1b913d1))) (q (q (w 0x69c41c4b2986d2 0x2b6a0ccc199109e 0x2cbe00d8adb802e 0xfd41fd82c71309) (w 0x2d6e03982129687 0x1d9a5afc3631401 0xfe23b3c0110036 0xdc41b189851402)) (q (w 0x27ea5bdc6af1686 0xe9450049fb833e 0x2d425eac3fb07ea 0x2f541b189d11402) (w 0x2f562b2857096a3 0x5d21dec3bd04bd 0x2660838099066e 0x2c1219bc64d05d9)))))) (q (q (q (q (q (w 0xf3a582c011002e 0x2f5e1768b9104c6 0x2f7e19e83490e35 0x1a025f6c353107d) (w 0x129c0544337866e 0x180435440a9836a 0x28a443c884e9817 0x6540ce87ea90f3)) (q (w 0x20e40d487ec9453 0x1e40964a299452 0x15d62ee85749837 0x1eea50bc10d142d) (w 0x97a068c0c701a2 0x219a613c2bf0592 0x2112628c19b0362 0x97a630c1b7035a))) (q (q (w 0x721dbc3bb076e 0xeee008801b002e 0xbb20acc13702b1 0x1faa631c34903ae) (w 0x1d9a634c1ad036a 0xe9412f4767802e 0x31b61448204874b 0x562638c38102e9)) (q (w 0xb1c1d341598202 0x32b665783fb191f 0xdc41b18a011365 0x32b635d8cad195f) (w 0x1a821d2c3ab0749 0x640ac43ab8c16 0x32b60d08cac82b3 0xf3a65cc26b05d9)))) (q (q (q (w 0x29fa60cc6a11832 0x1adc4904a7f8d7a 0x2e2c1e74cbb8d7a 0x3316305862a9987) (w 0x332608481a1024d 0x1062c281c10081 0x2a720e0c5dd11d9 0x129c2b1458583c2)) (q (w 0x300609e8c00953b 0x275a666c6190c7d 0x171c2bf4cd38d6e 0x4043d44cd58bde) (w 0x336e54a8ab099af 0x337603b80730ee5 0x11842b183fd0ab1 0x17ec346843b087e))) (q (q (w 0x6360c687fe87fb 0x1a82662cb8b1989 0x178c0fe4cdf8c9a 0x1404287801a83fb) (w 0x338614686a08a1f 0x1406280850f15b5 0x143e27f850d165d 0x1eda56dc38f1985)) (q (w 0x107423447b7820e 0x1d3436e8bd6883b 0x335e0838cd69987 0x17aa615cc2b1635) (w 0x1bec38d47458e8a 0x338e25185628df7 0x2d0a646c53f1919 0xd841fd4ce586c2))))) (q (q (q (q (w 0x6ac6724ce78356 0xecc15e83f899cb 0x1ca2672c1ab19ca 0xd240ee47298402) (w 0x2c62674c2ef05e2 0xe0c57f42a5854a 0x2c661c88c1495ff 0xd9c1bc8c27148d)) (q (w 0xd9e2e385ef1606 0x22c21bcc3cb0c5d 0xfd2458c1c919aa 0x69c65783fb191e) (w 0x32be3ca8046991f 0x32ba3d5c1d10f55 0x15c43c9878b0e22 0x1e2e16f856503a6))) (q (q (w 0x21ea657c1c31309 0x24144474cd58c06 0xbac51687d0911f 0x24165a088c48fa3) (w 0x90e5158a010485 0x280646685bd130d 0x842121c03d0485 0xa52108c7951382)) (q (w 0x1db2515c19f0212 0x28b600d8011002e 0x9c62fa82710c75 0x18e25eac5a117a9) (w 0x27dc5504ceb8c32 0xee61dc83bc93ef 0x17ea1dec5c10afd 0x2f7a584c68d1612)))) (q (q (q (w 0x11842fd4bdf8da2 0x17ee199837a88c3 0x2cb2230c4610d19 0x73c1764ced835a) (w 0x27de4fb8a8899df 0xbba032c0650445 0x88e16f838b10ba 0x335a50bc31b142d)) (q (w 0x16844424cd78212 0x190e35b8642910b 0x1b6a167c653059d 0x66c34f46db8b7a) (w 0x2a603c80a88d3f 0x2c323d6c6570f59 0x168c58f4b0d8ca6 0x2c5e2d58b16963f))) (q (q (w 0x318a559c65b1565 0x19642ba4c638cba 0x29fe0d88a7e8aeb 0x2ac2238c65b08e1) (w 0x4c6004ab18cb2 0x33961918ce49803 0x32aa18bc31716a1 0x1ad44bd4b518cb6)) (q (w 0x4e009809892f7 0x8b204cc5cf03f9 0x195c53841fd8b9e 0xa0e0ff8282845b) (w 0x11a3c5c5a10f15 0x1004373404783a6 0x22e0bd808a8803 0xbea373c65b1649)))))))))) (q (q (q (q (w 0x1ba1bbc37701c2 0x1114009406f8cba 0x29c61918cac8027 0x323a0acc0c702b1) (w 0x19743c54b258d76 0x2cb60bc8b2c8f17 0x11a647c5291631 0x18aa655c7950e1e)) (q (w 0x1e6c2c94cad84da 0x169c10f479b860a 0x2b2618c8ac899e3 0x157a4fbc9f707a1) (w 0x34c4da4cf3893e 0x33d642488c4936b 0x33de2d185ab11a1 0x212467a85b51195))) (q (q (w 0x2d0461189049197 0x13fc299855c920b 0x31d663a83bc9847 0x33d64c0859d1315) (w 0x253a67cc9f30d21 0x25e267dc5b50b3a 0x33ee67d894d0b52 0x1854106842d1525)) (q (w 0xcf45c8420d84ae 0x39c423424b8496 0x25542d1894e9527 0x28843c687d099fb) (w 0x288452a47d183a6 0x116022820694ab 0x17042f78c75140d 0x281e24f855a840f)))) (q (q (q (w 0x1a3267fc6150c81 0xb0c1fb48f791ee 0x1adc35589769a03 0x1fc06f815c9a07) (w 0x341e04a81749a0b 0x98c3174d098a7a 0x133c4124d0b84d6 0xe8a687c4d11a1b)) (q (w 0xd3c38d424d849a 0x123422d43a3867e 0x1c6a206c5df081a 0x27da22dc34306aa) (w 0xb841774d118722 0x2ab60668aac9a27 0xd24175826307a9 0x2ebe32e8bae9a2b))) (q (q (w 0x88e1a482ad0445 0x3ec2618ba908ad 0x115e1c588470dae 0x12ec2b188691925) (w 0x152c4098ad11846 0x2fec36b4c238a12 0x16ec3144bfb908e 0x5c00d84069a2f)) (q (w 0x10542098d19889a 0x74c0e780069a37 0x1e181800d05be 0x34762818513165d) (w 0x1c1a1bdc33506f5 0x1b5c07d82b1054e 0x1ce43a68847186a 0x1a3f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,421967749017621098016838501415330152333316),(4,1805979735667294212),(6,1491011),(8,119860593524869),(9,67103020661321796974485639),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(23,515044718053547161499015979150),(25,828761847977156741),(27,4624934140076169162931527503552660),(29,103366442524805),(30,1040433780048076967),(32,5111761501465224958596606862622853),(34,10847144912193109417993),(35,7261835529744121302002566739337220),(44,122060220457095),(46,122060220211335),(50,89464347903039054343880711),(53,89464347790445215033270289),(55,89767428043307229095829545),(64,66498484090639526938181777),(69,389300641935232441916208542080267184160785),(70,370272078236985594391291418254612587675654),(76,309519165997544756919495245870),(77,31434469625423263170797585),(79,1441187618040832017),(83,72846082459332233862955144),(84,8892344046363163631756),(90,9445746397715199697049),(104,8264848494286016135264),(105,13208422760010325221414),(116,3456759802610970293228846808983953707041439748),(119,14020097521899197530172),(142,933445176853336177676560818217),(151,11806488200064943775769),(153,26296534901074886576562205),(156,66499000599473590939918484),(160,77380144848956864553558185),(168,837758051981418645),(169,9445872500153832145056),(172,67103500276667713489936531),(173,421964425521710937570674693505602948218884),(180,11806208975238779346969),(181,1753254225954763819422961832527388271059811970501207703556),(187,125359091187844),(198,648557933122297881),(203,38387674885799675508809753),(204,869283245211238428),(209,9408924951217557463185),(223,68629589690347990210229843445890564146),(224,8855247872040303894580),(225,1148557008569901229),(226,1148550411231920335),(227,1612345298226036774),(229,124826203083700328024465463),(237,10773132750418941878276),(238,10773348923201055662084),(246,810742502202318980),(247,1026915284316102788),(248,1026919682631049348),(254,279807395833728110513388732462),(257,262460819745340580137078677510),(258,10847144907794660253702),(259,626470506182461410585037144232),(262,4888635188481643205669913334481065),(264,124826276857169123925016614),(265,1035927981531652230),(269,4685909879624235917343),(270,1612349146651205670),(273,314471832996512338944708681748),(275,851262250169065525),(276,1008912431551160473),(277,869295893689606294),(278,38388006927208945669283871),(281,119989097627488584571437060),(282,131947905556497),(283,111225344855152481960271920),(289,574474000815780175537224622216),(292,1031423831812808851),(293,419247151880939456364608857406016856408070),(294,311992928758686608703401328670),(298,119687567144360528807575596),(300,19948309149407446254534660),(302,13208337187768711503919),(303,102266259734690),(311,8892402627796626940069),(312,77380587593335931865112749),(318,140754468872411),(321,108210298305266000844955695),(322,10920940888539839766533),(325,1396146124410445839),(327,101167217844371),(329,128452426897000134244352014),(330,77378373727311667563593878),(332,633895424932924320242417828000),(338,314470018906806646047871598609),(349,277330607695589446404865884176),(357,869296994543485073),(359,1711437685778645084),(364,6789122479188201316487),(365,125908846616709),(366,933471774918576231894445645862),(373,1387141674136010772),(377,108203546837467422882455593),(378,756688860037414952),(390,11437445230550093045801),(392,8301904129062719258757),(395,77380587377132908953485472),(408,130870721258093759498174490),(411,940927521757207821935511511076),(430,307041168638452088749129302044),(432,869298643609600157),(435,633901773564567407697119690909),(443,139100570427549),(444,911158025053409133867278245921),(445,7084401003601631346843),(454,1720444884026376251),(465,14905446628856040898589),(466,869299743725289634),(467,869299742987010207),(469,14093884496544566591535),(472,7121271962204766388360),(475,860288145685758111),(476,1148522919883980959),(477,981897982155915292),(478,1085497268072390820),(486,287228385649131817761157406740),(493,11363649245956354228265),(495,8782570580117619737042018246213673),(496,93695551328666361425813529),(497,38387195256937462955900969),(498,38388006895667805359087654),(501,129757943210021),(503,4828598669015099560052797649971023293461110822),(510,5192925808548198156435245833568409),(511,15369142405),(512,17614360255194815450199064448174727207),(515,887298196832829572),(516,896305396087570564),(518,129661463572743782413180940),(520,1459208065542299652),(523,125358017388676),(526,108203546837467422882717769),(530,12027664488512367419398),(533,114852565098911132782436397),(534,117661570228361),(535,126457663250566),(537,1153060606586691772),(539,11806353092076256960529),(540,15053020595190753755202),(542,923326993851793540),(544,25233784933),(545,932334193106534532),(547,13577312602189103489072),(548,986377388634980484),(549,114852565098911131977130029),(550,119860593524899),(552,933444573054567718107344601165),(553,2576123542324171682469133957726216),(555,4259864304158117591572888042621919925507555368),(557,14905446626656480772125),(560,9445872508401713119441),(564,13208440776058035019846),(566,4685941420764680347686),(567,1139534415548391612),(568,14020088513050138124341),(575,67103094659984316997820566),(583,968375085693083795),(586,8707908163810620702888),(588,2150170654704944627616125928456236),(597,14093884498193834369086),(599,257522057164172478927826354196),(600,107598382910851808959569961),(605,1153045214430617760),(611,11843278096073809494024),(624,111225787599526599590420497),(628,1153045214363123867),(640,68010231742057156204273716),(647,9335065932723052249140),(655,14093884496543895789647),(674,9445881516149314142367),(679,111230030337156604477898832),(680,7010586999661312336025),(691,14020097521897922011165),(698,107599010140684363212816420),(706,1139538264442904745),(719,13208332683068834390054),(722,671093523109830709),(726,1139534415481462938),(728,77380144655275140729553056),(729,4612194980714644938793),(742,111225344855152482161532945),(747,12281954406),(748,11363487112520337170452),(757,13429734148748914294828),(758,13429788193594314162220),(765,7084410015749225414812),(766,1139534415548391605),(767,1135037413527748780),(776,13503521126143398363182),(777,77380661380311127124476073),(782,1144045712428294318),(794,126457663250575),(801,9335137996365679403184),(808,27649802344),(827,886458763938104537795170590758),(844,89464532510091380156342280),(847,1013428127618293917),(865,107598678058756990325727277),(866,93091014645392451370721300),(867,11437553313091718209561),(868,1769950938648330244),(869,1787965337157812228),(870,11363649248705133256724),(871,1751958533056086060),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,11437553318590417379366),(876,126035128903311657187844116),(877,1657386792460492841),(878,3547445),(879,633901471333153050184327233708),(880,3318031),(882,3547409),(883,34714098371530974360876913147404806476809793323014),(884,3318037),(885,3252503),(887,833250047998459944),(888,3547417),(889,1008926177124515936),(890,3318043),(891,115466288296759797763022903),(892,3547423),(893,1301598570319036460),(895,3252517),(898,3252519),(899,252559716987521837668862312452),(901,11363757363134139375652),(902,3449129),(903,3481897),(904,3547433),(905,1769972931565568044),(906,126035017979635242799349786),(907,1783483730447679532),(908,126941712344346214680379418),(909,1819512527466643500),(910,1842030525603495980),(911,14352044320389790793794),(915,125908846542981),(916,17614360195764928077432756408097587204),(918,9297992278594801811480),(919,519972560685230346670207241320874834755615),(921,3137847),(923,9335065933273747693721),(924,3547447),(925,14499618272979467206722),(926,14794766178158820032578),(927,14942340130748496445506),(928,1013398437112299536),(930,277331515939669825596911108140),(934,3547457),(935,128106796458149),(936,3252551),(937,3318085),(940,12728730841903350251586),(941,3318087),(942,1787978535861379090),(943,15385134060406556999730),(944,14610298737421724516418),(945,9445872508950931742893),(946,1720444882952609823),(947,981897982156013608),(948,1026900988382969956),(950,80273342496840),(951,864771401797632064),(953,1134987379439861884),(956,12950091770787864870978),(958,1580821747216007212),(959,1143994578694602878),(960,13023973324872827199510),(961,3514721),(962,1080944183911415920),(963,13135216812939207835715),(964,963850593599782998),(965,32644797613767974375989252),(966,3416421),(967,1148557009308385505),(968,4280131071041755430980),(970,3383655),(971,3449191),(972,3481959),(973,257522661627091298389806432294),(974,2150098845719447346883892655210500),(975,37783433390982034291671069),(979,14093884491595489198127),(980,819735405523927094),(981,421971238626495623837783361260723659489286),(982,1387141674270367764),(983,2535603292889062655211326757535792),(984,7121267459154894831764),(985,3481969),(986,1035908187637710950),(987,9297875169613139968124),(988,684627416702812184),(989,1008886589873487968),(990,810728206269186100),(991,657604719426961424),(994,3121529),(995,14429905059),(999,4888617841905886818996068230266896),(1000,8458398706495535807934369781587988),(1002,828746454143238177),(1003,4280113035200017334304),(1006,3137845),(1007,11437274089915827929119),(1011,15100780697),(1015,77077913200372033191690400),(1016,76472859994754360032903313),(1021,968373436022988947),(1022,126034354072493372836585513),(1028,77077138437115437885915160),(1034,3837215530447645442077),(1040,11437553318590417354774),(1041,38387674885799675508817951),(1048,1720444884026400827),(1053,940942028867007175288410374204),(1054,1134992872366907445),(1059,11437553318590417379350),(1060,15301681193),(1066,7121289988698641997972),(1070,1391648023146627120),(1076,1712333),(1077,711649014467035166),(1084,725163659088871452),(1088,468407350286786580),(1090,13134545706772720951337),(1092,15436415081),(1094,9371914347487110922366),(1095,419247152002633912475140212972383449022470),(1096,7268841412844082880644),(1097,126035128867289459990429732),(1098,11437373174605322534943),(1099,38387674885799675508809757),(1101,6789217058628868120709),(1103,1157564208629153856),(1105,8412544059460069564548),(1106,14020088513050473963580),(1107,8301904129062719357064),(1109,77380144799411770892746909),(1110,8227819871205901918246),(1111,16107995241),(1112,1139536611148849264),(1113,106115020128409),(1115,63145550647122476797166260155119534116),(1120,999917328669024391),(1121,4686035992508094652447),(1125,15302197353),(1127,1157564200911634496),(1134,1031425481885687956),(1141,10921089541962830520358),(1146,111225344864159680946511889),(1147,140754468700333),(1154,16107503721),(1158,111225344864159681416273961),(1159,11437553330685045284895),(1166,124826092403235885767155765),(1171,13577312602188096593959),(1173,4280113035200151650336),(1175,15033172055),(1176,828750302635261975),(1177,38387674885799676314124319),(1178,15369732301),(1179,756688860038086696),(1180,108202919607636518030991401),(1181,15034138720),(1183,8855473082259450224692),(1184,8191075032088930598975),(1185,1144014365272825887),(1186,14765236377),(1187,35063018201395003960590353),(1193,9482765963555997745204),(1201,138546921832502),(1208,1396163717401862163),(1213,631417429234187251788138356884),(1218,1148524020670759074),(1223,869298644079460514),(1225,633898145016036472503902929055),(1227,105015844151461),(1231,11806208974138932191261),(1232,1720444885033271358),(1233,14093884498192558907423),(1234,633898145016036472505312231584),(1235,9408852908468268966048),(1236,139103321989277),(1237,886458763716739087168616841238),(1238,3383607),(1239,14093884498192760234015),(1240,3416445),(1241,633893309312739995191319216287),(1242,7748766872050630666602952947908646),(1243,35062685984358542472372253),(1244,1396183508611162134),(1245,1711506404651393084),(1246,1396149973036736534),(1247,11437373172956055117855),(1248,3383679),(1249,314474553190408551085338230815),(1250,689133764974657566),(1251,8744567407048492089396),(1252,8301863582922177691784),(1253,1143998427991883828),(1254,13208364209916567396422),(1255,25703645288),(1256,1139516821281816738),(1257,14765432985),(1258,3121473),(1259,1153060609002873052),(1260,11806208974137992675345),(1261,869283249036984350),(1262,455608181404255965171851526174),(1263,9408852909568585900192),(1264,1148541614803132575),(1265,968375085223272584),(1266,25233784931),(1267,2548021),(1268,9445818456959444590737),(1269,833201119059836952),(1270,14130701413602044952646),(1271,933445176853336168330711982121),(1272,833265441161150488),(1273,1139514621721690274),(1274,14093884496543291547703),(1275,2576153250165031468994611160285204),(1276,1148557008301686972),(1277,869283249036443676),(1278,2629943),(1279,84122639171612),(1280,1080990365681262694),(1281,1080989263283986504),(1282,1387138925356941332),(1283,8302034753246746378385),(1284,262470492037476332793191841836),(1285,103366442524819),(1286,17613609726801645310645872814238875652),(1287,1153060607593291957),(1288,67102504287595721726804110),(1289,140754468700221),(1290,106115490029721),(1291,855784545856987271),(1292,1080989267109158966),(1293,5866771764703707332743),(1294,16979828889),(1295,633883637795502616463772221585),(1296,3416373),(1297,38388006850631808615448607),(1298,6641553030194527731764),(1299,7895931627206777421888),(1300,725163654659670032),(1301,77378373727311667563585689),(1302,119860593524808),(1303,3449209),(1304,3088705),(1305,139653278580841),(1306,125354929627166),(1307,8301741982433502462088),(1308,702601128650973237),(1309,1013428126947205270),(1310,1720444883154198590),(1311,9445872500154973159629),(1312,140204712927420),(1313,9445881507353287975065),(1314,9371806280889343991966),(1315,77380144848956864486310063),(1316,1753185),(1317,968358042658701342),(1318,101167217795225),(1319,38385793119740276106379296),(1320,3121461),(1321,4612235521360581591100),(1322,126034501659974902867107860),(1323,1441240395807162416),(1324,828750302635261961),(1325,14020520895449146540148),(1326,3121463),(1327,11437553318590417354790),(1328,314474553190408538990710325280),(1329,11806425149670295044137),(1330,6789122481387425824901),(1331,14020088509751603486811),(1332,13540387581146570522690),(1333,2271904730338006202848682145497134),(1334,14020088509751603191861),(1335,633902376256405123706014400657),(1336,76472859994746112286384281),(1337,125358956986516),(1338,11363716799950899028004),(1339,1720444884026613847),(1340,1396149973036736550),(1341,5152281742740121736583994464714894),(1342,14020097521899197399100),(1343,72846082535910472508784797),(1344,128108541542441),(1345,8855464076159572877366),(1346,2576128491667288936085707345477676),(1347,287221736446443471758726299680),(1348,287221736446443471758726266900),(1349,309521886338974364513270726688),(1350,11806353092076257116189),(1351,63478344428853673977795467738436042801),(1352,114852565098911131373248581),(1353,11437661439067005837365),(1354,107598936367221066481573956),(1355,1026940575633998021),(1356,5172571580286572660634116523557012),(1357,79172421296209),(1358,9445818456959310102673),(1359,100617461989529),(1360,1720444882952634419),(1361,11437373174605322436639),(1362,1396146124611698710),(1363,761877),(1364,127558718095493),(1365,8855148793948214386743),(1366,8117414157133750182035),(1367,14020088509750529458227),(1368,14020088513050473963612),(1369,14020088513050473570349),(1370,7084252354570109820981),(1371,77380661164109754017374368),(1372,8302025743298779676831),(1373,14764515349),(1374,8302025743298712887456),(1375,14093884496542821785631),(1376,15301746793),(1377,125356540239926),(1378,1085473625552068770),(1379,16980385988),(1380,76473450290564167573438617),(1381,14093884496544566927454),(1382,1013429776952729733),(1383,2150158270771006118243477641109550),(1384,869283245211238424),(1385,869283249036984348),(1386,314470321470415540720478142508),(1387,72846082535909922618753184),(1388,14093884498192089145375),(1389,115464222261428487545389103),(1390,13208422760010325221446),(1391,101167217803417),(1392,9445818456959444705440),(1393,9445746393866908729503),(1394,9445818456958974943392),(1395,1135039062794535017),(1396,828750302635278469),(1397,9933234309),(1398,101165808427141),(1399,120956212289669),(1400,103366442524825),(1401,111225344855152482161532969),(1402,140754468741308),(1403,139103321989308),(1404,14093884498193834369118),(1405,1153060608667295932),(1406,15435898921),(1407,14905446628856175190060),(1408,283148828162243309353282970450178610348164),(1409,1153060609002873020),(1410,1135026966690889852),(1411,13154820249),(1412,77380587588826834210095264),(1413,1013430327111630998),(1414,206716575555625),(1415,9445602261633180622909),(1416,1035947774888738918),(1417,77380144655275690485457056),(1418,77380144655275139924230303),(1419,10920936392637465042952),(1420,115457101755155197461012511),(1421,13208364209916567396390),(1422,963870386419851397),(1423,13577375657532561612848),(1424,810733703222796349),(1425,66497856797758229383905413),(1426,76472859994754359093379231),(1427,16913301621),(1428,9408708777335999340706),(1429,16980385940),(1430,1153045214429700129),(1431,981897982156111924),(1432,1135011022027219100),(1433,9445872504553489531077),(1434,1720444885033402430),(1435,14093884498192089227295),(1436,9297978754048064987190),(1437,9298194926832661831741),(1438,1134992872836702269),(1439,139103321890969),(1440,16106987561),(1441,633902376256405123706484179104),(1442,9445818456959444811983),(1443,1139537159830421532),(1444,819741998432395327),(1445,15302295669),(1446,8412679160296561352741),(1447,125356406022196),(1448,15385147558008279416877),(1449,1724914395572043808),(1450,9371954918371362455710),(1451,115463853326531619520241689),(1452,11806425149670160670752),(1453,69519950026403262925840521),(1454,968361341596369043),(1455,9334921799940844101794),(1456,869298094457921700),(1457,108202698242201285109932073),(1458,108202698242202934377373737),(1459,14093884489946423025695),(1460,15100977309),(1461,572025879132880958),(1462,981897982156210240),(1463,14094708658021262041135),(1464,11437229051169969717255),(1465,1144034165945630846),(1466,77077913200374231879385247),(1467,108203546837467972772839494),(1468,118208774717480),(1469,77078355922229801415622816),(1470,1657386792460812368),(1471,11437260579116744433689),(1472,14020097521898996146236),(1473,8412706192895818072221),(1474,1711436585663029340),(1475,968387732626989206),(1476,14020088509750529458235),(1477,1720444884831576111),(1478,1148557009039663292),(1479,881448370804924729784841445381),(1480,419247151880939454853230208444748456411142),(1481,106115154485405),(1482,13134604256868827963428),(1483,38388006981262589846937694),(1484,11437229051170506792998),(1485,1000352269719158943043713048608),(1486,14020088509750529499195),(1487,13208337187768711176199),(1488,4686022490505305563183),(1489,107598678076773038438522948),(1490,107598678058756989990314020),(1491,210015244607582),(1492,1720444882952659003),(1493,140754468700269),(1494,11806488233050628382752),(1495,11363649242107862130708),(1496,108312969494662),(1497,118207567093831),(1498,118203875909655),(1499,1135030266030686356),(1500,4280140078241144389670),(1501,15053047628335000698926),(1502,9445746396615688069273),(1503,981902380337037398),(1504,8191322730618124664967),(1505,262472305979671133941301526556),(1506,15237582613718174720022),(1507,1860056473280430142),(1508,13208332683068297371689),(1509,122060219670551),(1510,15302033540),(1511,15302303891),(1512,314474553190408538990576066592),(1513,9372080983420290474079),(1514,107598678076772488547999780),(1515,29233467219286267020100236437038163127508077264902),(1516,122408425186410819356295234),(1517,13909417040410885677094),(1518,8228216242957416915008),(1519,2150098845719558045365482201071620),(1520,19647332235249081641074710),(1521,13154820243),(1522,93699942342885263777652774),(1523,1720444885033402462),(1524,140754468872397),(1525,995403832162164900),(1526,6198808639032118452264),(1527,1139543212447015076),(1528,130307430326404),(1529,12027664488512367419431),(1530,11437445232199360462895),(1531,11437445226701466550279),(1532,3088737),(1533,51513548179556564463040159987441975336),(1534,999917328601890950),(1535,828750302635163781),(1536,68010157747890537482051728),(1537,46246984111514801790246967),(1538,4686036008454301909052),(1539,1139543212715417820),(1540,139103322013844),(1541,1153061707239112815),(1542,1013428127551135879),(1543,107603142224867673034735684),(1544,113945944521174806136946767),(1545,828749752879423623),(1546,14093884491596093440062),(1547,9445818456959444263057),(1548,520012275326686678888104799910442517905468),(1549,6789163015433339699345),(1550,828750302635262087),(1551,1031424932129742981),(1552,1085495068914524333),(1553,77380587521253593445548056),(1554,111225344855152483302449200),(1555,1085469776657326242),(1556,126036604683378749644513372),(1557,314473646274736963223181312038),(1558,107598678099293235598630948),(1559,19647258425752038611853334),(1560,3088695),(1561,1802373),(1562,11806488200064943972400),(1563,1396198901304148006),(1564,9445881514501254660255),(1565,828746454143139973),(1566,1148541614803345562),(1567,1153061706366836926),(1568,62129655554115),(1569,15101173956),(1570,67),(1571,1148557009039925468),(1572,140204713017569),(1573,1013431976714305617),(1574,887310291930628229),(1575,9371954918370355814558),(1576,1013398437381013534),(1577,9445881514501254799550),(1578,13208440776058102145091),(1579,7121271962204766388372),(1580,11806479192865823432736),(1581,262474118076930293647676858374),(1582,27918237800),(1583,1387190602537803812),(1584,1013398437112578076),(1585,11363649248705133297709),(1586,16980385925),(1587,9445746397715132317841),(1588,1013398437112283152),(1589,11437260579116945760281),(1590,10847144917140509089798),(1591,1679508),(1592,8191075032088662097983),(1593,11806208975237504303121),(1594,596758434119240263244606505128),(1595,1153045214564450461),(1596,14093884498192558989367),(1597,7261830578286269596025549368918022),(1598,1153045214563803169),(1599,127558718234757),(1600,11437553313092724842521),(1601,123708817047700),(1602,15100780692),(1603,711647912471830561),(1604,1396180210076278806),(1605,11806353092075787255839),(1606,9445881507354093281437),(1607,115457101755155196991250463),(1608,1139543212782297220),(1609,981897982155882520),(1610,11363757332347545362452),(1611,11364077118707749789746),(1612,11363865449525263376434),(1613,70124818773587398310961287),(1614,93091568047714663261249556),(1615,93091900318791571029073940),(1616,72846340790319256964374663),(1617,14698111124),(1618,131956831232073),(1619,4280113025852893331464),(1620,14905541226988472623148),(1621,8621046651157975999391358970568708),(1622,111225344864159680141066285),(1623,9408979014204631015586),(1624,828750302635253896),(1625,7748766872050630666602952947974206),(1626,11806208975238779346961),(1627,37783211975992361860980765),(1628,93091568245876895357747245),(1629,1157557610485874752),(1630,11806208975238779363357),(1631,16980385813),(1632,20871807080),(1633,4828269243116819972885765104543256983550181382),(1634,945897415875457571913424764975),(1635,25233784885),(1636,8301863596116719902868),(1637,11806488200064943783967),(1638,77380144848943670346776751),(1639,1400689311288770622),(1640,77379554359468630516039833),(1641,1139543212245655772),(1642,8855148793948147605534),(1643,716156463525953590),(1644,7121204408760111628421),(1645,63145550647122476797166260155119796292),(1646,9297920205609078169724),(1647,1720444884026376243),(1648,14093884496541143916583),(1649,9445818456959310471328),(1650,77380661164101506740494489),(1651,633883637574105654933947916441),(1652,51181200588555842052574401777100816388),(1653,77380144848956864553672879),(1654,9445746396612265189471),(1655,93091568025196665124528169),(1656,89464680079540369936924708),(1657,77379554490089513927573649),(1658,1144040764491153513),(1659,131952670482535),(1660,9445872497403442348194),(1661,15436906601),(1662,131956831232072),(1663,77380144830941916288123055),(1664,77380144655278989490118816),(1665,1157564208629399648),(1666,8117414157133615865989),(1667,67103020796430335752716433),(1668,68009715161141307633746065),(1669,13577312602188096577573),(1670,10201260056),(1671,1245271),(1672,2576153250165031459983562205552660),(1673,11363716799951167463444),(1674,96725429056282854917668884),(1675,13577312605488510795849),(1676,981897982156251268),(1677,125908712800453),(1678,1139532215585505332),(1679,4828284217701690208544948085505247964228108292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2741924,get4 s2741924 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2741924 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fee38b870517f5 0x29e212ccc4504b1 0x2bca690c39b03ea 0x1a342b185db0912) (w 0x349605e86d09a47 0x1eea693c3190255 0x1eb2694c0cb01b2 0x34ae3d4801d0696)) (q (w 0x347a048c0910145 0x195c3d682ed0052 0x211c07986dd05be 0x3ec5b840a38e72) (w 0x1a8c26281be96e3 0xe5433a838d060e 0x2dc44e087ab0da2 0x101c56341bf85be))) (q (q (w 0x44226c01b089a 0x12ec13e84a3002e 0x131635b85090ac6 0x347e3e88abb0ff9) (w 0x1ff63fe8abb05d5 0x1b4255dc71d1775 0x2b1a5ddc0bd0186 0x2eec22d4d2d882e)) (q (w 0x217642e83da88b7 0x18fa5ddc5030969 0x170463a4d2f88f6 0x160e5f5858298eb) (w 0x2fae12782530785 0x34c6479834b1085 0xefe1278253077d 0x1c4436e8285175d)))) (q (q (q (w 0x74c3c58bd50f26 0x7ec16f865d0b42 0x1e4e0db84c48f17 0x347a258c40b0961) (w 0x347e2848a130a12 0x2b146664d338f86 0x4ca69ac36313a2 0x151431f8871053a)) (q (w 0x1312099c617187e 0x133c4ac4d37836a 0x75420785729a73 0x2744348440f8b72) (w 0x140c28986f28ae7 0x274269ec9d71a77 0x314a523c2d1148e 0x2fc3d64c538766))) (q (q (w 0x9f45f48a2c9a7f 0x133c4884be9899e 0x14240e28d389a83 0x14246198d2c838b) (w 0x350e0db89a69a5b 0x351628484611a1e 0x14c46a3cd1b158d 0x343c6a4c5090e6e)) (q (w 0x274c50e837a9a97 0xdee28489f9187a 0x2421fec50907f9 0x12ea048c44900e2) (w 0x186c6294c3d836e 0x186c26888088c37 0x20262848679187a 0x6b461f89d30bf5))))) (q (q (q (q (w 0x314e29d84bb0ab2 0x14246a18d4908c1 0x32966528cfc9a87 0x39267ecd431a1d) (w 0x1fc425640b18162 0x23ae14e88ea9a87 0x1a4425b833b1931 0x22841b38d3c9933)) (q (w 0x1186284846086cf 0x2eea6a4c50913ad 0x6dc5644b339666 0x1c440fd83ee9593) (w 0x24be266892e87df 0x35360e98b9507dd 0xb1612782c5005d 0xf4a1d1c3a31735))) (q (q (w 0xe8c1c38b9b853e 0x353e04a802e8747 0x19545ea82170439 0x8761c78b9a842f) (w 0x2e6e0528279005d 0x85a022c045043d 0x1f0c3c68b1f0c06 0x1f243d987c10f2a)) (q (w 0x28ae18c8a2a842f 0x2f560d9831907f1 0x932108c1fb0421 0x2eac58f424d8522) (w 0x87a6a8c7c90f66 0x10844e641d583aa 0x2e9c4ca44218c0a 0xb1604982c48c0b)))) (q (q (q (w 0x354e1a782a907a9 0x22026aac0750ed9 0x9626abc14f0296 0xa345fd4d598052) (w 0x1ae40a04bfb8d4a 0x3ce07982328283 0x8ce2e785d10a9d 0x23e22a7c3830e25)) (q (w 0x245a6adc9070b76 0x24426aec9190b3a 0x21426afc9170b6a 0x16a44884d618b6a) (w 0x346c2be4d639232 0x18ec13e847d1acb 0x17bc16886b90282 0x33e415f8cfe9acf))) (q (q (w 0x262c2d4895899ff 0x239c2d488de9ad3 0x35b62d488249ad7 0x35be48f85af122d) (w 0x289445f8d33122d 0x35c644f84c50f26 0x20644158d331035 0x227c5a5866b1ae2)) (q (w 0x35c63c98d409a67 0x237a6b9cb3f1a1d 0x133c47c4d75899e 0x4646698d329aef) (w 0x13344448d0f0a12 0x15ec3464d79925e 0x24bc6b98d789af7 0x35f626788c49af3)))))) (q (q (q (q (q (w 0x1adc3fa8d1f1009 0xabc50987d69a3f 0x19ac3e18d7d1a3e 0x5e435b85091696) (w 0x142466984c5036a 0x35e4444892f1a1e 0x332a68fc92f1ae6 0x26a44254a139426)) (q (w 0xff43e88825017e 0x244446f894d1a8a 0x1f0c28484bf099e 0x347c4828b4b0cd6) (w 0x352a3e8cd7d125e 0x2eac31449a99012 0x158c3e484890f66 0x180c32b81b70cd6))) (q (q (w 0x25644aa88df104a 0x26a42848905099e 0xdec5b6462989a2 0x27e447b85f718a6) (w 0x350247bc5091892 0x133c4a746298c52 0x347c3e886291353 0x1aec6a04629925e)) (q (w 0x17f2314c92f0c52 0x3504314892f0a12 0x348c19d8a568bfb 0x2562314c2b113f2) (w 0x1d343d986291aa2 0x195c33587cd0f92 0x23144aa88df0562 0x347c2848905099e)))) (q (q (q (w 0x24bc6b985fd125e 0x29dc41884008c53 0x17842ef84690b22 0x1f0410b87951382) (w 0x19542b286030cd6 0x25544a8894d12b2 0x347c48284cf118a 0x24bc31486ad0bfa)) (q (w 0x14f42998d648803 0x176c24481a10ab6 0x323c58f890d10da 0x1f043e489c10f66) (w 0x177e30182b10a12 0x195c3e8c9d311bd 0x256428485df0cd6 0x133c4628d0f12aa))) (q (q (w 0x241431486ad0802 0x17f44978d1f0b96 0x23dc40f44019352 0x17f64e588368bbf) (w 0x18a64978d711a1d 0x6dc1fe8461134d 0xff66a085090d76 0x343c4978629097e)) (q (w 0x23e420e890688c3 0x23de1a58cbc8c53 0x1c5c36880f317ed 0x21b2079c38315fe) (w 0x107643d887f083a 0x71635b81c517d1 0x3e45e287471425 0x6840e2886d0a52))))) (q (q (q (q (w 0x142435b84c502f2 0x30544aa49a7899e 0x1ce44e088470986 0x195c33587cd0f82) (w 0x2f1252bc38b099e 0x305257fc52901f2 0x2554260c4690982 0x2eae3e087951382)) (q (w 0xe2c26786550cd6 0x269c3c78959129a 0x269e267892f08c2 0x343a5e2c0e30f71) (w 0x142450949a7934e 0x1d3426281790d6e 0x253432a866b0f9a 0x13140d084cf10da))) (q (q (w 0x24bc0e28d0f08c2 0x14244e988f09427 0x24bc3c78d3897d3 0x167c3b64cbd9426) (w 0x2ba409381f30196 0x4242a8831b142e 0x1a5c20e86290342 0x1f043ca83810722)) (q (w 0x2eaa20ec6550cd6 0x195420e866b099e 0x1546267894c883b 0xab458f441d883a) (w 0x29dc211820303fa 0x1ecc23484211636 0x1f043e487951382 0x19ac1c783850c06)))) (q (q (q (w 0x20cc4178c45042a 0x270426042ad8caa 0x195415686510f2a 0x32f420e882b1066) (w 0x118420089a71426 0x24f2156ccfb125e 0x1344156441d98aa 0x34f45238b8c855b)) (q (w 0x171c6a4891512ee 0x187c4588d030bde 0x213c09988fc8843 0x25dc1b38d3d0cc6) (w 0x4ce2108d030bde 0x17ea211c50919a5 0x4cc347861704e2 0x108c4bb83671a7a))) (q (q (w 0x17bc6818421078a 0x33f2099c2e90b8e 0xfe2138c5df1012 0x22e4191846f16be) (w 0x9c44918837036e 0x233c099892f0a12 0x32bc4bb4367899a 0xa62210c8a1122a)) (q (w 0x27445998bbb1af6 0x30f439b846f0a92 0x22e41918b25036e 0x14241388923106e) (w 0x12fc46783670842 0x351a099c4cd0266 0x27e43568c5306f6 0x9c662485f90a12))))))) (q (q (q (q (q (q (w 0x24bc69c83c51a1e 0x4ce20082ad0266 0x244444c8a7110d9 0xe742008367899e) (w 0x207c35d8c2286f7 0x24bc099839d06f6 0x1aec0db831686f7 0x133c48888f91132)) (q (w 0xdec6878401062f 0x243c1b3437b925e 0x195c33587cd0e72 0x308a18bc401062e) (w 0x1aec4e08c150a52 0xc5c40f88330ca2 0xab4497842306f6 0x1db218bc1330cae))) (q (q (w 0x32c06c89c900e6 0xc6c4368cc90212 0x295c4aa88f9191e 0x1f044e08133099e) (w 0x108c32b83170cd6 0x343c20082ad125e 0x16a4211894a8267 0x133c3e84317994a)) (q (w 0x142426683170266 0x134468782ad125e 0x92e170824a8267 0x1e3a099c1331351) (w 0xcec49941c5838a 0x1ae159806a855b 0xace4b585b51295 0x133425f8d3307f9)))) (q (q (q (w 0xc5e4978d0f0232 0x2e406a86c51095 0x23144a688df1656 0x1f3436e8317099e) (w 0x24bc6878b4b0cd6 0x24bc34b81c4862f 0x130c5d48bfa838b 0x211c36b838b18c6)) (q (w 0x254446f895905be 0x161c0e284cf129a 0x1b744e082150266 0x19ac3e687c10e72) (w 0xc5e23083171696 0x133c1b3c66711f1 0x2cfc18b813306f7 0x14a44364317925e))) (q (q (w 0xc5c68743fd899e 0x96c12b8cf8862f 0x10b417b823e8803 0x185424e8597041a) (w 0x205c67c8cff184e 0xf42e28691167e 0x1adc28487630802 0x133c51c89f6807b)) (q (w 0x71451985290722 0x28d459580b91a82 0x13140bc81ad0342 0x343c5a58b4f0f26) (w 0xf418b88af125e 0x22bc4978133097e 0xf626883171196 0x2f520e2c0ad04b1))))) (q (q (q (q (w 0x2a8416588f90702 0x1a4464c836305be 0x158c28d8869095a 0x6dc39b8c3d12b2) (w 0x226428486bb0cbe 0x161c0518366841b 0x25644aa8911188a 0x1f044e0820d04e2)) (q (w 0x241433587cd0dba 0x142410388df0cae 0x343c01e892f0266 0x251442542f7899e) (w 0x83448882f70696 0x1f343e086dd1382 0x237c48286570cd6 0x142401e8133040e))) (q (q (w 0x274c2678d0f125e 0x81e49785091a1e 0x12b41b180790485 0x30f42b1846f10d2) (w 0x142435d8323036e 0x1fa44f38456841b 0x195c05182230f5a 0x354425834b06ce)) (q (w 0x9c44ac8b2b0172 0x1f444aa820d1222 0x343c62284cf12a2 0x108c10a85090b0e) (w 0xf42e18585125e 0x1c8201ec2070266 0x1a8a051c2b90d9e 0xbb2099c675072a)))) (q (q (q (w 0x1c0c0ec8713067a 0x318c32e82050e0e 0x29e44b8830701f6 0x3ee16f87390dba) (w 0x7664c684930465 0x240a102c34d1515 0x19aa103c9610cd2 0x19844b0420d8f8a)) (q (w 0x11c448d4223932a 0x7644a8423391d2 0x17442d58bb883b3 0xe4410242438ba6) (w 0xce456242058302 0x7d4506427187e6 0x1d84278825885ef 0x1c5212ccc450d96))) (q (q (w 0x13f425b43178262 0x14cc27e855a8673 0x108629e8a068803 0x10b629e847f0ab5) (w 0xfae38783eb043d 0x30aa22bc6bd1629 0x2b12230c39b03fe 0x2c4c4c989b306be)) (q (w 0x111413e84ac88d3 0x15740d28559087e 0xd2c499446f89fe 0x124e01e891288ff) (w 0x2cac275833502a1 0x13fc2ae869109fe 0xc646a1446f88de 0x130621f84451592)))))) (q (q (q (q (q (w 0x1a5204dc1890135 0x11ba1b8c5f506e2 0x130e35d846f8a5e 0x209c2c2c4d91291) (w 0xf40db84c30b2f 0x13fc26085628b3f 0x209c261889d0d76 0xf42cf84c30b0a)) (q (w 0x31940728b2a8983 0xf433485968987 0x15fc13a84948b3f 0x177e3e3889c8ba7) (w 0x17e646385b712b9 0x28ac14a81110a91 0x158c256815313a2 0x130435d855d0976))) (q (q (w 0x1fc456481b70cc6 0x177a0a9c59f0632 0x54e2848153007a 0xa5623c8017085d) (w 0x129456680170899 0x131443484ac889b 0x157425d852f089a 0x6dc35d8509177a)) (q (w 0x130629a8c66889b 0x152634186450d09 0x2a122cfc3591a7d 0x35522efc3510682) (w 0x307443687ff0202 0x310a2fdc12d024e 0x18a651686159a36 0x33ba341c31914fd)))) (q (q (q (w 0x13bc21c468586ae 0x1c1e2df876c89df 0x19aa38ac4d30ed9 0x1d2c4d68a2f1912) (w 0x27fc17d47638e8e 0x1f16174833b06a6 0x86a3e8cbc70e8d 0x19bc04c421b8696)) (q (w 0xd841fa47f18ce2 0x69c22b43618362 0x202601e88e088af 0x1a82458c34d079d) (w 0x22e6329866d139e 0x2272467c6651151 0x1db4467893d899e 0x263600c8015001e))) (q (q (w 0xd4c44389ff05fd 0x264e0e4833b069a 0x3c49ec93d0ed9 0x2f0a4d3c019002a) (w 0x1de429649f788b2 0x12f427685488ef3 0x7241908ade93f3 0x2836267876c940f)) (q (w 0x284e00a800f0032 0x15b6205856d13f1 0x1dfa4fcc5a91131 0x13b453e8a178cc2) (w 0x264c3d680b9096e 0x195c00a8019001e 0x2cac26988a09327 0x22d450e8d2b0172))))) (q (q (q (q (w 0x1db433487a91326 0x26c400a8019001e 0x19ac3e687c30dba 0x1e244c6865713f2) (w 0x5400780190ede 0x1424285837c931b 0x274c17f87151142 0x9444c6888701b6)) (q (w 0x3c00c825b0392 0x27bc3354251802a 0xb74335437d8b56 0xb760fd838b06fa) (w 0x1de21bec6ab1605 0x11cc50446ab8c1a 0x205c5098250931b 0x120c0a3817084a3))) (q (q (w 0x64264842f088a 0x5d20a3c25b002a 0x327c00e41718906 0x3c00c80b901aa) (w 0x134c44c425b802a 0x1e2422688a11327 0x540078019007a 0x51a4fcc251102e)) (q (w 0x5421784790d3e 0x27140cf85390996 0x94440b800f10be 0x264c45084bf0b0e) (w 0x39c1918126828f 0xc34183825b1106 0x19ac3e687390dba 0x6dc1ce88990b52)))) (q (q (q (w 0x205c4c988a1028e 0x22d432b82df04a2 0x11e4217414793f2 0x640a38a1684b7) (w 0x51e4d38015001e 0x51c3d487c71279 0x51e00a800f0032 0x1f1e443831f1499)) (q (w 0x7240a388b3110d 0xc1a0a3c251102e 0xe541c648179806 0x16445f9858e90bf) (w 0x1c94655872a9107 0x142c25e472b85be 0x22ce22f855c9143 0x1ee44c9c4d90ed9))) (q (q (w 0x27e627e855c934f 0x2a3c61a4a2b8a5e 0x28ce329866d0716 0x1e24467c147119d) (w 0x5400c800f1426 0x5400c800f1326 0x28e60858a3a9427 0x22e251dc6650f69)) (q (w 0x2f82523c5a30c06 0x324a526c2df069a 0x134c5164a57960e 0xe744358a390de6) (w 0x110c20486690f52 0x29c6509843d0892 0x269a53bc4d90f71 0x169c1084a7194e2)))))))) (q (q (q (q (q (q (q (w 0x1bcc26b8a5694ff 0x28ee2d18a3a94af 0x195c3de8ac714ad 0x39c2654a578cd6) (w 0x1a843268307151f 0x1f3439c86690f52 0x270460a851b0812 0x22e43b98a570f82)) (q (w 0x110c21e8a3b0c06 0x1ed45098449080e 0x28ee50b8a710cca 0x282252bc50b0969) (w 0x13c41a3835b198a 0x133c5df434789f2 0x112421e84431476 0x4a51dc76d1426))) (q (q (w 0x277a009c53d0342 0x60c51149df836e 0x111c3048be69447 0x32a43d3871a94e3) (w 0x2641ad867e9593 0x1a6433f4acd8e3a 0x2292155c35b0556 0x19b41678c11068e)) (q (w 0x27043e189b10bba 0xd1e3e487b30f82 0xd6e081810d0f11 0x1a6603980770f11) (w 0x2296358850b1919 0x1d3e637874f0971 0x2c4e48582df095d 0x28844d88aaf07b5)))) (q (q (q (w 0x6460c889d887b7 0xcde51089b1066d 0x2766157818307a9 0x1e543e489e50b25) (w 0x2a92384c7090e1e 0xac4678470f83f6 0x196c1a68a8693cb 0x22c615888b0955f)) (q (w 0xbaa58acd3912d1 0x1f0c1a68337154e 0x176219bc7cd0dba 0x2874595885b0172) (w 0x1f3436e8337133a 0x176626c8836866f 0x267258dc6651ad1 0x2c96329865717d2))) (q (q (w 0x14bc68d8c4316e5 0x2c943354b338a6a 0x1364269883712ee 0x359a58dcb1b12b2) (w 0x17644ac4b4f8b8e 0x13f4283829496bf 0x2c6a5b9c55d0ac2 0x242c5028a210f86)) (q (w 0x2e45af89cb0cd2 0x265c58049cb839a 0x4ec0f281e9024a 0x21fc47881a102ea) (w 0xd4c58d89b7066e 0x142c42d8b25039a 0x31bc14a8b2b133a 0x19946b486691216))))) (q (q (q (q (w 0x10a43bf80b70906 0x132c25b84fd1a36 0x12e401f888d1666 0x174c05243379396) (w 0xc8c18f807d07da 0x6dc09381250ac2 0x10a424183371246 0x132c3328d1b052a)) (q (w 0x31bc25b8b3309fa 0xfc446857b0e9e 0x2562052c9cb0972 0x2944bb833789a6) (w 0x120424284ca814b 0x256405285d88903 0x14542828010814b 0x176626c89588ba7))) (q (q (w 0xfc5e64b1b8bfa 0x2c6e0528b1b164b 0x262c33485651625 0x2e42058981039a) (w 0x33d458d80a5164a 0x9ba052c0a50cca 0x242a127c24f0c3a 0x272c25c461d8cd2)) (q (w 0x141c67140a5814a 0x2c4e26889689397 0x562052c0a51629 0x30dc0924159832a) (w 0xf5210cc0610432 0x346a58dc3530312 0x35442d4b258a82 0x2d7e28284b69667)))) (q (q (q (w 0xd2c42d8a1d1339 0x3544504b8d869a 0x2ea606784b69143 0x2eae132826305d5) (w 0xb7c0c380bf1511 0x31e423b86a09773 0x2f402489c104b2 0x2f8427c87470052)) (q (w 0x2f441e88aaf1512 0x2ee433682df149e 0x9661a9865b0716 0x31ca4dfc389137d) (w 0x146c5fe4aaf8306 0x2eee2dd88de9773 0x139423d845f165d 0x13dc4ff84b6977b))) (q (q (w 0x104c6414bc789da 0x2fa612d84ca97ab 0x2cba530c39114c1 0x6d454e4bf38a0e) (w 0x43c08287bc953b 0x1e063c0855297f7 0x19da601c19f11b1 0x2cba611c7390f2e)) (q (w 0x11bc572850f19c6 0x12742518b2e9857 0x22ac280855c9887 0x14e40cd850195ca) (w 0x158c2978c429157 0x2b945f94c538aba 0x2fce62984fd18a6 0x19f2629c5dd042d)))))) (q (q (q (q (q (w 0xe5c566809909f6 0x1cf43bc8777073e 0x235a33ec66d0872 0x11cc49c873d8cd2) (w 0x28e419383f08eef 0x24e41f58419053a 0xcec33488d703f6 0x176c4318681034e)) (q (w 0x19f4533852509be 0x152c47488db0eee 0x194c22887c911c2 0x16ac45c83810cda) (w 0x2be43ca87c31362 0x22ec58687c11382 0x23b449f88e71aea 0xfae26c88de864f))) (q (q (w 0x23bc226867d9036 0xc9e6ba88e1064e 0x1af45f981b70cf9 0x35d447083270eef) (w 0x22ec1f0873c864f 0xe7439e4c6391ce 0x69c40d886318c6 0x1ce435e8bf3036e)) (q (w 0x35d4470866b0f9a 0x22ec2d583271696 0x54c46b4c6391ce 0x314c3ca88ef05e6) (w 0x318c476866b0f82 0x16ac19388e51696 0x30b2193c8e71176 0x19542f08b1f04c6)))) (q (q (q (w 0x314e17282f68bc3 0x339a61fcc3f0ac1 0x1f8a55bc1ab156e 0x308e35087e91846) (w 0xb0e16189d11605 0x2fca631cd7511c1 0x134c5f9c8e3144a 0x206c63183c511be)) (q (w 0x60c4114c6787d6 0x323626988de9907 0x318c4558c8f91c6 0x2c6c4208c8310c6) (w 0x194c33587cd0e9a 0x324e0c487d69157 0x19f264cc8411642 0x323c29b8501035a))) (q (q (w 0x23c464c8d7511c2 0x2364329829d1156 0x5244ff450198ce 0x185630a8b2e9157) (w 0x23b2633c6651ad5 0xd4c46c4bbb9776 0x12dc47189ff0eee 0x19fc16784ed178e)) (q (w 0x271c33686530bb6 0x319c106861f0ad2 0x187c2b489c70ca6 0x326626988e28eef) (w 0x88403687f5094e 0x7ec0e6824f0e12 0x106446b857f092a 0x239c63384cb0cd2))))) (q (q (q (q (w 0x23c43bb88bb0cca 0x237c20a8bfb0cc2 0x1c262978c8e849f 0x206a127cd1b049e) (w 0x93e46f824f09b2 0x132a64fc66111e1 0x1254137847b052a 0x2fec3bb84810afe)) (q (w 0x111464f83eb1036 0x104c20a8665049e 0x8c411789e2849f 0xb3a137c57f0c7a) (w 0x271c32983eb841a 0x12dc276826f0bb6 0x230423c87bd0196 0x187c2b48c670902))) (q (q (w 0x132c127866111e2 0x1fd2137c41517f6 0x8fc16986310a02 0x187c2b489c70af6) (w 0x225c32988ee8a03 0x4fc19a88630d26 0x4a425989ff09d6 0xb44613822f11b2)) (q (w 0x326209fc887053a 0xd4c65a422f8846 0xce405389ff0fea 0x15c09f863b0d82) (w 0x132c45c860100e6 0x23c44778b6b0a36 0x146c2bf8bfd18ce 0xf1468d838b18f2)))) (q (q (q (w 0x27043e6874d0cf2 0x319c329866b0f82 0x10545fd866111e2 0x8bc477413f849e) (w 0x19a446b88df027e 0x2ff402c8c9a827f 0x15044d188628967 0x1f044e084b30a36)) (q (w 0x359c47786530cd6 0x319c09f88d905a2 0x235c68d866111e2 0x10541278bfb0cd2) (w 0x12ce2978c98827f 0x2ff402c80730a01 0x319c68d813f0966 0x93c20a8bfb11be))) (q (q (w 0x93e29a8c98827f 0x4fe46f813f04de 0x206c4718c6517f5 0x202426c84d30996) (w 0x34745de847911be 0x13f46218bba84df 0x12cc26688e28967 0x2382259cc6711c2)) (q (w 0x140646f84cf0cca 0x18c63298b21136d 0x23c41ce893f1171 0x28e433088d710c6) (w 0x133c40d88e10cd2 0x310c23c88df09b2 0x23bc22f84fd165e 0x238c28084b304de))))))) (q (q (q (q (q (q (w 0xe2c350426f991a 0x140615a8c828967 0x32ca3bbca1d0cf9 0x206e30187951382) (w 0x19ac37b864713d9 0x10641c5881b0f82 0x2fec33484cb11ae 0x2cc47884c30c06)) (q (w 0x168c29785ad0cc2 0x12dc3bb84a91012 0x10fc222826f1866 0x3414590443f8c3e) (w 0x194c60244a98676 0x16b64e78c148987 0x210446c8599136d 0x143c19d8d350c72))) (q (q (w 0x334c581826f0a22 0x221c1ce86a50c02 0x225a3bbc8ef0bde 0x18fc4208599053a) (w 0x334c13785110c72 0x23641c886a50c02 0x17bc3bb88d702a6 0x684615477791de)) (q (w 0x2fda443c8ef1012 0x1ae416148e1973e 0x271e20c858e8587 0x313a4dcc9b90965) (w 0xab434a49cf8876 0x236459781790be6 0x143c2378c2b10c6 0x238c4a98887089a)))) (q (q (q (w 0x239446f85b5191a 0x187c33c8b4b1012 0x23c43308808855b 0x9e404142ad855a) (w 0x1584137855c8107 0xc8c1f68b0084df 0x2364512812704de 0x21040a2863104a6)) (q (w 0x2cac25b88ef0a16 0x152c3de80cb016e 0x36457543ed82be 0x236459084c28a1f) (w 0x49c137817507ba 0x4dc0d088ef09da 0x2dc4318b2b096e 0x143c3de83ed0196))) (q (q (w 0x96c21d84450906 0x319c2658665085e 0x2fea12dc66911ae 0x2bba12dc25b0a1e) (w 0xe745b543ed81b2 0x1ef40658bcc8d2b 0x1854597850707da 0x96e12d85350a5e)) (q (w 0x172416e832711b1 0x239c30a88d71696 0x2c2c45d86690a6a 0x1cc02a805d0cca) (w 0x327c633825b021e 0x210212dcc8d11c6 0x70447242dd8c62 0x12a416d80a90cfe))))) (q (q (q (q (w 0x4b4192850b00fe 0x36426988e3036a 0x19ac3e189b1078a 0x1fe46b82dd0ca6) (w 0x5b40b384e30269 0x1c6c37a86d1010e 0x60c04f892b06a2 0xb740a4807f0fea)) (q (w 0xc1c32682e505ce 0x19ac3e687390df2 0x23a446d83890ec6 0x1fe32988d7003e) (w 0xc2c0fd866511cd 0x319c33587cd0e72 0x2892043c65311ae 0x1ad4137409f89a6))) (q (q (w 0xe744788c990a6e 0x27c09686ef010e 0x1fc46c88d701b2 0x444085886318ce) (w 0x1fe12d80e717f6 0x1fc4778c651931 0x346a03fc8df17f6 0x34745a584b50e12)) (q (w 0x4fa043c65311de 0x7ec49f88bb0b8e 0x191c63385930b1e 0x4d65a5866511ce) (w 0x237c5a58cd31931 0x218a09fc65311de 0x23641c0839d1422 0x23b449f86f70d42)))) (q (q (q (w 0x1e643e087e5027e 0x106402b81350f2a 0x21c33484cb11ae 0x12dc25a80cb0f7a) (w 0x23c403f8d1d1866 0x194c47786450cc2 0x300a043c66511ce 0x218c0ba87c90dee)) (q (w 0x1f943508381073a 0x1064241858f0f32 0x23b449f824f0996 0x142464c413591ce) (w 0x194c47788df027e 0x21c33488d7026a 0x1914323866511be 0x1fc633866111e2))) (q (q (w 0x1ddc5f88c06810f 0x254c6328509158e 0x26844778c8d11c6 0x187c04387c11382) (w 0x235c33088f1073a 0x236437783b0826b 0x218c29c8c8e827f 0x21c335851b026a)) (q (w 0x15c638416798ce 0x32c32787bd060a 0x7ec092859301b2 0x106446c813f033e) (w 0x62414e87ce82db 0xd4c471892b079e 0x19ac3e6874d0f3e 0x21044ff8a1a8383)))))) (q (q (q (q (q (w 0x146202bc0570382 0x12dc65181370342 0x32c05b812518de 0x6545908bd08383) (w 0x30cc09284ed02f2 0x15c0e087bd01b2 0x15e1c586790cda 0x70646f8b2b1931)) (q (w 0x1ef4460822f0559 0x237c0e080d90196 0x96c0b6805711de 0x1e543e6873911ae) (w 0x23c4043866b0f82 0x239c2658c670cc2 0x15e03f81670cca 0x238c46c86bd17e5))) (q (q (w 0x5b606a8a3682cf 0x23bc19d895315e9 0x5b442082dd136e 0x4d429088e302ce) (w 0x235c335805710c6 0x23c4633807f04b6 0x15e30f80870cc2 0xc64095809f11bd)) (q (w 0x27e03f825b11b2 0x1cf202bc66900ad 0x1fc12d816d05ba 0x14845b5413598ce) (w 0x319c1c8813511c6 0x9ba09ac66111e2 0x323447185390342 0xf1435f813510c6)))) (q (q (q (w 0x4d633c80570cc2 0x24fc1088bb31271 0x96c09f866511ce 0x235c02b88ed00fe) (w 0x27c33587c10f2a 0x19844788087026a 0x199449f413f98ce 0x4fc431839d1172)) (q (w 0x319c09a809f11ae 0x27e02b866111e2 0x237c46c844d1931 0xa5209ac09f11de) (w 0x156c473845d087e 0x28e429c81a10cca 0x2c6209fcac70a12 0x19444e0881b1766))) (q (q (w 0x199443188e70722 0x4d464688e3027e 0x15c476809f11de 0x1fc33088f1010e) (w 0x2d5425b405798ce 0x15e02b867c80ff 0x3ba043c6bd1395 0x6bc2ad409f8ca6)) (q (w 0x1e344d8883a81df 0x4fe08583b0826b 0x196c215864d0d09 0x1f0c4d887cd0dba) (w 0x706012841082cf 0x258a108c03d12ad 0x258a117c3910712 0x19243228895157e))))) (q (q (q (q (w 0x26b44e08a2f0cd6 0xf4a127c7470e96 0x234c158824f045e 0xbfa117c03d1332) (w 0x28ec3c2425b819e 0xab6687858484df 0x1a4a16ecd0f104d 0x60c43843278a26)) (q (w 0x133c4ab43ed9006 0x2472254c967087f 0x1cec3898403080a 0x116413386110f4a) (w 0x11dc26f82870c4e 0x19ac53e84711376 0x1f6c35186a1079e 0x1b744e087490f86))) (q (q (w 0x194c33c87251442 0x29aa201c34d0cda 0xa1c312847709be 0x1d341e786a30d42) (w 0x26ec3e089c10f9a 0x19b423884590cf2 0x26c4329834d14fa 0x36422144058f86)) (q (w 0x141c3b344e38196 0x33c5e245c989fa 0x18560d084008c23 0x19343228cc114bd) (w 0x19ac618830a8c4b 0x29a2313c653073a 0x130c33f8c1908b2 0x1a0426f866d0ca6)))) (q (q (q (w 0x26c43e6874d0cda 0x19ac3e089c10f86 0x22e45b584770ca6 0x54330893c8ca3) (w 0x3e4c28019001e 0xc2208dc11b07a1 0x19fa33ec30718da 0x99e1a883cf04ce)) (q (w 0xd4c1e789d514f9 0x42469346ef8716 0x1c2667b8a008deb 0x186a392c5091a75) (w 0x4441ad461b8d6a 0xab608c82ac86b7 0x3422308c0db0c21 0x196c536473b834a))) (q (q (w 0x1bd60cf86f48e7b 0x1a122b9c6b90ae5 0x174455d46858cb6 0x11e16f80468ec7) (w 0x11a23b3c6b91a69 0x19641ed44698d7a 0x1dde2d08d4c87b7 0x8121f7c5a107dd)) (q (w 0x16bc1a342058cb6 0x23ec61a8912868f 0x16a44c4478592d2 0x16744bf47a592ae) (w 0x16a448047bd9312 0x173c11947cf91f2 0x2c442d48a2c8467 0x212c2d488528fcb))))))))) (q (q (q (q (q (q (q (q (w 0x2026008826e8feb 0x21064ab85bf11a5 0x26456684fb059d 0x1dd421c866d0ca6) (w 0xb4446544fb8e3e 0x1ac4521471f915e 0x218e33487a88eeb 0x221e4b5888512d9)) (q (w 0x22ee33784df0d01 0x87a465c66d1561 0x43c3dd48d79732 0xcb418348d9820a) (w 0x84257432f865e 0x29d4110872b004a 0x159416f81fb00de 0x141c516402183a6))) (q (q (w 0x1adc57d402589fa 0x156c24e86be895f 0x2d4c259472b8976 0x12da46dc1870716) (w 0x62463948df819a 0x14e44598ae291c7 0x20b426c894e9167 0x11d45f348e5943a)) (q (w 0x140c3f2447588e6 0x18ec23e89d70a26 0x16642f781410d72 0x329444482d119f6) (w 0xa2414885948283 0x272c2748b048523 0x68435881730a8a 0x2c3c17741738a7e)))) (q (q (q (w 0x27e2274c2df060e 0x117c2b045338a66 0x6d460d445f8aba 0x1f961ff8b268a8b) (w 0x1f0439c87951355 0x13644ab48e78f9a 0x23b61478cdc91d3 0x10de3358a31086d)) (q (w 0xfe2477c4d312ad 0x3ca478c2d10646 0x74436a40f397ea 0x24f619d892a923b) (w 0x281249fc0330f6d 0x116e32b8a7508b6 0x254e03a80710ee5 0x258e08781050ee5))) (q (q (w 0xf0439d49858952 0x2f54582813b058a 0x2f3c3ba8401016e 0xc7c18a84a712a6) (w 0x267209dc1a1024a 0x5ce1c0838b02e6 0x255c267866512cd 0xf063868b171312)) (q (w 0x214050849712ad 0xe2c4ce853f02ea 0x1d2c0c488e30702 0x266415883c10dc6) (w 0x494030831f1242 0xc8446980db0342 0x2162042c1190e5a 0xbfa042c08516d2))))) (q (q (q (q (w 0xf3c1dc833b03d2 0x1cec2b083810d7e 0x4f468d849f0a7a 0x254c5e78be3016e) (w 0xf043a58085101a 0x1cb445a89990562 0x234c18f89210232 0x68409280610642)) (q (w 0x142c5d4408581b6 0x68409289530276 0x321442c413b81b6 0xabc1e0874b11c6) (w 0x5cc030813b101a 0x248408c872d024a 0x36c19088d3063e 0x133c4b3413b8342))) (q (q (w 0x4ee4ab813b0216 0x4ec042810b0951 0x4ee27e89d2810b 0xb5a09ec50713a5) (w 0x15dc2ff4173852e 0x12e40b9863f0c82 0x185c60b86a9077e 0x5ce24e86b10a76)) (q (w 0x19ac32486470f35 0x330214bc1fb13de 0x39c4b1830b0fca 0x267414b84190996) (w 0x262433082d783f6 0x10fc4b386650a6a 0x234c420887d0712 0xc7c19080851242)))) (q (q (q (w 0x2c1406d81190e5a 0x2164ba813b027a 0x8bc1dcc66112cd 0x2c1406d830302e6) (w 0x2484420813b027a 0x198c484417382be 0x248442c817d02e6 0x5ce4ba89d30a16)) (q (w 0x36c0d0893f024d 0x30fa117c08512ea 0x5cc0db86b51532 0x2c1406d88b50a76) (w 0x2144ba813b027a 0x261209ec22f10fa 0x21406d81270066 0x242416b898882e7))) (q (q (w 0x93c4b386690cca 0x24844068391155e 0x5cc0db81b50aaa 0x234c420813d133a) (w 0x21f44e9897501b6 0x1ef4499413d845e 0x5ce49088dd164e 0x6dc0b986611339)) (q (w 0x1514406817b0cca 0xcec21f896710b2 0x5cc476812c82e7 0x8bc43e813d05f6) (w 0x25d44e9850b010a 0x1f5a042c8ef01b6 0x2aba09ec33b02f2 0x5ce1c4866b1462)))))) (q (q (q (q (q (w 0x19542ce85650f21 0x93e1ce8b7e845f 0x1e342f486c3013d 0xad458d42d79362) (w 0x15e02b8c62877f 0x7de30381f70b21 0x2a32018c0310971 0x13b426143c18716)) (q (w 0x151635988f08803 0xc2a2aac6b319c9 0x7ec2d589ef1796 0x17a63e687390716) (w 0x3ba303c0530425 0xde433f40ef8a16 0x10ba1bcc48d0bc6 0x5c65e0810b02e2))) (q (q (w 0x235a241c4830c69 0x185e0fa87390e22 0x1a3a31ac53b15c1 0xc7c3f746418ece) (w 0xd643d6468f80ae 0x1b8e29889de8d53 0x163a396c98f00ad 0xdb402b476788e6)) (q (w 0x115622a8a9086db 0x14ee298853b177d 0x158427e849d177d 0x308a3bac9cb0aba) (w 0x18961c581fb0c4a 0x30823c8c8e91069 0x1f04220479b8b82 0x71e0fd81c70f2a)))) (q (q (q (w 0xc923dec6b7147d 0x1f96092812700f2 0x3144b8838704a9 0x77438086ff0dd2) (w 0x141409c40c58052 0x95601e89488273 0x1f0c282c5bb0cd5 0x1ba648889210ca6)) (q (w 0x1bfe26786691225 0xd644228c6102b9 0x119c2ee883b0676 0x2f5425e89170816) (w 0x26c43c68b2b1242 0x119e28389d300ae 0x248456384650d25 0x2204422833b06b2))) (q (q (w 0x274c05c80d500ae 0x1bfc479850708ce 0x136440f84d3122a 0x1c8415b44678b76) (w 0x125c21a86cf1272 0x176c58f8d170506 0x1a4c39c87950f66 0x1f043e485090c06)) (q (w 0xd0c49089230f9a 0x1984282833b06aa 0x211432b888106b2 0x2e406d80d500ae) (w 0x246437f88f31236 0x245426789130cca 0x16ec26c881f09a6 0x2db428d88c0856f))))) (q (q (q (q (w 0x1984491833915f2 0x2dca21acb2b1242 0xe7426588670342 0x1afc5b684ab0a6a) (w 0x41433083391246 0x1f044e0843504de 0x2cac49086530a0a 0x23cc30f8467056e)) (q (w 0x244c33289190dfe 0x207c2698915099e 0x6840b842b789b2 0xe7428d88671472) (w 0x24642558af90702 0xce433089228673 0x194c28287c11382 0xadc06c8c651242))) (q (q (w 0x244c37f88f30cca 0x207c2698915099e 0x195c02b42b789b2 0x1f0c3748505167e) (w 0x134c40f8915056e 0x48401942b789b2 0x4861738c528067 0x9ba19cc10104dd)) (q (w 0x2202066c0df019a 0xa0c149443586b2 0xe6c145860f03fe 0x7fc5b782928507) (w 0x7fe1cd828b0c1e 0x12f2145c1b118ed 0xa4e276867b0962 0x26f418482890e51)))) (q (q (q (w 0x83404f428985be 0x119e32b8359041b 0x1460298051061d 0x272c029c1b71a1d) (w 0x12c64aa89490d7a 0x2522029c0531291 0x12540bb45059a1e 0xa84050417795da)) (q (w 0x1cc462888f0112 0x18405c80cb0eda 0x3dc574812b0f62 0x12240bd808b01ce) (w 0x1b9454e85630ffe 0x13b427c86f90dba 0x14a44d089c30fd2 0xebc130886d12b2))) (q (q (w 0x24941c083a5075a 0x54c4ab865312a2 0x1a0c42585b100ae 0x226418c89a50676) (w 0x18cc0bb40898d7a 0x22642d885630c6e 0xc641fc82cd11e2 0x199c44440a18d7a)) (q (w 0x1a043ec8a2f0cd6 0x256433680a109da 0xcec044866311e2 0x14c2828319134a) (w 0x255435e89490962 0x54c4ab86531132 0x32c3d840538cd2 0x1cf450440898206))))))) (q (q (q (q (q (q (w 0x3de5c980568143 0x27c0bbc26b05d5 0x135c412417b86ae 0xe5c1cf8a088543) (w 0xebe0428834859b 0x256a24ac4d112b5 0xf44ae44b1807a 0x1c4c3a183a08a0b)) (q (w 0x16e02d81748743 0xa4a294c64d08e1 0x1e344498a550172 0xd4438e429383a6) (w 0x14a629482ee8b63 0x18ce0e98a210ff9 0xf6e31984ed07b5 0x1042319ca1d1099))) (q (q (w 0x1e344d8857508aa 0x1e344d888b68c6f 0x344233dc5dd0cb2 0x174c61946e98302) (w 0x17fe13d85fe8ba7 0x19643c689b119b5 0x174c5e646ff8bba 0x1c861a68c948ba7)) (q (w 0x3ea19cc339024d 0x2acc05047298502 0xc1c090830a8143 0xf7a090c303001a) (w 0x21742f543df85be 0x29ac3d08247053e 0x137c22c84770e7e 0x213a14fcc790d42)))) (q (q (q (w 0x7f411b45eb943a 0x182c30486c31412 0x1a94322864b0ce6 0xc0c00681330d46) (w 0x8de2848b0883fb 0x29f44dd829f08e1 0x19b41ef87db0fd2 0xd3416f8303001a)) (q (w 0xbec02b429f8cb6 0x1b0e0858b8685f7 0x1cf65378b29143d 0x177409a856d0cf5) (w 0xe2c14f41359362 0x304c44d8338853f 0x36c02b4339833a 0xa7e33c829e8adb))) (q (q (w 0x1d0e45f8bed11a5 0x1e8648983531099 0x1fe23fec0171011 0x6c3fe406b80d6) (w 0x1ff633987788ff3 0x202a399c7330965 0x38402b4235846a 0x2026304809881c3)) (q (w 0x1fe2405c33d18b5 0x213241dc5030a26 0x1ccc423484189ee 0xe2452647338cda) (w 0xd5c65c867e90bb 0x52c17748998cb6 0x196c16f825914fa 0x2da402b48b586a6))))) (q (q (q (q (w 0x235e28588de916f 0x237616f838b1511 0x22e246fc1fb13c9 0xdac02b47098e12) (w 0x23b668d84b486d7 0x231249fcaf100ad 0x42c62b495389a6 0xee01d805692c7)) (q (w 0x231433084cf118d 0x136440c498591aa 0x26ae4f88056931f 0x270e63589e70b3d) (w 0x261446686030e11 0x1994444470991a2 0x1ce44e089b893ab 0x26e61c587cd0f82))) (q (q (w 0x15c4648b3f1031 0x195c26984d911a6 0x2314444866b0ca6 0x22fc3a189b69033) (w 0x275e41f88d30ca6 0xe7438486bd15c9 0x234c4eb8985036e 0xf743a184c28e13)) (q (w 0x5c45b9812711aa 0x68451c810b0cc2 0x13b4285870910c2 0x234c4ea8535096e) (w 0x172425b41719656 0x172649b817182e2 0xbbc51087c31031 0x196c16f883f06b2)))) (q (q (q (w 0x5c405c82f501aa 0xbd625187bc82e3 0x12ba36cc65b0db1 0x2e2c31647098be6) (w 0xf44c8462d8c16 0xdc635c83708e87 0x2c7a18fc31f00ad 0x2fc68a426b84d6)) (q (w 0x321442647bd830e 0x138c595481986b2 0x205402b40138026 0x2004604818901b6) (w 0x2efa06dc4a508ba 0x137442680db0026 0x146c284855b113a 0x13144b282b10b7a))) (q (q (w 0x148c292886f0342 0x4e29189130fce 0x1cac21683dd024d 0x117401c8bbf138a) (w 0x22840ae855b0aba 0x21bc0d080d50a16 0x36e50a80568073 0xe442687a106b2)) (q (w 0x252201cc9670676 0x1176335842d8b7e 0xe445d87d9145e 0x146c26e89670ca6) (w 0xe629185250d2e 0xe428487370025 0xd4c5b640138a36 0x15a01cc3bb160a)))))) (q (q (q (q (q (w 0xbe402b41df83be 0xbf617e805685f3 0x15a1afc35f00ad 0xbfc02b436986d2) (w 0xc06180805685ff 0x15a072c2e901c9 0x32402b40dd81ba 0x33e06780568193)) (q (w 0x15a06bc0d700ad 0xc7402b40e381c6 0xc861908056863b 0x15a0f1c1e300ad) (w 0xc5402b43138626 0xdfe174837e862b 0x15a1b2c36500ad 0x7a402b41e583ca))) (q (q (w 0x7ae0f5805683d3 0x7b2192c2e90649 0xba40f841ed85d2 0xdd61ba805683e3) (w 0x15a1ddc9d300ad 0x27cc02b44a5960e 0x1cde50f805689c7 0x15a3ecc2e91661)) (q (w 0x2e0c02b493796c2 0x26465e78056930b 0x15a4e9ca9900ad 0x1fbc02b4037806e) (w 0x275e50780568fdf 0x15a3fdc7fb00ad 0x2b7c02b49df967e 0x926124805693cb)))) (q (q (q (w 0x15a114c22900ad 0xa3c02b489b9136 0x228e4518056851f 0x15a4f3cc1f00ad) (w 0x2b5c02b497b92f6 0xdde1bb805693db 0x31d22c1c58300ad 0x1f1402b49ef85d2)) (q (w 0x27c663f80568f8b 0x15a234c46900ad 0xba405849f3940e 0x215642a80568163) (w 0x15a4fccbe300ad 0xba411949ff9416 0x184630880568467 0x15a318c2e90c61))) (q (q (w 0x21402b413b8276 0x280654f8056810b 0x1f921d7c3af00ad 0x96c02b42e985d2) (w 0xce019805684b7 0x15a3cdc79b00ad 0xce402b473d8e7a 0xce62dd894880af)) (q (w 0x2daa3f2c0f910b9 0x197c4af485d8b56 0xa8e1518064940f 0xb3629585250599) (w 0x1a844d084770ef1 0x27045384a0b8cda 0x283e3e487b30f82 0x48e1fc88eb0245))))) (q (q (q (q (w 0x3f41c983990e35 0x2600486d10dda 0x16a41c9c66712bd 0x1ec406586988ddb) (w 0x116404580e70256 0x26c4400809f0d02 0x1fa43f080a90df2 0xe944d0826104f2)) (q (w 0x115c478886f0702 0x2134329892912c2 0x269419d851b0d06 0x25a4336889d0632) (w 0x21c35e87750a76 0x22e0a98967036e 0x1b44af82ab15a9 0x13e4195880113de))) (q (q (w 0x2f9c56282d509e2 0x27041fc868112ba 0xe0438889b107b6 0x1f343e187c10bb6) (w 0x231c335846716d6 0xcec4b4866d0116 0x2694426851b0a76 0xc6434180870eea)) (q (w 0x227426c8827036e 0x259c32986bd1252 0x259402986ed02a6 0x27b40db85968117) (w 0x22e4b2889d0116 0x3a2054cc2512b5 0x7944ae40e990be 0x9e62de85af118e)))) (q (q (q (w 0xaae04586030725 0x256a1d2c0d516bd 0x2e2c56742ab8556 0x30443158a67065a) (w 0x1ecc3e189b1041a 0x27045f388b90f92 0x194c33584510f82 0xe7c27d432d8cda)) (q (w 0x1e2222bc779072e 0x5d457480cb009e 0xc6408486f51992 0x14942958456809f) (w 0x146c027886f08af 0x22e45f384510702 0x1f044d889c10556 0x2584336866b0f86))) (q (q (w 0x22c1e28a271252 0x256c0a989670ca6 0x36466c8905009f 0x22c30f866312d2) (w 0xaae4ad83c5144e 0x1a6446385bd009d 0xd6c3d8812b0196 0x22c33189690556)) (q (w 0xf14513831912b6 0x4ec2d284b6809f 0x7740fc82a28117 0x1cfc21c87010daa) (w 0x2f433785e30fe2 0x21345a886810a92 0x259c35d82368547 0xf14513895d026a)))))))) (q (q (q (q (q (q (q (w 0x1f0c44080b90c3e 0x13c32b88fb0cd6 0x142c15142ab8a96 0xb7c494896109da) (w 0x259c25b80291362 0x2f543fc846b1656 0x1b7417682ab0ad2 0x2e43e687c30e22)) (q (w 0xb7c44086570cd6 0x152c413804f11f6 0xb045cd42a38c3e 0x1f468d849f012e) (w 0x264412489f90a0e 0x321401987890776 0x1cb44538127183a 0xa8c2b6831f127e))) (q (q (w 0x152c1e28a27113a 0x13f404542a3904e 0x209c02788fb0546 0x195c23f408b8a96) (w 0xc042768c288547 0xcec33d4037806e 0x51201bc5dd006e 0xd042d842ab89ce)) (q (w 0xbdc03286d08583 0x11fe06c872680cb 0x196c51089b10a51 0x14a633082ac89f7) (w 0x177419645a592b2 0x18ae0d38ab88b63 0x2204337c3591071 0x2974340467b845a)))) (q (q (q (w 0x1f0a341c66d137a 0x2fc1ac866b0db2 0x1bb62128b628db3 0x1dc237ac66d0e5d) (w 0x13c435546c98d92 0x1aae26188b916d6 0xd4c35584f90985 0xc143278b628d57)) (q (w 0x1f343e087390f2a 0x1cbe0fd86268e03 0x12bc6328c91158d 0x1dc63348908895f) (w 0x19a424947b192ce 0x10cc68c47f182a6 0x274435d846f0976 0x2b1c2848c65034e))) (q (q (w 0x23ec432888b11e6 0x19a447e47f18fe2 0x1ec43f8895b10bf 0xf44ab84cf0fe3) (w 0x133c02947f18fe2 0xe7c1cd87f09117 0x244213fc27f071e 0x16345f2439f89b2)) (q (w 0x6d444d458d8832 0x1c060fd87008fe3 0x1e541c08c0b1271 0x1cf2475c7c10e02) (w 0x3d4184473d863e 0x2d6c11e41f983f2 0x195c22e48f1848a 0x14ac3b1445d918e))))) (q (q (q (q (w 0x330c1a48c5a920b 0x2f82125c6dd0496 0x256a4d2c2df0696 0x22744bd89ef9492) (w 0x8a434c88a692f7 0x8a618f856d0492 0x4ec5ea861b177d 0x227439689ef0ada)) (q (w 0x289a30dc56d12f6 0x36c489497b89a6 0x27e627683ba81b7 0x231c32985bf14a5) (w 0x27e44a489690cda 0x259c19d861b0452 0x36e48980db06da 0x8a632b839d0d05))) (q (q (w 0x2594341c5bb0115 0x25a429d86b50eea 0x39c4e283590452 0x49c47d884d12ce) (w 0x289c0278c850a12 0x252408c891312b6 0x36c25b84ed18de 0xc2114c3ff1492)) (q (w 0x1e640694031806a 0x1f7a01ac7351846 0x2cb23bac99f13fa 0xe2443749f989da) (w 0x28464e2812693fb 0x252250acb1d15d1 0xac0234a1b80da 0x11e16f8baf110a)))) (q (q (q (w 0xc32442c0db12b9 0x224a01ac1fb006a 0x1f0c2ee80371082 0x2574357844112ce) (w 0x265c0f4827907f6 0x25944ad81cd03be 0x22743f789d310aa 0x26f201bc3a9001e)) (q (w 0x7a63e687391262 0xce4335427988ba 0x9e42aa896503d2 0x9e632b8381113a) (w 0xea61a286710e31 0x2d3213cc279006d 0x4c41d441c38386 0x74465782f712ce))) (q (q (w 0x7d4078845b169a 0x1b7453c89bd03f2 0x11743e68a2f0e72 0x24a444e8961118e) (w 0x21bc00782610702 0x256a098c2df076a 0x2d0c130ca490d6a 0xdc13c884d0262)) (q (w 0x7844ae4037913a 0x22042cc85af048a 0x259c359835912ca 0x2dec5a182c70d32) (w 0x16ac5034279913a 0x70c17842f7918e 0x1f341ac86dd12ce 0x9e417b866b1102)))))) (q (q (q (q (q (w 0x32c32b82df109a 0x2e4007856d01aa 0x4c44264037806e 0xecc01b872d06de) (w 0x912098c00f113a 0x32c44086990b32 0x184c4b241c38172 0x9e62cc85bb11e2)) (q (w 0x252413c81e90cd5 0x9cc32b81310386 0x1cb41ec83d704f6 0x3c1d980370676) (w 0x3e181889d0702 0xcec4a4808b13dd 0x9841fa40378232 0x3c2a28965006e))) (q (q (w 0x15144b2833912d2 0x213201bc969001e 0x4c605c80d50d52 0x1b741e2895d0452) (w 0xdc4638b0d0f9a 0xa7405486368387 0xfd41f887530d6a 0xcec5c7871b0c96)) (q (w 0x177430b870b0ae2 0x70c0e985b3175e 0x1b743c687b30d0a 0x16f43e687c30f92) (w 0x25a40078961161a 0xb7c32b8037118e 0x2a9407381228153 0x1f3439c87110247)))) (q (q (q (w 0x220433581fb0172 0x197c19d82f712be 0x231c00786b307ea 0x7ec09141c38cae) (w 0x197c440895f0172 0x1ce438883f50676 0x19ac4b387cd0d5e 0x70c4b285bd0152)) (q (w 0x231c4b4800f0cae 0x286c65340a9806e 0xa7440082fd039a 0x16f400783f90e7a) (w 0x227446387ef12ca 0x15242ee88848247 0x48c35a895b09ee 0xdac1b6884d12ce))) (q (q (w 0x296465341238676 0xfc442a829d039a 0x1fbc4b285bd001e 0xf1409188c7113a) (w 0x16f433587c31362 0x231c44e87ef12ca 0xdc4b480a90ada 0x195430d895c801f)) (q (w 0x3e4b480a9001e 0x15b412486990259 0x15b464289ee806f 0x194c4db88fa8153) (w 0x277c093896706b6 0x25242df84d312b6 0xdc46380db0ada 0x285201bc0a9109a))))) (q (q (q (q (w 0xde0af803713ce 0xde01b833b127d 0x1d2c386842d0449 0x256c4008191055e) (w 0x4a40d0819d00c2 0xcec06d856d024e 0x7340f589c5127e 0x2a62b682fd10de)) (q (w 0x231c091c1e505f9 0x48a054c56d0152 0x194c4db41238ada 0x252442689670b7e) (w 0x27bc47d8c851656 0x2a406d856d1402 0x27620c8c123118e 0x2004157806d098e))) (q (q (w 0x16fc269895b036a 0x231c054803701b6 0x25240c881cd0246 0xde2b682fb0676) (w 0x205a054c8ab0259 0xb9c07e40db81ce 0x1c0452f830b0096 0x1d8c37581fb0b56)) (q (w 0xe2c3e687390e2e 0x48e33188fa81fb 0xc34503419185be 0x27ba0f4c8c70387) (w 0x2402588eb0a7e 0xbb414280ad039e 0x24a44b0833b1102 0x6440f481190d66)))) (q (q (q (w 0x1b740fd8739154a 0x16ac33587cd0e22 0x1a3c32f895f0cae 0xed42a288c7113a) (w 0x286c58b404b833e 0x68c5ba8801053a 0x19ac3e687110096 0x195c32f895f0b56)) (q (w 0x1a3c1da8545118e 0x12e091889d033e 0x2522091ca49009d 0x48c489419192f6) (w 0xa140e780088347 0xb7c32b888105da 0x1a14034800883d3 0xb544b38b171002))) (q (q (w 0xcec1fb837d053a 0x11c078895d03d2 0x1e541868aa503f2 0x1ce438886dd0f1a) (w 0x19ac3e687c30f82 0x24a44b081fb0b56 0x281c16f86570d66 0x1ce40e14047918e)) (q (w 0xe0417b866b0f9a 0x195c19188c7008e 0x1a5c44e868f001e 0x23ec025886f0232) (w 0x25940d189130322 0x17e422040478b2e 0x69c234404b92ba 0x20f4285897480d3))))))) (q (q (q (w 0x193433f4191869a 0x7a628484b08387 0x138a0f5c35317a1 0x212112c68919d6) (w 0x8a632b865313be 0x22fa124c66111a9 0x131422681790546 0x19940b8426193be)) (q (w 0x9844698669117a 0x9863f3883f0492 0x1af44e483250ad9 0x17245b9805d1782) (w 0x42c51c88bd0cca 0x21840d086690a72 0xf74192426184c2 0x2f040ba89c90ada))) (q (q (w 0x17242418b7300ba 0x42c51c88bd0cca 0x9e60d086690a72 0x277c22683250255) (w 0x1724469805d021e 0x5c6332830302e2 0xe743328c151199 0x5c428d853711aa)) (w 0x8a433587c11382 0x984468827910c2 0x17196f2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,421967749017621098016838501415330152333316),(4,144294014114227627264418196650797851262980),(6,1491011),(7,529896674274061642701094961207),(8,119860593524869),(9,68009973248907007117451305),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(16,2576153253188748146221171624812585),(18,123709890871368),(23,515044718053547161499015979150),(24,1122437),(25,6789090952890425581620),(26,314470019275912664308439752745),(27,8449572657244570042420),(28,76170370343991461681528893),(29,103366442131508),(30,2072663),(32,5111761501465224958596606862622853),(34,49187399129987718660769329979488239625),(35,1148535560240545856),(37,1693478818579546198),(39,7896075758891352981590),(40,855785096552194183),(41,1013416031312281672),(43,72542338294853338922098740),(44,122060220457095),(45,67102725648525156399825031),(46,122060220211335),(50,36997560849524867668458158712465202537038277132292),(52,72846082535910471099473972),(53,6004068655181478970210804662829081),(55,89767428043307229095829545),(63,9371954918370355429524),(64,66498484090639526938181777),(65,918838238302544004),(66,138548733771828),(67,1085491219013312672),(68,869295344135118995),(69,4564072057493280217133949548724248),(70,370272078236985594391291418254612587675654),(72,36391186522030295863961056291794813060),(76,309519165997544756919495245870),(77,3837215530447175655441),(79,1711437685778645052),(80,4237311749177297981555786200275051154778791982),(81,277330607474187983474303238160),(82,17047003262),(83,72846082459332233862955144),(84,6789122481387425824820),(88,5756068781163868618805),(90,9445746397715199697049),(98,3456759802112935742742340370331298469932892181),(100,84122639949876),(102,131951932645510),(103,10000425012),(104,8264848494286016135264),(105,13208422760010325221414),(107,84122639835188),(109,767569071341047285239247200306),(110,86321663090740),(112,10537312308),(113,10000310324),(114,5756068780064155664437),(116,285874654246197664560489668891078569840937376002752516),(119,1013431975908974737),(121,3456759802611396243640586916833859183545827332),(123,106115154288692),(125,4828255632155160073100154185134072239816556584),(126,2311098318539975500004593827976873029357917255861828567064),(141,96716463925156080141918229),(142,933445176853336177676560818217),(144,767554863178799545422083964932),(145,963876435411542102),(151,11806488200064943775769),(152,762635747376518423623556849717),(153,1720444882952609847),(154,126035977494082992298827836),(156,8080520668986331078804),(157,123709756219444),(158,6973594403180871426096),(159,7932969247588931018888),(160,139103657533545),(163,10939588632),(168,837758051981418645),(169,139103321989303),(172,8191345248066774179987),(173,421964425521710937570674693505602948218884),(179,113945870693639722681868329),(180,11806208975238779346969),(181,1753254225954763819422961832527388271059811970501207703556),(182,1013396238090027144),(184,68010010209967294781390888),(185,35062685984355792753778705),(187,11363685274753373151252),(189,114859316629765052390809620),(198,648557933122297881),(200,9298154361448183603253),(203,38387674885799675508809753),(204,869283245211238428),(209,963870935839588416),(223,2531914614652288398279967414757634433193747661024521240580),(224,1459208065542299657),(225,14020088509751603200051),(226,1033125767164584837124),(227,3837386693623241170985),(229,124826203083700328024465463),(234,89464348029139843910254597),(236,1657456611449176161),(237,10773132750418941878276),(238,10773348923201055662084),(239,95119098552372),(241,92919806599220),(242,125905424130100),(244,139103053725792),(245,314474553190408538990240333853),(246,774711505958502453),(247,1026915284316102788),(248,1026915284114505781),(251,108203030288100962167283753),(252,11437229051169969790983),(254,285879954743091454679410568407912017910084103173496880),(255,1052364497245899770231578312751),(257,262460819745340580137078677510),(258,314474553411841525468658655257),(259,7181353014),(262,4686036008454570442812),(264,8322211912),(265,1035927981531652230),(267,113945944480639660375973929),(268,6287943164191462237342469626044425),(269,4685909879623765975069),(270,11806488200064071442464),(273,8456593494),(274,42041724011790268927789950927698673716),(275,851262250169065525),(276,15100747893),(277,869295893689606294),(278,38388006927208945669283871),(279,59380540940356),(281,14020390255875379257397),(282,1080943082923106385),(283,9445872508401713160352),(289,522476387559612454),(292,118208775307304),(293,2654369087968549681109046117004306293529295216821600927750),(294,311994441502403637526588129310),(295,11437553313092523515929),(296,12886237208),(298,16980295752),(300,314474552821352054828417941533),(301,103365100068916),(302,13208337187768711503919),(303,102266259734690),(304,72846082634980866204172328),(307,940931148534693700615275003949),(309,111225861386503992262369317),(311,131951194325124),(312,633898145016045481903657336986),(316,8302003199458831179816),(318,140754468872411),(319,572025328839942191),(321,8620910540316525224013882622099503),(322,10920940888539839766533),(324,421967749342159459622661977496996930535428),(325,1153045214564720797),(327,101166412357684),(328,13208337187766832455727),(329,1032479775680835256239520129065),(330,1035947775090065607),(331,314468205850141137079292583977),(332,633895424932924320242417828000),(335,314474553042879622396837797929),(336,10201342024),(337,38387231988294922868613149),(338,314470018906806646047871598609),(341,995397782834741403),(342,1753113),(345,125359358812256),(347,105560700166208),(349,277330607695589446404865884176),(352,15089999660526313381934),(353,9335137994714264248482),(354,596749970605233053198351302801),(357,869296994543485073),(358,314468810017930061362114166815),(359,1711437685778645084),(363,1032480380770988406907712847917),(364,6789122479188201316487),(365,125908846616709),(366,14362542104),(372,475423987114025727992062418997),(373,1387141674136010772),(377,108203546837467422882455593),(378,1139543211977195725),(380,103366442385460),(381,103366442254388),(382,101166076821556),(383,103365100077108),(384,846777896022474804),(390,11437445230550093045801),(392,8301904129062719258757),(393,101717107875892),(394,101717107744820),(395,1032478867289171909012273487901),(398,106115288604724),(399,106115288473652),(400,101716168220724),(402,864792845495894069),(403,139104060285116),(406,314474553079809162984198832194),(407,1396149423549374486),(408,130870721258093759498174490),(411,17046683745),(412,117655328333910),(419,933445177628144475216412164125),(429,824242854582845526),(430,307041168638452088749129302044),(431,106115557187636),(432,633893309312767021187264168093),(434,139100906020916),(435,15502737462),(436,106115557072948),(437,106115556941876),(438,139101174472756),(440,1139543211641413805),(442,139100905906228),(443,139100570230836),(444,517290344743235863483545615603144143151137),(445,15502860342),(447,9298010295745312423989),(454,1720444884026376251),(457,117660025929814),(463,12885426201),(464,262462633466165444101101944862),(465,1000352269719158940293994381341),(466,14698127513),(467,869299742987010207),(469,14093884496544566591535),(471,138546787024920),(472,7121271962204766388360),(475,860288145685758111),(476,140204644991062),(477,14765203508),(478,1085497268072390820),(479,11806479219254303629329),(480,96718751479049958212427805),(486,287228385649131817761157406740),(493,126035128849273409461723177),(495,1072091135268264128056886992937),(496,93695551328666361425813529),(497,38387195256937462955900969),(498,38388006895667805359087654),(501,4686036008454570442844),(502,8264852992934283845665),(503,8783169758512061568340150718996521),(510,86869942198359),(511,15369142405),(512,995365345026703420),(513,93394205601230858849075253),(514,933445177628094913627862581301),(515,887298196832829572),(516,896305396087570564),(518,129661463572743782413180940),(519,107598678045244540498288645),(520,1459208065542299652),(523,125358017388676),(526,13208949690512576405571),(528,8302025738897511932049),(529,139104396026081),(530,12027664488512367419398),(533,114852565098911132782436397),(535,126457663250566),(537,1153060606586691772),(538,4612154423028761206804),(539,35062686128476479797141521),(540,15053020595190753755202),(542,923326993851793540),(543,16912449623),(544,25233784933),(545,932334193106534532),(547,13577312602189103489072),(548,986377388634980484),(549,114852565098911131977130029),(550,1139534415212847257),(552,933444573054567718107344601165),(553,2576123542324171682469133957726216),(554,14020088513050675093573),(555,4237314471934693842528055072423750118110912543),(557,6247244621162348395399592877989894),(559,1153045214564819104),(560,314473646274736963223181254703),(563,4686036004056255078429),(566,4685941420764680347686),(567,1153060607929049303),(568,14020088513050138124341),(570,1720444885033148487),(575,125908846583941),(576,131406069620886),(577,15436669071),(583,968375085693083795),(585,139102583783488),(586,123159664394265),(588,2150170654704944627616125928456236),(594,13154590772),(596,16913186940),(597,14093884498193834369086),(599,139104395993276),(600,139103255052384),(601,14093884496544365289527),(605,1153045214430617760),(608,9445746393866841620625),(609,572025879132864572),(610,139104395993248),(624,111225787599526599590420497),(625,1139514621251829812),(628,422001315452576172962174277928146761334804),(631,1010196854899879905402200621122),(637,126035128867268016761905172),(640,38387674926353513772736529),(642,139103523487844),(647,10268778629),(655,14093884496543895789647),(660,2088985),(665,1153045214363123871),(669,9408852910117939150934),(679,118780872779649556926545964),(680,15301640279),(691,14020097521897922011165),(694,10268876852),(697,9335137989766461898914),(698,107599010140684363212816420),(705,8707894648614228885556),(706,14362001433),(710,767589927672524290240012599351),(715,14362542166),(719,11363757329598631878681),(722,8456306713),(726,38387674926353516323389502),(728,314474553079809161884552962114),(742,111225344855152482161532945),(745,125358151278740),(747,12281954406),(748,17046683673),(751,21104029996757999467943174895263260718),(752,111234310058345647269781549),(756,933473892936837304670130462761),(757,1139533861295489052),(758,13429788193594314162220),(765,55616491349508640773226512),(766,1143996227424518168),(767,1135037413527748797),(770,210023767433310),(771,1035927981531652233),(776,81922609283096),(778,1013430326641549465),(779,130870057143776410199203876),(782,139652406165558),(786,38387453524891682856165417),(787,38388006927187504051511318),(788,1031448024357388360),(789,8302025743298779947167),(790,945897415875457571913156132911),(792,386275075026117134477728931869),(793,1139528363737268252),(794,9445881516150522241184),(800,633901773564598933446817489058),(801,9335137996365679403184),(808,21104030011616605112678070520719589436),(823,5829873757557658918942),(827,886458763938104537795170590758),(829,3205006993057227892838379899232276),(830,767611684168060962188527058950),(833,557137702330722672859131904024),(834,11363757328498919055401),(842,4686036001856560750623),(847,1013428127618293917),(852,11363757329598631878676),(853,1416267478904535608512830372912762623734562845),(865,968387732626989209),(866,93091014645392451370721300),(867,11437553313091718209561),(868,1553778156534546436),(869,1787965337157812228),(870,11363649248705133256724),(871,1751958533056086060),(872,1823994134176776196),(873,3318039),(874,1842008532686258180),(875,11437553318590417379366),(876,37783211976007204663959577),(877,1657386792460492841),(878,3547445),(879,633901471333153050184327233708),(880,3318031),(881,9408852908469007163545),(882,3547409),(883,34714098371530974360876913147404806476809793323014),(884,2576153250165031459983562138394644),(886,487338517581237759051095552266591724183558),(887,314474553190408538990240464925),(888,3547417),(889,1008926177124515936),(890,63473212974265539158703144723340951583),(891,115466288296759797763022903),(892,3547423),(893,1301598570319036460),(895,126035128889807458127282244),(896,113945095885355379990126633),(898,3252519),(899,657599221734383657),(900,1139543211977056444),(901,11363757363134139375652),(903,11437445226701668032534),(904,3547433),(905,1769972931565568044),(906,80273342496865),(907,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(911,125357279027305),(912,11363757335096324431892),(914,139103053660256),(915,125908846542981),(916,39553070138615071318836463084618319788577432862759),(917,628949710585643654533508235424),(918,869298643609600052),(919,314474552747736215318614499350),(921,38388006954214600514904086),(923,633883637795502606018277417012),(924,3547447),(925,8301967182756440096913),(927,14942340130748496445506),(928,1013398437112299536),(929,8322375767),(930,277331515939669825596911108140),(934,3547457),(935,15637717140),(936,3252551),(937,3318085),(940,12728730841903350251586),(941,3318087),(942,1787978535861379090),(943,15385134060406556999730),(944,14610298737421724516418),(945,33854018585804027250196524),(946,1720444882952609823),(947,108202919607636519910367311),(948,1026900988382969956),(950,80273342496840),(951,864771401797632064),(952,138552894521398),(953,1134987379439861884),(954,19647258425753688349073437),(955,8783169831047979680099375392399401),(956,2150173131189928875084353894891550),(958,1580821747216007212),(959,1143994578694602878),(960,2576106208444534829790038247866390),(961,3514721),(962,792358399828260159625506553904),(963,13135216812939207835715),(964,963850593599782998),(965,3984960646211910934569),(966,3416421),(967,1148557009308385505),(968,16912679036),(969,1139543211976958105),(970,3383655),(971,3449191),(972,3481959),(973,1085494519158644788),(974,2150098845719447346883892655210500),(975,37783433390982034291671069),(976,7896071240446439505981),(978,138553901154409),(979,14093884491595489198127),(980,819735405523927094),(981,421971238626495623837783361260723659489286),(982,1387141674270367764),(983,2535603292889062655211326757535792),(984,138546787303478),(985,3481969),(986,1035908187637710950),(987,9297875169613139968124),(988,684627416702812184),(989,1008886589873487968),(990,96725429056282854917644313),(991,657604719426961424),(994,6789090938591941992500),(995,106113812078644),(999,126456051867702),(1000,1445725307562344510),(1002,828746454143238177),(1003,4280113035200017334304),(1004,1135011021691519029),(1006,3137845),(1007,11437274089915827929119),(1010,37782141889190203077427231),(1011,15100780697),(1016,8301863579623105798196),(1018,126454307037212),(1020,131956026753228),(1021,968358592548855860),(1022,21103989431939094691250178431488901150),(1028,2576175538829833561149505236582446),(1029,17614339910880350967769306588158156806),(1034,3837215530447645442077),(1036,68009973226387908864745525),(1037,124826276857169123924820030),(1040,11437553318590417354774),(1041,38387674885799675508817951),(1048,1720444884026400827),(1053,139104328851662),(1054,1134992872366907445),(1059,11437553318590417379350),(1060,15301681193),(1070,4686036001306804994089),(1071,123159731503158),(1073,968354193227153462),(1076,1712333),(1077,711649014467035166),(1084,725163659088871452),(1088,468407350286786580),(1089,7261909808262209505806627541467208),(1091,881482829618542753614930550825),(1092,15436415081),(1093,1013416031312281687),(1094,9371914347487110922366),(1095,419247152002633912475140212972383449022470),(1096,7268841412844082880644),(1098,11437373174605322534943),(1099,38387674885799675508809757),(1100,114859316620756203868667949),(1101,6789122479187865673780),(1103,1157564208629153856),(1104,123708212748441),(1105,8412544052312237178932),(1106,1148550411231420573),(1107,8301904129062719357064),(1109,86321931657268),(1110,8227819871205901918246),(1111,16107995241),(1112,96718677764131257546350633),(1113,9445746393866707402911),(1114,7708078258839841491549495354630173),(1115,15100780596),(1116,572025879535616062),(1117,14020088509750731038780),(1120,999917328669024391),(1121,4686035992508094652447),(1125,14020097521898996146268),(1127,14429741080),(1131,15100780691),(1132,8265109703064537825376),(1133,314473646274561299195126587417),(1134,314471831225602389870454767636),(1135,89464680079549716725309476),(1136,886458763716739102561779728391),(1137,11806208975237504278545),(1138,139103657238630),(1139,113945095885355379520225302),(1140,16912449561),(1142,125908847116494),(1143,16912449633),(1146,111225344864159680946511889),(1147,11806208975238309601309),(1154,2576143351784017126993728188547103),(1158,111225344864159681416273961),(1159,11437553330685045284895),(1166,123615100264526885496700934),(1171,13577312602188096593959),(1173,4280113035200151650336),(1175,1835095),(1177,38387674885799676314124319),(1178,15369732301),(1179,869298094457782324),(1180,108202919607636518030991401),(1181,15034138720),(1182,6973391734597952716832),(1183,103366442295348),(1184,8191075032088930598975),(1185,1144014365272825887),(1186,14765236377),(1187,35063018201395003960590353),(1193,11275083816),(1201,7932969247588931018900),(1208,1396163717401862163),(1213,7895931627206106226752),(1218,8412706192894408761396),(1222,2150170653798176453410861072367660),(1223,92369177878568),(1224,15302025268),(1225,80273342496793),(1231,11806208974138932191261),(1232,1720444885033271358),(1233,14093884498192558907423),(1234,19647332212729982784610326),(1235,83572682702980),(1236,15435874391),(1237,833201118925619224),(1238,3383607),(1239,14093884498192760234015),(1240,3416445),(1241,633893309312739995191319216287),(1242,7748766872050630666602952947908646),(1243,35062685984358542472372253),(1244,13909417049207180025878),(1245,1711506404651393084),(1246,1396149973036736534),(1247,11437373174605322559519),(1248,3383679),(1249,37781219506949420338094105),(1250,689133764974657566),(1251,13208765033582005379170),(1252,8301863582922177691784),(1253,1153054010859167904),(1254,13208364209916567396422),(1255,1144037465621373086),(1256,1139516821281816738),(1258,14429782121),(1259,1153060607593291828),(1261,869283249036984350),(1262,455608181404255965171851526174),(1263,139103321661492),(1264,1148541614803132575),(1265,968375085223272584),(1266,101166076862516),(1268,9445818456959444590737),(1269,833201119059836952),(1270,72846082535909921343668276),(1271,15034138710),(1272,127558717841460),(1273,92919672545332),(1274,14093884496543291547703),(1275,269902968640626434001976442908),(1276,1153045206041075745),(1277,869283249036443676),(1278,7895918079572175216695),(1279,103366442246196),(1280,100616321048628),(1281,1080989263283986504),(1282,1387138925356941332),(1284,262470492037476332793191841836),(1285,519972560685190730473846523740230540312606),(1286,80273342496855),(1287,113945944534685604750417968),(1288,55616491349508644800217118),(1289,163),(1291,968354193227153534),(1292,1080989267109158966),(1294,16979828889),(1296,3416373),(1297,38388006850631808615440401),(1299,7895931627206777421888),(1300,725163654659670032),(1301,1153045214363574432),(1302,119860593524808),(1303,3449209),(1305,7748821399743546596133909719121975),(1306,125354929627166),(1308,1013428126947205273),(1310,1720444883154198590),(1312,140204712927420),(1314,9371806280889343991966),(1315,572025879736934462),(1316,1753185),(1317,968358042658701342),(1319,38385793119740276106379296),(1320,3121461),(1323,15101100189),(1325,14020520895449146540148),(1327,11437553318590417354790),(1328,314474553190408538990575878175),(1329,11806425149670295044137),(1330,6789122481387425824901),(1333,2271904730338006202848682145497134),(1337,125358956986516),(1338,11363716799950899028004),(1339,684627416702812233),(1340,1396149973036736550),(1341,5152281742740121736583994464714894),(1342,14020097521899197399100),(1343,124826276857168573564903465),(1344,128108541542441),(1345,8855464076159572877366),(1346,2576128491667288936085707345477676),(1347,287221736446443471758726299680),(1349,309521886338974364513270726688),(1351,122060220710935),(1353,11437661439067005837365),(1354,107598936367221066481573956),(1355,1026940575633998021),(1357,79172421296209),(1360,1720444882952634419),(1361,11437373174605322436639),(1363,761877),(1364,127558718095493),(1365,8855148793948214386743),(1366,8117414157133750182035),(1367,11806208975237504294929),(1369,14020088513050473570349),(1370,7084252354570109820981),(1371,633902376256387104909458383001),(1374,8302025743298712887456),(1376,15301746793),(1377,125356540239926),(1379,16980385988),(1380,8195039304452853096163089016373292),(1381,14093884496544566927454),(1384,869283245211238424),(1385,869283249036984348),(1386,314470321470415540720478142508),(1388,14093884498192089145375),(1389,115464222261428487545389103),(1390,13208422760010325221446),(1393,9445746393866908729503),(1394,9445818456958974943392),(1395,1135039062794535017),(1396,828750302635278469),(1397,9933234309),(1398,101165808427141),(1401,111225344855152482161532969),(1402,140754468741308),(1403,139103321989308),(1404,14093884498193834369118),(1406,15435898921),(1407,15237582609869884022815),(1409,1153060609002873020),(1414,206716575555625),(1417,139652339056665),(1418,17047404670),(1419,10920936392637465042952),(1425,66497856797758229383905413),(1426,8449613206687204286623),(1427,16913301621),(1429,16980385940),(1433,1143998427991883804),(1434,1720444885033402430),(1435,14093884498192089227295),(1436,9297978754048064987190),(1437,9298194926832661831741),(1438,1134992872836702269),(1440,16106987561),(1442,9445818456959444811983),(1443,1139537159830421532),(1444,819741998432395327),(1447,1139543212245393577),(1448,15385147558008279416877),(1449,1724914395572043808),(1450,9371954918371362455710),(1451,115463853326531619520241689),(1452,11806425149670160670752),(1454,968361341596369043),(1455,14698127508),(1458,108202698242202934377373737),(1459,14093884489946423025695),(1461,572025879132880958),(1464,11437373169107428777991),(1465,9445768917363543564448),(1467,108203546837467972772839494),(1470,1657386792460812368),(1471,11437260579116744433689),(1472,14020097521898996146236),(1474,1711436585663029340),(1476,14020088509750529458235),(1477,1720444884831576111),(1478,9371635109461035032629),(1480,419247151880939454853230208444748456411142),(1482,13134604256868827963428),(1483,38388006981262589846937694),(1485,515044718533180521813973803150),(1486,14020088509750529499195),(1487,13208337187768711176199),(1488,4686022490505305563183),(1489,107598678076773038438522948),(1490,107598678058756989990314020),(1491,210015244607582),(1493,1387137825576951828),(1494,11806488233050628382752),(1496,108312969494662),(1497,118207567093831),(1498,118203875909655),(1499,1135030266030686356),(1500,968387179649744991),(1503,981902380337037398),(1504,8191322730618124664967),(1505,262472305979671133941301526556),(1507,689119468974743604),(1508,13208332683068297371689),(1509,122060219670551),(1510,15302033540),(1512,314474553190408538990576066592),(1513,9372080983420290474079),(1514,125909182554260),(1515,29233467219286267020100236437038163127508077264902),(1516,122408425186410819356295234),(1517,13909417040410885677094),(1518,8228216242957416915008),(1519,2150098845719558045365482201071620),(1523,1720444885033402462),(1524,8486502191235196960902),(1525,1144019320927789214),(1527,1139543212447015076),(1528,130307430326404),(1530,11437445232199360462895),(1532,3088737),(1534,999917328601890950),(1535,828750302635163781),(1536,68010157747890537482051728),(1539,1139543212715417820),(1542,1013428127551135879),(1543,107603142224867673034735684),(1544,113945944521174806136946767),(1546,14093884491596093440062),(1547,9445818456959444263057),(1550,828750302635262087),(1558,107598678099293235598630948),(1559,19647258425752038611853334),(1562,11806488200064943972400),(1563,1396198901304148006),(1564,9445881514501254660255),(1565,828746454143139973),(1566,9445746396615620960409),(1568,62129655554115),(1570,67),(1571,1148557009039925468),(1572,140204713017569),(1573,1013431976714305617),(1574,887310291930628229),(1576,1013398437381013534),(1578,13208440776058102145091),(1580,11806479192865823432736),(1581,262474118076930293647676858374),(1582,27918237800),(1583,1387190602537803812),(1586,16980385925),(1588,1013398437112283152),(1591,1679508),(1596,14093884498192558989367),(1597,7261830578286269596025549368918022),(1598,1153045214563803169),(1600,11437553313092724842521),(1602,15100780692),(1603,711647912471830561),(1604,1396180210076278806),(1605,11806353092075787255839),(1609,35062685984358542002593809),(1610,11363757332347545362452),(1611,11364077118707749789746),(1614,93091568047714663261249556),(1616,72846340790319256964374663),(1618,16108011625),(1619,4280113025852893331464),(1620,14905541226988472623148),(1622,111225344864159680141066285),(1624,828750302635253896),(1626,11806208975238779346961),(1627,37783211975992361860980765),(1629,1157557610485874752),(1631,16980385813),(1632,20871807080),(1634,945897415875457571913424764975),(1635,25233784885),(1636,8301863596116719902868),(1637,11806488200064943783967),(1638,77380144848943670346776751),(1639,1400689311288770622),(1640,77379554359468630516039833),(1642,8855148793948147605534),(1643,716156463525953590),(1647,1720444884026376243),(1648,14093884496541143916583),(1652,51181200588555842052574401777100816388),(1654,9445746396612265189471),(1657,77379554490089513927573649),(1661,15436906601),(1664,77380144655278989490118816),(1667,67103020796430335752716433),(1669,13577312602188096577573),(1670,10201260056),(1671,1245271),(1673,11363716799951167463444),(1677,125908712800453),(1680,11437553313092724973609),(1682,122406174444905658178387972),(1684,1008890439170834528),(1686,139103523578060),(1687,77380144857966263838302384),(1688,7084369465202650300469),(1691,1139543211976630417),(1692,17046683735),(1696,12885614656),(1699,1139536614907396302),(1703,4219253766397522424581977686638737),(1705,11806208965891655467037),(1707,3837341632337058996253),(1708,1365185175439622160390),(1709,131953610006582),(1710,1035953271506542656),(1711,125357211328576),(1712,1026906483994468380),(1713,126456722956352),(1714,1062977070777974990),(1716,139653412798569),(1718,83569930985496),(1719,1080989267780247616),(1723,12214526006),(1726,11275001896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2741924 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fc15a88970491 0x6d40db883f0fe6 0x9844688171035a 0x275413c88610452) (w 0x231a0b8c8c5131e 0x23220b8c1711afa 0x2020b8c17112a6 0x195c64e40818a2a)) (q (w 0xe2407c89a48453 0x2cdc1c88b528493 0x136026820284c3 0x1e9a13cc33d1a25) (w 0x98c53a427b871e 0x18b449380d285ef 0x1f044e087950c06 0x10e21b7c7c90f66))) (q (q (w 0x220a1bec5250a56 0x1a84389864b0eae 0xa04069438d871a 0x1244de43a99716) (w 0x303c34943b394f2 0xd8c0a243d78c96 0x14d41564145816e 0x2c605884ca87b3)) (q (w 0x156423c82ad18ca 0x12ec0d88c3d07b2 0x142425b86bb0a12 0xf7629e8cf287b3) (w 0x156425b84790161 0x209c29a8c650516 0x142461e83d9007a 0xc8c0b840b18d76)))) (q (q (q (w 0x22bc38f86428647 0x11bc3148a2d07b3 0x166435d803d1292 0x108c4b243f18162) (w 0x10b601e850507ef 0x11bc6a383d9152d 0x16d42dd842d158e 0xfc42cc80b10d76)) (q (w 0x1aec2f9868c87b3 0x11bc6a38d2d0a1a 0x1aec01e87930b2e 0xcec44043f18162) (w 0x11bc05c87f90866 0x2c435d8ac71656 0xf42cb83f107b2 0x2cac065809087b3))) (q (q (w 0x12b404187f90596 0x8dc2b1847f10d2 0x2bdc1b1837313a2 0x284c1ec81b70a12) (w 0x20e35d80b107e2 0x20c35d850913ad 0xbc04b825e8107 0x19438d402f8876)) (q (w 0x24fa032c303001a 0x68426240918642 0x1c0c1c3854e812f 0x14056867d137a) (w 0x14444a240ad85be 0x209c1a5884d0163 0xd8e15684cf0926 0xab41b1809105b9))))) (q (q (q (q (w 0x2202048c33b0106 0x16d441383bb197e 0x2444ae850909b2 0x34dc4004091899e) (w 0xd8e15882af12ca 0x1adc262813d15e9 0x6844fe83d2827b 0x10343bc437382f2)) (q (w 0x21340be814f029a 0x2c41e98013088e 0x1e144b4838b03fa 0x25941b982370d5a) (w 0x27043d98363027a 0x1f2c3e4874d0f1a 0x12c3e687c30f82 0xc0c006803d12c2))) (q (q (w 0x124c28286550a96 0x20c04881710b7e 0x23d2009c03d0b2e 0x5f4124404b8c06) (w 0x27046708a788123 0x2a12058c39b135a 0x2be42288831071e 0x1f044e086030956)) (q (w 0x19b43e189b10856 0x5362da8824827b 0x53e41284d31051 0x209a0fec4d31049) (w 0x26d211bcd0f0cd2 0x92630187951382 0x1a020a6c14d1055 0x16ec4124363954e)))) (q (q (q (w 0x10363298cb687e3 0x8a2219c38b0809 0xf6a22ec2df017e 0x54c47d44698b72) (w 0x125c2e644798106 0x125e23c89ee88ff 0x23ec263c0131291 0x23ea282c42309ef)) (q (w 0x2132288c037062a 0x5e40d689690546 0x131433183bb10de 0x16d42a581e9012e) (w 0x108c00988fb12ba 0x67468344239292 0x151600788fa898b 0x49c09680331389))) (q (q (w 0xa3c45145498ada 0x3074287815f022e 0x15b44538549024e 0x29244ad8a27009e) (w 0x152618f83c5006e 0xc7c5e6803f05f9 0x1fea2a7c4a50ada 0x101c1b5835f0556)) (q (w 0x12941dd87c705f6 0x15562b6831f12c6 0x139417d836d0a31 0x4a411581b700ba) (w 0x15b418f810f183a 0xdb61dd84a508c6 0xdb42aa84150a9d 0x5c21b6c549094a)))))) (q (q (q (q (q (w 0x7940b84245848a 0x118e3328afc83cb 0x4a20a3c1471151 0x134c47c45498ada) (w 0x8d22aac6690a9f 0x358442542359536 0x158e039826e8ab3 0x26ba2b8c0c905f5)) (q (w 0x6cc16c45978fc2 0xb662a5892e8367 0x2e6a2d9c31f05f5 0x12e46378d1b093e) (w 0x1fc409d89e503de 0x1cb416587370536 0xdb425f81170032 0x16cc1af836906d6))) (q (q (w 0x6dc18f8127183a 0xb540b783f88033 0x49c00c805713d2 0x1f200cc1b7063e) (w 0xc7c453850f183a 0x6600c8057836e 0x2f542ab802f0ff1 0x4ec03a8bcd0776)) (q (w 0x1af45098057114e 0xdac18f801907ce 0x6dc2d9835f06d2 0xa3c28785628033) (w 0x6435e831f114e 0x15e1478116805f 0x12fc0e482311366 0xa64396411786d2)))) (q (q (q (w 0xc7c02b416f9426 0xe9a02bc36d097e 0x8e41fc805713e6 0x4b4093811702de) (w 0xda418f836d183a 0x16cc00c802f036e 0x25cc26989548033 0x15e267836c805f)) (q (w 0xdb402b84cd1295 0x229a00cc01900af 0x434137831f0066 0x6dc3e389ed0206) (w 0xc7c09380570032 0x5c200cc057036e 0x15b400c405780e6 0x26c41b18c948033))) (q (q (w 0x2f32039c65b1442 0x153c47e411795da 0x8c6269884a82df 0x4ac0db866902dd) (w 0x8e64f18863021e 0x23bc147c67b066d 0x25d421a8ad28533 0x1a341f486928537)) (q (w 0x134c56a89588597 0x1e0c49c855309ea 0xd543e087cb0f2a 0x15cc11a88810cd6) (w 0x222412b832b0532 0x13ac120815102e2 0x5c2bb857b09ba 0x54622846517e2))))) (q (q (q (q (w 0x6432b80b902f2 0x22246508ca482a3 0x54411842578b32 0x6405c82990596) (w 0x335443f415184ae 0x239c3ca81651272 0x19ac0fd87c10e02 0x15ec2f7824102e2)) (q (w 0x5961658bf10aee 0xcdc1ac852113f5 0x5440b28bd31102 0x95c00c86570172) (w 0x59621a897482a3 0x25cc0b886030069 0x15dc2bd85ef0482 0xe740b282cb17e2))) (q (q (w 0x5445688ad312ee 0x6405c81b70232 0x134c4a7403584ae 0xd4118c96d02a3) (w 0x16446084cb0832 0x8ac332813f0cc2 0x4ac0db81290366 0xd625a8239021e)) (q (w 0x13d45a782350aa5 0xc3451e8ad502e2 0x64622839d16ce 0x134c43642418266) (w 0x4cc120835c8597 0x6416f83c50506 0x181413482cb066e 0x1e544e08783140a)))) (q (q (q (w 0x1f2c3e487390dba 0x220433587cd0f82 0x105c0a880190cae 0x19944e78299051e) (w 0x1aa2099c51b0032 0x35a43fa856714a2 0x198409981410f4a 0x199411c813f0032)) (q (w 0x6dc0bc81b30456 0x43c09480b90256 0x592099c035096a 0x2b4c00c81290172) (w 0x6dc4b6894b0b52 0x906332810f0256 0x1e642c984311745 0x1cc439a85650f1a))) (q (q (w 0x176c2f78a7912d6 0x11ec02f864103e6 0x9f42a38429090e 0xe742d689730d72) (w 0x16a4120866112ee 0x4644b6894b15a2 0x6dc3328015027e 0x6432b810f0256)) (q (w 0x11044a642418a36 0x29e44d684d30f82 0x17bc34582710702 0x154a134c6b90c82) (w 0x9a411a866b17f2 0x11ec0a0805f03e6 0x2d5428c8429090e 0x6cc3328015139e))))))) (q (q (q (q (q (q (w 0x195c09581b702f2 0x13b4120851b0032 0x8ac09f84e50286 0x4cc33089e3021e) (w 0x19ba00ac2390482 0x2f4c19b88810a42 0x140c00b41338532 0x4cc14d41438a26)) (q (w 0x230401a82570286 0x6400a866100b2 0x8ac3328239027e 0x4a405c812b036e) (w 0xe744bb4015821e 0x1ca453c403595a2 0x2f2437641338e72 0x1504379413f8aca))) (q (q (w 0x11dc3b141b38a86 0x2a84120c4b30473 0x9fc1d542578c9a 0x1160228ca684d3) (w 0x282a0e2c0290389 0x224445042719382 0xcc081810d003a 0x62c0c288388067)) (q (w 0x62403a87ec851f 0x1faa14cc83910d6 0x5f40c1801d00ea 0x307409681030532) (w 0xc542b68179024e 0x1d42b68cc880eb 0xc543ea4075862a 0xc5401980751156)))) (q (q (q (w 0x5241e2811904a2 0x22ac0bc812d00ea 0x21aa019c31500ea 0xfb203ac7bb030a) (w 0x40c03a889b190e 0xc540bc8109021a 0x62442740338066 0xcc18a812680eb)) (q (w 0x1252019c56d02f2 0xcc33482dd031e 0x13644254183916e 0xcc11b8183030e) (w 0x60e01e884c8067 0x23ea0c7c4d91295 0x14cc5f54251807a 0xa6627e81b70dc6))) (q (q (w 0x233a14dc4190e01 0x1e22165c4071326 0x1eea165c2cb141a 0x135c3dd42d589a6) (w 0xd5638a87ba863f 0xd521aec661066d 0xd563b982cb158e 0x6ca1afc5370a75)) (q (w 0x175411941b38a72 0xd8e32d870a8467 0xf721b6c1a50841 0x196422541a5834a) (w 0x7de2d381f68757 0x1f121eec5cf0e89 0x183c23043e7869a 0xb5e32a82d687d3))))) (q (q (q (q (w 0x18c21f6c5d114d5 0x5f415144078292 0xea614383a88547 0x13ea210c60b1011) (w 0x19743bb4431869a 0x8163368204886b 0x1892010c5a10041 0x19b456d444b8b56)) (q (w 0x11ee35c864088c3 0xf5a112c68b0449 0x74400343d78c8a 0x266228008800f) (w 0x5c2149c29307b5 0xb240b842c7858e 0x77e0ef81708593 0x5c215ec2bd02e1))) (q (q (w 0x171c0b842d185a2 0x127e2e18170892b 0x5c226ec5c502e1 0xb4c0b8431d863a) (w 0xafe15f817085a7 0x5c203cc07902e1 0x78c0b8407780ee 0xc6e18d817083c7)) (q (w 0x5c2189c31302e1 0x82c0b842098412 0x7860f081708417 0x5c20f3c1e702e1) (w 0xc840b8420f841e 0x8f611e81708643 0x5c211dc23b02e1 0x8540f74171847e)))) (q (q (q (w 0x7b610a81ec83df 0x172a11fc2150651 0x85403e4329842a 0x85610a832480fb) (w 0xc1407882e50f39 0x3f2192c3890616 0x39c5dc44e585ca 0x392275c6270d2a)) (q (w 0x285a072c4b914ae 0x39451c886b09d6 0xd5416584d30f76 0x1db42cc84430812) (w 0x1ed433487a903f6 0x13ae13784950b82 0x1db427584a514ed 0x7942c044eb8596))) (q (q (w 0x129426a87b889eb 0x22dc01c44d58596 0x194c330877f041a 0x19e41e284d50f76) (w 0x110c224843d06aa 0x13ac165857d0bb6 0x1dbc00c8a768073 0x9dc0f640398072)) (q (w 0xe40f6c57d0b02 0x1db401cc4eb0596 0x294416744d58e0e 0x13b43bf81cd140a) (w 0x19842c085db0172 0x218c6b284b9096a 0x13d4221844906aa 0xb3e16584eb09aa)))))) (q (q (q (q (q (w 0xccc31d86a70785 0xfe41fd87d90bfe 0xb4419186bd036e 0x228400e84070ede) (w 0x19e413782cb094a 0x1db42da843d06aa 0x28e443582cf0ed2 0xb3e43183030812)) (q (w 0x1602052c6630149 0xb3c3c443c3892a 0xb3e26984cf0f76 0xfe421ec33306fd) (w 0x22840db86bd07f6 0x1db40e482ce8887 0xb2c13784950786 0x1dbc64987be8393))) (q (q (w 0x194c14e82d105a6 0xd640e487690b6a 0x134c3dd88a1003a 0xd54165826f0eda) (w 0x28e4203886a859f 0xf0e204835510c6 0x16d41e184cf0f11 0x228400e81c90ed2)) (q (w 0xb2c3b684d30f76 0x19845f541c99426 0x1e244318a390606 0x1af422183f9099e) (w 0x7243b78323036e 0x1db426987bb059e 0xb2c1378a130812 0xb520e4c3550cf2)))) (q (q (q (w 0x11a41ac801d1142 0x194c165866b0f86 0x51a00ec1c906aa 0x1da401c81ed0b82) (w 0x464165826f003a 0x1c1c3b687890392 0x24fa00eca0d0392 0x742524039862a)) (q (w 0xe744de401d8596 0x7416580e4828f 0x39600e87b9063e 0x269a051cb8b0145) (w 0xa3412b41c9803a 0xeac183830b05ca 0x7b6336838b0966 0xfca12bc5f10779))) (q (q (w 0xafc12f426f863a 0x8344b4425f8592 0x230c21f42c992ce 0xb3e267886c8597) (w 0xd6434142d58596 0x1af44b3894912ca 0xb5469c431f8d76 0x1aec16e8019063e)) (q (w 0x2c5218fc6b5055a 0x1f9c42643558d6a 0xc7c1aa82d5077b 0xab435d82dd0032) (w 0xc7e278809885ab 0xb5616a8d7711f5 0x722188c0770621 0x436658812b021a))))) (q (q (q (q (w 0x14608680510391 0x20d21aac4cf1095 0x15c0e443c3807a 0xb2c1b343f3821a) (w 0x26a4267886d007a 0xf45cb89568597 0xff42d18657099e 0x19944a742cb8596)) (q (w 0x255c1ce8a4706cf 0x102633488f887fb 0x30ea1fec94907fa 0x1774149444380ee) (w 0x11261c884048527 0x11441ce820708ad 0x26c43018a4715f2 0x19ac3e089c10f86))) (q (q (w 0x1f9c42944578cda 0x3c429586e706b2 0xe744de83b30d2a 0x25b4334890105be) (w 0x19b422b882d1306 0x1ce426c8c4509a6 0x1f0c4d887cd0dba 0x11a632b85bb0cd6)) (q (w 0x192c26ac9c70995 0x16b435080e70a36 0x1f3439c839d137a 0x19ac3e089c10f2a) (w 0x1dc4275c6030cae 0xff42dd84691312 0x5602b801488d3 0x11a6165866508d1)))) (q (q (q (w 0x23ec42681311909 0x244c045804f06b2 0x115c3e684490dba 0x259c413895b0cd6) (w 0x134c2dd8c4508d2 0xb2c32b83fd09b2 0xadc1518632809f 0x209c4ad85bb08f2)) (q (w 0xb2c4a482ad1492 0x1e409543fd809e 0x11a615b89108893 0x356c1518a1d1085) (w 0x13d630f8669103a 0x13ac50e866510a5 0x329227dc4690546 0x187c27d85198cca))) (q (q (w 0x13c1fe846909ea 0x14de332882c89f7 0x13ec41285bb09d6 0xff4027846909ea) (w 0x13ee0a9881c89eb 0x217a1ecc82907b2 0x39c4de453b889a 0x158e332896c8aaf)) (q (w 0x16ec226853b09d6 0x13d41ec844d1296 0x7221ecc3fd009e 0x13ac1b344f58196) (w 0xd9c332814086cf 0x212c10d89110aaa 0xf642698825143a 0x1022027c3fd009e)))))))) (q (q (q (q (q (q (q (w 0x19ac3e687391902 0xff402784d90a32 0x23f2027c61f0cae 0x4460738111028e) (w 0x63a0a3c6571982 0x4040e4436789ae 0xf6c62e43d9820e 0xff62db8655069a)) (q (w 0x1466497866112b5 0x104e28a84130979 0x280225ec5a91295 0x1e40de451583c6) (w 0x1f0a29dc129024e 0x220422080b9026a 0x127c0f38aa88aab 0x38e07183fe8acf))) (q (q (w 0xbea2bbc69510e1 0x15da2bdc4b714b6 0x2dfa2bbc51b0366 0x1f0439c89c119be) (w 0x32222bec39d0f9a 0x15f43358645199e 0x21c22bec39d01d6 0x6428c8977009e)) (q (w 0x13e48a818f1052 0x213c334816511f9 0x12d405c80d50a26 0x150c0d98d1b18de) (w 0x20a448a80190a82 0x2b743504165831e 0x1f041c087951382 0x120c335860302ea)))) (q (q (q (w 0x132c20c866512da 0x14644bb80190cae 0x24540cf894b0b76 0x63c414804f0216) (w 0x15c19189dc8b03 0x25b46948a7f0b27 0x42c0af866514e6 0x1f0428d85430a82)) (q (w 0x16040b2896b0882 0x16ec28c8977009e 0x24540c788291296 0x2ff2027c85f12e6) (w 0x34a428c88d900fe 0x1fe0c788290a1e 0x16060c7850f1051 0x227c58183350555))) (q (q (w 0x12dc5db8bcd016e 0x160446c87bb0456 0x258c027807f088a 0x24540c788291a52) (w 0x25ac2da844080ff 0x12e44f181c9082a 0x4a408889ad0f82 0x34a44b188710032)) (q (w 0x25dc48a818f1052 0x1fe4a5807f0a32 0xc8c2df8cc70031 0x24540c7882900fe) (w 0x150c26241119296 0x2364092887100fa 0x10541c08035073a 0x19944b68887061a))))) (q (q (q (q (w 0x31bc25c86f30816 0x14644bb889f04fa 0x19a447e804f0032 0x245403f83231a52) (w 0x1f3439c818f1052 0x111608887c30f1a 0x21c428784c500f9 0xd41ce80e7024a)) (q (w 0x7ec18683090702 0x10ec332857712da 0x23f416f851912ee 0x16fc69480190cd2) (w 0x63c414807f0646 0x1f3439c894b122a 0xd622289750222 0x39c43881650995))) (q (q (w 0xfbc184839d12d6 0x25b421781fb061a 0x14644bb865712de 0x6433488fd05be) (w 0x20a403f83230b7e 0x1ce44a58915031e 0x4443e087950f9a 0xaea01ac665006a)) (q (w 0x1bc110826d00da 0x74c01083e30f16 0x120c0ba402183f6 0x59403ec4cb00df) (w 0xe041ca802112d6 0x25dc4b78d21061a 0x13c30f86570a32 0x43c00c866911fa)))) (q (q (q (w 0xd4332896d0b52 0x24544ed88711296 0x164c660818f1052 0x16a408780190cae) (w 0x252c01a866512da 0x8648a818f1052 0x13e46081430d19 0x13c2a384851a5d)) (q (w 0x52027c5ef0586 0xc3200ac00b0646 0x841ce80151982 0xd4332896d0b52) (w 0x14644bb86571296 0x20a400c866911fa 0x8649d8915031e 0x6a41c88aaf1005))) (q (q (w 0x1b1401ac84f10f2 0x25dc094812b0172 0x25da03fc0210a32 0xd60108519006a) (w 0x158a088c6691275 0x252c49d81438b52 0x13b40c88a7c82cb 0x28744d884b712ea)) (q (w 0x19ac42787c301aa 0x8432b81650546 0x596438851912ee 0x128431e85790b05) (w 0x25cc39285ef0902 0xcec14e82b112ea 0xf441e98803081a 0x12940108aaf006a)))))) (q (q (q (q (q (w 0x16fc0bc893b0776 0x7ec2b141759296 0x28bc335864914be 0x5d43a3874b135a) (w 0x4a409283210b7e 0xe2c43881650ada 0x14644bb811111fa 0x5d64a5893b0042)) (q (w 0xabc036845312d9 0x5e40ce88030cca 0x15b409481250642 0x23f428c89770042) (w 0x5d44a5893b0222 0x21e41a5892a8353 0x213a0e9c65702f2 0x2e406a82218452))) (q (q (w 0x1f3436e81d3024a 0x6a432b82df0cd6 0x25dc08888fd0716 0x5d40af80210a32) (w 0x50e49d894b0286 0x270460a8bb31035 0x6a620a84a482eb 0x236428c8977028e)) (q (w 0x51e49d810b10e2 0x16fc2d4856712d9 0x50c46c81471296 0x51e15981439276) (w 0x494095821501ad 0xace0bc893c84db 0x78c190812d0602 0x34411042bb81ae)))) (q (q (q (w 0x3c45ef40d18172 0x5e40e9892b0443 0xa0c07380d1024a 0x24b416f88470766) (w 0x1f2432a838b12de 0x1e543e686dd0e72 0x44447e84410f82 0x25dc010814312d6)) (q (w 0x146c5ed42c38a32 0xaec1f1c1fb0bd2 0x7c332896d0586 0x110432a838b0016) (w 0x25ac08888fd028e 0x14644bb80210286 0x9dc15586928017 0x67417f81ef04a6))) (q (q (w 0xd4c19d880312ea 0xd4495814911c6 0x1fec064812502f2 0x23643e6874d0caa) (w 0x51c220838b0016 0x50c4b5811111fa 0x7e28c89770042 0x7ec09f840f0649)) (q (w 0x67443885630aca 0xf4c471875b1006 0x24b40bc80350746 0x12fc32a838b12de) (w 0x1e343e687390e9a 0x11043e087950f86 0x25ac08888fd028e 0x14644bb80210286))))) (q (q (q (q (w 0x15b409240358086 0x236400f87bb006a 0x85403f401f8016 0x1b743a683c5003e) (w 0x4440a384410f9a 0x2364010814312d6 0x2d5425a401f8016 0x17c4e78417090e)) (q (w 0x1ce436b81f30996 0x50c4b584410f9a 0x23f400588d9028e 0x14644bb80210222) (w 0x10a406a85d2806b 0x21c4151884f006a 0x25dc0108143028e 0x17ac4ba40358a32))) (q (q (w 0x2e4390822900bf 0xd40af81d3024a 0x11043e686dd0716 0x840a1896b028e) (w 0x2c46c851912ee 0xd608888fd05be 0x74c62c82a300bd 0xd4068812502f2)) (q (w 0x1b743a6838b05be 0x23f40a384410f9a 0x840a1896b0222 0x2c46c851912ee) (w 0xd41908548806b 0x2e00588d9003e 0x1ce44d889c103d9 0x7e3e687c30f82)))) (q (q (q (w 0x432005c00b1275 0x78c180403597fe 0x63c414407f81ae 0x132a005c00b0193) (w 0xa5c0fd8419115a 0xc446c866512da 0x1364414800b0b7e 0x19a447e838b1296)) (q (w 0x346010851912ee 0xc844c881e505f9 0x1d341a58cb481af 0x19ac09b87cd109e) (w 0x19944b685a9016e 0x19a447e838b02ca 0x2364010851912ee 0x35c32b80791006))) (q (q (w 0x34400580770f76 0x252c26c88291a52 0x114c50e807481a3 0x200c5b582af12ea) (w 0x18402b807108c6 0x17428d866512da 0x2c33488fd0716 0x8428c897701a2)) (q (w 0x8649d800b8192 0x1c61c58a330ca1 0x25c45fa813317ad 0xb7c1ef83b3079e) (w 0x1b7439c874d070e 0xb40158a0480eb 0xb61a28d128057 0x178c1b1891d0871))))))) (q (q (q (q (q (q (w 0x1bec0c940c98132 0x2cd2068c3530682 0x263206bc38f0c1e 0x1a844e68be704ba) (w 0x436336856515aa 0x7c2088c4bd12d9 0x73411e413384e6 0x1ce40fd8676826f)) (q (w 0x4fe3e087950f9a 0x4400b801b0391 0x51e28684ff0287 0x1b603682af162d) (w 0x23e20b2c5351689 0x97a0c7c08302a6 0x64e31c863f1502 0xe74380858d027d))) (q (q (w 0xfea09fc7cd0e72 0x33420cec323036e 0x5c07241d38646 0x18d4008c0110036) (w 0x272c199837f0532 0x284c55b819d03a6 0xb4400c8323036e 0x6e105807a802f)) (q (w 0x1ee27e85310abd 0xc320f1c49d0285 0x242443e81ed873a 0x50a0f8c99d1312) (w 0x13f40a1420b9396 0x2d44e5855d093a 0x2b940a14253836e 0x69c459853304bb)))) (q (q (q (w 0xc6418883f284bf 0x82a139c1b70112 0x50a105cae51456 0x74a13bc5330a7a) (w 0x674139823d148a 0x9dc26e82d10646 0xa660db82531396 0x3920f0c1e104ad)) (q (w 0xbe202bc05700ee 0x396189837503be 0xda0efc0770391 0x80447340378642) (w 0x20d212bc41f01ea 0x6ac53242af89f6 0xb41ee84308577 0x2a60d680a88587))) (q (q (w 0x6c41fc82bd06c1 0xecc132880a8603 0xe24645828107a2 0x15a140c7df030a) (w 0x20ca080c12d0202 0x125c489432587e2 0xd860be88148667 0x7d44de822107bd)) (q (w 0x1ce40fc87df0712 0x17dc623422185be 0x37459182fe86c7 0xdd659e89b681bb) (w 0x1b7416f861708b5 0xe8e32b866b0f9a 0x240e882851409 0xc3438781fb01e2))))) (q (q (q (q (w 0xb7c0fc86dd0e22 0x2ba402840098e72 0xd440198b5880a3 0x59e3e6874d02ce) (w 0xa1647980191039 0x20aa1e7c2df0d09 0xd145c443ef8032 0xfbe1f7891687e3)) (q (w 0x26da1f9c34d07bd 0x195c43d88570696 0x1eb419d832687f3 0x31bc25a80b908ca) (w 0x140c0a143278a26 0x103e08981c887f7 0x16e241805b085d 0xa8220fc469123d))) (q (q (w 0x135c00542a189a6 0x53e00c814e8017 0x19aa214c4d31221 0x36400e4439915e) (w 0x10ee2b68c6e803b 0x5fc4908a1d1089 0xd2c02f4185830a 0x28744ab405f869a)) (q (w 0x114e1a68ab4888b 0xa3c422817f10cd 0x1744259820682ff 0x934458428f8baa) (w 0x2e7c07f424d921a 0xa1e143876288cb 0x2562234c49f0afd 0x2ccc41b44818cc2)))) (q (q (q (w 0x12162a18b248907 0x5d2243c1fb0dad 0x125e1c589ad1526 0xf420b8c1e702e1) (w 0x17cc60341e78fa2 0xe440f3449f8286 0x1adc0aa820a897b 0x2cd20aacb2b095e)) (q (w 0x5940a144c59382 0xbd635b82f508de 0x722224c1b50891 0x23b2066c0cd0e4e) (w 0x14b227dc52f0a6a 0x6c4105441b8836 0x49c082805689fb 0xc4427a44ff825a))) (q (q (w 0x1af410544f5802a 0xd141ab87168a07 0xe9e50983a68a1b 0x138a28cca130e59) (w 0x284c1db44e39426 0x14be5098572876f 0x1a223dca1308f5 0x284c11240699426)) (q (w 0xc065098300844b 0x13a0c9ca130325 0x13ec17a404f9426 0x121425a45318a12) (w 0x42c36184cb1076 0x1214264806e890b 0x1216065805680df 0xec608583b112c6)))))) (q (q (q (q (q (w 0x140a06cc0d907fd 0x30c0ad44c9836e 0x15a0adc2df017a 0x31e0958127018e) (w 0x3d607a80f10d95 0x132281c5210f01 0x37c1ff45479062 0x15261ff87b881bf)) (q (w 0x14d427d85070285 0x140e1ce85028a0f 0xa5229ac66911e5 0x68451c8ae31166) (w 0xf061a583c08abf 0x912076c0ed0849 0x19fa2b1c23d0c0e 0x15ce3368a7d13ee))) (q (q (w 0x1c5c654860f0549 0x18c03386cb0da2 0x14bc1d38d0080c7 0x32c00e406786e2) (w 0x5c2047c08f003b 0x12846a740cb892a 0x164c00e812682e3 0x1b8c25d88ec854b)) (q (w 0x23c1744371836e 0x6841698079014e 0x5b446b8056811f 0x332424280348977) (w 0x15a297c31b0342 0x5f413041038206 0x9660c482588aef 0x15e60da80790069)))) (q (q (q (w 0x31a028c10900a1 0x40606a81950202 0xb7c1778d5914e9 0x160626980208aff) (w 0x46e32b811b05dd 0x2162132c2651959 0x11e448941838306 0x160e334884288f3)) (q (w 0x2f9c5c584470ef1 0x13c450584210742 0x119c36c802d0bc6 0x111e3368657017e) (w 0x1d941cb81610661 0x27043e6834505c2 0x30520b0c66d0f82 0x9a4245848d0ffa))) (q (q (w 0x27042dd836f04fe 0x9ac175427f8f82 0x19cc20d426b9756 0x27041c584b31036) (w 0x1342c843318c06 0x11e44b3404d8b1e 0x996132826a868b 0x54e04181531215)) (q (w 0x9a2132c60304c9 0x195c177888f0c9a 0x5ec14883a084d7 0x5ee32b802d148e) (w 0xa4635a83b51871 0x70e32b81c305dd 0xabe15780831069 0x193432782690099))))) (q (q (q (q (w 0x37c40842698c06 0x45408983590392 0x20dc336807d00e6 0x14dc41340df8cc2) (w 0x20aa1b7c4d9099e 0xcb41c085dd01be 0x14e40d382af0956 0x13ac24b8813103e)) (q (w 0x180c2c3882f188a 0x19ac3e089c10f86 0x37e33088370cae 0x37c1cbc6691039) (w 0x1604267836f104e 0x37e26c8833064a 0x242a1d0c04712d1 0x257a1dac8fb0cc2))) (q (q (w 0x267220dc98b0cc2 0x1af412f43b98772 0x21bc330887e88f3 0x248c33089128917) (w 0x12ae35e84fc891b 0x13f64ad866112ed 0x78a17ac50905e9 0x5543d841e38946)) (q (w 0x2f7c08d44a38b06 0xa0c1c588210766 0x46e05d80c105be 0x2482128c2511211) (w 0x5dc0e145838926 0x195c13c417786ae 0x195c17b8c348387 0xabc2c042798692)))) (q (q (q (w 0x71217bc4d9103e 0x1b541be43498766 0x1a0422c82570d2a 0x30c23380bd1026) (w 0x204412f83590d52 0x26c42c084ab0d7a 0x19ac3e687c30dba 0x20bc62280df0cae)) (q (w 0x19b440f836f0b52 0x209c330883705ee 0x1364413839709b2 0x14c41938d2c85ef) (w 0x1b7406f8581064f 0x19ac3e684d9104e 0xe5c1b785a90cae 0x37e26c8827106a))) (q (q (w 0x22d4390834914e9 0xd3432b838b108e 0x26c406f83970693 0x1f343e187390dba) (w 0x20bc32b82f70cd6 0x198441b836f0b52 0x37e26784d9104e 0x214a17bc51307f5)) (q (w 0xbba1abc98911ca 0xb8632b82e10686 0x25da1b7c34512b5 0xee41b7866102a6) (w 0x2604330895c82a7 0x163633282ac87f7 0x266a2c9c0df129e 0x25522d0c9650cc2))))))))) (q (q (q (q (q (q (q (q (w 0xb4c0dd45a782aa 0x55410586430a72 0x22bc69686b705ea 0x63c4a541558b32) (w 0xf41b7418f9222 0x54e0a9848c8377 0x1a740318465023d 0x32a4051804d0da6)) (q (w 0x193c17182690752 0xb8440a83d10c9a 0x11743de82290546 0x1d3405f834b030e) (w 0x1e543e686dd0de2 0x19ac3e089c1051e 0x192c3b340638cae 0xa3c259838d0d4a))) (q (q (w 0x1adc34840a38716 0x8428482e192aa 0xa0c19d80a30c06 0xb7c13c811b0f5a) (w 0x1b7439c874d0f92 0x12fc14787950f9a 0x195c33587c11382 0x183421240a3831e)) (q (w 0xb8208dc04d18f6 0x47c07f83910492 0xbc417780230676 0x1f043e686dd0de2) (w 0xc25f86570cd6 0x1d6c08d40038002 0x3fe38987030e36 0x92408dc4a312a9)))) (q (q (q (w 0x193c17780030792 0x1e54000820301fe 0x70c38d86d30a12 0x12fc14787cd0dba) (w 0x195c33587c11382 0xcec2574003831e 0x77413482eb12aa 0x1b3c37e800319d2)) (q (w 0x270425f828f0f2a 0x1b740c781c30f82 0xe32b866b0f9a 0x8400182650235) (w 0x1f243d987cd0dba 0x18c05186570cd6 0x252a001c18f097e 0xc031c0b91656))) (q (q (w 0x10442f6822e8007 0x11bc0b28143089e 0x8428489550d6e 0x1d4c3d186030002) (w 0x1c6c38e804d01fe 0x1f3436e81c30d9a 0x270425f828f0f2a 0x63c32b866b0f82)) (q (w 0x28c00180630aca 0xe06f859309ae 0x220c29687510ef5 0x192c339858f08e6) (w 0xe3c35086a5032e 0x27043ca860f0752 0xc32b866b0f82 0x37c26b818f097e))))) (q (q (q (q (w 0xe06f82550b26 0x4444aa853102a9 0x135c0c783c50b0e 0x164c00185a301be) (w 0x18e2d3884a809b 0x168c026842d0961 0x164c26b80030b3a 0x1ce424384088007)) (q (w 0x195c2d5866b0f9a 0x24940018255031e 0xe06f859309ae 0x37c001848104a9) (w 0xc06f89568007 0x13620489488007 0x2132051c4811291 0x13ba07fc85b0cc2))) (q (q (w 0x1b740bb411189e6 0x46e3e189b10f9a 0x252208fc59f088d 0x5de06f894f0cca) (w 0x37c4258c851295 0x1f205fc0b9017e 0x142c55680cd022a 0x212c4368a030332)) (q (w 0x33619d89491222 0x1b7430f85870f5a 0x146c52383810f9a 0xcb44e0866d1596) (w 0x1f043ca8c550c06 0x6662d186570cd6 0x11d43bc80cd1175 0x146c010819902f6)))) (q (q (q (w 0x47c19684510702 0x180c5238acb18aa 0x46c30f85870cda 0x1f0c4d887cd0dba) (w 0x1ecc3e089c10f2a 0x195c2d1866b0f92 0x12ac42540cd8146 0x11e4436411f9222)) (q (w 0x844a4817b9222 0x336066819992aa 0x1ce416f8ba101d1 0x1343e089c10f9a) (w 0x19b43018c551566 0x135c06680bb0182 0x1f0c4d880df0006 0x168c33587c10f2a))) (q (q (w 0x28c0cc81770cae 0x23e205dc4d701be 0x2e8a060c91100a6 0x2ea066c4550bce) (w 0x2ee06f895109a2 0x3a62ee85af08cd 0x270c010811f1291 0x47e4aa804d073a)) (q (w 0x2acc20e82cd1595 0x11444d887951382 0x291c33587c30f82 0x195c30f86030b46) (w 0x5dc08f81998cda 0x2ec26b800301be 0x2ec06f80a28177 0x2ee26880df12a2)))))) (q (q (q (q (q (w 0x253c08fc65f12b1 0x2fe26b80be82ef 0x14ac4d889250ae5 0x1ba43a485cf0a4a) (w 0xd3432b812f040a 0x2374253818c83bb 0x142c2ae88f90d7e 0x1a7c0cd85390cd2)) (q (w 0x7744a4886d1096 0xd341e286790cae 0x2374026418d8d2e 0x37c32b818d030e) (w 0x134405f834d09ae 0x135c01080030176 0xe06f84d10146 0x1f0c32b811b0585))) (q (q (w 0x2aca05dc7cd0dba 0x209205fc6850c9a 0x10c2001c00301be 0xd342ee81350172) (w 0x1c3c5da893881bf 0x195c64b411b94fe 0x25242da895c831b 0x257a101c66903bb)) (q (w 0xdba102c6670cd2 0x99601089670846 0x772053c2d3014d 0x92a134ccfb0cca) (w 0x9e436b83b3015a 0x1f4c3a687390162 0x11a42ed809f0fb6 0x100c17682ef039a)))) (q (q (q (w 0x311432b838b069a 0x27e33682df0ad2 0x1f9c0e9843d0339 0x2c600182d10d7a) (w 0x27c125c65f12d1 0x25840f080b11226 0x25941fb88fb04ca 0x81413480030042)) (q (w 0x2b45eb42c38cca 0x1d2439882790766 0xd34201807305de 0xb7c62286570716) (w 0x132448c40ad8cda 0x260c2b480ad059b 0x14c44c440ad8006 0x257c4c38901015a))) (q (q (w 0x9a4161896d0836 0x81619c80ad840a 0x43c02b82bb0391 0x812134c0c7020a) (w 0x187c65242058cca 0x92a056c205015a 0x23ec33582058866 0x257c62286570726)) (q (w 0x67409982988577 0xc8c16886bd0622 0xaec02389130267 0x844af896504ca) (w 0x8a2023c0ad0006 0x46462282a302b6 0xecc16f86dd0006 0x19ac3e687390716))))) (q (q (q (q (w 0x1134479419d8cae 0x199402342299212 0xd240ce83568533 0x1b744d886691202) (w 0x19ac3e687c30e72 0x2b400181190cae 0xb3415dc41b1306 0xc14c82c3930e)) (q (w 0xef2023c021008e 0x21ba14cc00301d2 0xb3600182a30a5e 0x31c1ad807714c9) (w 0x21340d680030636 0x257414c836f059a 0x259c27b80030042 0xa664ae80210532))) (q (q (w 0x37e32b80df18b9 0x187c06f878f12cd 0x8414c896912ba 0x198c1918544859b) (w 0x25a41668913144e 0x11c05680030532 0xa6433282ba8533 0x245c0748844859b)) (q (w 0x9a6191826885c3 0x722171c6650531 0x31c082810f0622 0xc8c0db80e910a6) (w 0x31e001844d1312 0x2462175c2731201 0xb341718979018e 0x106a023c299008e)))) (q (q (q (w 0x223409340c78cca 0xc8c0db84f50622 0xa6402380c6859b 0x78405840478042) (w 0x23ec33582051226 0x25941fb82650cce 0xc622865712be 0xa023c047015a)) (q (w 0x11c33280470586 0x213407384ba808f 0x1f3439c819d1042 0x2b400186570cd6) (w 0x257c33388fb05be 0x21341ac808a840b 0x244c1b787e71292 0x92a14cc0030232))) (q (q (w 0x2b44af8299040a 0x9a40014047808e 0x9a63328046840b 0x1f0a14cc2eb0005) (w 0xd6414c866b00e6 0x2624102866d10a6 0xaec48c844d036e 0x11c056865704d2)) (q (w 0x8402380c70006 0x3ea056c37b008f 0x15ac23887db00ea 0x29d4267894d12a2) (w 0x10cc1a684030cd6 0x11c62286570cda 0x11c01e843f0716 0x21c13b8252818f))))))) (q (q (q (q (q (q (w 0x11a043c1b70d7a 0x4cc00142699a82 0x1a5c01080c704d2 0x10cc21c40ad815a) (w 0x2552063cc450cae 0x11c0568133899e 0x21cc15a8a22815b 0xc6c2bc852f100a)) (q (w 0xc30f8a190b5e 0xe44297887284d3 0x83420285dd1506 0x195c1a682690cd6) (w 0xc0238021188a 0x140443e42698c3e 0xc6c2bc852f101a 0x195c1348ae71212))) (q (q (w 0x11c010803d0c3e 0x6842b042698006 0x9ec43e84890a36 0x2bfc3d986d7124e) (w 0x1f2439c80fb1382 0x1d0c33587cd0f82 0xe2c0638ae712fe 0x195c1e286bf04d2)) (q (w 0xf430f8697188a 0x31e00180470042 0xc139852f10cd 0xc4466b82a481f7) (w 0x3ec4798865036e 0x3ee001811913d6 0x8407d815f0595 0x24843f382e081f7)))) (q (q (q (w 0x3a41aa42698006 0x1edc15240e98aa2 0xc8c188810101d2 0x8401e81a104d2) (w 0xb2c0638003008e 0x2b9c66040e9808e 0x3ec07488c3121e 0x11c32b803d018e)) (q (w 0x5da056c0ad0c3e 0x11c05680c7899e 0x35441e8880815b 0x5a074c0030172) (w 0x133c4a840178d6a 0x199c6bb843f013e 0x27e0568047007a 0xf40f080b11a81))) (q (q (w 0x27c0238021015a 0x3ee09980468163 0x40604f80b1083d 0xf6408083230549) (w 0x3ec165815f0342 0x2b42b3809f0162 0x27e00180470042 0x27c08f84cf008d)) (q (w 0x49c242812a813f 0x1aa442240ad8006 0x2c600180b901aa 0x27e023809f1351) (w 0x134c05140fb8502 0xbb40e282ee8203 0x47e00181190cae 0x161c04f86651491))))) (q (q (q (q (w 0x5de2d785548257 0x1d1c02489ad02b5 0xf044d28a4f11ba 0x195c0c5834b0436) (w 0xb7c0018119188a 0x6ac10240498716 0x134c524884b0317 0x2f406241ab8006)) (q (w 0x25540bb8d0b1722 0x156c2ae84890d62 0xb7c08c8c450cae 0xc0d08721069a) (w 0x3164df886d0a7e 0x2e744258d250e35 0x1ce406284ed0a16 0x26c4622895100ea))) (q (q (w 0xa43e487b30f86 0x19ac3e686dd14ea 0x255c1a688810cae 0x3cc1d94075807a) (w 0xb7c6228075000a 0x29d4014873912a2 0x195c33587cd0dba 0xf44ab834d1102)) (q (w 0x192c47080c4800b 0x145a8889909da 0x26c43ca87b314ea 0x1f043e487390dba) (w 0x195c33587cd0f86 0x255c1a6895105be 0x18d45164005807a 0x1ac40d085331396)))) (q (q (q (w 0x2d7c31a8d1a80eb 0x212c0bc80b91142 0x21b404887e5079a 0x33ec65286b100ea) (w 0x25644ab834d000a 0x27c01084cf1222 0x4ac32b80031492 0xdc44a64005807a)) (q (w 0x133c0eb84ed12b2 0x2ac014828916a2 0x15c4dd8a750656 0x229c163833b06fe) (w 0x2e418081d307ea 0x26c44de84e90702 0x1f343e187390dba 0xf416f8c450cae))) (q (q (w 0xc8c0db80ad01ce 0x5c6b440918006 0x5e0958003194a 0x5c3358091087d) (w 0xc4405683d905aa 0x292404f8021036e 0xc01e80050646 0xf62002c3030cae)) (q (w 0x37c0b683fb07fe 0x22940ac85a100ae 0x14fc00189130a16 0x47c183401792d2) (w 0xb7c203838904ae 0x19ac3e686dd0e72 0x2461a686570b52 0x11fc2ae81b51001)))))) (q (q (q (q (q (w 0x31241b185db06be 0x16840f480130d5a 0x256c4b4826512ce 0x117c5df40c58006) (w 0x30042d086b10c6a 0x4944008057077e 0x684489830305d2 0x37e4b4853f0006)) (q (w 0x2d441318d5707a9 0x39c4de83830512 0x5c42680bd01be 0x24453a886f0052) (w 0x314098834d0e42 0x31144898a4912b6 0x1f0c4b082df0006 0x1f3436e87390e9a))) (q (q (w 0x16a433587c90f66 0x195c002841b0146 0x25ec00740178256 0x28c00b83c50646) (w 0x2b2002c003000a 0x3e00180350206 0x14cc4e586350285 0x256200bc6b10342)) (q (w 0x133c47c80358cc6 0x9cc49740df800a 0x40e331896881e7 0x1606f800511f6) (w 0x149c2918d571785 0x2dac49585cf08b2 0x311432b820d0986 0x49206fc38b069a)))) (q (q (q (w 0x235c16d805707b2 0xc0d080d50a16 0x24c10980ca82b3 0x29c16983d9020e) (w 0x9643ff8079011e 0x254443681591096 0x37c67d8ca50b52 0x350409580031186)) (q (w 0x13340108d77013e 0x24e01e843f000a 0xf646bb88c3059d 0x840db8311015a) (w 0x24c1918005099a 0x24e01e843f0006 0x14bc6a08261059d 0x3c0d6845302f2))) (q (q (w 0x133401080030636 0x24c0798093000a 0x24e01e843f0006 0x116426f854d04e1) (w 0x8342618b6b0f82 0x16a4048892b0cd6 0xd344b08c450cae 0x332a04fc9490716)) (q (w 0x14bc007886f02f2 0x1f343a68a4912b6 0x195c4a485a90cd6 0x27c47d831b069a) (w 0x24c095800512be 0x36c056400f8006 0x29244ad8a270622 0x16a433587cd0e72))))) (q (q (q (q (w 0x257c00286571292 0x3c48983230256 0x27e16f80030126 0x244c04f812311f5) (w 0x3e0498003001e 0x60c52487e712b5 0xc489819d013f 0x25242d48005001e)) (q (w 0x29e095809312be 0x252405380830b01 0x29e049800f12ce 0x15e44b2804b1001) (w 0x1ecc524895b04ca 0x1432b866b0f92 0x3c05382510636 0x257c4a485a90006))) (q (q (w 0x1602002c12b0126 0x24c4a48005068a 0x99c38e4005801e 0xe44499837d02c2) (w 0xd343368c450cae 0x1f0c4d887cd0e9a 0x12e0be8a60801f 0x2ac1d9815b0afd)) (q (w 0x49403e80570702 0x122c08581a10a72 0x120459583b90122 0x1eb405c835d09fa) (w 0x262c1da848d171a 0x1ce425f8119188a 0x195c33587cd0dba 0x14001812b0cc2)))) (q (q (q (w 0x4945ae80568123 0x3a443e8859032a 0x39c25f819d0006 0x19ac3e68739108e) (w 0x15e04880050cae 0x12dc039850b08a5 0x1b743e1866d0162 0xc9c42b40938f9a)) (q (w 0x1f3436e8003143a 0x3a40c884b6814f 0xecc08f805f014e 0xe2c0ce8847092e) (w 0x1b7439c87c105be 0xc32b866b0f9a 0x29e00284bf008e 0x1ce408c834911f1))) (q (q (w 0x1f0c4d887cd0dba 0x10a414784d30006 0x195c33587c11382 0x2c600284bf0122) (w 0x134c02b8a1d1095 0x10a425f819d0162 0x15e00280030122 0x1a4c1fc85ef10a1)) (q (w 0x11641178957143a 0xae4248855309da 0x2b54389802b0e46 0x2d9c07881ff02d6) (w 0x3ec2758c8b0a42 0xcf402b815f030a 0xecc51e811f0676 0xe2c0ce8279108e)))))))) (q (q (q (q (q (q (w 0x1d343e48c4505be 0x1f3436e86f90e72 0x134c00187cb0f06 0x1f044e08429051e) (w 0x12fc04886570cd6 0x134c47c80b1000a 0x10645bb89068057 0x193c4328a39012e)) (q (w 0x210c69882ef0546 0x24245958a1d0172 0x1f3436e8003014e 0x195c33587c10f2a) (w 0x1425f80470122 0x2daa02bc02b0042 0x1a0422c8391001e 0x19b42388657069a))) (q (q (w 0x210a007c7c31362 0x1741c0816d0d56 0x14e455e842f00b6 0x219451c810b0342) (w 0xd3434084ed001e 0x15c336834901ae 0x1ce408c8c45051e 0x1f0c4d887cd0dba)) (q (w 0x195c33587c11382 0x11c04880030256 0x140158021097e 0x2cac11384ae801f) (w 0x23cc20f80931242 0x2440158021001e 0x157a007c6570cd6 0x11143fa402b88de)))) (q (q (q (w 0x15e2d4812b0006 0x15a02dcb471311 0x16c00284bf0092 0x12fc09580030092) (w 0x252a02bc00f000a 0x168c2d4895700c6 0x1425f8057008e 0x1b2426d4063801e)) (q (w 0x80407888dd0052 0x1dd4617817d150e 0x311432b80630696 0xe2c16f80030232) (w 0x12fc02b80470b52 0xaa014c00f000a 0x32944a5886d0d6e 0x11c2d4802912ae))) (q (q (w 0x12fc095800300ae 0x3a014c00f000a 0xa6014812b0f9e 0x3c014812b1ac5) (w 0x2cd43ee811e8053 0xd3410085890e66 0x1240a8838b05be 0x4ac00284bf07ca)) (q (w 0x252a015c029001e 0x16a409587f50fce 0xc00284bf008e 0x1d1c2c484c48093) (w 0xd3402488f70eea 0x1425f80470716 0x21b40ac894a8093 0x96404787fe80af))))) (q (q (q (q (w 0x21b408580570fea 0x33ec652894b12a2 0xac02385a90092 0x1425f812b0006) (w 0x4ac3e78029001e 0x3c0958d63001e 0x1984095800f1ad2 0x1a1c23d400f800a)) (q (w 0x346c24482351606 0x139c2a98335176e 0x12e405b84ed0556 0x1e40bc84b7179a) (w 0x4a4056822b0392 0x148418380e70886 0xec42a582df073a 0x1400a801d0646))) (q (q (w 0x160443640298006 0x1e0c1d880290057 0x19ac3e687cb0e72 0x3c19180050cae) (w 0xa014c54b0006 0x1e92024c0050316 0x3c09580290282 0x21b403985968053)) (q (w 0x134c0d583b106b2 0xc8c00280290cda 0x12014c003001e 0x2162014c02906ba) (w 0x4da02bc84f089a 0x2f3422d82d1092a 0x740db896f12e6 0x311400a8443015a)))) (q (q (q (w 0x39c0018323000a 0x29e418383b303e6 0xa0c36e839d09d6 0x11c16f87c10f2a) (w 0x1f243e68739097e 0x12402b86570cd6 0x21f202bc003000a 0xec400e88711656)) (q (w 0xc1918005002a 0x1d74286405780ae 0x162c078875f0dce 0xecc29585250ba2) (w 0x8b445c8a79060e 0x1b7425f8c45073a 0x1e5414187c31362 0x1f3439c82df0f82))) (q (q (w 0x19b432b866b0f92 0xec441c4063800a 0x1240018323000a 0x1aa405c84fe8093) (w 0x276c19180050092 0x1b7402b80630006 0x11c32b866b0f9a 0x252a024c005097e)) (q (w 0x16a42d189550992 0x1425f80470092 0xb3427e40478006 0x12fc0018029008e) (w 0xa600780050cc2 0x218a023c54b02de 0x5418880ad020a 0x23f400781b70646)))))) (q (q (q (q (w 0xc0028029008e 0x16a002c0050cd2 0x4642438349033a 0x1f3436e87390006) (w 0x270414787c31362 0x1432b866b0f82 0x1994214854f097e 0xf7a007c4bf0202)) (q (w 0x13f448a838b00be 0x1f3425f800311fa 0x3c00286570cd6 0x354642800f8cd2) (w 0x317c09340158006 0x2abc1108c6903a2 0x311415183911086 0x1f3436e874d0006))) (q (q (w 0xa600286570cd6 0x11e41c819d10c9 0xe4401485571085 0x1ce410a80470546) (w 0x1f044e0828f0f9a 0x19a400286570cd6 0xa625f800f002a 0x1872023c09b0009)) (q (w 0x3fc1a58657136e 0xa433084bf0916 0x15400e4029802a 0x28e410a89c9024e) (w 0x3c01481a10216 0xa633480050006 0x1eac33a8343062d 0x7e418383a301e2)))) (q (w 0x1f0c62282df073a 0x195c33587cd0e72 0x219c29a8049800a 0x19844918015108a) (w 0xac0291236 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1245237),(2,434216),(3,51509734987502575441508606129801043986),(4,589386673887635209275681810220122175168536),(5,15034146841),(6,1491011),(7,1008924526916730933),(8,119860593524789),(9,9335079445721493610551),(10,968379483604975669),(11,1148550411231420569),(12,12953264180),(13,52896666505286962776145960),(14,10268876934),(15,7646782895129722629470302453030934),(16,1835104),(18,123709890871368),(20,968379479980777525),(21,15033679902),(22,11363757363134139375636),(23,16107962480),(24,1122437),(25,100609676443681),(26,12281954376),(27,8449572640197643239464),(28,103366375186484),(29,103366442131508),(30,2072663),(32,5111761501465224958596606862622853),(34,49187399159698885837442717665382965284),(35,468410098931441681),(36,38387305950912704095182877),(37,314474553190408538990575869981),(38,5771952182),(39,2854841154338435430052141143006591826502295687),(40,57430765657760714324123794),(41,1013416031312281672),(44,122060220457095),(46,122060220211335),(50,3300654586387551407578436753094382396029157380),(51,633901773564526867605167014047),(52,8892344059559383654452),(53,6004068655181478970210804662829081),(54,89464311009560253713162257),(55,42041703714524477888888233191432986774),(56,4259959615288764853431135390722284227186360375),(57,15385147574501423636533),(58,9408924968807797301320),(59,84121834528808),(61,9445881507354026573984),(62,69521425950588288814538902),(63,6936804518167793008680),(64,7564011834922329342097),(65,139103321989175),(66,138548733771828),(67,1085491218207727769),(68,869295344135118995),(69,4564072057493280217133949548724248),(70,370272078236985594391291418254612587675654),(76,309519165997544756919495245870),(79,963854441219014684),(80,4237311749177297981555786200275051154778791982),(81,8456421448),(82,12282273918),(84,8301863581822665949236),(90,9445746397715199697049),(93,7646777939440113735230506683187220),(95,114859316620751256066301993),(96,1013371493641879606),(98,500931203512399315343154318896169218400309),(99,8456552535),(100,28135300469020532069232304747031250388287192449030),(102,7708197100479039342841568797958221),(103,10000425012),(104,170158797678685654460486787048509582540816),(105,13208422760010325221414),(108,15369183365),(110,8117414157133615767604),(112,10537312308),(113,15369019444),(114,1139511322648936488),(116,9297830106673059389493),(118,807162900397206027469699883031),(119,1013431975908974737),(122,14647012062339440762884),(123,106115154288692),(126,2311098318539975500004593827976873029357917255861828567064),(127,85770363387932),(128,8456511574),(129,117660026126422),(134,34897343597550057887119129673395410492580658888748),(136,123315045764145496264917058),(139,1026921880848900244),(141,4605591219357950331808006751546231492404748329),(142,933445176853336177676560818217),(144,767554863178799545422083964932),(151,11806488200064943775769),(152,762635747376518423623556849717),(153,16107044951),(154,126035977494082992298827836),(156,8080520668986331078804),(157,123709756219444),(158,513166913346796725143889849449263965683777),(159,7647018130938571204382199099236383),(161,14631420108),(162,5131989429918645420378743582654611),(163,139103322218702),(166,125354526973976),(167,123158254747672),(169,567521729212760128),(170,626466576952123665614415667240),(178,9445818456959310553295),(179,113948010570021857602674729),(180,11806208975238779346969),(184,4888573283318027548572236979077265),(185,35062685984355792753778705),(186,1022603457747123634779745738814),(189,8892344071646494588958),(191,864778000343506977),(193,117658214170652),(198,1387216441396600882),(199,139094663954496),(201,633898146676459637213073375418),(203,38387674885799675508809753),(204,38388006967747942606610463),(209,963870935839588416),(210,9445746396615620681873),(212,125904350126132),(217,1004420928095117408),(221,1139528361791193152),(223,2531914614652288398279967414757634433193747661024521240580),(224,1459208065542299657),(225,1387144423317872660),(227,3837386693623241170985),(228,9798992004),(229,124826203083700328024465463),(234,89464348029139843910254597),(236,1657456611449176161),(237,10773132750418941878276),(238,125358687723606),(239,689131016531525672),(241,132506252427473),(242,125905154768936),(243,38387896201692564689485856),(244,139103053725792),(245,314474553190408538990240333853),(246,93696436957029485011869727),(247,1026915284114505769),(248,6288175926842787762340842975961129),(251,13208377720165357707305),(252,11437229051169969790983),(254,10201341976),(257,125356607348822),(259,7181353014),(260,100617059360808),(261,1153054010859249824),(262,4686036008454570442812),(263,100616522227752),(264,8322211912),(266,864792845494951977),(267,113945944480639660375973929),(268,6287943164191462237342469626044425),(270,11806488200064071442464),(273,8456593494),(274,626470506219318860588716105780),(275,851262250169065525),(276,68010010273013839327395894),(279,59380540940356),(280,15436873830),(281,1711473419906539573),(283,12282167320),(284,33854018585813373099032620),(285,6789194543930004275240),(286,8560118009300832780328),(287,864792845495762985),(288,519972560624358358756936039308879915761708),(289,522476387559612454),(290,8560118009300698333224),(292,124826276857169123924754470),(293,127007955337302),(294,2256072900093568039018618189265635848134810929226922139678),(295,11437553313092523515929),(296,117659959001142),(297,9445818456959444590745),(298,16980295752),(301,103365100068916),(302,77380144799409572540940448),(303,9445818456958974828703),(304,38388006850631809420754975),(306,8892294497969222975574),(307,940931148534693700615275003949),(309,285874471558512055173307883804768045178840864291717126),(310,475423987114025727991257014313),(311,77378373754336014173110312),(318,140754468872411),(319,4203863353970744408344752667979613792524165150),(322,819690320177823768),(323,33854018585804027250221100),(325,1153045214564720797),(328,1148548761964257439),(329,126035128889807458126962729),(330,1035947775090065607),(331,314468205850141137079292583977),(333,113948600771251126374162473),(335,314474553042879622396837797929),(336,1245281),(337,4685941404821157568541),(342,1753113),(343,1013416029232005144),(345,6973594403180871426110),(347,105560700166208),(350,106114751782952),(351,132503030849576),(352,15089999660526313381934),(354,596749970605233053198351302801),(356,628949710179337841771832590396),(357,711638567696916533),(360,132504104607784),(363,126035202730826948493983789),(364,794711),(366,14362542104),(377,108203546837467422882455593),(378,1139543211977195735),(379,16980353230),(380,103366442385460),(381,103366442254388),(382,101166076821556),(383,103365100077108),(390,11437445230550093045801),(393,101717106917416),(394,101717107744820),(398,106115287646248),(399,2535581007851997329148947311476765),(400,101715093651496),(402,131951596740632),(404,131957033582633),(406,314474553079809162984198832194),(407,1396149423549374486),(408,37728913816895894286085228316877287660149868519454),(409,139102582915136),(411,17046683745),(418,1013427572224737344),(419,933445177628144475216412164125),(420,63144618109370088187492708551080976408),(426,10469695516),(429,824242854582845526),(431,1148541615004549206),(432,3837215530447645433885),(434,139100906020916),(435,1835033),(436,106115557072948),(437,106115556941876),(438,1013430876330254481),(439,963838496421363776),(441,6490928210869684846859246690033712),(442,5111553492475164001366964493869085),(443,139100570230836),(444,517290344743235863483545615603144143151137),(446,123315119551120690450546719),(459,118207700975640),(463,12885426201),(464,963839597006733376),(465,2150192929464553828238399742648326),(466,14698127513),(467,106115691282591),(469,14020088513049668362285),(471,138546787024920),(474,100064014549046),(475,105015642783903),(476,138546921832534),(477,14765203508),(478,1013427574170894364),(481,83571205922840),(487,11363757329598632009769),(491,881489780646695517812570234948),(492,87421443301508),(493,126035128849273409461723177),(494,33853944789819433645621292),(495,1072091135268264128056886992937),(496,93695551328666361425813529),(497,933471774069917914814214496297),(499,828746452464836669),(500,38387896246749454301323311),(501,4686036008454570442844),(502,277332120254960645426268094510),(503,1026875694917255192),(504,14020088509750529450037),(505,1072093857232939668389298085929),(509,125352782102614),(510,563005483121025065),(512,995365345026703420),(518,4612154428526923341853),(519,968361341193601156),(520,1459208065542299652),(521,125907839983764),(523,125358017388676),(525,126452293746774),(527,16107700288),(528,314474553079813667132507963450),(532,12885696576),(533,114852565098911132782436397),(538,1072164286016540534145626316841),(539,35062686128476479797141521),(541,13758570548),(543,16912449623),(544,25233784933),(548,8301863579623441440808),(549,4685968447310448222249),(550,1139534415212847257),(554,14020088513050675093573),(555,21104030021522241047149958414679425055),(557,6247244621162348395399592877989894),(559,1153045214564819104),(560,115464222261430136812830767),(561,14429265961),(563,4686036004056255078429),(566,4685941420764680347686),(567,1153060607929049303),(570,1720444885033148487),(572,1085491219684401311),(573,9335137998563561824449),(576,14429438024),(577,1143996227424321560),(581,86869875015710),(582,105561572687936),(583,968375085693083795),(585,139102583783488),(586,132506789388328),(588,2150170654704944627616125928456236),(591,9335137992517053268174),(594,13154590772),(596,16913186940),(599,139104395993276),(606,38387896201692564555038751),(608,9445746393866841620625),(609,572025879132864572),(611,9335079445721493717047),(612,1085491219684401305),(618,886432171444096440866301599842),(622,132506789404712),(624,111225787599526599590420497),(625,139100905914420),(626,2311098318539975500004593827976872122515978592300271124504),(637,1031448024693047511),(638,123153758814294),(641,314466089824173472353328816150),(642,9335137992516650319958),(643,1031448024693031127),(647,10268778629),(648,8449572640197643255860),(650,824242853374230568),(652,106115557081140),(655,14093884496543895789647),(660,2088985),(664,1139543212245655767),(666,118210385412150),(667,118207701368856),(669,4543735175809477337035644383428648),(675,519972560380954578862362613454221724680231),(676,8449293414275994402840),(679,12214607926),(680,15301640279),(684,125354795409436),(689,574473698252265859756737200168),(694,10268876852),(696,846777895284269108),(697,517250301749847984589461162467229849583644),(698,107599010140684363212816420),(699,38388006850631809420746781),(701,114854741931810369227882548),(702,4685968447859532750873),(704,1835081),(705,117660630089792),(706,14362001433),(710,1892377),(720,131949851967574),(722,8456306713),(726,38387674926353516323389502),(728,314474553079809161884552962114),(745,125358151278740),(747,12281954406),(748,17046683673),(751,21104029996757999467943174895263260718),(752,111234310058345647269781549),(756,933473892936837304670130462761),(765,55616491349508640773226512),(766,1143996227424518168),(776,81922609283096),(778,1013430326641549465),(789,8302025743298779947167),(794,9445881516150522241184),(808,21104030011616605112678070520719589436),(842,4686036001856560750623),(852,11363757329598631878676),(853,1416267478904535608512830372912762623734562845),(865,968387732626989209),(867,11437553313091718209561),(871,1751958533056086060),(877,1657386792460492841),(878,3547445),(879,633901471333153050184327233708),(880,3318031),(882,3547409),(887,314474553190408538990240464925),(890,63473212974265539158703144723340951583),(891,115466288296759797763022903),(895,126035128889807458127282244),(896,113945095885355379990126633),(898,3252519),(900,1139543211977056444),(903,11437445226701668032534),(904,3547433),(905,1769972931565568044),(907,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(912,11363757335096324431892),(917,628949710585643654533508235424),(919,314474552747736215318614499350),(924,3547447),(925,8301967182756440096913),(927,14942340130748496445506),(928,1013398437112299536),(934,3547457),(935,15637717140),(940,12728730841903350251586),(942,1787978535861379090),(944,14610298737421724516418),(945,33854018585804027250196524),(956,2150173131189928875084353894891550),(958,1580821747216007212),(961,3514721),(963,13135216812939207835715),(966,3416421),(968,16912679036),(970,3383655),(971,3449191),(973,1085494519158644788),(975,37783433390982034291671069),(976,7896071240446439505981),(983,2535603292889062655211326757535792),(985,3481969),(1003,4280113035200017334304),(1011,15100780697),(1036,68009973226387908864745525),(1037,124826276857169123924820030),(1041,38387674885799675508817951),(1048,1720444884026400827),(1059,11437553318590417379350),(1060,15301681193),(1070,4686036001306804994089),(1084,725163659088871452),(1093,1013416031312281687),(1098,11437373174605322534943),(1099,38387674885799675508809757),(1104,123708212748441),(1109,86321931657268),(1112,96718677764131257546350633),(1113,9445746393866707402911),(1115,15100780596),(1116,572025879535616062),(1121,4686035992508094652447),(1125,14020097521898996146268),(1133,314473646274561299195126587417),(1135,89464680079549716725309476),(1140,16912449561),(1147,11806208975238309601309),(1154,2576143351784017126993728188547103),(1159,11437553330685045284895),(1173,4280113035200151650336),(1175,1835095),(1177,38387674885799676314124319),(1178,15369732301),(1179,869298094457782324),(1180,108202919607636518030991401),(1184,8191075032088930598975),(1185,1144014365272825887),(1187,35063018201395003960590353),(1218,8412706192894408761396),(1231,11806208974138932191261),(1232,1720444885033271358),(1233,14093884498192558907423),(1237,833201118925619224),(1238,3383607),(1239,14093884498192760234015),(1240,3416445),(1243,35062685984358542472372253),(1244,13909417049207180025878),(1245,1711506404651393084),(1246,1396149973036736534),(1248,3383679),(1252,8301863582922177691784),(1253,1153054010859167904),(1263,139103321661492),(1264,1148541614803132575),(1266,101166076862516),(1272,127558717841460),(1274,14093884496543291547703),(1276,1153045206041075745),(1279,103366442246196),(1280,100616321048628),(1281,1080989263283986504),(1284,262470492037476332793191841836),(1287,113945944534685604750417968),(1288,55616491349508644800217118),(1292,1080989267109158966),(1294,16979828889),(1300,725163654659670032),(1303,3449209),(1306,125354929627166),(1308,1013428126947205273),(1312,140204712927420),(1315,572025879736934462),(1316,1753185),(1317,968358042658701342),(1327,11437553318590417354790),(1329,11806425149670295044137),(1338,11363716799950899028004),(1341,5152281742740121736583994464714894),(1343,124826276857168573564903465),(1344,128108541542441),(1345,8855464076159572877366),(1346,2576128491667288936085707345477676),(1349,309521886338974364513270726688),(1351,122060220710935),(1354,107598936367221066481573956),(1361,11437373174605322436639),(1363,761877),(1365,8855148793948214386743),(1374,8302025743298712887456),(1376,15301746793),(1377,125356540239926),(1379,16980385988),(1380,8195039304452853096163089016373292),(1384,869283245211238424),(1385,869283249036984348),(1388,14093884498192089145375),(1396,828750302635278469),(1397,9933234309),(1401,111225344855152482161532969),(1406,15435898921),(1407,15237582609869884022815),(1409,1153060609002873020),(1414,206716575555625),(1417,139652339056665),(1419,10920936392637465042952),(1427,16913301621),(1429,16980385940),(1434,1720444885033402430),(1435,14093884498192089227295),(1436,9297978754048064987190),(1437,9298194926832661831741),(1438,1134992872836702269),(1440,16106987561),(1444,819741998432395327),(1451,115463853326531619520241689),(1452,11806425149670160670752),(1458,108202698242202934377373737),(1459,14093884489946423025695),(1461,572025879132880958),(1464,11437373169107428777991),(1465,9445768917363543564448),(1470,1657386792460812368),(1472,14020097521898996146236),(1474,1711436585663029340),(1477,1720444884831576111),(1482,13134604256868827963428),(1490,107598678058756989990314020),(1491,210015244607582),(1494,11806488233050628382752),(1496,108312969494662),(1498,118203875909655),(1503,981902380337037398),(1504,8191322730618124664967),(1507,689119468974743604),(1509,122060219670551),(1510,15302033540),(1512,314474553190408538990576066592),(1514,125909182554260),(1516,122408425186410819356295234),(1518,8228216242957416915008),(1524,8486502191235196960902),(1525,1144019320927789214),(1527,1139543212447015076),(1542,1013428127551135879),(1544,113945944521174806136946767),(1547,9445818456959444263057),(1550,828750302635262087),(1558,107598678099293235598630948),(1562,11806488200064943972400),(1563,1396198901304148006),(1568,62129655554115),(1570,67),(1573,1013431976714305617),(1574,887310291930628229),(1576,1013398437381013534),(1581,262474118076930293647676858374),(1586,16980385925),(1596,14093884498192558989367),(1598,1153045214563803169),(1604,1396180210076278806),(1618,16108011625),(1629,1157557610485874752),(1634,945897415875457571913424764975),(1636,8301863596116719902868),(1637,11806488200064943783967),(1638,77380144848943670346776751),(1654,9445746396612265189471),(1661,15436906601),(1670,10201260056),(1671,1245271),(1677,125908712800453),(1680,11437553313092724973609),(1692,17046683735),(1696,12885614656),(1705,11806208965891655467037),(1710,1035953271506542656),(1711,125357211328576),(1718,83569930985496),(1719,1080989267780247616),(1723,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2741924 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72418680b31281 0x49c574891900aa 0x85447986651392 0xa433587cd0e72) (w 0x42c51c80050cae 0x5429c80030342 0x12007c669001e 0x21c2007c00f08c6)) (q (w 0x13f44b688fd03da 0x1244294015800a 0x10d41ce88728053 0x1f3439c8005061a) (w 0x1f043ca87c30f1a 0x1f3439c811a80ab 0x195c33587c10f2a 0x2c0a02bc603000a))) (q (q (w 0x36400e81c9028a 0x1c3c02a80e7009e 0x1f3439c8661000a 0x9f40018a1d089a) (w 0xa2027c00f0d72 0x287402788751306 0x7c432b866b0006 0x198433587cd0e72)) (q (w 0x1602027c0050cae 0xc341c0807d0a72 0x1ce400289571312 0xc0cf810b0f9a) (w 0x89c0334055801e 0x1ae4001819f096e 0xe9c2fa847a80b7 0x1b0c2a1829500fa)))) (q (q (q (w 0x9f402d851305ee 0x67c08580550d72 0x19ac02ac00f0006 0x116a027c04f0cae) (w 0x7e40048399039e 0x287407f80550916 0x26544c583b9061a 0xc08c8c45009e)) (q (w 0x1f3436e8739097e 0x1432b86610cd6 0x26bc015404f85be 0x19ac3e089c10a96) (w 0x132400a402b8cae 0x3c25f80030056 0x195c33587cd0e72 0x113c1ee402b809e))) (q (q (w 0x1504088801107d6 0xe5403e871d0a86 0x10d428f82430702 0x311432b81fb061a) (w 0x27043ca87c30f1a 0x348436e83cf0f82 0x19b43e68739000a 0x3c001819f0216)) (q (w 0xfaa02ac54b0462 0x113c25a83dd09da 0x15040d9896b1a36 0xe5403e85390a86) (w 0x195c18684350702 0x1f043ca87c30f1a 0x1469086dd079e 0x67c08587cd0e72))))) (q (q (q (q (w 0x16e02a800f0006 0x15402d847912d9 0x13c015861f001e 0x120a015c6570cd6) (w 0x346c0c684b906b2 0x46403e85430a82 0x67c3e686dd0cc2 0xfec02ac00f0006)) (q (w 0x10d424580e70702 0x262c004870f061a 0x13c1e7802b132a 0x1ce425f80030232) (w 0x1f0c3c687cd0dba 0x198433587c10f2a 0xae16f80050cae 0x1ce418680571555))) (q (q (w 0x1432b866b0f9a 0x13c0148874809f 0x113400a81d9143a 0x3c25f800303e2) (w 0x1f243d987cd0e72 0x1432b86610cd6 0x144c49a40298056 0x1f42a185410286)) (q (w 0x15c1c0897d1332 0x1f3439c830d086a 0x1f043ca87c30f1a 0x42c00286570cd6) (w 0x17e0078003033e 0x253c4c4844d0b01 0x3c001802900be 0xe9400840298056)))) (q (q (q (w 0x284276844f157a 0x3c426580c907d6 0x146c295852501ce 0x2b4c42989bd002a) (w 0xe744d789a303f2 0x21d44c189870092 0x12fc0018c45009e 0x27043e189b1001e)) (q (w 0x348401582df0f82 0x19ac3e686dd0e72 0xa433680050cae 0x19ac02b805a8023) (w 0x1f9c2c040158cae 0xc039835910a6 0x4400a894f0f86 0x195c33580290cda))) (q (q (w 0xf3c26981528023 0x12fc00181190012 0x265436e800f078a 0x26002866112b2) (w 0x67c25f806f0771 0x122c02a800f0006 0x39c1c083fb0012 0x262c387830d086a)) (q (w 0x12fc16f802b0022 0x1f0c3c687cd0e72 0x198433587c10f2a 0x1602004c0050cae) (w 0x3c1e280030452 0x153a008c00911f2 0x132447e40158012 0x241c0078003002a)))))) (q (q (q (q (q (w 0x198448580110332 0x24480890310ca 0xe0452389068053 0x14e45b9807d0d7a) (w 0x242c00a88fd1472 0x42c00489010cc2 0x3c0018029033e 0x1b0a004c6650022)) (q (w 0x19a4004400f884e 0x21f2004c00508c6 0x46004886f007a 0x292200ac0090b05) (w 0x23dc04f40298012 0x1d340018389112a 0x195c33587cd0e72 0x60a015c2df0012))) (q (q (w 0xf7c093834b01aa 0xc423838b01ce 0x1ce400480050cae 0x13e00484a88093) (w 0x13c01e80c504a9 0xa401081a10092 0x85400a802b0022 0x1f243d987cd0006)) (q (w 0x94400286570cd6 0xccc4b340118012 0x441e28009099a 0xdbc0dd843e802b) (w 0x2400883c5002a 0x4641a489128023 0x1b7439c80090006 0x1f0c4d882330f9a)))) (q (q (q (w 0x68420a8a10802b 0xe244ae848b031a 0x541f9834d07fa 0x1b7400489130262) (w 0x1432b866b0f9a 0x72200ac2df0006 0x21e460e812d15d6 0x29d400380ab017a)) (q (w 0x1c8407483870706 0x1ce41f98895069a 0x195c33587cd0dba 0xb7c0018679000a) (w 0x8cc10a80151a82 0x195c33587c31362 0xa40108011000a 0x2426788fa800f))) (q (q (w 0x1e003801591f2 0x21c28d869510dd 0x2400186bd04a6 0x259440c808a8057) (w 0xa401081190056 0x19ac3e686dd0262 0x244a480030cae 0x104c1af828a8057)) (q (w 0xa4c1ac895d01fe 0x25a41d086b50116 0x46409889490056 0x19ac3e686dd0f86) (w 0x841e280050cae 0xae00180090052 0x2554024c08710d9 0xa401084cf0006))))) (q (q (q (q (w 0x19ac3e68739121e 0x212a027c02b0cae 0x30c0df40558fce 0x195c35483a3017a) (w 0x2dc436e87c1188a 0x1f3439c800505be 0x15c267805480af 0x8400287c30526)) (q (w 0x146c62540558006 0x2e145d38b7d09da 0x1f0c4d8804f00aa 0x1f243d987c11382) (w 0x840db86570cd6 0x13e01580030052 0x31a02ac65f129d 0x1f3439c80f90e1e))) (q (q (w 0x195c335804f0056 0x15e0088007000a 0x1ad4012847d0169 0x25644f0853f0522) (w 0xac02b84cf10da 0x1c0148021009e 0x1e00a80110006 0x195c0168aa707e1)) (q (w 0x1f0c4d887cd0dba 0xc13289648023 0x292401040158012 0xa016c0090057) (w 0x13e0048967143a 0x2e400e804304d5 0x1f0436e89c11656 0x311432b866b0f9a)))) (q (q (q (w 0x259c0018961000a 0x21341a5854b002a 0x240168345009e 0x5600480070206) (w 0x2400183bd0059 0x2e45ea8bbe803b 0x21bc05d836d0c2a 0xa8c23084ed09f2)) (q (w 0x15a400a83590986 0x1f044e087cd0e9a 0x200425386570cd6 0xa4010801d008e) (w 0xb600489650006 0x305c1af81b51395 0x200401689690d62 0xa4010801d008e))) (q (q (w 0xb600489650006 0x1401683fd12b9 0x2b22016c009002a 0x1cfc36e89c10386) (w 0x1f040a584f10ef2 0x283c2f185e50f9a 0x19ac3eb83610986 0x311432b89690592)) (q (w 0xd6433c800912c2 0x141588015003a 0x543318006802b 0xc0d18029005a) (w 0x50a00ac0070012 0x5200ec1390102 0xc3f3802d925e 0x272c03d81428087))))))) (q (q (q (q (q (q (w 0xd52027c6b10c6a 0x52021c0150086 0x2eb41ee40578422 0x13e405d814b1aa6) (w 0x1d3423384c308c2 0x19ac3e089c10f9a 0xd41ac80050cae 0xb41ed80531222)) (q (w 0x1f0c021805706b2 0x1c00286570cd6 0x283c1c2831e806b 0x311423384c308c2) (w 0x22c41ac87c11382 0x195c33587cd0e9a 0x312a029c0050562 0x4439d824d004a))) (q (q (w 0x14c4ac853f0ffe 0xd840bc886d0212 0x22c41588b590702 0x1d340038303008e) (w 0xc01687c90f66 0xd43e686dd017e 0x10c02b83591376 0x1433587c31362)) (q (w 0x4632b8015007a 0x22416583ad00a1 0xc6433181b712b2 0x1c01a80111222) (w 0x1e001802d002a 0x460da84a7009d 0x1e00a84cf000d 0x1c2df800904a9)))) (q (q (q (w 0x244a44015800a 0x2600280070b7e 0xa7c46180491221 0x2d0457e865f12b2) (w 0x544ab85ab0b7a 0x2400280070b7e 0xe00180290042 0xc47c866715f9)) (q (w 0xe00280070b7e 0xc0f2849517dd 0x1e28d85e8800b 0x1b0c436852108d9) (w 0xe2c0fd82970832 0xeec17b88f9129e 0x134c004c003010a 0x198419b801595fa))) (q (q (w 0x2541628a7a804b 0x1401284288053 0xc04280190cca 0xb619082fc800b) (w 0xd6001856d03ca 0x2144ef80050041 0x9420f40058006 0x112a012c0030032)) (q (w 0x25dc4b9896d0c06 0x14012891511fa 0x199401a89df0032 0x19a40018661010a) (w 0x29240f483ba800b 0x160018005010a 0x14c42c040258f22 0x10e01e8827104a))))) (q (q (q (q (w 0x1f044dc80e702e9 0x163a023c6030716 0x1ce43cb8c891796 0x1bdc32387e90fc6) (w 0x20b430180470cd6 0x207c27d838b0cca 0x20dc2c080830a12 0x20cc01e88270cc2)) (q (w 0x944128043064a 0x144138397000a 0xd9a002c025007a 0x10e01280050a62) (w 0x1f8c08a879709a9 0x19ac37b886d0c8e 0x329430180470afa 0x13ec0e48665129e))) (q (q (w 0x63c6328509019e 0x28c26b800b1656 0xc4aa8025007a 0x1426c80050086) (w 0x10e26c88f88017 0x1400580498cd2 0x1426c802504aa 0x7f42b6802c800b)) (q (w 0x209a005c00303ca 0x1aaa012c003006e 0x35b445b8811081a 0xd44178829105a) (w 0xc01280050cca 0x3440f838b0016 0x6a005c0350606 0x8f42b182450372)))) (q (q (q (w 0xb4435e820b13e2 0xd40f28665092a 0x152200dc003063a 0x1f408a81130c22) (w 0xe044098ad10a72 0x19944168a4708ae 0x20a400d8833064a 0xd4329800b0542)) (q (w 0xc0c0068005004a 0xd4686400b8006 0x96c0e4400b8016 0x148419d8a291782) (w 0x2dac26184370a36 0x194c3cf8bc70ada 0x2fa2016c0030cda 0x2f0452586390cca))) (q (q (w 0x18042ed8a290e9e 0x10dc016851b0a42 0x118c5b588b907d6 0x15b433686530f3e) (w 0xc0028bc70352 0x10844c3402d8716 0x14741a086650bd2 0x22e41f584c30a36)) (q (w 0x194c5a0866b16d6 0x2f1c1c58303001a 0x29240168003000a 0x1a5c2a586c10016) (w 0xa6a016c0050cf2 0xb421440378702 0x25b445b8b3a805b 0x130c335851b0bd2)))))) (q (q (q (q (q (w 0xe2c33c8afd16d6 0x13b433280030ca6 0x14600180050776 0x1e8442684ed0095) (w 0x6d4077855b01fa 0xc14400849d05ca 0x7ec307806d12ca 0x11ac45c8961148e)) (q (w 0x1c4439c8b6b0a36 0x19b43e6874d04ce 0x19ac3e189b10716 0x1caa025c5bf0ca6) (w 0x1c43d081ad0a16 0x1d344d889c10096 0x1f343e187c10a36 0x16fc335814316d6))) (q (q (w 0x2524329813b17aa 0xe2c028896112b6 0xc0c00680050cf2 0xb42b6800b0d2e) (w 0xdc03e404b8006 0x292c43384cb0342 0x141c3358919027e 0x16fc0d486650276)) (q (w 0x244448989150ca6 0x2c002802d0096 0x73417f402d8006 0xa1c3b181f5043e) (w 0x1944133833b0682 0x4743a687111362 0x19ac2e887cd0f86 0x19b4181800d1172)))) (q (q (q (w 0xde00186530716 0x62414e81710ffd 0x156c2768bd10dde 0x15dc43681a10a7a) (w 0x1e6c3f3884b167a 0x127401b85bf15fa 0x50c23586790c3e 0x194c2b68bd50276)) (q (w 0x18ba025c003000a 0x30d463e83410132 0xac43a687b307a6 0x148c30587cd0f92) (w 0x22e433580370a36 0x12c35f8b4116d6 0xc0c00686790ca6 0x4ec0a1846b0d2e))) (q (q (w 0xb64010856d17aa 0x3504001838b000a 0x1942016c00b005a 0x22dc40885e906a6) (w 0x2dac28d84d31052 0x187c41285bf0cd6 0x194c4178303001a 0xc413838b000a)) (q (w 0x22dc5ec88288097 0xd041bc88110e36 0x298c1e9882506a6 0x1d344d887b304ce) (w 0x1f343e187c90c16 0x2c341588b6b1172 0x3402588331682 0x194c417866d0606))))) (q (q (q (q (w 0x343c001838b000a 0xb6005802d103e 0x14da025c003029d 0x204c34a851b027e) (w 0x19ac02586bd04be 0x1432988250b7e 0x12e0018019104e 0x10643278a8f0611)) (q (w 0x29fc49c85910a36 0x1f3439c81fb0c06 0x14dc58687c10f2a 0x209c02588331682) (w 0x343c0018019000a 0xc005802d0032 0x8ec15e85188017 0xc02e805905f2))) (q (q (w 0xc45b80fe805b 0x203c08580288097 0x1d0400b853d12d2 0x5241a989b70916) (w 0x123432983030096 0x4ec0a1849d0032 0x5c4b440298006 0x5cc20d848b0cca)) (q (w 0x13f45ea802900da 0x64246856d0202 0x16fc33587cd0e22 0xc00286530146) (w 0x203c0da84c08097 0xc00c86610d7e 0x10ac0fb806480a3 0x193432782e505ce)))) (q (q (q (w 0x8c02883730432 0x19e403688df162e 0x1c4439c874d0446 0x1e543e189b10f9a) (w 0x194c2df866b0f82 0x6424685a10562 0x199412540238006 0x2f540a180230836)) (q (w 0x12c08084fd0276 0xc002856d0146 0x2c01a84cd0047 0x2bf40b987fe8097) (w 0x5c32f801110da 0x6448880050ca6 0x105402040518006 0x21b40d0812507b2))) (q (q (w 0xca455181cd00c2 0x161c0fd88df162e 0x2554158856d0cf2 0x1c4439c80191222) (w 0x194c5a0866b0f9a 0x14402a8003000a 0x84267802312b2 0xd400580230096)) (q (w 0x20dc33082dc8047 0xd9c005c0230016 0x1de44d686c68047 0x13c427c85890e8e) (w 0x24ac0b481e70c1a 0x2cf40c388db17a2 0x19b41c5894f1096 0x28c4a88665116e)))))))) (q (q (q (q (q (q (q (w 0xc0c00686791292 0xc2a580050ca6 0x252400d89108083 0x6e18189550082) (w 0x6a020c00301c5 0x1344011800b09b2 0x1884495401b8016 0x2cf40c38a8b11b6)) (q (w 0x19b432986790716 0xb4207404b9096 0xe040d3853900fa 0x253c22b8a4710da) (w 0x244418e8665194a 0x28c45b80410096 0x794181800d1292 0x187c2a580050ca6))) (q (q (w 0x6c26884d90006 0x212a00dc00b0046 0x22dc1c583e10d56 0xd9c4a880a3129e) (w 0xc0c00684d909ae 0x2bf433587cd0e72 0x31e2011c0030ca6 0x19b410e8bad0482)) (q (w 0x142c68022805b 0xd9c45b884a8047 0x22da020c00309b2 0x1994426404b8006) (w 0x2c011801a80a3 0x253a011c00b09a2 0x1994029cafd0e5e 0x141b3817b01d6)))) (q (q (q (w 0x13644aa89490146 0x14e075805280af 0x164403e864f186d 0x180c29c81a70702) (w 0x253c43681fb148e 0x244426b80531296 0x1e543e687390b7a 0x1402b8b0d0f82)) (q (w 0xc243ab80ec80a7 0x179423a864f0e26 0xe6c19685950b22 0x7ec5238603072a) (w 0xc0c006896112be 0x1e543e687390b7a 0x14c58687c11382 0x1994051800500ae))) (q (q (w 0x2c00d80231292 0x2c268800b09b2 0x19a401a881c8017 0x23e450088248037) (w 0x94267800303ca 0x2ce4200401b8036 0x207414283b50776 0x19a4011c0030cf2)) (q (w 0x16042df8005116e 0x96001801b009a 0x940018511104d 0x26457940258016) (w 0x940058d76806b 0x198c2618958809b 0xeec57e833b09da 0xc33380050072))))) (q (q (q (q (w 0x13400d84cf104a 0x10c002c0250016 0x19a4156400b8016 0x12f2002c0050016) (w 0x1c5b5400b8a42 0x1e1c585ab0cd6 0xc1200dc38b07c5 0x9632680d30d36)) (q (w 0xc41380191225 0x14e00182f8809b 0xda202bc00305f5 0xc17f40598006) (w 0x17600180e080b7 0xd9202fc00303b5 0xc4d540618006 0x19600184a480c7))) (q (q (w 0x24da033c00309c5 0xc4c2406f8006 0xee001803a80e3 0xeea039c00313c9) (w 0xc2fe40798006 0x1f600189fe80f7 0xeba040c0031401 0xc07b40858006)) (q (w 0x2260018376810f 0x4ea045c00313bd 0xc2b6408f8006 0x24e00183148123) (w 0xdaa04ac0031155 0xc03440978006 0x266001822480d3 0xc8200cc0030031)))) (q (q (q (w 0xc18e409b8006 0x2860018570813f 0xc4a019c0030065 0xc01c40a78006) (w 0x1fe001807e8073 0x2a2055c00304dd 0xc07240a98006 0x2c6001857a815b)) (q (w 0xfba059c0030a29 0xc14240b58006 0x2e600180dc816f 0x1a52001c0030875) (w 0x2ee2d5813f0a36 0x22e41a083510471 0x48205ec65116d6 0x27c03440bf81ea))) (q (q (w 0xc2c5da87008187 0x7ec01289c10d46 0x1f043ca87cd0e72 0x25e04b8056804b) (w 0x255a062c38b148d 0x13b43d740c7831e 0x15842ae84210912 0x2cd463c851b0a4a)) (q (w 0x922064c38b0cda 0x2704301881b0a8e 0x16c25080988197 0xfc540826d037a) (w 0xbdc5e6803100ca 0x33e002809100f2 0x34e24485030a9d 0x13b4069809900b5)))))) (q (q (q (q (q (w 0x34e00285871502 0x21942ce801b0881 0x33c07380d310e6 0x26c17b8bcd007e) (w 0x5fc048807900ca 0x64a00dc0050b0e 0x1a2c0de86190942 0x4b403380610d12)) (q (w 0x2445e6850f00fe 0xfe002807905ee 0x26409684a10379 0x2f3454080570a1e) (w 0x24403c82f7007e 0x148442e403f800a 0x1a02bc6971286 0x1443988650cb2))) (q (q (w 0x94220405780ae 0x2dc4338d5d073a 0x15c030c005122e 0x16dc290869480af) (w 0x15c4bc890110ea 0x2663328057800a 0x26c28b80cf810a 0x6c03040d380f2)) (q (w 0x8c200dc09b0b0e 0x160448840618cca 0x6e00d806081ab 0x19b400584d31679) (w 0x34c00d80ce8017 0x4b200dc1fd0136 0x2f34287807f02ae 0x18600280790122)))) (q (q (q (w 0x219441c865503d5 0x1e4276800b10e6 0x182005c17f000a 0x2c06a40998132) (w 0xfa005c0850132 0x7f40058a1d0cca 0x84524802f0036 0xa82005c02109ae)) (q (w 0x3c2e9401b8136 0x14048894f1096 0xc4514826c805f 0x42c4248417086e) (w 0x6c11f80650006 0x214593866d0f3e 0x6e002838b02be 0x26c17b800f0029))) (q (q (w 0xa8400ac67900f2 0x31345e6401b8036 0x1404880650216 0x153c00d82a10063) (w 0x71c48c401b9492 0x26c33284190b6e 0x42c0188bdd0996 0x2dc489881f0006)) (q (w 0x135c002801b122e 0x722005c0210016 0x2a00dc07d0076 0x19c00d400b8cd2) (w 0xedc1878209041e 0x292200dc0a7015a 0x14ea005c0210016 0x2ec4039403b8136))))) (q (q (q (q (w 0x24401d810f020a 0xee04d803100ca 0xee01d809b00c1 0x19942de80570011) (w 0x2600582a10076 0x19b43cf80c5005d 0xe2c00a8085164e 0x2447c80050062)) (q (w 0xd9c269800b0542 0x2a52004c0211492 0xe7435185530c46 0x219c0bf852116ce) (w 0x246200ac005122e 0xc4007809b05e6 0x21450e82f7002a 0x1bfc3ca89c10f06))) (q (q (w 0x1f0c3e087cb0f1a 0x102c03c84ed122e 0x1104002881f00ca 0x187c6b7891511e6) (w 0x135c00289170caa 0x2c00489151226 0x6a00ac6690013 0x2cc042886f06b6)) (q (w 0xcec5ac8b811996 0x1d3401988270072 0x11043e189b10f9a 0x6e002895d0b5e) (w 0x2400a891306ce 0xdf44fa40098016 0x2400c82a08017 0x5602e80968013)))) (q (q (q (w 0x2649780090041 0x214a017c03d0109 0x13644a6403b8cce 0x20aa02bc005007f) (w 0x1400480570116 0x196045800880c3 0x186002806112fd 0xc4428840d10e5)) (q (w 0x26c67d80050096 0x194c1c58587000e 0x244ae882b00c2 0x25e2003c005016a) (w 0x144ae80070cca 0x23fa003c005007e 0x144ae80070cd2 0x4b403b83d8800f))) (q (q (w 0x21cc0d08073824e 0x1f9c42883530aee 0x24400480b50136 0x2daa03bc0051056) (w 0xe2c42480370a4e 0x1dc4158091016a 0x1f60028061000e 0xf9c664826110e5)) (q (w 0x1f447f80330126 0x20ac04880b500c2 0x134400280070012 0x5e44954061800e) (w 0x22c0aa82b280fb 0x1adc28284af0416 0x20ca04bc005078a 0x16dc03e40998116))))))) (q (q (q (q (q (q (w 0x12bc04b820b0676 0x195404c86b70a0a 0x167432a80cc80fb 0xdf41608572815b) (w 0x242a5840d0a4a 0x26c445c85d116d6 0x20e2059c66b0f86 0x26c01840cd8096)) (q (w 0x334025884d1022 0x26c405680b30d56 0x1f0c2e8860d0f1a 0x16741f4866b1172) (w 0x195462280090a96 0x214a066c66d0716 0x1d6426d405180a2 0x13e427885cf0a56))) (q (q (w 0x2f4454581e70b6a 0x1441a9817d081a 0xe2c32a8c450a96 0x2402580cd0cda) (w 0xc43328874819f 0x25840ee865081a7 0x34e002809b01a6 0x3114417814d0ca1)) (q (w 0x334025805106a6 0xc0c1c5807d010a 0x34c002800900c2 0x12c067805106a6) (w 0x1f40428c45019a 0x2403083030716 0x297c05984e4819b 0x31140fd83e9015a)))) (q (q (q (w 0x2dac45c84770ba2 0x1e343e687390716 0x19ac3e189b10756 0x18433686550b6e) (w 0x33e02e805a8167 0x7d410f8051039a 0x2f41e5833b06a6 0xeac059802d0ca2)) (q (w 0x1d3438889b11382 0x1f343e187c10ba2 0x3342db866b1172 0xe2c03e80850cda) (w 0x195462280090606 0x994413402d80c2 0x144045839680a3 0x1462a580850132))) (q (q (w 0x24cc0488cc910dd 0xcc05388270f42 0x12c1e280230cd2 0x14561407d8012) (w 0x1432a807d0406 0x8e025802280fb 0x24c03c83e70801 0x16dc0118669104e)) (q (w 0x24016805100fa 0x30340e4402d80c2 0x1c2403f80a10286 0x14635b846f0136) (w 0x1f635b846f04b9 0x1404cc66519f5 0x2f0424781de8167 0x26c04a81ad0152))))) (q (q (q (q (w 0x2a60568a08812b 0x2e2c23b8525017a 0xe4441188b916d6 0x2eb43e089c10f1a) (w 0x26c41d587cd0e9a 0x19b432a866b0f86 0xb9437a40bd80c2 0x58c00f8307015a)) (q (w 0x1e343e68739017a 0x19b43e189b10756 0x1f044e08c790716 0x7e03086550cd6) (w 0x51c345849d1999 0x1f205ec0670d6e 0x1f635b81a11166 0x127a066c0650109))) (q (q (w 0x19c15f80bd02ca 0x146004846f00a2 0x94033c6651231 0xe7402885b70cd6) (w 0x19a403e822910ce 0x6432a80851976 0x24405840258012 0x357c33587c31362)) (q (w 0x19b400c865500c6 0x19a028c005004a 0x16dc33580250176 0x13400c891f00a2) (w 0x960308655005a 0x28e420c8b6500cd 0x1f043ca802510ce 0x195402885b70cd6)))) (q (q (q (w 0x247c004804d00c2 0x6429a802d0032 0x1d72012c02d009a 0xb940e58307015e) (w 0x2b416b810d0ec2 0x1494295866d0aca 0x1f3439c839d16d6 0x1e543e189b10f1a)) (q (w 0x195433587c11382 0x1645f580aa80a3 0x1374028882c80b3 0x311445c86010dbe) (w 0xe741578679105e 0x27c03480591026 0x2435e830305a2 0x140a680050d2e))) (q (q (w 0x2e2c0ea80be80b3 0xfb43b0824703ea 0x2042033c39d00c2 0xfac27c80698096) (w 0x1f632a80090bce 0x14ac292805100cd 0x31141ce86951172 0x1c4439c866d105e)) (q (w 0x19ac3e089c10f9a 0x1642db807d0caa 0x2440f82af1066 0x146030802d004a) (w 0x152c0288ad10415 0x207c41986bd009a 0x960128009005a 0x94028c669016d)))))) (q (q (q (q (q (w 0x1e42012c02d009a 0x9408c8009012e 0xc0c1c580610caa 0xaa41978904805b) (w 0x15f40978b57043a 0x1d340c080eb032e 0x1f044e087cd0e72 0x18432a85b70cd6)) (q (w 0x1f3439c838b07c2 0x18432a85b70cd6 0x136429c886c80b3 0x16400488e905ea) (w 0x102016c025005a 0x174400f854b0d56 0xe2c181800d1172 0x2cea00fc009004a))) (q (q (w 0x7c32880598cca 0x2445c85d10096 0x19e4181800d0716 0x7e002802d0132) (w 0x7e00f80490049 0xb62a584d9018d 0x12600f80250012 0xb9416b80a90ec5)) (q (w 0x14ac292828d0c9e 0x1a54363824f0ba2 0x1ce4181800d0afa 0x1f0c4d8878d0f9a) (w 0x19b403086550cd6 0x266025884480cf 0x2403384d902f5 0x2cc0248025003e)))) (q (q (q (w 0x2426c80c08093 0x7e024801f004a 0x7e00f82ad0049 0x9400f84d912a9) (w 0x20c045881e803f 0x3432012c009010a 0x22024c01f0136 0x133c2fd40678fce)) (q (w 0xd4c49581790312 0xf441c887d0122 0x19ac3e0838b15fe 0x20e00f80610caa) (w 0x12fc4328b3704a1 0x13b419d84c28153 0xf403c8039010a 0x1f044e080830152))) (q (q (w 0x7c03086550cd6 0x684048807280f3 0x24033807900e7 0x19e00f8d0d0092) (w 0x214048866d0161 0x20e25f80190926 0x204c56c888b016d 0x20c1e1881f0186)) (q (w 0x1f044d889c100ce 0x18432a866b0f86 0x19e024801f0012 0x1562055c0051469) (w 0x21405583e70aee 0x1400487e7007a 0x532055c00900e6 0x2ac6af40ad800a))))) (q (q (q (q (w 0x12403380ad0032 0x7a024c005003e 0x126024806789a2 0x7c268802f003d) (w 0x31e429380368157 0x16dc33587c11382 0x35dc00f80610caa 0x7c1e2823f0122)) (q (w 0x2b6687801e806f 0x12405580370126 0x204c3f38078806f 0x68408b40798012) (w 0x2b4057c0050122 0x2cdc004803700f2 0x19ac3e089c10156 0x18432a80490b6e))) (q (q (w 0x211201bc067003e 0x2442024c8110032 0x246a030c8250032 0x18203cc82f0032) (w 0xde01b801f099e 0x2e402d827503dd 0x2ae002805d02ba 0x7a01bc067006d)) (q (w 0x2200fc0370266 0x131a01bc0cd00d2 0x19944034067800a 0x1fc0e4810f0892) (w 0x251c499833b0142 0x26c1c8801f0caa 0x113c00540698012 0x2b1c205841707ae)))) (q (q (q (w 0x14004850918ca 0xa9c3c689c10e3a 0x1f0419d834f067e 0x110449988970f86) (w 0x20ac41785af0caa 0x5f4622801f00ca 0xa9c065400b800a 0x1a444b87c1069e)) (q (w 0x207432a84411266 0x81c47f88fb1586 0x5f41c8801f0016 0x1104415400b800a) (w 0x1d2c5178065000a 0x5f41c882b107a6 0xdc005801f0b7a 0x1df4198400b810a))) (q (q (w 0x16b42f0827f1062 0xe2c004854b0c06 0x1f044e087c30f1a 0x195433587c90f66) (w 0x209429b801f0b5e 0x19c032882b105e 0x2c0428c450012 0x22c40e400b800a)) (q (w 0x2e00480850016 0x2dac26189f91255 0x13b467640378012 0xb241f58b6b0f42) (w 0x2404a805880cb 0x25e400784ac80b3 0x3442ee809d10e6 0x158422f80c915e6))))))))) (q (q (q (q (q (q (q (w 0xac41e9817918fa 0x1d344e087b300b2 0x1f241a083510a36 0x174430587cd0f82) (w 0x22e4335803716d6 0x152c0628b271582 0x19e4622801f0c3e 0x1afc00280090716)) (q (w 0xf1400f861f0cf2 0x1774032400f8d2e 0x3c4ae81dd0caa 0x19e435f80090716) (w 0xf1400f861f0016 0x8a007c0050d2e 0x1400580091586 0xd041a88498806f))) (q (q (w 0x1f45b5860b0c12 0x16bc1f5832d041a 0x20ac41786550bba 0x2c01b838b001e) (w 0x2e0028c45003e 0x2c334801b003d 0x1364023894e8017 0x1104332800b003e)) (q (w 0x7c00580570b5e 0x3e334800b0086 0x2e00785850015 0xd14016802500a1) (w 0x17a007c0090016 0x16c200dc6cf0dfa 0x168c30189171236 0x20aa012c005003e)))) (q (q (q (w 0xb60028019007e 0x2c007800d004a 0xfe0e68052806f 0x17745c08c2d0676) (w 0x26c4012809f006e 0x168c33587c30f1a 0x194c006801f0016 0xd1c04c4025801e)) (q (w 0x245c48d8d6f0cd6 0x7c005861f0012 0x140078653001a 0x12c429402d805a) (w 0x7c0048983068e 0x194c2d7866b0cca 0x34012802d003e 0x12c0244025801e))) (q (q (w 0x2c0048079068e 0x945868007001a 0xe7a016c01f001e 0x10401640378016) (w 0x2c34003800d068e 0x10600f800f004a 0x15f4244862b10ed 0x1042e8890316fa)) (q (w 0x232c276802d006e 0x1f244d887b3000e 0x942de8b0d0f86 0x19a400f800f0012) (w 0x2ac04f8014800f 0xcec1a3884d0362 0xfac106866b09da 0x258449480090b5e))))) (q (q (q (q (w 0x177432c800b1226 0x3c00f800712ba 0x13440178007800a 0x1dc003400b800e) (w 0x316c52f400f8016 0x15bc00d864f0002 0x1e344d88455174a 0x17443058a850e72)) (q (w 0xd041a887cd0f86 0x83433588b916d6 0x1c2ee85af07d6 0x7c06286530cda) (w 0x3a00dc38b0016 0x1c00d800f89a2 0xd0463e80348037 0x1d343d98a6307a6))) (q (q (w 0x283c305851b0a46 0x22e45b587cd0f92 0x6c2de8b0d0562 0x1afc00380090716) (w 0x19e400f861f078a 0x7200dc6970016 0x23e427087f7034a 0x1ecc02e80a90336)) (q (w 0x13b419d8b391382 0xfac10687c10f92 0x23fc50c8a830cd6 0x1c004800d0036) (w 0x187c1e286bf0ca6 0x1a5c0058679003e 0x3c003401b800a 0x4013808c801f)))) (q (q (q (w 0x133c24d84110382 0x1b844d083c70c5e 0x1c6c2ef87550ed6 0x15d45ca8ba50582) (w 0xd0432980090a96 0x19b46628b3706a2 0x16bc003800b0bba 0x27043d9803f003e)) (q (w 0x304419d86e50f1a 0x1f343e187c10f92 0xfac620866b041a 0x29c00785dd0b5e) (w 0x2c329866d003e 0x2042000c01b0066 0x7340298093019e 0x1c5c2688705008a))) (q (q (w 0x8743c386db027a 0x1ecc19d83530682 0x1f5c3a687110f1a 0x1f343e187c902ce) (w 0x42de8b0d0562 0x7c00d83030066 0x2c3298679000e 0x134405a4001800a)) (q (w 0x3e0028001000e 0xd1c40f80151021 0x1c03c80630106 0x7c006800b0ca6) (w 0x1a00ac7c31362 0x19ac00a801b89a2 0x194c00f800f0b5e 0x1c200ac0010016)))))) (q (q (q (q (q (w 0xd1c56c804918a2 0x1c0048079016e 0xcec3e089c1001a 0x2c46584ed1702) (w 0x1400f87c31362 0x7c586800f09a2 0x1c00080150016 0x207c0438810801b)) (q (w 0x403c8083068e 0x1774620800d014e 0x16bc33587c31362 0x194c003801f001e) (w 0x207a003c01b0016 0x560248039010e 0x16c0d781cd00d5 0x24043805d0156))) (q (q (w 0xd1c00a803b003e 0x1f34388800d0002 0x16f433c878d0f0e 0x2e0419d85dd042e) (w 0x26c400788cb09da 0x2c0038b0d0f86 0x1ba004c005003e 0x2448d8b95039a)) (q (w 0x26c40078b810676 0x16f458687c30f1a 0x7c000800d000e 0xfea000c00b0ca6) (w 0x1e00080050aa2 0x264138661106d 0x402005c0010136 0x25c27e400d8002)))) (q (q (q (w 0x122c2d0800d0712 0x400383b50caa 0x82007c085007a 0x2caa00ac0010202) (w 0x54520801b80f6 0x122c07f89b70676 0x1c2cd83b50caa 0xf4000800b0112)) (q (w 0x22007c085001e 0x2bc01540098002 0x5600580090062 0xf0c04d80af125d) (w 0x1762007c00f002a 0xd9a00ac0010cc2 0xee41da801500ce 0x3e00784d10002))) (q (q (w 0x122c07f83890819 0x5600080730fce 0x241da800d09fa 0x2c003800f0b3a) (w 0x1364051400d8002 0x24ba006c001001a 0x133c00688250fce 0x1cc436401d801a)) (q (w 0x2cf4425809b133e 0x1d3433c84cf104a 0x842ce84410f9a 0x34007801d099a) (w 0x133c5a4401f800e 0x840398865081a 0x26c00e8843099a 0x1674007801f103a))))) (q (q (q (q (w 0x34268800d000e 0x8dc0528080800f 0x3e003800d8002 0x3c26880010205) (w 0x262a003c0070cd2 0x44b480070cca 0x3c0008d38801f 0x28c0338580801f)) (q (w 0x4007866111f6 0x77400a8580803b 0x2c00e89670146 0x3c33088fb104e) (w 0x152005c0050002 0x3c0058007099e 0x2c294800e8017 0x2c00385d68017))) (q (q (w 0x44ac40078002 0x20dc2408b128017 0x400389230032 0x248c00c883709b2) (w 0x2092007c001000e 0x1c48840158032 0x741568014803b 0x133c00ac00f0cc2)) (q (w 0x3c00386610742 0x1c15b400f8002 0x22003c00f002a 0x1c267801909b2) (w 0x40514007802a 0x13a00ac92f001f 0x23c0d6895503c6 0x212432a8374803b)))) (q (q (q (w 0x23e4425807510da 0x24444aa894d04aa 0x198400a801d0032 0x198c00280070016) (w 0x2c29488250016 0x1c200fc581003b 0x1c440364021800a 0x195433580290f9a)) (q (w 0x199400180851316 0x242c41b89690116 0x400389810b72 0x7c00e84cf000a) (w 0x20040b9848a8007 0xfec00880170caa 0x198442483b50012 0x133c0028001000e))) (q (q (w 0x3400f801d0006 0x20dc00c89228007 0x133c24640118002 0x2200bc0010032) (w 0x740018017099e 0xc26c801c8007 0xc26785a08007 0x1a001c001003a)) (q (w 0x102c45040178b7a 0x4d45018b3d045e 0x110404880850f86 0x187c4a6882504aa) (w 0x542408003002e 0x2a00ac001000a 0x42d2801500aa 0xfea00ac5810017))))))) (q (q (q (w 0x6a00cc001000a 0x4c128401b8002 0x198400d4005800a 0x262a002c085000a) (w 0x12e4332840b045e 0x400c807b12d2 0x1e8428580208003 0x1d3409a83730676)) (q (w 0x19ac04887cd0f86 0x5c00486610046 0x1c32c82b1078a 0x1400c85dd0002) (w 0x6001800b002a 0x136400084cf0015 0x2a000c00d0016 0x184000c00109b2))) (q (w 0x44330804d099e 0x136400740018002 0x84d10002 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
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
  intro h28 h44 h60 h64 h100 h106 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2741924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3908,(R u1 Z3 1),(R u1 Z3 1)⟩,Z956,(R u37 (R u1 Z1672 1) 37),Z2806⟩,⟨⟨Z288,Z3981,Z288,Z288⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R Z3181 u64 64)⟩,⟨⟨Z539,Z4058,Z539,Z539⟩,(R Z1340 u122 122),Z2359,Z3495⟩,⟨⟨Z783,Z4147,Z783,Z783⟩,Z1553,(R (R Z2591 u113 113) u122 122),Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3926,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1013 u28 28),Z1782,Z2860⟩,⟨⟨Z378,Z4000,Z378,Z378⟩,Z1188,Z2047,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z596,Z4077,Z596,Z596⟩,Z1434,Z2392,Z3545⟩,⟨Z810,Z1574,Z2651,Z3816⟩⟩,⟨⟨⟨Z87,Z3944,Z87,Z87⟩,Z1039,(R u101 Z1892 101),Z2910⟩,⟨⟨Z473,Z4020,Z473,Z473⟩,Z1216,(R u44 Z2175 44),(R Z3313 u124 124)⟩,⟨⟨(R Z665 u69 69),Z4099,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1504,Z2421,Z3602⟩,⟨(R u21 (R u1 Z836 1) 21),Z1601,Z2674,Z3858⟩⟩,⟨⟨⟨Z141,Z3963,Z141,Z141⟩,Z1076,(R u101 Z1934 101),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u106 Z504 106),Z4040,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3388⟩,⟨⟨Z728,Z4127,Z728,Z728⟩,Z1529,(R Z2486 u108 108),Z3665⟩,⟨Z922,Z1641,Z2766,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3913,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z967,(R u101 (R u65 Z1698 65) 101),Z2814⟩,⟨⟨Z308,Z3985,Z308,Z308⟩,(R u21 Z1140 21),Z2011,Z3200⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R (R Z1365 u28 28) u59 59),(R u106 Z2367 106),Z3508⟩,⟨⟨Z791,Z4152,Z791,Z791⟩,Z1559,Z2601,Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1018,Z1809,(R Z2880 u64 64)⟩,⟨⟨Z405,Z4004,Z405,Z405⟩,Z1193,(R Z2058 u100 100),(R Z3261 u125 125)⟩,⟨⟨(R Z615 u108 108),Z4083,(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1445 u124 124),Z2401,Z3566⟩,⟨Z814,Z1583,(R u60 Z2655 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3948,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1045 21),(R u101 Z1898 101),(R u57 Z2918 57)⟩,⟨⟨Z488,Z4025,Z488,Z488⟩,Z1221,(R u123 Z2213 123),Z3319⟩,⟨⟨Z671,(R Z4104 u100 100),Z671,Z671⟩,Z1511,Z2434,Z3615⟩,⟨(R u85 (R u65 Z862 65) 85),Z1609,(R (R Z2697 u100 100) u124 124),Z3862⟩⟩,⟨⟨⟨Z153,Z3967,Z153,Z153⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z515,Z4044,Z515,Z515⟩,Z1288,(R u101 Z2317 101),Z3418⟩,⟨⟨Z747,Z4132,Z747,Z747⟩,Z1537,Z2541,Z3677⟩,⟨Z927,Z1648,Z2771,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,Z984,(R Z1734 u42 42),Z2829⟩,⟨⟨Z332,Z3990,Z332,Z332⟩,(R u21 Z1144 21),Z2026,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z548,(R Z4067 u100 100),Z548,Z548⟩,Z1421,Z2371,Z3515⟩,⟨⟨Z797,Z4158,Z797,Z797⟩,Z1563,(R Z2616 u59 59),Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3935,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1027,(R u44 Z1820 44),Z2900⟩,⟨⟨(R u65 Z434 65),Z4010,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1200,(R Z2086 u42 42),Z3298⟩,⟨⟨Z621,Z4087,Z621,Z621⟩,Z1470,Z2411,Z3574⟩,⟨Z819,Z1587,Z2659,Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3953,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1061 85),(R u37 Z1907 37),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z496,Z4030,Z496,Z496⟩,Z1226,(R u60 (R u44 Z2233 44) 60),Z3325⟩,⟨⟨Z698,(R Z4108 u100 100),Z698,Z698⟩,Z1515,(R u44 Z2448 44),Z3635⟩,⟨Z897,(R (R Z1629 u28 28) u64 64),(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩,⟨⟨⟨Z172,Z3972,Z172,Z172⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u57 Z3112 57)⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,(R Z1312 u28 28),Z2339,Z3439⟩,⟨⟨Z772,Z4136,Z772,Z772⟩,Z1541,Z2563,Z3726⟩,⟨Z934,Z1653,Z2792,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3922,(R u65 Z31 65),(R u65 Z31 65)⟩,Z992,Z1765,Z2842⟩,⟨⟨Z344,(R Z3994 u100 100),Z344,Z344⟩,(R u85 Z1166 85),Z2031,Z3225⟩,⟨⟨Z565,Z4072,Z565,Z565⟩,Z1426,Z2379,Z3522⟩,⟨⟨Z806,Z4163,Z806,Z806⟩,Z1570,Z2647,Z3789⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3940,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1034,(R u37 (R Z1888 u5 5) 37),Z2906⟩,⟨⟨Z459,Z4016,Z459,Z459⟩,Z1205,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3305⟩,⟨⟨Z648,Z4092,Z648,Z648⟩,(R (R Z1496 u89 89) u125 125),Z2415,Z3579⟩,⟨Z823,Z1595,Z2663,Z3835⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3959,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1068 85),(R u37 Z1913 37),(R u57 Z2951 57)⟩,⟨⟨(R u106 Z500 106),Z4035,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1230,(R u60 (R u44 Z2243 44) 60),Z3331⟩,⟨⟨Z719,(R Z4113 u100 100),Z719,Z719⟩,Z1519,(R Z2482 u108 108),Z3645⟩,⟨Z903,Z1636,(R u101 (R u85 Z2742 85) 101),Z3876⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u85 Z1110 85),(R u101 Z1985 101),Z3158⟩,⟨⟨Z531,(R Z4053 u100 100),Z531,Z531⟩,(R (R Z1336 u89 89) u122 122),Z2349,Z3467⟩,⟨⟨Z777,Z4141,Z777,Z777⟩,Z1546,Z2583,Z3752⟩,⟨Z944,Z1657,Z2797,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3909,(R u1 Z5 1),(R u1 Z5 1)⟩,Z957,(R u37 (R u1 Z1677 1) 37),Z2811⟩,⟨⟨(R Z298 u69 69),Z3982,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R Z3182 u64 64)⟩,⟨⟨Z541,Z4059,Z541,Z541⟩,Z1341,(R u106 Z2361 106),Z3500⟩,⟨⟨Z785,Z4148,Z785,Z785⟩,Z1554,(R (R Z2592 u113 113) u122 122),Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3927,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1014 u28 28),Z1785,Z2862⟩,⟨⟨Z400,Z4001,Z400,Z400⟩,Z1189,Z2051,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z612,Z4078,Z612,Z612⟩,Z1437,Z2394,Z3546⟩,⟨Z811,Z1579,(R u60 Z2652 60),Z3817⟩⟩,⟨⟨⟨Z88,Z3945,Z88,Z88⟩,Z1040,(R u101 Z1894 101),Z2911⟩,⟨⟨Z476,Z4021,Z476,Z476⟩,Z1217,(R u44 Z2177 44),(R Z3315 u124 124)⟩,⟨⟨(R Z666 u69 69),Z4100,(R Z666 u69 69),(R Z666 u69 69)⟩,Z1506,Z2426,Z3608⟩,⟨(R u21 (R u1 Z842 1) 21),Z1605,Z2677,Z3859⟩⟩,⟨⟨⟨Z146,Z3964,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u106 Z505 106),Z4041,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u57 Z1245 57),(R u37 Z2291 37),Z3394⟩,⟨⟨Z731,Z4128,Z731,Z731⟩,Z1530,(R Z2487 u108 108),Z3666⟩,⟨Z923,Z1643,Z2767,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3914,(R u65 Z19 65),(R u65 Z19 65)⟩,Z968,Z1712,Z2815⟩,⟨⟨Z309,Z3986,Z309,Z309⟩,(R u21 Z1141 21),Z2017,Z3204⟩,⟨⟨Z545,Z4064,Z545,Z545⟩,(R (R Z1366 u28 28) u59 59),(R u106 Z2368 106),Z3509⟩,⟨⟨Z793,Z4153,Z793,Z793⟩,Z1560,Z2607,Z3775⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1020,Z1811,(R Z2881 u64 64)⟩,⟨⟨Z406,Z4006,Z406,Z406⟩,Z1194,(R Z2059 u100 100),Z3292⟩,⟨⟨(R Z616 u108 108),Z4084,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1447,Z2402,Z3568⟩,⟨Z815,Z1584,(R u60 Z2656 60),Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3949 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1901 101),(R u57 Z2923 57)⟩,⟨⟨(R u106 Z489 106),Z4026,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1222,(R (R Z2218 u105 105) u108 108),Z3321⟩,⟨⟨Z684,(R Z4105 u100 100),Z684,Z684⟩,Z1512,Z2435,Z3616⟩,⟨(R u85 (R u65 Z868 65) 85),Z1620,(R (R Z2698 u100 100) u124 124),Z3863⟩⟩,⟨⟨⟨Z158,Z3968,Z158,Z158⟩,(R u21 Z1083 21),Z1958,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z518,Z4045,Z518,Z518⟩,(R Z1309 u28 28),(R (R Z2325 u105 105) u125 125),Z3425⟩,⟨⟨Z748,Z4133,Z748,Z748⟩,Z1538,Z2554,Z3696⟩,⟨Z929,Z1649,Z2776,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u106 Z1755 106),Z2837⟩,⟨⟨Z334,Z3991,Z334,Z334⟩,Z1154,Z2028,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z551,Z4069,Z551,Z551⟩,Z1422,(R u106 Z2372 106),Z3517⟩,⟨⟨Z799,Z4159,Z799,Z799⟩,Z1565,(R Z2618 u59 59),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3936,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1028,Z1822,Z2901⟩,⟨⟨(R u65 Z437 65),Z4013,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1201,(R u106 Z2161 106),Z3299⟩,⟨⟨Z622,Z4088,Z622,Z622⟩,(R u85 Z1475 85),Z2412,Z3575⟩,⟨Z820,Z1588,Z2660,Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3954,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨Z497,Z4032,Z497,Z497⟩,Z1227,(R u60 (R u44 Z2240 44) 60),Z3326⟩,⟨⟨Z700,(R Z4109 u100 100),Z700,Z700⟩,Z1516,(R Z2459 u64 64),Z3639⟩,⟨Z898,(R (R Z1631 u28 28) u64 64),(R u37 (R u21 Z2719 21) 37),Z3873⟩⟩,⟨⟨⟨Z175,Z3973,Z175,Z175⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u57 Z3117 57)⟩,⟨⟨Z528,Z4050,Z528,Z528⟩,Z1313,Z2343,Z3445⟩,⟨⟨Z773,Z4137,Z773,Z773⟩,Z1542,Z2565,Z3727⟩,⟨Z936,Z1654,Z2793,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3923,(R u65 Z32 65),(R u65 Z32 65)⟩,Z993,Z1771,Z2852⟩,⟨⟨(R Z349 u69 69),Z3997,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),Z2033,Z3226⟩,⟨⟨Z566,Z4073,Z566,Z566⟩,Z1428,Z2382,Z3524⟩,⟨⟨Z807,Z4164,Z807,Z807⟩,Z1571,Z2648,Z3792⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3941,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1036,(R u101 Z1889 101),Z2907⟩,⟨⟨Z462,Z4017,Z462,Z462⟩,Z1206,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3306⟩,⟨⟨Z656,Z4094,Z656,Z656⟩,Z1500,Z2416,Z3591⟩,⟨Z824,Z1596,(R u60 Z2664 60),Z3839⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3960,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1069 85),Z1931,(R u57 Z2953 57)⟩,⟨⟨(R u106 Z501 106),Z4036,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1231,(R u44 (R Z2245 u42 42) 44),Z3335⟩,⟨⟨Z720,Z4124,Z720,Z720⟩,Z1520,(R Z2483 u108 108),Z3649⟩,⟨Z904,Z1637,Z2753,Z3879⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3977,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1111 85),(R u101 Z1986 101),Z3178⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,(R (R Z1337 u89 89) u122 122),(R Z2351 u42 42),Z3473⟩,⟨⟨Z779,Z4143,Z779,Z779⟩,Z1547,Z2586,Z3753⟩,⟨Z945,Z1658,Z2802,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3910,(R u1 Z9 1),(R u1 Z9 1)⟩,Z959,(R u37 (R u1 Z1678 1) 37),Z2812⟩,⟨⟨Z300,Z3983,Z300,Z300⟩,(R u21 Z1132 21),(R u101 Z1998 101),(R Z3184 u64 64)⟩,⟨⟨Z542,Z4060,Z542,Z542⟩,(R (R Z1363 u28 28) u59 59),(R u106 Z2362 106),Z3501⟩,⟨⟨Z787,Z4149,Z787,Z787⟩,Z1557,(R Z2593 u122 122),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3928 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1015 u28 28),Z1787,Z2863⟩,⟨⟨Z403,Z4002,Z403,Z403⟩,Z1190,Z2052,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z613 u108 108),(R Z4079 u100 100),(R Z613 u108 108),(R Z613 u108 108)⟩,(R Z1442 u124 124),Z2398,Z3563⟩,⟨Z812,Z1580,Z2653,Z3820⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3946,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1041,(R u101 Z1895 101),(R u57 Z2915 57)⟩,⟨⟨(R Z481 u42 42),(R Z4022 u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,Z1218,Z2183,Z3317⟩,⟨⟨(R Z668 u69 69),Z4101,(R Z668 u69 69),(R Z668 u69 69)⟩,Z1507,Z2428,Z3610⟩,⟨(R u21 (R u1 Z847 1) 21),Z1606,Z2680,Z3860⟩⟩,⟨⟨⟨Z151,Z3965,Z151,Z151⟩,(R u21 Z1078 21),(R u101 Z1937 101),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z506,Z4042,Z506,Z506⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3399⟩,⟨⟨Z743,Z4129,Z743,Z743⟩,Z1533,(R u57 Z2490 57),Z3668⟩,⟨Z924,Z1646,Z2768,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3916,(R u65 Z21 65),(R u65 Z21 65)⟩,Z969,Z1724,Z2823⟩,⟨⟨(R Z326 u5 5),Z3987,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1142 21),Z2023,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z546,Z4065,Z546,Z546⟩,(R u123 Z1386 123),Z2369,Z3510⟩,⟨⟨Z794,Z4154,Z794,Z794⟩,Z1561,Z2613,Z3776⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3933,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1021,(R Z1813 u100 100),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4008,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1197,(R Z2060 u100 100),Z3293⟩,⟨⟨(R Z617 u108 108),Z4085,(R Z617 u108 108),(R Z617 u108 108)⟩,(R u21 Z1449 21),Z2404,Z3570⟩,⟨Z816,Z1585,Z2657,Z3826⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57)⟩,⟨⟨(R u106 Z492 106),Z4027,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1223,(R u60 (R u44 Z2229 44) 60),Z3322⟩,⟨⟨Z685,(R Z4106 u100 100),Z685,Z685⟩,Z1513,Z2439,Z3619⟩,⟨Z883,(R Z1627 u28 28),Z2700,Z3864⟩⟩,⟨⟨⟨Z160,(R Z3969 u100 100),Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u57 Z3106 57)⟩,⟨⟨Z520,Z4046,Z520,Z520⟩,(R Z1310 u28 28),Z2329,Z3427⟩,⟨⟨Z749,Z4134,Z749,Z749⟩,Z1539,Z2560,Z3701⟩,⟨Z930,Z1650,Z2777,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u106 Z1758 106),Z2839⟩,⟨⟨Z335,Z3992,Z335,Z335⟩,(R u85 Z1156 85),Z2029,(R Z3210 u122 122)⟩,⟨⟨Z556,Z4070,Z556,Z556⟩,Z1423,(R u106 Z2373 106),Z3519⟩,⟨⟨Z804,Z4160,Z804,Z804⟩,Z1566,(R Z2619 u59 59),Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3938,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1031,(R u44 Z1823 44),Z2903⟩,⟨⟨(R u65 Z443 65),Z4014,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3300⟩,⟨⟨(R Z643 u5 5),Z4089,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1481 85),Z2413,Z3577⟩,⟨Z821,Z1589,(R u60 Z2661 60),Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3956,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1064 85),(R u37 Z1910 37),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u106 Z498 106),Z4033,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1228,(R u44 Z2241 44),Z3327⟩,⟨⟨Z709,(R Z4110 u100 100),Z709,Z709⟩,Z1517,Z2465,Z3641⟩,⟨Z899,(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2720 21) 37),Z3874⟩⟩,⟨⟨⟨Z178,Z3974,Z178,Z178⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u57 Z3118 57)⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,(R Z1314 u28 28),Z2344,Z3447⟩,⟨⟨Z775,Z4139,Z775,Z775⟩,Z1544,Z2567,Z3742⟩,⟨Z941,Z1655,Z2794,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1010 u28 28),Z1773,Z2858⟩,⟨⟨Z353,Z3998,Z353,Z353⟩,Z1182,Z2045,Z3231⟩,⟨⟨(R u44 Z583 44),Z4074,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1431,Z2385,Z3525⟩,⟨⟨Z808,Z4167,Z808,Z808⟩,Z1572,(R u60 Z2649 60),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3942,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1037,(R u101 Z1890 101),Z2908⟩,⟨⟨Z465,Z4018,Z465,Z465⟩,Z1213,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3310⟩,⟨⟨Z657,Z4095,Z657,Z657⟩,Z1501,Z2417,Z3593⟩,⟨Z827,Z1599,(R u60 Z2665 60),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3961,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u57 Z2955 57)⟩,⟨⟨Z502,Z4037,Z502,Z502⟩,Z1232,Z2276,Z3339⟩,⟨⟨Z723,Z4125,Z723,Z723⟩,Z1524,(R Z2484 u108 108),Z3661⟩,⟨Z906,Z1639,Z2764,Z3880⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3979,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R Z3179 u64 64)⟩,⟨⟨Z534,Z4056,Z534,Z534⟩,(R (R Z1338 u89 89) u122 122),(R u106 Z2356 106),Z3488⟩,⟨⟨Z780,Z4144,Z780,Z780⟩,Z1550,(R (R Z2588 u113 113) u122 122),Z3754⟩,⟨Z946,Z1659,Z2803,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3911,(R u1 Z15 1),(R u1 Z15 1)⟩,Z962,(R u101 (R u65 Z1692 65) 101),Z2813⟩,⟨⟨Z305,Z3984,Z305,Z305⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3198⟩,⟨⟨Z543,Z4061,Z543,Z543⟩,(R (R Z1364 u28 28) u59 59),(R u106 Z2366 106),Z3505⟩,⟨⟨Z789,Z4150,Z789,Z789⟩,Z1558,Z2594,Z3764⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3930,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1016,Z1808,Z2866⟩,⟨⟨Z404,Z4003,Z404,Z404⟩,Z1191,Z2057,(R u123 Z3255 123)⟩,⟨⟨(R Z614 u108 108),(R Z4080 u100 100),(R Z614 u108 108),(R Z614 u108 108)⟩,(R Z1444 u124 124),Z2399,Z3564⟩,⟨Z813,Z1582,Z2654,Z3821⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3947,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1896 101),(R u57 Z2916 57)⟩,⟨⟨Z486,Z4024,Z486,Z486⟩,Z1219,Z2188,Z3318⟩,⟨⟨(R Z669 u69 69),Z4102,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1510,Z2432,Z3614⟩,⟨(R u21 (R u1 Z849 1) 21),Z1608,Z2686,Z3861⟩⟩,⟨⟨⟨Z152,Z3966,Z152,Z152⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z512,Z4043,Z512,Z512⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3412⟩,⟨⟨Z745,Z4131,Z745,Z745⟩,Z1536,Z2511,Z3670⟩,⟨Z925,Z1647,Z2770,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,Z970,Z1728,Z2824⟩,⟨⟨Z331,Z3988,Z331,Z331⟩,(R u21 Z1143 21),Z2025,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z547,Z4066,Z547,Z547⟩,(R Z1388 u89 89),Z2370,Z3512⟩,⟨⟨Z796,Z4155,Z796,Z796⟩,Z1562,(R Z2615 u59 59),Z3778⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3934,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1026,(R Z1814 u100 100),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z421 1),Z4009,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,(R u57 Z2083 57),Z3294⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R u21 Z1452 21),Z2409,Z3572⟩,⟨Z818,Z1586,(R u60 Z2658 60),Z3827⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3952,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1060 85),Z1905,(R u57 Z2927 57)⟩,⟨⟨(R u106 Z495 106),Z4029,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1225,(R u60 (R u44 Z2231 44) 60),Z3323⟩,⟨⟨Z687,(R Z4107 u100 100),Z687,Z687⟩,Z1514,(R u44 Z2440 44),Z3620⟩,⟨Z894,(R (R Z1628 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3866⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R u57 Z3111 57)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,(R Z1311 u28 28),Z2332,Z3428⟩,⟨⟨Z769,Z4135,Z769,Z769⟩,Z1540,Z2562,Z3703⟩,⟨Z932,Z1652,Z2790,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3921,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R Z1761 u100 100),Z2840⟩,⟨⟨Z336,(R Z3993 u100 100),Z336,Z336⟩,(R u85 Z1157 85),Z2030,Z3211⟩,⟨⟨Z564,Z4071,Z564,Z564⟩,Z1425,(R u106 Z2374 106),Z3521⟩,⟨⟨Z805,Z4161,Z805,Z805⟩,Z1569,(R Z2643 u113 113),Z3787⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3939,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1033,(R u44 Z1827 44),Z2904⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4015,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1203,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3304⟩,⟨⟨Z645,Z4090,Z645,Z645⟩,(R u85 Z1487 85),Z2414,Z3578⟩,⟨Z822,Z1591,(R u60 Z2662 60),Z3833⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3957,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨Z499,Z4034,Z499,Z499⟩,Z1229,(R u60 (R u44 Z2242 44) 60),Z3328⟩,⟨⟨Z713,(R Z4112 u100 100),Z713,Z713⟩,Z1518,Z2475,Z3644⟩,⟨Z901,Z1634,(R u101 (R u85 Z2736 85) 101),Z3875⟩⟩,⟨⟨⟨Z181,Z3975,Z181,Z181⟩,(R u85 Z1109 85),(R u37 Z1972 37),(R u57 Z3124 57)⟩,⟨⟨Z530,Z4052,Z530,Z530⟩,Z1325,Z2345,Z3465⟩,⟨⟨Z776,Z4140,Z776,Z776⟩,Z1545,Z2579,Z3746⟩,⟨Z943,Z1656,Z2796,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,(R Z1011 u28 28),Z1775,Z2859⟩,⟨⟨Z374,Z3999,Z374,Z374⟩,Z1187,Z2046,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z586 u28 28),Z4075,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1432,Z2390,Z3540⟩,⟨Z809,Z1573,Z2650,Z3814⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3943,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1038,(R u101 Z1891 101),Z2909⟩,⟨⟨Z471,Z4019,Z471,Z471⟩,Z1215,Z2170,(R Z3312 u124 124)⟩,⟨⟨Z660,Z4096,Z660,Z660⟩,Z1503,Z2418,Z3596⟩,⟨Z830,Z1600,(R u60 Z2667 60),Z3854⟩⟩,⟨⟨⟨Z139,Z3962,Z139,Z139⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u106 Z503 106),(R Z4038 u100 100),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u57 Z1239 57),(R u37 Z2278 37),Z3341⟩,⟨⟨Z724,Z4126,Z724,Z724⟩,Z1527,Z2485,Z3663⟩,⟨Z920,Z1640,Z2765,Z3881⟩⟩,⟨⟨⟨Z284,Z3980,Z284,Z284⟩,Z1129,(R u101 Z1988 101),(R Z3180 u64 64)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R (R Z1339 u89 89) u122 122),Z2358,Z3491⟩,⟨⟨Z781,Z4146,Z781,Z781⟩,Z1551,(R (R Z2589 u113 113) u122 122),Z3756⟩,⟨Z954,(R u37 (R u1 Z1666 1) 37),Z2804,(R Z3906 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
