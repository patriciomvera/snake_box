import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742942 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3457353) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 131956428636256) (lf 127005338443943) (lf 127005338443943)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 110512261243017) (lf 3219847) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 5839151123) (lf 131407143362735)) (node (node (lf 5838725143) (lf 139648446742556) (lf 5838725143) (lf 5838725143)) (lf 68723570860085) (lf 14832853149) (lf 991351)) (node (node (lf 122606352326799) (lf 12080144436) (lf 122606352326799) (lf 122606352326799)) (lf 8412634141899923931268) (lf 1013431976714698912) (lf 141304358969585))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (node (lf 1044931881915957412) (lf 16108052592) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 14966989007) (lf 8855486620552901755048)) (node (node (lf 96217938927759) (lf 85771570872336) (lf 96217938927759) (lf 96217938927759)) (lf 12148170899) (lf 52232641470535) (lf 132507057856721)) (node (node (lf 88520954912905) (lf 138549069316126) (lf 88520954912905) (lf 88520954912905)) (lf 139100905971885) (lf 53332690001951) (lf 140754200477928)) (node (node (lf 35736342732817) (lf 14362001472) (lf 35736342732817) (lf 35736342732817)) (lf 118211393151111) (lf 130307766132901) (lf 3252619))) (node (node (node (lf 10134560903) (lf 3457381) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 44535388905489) (lf 68727060930605)) (node (node (lf 7674638256168252850312) (lf 10200834072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11437512784544167936022) (lf 53332287348809) (lf 958547)) (node (node (lf 120407194820755) (lf 15033172003) (lf 120407194820755) (lf 120407194820755)) (lf 140200551768223) (lf 123710025097375) (lf 2072701)) (node (node (lf 1335331) (lf 15435874371) (lf 1335331) (lf 1335331)) (lf 99135754527527676485877768) (lf 128108608413863) (lf 3490079))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449468967) (lf 114912724066449) (lf 62129856897071)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 4362412057) (lf 14967070875) (lf 2056403)) (node (node (lf 121506572230805) (lf 17046986878) (lf 121506572230805) (lf 121506572230805)) (lf 1630403) (lf 53332287299617) (lf 14093884496544902529118)) (node (node (lf 99517145063557) (lf 131954818023496) (lf 99517145063557) (lf 99517145063557)) (lf 1679555) (lf 66527500754985) (lf 3522871)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 1035923583082487970) (lf 126459138850916) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 86321394720901) (lf 3441021) (lf 86321394720901) (lf 86321394720901)) (lf 132503030849705) (lf 14698602707) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 98966650126366) (lf 118207768879251) (lf 118207768879251)) (lf 35738221912093) (lf 139103322218701) (lf 7986798679)) (node (node (lf 8191075032088930599054) (lf 123157382692916) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 56630687899719) (lf 1153045214430625952) (lf 141304224751841))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380318609442) (lf 17047576702) (lf 10994736881380318609442) (lf 10994736881380318609442)) (lf 13893165199) (lf 909419)) (node (node (lf 927837191354310790) (lf 9664225296) (lf 927837191354310790) (lf 927837191354310790)) (lf 99517816152213) (lf 103367511432038939215151126) (lf 141303419314385)) (node (node (lf 84122707067016) (lf 12080021539) (lf 84122707067016) (lf 84122707067016)) (lf 1135011022429847708) (lf 69825364451415) (lf 17181909224)) (node (node (lf 53330676293649) (lf 876608) (lf 53330676293649) (lf 53330676293649)) (lf 7896134315035445444742) (lf 1062977070778040484) (lf 3416479))) (node (node (node (lf 11208351879) (lf 3424615) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 10403111059) (lf 10201071640) (lf 10403111059) (lf 10403111059)) (lf 991285) (lf 48934106505241) (lf 1007715)) (node (node (lf 981886983818403986) (lf 15435874339) (lf 981886983818403986) (lf 981886983818403986)) (lf 139650795946142) (lf 140202699612319) (lf 14020088513050138345532)) (node (node (lf 811043) (lf 16643981379) (lf 811043) (lf 811043)) (lf 128107132035271) (lf 9076843046387410583718) (lf 3326245))) (node (node (node (lf 92919001325703) (lf 3391859) (lf 92919001325703) (lf 92919001325703)) (lf 12819243183) (lf 132506252353737) (lf 69826438291503)) (node (node (lf 10268876933) (lf 98966515908636) (lf 10268876933) (lf 10268876933)) (lf 4228358203) (lf 1810525) (lf 1728691)) (node (node (lf 121508719763613) (lf 13087604776) (lf 121508719763613) (lf 121508719763613)) (lf 55530505183301) (lf 12986944728738600452128) (lf 14093884494345342271550)) (node (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (lf 1794255) (lf 62129454227497) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 89464347790445215167578120) (lf 138553766936676) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1695823) (lf 136904835899593)) (node (node (lf 918828891648401540) (lf 3359103) (lf 918828891648401540) (lf 918828891648401540)) (lf 132503030833297) (lf 14765670596) (lf 62129856946257)) (node (node (lf 118208171532435) (lf 109961766567966) (lf 118208171532435) (lf 118208171532435)) (lf 68723570810925) (lf 14832738461) (lf 16712130791)) (node (node (lf 35736342749213) (lf 15772057652) (lf 35736342749213) (lf 35736342749213)) (lf 98530627489893313900199942) (lf 1876069) (lf 1157564759124410592))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 1532079) (lf 138555109113976) (lf 1532079) (lf 1532079)) (lf 8781650092566125265038) (lf 1958123)) (node (node (lf 82209907429036952849072136) (lf 125353990062096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 99517749035156) (lf 135804653068487) (lf 9445818464107210014896)) (node (node (lf 17044376608787) (lf 548899) (lf 17044376608787) (lf 17044376608787)) (lf 4362592287) (lf 69825364418591) (lf 8389615675)) (node (node (lf 88521357598865) (lf 16912449600) (lf 88521357598865) (lf 88521357598865)) (lf 44535120453701) (lf 1892455) (lf 3211529))) (node (node (node (lf 7305658333200028598407) (lf 3211631) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12684992653) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 14161240211) (lf 117657945423896) (lf 14161240211) (lf 14161240211)) (lf 335897) (lf 66526963769369) (lf 811059)) (node (node (lf 51129237069845) (lf 1925283) (lf 51129237069845) (lf 51129237069845)) (lf 4362477601) (lf 140202699514015) (lf 141304224522429)) (node (node (lf 1859747) (lf 17046683715) (lf 1859747) (lf 1859747)) (lf 1044949476249747652) (lf 62129454243941) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 16040583343) (lf 8855446076609906966728) (lf 140203907735783)) (node (node (lf 12147990677) (lf 117658213859356) (lf 12147990677) (lf 12147990677)) (lf 12819325083) (lf 68725987057741) (lf 8121131061)) (node (node (lf 1302559) (lf 125355600674856) (lf 1302559) (lf 1302559)) (lf 13758963909) (lf 123710025212065) (lf 9445881521099734106302)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1053962173398220994) (lf 66528037642313) (lf 3547567)))) (node (node (node (node (lf 873787397950718084) (lf 3359063) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 131956831289446) (lf 128104984289445) (lf 128104984289445)) (lf 5302181903) (lf 136905372803241)) (node (node (lf 9961593105863934074886) (lf 3473791) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1466419) (lf 14765555860) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 126454441230366) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 53332690034775) (lf 16577781975)) (node (node (lf 53328528793617) (lf 139650057355316) (lf 53328528793617) (lf 53328528793617)) (lf 127008023060679) (lf 107598382910851810972958756) (lf 3162371))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 62128917192783) (lf 68727060930661)) (node (node (lf 6493974569610265067656) (lf 138548129792016) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 516119) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 13422362659) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705567) (lf 123710025162959) (lf 16980599003)) (node (node (lf 123705863938201) (lf 14362894422) (lf 123705863938201) (lf 123705863938201)) (lf 99135754527527676485877828) (lf 108203214782563847118569510) (lf 3211543))) (node (node (node (lf 40133852209157) (lf 3375473) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 123709085573265) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 10201423896) (lf 99516071190675) (lf 99516071190675)) (lf 4362510361) (lf 14967087323) (lf 2023651)) (node (node (lf 85837127663781805736280084) (lf 16644333688) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 581699) (lf 9371954918370892693662) (lf 1153060609606779068)) (node (node (lf 55528894275589) (lf 125357748158536) (lf 55528894275589) (lf 55528894275589)) (lf 1044949476249747592) (lf 66528037642343) (lf 3522869))) (node (node (node (lf 110512261111941) (lf 3449251) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605713) (lf 8855446076609906933904) (lf 140203907735727)) (node (node (lf 47830433718291) (lf 15771861020) (lf 47830433718291) (lf 47830433718291)) (lf 1548349) (lf 12839492372788972978204) (lf 2023543)) (node (node (lf 105014166282395) (lf 136350717116456) (lf 105014166282395) (lf 105014166282395)) (lf 125907571875973) (lf 141302345474257) (lf 9408965512754617893054)) (node (node (lf 6912548903) (lf 125359358771296) (lf 6912548903) (lf 6912548903)) (lf 6241755205) (lf 136904835916005) (lf 3227975))))) (node (node (node (node (node (lf 286739) (lf 3490121) (lf 286739) (lf 286739)) (node (lf 127004935774343) (lf 136354475212896) (lf 127004935774343) (lf 127004935774343)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 6198790635083801870468) (lf 3375485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 1761491) (lf 140203773255855)) (node (node (lf 5838659591) (lf 10603487262) (lf 5838659591) (lf 5838659591)) (lf 68723570860061) (lf 15101305037) (lf 8523800679)) (node (node (lf 105014032031895) (lf 13087703092) (lf 105014032031895) (lf 105014032031895)) (lf 1630279) (lf 1153045214564941984) (lf 141304358969569))) (node (node (node (lf 10000343173) (lf 3539287) (lf 10000343173) (lf 10000343173)) (node (lf 1044928033423917192) (lf 16643981419) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16040730831) (lf 9150634525732254580904)) (node (node (lf 113811198713999) (lf 92368640737296) (lf 113811198713999) (lf 113811198713999)) (lf 837768498751226002) (lf 52232641372183) (lf 141303419347153)) (node (node (lf 720660063086346376) (lf 139648580960286) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 69825498701903) (lf 140754200477928)) (node (node (lf 53328528777233) (lf 15033172032) (lf 53328528777233) (lf 53328528777233)) (lf 127007486173319) (lf 128108474179749) (lf 3293443))) (node (node (node (lf 11208302727) (lf 3506533) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 7674638256168252833928) (lf 10939990040) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 532533) (lf 66526963769431) (lf 1007735)) (node (node (lf 837756402579759250) (lf 15033720928) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015844126878) (lf 140202833862815) (lf 14020088513050675347548)) (node (node (lf 303139) (lf 1925187) (lf 303139) (lf 303139)) (lf 99135754527527676485861384) (lf 9076870068535266394310) (lf 3522847))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 84122371432583) (lf 84122371432583)) (lf 7449600047) (lf 132506252353741) (lf 69826572574799)) (node (node (lf 99516339658901) (lf 139648178307096) (lf 99516339658901) (lf 99516339658901)) (lf 8120705049) (lf 14698569883) (lf 2056371)) (node (node (lf 121508719730843) (lf 98967321215016) (lf 121508719730843) (lf 121508719730843)) (lf 1728707) (lf 12986944728738600517712) (lf 14093884496544902529086)) (node (node (lf 125906229469349) (lf 136352864600136) (lf 125906229469349) (lf 125906229469349)) (lf 1794253) (lf 57731273269289) (lf 3178813)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 15772450916) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 13758931085) (lf 136905372803301)) (node (node (lf 95118293082253) (lf 3473789) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849681) (lf 14430134419) (lf 9372026984762365821102)) (node (node (lf 87421443301511) (lf 10603724830) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311917) (lf 123709890863261) (lf 974951)) (node (node (lf 8191210140627843104918) (lf 125356405981236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 47833655336967) (lf 6913040483) (lf 141304224686305))) (node (node (node (lf 11074117765) (lf 3318163) (lf 11074117765) (lf 11074117765)) (node (lf 1433773) (lf 136355548954736) (lf 1433773) (lf 1433773)) (lf 16040845519) (lf 876643)) (node (node (lf 26939175854089) (lf 109960827043856) (lf 26939175854089) (lf 26939175854089)) (lf 103915996881045) (lf 103367511405016791359471638) (lf 141303419314353)) (node (node (lf 87971199107208) (lf 12080930868) (lf 87971199107208) (lf 87971199107208)) (lf 1564735) (lf 52232909938719) (lf 2056315)) (node (node (lf 88521357631641) (lf 1925184) (lf 88521357631641) (lf 88521357631641)) (lf 8486430125394151096454) (lf 1044961022799544484) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3457383) (lf 11208417415) (lf 11208417415)) (lf 12684992677) (lf 53331750363153) (lf 132507057823917)) (node (node (lf 12013723795) (lf 10201096216) (lf 12013723795) (lf 12013723795)) (lf 532521) (lf 66526426882073) (lf 1007699)) (node (node (lf 981886983952621714) (lf 15436374118) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356260913) (lf 140202699579599) (lf 14020088509751603462204)) (node (node (lf 1351843) (lf 16644595832) (lf 1351843) (lf 1351843)) (lf 114912455614601) (lf 9076870068535266164902) (lf 3424553))) (node (node (node (lf 110511187370119) (lf 3424627) (lf 110511187370119) (lf 110511187370119)) (lf 16040468655) (lf 123709085524113) (lf 110620845065368920025317422)) (node (node (lf 12147957909) (lf 10469507100) (lf 12147957909) (lf 12147957909)) (lf 8254890043) (lf 68725987057755) (lf 1126035161941164210)) (node (node (lf 8117288054694580748428) (lf 109962437656616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55530236715013) (lf 12986944728738332016672) (lf 115457101795695841518534718)) (node (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (lf 1925327) (lf 66527500738633) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 139653278580836) (lf 97318121824421) (lf 97318121824421)) (lf 5436465223) (lf 136904835899561)) (node (node (lf 918828892453732493) (lf 3383707) (lf 918828892453732493) (lf 918828892453732493)) (lf 132503030800529) (lf 14765670548) (lf 62129856716849)) (node (node (lf 118208171532423) (lf 117658348077086) (lf 118208171532423) (lf 118208171532423)) (lf 68723570810909) (lf 16980353181) (lf 16712130775)) (node (node (lf 53328528793629) (lf 131953475846196) (lf 53328528793629) (lf 53328528793629)) (lf 118211393167559) (lf 59930162274341) (lf 1157564759124345056))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 1925295) (lf 139654620758136) (lf 1925295) (lf 1925295)) (lf 1712209) (lf 1925347)) (node (node (lf 114908697059465) (lf 15771762704) (lf 114908697059465) (lf 114908697059465)) (lf 846776247694688404) (lf 122609976533143) (lf 8892402629997261095088)) (node (node (lf 32437673631771) (lf 1597475) (lf 32437673631771) (lf 32437673631771)) (lf 8523358271) (lf 123710025195735) (lf 8523833435)) (node (node (lf 123705863954585) (lf 17046683712) (lf 123705863954585) (lf 123705863954585)) (lf 48933166964805) (lf 108203214782563847118798918) (lf 3211535))) (node (node (node (lf 1122313) (lf 3244399) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 132505178595529) (lf 139104127590573)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 991273) (lf 66526426767385) (lf 679987)) (node (node (lf 51131384569883) (lf 16107044899) (lf 51131384569883) (lf 51131384569883)) (lf 11806208975238779502624) (lf 8265145767599913156766) (lf 139104127525053)) (node (node (lf 1351717) (lf 17047249022) (lf 1351717) (lf 1351717)) (lf 936859236700815496) (lf 66527500755045) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3375481) (lf 110510650499205) (lf 110510650499205)) (lf 8781505959783715618958) (lf 8265082710607389065360) (lf 132507192058063)) (node (node (lf 12147925125) (lf 123155772080156) (lf 12147925125) (lf 12147925125)) (lf 12550824091) (lf 53332555702301) (lf 8389566565)) (node (node (lf 86441664369572614550798358) (lf 126455112319016) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 125907840344261) (lf 141302345490641) (lf 9445881521099733975230)) (node (node (lf 8412526040113556504708) (lf 136353804124246) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1679437) (lf 66528037642281) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3408215) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 136354877866086) (lf 128104447385737) (lf 128104447385737)) (lf 7449731087) (lf 132506789159081)) (node (node (lf 87420906365063) (lf 3506559) (lf 87420906365063) (lf 87420906365063)) (lf 434227) (lf 1761367) (lf 13577312604388730732592)) (node (node (lf 88520954929301) (lf 15771877406) (lf 88520954929301) (lf 88520954929301)) (lf 139100906021045) (lf 69825498701915) (lf 2039929)) (node (node (lf 53330676293663) (lf 548928) (lf 53330676293663) (lf 53330676293663)) (lf 118210990497927) (lf 107598678058756990325784612) (lf 3187075))) (node (node (node (lf 4764917767) (lf 3375461) (lf 4764917767) (lf 4764917767)) (lf 3288703013) (lf 53331750412305) (lf 62129722662989)) (node (node (lf 7674566190327676371080) (lf 139647641436176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 319511) (lf 1108007568553951382) (lf 974965)) (node (node (lf 120407194837147) (lf 13423108168) (lf 120407194837147) (lf 120407194837147)) (lf 8523341871) (lf 140202833862871) (lf 16980598971)) (node (node (lf 123705863905425) (lf 15033172035) (lf 123705863905425) (lf 123705863905425)) (lf 99135164195684672269221896) (lf 108203214782563297027211302) (lf 3326231))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 40133852274697) (lf 40133852274697)) (lf 4228259887) (lf 132505178595473) (lf 1957999)) (node (node (lf 10268876947) (lf 15771828248) (lf 10268876947) (lf 10268876947)) (lf 8120705077) (lf 14832853203) (lf 2023635)) (node (node (lf 88521223397525) (lf 16912449571) (lf 88521223397525) (lf 88521223397525)) (lf 680003) (lf 9371950412022486253726) (lf 1139548160517701820)) (node (node (lf 88253503491431971867082756) (lf 126457259802696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1044949476249731208) (lf 62129454243913) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3473785) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 8855446076609772716176) (lf 132507191861423)) (node (node (lf 2080579607) (lf 131951865233436) (lf 2080579607) (lf 2080579607)) (lf 35738222026781) (lf 15101305051) (lf 8523817079)) (node (node (lf 122606352326811) (lf 138549740404776) (lf 122606352326811) (lf 122606352326811)) (lf 15369609413) (lf 141302345474209) (lf 141304359002361)) (node (node (lf 6912598055) (lf 126458870415456) (lf 6912598055) (lf 6912598055)) (lf 7315497029) (lf 128108608659657) (lf 3375433))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3162443) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005338427527) (lf 138553498501216) (lf 127005338427527) (lf 127005338427527)) (lf 14027432077) (lf 136904835915977)) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446929) (lf 1794259) (lf 9372026984762366017742)) (node (node (lf 84023517438318590189256710) (lf 10940039198) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738221977629) (lf 16980386013) (lf 8523800663)) (node (node (lf 122606218076311) (lf 109963242962996) (lf 122606218076311) (lf 122606218076311)) (lf 47834058006599) (lf 9445746397716005126304) (lf 141304358904033))) (node (node (node (lf 11074084997) (lf 3391835) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957384) (lf 16644923512) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14966972615) (lf 1925227)) (node (node (lf 96217938911367) (lf 98965710602256) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 103367511432038939215151174) (lf 141303419347121)) (node (node (lf 720660063086346376) (lf 11274616867) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905906333) (lf 53332689936415) (lf 17181909238)) (node (node (lf 53330676293661) (lf 15301640256) (lf 53330676293661) (lf 53330676293661)) (lf 127008023044231) (lf 130307497435301) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3359079) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 53331750395921) (lf 68726792429613)) (node (node (lf 10134659219) (lf 92369177608216) (lf 10134659219) (lf 10134659219)) (lf 434217) (lf 53332287348761) (lf 974931)) (node (node (lf 981871590655615122) (lf 15301640227) (lf 981871590655615122) (lf 981871590655615122)) (lf 139650796044462) (lf 140202699612375) (lf 14020088513050675347516)) (node (node (lf 319523) (lf 1925315) (lf 319523) (lf 319523)) (lf 128106595147973) (lf 9076870068535266394278) (lf 3178789))) (node (node (node (lf 92918464454791) (lf 3539313) (lf 92918464454791) (lf 92918464454791)) (lf 7449468943) (lf 123709085556881) (lf 69826572574767)) (node (node (lf 10537345173) (lf 86871887822876) (lf 10537345173) (lf 10537345173)) (lf 8120508441) (lf 16846119067) (lf 1859795)) (node (node (lf 103914654638229) (lf 11274813480) (lf 103914654638229) (lf 103914654638229)) (lf 1859779) (lf 106389051217826615441096736) (lf 14093884496544902398014)) (node (node (lf 125905424130181) (lf 138551887888456) (lf 125905424130181) (lf 125905424130181)) (lf 1925325) (lf 66528037642341) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 131956697071716) (lf 1384489) (lf 1384489)) (lf 15906611405) (lf 132506789388489)) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (lf 97318390276241) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 118208171548823) (lf 10603749406) (lf 118208171548823) (lf 118208171548823)) (lf 68723839311901) (lf 139103322218653) (lf 974935)) (node (node (lf 8191210140627843072142) (lf 126455917625396) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 56630687948871) (lf 15504023779) (lf 141303956250849))) (node (node (node (lf 13221601413) (lf 3375457) (lf 13221601413) (lf 13221601413)) (node (lf 1532077) (lf 138554572243056) (lf 1532077) (lf 1532077)) (lf 14966972559) (lf 1007723)) (node (node (lf 44531361898505) (lf 117657408552976) (lf 44531361898505) (lf 44531361898505)) (lf 103366241173668) (lf 103367511432038939215052822) (lf 141303419117745)) (node (node (lf 87971199090824) (lf 524323) (lf 87971199090824) (lf 87971199090824)) (lf 4362592315) (lf 69825364418639) (lf 8523849851)) (node (node (lf 88521357631633) (lf 16107044928) (lf 88521357631633) (lf 88521357631633)) (lf 8486466157489704943750) (lf 1062975421309026468) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3506535) (lf 13355901063) (lf 13355901063)) (lf 11611185293) (lf 62127843385361) (lf 139104396091597)) (node (node (lf 14161207443) (lf 13087473688) (lf 14161207443) (lf 14161207443)) (lf 532505) (lf 66526963769417) (lf 1007667)) (node (node (lf 1286173) (lf 876579) (lf 1286173) (lf 1286173)) (lf 4362575921) (lf 122609976598687) (lf 141304224768189)) (node (node (lf 1368227) (lf 16912449603) (lf 1368227) (lf 1368227)) (lf 128107132035269) (lf 9076870067985174806694) (lf 3162411))) (node (node (node (lf 110512261111943) (lf 3473779) (lf 110512261111943) (lf 110512261111943)) (lf 12819226791) (lf 132505178546321) (lf 110621361578709332567638062)) (node (node (lf 99516339626117) (lf 10469531676) (lf 99516339626117) (lf 99516339626117)) (lf 12819341499) (lf 53332555816989) (lf 8389599349)) (node (node (lf 8117414157133615939732) (lf 117659019165736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11953832472922519257092) (lf 12986944727638820388896) (lf 141304358985951)) (node (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (lf 1794243) (lf 66527500738601) (lf 3506497)))) (node (node (node (node (lf 1335443) (lf 3359055) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 15435915366) (lf 92919941079177) (lf 92919941079177)) (lf 6376005711) (lf 128108474212521)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961229026328744) (lf 14094467220) (lf 13577312605488510992464)) (node (node (lf 711652314142883974) (lf 123155906297886) (lf 711652314142883974) (lf 711652314142883974)) (lf 68723570745373) (lf 9298167940976811278492) (lf 17114783975)) (node (node (lf 53328528793625) (lf 136351522422836) (lf 53328528793625) (lf 53328528793625)) (lf 127007486189767) (lf 107598678076773038304280644) (lf 1157564758855909600))) (node (node (node (lf 7231862348606289805445) (lf 3490145) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1532067) (lf 139654889193596) (lf 1532067) (lf 1532067)) (lf 53331750412361) (lf 2056427)) (node (node (lf 114909770817673) (lf 131951059927056) (lf 114909770817673) (lf 114909770817673)) (lf 103366241058964) (lf 135804653068439) (lf 9445818464107209818288)) (node (node (lf 50029859676187) (lf 1335363) (lf 50029859676187) (lf 50029859676187)) (lf 69823350956063) (lf 140202833862875) (lf 8523833403)) (node (node (lf 123705863954577) (lf 13422362691) (lf 123705863954577) (lf 123705863954577)) (lf 48933703852103) (lf 108203214782563847118798886) (lf 3326223))) (node (node (node (lf 40133852209159) (lf 3285391) (lf 40133852209159) (lf 40133852209159)) (lf 15906218125) (lf 114912858284177) (lf 8855504637150434525356)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 991257) (lf 1794139) (lf 111830139851395718072385586)) (node (node (lf 51129505521685) (lf 16107462768) (lf 51129505521685) (lf 51129505521685)) (lf 1597507) (lf 9371954918371161194654) (lf 1153060609606910172)) (node (node (lf 55528088969221) (lf 117661166649416) (lf 55528088969221) (lf 55528088969221)) (lf 8560226109437932765320) (lf 57731273498697) (lf 3326251))) (node (node (node (lf 92919001325701) (lf 3408249) (lf 92919001325701) (lf 92919001325701)) (lf 1450033) (lf 8855378520966094717072) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 125354795368476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16845856923) (lf 68725987057693) (lf 8389566517)) (node (node (lf 86441664369572614550765582) (lf 15771959336) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 15369576645) (lf 123710025113761) (lf 9445881521099197104318)) (node (node (lf 1368103) (lf 138552827412566) (lf 1368103) (lf 1368103)) (lf 5436448837) (lf 62129453998121) (lf 3227973)))) (node (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 128104984289417) (lf 138553901154406) (lf 128104984289417) (lf 128104984289417)) (lf 100949364644900102929432590) (lf 136904835670185)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 483379) (lf 52232775721031) (lf 132507192107217)) (node (node (lf 84122774184073) (lf 131951999451166) (lf 84122774184073) (lf 84122774184073)) (lf 139100906021021) (lf 53332690001999) (lf 13872496543863466164312)) (node (node (lf 35736342732825) (lf 1597504) (lf 35736342732825) (lf 35736342732825)) (lf 127007083520135) (lf 107598678076773038304034852) (lf 3195139))) (node (node (node (lf 4765048839) (lf 3391845) (lf 4765048839) (lf 4765048839)) (lf 4094042157) (lf 53331750395977) (lf 62129722662957)) (node (node (lf 7674638247921714299016) (lf 85772107743256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4228276263) (lf 1108003719927611542) (lf 1007733)) (node (node (lf 120407060603027) (lf 14362001443) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 123710025162911) (lf 17114816731)) (node (node (lf 725166411895472272) (lf 15033983072) (lf 725166411895472272) (lf 725166411895472272)) (lf 99135754491495030974873608) (lf 131407277777095) (lf 3522845))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 40134926016521) (lf 40134926016521)) (lf 3288719375) (lf 123709085556937) (lf 69826572574823)) (node (node (lf 10537312403) (lf 131951596797976) (lf 10537312403) (lf 10537312403)) (lf 8120606761) (lf 16846135515) (lf 2023603)) (node (node (lf 121506840682651) (lf 16912769148) (lf 121506840682651) (lf 121506840682651)) (lf 811075) (lf 1843297) (lf 1153060608667254972)) (node (node (lf 99517413531813) (lf 13422649416) (lf 99517413531813) (lf 99517413531813)) (lf 12175328519692063703106) (lf 62129454243881) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (lf 62125695672337) (lf 1728595) (lf 140203773452495)) (node (node (lf 5838675991) (lf 136349911810076) (lf 5838675991) (lf 5838675991)) (lf 68723839311931) (lf 139103322218715) (lf 8121147495)) (node (node (lf 105014166282391) (lf 139649252048936) (lf 105014166282391) (lf 105014166282391)) (lf 13758931077) (lf 141302345375905) (lf 141304359002353)) (node (node (lf 6912532487) (lf 15033262176) (lf 6912532487) (lf 6912532487)) (lf 100344827939109294114897932) (lf 128108608659625) (lf 3408201))))) (node (node (node (node (node (lf 1106053) (lf 3195211) (lf 1106053) (lf 1106053)) (node (lf 783718705347707014) (lf 139653010145376) (lf 783718705347707014) (lf 783718705347707014)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 42333143965709) (lf 3416479) (lf 42333143965709) (lf 42333143965709)) (lf 97318524493969) (lf 1728659) (lf 9372026984762366017710)) (node (node (lf 87421443301523) (lf 92369580261406) (lf 87421443301523) (lf 87421443301523)) (lf 68723839311925) (lf 15101304989) (lf 1040503)) (node (node (lf 105014032031887) (lf 117659824472116) (lf 105014032031887) (lf 105014032031887)) (lf 56630151028807) (lf 1153045214564843680) (lf 141304224751857))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915941000) (lf 16913358972) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 16040714439) (lf 893035)) (node (node (lf 113810124955783) (lf 9664200720) (lf 113810124955783) (lf 113810124955783)) (lf 93091568025196665124454420) (lf 103366625961301253300994070) (lf 132507057660081)) (node (node (lf 87971199107220) (lf 11275624488) (lf 87971199107220) (lf 87971199107220)) (lf 851282596235411612) (lf 69825498701855) (lf 16712122600)) (node (node (lf 53330676293657) (lf 15435874368) (lf 53330676293657) (lf 53330676293657)) (lf 8486466157489772093634) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3408231) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 62127843418129) (lf 139104396091621)) (node (node (lf 10403094675) (lf 98966247473176) (lf 10403094675) (lf 10403094675)) (lf 434201) (lf 66526426882121) (lf 974899)) (node (node (lf 981886983952629915) (lf 15302156388) (lf 981886983952629915) (lf 981886983952629915)) (lf 139650796044446) (lf 122610245099679) (lf 14020088513050675216444)) (node (node (lf 417827) (lf 16107044931) (lf 417827) (lf 417827)) (lf 110514274869385) (lf 8781695141208057757862) (lf 3227941))) (node (node (node (lf 110510650499207) (lf 3359091) (lf 110510650499207) (lf 110510650499207)) (lf 11879702695) (lf 132505178579089) (lf 69826438291535)) (node (node (lf 99516071190661) (lf 92369446043676) (lf 99516071190661) (lf 99516071190661)) (lf 1531963) (lf 9224371956933029675162) (lf 1859763)) (node (node (lf 103914654638221) (lf 11274838056) (lf 103914654638221) (lf 103914654638221)) (lf 1613893) (lf 12986944728738600517664) (lf 14093884496544365527102)) (node (node (lf 99517413499013) (lf 139651399532616) (lf 99517413499013) (lf 99517413499013)) (lf 1695939) (lf 62129454227529) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 1204359) (lf 1204359)) (node (lf 3288670247) (lf 136354743648356) (lf 3288670247) (lf 3288670247)) (lf 15906480269) (lf 132506789388457)) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833321) (lf 14832672917) (lf 1974385)) (node (node (lf 118207768879239) (lf 13087522846) (lf 118207768879239) (lf 118207768879239)) (lf 33538661785629) (lf 16980353229) (lf 17114800375)) (node (node (lf 1318945) (lf 12080472116) (lf 1318945) (lf 1318945)) (lf 56630687883271) (lf 8634112179769926238370) (lf 1157564759124410608))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 1925293) (lf 139654083887216) (lf 1925293) (lf 1925293)) (lf 16040714383) (lf 1941739)) (node (node (lf 26939175837705) (lf 123154966773776) (lf 26939175837705) (lf 26939175837705)) (lf 103366241173652) (lf 103367511432038389123694614) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 1335360) (lf 1269787) (lf 1269787)) (lf 69823350956091) (lf 52232641437727) (lf 8389615707)) (node (node (lf 123705863954589) (lf 16643981376) (lf 123705863954589) (lf 123705863954589)) (lf 1646665) (lf 1062977070777794724) (lf 3178761))) (node (node (node (lf 13356032135) (lf 3539303) (lf 13356032135) (lf 13356032135)) (lf 15906218149) (lf 62128917192721) (lf 139104396091565)) (node (node (lf 12013756563) (lf 109961363914776) (lf 12013756563) (lf 12013756563)) (lf 991297) (lf 53332287234073) (lf 811091)) (node (node (lf 33537319477275) (lf 1925155) (lf 33537319477275) (lf 33537319477275)) (lf 4362575905) (lf 140202699579551) (lf 141304224653501)) (node (node (lf 1466531) (lf 16913031292) (lf 1466531) (lf 1466531)) (lf 128106595131529) (lf 1908841) (lf 3195179))) (node (node (node (lf 84122371432581) (lf 3506547) (lf 84122371432581) (lf 84122371432581)) (lf 16040452263) (lf 132506252353681) (lf 110621361574202983892762670)) (node (node (lf 10537312389) (lf 109961632350236) (lf 10537312389) (lf 10537312389)) (lf 12685107355) (lf 68725718605853) (lf 8121131109)) (node (node (lf 8117414157133615890572) (lf 123156577386536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11953940561512599404548) (lf 141302345490653) (lf 9445881521099734106334)) (node (node (lf 6641602578041397330052) (lf 15772336214) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1925339) (lf 57731139051561) (lf 3522881)))) (node (node (node (node (lf 1597587) (lf 3490127) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 15772467302) (lf 97318121808009) (lf 97318121808009)) (lf 7449747535) (lf 136905372803273)) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (lf 1080961229026328720) (lf 120960373522580) (lf 13577312605488510992432)) (node (node (lf 963857191810515078) (lf 125354929586206) (lf 963857191810515078) (lf 963857191810515078)) (lf 95507501207548606221221916) (lf 1826911) (lf 17114783959)) (node (node (lf 35736342749201) (lf 138550545711156) (lf 35736342749201) (lf 35736342749201)) (lf 113812943986823) (lf 107598678076773038304280612) (lf 1157563659344281824))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (lf 1925307) (lf 62127843434569) (lf 1941613)) (node (node (lf 114910844690577) (lf 136349106503696) (lf 114910844690577) (lf 114910844690577)) (lf 516135) (lf 1108007568553951430) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 1597603) (lf 87421711769747) (lf 87421711769747)) (lf 8523341883) (lf 123710025195679) (lf 17114833147)) (node (node (lf 88521223381137) (lf 14362001475) (lf 88521223381137) (lf 88521223381137)) (lf 48933703852101) (lf 108203214755541699262988326) (lf 3522833))) (node (node (node (lf 40133315338245) (lf 3342703) (lf 40133315338245) (lf 40133315338245)) (lf 1433647) (lf 132506252353743) (lf 9298240007368015970476)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 4362510377) (lf 104576584825608357357961242) (lf 2056439)) (node (node (lf 51131384602653) (lf 16643981347) (lf 51131384602653) (lf 51131384602653)) (lf 565315) (lf 9371954918371161129118) (lf 1153060609606910140)) (node (node (lf 55528894341157) (lf 123158724870216) (lf 55528894341157) (lf 55528894341157)) (lf 1044945627757707400) (lf 57731273498665) (lf 3375413))) (node (node (node (lf 110511187370117) (lf 3424633) (lf 110511187370117) (lf 110511187370117)) (lf 62126769446959) (lf 8855446076609906966672) (lf 140203907735759)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 9224227824150620029082) (lf 68725718491165) (lf 7852564533)) (node (node (lf 88521357615255) (lf 131952670539816) (lf 88521357615255) (lf 88521357615255)) (lf 13490495621) (lf 141302345490593) (lf 9445881518900173848766)) (node (node (lf 56628003282983) (lf 139652339056726) (lf 56628003282983) (lf 56628003282983)) (lf 7315529805) (lf 66527500509225) (lf 3293509)))) (node (node (node (node (lf 4630585349) (lf 3473751) (lf 4630585349) (lf 4630585349)) (node (lf 792726454291169416) (lf 139653412798566) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027448519) (lf 9150666052579048063176)) (node (node (lf 113809185431687) (lf 83572547584016) (lf 113809185431687) (lf 113809185431687)) (lf 12550840499) (lf 48934106488855) (lf 132507192074449)) (node (node (lf 88520954929289) (lf 136350046027806) (lf 88520954929289) (lf 88520954929289)) (lf 103915996946589) (lf 69825498701911) (lf 141303956300009)) (node (node (lf 53328528777241) (lf 13422362688) (lf 53328528777241) (lf 53328528777241)) (lf 127008023109831) (lf 130307766132933) (lf 3227907))) (node (node (node (lf 9597689991) (lf 3424613) (lf 9597689991) (lf 9597689991)) (lf 4094009381) (lf 62127843418185) (lf 68727060930637)) (node (node (lf 7674638256168252850316) (lf 86871619387416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228177943) (lf 1108007568553853078) (lf 958563)) (node (node (lf 102815008776339) (lf 14362632278) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 140202833862863) (lf 17114816699)) (node (node (lf 1008894837821505680) (lf 15301640259) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 99135754527523827993837576) (lf 131407277777063) (lf 3408159))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 40134926082057) (lf 40134926082057)) (lf 7449485359) (lf 132505178579145) (lf 62129856897103)) (node (node (lf 12147925139) (lf 136349643374616) (lf 12147925139) (lf 12147925139)) (lf 8120606745) (lf 14832853147) (lf 2056419)) (node (node (lf 103914386186389) (lf 17046683683) (lf 103914386186389) (lf 103914386186389)) (lf 1614019) (lf 53332689952801) (lf 2089087)) (node (node (lf 125905692598437) (lf 15772221512) (lf 125905692598437) (lf 125905692598437)) (lf 1695949) (lf 66527500755017) (lf 3473719))) (node (node (node (lf 110512261177481) (lf 3187075) (lf 110512261177481) (lf 110512261177481)) (lf 35737416572945) (lf 6107619411) (lf 140203773452463)) (node (node (lf 5838659603) (lf 138548935098396) (lf 5838659603) (lf 5838659603)) (lf 33539064504349) (lf 16980353243) (lf 8121147479)) (node (node (lf 122606352326807) (lf 12080119860) (lf 122606352326807) (lf 122606352326807)) (lf 15369543813) (lf 1153045214564942032) (lf 141304359002337)) (node (node (lf 96218610196615) (lf 15772418144) (lf 96218610196615) (lf 96218610196615)) (lf 14027432133) (lf 136905372803303) (lf 3424585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28de1c484c10949 0x28e64d084c31345 0x28ee1c6851d0949 0x28f6031806f0031) (w 0x3b40f3831f0569 0x3b40f082b483cf 0x29063968764947f 0x1d92521c707067a)) (q (w 0x62522c6c50d96 0x20f2523c06b00ee 0x292642d883d910e 0x129e25686c5094d) (w 0x12b638b854b096d 0x1fec525c8931031 0xe242f183bf094e 0x293e2938a42949b))) (q (q (w 0x20bc528c8871109 0x159c52ac74314a7 0x171252bc64309e2 0x1d8a52cc6dd0dce) (w 0x27c05e4a5b8cba 0x1dba04fc3f1012a 0xe0252ec6db0dc2 0x124c3238a5f8062)) (q (w 0x121439c87550922 0x56c063814294c3 0x150429b83f094c7 0x1b1c36984a894cb) (w 0x1d5437084928d8f 0x29a639b875494cf 0x434535c7170975 0x364073801894db)))) (q (q (q (w 0x29c6449889094df 0x1d1c3b28a739106 0x29d639687050a62 0x29de083810b0031) (w 0x12fa53cc1010955 0xe4c25cc4b90db6 0xddc24a4a7b8a72 0x216a53fc0f314fb)) (q (w 0x1a543a18a8194a2 0x2a163c489a29507 0x6cc0954a879362 0x2a2e2c585b29513) (w 0x2a36448889310e5 0x1fa2547c0eb0925 0x1dec4d84a91910e 0x191c5344a939366))) (q (q (w 0x201a54ac9ad134a 0xf743d98a979102 0x2a6639b87588f67 0x224454dc8931059) (w 0x1b5254fc56b153b 0x1c9a3d6c7ad10ce 0x2a8630288678e22 0x1c82551c3410471)) (q (w 0x153c5354aa58ef6 0x261c48489990906 0x2aa61cd8050954f 0x207a555ca93135d) (w 0x1ca2556c84b10c2 0x184c4d24aaf8c3a 0x169a558c965135e 0x2a6c40c4ab38c2a))))) (q (q (q (q (w 0x20d255bc4a5156b 0x15ac3f68835906e 0x20d42b44ab986a6 0x12f255ec89b1577) (w 0x1b2c3b04abf8732 0x1242561c4a51583 0xae43b24ac586e2 0x2b2639b8756958f)) (q (w 0x7740f18a0b0471 0xe6c25c4acb8396 0x2b3e1998764959b 0x2a62568c8930fcd) (w 0x174c4fc4ad38efe 0x2b5e449888295ab 0x23a256cc6170e51 0xdc424c4adb81d6))) (q (q (w 0x2b7e234858895bb 0x2b86387871313ed 0x2162571c0eb12c5 0x2b9e4228ae59126) (w 0x1d72574c0eb1329 0x3ac0944aeb8c8e 0x2bbe075899695db 0x264a578c0eb1331)) (q (w 0x20ac4064af381d6 0x203611483dd0fa6 0xaba57ac7130e49 0x6257bc0df0542) (w 0x106c5614af981be 0x187439344198832 0x2bee1cd80189587 0x1f5611487a70fa9)))) (q (q (q (w 0x88a57ec4830925 0xc8c3ac4aff809e 0x29b62a78a6c9603 0x2c0e2b48a9d1485) (w 0x2b6a582c1ab0249 0x144c2494adb81ca 0xf5c1ff83d8960f 0x1eee3d387ba9613)) (q (w 0x272e4ac89cb0031 0x1262585c39b0979 0x2c361b8851101ba 0x2a92568cad11121) (w 0xd8457d4aa58e1e 0x2c3e0dc89a295f7 0x2c460e581cd0445 0x2112589c87910ed))) (q (q (w 0x2c5e41d8b159126 0x15fa58cc7330ec9 0x1f4c1144b1b8a12 0x2c7638787248fa7) (w 0x2c7e0d985430b0d 0x1d8c572cae51121 0x182410182249643 0x2c962868b009647)) (q (w 0x4f6246813d09cd 0x2c9e327828f0d71 0x62594ca450951 0x62595c10f0212) (w 0x43c0848905121e 0x29dc4894905821a 0x2416482893f1372 0x2be2487c8791111)))))) (q (q (q (q (q (w 0x17044334af981e6 0x2cb627a87468b83 0x2b72597c4dd0dd5 0x14c0964b318a22) (w 0x216c34d4b33831e 0x2cde2748746966b 0x1d1259cc4830975 0x2a444424b3b94e6)) (q (w 0x2cf6070812c9523 0x16aa59fc4090cad 0x2a5c4284b4186ea 0x207254bc66b07ba) (w 0x2d1644b8b4390f2 0x21e43ff4b47894a 0xf045a5c8311693 0x1dba5a7c56b169b))) (q (q (w 0x93c32b4b518e6e 0x8e25a9c5a70b56 0x1d4424b4b558642 0x2d5e15882b50dd2) (w 0x158a5aac31b16a9 0x22143a34a5594aa 0x294c3a347a98f52 0x1f6a5adc56d16b3)) (q (w 0x1484160856b1536 0x20223edc19b0662 0x1b242cb4a9b90e2 0x1c1428f84a496bb) (w 0x2d8632885a696bf 0x8e25b1c2f9055d 0x1d9218ec31d064a 0x149c2b58325953a)))) (q (q (q (w 0xbc41a24b65866a 0x1e921a2c18d0312 0xa8406947a58f4e 0x9243528b3e8f4f) (w 0x78c2d482270b56 0x2d9e41a8562967f 0x1d1a410c8371041 0x294c2b64b698e5a)) (q (w 0x2db655b856696d7 0x159a5b7c4490ad9 0x9243574b5996b2 0x2ad42b34b718d6e) (w 0x1abc5b8865896e7 0x2dde39f823896eb 0x200a5bcc6410e89 0x113c2b54b7b906e))) (q (q (w 0x1e843cf800496fb 0x276431c89e08f3f 0x2dfe31b86b28f43 0x22925c0c3fb0e85) (w 0x1eac3f04b838896 0x15b45a583ba970b 0x2e261008238970f 0x1f625c5c63912ed)) (q (w 0x2d2c2b647ab8f56 0x2e1e2258b868fb3 0x8a25c6c4490771 0xcac3bc47d18fa2) (w 0x2e463648594971f 0xf725c9c5ef1419 0xc6411c48099012 0x2a443a5431f863e))))) (q (q (q (q (w 0x2e56430885e9523 0x15b434d8b979066 0x1dec3c08a2c9733 0x28d43c38a2e9737) (w 0x4ec2734b9b9736 0x1ff25cec73d0a92 0x92c1574b9f907a 0xb34163897e9743)) (q (w 0x200643088009747 0x242a5d2c0cf0545 0x113c4554ba7867a 0x194c2d44ba98892) (w 0x69c0cf88ea8ca7 0x1e6c3cc80049757 0x1e6e31a8b768f33 0x2dde16682d112c9))) (q (q (w 0x2dce28f8b7316bd 0x26aa5d6c7370ee1 0xdfc2d54baf859a 0x2ece19e8a749763) (w 0x2ed62538ab50ad5 0x25f25dbc37f0931 0x34a5dcc96d0a3e 0xcfc3bc4bbb826e)) (q (w 0x2efe03780ba977b 0x22b25e0c07b0181 0x64c5ac4bc3836e 0x1d0a5e2c6f50626) (w 0xbcc3754bc78c72 0xc443a24bc985ea 0x2ad42b143118c82 0x2f360448bbe9797)))) (q (q (q (w 0x4b25dec73f1779 0xa141a94bcf8102 0x2f4e18988ea97a3 0xca25eac6cb0949) (w 0xa4c5e04bd78496 0x1d8457286969783 0x16541b3849897b3 0x12525edc6c909d2)) (q (w 0x224c41d4bdd8906 0x2f860d58bce97bf 0x2f8e29883350ec9 0x16ca590cb210d2d) (w 0x2f9e2558be58d9e 0x141439286db0921 0x1d5c2d082ac97d3 0x1ca439286d70dba))) (q (q (w 0x1b8c12182ac8b43 0x302124c2490eae 0x19743b04beb8142 0x4cc09a880c97db) (w 0x2fc65ef889097df 0x225a5f9cae50d31 0x1e343914bf590f2 0x2fe638885ff17ef)) (q (w 0x1c442fc858d0b91 0x2ff633f823897f7 0x12da5ffc90f107d 0x14cc25b4c018a72) (w 0x120c25e4c038912 0x301e41b884c980b 0x30264cf86111349 0x16d43a28ad71089))))))) (q (q (q (q (q (q (w 0x1c9a56bc58b0c72 0x301c4014c0b8c22 0x2b5e3798ad69007 0xad2603c7110e49) (w 0x2e7c1df4c0d83a6 0x199c334880c981f 0x304e36785b69823 0x7c257cc36115f1)) (q (w 0x18143934c158066 0x217643c885c982f 0x29ba60cc8490d2e 0x4340958127008a) (w 0x1d8c19e890b0366 0x25fc4248879112e 0x26740fc82c50b72 0x269c38185cf125e))) (q (q (w 0x14a44064c1b8706 0xfdc32083370676 0x1a5c3b18761082a 0x21e442c88970d32) (w 0x16e442288491126 0x1974381872d03f2 0xe0c60d89a1183b 0x23244d4899b125a)) (q (w 0x26c439685cf05a2 0x26b432e855d150a 0x1e0c4d989a70f1a 0x18e460c85b49837) (w 0x18444d2858b1833 0x7e460e8389133e 0x173c4d4899b125a 0x1c0c2ae8a851362)))) (q (q (q (w 0x26cc3c689ad0cba 0x43425f4c1f8f06 0x1d8419e85171216 0x2e9c16044bf8ec6) (w 0x28f25d3c0f7021a 0x2e9c25e812b0916 0x267c22688a70376 0x18e436889a50c22)) (q (w 0x212434c86970b6a 0x1fc443c88590fc2 0x224444e88971126 0x24bc4ce81f9097e) (w 0x1974381872d0b9e 0x1b46021812a897f 0x306c60f84bf1341 0x1e344d889b3135a))) (q (q (w 0x269c2ae8a850f06 0x2b5a25fc2d11192 0x1c92448c72d0cba 0x197460c44bf897e) (w 0x941584ad78b16 0x290a5d3c0e7025a 0x2e9c53b4c198a62 0x1b4c2574a778366)) (q (w 0x306e3ef881f0582 0x162c2db884b10c2 0x182c4cf89a50712 0xb0260fc5cf0c2e) (w 0x225c3ef876b0d9a 0x2124425887910c2 0xe242c58c088d9b 0x197436685b90b6a))))) (q (q (q (q (w 0x1b362988c1f135a 0x3dc53b890b067a 0x1dae2e7892f133a 0x173c19e81010d99) (w 0x6cc07581268d9b 0x25fc3b586cd1216 0x26cc4d081f9058a 0x1b7437c870f0e26)) (q (w 0xb4446489a7097e 0x24b41c48c1c897f 0x2a144d889a91336 0x17743c189b30aba) (w 0x12fc394878d135a 0x2c5c2cb4c09934e 0x266c4968c1c983f 0x157454289b11352))) (q (q (w 0x26cc3c689ad0bba 0x1a5a60ec7290f06 0x31c0934c219492 0x6cc53b818b148e) (w 0x242c195851707b2 0x30643b187610866 0x21e442c88970d32 0x267442288491126)) (q (w 0x16020c5c72d125e 0x13a448585170366 0x225c3a38c190ec2 0xabc43c82f91112) (w 0x291c10880d90f96 0x16a41ec81d300a6 0x1a5c34c86370866 0x846396892f133a)))) (q (q (q (w 0x4ac093803f14dd 0x145c0d98a77031a 0x1d8c3b0890b0656 0x217c43088991832) (w 0x62c2da86bf0422 0x30244cf8c1d0706 0x1974396892f133a 0xb144bf86dd0db2)) (q (w 0x1c9c0fc8ad7134a 0x1c0c2ae8a851362 0x26b42ee87831366 0x232425f87290f1a) (w 0x268201fc9a705a2 0x12fc393803f0e26 0x62e36485b2807f 0xcf408085311835))) (q (q (w 0x12fe07582b08423 0x20fa3e5c45d0b11 0x118c52f483f90f2 0x1b6c2c484910926) (w 0x291e5fa8848908b 0x242252fc81f0949 0x2b5e4c1899114ca 0x161a425c8611095)) (q (w 0xfc45328bf588ae 0x2116422850309f6 0x299622b85390b0d 0x262a604c0771679) (w 0x18e43a24c1b858a 0x21064308840983b 0x308e0958023024d 0x4b4612c0270929)))))) (q (q (q (q (q (w 0x17e43934c2781d2 0x1ca2615c7111853 0xbb45eb4c2d8bfe 0x2e9a5ebc2b1055e) (w 0x26844538b2b0376 0x225434d8c19089a 0x24bc53b890b10b6 0x3ac1574b2b933a)) (q (w 0x30c63a282f9185f 0x1bcc5958887110a 0xad2595c72d0c72 0x13a45474c3381c6) (w 0x269437988850e86 0x12c02685cc910b 0x6ec51e812d14de 0x1a5c226865b114e))) (q (q (w 0x2214443885b0d36 0x2cac37386e90542 0x18e44cf892f133a 0x4aa595c72d134a) (w 0x113445381bb147a 0x2214443885b0d36 0x24bc4ce86e90542 0x22164d28639133e)) (q (w 0x4ac09380d91479 0x222c6184c358376 0x113434d885f10c2 0x2cac4428c35114e) (w 0x26cc37986390e5a 0x267c54287831362 0x25fc39386050e4a 0x2fe44d685e9058a)))) (q (q (q (w 0x26744978c2b134a 0xfe01f87110aba 0x1a6c3ffc85d0ffd 0x217602e844d0786) (w 0x21da42fc6e3055d 0x218638e8747121e 0x12aa43bc6ed0e5a 0x292c43948859826)) (q (w 0xe2438e84a7121f 0x2a3438e4b2b898e 0x1c7448784a8951b 0x30c609c82f6921f) (w 0x290261bc5050eb9 0x166a61cc6fb151a 0x12c3684c3b86ce 0x9b402582068da3))) (q (q (w 0x30f63238756840f 0x30fe4f8838913c1 0x125240ccbdf1031 0xb4c5184bdf81d6) (w 0x1d0c540869a9883 0x173436f87709503 0x1b9c1564c438e2a 0x311e075812c988b)) (q (w 0xac2624c44d0785 0x120c5ef4c4b8dce 0x313e15082b0989b 0x12e23d2c7a50009) (w 0x14ec25c4c518a66 0x17cc2f68a0c98a7 0x29bc51e812c98ab 0x315e58e8a2494df))))) (q (q (q (q (w 0x16e262cc1011239 0x4245374c5b8712 0x1c145f14a6f821e 0x317e19a8a7498bb) (w 0xac2630c2310651 0x2b443b44c6383da 0xf02568c65d06a6 0x113432e86990ffe)) (q (w 0x319e16589ae98cb 0x319a634c58b0b69 0x2e841584c6b85a6 0x31b629d8a6a9743) (w 0x26cc4d3820f0ed5 0x45a3b5c03f1342 0x12ba637c009000e 0x1952638c89b1042))) (q (q (w 0x1d642d0824f0a12 0x1b7415686d70eae 0xb2c3b545a18e4a 0x1be436e8af50e52) (w 0x31ac39287110e1e 0x182c30b88448ed7 0x242c14181b3135a 0x30d410786cd114e)) (q (w 0xfc4d089b3134e 0x1ca457a899d1356 0x1c94388870f0df2 0x2b42366c76b18d6) (w 0x1a623b5c531066a 0xb2c36647ff8ffe 0x211636d84928d9b 0x3032639c283114d)))) (q (q (q (w 0x9fc45a4c0d85f2 0x30d4639427f8502 0x1e344ce803f135a 0xe244d348b58d9a) (w 0x7c403e8c2b133e 0x2e9c1588ba1025a 0xb0436984af01d6 0x1fc443c87e1103a)) (q (w 0x14c460c889d112e 0x3dc53b890b067a 0x267453789a10e0e 0x28f462346d38376) (w 0x229c0dd86d30542 0x26c44d6820f0506 0x267401f88b51366 0x1e343c48783041a))) (q (q (w 0x4b201fc6cd18d6 0x1fc43f7420f8af6 0x2274369c3530d9b 0x1fbe19a83528fc3) (w 0x1a6a01fc2cb007d 0x162c2db481d889a 0x7c245ac7090712 0x28f6158849506ea)) (q (w 0x2322537c4c913c5 0xb4446f4a7796ee 0x311e1068a76986b 0x21e4424403f807e) (w 0xfe165803e9093 0x31ce0e581cf097d 0xb444614c75807e 0x124a01fc03f18ea)))))))) (q (q (q (q (q (q (q (w 0x1bb461c4c758a0a 0x31de1b380349873 0x1292613c6db184d 0x2a441a94c798712) (w 0xa0c4d64a918c72 0x1f845f14c7b914e 0x1f8638283350e5a 0x29023e1c7f10f85)) (q (w 0xb4c4ca4b3b9676 0xb2c4bf4c7d858a 0x1d5201fc03f18ff 0x32062828be90b3e) (w 0x2f8a01fc2c5007d 0x19e43cd4be38e5a 0x23da641c7770ee6 0x23ba642ca1d061a))) (q (q (w 0x1fd2643c9e5061a 0xac23fac3dd1536 0x1ba43278647182a 0x1414547849914ce) (w 0x169432a4a9b81d6 0x1ba420482b11742 0x1414547849914ce 0x18bc53345a581d6)) (q (w 0x2a6c07585050b4a 0x2a6e5518c828b4b 0x1e6c11c833f0ee5 0x1dd436b87769547) (w 0x1dde15081168eeb 0x7c260ac5311481 0x81a644c02b049a 0x72c6444207839a)))) (q (q (q (w 0x8260e682089913 0x1a32151c1cf0545 0x18c4342468d8c62 0xeb61b083ac8d0b) (w 0x1a1a344c6310d11 0xd841d346878c62 0xeae1b083aa874f 0xea22c7c3650b1d)) (q (w 0xd7c1c043a986c2 0x82e0e6820a8703 0x1952345c6310d15 0x18bc32b46558c5e) (w 0x196631786588caf 0x7ba0f8c1cb03e1 0x72c0f941ef8396 0x322e389872083e7))) (q (q (w 0x1c9a5d2c2f31749 0x1e3456c4c8d8e26 0x324636e82ae991f 0xe421b7c35706dd) (w 0x70c0ed439186b2 0x19b6314866c83b7 0x19ba1b6c35706d9 0x18a4335466f8c52)) (q (w 0x2c8e0368b228cd7 0x22d25e6c1b71799 0x1c2451b48b58baa 0x324e3818a5a946f) (w 0x2b3a51dc7091475 0x1e245f44acf8e0e 0x2f8e3828be297d3 0x21da124c3210491))))) (q (q (q (q (w 0x1c1c10848778df6 0x30563828c148423 0x3202448c5d11121 0xfb45304c818f12) (w 0x295e3798a5694c3 0x2f1220cc52d0831 0x1c245954bc589ea 0x2176141885c9657)) (q (w 0x1daa548c6f31521 0x1c0c568476b8e12 0x30463148c1095a3 0x27a632c5db18c9) (w 0x1c343ed409f8026 0x1e8e3d180048fb7 0x8a2002c79d0009 0x1f3c114479d8f9a))) (q (q (w 0x1f3640283dc8453 0xf723e7c80707b9 0x203c1ee48059016 0x201e40883fc87bb) (w 0x10721fec81307f9 0x205c20e480b902a 0x203e41284d6883b 0x1b5226bc82709ad)) (q (w 0x21ac36a481190d2 0x205643786d49027 0x202a36ac86d0da9 0x221c403480b9126) (w 0x203e443880e900f 0x204a408c8871021 0x20dc3e0481390f2 0xff641b83fc8f83)))) (q (q (q (w 0x1ef220ec8370839 0x1fc43db47bd8fe2 0x1e7643f879c8f6f 0x123e6c87f0f99) (w 0x220411440059102 0x1f3e44087ce8453 0x1fe23e3c8710f8d 0x215440247f190e2)) (q (w 0x1fde41587f68ff3 0x1ed23d1c82b0f45 0x1f943e447b58fca 0x1f964e280188f93) (w 0x621f3c3e70031 0xd7c00c436386c6 0x2016499801886bf 0x621aac3550031))) (q (q (w 0xd9400c436186c2 0xf861f0801886cb 0x621f6c3ed0031 0x267400c481792d2) (w 0x209e4e78018904b 0x62415c9d30031 0x233400c48379372 0x21a64de801890ab)) (q (w 0xfc200cc9830031 0x24dc1f84017802e 0x3600683f090d7 0x21aa009c01307e1) (w 0x25443f243f192a2 0x163e0e8858e8fcb 0x2012435c1cf1749 0x24d41aa48058382)))))) (q (q (q (q (q (w 0xd960e8836486ab 0x209240bc927102d 0x25744134825925e 0x20ae4b0882a904f) (w 0x215241bc93f106d 0x250c43448559186 0x66495801890d3 0x2982436c7031121)) (q (w 0x1c1420c486f87c6 0x21c60cd8b648833 0x217243cc5df1655 0x184c59f485d8bea) (w 0x27e003809e90ff 0xd8a3edc1010fb5 0x19dc440c013001a 0x2202443c48714ba))) (q (q (w 0x18bc32688870a7e 0x124c5338487090a 0xddc1b148818a0a 0x14142498499090e) (w 0x17dc2f689d8910f 0x18341ba83da9123 0x940f8489388d2 0x272a466c2b11742)) (q (w 0x28940068013002e 0x24de3798c1c9267 0x25460138c6f0251 0x16a414f864b0651) (w 0x78c62582b50562 0x14fc00949698c1e 0x94c3ac49838a6a 0x1b844dcc655133b)))) (q (q (q (w 0x299c24984990812 0x54c3a149bd8a0a 0x1f0c5288173126e 0xcf460c889d112a) (w 0x54e31c872d0a62 0x2716111824303e5 0x1cfc5d08329055d 0x78c62749cf8dc6)) (q (w 0x36c074881693a7 0xa1431c881c94c3 0x11a430d83d89657 0x26141c4898c967f) (w 0x1dcc138834296cb 0x1e7a5d2c73716a2 0x12a425384810716 0x21c22088068717))) (q (q (w 0x21e32184f706d2 0x11064c9865d1319 0x2762403c1e10561 0x286260ec5e50be2) (w 0x23a2627c5d30bca 0x1d5264ac307061a 0x1bbc50849b99372 0x115c2bf4c978dda)) (q (w 0xd7a64dc53f1933 0x12645478c9d890e 0x32861988910993f 0x1cdc24884091371) (w 0x54a651c50514d2 0x2f6c49b41538de6 0x216c41e8a510e96 0x2f6e3798b2b0c72))))) (q (q (q (q (w 0x2dba652c367092d 0xbc1564b6f899e 0xad4644816e994f 0x165c36487429953) (w 0x32ae379883d14a2 0xf0a656c4490785 0x93c32a47d98fb2 0x32c639b8772995f)) (q (w 0x162c32e81f90b69 0x32d628d8b189967 0x32de21c844307b9 0x31a265cc63b0d29) (w 0xa7c6184cbb83f2 0x196c28b876e9863 0x17cc2f48a0e997b 0x146e28d8566997f))) (q (q (w 0x1d62660c5451265 0x13b428d4cc38e76 0x331620580948a37 0x16da663c0330701) (w 0x149c3b44cc983f2 0xe5c1e94ccb867a 0x32ce3838cb2999b 0x144c667c0f10925)) (q (w 0x334e206875899a3 0x2b1266ac3930959 0x3cc2494cd78a1e 0x4c00b882499b3) (w 0x19742d94cdb801a 0x1d9266fc58b19bb 0x44c56643398672 0x33863e18172959b)))) (q (q (q (w 0x18e42ca4ce3913a 0xd744df89cd19cb 0x1cb449b4ce786ae 0xc5e3f1831699d3) (w 0x1d0c31682eb0f3a 0xb41c042eb8e96 0x1f8e0898b0a8c5b 0x1d1a585c54d0971)) (q (w 0x33b61818ceb8e62 0x33be12d825f0ec5 0x33c638c8399096d 0x165a679c77d16a1) (w 0x9bc5aa462b8c56 0x1d2a137c1cd0c62 0x33aa67ac645047a 0xec2db4cf785fa))) (q (q (w 0xfd41b6403b8072 0xfd633886b686db 0x26b267cc58b0b29 0x33ee4d889b30efa) (w 0x96e12d825d02e9 0x18aa01dc58b0075 0x8f43a2425d8c4e 0x120c667462b8c8a)) (q (w 0x33fe5c8874499fb 0x18aa680c03306bd 0x1e5a315c64516ba 0x340e3b987790ce2) (w 0x340255fc483157d 0x26ac66d4d018396 0x341639a876299b7 0x341e24a84070a29))))))) (q (q (q (q (q (q (w 0x2b22684c84b10f5 0x2a62685c3210c9e 0x5c1b04a998efa 0x215e42b866a9a1b) (w 0x342a687c43307b1 0x2d2c1e14d0b8efa 0x2e8451e43c38ad6 0x2d2e53f82a101be)) (q (w 0x1d9a5a6cb4d0ad9 0x291c3b3c7690d86 0x34463838cbb0ed3 0x1732689c70b1975) (w 0x1b842484d15873e 0x34661b583be9a2f 0x165268dc50f1265 0x120c6784d1d97fe))) (q (q (w 0x5d43da809899e3 0x114c22f89329a3f 0x125420383809a43 0x2406f8d238926) (w 0x2d5432787569a4b 0x1cb45ac47578472 0x34a600683809a4f 0x34ae2498495080e)) (q (w 0x19c43b786df0b89 0x170a696c5ff0f02 0x1704697c76f0dbe 0x1e042ff8d2d0ce2) (w 0x34c65c2884e9a5b 0x1d8a2ccc6bf0b31 0x153c4864d338e0e 0x1dec5644d3593a2)))) (q (q (q (w 0x2e4e2fa8b929a6f 0x11c269cc6390d35 0x13d42b34d3b883e 0x73c0e582ac9a7b) (w 0x350637182b09a7f 0x34326a1c83d0b29 0x15a2686c3930736 0x29fa6a2c69b172e)) (q (w 0x1cbc3a14d478906 0x19c23683d89a93 0x353621083d89a97 0x12526a7c6330b1d) (w 0x113c6a24d5181be 0x329e65382ae9aa7 0x34da6aac2710d11 0x122c1b14cd399a6))) (q (q (w 0x159c54e87609a6f 0x356621985689aaf 0x2dd26adc72d0ec1 0x143c5344d5d8cee) (w 0x28405f4d5f8c9a 0xd043b840bf8516 0xc7c1574d618cf2 0x1e043904d6381e2)) (q (w 0x21126b3c70f1acb 0x190c2ca484581e2 0xe02321c6f306d2 0xf41c84d698812) (w 0x105c20985b2807b 0x104e428866c8723 0xd641ab83b91369 0x35b633886b29ad7))))) (q (q (q (q (w 0x21826b7c545096d 0x1712430c6c50d96 0x1c3c2e0c5c30b82 0x109425983a89ae3) (w 0x20d443e44b3809a 0x35d61ba81f09ae7 0x25f419e81011651 0x12526bbc6f90e1e)) (q (w 0x1e242d24d7986ea 0x1e2449385a49af7 0x38c1574d7d92f2 0xc344b188e71aff) (w 0x360636e82f9060e 0x49c095806b14c1 0x1dc074812c94c3 0x41c08588171b07))) (q (q (w 0x1cb45414a6194c2 0x204444a4d858cba 0x19743968bd89023 0x1a243b84bd98e06) (w 0x1e243924d878e1e 0x225452889369b13 0x363616189649b17 0x294449b834d12c9)) (q (w 0x1cb460a8bd9112a 0x25ea6c7c5310c72 0x25f419e8d8f1afa 0x1844387896d12e2) (w 0x1ca43928af50b9e 0x241c64789770e36 0x258c550897314c2 0xd3434b4d7d9b1a)))) (q (q (q (w 0x18444b88639126e 0x25c0604d8f8b9e 0x228c0ba846b00fa 0x1f0c13a828506a2) (w 0x25b42988101113a 0x2e546c787270e26 0x324c44a8a511132 0x2a844b9865d066a)) (q (w 0x1e244bd89650e5a 0x1e0c4be8c8f12ee 0xd4653089071afa 0x228c071807d0259) (w 0x2b440c8819711ce 0x36044b6853106a2 0x2e546c787270e26 0x324c44a889914a2))) (q (q (w 0x2594396865d066a 0x1e243c1897b12fa 0x258c55089731afa 0x241c64789771b1a) (w 0x8c41a4435194c2 0x1e0c58e4347868e 0x298606d81268693 0x2c820a9c10102a5)) (q (w 0x205a590c6390e5a 0x49c09580d900d6 0x1dc073812c9afb 0x2d2a6becd7d1b03) (w 0x4b40358817019a 0x258c6c08d7d15c6 0xd444bc89270592 0x1e24396897a819b)))))) (q (q (q (q (q (w 0x25b45388af51926 0xd461a9876b0fce 0xc344bd87890b41 0xd244be835105f2) (w 0x25dc550828512e6 0xcc44bc8963191e 0xd464ba82cf0586 0x25922d0c78b0ea9)) (q (w 0x241c47388a306a2 0x63c0d981b90376 0x145c25240cd819a 0x1dae282849886a3) (w 0x26e26bec6470ea9 0x35ec4b14d8f8b3e 0x259416782c312f2 0xb3c4b24d7b924e))) (q (q (w 0x182c2818cc69b23 0x25dc5478bdf0562 0xb0c142896315c6 0x1c3c4b6897d0fc2) (w 0x1c9457a86db0dba 0x3346c889790e52 0x228c0d98907031e 0x239c4b2830d0376)) (q (w 0x364e6bd897b0372 0x24dc4b98c2b12e1 0x1fa45388a511926 0xcd414283530fce) (w 0x1e344be89770e5a 0xb3c4bc4d958f06 0xc346c98d951b2f 0x241c47388a312ca)))) (q (q (q (w 0x63c0d981b90376 0x4b2473cd7b12f6 0x364e4b18ae3119a 0x1b0464f84e914e9) (w 0x225c1c48b43095e 0x14c46158c1912e6 0x42448388cd12da 0x249c40b81070196)) (q (w 0x29d6383804101ee 0x9c6cac6e917bd 0x2b8c0968ba7974e 0x32c5b14d9992c6) (w 0xccc6cc881714ea 0x2b8c093812d0082 0xb0c4b1834912fa 0x3344b582cf12f2))) (q (q (w 0x32e4738d7b12f6 0x33639287110c41 0x3192473c41f0751 0xbbc0a44ae38712) (w 0x2cde17c8b3696c7 0x2592632c36717bd 0xaec2db40cb8196 0x2c5425284a70d9e)) (q (w 0x35dc4834d7b9496 0x173c45187270362 0x14c1dd83bf0896 0xe2425380f70252) (w 0x25cc5258a711692 0x159c615882d1062 0x63c1d784c10702 0x124c20384e906ce))))) (q (q (q (q (w 0x2af43b34d77892a 0x366e52985689b33 0x347631c8d1d0e95 0x159c55acab50951) (w 0x1c746b9856a9b3b 0x25c42f289769b3f 0x1cb43d488949b43 0x13d41898a411b47)) (q (w 0x17c42248d9e9b4b 0x369e037812c9b3f 0x1c9a6d4ca4b146d 0x1e1c3924dab8bfe) (w 0x1d2c3c08b8a9b5b 0x20bc3968a5112fa 0x12a25c5c56716b2 0x1c345258a71158e))) (q (q (w 0x36be227869a958f 0x36726d8c06b06c5 0x113c5cc4db38a42 0xe245da4db5850a) (w 0x12ec21283aa9b6f 0x1c4c2458db9897a 0x42c03788169b77 0x6c4093812d020e)) (q (w 0x4aa6dfc9071b7b 0x18c0d88dc18216 0x197c1c385b29b87 0x371e32e87669b8b) (w 0x15b26e4c3350a4e 0x4a26e5c699172e 0x2d34255805301ee 0x25cc4b587090712)))) (q (q (q (w 0x20b45258c2b0c22 0x4aa6e6c5cf0ada 0x1ca46cb4dcf821e 0xcc4b281f10b46) (w 0xac45d087511b2f 0x1b745ef8a8f055e 0x36344b180eb0db6 0x36466c889789ba3)) (q (w 0x37566e88dd38e4a 0x6fc6ebc4550179 0x4a4096810b008e 0x7c41c0824300d6) (w 0x36426ecc0331912 0x4c6ec85a30e4e 0x334468084ff0a1e 0x1ba41508bdf151e))) (q (q (w 0x32c4ba82af056a 0x37446c6896301d6 0xb3c39389789bb3 0xac401981f10b46) (w 0x259454784990dd2 0x37546ec87510642 0x36344b180eb1ba2 0xcc2d181f09ba3)) (q (w 0x25dc3c08bb89bab 0x25b42608bdb1716 0x18141d64b8b8de6 0x228c5c5896b07a6) (w 0x14546de83df0802 0x5a4094800718de 0x364c46681f1031e 0x173c4bd896f12e2))))))))) (q (q (q (q (q (q (q (q (w 0x13a4241848505f2 0xac45d08dd50932 0x364e4b180eb0dd2 0x66c093810b120d) (w 0x13042248dcd031e 0x182c4b5881712ee 0x13a46c9861118c6 0x2e844b68dd50932)) (q (w 0x11f424384830562 0x258c075896f0dd2 0x63c085812698c7 0x20cc290856d120e) (w 0xee43fd88011af6 0x32c4b784c10712 0x13a45ef836701d6 0x1c2c6c68963151e))) (q (q (w 0x12f402281289b27 0x364c4b68dcd821e 0x25dc1508449102e 0x182c4b582b112e6) (w 0xdd41bf85a31856 0x173c07580cb12de 0x36344b18bdf0e4e 0x2f435484709b27)) (q (w 0x8ac12283e90152 0xa7c0df83290a2a 0x4b4158810d02d2 0x9c019802d0252) (w 0x37662038381000e 0x205c6edc10f0251 0x376453f8b4b079e 0x2a3c5ef80eb124e)))) (q (q (q (w 0x37665ff874a902f 0x25cc4bb858b1a39 0x1bcc2e786050c2e 0x63c5c588a29a3b) (w 0x9c4a8812d1b7a 0x205c68e896b0702 0x13a42038d9312e2 0x318c5ef8a8f06ce)) (q (w 0x3ac065896f05f2 0x37444bd8d8d12c6 0xb3c4bc87270b9e 0x354c451481792ca) (w 0x241c4b680bd0a42 0x42c08780470c72 0x4a44bb834f069a 0x90c30b83cd1a3a))) (q (q (w 0x25c4644838100d6 0x34046ea84e9080e 0x2a3c6c983670066 0xad437482a117be) (w 0x1c9c2e78817055e 0x32c4b782cf12f2 0x25ec6c6896301d6 0x4b21a7c9651ba2)) (q (w 0x21240bc1270082 0x29d4020833d1b7e 0x25f46bb8127025a 0x1c4c387896d1772) (w 0x28f44b582af05f2 0x2f7c15880331742 0x1b6c36e80eb124e 0x228e3658d9c810b))))) (q (q (q (q (w 0x25bc1a780851b21 0x25ec6c689630196 0x2e846cb40859ba2 0x1b6c36e8bdf0562) (w 0x2146c6896301d6 0x28dc65e85b28197 0x32c6e9434f8712 0x12cc6214085810a)) (q (w 0x12ce1bb8d748197 0x7c2483cb6b0e95 0x35cc2b149519742 0x25b637f85210e3a) (w 0x16a251ecc13146d 0x15aa0f4c64b03d2 0x1c7253ac19b0a42 0x16342d44b6b90e6))) (q (q (w 0x304e52584a89717 0x318e3c0860b0e45 0x32262fc858d0b4d 0x126265ec7051481) (w 0x1b2c60944b38966 0x1c142b58871105a 0x304e21986b490e3 0x159a68ec389094d)) (q (w 0x16342e04325864a 0x1c8a6a9c7110bf2 0x35de3888d758bf2 0x198c1c284191015) (w 0x16ca20cca711496 0x3636253880b955a 0x33925f6c70317d9 0x1a52672c58b0de6)))) (q (q (q (w 0x19745f68ae595ca 0x364e24184909b23 0x37526cbc70f1961 0xdd42484dbd9742) (w 0x2b8e02d8ae29b7f 0x2f9a259c4b30561 0x1d8a5f3ca4b162a 0x2ddc4624dd1948e)) (q (w 0x17442cb4085810a 0x11fc6ce4dd38b16 0x377e27585191bbb 0x22a26f0c0fd0955) (w 0x10cc23783bb00b6 0x274202dc35706b2 0xc42494de38666 0xcf40b94de58922))) (q (q (w 0x293c293889d0f86 0x2cf603a8b3c9bcf 0x37a630e86070755 0xad415782a11a01) (w 0x23b409d890c9bd7 0x37be16389809bdb 0x160c3c18de31335 0x37c606383549bc7)) (q (w 0x137c2718de50926 0x37d6166899a9be7 0x18644e08cc912cd 0xee422489c70bfe) (w 0xd741ab83590b9e 0x31c26fbc84b1002 0xd640808be30a62 0x160a638c70d06b6)))))) (q (q (q (q (q (w 0x1dd26fcc7890366 0x3a46f84dfb8cf2 0x6660cc8b7c9be3 0x36726fec0e706a9) (w 0x37fe08085210326 0x1262700c4690afd 0x37b2701c0ef06ee 0x26d26f6c19b034a)) (q (w 0xd6453c4e0588d2 0xb3c4cd4a7986b6 0x38261ca85c29c0f 0xad2705c7150cfa) (w 0x19c43b74e0d83c6 0x33844114e0f8e2a 0x38461bf8d2899c3 0x512536c48314d9))) (q (q (w 0x1602709c1b90366 0x12ba70ac53908a2 0x33861ad835919c2 0x385e00b800d06a9) (w 0xc345b44e1988ae 0x387638c84bc9c37 0x4a270fc24f03dd 0xd646644e218102)) (q (w 0x118c70c4cc986ba 0x37f60638dfc9c33 0xabc0f682a106a9 0x15443ba4e23856a) (w 0x144c3ad4e258cee 0x38a65258de09c4f 0x38ae06380ef06a9 0x3202dc05b1c09)))) (q (q (q (w 0xbbc5518cd30aa2 0x5240a2822d0462 0x1dec38789c3126a 0x100c7084cd38e6e) (w 0x1624443876b0a82 0x5240d78e2b0b06 0x1d643aa82ef0296 0x1e242828de50dc2)) (q (w 0x38161aa89c3126a 0x3846080852119c1 0x63c0d5890d0662 0x9c716c70d025a) (w 0x144c57e8499136e 0xb0c4c04e2f81d2 0x3a468082b31c63 0x5dc0964e3386aa))) (q (q (w 0x26d403b81778252 0x13a44db8b730982 0x38cc24a84990906 0x334c0d282ef13a2) (w 0x38bc4768149028a 0x26ec16688cb01d2 0x4bc1ad83591c0a 0x18144e04cd386aa)) (q (w 0x1f063e081729c0b 0x381c4e48df319a5 0x28fc6544cd39336 0x37d446581ab1c46) (w 0x52419180ed0a26 0x334c43582f30296 0x12f2179c3551be6 0x26dc4da87130726))))) (q (q (q (q (w 0x12f2654c4c5099e 0x2602669c4bb084a 0x1c342554e23855e 0x12ea717c35b06b2) (w 0xb0c7114e338e26 0x3842067c0cf018e 0x33c4cd4e118e1a 0x388e2878afc819f)) (q (w 0x1ec0914e35802e 0xd645b94e378362 0x1dec6cb4b7386b6 0x26d41e787289b2f) (w 0x13a45b984c10ea2 0x365c4e88493092a 0x6cc0bd81791376 0x31c0938129031e))) (q (q (w 0x38c20bdc0c901a2 0xbbc0bd81470646 0x109471a417b9336 0x26dc38984bb097a) (w 0x34406389c302f6 0x232a067c0cf0192 0xbcc067817b9bea 0x33e70389c91be6)) (q (w 0xbce24984070929 0x266a5b9cd070925 0x13045c34d078586 0x1dc03789b51152) (w 0x2e1e1ab835900a6 0xabc71acd071301 0x3440a482ef1c73 0x232c6f88b730dd2)))) (q (q (q (w 0x6a44544df19bea 0x38425c3c06f170e 0x63c0d5890d0662 0x4bc5c38e2c9c77) (w 0x120c4db83551c56 0x1b566fb86d4970f 0x1264716c0270259 0x266c71d8b8709d2)) (q (w 0x38ac0978483136e 0x5747164b8786aa 0x38ac5c38493092a 0x33244b34b8786aa) (w 0x58c6538dee9c5b 0x329e24a84990dd2 0x378440f8df70e4d 0x1b6c24189b70e1a))) (q (q (w 0x37be267835b06b2 0x26dc71dc39f0959 0x1c1c38689c113a2 0xad44c04e3d8e16) (w 0x37bc2498163058e 0x329c1bb8d01136a 0x2e1c46583551c56 0x381c4e480cf1be2)) (q (w 0x38ca5c3c9bb1be6 0x36cc4db4ca78a96 0x32a46f389d1194e 0x3ee1ad80fb032a) (w 0x4bc07d81271195 0x38f424984e90192 0xbcc0ae801701a2 0x34409b890d0926))))))) (q (q (q (q (q (q (w 0x270c6f88e2b170e 0x273470389c91be6 0x3322064c9bb019e 0x2a6a068c70b0bc6) (w 0x38b207dc9c3126a 0x271a54dc5cf0c32 0x17542ed89bf18c6 0x270c70c4b878e1e)) (q (w 0xbd417887729953 0x379e3968ace9b67 0x6e44da8bcf12cd 0xbbc19485db0bba) (w 0x1c441578ba11382 0x1c9c6fe89c70dba 0xb0c39489810f1a 0x1e0c3944def8b9e))) (q (q (w 0x37be6f7899a9be3 0x37ce39688111bcd 0x381c4e483490191 0x6e40b185829c33) (w 0xabc5d082ef0652 0x16ca715c7250dba 0x19746498e2d948e 0x259a71ec35d06b2)) (q (w 0x1c9c3038e3f807e 0x390e4e087111c83 0x38ac3c689c71c7a 0xccc16189811bfa) (w 0x38644e887070e5a 0x33c4e680c91bde 0x339a6f7ce071392 0x30ac6fec9bf0de6)))) (q (q (q (w 0x27343968e3d1382 0x31c0c281169c33 0x2045e787130256 0x26d44df89671816) (w 0x27042ed85d10bba 0x173c394857710ce 0x381c4e480c91c32 0x225441e83330e0e)) (q (w 0x1cb46f78517159e 0x2702715c0cf139a 0x1e345fc87291536 0x225c4248e2b138e) (w 0x324383872d159e 0x381c4e480cf139a 0x2742067cdef0a2e 0x3240678a9b8692))) (q (q (w 0x2fb2064ce071392 0xd741ac865d1c5a 0x3244cd40cf8e5a 0x19744058e2e8193) (w 0x26dc4e080fd0992 0xd643928af50e22 0x266a5fcc70706ba 0x3240bd4def8666)) (q (w 0x38ae3c687288193 0x2c5e6738b171991 0x339c2648e291075 0x17fc30289c7136a) (w 0x1bcc2c8835b06b2 0x38a638685cf139a 0x12da716caf5136d 0x12240a54e2f8906))))) (q (q (q (q (w 0x12dc02684ba9c8b 0x163c5e4814a9c8f 0x3c30886050fc6 0x1f8e3898e4709c2) (w 0x2f24270854f0295 0x1c4c00784831c8e 0x2c5466f89d11c93 0x271c3798ce71076)) (q (w 0x18644df89c10b1e 0xb444b386130c0e 0x173c06489c306b2 0x33c4e34e4b939a) (w 0x5c46a78d350c16 0x3940a481451792 0xe844e0801305e6 0x12f428b84e1074a))) (q (q (w 0x232c08784831c8e 0x3c4e189cd1c96 0x392e2e787130192 0x5241bd858f1791) (w 0x388c28780e50922 0x12f41d283a10026 0x391c270800f021e 0x1b52711c7130906)) (q (w 0x1bdc37584cf0e56 0x260443589bb0536 0x5240a58cd10a7a 0xd6c4df858f1792) (w 0x391c270800f06ba 0x120c3f189b50e26 0x3247258e231196 0xb444b3458f9386)))) (q (q (q (w 0x388c465858f0c26 0x163e4e180c91c96 0x124436ac4090ca9 0xbbc17a85131c4e) (w 0x6140a58145045a 0xe942ff85f9097a 0x120c72384e10b1e 0x392c38980c9001e)) (q (w 0xe861d084b8830b 0x176c4e3458f8226 0x1c4c2418e468e57 0x21ae2ee8e3c8fc7) (w 0x197419987690b65 0x1dec4e3899b13a2 0xccc71e4bc98f0e 0xd741ac8bc899a3))) (q (q (w 0x6160c28c8c9793 0x16a25fbc71317ed 0x12c25e4e238c8e 0x133c02f8b4e9c97) (w 0x145c69a88cb032a 0x1b9425e8e47021e 0x39242e783a506b2 0x271c4b389b50892)) (q (w 0x32342ff86070c0a 0x39120cac9d10e26 0x1e0c0898e471b66 0x6544dd8c530a76) (w 0x1c1c4e089d1074a 0x3c38981850e16 0x1b8c71c41858192 0x58c009867d0ede)))))) (q (q (q (q (q (w 0x6bc2c181610a16 0x36cc00789c30292 0x160a0b0c7110f06 0x139426f877302f2) (w 0x5863c1871102c2 0x1dcc0b1c67f0685 0x5840a584e50ede 0x1c44064800f1b66)) (q (w 0xcc44cd41618f06 0x404386818f19c2 0xcc40cb817282f3 0x162423288a91336) (w 0x12bc41187c302f2 0x24340a2850b0202 0x145c27085431306 0x4bc1ad89c306b2))) (q (q (w 0x6563c1870d001e 0x365c4df8e290e41 0x42c0c18bfb1196 0x5820c1c04d0096) (w 0x6144db80c9032a 0x60e388818282c3 0x6562ca8a490d29 0x26d431c86f30892)) (q (w 0x173c2fc8605137e 0x1dd44e6865b0e42 0x271c1ae83571b2e 0x2cd20d7c7111a5a) (w 0x26d441e82810892 0x181c302859512ce 0x18e41ae83570b9e 0x1c4439084e58de6)))) (q (q (q (w 0x11243ff83be8a17 0x26d402982810982 0x181c302805112ce 0x196c2df85bd0b9e) (w 0xd5c1ac8b510e42 0x16f63888d2d138e 0x27342858d75137d 0x6bc0c3899b0b7a)) (q (w 0x1c4469689c70306 0x17e427289be8307 0x1dec4cd89cd10ce 0x266a0c3c1611376) (w 0x24340a58e111bda 0x36cc0d781830656 0x4bc69689c7030e 0x6144db80c9001e))) (q (q (w 0x60e0b089bb0e22 0x26d42608df714bd 0x1c341ad83590c0a 0x359c0c389c6835f) (w 0x60c28b81af0e42 0x6144db81611376 0x6bc39341618e22 0x26ea0c1c7110a3e)) (q (w 0x274438881831c82 0x5860c289b702c2 0x266c39685db19a1 0x1e344e889cd138e) (w 0x32020c1c7830f12 0x60c39487250dae 0x3c45b141878e1a 0x13962828a67186e))))) (q (q (q (q (w 0x1dac2a0815b0289 0xe04009857f0b12 0x21bc272864d0d42 0x56e2828007001e) (w 0xd244658bf913a1 0x56c4e389bd01d6 0x61c4df85d50e52 0x26ec0c183af1386)) (q (w 0x10243aa415b8e1a 0x1c945f486d70702 0x13961d781878a0a 0x142e38689c10306) (w 0x1c28586131c7d 0x13846fc450b9376 0x57c0a4814301ea 0x1c8436b875905de))) (q (q (w 0x60c003800f0a16 0x14144e0815b0e1a 0x167c390415b9376 0x142e533876b0db6) (w 0x60c0ad8c75137a 0x26ec282870d1382 0x191c326838082b7 0x16f62828a670ed6)) (q (w 0x2bac177815f0291 0x56c43785bd09ca 0xebc003800f0a0a 0x270438689bb0306) (w 0x1084231801282b7 0x57e2c1858909c2 0x3c709810b0319 0x16f639583b889cb)))) (q (q (q (w 0x29c17884e502f5 0x4c0a281490a82 0x270c26f85030a0e 0x33a0a2c9bb001e) (w 0x150c4e389d10bb6 0x6cc2c1815f0a2e 0x1c344e18df51196 0xbd41788d86819f)) (q (w 0x10840a5855b0462 0x160c2c4815f09c2 0x1c3c641414b801e 0xbc4638847513a2) (w 0x50c4cd857f045a 0x6ec1f483e309c2 0x243449a8e130372 0x4bc28b817882bf))) (q (q (w 0x16c2de412f921a 0x2004097857f0866 0x232c2648de1103e 0x514067814b02be) (w 0xebc0c1815b139a 0xd5c1ad89c306b2 0x27044dd870d001e 0x35543b9405b936e)) (q (w 0x1b6443f40cf8ede 0x174403689bf0e4e 0x21ac71e89670b9e 0x1cb416183331302) (w 0x27444e689c71336 0x270c3c187890f1a 0x5165578e3e825f 0x5120a5c5cf0e51)))))))) (q (q (q (q (q (q (q (w 0x26ec02d89b5025e 0x26dc38681611382 0x2c5a02dc0c9030a 0x26fc4e389670de6) (w 0x173c30886170c3a 0xdd42d3412f939a 0xd642628de0828b 0x26020adc70d06b6)) (q (w 0x4a4075899b05ae 0x56c465806b0216 0x259c664884d1042 0x32439485cf0c3a) (w 0x27040c289b70e1a 0x33220afc05b02c2 0x12bc40f884b0296 0x4041ac835b0a42))) (q (q (w 0x2abc4b3414b8e1a 0x26dc0af890d0296 0x16c0b089c1030a 0x36cc12380fa8297) (w 0x26c0d880bb0182 0x274445489c70e1e 0x14c28b890d1196 0x2d7c219844b0892)) (q (w 0xefc51b8a7902b6 0x21345bd88210772 0xd6c1ac85e301a2 0x3ee260870d06ae) (w 0xd645af8b1d13a1 0x1ada0afc4c106b6 0x196c45489c70526 0x16cc219844b0892)))) (q (q (q (w 0xd741ab83590772 0x16ec0fa822482f3 0xa4c03286b70cb6 0xd64219844b1152) (w 0x5e42ed89c706ba 0x207c400884b1bee 0x19638684c102be 0x2e1c4e8851f0ad5)) (q (w 0xa4c454899b0352 0x91e2ed89c70982 0x26fc11381e31c69 0xeec02982470baa) (w 0x37dc416817900ca 0x207c52588011096 0x130407d896702be 0xd5c1ac814b136a))) (q (q (w 0x6144db870d0192 0x19602d81611382 0x266c07dc51f1bcd 0x2d7c5a2878113a2) (w 0x1e043c389d1139a 0x26fa0a5c35b06b2 0x370c30988a91656 0x1dec4cd89cd0e4e)) (q (w 0x2d7c4e8415f8e1e 0x218c53c890d02be 0xee43fd8b7b1496 0x37d446585db0892) (w 0x1c341ab835b06b2 0x1d9a0afc14b138e 0x5e628f865d1bde 0x5e2123c70f1585))))) (q (q (q (q (w 0x91c4e88b5f168a 0x52c4e3815f136a 0x16ea0afc35b06b2 0x2d0c42484af0576) (w 0xd6432e8179112e 0x147c386835d06b6 0x5dc0758e3082f3 0x27344cd8c71121a)) (q (w 0x27440bc89c70f0e 0x1ac30e87270e1e 0x131426088cb136a 0xb2c4cd415f82be) (w 0x1940af817792ce 0x26dc0b089c100b6 0xaba02dc0c9030a 0x126437480658ea2))) (q (q (w 0x120c66b40c997be 0x5860728b0682bf 0x114c1ed41858906 0xbd670389c8848f) (w 0x137c249405b80b6 0x63c2b343bb89c6 0x1b645a044e189d2 0x13961ce83d689c7)) (q (w 0x32a229ec53d1599 0xdd424c45438026 0x34a2dec0eb0b77 0x42406c82a10916) (w 0x232c0d9890c81a7 0xd6c1ac8de114f2 0x1a8624384928b7f 0x150a395c0131c2d)))) (q (q (q (w 0x10042a1c4571386 0x243408084ae8fff 0xd645328541136e 0x1caa49ac51706b6) (w 0x24d42c3472b9386 0xe823ffc7ff0e56 0x24d629c83a1821e 0x35e2524c2550cad)) (q (w 0x1cf42734a5f890e 0x108c3ba4a798a6a 0x1b843aa4acd8842 0x2bae1ff84030922) (w 0xf44389806b0759 0x1c2c097872707b6 0x3862583caa11382 0x1fa4393883d0b9e))) (q (q (w 0xc344db83530e26 0xccc3838c71050a 0x271c48688a911da 0x6e44cd89d1139a) (w 0x1e340c781b30376 0x15fc2c087830f12 0x6cc2ad48ed8a06 0xf8c1ef858915ea)) (q (w 0xdcc5834b178692 0x60c2e889b5137e 0x38642e788671382 0x27346f38895107a) (w 0x271c383851707be 0x2c5c4cd83330f1a 0xd244e888ed0a06 0x140c4768b170f12)))))) (q (q (q (q (q (w 0xc2c5bc417b82f6 0x2c1e06889c091db 0x5ee703817b1391 0x272258bc70b1991) (w 0x270259ace070e4a 0x1c3c38889d119ba 0xd642e78b350df2 0x2c5470389c906ba)) (q (w 0x2d1670389c90e52 0x2d8e70387291391 0x2a6e7038a9b1391 0x2de6142844d0d31) (w 0x2e1e0dd88a91336 0x1cac08085411219 0x162428b84d9095e 0x2fe44658b870b0e))) (q (q (w 0xfc4b38aaf136a 0x21344108af5136e 0x1c2c54d865d0b66 0x27241ae835b06b2) (w 0x2d1442c817b1c0e 0x27022a0cb630b9e 0x381c4e48541180e 0x6cc26488ca8a83)) (q (w 0x14dc3ff45bf8b7e 0x24342df85870b12 0xd244db89d10422 0x2134425882115ea) (w 0x26d44b380d103f2 0x1c2c3948c8f0c32 0x15044e38c2d1382 0x5ec70389c906b2)))) (q (q (q (w 0x150612986568423 0x1b6436e85a9055a 0x259c4df81e30e4e 0x38f443585cf0ba2) (w 0x16fe4e6872d138e 0x390a395c4fb09cd 0x260438383330b7e 0x1e3468389d11336)) (q (w 0x5ec10887830f12 0x391a0bdce071392 0x4bc70242118912 0x1ffe2b98724825f) (w 0x21ae3c686190e41 0x1c9a486ce071392 0x16fc4e08a9b8c0e 0x27446f189810e0e))) (q (q (w 0x1e242bc857d1a0e 0x1ffc4868b350f06 0x259c0bd8e071392 0x1bdc67347ff807e) (w 0x3ac0c389bf1302 0x1ca40968c270c26 0x132402988cb170e 0x2dec42c8d6b077a)) (q (w 0x211c4268b15107a 0xd641d785db0b66 0x26dc37c835d06ae 0x1c3c4e8865d0e26) (w 0x26d20c3c7111382 0x5ec2198187155e 0x27243ff803f12ce 0x1cac2a1490d9c0e))))) (q (q (q (q (w 0x5ec02d890d138e 0x150e3ff86db0dae 0x341c6f185bf1301 0x1e243c685790afa) (w 0x274437c817b0a86 0x1ffc38889c10e1e 0x271a2a1ce071392 0x2abc30c89b5030e)) (q (w 0x1ffc2a185730e52 0x381c4e4803f12ce 0x1c922a1c17b0866 0x10cc70389c9030e) (w 0x118c4e3845d136a 0x2baa0c3c17b0a86 0x37f44e645bf8802 0x270464485bf0e57))) (q (q (w 0x1fec41e8b1501a2 0x17d402e83bd0ffa 0xd5c1ac818712ce 0xffc2198e071392) (w 0x271c22e89b50806 0x150c23288a908c6 0x60c721418782f6 0x61c3c189d10e0e)) (q (w 0x5ec2a1845d136a 0x38b20bdce071392 0x11240c1cd6b0982 0x173c0bd89bb075e) (w 0x2c5c4e041879002 0x26d430e860512ce 0x61e2e7884b030e 0x3321abc61d02ed)))) (q (q (q (w 0x33610683570d1e 0x3444268b7b0305 0x173c06685f91382 0x26ec1ab89b50892) (w 0x1cdc1a740cd82f6 0x1c3c41e8b150e56 0x35ac4e887fd0ff6 0x2bd44db84c116be)) (q (w 0x181c30989c10e16 0x26d422480cd12ce 0x173c0c3881f06ae 0x26ec1ae835b06b2) (w 0x1a62066c72902f6 0x5e44e040d18502 0x1c9c0bd89bb0e22 0x6bc5e489c082f3))) (q (q (w 0x147c3c981790b9e 0x1a3c0bd89bb0ebe 0x1c9a0bcc70d019a 0x5e44e881838e1e) (w 0x1c340978726830f 0x5e44e8877b0e1e 0x2c1c4b341af819a 0x2c5439586130bf2)) (q (w 0x35ac3fe87fb107a 0x61c1a7c9b50b9e 0x6bc4da84490982 0x26ec0bc89d10ef6) (w 0x32320bcc0cd02f6 0x1d040bc89b7069e 0x5e464689b6830f 0x181438589c0835f))))))) (q (q (q (q (q (q (w 0x61c097c1af025e 0x4bc4da41878e82 0x26ec3a081870892 0x1c4c60b412f82f6) (w 0x6be30e8c8c830f 0xd3e4cd82cb12ce 0x16ca1abc179136e 0x19742ed8d6b1006)) (q (w 0x150e4da835d06b2 0x26dc2dfc6071919 0x11242a189c102f2 0x27443838357136a) (w 0x33409789cd0ef6 0x259a097c17b1376 0x4be4cd812f0596 0x37622a1ca9f0ecd))) (q (q (w 0x273439586390de6 0x1c6f582f90ea2 0x3ac27484070702 0x232c2418a8f17be) (w 0xd5c4da84cf0bce 0x3340bd89bb137e 0x26040978179136e 0x37341aa40cd9a0e)) (q (w 0x2f7c07580d306fe 0x16c26788cb0906 0x26dc389817b1376 0x341c4c0812f02f2) (w 0x302c4da405b819a 0x26dc38980cd00b6 0x147c6f9405b82f2 0x5ec4dd835d06b6)))) (q (q (q (w 0x33637a829b0e1a 0x185c0668d6713a1 0xd3c4db805b138e 0x4be04088cc819b) (w 0x4a436d86dd1af2 0x232c07b872701d6 0x225c5a1815b095e 0x359c4e8851f1bce)) (q (w 0xd6c1ac80cd1302 0x271c30b817b1376 0xd3c4db870d00b6 0x271c3c38ad8819b) (w 0x266c06689cd00b6 0x271c30c8176819b 0x39457e415b80b6 0x5e60ad8c8c82ef))) (q (q (w 0x5e44db84c10295 0x16c4e3817b1376 0x56c39480cd136a 0x33622986b680b7) (w 0x1ac20a5c1f50441 0x834311415b8cf6 0x5ee1ca83d882f3 0x12e4035842107a5)) (q (w 0x14842b3434f821e 0xd5e1d584b686ab 0x1ad202dc05b05e9 0x3ac57e42f5959a) (w 0x1cae1ba8d9286bb 0x4a23ffc4890975 0x1b942d3480381d2 0x232e06c89d29153))))) (q (q (q (q (w 0x24362d58e1f0b4d 0x36c52f49678dca 0x26de035812a936b 0x1c924dfc1f50b6d) (w 0x1e1c39149c18ef6 0x2736684871c938f 0x29a24e8c5050921 0x4a2575c5050efe)) (q (w 0x155a583c0270062 0x18643934b1787c6 0x2d162ff89c6966b 0xf4a097c12f0251) (w 0x115c6ae407380e6 0x30c25afc78507be 0xe9469b4b63867e 0x12ee38c84b90976))) (q (q (w 0xab2345c26b0d15 0x8925c3c1e3053e 0x170a5e4c2010512 0x1c6455f45c38e2a) (w 0x19c438a85ca957f 0xcdc19d880c97f3 0x305e19188ea97f7 0xaac11382670445)) (q (w 0x176c6e24c2796aa 0x121c06f87a6985b 0x52617881488f4f 0xbc6228845d0025) (w 0x30c62ef85f11431 0x1d5412982ed0471 0x12246b74c538eb2 0x5240c44c718e2e)))) (q (q (q (w 0x1cb41898b2c8293 0x2b162818ac4965b 0x19aa640c1b10245 0x29c462e466b90a2) (w 0x2ab42534c5d8fce 0x2d62641c389116a 0x2522644c4f5061a 0x187430389391906)) (q (w 0x2bd449e4ca9838a 0x1c241c485b69993 0x2492668c1c9038a 0x166a66ec607007e) (w 0x31960e481c318ca 0x2012403c0f3100d 0x12a2670c0d901ce 0x14141ae4ac19582))) (q (q (w 0x78c3238b8a99cf 0x17ac2ef89451292 0x185c4a94b8b8b9e 0x16d4668865d1272) (w 0x341e2e781c9038a 0x1e240e086190b49 0x184c63289448b4b 0x324c16586bd124a)) (q (w 0x16944a9892d0666 0x211c425883d1132 0x257c2e789491a0e 0xd2439486db0e22) (w 0x24f438687891b12 0x14143aa45a599ce 0x342637482b098cb 0x3dc0808a891205)))))) (q (q (q (q (w 0x34de167892c9a6b 0x1a40d98ce1024d 0x3dc0808d351206 0x338669b89569207) (w 0x20461345a58b4a 0x16a449c8c4b188a 0x253c0e086471716 0x5c40241c183c6)) (q (w 0x78c5a04b8b8026 0x1e2416a8956984f 0x230269ac5a51182 0x1ca269bc5a505aa) (w 0x355669b89571a6a 0xb444604d5d8b9e 0xd9c5f44d6b8b4a 0x20846f086c10b36))) (q (q (w 0x1324423884d107a 0x24f438588b50712 0x2bd449c89451292 0x249430e86130c0e) (w 0x255c6ae8d551ad6 0x16944608d351a6e 0x16960e481c3038a 0x257c4a4851f1905)) (q (w 0x2fa60e2870f0e22 0x365c5c2832b0581 0x147c45a895f109e 0x181c65489490a2e) (w 0x71c0e28be90e46 0x32a6309872897d3 0x133c07e8be9128a 0x332666485a51282)))) (q (q (w 0x33266648aaf1271 0x1c2c39186071291 0x14c5764d358df2 0x3dc4268b7b0782) (w 0x2fa445a83890892 0x25144a489530982 0x184c30386191272 0x25040e285cf0c3a)) (w 0x230457a893d0b4a 0x2fa63948d351992 0x2494664c2cb1259 0x5f4cbe91a6b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,810728206269186100),(29,108203214755541699463929863),(30,12027664488512367419431),(31,1843241),(45,67),(50,9482765986100617298068),(57,7674750867053080617093),(66,1376296),(67,126035128835749417312296977),(79,38884340957047103400135936313234882695),(95,72845455265533977341075596),(100,9482765972356721746068),(101,5192928279894472839715865408880791),(102,77380144857964063741255856),(103,633902378359595187678180262094),(104,111225344864159681416273961),(105,968373436022988947),(125,14093884498192760496193),(151,68916188124400893555818644),(158,9224371956933029240979),(162,1062977070778040521),(164,4503234731599910820776388678795406),(165,1044931881915940903),(169,314474553079768619037713752093),(173,77380144848956864486310063),(175,139102650998985),(176,139102315061401),(177,9408915964909225197726),(187,120960708747417),(188,9150634525732254580777),(189,8560329696078257004680),(193,17114800360),(194,139102650605721),(195,136904701567177),(197,108203399286036679835312198),(202,2353039321721917269672125079879748),(204,106389641527148872540086289),(215,136903627710633),(224,42041724001885840443227001783015252003),(237,10773132750418941878276),(243,99517413433477),(244,8892375604550803300525),(247,810742502202318980),(248,1026915284316102788),(249,1026919682631049348),(259,105014636109975),(260,126455515512999),(261,126455515504774),(263,9482639885309171630216),(264,1108007568822427783),(276,14499618255385133416482),(291,8892375592454497796232),(292,1153060604975915181),(301,86441664311034065799340054),(302,13134604256868827963428),(311,1139542110049312935),(319,1080943079768596521),(337,102266662445202),(373,517249969260287540654578205189242106429468),(376,8634089656273023344775),(377,14094540948),(378,633902378027517763353822347440),(392,114852565098911132782338093),(395,117268165960611931365933084),(398,9335106447525364908189),(399,8633927506343123763357),(402,2576168112700238546999185020272672),(412,115457101795695840444506143),(418,76774980683611986398986382),(419,17047216286),(420,17114800353),(423,64987400661665223802036359),(424,103371385356380809277882438),(426,106389051208817217095598111),(427,609136020754357694537387278470),(430,120960708944025),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,1459210814321369092),(439,1459221259950268420),(448,1026932878649892996),(453,540425225560827177691266369660657860788228),(456,108203214755541699263078479),(464,999917328669024391),(467,1035945575865450695),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(477,14698111124),(481,2109610787560398836092709978243080),(494,15053020595190753755202),(496,923326993851793540),(499,932334193106534532),(502,986377388634980484),(504,119860593524899),(506,77380661380308928101482672),(510,129661279064764051601522700),(521,14462814868921438027822),(524,8376949637233741160043772073599049),(526,129661352860747545828704270),(544,8855473082259450224692),(595,12617996333166656798742),(598,1148536116574019782),(601,66498336485171636481622164),(604,122060220711062),(605,8523395679379461947524),(607,99517749035161),(619,126941712488478997090025498),(624,12987503211926369583192),(625,1112516666678911140),(626,8560329692229227577479),(645,633901773859715322775500120212),(653,106390158035981287140098077),(670,1013428127148531847),(672,1135039063399170237),(673,314470019017617729175188652064),(711,999917328669073543),(716,107598714970261185723138084),(720,9335178533710866424028),(722,139103321890851),(733,125908846977172),(734,1031445274437263513),(735,136904701567145),(736,9187586565073144701154),(737,9408911461862038323398),(789,7708197100478817927867835863113764),(790,1026932878649893005),(801,107599010100150317097787465),(809,9335097462319832473764),(810,1080994217999302828),(811,1135039063399170220),(812,1135037413527748780),(821,14462751817976295047214),(822,13503584177088541343790),(823,13503584176538181550126),(834,1144046262788341966),(835,1144046262788341934),(836,1080995317645164718),(837,1144046262788145329),(838,1144045712428351662),(848,14765162643),(867,12617996333166656643094),(870,3547457),(872,91819959591047),(873,15975173135897138167840),(874,1080994217999245484),(917,125908847091913),(939,5192923331761462141452026243301538),(947,1720444884026638398),(948,1616862092597116990),(949,139103322013844),(954,1153061708313116862),(955,7896021713497137275014),(972,14351864145614343290884),(973,1148555905367113890),(974,14352044302795457003554),(975,14647012050793696116740),(976,8855464086055177527368),(977,14942159955973048942596),(978,15089733908562725355524),(979,99516138307731),(980,15385147574505182036028),(981,3547445),(982,124826092412252981700476978),(985,9998612718994336612418),(986,3350799),(987,3547409),(989,3350807),(990,3547421),(992,129660762420795607546544150),(993,3547423),(995,3252517),(996,3350821),(997,9445746396615486808224),(998,14352044320389790793794),(999,14499618272979467206722),(1000,14610298719827390726178),(1001,14905446625006743552034),(1002,15089914065743839068194),(1004,2109610786955935926285395390889992),(1005,240186967199489087705408913439),(1008,314474552120375782775898505247),(1009,136904097587335),(1010,129202415255684),(1015,96718751334932020552007711),(1016,3252551),(1018,11990861078954968186946),(1019,3318085),(1020,14794766178158820032578),(1023,1108007568822427798),(1024,3481929),(1025,84122706968709),(1026,80273342496803),(1027,99517749076101),(1028,14610298737421724516418),(1029,103669742959008987713650758),(1030,2150158270771006118241827568320546),(1031,126035018123768025208995866),(1032,115759148765143262890180658),(1033,127243944051482240049889330),(1034,129359564235807841105625138),(1035,87971199090823),(1036,2924887),(1038,111225344855152481691631633),(1040,3514711),(1042,80273342496832),(1043,1134987379439861884),(1045,1143994578694602878),(1050,3514721),(1051,963850593599782998),(1054,3416421),(1055,3449189),(1056,3481957),(1058,135804451463325),(1060,3449191),(1061,3481959),(1066,684627416702812184),(1067,15053047628335000698926),(1070,34156139297190099395354641),(1071,138001327235220),(1072,309521584107501461302619562044),(1075,16712007911),(1076,1008886589873487968),(1077,1121531563320549545),(1078,38388006967746293205008422),(1079,9445872508950932054216),(1080,21103462059576420658155866020131364886),(1083,38388007003775639376035900),(1084,36574286151890077655572502),(1087,5213203265182545509298726564601992),(1088,77380661434357071029223572),(1090,59489889687644719326815724927050891286),(1091,9335065921724982919302),(1096,1026930674324283433),(1097,1085493419378811016),(1105,2495028564418346339810553052266518),(1108,1062977070777917636),(1114,13208332683068834390054),(1125,1031423831812808851),(1126,8412530547011919970441),(1139,963885232645791878),(1142,114852565098911132782436397),(1153,68008755835870029438803991),(1154,689133764974657566),(1155,2535588435190149223542019976560672),(1158,70126147164355531113824388),(1159,2454463750953809586020820575731734),(1177,1117012568181407864),(1178,1013428127551135879),(1179,14020088513050473963580),(1192,68915450241121649538793604),(1203,70126147096801536703266948),(1204,76171218997788997823201428),(1206,2454458795566616722231602266636319),(1217,9408893443614701092999),(1230,9445872513899875238061),(1242,125907571515539),(1243,905311496300576903),(1244,77380587633869427754893516),(1246,9445872508401713160340),(1247,108205022599511867673821254),(1248,140204713124086),(1250,574473093641759578005508784260),(1251,1139547611433148648),(1253,1116972980930379896),(1254,13245307245357341409368),(1255,9408974522698825957524),(1256,139103322128580),(1257,1031423831812767891),(1307,103366958043230825345597513),(1308,1008923972396064832),(1309,103366958043227526810714191),(1310,487341176321185540725606491530273262977062),(1311,846776247090651269),(1312,14093884498194169839678),(1313,1720444885033271327),(1314,1720444882952806462),(1315,3137895),(1316,1135039063399170189),(1317,3383639),(1318,2089320948503085798949074168365064),(1319,1720444885033295903),(1320,3416445),(1321,3121505),(1322,2535603292888878138225496202870864),(1323,309521885785522518650746675232),(1324,1071984270166614182),(1325,115457101795695841719935038),(1326,1153061708313116883),(1327,125907571474579),(1328,87971199107219),(1329,837758051981418645),(1330,9445818456958974943392),(1331,1153060608667254932),(1332,1153061709319864540),(1333,1148539965200285846),(1334,140202162249881),(1335,9150485846462082768921),(1336,3383679),(1337,3137917),(1338,106389051190802268360810527),(1339,11275534400),(1340,9408852908469007302810),(1341,1013428127551529110),(1342,115462211010693),(1343,115462211281029),(1344,2535603292889062655211326757535792),(1345,2535603292889062664220725840937040),(1346,1157564209166024768),(1347,1157562001754161216),(1348,1013397337601654920),(1349,108203214782563847118823494),(1350,14130750960895399886936),(1351,120960373399705),(1352,2535581005434108737882547498123296),(1353,1157562001888608320),(1354,77380661434345518573322304),(1355,2271904730338006202848682145497134),(1356,1148557009375428796),(1357,136905708331177),(1358,3137889),(1359,14130642861308324216864),(1360,16711999689),(1361,5192928282312435154891671529078943),(1362,140204713124072),(1363,6641503475754548494366),(1364,64987179143083960426365063),(1365,1157494381789249600),(1366,2941271),(1367,140754200109225),(1368,1049404690586402856),(1369,8707894651363880632489),(1370,106692057435979169445593110),(1371,106692057435979169445593158),(1372,1967626490880917485956264448360480),(1373,15827743316089871400992),(1374,14130642861308592652320),(1375,127008023060630),(1376,7748727257969558001869394706882582),(1377,136905708085417),(1378,123709152665801),(1379,124826276897696022006521938),(1380,1153061709319864508),(1381,6863004042621361627236),(1382,1153061706366836926),(1383,1720444884831944769),(1384,2576145825245948775514051426254880),(1385,1148557008301686972),(1386,8412724170455587283040),(1387,8302039248048467902494),(1388,140754200436937),(1389,84122639171612),(1390,120960038019220),(1391,9445818456959310438560),(1392,136905774579798),(1393,2576145825245727513670405222244369),(1394,14130714927699797540944),(1395,3023207),(1396,1116976830227611700),(1397,140204713017569),(1398,99516071198856),(1399,1134991228737126452),(1400,1143998427991883828),(1401,1080948033208582196),(1402,17181909207),(1403,12617949331),(1404,896315842521899142),(1405,7933005284632488460420),(1406,14765711508),(1407,8560185559446818193543),(1408,9445872513898734067869),(1409,314474552489441286233616810015),(1410,5866771764703841648776),(1411,108312164221061),(1412,1044947826982305928),(1413,968387732626989206),(1414,112713432014995),(1415,725165861937872960),(1416,127554691555464),(1417,3449209),(1418,3383655),(1419,9371954918370355814558),(1420,14093884494344268505150),(1421,9445872500154973159629),(1422,17181958393),(1423,9445881507353287975065),(1424,2576175540341064627155385100779568),(1425,1040442026653720711),(1426,9445872513899069612189),(1427,77380587593332631719485609),(1428,7748727257969557929808502066757654),(1429,911161652015335430037306875921),(1430,114852638899398225428914205),(1431,9076816019291618558130),(1432,112713432014996),(1433,84122571907081),(1434,136905708413097),(1435,14020520895449146540148),(1436,135254830145686),(1437,2576175541550174941234547688718396),(1438,761196308493181061),(1439,8892344063958369771656),(1440,1044961022799585444),(1441,3449175),(1442,1139547611433148647),(1443,115759001083088888255889478),(1444,3449161),(1445,7748537834000191078547),(1446,2109610786955935926285395525107720),(1447,2109610787560398836092710112460808),(1448,9445881522749001547998),(1449,623994323983129723818510745796),(1450,9335106447525834768546),(1451,9482765972356721836180),(1452,2535603292888472296343975930331168),(1453,2535603292888472287334577115463712),(1454,107598936367221066481573924),(1455,631425591254564275236019904719),(1456,9335097462319832735940),(1457,77078245219249011094184093),(1458,8486403092793753395252),(1459,15827743316089871466576),(1460,14020097521899197399100),(1461,15200662117170553880664),(1462,2393564522011669832017055712854048),(1463,106389641527147772021833753),(1464,9445818464106941382829),(1465,9298167939327006572692),(1466,5192920853161189796119410466488524),(1467,1376281),(1468,111225344864159680946511889),(1469,3514697),(1470,106389641527148872540094481),(1471,8892402627796626964589),(1472,114852565098911131373248581),(1473,6641476438213530296372),(1474,3547447),(1475,1031427681311695017),(1476,70730683680981960566825122),(1477,8634058124478225874979),(1478,812122821762973238486863757380),(1479,9408965512754617892927),(1480,107598936367221066481573956),(1481,1080989261941514281),(1482,3481969),(1483,3023201),(1484,2292179711696774792755625400336416),(1485,1157562001888608368),(1486,9408830389920510238877),(1487,2924873),(1488,99517749108884),(1489,1474585),(1490,77380661434359819607163038),(1491,815239503753060485),(1492,900799097895395409),(1493,85768416796697),(1494,9445881522749001547966),(1495,1925145),(1496,1044961022799282309),(1497,38388006981251043833643039),(1498,240188780625143531241661005846),(1499,125908846542981),(1500,9371909852130196578344),(1501,63475173286816934754680979),(1502,9408947493956987871391),(1503,62870046267194771252543621),(1504,72845455238512379174199438),(1505,7895931629409625882640),(1506,309521885637935051961304080413),(1507,114852565098911132782731356),(1508,8892375605646892277896),(1509,12654903335411828588624),(1510,7674552683927042113669),(1511,905316444572688532),(1512,96718234826099057001496593),(1513,702630265642000437),(1514,103367696007569365969592390),(1515,9298019300196190748820),(1516,314474553079800153585719427120),(1517,3002106140506260349597222644973585),(1518,14430011540),(1519,115461875736729),(1520,7416352313389977116820),(1521,14093884498192089227295),(1522,108203214782563847118676038),(1523,8376927353406708660923870835425302),(1524,1153060609539350563),(1525,62870636662092569238446216),(1526,14093884496544566927454),(1527,17613853160286055090968586459025743899),(1528,3137893),(1529,14130714927699528908848),(1530,9445818456959444705440),(1531,1121528813937500375),(1532,9408924972660920205478),(1533,2576128490155799620174094440693794),(1534,77077839598069161934553250),(1535,3121509),(1536,9076811512392852299974),(1537,1108009218089869510),(1538,135254360244374),(1539,17181909223),(1540,905311496569036933),(1541,136905708314825),(1542,99515734925349),(1543,107900466719729889510457352),(1544,2576140873485644109582156943425570),(1545,9445818464107209556049),(1546,14093884498192089202719),(1547,1139514621720789020),(1548,1720444885033213983),(1549,125356405981225),(1550,1026930674324349033),(1551,108505372441484010185310244),(1552,13171484235866900856880),(1553,87971199107205),(1554,115458654150789),(1555,8560320698774204096681),(1556,136905708331237),(1557,16711999717),(1558,108203214796074095909396553),(1559,103366241173657),(1560,1080990362527146057),(1561,846776246755106969),(1562,136349643374633),(1563,1153060608667295932),(1564,38388007003775639510253630),(1565,107601666485341776270606372),(1566,9445872513900143747260),(1567,8855401035659521876039),(1568,138555109113897),(1569,77380661366797577248817318),(1570,124807187701924),(1571,10201071657),(1572,812122821762932697843544236040),(1573,124806717800596),(1574,118210654806169),(1575,1080990362527146085),(1576,1013430327111630998),(1577,633901773896631326170330546338),(1578,1080989263015518249),(1579,140754603040888),(1580,1080950779504418839),(1581,886400735498763035596462563366),(1582,11843381719550256488479),(1583,314474553190408551085539557407),(1584,1135011021691650204),(1585,1148554810687889637),(1586,1153060609606910177),(1587,16643981353),(1588,108203214782563847118823462),(1589,2031657),(1590,1148541614467727510),(1591,117658348609669),(1592,140202431144134),(1593,12148039833),(1594,139103322128532),(1595,6051198665896525602885),(1596,846786653983331405525146026057),(1597,1080943079701487657),(1598,16644472873),(1599,12080021545),(1600,5866753748655930482824),(1601,255046176938117856474140295190),(1602,9298194926832661831741),(1603,9298059818841827450941),(1604,2535603292888472296341775363342365),(1605,140754200363223),(1606,16712007895),(1607,136905372737737),(1608,135802303979668),(1609,14093884496544566927422),(1610,810733703222796349),(1611,138553766912117),(1612,9445818456959444811983),(1613,9445881516150522347727),(1614,950367834143244420),(1615,66497598529826549673279620),(1616,900806791725064255),(1617,77380661434356521475252434),(1618,120960373129285),(1619,9408960992110681120918),(1620,140754200338601),(1621,126035128867289459990429732),(1622,812122821762973238486863740936),(1623,1080994217999302821),(1624,9445881522749001416894),(1625,108203546837467972772864041),(1626,14093884494344469831742),(1627,123314603042287727034376258),(1628,111225344864159682825683021),(1629,108203214782563847118823465),(1630,14093884498192559169598),(1631,1117018059497611305),(1632,77078171589914098054824056),(1633,1153060607593251003),(1634,887303695062114436),(1635,1026932878649893029),(1636,335907),(1637,14093884494345342296095),(1638,7674777890300112208007),(1639,120960373399709),(1640,13208337187767973388323),(1641,1108003719927685270),(1642,1148536116574019785),(1643,139102315454665),(1644,120960373399685),(1645,119860593524800),(1646,1121524415823880227),(1647,886403455877045606638934597702),(1648,2031651),(1649,115758115495227372037423126),(1650,107599010140684363347304516),(1651,1139534415212748953),(1652,14020097521898996146236),(1653,14020088509750529458235),(1654,14020088509750529450013),(1655,14093884496544902029359),(1656,127008492937417),(1657,9408979023553701462238),(1658,114852565071881287271587885),(1659,14020088509750529499195),(1660,107598678076773038438522948),(1661,1157494381789184064),(1662,120960708944029),(1663,7708197100478817945883887129886780),(1664,108312969494662),(1665,5172638446277990208752498553635006),(1666,14093884494345342009403),(1667,886440332357358047873324474403),(1668,116010624778388),(1669,1148557009375109293),(1670,579421832775745762476176982148),(1671,1044945627757215825),(1672,314470019275912685751533813801),(1673,13208364209916567396393),(1674,74357719596934553157623974),(1675,16846127300),(1676,812120101569158100485777981445),(1677,9335169515515287289976),(1678,103366958029716727928528918),(1679,556749474090244277097970156648469169831942),(1680,9150670547930928717944),(1681,1026936177184374916),(1682,1026936177184645267),(1683,2576175539736011349473519827648544),(1684,70730573144651400432124101),(1685,70730573144653599589597332),(1686,9408961009155191922910),(1687,633902378211985201893505482950),(1688,2941239),(1689,1720444884832075838),(1690,1376291),(1692,111225787599528250737033264),(1693,8855446076609772716231),(1694,106390084249006641569333277),(1695,12617949347),(1696,138000857333908),(1697,126034796825896133218549828),(1698,2292179711696774801765023678332960),(1699,118210990350469),(1700,14020088509751603462235),(1701,8892375589155761168519),(1702,8560293666731079549064),(1703,15436906723),(1704,115461875736723),(1705,136905171460325),(1707,2576168112700718175857000131002400),(1708,12987449133546267705376),(1709,14093884498194169970782),(1711,1153061709319905485),(1712,77380661420849022000029855),(1713,8633891475896837357725),(1714,1148554810687889640),(1715,140204444623080),(1716,1067478469435760772),(1718,77077913394053208803508400),(1720,9408961004756541432034),(1721,3088737),(1723,140754200355045),(1724,125908175888532),(1725,1022574139598789428403489136710),(1726,9445872513900143747292),(1727,846776247694631065),(1728,905323041642455173),(1729,110511657263237),(1730,2576175539736601708340871393149008),(1732,139104933036257),(1733,14130768977492731273276),(1734,19608344260406572436277187413438677014),(1735,5192923331761425261500518847054021),(1736,314473646385435442613838397520),(1737,14765711556),(1738,107764287692953),(1740,314470019017617731374211907616),(1741,14056855885013754445856),(1742,2393564522011669832017055712542742),(1743,2454463750954141640928244831690784),(1744,8855464068462723014696),(1745,14130777986341454708796),(1746,2576175540341175249067532026814493),(1747,720660062952104069),(1748,124825391341390493196632137),(1749,136905708413159),(1750,139104933036273),(1751,111225344855152483302244369),(1752,63778253305456582278062212),(1754,2292179711696774792755624393572369),(1755,2089328377956747197197808744792086),(1756,74357424376962982666748038),(1757,75264118741668453634171014),(1758,70427197824966591354544276),(1759,125908847050953),(1760,720663361822457991),(1761,87421443252359),(1763,14093884491596093440062),(1764,115457101755155197662339103),(1765,2292184663456931934276724996833312),(1767,968361891083649159),(1768,13245334269154263154750),(1769,107598678099293235598630948),(1770,1049447026616762533),(1771,62569327548887949571621000),(1772,13171538282360964087868),(1773,968358042457407623),(1774,2393564522011669845528404686012438),(1775,309520676712101926535528972310),(1778,14765670533),(1779,1720444885033271361),(1780,9187528000683587739782),(1781,887312492832915590),(1784,140204444549345),(1789,9445881516150320775343),(1791,292183169117072673797705031709),(1792,9445818456959444811977),(1793,120959769223301),(1796,74357719601440902302261449),(1797,9408884439714182586569),(1798,1031427680908943508),(1799,9445881521099398504670),(1802,8302025743298712903840),(1805,114852638899398225093468189),(1806,1040449725517054102),(1808,905316444102901908),(1809,9335137996365948010660),(1810,9445881516149314142367),(1811,1139548160517439645),(1813,136905372795105),(1815,135254830145734),(1817,1121518367436062870),(1819,6235715653377287422097),(1821,1148544913002610895),(1827,1108007568553951367),(1829,9076766473646993891463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742942,get4 s2742942 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742942 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x251269bc4831af1 0x2e2a0e0c5d30382 0x57c6a384ff19aa 0x230449c835d0906) (w 0x130c26884cd127a 0x253e2d28941129e 0x351c08781091009 0x24f44608939157e)) (q (w 0x201626184d1099a 0x38da55fcbe919c1 0xb3c4ab4b8b81d6 0x2afc3bd8ce097d3) (w 0x1a541fd83b89aab 0x1f3c65b89390706 0x1ee43dd8ac30972 0x148c49e81050e26))) (q (q (w 0x372407b85170a3e 0x22641608767196a 0x212c5c28b7b10b2 0x16d4427884d162a) (w 0x255c3c389530cba 0xb2c16782cd124a 0x71c0e2892d0666 0x24c40e480030002)) (q (w 0x2a6c4924001929a 0x338449687110596 0x35544af80011292 0x655f85a51282) (w 0x219a001c7111535 0x1d3c15641058b9e 0x78c36c86dd0b52 0x174449c89451586)))) (q (q (q (w 0x254c08289490bb6 0xb2c4ab89250f0e 0x42e78abf059e 0x7044a44001925a) (w 0x253c40288c10f2a 0x173c55f895709a2 0x2512082c5a51282 0x17440e0c939184e)) (q (w 0x1c4449e89490982 0x1c9c4a986d90e26 0x16944a081050f0e 0x2492082c5cf157e) (w 0x24b408287b98596 0x43c6f541058002 0xd7407581290ea2 0x230449c8c4d0102))) (q (q (w 0x130c26884cd127a 0x46648925157e 0x16d23ddc5a51282 0x197428f87698ed2) (w 0x219c3898949127a 0x7240e2861d1586 0x37ac0038380900b 0x3ac3098751080e)) (q (w 0x24f46268c8d06ba 0x41440289390982 0x25040008cc9124a 0xccc3c389530b4a) (w 0x255c3bd895f125a 0x24e2082cabf0f76 0x1314267893d035e 0x1eec4ab81051182))))) (q (q (q (q (w 0x25040008cc9124a 0x1dec4af40018b4a 0x4380870712ae 0x16fc49e4001957e) (w 0x1ee438589490e1a 0x13a41ae4105925a 0x1ee630c8d648b4b 0x1a6c1a685a50e95)) (q (w 0x257c1a489410892 0x216c44585b50cba 0x20ec41e8841162a 0x252437986390b2e) (w 0x184c3038953128a 0x24e439385cf0c32 0xb2c46089251586 0x7240e181c5059a))) (q (q (w 0x1c4c082800112b6 0x240c49245a5925a 0x257c19982c10596 0x4140e381c50692) (w 0x1eee49685a5127a 0x1eec402c2cd1181 0xd244af47bb925a 0x213e66e89491a0e)) (q (w 0x254c32e88671291 0xccc3b187290f1a 0x213c6f8895f0e5a 0x1f7c5c2884b113a) (w 0x44ad892d0f76 0x1eee2d2893d020a 0x33423efc61d1a69 0x252431c86f3183e)))) (q (q (q (w 0x184c3038953128a 0x24e466489250c32 0x7240e185cf0fbe 0x169449e800112b6) (w 0x1cb428f8bec8fbf 0x1c3c388895f1292 0x20ec5388727109f 0x70c37986390b2e)) (q (w 0x1f7c2d2893d0392 0x1eec4a0800112b6 0x1c9c36e84be8387 0x23063ef87268393) (w 0x225c49c884919a1 0x1c444278b411292 0x25140f188c10db2 0x24f4000895b0386))) (q (q (w 0x1f7c3dd89410b4a 0x147c3b041c39a6a 0x704492484f8e5a 0x25242ee85db0ba2) (w 0x1f7c46086d90e22 0x3dc57641c18386 0x2e1449282c10102 0xccc567889d0596)) (q (w 0x359c4af872d0a3e 0x24f408281c7038a 0x7044a987df0b4a 0x44ad87bb1282) (w 0xe02000c92d100a 0xb2c019892503c6 0x3ac36d82f3092a 0x43ef87270392)))))) (q (q (q (q (q (w 0x2fa44968805125a 0x112c2b64001925a 0x7060758bce820b 0x3320e1c4871695) (w 0xe742e440cd8cee 0x100c2d341c58406 0x16963888daa838f 0x449482c31259)) (q (w 0x103c12a86548003 0x1f7e3c487288f77 0x1ae2402c4210b11 0xe02460c64d08c6) (w 0x291c5f6440b8816 0x24962078a489207 0x2702494c4831c65 0x1e1464d492d8e1e))) (q (q (w 0x24e638a8d2c9263 0x329a2e0c7110b81 0x180c5e4493d8906 0x21be27f886e9283) (w 0x32ca4a2c7071995 0x174466f49498bba 0x253e2f38b2a929b 0x70a4a9c737139d)) (q (w 0x1bcc67a41c3802a 0x256e0078dba92af 0x2cb24afc3eb16bd 0x1e1444049c18dea) (w 0x273e3bf8ca29103 0x2182524c0eb193d 0x1c245f348618d82 0x2bb63798cfe957f)))) (q (q (q (w 0x18aa595c5d71a21 0x13346cf462b8476 0x2d2e3858d7a965b 0x2b0220cc52d0831) (w 0x1c546814ac18e0a 0x21c628f887096bf 0x11e2259cba10965 0x156223cc47b07be)) (q (w 0x172a23dc55507d2 0x318a2aac5c70db2 0x175c68945598e1e 0x172e381894c8b8f) (w 0x213a4a6c4871a49 0x1bcc315484f8e0a 0x2f2637a8da48c57 0x1da220cc4370831))) (q (q (w 0x217c58047698e06 0x217e28980f10646 0x2d423ddc7bb02dd 0x18644e34b018efe) (w 0x2fa6204875c97cf 0x12fa53bc61914ed 0x1b6c36e8bdf1b7a 0x29dc60fc0eb0e4a)) (q (w 0x1e1c39487870c32 0x120407c84aa94ef 0x3e638483890992 0x309e01985a30701) (w 0x318e2248639120d 0x326e37f87091435 0x162c64fc3890b65 0xee423e8ca49947))))) (q (q (q (q (w 0x2dec4398a4b094a 0xc843ae4ca590fa 0x424415464f8c9e 0x35cc2b64ca7821e) (w 0xe242554cb38e3a 0x18ec2ca4cc98e12 0x332e36786c106d2 0x369a668caf90925)) (q (w 0x3640934cdd81ce 0x254425f4cdf8212 0x112c659495181d6 0x149c29089f699c3) (w 0x244c28f892299eb 0x17ac4f04cf599ea 0x14260ecc1d141a 0x1bcc6314cff874e))) (q (q (w 0x340e0d188b698c7 0x3672683c67f0ef1 0x1bbc4f589170202 0x20c4589871d0d82) (w 0x1c344f94d118ace 0xcf45944d138e02 0x30e2692c1010a62 0x24da696c531067a)) (q (w 0x41c4344b5d96ba 0x2fc43b34d358216 0x37646e94d558b36 0x359619e8d989abb) (w 0x243a6b5c65b04e5 0x18c45fe490f8986 0x160a5fec7150b9a 0x1dec5a84805900a)))) (q (q (q (w 0x96413086989adf 0x2a7e54f8bec84b3 0x1c926b9c30b0e8d 0x274c4a64d758f26) (w 0x11425c49d381be 0x2fcc3b34d7b8082 0xfec31e880c97e7 0x361e000859b0b2e)) (q (w 0x365e38c83991805 0x1d82039c37700e5 0x20326ccc7330a52 0x367e00085290a5a) (w 0x369623284590019 0x2fba6d3c713138d 0x46084bef8002 0x1e6600087989823))) (q (q (w 0x1e92002c0010009 0x43cf47a58002 0x1e8e00087a28f3f 0x1f523e9c0010fa5) (w 0x43e847d58002 0x1e76000879c8fa3 0xe2a114c0010451 0x4175438b8002)) (q (w 0x2036000880c85d7 0x154a000c00117f5 0x1fe44144bfb89b2 0x20a616b80848ff3) (w 0x10946d5c4d90aad 0x1e7c4294db3897a 0x279422588b890a7 0x19742e887689b77))))))) (q (q (q (q (q (q (w 0x1c3c6b747698b16 0x36f62248bf29adf 0x21a26e2c4490d31 0x27fc00b800d0026) (w 0x37363d283dc9b93 0x2fa269ec1a51a79 0x7345c44be9880e 0x16525c4c555039b)) (q (w 0x105434a4c0f981e 0x21cc53886630ec2 0xc9a3b0c87b172a 0x20226ecc22b0462) (w 0x12626f0c51d0a32 0x125a6f1c37701d2 0x1141d44ded81e6 0xabc6f58d949bdf))) (q (q (w 0x23e26cac0eb102e 0x3140964df381ca 0x1cb452d4df58256 0x18cc317814494b7) (w 0x2c8632e8b20828b 0x37d4095810f0fc9 0x37e63898c0a9bef 0x1c4c3f1848306ad)) (q (w 0x3816320880c9bfb 0x319631a862f18c9 0x37de09680e91bed 0x381e06d8109024d) (w 0x27fa708cc1f0e51 0xe241dc4e138a0a 0x386607e84a69c2f 0x23e270fc72d0e85)))) (q (q (q (w 0x16b2714ca271c4e 0x3fc2544e2d86fe 0x38ce01f80849c63 0x4a271ac0db06c1) (w 0x264271cc10901b6 0x18c42e04e3d8586 0x31c1b04e3f8c66 0xb3c51240318062)) (q (w 0x38fe4d58e3f1c83 0xa5471f85ff1c81 0x38fe4d58233045e 0x2894721c2cf1355) (w 0x38fe71f86071c8b 0x8cc5058acb0b51 0x2b2e319862f046e 0x18c471f85c11c81))) (q (q (w 0x38a271fc9ab0c66 0x18bc31a8307060a 0x30ec24b4e2985f2 0x392602683ac9877) (w 0x8fe11f82410b2d 0x38e40758ddb0fc9 0x393616688da9bb7 0xca2590c5d11641)) (q (w 0x4b4157875102d2 0x7240758a8f042e 0x1b6c3948237045e 0x26ac71e87270dba) (w 0x1d40f082229c9f 0x2ebc72788da9ca3 0x26aa512ce43144a 0x28944ba8e4f8596))))) (q (q (q (q (w 0x28f61c48a3c944b 0xe3e1c781031109 0x289a442c0e311f1 0x390c62b4e538c72) (w 0x1dec7298a0a98af 0x18747204e438c26 0x1aac14a89ab1ca7 0x8cc1178a2518ae)) (q (w 0x264407884989cab 0xd4c2ca8e2906ce 0x13d4366883d11f2 0x1bcc432885b09d2) (w 0x289c34d8b990b16 0x184c3bd8e431416 0x39544ef84491c8a 0x38fc50b89ab04ea))) (q (q (w 0x1aac14a8a210b9e 0x8cc1178a2518ae 0xd4c18688f89c53 0x21946fb86cd036e) (w 0x133c34d89ef11b6 0x277c51384490982 0x9d430e877b1c86 0xa5c51085cf1356)) (q (w 0x8bc3558295043a 0x26ac7148e410466 0x1f92432ca2518ae 0x1f966fa8dc3167a) (w 0x69446d891b11f2 0x26ac0c781a70336 0xa5410e87e4967b 0x315c3558297036e)))) (q (q (q (w 0x37de1178233144a 0x26ac6fb83311235 0xa5410e8b3d10ca 0x1aac1178233052e) (w 0x26ac7268a2518ae 0x145c27a8d449bef 0x1dec7218779144e 0x277c2248e450e3e)) (q (w 0x173c13a86310c6a 0x2cf4432832b1442 0x8cc14b8295043a 0x289462b86ab045e) (w 0xa547298df711f2 0x8cc1178c570d56 0x1f4210eca251356 0x39123e3c1db0f8e))) (q (q (w 0x315c10e89ff0f06 0x264460f88da843b 0xa54355882905c2 0x25d45128233045e) (w 0x2bd44f7422f9356 0x289c3c48c648467 0x371434b89ff0c72 0x9d464f8b1510b2)) (q (w 0x18744ef87030b9e 0x19743098a0b0b16 0x289411786191442 0x38fc50b821d1452) (w 0x236c08684b890cb 0x246c2e58383059a 0x216428b8527162a 0x36244ff8dc51b7a)))))) (q (q (q (q (q (w 0x1c4c1998b21144e 0x288432e886513de 0x187430c8a0b13be 0x26ac13a822f0c26) (w 0x28a43818a250b9e 0x87671f8a17043a 0x3902117c6dd0559 0x392a10ec9ab043a)) (q (w 0x2c5451e4865809e 0x12c1054a259496 0x307e330880c947b 0x2a3a62bc72d0e89) (w 0xb0c4c880eb00ca 0x1ca439386db0dba 0x2c5464f40659356 0x15ac54f882d0d92))) (q (q (w 0x197438184490bb6 0x2ebc46d4c658a3e 0x2d9a032c065175f 0x379c249889b09d2) (w 0x26ac39380eb0db6 0x1e4c3598433144e 0x874394855d00ca 0x27bc28f862f0c62)) (q (w 0x18c60c18a29191a 0x2dcc4a88169179d 0x51453f8a8f055e 0x277c36d86dd01d6) (w 0x27bc31884c10e4e 0x157403283ef191a 0xaba0a2c9ab1c7a 0x1b7417c830d110a)))) (q (q (q (w 0x19451382c31322 0x2b2c71946319356 0xb0c4c88631126e 0xccc52d889514a2) (w 0x26ac37c8711142e 0x28a4396878d1442 0x1ca40a289ff0f06 0x2ebc3938065144e)) (q (w 0x5162758c1080cb 0x23e2318c5171bf9 0x221627484f502ee 0x212451b86cf193d) (w 0x147c42788971686 0x147c2b1484f8e06 0x384c22484c11597 0x13a4651884d106a))) (q (q (w 0x28a4119865d0e06 0x18bc31a8755163a 0x282c3038a170b9e 0x288430e89df0c26) (w 0x324a317c0650c32 0x226449b86970696 0x2c544258a5110b2 0x1cb432e8639108e)) (q (w 0xd2c65182328697 0x2c7451487030cba 0x26ac2e7862f144e 0x1864510861d13be) (w 0x181c50b86131416 0x1b2c6d4423380ca 0x13042b18a55105a 0x23e40d688b28c5f))))) (q (q (q (q (w 0xbe418682851b2a 0x22ca0d6c9071732 0x63c0d4812d00f6 0x2cf20d6c0eb035a) (w 0x26ac0d488b300f6 0x246c0d68990967b 0x18bc4838521060e 0xee20d6c4c10892)) (q (w 0x1262317c595173e 0x6b427484f51be6 0x236c59e862f06ce 0x173c1c484c1059a) (w 0x11242c589751356 0x282c37989df1442 0x2646397880c835b 0x12442748a5519ee))) (q (q (w 0xd9c32f866104f6 0x190c2ca86950d36 0x20cc41e8a51172a 0x37f428b856b105e) (w 0x270c31283eb0906 0x285c2c580650b9e 0x133c0d386f30892 0x39428a462593be)) (q (w 0xd9c4e1c491092a 0x15ac417883d0b2a 0xf942418dfd0a2e 0x1942e783ef07d6) (w 0x1bcc4ff8a170b16 0x277c4ff8449144e 0xecc36189be87cb 0x16543a181d3043e)))) (q (q (q (w 0x29446558b1500f6 0x20bc41688b3107a 0x8746a28569050a 0x221437984490b16) (w 0x2cf41f28dfd0a2e 0x6b44f7862511b6 0x24b472189ff144e 0x26ac2e783eb0f06)) (q (w 0x184c5058607142e 0x1864510861d13be 0x6b603289750466 0x246c47c807b0fc9) (w 0x66c0d288db1166 0x8760c781a70352 0x1d9a1f2c4c118c9 0x15ac4168a710666))) (q (q (w 0x112432e83eb0c62 0x26ac10e83e513de 0x6b4514878913fe 0x277c30c8a210466) (w 0x25d43038a170c3a 0x376c151462580ca 0x256c6f48045000e 0x1bac2ab810d097a)) (q (w 0x133c46d84831bfa 0x8741f289ef0c4a 0x8dc31a878913fe 0x26ac31983ef07d6) (w 0x18744ef8607142e 0x8cc38f86191442 0x6b4514806512ea 0x16541d88694843b)))))))) (q (q (q (q (q (q (q (w 0x225444c883d172a 0xd2c2e5833314b6 0x87451386f30c72 0x6b451487030cba) (w 0x282c4ef8a210b16 0x184c30e8619142e 0x1942e789750c0e 0x2032032ce4f1356)) (q (w 0x2fb20d6c63d0c76 0x327a10ec703168e 0x87444b86cf1092 0xe2432e870317da) (w 0x8de28f8e188467 0x1e7a151c32f1a09 0x1cc44c8432f8902 0x1cc4180874487d7))) (q (q (w 0x18963968bec87df 0x324a318c3690771 0x3bc5db46338316 0x1960328e4481df) (w 0x19745f686c90b69 0x1c7e081879e8c6b 0x1a6a1c7c1fd071d 0x11242b147e58482)) (q (w 0x22ce08187a4910b 0x1d1246dc78b1649 0x1cc43a248f98c8a 0x25d6142869a9237) (w 0x209a47cc30b11f1 0xbf448d499180d6 0x26ae3008bf89237 0x16b219cc7350671)))) (q (q (q (w 0x2a544d849bf8ea6 0x27be3c589a293bf 0x27fe4d9877f1345 0x169a505c0ff0955) (w 0x19411c4a178dbe 0x27e032809e8473 0xc7243fc06510fd 0x19418f431d80ca)) (q (w 0x28860328b52863f 0x2d52513c06516e9 0x1945514a2980ca 0x36032800c952b) (w 0x5a009c0650025 0x1944c1401780ca 0x1d5e03287569307 0x34a2551c0651a55))) (q (q (w 0x1946b14b2580ca 0x2d1e0328d0c967b 0xbc25a9c06518a5 0x1946d242f180ca) (w 0x2d9e0328b8896ab 0x1eb2032c0650399 0x41c41341cd853a 0x73639881cc96eb)) (q (w 0x1a6a5c4c00d0031 0x30343a54b998502 0x1e7418b4b9f9956 0x2ebe06c8824862f) (w 0x1c7443a8a51173d 0x4c5c44b9f8c72 0x72c1584b89802e 0x192c2d741cf839e))))) (q (q (q (q (w 0x2a52325c60f03be 0xd046fd4a959ac2 0xabc606ca29176f 0x1cdc6858a950dba) (w 0x314e1a08238952b 0x319636e829f1749 0x42c05381490319 0x6360d488ba8293)) (q (w 0x2a52686c081167d 0x162c2cd4a958efa 0x34ae1a08cb09a53 0x1d6c045808d0ca9) (w 0xd046834d6182de 0x1ec0964d078e2a 0x1df46068a989ac7 0xa4c30d8224981b))) (q (q (w 0x36a631c859c9b4b 0x21a26dec0a10171 0x8e26edc0d701c2 0x242a6f4c289051e) (w 0x4e411c4df38356 0xc740b7816d0116 0x1d6c20780908117 0x1b8c0ee88db1ac2)) (q (w 0x35fc706816f056a 0x24619180e3147e 0x229a09cc4270edd 0x154466d416d889e) (w 0x294028431d8a92 0x1cbc407440f83fe 0x103e034840e901f 0x22860dc81bb1141)))) (q (q (q (w 0x236e034810b0245 0x28fe0ff8069043d 0x87c112860f03e5 0x324e3648c929ac3) (w 0x285a6bfc6650d2d 0x285e6be860f0c8e 0x49a6fbcaad1991 0x249401a4dfb8372)) (q (w 0x384e5cb8698924b 0x98c120c241062d 0x386631c898a862f 0x36920efc1df0ca5) (w 0x42c4e54da580fe 0x19d42e24e29820e 0x8e43cd8b629c7b 0x4160d4810496c7))) (q (q (w 0x38fe290819b1b39 0x390614481ff0449 0x1ada71fc1011c7d 0x84c15648e791ce) (w 0x390e33d86b48427 0x1b4a722c5491265 0x1e2c6be46d3850a 0x62e32e818a9c97)) (q (w 0x3936323860f0b51 0x8e2619c3231865 0x186c57f46538ca6 0x194a727c0811a1a) (w 0x99c5148b87188a 0x1854329c223044e 0x34aa5c3c1e30102 0xad41588a290dba)))))) (q (q (q (q (q (w 0x1a40858a88988b 0x394e30c8e2a9a57 0x209a72acb91178d 0xad272bc07500d2) (w 0x2e92071c0e3063e 0xad418d81cf188a 0x37fa5d2c2b10dba 0x21645bc4c458e1a)) (q (w 0x78c58886529bff 0x112431c862e8ca7 0x33be6778d7e9cb3 0x186472dc7870e51) (w 0x397e11d86969cbb 0x94c204886b0cad 0xad42d585a90dba 0x78c3098c4b0562))) (q (q (w 0x9d40e9814a90d7 0xa744088d048297 0x77411c429d8e6a 0x204615782b5053e) (w 0xdcc2a04e61863e 0x1b6411785ab0b52 0x78c30e8ac3191e 0x19840fd85b4991f)) (q (w 0x381631f8e049cc7 0x62732c789155d 0x27141124e67820e 0x39a63648d86938b) (w 0x1de25f9c43317e5 0x1a41b24e6b8d06 0x183c3298e4d00ea 0x2c1a329c1e31196)))) (q (q (q (w 0x15447224e6d98de 0x1ee638787b89c8b 0x2dd26bfc2771afd 0x107c1d64b758216) (w 0x172a737c3d707b6 0xe346c64e718712 0x16aa739c7050a5a 0x41c4154e758db2)) (q (w 0x18744ed4e778216 0x37446344e798c0e 0x39ee133820a9ba3 0x1a6273ec2270446) (w 0x1c9a73fc43304ea 0x2f2c51b4e818c26 0x1b244054bcb8892 0x2da453980fa9017))) (q (q (w 0x3a1623185889d07 0xa9a0ebc1d71019 0x2abc4ec4e8783a6 0x371a745cca91d13) (w 0x741df4e8d948e 0x3a4622786989d1f 0x3a4e14682870471 0x3a5627e85091265)) (q (w 0x371a74bc2851b5d 0xa145684e99866a 0x2df60d48b7c95a3 0x3a6e22782851c26) (w 0x3a76083810b1049 0xe2410e880b0949 0x276a10ec7050cba 0x2e5c2b5480b955e))))) (q (q (q (q (w 0x39344aa4e9f8d2a 0x10ac6584e4d8396 0x2eba215c7370ee2 0x3a74095812700d6) (w 0x1c2464f4baf9b02 0x3a863398554993f 0x39a253bca7712fd 0x1d9c3b286650cc6)) (q (w 0x179c51543398672 0x7b42d54e69941e 0xb74042437986f2 0x17b4711894685bb) (w 0x173c0e581d1124e 0x315662a8da09d47 0x2c4649d80811621 0x8926d0c67f0b89))) (q (q (w 0x29c431a4ea58102 0x3a8c4aa4635962a 0x28222f9c5f3041a 0x3a824aaca0d0bb2) (w 0x1946d04ea1872a 0x2d826d0c7150472 0x2e1c4644b6186e6 0x8e25c3c965125e)) (q (w 0xa2c5f54ea3867e 0x38263398e0897d7 0x23ca753c67b0d5d 0xcfc629419d833a) (w 0x3aa63448bac98a7 0x26e2610cc211ba5 0x10ac7544eab8806 0x31e63848c788857)))) (q (q (q (w 0x1d52754c2ed064d 0x197c60f4eab9d56 0x17261d185c8983f 0x3622662c02d1989) (w 0x18047504d898e26 0x36663828d989d43 0x2302665c5e71995 0x1bec6ad48c18f16)) (q (w 0x387e3768e1e9ab7 0x38220e8c1d11c99 0x1c2465146018c02 0x2c863818b209947) (w 0x296a1a5c5d10695 0x131411b4a5b8e06 0xc4637a8310846f 0x2d8a6d4c6f31b51))) (q (q (w 0x6e40484b63863e 0x2f1e3798bc68123 0x398a647ce65191d 0x73c7304e098e16) (w 0x204669f88109c9b 0x3492438c19b10e1 0x1c245124d258e0a 0xe3e386838e944b)) (q (w 0x36d20a4c00f0291 0x189c7024d3f8352 0x6b631381ac9b6b 0x307a31ac7030c69) (w 0x1c246c64c1f8c52 0x243e37f890e9b1b 0x2b8a119c5db0465 0x13045e54ae38992))))))) (q (q (q (q (q (q (w 0x8762ed821c9797 0x38fa14ec3370539 0x17446104e058e1a 0x2e7e3778b9e9843) (w 0x361a688c7011a21 0x1ba42494d8784ba 0xc8c0788513055e 0x94c56c86549c7f)) (q (w 0x167c6f283810eb2 0x1b6c24884090e52 0x1c9436b85050eaa 0x1754651459f8f12) (w 0x24628680908cab 0xa720a4c3e90291 0x17945cf429d8e0e 0x2d163888b448eab))) (q (q (w 0x28624e3c617138d 0x264a5cfc5f50bc6 0x3a62651c98d168a 0x1ac1ec4e618a62) (w 0x6940d388bc9cc7 0x15441a08e6a9d5b 0x17e433e8d709cd7 0xbb41a145f98b1a)) (q (w 0x1f526b8cdd90856 0x2042757c27b04ee 0x22444b54eb19452 0x23142f088d69d67) (w 0x3acc2f589708bc3 0x17cc49348919122 0x249e1ce83608be7 0x3ac24b8cad513f5)))) (q (q (q (w 0x8e256ac0811282 0x2d9a661ca291986 0x8c433a89411bde 0x5c00683649bdf) (w 0x313c4aa4eb38026 0x264c2ec898c92ab 0x399e0858e66989f 0x3ad646e808113c1)) (q (w 0x3ade4f085d913b5 0x3ae64b185ef1315 0x26e25ddc4871775 0x384c2b54ebb8e72) (w 0x3af62cf89889c27 0x126275fc6750d6d 0xdfc5d88ec1805e 0x1cdc4ce8a689d87))) (q (q (w 0x16342fd8b40933b 0x19441bd85ac9d8b 0x346e27f8d1a9d8f 0x2ec2764c2690471) (w 0x1f4a0f2c58d03ca 0xff217dc2fb0612 0xc2631d8369087e 0x14a423f873309ad)) (q (w 0x11fc665880887fb 0x10641c5c4a90716 0x168220cca4b0a3e 0x10fe3268cd70dc2) (w 0x2e8c46382c31191 0x29be2658a6e89af 0xfc4009801706bd 0x125a765c37f06f6))))) (q (q (q (q (w 0x34592801706c6 0xdba592c3f10026 0x17a44ec47f38fe6 0x2ca25c9cb9313c2) (w 0xb344bf4b298e0a 0xc9e17783269d9b 0xe0401680270175 0x38c62408e308177)) (q (w 0x1602767c4f31019 0x2d545928bbf085a 0x12641be802d06fe 0x1425aac493090a) (w 0x10be1d185cd085e 0x2efe06d80e910d1 0x6cc4d98d251215 0x26ba768ca711496))) (q (q (w 0x3b561648ed38586 0x265476bc2cf12fd 0x274276aced51db3 0x5c1f8836306be) (w 0x21bc2318013001a 0x141456f8589100a 0x1f5442b4edb8f16 0x27461c089d090af)) (q (w 0x26244d180031051 0x35e2414ced50b3e 0x191c1ba860d1152 0x13fc24284909153) (w 0x1d4c60985649dab 0xbd42a9456589d2 0xbd63ba84ff0ea6 0x28922a9c2c711bd)))) (q (q (q (w 0x10f43184c1383f2 0x11f43678c3a8c63 0x214e1b588529877 0x2a3c76ec2d51191) (w 0x126c5d682f50db6 0xb4c4b282890cf2 0x16525d6c92f1452 0x4c431b866d10a6)) (q (w 0x5d40b98a690836 0x20b441d87c30aca 0x36345a581fd1046 0x14841c48c83094e) (w 0x4c62c581010326 0x4c44cf861b1d49 0xcac13682d51192 0xb4c4b28289175a))) (q (q (w 0x266c2ae86ef0ba6 0x95c485885f11d6 0x24bc4bf8a290cf2 0xb4c4b24131935a) (w 0x19e424d82f50512 0x292c68e899e84db 0x1594358882d0c1a 0x277c323826d04d2)) (q (w 0x15743a08131134a 0x217c47581930a42 0x28a433c890b0202 0x4c64d6892f12fe) (w 0x25046f780811191 0x180c5b3842505aa 0x269c70782d312ca 0xc6c51486790262)))))) (q (q (q (q (q (w 0x26b4685892f0936 0x2322098c97f0e6e 0x9a616a8c9101d6 0x20ec4cf83891695) (w 0x74c35b85970c36 0x3ac40882b50512 0x2d4421082d51192 0xb4c2c5896504d2)) (q (w 0x1bbc56486370ba6 0x19dc39b8c3d134a 0x25fc54c84ff19b6 0x1b9c10942699abe) (w 0x180c2e185550d6e 0x109421082d312ca 0x19dc13489a71c1e 0x4c454c84ff19b6))) (q (q (w 0x14844d68d5f0e6e 0x3892098c90b12fe 0x84e3ab8cdb067e 0x25e2134c2cb12f1) (w 0x212136c8df05a2 0x8b41a142f5858a 0x185c390432b8456 0x285c39c8eca867f)) (q (w 0x102424c45659afa 0x1cdc53489b90cdb 0x1ac626389d68cf3 0x22d23abc5351c1d) (w 0x15445db481183f2 0x12cc66382b08aa3 0x299c3b586e90c9a 0x30ea259c50518ea)))) (q (q (q (w 0xdac2cd48538d82 0x234a0eac5ef03aa 0x11fc63c45ef85be 0x250616789a290bf) (w 0x77c6f4815b0471 0x183c32386df0e76 0x132c26388ce82b7 0x299c3268b2483bf)) (q (w 0x260c71a473b90de 0xb0c4d949839102 0x1414075873a93bf 0x36c72783608e77) (w 0x156c0f984850926 0x285e0d98d0d1bc6 0x1dac37488070701 0x29a62828a8f01d6))) (q (q (w 0x27462828de513a1 0x5aa54cc2c912fd 0x15920b5c4970c5a 0xb4c4b7415b82b6) (w 0x141407586788acb 0x2a3c0b083268c5b 0x1414569848514f2 0x29745478ea8864f)) (q (w 0x15fc0dc8423159a 0x1732402c53f100a 0x81634082050746 0x373253cc47d1991) (w 0x30c475b4ac988fe 0x80c14b821e959b 0x6ec6ec81f31ae2 0x36c09086db06c6))))) (q (q (q (q (w 0x273c2c480e501d2 0x26745698b1f0cf2 0x48628287371d56 0x48449782c31255) (w 0x11442bf41218c5a 0x2c7e36d8496852f 0x36825a5c0c501e9 0x1b844e84b678bfa)) (q (w 0x14142858c7493a3 0x2eb61f883628a17 0x2e7c4f085dd13b5 0x267c2ed89a6973f) (w 0x37642154c31935a 0x2b4c4ce81651d52 0x193c66141658a0a 0x38942a88ea28857))) (q (q (w 0x1ac626186b08aa3 0x21261dc2bf1489 0x121c6d84c3d85a6 0x30326b8c493024a) (w 0x1a3c4978131063a 0x84a6becd5f054a 0x4c427f831d176e 0x357c39b868f1afa)) (q (w 0x35c2109c2a5125e 0x41c1af431d9bc6 0x378c18e84990216 0xd560cd8354863b) (w 0x12625dbc28b0471 0x68c44f4d7181d6 0xb9c4064d7d917a 0xd641ad84a49b43)))) (q (q (q (w 0xd6e60b897e86b3 0xa5260bc449133d 0x1f41ed4295848a 0x8cc365821c9b9b) (w 0x8ce68b8758843b 0x125a102c2050025 0x1fe427c4d1781d6 0x1fe6031812289f3)) (q (w 0x1eee28987bb1c4d 0x22ce1ac8e311165 0x376622184f30ac5 0x389632f838d1515) (w 0x18c24b84871055 0x23404480c10176 0x22c14580bf0142 0x248c45d851301ca))) (q (q (w 0x2c92044c90112c2 0x22ec044846708b6 0x248c0c781a9063a 0x144c4b08a750ad6) (w 0x5aa045c90101ca 0xf8c242813b063a 0x15ac0458923031e 0x394289896114ea)) (q (w 0x1204255408b9202 0x2ee5228c78811b 0x289451b8c3b10f1 0x32da05fca711496) (w 0x4ee2b5856709da 0x26ca0b5c65d1b31 0x10cc04441318262 0x26cc0d281a90116))))))))) (q (q (q (q (q (q (q (q (w 0x3a745c54089831e 0x22e485897f114e 0x68c03286031ca2 0x23ac1158231134e) (w 0x3ac71f8eb1017e 0x24bc4d2897f0dde 0xe141c540bf987a 0xf6a1c5c0f70517)) (q (w 0x119e1ba80810c2a 0x29c46928cfb0261 0x12a4360871d10e6 0x1bfc3a081710202) (w 0x4c616782c90986 0x3ac40d880a11781 0x24bc4d688a701d6 0x2692289c97f1216))) (q (q (w 0x112c289482b8dde 0x20d4098856b0866 0x2cb4439887d1496 0xb24167882b0e3a) (w 0x258661e84c30dfe 0x25fc0448cfb0425 0x1d043478131017e 0x292c1648961075e)) (q (w 0x1c7443e883510e6 0x1bfc26182cf1056 0x158c4d484f88113 0x1124665847f070a) (w 0x4c44d284a9094e 0x16c3a081930202 0x292c43a883d12c2 0x1c7443e883510e6)))) (q (q (q (w 0x1bfc26182cf1056 0x38dc00d838a817f 0x26b4453808b194a 0x3ac4d289a91216) (w 0x20f402d81a312fe 0x13a44398a4b10ea 0x6e43e88350ac6 0x22e4bf8e3f11d5)) (q (w 0x6c21984490a25 0x22405f808b0346 0xb24167882b0e3a 0x258461e84c30dfe) (w 0x226329897e8037 0x11243608ab50ad5 0x22e26186ff165a 0x2b1c4d38b671365))) (q (q (w 0x15ac15d882d144a 0x8ac11886bd0d82 0x2cb4224808b1896 0x26b40f180eb1d62) (w 0xb3c044892f12fe 0x30f426186ff0592 0x29c405d40898036 0x38344bf408b9496)) (q (w 0x2ee0c98adb06b6 0x20941bf89bf1bd9 0xac462588db0dd2 0x3ac4658e0d1216) (w 0xb3c05d897f03c6 0x2240c78c3d0592 0x2a3c4bf401b8036 0x1bfc08084a908fa))))) (q (q (q (q (w 0x22616782c90986 0x378c0758e9d0251 0x267c485897f0102 0x159c27480890177) (w 0x21cc43e8a4b106a 0xb2400d8c3d0986 0x2adc2b54089859e 0x119c1eb84330706)) (q (w 0x267c1ba80810c2a 0x22438e86c11056 0x30f426186ff059e 0x3dc48740898036) (w 0x64c0858908817f 0x3ac0748adb0032 0x2045e7812b1bea 0x63c16482cf133e))) (q (q (w 0x6e61e801b0112 0x1de2044c0ff0e3d 0x196c2748367163e 0xe2432a856d0772) (w 0xd044d689a70892 0x3ac439b8a951a0e 0x26944d9890b01d6 0x20d4164892f12fe)) (q (w 0x21cc43e8b1516f6 0x130c37f882b0e3a 0x148428f8517187a 0x195450a41318036) (w 0x98420942138c52 0x84c32a88b50f9e 0x4c616781308427 0xf041dc801f06dd)))) (q (q (q (w 0xe9c74e840e8577 0x341c735837f06be 0x2e9475886dd16ae 0x3ac46587370562) (w 0x24bc4d9890b03c6 0xd6e16482cf12fe 0x145c61e849b0262 0xebc00d85210a3e)) (q (w 0x1e7c044808c8263 0xee41b583691bc2 0x2c545258389071e 0x23643e8b7b10e6) (w 0x24240d28e3f11c9 0x341c4d3436f9216 0x1c74075808d1d62 0x26944bf892f1352))) (q (q (w 0x16c26186ff1056 0xdbc39b855f0a2e 0x6c29081310592 0x282a046c2cf187a) (w 0x1843d880050902 0xe3c1dc83c1003e 0x232002c05b0712 0x145c61e849b06b6)) (q (w 0x6c1d785210a3e 0x38fc0d28900811b 0x23416489991366 0x236098801b0a3e) (w 0x2d82098c45502f5 0x5b4659435b8dca 0x20ac4d6818f0362 0x2e1c54a8baf09d2)))))) (q (q (q (q (q (w 0x24bc48580bb01d6 0x1bfc164899f12fe 0x46461e820d0986 0x23400d85210a2e) (w 0xb3c4d9408d859e 0x3b7400d851f011a 0xdd41ea401b859e 0x1bbc38e408d8c2a)) (q (w 0x1b3c25085b282db 0x7400f859c86df 0xdd449383d6803f 0xe2e0f28081136a) (w 0x17942f889a5133e 0xe2a1c7c92f0b9e 0x2a620e5cec50396 0x194c464438b859e))) (q (q (w 0x30f416783a7934a 0xe2c16a801b0ba6 0x3ac5888ad487ab 0x17ac4d3899f1192) (w 0x6c2e78c3d074e 0x2ca21d3c3d50716 0xe9a1eaca4b14e2 0x26b21d3c2cf05aa)) (q (w 0xe3c4d6440f8bb2 0xb5420789a71192 0x6e1d38c3d0036 0xe3e46b85d911b9) (w 0x269200dc2cf0035 0x267a1d3c9a70ba6 0x335a207c9a50bd6 0x107c1d6801306b6)))) (q (q (q (w 0x2042338ed507ae 0x2b341c7835b86ea 0x3afa1c7c5cf12aa 0xd8a209c42b0512) (w 0x17944d244a1801a 0x20444c244f9935a 0x144e4b1898d1316 0x121473183970ab5)) (q (w 0x2a3c0d988871102 0x380456f846901d6 0x10fa2adc78b0a0a 0x6c2b2443f8a0a) (w 0x20141938cda8abf 0x2bac569899d0ca2 0x3a44b343278a0a 0x157e719855e8acb))) (q (q (w 0x3aac36d81650b11 0x1dfc4e786790c5a 0x2e720b2c5050e6e 0x1141e845d3890a) (w 0xc9c46445d987b6 0x18b657888e2864f 0x1cea328c01b1345 0x27bc54c8a6907be)) (q (w 0x260c50b46538036 0x378c2ad8b27084a 0x11a421f8e011a1a 0x3b6c49786530c36) (w 0x6c4f785050936 0x19442af88c9084b 0x131c4e68e70887f 0x5944cf86ef1366))))) (q (q (q (q (w 0x255437f89ad134a 0x1a522adc651087e 0x74c6aa4447888e 0x1ba41b384bf067a) (w 0x2ec5478d710a62 0x26cc32e82c912fe 0x26940b286ef0b16 0x157c2ad83af135a)) (q (w 0x10fc4aa86510a0a 0x2ee16782d51192 0x5962e5849d1b8d 0x59221fc0f310a9) (w 0x320b2cb1514e2 0x346224ec45308be 0x56c725455b80b2 0x56e34781d10a0a))) (q (q (w 0x1a5a0e8c61506b5 0xafc2dc465184f6 0x27bc0ad4653957e 0x194e58a86528cf3) (w 0x131c1c489ad0cba 0x1bfc24d81d1133e 0x6c2af80bb0cf2 0x1b2464f899e8cf3)) (q (w 0x29c44d6865d0ec6 0x1bfc38e8873162a 0x56e3c5815a8e3f 0x56c4eb835b11a5) (w 0xe3e2e7838f0bbe 0x250239dcc93193d 0xc9c4d947b18036 0x16da193c01b13fe)))) (q (q (q (w 0x1b0415b82b91bee 0x19e4439871d0d7e 0xe3c3d883270dfe 0x157c05d849b0036) (w 0x291c64f45b78712 0x1c7c35e86bf0ec6 0x19740e886ff0b6e 0x1ec4193815b135a)) (q (w 0x2ec24d801b071e 0x7444cf84c70abe 0x2ee24d855f0176 0x197458a8a710e75) (w 0x2ee16780ba82b7 0x2ec193c2cf1191 0x48205dc9a705aa 0xb3c05d41218efe))) (q (q (w 0xa2e14584a68177 0x6e05d801b1051 0x1b9436d86090389 0x1d6c65782b2838b) (w 0x221c1028a28871f 0x12141b8892f071e 0x1b6c37086e90dca 0x8162828c750ed6)) (q (w 0x2daa1c7c78b0965 0x269440b86ef1da2 0xdf41f084c70242 0x10944a6876b039e) (w 0x1bfc0758a69133e 0x23242af838b0f62 0x8d4118842a8243 0x48616a8120884b))))))) (q (q (q (q (q (q (w 0x104a259c6e10f75 0x16de304878b08d2 0x273c228868b1645 0x1b40e2855507b2) (w 0x209433cc39d0406 0x16dc10280df01e6 0x2ec0908609125e 0x157c1c587b10a0a)) (q (w 0x104c22b8dee8243 0x29a446182058856 0x193c30185a10c9a 0x330a209c78b0a0a) (w 0x1b8471e8a8f1186 0x180c20986d70dbe 0x1414327842500ca 0x180c10240658f16))) (q (q (w 0x482102c78b0c9e 0x73c4434121859e 0x19e20e2cc75038a 0x3cc46188550b6e) (w 0x14140e280eb01be 0x1941c541c58c12 0x30743d880bb0936 0x24ea032c1211122)) (q (w 0x135c10289470bd6 0x307444880650232 0x1ec428280bb0936 0xe7457c40658242) (w 0xe3c35b82670aaa 0x1e2c234842b0cea 0x173c28285f318aa 0x81416a81c4840b)))) (q (q (q (w 0x1ec41c580650242 0x7b471640658176 0x3b2c10185c88243 0x1b6c243848506c6) (w 0x7942c68c750ed6 0x3b7407581cf0bfa 0x1943d8855f0036 0x26ba00dc2cf0176)) (q (w 0x8744d640658f0e 0x2a1428f89a7133e 0x1943a08aab135e 0x280c26089e280cb) (w 0x2a14260899e8177 0x31f2032c0650176 0x6c03280850e52 0x25dc10e897c838b))) (q (q (w 0x126c4b789731772 0x7961658084839f 0xae452241c5838a 0x208444c8c8318f2) (w 0x1304426884b0a3e 0x2614289899903f2 0xbd44968ca31312 0x188434780851836)) (q (w 0x8720e2c1c50c46 0x238c46e82058a3e 0x237c3bd87870982 0x71671981c48717) (w 0xe3e4bc8e111189 0x25e2209c2e1135d 0x10ae00d842598d6 0xe3c289c2cb1191))))) (q (q (q (q (w 0x2ddc0e28e110036 0x1e1c134438f8856 0x157e00d838f00ca 0x6c1c7826900c9) (w 0x25bc26081ce84d3 0x32443a88492839f 0x16de07587270db6 0x16dc170838b11a5)) (q (w 0x1884134877b039e 0x6c1c780650abe 0x2ddc46b41cf838a 0x6c50d81c51c22) (w 0xb8446b4269839e 0x1943c386210b6e 0x73c50d897304d2 0x233a0e7c1c50036))) (q (q (w 0x278c0e28e1116ee 0x233a134c1cf0036 0x1e1c31085b705c2 0x278c4b5826900ca) (w 0x38cc0e2801b039e 0x20f407e841880cb 0x15ac1b5882f105a 0x131446741c58786)) (q (w 0x2c6419c41cf8982 0xce656d812c84d3 0x1ba45ef82f3198d 0xe2e07582b5055e) (w 0x12643748dd5097d 0xe2c1908751151e 0x25fa1c7c5b701d6 0x10ac4b2838f058a)))) (q (q (q (w 0x17c0e2441983ca 0x135c4648e3f1756 0x2e4c26084490832 0x26a44d687050a3e) (w 0x25944cf899b134a 0x79421587411526 0x19421587110e4a 0x10ac0f28b451346)) (q (w 0x196719805f80ca 0x71639a83370ec9 0x2d6220cc53b1671 0x14942b4442b8626) (w 0x12642b284908a4b 0x15960d4856a8abf 0x37422e4c4f518c5 0x17ce383833b03f6))) (q (q (w 0x11d2311c6d91441 0x11d61f183e910de 0x11d42348dbf1d55 0x15fc24284fd0e72) (w 0x6d627e8583036a 0x268211ac2350285 0xbbc53144758036 0x1ce42428c7509ce)) (q (w 0x160c39c875909fa 0x8d20dac1b509fa 0x167c4f94235802a 0x19e62cf88de8c9f) (w 0x2342345c393096d 0x20f467c471f85be 0x1cee21386b48e6b 0x1a2a13ec27d0d2d)))))) (q (q (q (q (q (w 0x1b942e6468b8a72 0x6d22e6c719096e 0x1c08a41b58a66 0x1d2435e874a8ef7) (w 0x174e28085d28e93 0x170a3a5c5db1c2d 0x1e522e1c67d073e 0x1d763ae875b0e6e)) (q (w 0xca23d8c6e905e5 0x13ac1ee413f827e 0x1b7437484b68f77 0x20a62218cb8900b) (w 0xbe41868adb055d 0x1304102482b854a 0x11fc2948c7890df 0x152c2a28b889103))) (q (q (w 0x231600d89869123 0x1f4246dc60b1219 0xb0c00c47d18fe2 0x2c72486cc730fe3) (w 0x2434461490f8f02 0x440058015104a 0x11242608bb48017 0x3b2c1c040118712)) (q (w 0x126427487489187 0xe02486c3670b26 0x107c1d5492785e6 0x1f2e28187ca928f) (w 0x356a4aace531c65 0xb340054961951a 0xcdc682496b925e 0x16d401e85b292e7)))) (q (q (q (w 0x25de2758d48807b 0x12624c1c2d50015 0x32a4719499d8a0e 0x273629c8e2e937f) (w 0x273e29984fb0b05 0xfc24f7c50719f9 0x16524ffc50309f6 0xb7c4e543b18762)) (q (w 0x285e3088a209417 0x289622782830d35 0x2f7c42a82cd19b5 0xd8c1f683e107ce) (w 0x1fc4522c96b06be 0x197464f47f1904a 0xc54677880c94c7 0x29a627b84ef0606))) (q (q (w 0x2a1622485190ac5 0x391a546c5391c8d 0x1b2c2554a998a66 0x71c51044ab8d86) (w 0x1252510c3d1038f 0x29a449b4ab581d2 0x18e43968e1f0ec2 0x21cc538887514a2)) (q (w 0x20da534c87b172a 0x1d2255bc06900ea 0x309c24a4abf94a2 0x2b4e15a8ac785e6) (w 0x1c8256ac5ed0e39 0x1b6c37084091b1e 0x2b7e249849914ce 0x1d36371874d055d))))) (q (q (q (q (w 0x3dc73b8cf50021 0x69450f89e70252 0x281c001861d0436 0x28cc2cf8b9b0b6e) (w 0x1d441ae89f70036 0xc8c48089b30e82 0x18742db4b1183c2 0xe045ef4b19955e)) (q (w 0x1c9456f86db0a1e 0x78458c838b1622 0x10c21c5ce5d03c6 0x329c73b804708f6) (w 0x13fc00986870252 0x2a841e683c5079e 0xe3c3ad8deb0f62 0x8ac190824f1742))) (q (q (w 0x3246ea80330b46 0x38443a687870b6e 0x26ca064c59f0716 0xe3e4be838b8596) (w 0x6fc6d282311479 0x5a473b87930652 0xe045e78e210af6 0x32445478bdf05e6)) (q (w 0xc39487270db6 0xf164938bde8463 0x1e4c4a781bb1175 0xf1436d87251366) (w 0x18e42cb883d10b6 0x86c51789e7025a 0x8c42e786190c3a 0x284c50f86f30b16)))) (q (q (q (w 0x78c0f081dd0006 0x2bc40648a35071e 0x26ca064c99903a6 0x13dc4064231859a) (w 0xe3e181831509de 0x28cc064823111c5 0x10f4278856c8193 0x1ba430b8ad28b47)) (q (w 0x16de64882af0e4e 0x259a3a6c0331d81 0x1ffa45dcd7906ea 0x148400849278a8e) (w 0x287e2608db69427 0x28be28e84351769 0x32616789df0191 0x28f628885010019))) (q (q (w 0x2b7e38c839f1801 0x3542578c5031d09 0x19043a44b11890e 0x13d46704641862a) (w 0x9346624b1f8dda 0x32606489b2849b 0x1ffa58fc1a3163d 0x13c1ec4b238a66)) (q (w 0x2ad61bb8ab4964b 0x124a480c0e51201 0x12045644b278a02 0x2676072899c8903) (w 0x2b2624380df0925 0x2812594c6171b4d 0x28d2596c92d0692 0x2ce65968a070b3e)))))))) (q (q (q (q (q (q (q (w 0x21244358e711421 0xb0c44b899715de 0x38cc7298a2d1cc2 0x2d160018e329423) (w 0x167c4f28a11143a 0x9c64e4a119672 0x267440b812d0926 0x27d259cc1b90a0e)) (q (w 0x15ec4908afd1422 0x274c72b812d0366 0x265c2ae87251586 0x28462cf82c315de) (w 0xe045e7857b155d 0xbcc2498bdf100e 0x21ac50886db0dba 0x167c1618aef132e))) (q (q (w 0x28462cf89b11c66 0x2b121fac78507e9 0x42425e4aef8906 0xf7c1f4851496c3) (w 0x2dae28f8d2696cf 0x355a5c3cba3118d 0xe4c0064b8b9146 0x12dc76a8b47968e)) (q (w 0x26544c5871306ea 0x33c44c68c4f0ba2 0x1a3c495848302be 0x262c0e88b869727) (w 0x26342ee85d112c6 0x744550899483a3 0x7464c28b93118a 0x136421084011711)))) (q (q (q (w 0x2e4e615898c918b 0x13a427a8adb0925 0x5bc5aa840a9737 0x229456d88a1133a) (w 0x253c17c830d192a 0x22645288b950e8a 0x18e43798985112a 0x368c6f3416f9316)) (q (w 0x2afc42d440b992a 0x119422c8b889143 0x2b141ba8a16933b 0x367a50bc6db0db2) (w 0x1a5c17384af07ee 0x9d474980f70d32 0x1ec47682250256 0x1b3c0fa81fb0376))) (q (q (w 0x298c2dc88a50d7e 0x285c4c28b6516f2 0x1cb44c789811256 0x294432e87030b62) (w 0x22645ca8b43112a 0x184c3938713130e 0x225c424803f12c6 0x1e244cb833314b6)) (q (w 0x264c3c1899912fe 0x26122dcc9bf0f1a 0x1c9c2dc85db142e 0x264c01f89630c26) (w 0x2e4c4df87890f1a 0x1a660dd812c8b73 0xa1411388a5005e 0x32ea35fc07504ea))))) (q (q (q (q (w 0x264c2e8897f0696 0x16e44c587290f1a 0x74c61048ed8e06 0x1d435f8223137f) (w 0x31a40fa88ed12c6 0x110431c85d10696 0x1c0c394878d1326 0x262c3798df11332)) (q (w 0x219c4c6897f0b72 0x1b6c2828de48d7f 0x1afc4cb87890e42 0x4b401480c28d7f) (w 0x4b403a8e328053 0x22844a740c381d2 0x6ec0dc88a5192a 0x16e44c586390186))) (q (q (w 0x30e4c284e91422 0x30c450c9551325 0x29cc5e340c392fe 0x38ca476c72d1486) (w 0x378c35f80c30c3a 0x290e3898e2e8187 0x39c41c18abf930e 0x26144bf834b0b96)) (q (w 0x28442dc898b0186 0x266435f8607131a 0x2d5601f89630692 0x9d445281bb0051) (w 0x36445ec8433089a 0x26643968b550a2e 0x181c03a898d0692 0x262c31c803f12c6)))) (q (q (q (w 0x284435f85cf0b72 0xa645080c3130a 0x2612061c3491331 0x2b6c6fd4607929e) (w 0x379c64a8d8a8d7f 0x16e44c5897f0e5a 0x2ce2061c0c30a2e 0x30c4958b5581ca)) (q (w 0x181a061ca111142 0x222c7198b95155e 0x6e44528c950e92 0x262c31c897f0376) (w 0x10cc2c346078b72 0x1bcc06186071b0a 0x16e44c58a110c72 0x266439485cf1326))) (q (q (w 0x1c94388898d0692 0xffc1e683808c0f 0x181c274857f0922 0x16e439487250db6) (w 0x621ffc0c30052 0x25541ff46078212 0x181e087860687ff 0x2634450c34b0b95)) (q (w 0x181c25c84bb0706 0x25244b14b939256 0x11045458b650102 0x26341a585d10e0a) (w 0x1e244cb8b93130e 0x264c3c1899912fe 0xa406183ff0f1a 0x8925cec5b91316)))))) (q (q (q (q (q (w 0x2c844b182750c3a 0x7d45ce833303f2 0xd2c5458c6916ca 0x1c144c684410ba2) (w 0x1e244cb8b93130e 0x30c3c6899312fe 0x26642dc898b0052 0x5ba220c3ff0f06)) (q (w 0x14c447684e91542 0x1cb473389091832 0x1e244cb8b93130e 0x264c3c1899912fe) (w 0xa406183ff0f1a 0x5be22085b91316 0x24dc64a830d0d7d 0xcd460a889514a2))) (q (q (w 0x265c5c989870e5a 0x1e0c4cc897f0f12 0x30c1ff878d1326 0x5bc2dc898b0052) (w 0x22945ca881c8187 0x258c031888b0502 0xc340018019126e 0x25fc0148adb01b6)) (q (w 0x1e244cb872d0c72 0x179c22087831332 0x1e344c985b91316 0x6cc544812707fe) (w 0xa60b780c31212 0x11040148aa11309 0x216c3648d428053 0x18e437986951506)))) (q (q (q (w 0x5be63f89628187 0xb2c4b142818006 0x7ca220cac307ff 0x6fc1128223051a) (w 0xddc3b48e6703ea 0x25fc24a81610666 0x2b0c5e7861d0db6 0xa044c680290102)) (q (w 0x265c49689990b22 0x16e65f78172851b 0x147c595833312fd 0x266432e80291312) (w 0xa3471046bf925a 0x266428f86bf12c6 0xa44c48997125a 0x2614260821c851b))) (q (q (w 0x24b44cc851f051a 0xa364cb80291312 0x17a35fc3330ed1 0xa344c680031542) (w 0x17e2c889970052 0x265a146c2cd118d 0x9c411c4783925a 0x2a0e0868908903b)) (q (w 0x5ba544c8351085 0x1942595c985035e 0x4cc704880d035a 0x162c4148e25026a) (w 0xd6c0b0898b11d2 0x66c1668173118e 0x11ec36d81d112fe 0x2e542cf8ac31312))))) (q (q (q (q (w 0x225c44c87c31092 0x260432e8dc7113a 0x2634383861d131e 0x40419e89970006) (w 0x2424298898502de 0x1e0c4cc8b2b130e 0x11ee72e899283a3 0x7464cb816f03a2)) (q (w 0x36fc56b8e011371 0x1c8436b86db19ae 0x18744cb87890a0a 0x7440b8898502de) (w 0x5bc72e899683a3 0x7d407489c48ca3 0xd6c4c586bf00be 0x25fc16688c70102))) (q (q (w 0x262428f86511326 0x261c001898d03a2 0x26140b7861d1656 0x17e3c18999132e) (w 0xc4c6820508f5 0x17c26087831332 0x5be4bf83ff132e 0x24a20e8c6191b4d)) (q (w 0x81628b85271506 0x13a425e8de50c0d 0x20d42e585690706 0x371c44b889b1092) (w 0x23a44c581a5040a 0x231c39381850c26 0x1e0c4cc8483059a 0x17c0e889930892)))) (q (q (q (w 0x5bc4c3871312fe 0x26644bf8333132e 0x16fc4c6405f8f06 0x17e0b7898700be) (w 0xffa0b7c00701e9 0x2e2202fc97f00be 0x3af20e8c45708c6 0x207202fc99700be)) (q (w 0xbb435c86b704a6 0x20fc1d88a8a840b 0x162c4418889162a 0xffe36c87268763) (w 0x2c7a23dc5d119f1 0x53456d45bf899a 0xe9430384bc8ca3 0x1ae638c801901ea))) (q (q (w 0xeaa3c1c89114d5 0x1e7a40ecc710422 0x49a02ac05900aa 0xf2c4a340599cce) (w 0x3c00484bb0972 0x50409b8514928f 0x386209bce670312 0x264c2388b990bf2)) (q (w 0x2e545f189991272 0x20b44198b6514e2 0x10cc0cd8355169a 0x25fc20088c509d2) (w 0x2614260899500be 0x4dc00c41419312 0x2cc03780b500c6 0x270a059c401118a))))))) (q (q (q (q (q (w 0x2d942ff85c10dca 0x1d043ec8b4d06ce 0x2614260899500be 0xfa421181a91312) (w 0x10cc452847908e6 0x26244bf840109d2 0x258c0a08908816b 0x14c05a807b0166)) (q (w 0x2d64ca805f0e82 0x24ac09bc607128d 0x506031806f0032 0x29c43388be31331) (w 0x20b44c68d531326 0xd542f18eb90bea 0x5044c384c1016a 0x2314274899512fe))) (q (q (w 0x1ec4b18989130a 0x25b409b8986816b 0x2d426686ed0bee 0x2cc4b180191212) (w 0x24ac03d806f00c6 0x261446284e90866 0x38ba037c9971312 0x149c58140b38e32)) (q (w 0x4de52e84ac816b 0x1bcc2f386391501 0x2b8c4c68d771316 0x264c4528985050a) (w 0x2e240e8899d08a2 0x15e420084e90866 0x25fc3968029118e 0x13ec76b899500be)))) (q (q (q (w 0x50457a89868283 0x5062bc8ed7132a 0x266438785790e49 0x3b5c4ca89890282) (w 0x108c20f81368283 0x11c430280ce826f 0x1c8c387876f0d3e 0x157420088c50e1e)) (q (w 0xfa476b89950282 0xccc699418989ba 0x8a46da866a83a3 0x99467b87431ae6) (w 0x1d9c35d87030836 0x294453881751482 0x20e4417882d0f86 0x1cb429383350ad2))) (q (q (w 0x29c407d805e8453 0x8a44844335905a 0x1c4c3ff80f7021a 0x135402f898f1302) (w 0x147c19a85688453 0x8a64638229130e 0xd56389810d0ffd 0x106e0d2850111d1)) (q (w 0x6244cc8ecd0452 0x50446284e90866 0x62676b897f132a 0x8a619a8b1d1331) (w 0x3b5c4ca814112fe 0x1c841e689c2866b 0x26144cc870f14ba 0x15b42b484c10a3e))))) (q (q (q (w 0x13a421981a9066a 0x5042ae897f118a 0x3b5c4ca805f0e82 0x10040c48b890846) (w 0x1bc09641a9918e 0x22940db845500df 0x14540728b890352 0x5042ae8189118e)) (q (w 0x265402f87410802 0x26544628abf1dae 0x6245c4841f1dae 0x3ec4cc41a98802) (w 0x15b219ac05f0e1e 0x290c4c384c50452 0x2e2420f81a9034e 0x231427484330312))) (w 0x25fc4ca81410802 0x1899dae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,16711999657),(2,32704913009177975154199383340368909285153749270544),(5,1335320),(6,119860593524869),(8,279805582297442755326731616278),(9,119860593524871),(11,119860593524883),(12,810728206269186100),(13,16979533911),(15,107598678076773038303551493),(20,1121520014354227252),(24,7342691439533838475398),(29,108203214755541699463929863),(30,59489565169092874325779411905010057288),(31,1843241),(42,14647043593583743614985),(44,54407565556918363242922036),(45,67),(47,136901278269492),(50,1139536063473451095),(55,343041848723117990611895892794217700925492),(57,936859236700397701),(66,1376296),(67,126035128835749417312296977),(68,1787976885251268612),(69,1022576859644949537476464681022),(70,8449545644995675234440),(72,9335065910730336477337),(79,4422080338314117699579800034803847),(89,127008492937414),(90,38388006895682650443612191),(93,9150593976835685163095),(95,373894466150341238346555777106),(97,309519166034501308107826266180),(100,17047003262),(101,5192928279894472839715865408880791),(102,77380661380308926490812592),(103,633902378359595187678180262094),(104,111225344864159681416273961),(105,968373436022988947),(113,6678505071188846551193),(119,125908846616709),(124,12618036865012607426579),(125,14093884498192760496193),(130,106389051208817216156344337),(144,1062975421308903557),(151,68916188124400893555818644),(152,8560329695528098078856),(155,9445881505704490705103),(156,77380661420849020725223623),(157,67797767473017683897890856354648948765),(158,9224371956933029240979),(159,76169300279688057769386131),(160,995410428694364212),(162,21104030009139818081447655068085469228),(164,67103020661321796974485639),(165,1044928025571156005),(169,314474553079768619037713752093),(173,1022576860013929463193266626622),(175,139102650998985),(176,139102315061401),(177,9408915964909225197726),(178,1022576860013924958494261960766),(181,14093884491596093415511),(182,13872496543862660833368),(183,6641530511650192507015),(187,120960708747417),(188,9150634525732254580777),(189,8560329696078257004680),(193,17114800360),(194,139102650605721),(195,136904701567177),(196,1153043014668943412),(197,886403456061535570322036416582),(198,9371594577066536214561),(202,2353039321721917269672125079879748),(204,106389641527148872540086289),(206,8264843959344669401113),(214,279807395833728110513388732462),(215,136903627710633),(218,1153060607929049303),(224,905323042246492313),(225,110513066672275),(226,1720444884563509307),(227,76171182117838041390915780),(228,1121523862712123545),(229,8560329707622726181017),(230,124826203092717423957786683),(231,900803494868099159),(232,1720444884832075841),(234,107598678045244540498288645),(235,17614319690372888063741565640496234533),(237,10773132750418941878276),(239,900803496478711895),(242,1376321),(243,99517413433477),(244,8892375604550803300525),(247,810742502202318980),(248,1026915284316102788),(249,1026919682631049348),(258,633898146454972586095898132642),(259,105014636109975),(260,126455515512999),(261,126455515504774),(263,9482639885309171630216),(264,1108007568822427783),(265,3992146471252161624255490651304732565120294978),(270,38387564200847579227545673),(279,135802303979684),(280,17046683673),(281,1153060607593316540),(282,89620802142363),(283,12618144956902162350105),(284,102266259734690),(287,107598678058756990325727277),(288,269902967459890680502558244892),(291,8892375592454497796232),(292,1153060604975915181),(294,108312969576589),(300,13577312602188096593959),(301,86441664311034065799340054),(302,13134604256868827963428),(308,285878856063415881603858892392999180880836598174089247),(310,136350717378680),(311,1139542110049312935),(318,111225344864161882049978385),(319,1080943079768596521),(320,136904701280308),(325,32522225018673593348898117115195992547684008509444),(326,98966247579700),(330,1080967826297438376),(331,9445746397716005118153),(334,4685995472758717956155),(337,14093884494345342033979),(349,6653432566578965880628686281580614),(366,11275280437),(373,63140865388218693927560816063139905564),(376,1013429776953188487),(377,14094540948),(378,1376309),(381,14905446628856040898589),(388,129661463572743782413180940),(392,14020088513050473570349),(395,2251617368972795316747496375877660),(398,66498336399593347084394644),(399,851279847053607069),(402,2576168112700238546999185020272672),(403,10201538584),(405,12819210398),(407,14647106653327127003140),(410,945861454759803814366654505012),(412,720660062146035740),(415,1153058410315260105),(418,76774980683611986398986382),(419,17047216286),(420,17114800353),(421,108505778346419773397311553),(423,64987400661665223802036359),(424,103371385356380809277882438),(426,9187478468235585904793),(427,609136020754357694537387278470),(428,12618104422856315822147),(429,626467786062473783473385840793),(430,120960708944025),(431,887298196832829572),(432,896305396087570564),(433,950348591616016516),(434,124804368744580),(438,1459210814321369092),(439,886400735498763035596999549011),(444,8560320698774204096645),(448,1026932878649892996),(453,17046683689),(455,309517049787010571166800003101),(456,108203214755541699263078479),(464,999917328669024391),(467,1035953266741813312),(468,963883583378350214),(469,1035941177416278150),(470,1035945575865442438),(472,63306876910825187903366614014541570121),(477,14698111124),(481,2109610787560398836092709978243080),(482,68916520251364262515212420),(490,124826276771591933837950998),(494,15053020595190753755202),(496,923326993851793540),(498,38387564200849228427763744),(499,932334193106534532),(501,309522188201359284755134529580),(502,986377388634980484),(503,14020088509751603191861),(504,119860593524899),(506,77077913376038260135559344),(510,15495837029652341907482),(511,16712007907),(517,445705566935737877955129081921),(519,1026930674324283456),(521,136347495243801),(524,1148553160010948758),(525,66801232018313810289262625),(526,129661352860747545828704270),(530,16644374648),(533,20771662175342365051649850820803166237),(535,609136323133350497794323972231),(543,6678405983749633261592),(544,9187586544728688566324),(547,111225344864161882050240529),(563,1031438677367398553),(570,139102583201856),(572,1080987069898621072),(573,107598678099293235598630980),(576,262469585527588075255755751428),(590,1085487370991116421),(592,65894242622850079749456006),(595,12617996333166656798742),(597,12618126937555850543126),(598,1148536116574019782),(601,626470203840244957347201654932),(604,122060220711062),(605,8523395679379461947524),(607,99517749035161),(619,1474712),(624,12987503211926369583192),(625,1112516666678911140),(626,8560329692229227577479),(636,1080989263015518272),(645,9445872513349582594196),(649,10200883224),(653,106390158035981287140098077),(658,106389051208812818512216095),(670,1013428127148531847),(672,1135039063399170237),(673,314470019017617729175188652064),(680,77380661380295180246335647),(681,136349643374645),(682,1071984270166769830),(684,140204444623077),(685,812120101569158100485778120709),(687,70126147137333933349601433),(690,106389051217824415880847377),(711,999917328669073543),(716,107598714970261185723138084),(719,16980582625),(720,9335178533710866424028),(721,106390084249003342296588320),(722,16712081639),(731,1121528810984349844),(732,26125523834744543262775689672621798926481331822614),(733,125908846977172),(734,1031445274437263513),(735,309521584181288440345229762577),(737,9408884439714182652111),(739,1612349146651205673),(740,2535581005434293308912123336982557),(741,13208440776058035019846),(742,8781690632659889864870),(745,140202430685341),(748,1044949476249731207),(752,8486258962214796730392),(759,1008889887535661109),(761,38387896273771601955954735),(768,9076883578784056991945),(771,7932910683750807928884),(785,76171440408285519812329668),(786,14093884498193834369118),(789,114861087508177387602190381),(790,1143996227424518168),(791,19275996696640531701773554442528407620),(792,812120101569198641129231818822),(793,63477898215840277688793395428265082942),(794,124826276857169123925016614),(800,14020088508101261893661),(801,107599010100150317097787465),(805,1085493417432424617),(807,1139534415145140310),(808,86321931657268),(809,8376927353406708660923870835425343),(810,13208364209366677250121),(811,1135039063399170220),(812,1135037413527748780),(822,130306893521044),(823,13503584176538181550126),(828,1139534410984390680),(834,1144046262788341966),(835,1144046262788341934),(836,1080995317645164718),(837,9076811512392852299977),(838,1144045712428351662),(844,1013394038731186312),(848,14765162643),(856,1008916275814670423),(860,4685768996135675641728054066184244),(863,38387564200851427920715814),(867,12617996333166656643094),(870,3547457),(872,91819959591047),(873,130870389230212331186946065),(874,1080994217999245484),(911,963853891261874229),(917,125908847091913),(922,126034796825896133352792132),(925,77380144848943670346965168),(932,1711436585126035516),(933,812122821726039217393512292420),(934,14765301893),(938,3671482606295977325805707260035160),(939,77380661420846272550281435),(942,76473708756679523212951740),(944,933445177517486532621052477519),(948,38387564200851427920691238),(949,139103322013844),(954,1153061708313116862),(955,7896021713497137275014),(957,711652314142883973),(961,77076954046252389009375284),(972,1751936540138848260),(973,1148555905367113890),(974,1751958533056086060),(975,1787965337157812228),(976,8855464086055177527368),(977,1823994134176776196),(978,1842008532686258180),(979,99516138307731),(980,15385147574505182036028),(981,3547445),(982,124826092412252981700476978),(984,13758783636),(985,9998612718994336612418),(986,3350799),(987,3547409),(988,140204444623017),(989,1010196854899879905402200621122),(990,3547421),(992,129660762420795607546544150),(993,3547423),(995,262460819671553603842240454660),(996,3350821),(997,1153045213423935648),(998,14352044320389790793794),(999,14499618272979467206722),(1000,1472735356159115308),(1001,1819512527466643500),(1002,1842030525603495980),(1004,2109610786955935926285395390889992),(1005,240186967199489087705408913439),(1007,139104932921569),(1008,314474552120375782775898505247),(1009,136904097587335),(1010,111225344837124888237309997),(1015,96718751334932020552007711),(1016,9798992004),(1017,1747451636101980164),(1018,11990861078954968186946),(1019,3318085),(1020,5903647236803349586055),(1023,1108007568822427798),(1024,3481929),(1025,84122706968709),(1026,122060220711091),(1027,99517749076101),(1028,14610298737421724516418),(1029,9445854488501685108808),(1030,262470492037476332793191841836),(1031,126035128804232467466305562),(1032,13208332683068834390057),(1033,127243944051482240049889330),(1034,129359564235807841105625138),(1035,87971199090823),(1036,2924887),(1038,631423777459952433327421112520),(1040,3514711),(1042,80273342496832),(1043,1134987379439861884),(1044,111225344864159682825822285),(1045,6678523079537558298685),(1050,3514721),(1051,963850593599782998),(1054,3416421),(1055,3449189),(1056,3481957),(1058,135804451463325),(1060,3449191),(1061,3481959),(1063,314474552969101674194794111049),(1065,107602515179684354985713700),(1066,684627416702812184),(1067,277332120402588641210264829996),(1070,34156139297190099395354641),(1071,103366958029718377263194185),(1072,37783396443447944108728380),(1074,1108003719927357575),(1075,16712007911),(1076,1008886589873487968),(1077,76171514145718367237251220),(1078,38388006967746293205008422),(1079,4685981958111478079561),(1080,314466089676631058707153936406),(1083,38388007003775639376035900),(1084,36574286151890077655572502),(1087,636377351706831180215142916232),(1088,103367843513966311968006217),(1090,106389641527148872808988745),(1091,9335065921724982919302),(1096,9408843898519966613556),(1097,1085493419378811016),(1104,38388006967746293205090369),(1105,2495028564418346339810553052266518),(1108,1139543212245459092),(1113,1012738319646873103806698283012),(1114,13208332683068834390054),(1117,70126147051756743531069572),(1120,9335137996365679403184),(1121,8043708269824212246660),(1122,1004424226965717044),(1125,1031423831812808851),(1126,8412530547011919970441),(1133,616566985794377865346520776836),(1139,5192893617573409702023919610232966),(1142,38388006967745193223880735),(1148,114852565098911131977130029),(1152,1143998427991883804),(1153,13245334269153927553118),(1154,689133764974657566),(1155,2535588435190149223542019976560672),(1158,114853413662641073013882917),(1159,17114800369),(1165,14020088509751603241019),(1170,623994324093648022934819766405),(1171,1108005919286091926),(1172,136904097587350),(1174,17114833145),(1176,1148550411231920335),(1177,1117012568181407864),(1178,1013428127551135879),(1179,14020088513050473963580),(1182,1148554808607236246),(1184,15033376864),(1186,1720444884026662943),(1188,13208440776058035019817),(1190,125357748822163),(1191,111225787599526599590420497),(1192,8412530547011920011396),(1193,1148555905836744852),(1194,16712081633),(1195,14020088501504192159789),(1197,9187514494832574906515),(1199,77078319244940828349309135),(1200,2576175541247943486331990578020440),(1203,70126147096801536703266948),(1204,76171218997788997823201428),(1205,163),(1208,8486529217774857560160),(1209,1720444884563640379),(1210,111225344855152482161532945),(1211,14020088509751603503195),(1217,1335417),(1224,76169742915970285777748092),(1237,9408924972109151125670),(1242,125907571515539),(1243,905311496300576903),(1246,9445872508401713160340),(1247,408555275982403930960687833136),(1248,14020097521897922011165),(1251,1139547611433148617),(1253,1116972980930379896),(1254,1108009217821368518),(1255,1153045214363574432),(1256,9335183030162929844424),(1257,109963310866579),(1263,17046683701),(1271,123709488013469),(1279,123709890871459),(1285,9150242659781671559193),(1288,136904298406012),(1289,279805582297411222430007156758),(1291,76171514226791410088812745),(1295,255044968012293734397047472150),(1296,623994323909329235073845215428),(1298,111225344855152483302187025),(1299,633901471333153050184327495884),(1300,1139514621721690274),(1303,240186967199484588505170182166),(1307,103366958043230825345597513),(1308,1008923972396064832),(1309,103366958043227526810714191),(1310,121509860581509),(1311,6494042136800291659911),(1312,14093884498194169839678),(1313,136904097587398),(1314,99515601305732),(1315,3137895),(1316,8117382633035467374724),(1317,3383639),(1318,2089320948503085798949074168365064),(1319,1720444885033295903),(1320,3416445),(1321,3121505),(1322,2535603292888878138225496202870864),(1323,309521885785522518650746675232),(1324,1071984270166614182),(1325,14093884498193834369086),(1327,125907571474579),(1328,87971199107219),(1329,886403455692537632955101274185),(1330,9445818456958974943392),(1331,1153060608667254932),(1332,513166913346809106055698241195081309110301),(1334,140202162249881),(1335,1117002664724062233),(1336,3383679),(1337,3137917),(1338,106389051190802268360810527),(1339,1139547611096154164),(1340,103370942566969045838012438),(1341,1013428127551529110),(1342,115462211010693),(1343,115462211281029),(1346,871543943390394558302225358921),(1347,1157562001754161216),(1348,2924897),(1350,9076811512392852299911),(1351,120960373399705),(1352,2535581005434108737882547498123296),(1353,1157562001888608320),(1354,631425893485965107655808901268),(1355,2271904730338006202848682145497134),(1356,9076811514592211124359),(1357,136905708331177),(1358,3137889),(1359,2576168111189302646921681460396064),(1360,16711999689),(1361,8412697197792869286036),(1362,140204713124072),(1363,6641503475754548494366),(1364,64987179143083960426365063),(1365,1157494381789249600),(1366,2941271),(1367,140754200109225),(1368,1049404690586402856),(1369,8707894651363880632489),(1370,115462211051653),(1371,7895967656007152246870),(1372,1967626490880917485956264448360480),(1373,15827743316089871400992),(1374,14130642861308592652320),(1376,945889557857576023181557948438),(1377,136905708085417),(1378,123709152665801),(1379,1049454175321366676),(1380,14765432979),(1381,106390158035981836896362576),(1382,1080990367828877417),(1383,1720444884831944769),(1384,2576145825245948775514051426123793),(1385,8597128604234179584148),(1386,113643491687329514616717353),(1388,140754200436937),(1389,84122639171612),(1390,120960038019220),(1391,1040455223410835663),(1392,136905774579798),(1394,14130714927699797540944),(1395,3023207),(1396,1116976830227611700),(1397,140204713017569),(1398,940942028867007175288410374204),(1399,123709488210121),(1400,1153054010859167904),(1401,1080948033208582196),(1402,17181909207),(1403,12617949331),(1404,896315842521899142),(1405,7933005284632488460420),(1406,14765711508),(1407,8560185559446818193543),(1408,9408979023553500029150),(1410,5866771764703841648776),(1411,108312164221061),(1412,1044947826982305928),(1413,968387732626989206),(1414,112713432014995),(1415,725165861937872960),(1416,13154820243),(1417,3449209),(1418,3383655),(1419,9371954918370355814558),(1420,9335174008117315051673),(1421,9445872500154973159629),(1424,38388006967746293205024816),(1425,1108009218089869462),(1426,8560226109435851899015),(1427,120410617389204),(1428,1139547611097391305),(1430,140204443664480),(1431,9076816019291618558130),(1432,112713432014996),(1433,84122571907081),(1434,136905708413097),(1435,14020520895449146540148),(1436,1013398987137556628),(1437,2576175541550174941234547688718396),(1438,815249400767201437),(1439,8892344063958369771656),(1440,1044961022799585444),(1441,3449175),(1442,16711999713),(1443,8043748802220925706402),(1444,3449161),(1445,6641530511650326749316),(1446,2109610786955935926285395525107720),(1447,2109610787560398836092710112460808),(1448,9445881522749001547998),(1449,77380587633858430155210914),(1450,123705931047065),(1451,9482765972356721836180),(1452,2535603292888472296343975930331168),(1453,2535603292888472287334577115463712),(1454,63145550647122476797166260155119534116),(1455,631425591586668718407550746814),(1456,9076766473646993776787),(1457,77075699505508196780597405),(1458,8486403092793753395252),(1459,1135030266232430748),(1460,14020097521899197399100),(1461,2576175539736011340464121482543136),(1462,2393564522011669832017055712854048),(1463,106389641527147772021833753),(1464,9445818464106941382829),(1465,9298167939327006572692),(1466,9297875169613139968124),(1467,1376281),(1468,111225344864159680946511889),(1469,3514697),(1470,106389641527148872540364817),(1471,8892402627796626964589),(1472,114852565098911131373248581),(1473,6641476438213530296372),(1474,3547447),(1475,12080840756),(1476,981897982156111924),(1477,21103888029794898941769543500360318998),(1478,812122821762973238486863757380),(1479,9408965512754617892927),(1480,107598936367221066481573956),(1482,3481969),(1483,3023201),(1485,7748321630426986422324),(1487,1080990367828746281),(1488,99517749108884),(1489,1474585),(1491,815239503753060485),(1492,900799097895395409),(1493,85768416796697),(1494,65894242622850078675615876),(1495,7416406357135395594304),(1496,1044961022799282309),(1497,38388006981251043833643039),(1498,240188780625143531241661005846),(1499,8892168410377017901201),(1501,6567757048903082606739),(1502,9408947493956987871391),(1503,1008890439170834528),(1505,7895931629409625882640),(1506,309521885637935051961304080413),(1507,14020088513050473963612),(1508,314474553264218049226603929629),(1509,279805582297442758076450619465),(1510,7674552683927042113669),(1511,905316444572688532),(1512,96718234826099057001496593),(1513,702630265642000437),(1514,103367696007569365969592390),(1515,9298019300196190748820),(1517,3002106140506260349597222644973585),(1518,14430011540),(1519,115461875736729),(1520,7416352313389977116820),(1521,14093884498192089227295),(1522,108203214782563847118676038),(1523,1139547611433148585),(1524,1153060606586691772),(1525,72845455265533977341075592),(1526,14093884496544566927454),(1527,2150128559605231334346751075393563),(1528,3137893),(1529,517497323985521333182413652016),(1530,9445818456959444705440),(1531,1121528813937500375),(1532,9408924972660920205478),(1533,8265145769249180598430),(1534,631419243840446821342454792354),(1535,3121509),(1537,1108009218089869510),(1538,135254360244374),(1539,17181909223),(1540,905311496569036933),(1541,136905708314825),(1542,631425893485965129097560735903),(1543,19275996696640531701773550594036367368),(1544,314470321470415540720478142508),(1545,1022569908321500267456127115305),(1547,900782054391291968),(1548,1720444885033213983),(1551,279808000370424893023302664236),(1552,287236245327382478658266857508),(1553,87971199107205),(1554,115458654150789),(1556,136905708331237),(1557,16711999717),(1558,108203214796074095909396553),(1559,103366241173657),(1560,1080990367828746304),(1561,1139510222534189209),(1562,136349643374633),(1563,1153060608667295932),(1564,38388007003775639510253630),(1567,8855401035659521876039),(1568,138555109113897),(1569,77380661366797577248817318),(1570,29319845722928921511714845),(1571,10201071657),(1572,812122821762932697843544236040),(1573,124806717800596),(1574,118210654806169),(1576,1013430327111630998),(1577,1148522919883980959),(1579,14020097521899197530172),(1580,1080950779504418839),(1581,886400735498763035596462563366),(1582,11843381719550256488479),(1583,314474553190408551085539557407),(1584,1135011021691650204),(1585,2535581005434293326934769056317472),(1586,77380661434346622716108958),(1587,16643981353),(1588,108203214782563847118823462),(1589,2031657),(1590,1148541614467727510),(1591,117658348609669),(1592,140202431144134),(1594,139103322128532),(1595,6051198665896525602885),(1596,103366958029716727928602697),(1597,1080943079701487657),(1599,12080021545),(1600,5866753748655930482824),(1601,255046176938117856474140295190),(1602,9298194926832661831741),(1603,9298059818841827450941),(1604,2535603292888472296341775363342365),(1605,140754200363223),(1606,16712007895),(1607,9187509996730573037737),(1608,135802303979668),(1611,138553766912117),(1612,9445818456959444811983),(1613,136354877857879),(1615,108202919607636519910301769),(1616,900806791725064255),(1618,513182366088748094714532029421150827782214),(1620,140754200338601),(1621,126035128867289459990429732),(1622,812122821762973238486863740936),(1624,9445881522749001416894),(1625,2454463750953809599533818548191264),(1626,14093884494344469831742),(1627,123314603042287727034376258),(1630,14093884498192559169598),(1631,1117018059497611305),(1632,77078171589914098054824056),(1636,103366958002694580072947734),(1637,13134590742770001485897),(1638,7674777890300112208007),(1639,120960373399709),(1640,8117513257767505510534),(1641,1108003719927685270),(1642,1148536116574019785),(1644,120960373399685),(1645,119860593524800),(1646,815239503753126021),(1647,968373436425642131),(1649,115758115495227372037423126),(1650,107599010140684363347304516),(1651,1139534415212748953),(1652,14020097521898996146236),(1653,14020088509750529458235),(1654,14020088509750529450013),(1656,127008492937417),(1657,9408979023553701462238),(1658,1144031963700273247),(1660,107598678076773038438522948),(1662,120960708944029),(1663,4665484109443757495728421985124487),(1664,108312969494662),(1665,9150233644883486449693),(1667,9408965504507206557855),(1668,116010624778388),(1669,1148557009375109293),(1671,1044945627757215825),(1672,37887338706750910092812403509086060576),(1673,16644751479),(1674,74357719596934553157623974),(1675,990907379897245849),(1677,1139547059999326328),(1678,103366958029716727928528918),(1679,556749474090244277097970156648469169831942),(1680,9150670547930928717944),(1681,1026936177184374916),(1682,14094852773211552800799),(1684,107598678058758090038738980),(1685,1013402835562471559),(1686,38388007003775639107592223),(1687,633902378211985201893505482950),(1688,2941239),(1690,8264857501485405077600),(1691,125908511432852),(1692,111225787599528250737033264),(1693,8855446076609772716231),(1694,106390084249006641569603613),(1695,279807093712985204193801805841),(1696,138000857333908),(1698,2292179711696774801765023678332960),(1699,118210990350469),(1701,8892375589155761168519),(1702,8560293666731079549064),(1703,15436906723),(1708,12987449133546267705376),(1709,14093884498194371297374),(1710,2535588436701712375976671587041316),(1711,1153061709319905485),(1712,596741507091464576815783280772),(1713,761196308224704657),(1714,314470019017617731374211661855),(1715,140204444623080),(1716,1067478469435760772),(1717,7010555477762455486575),(1718,77077913394053208803508400),(1719,1148557009912447198),(1722,9372081033456257990880),(1724,125908175888532),(1725,122060220211335),(1726,5756068777312087449624),(1727,111225861386506744799698991),(1728,905323041642455173),(1729,110511657263237),(1730,2576175539736601708340871393149008),(1731,3969690555134157295794631275832246199942234148),(1732,139104932864215),(1734,2231322579063310946033274303594518),(1736,314473646385435442613838397520),(1737,14765711556),(1738,103366241026201),(1739,1040455223679312073),(1741,14056855885013754445856),(1742,2393564522011669832017055712542742),(1743,2576128491667288936085707345477676),(1744,463021614547717266309927780396),(1745,14130777986341454708796),(1748,107599010140684363212816420),(1749,9371954918371362455710),(1750,139104933036273),(1751,111225344855152483302244369),(1752,63778253305456582278062212),(1753,5152341173534926836467689682354326),(1754,309519165997544756919495245870),(1756,74357424376962982666748038),(1757,9298059812248247607377),(1758,53199193144132843315757192),(1759,125908847050953),(1760,720663361822457991),(1761,87421443252359),(1762,111225344864159682557190192),(1763,14093884491596093440062),(1764,1008926177124515936),(1765,2292184663456931934276724996833312),(1766,8560226109437798195345),(1767,968361891083649159),(1769,107598678099293235598630948),(1771,62569327548887949571621000),(1772,106389641527148872540463133),(1773,8264848494286016135264),(1774,2393564522011669845528404686012438),(1775,309520676712101926535528972310),(1776,119687567288493311217205314),(1777,120959769190533),(1778,14765670533),(1779,1720444885033271361),(1780,1085469776657326242),(1781,887312492832915590),(1785,725165861937610782),(1786,87971199082632),(1788,136904567349449),(1790,9187514498681872695496),(1791,124523528879920601868279825),(1792,9445818456959444811977),(1793,120959769223301),(1794,29319845722928921511993375),(1795,118208238657683),(1796,13208377720715449483311),(1797,9408884439714182586569),(1799,9445881521099398504670),(1800,1153058405952585881),(1801,2292184663456931943283924251574304),(1802,8302025743298712903840),(1805,114852638899398225093468189),(1806,1040449725517054102),(1807,14020097521899533074524),(1808,905316444102901908),(1809,9335137996365948010660),(1810,886400735609443500039659511887),(1812,9150301217023463555192),(1813,136905372795105),(1815,135254830145734),(1817,1843368),(1820,118207768846472),(1821,1148544913002610895),(1823,16980025501),(1824,8892375574860163776647),(1825,77380144848943670346776751),(1826,9408956492908697215096),(1827,1108007568553951367),(1828,1035945575865442455),(1830,815247201408360596),(1833,136905372737705),(1834,63145550647122476797166260155119796292),(1835,9297920205609078169724),(1836,170160459558577920281647469926857583411268),(1837,139104932995304),(1838,139104932995241),(1839,111225344864161882049978405),(1841,8560226109437932413063),(1842,1139547610023534761),(1843,6641544022998964535348),(1844,9150666049822886010953),(1845,9408965512752537133215),(1846,963878632757076101),(1847,70126184003803232857030790),(1848,108203546837467422882717769),(1849,2576138397908276708162469263695894),(1850,1112516666678870180),(1852,1121524411662123080),(1853,126455716831366),(1854,8560325171035266678918),(1855,13577744987886713684072),(1856,136905708314793),(1857,314474553190431071833931915324),(1859,93093376058321316285399060),(1860,9445854487402173464648),(1861,1153058405146722376),(1862,13245334264205454065726),(1863,812120101089475198925517660165),(1864,111225344864159682556985361),(1866,9335169517714511872120),(1867,111225344855152483302383633),(1868,115457101755155197461012511),(1869,279807698175895012607900786705),(1870,716156463525953600),(1871,2292184664666116030829683314130976),(1872,1085494517682479270),(1875,77380144848956864553672879),(1878,702645111263600673),(1879,15089945617330784911409),(1880,9334867748498441519252),(1881,124809201172684),(1882,8855198339041673674776),(1885,77380587588826833874542796),(1889,1044961022799741061),(1891,1139536614974398628),(1892,860289795288826018),(1893,125908712800453),(1894,12080021529),(1895,17614238568165740544017971682778382365),(1897,16643981365),(1898,16980336836),(1899,12080586804),(1900,16644472884),(1901,139104395993248),(1902,10201538624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742942 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x226c41a841b0ad1 0x69e274851f01f6 0x1c3c3c0844108e1 0x10cc5c481a71332) (w 0x17c0a0855d0802 0x62476b897f132a 0x6a6220897e834f 0x157434787930e1e)) (q (w 0x62402f87410282 0x1ba114ced7132a 0xb3446381b701ca 0x25fc347822908f2) (w 0x5042ae81a716ce 0x3b5c4ca805f0e82 0x3ec54e8aca80df 0x1e044c289990982))) (q (q (w 0x504274843308a6 0x3b5c4bf899500be 0x264a0d3c1a70312 0x290a037c1a700de) (w 0x290a0d3c4011a76 0x1aa46464229883e 0x1bc4c38189034e 0x157476b8995118a)) (q (w 0xf2464641418282 0x2e2426d8141096e 0x1bc4c387130452 0x23142008ed7132a) (w 0x2c54538863280df 0xe0c2d941418cba 0x69e03b8db08313 0x33ca114c3df162d)))) (q (q (q (w 0xf3633b854b0e2e 0x356a20dc77d1abd 0x29445388743062e 0x21dc43a887305d2) (w 0x1bec396871d1872 0x9461288094862f 0x23b2220cadb179d 0xe9470e44738a62)) (q (w 0x1b41cb808c874b 0x28dc1978808811b 0x3b62197c51f0cce 0x2e1c08784bd0e26) (w 0x11e64c284830736 0x2f7226ac0e91849 0x476303811d004e 0xbcc26c83c71185))) (q (q (w 0x6406d8afd17ba 0x135425e8cd3008a 0x3b5c4ca87131252 0x216a00cc11d0906) (w 0x253c31c811d8e6a 0x2bd226dc6f30baa 0x136c4c984dd8f02 0x229422580b51332)) (q (w 0xeac5b38429179a 0x26341b38741021e 0x379403784e90502 0x25fc0cd805f0906) (w 0x43448480291312 0xddc4c2837f1316 0x181c074899517ba 0x2d45e68b828503))))) (q (q (q (q (w 0x155c28a8999085a 0xa0425b84d91122 0x13a4037819b130a 0x1d04179898906ee) (w 0xa45ee8de512fe 0x120c4ca805f0e26 0x434484860701d2 0xfac5e340b59dae)) (q (w 0x243424c823f09d2 0xa061b38a51107a 0xfae4748adb1609 0x3b5c4ca84dd1331) (w 0x344740896289bb 0x4cc31c8c1f1316 0x5643a48641026a 0x20cc3de8a51172a))) (q (q (w 0x11242b48839105e 0x11e426e89930bb6 0x1ae41b0830d131a 0x3a456d80e501b6) (w 0x66c1f982f301aa 0x26044cc8aa70f06 0x1c4c25e849b1256 0x2e6c05a89290a2e)) (q (w 0x17c01489890906 0x34676b897f132a 0x1d040acc79315e9 0x17c068875f0052) (w 0x124a23cced7132a 0xfae56d83eb1b56 0x182c4c586f30815 0xfac0a6805f0e4e)))) (q (q (q (w 0x2e6c068875f08f2 0x25fc66985171312 0x17c38989290052 0x6405a8ed7132a) (w 0x3141b040198906 0x2d652187e31252 0x139a068c00f02dd 0x315a018c4910062)) (q (w 0x1cf4067416f8dda 0x2d4c1388b50819f 0x2bf2138c7370ee6 0xfae2418de5016a) (w 0x2022138c77d04e1 0x1bd4215405580aa 0x252215c72d09ea 0x11e605e80c1036e))) (q (q (w 0x137641e8a5115d9 0x4762e8811d0d2d 0x179c5bc45578cba 0x3a6452385ca8b67) (w 0xbb41228ec88b83 0x84e2d8821285db 0xcba2fac1a51911 0x129c1b5847f0076)) (q (w 0x2124321859b18f2 0x225444b883d1686 0x162c379851f0e06 0xee2ea884f0712) (w 0x11fc197836b1d1d 0x195425386430072 0xec2ea88b518f2 0x225441e851f0712)))))) (q (q (q (q (q (w 0x225c4248b491686 0x17ac38e40398b16 0xcbe37989768077 0xaca246c48d165d) (w 0x2ec41af459b81be 0x7b43f845eb8b56 0x134c4ea45eb8bd6 0x17de53789f303be)) (q (w 0x31ea209c2e50825 0x3b2c2d3427f84fe 0x17fe05e81be8bf3 0x1254248850101a1) (w 0x3a41f34605890a 0x37c21f460781b6 0x36c07489ca887f 0xdc422f83da8c67))) (q (q (w 0x90617482408c83 0x1062174c10b0ff1 0x140c49944198e2e 0x1ac405d466b89f6) (w 0xd562a383548177 0x10fa2a3c1190bed 0x1e24285443f81d6 0x72e30a81ca8a17)) (q (w 0x7121f7c6f507dd 0x122454c41c58e0e 0x17de2458b608913 0x4da34fc70712e5) (w 0x1c2471241378a96 0xdbe362836e8d53 0x298a0b6c5e502d9 0xbb410246b18bb6)))) (q (q (q (w 0xbb63778ad4840b 0x215a120c6270481 0x199c73946b98c52 0x72e0e5835a8d77) (w 0x22ca0adc5db02b5 0x3ac1e2435b8e1a 0x1b161c28a2e878b 0x194a0a0c7030281)) (q (w 0x17541d846538e16 0x1c8e2f28a688763 0x12145c3590515 0x97413440058e12) (w 0x9a604083d884bb 0xd663c2873d0ead 0x1b7c3cd82670b89 0x343f845c58e2a))) (q (q (w 0x1d5e1158c608e6b 0x1d9e43380fb134d 0x3ac3c1c2c31319 0x1bcc6d1479b979e) (w 0x13a450e8a090ece 0x2a3c58c887f05f2 0x1b6c36c8081185e 0x2b0c38989ed0dba)) (q (w 0x54c50447678f06 0x36fc47b89191432 0x6e40d98a111ca6 0x63c3b389fb0af6) (w 0x2b0c38989ed0db6 0x235c40589a70f36 0x2f1a3b3c9db1cf2 0x105c35c47838e5a))))) (q (q (q (q (w 0x158c60882630d22 0x21a23cdcc391ab6 0xad23dec109021e 0x201c1e247f981ce) (w 0x1c9436e86db1952 0x29c40e8480b930a 0x2764674888310af 0x3ac59c886b190e)) (q (w 0x24ec00189db0cba 0x1cb43c689e1133e 0xd244f3878913ca 0x3842433ce33130a) (w 0x202e4c288671016 0x219e38b853b1c8d 0xb3c467880b13c5 0x1e2c61b486b859a))) (q (q (w 0x1a8606e86a09123 0x105620b84151ab5 0xca220bc61717ed 0x5f41a348b38656) (w 0x231616689b09187 0x1a5c0e982750441 0x231447049399b0e 0x24e24a3ca111277)) (q (w 0x6ec6b14939835a 0x121427d8dbe92db 0x2044e98e5692e7 0x1de03b899092ef) (w 0x6fc23682930d65 0x19645b38b750d1a 0xbcc547812f179e 0x1b740ee81e1078a)))) (q (q (q (w 0x1c9c0e487570db6 0x18643dc89690b6e 0x1e4a346c003128e 0x25a65618aaf0e1e) (w 0x196c54784e91b95 0x22e43bc86e9050a 0x2dd40d8817d100e 0x4450985171242)) (q (w 0x4b4387895301ee 0xf9472b8a350252 0x274c26084490bb6 0x1a34516896913ca) (w 0xc4d88a1d034a 0xf9647f8947140a 0x1a3640386e914fd 0x28c445cc2cf1361))) (q (q (w 0x209a4c8c3e511ff 0x26560e18d81102e 0x265e0878109104d 0x30ac1e286e912a1) (w 0x249409049519542 0x13ec547492583da 0x251c47f499d890a 0x25de4bb812c91ff)) (q (w 0x25da47fc8ff1409 0x2544620497781d6 0x13041b38a4d143a 0x27d458889210a42) (w 0x27944cb882716ea 0x265407b8053174e 0x3ac0938817025a 0x209e4bb897b11fe))))))) (q (q (q (q (q (q (w 0x4a471081c300ed 0xb2c4d8407781d6 0x395c09441c392f6 0x1dc0e180eb13a6) (w 0x2f42d28d3a80ef 0x13641228dfd100a 0x2d9c5b983290152 0x5a414f81bf0eae)) (q (w 0xcc0168deb0562 0x43c4cb8377080e 0x3ac1ae8c4d0906 0x1dc08f88ff0aba) (w 0x5a45244977904e 0x18744b485b71c82 0x287a2dbc0eb1c9a 0x6dc2db89e51b76))) (q (q (w 0x27d4637852107ca 0x28c40018977143a 0x3dc08f81c31172 0x3ac4ae892100ee) (w 0x209c0c788ff0aba 0x2644165897a80ef 0x13540128d088387 0x3ac0e143e581d6)) (q (w 0x209c03b89b10356 0xd541678a308387 0x70c4fa848316e6 0x209c03b81ab1362) (w 0x1de47f855d01d6 0x26da0e1c1b105d1 0x122c63642e9821e 0xe5c1ec43558212)))) (q (q (q (w 0xbe40e98d5c8917 0x16de31c82af0562 0x38ca413c0e50259 0x8fc0b748b98c36) (w 0x5be528883d0c8a 0x159c43b814f062d 0x20d458984eb07fa 0x53e28f84c310fa)) (q (w 0x1fc211fc7851c01 0x4ac6048df5009a 0x1f4c3fb836c862f 0x19840fb85b486db) (w 0xa60148b8683ef 0x289a148c291176d 0x149c19243fd884e 0x6414645b58336))) (q (q (w 0x8c5ee401992fe 0x259c0128b40851b 0x1b6c56146458dca 0xf6c037855f0922) (w 0x3b34463861106ea 0x229405681748abf 0x6dc48480f70ad2 0x11045f08e21031e)) (q (w 0x1f0c41a814d01ca 0x226c28f83330816 0xcd44cc8b9b113a 0x2b0c4b487810db6) (w 0x1bcc63f8963155e 0x26243a0855f1316 0x261c4bf805f0052 0x14c76688c70032))))) (q (q (q (q (w 0x63c0d28338815b 0x147c1998b9b064a 0x1c344cc86db0e5a 0x258c30c87b90e4e) (w 0x231c4bf805f18fe 0x261426080531d9a 0x262400c8987015a 0x381448443398052)) (q (w 0x126423e81ab09d2 0x23a456d8495025a 0x18bc1b3805312fe 0x1bcc26084490c72) (w 0x176c5b2858b00be 0x1c3c39386131316 0xc4c6886f1332 0xa44c483391326))) (q (q (w 0x2b44c28019130e 0x18be4b18ecd118e 0x17260d2830d0b91 0x1c9c309898b0c5e) (w 0x263443789990e1e 0x25fc02f89630006 0x264c00c89870982 0x261401489890672)) (q (w 0x2dfa056cc7f015a 0xbdc3a184271bd2 0x294439683d91712 0x1bc280816902ba) (w 0x22544cc88c30de6 0x38844c58b9b0926 0x1b7419a870f0882 0x25a42af86d70db6)))) (q (q (q (w 0x187439380e51662 0x261463f89630102 0xa44c487411256 0x644c3897f00be) (w 0x1be4748ecd118e 0xce638885a51ae9 0xce44c6803901f5 0x1d044c0898f0ebe)) (q (w 0x1bc260897f00be 0xa44c48019130e 0x1aa412c82808073 0x2c544318597116a) (w 0x1fec5bd8369107a 0x162c1e08c0f0ffa 0x258c001898d16ca 0x264c63f84490c72))) (q (q (w 0x1c9c39285cf0f02 0x2b6c01c89990e1e 0x3b344638981131e 0x1bc26083af015a) (w 0xa44c48019130e 0xe64c5805f0de6 0x399c664847d09a9 0x6ac096812701ee)) (q (w 0x292c4198a751212 0x176c1e087fb1002 0x23a4056897f0892 0x263401489890982) (w 0x261c01c8c2b16ca 0x2b6c03783af0032 0x162140cecd118e 0xc941bf8909031e)))))) (q (q (q (q (q (w 0xccc5cd84950b6a 0x266436d872d0a3e 0x264c30585590e4e 0x26343848adb0502) (w 0x1bc26080391856 0x25fc02f80291312 0x3b344638019130e 0x1c9c53883348073)) (q (w 0x2d342b685cf105a 0x13d44bf81a5015a 0x261c260805f0072 0x16601489890032) (w 0x2daa037c6cb0f51 0x1e044c589990de6 0x261c39387250c16 0x25fc18681a50032))) (q (q (w 0x262402f803909ea 0x147c69e40ad8052 0x1c3c44d8999106a 0x26244bf805f066a) (w 0xe400c89870052 0x644c384c1015a 0x162056c0291312 0x17244c58c2b16ca)) (q (w 0x130405689930892 0x26244bf805f075e 0xe400c89870052 0x1640d4898480b3) (w 0xb2c2338962815b 0x15a437984331316 0x266441a851f0816 0x2b419a870f1136)))) (q (q (q (w 0x644c38059130a 0x6940a68ecd118e 0x17c01c84f512fe 0x2d3a00cc0291312) (w 0x2db2014c435070a 0x396201cc51908fe 0x9043a340598de6 0x17e39686ed1c3e)) (q (w 0x1de2056c3770069 0x6a6370847d06a2 0x15aa120c7370f2d 0xfdc3a14281886a) (w 0x3b6219ac4f10ac6 0x10c10540198032 0x33e1f480ce8417 0x52219cc3f1168d))) (q (q (w 0x2e420284710842 0x18e04d80630182 0x26e15080d9055d 0x2e0205cc53f17e9) (w 0x39fc1ec414987f2 0xfde5ca8dae86a3 0x1dc1fcc2d511c1 0x2a3400944058036)) (q (w 0x1e2c58d440b8912 0x122616688d48883 0x39f22afc54b1981 0x340403a837f0c3e) (w 0x14e456f83a107ce 0x2f7c4e9850319b6 0xb2400c835d133a 0x38cc241871b125e))))) (q (q (q (q (w 0x62e0c58bec8b6b 0x621d2c10f0749 0x16d44d0462f92a6 0x133426388c91346) (w 0x134e34783af09a6 0x2e9a2dac58d1249 0xfdc445411f823e 0x25943a485e90506)) (q (w 0x13a4157880705f2 0x12644d188a70dd2 0x39c0d981b1092a 0x26b44d886391d3a) (w 0x39c2da89a5025a 0x1ac6e042839d3a 0x16d608387f087ef 0x1c823a1c545019d))) (q (q (w 0x1cb459d47218c22 0x367436583248f53 0x6c51547d38a3e 0x151409e8afa8fef) (w 0x15143ff413d8e7a 0x140c56e48638e2e 0x1fc2463c0eb114b 0xba66c08cdf05d2)) (q (w 0x2f72474c39707a1 0x6c51648ff9bd6 0x13c02183d29213 0x103620686589243) (w 0x24961c985390861 0x27b2495c3931399 0x290237ec6ff0dfa 0x10144fa492f8a4e)))) (q (q (q (w 0x254e03b88e0880b 0x20d470f83350f35 0x21f40a78a5114e2 0xc54181887510e6) (w 0x1bec26188770e3a 0x53e27a872d0dda 0x5123cdc02307cd 0x251c502414589e2)) (q (w 0xb6616c88d290ef 0x29c402d833104b9 0x9763f4883d0fce 0x228a185c30b0fa9) (w 0x1b0e27a85f50d86 0x2372451caa100c9 0x68c215495d85c2 0x20f45288b5c92c7))) (q (q (w 0x129a4b4c6390de6 0xa2253c8971686 0x8345bb40298982 0x25ee51e8de492ef) (w 0x166a4bfc2530cb1 0x2a6c4be459b8542 0x2606161801892fb 0x25f24c2cadf1545)) (q (w 0x39521c5c7110716 0x18e4379883d14a2 0x25ee4bd8d2292fb 0x49a4c3ca530e91) (w 0x215c42c49898b6a 0x215e0ca86950d92 0x25ba4c5c10f0fe1 0x268a4b7c9a30596)))))))) (q (q (q (q (q (q (q (w 0xc4b7498d8596 0x263e4c584ba92df 0xd7a4b7cb4512dd 0x364c6f280db074a) (w 0x26824c8c48315fa 0xc00589911146 0x23fc00c48a39362 0x43c30382f511ff)) (q (w 0x336c4d0848319a6 0x1c4427f850f00ca 0x1d44550800b0006 0x30ac4d88c071146) (w 0x1c443af8d749147 0x25bc45187410aba 0x33740d88e6c9327 0xe0442e8019114e))) (q (q (w 0x13042c88639058a 0x21761b389a1133e 0x1c4442e8c291349 0x25944d688a31542) (w 0x62388c96f0006 0x1c441be82c512a2 0x45a1bec00312ca 0x233400381290506)) (q (w 0x3ac4a689510dd2 0x30ac17a801917be 0x1d040018aa106fa 0xc17a42839146) (w 0xdf61418c4d0032 0x2a423885ff0259 0x1d5c14a8007005a 0x101c71d897b09aa)))) (q (q (q (w 0x3ac569895114da 0x157400189910906 0x3234615800b12de 0x1d0400182f50032) (w 0xa0c4c9838b1146 0x12ea016c3af06fa 0x267a054c98f0212 0x1694141802d030e)) (q (w 0x61e0868b0a805b 0x149c19e81930649 0x40414542838e0e 0xb446442958a42) (w 0xc962428b26805b 0x18e426e890d12d1 0x1e9c00c437d94a2 0xabe15780188717))) (q (q (w 0x6c46e18cdd1311 0x3ae075801888e3 0xb600181e50059 0x128225dc0430aa9) (w 0x128622e845105e2 0x342226ac00d1759 0x137666c80f30e9a 0xe0018b770059)) (q (w 0xb64d0830d11e1 0x169600b80130e69 0x367a2ffc6630a85 0xe3c3c1466389ee) (w 0x29521c7c72d126e 0x1c4628c84eb0e5e 0x6239ace3f0031 0x4c26a40f181e2))))) (q (q (q (q (w 0x14642768ddc89ab 0x13fc28785a48e9b 0x139c063835e8f4f 0x1692063c4911bca) (w 0x1f343f9445d88ba 0x1aa42f9838e8f9b 0x1fce396865d0ba2 0x267a42ec2c3133d)) (q (w 0x33a2435c85d10d6 0x233631288a394e6 0x33a44d28a171585 0x1894189889514a2) (w 0x644c089a711d6 0xe3a486c9470006 0x364452888490722 0x18e444a88970be6))) (q (q (w 0x197431285d10b16 0x269c4d488eb134a 0xe3e396870700b6 0xe4656186db151d) (w 0x235445e87f311a1 0x2944166805b11b2 0x2b3c44b8849112a 0x33a450447f38e5a)) (q (w 0x29441c887f3190a 0x15bc1c78acf112a 0x24345578c8f035e 0x21ac28b80030e5a) (w 0x2bfc1ec41af928e 0x1a345648a4500da 0x2abc2b9856f0192 0x6bc4d989810c3a)))) (q (q (q (w 0x23720d7c86b0692 0x2abc2b782cd0722 0x6bc4d682c30032 0x15cc13441af90d6) (w 0x3ad455781b9062e 0xb344f0861d11ba 0xdb21c8c1af135a 0x364423d83ef03b2)) (q (w 0x197431c8dd30be6 0x1cb418886f5107a 0x766312889514a2 0x2c3c18b857307b1) (w 0x15744648e8b0102 0xc460d782c70c3a 0xc440ecc5d103b1 0x269c1c889470a2e))) (q (q (w 0xd244d989a90006 0xbe40e9822e8623 0x1bcc31c88cd1ba6 0x646478727134a) (w 0x189444a883d0622 0xd2400189a71366 0x18741c889470a2e 0x374c0a58b208623)) (q (w 0xccc37986390d7e 0x52e3128895107a 0x2abc393856f1089 0xc44161861d0032) (w 0xb344cf41af835e 0x202a18bc1af0623 0xe46467836d90ba 0x394c2cf81af062e)))))) (q (q (q (q (q (w 0xc461888390835f 0xf5c21983670329 0x24e218bc08104d2 0x52c1b78529053a) (w 0x31a40fa86f30b16 0x174435485f30e06 0x2e5444a883d0696 0x1cb432e81d11132)) (q (w 0xe0c521831711a2 0x1bcc31c85d11142 0x197402d861d0b16 0x2a3c2bd81c08297) (w 0xb0c56180190db6 0x52c46a8e890383 0x6bc18880030ece 0x52c50b8c0a8297))) (q (q (w 0x52e34783110e82 0x15740a587df10ed 0x1fba0a5c3110c3a 0x8ec6cf429d850a) (w 0x1a5c312869f0292 0x216444c847b1ba6 0x2c54425883d14a2 0xc5c1c185cb108e)) (q (w 0x1bcc31c85d10be6 0x285c4d089a50b16 0x2a1c3968727191a 0x2324394865d1cca) (w 0x1a3c0a589a71352 0xc4430e855d0006 0x394c4d6414b80b6 0xc440e08aae8477)))) (q (q (q (w 0x70472988dc8383 0x9a20a5c14b0476 0x39f4368804f0afa 0x187400180c90446) (w 0x52c4718aaf0102 0x2d1a0a5c3110692 0x52a0e0c3eb09f6 0x8ee1a489b3059a)) (q (w 0x290c562896b0381 0xbc424541c18906 0x1bcc08e42698b4a 0x26b44d2865d0c72) (w 0x89413a82cd134e 0x162c0ca411d809e 0x197431c85d10de6 0xb344d389ad134a))) (q (q (w 0x1b408e83d90866 0x124456483670fe2 0x24843f8411d8d1a 0x123c06f869f1272) (w 0x16dc538883f172a 0x17cc44188891116 0x2f1c29486f30b16 0xe3c4d2865d0ba2)) (q (w 0x1cb44d389a1135a 0xb34274868d00b6 0x13ec2bc85a50822 0x2e8c562811d0a0e) (w 0x1c9c36d86dd142e 0x394c30e80030382 0x8ec5578e65128e 0x4760d783110296))))) (q (q (q (q (w 0x184424a86db0e4d 0xddc73741af86ea 0x13fc01884928383 0x1c4c495423b8e72) (w 0xc5e1f18eba8623 0xaee31c863f0575 0x33921a5cd950031 0x13fc18b438f8ba2)) (q (w 0x3f40cf8b8a862f 0x2cc21c8c51f098a 0xe4c0c343e381ca 0xd3e1c9834e830f) (w 0xfbe31e8e5f0b2d 0x110223dc9ef0031 0x16dc00c444188c6 0x15607c80548917))) (q (q (w 0xa0201cc4eb0071 0x185c3c940f98a3a 0xfa42a2881c8503 0xa86150801887d3) (w 0x15ce39784eb16b1 0x15e63128a731381 0x622dbc64d1121 0xab400c41dd83ba)) (q (w 0xac61588018855b 0x620f3c1e70031 0xad400c42b38566 0x3d615280f4856b) (w 0x62076c0ed0031 0x37c00c40d981b2 0x39e073801881bf 0x62079c0f30031)))) (q (q (q (w 0xaa400c41e183c2 0xa7e14f80188553 0x6218cc3190031 0x78c00c431b8636) (w 0x7b60f6801883c7 0x7ca0f7c2a503dd 0xaac00c41f3854a 0xc8e19180188557)) (q (w 0x62190c3210031 0x2d5c00c463f951e 0x1b4643f80188d1b 0x62397c2a51745) (w 0x2f7c00c431f863e 0x1d9e62680188e73 0x62124c2490031 0x2f5c00c47df9742))) (q (q (w 0x1fce51480188fdf 0x62405cc4b0031 0x1ddc00c481d9492 0x211668580188eef) (w 0x62435c94d0031 0x9bc00c487f94fe 0x224659e801884df 0x6246cccfd0031)) (q (w 0x37ac00c45bd8b7a 0x34e0698018921b 0x62490cce70031 0x12fc00c4807900e) (w 0x4be0978018897f 0x62495c2a512cd 0xd7400c49379a8e 0x232e465801886bb))))))) (q (q (q (q (q (q (w 0x6249ccc910031 0x72400c494d99a2 0x254666e80188393 0x624b2c9d30031) (w 0x8bc00c496795f2 0x1d563aa8018845f 0x624b7cc650031 0x2a5400c4981981a)) (q (w 0x263e1528d609313 0x624c8cb630031 0x38c00c40918122 0x264e619801881c7) (w 0x624cacbaf0031 0x30bc00c437986f2 0x135e15284d6932f 0x624ccceb10031))) (q (q (w 0x20ac00c41218242 0x236e15288da9057 0x624dbc2a51695 0x2b2400c43c5878a) (w 0x270e56980189373 0x624e2cd170031 0x2bdc00c49cd9622 0x17ae2f5801893a7)) (q (w 0x18120f4c1e90031 0x10fc00c4605854a 0x34615280d0887f 0x624cec99d0031) (w 0x350400c407780ee 0x1916152864493cb 0x624f3cd090031 0xf9400c47f98ff2)))) (q (q (q (w 0x254e4a9801887cb 0x62174c2e90031 0x166c00c4405880a 0x47e08f80188b37) (w 0x22ea04dc09b0031 0x231c00c42a5854a 0x11c623880189177 0x6226ec4dd0031)) (q (w 0x197401e4019999e 0x14442d2403d8b16 0x9043ba48c78a02 0x2582120c7150ef2) (w 0x1cc4e549618df6 0xb344d7406780ce 0x27be37482ae80e7 0xaca228c45108b9))) (q (q (w 0x51a18cc29f0632 0x1b946bc414789be 0xf6c02289670bd6 0x18d222ec9cd07a2) (w 0xbf418544df8a3e 0x1734103877885fb 0x12e4705867d0c12 0x1c6425b86e50dc2)) (q (w 0x14e433542078732 0x13d46cd89c08617 0x17ae2418cd48b9b 0x18d636086cb0be9) (w 0x238250bc2cf141d 0xb7c45e4a1d85be 0x300c164894c943f 0xfac50d84830816))))) (q (q (q (q (w 0x289e6cb85331296 0x43c514c2d511ad 0x124c063839b0972 0xfac50d8a270dae) (w 0x120c6cb85331296 0x124c08d8a28818f 0x29ec70a8adf1436 0x16924a5c4830622)) (q (w 0x120c562894b018e 0x540188016818f 0x26dc07a8a7b0972 0x2bbc24186d71bca) (w 0xc61648552802b 0x2f4128824d0559 0x12e46a580470d56 0x102c1cd8d7b0dba))) (q (q (w 0x1cc46f40bd88d2 0x94616a88d4849b 0xc9a355c2cf1349 0xce425e494b85aa) (w 0x1a2c20581151646 0xfc429984e68673 0x4541af8a7b046a 0x4a11ac3390dae)) (q (w 0xfc61cd8a7b18a2 0x38042c080bd0379 0x12446f28aef08d2 0x11ac0de40bd8906) (w 0x1d6c3c7857f0b06 0x50c11682ef0daa 0x9ac04f81bc8287 0x385449286870456)))) (q (q (q (w 0x50c27385a508a2 0x12d40208047017a 0x124407a823507e2 0x1b5c38987171bca) (w 0x16c439584830672 0x1ffa05ecaef018e 0x29ec00b8533002a 0x2bbc00789b9018a)) (q (w 0x14f449b87f0801f 0x546f280f4802b 0x3e241800f017a 0x12441af810f07e1) (w 0x4646f180db0016 0xc200acaef0906 0x54007847b0e26 0xc420587f08063))) (q (q (w 0x540078e0301ba 0x120c2498aef0906 0x29ec084824c801f 0x140c27d80170622) (w 0x4244a54015801e 0x13ec00b8a7b002a 0x286a00ac00f0a06 0xfbc3e840179452)) (q (w 0x20fc5ca803d0d3e 0x22244458b1514e2 0x1e0c37985f31106 0x1cb432e858b0ba2) (w 0x19c30380828063 0xf4c30a8d7b0046 0x283c1ba8d791442 0x28ac5198a310062)))))) (q (q (q (q (q (w 0x120c1d7849b1446 0xc62f5841112d6 0xf61e98d7b0f35 0x19e24183751af2) (w 0x237201ec48f0079 0xfe416482d50916 0x20140188c9704a2 0x43c00b896b00ce)) (q (w 0xf424a83770fe2 0x2b7c34586d90df2 0x2d1c1888a7b0a72 0x120c4b585a508a2) (w 0x140c27d850509d2 0x38ca00bc015001e 0x5408a8041167e 0xc61c98a7b002e))) (q (q (w 0x120c01e8a7d07cd 0x14f44c1803d8726 0x5423485390062 0xf44ac8017001e) (w 0x5400780310a7a 0x14e400b841708d2 0xe84005803c8063 0x3c29c80310232)) (q (w 0xc600b8469002a 0xd841af88b907a1 0xc400989ff001a 0x140c00a801708d2) (w 0xea006c00f09f6 0x843e3400f8dde 0x2944655897d19da 0x148464140158c72)))) (q (q (q (w 0x201415840178202 0xee36e82b08063 0xf6293833d0ed1 0x19e5328e950b11) (w 0xdcc324860d0b4d 0x1ac0878124817b 0x38406b83e0818f 0xbc12781ee81c3)) (q (w 0x1b6c73a85a7092a 0x78c2d741158db2 0x12741ed41258c2a 0xec39241438c1a) (w 0x3ac59c802c837b 0x296a016c93f1422 0xb450881ef9146 0xb0c1a489f70666))) (q (q (w 0x27b47198e5313e2 0x26844f589f30006 0x232c55b86d0805b 0x1e2436c82358586) (w 0x184c39487271342 0xb64f9802d1c66 0xffc3a0823513e5 0x27ca11ac9f30c32)) (q (w 0x29c4527424f966a 0x2da40978883120a 0x20ac0758807078a 0x1b7436d86f313d2) (w 0x1e4c11a89eb049e 0x26843a0875f005a 0x93c36d89e91736 0x1d043af802d0f26))))) (q (q (q (q (w 0x2b1a11ac9a10586 0x1c9439481bd0db6 0x946557824f81d6 0x26844f982350586) (w 0x11c426d88ac846b 0xf1439c8c6f06ce 0x27544f8800313da 0x2f0a188c9eb01d6)) (q (w 0xcc43f488f117a2 0x122c482837d09ea 0xc4437488071056 0x4b409486f3031e) (w 0x25943098ab713d6 0x27542ed80eb0e4e 0x27b43dc8ac313e2 0xb44f489f30006))) (q (q (w 0xce62438d228623 0x27dc57082c30621 0x8d64f989a1046a 0x37d409680e9106d) (w 0xc4603d81b11b86 0x108c24283df013d 0x78c1398d230d0a 0x31bc51f81ff013a)) (q (w 0x8ac1888287022e 0x3ac4b28ab70252 0x13743a887f8813b 0x6fc0b8890503c2) (w 0x4b409488c3013a 0x9444b28999156e 0xebc161873501d6 0x26840168003127e)))) (q (q (q (w 0x8d44fa892d1cba 0x1d444cb402d93e6 0x1b74161809d8c7e 0x27545618aaf0db6) (w 0x27cc11a89f5005a 0x64c2e6402d9342 0x79601681e4846b 0x2682128c7810e49)) (q (w 0xa845dd41e583ca 0xd7e3a986568623 0xdce0f282cf1341 0x35e21bbc6510259) (w 0x95401a43ef81ca 0xbd20f5c1eb0b5a 0xd7c159425588ce 0x7ac12a81ed0242))) (q (q (w 0xe5c30383610b76 0xf4c37286e907be 0x25ac0d383db0c1a 0x4a2090c375136a) (w 0xeb402681eb81d6 0xf6c2fd84830242 0x25ac0d3837507a6 0xb144bc4121936a)) (q (w 0x119c17a812084ab 0x95630882548243 0x3b3a1afc4010a29 0x107c26a43f189da) (w 0x185455983d70806 0x69c24286e506ea 0xfe609089b512d6 0x6344d943ff85ea))))))))) (q (q (q (q (q (q (q (q (w 0x32cc43e88351596 0x1bb44a084c30e3a 0x13a4219801b00ee 0x1e5a0c6c6fd06e6) (w 0x1dbc16789a10036 0x173c2fd8425031a 0x115420f842107ae 0x6bc26a84530846)) (q (w 0xffc2de80eb0802 0x69c09084a107f2 0x1b6c37084850906 0x4864da837512d6) (w 0x140c1788ccd0b49 0x1ac6df837512e6 0x48455a89b50fe2 0x6be2fd84e4831b))) (q (q (w 0xf4c3d384d906bd 0x43c1cd834f0972 0x2dc11242f180d6 0x13402784770256) (w 0x119c1eb8b670802 0xb7405bc6150396 0x634178806b0e72 0x36fc55a89b50fe2)) (q (w 0x72e1ba812107de 0x634178806b016d 0x36fc55a89b50fe2 0x2de1ba812107de) (w 0x247c5198cf50469 0x33c50188fd1462 0x302c6e187970e42 0x11dc2d2862309b2)))) (q (q (q (w 0x1ce41e4841f0f4e 0x634178806b035e 0xfbc55a89b50fe2 0x100421981cb06ea) (w 0xf5a067c1211b7e 0x1ac39c80cf04aa 0x2ad44da87f10396 0x33e05b83750242)) (q (w 0x2dc067825507b5 0x26d43f8806b0396 0x48455a83750e72 0xf440358360816f) (w 0x20446d40cf87b6 0xd844e5836507ae 0xdd439c89b512d6 0x2dc3068121156a))) (q (q (w 0x2abc356898e831b 0x45439341cb8c96 0x2ad406787390396 0x13c090896b136a) (w 0x2dc306806b07ae 0x1ce40c68ed306ea 0x1ce205bc3750242 0x2dc1ba81210592)) (q (w 0x3acc32385f8816f 0x35f448340cf8a2a 0x287437882df0626 0x17bc38f84c3143e) (w 0x18dc3518aaf0aa6 0x11a421980b71566 0x154a090c37508da 0x1b6416480b71816))))) (q (q (q (q (w 0x20c4db84b90242 0x136427f8d790046 0x11b422980cf090a 0xf5c1e8840108d2) (w 0x13a430680b706ea 0x8c3228d788107 0x154a090c37500f2 0xf6c2d786a31916)) (q (w 0x2dc1ba8023005e 0x154a011cd370c1a 0x2dc4b58023016a 0x183439340239a6e) (w 0x2dc01184b10aa6 0x154a011c2c90106 0xcfa017c2c9016e 0xebc08e878d022a))) (q (q (w 0x1aba08ac60d06ea 0x4545b386470f0e 0x39bc1d683cb084e 0x20c011802f0006) (w 0x1452011c60d06ea 0x1b9403680bd1126 0x18146bc88a9054a 0xdd4011800701a2)) (q (w 0x3d2011c60d016e 0x126437284871d86 0x2dc1ba80230922 0x91c00940238c1a) (w 0x24ac1b180bd00da 0x3bc35086e5090a 0x18341ba896b0922 0x114c046402f8046)))) (q (q (q (w 0x121c26a892b06c6 0x20e306837512d6 0x236009845311d1 0x169c3518ad91415) (w 0xd8442a836507a2 0x25ac0418d7901ba 0x1444280808d016e 0xdd43068023005e)) (q (w 0x20c09081428107 0xdd4011802f0a02 0xde41f340238c1a 0xc9437284d5011a) (w 0x25ac0788b311af2 0xdd401189cd0c1a 0x124423480ce805f 0xf841f3836307a2))) (q (q (w 0x2734306896b06c2 0x20e01783750046 0x236046845f0bb1 0x2f61bc86e510fd) (w 0x2f41ba808d0105 0x212041c60d0046 0x1bb4659408d85ca 0x23842f08d7d0986)) (q (w 0x234067c8d111a6 0x25cc01780b704da 0x11b421984e91daa 0x391c689858d0bb2) (w 0x183405e83ed0db2 0x124426c89cd12d6 0x20c24283750046 0x33e37e80ce81a3)))))) (q (q (q (q (q (w 0x1a9c112408d811a 0x11402780d1024a 0xfb42ec86d90e4e 0x20c4e6896b017a) (w 0x3461ba860d0046 0x21461a82e5019d 0x1c9c06883d700da 0x2dc36c858d1c8e)) (q (w 0x13a476a8973005e 0x10cc242849109b2 0x20c1f685d908da 0x8c4e6896b017a) (w 0xf5a067c3750c1a 0x6ba068c39b1af6 0x9b4046839d0976 0x1a743518ad901a2))) (q (q (w 0x33c5a085a703c6 0x13642ec843308da 0x3b541f6849109d2 0x2f40418973090a) (w 0x25ac01189cd005e 0x8e30680b706ea 0xbe243848509a9 0xac2041c2a10dd5)) (q (w 0x3a9c3f9408d81be 0x19ec35940bd8ea2 0x34606e8a5e819f 0x3765258a711581) (w 0x34dc49b80df0fe1 0x2c545f284a481df 0x147432f838d1496 0x147c32e80dc81eb)))) (q (q (q (w 0x45628f814e81bb 0x159208ec2f906f9 0x2af474c41218896 0x50e264821c824b) (w 0x1a520a7c4490a85 0x29c028418d886e 0x6be004877a814f 0x72e4f18d1d13e5)) (q (w 0x24ca11ac2c711a1 0x6c46f42478a66 0x1d64370863f11a2 0x1ca12ac59f0a0a) (w 0xb3c4f9426d8036 0x9b416ec9a1054b 0x18fa12ac2550b3e 0x932136c9970dd2))) (q (q (w 0x141413682dd0036 0x28aa12ac2550f12 0x167c47e42df8b3e 0x6c166867885cb) (w 0xcfe2cf89ae85e3 0x2342178c01b05e2 0xd864d0834f859a 0xb3c01642f185e2)) (q (w 0x25b2016c2f11342 0x167c1b2c8b715d2 0xf260d0801b06f3 0x247c4dc8d2b06c5) (w 0x14142cf863f09ba 0xf2e3bf89bc86c7 0x230426e83810ed5 0x179c16f850501d6))))) (q (q (q (q (w 0xb7a1e8c5cf075e 0xf462f383d11bd2 0x167c07583cb1465 0x1f9c5258a711a4a) (w 0xf86167833106a6 0xf821f6c9e718e9 0xb7e16782df050a 0x14143b58d6914cd)) (q (w 0xfb40f082df0f16 0x3ac1b183af06f2 0xb417c83c9059e 0x95417881190016) (w 0xb7e00d82e48233 0xb7c08c8475067d 0xb612a8323005a 0x12ca08cc33f0586))) (q (q (w 0x143407284931db6 0xb2408c42558372 0x1a4c002402d805a 0x1d645f489d08233) (w 0x23f2119c5050466 0x26bc46f830504aa 0x95447842df85f2 0x131c23a88d1060a)) (q (w 0x8cc3c4854705be 0x234212ac3af05f2 0x954136867903be 0x141411987890a8e) (w 0x77e17c802d075e 0x8ce4d082cf0c9d 0x28ac298825d0539 0x74c57585a11466)))) (q (q (q (w 0x6441b28d690dc2 0x18fc17283ed0ed6 0x3ac1b1859f09ba 0xd8a12ac5050122) (w 0x317414e425d8586 0x9545198a2b0d7a 0xf440d08aeb0b42 0xb943b58d690dc2)) (q (w 0x137431f831b06ca 0xb0c136809101d6 0x1c340ef83af04ba 0x283c28284c90016) (w 0xb411984c70b3e 0x8cc263859f135e 0x14c42e04091805a 0x1324048867883bf))) (q (q (w 0x38cc0168233098e 0x18e0d88062805b 0x192048c9030b95 0x2f8a032c07b00fa) (w 0x3a03ecce914e6 0x302c4674233898e 0x1c6c0f2834e84ab 0x8d60f2823484bb)) (q (w 0x9b638d81e506c1 0x25d216fcae50ec5 0x338c3b242e5889a 0x89e113808485e3) (w 0x212191c6e7055d 0xa8415841e383c6 0x34c416040d981b2 0x42408789ca869f))))))) (q (q (q (q (q (q (w 0xd8e58a8c2c86c3 0x4a402289ef0979 0x1b8c1574365821e 0xf26740808486f3) (w 0x205c09680250fe1 0x14b420a8ca4804b 0xf464398a71098e 0x256a034c0690109)) (q (w 0xbd21f0c0030212 0x129c60c42f59586 0x261c2b443ed8202 0x52e0a58e3287df) (w 0x4a111c2230109 0x2d1a009c50f09fe 0xe6c241815f0476 0x28cc0a78a2a8477))) (q (q (w 0x344c00189ec829f 0x17c450d439b8e16 0x66c47243f98bb6 0x67446943ff834a) (w 0xb8c193419d9d5a 0x15142a585a48803 0x102e30d80848807 0xe6a20acbe70109)) (q (w 0x15342c7439b8e1a 0x108e001895a882f 0x1aa2212c0031bf9 0x1c5c3a144378ba2) (w 0xfa638b83e888bf 0x8ca103c54b040d 0x130436242338dfe 0x11ae37988f888cf)))) (q (q (q (w 0x2a20fbc5dd03ed 0x130407c40a992d6 0x11de376896081f3 0x20aa23dc00316bd) (w 0x19a42f9448f860e 0x12862f18c12893b 0x2a5a0b7c6ef02dd 0x147401444a78c52)) (q (w 0x5e26080168053 0x90207ac70901e9 0x65c14e42418006 0xa7637d8722832f) (w 0x6a202cc5e700b1 0x1c143e941a98db6 0x62e381818a8963 0x2f21c8c7050721))) (q (q (w 0x1bcc24540bd8ea6 0x12ce30c80848917 0x212147c28f0109 0x184c04241dd83ba) (w 0x12ee30e8084896b 0x21226ac60f0109 0x180c04244e58bfa 0x1436304808489cf)) (q (w 0x212149c2930109 0xa1c04242898512 0x86610c8084850f 0x21210bc2170109) (w 0x1fc042407b80f6 0x206040808480ff 0x21203ac0750109 0x1b4042407180e2))))) (q (q (q (q (w 0x7860f0808480db 0x2120ffc1ff0109 0x80c04242018402 0x1e603c80848407) (w 0x21210dc21b0109 0x8840424215842a 0x87e10f80848443 0x822042c2250109)) (q (w 0x8340f84209841a 0x836106862083e3 0xf4200ac6f30029 0xb243b342258dfe) (w 0x269405b899e87a3 0x14462598e2a8a1f 0x3232299c30d1d05 0x12cc394453d8966))) (q (q (w 0xd0433f82408a8f 0x279473589908483 0x267a076c0ed03ce 0x26b44d889a11652) (w 0x153600189a683cf 0x154e14782890471 0x159644d884d0315 0x216458a8a710315)) (q (w 0x10741de80ab1b8a 0xe1c225856516f6 0x10e429240ab8cbe 0x70600381c08317) (w 0xe1e040840b07b1 0x262123c539048d 0x197c0c64037806e 0x10764f38496831b)))) (q (q (q (w 0x1fc221cc01b11c1 0x1d4401452580d2 0x163e27d85a48b13 0x380a269c4d3133d) (w 0x140409e45a1947a 0x4f62f585a118e2 0x136a280c10b0b69 0xad44fc816718ee)) (q (w 0x1d40f084b5025a 0x28141618c8d0596 0x376c5e68d6f115e 0x107c21484270f7a) (w 0x152c2568cd31c8e 0x268c00189fb0e1e 0x27e41b384da82cf 0x32340f084b5006a))) (q (q (w 0x4b40db82c3115e 0x1ef4070808f00ea 0xc4fd8943021e 0xb0c32840359346) (w 0x12f41d580690252 0x1c3c4968a05006a 0x275c0b38dc91346 0x268c165800307d2)) (q (w 0xd44878a00806b 0xd64a08a030906 0x1682047c4b51919 0x2bea070c48319aa) (w 0x218c25e8dc9161a 0x120c66a80e10f7a 0xd4501870f1286 0x12ec64640359282)))))) (q (q (q (q (q (w 0x59e17089a281c3 0x268c214c2cd11a5 0x1c9a01ac0350b4f 0x60c50145ad8976) (w 0x59c25d45af9282 0x234c26489d70b5e 0x2504501803513d2 0x1c9c16584ba82cf)) (q (w 0x250450189a30e1e 0x6dc03d812c8b5f 0x280410684db115e 0x27e407289a3121e) (w 0x275c00189fb165a 0x250450181670b5e 0x1ec012821e89b7 0x7d44578275036e))) (q (q (w 0x216c45a894f0d36 0x28041be8639108e 0xc4fd84b3091e 0x16d62e780e51346) (w 0x121c2da890f0419 0xd9c1db84950dd2 0x2cb407289f909b6 0x275c001803513d2)) (q (w 0x250450181670b5e 0x123c37489c2806b 0xb2c25a416785f2 0x250450189a3006a) (w 0x2504501870f0e4e 0x136e25a8182806b 0xb922d7c2cf1405 0x11c41be88af10b6)))) (q (q (q (w 0x16d6500863901d6 0x27e44eb830d0586 0x12d425d84b3165a 0xd447985af0306) (w 0x275a2ddc915131a 0x16c44b885df016e 0x27e42e88a008b7b 0x16f450184db1ace)) (q (w 0x16ee4c685bb0b9e 0xe761ce82030aa9 0x16ec4fd80030b5d 0x16f613a821e8b77) (w 0x280c2e0c4bb0305 0xb0c07545d9859e 0x120c1f48b730bbf 0x6fa2f0c92d0006))) (q (q (w 0x17be094812700f6 0x17ce0b882c301d6 0x13bc27b827b1b41 0xd4c21b8e090652) (w 0x211c15787df0916 0xf141be86e90fd2 0xcc41618c6f01d6 0xc342c5819102e2)) (q (w 0x28042f089e90be6 0x173c25989f9165a 0x60c25a892d13f6 0x27f44dd8a030006) (w 0xb3c0b8c5d911e6 0xd601a898d0b76 0x89a0c1c4b31acd 0xd44d145bb8526))))) (q (q (q (q (w 0x71a01ac9a30852 0x1844605845d0db2 0xdfc5ee445d86ea 0x124c59b82ae8bb3) (w 0xe3c1db86948bc3 0x18e42ea883b10b2 0x17ce5df812c876f 0x56a2fcc37f0ecd)) (q (w 0xd450389a30666 0x17ca0adc00313f6 0x151a2f9cdc30362 0xed40ca45478f0e) (w 0x1bcc45086390766 0x12d44eb89f90b16 0x19743c987290976 0x1d0400189fb0d1e))) (q (q (w 0x17ee4d18035140e 0x17f60fa82750109 0x2452301c1e30391 0xe240ef45f38be6) (w 0x181616189a283bf 0x78415a41eb83d6 0x1ef40f5460981ce 0x370c48a81df13d2)) (q (w 0xb2c04d86090fe2 0x19745bc88af0c0a 0x176c4d18035140e 0x2504501800313f6) (w 0x7d41a78c6883d7 0x784158821f0532 0xd3e07b87bd01ce 0xaac3f881ff043d)))) (q (q (q (w 0xf841a7812901ce 0xd3e501800313f6 0xd3c4f481df0be5 0x22bc0f587f3050e) (w 0x1974381894316f2 0xd45038333075e 0x181416585fb140a 0xc4fd85db1346)) (q (w 0x215a0efc9411406 0xed435e8733035a 0x30b40e882a30766 0x2c5453881411c12) (w 0x162c19981df10b2 0x19744d187031376 0x27ec2ed8035140e 0x5064a08a030006))) (q (q (w 0xb2c0efc4b50c05 0x268c302814113f2 0x1e4a0a0c9411406 0x1b6c36e8729013a) (w 0x275c16585ad0976 0x268c01a868f0282 0x27630289411406 0x1bcc62f85011229)) (q (w 0x123c09489f909d2 0x3ac05b81c10c7e 0xc4d18035140e 0x1b7436d8547140a) (w 0x12cc64689e90e4e 0x280c302809d1402 0x5064d182cb1282 0x180c0e481e10789)))))))) (q (q (q (q (q (q (q (w 0x12cc39386db0282 0x250450189a30596 0x27604e8a010c0a 0xe0c28b8e8d0b95) (w 0x5063898c051252 0x169a0f5c7930e51 0x120c6dc409d813a 0x1160228c048547)) (q (w 0x2732146c0270519 0xa344348bbf05b2 0xb664d18bdd013a 0xb62020c0410089) (w 0x4442118c05078e 0xa34389804110d2 0x3146d94045813a 0x120c5ee8d93016a))) (q (q (w 0xf1c60240c58e26 0x169a088c7130846 0x11406281110f7a 0x1c4c146804110d2) (w 0x11604e80351286 0x114062c9411405 0xa840f182b0808b 0x1324469411190d6)) (q (w 0x27403f807b13ae 0xb664c6804513d2 0x1d44348bbf0671 0x263404e80690102) (w 0x11721a7c5910b4e 0x280c4eb82c30046 0x250c46984cb0992 0x1d0402289e91346)))) (q (q (q (w 0x180a1d9c34f13f2 0x20405d84b50586 0x2741a789f90766 0x268c4c6804513d2) (w 0x19740ad8dfe869f 0x20450089d70bb6 0x268c01a8a070a8e 0xb64457898d013a)) (q (w 0x6c501800313f6 0x1ca201ac04513d2 0xb0c4e989b90ea2 0x1b403c84bb10d2) (w 0xd446984c913ae 0xd3c502801b1406 0x1144f4809d1346 0x29e46914035931a))) (q (q (w 0x16d41be8c6f1036 0x2cb439382c302ce 0x268c24d80350e1e 0xc4fd85d50b22) (w 0x27634780f713ae 0x208444c84ab03a1 0x1ac432e884d1096 0x56e1c48035140e)) (q (w 0x39408581711229 0x1c6c0ad809d177e 0x27ec2c589d71346 0xea04ec0f70006) (w 0x240038d010586 0x1b6c2ef8d23092a 0x27450084b30e4e 0x1fc2004c5911346))))) (q (q (q (q (w 0x2766918069090e 0x27e400485890252 0x2630280eb03be 0x88a0adc0750259) (w 0x89a0b3c2271cf6 0x126c0e04171851e 0x2425d80810006 0xa3e05b800883a3)) (q (w 0x281448a86f318bd 0xbe427487511a6a 0x3ac4cb863f0252 0x1b743878a070586) (w 0xa3c4fc87270db6 0x12ec39480811346 0x2634004c00903a2 0x1fc2147c0c503a3))) (q (q (w 0x1a403a821b01b2 0xb6614784288437 0x1cea038c0710b75 0x19c41ce434f883e) (w 0x774113439d8816 0x10e0ff80430472 0x4de33b81370d6d 0xece28484fd0b49)) (q (w 0x154a1dac5391931 0xf1e35786b502f2 0x107e304809b1049 0x1c5c29d886706ad) (w 0xfd45b885c486af 0x109c1ab43f58ce2 0x14ec2418e2f0eea 0x124c179858e8847)))) (q (q (q (w 0x10c11044cb92ce 0x13ec29a85848087 0x142622b85a489fb 0x29944e78af10b49) (w 0x160c27d84508b0b 0x14d42d245878b0e 0x161e3e585870a7e 0x1a42c4c0750fe1)) (q (w 0x169e14789e88b1f 0x1f922daceaf07b9 0x27943b7423d847a 0x17160ee80e28b77) (w 0xa240218589044d 0x135432880e30632 0x2642021c1e301b2 0x15c62443198b8a))) (q (q (w 0xf040a480548b8b 0xe2422480f50e96 0xa1474840559496 0x5c60ee81708bbf) (w 0x2041bbc1b906ed 0x88c02781668be7 0x180e2d388d28bf7 0x31c41038b090b49)) (q (w 0x81e1cc850d0102 0xfd42e184630b49 0x1e1429d8e0f0dbe 0x41c2c7435986b2) (w 0xa7c1564107825a 0x1b403c87f0855b 0xe6638a8d2e80f3 0x139c14482010109)))))) (q (q (q (q (q (w 0x666290819887eb 0xd04050828704e5 0x1502050c67f0402 0x58c3b742738812) (w 0x58e371829f08f6 0x23fa180c30119d5 0xd74075875106ca 0x1c6c3cb82c906cb)) (q (w 0x34042dd44098e2e 0x16947178e47084e 0x3ac20381110806 0x1024164876706ba) (w 0x1026241871707d2 0x57c201823b1c5d 0xf420afc96b0e2e 0x1e5c22f85a506e2))) (q (q (w 0x1c6c20485eb02be 0x8ec76e84010477 0x1fc403683d28477 0x2734463835f15f6) (w 0x25ac24189370922 0x16921afc5a506e2 0x106c1e6827109fe 0xa3409643d18e2e)) (q (w 0x145447f87f102d2 0xfa47238111080e 0x1c5c3b3835d01d6 0xb6c19383d38906) (w 0xb6e11d800b07a2 0xf4446482c907a5 0xb5416d823b0016 0x1fc42fc89a48017)))) (q (q (q (w 0x232443a897d06aa 0x1c04167871d135a 0x2f7437684e906ce 0xb244a9843f0926) (w 0x219c71784271602 0x120c38b823b06ae 0x20a11dc2d5159a 0x3bc57d873d1a9e)) (q (w 0x20e164893706be 0x17ac0af8e47096e 0x120c38b823b001a 0x134c4d640ef92d6) (w 0xf4c1b28b508477 0x11426884cd119e 0x12dc72383ab084e 0x59a022c7170906))) (q (q (w 0x34041f285f90c3e 0x8ea16dc3550fe2 0x125402282db0802 0x391c38d82c912ce) (w 0x1c5c24180ef096e 0x57c041404592d6 0x12dc022800d0bd6 0x25ac24187171c8e)) (q (w 0x38ec3d38de4808b 0x12fa041c4830152 0x29b4054816303c2 0xc9c04187970e2e) (w 0x20e16480450e36 0x20a054c4f516dd 0x2b7c265408385aa 0x120c38b88671c5e))))) (q (q (q (q (w 0x114164808312d6 0x2bec5868b46808b 0x25ac2f585a1027a 0xa842468b728107) (w 0x2bec4b38083129a 0x24dc72384b71a9e 0xf4424187170046 0x114164800b12d6)) (q (w 0x1c40df812c8017 0x1fc4680832500ea 0x38ec17981110b4a 0x120c1d2876701d6) (w 0x33c4022832709ce 0x2e164800b05aa 0x2c16a8a6d064d 0x1354195840c8017))) (q (q (w 0x1cfc2a98137069e 0x19dc498817d0ede 0xf4424183570846 0x1c5c7178419001a) (w 0x1c64b587850b0a 0x1c44b584e706b1 0x2e16980450016 0xbca022c0e90fe1)) (q (w 0x252c038c48301d6 0x152c2a285a50592 0x139c6b6400b8016 0x102c04086408107) (w 0x4de1838bd281df 0xffc47581931215 0x57e29185fe827b 0x148c21a86670a85)))) (q (q (q (w 0x64e03f889e82c7 0x1c5c138841b0abd 0x13942d4427192d6 0xb6e48088e285a7) (w 0x1692133c2670411 0x373a179c45908ca 0x36c3f885770b1e 0xfac57e8de50e4a)) (q (w 0xc1e4b587130906 0x19c2c18463048d 0xed42d240678f16 0xcae3c58441036a) (w 0x36f21aac2c71191 0x197416f4357850e 0x12ec39442df8e06 0xd7e4b583ea86b3))) (q (q (w 0x9d445b807b0109 0x1d41b043ab83ea 0x18f40558000876b 0x370c0ca8141114e) (w 0x1fc4224865d021a 0x30c455589ad0452 0xd9c1c080db133e 0x2bd449685470a2e)) (q (w 0x364c57e8de50b5a 0x13d44d8848307d6 0x16c27484f309da 0x268c4d487130006) (w 0x23c4d2858b0dee 0xb0c26b8ed30a9a 0x5dc47540ab92d6 0x135c16184e90156))))))) (q (q (q (q (w 0x13a418340ab858a 0x135c76980ab007e 0xf3468d82708157 0x65649385a482ef) (w 0xc7a11cc96b0471 0x25ac3f9427192d6 0xf364b58886863f 0x22421e8c96b07cd)) (q (w 0x25ac4a643d392d6 0xfae4b58bfc87cf 0x2622203c96b1301 0x25ac071440992d6) (w 0xc764b5831c81c7 0x2d2102c96b0409 0x25ac62940b592d6 0x69e4b581a68833))) (q (q (w 0xa42211c96b0c0d 0x25ac40e429192d6 0x11664b58b548883 0x2bea05ec96b0179) (w 0x25ac2a8445f92d6 0x10e4b5804288cb 0x117218cc96b0631 0x25ac2a9445d92d6)) (q (w 0xf1e4b583c6891b 0x492076c96b01d9 0x163a092c19b0a4e 0x35e095812701ae) (w 0xe1a25bc5171575 0x28221c9c4530726 0x3612265c5db0bce 0x1e0c32e87030762)))) (q (q (w 0x26cc4d383b18c72 0x1692265c4cb134a 0xb0c2a644d18a06 0x63c55d85648a07) (w 0x148e602812b0706 0x242c42588991289 0x24a41c1810d0b96 0x151632e87131c5e)) (w 0x434485813d1ac9 0x26942a285170a46 0x1124161865d0e26 0xa47))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,314468809833471633322033012780),(1,2040039),(2,3992298951315386838975489700960858755685351440),(4,9187487439142970384424),(5,17114521721),(6,15101255881),(7,13872496543862459400265),(8,279805582297442755326731616278),(9,139103053660295),(10,4649875533854591027643909671721600993779318813),(11,31133566534276588088115231),(12,120960373202996),(13,16979533911),(15,107598678076773038303551493),(17,16175112393),(18,743181909715222674),(20,31435650370187261385113608),(22,1139536065151549513),(23,14161658060),(24,8191322751509583790132),(26,15033172057),(27,9961593105865477586959),(28,309520676712101926535529283616),(29,135800693096500),(30,38387564200851428121821215),(31,1843241),(32,135254359744647),(33,8892362054164602585128),(34,84122639941766),(42,169917429943417796228101570546703082675157209829480011864501403673),(44,2535581005434330242940914612355140),(45,67),(47,63140905975324750946952262498361131036),(49,4868332962466785702914012541493383),(50,9335079406134445023319),(51,626472622171562600512659652728),(52,84121834545192),(54,110510113611816),(55,15385147571205036466236),(56,118211258556468),(57,16643981337),(58,84121834528808),(59,138548733771828),(60,110510717607976),(61,84122371432488),(62,314474553079768619039928582175),(63,110510650499112),(64,110511187370024),(65,77077913394052657503928360),(66,1044931881714384936),(67,126035128835749417312296977),(68,1787976885251268612),(69,1022576859644949537476464681022),(70,97867541930036),(71,136904567349288),(72,38387896287281850947977286),(77,103364361871412),(78,68916151104795462822035496),(79,4422080338314117699579800034803847),(80,9408879905323732836392),(83,62569216823395208158838919),(84,871547570758171720647228760089),(85,118205553811509),(86,7416329789343385321605),(89,127008492937414),(90,1121518367435563140),(91,15369576601),(92,9445881516150522241184),(93,1117015866312695895),(94,626470506219318860588716105780),(95,373894466150341238346555777106),(97,309519166034501308107826266180),(98,16644833376),(99,7933005263191407755399),(100,17047003262),(101,5192928279894472839715865408880791),(102,77380661380308926490812592),(103,72846488539933675336630447),(104,125907571548307),(105,968358592548855860),(107,720662262310944808),(108,90170222338100),(110,1022576860013924956295171596310),(111,10000425012),(112,136903627710504),(113,783716505653289012),(115,84122639835188),(117,10268876852),(118,631423776611140964169152503860),(119,1085480223628271656),(120,10537312308),(121,10000310324),(122,1022572628441514911766288195663),(124,12986944724889437282336),(125,14093884498192760496193),(130,106389051208817216156344337),(131,5903674260050582601768),(136,900801299199983656),(138,172884214037704915515739414656665107464221),(140,267918647371179167978957745414941546103819888733913104),(142,126037490230686425585352805),(143,689133765310586932),(144,106389051217824415411085329),(146,314470925933356882029489692703),(151,68916188110876350577016884),(152,8560329695528098078856),(155,85770296074293),(156,77380661420849020725223623),(157,67797767473017683897890856354648948765),(158,86871888371745),(159,76169300279688057769386131),(160,616559124861518904612765868094),(161,38387564200847579160322073),(162,2576175538225075449395465035399212),(163,995397782834741403),(164,14020088513050675093573),(165,136904297742360),(167,345768095727618255005717143322211633315872),(169,314474553079768619037713752093),(172,9372081033455855206615),(173,720660062952005672),(175,314470925711955414151191838752),(176,139102315061401),(177,314467903397406377028096606240),(178,1022576860013924958494261960766),(179,8560325168284608544808),(181,14093884491596093415511),(182,13872496543863264813144),(183,1032480380771010924905849700397),(184,8892375573758436868136),(187,9408979024653212901496),(188,9150634525732254580777),(189,8560329696078257004680),(193,140204444622888),(194,139102650605721),(195,968387732828315801),(196,108206203191135883687157858),(197,106389641527147772424486943),(198,111225344855152483705151561),(201,7416275740093831118864),(202,9076766471448373223574),(203,96718751551107552250159121),(204,106389641527145573938094097),(206,1008892088639037473),(211,950370032562618505),(212,6937215505807778477748506111696966),(214,279807395833728110513388732462),(215,86871620378757),(218,1153060607929049303),(222,1153058404811571252),(224,8560325195776761331845),(225,716156463324733575),(226,210015244501051),(227,76171182117838041390915780),(228,1121523861571182644),(229,6937198167393267421107041015103510),(230,124826203092717423957786683),(231,900803494868099159),(232,1121519462786007127),(234,107598678045244540498288645),(235,17614319690372888063741565640496234533),(236,2576175538829649066693219569958965),(237,10773132750418941878276),(238,95118829191208),(239,1121522211564716072),(240,90718635196456),(241,125905154768936),(242,117658012811350),(243,9187037056639573753920),(244,8892375604550803234868),(245,9372081033455855272160),(246,125905155432500),(247,38388006967746293205024828),(248,1026915284114505769),(249,1026915284114505781),(251,108203214796074095909134377),(255,96218475716648),(256,127005338427432),(257,127004801294376),(258,9445818460806795747517),(259,9408879927316784029736),(260,126455515504681),(261,126455515504777),(262,8855486620552901754921),(263,9482639885309171630216),(264,1108007568822427783),(265,487305287043602413890328299680920874065986),(266,91820295004200),(267,97317853143080),(268,128104984256552),(269,1049422835011190824),(270,38387564200847579227545673),(271,792724804889280552),(272,1044931881714614312),(273,1044926384022028328),(274,513182366088770383983095915480476465832006),(275,1044931881580167208),(276,1144037465621373086),(279,135802303840308),(280,17046683673),(281,1693419987123494985),(282,117655797940277),(283,12618144956902162350105),(284,12483674284),(285,1080973869852598336),(286,13577312602188096708653),(287,9408924968812025708745),(288,77077876478042664596791455),(291,9150598493086072537208),(292,1153060604707446836),(294,16644243576),(295,1153058407227531316),(296,140204444664049),(298,9187586560119972364312),(300,13577312602188096593959),(301,86441664311034065799340054),(302,136903559659585),(307,126455716831273),(308,70125999554378543873982599),(310,16711860310),(311,1139542110049198132),(312,103915527053364),(313,1135039063399112893),(318,111225344864161882049978385),(319,131951059410985),(320,77682855991273379860316361),(321,38387896215218208723165213),(323,97318524297256),(324,132503030849576),(325,3969998171224803875597914686913573309043097604),(326,14429528197),(327,123155570753623),(328,132503634845841),(329,132503030603816),(330,3969998171224803875597914797594037751300481028),(331,9445746397716005118153),(334,7646782895130054720405976321114141),(335,12550823988),(336,12013690932),(337,9076834030390317596806),(338,136353803845697),(340,98417364869172),(341,103914923008052),(342,103366643712052),(343,103366039601204),(344,97867541938228),(345,846774597487591476),(346,103365100077108),(349,54504919637412299927881261193687015494),(361,8707903660214080274472),(364,123151745474625),(365,1143996227424321560),(366,16644751446),(367,314473646385435442613838282814),(370,111225344855152481691770897),(372,968384431541919796),(373,63140865388218693927560816063139905564),(374,13872496543862459400233),(376,2576168112700127722386565512773654),(377,123709689569425),(378,136905708085301),(381,14905446628856040898589),(382,15089999660526313381934),(384,14020088509750529450037),(387,9187491979584223780904),(388,129661463572743782413180940),(389,9150598493086475280504),(392,5866771763054439981108),(395,1153060608935755995),(396,77075441183528923494252584),(397,139100906020916),(398,8117472703928905965716),(399,139100905914420),(400,139100905906228),(401,124807187431476),(402,14698127508),(403,10201538584),(405,9335137992517187502295),(407,14020088505353087230043),(410,7708187196958725059795520710180941),(412,1026930676136566916),(415,139103321391168),(418,76774980683611986398986382),(419,17047216286),(420,17114800353),(421,103364831682612),(423,9445818463005751959728),(424,7464501199077871275960355097788520),(426,10201071669),(427,52896408282395678191190056),(428,140754200109096),(429,123625283051928999770120196),(430,120960708714548),(431,136904097628375),(432,9150553418602596302968),(433,124825944815775247061606473),(434,9482765999846794141748),(438,1121520015696404552),(439,108202919607636519708975187),(441,14362550358),(443,1013396238089912372),(444,138001326964788),(446,126035977494082992298827836),(448,1026932878649892996),(451,8892267502764704342056),(453,84672462872628),(455,13134644792563942072388),(456,38387453493360439626801177),(457,8892299031260832145448),(460,77380661366798129219485894),(461,1753207),(462,9408924972109150609448),(464,999917328669024391),(466,1040449725516685447),(467,1035953266741813312),(468,963883583378350214),(469,614088382828330410293225381904),(470,1035945575865442438),(472,2576175539736601690325922993635401),(473,139103322218702),(474,74961333605192469249458216),(475,1020100375472475916927584903241),(477,14698111124),(481,2109610787560398836092709978243080),(482,8412661163494734856244),(483,42540326499458052276906483848052277434),(484,136905708314664),(485,9408979020254294057108),(486,1139534414272954502),(488,113809252466820),(489,97868213100596),(490,124826276771591933837950998),(494,15053020595190753755202),(496,1121514518138265747),(497,112713432015001),(498,84121834528820),(499,990907380098187316),(500,1148544363515273416),(501,77077544414117043620905126),(502,38388006882169653008318495),(503,309517654397566402960028041248),(504,2150175606465101724096830399414301),(506,1085494515534463016),(507,905311496703254663),(508,1117019159009239113),(510,5192920853160968408155732638793927),(511,711654509541597217),(512,10201538625),(513,140202699579596),(514,1135024762164027444),(515,77078356138423477672861748),(516,77078356138423473579130932),(517,132506789158952),(518,1135037413527888044),(519,1026930674324283456),(521,16643334169),(522,1139547611433148456),(523,118211392823431),(524,140200551743647),(525,140204713058509),(526,990899681168097332),(527,6936664896129353547816),(529,113809722351750),(530,1121518367436030152),(532,123155503644737),(533,314474552489441284032781615133),(535,609136323133350497794323972231),(539,13208377720165559361615),(540,684615321202122776),(543,81922609283096),(544,990876039654703156),(547,111225344864161882050240529),(552,123709689569481),(556,15100780697),(558,9298280541413594177588),(559,968384434159108228),(562,9445881516149313994911),(563,3579060206902842753046),(565,14020088513049668362285),(568,716156463324733492),(569,38388006967745193089622047),(570,139102583201856),(571,38388007003778938716274776),(572,4219246330294658315468693994274948),(573,77078319285472674971369662),(576,262469585527588075255755751428),(580,125354526933057),(581,440751388853116100960460701748),(582,132503634845736),(583,801724854700613693),(590,4686022491058282995759),(592,124825391341390493196558377),(595,277332120254960645426268094510),(597,12618126937555850543126),(598,1148536116574019782),(600,314466089824209518744547098646),(601,136905372803112),(602,136904835899432),(603,15828310771292187525152),(604,122060220711062),(605,136904835670056),(607,97867541979188),(613,5152301560658979489141031126507584),(616,123709890969806),(617,900786453511610432),(618,132506789388328),(619,1245237),(621,140204444524584),(622,14765039668),(623,1022576860013929463193937829926),(624,12987503211926369583192),(625,1112516666678911140),(626,128108608659496),(627,132506789404712),(636,1080989263015518272),(638,9445881507354026573984),(640,87421443301508),(641,16710942773),(644,1085491219885859020),(645,1139547610292166804),(646,128108608430120),(647,84119351001152),(648,136905372737576),(649,10200883224),(653,106390158035981287140098077),(657,186344749535916587065780569342029223448023288628453429),(658,689131016531509288),(665,314474553190431071833931915293),(670,136905372655656),(672,1135039063399170237),(673,314470019017617729175188652064),(675,139104932995112),(678,16710942784),(682,1071984270166769830),(683,314471832996706020120186093616),(684,140204444623077),(685,812120101569158100485778120709),(687,9408956492909435781240),(690,129359748680723983330164806),(697,309520072249205631669158510624),(700,314474553079777631738687561757),(707,1153061707440529568),(708,689131016531525672),(711,84122438541352),(716,107598714970261185723138084),(717,103365100068916),(719,16980582625),(721,106390084249003342296588320),(722,14631420108),(723,123159664861280),(726,136905708085288),(727,136354475016257),(729,111225344864158031679070225),(730,2292174755704676234238833057022001),(731,1139543211977056444),(732,26125523834744543262775689672621798926481331822614),(734,747687707224186920),(735,309521584181288440345229762577),(736,140204444295208),(738,812122821762932697843544236037),(739,1612349146651205673),(740,309519165702428382435561971741),(741,13208440776058035019846),(742,314474552489441279634735104029),(745,140202430685341),(748,125908510998661),(751,111225344864159682557124625),(752,940897905030126268668122660916),(757,140202162643145),(759,67705675772192190578720808),(761,8301940143016330559528),(762,309521886338924840862033125405),(763,1108003719121936531),(764,1031442522436575284),(765,8560325187527941095464),(766,1044909883629305895),(768,9076883578784056991945),(769,123159664394264),(770,15033172021),(772,846760851511083048),(786,14093884498193834369118),(789,114861087508177387602190381),(790,1143996227424518168),(791,1148555904158957620),(792,812120101569198641129231818822),(793,1116976830227726456),(794,37782510954694210417598493),(799,120960373170228),(800,1085495067304075400),(801,107599010100150317097787465),(808,86321931657268),(809,1022571721747150195846537592895),(810,13208364209366677250121),(812,1135037413527748780),(817,172884213733441533455185046529712706650141),(821,1117016417478754424),(822,130306893521044),(823,13503584176538181550126),(836,1080995317645164718),(838,9482765972355580854324),(844,1013394038731186312),(853,15301812324),(860,33854018585804027250196524),(861,314468205850267250514920595478),(863,38387564200851427920715814),(865,20771540433842114733034686190803197974),(867,12617996333166656643094),(870,3547457),(873,130870389230212331186946065),(904,309520072655047512089650978896),(919,434201),(922,16979828788),(924,115461875507252),(932,1711436585126035516),(933,812122821726039217393512292420),(934,292183169080179185646930468886),(938,3002106142924628551719135365234740),(939,138551150108828),(942,76473708756679523212951740),(944,933445177517486532621052477519),(947,118210654576692),(948,38387564200851427920691238),(949,139103322013844),(955,7896012694752540540980),(961,14020097521898996146268),(972,1751936540138848260),(974,1751958533056086060),(975,1787965337157812228),(976,8855464086055177527368),(977,1823994134176776196),(978,1842008532686258180),(979,16980353230),(980,314474553264303625318252920892),(981,3547445),(982,124826092412252981700476978),(984,13758783636),(985,9998612718994336612418),(986,3350799),(987,3547409),(989,1010196854899879905402200621122),(992,129660762420795607546544150),(993,3547423),(996,3350821),(998,262473514794756239832709087236),(999,14499618272979467206722),(1002,1842030525603495980),(1004,2109610786955935926285395390889992),(1005,240186967199489087705408913439),(1007,97868145918004),(1008,314474552120375782775898505247),(1009,136904097587335),(1015,9298019298545446846516),(1016,9798992004),(1018,11990861078954968186946),(1019,1139547061273624663),(1024,3481929),(1026,122060220711091),(1028,14610298737421724516418),(1029,124805576818740),(1030,262470492037476332793191841836),(1031,126035128804232467466305562),(1032,13208332683068834390057),(1033,127243944051482240049889330),(1034,129359564235807841105625138),(1035,87971199090823),(1036,2924887),(1040,3514711),(1043,87971467567240),(1044,111225344864159682825822285),(1050,3514721),(1054,3416421),(1056,3481957),(1058,1148557009375043636),(1060,3449191),(1061,3481959),(1063,314474552969101674194794111049),(1065,107602515179684354985713700),(1070,13422362677),(1071,103366958029718377263194185),(1072,37783396443447944108728380),(1074,1108003719927357575),(1077,125357748543540),(1078,38388006967746293205008422),(1079,4685981958111478079561),(1080,314466089676631058707153936406),(1083,138555176222816),(1084,36574286151890077655572502),(1087,115462210887732),(1088,103367843513966311968006217),(1090,106389641527148872808988745),(1106,123708817088660),(1113,9298019304594774147228),(1114,13208332683068834390054),(1117,1013422629590343732),(1120,9335137996365679403184),(1121,139650795839639),(1122,16912449561),(1123,14832746653),(1126,38388006967746293205286972),(1132,120960708747316),(1139,5192893617573409702023919610232966),(1142,38388006967745193223880735),(1151,968377283910877236),(1155,2535588435190149223542019976560672),(1156,1080932088410931287),(1158,887312490618208308),(1159,17114800369),(1165,14020088509751603241019),(1168,1139534415212519476),(1172,136904097587350),(1174,17114833145),(1175,115457101809206639527968799),(1178,1013428127551135879),(1179,118210989957172),(1180,135802303709236),(1181,16912679036),(1182,1148554808607236246),(1186,1720444884026662943),(1187,138555177050236),(1188,13208440776058035019817),(1189,1245305),(1191,111225787599526599590420497),(1192,720660062750679092),(1193,138546787024920),(1194,16712081633),(1195,14020088501504192159789),(1198,1080947480969355305),(1199,77078319244940828349309135),(1201,314474552489441284032781590545),(1204,126035128889807458127020068),(1207,77380661434346622581719092),(1211,335897),(1213,8412661166796424061076),(1214,126035128889807458127282244),(1215,1135037413527748797),(1218,571997215223580456966013124756),(1221,968358042658816132),(1225,1139500876215558196),(1226,7416311780993061617716),(1227,103366039642164),(1230,123709756219444),(1237,9408924972109151125670),(1244,14765154356),(1247,408555275982403930960687833136),(1248,14020097521897922011165),(1249,8597128604234179313716),(1250,990907379897016372),(1251,1139547611433148617),(1257,12617670708),(1263,17046683701),(1266,137999716352052),(1267,116009483796532),(1288,136904298406012),(1289,279805582297411222430007156758),(1291,136354743484481),(1298,111225344855152483302187025),(1308,1008923972396064832),(1309,103366958043227526810714191),(1317,3383639),(1319,1720444885033295903),(1320,3416445),(1323,309521885785522518650746675232),(1324,1071984270166614182),(1325,14093884498193834369086),(1328,87971199107219),(1331,1153060608667254932),(1334,140202162249881),(1336,3383679),(1337,3137917),(1338,106389051190802268360810527),(1339,1139547611096154164),(1346,871543943390394558302225358921),(1348,2924897),(1352,2535581005434108737882547498123296),(1353,1157562001888608320),(1358,3137889),(1359,2576168111189302646921681460396064),(1361,8412697197792869286036),(1362,140204713124072),(1364,64987179143083960426365063),(1365,1157494381789249600),(1366,2941271),(1368,1049404690586402856),(1370,115462211051653),(1372,1967626490880917485956264448360480),(1378,123709152665801),(1379,1049454175321366676),(1382,1080990367828877417),(1383,1720444884831944769),(1384,2576145825245948775514051426123793),(1392,136905774579798),(1395,3023207),(1396,1116976830227611700),(1400,1153054010859167904),(1401,1080948033208582196),(1402,17181909207),(1406,14765711508),(1411,108312164221061),(1418,3383655),(1424,38388006967746293205024816),(1426,8560226109435851899015),(1432,112713432014996),(1433,84122571907081),(1441,3449175),(1444,3449161),(1446,2109610786955935926285395525107720),(1453,2535603292888472287334577115463712),(1459,1135030266232430748),(1461,2576175539736011340464121482543136),(1462,2393564522011669832017055712854048),(1465,9298167939327006572692),(1469,3514697),(1470,106389641527148872540364817),(1474,3547447),(1478,812122821762973238486863757380),(1479,9408965512754617892927),(1480,107598936367221066481573956),(1482,3481969),(1483,3023201),(1485,7748321630426986422324),(1487,1080990367828746281),(1492,900799097895395409),(1493,85768416796697),(1497,38388006981251043833643039),(1498,240188780625143531241661005846),(1502,9408947493956987871391),(1506,309521885637935051961304080413),(1508,314474553264218049226603929629),(1509,279805582297442758076450619465),(1512,96718234826099057001496593),(1514,103367696007569365969592390),(1517,3002106140506260349597222644973585),(1521,14093884498192089227295),(1525,72845455265533977341075592),(1527,2150128559605231334346751075393563),(1528,3137893),(1529,517497323985521333182413652016),(1532,9408924972660920205478),(1533,8265145769249180598430),(1535,3121509),(1547,900782054391291968),(1548,1720444885033213983),(1552,287236245327382478658266857508),(1553,87971199107205),(1560,1080990367828746304),(1564,38388007003775639510253630),(1567,8855401035659521876039),(1569,77380661366797577248817318),(1570,29319845722928921511714845),(1571,10201071657),(1580,1080950779504418839),(1581,886400735498763035596462563366),(1583,314474553190408551085539557407),(1585,2535581005434293326934769056317472),(1587,16643981353),(1589,2031657),(1591,117658348609669),(1600,5866753748655930482824),(1601,255046176938117856474140295190),(1602,9298194926832661831741),(1606,16712007895),(1611,138553766912117),(1613,136354877857879),(1615,108202919607636519910301769),(1616,900806791725064255),(1622,812122821762973238486863740936),(1624,9445881522749001416894),(1626,14093884494344469831742),(1627,123314603042287727034376258),(1630,14093884498192559169598),(1631,1117018059497611305),(1636,103366958002694580072947734),(1637,13134590742770001485897),(1641,1108003719927685270),(1652,14020097521898996146236),(1660,107598678076773038438522948),(1663,4665484109443757495728421985124487),(1664,108312969494662),(1665,9150233644883486449693),(1667,9408965504507206557855),(1671,1044945627757215825),(1672,37887338706750910092812403509086060576),(1673,16644751479),(1674,74357719596934553157623974),(1677,1139547059999326328),(1679,556749474090244277097970156648469169831942),(1680,9150670547930928717944),(1681,1026936177184374916),(1684,107598678058758090038738980),(1686,38388007003775639107592223),(1692,111225787599528250737033264),(1695,279807093712985204193801805841),(1698,2292179711696774801765023678332960),(1702,8560293666731079549064),(1703,15436906723),(1708,12987449133546267705376),(1715,140204444623080),(1716,1067478469435760772),(1717,7010555477762455486575),(1727,111225861386506744799698991),(1729,110511657263237),(1731,3969690555134157295794631275832246199942234148),(1732,139104932864215),(1734,2231322579063310946033274303594518),(1737,14765711556),(1748,107599010140684363212816420),(1749,9371954918371362455710),(1750,139104933036273),(1754,309519165997544756919495245870),(1761,87421443252359),(1763,14093884491596093440062),(1766,8560226109437798195345),(1769,107598678099293235598630948),(1771,62569327548887949571621000),(1772,106389641527148872540463133),(1775,309520676712101926535528972310),(1776,119687567288493311217205314),(1777,120959769190533),(1778,14765670533),(1779,1720444885033271361),(1785,725165861937610782),(1788,136904567349449),(1795,118208238657683),(1796,13208377720715449483311),(1801,2292184663456931943283924251574304),(1805,114852638899398225093468189),(1809,9335137996365948010660),(1812,9150301217023463555192),(1815,135254830145734),(1820,118207768846472),(1821,1148544913002610895),(1825,77380144848943670346776751),(1826,9408956492908697215096),(1828,1035945575865442455),(1837,139104932995304),(1841,8560226109437932413063),(1844,9150666049822886010953),(1845,9408965512752537133215),(1847,70126184003803232857030790),(1848,108203546837467422882717769),(1850,1112516666678870180),(1859,93093376058321316285399060),(1864,111225344864159682556985361),(1867,111225344855152483302383633),(1869,279807698175895012607900786705),(1870,716156463525953600),(1871,2292184664666116030829683314130976),(1872,1085494517682479270),(1891,1139536614974398628),(1893,125908712800453),(1897,16643981365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742942 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x148c2a2c2c31359 0x120c0b0850313be 0xf842c7808f0156 0x1c4c26b87270b9e) (w 0x181476981591da6 0x145c09b83ee82b3 0x4a4494818f01ca 0xc2440643ef8256)) (q (w 0xc041978957015e 0x216c44583bd1a72 0x210c42086610ffa 0x30c4be88a70706) (w 0x6dc20884ad071e 0x2dcc096897b06ce 0x43c3f880e9092a 0x26c437b863907de))) (q (q (w 0x16c4d289a71352 0xfa41f0858f011e 0x173c241892d0006 0xb0c22487130e4e) (w 0x2ac0ac86050a8a 0x4b2055c4d71da6 0x15ec3f184250846 0x1c4c39283070ade)) (q (w 0x3b4c05583e10b1e 0x334a055c85d09ae 0x2aa057c3d1021e 0xb1476980e1058a) (w 0x229c13f8e908157 0x88410582268187 0x2a8c0d7893c81d3 0xc1f484831a46)))) (q (q (q (w 0x2ac162853c82b3 0x208451d40ab9da6 0xe3404885650d96 0x20845ea41af8a3e) (w 0x14b41c685650122 0x8861d48c428417 0x84a13fc58d05a5 0x207c5da884b087a)) (q (w 0x72c23383890e9a 0x27cc4e489e30176 0x18cc09142d38aba 0x2d32031c07b00c6) (w 0xc06029807b1a06 0x158c5e5806f105d 0x204413406f8892 0xbc1cb8e62860f))) (q (q (w 0x112184c40b01de 0x18d45b6404581b6 0x4b206dc1a509ea 0x203a197cdc3008a) (w 0x38a21dec52b026a 0x2d6a1e8c12700ea 0xfbe37a831309ea 0x267a211c2c70c05)) (q (w 0x12b64d689a710de 0x73c4ea84cf11a1 0xf2436c85a8839f 0xc16184ac8a47) (w 0x277c05581e51da6 0x152e25689b28a57 0x135c0f2852b051d 0x24b476944d78156))))) (q (q (q (q (w 0x2ac11a452b89ae 0x136c58a81f6846b 0x269428e882d1b6a 0x1bc2b686c90e62) (w 0xfbc483803918c6 0x26c437a831309ea 0xb0c1c484490982 0xcba01cced30a06)) (q (w 0x229c162806f80f6 0x6940d188c9027a 0xe40cfc18f033e 0x8d4386805b09ae) (w 0x23aa01cc5450a56 0x217401c81a38586 0x277a01cc0ab0846 0x140c76941f78a3e))) (q (q (w 0x137c15f8dc6865f 0x17ea15fca7101ba 0x124c1ec80d51d0e 0x159c2b584e90866) (w 0x174415f87d7105a 0x2324040850f0dee 0x1c9c39486db1526 0x12ec14d83af0006)) (q (w 0xfbe19782c31da6 0xfc400081fb0ed1 0x20b46ec85670a36 0x143c2e8820b057e) (w 0xc3c4d489b31192 0xb141f7830505fe 0xebc386805b065e 0xadc0b2420b83ee)))) (q (q (q (w 0x89a182c5d109be 0x74c1a8c5fb06a2 0xc143eb8859054e 0x174437b865d0536) (w 0xf644248188860b 0x6fc4a28455112e 0x4a43d38e9d1216 0x62655a8493025a)) (q (w 0x21465b82751a89 0x7d41f887d5035a 0x137c704843702d6 0x162c2e88b1514e2) (w 0x21402783d682d7 0x7cc694824306ce 0x20ec42c835103a6 0xc1417f830f02d6))) (q (q (w 0x162c0c480d5008a 0x143c55a86f70ba2 0x1b6c46480b70102 0x26a44d987270cba) (w 0xc11a870d00b6 0xe476984bb075e 0xb1425d81eb0586 0x7dc163820b065e)) (q (w 0x151401c82351da6 0x13e03788a6808b 0x26c2022c19f0089 0x3b4c161816b925a) (w 0x147c2bc4045808a 0xbd20c4c54d1366 0x3b4c4d681890e1e 0x1e4c16b83588313)))))) (q (q (q (q (q (w 0x1704769419f8e82 0xe40c4819f05ae 0x68c7698235008a 0x21da01cc0ab0846) (w 0x116769855d0b3e 0x296a0c4c1e511a1 0x67e32e8a710ca6 0x1d1415d84f70fe9)) (q (w 0x67c44187fb0e8e 0x6cc03788a7089a 0x14c4294852d1216 0x1be3968389043a) (w 0x29c462d82b714b5 0x67e32e8709162a 0x2ac431b81d30a45 0xedc3a282a7134a))) (q (q (w 0x6240cf88830fae 0x197414d86f50156 0x67e3968ed30a9a 0x4b409380751d39) (w 0x5443e041eb8366 0x2ecc080856502aa 0x7ac4858531067a 0x26cc037819f01aa)) (q (w 0x1bd44d4805b0692 0x2ac0c483890626 0xfc76988c90a9a 0xb1c4cf80031862) (w 0xe402280391da6 0x52a037c2c3135a 0x1bc1d78ed30e5e 0x268a01cc1a30072)))) (q (q (q (w 0x5ac13680030a96 0x582037c0ab1da6 0xb1c46485ad0db6 0x3b4c01c806f1362) (w 0x11542d2406f858a 0x124437281c68297 0x1ba0a8c37507b6 0x41c06b406f8586)) (q (w 0x17043c940d78356 0x216434d415586b2 0x116022806e82d7 0x1a5415d81490fe9) (w 0xe2432e872d0e96 0x87429685290bb6 0x1be42c87fb1106 0xf5c7378397118d))) (q (q (w 0xdd4068807902a2 0x632068c4bb0006 0x5262ed843715ce 0x232407280d71215) (w 0x63607280d682a3 0x238c16d80d71245 0xb0c0a840d7829a 0x2ac0c486030a42)) (q (w 0x2f2a0a8c039058e 0x126424a84e908fa 0x26942c5805906ce 0x23244d980e509b6) (w 0x267c2a6838910de 0x62401c8ed30586 0x2ac1638603008a 0x130442e415182a2))))) (q (q (q (q (w 0xb1c301818902a2 0x1c3c06b41518156 0x180c290851f0e4e 0x54416381890976) (w 0x35e76980ab0072 0x16b438781d91365 0xebc4d4854d134a 0x1143a0815101a2)) (q (w 0x35c0558ed30072 0x1162a282c50586 0x11416384591191 0x26c201cc2c30072) (w 0x131401a40458f0e 0x35e28c857281a3 0x10ac4b1818f009d 0x114464818d11d6))) (q (q (w 0x62428f80391da6 0x1ca4027c0ab058e 0x3b4c01c84b31366 0x1ca41f6804482a3) (w 0x54448583890a3e 0xb1c0c4854d1366 0x3b4c01c84b30156 0x35aa0a8c2c50586)) (q (w 0xe246418d8d03ea 0x94401c419f8b16 0x54676981510e1e 0x84a0d1c3390fe1) (w 0x147410941c79096 0x138424941d98a32 0x23ac41a80e5104e 0x242c5278bc51136)))) (q (q (q (w 0x11402786db0e5a 0xd6404085ad0a3e 0x6244cf89b31192 0x3b4c01c80ab058e) (w 0x12cc6b381510586 0x11616280391da6 0xb1c30185110071 0x180c01f8ed30156)) (q (w 0x11605582c7008a 0x10ec153847f03ad 0x229c3d587ad088a 0x220c19b833b0b9a) (w 0x63c0d880d5111e 0x4ac09489c11792 0x63474e88eb026e 0x147c38489a900b6))) (q (q (w 0x151c4d8872d0dea 0x7042a6850f0b16 0x12cc001899f0102 0x144400484c10536) (w 0x114055818906aa 0x13e7698039058e 0x57404282f70919 0xb0424981f502d2)) (q (w 0x23ac5c280e5104e 0xcf45278bc9113a 0x13c48583470202 0xa6c36b86db0dba) (w 0x26c44cf80810b5a 0x242a384c10a3e 0x11401c85110966 0x2ac0c4854d0e12))))))) (q (q (q (q (q (q (w 0x3b4c16389b306aa 0xb140c14009858a 0xb0c76980390012 0xd626680348013) (w 0x2a12004c2c90011 0x2c503403989d6 0x118c284404593d2 0x2ae23a89b0809f)) (q (w 0x1d2206ac65b18b5 0x10f427883b907f6 0x20340d6844681cb 0x52e230814a826f) (w 0x13420a8c4f10f75 0x8c11f895f09f6 0x61c0ca415d8816 0xe141124187821a))) (q (q (w 0x65603d8c80831b 0x293c48980fb1215 0x2bc427e85a48383 0x6ec23787850172) (w 0x13544058e228173 0x2ba0ebc00903c6 0x3ac0f181110076 0x242fc8483016e)) (q (w 0xe7c2fb87f0815f 0x2ba088c719074a 0x7ae1ae87a718d6 0x2457a871306c9) (w 0x1dc00481eb03e7 0x6c1b941eb8012 0x7de00481eb00ee 0x77a105c3c913c5)))) (q (q (q (w 0x80452c41df8012 0x150c50d865b09ca 0x130428f886f0666 0x86c10f421d8892) (w 0x1d3c137826b0b52 0x10647228cb10ef2 0x2418f832103c6 0xe0c1f58a1a844b)) (q (w 0x1f6c5da801103ea 0x89448f81010a42 0x694224821d1466 0xc8414f82990982) (w 0x78c4c988fd063e 0x141431f421d8012 0x77c515821d1406 0x202c4f28ec70416))) (q (q (w 0x279c15882b50076 0x2dc07581e303ae 0x75e0f282cb0012 0x26b40e8886f1525) (w 0x29dc285824f0a9a 0x7940eb89af133e 0x1dc05b81eb03ee 0xc9c03bc00901d6)) (q (w 0x23c46f41d785aa 0x17620efc1d700ee 0x12d472d41eb81e6 0x95427188ce83ef) (w 0x238c0fb88dd10de 0x12d42cf8aa50c06 0x2400188d703c6 0xdd473a85ac8417))))) (q (q (q (q (w 0x87600484b503c6 0x75e0eb80770499 0x9b2112c0771275 0x75c03b81df0416) (w 0x1dc28941df844a 0x12b44d1407783be 0x8c400182cd03bf 0x7dc10e826d154a)) (q (w 0x8942cf808f096a 0x1da0ebc07703ae 0x84203bc1d712ee 0x3642d287f109b2) (w 0x2bc1ae85f90076 0x1c400481e301d6 0x7a419440af8012 0x10e00484d50086))) (q (q (w 0x4a20ebc32711bd 0x1fc4034821f0096 0xa7c194837f048a 0xac422c80d90e72) (w 0x1d0407582b513ce 0x7a600481e300ee 0x16aa0fbc0090621 0x1d04272827f04e6)) (q (w 0x82e00481e300ee 0x278c515886f1435 0x10c10581df059e 0xac41b985a7053e) (w 0x2bc0f4880b056a 0x3ac05b8c6b03c6 0x75c00480770e82 0x3b2c46389c48423)))) (q (q (q (w 0x15c3e6421d9cd6 0x1d2c00280e50782 0x292c02d838901ea 0x20d401c8449162a) (w 0x21cc43e8a5116f6 0x874071403990ea 0x27944f3803b0ba6 0xef2071c00901d6)) (q (w 0x1c72072c47f09de 0x26a44d689a70072 0x1bb41678acd0a1e 0x4040cd8a128073) (w 0x1dbc58a80d481eb 0x87c28b882d03ea 0xc0406d82450ada 0x23f419481a509ea))) (q (q (w 0xe2407a891f01c6 0x28ac50d83f90892 0xe44f189af1466 0xbe402187970416) (w 0xe6c2d380bb053e 0x279415a803b1016 0x2bc0f483730562 0x3ac05b8c6b03c6)) (q (w 0x84403b87410b22 0x23201cc1d70012 0x240f540438542 0x10e0048042811b) (w 0x332425586c100a9 0x20c45288a4b1692 0x1d34054882f105a 0xb5403940558712)))))) (q (q (q (q (q (w 0x1f8a01cc03900e7 0xf8403887f10806 0x182c64640a98012 0x2a605488c8815f) (w 0x1d5c2a086a501d1 0x39d42d480f106f6 0x8bc39486d90076 0x1d040f184b50792)) (q (w 0x2401c800300ee 0xe404789a0816f 0x242838018811f 0x2214250882c81ab) (w 0x1d0422e899e81c7 0x3a6004803900ee 0xe403b874108b9 0x279c39c41e38012))) (q (q (w 0x2da0f4c1ed06fe 0x2a43c941eb8596 0x2346fc80af15ea 0x1c6c03b87410312) (w 0xb440f5855d0072 0xefa046c1eb011e 0x2e6c1b385671666 0x1b6c46480eb0e72)) (q (w 0x1fec41680090e4e 0x178c1c4851f0942 0x15644cf89b30982 0x153403b80230c16) (w 0x205c22040238072 0x284c071818f09d2 0x3ac26081010a42 0x13d45a6408f8012)))) (q (q (q (w 0x63c6f9805d11d6 0x11c474e8127114e 0xe24260808f1216 0x3ac4d684490a9a) (w 0x3ac0f480091192 0x78c5cf80771192 0xe401180e90006 0x2340f580b70012)) (q (w 0x8c16880b68047 0x2dc01f89a28047 0x59a011c02303d6 0x8e201cc7f100ea) (w 0x9240ff831f055a 0x2403482270446 0x88c100831e80bb 0x1fc401c80750c12))) (q (q (w 0xe600480d900ba 0x1fc422f810f0979 0x205c4a887f080bb 0x1de0048651036e) (w 0x9d41428193044d 0x23e00482b0811b 0xaca054c009055d 0x2415a40af8012)) (q (w 0x36600480f0816f 0x39a06fc00901bd 0x2407940e38012 0x3a600482a081cf) (w 0xaa2078c00903b5 0x2414f40f38012 0x64e004831a82cf 0xc820edc0090555))))) (q (q (q (q (w 0x2431f41e38012 0x7ae0048ae883d3 0x1a320f6c00915e5 0x24138420b8012) (w 0x87600487388423 0x1f7a111c0090ecd 0x243f742258012 0x8d6004831e8463)) (q (w 0x1dda11fc0091015 0x2431742438012 0x9260048844848b 0x21fa126c00910d5) (w 0x2413742518012 0x9ae00483d284ab 0x2432137c00911b1 0x2406942718012))) (q (q (w 0x9ce00484be81a7 0xe2a097c009025d 0x2449b427f8012 0xa7e004835c8537) (w 0xf9a150c0091271 0x240e442a78012 0xaa60048a768393 0xd2a117c009045d)) (q (w 0x243aa42ab8012 0xabe004896e855b 0x1022158c009080d 0x244ca42b38012) (w 0xaee004862c856b 0x1cd2161c00905d5 0x244cb42c58012 0xb2600483c4858f)))) (q (q (q (w 0x270a16bc0091371 0x244e242db8012 0xbd60048b9a85d7 0x10fa17bc00913a5) (w 0x2424542ff8012 0xc1600489e48603 0x279a02fc00900bd 0x241f2430f8012)) (q (w 0xc4e00488fe8623 0xba218dc00912a5 0x2420242e98012 0xc86004859a863f) (w 0x22ea08fc009023d 0x2408a432f8012 0x660048018822b 0x267219cc0091241))) (q (q (w 0x2407543478012 0xd2e004844081d7 0x19421a8c00908e1 0x2426e43558012) (w 0x56004801486bb 0xc20dec0090379 0x2405e40318012 0xee004803a817b)) (q (w 0xc8a04dc0090135 0x241bc43238012 0x78600481e086e7 0x93a0eec00903b9) (w 0x2410d424f8012 0xdd600486088437 0xdda1bcc0090be5 0x2418c43778012)))))))) (q (q (q (q (q (q (q (w 0x5c600481708633 0x107a1bdc0090bc1 0x2420e437f8012 0x3b600480ec8717) (w 0x1c21b2c00906c9 0x29843f840098012 0x1c61fb8d830a02 0x8e21cdc077116d)) (q (w 0xdb44f143b782ce 0x21dc518436d919e 0x1160228a02877b 0x6e41bb83b5024d) (w 0x6845e843b586aa 0x234c14780448343 0x99c115809e851f 0x1ac55481bf0412))) (q (q (w 0x7c4190406b818e 0x34c0a3822d05de 0x1aa063c023053e 0x1fc408783a1085a) (w 0x3ac14d8453018e 0x116c05e406b8012 0x4ac36e81bf015e 0xcc00381790546)) (q (w 0x1ac691828d0446 0x120c14f84ff0f4e 0xf1a003c02301d6 0x1d4c0df867b08b6) (w 0x4b411a81930ea2 0xe4c691831106ea 0xa7c3d380eb0906 0x116c0df40af8046)))) (q (q (q (w 0xc4c18880bd025a 0x1ac0878d2302f2 0x13fc3d380af000e 0x8c24180eb053e) (w 0xdd40b4812c800f 0x120c1c98d230622 0x8c14f88c701d6 0x2be3798e1a80d7)) (q (w 0x8c1678a0f11fa 0x5e6198892e828f 0x29c40bc82cf123d 0x13a438381471106) (w 0x31ac0354147853e 0xa6c22f880480d7 0xd4528899f06f6 0x1bbc5278283112a))) (q (q (w 0x26bc48588eb01a6 0x51c1dd84d9134a 0xc6c396806b16e6 0xa7c27480eb0906) (w 0xa440df40358046 0x1d4c09684210d6a 0xc4c18880b30326 0x444339839f06ca)) (q (w 0x1e9c0038719074a 0x3ac14f803502c2 0x28aa003c1d70906 0x1ae4d68035859e) (w 0x18042d24007800e 0x34e16781888167 0x1e06280071342 0x1a062c2d5135d))))) (q (q (q (q (w 0x1b74097400780e6 0x4345838d23030e 0x120c07582230012 0xb3c46f81118046) (w 0x24c0f080ac828f 0x5c40d581b10a02 0x102c07780710252 0x34a049c0eb0102)) (q (w 0x44446440ad828e 0x16720a3c0ad1342 0xb340a341618b32 0x1c0a380c5000e) (w 0x37c07387f0800f 0x39c0f0808e81bf 0x334c0b482a0811f 0x5a40ad4147824e))) (q (q (w 0x43c08482710fe2 0x3ac24188c7028e 0x34520a3c223053e 0x1e9c30f82010d02) (w 0xe401d823f046a 0x3404138829b0636 0x43c084836111da 0x44448f85ef0a4e)) (q (w 0x1d7c3478795028e 0x13a411180eb141e 0xb2c01188df053e 0xa9400382cf059a) (w 0x1a445c841098b5e 0x251419e87650ad2 0x2694485813d0a4e 0xc6c0c281110046)))) (q (q (q (w 0x20f44be8a71106a 0x269443a887310fa 0x88c1b3829f09d2 0x262a087c0231192) (w 0x51c04085ef1c72 0x8ec635829b0222 0x2324075810f02da 0x1a3c27c89a30e0e)) (q (w 0x8c4d789a50dde 0x1c08489a1018a 0x42631b8160800f 0x22da087c58f0245) (w 0x5e602981619902 0x6162b58a9d0389 0x61e0c782b50279 0x1fc40c9c1e1016d))) (q (q (w 0x64a0e2c2f705fe 0x64e17b87f101ce 0x8263218a890b45 0x1a115c53d000d) (w 0x8ae11589a104ba 0x8ac3c98af504d9 0x1222115c0070ebe 0xb34467422d8046)) (q (w 0x9b438981f30b5a 0xe0408982288477 0x37946c9835f05fe 0x44e011848315fa) (w 0x4940c98417117d 0x44c27487510f4e 0x235c46e81410892 0x2bd420a80030ebe)))))) (q (q (q (q (q (w 0xb3438985ad03e6 0x1d440c941138666 0x49657a87e306be 0x506011822d1349) (w 0x1c13681130475 0xcec1b181ac8227 0x3a7c0c28733105a 0x112454f856b0a86)) (q (w 0x162c5d584cf0cba 0x23244cf89ad0e06 0x145c0a08113134e 0x16b402d85cf024a) (w 0xc1628c8d03e6 0x8ac1368713082a 0x7cc2144113800e 0x8ac13681131346))) (q (q (w 0x2d9c2124113800e 0x364691412586be 0x32320a0c0230906 0x1c3af8af50502) (w 0x271c4ae81e68453 0x44c114874103e6 0x267a0f3c0070e26 0x79e08981e70596)) (q (w 0x4b40f9c9770a25 0xa3464682db02d2 0x44c06c80190282 0x79c1d780070906) (w 0xa7c5b38daa8283 0x1d7c09281f30222 0x8320f9c0070226 0x5040f98c8d1b5a)))) (q (q (q (w 0x1c38981130006 0x50601181e7075e 0x242c42c81b10185 0x26944a4803d162a) (w 0x1a3c32e81f90596 0xb2c2a640c38046 0x173c10682e90186 0x1a3c0018513191a)) (q (w 0x1c08981410046 0x44a0a0c11312ee 0x5060a089a30596 0x5040f282d111a1) (w 0x1e003871b0226 0x44e01186ab141d 0x121408b8d210611 0x2ec2f781e905ae))) (q (q (w 0x1fc208bc0eb0936 0x7a416b802f072e 0x5060778de3070e 0x7f41ee87c31a3d) (w 0x112c4118d8d04c2 0xe242ea801702c6 0x10cc0a089e30396 0x13b4279811710e2)) (q (w 0x16c28f849b09d2 0x23f40d28a230b16 0x247c08089af0666 0xa4c04f4017800e) (w 0x114c05e81bf0326 0x1e9c27f8171025a 0x45c205808101de 0x40400b84b10176))))) (q (q (q (q (w 0x6940758113123e 0x26bc19982c511fa 0x71200bc0070036 0x6c40e18beb046a) (w 0x48421988b700ca 0x2ec045882d0ad6 0xccc00b809313c6 0x6c47e89af034a)) (q (w 0x1c28f80eb058a 0xc6c00d88df0046 0xff42d24017800e 0x3bc69083d9013f) (w 0x2f6011840b0102 0x2ec12681210735 0x3ac19280bd13c6 0x13d429940ef8046))) (q (q (w 0x226c41a80ef11fa 0x147c07d82cf01df 0x3ee3798741000e 0x29440b7814500bd) (w 0x11dc24e8875066e 0xe9c38e8c39022a 0x126c4d489af1472 0x16c003851f0e0a)) (q (w 0x1bcc396858b0b62 0x3ec46f41218046 0x1d043c88121059e 0x1ac089875f002e) (w 0x26bc09080aa802f 0x126c00b82cd134a 0x6fa00bc023000e 0x45c09687a70262)))) (q (q (q (w 0xb1405d80930102 0x2ae27380eb0036 0x8d411c8167058d 0x3ee27383f502e2) (w 0x155435c84110751 0x95c100867504f2 0x8d40c285431572 0x7144f1844b05f2)) (q (w 0x1940348081116e 0xccc27380ab01f6 0x23f44d78a1b034a 0x147c24d82c50036) (w 0x237c0118007002e 0x1fdc003831b0036 0x9aa055c0070636 0x139c1fa8171076e))) (q (q (w 0x1a404081a2828b 0x8c075814500ea 0x103c049890a82c7 0x23ac27a81150506) (w 0xb3c4d489a702c6 0x8c396805b0986 0x26bc0778de682c7 0x1e44003851f02c6)) (q (w 0x75c035875f0e82 0x5c08980ab0de6 0x6c18d401780e6 0xa843a881e880d7) (w 0x16b425d87290db6 0x23740f689e10157 0x67a077c4c10a8e 0x4a407b80471186))))))) (q (q (q (q (q (q (w 0x27842e78219046a 0x1c9c163802500d2 0x1ba418787f10b5a 0x7a416b835d0db6) (w 0x8c0018a19141a 0x4a404089e082c7 0x12c441680f70116 0x6940b184e90ace)) (q (w 0x23740f688fb0666 0x3bc2a38a19135a 0x147c3af831b058a 0x22e00380170006) (w 0x26b2077c2cd0551 0x22c46280ef059a 0xdc0ba408b802e 0x114c06740378f6a))) (q (q (w 0x348c14488c7081a 0x3641358019044a 0x22f200cc023011e 0x3922067c4f505ea) (w 0x7a4097838716ce 0x22f2077c02301d6 0x2be01188d5015e 0x24c07783ff1ab1)) (q (w 0x294441a80af0592 0x126c6f388951136 0x23c00180070a3e 0x1d0436e8019019e) (w 0x8c25987270db6 0xdec53981c0815f 0x267c37980eb0126 0x1b7405789a51192)))) (q (q (q (w 0x126c26087270db6 0x8c259872d000e 0x640c38b6a819f 0x78417c8d2305ea) (w 0x72415086db0dba 0x232437980eb0e4e 0x12cc06780af134a 0x2be0118741000e)) (q (w 0x23740aa8793049d 0x1d0400b875f015e 0x199c00040af8116 0x2dac1c884b1062a) (w 0x23ac6ef8a5709ea 0x1cb428f87051756 0x1bcc4d480fd00b6 0x33e01182cd134a))) (q (q (w 0x16b436d86dd0031 0x120440a40198966 0x190c2ad8cbd057a 0x208441e88011136) (w 0x8dc0fe881b103e 0x17541c48c830d76 0x162c0678019133e 0x26a44d689a70de6)) (q (w 0x34407e82cd134a 0x1c28f8705015e 0x1cb43a080170006 0x5e011805b0116) (w 0x72436d81e10591 0x2ca00cc0230e4e 0x1264372848506e2 0x6c633408b83d2))))) (q (q (q (q (w 0x2be00380170636 0x2ce4d7801b1361 0x5c00380af05c2 0xc740c6899e815f) (w 0x34b40e084a71be6 0x23ac46480eb0242 0x20d419a887314e2 0x13a4377872d10fa)) (q (w 0x21d4528805f09d6 0x30e4131870505da 0x126c51c851f08ee 0x26a44d285ed022a) (w 0x16c00b82cb135e 0x104c01180af000e 0x8940f8405f802e 0x378c24986e9061e))) (q (q (w 0xb2c00b40af8046 0x26b415489b0819f 0x1c9a077c05f019e 0x9440f841158542) (w 0x454090c6db0496 0x8c07587270392 0xd6c1ee41158c2e 0x208431881d51102)) (q (w 0x21343fd883b1906 0x147c40884a103f2 0xe2426085d70b16 0x4544cf884f0cce) (w 0x175c37989a91336 0x8c4d28003134e 0x3bc06789ad188e 0x5e02f8017000e)))) (q (q (q (w 0x28c202fc43911bd 0x242451540cf863e 0x4563748d2281df 0x5cc04c81350f65) (w 0x22dc1a8891f02ea 0x2e5421b88290bbe 0x225c44c87c31092 0x371c0fe81fb113a)) (q (w 0x147c2e8865d0ed2 0x694511833300b6 0x37341b885a48133 0x38a40df814b0262) (w 0x286c286803903c2 0x4b409480f70132 0x44c05989e30102 0x1e5418b805f01d6))) (q (q (w 0x23f43af80170d1e 0x1c18d801b058a 0xda42da40998046 0x1b240d6869b0b2a) (w 0x2e545678cb50d7a 0x20b4419883d14e2 0x15ac0c28665105e 0x11242f3814f02be)) (q (w 0x23f40d280990982 0x44c00d82c51446 0x147c382875f0636 0xccc02d80170d1e) (w 0xb3416580070166 0xbd204cc0070166 0x294424787830dd2 0x379c19988950f52)))))) (q (q (q (q (q (w 0x147c38284c3135e 0x305a097c6390de6 0x33a40d5823d063a 0x29445ca88eb0002) (w 0x242c27484eb09e2 0x21d443d829d0ec2 0x30e469682ad1352 0x1c14167816d0bca)) (q (w 0x3ac02d872d0a3e 0x6dc41340018c72 0x2df40c988b700d2 0x1ea447e883505f2) (w 0x379c19985f51136 0x18e40978001135e 0x1c140eb81130de6 0x1c039872d0a3e))) (q (q (w 0x66358099002e 0x276407582cb0155 0x26601189a511aa 0x74c1b3820b0379) (w 0x59441d8dd319f2 0x2ac4ed411381d6 0xc0758113025f 0x1a5c0e9808c8227)) (q (w 0x59441d88591ba6 0x73c46b84bb0cba 0x1304001849b0226 0x12ec04083d8811b) (w 0xd442dc89108227 0x27745d488ef026b 0x10cc2b0827b0226 0x1a5c4148383093e)))) (q (q (q (w 0x197404882df086e 0x4bc6bf84c10a3e 0xb14260800301d6 0x1fc2fe86968123) (w 0x227c25d865d0d7e 0x3a5c04881cf11ae 0x22643e18849172a 0x1af4567889d112e)) (q (w 0xc28f849b011a 0x2aa046c33300b6 0x4d4455409181d6 0x212421b85cb093e) (w 0x227444b85df0f86 0x5946e381fb10b2 0x16c28f865d0d7e 0x276c0d283330982))) (q (q (w 0xc075809111de 0x2fca055c2c50982 0xe0c04283d904ea 0x212444f85cb00fe) (w 0x7d442c88970bbe 0x197435f81651b8e 0x2ac0e788d70976 0x234313863b0c7a)) (q (w 0xccc001851f0936 0x235c04889da811b 0x2440ef40ab8006 0x174404681139192) (w 0x264001868f0156 0x5c00080d10982 0x1c4485408d800e 0x77c0fc80c3007a))))) (q (q (q (q (w 0x144c01ec2cb134e 0xc6c04c808d0bd2 0x1a3c00380d10982 0x2360008003002e) (w 0xc504886f0131 0x3dc01b40998046 0xd44094813b1222 0x23bc455821b034a)) (q (w 0x3ac048801913ba 0x1fc6874037858a 0x67444f84bb0a86 0x172c1c18037119e) (w 0x225c41687c31092 0xafc74d81fb113a 0x197435f8dc7035e 0x1c28f886f0ba2))) (q (q (w 0xccc00b82c500b6 0x20b407b83d4806f 0x112410d856b0252 0x2440d280ab0032) (w 0xdc46b88f701d6 0xc003851f0666 0x2640898017058a 0x5c34780070636)) (q (w 0x6604680010006 0xb5c219807907b1 0x20b427483830ad6 0x2eac47583911b1a) (w 0x174432e80dd0976 0x269c0ef82c50b16 0x3f416688c5134a 0x1a3c003851f0032)))) (q (q (q (w 0x2340008003002e 0x17a401e40198046 0x1c18d85130132 0x400180170d1e) (w 0x6600c82d10032 0x1ca425d824f119d 0x21bc12788d6806f 0xa8201ec003075e)) (q (w 0x93c39281bd0242 0xf401b851301d6 0xb441ac40378046 0x1c01b82cd03be) (w 0x1d043c980010006 0x1d7c00b868f0032 0x5e14380848003 0x268c00082d9000d))) (q (q (w 0x1e19c80018002 0x3407583471309 0x162200cc0230906 0xd541bb8e07102e) (w 0x41c09340378372 0x1fe01186aa807b 0x283403f8955141d 0x1fc203fc0230002)) (q (w 0xdd404d85a5126a 0x2363c581b50b6e 0x2460958c230a49 0x2660d9810d1c0e) (w 0xecc3a984571c85 0x4a204dc2350f16 0x7840ed80ab86c2 0x1ad410d8255043e))))))))) (q (q (q (q (q (q (q (q (w 0x91c2ba864d1182 0xa2404d80670656 0x28ac3c5808d046a 0x46c25c40679b12) (w 0x1c18d40318062 0x26b44aa89ae800f 0x26e06f83cc811b 0xda061c3b511bd)) (q (w 0xc9c0614037807e 0xc9a01bc037007e 0x237a061c0010672 0x401f80c300ce) (w 0x15ec21383c680cf 0x4b4018897f02ce 0xcc22b8375011e 0x2a8c691830b004e))) (q (q (w 0xa7c11180090032 0xfc0f58483068e 0xb3c46f800d0046 0x2322018c0670002) (w 0xce000831b0672 0x20142bd848d069d 0x14e4096897f02ce 0x2a8c0138375011e)) (q (w 0xa7c11180091a46 0x3424180eb068e 0xc9c0118741007e 0xc404680010066) (w 0x144416e80730002 0x26b2013c001007e 0xa7a018c027059e 0xce10d80eb041e)))) (q (q (q (w 0x27c4389872715ea 0xc45158001007e 0xb3446e4031804e 0x9c4d6803100cf) (w 0x6cc075803c804f 0x35a423481408063 0x14143b58a6706ba 0xf601180eb0f16)) (q (w 0x1ce24d8475019d 0x1fc4112813f04fd 0x236047819301be 0x1c4093811f0345) (w 0x3ac0d9812d102e 0x14140a040c38046 0x33e234805f0636 0x2f646f83470179))) (q (q (w 0xcbc04fc09f070d 0x11a405e8401068e 0x2f6011803f0816 0x3ac040820f0281) (w 0x2f40eb80d188d2 0x401f80cf0e82 0xe1425740bd859a 0x96c235847d101a)) (q (w 0x1f0c5288b4303d2 0x13a427784f70266 0xbc444e8895112e 0x2f8c0c88c5f0fc2) (w 0xccc18685310202 0x288c47e836d123e 0xc6c39686f3059e 0x1fc0188459007a))))) (q (q (q (q (w 0x16c000803f0e0a 0x9c05e82cd03ae 0x3761e8812c817b 0x401f85110179) (w 0xcbc068809e817b 0x8c2058469068e 0x33c3a081d7013f 0x34b2067c001007e)) (q (w 0x267c207890b098e 0x252c01180010062 0x1cc0678001007e 0x9c05e80c5135e) (w 0x2f6000803f0a22 0xd605e89ad006a 0x31642d68c3f095d 0x2d0c0f486db08fa))) (q (q (w 0x317c44b803f09d2 0x2474186853117c6 0x116406186f311f6 0x1c1424d807f1422) (w 0x2f40018a19004e 0x2f40338001006a 0x56a013c0bd135a 0x381c048836101c6)) (q (w 0x22dc369888e806b 0xc340c881bb19d2 0x283c47e891f006a 0x26400382cf0666) (w 0x401f8027006e 0x100446f40078046 0xca003c0d3000e 0x1c4c3938725007e)))) (q (q (q (w 0xd340f740338002 0x19e19980271642 0x251c01988d511ae 0x34c0038d890006) (w 0xe3a003c0230002 0xb34003403397e2 0x1e743e280f0800f 0x24601189a480ff)) (q (w 0x145c1b380330c49 0x13a4013835f1b26 0x269c618899f0762 0x1a3c4d7800301c2) (w 0x9c00380910de6 0x86010807e8067 0x1c4d883391295 0x36244d7407f8002))) (q (q (w 0x1c2ae807f077a 0x34269407f8002 0xdc475829d0e3a 0x1bec38d800105aa) (w 0x266c4d2807f0dda 0x1a3c00384f91352 0x1fc0198023004e 0x1c4d08001007e)) (q (w 0x1cc171806b000f 0x54a019c71b000e 0xaac48588eb031e 0x9c464803108b2) (w 0x401f8033000e 0x55c2394037859e 0x1ae003802702a6 0xbe416780370121)))))) (q (q (q (q (q (w 0x242c01888c8806f 0x220c5388c1900e7 0x1c16a803719d2 0x244000803f0066) (w 0x302019c027059e 0x25c0dd82f300f6 0x65c0ba82751162 0x14c40c881010fc2)) (q (w 0xc447a8917061a 0x1b340038459068e 0x251c52d889d0f86 0xc50480010b3e) (w 0x9c1998033141e 0x8c16584890046 0x22dc5688a1a806f 0x9a417c81bb0a1a))) (q (q (w 0x14c40c882c7004a 0x1ba418781a70136 0x278c45282d7123e 0x7ac1a3803103d2) (w 0x237c47e8333005a 0x126c013859f058a 0x42828033000e 0xda012c2cd0046)) (q (w 0x157401283bd00ce 0x2462033c0330002 0x11640188c8500fa 0x1c013800311ae) (w 0xcc000855d077a 0x23f40c8815280fb 0x237c0188459123e 0xef401b8007004e)))) (q (q (q (w 0xcc000855d004a 0x1fc033807c80ff 0x961668025006e 0xbe46d48bff19d1) (w 0x1c9c05481d30b9e 0x1b6c374830f06ce 0x141c06c80d50932 0x9201bc001004e)) (q (w 0xef2012c001007e 0xcc000855d067e 0x155c0108c2080cf 0x204a010c0270cba) (w 0x222415e8b1506de 0x7bc466886d1106 0xcc4d7407d99d2 0x1ac4664033804a))) (q (q (w 0x1ae00380270a62 0x153401b88eb00e6 0x8c0338001134a 0x9a429b834480e7) (w 0x2b14025804903fe 0x16b403686db010a 0x4019875f0976 0x1604219806e8093)) (q (w 0x50c2748b150a2e 0x1d7c26484cb1ce2 0xc013805b000e 0x1bcc4d480010066) (w 0x8c0128067134a 0x8bc13a89be80df 0x1bcc32e81930092 0x19c01389a50c72))))) (q (q (q (q (w 0x8c01985ad004a 0x1c382807c8093 0x1744379865d0e5a 0x267a03ec58b004e) (w 0x126012806f0092 0x1ca4042857d1649 0x50a036c4bb00da 0x1b44cf84cb0cc6)) (q (w 0x64c01082750092 0x1f417c8303062a 0x23ac24e806b1216 0x1bcc31c80370ba2) (w 0x1c3af89a51352 0x9c033872d00b6 0xcc03980010006 0x944d38023004a))) (q (q (w 0x401f80330006 0x1e0118a168003 0x62451581771465 0x502010c2cf0002) (w 0xa4c23680cd1a36 0x102c040812d037e 0xffc47e852105a6 0x404162877d051e)) (q (w 0x7ac519891f007a 0x326c02f801b01de 0x1c2d880210936 0xaba010c0010636) (w 0x1cdc2af86eb06ca 0x237c24180090e2e 0x353c16781891466 0x9601180010b62)))) (q (q (q (w 0x2543d382871bad 0x1ec40ee81e90472 0x2dc02386e902ce 0x2041628193058e) (w 0x12641b8802e804f 0xbe0f58d1b03d2 0xf7c22a80a308f1 0x8d40f18287005e)) (q (w 0x17bc0df8c6f004e 0x3d44f18081025a 0x247c0f5849b051e 0x416280250036) (w 0x6c0f58a330796 0x84347802500be 0x8600080230636 0x960f0830f1569))) (q (q (w 0x28cc159841b1c89 0x9471440278002 0x960f580810252 0x8c16383750229) (w 0x7fc7358cfe8067 0x59c0ee8239014a 0xa8405b810b00d2 0x38a201bc193058e)) (q (w 0x18c1ab82270056 0xa1445b81b100ca 0x9c16280c304ea 0x8c00d802503d6) (w 0x13a40d484968057 0x1d2c2b6865b06ce 0x2c545a488350caa 0x1f9c3f587ed1496))))))) (q (q (q (q (q (q (w 0x5aa01fc3890892 0x119c3a68b15035a 0xadc15c832d116a 0xd04015803f06a6) (w 0xdc17c823504ae 0x2ec4f1861f0892 0x9c07785d1004a 0x91414788fd034a)) (q (w 0x7ac0618a33058a 0x126c64d805f0036 0x16c2d88021015a 0x4011831b000e) (w 0x16942a482b08043 0x1df412484650f4e 0xb3401040278836 0x3ac14d80aa8043))) (q (q (w 0xb3c4f988df0102 0xa7c1f485148057 0xac01fc009028e 0x843a085b10aba) (w 0xb3c4f988df1466 0x15ec09c402b8002 0xa7c71782450b4a 0x14ec38b80eb0012)) (q (w 0xed401a800d07d2 0x237c4f9802b008a 0x42d882cf1466 0x231c137400d859a) (w 0x5a41cb82708057 0x114c0a0838707b6 0xc1c04083250b4a 0xd620580d907c6)))) (q (q (q (w 0x12610981d910bd 0x19b202fc45911bd 0x8c4bf8253081a 0x208428b84ae80c7) (w 0x2a8c426857f08fa 0x196c33b8c9f0cd6 0x28cc3c285b11936 0x8c4f18389009e)) (q (w 0x6ac03840678002 0xe3406d406b91be 0xdcc01b406d8a3a 0xd540fb810e806f) (w 0x6ac06e406f8356 0xbf2038c8df06aa 0xdf458a81511c12 0x104442d88591a8a))) (q (q (w 0x18e474b8285089e 0xf8c51585a50ba2 0x148445b8035064a 0xa3c48f818f036e) (w 0xd541bc806b025a 0x84003858b00b6 0x237c0408a23001a 0xeb2035c001059e)) (q (w 0x2d9c04283870096 0x45c205829308da 0x4b40df81290936 0x237c012808101d6) (w 0x15a42218bee8097 0x1efc41781730316 0x1cc2e8837c80e7 0x28ac548827704f6))))) (q (q (q (q (w 0x157427a85210096 0x1d04003805b0b62 0x23f41868a23001a 0x4b40c7802100d6) (w 0x204075812901ee 0x237c012891f0662 0x1fa45e8404b859e 0x22dc03ec5d106fa)) (q (w 0xa3c04f81bb1456 0x247c0c783310096 0x1c0758025025a 0xc3446f80810e82) (w 0x84167806b11fa 0x59c139404b8002 0x1abc35a83c70432 0x16c43c2804f00ce))) (q (q (w 0x8c46f83471466 0xeac45a40678002 0x1fa442383530342 0x19c515861f06fa) (w 0x18c08083310322 0xc4019830d123e 0x175402f81eb11fa 0x16c402589e30176)) (q (w 0x843a080070b16 0x8c16788df001a 0x6645cb8e968097 0x28ac45b85d10c72) (w 0x340038035036e 0x204075812d0096 0xb3c46f8025123e 0x18d4622405f8042)))) (q (q (q (w 0x148402f88fd09ea 0x247c025800d0042 0x17e16788df004a 0x28ac45b830d00f9) (w 0xde404f81bb11fa 0x63c198805f051e 0x3ac012812d123e 0x2040108741000e)) (q (w 0x17e00082cf11be 0x8240e58aad0425 0x148407a8ddf08ce 0x126c2c581010336) (w 0x278c2ea85b11936 0x3dc0ca406b8002 0x1d1c08284ab116e 0x21345288821106a))) (q (q (w 0x35c1048213108e 0x13d403681a50b92 0x1c401b88fd05f2 0x162c02d806b123e) (w 0x326c24d80210de6 0x17540258a330b62 0x17c4f18389000e 0xb3c46f80eb001a)) (q (w 0x46464f40378002 0x206c4238bd106a6 0x28ac1be87e90ffa 0x404198819100ce) (w 0xcc031891f061a 0xa3c22c803111fa 0x1d042c580eb006e 0x12c46f800d0042)))))) (q (q (q (q (q (w 0xb3c02f89e30baa 0x1e1668001000e 0x26ac75088c7054d 0x1e42438043042a) (w 0x5ea006c145073a 0x272010c5a508a2 0xde075814500ea 0x32c12040438046)) (q (w 0x1bc1a0867f0402 0x3a4046404b8632 0x1d403485010fe2 0x11ec0b388b280bf) (w 0x157c122808f1a36 0x3ac0198d231c76 0x51c2418009053e 0x237c4f98a330222))) (q (q (w 0x81c2ae80010046 0x28cc4f980071436 0x2600082cf11be 0x237c00480190089) (w 0xb3c4f980071436 0x17ac01540098002 0x2616680088033 0x2fec121823108f5)) (q (w 0x17bc12280fb16ce 0x34040839d0116 0x3ac5198715004a 0x237a006c00111be) (w 0x286c24d800d006e 0x242ae82cf000e 0x80c028402b8046 0x48c04683830302)))) (q (q (q (w 0x23c28b8e2901b6 0x5c411c8167177a 0x9c518805f07ea 0x237c075870d0e2a) (w 0x2ec519867109ce 0x1c50d849b001a 0xac47e80090aba 0x2fe2013c001059e)) (q (w 0x1a410a821711ce 0x139c3be80fb0072 0x1bcc36140378ce2 0x40429080371462) (w 0x23f40d28027123e 0x283c00680bb0056 0x126c0038a1b1466 0xb3c46f80090aba))) (q (q (w 0xe62006c0230002 0x169433e83951a9a 0xb1459883250f2e 0x9ec13b8072804f) (w 0x13d43a48a9114a2 0xbc5188639061a 0x9c47e81bf0262 0x40419885210336)) (q (w 0x1434040891f025a 0x283c511805b004a 0x15740038a1b1466 0x28ac46f80eb0012) (w 0x8c00082cf001a 0x34e466585b4804b 0x292c5ca891b0952 0x20b4419883d14a2))))) (q (q (q (q (w 0x66c53a8467105e 0x1c4438681010a42 0x9e37984490c72 0x1e5c013804b123d) (w 0x288c02d82c51462 0x1c50d8a33141e 0x157405d8a2b11be 0x944f18e690012)) (q (w 0x401182cf001a 0x96400e8d868057 0x1f6c36086cf195a 0x1b1c254813306d6) (w 0x2d245ca81730516 0x20cc3e1883d1496 0x20e4417882d1062 0x148453a84670e9a))) (q (q (w 0x112438681010662 0x17140bc401d834a 0x8d40e181c4805f 0x391469f8d07116e) (w 0x283c1f984f30c76 0x3ac0038a1b1466 0xde011800111be 0x1d6c41e81d30211)) (q (w 0xee411a87fd016e 0xe628b84a31a0e 0xf0c029805702c1 0x28cc507836b0072) (w 0xe6011800101ee 0x2e34172859310a5 0x292c5a48b95094a 0x20c44198061107a)))) (q (q (q (w 0xe14014882f105a 0x1ebc1ee8de101f2 0xe43cc87a50f3e 0x1c50d84e909da) (w 0xdc0d284490e1a 0x16c511801d123e 0x91450785c91462 0x23f451988df01d6)) (q (w 0x2ec4f18e690056 0x34515855d004a 0x2416780ff0206 0x1f62014c0010046) (w 0x2d24507836b005e 0x8c224856d1062 0x80c0538012805f 0xbe431b81c50eba))) (q (q (w 0x14c03081a11a7e 0x99417d40398aba 0xa140d085b30162 0x3ac0328c80808b) (w 0xe8c009404b8046 0x18dc01c81c50eba 0x68469f804505f2 0x1e8c3d7804b116e)) (q (w 0x1edc5ca802f0f32 0x15b441c88330d9a 0x40c07f82b90052 0x3ac0038a1b01ee) (w 0x28c40d2844911be 0x23f400e891f0b92 0x157405d8e690056 0x34515802513c6)))))))) (q (q (q (q (w 0x16c5118a0f0012 0xbaa014c023059e 0xb1c3ad86e91ad2 0x384a017c02306ea) (w 0x19bc45b8517050a 0x28cc12b80a10482 0x28ac2ae80071436 0x10bc00940398002)) (q (w 0xbc714820300d2 0x8d41ba81c50646 0x1d343e788510072 0x247c01b802908ce) (w 0x6942e48a31003a 0x112401588fd048a 0x944f180bb1cd2 0x16c075800d1456))) (q (q (w 0x286c38a8a0f1446 0x15743868a33000e 0x8c16788df0012 0xca006c2cd0002) (w 0x13c04f8771040a 0xf427386710f0a 0x4e1a380eb0e2a 0x143404088a50041)) (q (w 0x1a6200ec34701d6 0x2f6c518402180f6 0xbe4010802d116e 0x744f180331cd2) (w 0x3ac12280131456 0x28cc50788df08b2 0x2424d80071436 0x8c167800d1406)))) (q (q (q (w 0x722003c2cd0002 0x12cc004c0010192 0x3600088e3000e 0x37942bd87510f25) (w 0x2dc39284bb0592 0x24096830f0076 0x238c00380c90576 0x3600680010046)) (q (w 0x238c006821b0011 0x4a2004c001000e 0xfc0c4400d81d6 0x16b41a4871b0006) (w 0x1a22012c92d0e1e 0x1d5c1ae877916ce 0x14040be8029848a 0x4448b85170356))) (q (w 0x3dc4ec8a0d01ea 0x46011818f01d6 0xd4c21b81cd0b69 0x211c27884eb1076) (w 0xdf418085970fd2 0x27744f087a11942 0x8c379858b00b6 0x57))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,2040039),(2,3992298951315386838975489700960858755685351440),(3,16643530792),(4,139642339131416),(5,17114521721),(6,10268885128),(7,13872496543862459400265),(8,12806832479795000888746707600827065164075323114207708571164737),(9,77078245457963983553372200),(10,567611759503734256304188192345529577177117),(11,8560077471405218791464),(12,140202162593949),(13,16979533911),(14,1040455222470844456),(15,107598678076773038303551493),(16,1013394038731186216),(17,229),(18,9408960958017497792536),(19,1393950400152392775373590560853896380379832351),(20,2843688058317139974728140762444274016239911045),(21,808880684181946773272746218344051904359212651901565911001319860371488),(24,123705729687592),(25,900823289835978792),(26,1085478021652226088),(32,135254359744647),(33,8892371085003626586152),(36,32704912734228825740796907531368755828954625548354),(42,766336078838902807729484107405800393475314050290147336214),(44,2535581005434330242940914612355140),(45,67),(46,74356870952117822286872708),(55,716158662683574312),(59,86321931632785),(60,110510717607976),(61,84122371432488),(64,110511187370024),(65,77077913394052657503928360),(66,1044931881714384936),(67,126035128835749417312296977),(68,1787976885251268612),(73,1085478021786443816),(84,12617924756),(87,990902429208969257),(89,136347764056128),(90,1121518367435563140),(91,12617810068),(92,1148550411231371409),(95,373894466150341238346555777106),(99,64985592678059274734174249),(108,1286293),(111,1220742),(114,15385147557460805148701),(115,1220741),(116,1466515),(117,1253525),(118,77078097730852168477679749),(120,1315075283132653572),(121,12013838485),(122,34155954870289455863308319),(142,126037490230686425585352805),(146,76171514123198722114912412),(155,33615797800456339924670011851176018378201472794641),(158,86871888371745),(163,118208037330984),(164,34156139364759488244080713),(168,123315045764145496264917058),(172,631424684080498632357886230676),(174,77078319244936979655761960),(179,1532083),(182,13872496543863264813144),(184,1085495065156059176),(193,140204444622888),(196,117655797940248),(206,1008892088639037473),(227,578500961378413922098512694472634754736194),(231,963880281621405785),(232,1121519462786007127),(236,487305287043602413890586590131697629077570),(238,11611185192),(240,11074052136),(244,14765670553),(255,96218475716648),(256,127005338427432),(257,127004801294376),(260,2535558722513623106095966696579104),(262,8855486620552901754921),(264,12685000861),(265,487305287043602413890328299680920874065986),(269,128103373414440),(270,14094467225),(272,42540468468895521170938003199712608390),(274,11946795156),(275,1044931881580167208),(280,1135012121404473492),(281,1693419987123494985),(284,12483674284),(290,140204578144404),(318,111225344864161882049978385),(319,10335994003),(329,132503030603816),(330,3969998171224803875597914797594037751300481028),(331,9445746397716005118153),(333,14430052485),(342,366468035024979071254777266264),(353,7707625169460289786079200776912924),(355,12617924761),(356,1026936177184415876),(363,1802387),(378,945840042776731741),(384,53802659772108899043024988),(386,16845668500),(391,14161313940),(396,9408623191348745543720),(397,16912449560),(407,123708817088665),(419,15101288601),(420,17114800353),(421,120956547809412),(441,16845865108),(446,126035977494082992298827836),(447,846760851578290216),(453,120959433736340),(455,13134644792563942072388),(467,1035953266741813312),(500,1148544363515273416),(506,1085494515534463016),(517,132506789158952),(519,1026930674324283456),(539,13208377720165559361615),(552,123709689569481),(556,15100780697),(563,3579060206902842753046),(570,139102583201856),(603,15828310771292187525152),(627,132506789404712),(636,1080989263015518272),(640,87421443301508),(707,1153061707440529568),(722,14631420108),(726,136905708085288),(734,747687707224186920),(735,309521584181288440345229762577),(736,140204444295208),(739,1612349146651205673),(740,309519165702428382435561971741),(789,114861087508177387602190381),(800,1085495067304075400),(801,107599010100150317097787465),(812,1135037413527748780),(904,309520072655047512089650978896),(932,1711436585126035516),(996,3350821),(1016,9798992004),(1028,14610298737421724516418),(1036,2924887),(1054,3416421),(1072,37783396443447944108728380),(1074,1108003719927357575),(1084,36574286151890077655572502),(1123,14832746653),(1159,17114800369),(1174,17114833145),(1189,1245305),(1191,111225787599526599590420497),(1204,126035128889807458127020068),(1298,111225344855152483302187025),(1308,1008923972396064832),(1317,3383639),(1320,3416445),(1334,140202162249881),(1353,1157562001888608320),(1361,8412697197792869286036),(1365,1157494381789249600),(1379,1049454175321366676),(1392,136905774579798),(1402,17181909207),(1418,3383655),(1465,9298167939327006572692),(1469,3514697),(1479,9408965512754617892927),(1482,3481969),(1493,85768416796697),(1571,10201071657),(1589,2031657),(1591,117658348609669),(1606,16712007895),(1611,138553766912117),(1622,812122821762973238486863740936),(1631,1117018059497611305),(1636,103366958002694580072947734),(1672,37887338706750910092812403509086060576),(1673,16644751479),(1681,1026936177184374916),(1692,111225787599528250737033264),(1698,2292179711696774801765023678332960),(1703,15436906723),(1769,107598678099293235598630948),(1775,309520676712101926535528972310),(1796,13208377720715449483311),(1845,9408965512752537133215),(1870,716156463525953600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742942 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x206c40f8969038d 0x119c6ef82091992 0xc3c0e9802b0982 0x31bc16486e908fa) (w 0x126c07580f700b6 0x8c000858b0e1a 0x5f40bf80288057 0xa607581ab0a02)) (q (w 0x1c9c2e7802b0021 0xa40e8818f05f2 0xc3878349125a 0x246426080268023) (w 0x282450a8a1913b6 0x940e880290022 0x24b409685cf0636 0x3ac39385ad0066))) (q (q (w 0x60c387805b0006 0x8c00380090692 0x86c3934011801a 0x1c004870f0022) (w 0x9649680068023 0x348c5b980ed1545 0xfa4013c159158e 0xc0c48483191a)) (q (w 0xa6011870f0e36 0x125c015ce6b118d 0x77437481670472 0x1c3c1b980b70152) (w 0xc14015838a805b 0x216c4a780048057 0x25a43fe881b108e 0xbe4108802b03a6)))) (q (q (q (w 0x16445e8367005a 0x13041c488bf0b92 0x17442c5802901ea 0xc6c46a800311ae) (w 0x233c4698449004a 0x4446e870f0b5a 0x8c00380090306 0x223425b80b48053)) (q (w 0xc342e48749039e 0x39c45e819d09ea 0x234c224802901b2 0x18e438785ad119e) (w 0x60c46e80250636 0x4446a80070012 0x2400383490046 0x1fc40ff8016800f))) (q (q (w 0x3a40ee81e10472 0xb34003400982ce 0x120c3878026800f 0x8c00183e9191a) (w 0x400389b28023 0x11b404183a6802f 0x6fc32c8d110526 0x4b4320852109ea)) (q (w 0x5c4485813d11d6 0x20404980eb006a 0x130c00d800b0aba 0x8c003899f0816) (w 0x5c00380b31296 0x26b400b800b1342 0x9600389af000e 0xbd417c86e9058d))))) (q (q (q (q (w 0x13e407582ad06fa 0x26940b688750d1e 0x2cc51c894b0046 0x942ae80071342) (w 0x26bc00b800b1a26 0xebc0214025800e 0x404037890a804f 0x190c0ec887901ee)) (q (w 0x232401389a70b16 0x2c4d0801b192e 0x1c20789a5135a 0xb540118001075e) (w 0x20f44d080b300b6 0x3c4398b1510ea 0x344c2668007134a 0x9e01180170016))) (q (q (w 0x1432184350091 0x2fa002c0010b16 0x1de4430827f0a2e 0x1fc411882f905de) (w 0x80c0f0800906fe 0x5c404282270472 0xfd427387150ce2 0x1ec1228005134e)) (q (w 0x325c26688c901d6 0x269400589a10036 0x23ac27a83af081e 0x1c4d688a70526) (w 0x23ac2df82d50046 0x292c58a8b7b004e 0x21d4439887d107a 0x2694059840f001e)))) (q (q (q (w 0x344c26683af00b6 0x1c00b800b1342 0x1600389af0046 0x5441b587c901e1) (w 0x18e421b838f1ba6 0x78407682208013 0x3a7408583410402 0x1c54003806f0632)) (q (w 0xdac00f8cac801f 0x7e37785f1099a 0x244d3800f1295 0xebc02d814d0586) (w 0x18ac12f8b150dde 0x1a5432d8a511a72 0x17c4224887b172a 0x2dec00f82951216))) (q (q (w 0x21cc525863910fa 0x26a41198875107a 0x133400589a1134a 0x52004c023000e) (w 0x18ac00488eb09ea 0x2e5469c869504be 0x21d443d883d14a2 0x11d43cb82330c72)) (q (w 0x26844d289a90166 0x1124347855d000e 0x344c01280050be2 0x26bc01180170016) (w 0x1e43204005800e 0x14d42b885a505ae 0x57420585870a7e 0x1c4d1899f0f0a)))))) (q (q (q (q (q (w 0x268400d8005135a 0x2600380170016 0x269c109852f10f1 0x4c043810101ca) (w 0x23ac12288a71216 0x3ac05c84590062 0x21d44398b151296 0x26b44d280b30466)) (q (w 0x6c64b805b1346 0x1c00b800b1342 0x1400480230002 0x252a004c007135e) (w 0x74c05b400f88b2 0x20f41be8dd305f2 0x1a0c1a140138c72 0x1b740b3876f0ee6))) (q (q (w 0x14fc14b84e90602 0xb9c13e8136802b 0x10c427783290cb6 0x11c1638301044a) (w 0x7a41a586e9009a 0x216c70480150af6 0x14fc2c58013108e 0x269c63788a70822)) (q (w 0x8412284510b4a 0xc400e8129025a 0x20419780eb068e 0x13e44d4800b00b6) (w 0x3c47586ef0d1e 0x8c00389a50c72 0x2cc23a899f1296 0x1400389a31342)))) (q (q (q (w 0x1600b800b0012 0x252c075811d0065 0x2694059823310ea 0x5c00580071342) (w 0x2400285f1075e 0x1600389af0046 0x1c00285c11365 0x2a4c39240098002)) (q (w 0x1c00289b30e1e 0x51c008400b8002 0x374a007c0d9000a 0x11f40e98cc91032) (w 0x269c4d284970716 0x26cc0c189ad0006 0x8c0008007000a 0xc0437484948023))) (q (q (w 0x2024044801109d2 0x1641b3836906d6 0xe2426081490e22 0x266c06c800f1342) (w 0xc4d3858b1352 0x1bcc3a0899f0892 0x2400589a50c72 0x26cc0c189ad1346)) (q (w 0x8c0008007000a 0x10443285bc801f 0x1bac06f8d4501e6 0x153c3b68b73027a) (w 0x2bd409283e90a2e 0x17443878d4f0906 0x11244d28003134e 0x26cc0c189ad133e))))) (q (q (q (q (w 0x400389a3000a 0x1ba418040118046 0x269c4d280eb043a 0x26cc0c189ad0006) (w 0x8c0008007000a 0x23245d58054802b 0xdac4048089002a 0x1c4402c836706d2)) (q (w 0x26841c484c10292 0x3c47584f50022 0x2c3a086f30c72 0x17442c589a91336) (w 0xc4d3870b134a 0x26b4004899f0892 0x268c00289b30306 0xd240118001000e))) (q (q (w 0x400280071366 0x172003cc6b000b 0x6414d8a6d018e 0x12004c0050906) (w 0xb44002400b8596 0x400589b2801f 0x144878c6a8023 0x2c4d640118022)) (q (w 0xc50440118022 0x1465f85e90bba 0x2410640158046 0x26cc4d088c90e4e) (w 0xc00580110d1e 0x14011800715c2 0xb02004c00f0002 0x2dcc07b84d9171e)))) (q (q (q (w 0x229c1e78077001a 0x171c512821d0cb6 0xa6437186e901d2 0xc043ee884710b6) (w 0x1bcc31c84e90026 0x24b41068aab015e 0x5407587270e4a 0x26cc38789a50e36)) (q (w 0x4434789a30e12 0xc4d381f90012 0x4002800b000e 0x140058c470046) (w 0x26cc1a480068007 0x80030016 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h64 h91 h96 h106 h108 h122
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2742942 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3656,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,Z4137,Z969,Z969⟩,(R u101 Z1933 101),Z2679⟩,⟨⟨Z187,Z3868,Z187,Z187⟩,Z1200,(R u57 Z2080 57),Z2851⟩,⟨⟨(R u27 Z531 27),Z3960,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1507,(R u106 Z2362 106),(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z759,Z4036,Z759,Z759⟩,Z1761,(R Z2483 u108 108),Z3295⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1037 u92 92),Z4155,(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R u101 Z1986 101),Z2696⟩,⟨⟨Z334,Z3896,Z334,Z334⟩,(R u121 Z1271 121),Z2181,Z2897⟩,⟨⟨Z602,Z3979,Z602,Z602⟩,Z1544,Z2389,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z791,(R Z4069 u96 96),Z791,Z791⟩,Z1809,Z2580,Z3322⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3780,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),Z2024,Z2768⟩,⟨⟨Z404,Z3920,Z404,Z404⟩,(R u27 Z1367 27),Z2228,(R u57 Z2917 57)⟩,⟨⟨Z657,Z3999,Z657,Z657⟩,Z1599,Z2417,Z3158⟩,⟨⟨Z830,Z4089,Z830,Z830⟩,Z1843,Z2630,Z3465⟩⟩,⟨⟨⟨Z162,Z3830,Z162,Z162⟩,(R u21 Z1142 21),Z2050,Z2813⟩,⟨⟨Z496,Z3938,Z496,Z496⟩,(R u28 Z1411 28),(R u101 Z2317 101),(R u121 Z2940 121)⟩,⟨⟨Z704,Z4016,Z704,Z704⟩,(R u101 (R u65 Z1698 65) 101),Z2453,(R Z3232 u64 64)⟩,⟨⟨Z923,Z4110,Z923,Z923⟩,(R u101 Z1890 101),Z2656,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z984 u91 91),Z4141,(R Z984 u91 91),(R Z984 u91 91)⟩,(R u101 Z1937 101),Z2683⟩,⟨⟨Z284,Z3876,Z284,Z284⟩,Z1215,(R u121 Z2102 121),Z2855⟩,⟨⟨Z542,Z3964,Z542,Z542⟩,Z1514,Z2369,(R u57 Z3013 57)⟩,⟨⟨Z772,Z4041,Z772,Z772⟩,Z1773,(R Z2487 u108 108),Z3302⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z4161,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,(R u101 Z1997 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z352 u69 69),Z3904,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1322,Z2193,Z2902⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z3983,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,(R Z1550 u96 96),Z2394,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z797,(R Z4073 u96 96),Z797,Z797⟩,Z1813,(R Z2589 u122 122),Z3331⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3787,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),Z2028,Z2791⟩,⟨⟨(R u65 Z443 65),(R Z3925 u96 96),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u28 (R u27 Z1398 27) 28),Z2232,(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),Z4003,(R Z669 u69 69),(R Z669 u69 69)⟩,(R (R Z1604 u91 91) u96 96),Z2424,(R Z3182 u64 64)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4097,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1850,Z2644,Z3496⟩⟩,⟨⟨⟨Z175,Z3835,Z175,Z175⟩,(R u85 Z1157 85),Z2054,Z2824⟩,⟨⟨(R u106 Z500 106),Z3944,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u21 Z1449 21),Z2329,(R u121 Z2944 121)⟩,⟨⟨Z713,Z4021,Z713,Z713⟩,Z1724,(R Z2459 u64 64),(R Z3236 u64 64)⟩,⟨⟨Z927,Z4124,Z927,Z927⟩,(R u101 Z1895 101),Z2660,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1012,Z4146,Z1012,Z1012⟩,Z1958,Z2687⟩,⟨⟨(R Z296 u69 69),Z3880,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1224,(R (R (R u106 Z2164 106) u108 108) u122 122),Z2862⟩,⟨⟨Z551,Z3969,Z551,Z551⟩,Z1518,(R u106 Z2373 106),(R u121 Z3027 121)⟩,⟨⟨Z780,Z4045,Z780,Z780⟩,Z1787,Z2541,(R Z3313 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1066 85),Z4165,(R u85 Z1066 85),(R u85 Z1066 85)⟩,Z2009,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z378,Z3910,Z378,Z378⟩,(R (R Z1338 u92 92) u122 122),Z2213,Z2907⟩,⟨⟨Z619,Z3989,Z619,Z619⟩,(R u27 Z1559 27),Z2401,(R u57 Z3112 57)⟩,⟨⟨Z808,(R Z4077 u96 96),Z808,Z808⟩,Z1819,Z2594,Z3352⟩⟩,⟨⟨⟨Z139,Z3820,Z139,Z139⟩,(R u85 Z1110 85),Z2042,Z2796⟩,⟨⟨(R u65 Z450 65),Z3930,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u28 (R u27 Z1402 27) 28),Z2242,(R u57 Z2927 57)⟩,⟨⟨Z678,Z4008,Z678,Z678⟩,(R u28 Z1623 28),Z2428,Z3200⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4101,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R Z1865 u108 108),Z2648,Z3521⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,(R u85 Z1170 85),Z2058,Z2837⟩,⟨⟨(R u106 Z504 106),Z3951,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u85 Z1487 85),Z2343,(R u57 Z2950 57)⟩,⟨⟨Z724,Z4026,Z724,Z724⟩,(R u106 Z1749 106),Z2465,Z3259⟩,⟨⟨Z932,Z4129,Z932,Z932⟩,(R u101 (R Z1904 u69 69) 101),Z2664,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3716,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1028,Z4150,Z1028,Z1028⟩,(R u37 Z1971 37),Z2691⟩,⟨⟨(R Z323 u5 5),Z3884,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1235,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z2884 u64 64)⟩,⟨⟨Z565,Z3974,Z565,Z565⟩,Z1532,Z2383,(R u121 Z3039 121)⟩,⟨⟨Z786,Z4049,Z786,Z786⟩,Z1799,Z2564,Z3317⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,Z2764⟩,⟨⟨Z400,Z3916,Z400,Z400⟩,(R u28 (R u27 Z1347 27) 28),(R Z2218 u108 108),Z2911⟩,⟨⟨Z647,Z3993,Z647,Z647⟩,Z1569,Z2413,(R u121 Z3137 121)⟩,⟨⟨Z816,Z4084,Z816,Z816⟩,Z1839,Z2619,Z3424⟩⟩,⟨⟨⟨Z156,Z3826,Z156,Z156⟩,(R u21 Z1130 21),Z2046,Z2804⟩,⟨⟨Z488,Z3934,Z488,Z488⟩,(R u28 Z1406 28),(R u101 Z2304 101),(R u121 Z2936 121)⟩,⟨⟨Z694,Z4012,Z694,Z694⟩,(R u37 (R u1 Z1672 1) 37),Z2433,(R Z3207 u122 122)⟩,⟨⟨Z903,Z4106,Z903,Z903⟩,(R Z1869 u108 108),Z2652,Z3570⟩⟩,⟨⟨⟨Z183,Z3861,Z183,Z183⟩,Z1196,Z2062,Z2841⟩,⟨⟨Z516,Z3956,Z516,Z516⟩,Z1500,(R Z2354 u42 42),Z2999⟩,⟨⟨Z753,Z4031,Z753,Z753⟩,Z1754,Z2475,Z3263⟩,⟨⟨(R u27 Z945 27),Z4133,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1910 37),Z2675,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3658,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4138,Z972,Z972⟩,(R u101 Z1934 101),Z2680⟩,⟨⟨Z188,Z3873,Z188,Z188⟩,Z1201,(R u121 (R u106 Z2093 106) 121),Z2852⟩,⟨⟨(R u27 Z532 27),Z3961,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1510,(R u106 Z2366 106),(R u57 Z3010 57)⟩,⟨⟨Z762,Z4037,Z762,Z762⟩,Z1765,(R Z2484 u108 108),Z3296⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3724,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1039 u92 92),Z4156,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u101 Z1987 101),Z2697⟩,⟨⟨Z336,Z3900,Z336,Z336⟩,(R Z1282 u91 91),Z2188,Z2899⟩,⟨⟨(R Z612 u92 92),Z3980,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1545,Z2390,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z792,(R Z4070 u96 96),Z792,Z792⟩,Z1810,Z2583,Z3325⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3782,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),Z2025,Z2770⟩,⟨⟨Z405,Z3921,Z405,Z405⟩,(R u28 (R u27 Z1395 27) 28),Z2229,(R u57 Z2919 57)⟩,⟨⟨(R Z665 u69 69),Z4000,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1600 u91 91) u96 96),Z2418,(R Z3179 u64 64)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4092,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1844,Z2641,Z3467⟩⟩,⟨⟨⟨Z172,Z3831,Z172,Z172⟩,(R u21 Z1144 21),Z2051,Z2814⟩,⟨⟨Z497,Z3939,Z497,Z497⟩,(R u28 Z1413 28),(R u101 Z2320 101),(R u121 Z2941 121)⟩,⟨⟨Z707,Z4017,Z707,Z707⟩,(R u101 (R u65 Z1703 65) 101),(R Z2456 u64 64),(R Z3233 u64 64)⟩,⟨⟨Z924,Z4111,Z924,Z924⟩,(R u101 Z1891 101),Z2657,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z988 u91 91),Z4143,(R Z988 u91 91),(R Z988 u91 91)⟩,(R u101 Z1938 101),Z2684⟩,⟨⟨Z287,Z3877,Z287,Z287⟩,Z1218,(R u121 Z2106 121),Z2856⟩,⟨⟨Z543,(R Z3966 u96 96),Z543,Z543⟩,Z1515,Z2370,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z773,Z4042,Z773,Z773⟩,Z1774,(R u57 Z2490 57),Z3304⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1060 85),Z4162,(R u85 Z1060 85),(R u85 Z1060 85)⟩,(R u101 Z1998 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z359,Z3906,Z359,Z359⟩,Z1331,Z2194,Z2903⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z3984,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,Z1553,Z2395,Z3105⟩,⟨⟨Z804,(R Z4074 u96 96),Z804,Z804⟩,Z1814,(R Z2591 u122 122),Z3339⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3789,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1107 85),Z2029,Z2792⟩,⟨⟨(R u65 Z446 65),Z3926,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u28 (R u27 Z1399 27) 28),Z2233,(R u57 Z2924 57)⟩,⟨⟨(R Z670 u69 69),Z4004,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1608,Z2425,(R Z3184 u64 64)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4098,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1851,Z2645,Z3510⟩⟩,⟨⟨⟨Z176,Z3837,Z176,Z176⟩,(R u85 Z1159 85),Z2055,Z2829⟩,⟨⟨(R u106 Z501 106),(R Z3946 u96 96),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u21 Z1456 21),Z2332,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z719,Z4022,Z719,Z719⟩,Z1728,(R Z2460 u64 64),Z3237⟩,⟨⟨Z928,Z4125,Z928,Z928⟩,(R u101 Z1896 101),Z2661,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1016,Z4147,Z1016,Z1016⟩,(R u37 Z1959 37),Z2688⟩,⟨⟨(R Z297 u69 69),Z3881,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1227,(R (R (R u106 Z2166 106) u108 108) u122 122),Z2869⟩,⟨⟨Z556,Z3971,Z556,Z556⟩,Z1519,(R u106 Z2374 106),(R u121 Z3028 121)⟩,⟨⟨Z781,Z4046,Z781,Z781⟩,Z1796,Z2560,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1068 85),Z4166,(R u85 Z1068 85),(R u85 Z1068 85)⟩,Z2011,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z386,Z3913,Z386,Z386⟩,(R Z1339 u122 122),Z2214,Z2908⟩,⟨⟨Z621,Z3990,Z621,Z621⟩,(R u27 Z1560 27),Z2409,(R u57 Z3117 57)⟩,⟨⟨Z810,(R Z4078 u96 96),Z810,Z810⟩,Z1820,Z2615,Z3384⟩⟩,⟨⟨⟨Z141,Z3821,Z141,Z141⟩,(R u85 Z1111 85),Z2043,Z2797⟩,⟨⟨Z455,Z3931,Z455,Z455⟩,(R u28 (R u27 Z1403 27) 28),Z2243,(R u57 Z2928 57)⟩,⟨⟨Z681,Z4009,Z681,Z681⟩,(R Z1630 u64 64),Z2430,Z3204⟩,⟨⟨Z883,Z4102,Z883,Z883⟩,(R Z1866 u108 108),Z2649,Z3524⟩⟩,⟨⟨⟨Z180,Z3858,Z180,Z180⟩,Z1180,Z2059,Z2838⟩,⟨⟨(R u106 Z505 106),Z3952,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u85 Z1490 85),Z2344,(R u57 Z2951 57)⟩,⟨⟨Z747,Z4027,Z747,Z747⟩,Z1750,Z2469,Z3260⟩,⟨⟨Z934,Z4130,Z934,Z934⟩,Z1905,Z2665,Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3718,Z35,Z35⟩,⟨Z1031,Z4151,Z1031,Z1031⟩,(R u37 Z1974 37),Z2692⟩,⟨⟨Z331,Z3885,Z331,Z331⟩,(R u57 (R u27 Z1239 27) 57),Z2170,(R Z2885 u64 64)⟩,⟨⟨Z592,Z3976,Z592,Z592⟩,Z1533,Z2385,Z3052⟩,⟨⟨Z787,(R Z4065 u96 96),Z787,Z787⟩,Z1800,Z2565,Z3318⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3775,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1077 21),Z2020,Z2765⟩,⟨⟨Z401,Z3917,Z401,Z401⟩,(R u28 (R u27 Z1349 27) 28),(R Z2219 u108 108),(R u57 Z2914 57)⟩,⟨⟨Z648,Z3994,Z648,Z648⟩,(R u27 Z1571 27),Z2414,(R u121 Z3138 121)⟩,⟨⟨Z821,Z4085,Z821,Z821⟩,Z1840,Z2620,Z3430⟩⟩,⟨⟨⟨Z159,Z3827,Z159,Z159⟩,(R u21 Z1131 21),Z2047,Z2806⟩,⟨⟨(R u106 Z489 106),Z3935,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u28 Z1407 28),(R u101 Z2307 101),(R u121 Z2937 121)⟩,⟨⟨Z698,Z4013,Z698,Z698⟩,(R u37 (R u1 Z1677 1) 37),Z2434,(R Z3209 u122 122)⟩,⟨⟨Z904,Z4107,Z904,Z904⟩,(R Z1870 u108 108),Z2653,Z3572⟩⟩,⟨⟨⟨Z184,Z3862,Z184,Z184⟩,Z1197,Z2063,Z2842⟩,⟨⟨(R u27 Z518 27),Z3957,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1503,(R u106 Z2356 106),(R u57 Z3000 57)⟩,⟨⟨Z754,Z4032,Z754,Z754⟩,(R u106 Z1755 106),Z2477,Z3291⟩,⟨⟨(R u27 Z954 27),Z4134,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1911 37),Z2676,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3661,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z981,Z4139,Z981,Z981⟩,(R u101 Z1935 101),Z2681⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,Z1202,(R u121 (R u106 Z2096 106) 121),Z2853⟩,⟨⟨Z534,Z3962,Z534,Z534⟩,Z1512,(R u106 Z2367 106),(R u57 Z3011 57)⟩,⟨⟨Z763,Z4038,Z763,Z763⟩,Z1770,Z2485,Z3298⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1040 u92 92),Z4157,(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u101 Z1995 101),Z2700⟩,⟨⟨Z343,Z3901,Z343,Z343⟩,Z1288,Z2191,Z2900⟩,⟨⟨(R Z613 u108 108),Z3981,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1546,Z2391,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z793,(R Z4071 u96 96),Z793,Z793⟩,Z1811,Z2586,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3784,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),Z2026,Z2771⟩,⟨⟨(R u65 Z434 65),Z3922,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u28 (R u27 Z1396 27) 28),Z2230,(R u57 Z2921 57)⟩,⟨⟨(R Z666 u69 69),Z4001,(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1601 u91 91) u96 96),Z2420,(R Z3180 u64 64)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4094,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1847,Z2642,Z3488⟩⟩,⟨⟨⟨Z173,Z3832,Z173,Z173⟩,(R u21 Z1145 21),Z2052,Z2815⟩,⟨⟨(R u106 Z498 106),Z3940,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u28 Z1414 28),(R u101 Z2322 101),(R u121 Z2942 121)⟩,⟨⟨Z709,(R Z4019 u96 96),Z709,Z709⟩,(R u101 (R u65 Z1704 65) 101),Z2457,(R Z3234 u64 64)⟩,⟨⟨Z925,Z4112,Z925,Z925⟩,(R u101 Z1892 101),Z2658,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z989,Z4144,Z989,Z989⟩,(R u101 Z1939 101),Z2685⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,Z1220,(R u121 Z2109 121),Z2858⟩,⟨⟨Z545,Z3967,Z545,Z545⟩,Z1516,Z2371,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z775,Z4043,Z775,Z775⟩,Z1782,(R u121 Z2516 121),Z3307⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1062 85),Z4163,(R u85 Z1062 85),(R u85 Z1062 85)⟩,(R u101 Z1999 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z360,Z3908,Z360,Z360⟩,(R (R Z1336 u92 92) u122 122),Z2195,Z2905⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z3987 u96 96),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R u27 Z1554 27),Z2399,(R u57 Z3106 57)⟩,⟨⟨Z805,(R Z4075 u96 96),Z805,Z805⟩,Z1817,(R Z2592 u122 122),Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3791,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1108 85),Z2030,Z2793⟩,⟨⟨(R u65 Z447 65),Z3927,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u28 (R u27 Z1400 27) 28),Z2240,(R u57 Z2925 57)⟩,⟨⟨Z671,Z4005,Z671,Z671⟩,(R u28 Z1617 28),Z2426,Z3188⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4099,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1856,Z2646,Z3517⟩⟩,⟨⟨⟨Z177,Z3839,Z177,Z177⟩,(R u85 Z1166 85),Z2056,Z2830⟩,⟨⟨Z502,Z3947,Z502,Z502⟩,(R u85 Z1475 85),Z2333,(R u57 Z2947 57)⟩,⟨⟨Z720,Z4024,Z720,Z720⟩,(R Z1734 u42 42),(R Z2461 u64 64),Z3240⟩,⟨⟨Z929,Z4126,Z929,Z929⟩,(R u101 Z1898 101),Z2662,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3680,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1018,Z4148,Z1018,Z1018⟩,(R u37 Z1960 37),Z2689⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1230 u96 96),(R (R (R u106 Z2167 106) u108 108) u122 122),(R Z2880 u64 64)⟩,⟨⟨(R Z559 u91 91),Z3972,(R Z559 u91 91),(R Z559 u91 91)⟩,Z1520,Z2379,(R u121 Z3036 121)⟩,⟨⟨Z784,Z4047,Z784,Z784⟩,Z1797,Z2562,(R Z3315 u96 96)⟩⟩,⟨⟨⟨Z87,Z3762,Z87,Z87⟩,⟨(R u85 Z1069 85),Z4167,(R u85 Z1069 85),(R u85 Z1069 85)⟩,Z2016,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z397,Z3914,Z397,Z397⟩,(R (R Z1340 u92 92) u122 122),Z2215,Z2909⟩,⟨⟨Z622,Z3991,Z622,Z622⟩,Z1563,Z2411,(R u57 Z3118 57)⟩,⟨⟨Z812,Z4079,Z812,Z812⟩,Z1823,Z2616,Z3390⟩⟩,⟨⟨⟨Z150,Z3823,Z150,Z150⟩,(R u85 Z1112 85),Z2044,Z2802⟩,⟨⟨Z459,Z3932,Z459,Z459⟩,(R u28 (R u27 Z1404 27) 28),Z2276,(R u57 Z2929 57)⟩,⟨⟨Z684,Z4010,Z684,Z684⟩,Z1659,Z2431,(R Z3205 u122 122)⟩,⟨⟨Z899,Z4104,Z899,Z899⟩,Z1867,Z2650,Z3525⟩⟩,⟨⟨⟨Z181,Z3859,Z181,Z181⟩,Z1182,Z2060,Z2839⟩,⟨⟨Z506,Z3953,Z506,Z506⟩,(R u85 Z1493 85),Z2345,(R u57 Z2953 57)⟩,⟨⟨Z749,Z4029,Z749,Z749⟩,(R u106 Z1752 106),Z2470,Z3261⟩,⟨⟨Z936,Z4131,Z936,Z936⟩,(R u37 Z1906 37),Z2666,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1034,Z4152,Z1034,Z1034⟩,Z1983,Z2693⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R u57 (R u27 Z1248 27) 57),Z2175,Z2888⟩,⟨⟨Z593,Z3977,Z593,Z593⟩,Z1536,Z2387,(R Z3073 u64 64)⟩,⟨⟨Z789,(R Z4066 u96 96),Z789,Z789⟩,Z1801,Z2567,Z3319⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3776,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1078 21),Z2022,Z2766⟩,⟨⟨Z402,Z3918,Z402,Z402⟩,(R u27 Z1352 27),(R Z2220 u108 108),(R u57 Z2915 57)⟩,⟨⟨Z651,Z3997,Z651,Z651⟩,(R u27 Z1572 27),Z2415,(R u121 Z3143 121)⟩,⟨⟨(R Z824 u96 96),Z4086,(R Z824 u96 96),(R Z824 u96 96)⟩,Z1841,Z2626,Z3458⟩⟩,⟨⟨⟨Z160,Z3828,Z160,Z160⟩,(R u21 Z1132 21),Z2048,Z2811⟩,⟨⟨(R u106 Z492 106),Z3936,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u28 Z1409 28),(R u101 Z2310 101),(R u121 Z2938 121)⟩,⟨⟨Z701,Z4014,Z701,Z701⟩,(R u37 (R u1 Z1678 1) 37),Z2435,(R Z3210 u122 122)⟩,⟨⟨Z920,Z4108,Z920,Z920⟩,(R u37 (R Z1888 u5 5) 37),Z2654,Z3574⟩⟩,⟨⟨⟨Z185,Z3863,Z185,Z185⟩,Z1198,Z2064,Z2849⟩,⟨⟨(R u27 Z522 27),Z3958,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1504,Z2358,(R u57 Z3001 57)⟩,⟨⟨Z756,Z4033,Z756,Z756⟩,(R u106 Z1756 106),Z2481,Z3292⟩,⟨⟨(R u27 Z956 27),Z4135,(R u27 Z956 27),(R u27 Z956 27)⟩,Z1931,Z2677,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z983 u91 91),Z4140,(R Z983 u91 91),(R Z983 u91 91)⟩,(R u101 Z1936 101),Z2682⟩,⟨⟨Z262,Z3875,Z262,Z262⟩,Z1214,(R u121 (R u106 Z2100 106) 121),Z2854⟩,⟨⟨Z539,Z3963,Z539,Z539⟩,Z1513,(R u106 Z2368 106),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z764,Z4040,Z764,Z764⟩,Z1771,(R Z2486 u108 108),Z3301⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1041 u92 92),Z4159,(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u101 Z1996 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z344,(R Z3903 u96 96),Z344,Z344⟩,Z1313,Z2192,Z2901⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z3982,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,(R Z1547 u96 96),Z2392,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z796,(R Z4072 u96 96),Z796,Z796⟩,Z1812,(R Z2588 u122 122),Z3328⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3786,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1105 85),Z2027,Z2790⟩,⟨⟨(R u65 Z437 65),Z3923,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 (R u27 Z1397 27) 28),Z2231,(R u57 Z2922 57)⟩,⟨⟨(R Z668 u69 69),Z4002,(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1602 u91 91) u96 96),Z2421,(R Z3181 u64 64)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4095,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1848,Z2643,Z3491⟩⟩,⟨⟨⟨Z174,Z3833,Z174,Z174⟩,(R u85 Z1156 85),Z2053,Z2823⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,Z1447,Z2325,(R u121 Z2943 121)⟩,⟨⟨Z711,Z4020,Z711,Z711⟩,Z1712,(R Z2458 u64 64),(R Z3235 u64 64)⟩,⟨⟨Z926,Z4113,Z926,Z926⟩,(R u101 Z1894 101),Z2659,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z994 28),Z4145,(R u28 Z994 28),(R u28 Z994 28)⟩,(R u101 Z1941 101),Z2686⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,Z1221,(R u106 Z2161 106),Z2859⟩,⟨⟨Z547,Z3968,Z547,Z547⟩,Z1517,(R u106 Z2372 106),(R u121 Z3026 121)⟩,⟨⟨Z777,Z4044,Z777,Z777⟩,Z1785,Z2537,(R Z3312 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1064 85),Z4164,(R u85 Z1064 85),(R u85 Z1064 85)⟩,(R u101 Z2000 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z365,Z3909,Z365,Z365⟩,(R (R Z1337 u92 92) u122 122),Z2196,Z2906⟩,⟨⟨Z618,(R Z3988 u96 96),Z618,Z618⟩,Z1557,Z2400,(R u57 Z3111 57)⟩,⟨⟨Z807,(R Z4076 u96 96),Z807,Z807⟩,Z1818,(R Z2593 u122 122),Z3351⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3792,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1109 85),Z2031,Z2794⟩,⟨⟨(R u65 Z449 65),Z3928,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u28 (R u27 Z1401 27) 28),Z2241,(R u57 Z2926 57)⟩,⟨⟨Z674,Z4006,Z674,Z674⟩,(R u28 Z1618 28),Z2427,Z3199⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4100,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1860,Z2647,Z3519⟩⟩,⟨⟨⟨Z178,Z3840,Z178,Z178⟩,(R u85 Z1168 85),Z2057,Z2832⟩,⟨⟨(R u106 Z503 106),Z3949,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u85 Z1481 85),Z2339,(R u57 Z2948 57)⟩,⟨⟨Z723,Z4025,Z723,Z723⟩,(R Z1737 u42 42),Z2464,Z3258⟩,⟨⟨Z930,Z4128,Z930,Z930⟩,(R u101 Z1901 101),Z2663,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3686,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z4149,Z1027,Z1027⟩,(R u37 Z1961 37),Z2690⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,(R Z1232 u96 96),(R (R u106 Z2168 106) u122 122),(R Z2881 u64 64)⟩,⟨⟨(R Z564 u91 91),Z3973,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1521,Z2382,(R u121 Z3037 121)⟩,⟨⟨Z785,Z4048,Z785,Z785⟩,Z1798,Z2563,(R Z3316 u96 96)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1073 85),Z2017,Z2753⟩,⟨⟨Z399,Z3915,Z399,Z399⟩,(R u28 (R u27 Z1346 27) 28),(R Z2217 u108 108),Z2910⟩,⟨⟨Z645,Z3992,Z645,Z645⟩,(R u27 Z1566 27),Z2412,(R u121 Z3132 121)⟩,⟨⟨Z814,Z4083,Z814,Z814⟩,Z1829,Z2618,Z3399⟩⟩,⟨⟨⟨Z154,Z3825,Z154,Z154⟩,Z1129,Z2045,Z2803⟩,⟨⟨Z486,Z3933,Z486,Z486⟩,(R u28 Z1405 28),Z2299,(R u121 Z2935 121)⟩,⟨⟨Z687,Z4011,Z687,Z687⟩,(R u37 (R u1 Z1666 1) 37),Z2432,(R Z3206 u122 122)⟩,⟨⟨Z901,Z4105,Z901,Z901⟩,(R Z1868 u108 108),Z2651,Z3563⟩⟩,⟨⟨⟨Z182,Z3860,Z182,Z182⟩,Z1191,Z2061,Z2840⟩,⟨⟨Z512,Z3954,Z512,Z512⟩,Z1496,Z2349,(R u57 Z2955 57)⟩,⟨⟨Z751,Z4030,Z751,Z751⟩,(R u106 Z1753 106),Z2471,Z3262⟩,⟨⟨Z943,Z4132,Z943,Z943⟩,(R u37 Z1908 37),Z2667,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1036 u92 92),Z4153,(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u101 Z1985 101),Z2694⟩,⟨⟨Z333,Z3895,Z333,Z333⟩,(R u121 Z1268 121),Z2179,Z2891⟩,⟨⟨Z596,Z3978,Z596,Z596⟩,Z1543,Z2388,Z3083⟩,⟨⟨Z790,(R Z4067 u96 96),Z790,Z790⟩,Z1808,Z2579,Z3321⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3778,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1081 21),Z2023,Z2767⟩,⟨⟨Z403,Z3919,Z403,Z403⟩,(R u27 Z1358 27),(R Z2221 u108 108),(R u57 Z2916 57)⟩,⟨⟨Z656,Z3998,Z656,Z656⟩,Z1595,Z2416,(R u121 Z3144 121)⟩,⟨⟨(R Z827 u96 96),Z4087,(R Z827 u96 96),(R Z827 u96 96)⟩,Z1842,Z2627,Z3462⟩⟩,⟨⟨⟨Z161,Z3829,Z161,Z161⟩,(R u21 Z1133 21),Z2049,Z2812⟩,⟨⟨(R u106 Z495 106),Z3937,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u28 Z1410 28),(R u101 Z2311 101),(R u121 Z2939 121)⟩,⟨⟨Z703,Z4015,Z703,Z703⟩,(R u101 (R u65 Z1692 65) 101),Z2444,Z3211⟩,⟨⟨Z922,Z4109,Z922,Z922⟩,(R u101 Z1889 101),Z2655,Z3577⟩⟩,⟨⟨⟨Z186,Z3866,Z186,Z186⟩,Z1199,(R u57 Z2076 57),Z2850⟩,⟨⟨(R u27 Z528 27),Z3959,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1506,(R u106 Z2361 106),(R u57 Z3002 57)⟩,⟨⟨Z757,(R Z4035 u96 96),Z757,Z757⟩,(R u106 Z1758 106),(R Z2482 u108 108),Z3293⟩,⟨⟨Z968,Z4136,Z968,Z968⟩,(R u101 Z1932 101),Z2678,Z3654⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
