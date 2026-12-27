import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2713732 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (lf 1351843) (lf 8486466157489704943750) (lf 16577781943)) (node (node (lf 110511187370119) (lf 117659824472116) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 51132995510293) (lf 3522833)) (node (node (lf 46731190509573) (lf 136352864600136) (lf 46731190509573) (lf 46731190509573)) (lf 136901614297241) (lf 53332555702301) (lf 3375433)) (node (lf 102815008776339) (lf 106115691307167) (lf 196819964190758) (lf 85771570872336))) (node (node (node (lf 1409392645) (lf 12214255651) (lf 1409392645) (lf 1409392645)) (lf 125906229436549) (lf 12175328519692063703106) (lf 16980598973)) (node (node (lf 95118293082253) (lf 125356540198966) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 122610110881943) (lf 3522845)) (node (node (lf 47832446984199) (lf 15772336214) (lf 47832446984199) (lf 47832446984199)) (lf 12819325083) (lf 1826911) (lf 3473751)) (node (lf 103914654638235) (lf 175926223028272) (lf 1876137) (lf 136349106503696))) (node (node (node (lf 1543626759) (lf 15436374118) (lf 1543626759) (lf 1543626759)) (lf 96218610196615) (lf 100344827939109294114897932) (lf 2072825)) (node (node (lf 113811198828687) (lf 15772155968) (lf 113811198828687) (lf 113811198828687)) (lf 12282388627) (lf 119311441666201) (lf 3522857)) (node (node (lf 118208171532423) (lf 139653278580836) (lf 118208171532423) (lf 118208171532423)) (lf 103916399665309) (lf 123710025195679) (lf 3359079)) (node (lf 10551960982613777399822) (lf 46734143692805) (lf 69826438291535) (lf 123155503644696))) (node (node (node (lf 22541666164743) (lf 116559507521576) (lf 22541666164743) (lf 22541666164743)) (lf 1333091880732508168) (lf 14966972559) (lf 3293443)) (node (node (lf 1543675923) (lf 1925187) (lf 1543675923) (lf 1543675923)) (lf 170428463505430) (lf 14967087323) (lf 3506487)) (node (lf 119307280507017) (lf 35738356211759) (lf 1585320401457348688) (lf 3449251)) (node (lf 123705863954585) (lf 47833655336967) (lf 991333) (lf 116558702215196)))) (node (node (node (node (lf 1335429) (lf 123155906297886) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 12101424440460528091144) (lf 2040055)) (node (node (lf 92919001325701) (lf 12080472116) (lf 92919001325701) (lf 92919001325701)) (lf 7315365933) (lf 990910679573217476) (lf 3277079)) (node (node (lf 30238247673875) (lf 123159530176596) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280857) (lf 123709890978005) (lf 3539273)) (node (lf 981886983818403986) (lf 105015642808479) (lf 15503777959) (lf 98965710602256))) (node (node (node (lf 9463472261) (lf 1335363) (lf 9463472261) (lf 9463472261)) (lf 8412526040113556504708) (lf 1695939) (lf 69826438225983)) (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (lf 104465350049934) (lf 9076798002144061571270) (lf 3178789)) (node (node (lf 100615582834835) (lf 125359358771296) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026805) (lf 53332690001999) (lf 3178845)) (node (lf 121508719763613) (lf 869299194305118368) (lf 2040009) (lf 86871619387416))) (node (node (node (lf 9597689991) (lf 16643981347) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 120960037978252) (lf 2072769)) (node (node (lf 44533509398537) (lf 13422362691) (lf 44533509398537) (lf 44533509398537)) (lf 1387141674136010772) (lf 123709622493337) (lf 3260715)) (node (node (lf 7895918115861830975622) (lf 138553901154406) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115557138589) (lf 123710025097375) (lf 3178861)) (node (lf 7010483411371519295630) (lf 117111747322053) (lf 2056439) (lf 15771828248))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 53331750395977) (lf 3416479)) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (lf 7010591510958326464662) (lf 16846151899) (lf 3375425)) (node (lf 972865490711134344) (lf 69823350956079) (lf 193520556802128) (lf 3187075)) (node (lf 106113677893785) (lf 98531217785703672605851654) (lf 1024085) (lf 126454307012636)))) (node (node (node (node (lf 1597575) (lf 15771877406) (lf 1597575) (lf 1597575)) (lf 55528088969221) (lf 119310502125765) (lf 16980599003)) (node (node (lf 110512261243017) (lf 139650057355316) (lf 110512261243017) (lf 110512261243017)) (lf 103365704188044) (lf 120960776315076) (lf 3424537)) (node (node (lf 47830836387863) (lf 15772319828) (lf 47830836387863) (lf 47830836387863)) (lf 9150449853405433495704) (lf 123709890928845) (lf 3260747)) (node (lf 51131384569883) (lf 7084410014100092207262) (lf 15504023753) (lf 109960827043856))) (node (node (node (lf 13221601413) (lf 14227767331) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 1925339) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (lf 35737416605713) (lf 9076798002144061472918) (lf 3211559)) (node (node (lf 118208171548823) (lf 136354475212896) (lf 118208171548823) (lf 118208171548823)) (lf 35738221977629) (lf 53332689936415) (lf 3318163)) (node (lf 990895282853224602) (lf 1614019) (lf 1925227) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 17046683683) (lf 10134610055) (lf 10134610055)) (lf 6715398561535624495238) (lf 7449747535) (lf 1843393)) (node (node (lf 10035389090457605734408) (lf 14362001475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 103366442524850) (lf 136903761928345) (lf 3211569)) (node (node (lf 153933305790484) (lf 16912449643) (lf 153933305790484) (lf 153933305790484)) (lf 139100905971885) (lf 140202699579599) (lf 3285391)) (node (lf 8191210140627843072142) (lf 117111747289221) (lf 2056419) (lf 86871887822876))) (node (node (node (lf 40133852274697) (lf 138549740404776) (lf 40133852274697) (lf 40133852274697)) (lf 1532077) (lf 12396644407632502292496) (lf 3547567)) (node (node (lf 46730922074131) (lf 17047249022) (lf 46730922074131) (lf 46730922074131)) (lf 9076653869361651826838) (lf 53332555817045) (lf 3506497)) (node (lf 972878685320454280) (lf 69823216672815) (lf 8634112179769926238370) (lf 3416479)) (node (lf 123705863905425) (lf 118210990497927) (lf 696373) (lf 139648446742556)))) (node (node (node (node (lf 1089541) (lf 11274616867) (lf 1089541) (lf 1089541)) (lf 99517145063557) (lf 14564270217) (lf 16846119099)) (node (node (lf 7379454317793767399556) (lf 109963377180726) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 3288719375) (lf 188022797295638) (lf 3326235)) (node (node (lf 47830836371475) (lf 123159664394326) (lf 47830836371475) (lf 47830836371475)) (lf 4094124059) (lf 121510330736797) (lf 3178833)) (node (lf 10478020865789331144716) (lf 1581121) (lf 1892521) (lf 125353990062096))) (node (node (node (lf 1006706695) (lf 15033172003) (lf 1006706695) (lf 1006706695)) (lf 88858040197222780681601030) (lf 6241787981) (lf 17114833121)) (node (node (lf 113810124972175) (lf 123158187999296) (lf 113810124972175) (lf 113810124972175)) (lf 12282405043) (lf 136903762043093) (lf 3408169)) (node (node (lf 100615985488019) (lf 15301697636) (lf 100615985488019) (lf 100615985488019)) (lf 68723839311901) (lf 69825364418639) (lf 3490145)) (node (lf 1302559) (lf 1613893) (lf 2056427) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 105564391079976) (lf 13355901063) (lf 13355901063)) (lf 26940786663433) (lf 5302181903) (lf 3195139)) (node (node (lf 87970662170764) (lf 15301640259) (lf 87970662170764) (lf 87970662170764)) (lf 1499191) (lf 1794139) (lf 3424565)) (node (node (lf 88520954929289) (lf 138555109113976) (lf 88520954929289) (lf 88520954929289)) (lf 1564735) (lf 9371954918371161194702) (lf 3309941)) (node (lf 106113677910173) (lf 1630279) (lf 1859763) (lf 100066027552796))) (node (node (node (lf 84122371432583) (lf 12080144436) (lf 84122371432583) (lf 84122371432583)) (lf 1532067) (lf 14698602707) (lf 3293455)) (node (node (lf 46731190542357) (lf 125357748158536) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 53332555767885) (lf 3227973)) (node (lf 102815008792731) (lf 106115691405471) (lf 125909249589412) (lf 3473791)) (node (lf 8265006124671490523280) (lf 127008023044231) (lf 17114783975) (lf 98966650126366))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961766567966) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 1646665) (lf 16577650871)) (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 4094042157) (lf 6241820693) (lf 3227925)) (node (node (lf 83418980840616371454885892) (lf 138551887888456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106115288703145) (lf 68725987057693) (lf 3424585)) (node (lf 120407194820755) (lf 105015911309471) (lf 1612349146650951718) (lf 86871082516496))) (node (node (node (lf 2483200005) (lf 12215148598) (lf 2483200005) (lf 2483200005)) (lf 6641602578041397330052) (lf 1695949) (lf 16980353213)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 135804250415303) (lf 3359007)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16845889723) (lf 53332690034775) (lf 3490135)) (node (lf 103914386186381) (lf 175926223011888) (lf 16711983305) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 1925155) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 14832738501) (lf 16980582625)) (node (node (lf 927837190414786694) (lf 136352327729216) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550824083) (lf 136903762043033) (lf 3162411)) (node (node (lf 118209782210711) (lf 15435915366) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 123710025162959) (lf 3424615)) (node (lf 10551960982613777367054) (lf 55530236715013) (lf 69826438291503) (lf 125354526933016))) (node (node (node (lf 40133852209159) (lf 117659019165736) (lf 40133852209159) (lf 40133852209159)) (lf 1333091880732491784) (lf 122059683840142) (lf 3318163)) (node (node (lf 1812111379) (lf 1597547) (lf 1812111379) (lf 1812111379)) (lf 170427993604118) (lf 14832853203) (lf 3522871)) (node (lf 119309428072601) (lf 35738356211743) (lf 1585320401457348688) (lf 3473785)) (node (lf 106113677910161) (lf 56629748359175) (lf 991317) (lf 117658213859356)))) (node (node (node (node (lf 1597573) (lf 125354929586206) (lf 1597573) (lf 1597573)) (lf 24741763391493) (lf 1477220814650114056) (lf 2040025)) (node (node (lf 110511187370117) (lf 15772057652) (lf 110511187370117) (lf 110511187370117)) (lf 12684992677) (lf 120960776315090) (lf 3293463)) (node (node (lf 47830433718291) (lf 125358553464916) (lf 47830433718291) (lf 47830433718291)) (lf 106115288604825) (lf 139103053766869) (lf 3162443)) (node (lf 981886983952621714) (lf 140200551833775) (lf 1108012517094375590) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 1597603) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1794255) (lf 210015244632158)) (node (node (lf 1171471) (lf 138550679928886) (lf 1171471) (lf 1171471)) (lf 35737416622121) (lf 8191327264458147414166) (lf 3227941)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026781) (lf 69825498701911) (lf 3277149)) (node (lf 121508719730829) (lf 1597507) (lf 2039977) (lf 10200834072))) (node (node (node (lf 10134560903) (lf 16644333688) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 1695823) (lf 16980385985)) (node (node (lf 10035244958226898321416) (lf 13423370312) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 103915996995749) (lf 136903762026697) (lf 3309867)) (node (node (lf 7896026205551422750854) (lf 139653412798566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 139101174472885) (lf 140202699612375) (lf 3309933)) (node (lf 8191075032088930599054) (lf 125908377215173) (lf 2023651) (lf 136349643374616))) (node (node (node (lf 40133852209157) (lf 11275165736) (lf 40133852209157) (lf 40133852209157)) (lf 10994736881380318609442) (lf 53331750395921) (lf 3449251)) (node (node (lf 945853788618670227) (lf 16912449603) (lf 945853788618670227) (lf 945853788618670227)) (lf 9076653869361651925158) (lf 14967070875) (lf 3408193)) (node (lf 972878685320454294) (lf 69823350956063) (lf 123710025212065) (lf 3219847)) (node (lf 123705863938201) (lf 98531217821735768159698950) (lf 1024053) (lf 15771861020)))) (node (node (node (node (lf 1335443) (lf 136350046027806) (lf 1335443) (lf 1335443)) (lf 88255274414894044026257412) (lf 110514274869385) (lf 16980598971)) (node (node (lf 7379454313395251101828) (lf 105565330604086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1433647) (lf 1761367) (lf 3473689)) (node (node (lf 30238247673863) (lf 136353669906516) (lf 30238247673863) (lf 30238247673863)) (lf 9150449853405299277976) (lf 139103322218709) (lf 3293515)) (node (lf 33537050976269) (lf 9371810785588751548590) (lf 15504023721) (lf 116557896908816))) (node (node (node (lf 13221798021) (lf 14228414548) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 1053962173398220994) (lf 17114816703)) (node (node (lf 96216999387271) (lf 109964048269376) (lf 96216999387271) (lf 96216999387271)) (lf 35737416572945) (lf 9076798001593970114710) (lf 3227943)) (node (node (lf 100615582834823) (lf 138553498501216) (lf 100615582834823) (lf 100615582834823)) (lf 68723839311925) (lf 69825498701855) (lf 3375457)) (node (lf 8117414157133615939724) (lf 1630403) (lf 893035) (lf 100065759117336))) (node (node (node (lf 11208351879) (lf 17046986878) (lf 11208351879) (lf 11208351879)) (lf 8486322024707362447522) (lf 5436465167) (lf 1144052860462039232)) (node (node (lf 720655664502898824) (lf 14362894422) (lf 720655664502898824) (lf 720655664502898824)) (lf 101167217918116) (lf 9150593986187843240136) (lf 3309873)) (node (node (lf 1261021641035644936) (lf 16913358972) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 122609976598687) (lf 3309935)) (node (lf 8191210140077751713934) (lf 125908377182341) (lf 2056403) (lf 10940022812))) (node (node (node (lf 40134926016521) (lf 139649252048936) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 14430150867) (lf 3383707)) (node (node (lf 46731190509587) (lf 116561655005256) (lf 46731190509587) (lf 46731190509587)) (lf 9076653868811560468630) (lf 68725987057755) (lf 3522881)) (node (lf 1269787) (lf 69823216672799) (lf 1876069) (lf 3359103)) (node (lf 123708011454617) (lf 127008023109831) (lf 13724936103171109584948) (lf 10603487262)))) (node (node (node (node (lf 1409359877) (lf 11275624488) (lf 1409359877) (lf 1409359877)) (lf 125906229469349) (lf 972888033719779464) (lf 9372081034554964132026)) (node (node (lf 1155085) (lf 116560447045686) (lf 1155085) (lf 1155085)) (lf 7449485359) (lf 188022327394326) (lf 3375389)) (node (node (lf 47832446984211) (lf 125358687682646) (lf 47832446984211) (lf 47832446984211)) (lf 12819341499) (lf 139103053717661) (lf 3391829)) (node (lf 10478164980977407000588) (lf 1441187619047702576) (lf 16711999689) (lf 126453501706256))) (node (node (node (lf 1543577607) (lf 15033720928) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 7315529805) (lf 2089209)) (node (node (lf 113811198713999) (lf 125357211287616) (lf 113811198713999) (lf 113811198713999)) (lf 12550840499) (lf 119311441764505) (lf 3424553)) (node (node (lf 118208171532435) (lf 15772450916) (lf 118208171532435) (lf 118208171532435)) (lf 95509714816837451367415836) (lf 69825364418591) (lf 3514795)) (node (lf 52228882882575) (lf 46734412161093) (lf 13429788191944845590572) (lf 109961363914776))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 26940786647049) (lf 7449862223) (lf 3227907)) (node (node (lf 87970662170760) (lf 15302418532) (lf 87970662170760) (lf 87970662170760)) (lf 34638307581975) (lf 6376104027) (lf 3359031)) (node (node (lf 101715631349911) (lf 139654620758136) (lf 101715631349911) (lf 101715631349911)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3252619)) (node (lf 123705863954589) (lf 47834058006599) (lf 1728691) (lf 105563585773596))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (lf 1925307) (lf 14430134419) (lf 3326223)) (node (node (lf 29138736029701) (lf 126457259802696) (lf 29138736029701) (lf 29138736029701)) (lf 136901614297269) (lf 68725987057749) (lf 3342661)) (node (lf 120407194837147) (lf 106115691372719) (lf 1892455) (lf 3506559)) (node (lf 1335331) (lf 8486466157489772093634) (lf 17114783959) (lf 100066161770526))))) (node (node (node (node (node (lf 1106053) (lf 116558836432926) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 44535120453641) (lf 2039929)) (node (node (lf 92918464454789) (lf 125356405981236) (lf 92918464454789) (lf 92918464454789)) (lf 7315267629) (lf 1531274456545656852) (lf 3277077)) (node (node (lf 1237015) (lf 139651399532616) (lf 1237015) (lf 1237015)) (lf 106115288703129) (lf 68725718491165) (lf 3457353)) (node (lf 120409073901723) (lf 140200551866551) (lf 196819494158374) (lf 10939924496))) (node (node (node (lf 4630683653) (lf 12885426211) (lf 4630683653) (lf 4630683653)) (lf 8412490009117514285188) (lf 1679555) (lf 139104999932092)) (node (node (lf 112711552868493) (lf 12214689846) (lf 112711552868493) (lf 112711552868493)) (lf 11745419407) (lf 119311441649815) (lf 3490079)) (node (node (lf 84023517546408279781031942) (lf 138552827412566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3539287)) (node (lf 121506572230797) (lf 106115691421857) (lf 16711983273) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 1335403) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 13758931085) (lf 16980582593)) (node (node (lf 927837191354310790) (lf 138551351017536) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482805) (lf 123709622493385) (lf 3195179)) (node (node (lf 118209782145159) (lf 15772467302) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 140202833862871) (lf 3457383)) (node (lf 122606352326799) (lf 55531042021381) (lf 13503516619794991923246) (lf 126454038577176))) (node (node (node (lf 40134925950983) (lf 123156577386536) (lf 40134925950983) (lf 40134925950983)) (lf 11342749833) (lf 53331750412361) (lf 3326211)) (node (node (lf 1812127763) (lf 1925315) (lf 1812127763) (lf 1812127763)) (lf 1396149973036613654) (lf 16846135515) (lf 3277117)) (node (lf 119309428007049) (lf 69823350956087) (lf 193520556818524) (lf 3506553)) (node (lf 123705863954577) (lf 56630687948871) (lf 991285) (lf 123155772080156)))) (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 55528357437477) (lf 1477224663142154248) (lf 2039993)) (node (node (lf 92919001391241) (lf 136351522422836) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 118761551708356) (lf 3375385)) (node (node (lf 17044108140551) (lf 126458065109076) (lf 17044108140551) (lf 17044108140551)) (lf 136901614182553) (lf 121510733455517) (lf 3195211)) (node (lf 1286173) (lf 140200551833759) (lf 1892581) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 13422362659) (lf 13221568645) (lf 13221568645)) (lf 30239724216359) (lf 1925327) (lf 210015244632126)) (node (node (lf 9961593105863934074886) (lf 139650191573046) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416622097) (lf 9076798002144061571222) (lf 3309861)) (node (node (lf 87421443301511) (lf 15033262176) (lf 87421443301511) (lf 87421443301511)) (lf 68723839311931) (lf 53332690001951) (lf 3293533)) (node (lf 846764701413228684) (lf 565315) (lf 1646761) (lf 10939990040))) (node (node (node (lf 11208302727) (lf 16912449571) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 5436465223) (lf 2040033)) (node (node (lf 10035389073414974177288) (lf 14227767363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 103916265447589) (lf 119311307448473) (lf 3326251)) (node (node (lf 1253401) (lf 16643981419) (lf 1253401) (lf 1253401)) (lf 106115557073053) (lf 122610245099679) (lf 3211631)) (node (lf 8191210140627843104918) (lf 117111478853765) (lf 2023635) (lf 138548666662936))) (node (node (node (lf 40134925950981) (lf 15771959336) (lf 40134925950981) (lf 40134925950981)) (lf 1433773) (lf 53331750363153) (lf 3482023)) (node (node (lf 15944596496403) (lf 16913031292) (lf 15944596496403) (lf 15944596496403)) (lf 9076653869361651925142) (lf 9224371956933029675162) (lf 3440961)) (node (lf 972878684850667656) (lf 69823216705591) (lf 1013431976714764448) (lf 3375485)) (node (lf 106113677893777) (lf 118211393167559) (lf 827477) (lf 136349911810076)))) (node (node (node (node (lf 1597587) (lf 138549069316126) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 14564270277) (lf 17114816731)) (node (node (lf 7379454317793297612932) (lf 12214362166) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719399) (lf 52232641372183) (lf 3490073)) (node (node (lf 47830433718279) (lf 138552693194836) (lf 47830433718279) (lf 47830433718279)) (lf 1531963) (lf 123709890928797) (lf 3342667)) (node (lf 51131384569877) (lf 9371810785588751483038) (lf 2040039) (lf 117657408552976))) (node (node (node (lf 882795696314450053) (lf 14362001443) (lf 882795696314450053) (lf 882795696314450053)) (lf 56627600613383) (lf 1679437) (lf 1148555360443547838)) (node (node (lf 113809185431687) (lf 116561118134336) (lf 113809185431687) (lf 113809185431687)) (lf 11215841098488869093392) (lf 123709622509781) (lf 3309863)) (node (node (lf 118207768879239) (lf 139653010145376) (lf 118207768879239) (lf 118207768879239)) (lf 35738221912093) (lf 69825364451415) (lf 3408225)) (node (lf 990895282651873420) (lf 1728707) (lf 909419) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 98967321215016) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 6375989319) (lf 3162371)) (node (node (lf 720655664502898824) (lf 15033172035) (lf 720655664502898824) (lf 720655664502898824)) (lf 103366241173668) (lf 9150593986187843141784) (lf 3326257)) (node (node (lf 153933305790472) (lf 17046683755) (lf 153933305790472) (lf 153933305790472)) (lf 139100905906333) (lf 140202699579551) (lf 3342703)) (node (lf 88521357631641) (lf 7822338331541218279556) (lf 2056371) (lf 92369446043676))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 14698586323) (lf 3211529)) (node (node (lf 15944596496389) (lf 117661166649416) (lf 15944596496389) (lf 15944596496389)) (lf 106115288719541) (lf 53332555816989) (lf 3547567)) (node (lf 10404369013426366930962) (lf 69823216607263) (lf 1603340847750348836) (lf 3383707)) (node (lf 8265006124671624773784) (lf 118211393151111) (lf 16712130775) (lf 10940039198)))) (node (node (node (node (lf 2483101701) (lf 12080021539) (lf 2483101701) (lf 2483101701)) (lf 99517413499013) (lf 647245) (lf 2072701)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 1540282755446259734) (lf 3391773)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 12685107355) (lf 139103053652125) (lf 3359063)) (node (lf 10478164998020038606868) (lf 175926223028284) (lf 2040037) (lf 9664552976))) (node (node (node (lf 2617319431) (lf 15301640227) (lf 2617319431) (lf 2617319431)) (lf 88859811120685952352403462) (lf 6241755205) (lf 2089185)) (node (node (lf 96217938911367) (lf 126456722931776) (lf 96217938911367) (lf 96217938911367)) (lf 12148170899) (lf 123709622509769) (lf 3457321)) (node (node (lf 118209782145171) (lf 136354743648356) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187765) (lf 105785658223678075989245982) (lf 3539297)) (node (lf 10551960965571011592206) (lf 55530505183301) (lf 13429720636300764741676) (lf 116558433779736))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732508196) (lf 14966972615) (lf 3252619)) (node (node (lf 87970662154376) (lf 15435874371) (lf 87970662154376) (lf 87970662154376)) (lf 1396149973036613654) (lf 6241869851) (lf 3424567)) (node (node (lf 119307817394327) (lf 139654889193596) (lf 119307817394327) (lf 119307817394327)) (lf 35738356244511) (lf 1843297) (lf 3375481)) (node (lf 88521357598865) (lf 56630151028807) (lf 1126035161941164210) (lf 13087506460))) (node (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 1053944579064430754) (lf 14698569875) (lf 3440913)) (node (node (lf 46730922074117) (lf 13422649416) (lf 46730922074117) (lf 46730922074117)) (lf 106115288719529) (lf 53332555767837) (lf 3227975)) (node (lf 102814874558611) (lf 106115691372703) (lf 61029808136231) (lf 3539327)) (node (lf 303139) (lf 7896134315035445444742) (lf 17114783927) (lf 105563719991326))))) (node (node (node (node (node (lf 1204357) (lf 117658348077086) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 1477224663142154308) (lf 3080313)) (node (node (lf 110510650499205) (lf 126455917625396) (lf 110510650499205) (lf 110510650499205)) (lf 4094009381) (lf 121510599237829) (lf 3211543)) (node (node (lf 17044108140563) (lf 117661971955796) (lf 17044108140563) (lf 17044108140563)) (lf 101716973658265) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 981886983952629915) (lf 140200551866527) (lf 1612349146650951718) (lf 92368640737296))) (node (node (node (lf 4630814725) (lf 12886237248) (lf 4630814725) (lf 4630814725)) (lf 8412526037914533249156) (lf 1794253) (lf 2089087)) (node (node (lf 112710479093893) (lf 15772074038) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 135804250415255) (lf 3522847)) (node (node (lf 87421443301523) (lf 139652339056726) (lf 87421443301523) (lf 87421443301523)) (lf 1548349) (lf 53332690034719) (lf 3359067)) (node (lf 121508719730843) (lf 12953559201) (lf 15369576617) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 1925283) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 14832738445) (lf 2072801)) (node (node (lf 1187857) (lf 139650862661696) (lf 1187857) (lf 1187857)) (lf 33538661720085) (lf 136904298930389) (lf 3244331)) (node (node (lf 6715326495144419672198) (lf 136354877866086) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115557138605) (lf 123710025162911) (lf 3539303)) (node (lf 105014032031887) (lf 97926681115943859833552900) (lf 13503584176538449985582) (lf 10201423896))) (node (node (node (lf 13745036271621) (lf 125355600674856) (lf 13745036271621) (lf 13745036271621)) (lf 828755251310133384) (lf 53331750412305) (lf 3350935)) (node (node (lf 10403111059) (lf 16643981379) (lf 10403111059) (lf 10403111059)) (lf 105015777091735) (lf 14832853147) (lf 3350935)) (node (lf 828750302635278472) (lf 35738356146207) (lf 193520556818512) (lf 3539321)) (node (lf 88521223381137) (lf 56630687883271) (lf 1024101) (lf 125354795368476)))) (node (node (node (node (lf 1335431) (lf 10604077086) (lf 1335431) (lf 1335431)) (lf 55528894308389) (lf 1477224663142137864) (lf 17114833147)) (node (node (lf 110511187435657) (lf 138550545711156) (lf 110511187435657) (lf 110511187435657)) (lf 12684992653) (lf 120960574963908) (lf 3408153)) (node (node (lf 30238650343447) (lf 14227955796) (lf 30238650343447) (lf 30238650343447)) (lf 9150449853405433594024) (lf 139103053766813) (lf 3244363)) (node (lf 33537051025429) (lf 140200551768223) (lf 16711999717) (lf 13087408144))) (node (node (node (lf 11074117765) (lf 13423108168) (lf 11074117765) (lf 11074117765)) (lf 56628003282983) (lf 1794243) (lf 210015244501054)) (node (node (lf 9961593105864873598982) (lf 12885450816) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 35737416605737) (lf 9076770979996205891734) (lf 3326245)) (node (node (lf 100615985504407) (lf 15772418144) (lf 100615985504407) (lf 100615985504407)) (lf 35738221977645) (lf 69825498701903) (lf 3211615)) (node (lf 990879889489084556) (lf 581699) (lf 1117019166727536808) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 16912769148) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 6376005711) (lf 2040001)) (node (node (lf 10035389090457605750792) (lf 14228676692) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 846777897163571364) (lf 136903762026649) (lf 3178801)) (node (node (lf 13745439023113) (lf 16644923512) (lf 13745439023113) (lf 13745439023113)) (lf 103915996946589) (lf 140202699612319) (lf 3244399)) (node (lf 8191210140627843104910) (lf 125908377247941) (lf 2023603) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 136350717116456) (lf 22541666230281) (lf 22541666230281)) (lf 1417379) (lf 12396576851988690042896) (lf 3514795)) (node (node (lf 29138736029715) (lf 17046683715) (lf 29138736029715) (lf 29138736029715)) (lf 9076626847213796245654) (lf 1810525) (lf 3473729)) (node (lf 7969822190145161576584) (lf 69823216705567) (lf 15504023779) (lf 3391869)) (node (lf 106113677861009) (lf 127008023060679) (lf 827445) (lf 138548935098396)))) (node (node (node (node (lf 873787397950718084) (lf 139648580960286) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 13490495625) (lf 17114816699)) (node (node (lf 7379454317793767399558) (lf 13087719478) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 4228259887) (lf 188022797295686) (lf 3522841)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 4228358203) (lf 139103053717709) (lf 3391821)) (node (lf 51131384569869) (lf 9371806279240076607646) (lf 1892553) (lf 123154966773776))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 5436448837) (lf 2089213)) (node (node (lf 96217938927759) (lf 117660629778496) (lf 96217938927759) (lf 96217938927759)) (lf 11215908654132681342992) (lf 119311441764553) (lf 3375401)) (node (node (lf 118209782161559) (lf 126459138850916) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 52232909938719) (lf 3440993)) (node (lf 990895282853224588) (lf 1859779) (lf 1925347) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 100066832859176) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 7449731143) (lf 3187075)) (node (node (lf 79724123619464) (lf 15033983072) (lf 79724123619464) (lf 79724123619464)) (lf 103366442524836) (lf 9150593986187708924056) (lf 3391797)) (node (node (lf 153933305774088) (lf 17047576702) (lf 153933305774088) (lf 153933305774088)) (lf 9298023808194401632412) (lf 140202699514015) (lf 3482023)) (node (lf 88521357631633) (lf 8412634141899923931268) (lf 1859795) (lf 98966515908636))) (node (node (node (lf 79791760605864921497911300) (lf 105565196386356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1925295) (lf 14295916691) (lf 3211535)) (node (node (lf 29139004497941) (lf 123158724870216) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974313) (lf 68725718605853) (lf 3178821)) (node (lf 87421711769747) (lf 106115691405495) (lf 15369543845) (lf 3441023)) (node (lf 8265006124671624773776) (lf 127007486173319) (lf 16712130743) (lf 92369580261406)))) (node (node (node (node (lf 4630585349) (lf 12080930868) (lf 4630585349) (lf 4630585349)) (lf 125906229502117) (lf 745551) (lf 1711436585126035516)) (node (node (lf 112709673787525) (lf 123157516910646) (lf 112709673787525) (lf 112709673787525)) (lf 4228243471) (lf 1540282755446259734) (lf 3440925)) (node (node (lf 47832447049751) (lf 14362173526) (lf 47832447049751) (lf 47832447049751)) (lf 16845873339) (lf 9298167940976811278492) (lf 3424599)) (node (lf 10478164998020038557708) (lf 1441187619047702576) (lf 1876169) (lf 15771762704))) (node (node (node (lf 4764803079) (lf 15302156388) (lf 4764803079) (lf 4764803079)) (lf 100617059377319) (lf 7315497029) (lf 2089153)) (node (node (lf 113810124955783) (lf 12885778496) (lf 113810124955783) (lf 113810124955783)) (lf 12550856883) (lf 136904298930391) (lf 3506473)) (node (node (lf 100615985488007) (lf 138553766936676) (lf 100615985488007) (lf 100615985488007)) (lf 106115557187741) (lf 123710025195735) (lf 3539301)) (node (lf 10551960982613777399830) (lf 55531042054213) (lf 13429788191944845393964) (lf 117657945423896))) (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 1333088032240467976) (lf 13893165199) (lf 3260675)) (node (node (lf 1204243) (lf 15436636262) (lf 1204243) (lf 1204243)) (lf 170428463505446) (lf 1558297154291458074) (lf 3473719)) (node (lf 101715094462601) (lf 69823350956091) (lf 53332690051153) (lf 3424633)) (node (lf 106113677910169) (lf 56630687899719) (lf 1024121) (lf 109961632350236))) (node (node (node (lf 92919001325703) (lf 116560312827956) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 1744981) (lf 3457297)) (node (node (lf 46732801155093) (lf 15772221512) (lf 46732801155093) (lf 46732801155093)) (lf 101717107875993) (lf 68725987057741) (lf 3293511)) (node (lf 120407060603027) (lf 140200686117047) (lf 196819964190790) (lf 83572547584016)) (node (lf 319523) (lf 8486430125394151096454) (lf 16577781975) (lf 10603749406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x125a4afc3630739 0x173c178496187be 0x1d8439b42e985d2 0x15944b1c69105e3) (w 0x259e15c82ec92cb 0x12724b4c3730c5d 0x55434686730e3a 0x12724b6c52d12d7)) (q (w 0xc14168496f8a5a 0x12a24b9c34912e3 0x1c724bac5fb0aa2 0x127438089778eea) (w 0x16124bcc3df0816 0x1c84336c66d0e8a 0x25f63ba86da92f7 0x2606170897f8d1a))) (q (q (w 0x25a24c1c0ff02a2 0x1dc43b749698a66 0x18403480028edf 0x2a405a80d6930b) (w 0x25dc34640b58866 0x18ba4c4c499130f 0x19ae38f866b0eee 0xb824c5c5d30915)) (q (w 0x17ec256498d823e 0x1dca4c8c131131f 0x5dc0d649938eea 0x49c0968016932b) (w 0x26663358498932f 0x12c24cdc11f0a76 0xfb4255c4ab0b9a 0xf3424644b18a86)))) (q (q (q (w 0x25be088896e933b 0x267e183830510b1 0xde61bc838104f9 0x134626784d111e5) (w 0x134448084cd1225 0x1eec26587bc89a3 0x1a724d0c4d10f96 0x1dac386469d8ee2)) (q (w 0x26963ba87329347 0x26a62b389a78ee6 0x26ae183830910dd 0x17236cc7610db1) (w 0x1d5c39049ad87e2 0xe3417649af8e8a 0x1dc438d49b18bfa 0x26964d2871c9367))) (q (q (w 0x1cec39c49b5892e 0x159c4dbc6f10e73 0x1dea4ddc39f1373 0xf2424449bd8cde) (w 0x2154186888c937f 0xd94317430d9356 0x27063ba86e89357 0x1ba2091c6870245)) (q (w 0x7540e4468792fa 0x27162e782d09387 0x72a4e3c1d502cd 0x198c34549c983aa) (w 0x21dc18588548cc7 0x1cc4389430b933e 0x1a2e13584210d96 0xb424cfc24505dd))))) (q (q (q (q (w 0xfc400b49cb857a 0x9ac33386cc939b 0x273e239848a8d9b 0x26424e8c5fd05d9) (w 0x146c24549918aaa 0x27560ea87f693a7 0x275e42a82ff10e9 0x275c18382f910ad)) (q (w 0x27663b886d693af 0x23a642588e9002d 0xf261e485190921 0xb424edc177002d) (w 0x8fc17449dd86a6 0xe161c2827c93bf 0x123a3b9c9c10ee5 0xf2c16a89c18bb6))) (q (q (w 0xecc4e649e18436 0x1d7e3b0875e939b 0x1dd43a049e38dda 0x17342ed82ee8e83) (w 0x279e2fe82ee93cb 0x13b2365c6cb04d5 0x12620bfc47d02fe 0x1ccc38ec6730e3a)) (q (w 0x27ae0f4817093d3 0x20063fa8801002d 0x27b609881350256 0x20dc4698997100d) (w 0x180c177499793da 0x80c102882313df 0x277615c89dc93e3 0x22b40998129002d)))) (q (q (q (w 0x1a1c1ce49f391e2 0x179c320890293eb 0x249a4fcc8f913ef 0x13942ee49fb8c76) (w 0x27fe047816893fb 0x1f0a16ec68705b9 0x18ec48b46878bce 0x1ec417d87b29403)) (q (w 0xc0418488749407 0xd9416f4a039406 0x281e374839c940b 0xd944fac9f505bd) (w 0x1aec3b086ec9413 0x283627585589417 0x283e23984e50915 0x1b843378723092d))) (q (q (w 0x28461b2852b05be 0x1ddc509c7610e3d 0x285e1b583a0942b 0x1cdc381c7610e05) (w 0x159c50dc40d1433 0x1ddc3b086dc943b 0x287e31782df0dbb 0x123a510c35104f9)) (q (w 0x1d8435d4a238c46 0xd0e1a18a20944b 0x125a510c2b905a5 0x143c2764a278a56) (w 0xd941d04a2982f6 0xb0c30985dc9457 0xd141aa827c8587 0xd564d3862e868b)))))) (q (q (q (q (q (w 0x28b61b585330ace 0x7440e583210725 0x19963338664945f 0x9f2333c2bd01d5) (w 0xb4c16883830516 0x1582518c2b912ce 0x25a4299877b0e72 0x28d639d87229467)) (q (w 0x1c8c33786e105bd 0x1c8e4db839c8cdf 0x26d42b24a378aca 0x28e64d28564936b) (w 0x25b251dc61704f9 0x1cec383496d8222 0x98420686bf0e0f 0x1a5e3388696947b))) (q (q (w 0xa51fc10502a9 0x55a520c65d0cb6 0x5e40e6496592ca 0x291603781549487) (w 0x1d52523c0750815 0xae41674a498d9a 0x293623687889497 0x1b02178c2f10d75)) (q (w 0x19c437146bb8ce2 0x23e2360c2df0ce3 0x28821e2c3c50782 0x28642b446e385f6) (w 0x294631d8890949f 0x1082363c6c704d5 0xcf413e470f8e1e 0xd3c1a0827c94a7)))) (q (q (q (w 0x295e2f6893e94ab 0x18ec52cc64112b9 0x13b60bd84ec94b7 0x1a3a2a7c6150a9e) (w 0x22ea36bc6d70ee2 0x75c06e4a5d8bda 0x2986015809494bf 0x260a531c28b05a1)) (q (w 0x1c124c1c10f06e6 0x299634987058eae 0x2812533c0a10521 0x6da534c6730db6) (w 0x1c6c2424a6b813a 0xbec52546698cd2 0x29b637683a08e37 0x29be03a80710f0d))) (q (q (w 0x55c538c9630ad1 0x29d617d896694e7 0x55253bc10f05c9 0x26cc3474a7992fe) (w 0x195c32a800294f7 0x195e32788c48cab 0xb4253ec37314ed 0xae41684a7f94aa)) (q (w 0x1af2541c2fb1503 0x2a1634986bd8eae 0x1592543c9870935 0x16e451d4a8989fa) (w 0x2a2e08981549477 0x197432d89850006 0x19763b086908cb7 0xd8c17246918dda))))) (q (q (q (q (w 0x14ac51c8a26930b 0x17141af8a489473 0x2926315862f0542 0x1aa2546c06b02ad) (w 0x18ec4394a8f8ed2 0x2a4e03a81549523 0x55a54ac5e71215 0x83c12f4a9781f6)) (q (w 0x19cc36d82e29533 0x1b6e2f586568ce7 0x36254dc1770361 0x17ac52d4a9d8142) (w 0x6c404e89da953f 0x159a4edc487036e 0x552550c49d134a 0xdf40e84a6594ca))) (q (q (w 0x2a961e984909547 0x2a62553c5ef127d 0x14ac4394a9980ea 0x5dc0754aa990c6) (w 0x2ab623b82c11557 0x223a557c9b70ad1 0x20c06a4ab18c82 0x2ad632089149567)) (q (w 0x266a55bc08d01b5 0x5ec0d8499b86e6 0x2aee23984ac9573 0x1ddc3b0871f144d) (w 0x10844d1872e8e3f 0x274559453d8a7a 0x268e082849a8e5f 0x294a559c2b30745)))) (q (q (q (w 0xa2c1ab4a53868e 0xb7616e83a0957b 0x123255fc64d1269 0xce41d14ac188e6) (w 0x14ec1b5862e9587 0xc0409782ec958b 0x43c53c8a76958f 0x55a564c36514ef)) (q (w 0x1d41304acb950a 0x73e06081ce959b 0x1dda567c0b701b5 0x26f431747618ec2) (w 0x9c41ca49bd8d2a 0x140a44ad184da 0x150c2544ad3800e 0x2b5e25a8ac095ab))) (q (q (w 0x9ac1098a8f0d85 0x4f423d84ae951f 0x4f44744ad98c06 0xd2c4a98a5295b7) (w 0xcfc1a6827c95bb 0x16402d82ee867f 0x2b7e14681b6869b 0x2b862e085c30d15)) (q (w 0x279417682a304a9 0xac1694ae38bb6 0x1d843a14ae582e2 0x1d163ab87448e87) (w 0x162a3b0c5a911e5 0x4141774ae787b2 0x13bc2484ae98456 0xb4418d8abc95d7))))))) (q (q (q (q (q (q (w 0x2dc1544abd85a6 0x2bbe12582ea95db 0xc92578c3d90b09 0x285424c432582f2) (w 0x17f41bf82ea95e7 0x2bde25a8aba95eb 0x245257cc02b05ad 0x2bf62ef8afb8bc6)) (q (w 0xa57fc5d905a5 0x1cc20746658cca 0x2c0e05b81d09603 0xe52582c0b101b5) (w 0xe2c1c24b078636 0xe2e13a8356870b 0xbba584c22105a5 0x2c2e15c89670546))) (q (q (w 0x259a586c60115dd 0x2c2c5834b0f8c02 0x298c1694b0792ce 0x1c002814a94c7) (w 0x1bce37a86f29623 0x6da589c38512cd 0xf7c2c24b15805e 0x14ec5798ac4962f)) (q (w 0x2c2c5188b0695e7 0x2c4a58cc2b905a2 0x17f44b34b138bfa 0x2e4231437f86fe) (w 0x12341e582249637 0x144c2454b1d85a6 0x2c86016848c963f 0x1a9a591c37d05d1)))) (q (q (q (w 0xce43f446a78dea 0x4bc4d84b259292 0x47c4554b278572 0x47c4514b29902a) (w 0xefc49f4b2b901a 0xaf40a54b2d9206 0x14ec317414b8572 0xbc1468224965f)) (q (w 0x80c129428d8402 0x186e2dc861a84a7 0xfea200c3b30801 0xecc1ff43fb8766) (w 0x15c61db857087ff 0xf521fec3b307f9 0xec41eb43d58762 0x12c625e84b087af))) (q (q (w 0x952128c20304a1 0x80411242558406 0x88e1008222844b 0x8a2113c201044d) (w 0x17dc53a42298402 0xdfe17a837e94eb 0x2b02593c2f9164d 0x16cc2df4b318976)) (q (w 0x16f62d985bc8b7f 0x8e22ddc5b30b75 0x7fc11e423983fe 0x8ee0ff823a847b) (w 0xfaa1e3c3ad078d 0xebc1f443eb875e 0x171e2da85c687d3 0x84a2e2c5b50b89))))) (q (q (q (q (w 0xc144f5421383fa 0x27ce42989f293d7 0x1cba563c5f7158d 0x47c4c2472f83ce) (w 0x2b8e2e68ae2930b 0x28c2570c5b515c1 0xec44ed4a319616 0x2d600880b493b7)) (q (w 0xa330c6610005 0x197c00146598cb2 0x197e361826a8007 0x9aa361c6c504d5) (w 0x1c2c210426b8d92 0x1b2638684208d8b 0x1082385c7110841 0x1c54210470d8e26))) (q (q (w 0x110638b84408843 0x17ca26fc72709bd 0x1dd435145f38eb2 0x137e3ba84de8d47) (w 0x19fa220c7710881 0x1cec34a467f8eae 0x1a9639d86a48d2b 0x1a02350c6f50d41)) (q (w 0x1da432f46818dea 0x1b163b486c48cbf 0x1b0a32cc76b0cb1 0x1dac36446c38ed6) (w 0x1a0e3ad86828d93 0x1aca355c75b0d55 0x1d6c37c46b38eb6 0x1be63ad86fc8deb)))) (q (q (q (w 0x9aa001c7510005 0x1d44385426b8ea2 0x19e639886788dfb 0x1cb237fc7310dfd) (w 0x1cc4330470b8e62 0x1c36398870c8cc3 0x1aba33dc6e70cf5 0x1b9c34c46af8dce)) (q (w 0x1b5637386d48d33 0x5a373c8e5002d 0xed400b44298852 0xec61d88016876b) (w 0x5a388c8e3002d 0xecc00b43ab8756 0xede1db80168767 0x5a212c425002d))) (q (q (w 0x217400b442f885e 0x1c5646d80168e27 0x5a38bc8cb002d 0x22c400b4727919e) (w 0x1cc647680168e5b 0x5a39dc8f1002d 0x225c00b475191a6 0x1d6646f80168eaf)) (q (w 0x5a3adc7b9002d 0x21ec00b476991ae 0x1dc63c780168ed7 0x10ca00bc7dd002d) (w 0x20ac2194015802a 0x2e00584328eeb 0x1dd2008c0110865 0x211c3734433908e)))))) (q (q (q (q (q (w 0x15c610385708dcf 0xeaa388c8450e21 0x81c1db43ab9052 0x1c4e40d8712876f) (w 0x1c5a38ac83f0e29 0x20cc3934717905e 0x1cb6413872c8e4f 0x1cea398c84f0e61)) (q (w 0x20dc3a8473b90a6 0x1d5e41187568ea3 0x1d6a3acc8410eb1 0x20ec3b4475b8f5a) (w 0x1dae40f876a8ed3 0x5a3b8c7850ee1 0x75c4ed40178fa6 0x2d600280b48eeb))) (q (q (w 0xb4c531802b0449 0x4400a88e88f0b 0xec23c7c94f0016 0x23a23dcc1330252) (w 0x26323e9c1330252 0x19c417047dd86c6 0xaf416948238efa 0xe144e8482b8436)) (q (w 0x178c2f0890a905f 0x217610c82d2908f 0x178449f487b8572 0xec2458c5df112f) (w 0x124424588cb88ee 0x234e2f28884919f 0x43c40948d78bc2 0xee424748db85c2)))) (q (q (q (w 0x238e25b848c91bf 0x34a472c3270745 0xa340db48ed854e 0x12124c6c2d711e3) (w 0x3e44e8c15714f6 0x293c20749db89fa 0x29ee15d82d0949f 0x18ba599c1091481)) (q (w 0x3d40ab4b358a4a 0x2ce62938564966f 0x98259dc2bb0649 0x97259ec15505b6) (w 0x28a259fc1ff03fa 0x28a6308854d08f2 0xaf423d813b01d5 0x1a5c59e4b4182ee))) (q (q (w 0xc3444b3d8d76 0x2d0e0218689824a 0x3c45a2c1130cc9 0x2d1e0ab815501fa) (w 0x2d2608480f102a1 0x2d2e03480610cc9 0x15925a3cb49168e 0x149459a89a7934e)) (q (w 0x4241704b4989e2 0x8441188665169b 0x2d345a5826304c2 0x2d3e35e87629697) (w 0x13c45a8c5250ac9 0x2d562788b3896a7 0x2d5e078810702a1 0x1e3a5acc2f51495))))) (q (q (q (q (w 0x82416a4b5b8a96 0xcec13586e496bb 0x28945ae826284d7 0x6dc14682d48677) (w 0xc34246e58a36 0x1a1627a8b508007 0x2d0a5a8c4450151 0x55413080ed01ea)) (q (w 0x2d0e35d869702ae 0x5425afc03307ad 0x16125b0c10901da 0x14cc3184b638466) (w 0x2d2c2104b6586e6 0x19c435d8b4a96cf 0x2dae221878e96d3 0x26fa4bac3ed12e9))) (q (q (w 0x15343c749bf8a2e 0x3b43304b6d8aa6 0x2dc604e80dc96df 0x103a5b9c4f90d15) (w 0x1cea5bac075077e 0x2dde4ab800b0022 0x21e04e808701b9 0x34a03ec07d1609)) (q (w 0xbb2582c0b10142 0xdbc3174b7985ea 0x184086815486df 0x2cce0898b3296f7) (w 0x2d125bec10f05c1 0x55c5b0815501ea 0x2d862998812968b 0x2dfe3be86a7037d)))) (q (q (q (w 0xf5a5c0c9930c5d 0x6dc24784450062 0x2e1625b848a9707 0x18d25c3c5530955) (w 0x1f44744b898bf6 0x2d844ad407d810e 0x4ec0a088e8810f 0x2b6e0a28ada96c3)) (q (w 0x2e2e14b829b0c59 0x2e3614b829b0c61 0xb5c16a82b90621 0x554021825e971f) (w 0x2e4635d869700c2 0x2e4e15b865f0d9d 0x11bc38cc6c50e31 0x2e561b682de88df))) (q (q (w 0xfbe2ff83ef0951 0x2e5e15c82f505a1 0x2e6623984b70959 0xb8a5cdc38915d9) (w 0x1a5c338815504b2 0x2e76012815684b3 0x2e7e1d783ad148d 0x1cc25d0c35b0d95)) (q (w 0x10825d1c145027a 0xa5417246d58daa 0xc0814297852e 0x2e961048b8e8007) (w 0x55a5d3c0450b09 0x15fa5d4c06901fa 0x2e725d5c45508b6 0x3843324b9d80d2)))))))) (q (q (q (q (q (q (q (w 0x96c108815702aa 0xd2c1a487ee84b7 0x2ebe1a58b96975b 0x1d9a5d3c043174d) (w 0x155440a4bb18d2e 0x1d412f4bb392ba 0x2ede232870e976b 0x2ee617a834b1495)) (q (w 0x1cac07880ed0a0d 0x2eee38786fd1482 0x18aa5dec4731709 0xd7c3174bbf8b6a) (w 0x18dc32488c69783 0x2f1631f895c9787 0x181a5e1cbc3118a 0x11cc2474bb19762))) (q (q (w 0xe7418c81c0978f 0x2dec52086c706ba 0x2f2e193839c9793 0x10325e6cbc90d11) (w 0x11443154bcf80ea 0x23225e8c52f0ace 0x2e7e5cf88cd177a 0xa5bcc2b916f1)) (q (w 0x114c2b34bd381c2 0x10842988bc917ab 0xec25e4c6650d12 0x1d40ab4bd78066) (w 0xcb41ae839c97b3 0x2f76236840e97b7 0x1be41f5857b0b5d 0x11940aa870f008a)))) (q (q (q (w 0x23e403a840f0816 0x1c1c5e384b70772 0x1d94239848b0d2e 0x13cc303890b0ece) (w 0x24e412b84fb09fe 0x2f7e27785e111b2 0x10d42328b350d15 0x103c2998bc106d6)) (q (w 0x202c4a083d700ea 0x18dc01983b911f2 0xb545e384b703ae 0x95c1a989d30dca) (w 0x11cc46c883d1272 0x38407a8bc88dcb 0x2ef447c807502ae 0x2f2646c883d1272))) (q (q (w 0x55403a8b8511f1 0x11943624b8588e6 0x23e4109840d0d52 0x403080451722) (w 0x14045c28bc9177a 0x1ce437287e709ea 0x1a5c35389930e0e 0x1d9c3ae87650de6)) (q (w 0xaac15786070f32 0x236449c82c50566 0x1b9645082b909de 0x1b945e4c6491175) (w 0x75c25b8b828dcb 0x2f86239835313a6 0x6543308ba10739 0x23e403a815701ea))))) (q (q (q (q (w 0x202c5f087e7177a 0x2e1408781090226 0x1e643b386f30d2e 0xacc15582af0c0e) (w 0x13bc46c883d1272 0x2e42372c6e51792 0x1845454b5d96ba 0x24fc37288469517)) (q (w 0xf1a372c5e117be 0x1d4234840b173a 0x2e6425988f907b2 0x26725c2c90b08e6) (w 0x1c5403a88f9096e 0x4140a2813d02aa 0x2e443324ba188e6 0x55c5ce80e10426))) (q (q (w 0x1d420586af02aa 0x2e1447c83d90df6 0x180c5d08b990966 0x1a5c46c883d058a) (w 0x97a5c8c90b08e6 0x55c1198b998046 0x19842ff8069126e 0x20f40828109170a)) (q (w 0x1bec12c8a8b11b2 0x20f449c86cd0d96 0x2f825c2c6970d76 0x1f9c4058b9d8a36) (w 0xcb4195810f127e 0x2e141ad839d04b2 0xaac4858b911142 0x1bcc1598799055e)))) (q (q (q (w 0x181c3b287070ece 0x15942b485210bc6 0x96630387650e72 0x96445d86491161) (w 0x2f1a12cc5e10dca 0x1a413146e58772 0x10c5e94b858422 0x2cfc130815502ae)) (q (w 0x2e463018b78967f 0x2e8635e87630c0d 0x2d3e3038b4f04c5 0x2b725e4c7070ec9) (w 0x98a56ec34b109e 0x23c45c74ba5974a 0x2f5e1008bd691e3 0xe8c4f1c9e30c0d))) (q (q (w 0x2f8e0a182f297bf 0x95c0a686bb1749 0x1234221851e974b 0x1d8e3a2876297cb) (w 0x3625f3c4430069 0x442a981cb034a 0x3620d2c1410162 0xfcc2314be98172)) (q (w 0x22c25f5c5530172 0x541d94bed8c6e 0x9741438a8e97df 0x2e9417980690456) (w 0x202c30182b90286 0xd941b583691142 0xd6418b8bed1282 0x1d9c37986bb0742)))))) (q (q (q (q (q (w 0x22ec5ef8607064e 0x20f449c8259058a 0x1d2c2de42598bc2 0x1d542e24a8f8e1a) (w 0x177c324893e97db 0xc9212cc5e104b2 0x258c0aa43258c26 0x1994342842092c7)) (q (w 0x1b2a5f8c0e117a6 0x246a5f9c2ab055e 0x96612c8bf58bc2 0x2fde2b38a19081d) (w 0x1f25fccb810dd1 0x282c130407d83ae 0x2d0c59f4bfb8742 0xf0c1df86970d76))) (q (q (w 0x1d42b48a4f0e7a 0x2d0e4d389aa967f 0x24f22e8c5d10c69 0x2ffe12c8bfd8bce) (w 0x30063018adb0959 0x267415e8a631639 0x17ec0a08086963b 0x23a41f884a90956)) (q (w 0x14846008311163a 0x21e239899d1096 0x180c1f88145095d 0x13ac1f68b6a9807) (w 0x3ac56c848b091a 0x300460188e9027a 0x13ae239899d0572 0xcac56cc6f30739)))) (q (q (q (w 0x1034345870906be 0x12cc3f683d90a02 0x2534424847317c2 0x244a5b5c4ef11ce) (w 0x1e845b58be18bda 0x230c15982ab055e 0x2dae4808075127a 0x239637988e51749)) (q (w 0x244c5d2c4730965 0x1c242068b7507b2 0x24f42af8b6b11ca 0x230c290890100ea) (w 0x14cc40985250a5e 0x286e50d856896d7 0x3d433282350b09 0x142c3c783f3128e))) (q (q (w 0x3841dc8bc70a2e 0x1c0c0aa81570816 0x1ba437687410cba 0x2e743f6832b073a) (w 0x11a4210868b06be 0x11cc25983d91436 0x1d4473894d1092 0xacc3d082af0556)) (q (w 0xda419a86ca9803 0x300e1d083a306be 0x55c130804317e1 0x1bb432e8a2502aa) (w 0x2e741e187ed1806 0x1cf43d0870d0816 0xf6423684690e12 0x30042598b3f11ca))))) (q (q (q (q (w 0x2dac5f0847f08e6 0x149429988130286 0x148431b895b0a5e 0x239c4a68849058a) (w 0x24f45ff89591186 0x22a4301890100ea 0x256259fc2591246 0x2fe41ce4b6b8c6e)) (q (w 0x141c600c32b17e3 0x1b14345872906be 0xbcc115825e980b 0x8943848ad10d76) (w 0xee410480330816 0x2e741a98bc705aa 0x119460284f50fda 0x12cc1ec8a1d0872))) (q (q (w 0x239c4a6884904ae 0x256c15c860312b2 0xabc15584ef16d6 0x11fc46182b30f42) (w 0xc641354ad188e6 0x1bb40df839d0322 0x1a3432e836b0d46 0x4140a181551026)) (q (w 0x2fda0c8c94d1092 0x108c5af4c078dca 0xd4c5e3855b05aa 0x136427a87ed173a) (w 0x301c21c8465180a 0x21242ae847f15a2 0xae44ac88e7129a 0x64415987a109de)))) (q (q (q (w 0x2dac4ad82ab055e 0xb14461890100ea 0x2eea0c8c93d17c2 0x55c5c282610086) (w 0x1bb432e8a2502aa 0x1c3439485071806 0x29b2362c0750d8a 0xd4c409833b06d6)) (q (w 0x1b1427a87ed173a 0x239c4a6884908fe 0x2f8403a893d12b2 0x10e423684650f42) (w 0x644472873d0ace 0xae44808075127a 0x6464618b6b12b6 0x2f3433b84590159))) (q (q (w 0x286c1e180450cb2 0x38435386f3149e 0x1cf434b815502ae 0x1a2a19dc0750aca) (w 0x5cc26f44599782 0x146c16a828d036a 0x16144a3417386a6 0x2d7402283430496)) (q (w 0xdac17986890456 0x253c424884b06b2 0xae4491860311ce 0x55c07081051152) (w 0x6d603a869702aa 0x6d41ce818f09bd 0x55c3a086f301ea 0x2f820c7c0750d2e))))))) (q (q (q (q (q (q (w 0x11640c787ed02e6 0xabc19d846508d2 0x23944c982b30556 0x6442b2873d0e66) (w 0xae459f8b6b12b6 0x253442482571152 0x2564461892311ce 0x240403a893d17fe)) (q (w 0x1bb41ce417384b2 0x63e5a2832b0cba 0x64628084210d16 0x1fb41a981d711e1) (w 0xaac15787a10322 0x212412b814d0566 0x1d446188e7129a 0x10f4362419189de))) (q (q (w 0x23943848b75081e 0x2534424855f0322 0x1d449e895911ce 0x149429788c306ca) (w 0x196a0c8c5331026 0x19c434b870f169a 0x293c39e83c3077a 0x2f820dac0750ad2)) (q (w 0x1a2c0c787ed173a 0xacc15582af0f42 0x108403a893d1092 0x2d2a0c7c8e7129a) (w 0x1ba4376897d144a 0x11a4210818f0742 0x14cc4098191036a 0x2534424852f0a4a)))) (q (q (q (w 0xd9449e895911ce 0xefc489418f9186 0x2d1a0c8cbf7180e 0x1084602877d0d2e) (w 0x6d615782ab08b2 0x1df45ce867111b5 0x13d459a89130fda 0xacc3d081b509e2)) (q (w 0x2564473894d1092 0x6d65b5895b06ca 0x2cd44be8a2516cd 0xe843be86e90dda) (w 0x10e423281b511ca 0x253442484ef0322 0xd9403a893d11ce 0x2dac4ad818f1186))) (q (q (w 0x6d64c989aa8323 0x256c0c781911685 0x248c480817316d6 0x5ce12c8bff1186) (w 0x13aa0c7c69102ad 0x264c3184191896e 0xe843b986308677 0x1474287878e89bf)) (q (w 0x196e309862489d7 0x24f4454819117c1 0x6460b982591246 0x5345f084b7010d) (w 0x13bc245408784ae 0x2d0c362c4b708e6 0x5cc0c8808717c2 0x2ffc5b5895b127a))))) (q (q (q (q (w 0x21e12c88c31246 0xb820b9c7430c61 0x1c14207419192fa 0x55423687298d26) (w 0x239631f895a91b7 0x552568c349172d 0x8cc12f4b3f9302 0x2d2e3a985c4968b)) (q (w 0x2cfe1b9810f167d 0x9645ff864912b1 0x179c4ac4087810e 0x29e653c82e484b3) (w 0xfbe25b847307dd 0x19ee0e1867b0159 0x29f436ec6dd12d1 0x2d762f688f294fb))) (q (q (w 0x283c30d831f1505 0x12e4320863b0bba 0x283e15c85f508e6 0x13a430d831f14f5) (w 0x18ec2ca85710bba 0x13a62fa84730c82 0x122c246844307ad 0x3525afc00714f7)) (q (w 0x2e428f8b6783ae 0x269c3174b758856 0x25fe4bf8b4c934f 0x1c3c2108a41168e) (w 0x1d44fc8086968f 0x16542b88a0e93f3 0x23fc44c8b5d170b 0xe541754b5d91f2)))) (q (q (q (w 0x2e76101827304f2 0x283e5c285b7141d 0x2e1640a853312b9 0x197454186ed1795) (w 0x2c645e5c10502aa 0x2444402891706d6 0x17d431d8b9d141e 0x2e762f682fb0572)) (q (w 0x19045e6c5e9127d 0x63e0c783a097c3 0x5525e6c6371799 0xdac58c8105137a) (w 0x242c5e689410a66 0x20fc49d880b141e 0x26f617d85f5173a 0x2e7617d89111461))) (q (q (w 0x17d40a18a0f0bda 0x2f3449d8a30979b 0xbec4de814313e2 0x2ea452049bd8bea) (w 0x226a4f8cb7b16ae 0xee42054b7b8bda 0x1a4c382848d1753 0x12a408283d902aa)) (q (w 0x17d423984b9095a 0x26f44508b7b179b 0x26f604389f916ba 0x224c5078a5d1169) (w 0x17724dec087137a 0x11cc27485b90b6e 0x13a617d82b90bea 0x2a0a507c36b1401)))))) (q (q (q (q (q (w 0x20145078bcb160e 0x18ec45a82fb0bea 0x50c5ce4a0f89d2 0x13a42fa8833141e) (w 0x13a45f085ed09d3 0x283e00583d689d3 0x190445085e71155 0x12342218a0e960f)) (q (w 0x13a45834b5d8916 0x13a64fc8087137a 0xb824decbcd1209 0x25f44de8b0786ca) (w 0x12b408281550d1a 0x18ec23985f50972 0x2dee299862e937b 0x1c325cec6710e8d))) (q (q (w 0x97a5e5c52f0a4a 0x1aec5b48a8b04b6 0x1494387425b8d2e 0x2ccc50f8b698a5e) (w 0xd9453c83c3077a 0x103c3608708877b 0xf0e1de836508d2 0x15d42df82891411)) (q (w 0x2ccc12d82110e7e 0x2f2c5b484210e96 0x29e429785250786 0xd9450f83bd06ca) (w 0x29044bf815484b7 0x179c55a42899666 0x21c4de890b077b 0x22cc5e688b48787)))) (q (q (q (w 0x13a44fc80870786 0x1cdc5ea81c28787 0x554346865d0d46 0x282c1cd4575821e) (w 0x11a407e8b468737 0x2d2452789d108ca 0x255c00a8b768b7f 0x13ec320893e8e7f)) (q (w 0xcee19d87328e97 0x119450e856708ae 0xeec1448b4716d2 0x16fa144cb49078a) (w 0x20f449c82890e96 0xd9404388f911b2 0x21c2f68be08513 0x12e424643c38786))) (q (q (w 0x20122dfc473078b 0x2d723a5c9170aaa 0x205c4bfc54d0aa6 0x12e431d8957137b) (w 0xd941b1874b08e6 0x11742a68b5c968f 0x12bc4ab881716ef 0x1d2c23984b90c76)) (q (w 0x12e4245474b8bea 0x179c12d4bcd88e6 0x2f344798831121e 0x1ccc2b284ef173e) (w 0x43c3a58a690e02 0x14845a38a79020a 0x1554405425b810e 0x1d2e1b283631282))))) (q (q (q (q (w 0x43c2578b771015 0x12e43a58a79020a 0x96c49d890b08e6 0x241212dc0870bea) (w 0x12e44de4b778c76 0x2fca4dec95708e6 0xe845ed80ad0cf2 0x197435186ed0386)) (q (w 0x26f408781550d1a 0x119431d895514b6 0xee45a38bf708da 0x28045bb85210b7e) (w 0x2dde5c08700937b 0x1a5c2e2877d0c61 0x1be4082874f02aa 0x2e7e1ec83eb095e))) (q (q (w 0x11945cf8b77148d 0x16fc4fb83b917ee 0x21c2fa84730972 0x8c44de83bd0a42) (w 0x8cc5a381ff045a 0x2d721dec08704b6 0x15342a984730972 0xef4405893b1216)) (q (w 0x8b40ff89bd167e 0x96e043825b0462 0x1ff21dec63b118d 0x12e44608b3f12fe) (w 0x96c1de88b508e6 0xf0c27489f9010e 0xef61b18a7684b7 0x2dca4bfc9b70ac9)))) (q (q (q (w 0x15945aa82af0632 0x1cdc0df83a1073a 0x197411686a30dda 0x15d40aa8a790d1a) (w 0x25042aa880b021e 0x24e441e88d90e96 0x1592116c5210bda 0x1a3439981570906)) (q (w 0xa22241c52114d2 0x8b424182310bda 0x13a41e1825b14ba 0x2a140aa422d93f2) (w 0x1592144c26104b7 0x13ec2b243c389de 0x13a628185648907 0x15d61028201059d))) (q (q (w 0x8b6043864f0459 0x1a8e08283d90965 0x1d2e1f683f117dd 0x26f652d85e71281) (w 0x26724fbc1910dd1 0xd940c849f988e6 0x29762f389528323 0x15c2534c65d14d9)) (q (w 0x1ba41d045718b6e 0xe822dbc3650322 0xbc41304a6d97f2 0x2a161198bfa94ef) (w 0x8b604385a90459 0xed259fc4e50c35 0x28c0db4b4788f6 0x2dde05b80d896e7))))))))) (q (q (q (q (q (q (q (q (w 0x246a577c38915dd 0x2f561168b9f8bce 0x2f545f0c6411249 0x34a043c22d010e) (w 0xdac26f422d8162 0x176c16a4bd58a66 0x1c45ee4bef851a 0x101c22a856697bb)) (q (w 0xd8c1704bf988ca 0xf642544bff821e 0x2eae5d585669807 0x301608783630385) (w 0x1984599823705c5 0x15fa604c6cb0d8e 0x2eae5d58451089a 0x362605c74d0b8d))) (q (q (w 0xe8a606c0db0052 0x14c42b34c0f8562 0x304e11f82ea9823 0x62a60ac54b0951) (w 0xc8c30d40e781ce 0x1ce43b243238c66 0x16f63a485bc8c67 0x159a60bc3cb0449)) (q (w 0xa40544c1988da 0x5c260dc0d901b6 0x4b43894c1d8116 0x144c2484c1f824e) (w 0x308e02783fe9843 0x2872612c46d0f0d 0x1340b64c2787be 0x27a42b24c2985de)))) (q (q (q (w 0x30ae1ef89b493d3 0x5c2616c1370959 0x2041da4c2f8106 0x30ce22e83fe9863) (w 0x11ec2578c35895a 0x4b40b74c378bea 0x30e627789e882df 0x89261dc64910b1)) (q (w 0x5c261ec0330aee 0xb5a61fc16b0096 0xb40198171074e 0x305e1e68c169883) (w 0x310e1698a630449 0x159a622c0a101b9 0x2dc0694c478a5a 0x1c4a128c2511893))) (q (q (w 0x12ba625c139027e 0xf7c24e4c4d88e6 0x314602b8254989f 0x1992629c22b05d1) (w 0x108424c810b022a 0x12744d7857e98ab 0x316601780d298af 0x126a62dc4b5139d)) (q (w 0x1d0c3164c5d92ee 0x317e0a28c4c8e87 0x3186279852313d1 0x1772631c1170935) (w 0x19b436f4c658ade 0x19042f488ea8cdb 0x18ec4774c67919a 0xb4415e8bd698d3))))) (q (q (q (q (w 0x16ac42d4c6b85ae 0x14ac1b2866a98db 0x31c62958a8898df 0x2332639c5e511cd) (w 0x13242454c758bc6 0x31e62ef88ea98ef 0x124263dc5e510f1 0x178446c4c7d879a)) (q (w 0x1d7e3af860698ff 0x23ba640c5f90c69 0x3040e84c838c6e 0x11cc25d8990990b) (w 0x23ac2898c749323 0xebc2054c758bbe 0x17fc2574c87875a 0x322e0ef816a9913))) (q (q (w 0x2d8a646c09102d9 0xc0c16b4c8f875e 0x2f243034c918436 0x321e03a8c871927) (w 0x123264ac3d3091d 0x15246424c978796 0x326628d8624990b 0x21e264dc3d318fd)) (q (w 0x261c0a84c9d8bde 0x12b422e84ae930f 0x32860f9816a993f 0x328e2fa84b90959) (w 0xb424ffc1dd13fd 0x261c24f4ca58612 0x7740468166930f 0x32a632088e6994f)))) (q (q (q (w 0x32ae24584430919 0xe725f2cbe50915 0xacc1d04cad93ee 0x32c632688e6995f) (w 0x1242659c37316f9 0x165446e4cb58a22 0x12a402c84ac996f 0x32de6478cb69973)) (q (w 0x1d420587010e82 0x32f61fa84aa9977 0x12e465c4cbf8282 0x1b82660c5f508e6) (w 0xd8c0df86a58d4a 0x12ca5ffc10f17fe 0x15c2574cc38282 0x193c4d588ae998b))) (q (q (w 0x14ac5138a350ef6 0x31a64688c69075e 0x2842663c07102a9 0x14ac4d54a118466) (w 0x193c47788af1993 0x11cc4714ccb8c76 0x26fa666c3cb11c7 0x239a4dfc473096e)) (q (w 0xfd42594ccf8bc6 0x11cc25d89d299a3 0x33561bc83a899a7 0x31e266bc75d0c0d) (w 0xf2c2484c798c8e 0xaf423d80ea99b3 0x11dc2454cdb8256 0x32f609a8cbc99bb)))))) (q (q (q (q (q (w 0xb8266fc477192d 0x31e46584ce186e6 0x26a64d4863098f3 0x2582658c0910f09) (w 0x4c455d4ce38a56 0x14843ff88cd11a2 0x26ac4b485e91996 0x18ec30488eb11de)) (q (w 0x32dc3a287790c82 0x235444a85ab10b6 0x182632788af18f2 0x225430484c318d1) (w 0x372304cc7911aa 0xebc65d47798146 0x18243db8895075a 0x182663685a91192))) (q (q (w 0xe724b4c5df11cd 0x31a61b289e393c6 0x23743ae8741191d 0x16842c6860710b6) (w 0x225630488e7112a 0x31fa2d7c2570b5d 0x182630488e7112a 0x1d744bb8a271905)) (q (w 0x159244ac3af0c0e 0xffc2544c6d8a5a 0x147c21584e118f3 0x133466c4c7f9956) (w 0x273e25d89ce9907 0x102a647c4790959 0x31cc43c4c939926 0x1ffa639c2f90602)))) (q (q (q (w 0x14ac29688ef164e 0x4cc6144cb78c12 0x27940268ae29853 0x1824414848d02da) (w 0x16842c685e3119a 0x2c22571c59d11ce 0x18242f288790572 0x2b8c09981290756)) (q (w 0x31cc2ce88e70c12 0x133c6334ae38c12 0x32dc63d4c7391ce 0x32ee30182f2996f) (w 0x125a665c97719ad 0x23441d78ccb196e 0x233426484bb11aa 0x2b8c6398ae30bc6))) (q (q (w 0x19042f388ea95c7 0x2b8c46c85e111ce 0x31ce289848895c7 0x31da65bc24705dd) (w 0x7cc58c85cd18ea 0xcc3dc816b1626 0x238441482d314c6 0x31d630482b915c6)) (q (w 0x2aea665c02d02d9 0x16744b44abb8c06 0x23424b4c5e711b2 0x132425d88d5112a) (w 0x182417c8c74912b 0x25a4475889518f6 0x289c30188d0912b 0x298c58988ef1632))))) (q (q (q (q (w 0x179443c82b905f2 0x1d744bb889511aa 0x238441483af0c0e 0x31ea44ac3990c12) (w 0x23ac44a88af175e 0x23ac654860912d2 0x326c3dc489592d2 0x2b8c4148609112a)) (q (w 0x239c3718c9c915f 0x2f5c1e988d9115e 0x225409981290f72 0x20a657186091052) (w 0x25dc4d1489598ce 0x25a610d82d2915f 0x333a4d1ccb102d9 0x20a641488cd112a))) (q (q (w 0x22562fe838d05e5 0x2882571c2f705a1 0x1eda633c2f70436 0x1c9a63ac829190e) (w 0x2444008800b002a 0x2cee1c38b3a98f7 0x12ac25683f9168d 0x18041754b478bfe)) (q (w 0xdb41b8868a990f 0x161414e82389937 0xd1432d42398afe 0xd0c312465b84fa) (w 0xc840c44c9d8712 0x25f408b82e08643 0xc6e18d827c9953 0xa6017802904cd)))) (q (q (q (w 0x30562fd84791829 0x5c2190c3210395 0xfa2048c091099a 0x14ac24c4cb1889a) (w 0x33664c98ac4999f 0xf7c58b89af0939 0x33962f3883c935f 0x339e03a83df12d9)) (q (w 0x63e03782b3031d 0x1232674c5330ac9 0x16746724ceb899e 0x33b63208ce5909a) (w 0x7f60fe81ff1769 0x20b40fe85a11031 0x7f63b386bb0b3e 0x212240cc145133d))) (q (q (w 0x267e676882d8bbe 0x20f24fcc4b713f1 0x21242d0883d8bc2 0x178c4244bb599da) (w 0x173458c4cef99da 0x13bc3f9848f025e 0x14ac1ce856506d6 0x1d9441a86f30e72)) (q (w 0x30f43038b310ece 0x20941688a63064e 0x33bc4188baf05a6 0xae442181fb0c4e) (w 0x267c4268ced1092 0x7ee3d582f9176a 0x21340fd863710a1 0x7f441e41fb933e))))))) (q (q (q (q (q (q (w 0x33b442481fb0c0e 0x267c323884c83f7 0x21ea0fdc1fb1072 0x44457941fd85ee) (w 0x1fce266899c8f57 0xb42418cbb102a1 0x14ac3154835864e 0x20f603781569073)) (q (w 0xb4a421c513139d 0x181c424487b8bb6 0x28144be875d0c82 0x21440fd882103fe) (w 0x7ee32488250c6e 0x12ca0b9c1730b01 0x33920ffc6350ba6 0x173c169458183f6))) (q (q (w 0x20961838ca69043 0x242428c46d0ad1 0x11dc58e499f83e6 0x2ed60ef8cd4963b) (w 0x7ec42685811059 0x16062e9848e83f7 0xe72416c08d159d 0x10e4283484d86d6)) (q (w 0x3396295856499ab 0x207467685e51091 0x17c12f41fb83f6 0x11cc25a8b1e903b) (w 0x1ede41487b69093 0x337a414c4731945 0x18045774ca3899a 0x317e3018c5e95df)))) (q (q (q (w 0x25a240cc6031031 0x4c58e4969860e 0x30de0068c36963b 0x6925bac42316e9) (w 0x1404c41a583ae 0xaf44b44097812e 0x25a623b8b5e8133 0x2ee25afc3051881)) (q (w 0x13e42104c41842a 0x3d45b74cdf89e2 0x18412f4b6f83f6 0x8cc1714ced846a) (w 0xf7c085849a99df 0x26264c4815099e3 0x33ce019857707ad 0x205267ac3df0afd))) (q (q (w 0x1f34455895d164e 0x42c24c4cf7911e 0x4d4095873a99f3 0x33f62f0894099f7) (w 0xb8a67fc3df0935 0x122a5cecb17173a 0x622208c48f0822 0x74e0e881d303aa)) (q (w 0x84a680c11b05c5 0x4144d74d038502 0x294c1218c7e9a0b 0x77c2188b1104ce) (w 0x5c4245816d17ca 0x173c04480050012 0xb5c1a4834b0572 0x21742ed87f30432))))) (q (q (q (q (w 0x22c44ac4243860a 0x179c458893c98ff 0x253a683c34b18fe 0x341c16b4d098bbe) (w 0x90c26785a10432 0x147c2474243860a 0x341e212842f0762 0x342e299852d124d)) (q (w 0x342c403852b102d 0x34365fe89589a17 0xd2c26788b10696 0x341c02b82669a1f) (w 0x86c16982050bb6 0xc140b08d0f0132 0x15e1a4834b0486 0x1fc687c3a702cd))) (q (q (w 0x8142ed82bd1a0e 0xd2c121830505a6 0x11b45194d118692 0x15c1828d0e9a27) (w 0x15e02b8d1104ca 0x246c405811f13d1 0x253a687c5e11142 0x345649d8d118bc2)) (q (w 0x345e26780571922 0x256a68cc5df18fd 0x134445487a11a26 0x13bc6878d139026) (w 0x133423f83d7091e 0x2e5c16885db1922 0x12ec31f8d0b099e 0x11b45504d0f860a)))) (q (q (q (w 0x248c4a387a107be 0x59c0828d1909a2 0x343c212807f0b32 0x11fc1d482a7156e) (w 0xb4415e85751922 0x342c32484cf060a 0x1fb255bc4bb0c7e 0x22c44ac8d130a06)) (q (w 0x18fc55b81e903de 0x3244121847f0c92 0xaec13e84cf172e 0x85468b8bb505a2) (w 0xc1402b857505ae 0x26964d2849c80af 0x126255bc5e11251 0x24d2687c11f0a76))) (q (q (w 0x2adc4984d138c7e 0x133c02b8c911a2f 0x346e12082669a33 0xd2c68ec5df1265) (w 0x133c02b89311a32 0x12342d683d680af 0x324416885db1956 0xe9c0b84c91860a)) (q (w 0x15c648830504ca 0x346c13e42658486 0x2f94683843100fe 0xb4c10285db057a) (w 0xd2c19e834904ca 0x90c1828c91068e 0x177c492405780ae 0x9962fc858a8487)))))) (q (q (q (q (q (w 0x2b8a639c4b518e5 0xe3c0e74ae38572 0xa9c147831a839f 0x7344e481af0362) (w 0x20ae41589688637 0x2726025804f0955 0x32461b9811f05c9 0x1262683c5350c55)) (q (w 0x123a29bc1110a6e 0x4440aa4d198bae 0x159c21c85649a37 0x29260fd8a489a3f) (w 0x1952570c1fb15c1 0x7ec32c465583f6 0x19960fd86648cb3 0x1982520c1fb1481))) (q (q (w 0x7ec365466183f6 0x1b360fd86cc8d97 0x197a363c1fb0d8d 0x7ec361465f83f6) (w 0x1a260fd86888d87 0x1a2a22cc1fb08b1 0x7ec5f9468b83f6 0x2e4e0fd8b9297e7)) (q (w 0x27c2135c1fb04d5 0x7ec5dd49f183f6 0xe0fd80029777 0x2cca5e9c1fb17a5) (w 0x7ec6044b3383f6 0x31560fd8c549813 0x1a2a0fdc1fb1935 0x12ec4914c9b88ca)))) (q (q (q (w 0x133c3df4d218f96 0x2dea690cd210972 0x1bf43954b7b86d6 0x702395ccd50dfb) (w 0x156a020c1bf0082 0x38c0df4cd589c2 0x29043a74d2381c2 0x289c22b83e10b8a)) (q (w 0xac4345474f92c2 0x347c692c46f0563 0x47424c4d278ace 0x240c23687a2823b) (w 0x2dec56c877c9a53 0x19942104ad986d6 0xe8c1ad8bf296f7 0x4f42564d2b873a))) (q (q (w 0x2c2a696c47b0c06 0x27240b44d2f85f2 0x4dc55d4d31826a 0x2d1c1ff84aa9577) (w 0x14e41ed84969a67 0x48e32c81229a6b 0x292a69bc1111311 0x148c3874d3985ee)) (q (w 0xa6c2e24d3b8a52 0x34fe17c8b089a7b 0x124265bc601196d 0x21726a0c3cd099a) (w 0x178c4a74d4385ee 0x351e2ef89529a8b 0x31ac6a4c5db0919 0x24426a5cc3f05a2))))) (q (q (q (q (w 0xfe46614d4d8bc6 0x1b0636087669987 0x222a5cec2331739 0x4cc373488b8bca) (w 0x8cc16f46e78252 0x35463248d469a9f 0x17d4660847318f1 0x354e119826098f3)) (q (w 0x35561758c5105d9 0xae45bc8c5105d5 0x1fce3f98c4298a3 0x2fb24cfc99f00ad) (w 0x32643f54bed8d9a 0x356608d84989aaf 0x3402c805503a5 0x253c3238d4683a7))) (q (q (w 0x16de08b85b69ab7 0x35762958c6f0939 0x357e15c82f91885 0x34526b0c5e11275) (w 0x318a68ac5950b1a 0x31ca6b1c75d12ee 0xcbc3664c7388e6 0x25dc4b04d658652)) (q (w 0x35a603a8bfa9acf 0x1d9c33882331409 0x35b619b868a9ad7 0x170c3634d6f865a) (w 0x38401186889ae3 0x98c0aa8157046a 0x35ce03a8d5304c2 0x35d61f381210935)))) (q (q (q (w 0x35826bbc11112d5 0x308c0b44d618b3e 0x27406a4c23895e 0x35ee6b586069af3) (w 0xffa662c05b1989 0xb1c1d14d7d80b6 0xd944118630858f 0x33fa6bfc52b022e)) (q (w 0x190452e4d8192ee 0x35742be8a1e94bb 0x45c1b28d7f0a56 0x1ddc50989609abb) (w 0x24ea41cc52b1072 0xe8a52ec59d14ba 0x208c4d5497f92fe 0x2baa6c1c365022e))) (q (q (w 0xd945424aeb8772 0xe8c5058262950b 0x15602a83fe9b0b 0x31426c3c10902a1) (w 0x35444604c5185ea 0x34226a8ca5d129e 0x17043154d0994ba 0x945e94d898a5e)) (q (w 0x199437d83c69b17 0x363e1ec8bce9b1b 0x364610682af04c5 0x2aaa238c71908e1) (w 0x1c6623b82c10272 0x29744a78d6111fd 0x351652e8d449ac3 0xe74193832b1aad)))))))) (q (q (q (q (q (q (q (w 0x15a26abc5b906be 0x364e234840f087a 0x14cc5e58bf31ae5 0x4926b9c8e10b62) (w 0x2fcc1b283e30cc6 0x21341d1839d0816 0x189424783270772 0x355c6b9856509de)) (q (w 0x24846a2891108e6 0x255c2d885b919c6 0x25dc35d86f30c6e 0x5540ab80e10eba) (w 0x1ce46c987670d2e 0x1d430387650e0e 0x29744a78d6110da 0x191c49787c91aa2))) (q (q (w 0x2512092cd0912a6 0x3442092c1251a2a 0x168449d43e394ba 0x18c32c86d08cc7) (w 0x198a368c2b500d6 0x103a092c12507c6 0x45433243e380ea 0x13e42b446638216)) (q (w 0x45c01e82e28f93 0x338e36186b092a7 0x8ea684c3590739 0xd7c365423b99c6) (w 0x745204ce386d2 0x340412e82610242 0x171469e829d05ca 0x16c438786c90e9a)))) (q (q (q (w 0x7635d867111c2 0x20940b3807f0185 0x494183842d04ee 0x356a061c277145e) (w 0x1b9a412c92f14ba 0x1b9e15c81251a86 0x244463889c70fd5 0x209409284cd0832)) (q (w 0xae417c859f1346 0x349a20cc125025e 0x285c5d58b350556 0x1bcc47085b106d6) (w 0x264c5e087410ece 0x165c4a284030eba 0x253c30387650e72 0x1fae412852b14ba))) (q (q (w 0x1ce43f584191021 0x29744a786070eca 0x1e140b347eb90da 0x25844a2858d125f) (w 0x20944ab852b025e 0xae409282f912ee 0xaac68f8c9a938f 0x285c6238b35055e)) (q (w 0x2f0447085b106d6 0x1e7a688c8250a56 0x271c0ee856708da 0x1fac47f8d111022) (w 0x1d9c379852b024a 0x1d9439c875d1326 0x253c41289570c0e 0x723f5c86d14ba))))) (q (q (q (q (w 0x2cd451384571a3e 0x229c6b583650c62 0x25dc3b3852b0fd6 0x1d9439c875d1326) (w 0x253c41289570c0e 0x766a8886d14ba 0x25dc4b0841911fd 0x181c3b287390eba)) (q (w 0xc1c15c8cb7128a 0x14ac00e86e7024a 0x29744a7882512ae 0x181c66c875c8833) (w 0x2042373ca5d129e 0x10664ab86e70832 0x347c53682b10f3d 0xa7451381dd08ae))) (q (q (w 0x1b043188b350186 0x343c1b281051022 0x2f0420c88a70322 0x49447085b10732) (w 0x10c4216855d0ab2 0x264c4bb852b0926 0x181c3b287390eba 0x29744a7882512ae)) (q (w 0x15c6a640c3803a 0x49400e80c31182 0x29744a788250aba 0x7652e894f1116) (w 0x59a061c4510d15 0x18dc00e42b18112 0x7652e894f1a8e 0x106629485230d15)))) (q (q (q (w 0x273a2d8c1211481 0x353441281250786 0x253c30387650e72 0xf0e52e801d1242) (w 0x5aa114c5a10451 0x16e45c446e783d2 0xf0c290801d1242 0x178464b893a8b73)) (q (w 0x9dc1c981d307fe 0x11cc218842d04f6 0x248425d85211576 0x29744a78125003a) (w 0xf0c4ab85331022 0x104c1ff41d3904a 0x10b4698848d02d2 0x12b42ff81d303be))) (q (q (w 0x255c29988110956 0x11cc09284bb131e 0x24842908d451222 0x74e41283c3003a) (w 0xe4429985b912ad 0x209413d82771022 0x18fc4ab42778786 0x20941e188110a66)) (q (w 0x74c09b813104ee 0x7600e8921024a 0x1992092c33519c5 0x115c31541d38242) (w 0xa5411e4277892e 0x98a11ec25f04c6 0xabc363427b80de 0x205417a8b228723)))))) (q (q (q (q (q (w 0x340c12f43c39156 0x982209c2331aa6 0x98a216c25f1a06 0x1bfc5a54287850e) (w 0x20439843e987d2 0xc141a4898c8863 0x1e7e17c89dc8b73 0x16e23f5c2f913cd)) (q (w 0xdfc45545b983d2 0x80c13e481192ba 0xbb4177837706f6 0x6c5cc4825803a) (w 0x6c011826290db 0x1f3417c88aa8047 0x1fae15c87ea9117 0x18ba453c0b100b9))) (q (q (w 0x17f417948c1862e 0xd741b386c691c3 0x23fe195839c86bb 0x223a488c29f015d) (w 0xb5a490c8910c6e 0x192445c493b860a 0x80c17549458c8e 0x191c49a494f840a)) (q (w 0x4cc39849578c6e 0x8045898129131b 0xae45108b0914c6 0x24fc455895d1116) (w 0x271e00e888f0f9a 0x25224eec6371121 0x297611989e78b1a 0x221a591c1950739)))) (q (q (q (w 0x9f25a5c8850b1a 0x7405a427d803a 0xde600e8378816b 0xd12518c01d1461) (w 0x7452a4345803a 0x294e00e8a5294ab 0xe1219fc01d067d 0x741a14385803a)) (q (w 0x2c6600e8b188687 0x20ba589c01d1625 0x74005482f803a 0x4600e80108017) (w 0x69200ac01d0029 0x745ae41a5803a 0x283e00e8a0e96bb 0x1d2a53fc01d14fd))) (q (q (w 0x7464e474b803a 0x196e00e865a9713 0x2ed218dc01d0635 0x1634420401d803a) (w 0x49c3984841907e 0x2ed6629825e9733 0x1b2a629c00b0ed5 0x92c5cd4c9d86c2)) (q (w 0x344600a87309a1f 0x314e00a801118a5 0x3456102820105a5 0x1c4a693c10502d5) (w 0x9f2698c00b002a 0xc840e84d43871e 0x344205fc12d017e 0x161a190c00b0022))))) (q (q (q (q (w 0xcbc3654d118b8e 0xce43ea4d458652 0x7540ee87809a8f 0x1f440f387828f03) (w 0x27543ea47818f02 0x304e1c28c1293ab 0x2846a6c17904f9 0x35461a281b70362)) (q (w 0x9f269cc21b1a71 0x223a1c1c3890706 0x2f402e48119022 0x5dc18d42418482) (w 0x26364c688aa8637 0x9f2698c0111a61 0xae465b437786ee 0x198c2268420996f))) (q (q (w 0x3f42b38b531a3e 0x213a6abc3af0a56 0x1cb26adc2011772 0xe24174813f0272) (w 0x7f45718343047e 0x49c18d4d61904e 0xdde1bd83768637 0x34ba114c22904cd)) (q (w 0x3f43324d6b8c02 0x4c18d4d7381e2 0xa8615085c48637 0x290e1c18a4304f9) (w 0x365609781e102d5 0x365e09f813911d1 0x36663f680f90f95 0x1ce424c8d57092d)))) (q (q (q (w 0x1f4c5894d57946a 0x12641ac866a9627 0x298c4128b189b37 0x319c49e4d9d8572) (w 0x49c09688e898cf 0x9f451d8b3a9b3f 0x25ee4bd8c629477 0x47c59dc52d13d1)) (q (w 0x36862a4878e98c7 0x12626d1c64712b1 0x2c126d2c52b18de 0xd4c16b4b0580f6) (w 0x36a62d0893c9b4f 0x36a231cc63912b5 0x1fc3984da98bda 0x85413e4dab8112))) (q (q (w 0x36b616882d70576 0x17a44994daf94aa 0x36ce08b8da49b63 0x27a26dac63b12b9) (w 0x19044464db78a56 0x36ee2f6893c9b73 0x256a534ca6902a9 0x1ca40aa4dbd8c6e)) (q (w 0x36066c0868c8e53 0x2e626adcd5b104d 0x17a44ac4b99825a 0xd361a683b29b7f) (w 0xac26e0c52b14b5 0x4fc39842b183aa 0x29041ae4dc38272 0x6be0bd81ae86bb))))))) (q (q (q (q (q (q (w 0xf961f383e516f5 0x230a6e2c6471261 0xd6c64e4dc78c92 0x372619381b6993b) (w 0x10326e5c53b1a6d 0x4b43964dcd88da 0x4440a84dcf824e 0xbc617882629ba3)) (q (w 0x22326e9c46d1601 0x2f413e4dd58be2 0x376604081669baf 0x321a6edc11f1025) (w 0xae41238c4106ee 0x4438b43038606 0xb22620c0150016 0x178c46146d78dae))) (q (q (w 0x59a6eec6410c92 0x143c312481d903a 0xe1c6a14ddf8c22 0x350e1ef8a10870f) (w 0x37526f0c38303a1 0xa4c3454dd58c82 0x379603081549bc7 0x9826f3cca90d19)) (q (w 0x1e44744de980ca 0x2d460188b509bd7 0x34fa55dc4bb1575 0xbdc65b4d3f8572) (w 0x73e2ab81ce996f 0x31e24cfc305133d 0x1edc0914c798972 0x28ee52a8a3a8247)))) (q (q (q (w 0x36b26d7cd151b5d 0x345451845758aea 0x36b65d78d609463 0xf9205fc00d017d) (w 0x345458c43e5875e 0x29265df8a489633 0x18926f6c3531395 0x146c1688def8baa)) (q (w 0x75c5824df186a6 0x36b617b8dac960b 0x2cea05fc42b017d 0x19cc3464df38222) (w 0x80e10183428ce7 0x55a563c2b9158d 0x15046d04df580e2 0x17b42cf893c9b43))) (q (q (w 0x16344a34df78c82 0x17b44b0893d1bf3 0x1d40ab868d12ee 0x19042958df71202) (w 0x19044ad89310f96 0x25842cf89009bef 0x18bc1ac8b0f128e 0x24f408289771326)) (q (w 0x31c42f689e90e66 0xbe43cf87ed09fa 0x19044ad852b1baa 0x37542f68c66961f) (w 0x24c45878df710de 0x37e2587c6411152 0x191c5874c6792c2 0xe0c5818a42961f))))) (q (q (q (q (w 0x2c0e2cb89469487 0x37de1b28a1f0466 0x24f458785a710de 0x19044ad852b0bda) (w 0x37ee3208dc51bba 0x24f43bb8a1318cd 0x240458785ed1356 0x24c42958ddd1bf6)) (q (w 0xb7a587c64112b6 0x2c3a336c2330cda 0x29a2587c6370c8e 0x23041354a6980de) (w 0xe841ce82ab055e 0x29140eb87a09183 0x1c942778697036e 0x1b1a6fdc49913d2))) (q (q (w 0x53c08a8a411b22 0x253449e828d1bf6 0x11ba6fdc86f11ce 0x18ac52285670b82) (w 0x13c427c86970e66 0x12644f4872512ee 0x2fcc1314dfd8a56 0x37f40a781150cc2)) (q (w 0x3f42018591128e 0x23041af86bf01e2 0x3e46ab86f10ef6 0x377407f861d0a56) (w 0x37f64a688e7161e 0x1594331846519bd 0x1a5c39981550ace 0x1d4633872512ee)))) (q (q (q (w 0x204c6fd8dfd1202 0x23041b5835f06d2 0x1dec1a98b8f0412 0x355c44686f10d7e) (w 0x3f407f80f901e2 0x2c3c30e87cb1b32 0x14ac43788e7129a 0xe7a07ccddd0732)) (q (w 0x19841b5836f17e6 0x1bcc4c980450246 0x1cf43998a3913d2 0x3cc63884fd064e) (w 0xae43f682d10202 0x2c3c16c82f90f3e 0x377429588e7129a 0x19046dd40f3829a))) (q (q (w 0xcac5f983a08203 0xe7e6a18df88247 0x3cc454859f1202 0x3e46ea81011bba) (w 0x1904437893112b6 0x155c1c7863481e7 0x34fc5318b1281f3 0x40642582f90572)) (q (w 0x3ca1c7c08302d1 0x4bc49740f38c6e 0x3ca460c2f90572 0xd0c2ba40f38c8e) (w 0x19046d480f28aeb 0x1cea497c5e301e7 0x7f44f94a39827e 0xe0c17949f385b2)))))) (q (q (q (q (q (w 0x2c4e2f7893c961f 0x2922633c641111a 0x42c4c44c719326 0x2aae23b8aaa9aaf) (w 0x36a608a803f130d 0x1bfe37f8cb1092d 0x1bfe37f81150931 0x34c2633c58d18cd)) (q (w 0x21ba658c50b0a2e 0x19043e54dd58c82 0x37ee23b89d29bbb 0x1d45d8cbb102ad) (w 0x37fe2f288769bfb 0x15ec2f085e51695 0x289a633cc671697 0x2e40e84e01880a))) (q (q (w 0x36a702c5491c07 0x17944414e078172 0x382e32089309c13 0x1fc2706c46518a9) (w 0x13bc28d87e519ca 0x34e0d180d299cb 0x68e19583350d95 0x1c72707c5e513b9)) (q (w 0xa041d14e11822e 0x3842164c32f0592 0x25dc6674e118a56 0x11c24e4e138d1a) (w 0xec2023c12105c6 0xf3c2198011002a 0xed42474e1587a6 0x440058a0f002a)))) (q (q (q (w 0xebc24b4a0f8866 0x18c1f0896a9c2f 0x2cd41b4874e9c33 0x14ac2328c551a0e) (w 0x344340873c8e9f 0x379608a8de49c37 0x333a70cc1151c31 0x6443ae4e1d822e)) (q (w 0xb1e16382629c3f 0x1ce46c9874f0acd 0x38862958bbf0e0e 0xe8c1ce835f17e5) (w 0x389623a8e149c47 0xb1a46fc8df0815 0x314a163c6f30d76 0x1262713c50b0a2e))) (q (q (w 0x4745204e298a6a 0x38ae0eb8d50823b 0x347c2b38685176d 0x38b65738496976f) (w 0x1fca1fbc3f70b15 0x12223f9c5cd0b9e 0x34da717c50b08ea 0x359c3804e3181ee)) (q (w 0x359c3994e33881a 0x38de6b3868c9c6b 0x28340e84e3982ae 0x283605b8e070392) (w 0x202a703c5e11141 0x178445d4e3b8bc2 0x38fe4be87dc9c7b 0x39063d080711201))))) (q (q (q (q (w 0xe5e1368271072d 0x34125ffc0e317fd 0x341617582ed0456 0xcc407b86d702ad) (w 0x2996532840c8daf 0x346a721c5e51121 0x2c5a722c90100ea 0x17844334e478466)) (q (w 0x12745748b169c93 0x2ba61ef89770e82 0x552725c5e10f85 0x8cc4bd4a87950e) (w 0x8cc1ef897a9c9b 0x93612683f692f7 0x2a1e08283df150d 0x1a3236bc20f0dad))) (q (q (w 0x10cc1da4e4f8322 0xd8c6f38dd09ca3 0x379e42389129ba3 0x2fca6bbc53b1aed) (w 0x9b460d4e538e1a 0x34ae0d18d2a9cab 0x11a472bc5010ad1 0x396e15583a09cb3)) (q (w 0x2302695cd2b06c2 0xd7c47f48c183ba 0x39760d18bde91ff 0x122c0b484771861) (w 0x11bc03386649863 0x55c6ab8da90842 0x159c68f868501ee 0x35046184da98a56)))) (q (q (q (w 0x49c1d84c31899a 0x13346188491025a 0x47c4cc4c319a82 0x30c272fc3731333) (w 0x115c1f44c3183aa 0xb7c513857d053a 0x333c1b281210c62 0xcd460743e98a56)) (q (w 0x115e5e8846f0d16 0x25f44bb899307d1 0x347c342845687d3 0x1d9437987390ace) (w 0x14ac4c98bc10ece 0x11be1b48e5a88af 0x396e06c828f1835 0x35264b884cd1a91))) (q (q (w 0x347c3428bd10e19 0x1d743b289930e72 0x278c30382af19c6 0x325a730c52b17be) (w 0x4bc6ce4e63899a 0x18dc5544e6585f2 0x2f7c09283a09ccf 0x380459b8c54824b)) (q (w 0x39a65c683a098ab 0x2f4462a845706d2 0x2aa43428d1f0ace 0x216c249863710e6) (w 0x1d9c34b86f310d6 0x1ce43ae899312ee 0x472735c7af0eca 0x6da08cc4990232)))))))))) (q (q (q (q (q (q (w 0x141a08ecb8317de 0x192471e46fd8dfa 0x39b603c816697df 0x74a737c0690cc5) (w 0x19920e9ce171ab2 0x385c3b38671008e 0x11e3ae89771ab2 0x2a5a59bc069166d)) (q (w 0x264c5e8406980d2 0x1d9439c875d1ce3 0x39d62958bc29ce7 0x21f273bc44d092d) (w 0x1fe43eb881f1862 0x39e65df89549863 0x395273dc6011cc9 0xacc13d4e7d816e))) (q (q (w 0x146c1a988f084f7 0x11bc342845891e3 0xcd437989930e72 0x1d9c3ae87651ce6) (w 0x398629586071cc2 0x236449c8bef1c92 0x39fe2f086371282 0x26ac450879f11a5)) (q (w 0x18dc4a0852b17de 0x264c2f08e7f0fce 0x1c7a469c6070eba 0x14ac2b38bd1089a) (w 0x25dc4c982768e3f 0x9de295871f0e66 0x258401182af1491 0x1aec13b8dfd0e9e)))) (q (q (q (w 0x1ce42b389930ece 0x14ac24c810b0eca 0x8e303875d12ee 0x75c104827b0f31) (w 0x22141a988f1171e 0x181c3b386bb0bca 0x1eac40583990c0a 0x234c3e18e610fce)) (q (w 0x24e446c86371282 0x9ee2f08e4917de 0x1c7e19a82af0745 0x347c3a7c75f0e6d) (w 0x236604e83d691a7 0x250429588d304f5 0x37fa13dc5e10c6e 0x14ac6b348d38c92))) (q (q (w 0x37fe2c688bc97df 0x37fa73fc59f1165 0x1d744bb8e7f12c2 0x2f0c295864904f6) (w 0x18aa5e1c6070c3a 0x195437b42a18542 0x133428d84909bff 0x39fe48287f10796)) (q (w 0x359c740c58d1295 0x16344344e839cc2 0x25dc743c9611d0b 0x18dc73c8e830eba) (w 0x1d744c98bc304f6 0x1ce472c814d0f6e 0x3442741c6070eca 0xd0c17482930456))))) (q (q (q (q (w 0xbe42e482d11712 0x17944488e650572 0x4bc3a9885307be 0x39942f289209713) (w 0x22b45c4894b0c02 0x2554429870d1a56 0x148c31b8aa91a16 0x1874741852b0a52)) (q (w 0x1d9c3798bc30926 0x5343db875d0e82 0x181c3b287391cb2 0xd6409189e29243) (w 0x34ac456812f03a2 0x1e9438680b903ba 0x2aa468589550e7e 0x148429585230c6e))) (q (q (w 0x15a42b2846d08ca 0x2484277850b0a2e 0x1bcc5e184931cb2 0x181c3b287390ece) (w 0x1592091c14d0f6e 0x241239fc52309ea 0x347c73089218c6e 0x23f430387650e72)) (q (w 0x2e2429589209713 0x5343db812310be 0x13bc64141239786 0x24863b287390aca) (w 0x48e13d859f0245 0x2924157828717bd 0x25842028e851d02 0x1aec13d8465092e)))) (q (q (q (w 0x1d744c989770ece 0x1d9439c85671786 0x179443e42878c0e 0x1f7c1f488990f3e) (w 0x1d7413d82871cfe 0x2f0c31b81230c0e 0x36c03c873a850f 0x1e9471580b7181a)) (q (w 0x29260ea885308da 0x10f420383df1d01 0xc6c52485690dfa 0x1fc44aa81d50a36) (w 0x14a42918d0b120a 0x18dc14385210a56 0x9ec49784930c3a 0x181c3b287390e0e))) (q (q (w 0xa1e091814d0f6e 0x248429586371cfd 0x9ec09182870806 0x38345c441238c0e) (w 0x39ac73087cf166e 0x1d9c34b86371cf2 0x347c2b3873f1326 0x25dc70b87650e72)) (q (w 0x9ec2cf86070eba 0x552143cbc30246 0x1d459b84210cc6 0x23bc3e789551cb2) (w 0x1a5c31b8e6b120a 0x1d9439c873f0ece 0x181c2cf85290a56 0x2f0c091827b050e)))))) (w 0x50f 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(14,58337607600934472780079257),(17,172883549119448590943611209885313503928345),(20,828755251309944965),(32,10551960982613777399815),(35,15091134561036817326084),(42,1035941177416278159),(43,8265100717857529208985),(52,1261037035473543173),(62,74960817123383302285303928),(67,8412530502476195242009),(72,7859218300091782922393),(75,900812294652559497),(76,1031423831812808851),(90,65893984215284271065137287),(95,67103020661321796974485639),(97,2251609936497483573855380341899308),(105,57127648642045178941653128),(115,981886983952621719),(121,139096274690133),(124,9408965512752537133215),(128,77078171616918101954863224),(140,119998505593084561080967172),(142,4624934147632545862865663305187485),(145,76472417160289553727889495),(146,1000352270494174421008085549085),(165,7896021713497137275014),(183,65288783381672462371586183),(185,4685968447312394436646),(191,9224371956933029240979),(199,2398355975300804935697),(200,1860056469454905366),(209,14905446628856040898589),(210,547235391754325852236236857479),(215,8117553768722198667404),(218,1860056471401144375),(231,9408771818932743168154),(233,123625283051928447866822660),(253,2576128490155799620174094440783916),(254,100617462030469),(255,77078097798434203052261526),(257,1139514621721690279),(265,10773348927599370608644),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(276,55617229304851533256523908),(278,5903674255651797794951),(284,108209708004933900502892550),(285,262474118076930293647676858374),(286,732949363068065805943653335046),(288,59848285192545700758487175),(289,138552827387990),(294,9076838540037728886919),(296,3691814546196360548097185681571974),(297,1035927981531660455),(298,1035923583082487942),(300,138555109081189),(301,163279154626568),(306,1148544913740710054),(309,307041168527758110209454997532),(315,69825498636367),(317,76472970765281994583318615),(318,102266259734690),(323,76472417160271959931150365),(324,1771072099553237975048),(326,125355601207437),(331,1396146124343336982),(336,115465919361872275654164543),(344,55616823417928518548504709),(353,9335160511064274591891),(355,130868618288730361684992008),(356,11807303351597028188180),(366,2398355982998929981462),(372,855785096552431766),(376,1589797059492610056),(385,76473081355682694657548450),(389,833250047998459944),(390,833250051756556328),(400,1135026966690889852),(401,138555311210687),(402,76471568700152851159310493),(413,1589840494832894014),(415,869298643609600157),(417,1139514621721690274),(418,1139514621251829917),(422,609126650177158998776142250116),(426,194072325898302),(430,2150098845719631791801134055735300),(439,1720444882952609823),(443,869299743725289634),(444,869299742987010207),(447,1148524020133961878),(449,860288145685758111),(450,1148522920622260386),(451,1148522919883980959),(453,9298023808193663434908),(455,7969714099905612619909),(456,119687567144357779625852969),(459,1144019320927789214),(461,1337604827618181168),(463,41210712855604669624680335092625104937),(469,80273342496835),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(478,2398324448454548594696),(481,623980117149097099099533393950),(482,1121514519011147972),(483,11953940565911115702276),(484,972894631259349149),(490,954875284611965060),(491,1026932878649892996),(497,12101424440460393652249),(498,262474421489161483201370275844),(500,124826276785102181957640247),(501,12027736550504854511622),(503,1040453574143418569),(507,9076838540037728813191),(509,1035945575865450695),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(520,990909030104375495),(521,6004316230797366559186940187443204),(524,2150175607069896720337866884235308),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(534,732948758531360015135107252228),(535,986377388634980484),(536,76169742915970285777748092),(537,119860593524899),(544,126034501605920164077404172),(555,562209112598820198073757271263620689674269),(556,519972560299795235629690440237428496515116),(567,1441221704109383721),(568,262472305868950137102397882384),(577,1585335794821480533),(597,999917878962077846),(600,1013428127551529110),(616,977365239832674376),(623,4685968442362645954608),(628,1585335794821480477),(629,9335169515514481582200),(630,75566055071195379098968221),(667,1540281106178498585),(670,2555846082063747991168796903096350),(679,9408830389920510238877),(696,15436906723),(698,9334881263145949929634),(704,138003474981060),(727,1117019166727536681),(728,119989097627488584571437060),(731,4685864843627626627097),(732,68916889154720540321357977),(733,1639378441399468076),(734,1747456585514975276),(735,136903627808964),(738,1648378493358686254),(739,1648386740299874350),(744,1148553160145223870),(761,14905527723888520888372),(772,1491011),(781,1144052860663316666),(793,3088737),(796,1139547060267106424),(810,1751936540138848260),(811,138555176222784),(812,1769950938648330244),(813,9335043388884110295197),(814,3449113),(815,1751958533056086060),(816,1823994134176776196),(817,15089828501747556081668),(818,1842008532686258180),(819,945855437886111891),(820,1878051627853185044),(821,188574767759422),(822,463909248687333417),(823,188570405363750),(824,3547447),(825,154485075001366),(828,3318031),(829,67962582286406772106685809587392741382),(831,3481873),(832,3547409),(833,3252501),(834,1585336894333083677),(835,125354527137816),(836,212945636025492529259076435972),(837,262470492037476332793191841836),(840,2629913),(842,3514649),(843,3547417),(844,3350811),(846,3416349),(848,3547421),(849,9076798001593969074199),(850,2547999),(851,3547423),(853,3252517),(855,3350821),(857,3252519),(861,3547433),(862,3481897),(864,207262103035942),(865,1769972931565568044),(866,118211795820637),(867,1783483730447679532),(868,14499618272979467206722),(869,1819512527466643500),(870,1842030525603495980),(872,12130544221903226470881691335905116169),(874,11252991316006586122306),(875,30527775260712291088408584),(876,3449141),(877,138555175731253),(878,1400689309610598431),(881,136901480063140),(882,120960709206085),(883,7969862735736215904406),(889,3547457),(890,3252549),(892,3252551),(894,2515281262251981731506388558430236),(895,1002834798742294250698641571865),(897,3449161),(898,3481929),(899,3514697),(901,3318109),(902,14942340130748496445506),(903,14610298737421724516418),(904,80273342496875),(905,756685010740740136),(906,1026900988382969956),(907,900800198816596040),(908,959367336615452819),(909,1121499673590669476),(910,227055460081686),(911,1441187617906696221),(913,194068164886588),(915,954843394345042004),(916,2951807851951399550984),(917,20605184100368234344513846969725632540),(918,864771401797632064),(919,707149263868641413),(920,1134987379439861884),(924,3514721),(925,1143994578694602878),(927,1585320401255981085),(928,3383655),(929,197370860912702),(930,3481959),(933,65894390187793823386845316),(935,2891897),(936,963850593599782998),(939,819735405523927094),(940,1035908187637710950),(941,684627416702812184),(943,3448953),(944,136903425425480),(945,3088743),(948,1008886589873487968),(949,810728206269186100),(951,3416445),(952,657604719426961424),(953,3137857),(954,4401810305995681375456423547379846),(956,923325895078453384),(960,725163654659670032),(962,8412544059460740776073),(967,1117012568181407864),(975,1139511323186667673),(981,572004985794191385),(987,548888),(988,7268841412844082880644),(996,1585320400853270605),(1001,9150409303414520447096),(1006,1396163717603188767),(1013,9408663735840623763606),(1017,611611296037914189755713912985),(1024,711649014467035166),(1032,76169447754543311553478708),(1036,7932928714643804070023),(1038,732916119748294632478486085668),(1040,135802035544228),(1041,210560637919254),(1042,74356059178275094828253334),(1044,1121518367436087446),(1045,65289853472986468395065491),(1046,6457121622106970464401),(1047,77075810226508334890238102),(1048,66522131382292),(1050,101167217918013),(1052,4685968447312595968073),(1054,1261030437329993745),(1056,10939580516),(1057,1139534415213011097),(1059,15302557817),(1060,139103322169557),(1062,1441221704109490207),(1064,1585320401322975249),(1070,828761849185247365),(1078,1333088032240345093),(1085,116010826244260),(1093,9297992278594801811480),(1098,9408663734191356371094),(1099,138553766936697),(1107,59847953106111429574983815),(1111,227059285286982),(1112,16913301625),(1120,68915524041608742856499345),(1125,7859263343234412232836),(1127,8117540287060575830148),(1129,139100301500480),(1131,15302295673),(1132,68916298890444174362026125),(1133,29319144656548039114235912),(1135,99140034735174198778970120),(1136,9408695262138332397718),(1137,118211795820740),(1138,136352394887288),(1140,1116972980930379896),(1142,7047444454062500708488),(1144,42041865968844710393240889763975897240),(1151,1441221704109482013),(1160,9961593115210722435078),(1175,16979255381),(1181,869298094323564697),(1186,16979329088),(1191,1107989974287311011),(1193,11437373169105750794247),(1195,16979574880),(1199,1441187618913443871),(1200,1540287703718486089),(1201,194065480204296),(1202,3579091739243838603272),(1203,9076653869361651949718),(1204,1026939476592099475),(1205,3468379737509561810952),(1206,3579060201952221798408),(1207,12618009843414641926169),(1208,869298094323679385),(1209,869294245831483545),(1210,9408812373322977894601),(1211,3383639),(1212,31133308234815862963617800),(1213,3800421132487614603289),(1214,3383607),(1215,3579091739246523285552),(1216,154485544902678),(1217,4685855830930679390233),(1218,11437373174605322436639),(1219,3468379737509561810964),(1220,423386195406536724),(1221,138003475005653),(1222,76167972019532010070442038),(1223,9408839395470833500310),(1224,1148536116774953113),(1225,3383679),(1226,6936696435076882391180),(1227,689133764974657566),(1228,4685896380920115945503),(1229,69824827285535),(1230,972894631594893445),(1231,7859218305040390627481),(1232,977347095474798616),(1233,564565947324812474809859645590),(1234,1589822351347335190),(1235,572010485298987070),(1236,4685968444013859700798),(1237,1720444882952658999),(1238,64987179143083960426365063),(1239,3800452665382795526166),(1240,9408668240540568117398),(1241,3416405),(1242,436900847076171846),(1243,2892097),(1244,176478126587984),(1245,29319919473864323361112112),(1246,139654688702590),(1247,1139528917520589001),(1248,120960574849203),(1249,57429843203460139597349006),(1250,135802304004277),(1251,76166975773729545813131288),(1252,999917878961578119),(1253,103366442524819),(1254,7933005284632488460420),(1255,120960709206169),(1256,3394583752915957219336),(1257,1139529467276443805),(1258,6198831172421740118044),(1259,833250047327371304),(1260,3416373),(1261,3579051193653321211912),(1262,139100301541428),(1263,7010591510958125162646),(1264,69219120699707186621096105),(1265,66524816064572),(1266,950360688727212182),(1267,138553834045542),(1268,436900847076171798),(1269,7969862734086948462728),(1270,968358042658701342),(1271,7932928714643804045462),(1272,119996218156275477900419097),(1273,76773541869104381845233790),(1274,292768064666525734),(1275,176475777458198),(1276,118211795820677),(1277,136903559987286),(1278,9076816019291618558130),(1279,7969898750789071061137),(1280,136903425769556),(1281,1121498015665127448),(1282,1396185707835744294),(1283,226503757905980),(1284,571992890830938150),(1285,2629929),(1286,42207532655818064186526380050776989832),(1287,68916889267328125742186696),(1288,314467903397401868480129982505),(1289,3449175),(1290,3137879),(1291,1441221704109391903),(1292,2892105),(1293,3579082725450735730696),(1294,3579091732649990471688),(1295,572008833883758630),(1296,101167352160420),(1297,1139527817807560893),(1298,3449129),(1299,1540300898059345990),(1300,1139531116677685405),(1301,1441221704109449264),(1302,572010484359241759),(1303,5152281742740121736583994464714894),(1304,9076626847213997514902),(1305,4685909894468985085983),(1306,3514711),(1307,3579091739246523301948),(1308,76773541770015293968515198),(1309,77075699505508196780597405),(1310,24181209932205710035435528),(1311,153941761531912),(1312,1787965337157812228),(1313,4503148070054836992469201363058833),(1314,1261030437330010129),(1315,12101392913613734617113),(1317,846777897297813668),(1318,6641476438213530296372),(1319,3579082725450735714312),(1320,136901278285876),(1321,869298644079460514),(1322,851279847053607069),(1323,138553766936661),(1324,139654687867004),(1325,16711139452),(1326,9298190405637694103591),(1327,716158662146621576),(1328,7379454324941129851014),(1329,101167217918125),(1330,2951807853050911178760),(1331,846771848708595857),(1332,19647332181198187853430801),(1333,8117414157133615865989),(1334,572008834085142576),(1335,756683907134595081),(1336,154487894016080),(1337,3579082725447514095624),(1338,1121500773102297238),(1339,1589797059492626440),(1340,2287643984011888607240),(1341,8412688192243150422148),(1342,4685909874125201203225),(1343,6789217068525882196125),(1344,103366442541237),(1345,136901815623861),(1346,38387195094807876034961416),(1347,5571380628855558709256),(1348,1585320401457291293),(1349,1261038134985170951),(1350,1261048029516038149),(1351,269902968788186869195566759980),(1352,136900472979496),(1353,1261048030589820950),(1354,125358553669716),(1355,1261037034399662085),(1356,89464237222577360865640473),(1357,8117414157133750182035),(1358,779210707002597518),(1359,16711139381),(1360,3579091736498750930966),(1361,67102504256071074493677710),(1362,1031445275444158597),(1363,138553766936629),(1364,9371909852130196578344),(1365,7859114703555652665491),(1366,7859137221553789517971),(1367,176478126571600),(1368,136901278269492),(1369,1441187618913329169),(1370,136903425753172),(1371,125359358943328),(1372,8117553784115428581533),(1373,999917329071923353),(1374,76169411045734638519992476),(1375,139654687866976),(1376,118761685950660),(1377,1441220604597764125),(1378,1720444882482896927),(1379,9187334333254019047577),(1380,38385793097212930845515784),(1381,163279154610184),(1382,10920801280799883444249),(1383,788217906391556232),(1384,106115154485405),(1385,963857191877664901),(1386,74357239914028594649227462),(1387,123709488275652),(1388,572010483352567839),(1389,9150553435095270719608),(1390,869298644079460476),(1391,8117414164280978440349),(1392,314470321470415540720478142508),(1393,103366375415977),(1394,65288783476258500376731781),(1395,1108012517094113351),(1396,8377244288424808304486749712343113),(1397,118761550749765),(1398,855780147609198737),(1399,8523224525002509770911),(1400,196825936879654),(1401,572004985794191382),(1402,9408708773487305965734),(1403,9076811516241478590614),(1404,846777897163235461),(1405,138552693194873),(1406,16913170553),(1407,124806919266468),(1408,12101424440460393652241),(1409,136352931709030),(1410,6383334645262242160775),(1411,1396185707835744278),(1412,1031425481885761669),(1413,9076626847213997645974),(1414,8523251547150365376687),(1415,609121814252470065181958070422),(1416,963870386419851397),(1417,136354743648309),(1418,8117414159882596360325),(1419,1612345297286537254),(1420,76775866208405513500532886),(1421,999912930018582673),(1422,65289853477490068022427795),(1423,1139534415280120018),(1424,972894631594369157),(1425,11806335077677747380245),(1426,9298194926832661831741),(1427,1148518522441425049),(1428,9297978755151536250903),(1429,8486322015906839584791),(1430,9298185943824139460677),(1431,1720444882482872351),(1432,118211795779737),(1433,14647012062339038109700),(1434,1720444883154198590),(1435,1261030437598470149),(1436,1585320401323122719),(1437,436899747228540950),(1438,130868544510761266101559304),(1439,1144052860663341242),(1440,968373436358566035),(1441,4685909895569302102071),(1442,10920936392636995239944),(1443,69823657410009289765077124),(1444,572010485097603134),(1445,15503622265),(1446,1396149973036507155),(1447,544961945942654984),(1448,108313439338637),(1449,1585336894333083733),(1450,1585320401255964703),(1451,1261054626988498963),(1452,869298094457921700),(1453,77078171589914098054824056),(1454,68916815471344631917691080),(1455,7969880755084138324101),(1456,9150553421901131186296),(1457,1612345296145539113),(1458,14093884489946423025695),(1459,5866771760305258201224),(1460,119688342092277903713206338),(1461,140204376555640),(1462,9150589481488032718968),(1463,14942159953224739758086),(1464,720662261773959301),(1465,8117490733720645378193),(1466,623989487800123290906336002184),(1467,788217906391556236),(1468,9076667383459068944534),(1469,262470492037476332790507159556),(1470,1396149973036556313),(1471,14130629332913430413334),(1472,227057674731582),(1473,564567156693471051244406833309),(1474,9372080983420290474079),(1475,7969961827575153287318),(1477,210015244132399),(1478,1720444882952527919),(1479,74960485212607560323203224),(1480,7932969250889076744342),(1481,32038895664264827462058000),(1482,1396185707433091110),(1483,106115490046133),(1484,9297875169613139968124),(1485,824254950217605265),(1486,3800421132487614603286),(1487,125358687887446),(1488,2433145),(1489,9298127387684947132540),(1490,9076798001594171441302),(1491,196819493773319),(1492,1477288984572379144),(1493,1612482187558133839),(1494,869298644079050780),(1495,139101174423733),(1496,66522131365896),(1497,9298163434072474353694),(1498,732917934022602877949127720968),(1499,8032705751221024315005589015511069),(1500,1139516820879220900),(1501,168797668150216573936684183442075429158916),(1502,120960709206217),(1503,210015244607582),(1504,1720444882952659003),(1505,76472417160271959931150400),(1506,138551418142844),(1507,120960709206212),(1508,3088713),(1509,122408425186410819356295234),(1510,136903963369685),(1511,12101424440460527869977),(1512,1720568580225638479),(1513,207993875794555024665588318212),(1514,4685968444011913281567),(1515,108312969494662),(1516,1261048030589820948),(1517,1441220604597854239),(1518,12101501001654058819601),(1519,66524816048176),(1520,136903559970902),(1521,74356870862035935812698271),(1522,76170591758970140204089500),(1523,8154384208672582598789),(1524,932333094467412108),(1525,1040449725315408017),(1526,33551602663459632861003820),(1527,15237582618668124790857),(1528,572008834085142588),(1529,14905446628855839596585),(1530,125358687854678),(1531,3579091732649990455304),(1532,12987985061900918005828),(1533,2398355979150169522184),(1534,136354743689336),(1535,28412155085388391460806675),(1536,4685896368825488072733),(1537,9076798002144061571143),(1538,86441664383096057816621070),(1539,544758604907121483520294854664),(1540,421967749342159459622661945971799740268548),(1541,1765480330611507246),(1542,87970662170757),(1543,1441187618913361937),(1544,1585320400517718047),(1545,5172623571047844377542671662915746),(1546,1148538315999994054),(1547,7859218307238809895077),(1548,1585320401457192977),(1549,7527046289180805177486),(1550,7969898764533436194949),(1551,6198822165229935296552),(1552,1139534415280120004),(1553,40878426359450087458638502489129951382),(1554,6198754580444501057576),(1555,31133418946813199999639560),(1556,74356907728502485467472007),(1557,3800466180031243804745),(1558,74357129233564152391721113),(1559,7969822190145161535621),(1560,544757999226978756823502536732),(1561,1035950523265114246),(1562,4990042280206309504225034221305990),(1563,75264118746180302954217619),(1564,995348850271772694),(1565,139099495727144),(1566,108313439436965),(1567,972878685320454279),(1568,981897982156275784),(1569,8412544059460740776068),(1570,779210707002597512),(1571,1585320400987488287),(1572,6457081089159628685448),(1573,6752265023136403062824),(1574,9076770979996407218326),(1575,12618036868861838041110),(1576,609136019684333933426464112808),(1577,981897982156111924),(1578,2096663432381115034331315069574377886685923150332495634457),(1579,4058747618660606066710),(1580,6088146199988654899333),(1581,123709823836373),(1582,227054990180374),(1583,7969961830873688367239),(1584,563003285842878486),(1585,436899747228737567),(1586,9224480049372071608498),(1587,16980435124),(1588,572023677492101175),(1589,887312493034512518),(1590,1585320401323089951),(1591,12655038445049581412407),(1592,124826276807624028787843116),(1593,1139534415213011140),(1594,66525352976425),(1595,1013430876733325465),(1596,75264118773201901591314632),(1597,981901280825409620),(1598,990910679573143685),(1599,138555109965948),(1600,1148555359436914878),(1602,68009715161149554038136982),(1603,8523251547150365376678),(1604,8523368657784919343254),(1605,7969862735736350122134),(1606,7969898764534040174742),(1607,9076798003793396162710),(1608,11437553330685045162015),(1609,544975691784421384),(1610,1031445275242807429),(1611,1031443076219551945),(1612,1139548158973935773),(1613,17614238560735380151456110419145769004),(1614,14905446628856175190060),(1615,9076770979996205965462),(1616,8302007716804031619222),(1617,1031441426146336915),(1618,1121499673456427161),(1619,6789163014883583901841),(1620,1860034479021023257),(1621,118761551708365),(1622,292768064666525718),(1623,1441187619047546897),(1624,9335047913926496157736),(1625,1396185707164459033),(1626,1013428677710028996),(1627,1040432131384615062),(1628,9076798002144061571207),(1629,7932955736241568268438),(1630,8191327264457945718919),(1631,8191327264457945768071),(1632,1121518367436087431),(1633,74357461301979076927676551),(1634,9076770979996205637767),(1635,1261048029516054545),(1636,14093884482798926438455),(1637,7969880750134456926341),(1638,125908511531209),(1639,1540300898059345942),(1640,74357129229057803783684231),(1641,1139528917520195737),(1642,9371954918371362455710),(1643,3375225),(1644,1860056470931382303),(1645,968373436022988947),(1646,120960776315027),(1647,123314344747336099095494722),(1648,1396185707164459030),(1649,14905541226988472623148),(1650,871586563781514671605471174684),(1651,31133418915280303409061913),(1652,1585336894333091871),(1653,1121513419298078873),(1654,10920936384940078211079),(1655,1396172513025007638),(1656,12618036865012607426579),(1657,112163609419941),(1658,1612349146651091017),(1659,76166975773704256911294488),(1660,1540282755445891091),(1661,9371914347487110922366),(1662,139653278580857),(1663,1540287703248609302),(1664,1396163716931960851),(1665,10773348927599706152964),(1666,4989943235330579381096770045665353),(1667,1720444884026613847),(1668,175934678769724),(1669,1144031963700273247),(1670,138555109965944),(1671,1040432130981879953),(1673,123158255353952),(1674,12349513891),(1675,136354744500320),(1676,124809335447748),(1677,1261055726500126728),(1678,138553498476640),(1679,193520556818509),(1680,977398225181523992),(1681,10551960982613777358867),(1682,144294679032498808326202026140991415001134),(1683,972878685320454167),(1684,9298059812248247607377),(1685,122113314174702019078856733),(1686,999917878961954963),(1687,9076622342514455814294),(1688,981897982156013608),(1689,4503229787095005882048728666259588),(1690,1540300897388191817),(1691,423386195809214484),(1692,1031427681043259561),(1693,119687567288493311217205314),(1694,1648378493358686257),(1695,1031424932129742981),(1696,990909029500002437),(1697,314467903397401870129397424169),(1698,14905446628856040955950),(1699,6198808639032118452264),(1700,64382716368408277247500441),(1701,65289853418943272866545817),(1702,6420241645857945133211),(1703,1396172513494884393),(1704,626464157218677832465725497489),(1705,10920936392637465042952),(1706,609136019573626447386241253544),(1707,423386195406520339),(1708,1540282755446136851),(1709,824258248550875200),(1710,38387195238940657437827097),(1711,8412539555860442194052),(1712,626455695106969998673411563584),(1713,1697904892972556313),(1714,15089914069593136472110),(1715,1860043277261791305),(1716,22065294563946132607909913),(1717,8523220020303169265814),(1718,20771337592410081520240230993746149422),(1719,2535563670948496279326200072478766),(1720,119688342114800850189107244),(1721,15089819494548301324294),(1722,1540287703248461831),(1723,4685864846374794895368),(1724,5903665248452677271685),(1725,4686017986906349297705),(1726,1035941177416278183),(1727,38387453493357689371549721),(1728,1265568125979009046),(1729,4685896380920317272089),(1730,2398346971950914764808),(1731,1261038133911388179),(1732,1720444883556900943),(1733,207994783005536658841307095046),(1734,247613398103503846055725809668),(1735,12101960372664676982809),(1736,10920927390935567114248),(1737,12987985061900783788040),(1738,8302007711856162234521),(1739,9150409306713055330424),(1740,9150287705672744869909),(1741,860257354125074454),(1742,76775866172376166591381654),(1743,9150301217023463555192),(1744,9150598493085333971064),(1745,136354542354552),(1746,4685909891719199383574),(1747,1139511872942538909),(1748,3925312292295985732679556590916073170317582361),(1749,9297920205609078169724),(1750,9334876759545986932800),(1751,828761848916811933),(1752,138553498271829),(1753,4685909891719199383577),(1754,138555176239228),(1755,572010485164728342),(1756,139100301492276),(1757,136354743648341),(1758,139104864944248),(1759,138555109081173),(1760,1121464483446513751),(1761,9297983259302731743356),(1762,139104864895072),(1763,139104864895040),(1764,990879889488969789),(1765,572004983512440852),(1766,12101501001654192971784),(1767,7084265880767993774144),(1768,3210026233039891406868),(1769,12101501001654058950673),(1770,139099496185896),(1771,6862963503626974257287),(1772,7416419867933875028103),(1773,9150296695277598728215),(1774,139098422444056),(1775,139102919295133),(1776,549700692145365843807275499662),(1777,433311053604868139712348897324),(1778,1261055727171215367),(1779,136354744402004),(1780,10920801280799883444231),(1781,74959046177398833338679416),(1782,1139511872942481555),(1783,139102986404019),(1784,1139527816062607517),(1785,436899747228540953),(1786,1261048029516038161),(1787,614079012693997729824914202665),(1788,136354810757222),(1789,1139529467276009619),(1790,544975689837912084),(1791,1463706163987136516),(1792,103367843486942514710650889),(1793,67103020796430335752716433),(1794,68009715161141307633746065),(1795,125356540370998),(1796,123157382897760),(1797,139103254282336),(1799,139100301541497),(1800,15237582615368918556697),(1801,1265581320789745686),(1802,1031444175731146949),(1803,188022797295683),(1804,423386198627786759),(1805,13023761630398553096200),(1806,12618144956902162227225),(1807,1697926882869567510),(1808,39190772558795135253242391643153383428462001324036),(1809,122113314269300151913250857),(1810,1031441426817859781),(1811,9335047913926496256052),(1812,1540300897656692758),(1813,76472675441733133778788497),(1814,103372234415590829414137943),(1815,1139531116745236676),(1816,3468379728164115685401),(1817,31133308234819711590252552),(1818,1589827299619561545),(1819,1265568126448885833),(1820,31133308234815860077920264),(1821,125354929758238),(1822,125357211459648),(1823,1860034479222349855),(1824,9150485859658302169097),(1825,139650057355385),(1826,693321382779867170222953979929),(1827,13208332675371313324073),(1828,125355600846888),(1829,125354527105048),(1830,3800421130838347161625),(1831,1265581318641999894),(1832,65894242622850078675615876),(1833,2150158270771006118245676664365097),(1834,7527059799979687288974),(1835,1585320400517701661),(1836,1585320400316342301),(1837,7527122850374470475918),(1838,122105972370560682207592477),(1839,572008835561480223),(1841,1031441426750709913),(1842,76775866167871466177290393),(1843,9335016363982777475112),(1844,115464222261413094382616623),(1846,6789122479188201316487),(1847,123615875086324775648419849),(1848,1860180168674123855),(1849,207266465456207),(1850,558499686483943488),(1851,1540282755446349903),(1852,210023767433310),(1853,76775312765549254890741913),(1854,7527059799979888705681),(1859,103371606942492973695836200)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713732,get4 s2713732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ec2cf8e8710bd 0x39dc37e431b92ee 0x347c2b3892f0c3a 0x25dc70b87650e72) (w 0x181c3ae89931cf2 0x25842c687c49243 0xec2524c9770f76 0x37ec5528e15049a)) (q (w 0x1244715856f0c02 0x21043f88817115a 0x258401187a51296 0x347c2b3857308da) (w 0x1ce42b284ef1c2e 0x45c4c98e790eca 0x181c3ae89770932 0x274c2e98c988047))) (q (q (w 0x1f7c2f2887d06a6 0x135452485370046 0x13642ae86050926 0x1d9439c85651242) (w 0x167c303875d12ee 0x48c13d831b0c6e 0x181c5e1875d050e 0x8c2498e668047)) (q (w 0x12545d484908637 0x1354482807502aa 0x1a5c2ae86050926 0x181c3b287070ece) (w 0x146c2cf852b0f9e 0xc6c29586370fe2 0x9ec09182870046 0x48e04187168047)))) (q (q (q (w 0x9ee27a85011775 0x8c2ae805711ad 0xc6e2cc8936850f 0x33f224ac3750c61) (w 0x20b46a844d98c6e 0x209c3fe87db0f16 0x1e9627787811356 0xc2c3c58dcf194d)) (q (w 0x68a185c2570ffa 0x278c3608631053a 0x11c00c830b06ca 0x1a142f284210e1a) (w 0x1edc011846d0f4a 0x264c5df8287029a 0x15947398e5f0eba 0x1d9439c85671a3e))) (q (q (w 0x16b445940478c0e 0x8c02383e90617 0x181c3ae84d9050e 0xfa61438e3c808f) (w 0x15d41938d0913bd 0x214c4488ae313e6 0x95c4eb8637115a 0x1bcc01183e90bca)) (q (w 0xfa602386070ece 0xc6a26ccb8d0345 0x181c3ae8d670bc2 0x2e34692431b8046) (w 0xdbc1b58a17166a 0x16b443e47a5977e 0xa4c6928e5c905b 0x1c344168d150aea))))) (q (q (q (q (w 0x2efc0a687b70d0a 0x1ce42b38d1f1ce6 0x2f0412b89d70eca 0x11c18d85e50616) (w 0x1d744c98023050e 0x277a420c3e90c0e 0x12641ac87d9020a 0x2cd468a8df10aea)) (q (w 0x1e9442086fd1862 0x13bc2f289d70616 0x39cc2b385651a3e 0x8c12b892f0c3a) (w 0x1d9c379814d0f6e 0xa1c3b2873912ee 0xfa45df831b008e 0x11e303875d1326))) (q (q (w 0x11e02385a10045 0x3232143c64910ed 0x46c2d8430b899a 0x16d467a89428237) (w 0x1b2414e8c0a8637 0xc6e18d8cf5162e 0x33d41f4c5991295 0x3964364874d0b8e)) (q (w 0x37c42ba87f10526 0x25544488853060e 0x5343db80230c6e 0x11c29185290a56) (w 0x1d9439c875d0e82 0xf1a2d8c5e50c0e 0x1b262068407003e 0x8c31b85ad1209)))) (q (q (q (w 0x11e2d880470a56 0x16c607d80ef0cc9 0x34ec2b384050939 0x13d45dd47a59cb2) (w 0x159468f849d089a 0x11ac72b444d8ace 0x1e9403b844d1a76 0x3b452086590cea)) (q (w 0x19243da40778036 0x126233ac047089b 0x181c3ae89771cea 0x19d630e8675022e) (w 0x125c2be85990f89 0x14ac1b286c10c62 0x25dc31b80230f9e 0x19d4303875d1326))) (q (q (w 0x278467e4497808e 0xfa44bb8cf1120a 0x1794448800306a6 0x6c03b8ce50fe2) (w 0x38740aa895512a6 0x1ce424b811702a2 0x1d94338869712ee 0x18dc30387670eba)) (q (w 0x24bc30e82d90c12 0x1de01182570aba 0xbdc1a88c130685 0x1f0a1f4c5fd0572) (w 0x11c01185e10b42 0x125e17b8df0808f 0x115c3868b8d0249 0x264c3b386f30e7e)))))) (q (q (q (q (q (w 0x347c3ae89771c2e 0x9dc30387650e72 0x1d746b3882c824b 0x115e01185e50c0e) (w 0x55c54b80ef1c41 0x264c3b386971c02 0x159c3ae89771c2e 0x19d630387650e72)) (q (w 0x2cd468383690b89 0x1bfc6d487530e56 0x18dc4a582770cea 0x347c22b8943110e) (w 0x1ce470b85670aca 0x1d9434b89771326 0x234c30387670eba 0x319c023892f0c3a))) (q (q (w 0x115c2958e0e88af 0x4446b087fc88af 0x1c743ae45c585ee 0x168445d46758c0e) (w 0x1b0601186490bc2 0x381a2e2c6490b89 0x22643ec835313c2 0x1dc4568d67024a)) (q (w 0x1d9439c856509de 0x181c3ae89931cf2 0x8c22b86370d82 0x277c10182e88dff) (w 0xbdc19389e306b2 0x41437f820395c6 0x115c01186c10cea 0x342c6d688ac8d83)))) (q (q (q (w 0xd644a746ff8c6e 0x17f419383e913c6 0x28e21f4cae305ee 0x7f410187a58272) (w 0x1bfc31b8d0b115a 0x8c24986c10a56 0x381a101c45700ee 0x1dc45180230b26)) (q (w 0x315409245938406 0x1d9c34b82770e7e 0x347c2b3875d12ee 0x49630387650e72) (w 0x231a13bc6491179 0x91c1818c871b36 0x11c31b85c504ee 0xae401182f70406))) (q (q (w 0x9de22b861d1ab6 0x32dc3f481251295 0x18dc73c8675020a 0x9dc303875d1326) (w 0x164c24b8203008e 0x32da023c02308ae 0xfa4685894b0f4a 0x7f4023852b0dfe)) (q (w 0x1dc01184930b26 0x1d72023c20308ae 0x23743038cb7115e 0x80c02383af0c12) (w 0x22ca011c02308ae 0x38fc3ae40478c92 0x4966bd895680ef 0x80e3238023156d))))) (q (q (q (q (w 0x219444f81251289 0x291a092c0231256 0x191c092427787be 0xc0e0118e08824b) (w 0x17343118c3d091d 0xb4c7328a6305a2 0xae431b883b05f2 0x2cdc5bd43af8046)) (q (w 0x258467f8535022a 0xee42488ce51a6a 0x33c45e7840b086e 0xebc3e084d500ea) (w 0x336438387391012 0x1d743b2869712ee 0x23dc30383df0ece 0x24b446a86050926))) (q (q (w 0x25144ab863710ca 0x2ada181c3030046 0x23c21d7c0230b3e 0xebc18143e983ae) (w 0x191c09280231256 0x4963b186068047 0xf1c181c6630df5 0x68a1d7cb3702aa)) (q (w 0x117c06d445796de 0x153e23a854e892f 0x1d0462e82db0b0d 0x8c2d0820285b7) (w 0x164e6b186068047 0x19822e2c3651951 0x1c52360cb6f151a 0x163410146ff8bc2)))) (q (q (q (w 0xf4c2bc40238046 0x19046e342038442 0x1e960118b128ec7 0x20b615a865f0d9d) (w 0x210601186411625 0x45403083e712d5 0x108427a89b480c3 0x45671c80f50cc6)) (q (w 0xf9e42080231b71 0x34145748359140d 0xc9c311848f0b9a 0xbe416982d10066) (w 0x1fb2420c2b91abe 0x11b43d083e9022a 0x25ac50e846508d2 0x1f2c67380751026))) (q (q (w 0x14ac50888a91082 0x239c4a6886f12b6 0xf9c32086371262 0x8c3b1839907be) (w 0xf9e2328458822b 0x8c08a8641128d 0xfa61af868a822b 0x454420c6411201)) (q (w 0x159a08ac6470046 0x281a178c07305e2 0xc9c082836b0e3a 0x39941688d9d1026) (w 0xae44ad884b05f2 0x234e7098154915f 0xbc246acd0f1c55 0x234a178c2b308da))))))) (q (q (q (q (q (q (w 0x1f2c40980750222 0x124246ec1e703ae 0x8241dc8b8f02c6 0x11b403982f117ee) (w 0xd4c08e88dd0f42 0x2404437851b1be2 0x31c208ec52b0046 0x8340b1c73307b6)) (q (w 0x1cc1788567143a 0x2872178c52b08da 0x58e295856702c6 0xe7246ecc710e65) (w 0x22a2478c46f0346 0x4640e988131182 0x23c437489770e3a 0x1a14386842119c6))) (q (q (w 0x119423488dd176e 0x14ac108820d02c6 0x24f443782f10f42 0xf9a0e9c8e7129a) (w 0x39642b386850556 0x289439c82631b22 0x1ba437686f11326 0x1c3467188f0841b)) (q (w 0x119423488dd0d0a 0x58e38f852b02c6 0x253447381d3041a 0x74e295886f127a) (w 0xdac4548e7b1025 0xbc64ad884b06ca 0x35621f3c601115d 0x14ac478866118de)))) (q (q (q (w 0x1ce408d8bb6915f 0x22bc37486f10e3a 0x19417883e71152 0x239c2bd81d300da) (w 0x256c295886f129a 0x264c1088e2080cb 0x1ba4378820d12ee 0x42c0b180750a56)) (q (w 0x1943e5807511a6 0x4542bd811d0fda 0x24f4480894d11ce 0x196011895b10de) (w 0x45623688ed0f41 0x1d8c3d280651119 0x8c49886490c6e 0xd9442b40658c82))) (q (q (w 0x191c032411b90e6 0x4761b6862e80cb 0x22220b1c5df12a1 0x168c04341d38bca) (w 0x846045816c841b 0x2532178c5a907fd 0x18dc4aa863b02c6 0x177c4a643e792aa)) (q (w 0x11cc25a84a88f4b 0x23062f58888915f 0x4dc301896703a5 0x18b43af877691a7) (w 0x234e2da88d306b2 0x74a46ec2b317bd 0x234e45288d305f2 0x331422e858905e1))))) (q (q (q (q (w 0xbb42ed84ad095e 0x130c18081370c06 0x163c2f3893885e3 0x8ac2da81731286) (w 0x19044a882f106b2 0x250c3a1858282e7 0x148425583d90b12 0x130c09b85b502e6)) (q (w 0x5ce17883590456 0x5cc17782b91181 0x180c180864112a2 0x234c4a64173826e) (w 0x1c420b9c8a502e6 0x330415c82fb1612 0x179c48788891272 0x12fc69685e90bd6))) (q (q (w 0x191c4a88163129a 0x25320b1c8a5123e 0x385463942f18c86 0x178c2f0890f1272) (w 0x19343d242f185e2 0x150c29f82f112a2 0xbb20b1c91f02c6 0x14cc1ac880f0286)) (q (w 0x180c2da8e790c5a 0x4146ce42f18c4e 0x1df434b8155097f 0x83447e807505e2) (w 0x211417d85ab10d6 0xae4313891f0c06 0x15fc2c68942841b 0x203c0a184b307b2)))) (q (q (q (w 0x264c73c85210a66 0x11cc303875d0e82 0x178c2f0890f1272 0x180c2da820d129a) (w 0x1f1c4968627123e 0x5cc0b181d3041b 0x74e452891f07ce 0x222432085eb12a1)) (q (w 0x58c10681d3129a 0x229448f83e702e6 0x5ce326893282c7 0x14242b641d38bd6) (w 0x167c481420d8a82 0xffa1f3c93f05e3 0x150625684af0aa6 0x22da079c0f31b7d))) (q (q (w 0x10322c1c8b50046 0x1a5c38381550d46 0x17722c4c7670eca 0xbca351c205040e) (w 0x24bc440405b80b6 0x24bc393474390fe 0x3c41b87a58046 0x12a2422c0130012)) (q (w 0x178c47448c187da 0x23c62f1892291a7 0x23062a184bd1181 0x51a490c19701a1) (w 0x1d44b14147800a 0x55c00f8484925b 0x26cc39e869701fa 0x14342a7401f8e6a)))))) (q (q (q (q (q (w 0x51409e83b0890b 0x55400d81508a9f 0xabc19b8d848037 0x250e1b28cac9273) (w 0xf460286a51309 0x55424180030072 0x1a343998bff0036 0x45c2968e3f1ba2)) (q (w 0x1234271851e8073 0x49c3b844e38922 0x1a96047808b0f06 0x200c3c881270245) (w 0x5c40b58c3f0d4a 0x1a962ed8caa8247 0x16123c1c4f30841 0x2e9c0aa803d007e))) (q (q (w 0xb0409e80ea807b 0xa5416f403f88f6 0x10cc2a981cc81d7 0x264428583930312) (w 0x9bc1ab85e30e4e 0x110c1d8827904e6 0x177c39841898262 0x278a0c4c18906a6)) (q (w 0x23743b8426f86c6 0x1cb4193818903ba 0x9ce2f187268313 0x9bc4008189139e) (w 0x1cb43898751064e 0x24bc44d41898eae 0x23b452a4279913a 0xb4c6528785051a)))) (q (q (q (w 0x13a43c987e103ce 0x341457487331832 0xc042fb88330a5a 0x193448444338572) (w 0x243432089150866 0x298c1c28d9c8867 0x20cc483813714ea 0x1dc615c83010bee)) (q (w 0x1dc42ca84330ec1 0x20143938d3f0432 0x18ec6ce812f0252 0xc0441982d31852) (w 0x28c2219c5f70572 0x643934761825e 0x367408c81330252 0x1ce42b284f30e1e))) (q (q (w 0x1dec23284691426 0x24545628a2d0eee 0x23343278641116a 0x53430289a1121e) (w 0x245c32689090a56 0x20cc219863b0ee2 0x17dc1808761100a 0x10ce1988ad88233)) (q (w 0x98a3b0c33315b1 0xe6e15980730736 0x2ad23b8c46d1439 0x46608c887f0bd6) (w 0x28c2419c53512c1 0x54246ec155020a 0x2422476c0f71b02 0x314a4a7c92f0046))))) (q (q (q (q (w 0x1d0a4a9c5510a96 0x1c523a1c8810046 0xc2468a48818bde 0x213a4abc5eb103e) (w 0x212c4ab89858c82 0x11cc35149578f5a 0x1e942ef884e8d47 0x183e30786a28f4b)) (q (w 0x1e92351c3650c59 0x1e960048013001e 0x804102830705a5 0x1e963d289569367) (w 0x4dc55d8c33095d 0x275e25d84730c06 0x183a4efccab07ad 0xbe40c4460f8bf6))) (q (q (w 0xb4c24689b305aa 0x11cc25d85e5103e 0x1d4410082050e4e 0x62600780090026) (w 0x81e10382010af1 0x7442fd845f03fd 0x1e942f1818883ff 0x213a0c4c7ad12ae)) (q (w 0x17942f5884b0c8a 0x148460146458312 0x255e18282d28f4b 0x207c10287ad0312) (w 0x1c520c4c2010c8a 0x2f2c67146458bda 0x26ce1b6862c8f5b 0x207a4f0c5150921)))) (q (q (q (w 0x8144ab49f39a2a 0x50c44a49578402 0x284628a8c5a912b 0x32b251cc1431485) (w 0x3f43304a478666 0x12d42444a4981e2 0x2a5e277848e951b 0x2ade2bc828b15bd)) (q (w 0x278256fc515091d 0x78405f49e18992 0x150c65c40bf8a92 0x2b8e29f8cb88a93) (w 0x2ba60aa8d8b02ad 0x1d425bdc5df0f99 0x19625c4c1290266 0x3fc69b4bbf81de))) (q (q (w 0x32ac679848c9787 0xb42601c2d7179f 0x300a310c5d50c42 0x301616885db0b52) (w 0x2412605c4cf0612 0x35542d488ad173a 0x249c2ca82751296 0x41455e83570b9a)) (q (w 0xe9c0d4848d1662 0x1e14572803302da 0x190426783091886 0x302c165828b10e6) (w 0x30f424842cb8b3a 0x133c605828b0596 0x133c4ef8cea8597 0x245c2d582ca93bf)))))))) (q (q (q (q (q (q (q (w 0x86c4de42cb9122 0x148c3a0831a937b 0x25ac23284690d1a 0xf7c2bd8a6502aa) (w 0x256c4de88909817 0x304e2ca895a937b 0x25ec60584bf1159 0x214c2d4890500ea)) (q (w 0x11cc493893511de 0x30f43e7848d0b9a 0xa2c166864d10e6 0x256c609894b0c16) (w 0x393454188ac897f 0x241425c892707be 0x1c32305c8730996 0x96c13148538a52))) (q (q (w 0x11a427f856884b7 0x182c2ca894a9507 0x301448b460b8f9e 0x1834305889112b6) (w 0x224416589bd097e 0x256a165c91712b6 0x163c61b44bf953e 0x183601984908c17)) (q (w 0x323a4dec1ed01b9 0x2abc5594a9f8a9a 0x11945504aaf88da 0xcc1e24c0b8a52) (w 0x12fc16543c588e6 0x12fe2ef895c8597 0x304e439821b1c85 0x245a618c6070595)))) (q (q (q (w 0x12ec5e74c33999a 0x30de48b8c3308e6 0x12bc270845d1c29 0x2d1e2ff8473168e) (w 0x245c2398c33179d 0x2d1603a8b4498ab 0x55262dc7651861 0x21ca021c0630086)) (q (w 0x1d9c35d8b450b42 0x180c4a588ad1862 0x30cc48282090bfe 0x3632637cc370f9e) (w 0x102c0aa802501c2 0xf6403a8dfd19da 0x14842d084b310e6 0x1ce42b4856508d2))) (q (q (w 0x1d9434b86bb0e0e 0x8244778c310ece 0x30cc482857308e6 0x24d41658c370f9e) (w 0x2f1c2778c55096a 0x23be63789170aee 0x252a618c0750b11 0x316a477c58d11de)) (q (w 0x41403a81550d2a 0x1f3c619890511de 0x23be1658c13186e 0x304e28c850d0015) (w 0x2b562ff83f315a9 0x23be16588ef19f9 0x71606b81c501b9 0x12320c5c4e70315))))) (q (q (q (q (w 0x2dbc5f94c3388ee 0x249c01184be986f 0xb2e165891711de 0x12fe18283490751) (w 0x323a21bc437078d 0x153470a48ef8a7e 0x316e286848a98ab 0x232a637c55d02e5)) (q (w 0x30fc0b8848b005a 0x232e0f5851513c2 0x147a4f0c12b095d 0x2a215c4230856) (w 0x159a3a5c74b07da 0xf3c65a492d925a 0x22162f3888498e3 0x320e09a812b0ed5))) (q (q (w 0x1222646c4010835 0x29c46fa4c8f8a2e 0x4143944a7188da 0x329e1198a08994b) (w 0x32a6301814315ed 0x2c0265ac5df111d 0x223250cc5631432 0x16744424cb98c9e)) (q (w 0x208e411862e998b 0x32d2672c17b18a5 0x3a42ee47438e86 0x122c24684e5168e) (w 0x1c2b785ff08e6 0x2d1e5c6868a81d3 0x18aa679c953131d 0x21d22bec86d0afa)))) (q (q (q (w 0x207c082854f19de 0x1c1c20583d90956 0x181c3b387650ce2 0x32d2315c0750772) (w 0x180c2594cef8c92 0x18c5204cf58286 0x1624683c06b19fb 0x34463a785689a1f)) (q (w 0x349623984bb0951 0x30b2696c3d31581 0x840ab4c2d8c06 0x12a2010c067019a) (w 0x3362fa84b908e6 0x18c6299836b0c61 0x34d62a6855318a5 0x396a69bc13b0ed5))) (q (q (w 0x27fa69dc1e3016e 0x14cc2b34d518262 0xa86150862e9ab3 0x28e26adc74f0acd) (w 0x11942b04a3983ae 0x2145b845618a5e 0x32261fc8c8896e3 0x2d1a6b0ca41176d)) (q (w 0xa0c4c9836f166a 0x29b430389e30eba 0x1d725a3c53306d6 0x1caa6b1c6071702) (w 0x38433280f50bbe 0x10840ab81551ae6 0x91417e82289b03 0x360402f807510aa)))))) (q (q (q (q (q (w 0xdcc345887504fe 0x222443c8d6306ea 0x1d9c34b8037000a 0x181c3ae899306de) (w 0x3606324888e8453 0x21dc299822909e6 0x21e44448465168e 0x35642998d1f0aca)) (q (w 0xb0409e82ee8453 0x2f1c43f4d858c06 0x2f5c0f687d709fa 0x214014826701ba) (w 0xa62778d850ed6 0x37ca133c5031b01 0xdcc4d34d8189f6 0x28cc5284d8d8a66))) (q (q (w 0x117c397878908da 0x21d409a83ff0856 0x13bc2ca861d026e 0x2ac425d84730916) (w 0x4c43fc864d1106 0x22342df83cd10fa 0x1cbc5264a519906 0x147c44884611466)) (q (w 0x12a427089530ab6 0xf34277887d14a2 0x122c30e8cab1106 0x2ac42fa864d0b7e) (w 0x320c25d8473111a 0x4dc43a81310ff2 0x12341e988d68ab7 0x156c64184bb08e6)))) (q (q (q (w 0x223c70a8c8e8ab7 0x327c2a585df11ae 0x11cc2fd898f19e6 0x122a4a9c55b0976) (w 0x12ec2ef888f1c4e 0x168442a4a4d88e6 0x221c2c2823314a3 0xf6409288d70b1a)) (q (w 0x327c30188750956 0x12ec2ad8a4d08e6 0x1fe41b98d62824b 0x21d409285210aa6) (w 0x11cc5268c9f0c06 0x254c448855b0976 0xdce2ff84ac824b 0x22342adccc51561))) (q (q (w 0x22145584125824a 0x224629989a6910b 0x21d43fc895386ca 0x20a41d9854f0276) (w 0x21dc40f80cd1982 0x2e02066c6051972 0x15943fc873306d6 0xf4c06685211a6a)) (q (w 0x11cc2778cab091a 0x22143028cb910ee 0x3365e6864d1106 0x334446874f0ac9) (w 0x314a2a7c4ef0a42 0x153c44185430a22 0x50469b454f89c2 0x11cc2a7848a910b))))) (q (q (q (q (w 0x21f43158a508a9f 0x16341e583d3110e 0x223409287b111ae 0x11cc246854f019a) (w 0x153e1e788d6819b 0x314c276c50d09d9 0x2936599870e8c57 0x72a528c60310e9)) (q (w 0x2c458282411a9a 0x742120c1d70282 0x21dc19f80b70702 0x2f1c3ba832718d2) (w 0x33425c888d103e 0x75c2398cf510ea 0x1dd408281508eeb 0x1d9c34b81250f62))) (q (q (w 0x33425c888d0c0e 0x3442120c81f0482 0x35643fc824109de 0x17c5ee87890e72) (w 0x215420383d9081e 0x181c3b2870707c6 0x12e444684b51106 0x12dc43e81250f62)) (q (w 0x2fe45264ab1819a 0x1f5c34288311cb2 0xf6467a88751562 0x21e4207840700d6) (w 0x12dc43e84731112 0x1ce46ac87f90e0e 0x4943d886070eca 0x12d444184b9111a)))) (q (q (q (w 0x13bc5e3440f819a 0x220c25c888d1a22 0x103c1dc80cd096a 0x1dac10b8034881f) (w 0x50c5568b050142 0x6ba10bc81f1472 0x128c23141af8a1a 0x17c06a44a38172)) (q (w 0x4144428153013a 0x30343b5415383ae 0x72c259817707ea 0x11cc05c84a302a6) (w 0x1d9c34b81250f62 0x33425c888d0c0e 0x54c0e54a4d83ae 0x2840d7415383ae))) (q (q (w 0x18640a980b704fa 0x2934629817b09da 0x1ec4239881f03ae 0x181c3b38697024a) (w 0x11b43c484b9111a 0x21f425a8883081e 0xffa0a9c0cd096e 0x72e05880b90b32)) (q (w 0x338c73444ed81b6 0x6642af83350346 0x72c06b809b0336 0x33d427681e310ee) (w 0x290459980e510ea 0x215401d805f00d6 0x20c40ab870f0e1a 0x54c3eb86851bfa))))))) (q (q (q (q (q (q (w 0x1ec4239888910f2 0x1a8434b86f3024a 0x1ce43ae89930ece 0x12e444686070eca) (w 0x11b43c4846508d2 0x21f425a8883081e 0x125a0a9c0cd096e 0x1f5c1238d7d03da)) (q (w 0xbf45db84b30052 0x1ac43a8a410c06 0x43c01d810700be 0x55c43b8855020a) (w 0x2d1c6748dfd1062 0x54c3fc85330452 0x11a423684650f12 0x1d9434b8739081e))) (q (q (w 0x222443c86070ece 0x21f409287b108e6 0x223425a8883096e 0x2dc2014c0cd0972) (w 0x1dac13387d703da 0x338443a4153827a 0x1e2442a887702a6 0x30645498465168e)) (q (w 0x8a46ac8ce91a3e 0x19c444488790a66 0x1d9439c87670d2e 0x1c3a0a9c1050c0e) (w 0x3b4342815519fa 0x11a42328b710fae 0x66600c888910f2 0x39642b38d0f16d1)))) (q (q (q (w 0x66e3b2873901da 0x66c3eb809d1379 0x222443c81e30332 0x1ce43b3869708e6) (w 0x129c08286070eca 0x54c3fc8885010a 0x21f425a88830052 0x33425c888d096e)) (q (w 0xe820ccc1250f62 0x387c303419b8506 0x66454988548397 0x72c43b8cc70f12) (w 0x54c3fc8cf510ea 0x1ec42398105094a 0x1a5c25b887d024a 0x12d444186070ece))) (q (q (w 0x66606684b9111a 0x7440e680b919c9 0x2846e489e284cf 0x85c51c8877090e) (w 0xd645a6887506fa 0x2154338881f04ce 0xc3eb805f1526 0x554031847f10f2)) (q (w 0x21f466387890036 0x1d9c34b8199096e 0x33425c888d0c0e 0x85e01481250f62) (w 0x6f43b580ab1af1 0x85c3fc85330452 0x17c3b287390d4e 0xc07180df0fae))))) (q (q (q (q (w 0x554031847f10f2 0x21f466387890036 0x181c3b38697096e 0x12e444684b51106) (w 0xa409287b1019a 0x14cc1b58d228157 0x75c0f687f910ee 0x21e43eb80030156)) (q (w 0x18c00d86a708fe 0x1a5c663878902aa 0x220c01486070ece 0x21f425c888d096a) (w 0x4943d880cd096e 0x38e5b48bb68157 0x2ac0768e591482 0x21e400d815500c6))) (q (q (w 0x21f409287b11112 0x1ce43b38697096e 0x220c01486070eca 0x33425c888d096a) (w 0x223c7138bc68157 0x161444383f30bbe 0x21d42058cf50772 0x29045998043008a)) (q (w 0x21e42998b690ff2 0x1d9c34b84731112 0x364c070875d0e82 0x4943d880ab029e) (w 0x181c3b287070e72 0x223425a88830052 0x33425b887d0972 0x1145d48bc683db)))) (q (q (q (w 0x15945db84ef1482 0x12dc43e888910f2 0x7b406684b51106 0x2ac0a780e101ea) (w 0x1c1c39c81250f62 0x223401486070eca 0x2ba20f6c0cd0972 0x11b45ee840d008a)) (q (w 0xd6459a870e842f 0x1a0c0eb826708ca 0x11408187f9081a 0x222443c8001021a) (w 0x40e3eb80e1029e 0x43c3fc84a30c55 0x12cc2e4860310ea 0x40c574840b07b2))) (q (q (w 0x7b43eb82170f12 0x664055814f1b26 0x1a5c4c987070e72 0x181c3b3875d0eca) (w 0x11cc23f88790052 0x12dc43e81250f62 0x12e444684b51106 0x153c5e34029819a)) (q (w 0x146406684b9111a 0x552055c0290fae 0x40e30387670d2e 0x11420585e1078d) (w 0x1bd4520806302aa 0x2ac07680f501c6 0x1d9434b87070e72 0x222443c86070ece)))))) (q (q (q (q (q (w 0x21f409287b108fe 0x223425a8883096e 0xa421a80cd0972 0x4945d887b08157) (w 0x66606684b9111a 0x222443c8b691a0e 0x12dc43e81250f62 0x10d406684b51106)) (q (w 0x1d3c44641ed8052 0x38a10bc0cd0972 0x1d9408387391a0e 0x21e43fc86071062) (w 0x223425b887d1112 0x66401484350972 0x1ec406684b51106 0x2eda133c0ab024a))) (q (q (w 0x21e40f68d07042e 0x66425b887d1112 0x1ec406684b51106 0x38a0f6c0ab024a) (w 0x21f44448879042e 0x220c0148435096e 0x221a17ec0cd096a 0x33d42cc83d90472)) (q (w 0x1d74084874110ea 0xbf435986071062 0x664031826703da 0x1ec42398dfd10aa) (w 0x223425b887d024a 0x66605580cd0972 0x33425c8b4b1119 0x1fe43a7822883db)))) (q (q (q (w 0x12dc43e81250f62 0x12e444684b51106 0x75c1164229819a 0x7b41ff804f0452) (w 0x28c21180cd096e 0x7b601481990fae 0x75c05180b101b1 0x1d412088548453)) (q (w 0x1dd4082810300be 0x21f409287b10452 0x33425c888d096e 0x6643eb85190156) (w 0x2942014c1ed0052 0x54c41884b3021e 0x4943d884730ff2 0x12d444184b710fa))) (q (q (w 0x2ac06684b9111a 0x2f72014c02903da 0x1d9427787070dca 0x1e2423686071a22) (w 0x21f409287b10052 0x223425a8883096e 0xa1a014c0cd0972 0x119443c8889168e)) (q (w 0x85c65a8d591a3e 0x220c44680290a42 0x12e425b887d096a 0x1c3426c40ab819a) (w 0x29b42ef89e30e56 0x181c3ae8993166a 0xcdc0d1872a824b 0x168446b41538e1a))))) (q (q (q (q (w 0x54c1d18bf310aa 0x1d9c379870d08b2 0x181c3ae89931782 0x10d4232812506d2) (w 0x21f405587f91a6a 0x220c0148521096e 0x33425c888d096a 0x21dc43c888908fe)) (q (w 0x28c5bb8e2a824b 0x1f5c447815383ae 0x13bc40f868509e6 0x66467781248333) (w 0x148410b8c190f12 0x1fe469a84b9111a 0x12d444180290156 0x159406684b710fa))) (q (q (w 0x148406684b51106 0x85c2b38029042e 0x12d444180290a42 0xf4c5e34029819a) (w 0xe8c1b38d6c8157 0x3042066cbdb0742 0x341c387412588ca 0x7b61b28cae8333)) (q (w 0x2a210bcd210915 0x8a606b80db03ce 0x906018844507a9 0xc6a133c0fb177d) (w 0x1d242dd42878af6 0x191c48442fd8cbe 0x22ac2b98d5e8637 0x5341b58363138e)))) (q (q (q (w 0x2b144e34367858a 0x25f44c985e10fba 0x117431a437d8dd2 0x27c224440f87fa) (w 0x4341ae444587a2 0xe8c0aa82af020e 0x278c3b386f30d2e 0x434520435d8c0e)) (q (w 0x11f44fe445d820e 0x125e2f48912890f 0x177c47444a38bbe 0x245c2f1895a894f) (w 0x13b6469872689b3 0x324a2a7c5e90e4d 0xd4416a45bb80ea 0x87c2bc4619843e))) (q (q (w 0x294c10f8b588c57 0x20bc58c463586ee 0x1efa341c2b914c6 0x2562350c7bd125e) (w 0x178c44646b38bd6 0x244c49789228e93 0xba415c83128e9f 0x177c43842f385e6)) (q (w 0x1dae1598ac28627 0x8423bacb271cc9 0x109c2ac4211899a 0x379452047898846) (w 0x268409147b1966e 0x1f5e0968e6c8247 0x15942b384f31935 0x14443c747dd9a3e))))))))) (q (q (q (q (q (q (q (q (w 0x178c07947f98a12 0x215609b8b88903f 0x29aa43ac5471951 0x794702487783ce) (w 0x21f623c8ae290f3 0x2f8a441c47b13c1 0xdec31a48858c06 0x7fe2ab81fe8c6b)) (q (w 0x2fb217ec5b305f9 0x34546ce45578b6a 0x22260eb8a42910f 0x1a0a46bc3db1815) (w 0xacc53446839a2a 0x1cae21c872a937b 0x48a075c37101d5 0x327c6114123829a))) (q (q (w 0xd7603a835c93c3 0x303a1d6c3ad075d 0x9b41c543af866e 0x242e497890a8717) (w 0x1dcc42649fd9236 0x44c6b94773958a 0x29360ab81551487 0x361a3e4c4690f91)) (q (w 0x1ac03186651ae6 0xddc1754a4d949a 0x178c45a4a5185ea 0x1da2535c8c314d3) (w 0x182a556c12b026a 0xb82305c5a30986 0x2840d94ab1862e 0x6ce1c08379067e)))) (q (q (q (w 0xcfe49780231219 0x2b0e438802310c1 0x10de20684370815 0x2b8e29185290df9) (w 0x2452574c4c915f5 0x27246994b058be2 0x2c9e6ff84369633 0x2b5a5a3c2fb0d05)) (q (w 0x178c458891507a6 0x24525a5cc6f12b2 0x2d662f188b1199a 0x335a5b8c5e5111d) (w 0x2e261718b8192fa 0x2e2411985a710e1 0x168445845a79162 0x2ba40f081709713))) (q (q (w 0x2efe11088b09753 0x103c132488f911e 0x8ac1ac894904cb 0x175417182e1173a) (w 0x133416989030b9e 0x178c667891512ba 0x59c0828131124a 0x2acc3d181dd02e2)) (q (w 0x223c57f82d7064e 0x1d9c33886f310e2 0xb14002875d12ee 0x1e8c1938ab2881f) (w 0x21c4207808315f2 0x3542207c7670de6 0x49c333488f8982 0xc84398817908fa))))) (q (q (q (q (w 0x2dc05c80b104fa 0x11f605180a1109e 0x35640a81dd01a9 0x9f4190821d17cd) (w 0x6dc398817902f6 0x213c52a8995035a 0x2e405b81dd16e2 0x2dc24cac8150162)) (q (w 0x1cc40bb81ad14aa 0x77442789950106 0x265640a80b1016e 0x1a3434b873d1ce1) (w 0x22e045843096e3 0x295a218c2b317f5 0x2a9a52bc81f0b3a 0x4a44c64bc18b3a))) (q (q (w 0x2f8e45581fd131b 0x16ac5f3cb8912b1 0xc741c5827c97db 0xaf433389cb14c6) (w 0x2ba46504c0b88ee 0x13402482a8981f 0x1cc46518092809b 0x2c2456e83a5009a)) (q (w 0x295c48a878505a2 0x1360b581ef02da 0x2044818d291431 0x122c39883b909de) (w 0x176c15e8b21091a 0x1e8c40a852d009a 0x5ac0b681ef03be 0x24cc4388a57122a)))) (q (q (q (w 0x1c74380404d981e 0x13bc24783b91ba6 0x176c15c8b291a22 0x20542968a57122a) (w 0x2ca61ef8e329433 0x34a450c8c4313ce 0x21c40f787a300e6 0x245402684cd1206)) (q (w 0x77c40a852d14ae 0x15e250ccc0f1266 0x225c1e982210ade 0x252450c8a57122a) (w 0x2054039852d1652 0x7bc0ef87a31a52 0x240c607893310e2 0x295c48a804d099a))) (q (q (w 0xae43c24a1997da 0x14ac5e24b298b1a 0x362608cd291ab6 0xee42478e55088e) (w 0xa946b387010816 0x14ac4a482e907be 0x22ac4088b290c6a 0x17c48182c5109e)) (q (w 0x2b7415e878508ee 0x1e404187311396 0x133450c81671822 0x24cc52b8915009a) (w 0x742408cbed181e 0x34ec1bc80b70f12 0x18fc4ae899b102a 0x204456e8493109e)))))) (q (q (q (q (q (w 0x1cc415e89cb14c6 0x59c608808300f2 0x24cc02684cd1432 0x2fb452b8915181e) (w 0x33ac20b8bce809b 0xe9c16882d70bb6 0x2564267816b02da 0x13652b8915009a)) (q (w 0x22c21d3c64f12b1 0x24541d38d490796 0x325c45843cb94ae 0x100220bca57122a) (w 0x108c20d80590b2e 0x176c1698c1709c6 0x124c1e58347082e 0x1340ae83a702b2))) (q (q (w 0x7cc52b891517da 0x2c0457585628797 0x1c844bb87050e66 0xf2c4818d290932) (w 0x24cc3d188150a5a 0x7cc0ae81ef03be 0x2fb44388a57122a 0x2f3a1e5c04d020a)) (q (w 0xb4c572873108ee 0x13424981b90296 0xf2c52b8915187e 0x2c842ed8ae48803) (w 0x205424ccb99082f 0x295c48a81710802 0x162a200c3cb009a 0x1d9c33882e30456)))) (q (q (q (w 0x124c21583fd0c0e 0x25242ec85cf000a 0x22ac4818871173a 0xf4c44b43fd8572) (w 0x24542ed83fd091e 0x22c21fec10514ae 0x2fb41fe84e39612 0xff62008ae9009a)) (q (w 0x2572200c98d1155 0x100431f85639336 0x1341fe8b99102a 0x307461f873087fb) (w 0xe9a2c5c4cd163a 0x24541e5858b07fa 0x318a1e5cbed14ae 0x1004467881509de))) (q (q (w 0x5c461f84171732 0x31bc267893302d6 0xff652b8915109e 0x1004193826f1029) (w 0x24540b58d4b1732 0xff61fe895914ae 0xacc55989211a21 0x1e8c69486f30d02)) (q (w 0x1cc430380790ece 0x1fbc5f68c0b10e2 0x165e462805f109e 0x159c6888d9315c5) (w 0x240c47589511a52 0x181c3b287390e0e 0x20541b389e29023 0x272c333832702ee))))) (q (q (q (q (w 0x204403c873108ee 0x634462805f08fe 0x26445843678b2e 0x1cc204cc3671b56) (w 0x1cc21b3c08300f2 0x25622cbc1350256 0x257c1938c050c0e 0xb944be86e90eba)) (q (w 0xb9652b891506c6 0x310a03bc0770c0d 0x166c2c789df0bb6 0x248603b89589023) (w 0xb9411989491022 0x24545cc8815020a 0x24945f6887114ae 0x2482172c4010b2e))) (q (q (w 0x165c49282e50612 0xb962008b99102a 0xaf4619857705a9 0x5a4047836712d2) (w 0x32bc19387a303e2 0x24541b1837d12be 0x222c52b82c510e2 0x248618288c5029a)) (q (w 0x60473e839310f1 0x11dc3338c710642 0xd9c4b4863d041a 0x5a418282f913fe) (w 0x18f44ae418183c2 0x145466e420d86ca 0x2ba40b483670302 0x6060f0830912b2)))) (q (q (q (w 0x1e8c3af86ed195d 0x534445820d0302 0xc1c4388305118a 0x25720c0c30912b2) (w 0x1d9c338863d160e 0x23140c081050c0e 0x25640a6888b060a 0x142463b41818612)) (q (w 0x31c4458420d88ea 0xe4e63789590992 0x20543d183630735 0x2fc48181f11156) (w 0x305c43883fd1852 0x8243068bd7064e 0xb445318bed118a 0x213c46583cb05a6))) (q (q (w 0x337410683930642 0x176c2e684c90922 0xe6e4e7892518ee 0x249426482e51241) (w 0xc1c18288c5139e 0x60440a8c6f12b2 0x22c21cdc9330736 0x1324248839b07a6)) (q (w 0xe6e4998c6f12b2 0x222c40a863d0ac5 0x158e4998181029a 0xf642558b4b0b2d) (w 0x150c3afc9490cda 0x158c492847315aa 0x2314438881506c6 0x222c18283070302))))))) (q (q (q (q (q (q (w 0xe4c19084c9029a 0x24ca0c0c933041a 0x12640b545638c7a 0x256426481e11752) (w 0x7860c0893318de 0x24941e583fd1189 0x5ac0b884170b2e 0x24cc1cd85150992)) (q (w 0x1d7c45541818302 0x249455d847315aa 0x1e8c1b58caf06fa 0x7cc0f8856b118a) (w 0x21c42b1895d0302 0x256426482c5029a 0x8341c9832118de 0x78440a839b1266))) (q (q (w 0x6046378be68303 0x20ac6d541819266 0x246183809102e2 0x9bc46289730795) (w 0x25e44a4881112b2 0x30cc40a852d0772 0x10045cc89250296 0x240c19385970e62)) (q (w 0x352c082805f082e 0x5ac61f81710b16 0x2ac20a5c0910302 0x2e14345898f020a) (w 0x2fe423485210a4e 0x13bc1dc85690aca 0xaac4e78b3108e6 0x1dc1d08925055e)))) (q (q (q (w 0x25440dc836304de 0x1bcc0a6888b11d6 0x1ce438387670ce2 0x24443886070eca) (w 0x25640c08305118a 0x9920f0c14b0612 0x9444a482e106b2 0x391c2e785d50bb2)) (q (w 0xc46e982d50f46 0x19c417c83b90066 0x1d9438387410ece 0x25745cc815f025a) (w 0x222c0988925199e 0x1d744bb8105029a 0x60443889030c0e 0xb520f8c30912b2))) (q (q (w 0x7c424685db177e 0x240c0f088151732 0x52c18489590122 0x6ac04f851e83e3) (w 0x1234248803508ea 0x175c573849a806b 0x69c0e7409f8bf2 0x69e5f28b5d14aa)) (q (w 0x13942708d091901 0x252404f848b034e 0xf4c01882511c8e 0xb3455987a3006a) (w 0x333c4ae81f1064e 0x57c5cc8131124a 0x15744278105025a 0x1bcc0a6888b05f2))))) (q (q (q (q (w 0x1d743a089770ece 0x231404888710c0e 0xc244ac8181060a 0x240c0f088150296) (w 0x60c0bb8be4806b 0x1bf204fc4770cce 0x364c22a84db032e 0x159c206856901a2)) (q (w 0x1e8c69482b31566 0x5a402f809f06ce 0x1ce40f08815006a 0x1d9437986810e0e) (w 0x254448186070ece 0x21c42ae847f11d6 0x25640c08305118a 0xd6048814b0612))) (q (q (w 0x15740b4809f0115 0x106a048c0350302 0x1d744bb849b07b2 0x4c41e689250c0e) (w 0x244082815f1732 0xd40a5830912b2 0x1dc5ac89248123 0xd40488815013f)) (q (w 0xc1418488c512b2 0xd60a6814b1116 0x5b41858b1d0115 0xc1404f88c48117) (w 0x22c445830912b2 0x263c5c24091829a 0x1ce427785650a42 0x24943b289cf08e6)))) (q (q (q (w 0x23144ac80770c0e 0x20540c083050612 0xc9c4e58366813f 0x52e657839d0f46) (w 0x33744e581a91815 0x11cc0d48c0282bf 0x7dc71f8925139e 0x52c374815f06ce)) (q (w 0x1574427839906c6 0x205404880350302 0x52e04f816d10e2 0x2f9404984e11391) (w 0x273c5988473005a 0x7bc0f4804d124a 0x5b401a81810aba 0x1340a588c4809b))) (q (q (w 0x24e40a8091013e 0xc1c4158dab02d9 0x34a46138924813f 0xd9c3018b851292) (w 0x57c341882f0b1a 0x134531878500be 0x22ac44582b902da 0x244481809f0126)) (q (w 0xd40c0814d109e 0x31406b404d902a 0x10ac1e581f70716 0xb4c146860d0352) (w 0x4cc69f82d1124a 0x2f8c20081370572 0x56c0c0855d1156 0x24601a804d02b2)))))) (q (q (q (q (q (w 0x2cc409a832718d5 0x1dc4fb8925073a 0x24e4628363020a 0x138404fc59518f1) (w 0x31ac0d4842b17ca 0x11cc09a8597079a 0x6042ae89cf1662 0x31601a804d02b6)) (q (w 0x25640628b1105c9 0x56c40a88c50126 0x24416c8035009a 0x2cc45af85968123) (w 0x2444f583cb124a 0xd4026815902b6 0x2462d58958809b 0x34ac06786791221))) (q (q (w 0x1cf43798681195e 0xacc550856707c2 0x34a46e0807311ae 0x23143f789511206) (w 0x10ac64640938f46 0x35041e6859b018b 0x6e40c0855d0126 0x564096810503ba)) (q (w 0x21c409788ab1732 0x754098892517da 0x24e01a804d03be 0x24c4ac840f0c0d) (w 0x2e6409788ab17da 0x77c462818102b6 0x262049c035009a 0x77c4628607081e)))) (q (q (q (w 0x5b401a804d17da 0x33e0c080930116 0x52e590802b10f5 0x20444a48d4314b5) (w 0x240c06789590296 0x24c0c0816d0116 0x2fb443881df118a 0x214a067c035009a)) (q (w 0x34442b384db0a02 0x56e30387650e72 0x119c0afc73f0d15 0x34ac1b0815b08d6) (w 0x1d943798739195e 0x181c19a832b0ece 0x33c184895917be 0x1fbc0c088eb12a2))) (q (q (w 0x7545f688710566 0x7743d181df118a 0x2562067c035009a 0x22c2fb814b0132) (w 0x22ac445877502da 0x6040a6884f019e 0x24c01a804d03be 0x22c6658b18819f)) (q (w 0x2cc4049884f02da 0x11cc5f284e10856 0x1340ea81810aba 0x33c49289cf006a) (w 0xc1c33688708117 0xf644a483650116 0x2aec25585ff1156 0x2f944ae84e1153e))))) (q (q (q (q (w 0x24944e784731322 0x77c4628093019e 0x157401a804d03aa 0x11940af40358302) (w 0xe84195815b0556 0xe7438f8d2b1cb2 0x1d9439c87670de6 0x265406a404d8c0e)) (q (w 0x1b41578d528117 0x171c3a686590d86 0xb6c6b38d0108b6 0x19c41ef82331aea) (w 0x1d744bb87670d76 0xd6c1b083650c0e 0x25242c6889680db 0x254403689590127))) (q (q (w 0x240c49288c511d6 0x8a2036c95910e2 0x28c04e80a108fa 0x1343d187ef0116) (w 0x23ac4a8806d195e 0x231403b881502ca 0x12ec492814d1116 0xc1430387670de6)) (q (w 0x21c426689030302 0xd42678959060e 0x119427a868a80db 0x34ac0ad871f0aca) (w 0x33e04c81668117 0x205420781d51732 0x249426680770c0e 0x6041cc806d0976)))) (q (q (q (w 0x35601a84cf12b2 0x13340c082b1019d 0x12ec49284cf12b2 0x33e0ea806d006a) (w 0x57e42e83d11381 0x38fc1b18327140d 0x2e6407388150362 0x30643d140e782ba)) (q (w 0x38fc29681e70e66 0x33c04c881502ce 0x36bc13a815f01ce 0x1334481851901aa) (w 0xe6403684bb124a 0xd426789590302 0x1c7c20c40e7884e 0xd6c37987390116))) (q (q (w 0x1343b3876506c2 0x1fbc5f688710c0e 0x23ac4a8843501ce 0x12ec49284cd1206) (w 0xd426789590302 0x56c0ee8d28809b 0x1bcc04c8d2b02ce 0x20543b3840f1732)) (q (w 0x2fb443880770c0e 0x133447589510fde 0xe6403684bb124a 0xd426789590302) (w 0x121407c832080ef 0x21744ae85cf0baa 0x33c0828b99199e 0x6044bb8e3f102a)))))))) (q (q (q (q (q (w 0xd41cc84bb124a 0x1dc06a8daf009a 0x133c4ac8cd700da 0x18fc462404d806a) (w 0x2b9c4a44077809a 0xb7c6b3822b144e 0x257425f852b06b2 0x1d74338897700ee)) (q (w 0x173c2ec86070ece 0x23141e5897303d2 0x13344818181009a 0x12ec49284cf12b2) (w 0x2132026c06d006a 0x213c3ba881506fa 0x12ec49282c5029a 0x22ac15c82d1064e))) (q (q (w 0x2564462806d009a 0x1de4ae8035099e 0x2524045cbef19ad 0x240c4ae80770c02) (w 0x22ac25d8925099a 0x133c4ac8181009a 0x17844e34077806a 0x5344b980770c4e)) (q (w 0xd42678959058a 0x26602688ab0572 0x4143ae852d0e39 0x189c417860719ee) (w 0x298c04c83cb00ee 0x1b402688ab0572 0x133c25d8959124a 0x5344278181006a)))) (q (q (q (w 0x1bcc6574035858a 0x1b60ee87d6809b 0x24403bc03515f5 0x26615c89ee8123) (w 0xefc1e0841307d5 0x1aac37c8b01081a 0xac39840cf8e1e 0x39e2ce8b2c81ab)) (q (w 0x2564261830902d5 0x245452b892500ee 0x195c4ac415b806a 0x289429880ce82bf) (w 0x13c427c82310e06 0x2abc5fd86ed1376 0x57c1598ab306c6 0x34a402f8af9064e))) (q (q (w 0x30bc0b889030f46 0x165c40a88ab183a 0x24cc0ad8131026e 0x256463783090986) (w 0xb14475895100ee 0xd448a8a57124a 0x21ea067c09110e2 0x12b44e4847b01aa)) (q (w 0x34a40738bf681ab 0x17c4818c6f1266 0x33c0ac80d50a42 0x249418485f50986) (w 0x35601a891514ae 0x20c15e860b1885 0x24940ac80d506ce 0x24401a891514ae))))) (q (q (q (q (w 0x3564ac8309019e 0x2494261830902d9 0x39e01a891514ae 0x1c0c2c78b2d1ba5) (w 0xe8411986ed1292 0x57c159836305ba 0x256463789330f46 0x2e144d341599206)) (q (w 0x31bc499863b14b6 0x23143f7836309fa 0x22ac0ac81ef03ce 0x4140988137102a) (w 0x24443880d501ce 0x25646378933019e 0xd448a8a57124a 0x1dc01ac9590b52))) (q (q (w 0x2dbc084883080ef 0x2cdc3798d2b0cc2 0x24630387670d2e 0x1b3c5d880670569) (w 0x68c32f866116de 0x1bcc3388a2b01d6 0xcac19a81130212 0x181c63481cb0ece)) (q (w 0x18240e581130122 0x146c5e3406785b2 0x33e68585648123 0x295a06ac07512c9) (w 0x39bc0ab40e78bd2 0xdac448415982a2 0x1df437981ec82b7 0x136026873c82bf)))) (q (q (w 0x1ba437887391ce1 0x60e10589388303 0x31b20afc15f1991 0xe720cbc52d134a) (w 0x293421041a786ca 0x11941ed8a1c8357 0x73e29189b48397 0x78638687530541)) (q (w 0x7be2ad87431119 0x35ca0f8c55b0e91 0x341c0ab8155021a 0x82e5ab84210e1e) (w 0x82a106c4650acd 0x82e5aa87c9024a 0x7ba109c21319d9 0xa60f8887f0052)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,153933305790469),(14,58337607600934472780079257),(15,1589821251701121029),(16,84634842762101855451463685),(17,139102516093015),(20,12080635956),(26,1135006622168350840),(28,20771155043292381236157373565215408153),(30,1612442605138944007),(31,118209782169747),(32,10551960982613777399815),(33,1261048030455603207),(35,139101643276352),(38,1589806406750773265),(42,1035941177416278159),(43,8265100717857529208985),(45,74356280566225577106915463),(48,3800452665380647936007),(50,9335079439123485098071),(51,38387859362247612328812569),(52,1261037035473543173),(54,828749752879423623),(59,138550613057660),(62,74960817123383302285303928),(67,8412530502476195242009),(69,4686017986908497043529),(72,1139528917520515229),(73,138546787590246),(75,900812294652559497),(76,7932928714644005372054),(79,9187478466036428816584),(85,1031445275377049733),(90,65893984215284271065137287),(95,8301967165713808564359),(97,2251609936497483573855380341899308),(98,343042845704991773507656272774705951342726),(102,53171655395067583412431608611286155295),(103,12987651859855224610908),(105,57127648642045178941653128),(106,29319919527911915526496276),(113,8032705751221024314995693410861085),(115,16912146517),(116,571997517233665424539738456211),(117,1396185707164606511),(121,136347495620693),(124,9408965512752537133215),(128,77078171616918101954863224),(129,66522131382280),(138,41209942242894065477437570340572766281),(140,1121512867729973332),(141,9371765736939972976680),(142,1720444882952609847),(145,455610297135048691024593666064),(146,1585320400450560031),(163,6715326495144419672197),(165,7969952807730373795973),(169,76472675581344722227273873),(172,123622995624126564679229460),(173,572010485164548127),(175,38386973832963681350393873),(177,7181353014),(183,65288783381672462371586183),(185,138555176222816),(191,9224371956933029240979),(192,176480139878479),(193,4611978777144930140165),(196,1335320),(197,995397782834733202),(199,2398355975300804935697),(200,1860056469454905366),(203,3579082729298824781846),(204,2150158270771006149771421596925961),(205,1441187619047710765),(209,14905446628856040898589),(210,547235391754325852236236857479),(211,1441221704109490231),(213,46525130010744942251767835077227503641),(215,8080633258977015341196),(217,4462608015390717002396293422858385),(218,1860056471401144375),(226,1004390137809961096),(229,3579091736498683846664),(231,436899747497435206),(233,138555175993397),(240,7748194937405214367504232478244930),(246,11806488200064608313361),(253,2576128490155799620174094440783916),(254,100617462030469),(255,77076954032733892203765910),(257,1031448573777453189),(259,15369535651),(261,7140101458947501073167453675315225),(262,1585320401457242185),(264,7859218300090709098629),(265,49187358562692026742142920777399328772),(267,8117526774609607311384),(273,810742502202318980),(274,1026915284316102788),(275,1026919682362613892),(278,5903674255651797794951),(284,108209708004933900502892550),(285,262474118076930293647676858374),(286,732949363068065805943653335046),(288,116561655931021),(289,138552827387990),(294,9076838540037728886919),(297,1035927981531660455),(298,1035923583082487942),(300,138555109081189),(301,1771072098453726347272),(307,14499438108649850052614),(309,307041168527758110209454997532),(311,544971293066715167),(313,954843394345042041),(315,99135717629532080812924953),(316,1139528367697477686),(317,168797668231353639991157475904853425307652),(318,102266259734690),(323,7261414630130358588468413143261250),(324,1771072099553237975048),(326,125355601207437),(331,1396146124343336982),(336,14094960859603549274190),(353,9335160511064274591891),(355,130868618288730361684992008),(356,11807303351597028188180),(357,139649050722388),(372,855785096552431766),(376,138553834045512),(377,5030646706240392600735480630411414),(382,4575283477618826264620),(385,11990775497364351410180),(390,833250051756556328),(393,138549740380200),(397,139102448779348),(400,1135026966690889852),(401,138555311210687),(402,76471568700152851159310493),(413,1589840494832894014),(415,1139537157682937943),(417,1139514621721690274),(418,1139514621251829917),(422,609126650177158998776142250116),(426,194072325898302),(430,20106723552424035064771149813984206852),(439,1720444882952609823),(441,8523395679932775022742),(443,869299743725289634),(444,869299742987010207),(447,1148524020133961878),(449,860288145685758111),(450,1148522920622260386),(451,1148522919883980959),(453,1135012671898640540),(455,7969714099905612619909),(456,119687567144357779625852969),(459,1144019320927789214),(463,41210712855604669624680335092625104937),(467,138551418126456),(469,80273342496835),(470,46525008308859377800759587000132247560),(471,1441220604597739537),(472,887298196832829572),(473,896305396087570564),(474,950348591616016516),(475,124804368744580),(478,2398324448454548594696),(481,623980117149097099099533393950),(482,1121514519010779269),(483,11953940565911115702276),(484,972894631259349149),(490,954875284611965060),(491,1026932878649892996),(497,12101424440460393652249),(498,262474421489161483201370275844),(499,138546787418184),(500,21103644591356310488466182758950354988),(503,1040453574143418569),(507,9076838540037728813191),(509,1035945575865450695),(511,1035941177416278150),(520,990909030104375495),(528,15053020595190753755202),(530,923326993851793540),(532,932334193106534532),(533,1135030266232430748),(534,732948758531360015135107252228),(535,986377388634980484),(536,2398355975301677326344),(537,4685909879623765975069),(539,812186592452325402544458235908),(544,126034501605920164077404172),(546,990909029768372357),(550,139098421985304),(555,2150098845719558013830939430526982),(556,519972560299795235629690440237428496515116),(558,14647012049144898576388),(567,1441221704109383721),(568,262472305868950137102397882384),(577,1585335794821480533),(578,1148538315798208669),(579,9076816019291618295955),(586,14093884489946221633567),(587,136353669947512),(593,16644735101),(595,1116972980930379901),(597,999917878962077846),(600,1013428127551529110),(616,977365239832674376),(620,139654621462654),(623,4685968442362645954608),(625,9297987774998798966905),(628,1585335794821480477),(629,9335169515514481582200),(630,1117009265619419268),(667,1540281106178498585),(670,2555846082063747991168796903096350),(672,4990042280206309504225031536951430),(676,74357239914028594649227399),(679,954843394345042045),(683,4095636594410358423596),(685,16711581748),(688,12987079838376689000521),(689,140204644991072),(696,15436906723),(698,9334881263145949929634),(702,7748613367485390272491651124600837),(704,138003474981060),(705,9335016377178527531072),(708,7647077554179324191286885519400968),(713,544983388365709337),(723,76169742785352150406324246),(727,1117019166727536681),(728,15089733919008555704326),(731,4685864843627626627097),(732,68916889154720540321357977),(733,4464440867097980248089),(734,1747456585514975276),(735,136903627808964),(738,15237582609869884022809),(744,1148553160145223870),(761,14905527723888520888372),(772,1491011),(774,990910679572848773),(775,1148557007630540963),(780,1139536611954278573),(781,1144052860663316666),(784,139105066746037),(789,1031448572636602541),(792,14093884489946423107615),(793,3088737),(794,8449478085502700003490),(796,1139547060267106424),(802,1026900988382969941),(810,1751936540138848260),(813,9335043388884110295197),(814,3449113),(815,1751958533056086060),(816,1823994134176776196),(817,15089828501747556081668),(818,1842008532686258180),(819,945855437886111891),(820,1878051627853185044),(821,188574767759422),(822,463909248687333417),(823,188570405363750),(824,3547447),(825,154485075001366),(826,66526762426390),(828,3318031),(829,67962582286406772106685809587392741382),(831,3481873),(833,9076662876560906690710),(834,1585336894333083677),(835,125354527137816),(836,212945636025492529259076435972),(837,262470492037476332793191841836),(840,2629913),(842,3514649),(843,3547417),(844,3350811),(846,3416349),(848,1139528367697231896),(849,1720444884026400823),(850,118761551667379),(851,3547423),(855,3350821),(857,138555109081141),(861,3547433),(862,3481897),(864,1002816059322052934992117514246),(865,1769972931565568044),(866,118211795820637),(867,1783483730447679532),(868,812186592452325406393152118854),(869,1819512527466643500),(870,1842030525603495980),(872,12130544221903226470881691335905116169),(874,11252991316006586122306),(875,30527775260712291088408584),(876,3449141),(877,138555175731253),(878,1400689309610598431),(881,136901480063140),(882,120960709206085),(883,7969862735736215904406),(889,3547457),(890,3252549),(894,2515281262251981731506388558430236),(895,1026900988382969977),(897,3449161),(898,3481929),(899,3514697),(901,3318109),(902,14942340130748496445506),(903,14610298737421724516418),(904,80273342496875),(905,756685010740740136),(906,1026900988382969956),(907,900800198816596040),(908,959367336615452819),(909,1121499673590669476),(910,227055460081686),(911,1441187617906696221),(913,194068164886588),(915,954843394345042004),(916,2951807851951399550984),(917,2515281262251981731508037960089628),(918,864771401797632064),(919,707149263868641413),(920,1134987379439861884),(924,3514721),(925,1143994578694602878),(927,1585320401255981085),(928,3383655),(930,3481959),(933,8043748802220925706402),(935,1139547059529613432),(936,963850593599782998),(939,819735405523927094),(940,1035908187637710950),(941,684627416702812184),(944,4686035998006323879967),(945,16979525696),(948,1008886589873487968),(949,11806479192864413949969),(951,3416445),(952,3579091728801498013704),(953,572004985794428959),(954,9076622342513583448217),(956,923325895078453384),(960,725163654659670032),(961,1010196854899879905402200621122),(962,8412544059460740776073),(964,1144037465621446861),(967,1117012568181407864),(975,1139511323186667673),(978,9076770979996205047879),(981,572004985794191385),(982,2576128492272046993798201755557932),(984,983009019209995691254937231378),(987,548888),(988,7268841412844082880644),(996,1585320400853246025),(1001,9150409303414520447096),(1003,6789122482486937526407),(1006,58488567378209363114513462012817031212),(1013,9408663735840623763606),(1017,611611296037914189755713912985),(1020,9150598491986426708088),(1024,711649014467035166),(1036,7932928714643804070023),(1038,732916119748294632478486085668),(1039,16643711061),(1040,135802035544228),(1041,572008833883758614),(1042,74356059178275094828253334),(1044,1121518367436087446),(1046,32038674262801896899411984),(1048,66522131382292),(1049,12618144960200965808201),(1050,101167217918013),(1052,4685968447312595968073),(1054,1261030437329993745),(1056,139101643669576),(1057,1139534415213011097),(1058,139102583545977),(1059,15302557817),(1060,139103322169557),(1062,1441221704109490207),(1064,1585320401322975249),(1066,824242854582845526),(1078,1333088032240345093),(1082,1013428127954034847),(1083,8117414155484079988869),(1084,8301967182756440096913),(1085,116010826244260),(1086,9076811514592278274183),(1088,1026900988382969909),(1089,9076770979995400216723),(1090,7932955736241568268447),(1091,9372053976120137523350),(1092,549700692145365843257385468049),(1095,968384431474811025),(1098,9408807852129016660127),(1099,138553766936697),(1107,59847953106111429574983815),(1111,9076811516241478590662),(1112,16913301625),(1120,9076811512392852299977),(1127,8117540287060575830148),(1129,1116972980930379861),(1130,626467483461876804168921096337),(1131,436896997912944662),(1132,68916298890444174362026125),(1133,29319144656548039114235912),(1134,693320777726945331011150618632),(1135,99140034735174198778970120),(1136,9408695262138332397718),(1137,118211795820740),(1138,136352394887288),(1140,1116972980930379896),(1142,31133049917337438513209366),(1143,9076811514592278274198),(1144,136353803845717),(1151,1441221704109482013),(1157,1139536064278200407),(1174,29319919473868719998050326),(1175,16979255381),(1180,4611978777144930369544),(1181,869298094323564697),(1185,571992890830938134),(1186,16979329088),(1191,1139533859148005463),(1193,4685909894467978453023),(1195,106115020120217),(1199,1441187618913443871),(1200,1540287703718486089),(1201,194065480204296),(1203,9076653869361651949718),(1204,1026939476592099475),(1205,3468379737509561810952),(1206,3579060201952221798408),(1207,12618009843414641926169),(1208,869298094323679385),(1210,9408812373322977894601),(1211,3383639),(1213,3800421132487614603289),(1214,3383607),(1215,3579091739246523285552),(1216,154485544902678),(1217,4685855830930679390233),(1218,16711442556),(1219,3468379737509561810964),(1220,423386195406536724),(1221,138003475005653),(1223,9408839395470833500310),(1225,3383679),(1227,689133764974657566),(1228,4685896380920115945503),(1229,69824827285535),(1230,972894631594893445),(1231,7859218305040390627481),(1232,977347095474798616),(1233,564565947324812474809859645590),(1235,572010485298987070),(1236,4685968444013859700798),(1237,1720444882952658999),(1238,64987179143083960426365063),(1239,3800452665382795526166),(1240,9408668240540568117398),(1241,1720444884026351671),(1242,436900847076171846),(1243,2892097),(1244,176478126587984),(1246,2398355975300804952081),(1247,1139528917520589001),(1249,57429843203460139597349006),(1250,135802304004277),(1252,999917878961578119),(1253,103366442524819),(1254,7933005284632488460420),(1255,120960709206169),(1256,3394583752915957219336),(1257,1139529467276443805),(1258,6198831172421740118044),(1259,69521167687169556727668870),(1260,3416373),(1261,3579051193653321211912),(1262,139100301541428),(1264,4990042280206309504225031604084886),(1265,66524816064572),(1266,950360688727212182),(1267,138553834045542),(1268,436900847076171798),(1270,968358042658701342),(1272,119996218156275477900419097),(1273,12349366324),(1274,292768064666525734),(1276,118211795820677),(1277,136903559987286),(1278,1139536064413335652),(1280,136903425769556),(1281,1121498015665127448),(1282,1396185707835744294),(1283,226503757905980),(1284,571992890830938150),(1285,2629929),(1286,42207532655818064186526380050776989832),(1287,68916889267328125742186696),(1288,123709488275613),(1289,3449175),(1290,3137879),(1291,1441221704109391903),(1293,3579082725450735730696),(1294,3579091732649990471688),(1295,572008833883758630),(1296,101167352160420),(1297,1139527817807560893),(1298,3449129),(1299,1540300898059345990),(1300,1139531116677685405),(1301,1441221704109449264),(1302,572010484359241759),(1303,5152281742740121736583994464714894),(1304,9076626847213997514902),(1305,4685909894468985085983),(1306,3514711),(1307,3579091739246523301948),(1308,549710363957796167558068674705),(1309,77075699505508196780597405),(1310,24181209932205710035435528),(1311,153941761531912),(1312,1787965337157812228),(1313,123615801299356177391607829),(1314,1261030437330010129),(1315,4611978786491718869014),(1316,14942245541958624911366),(1317,846777897297813668),(1319,3579082725450735714312),(1320,609124836751527081486377599138),(1321,869298644079460514),(1322,851279847053607069),(1323,138546787311701),(1324,139654687867004),(1326,9298190405637694103591),(1327,716158662146621576),(1328,7379454324941129851014),(1329,101167217918125),(1330,2951807853050911178760),(1331,846771848708595857),(1332,116561118437440),(1333,136353670496320),(1334,572008834085142576),(1335,756683907134595081),(1336,3579082721599223398417),(1337,3579082725447514095624),(1338,1121500773102297238),(1339,1589797059492626440),(1340,2287643984011888607240),(1341,8412688192243150422148),(1342,4685909874125201203225),(1343,6789217068525882196125),(1344,103366442541237),(1345,1585335794821341257),(1346,38387195094807876034961416),(1347,5571380628855558709256),(1348,1585320401457291293),(1349,1261038134985170951),(1350,8302025743299115630788),(1351,269902968788186869195566759980),(1352,136900472979496),(1353,1261048030589820950),(1354,125358553669716),(1355,117112082825309),(1356,89464237222577360865640473),(1357,8117414157133750182035),(1358,779210707002597518),(1359,9076784491345179041942),(1361,67102504256071074493677710),(1362,1031445275444158597),(1363,138553766936629),(1364,9371909852130196578344),(1365,7859114703555652665491),(1366,8265109703064537825376),(1367,29319845655362830996938769),(1369,1441187618913329169),(1370,136903425753172),(1371,69219342092158518741434525),(1372,8117553784115428581533),(1373,999917329071923353),(1374,76169411045734638519992476),(1375,139654687866976),(1376,118761685950660),(1377,6198664521646495924264),(1378,1720444882482896927),(1379,9187334333254019047577),(1380,38385793097212930845515784),(1381,163279154610184),(1382,10920801280799883444249),(1383,788217906391556232),(1384,106115154485405),(1385,963857191877664901),(1386,8523409190731657134287),(1387,123709488275652),(1388,572010483352567839),(1389,9150553435095270719608),(1391,1013427028241186973),(1392,314470321470415540720478142508),(1398,855780147609198737),(1399,8523224525002509770911),(1400,196825936879654),(1401,572004985794191382),(1402,9408708773487305965734),(1403,9076811516241478590614),(1405,138552693194873),(1406,16913170553),(1407,124806919266468),(1409,136352931709030),(1410,138552693194805),(1411,1396185707835744278),(1412,1031425481885761669),(1413,9076626847213997645974),(1414,8523251547150365376687),(1415,609121814252470065181958070422),(1416,963870386419851397),(1417,136354743648309),(1418,8117414159882596360325),(1419,1612345297286537254),(1421,999912930018582673),(1422,65289853477490068022427795),(1423,1139534415280120018),(1425,11806335077677747380245),(1426,9298194926832661831741),(1427,54500376276137908035091755152999235588),(1429,8486322015906839584791),(1431,1720444882482872351),(1432,118211795779737),(1433,14647012062339038109700),(1434,1720444883154198590),(1435,1261030437598470149),(1436,1585320401323122719),(1437,436899747228540950),(1438,130868544510761266101559304),(1439,1144052860663341242),(1440,968373436358566035),(1441,4685909895569302102071),(1442,89464311009554755215458329),(1443,9187586539781088518294),(1444,572010485097603134),(1446,1396149973036507155),(1447,544961945942654984),(1448,108313439338637),(1449,1585336894333083733),(1453,77078171589914098054824056),(1455,7969880755084138324101),(1456,9150553421901131186296),(1457,1612345296145539113),(1458,14093884489946423025695),(1459,5866771760305258201224),(1460,119688342092277903713206338),(1461,140204376555640),(1462,9150589481488032718968),(1463,14942159953224739758086),(1464,154489907322959),(1465,8117490733720645378193),(1466,623989487800123290906336002184),(1467,788217906391556236),(1468,9076667383459068944534),(1469,138548666638360),(1470,1396149973036556313),(1471,14130629332913430413334),(1472,2547833),(1473,564567156693471051244406833309),(1475,7969961827575153287318),(1476,16912818297),(1477,210015244132399),(1478,1720444882952527919),(1479,74960485212607560323203224),(1480,7932969250889076744342),(1481,32038895664264827462058000),(1482,1396185707433091110),(1483,106115490046133),(1485,824254950217605265),(1486,3800421132487614603286),(1487,125358687887446),(1488,2433145),(1489,9298127387684947132540),(1490,9076798001594171441302),(1491,196819493773319),(1493,1612482187558133839),(1494,869298644079050780),(1495,139101174423733),(1497,9298163434072474353694),(1498,732917934022602877949127720968),(1499,8032705751221024315005589015511069),(1500,1139516820879220900),(1501,168797668150216573936684183442075429158916),(1502,120960709206217),(1504,138555176222773),(1505,3468379745757778141209),(1506,138551418142844),(1507,120960709206212),(1508,3088713),(1509,122408425186410819356295234),(1510,136903963369685),(1511,972894631594885285),(1512,1720568580225638479),(1513,207993875794555024665588318212),(1514,4685968444011913281567),(1515,108312969494662),(1516,1261048030589820948),(1517,1441220604597854239),(1518,12101501001654058819601),(1519,66524816048176),(1520,136903559970902),(1522,76170591758970140204089500),(1524,932333094467412108),(1525,1040449725315408017),(1527,15237582618668124790857),(1528,572008834085142588),(1529,14905446628855839596585),(1530,125358687854678),(1531,3579091732649990455304),(1532,12987985061900918005828),(1533,2398355979150169522184),(1534,136354743689336),(1535,28412155085388391460806675),(1536,4685896368825488072733),(1537,65289853518031261231677621),(1539,544758604907121483520294854664),(1540,421967749342159459622661945971799740268548),(1542,87970662170757),(1545,995412629462950021),(1546,1148538315999994054),(1547,7859218307238809895077),(1548,1585320401457192977),(1549,7527046289180805177486),(1550,7969898764533436194949),(1551,6198822165229935296552),(1552,1139534415280120004),(1554,6198754580444501057576),(1555,31133418946813199999639560),(1556,74356907728502485467472007),(1557,3800466180031243804745),(1558,8191327264458147291289),(1560,7647077554179324191286885519532057),(1562,4990042280206309504225034221305990),(1563,17613609744133712665672854680073576454),(1564,995348850271772694),(1565,139099495727144),(1566,108313439436965),(1567,972878685320454279),(1568,981897982156275784),(1569,8412544059460740776068),(1570,779210707002597512),(1571,1585320400987488287),(1572,6457081089159628685448),(1573,6752265023136403062824),(1574,9076770979996407218326),(1575,12618036868861838041110),(1576,609136019684333933426464112808),(1578,69219231389185426411004063),(1579,4058747618660606066710),(1580,6088146199988654899333),(1581,986407079945846941),(1582,227054990180374),(1583,7969961830873688367239),(1584,563003285842878486),(1585,436899747228737567),(1586,9224480049372071608498),(1587,16980435124),(1589,887312493034512518),(1590,1585320401323089951),(1592,1031448024223228109),(1593,1139534415213011140),(1594,66525352976425),(1595,1013430876733325465),(1596,75264118773201901591314632),(1597,981901280825409620),(1598,990910679573143685),(1599,138555109965948),(1602,68009715161149554038136982),(1603,8523251547150365376678),(1604,8523368657784918950023),(1605,7969862735736350122134),(1608,11437553330685045162015),(1610,1031445275242807429),(1612,1139548158973935773),(1614,14905446628856175190060),(1615,9076770979996205965462),(1618,5571277038367212249096),(1619,4685936901222000156713),(1621,118761551708365),(1622,292768064666525718),(1624,9335047913926496157736),(1625,1396185707164459033),(1626,138550545686580),(1627,1040432131384615062),(1629,7932955736241568268438),(1630,8191327264457945718919),(1631,8191327264457945768071),(1632,1121518367436087431),(1633,74357461301979076927676551),(1635,1261048029516054545),(1636,14093884482798926438455),(1637,7969880750134456926341),(1638,125908511531209),(1640,74357129229057803783684231),(1641,1139528917520195737),(1642,9371954918371362455710),(1643,3375225),(1644,1860056470931382303),(1645,968373436022988947),(1647,123314344747336099095494722),(1649,14905541226988472623148),(1651,31133418915280303409061913),(1652,1585336894333091871),(1653,1121513419298078873),(1654,10920936384940078211079),(1656,12618036865012607426579),(1658,8191322758108935544991),(1660,1540282755445891091),(1661,9371914347487110922366),(1663,1540287703248609302),(1665,10773348927599706152964),(1666,4989943235330579381096770045665353),(1667,14647043593583743614985),(1669,1144031963700273247),(1670,138555109965944),(1672,66526963794000),(1673,123158255353952),(1675,136354744500320),(1676,124809335447748),(1677,1261055726500126728),(1678,138553498476640),(1679,193520556818509),(1680,977398225181523992),(1682,9076798001594171441305),(1683,972878685320454167),(1684,9298059812248247607377),(1685,122113314174702019078856733),(1686,1031443076353794181),(1687,9076622342514455814294),(1688,981897982156013608),(1692,1031427681043259561),(1693,61662338094835087308980369),(1694,1648378493358686257),(1695,1031424932129742981),(1696,990909029500002437),(1697,314467903397401870129397424169),(1698,14905446628856040955950),(1699,6198808639032118452264),(1703,1396172513494884393),(1705,10920936392637465042952),(1706,609136019573626447386241253544),(1707,423386195406520339),(1710,38387195238940657437827097),(1712,479138676269290048863062506744817391812612),(1714,15089914069593136472110),(1715,1860043277261791305),(1716,22065294563946132607909913),(1717,8523220020303169265814),(1719,2535563670948496279326200072478766),(1720,119688342114800850189107244),(1721,15089819494548301324294),(1723,4685864846374794895368),(1725,4686017986906349297705),(1726,1035941177416278183),(1727,38387453493357689371549721),(1728,4612122915425703157785),(1729,4685896380920317272089),(1730,968375087236694163),(1731,1261038133911388179),(1732,1720444883556900943),(1733,207994783005536658841307095046),(1734,572010485164466207),(1735,12101960372664676982809),(1737,12987985061900783788040),(1738,8302007711856162234521),(1739,9150409306713055330424),(1740,9150287705672744869909),(1743,9150301217023463555192),(1744,9150598493085333971064),(1745,136354542354552),(1746,4685909891719199383574),(1747,1139511872942538909),(1752,138553498271829),(1753,4685909891719199383577),(1754,138555176239228),(1755,572010485164728342),(1757,136354743648341),(1758,139104864944248),(1759,138555109081173),(1761,9297983259302731743356),(1762,139104864895072),(1765,572004983512440852),(1766,12101501001654192971784),(1769,12101501001654058950673),(1770,139099496185896),(1771,6862963503626974257287),(1772,7416419867933875028103),(1773,9150296695277598728215),(1774,139098422444056),(1775,139102919295133),(1776,549700692145365843807275499662),(1777,433311053604868139712348897324),(1778,1261055727171215367),(1779,136354744402004),(1780,10920801280799883444231),(1781,74959046177398833338679416),(1782,1139511872942481555),(1783,139102986404019),(1784,1139527816062607517),(1785,436899747228540953),(1786,1261048029516038161),(1787,614079012693997729824914202665),(1788,136354810757222),(1789,1139529467276009619),(1790,544975689837912084),(1793,67103020796430335752716433),(1795,125356540370998),(1797,139103254282336),(1800,15237582615368918556697),(1802,1031444175731146949),(1804,423386198627786759),(1805,13023761630398553096200),(1809,122113314269300151913250857),(1810,1031441426817859781),(1812,1540300897656692758),(1813,76472675441733133778788497),(1814,103372234415590829414137943),(1815,1139531116745236676),(1816,3468379728164115685401),(1818,1589827299619561545),(1819,1265568126448885833),(1821,125354929758238),(1823,1860034479222349855),(1824,9150485859658302169097),(1826,693321382779867170222953979929),(1828,125355600846888),(1829,125354527105048),(1831,1265581318641999894),(1832,65894242622850078675615876),(1833,2150158270771006118245676664365097),(1836,1585320400316342301),(1837,7527122850374470475918),(1841,1031441426750709913),(1848,1860180168674123855),(1854,7527059799979888705681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7be14a829b0b0d 0x12740f8c01b07c9 0x44467c81f08453 0xf8a0f8c52d12de) (w 0x197a118c4690776 0xa44ee425186c2 0xa62ad888d196a 0x36a02ac45f00a9)) (q (w 0x241a132ca53054e 0x21544b342b18bc6 0xa0c06142db9a7e 0x2cd41b78d1f0ace) (w 0x1ce44268631171a 0x1d743b286f31326 0x30e1b58a6d0ece 0xa216ec5e50051))) (q (q (w 0xd2c01442e594a6 0xd2e0118b888617 0x22ac40a8dc30785 0x213c5298b9686cf) (w 0x14ec33a437d9156 0x4144588b0906ce 0xbd457a82e912ba 0xf9a1b3c8ab0572)) (q (w 0x181c3ae897719fe 0x2e8412f43938bc2 0x8241c9814f0737 0x1dc3e683670456) (w 0x22ac17a82b905a6 0xefe0f18c588727 0xe4c4a443c39b86 0xdec17a82b9161a)))) (q (q (q (w 0xe4e1be88711156 0x2c740f184c51419 0x1d403789030f46 0xf2e03b87cd10e2) (w 0xf2a1cdc22b0735 0xdec17a87311b86 0xefc3d143cb80be 0xe6c02f806f0796)) (q (w 0x1dc3e688710412 0xdfa1dfc2a50492 0x17c15283bf0786 0x8241cd806f0f46) (w 0x1f3417a82b905a6 0x2f12037c87100ee 0xe4c03788151b96 0x1f341be837b06ce))) (q (q (w 0xe9c24988ab00ee 0xcc56b893280df 0x2e8c58482d3010e 0x249415c80770f9a) (w 0xd9c1bf888686cf 0xbd403789250c06 0x992037c8711156 0x29140aa87a300be)) (q (w 0xe941ac884f1302 0x205403b87cd021e 0x213c1688a6306f2 0x2bda132c06f10e2) (w 0x87c04389330a8e 0xe041bc8a5305ae 0x124c03b87cd109e 0x41408b8815124a))))) (q (q (q (q (w 0x1dc3e682e116fa 0x9942e78b8106b2 0x22c2132c06f10e2 0x176415e87310406) (w 0x25221bec4e306cf 0x249408b85910b4e 0xe0603b87cd199a 0x2cfa1c9cba11689)) (q (w 0xcf42ff8c650c7e 0x45c081439b85a2 0xe4c4a4839b124a 0x11dc1c0890300ea) (w 0x1f341be87311886 0xd9c169820900ee 0x123a081c87100de 0x2c2439884770aee))) (q (q (w 0x22c4081836705a6 0x21f42a480108207 0x142cf8c4286cf 0x824169437d8b9e) (w 0x25241be89030726 0x1f3443885cf0bfe 0xdf6081806f00ee 0x12d41be8cab06cd)) (q (w 0xb8a1b3c4730206 0x37f43e642e394ba 0x364c071437d80ee 0x181c3b287070e72) (w 0x8cc35d842c8703 0xfe421b89490e12 0x2ecc2fd84b307b2 0x1ab437d838112ba)))) (q (q (q (w 0x3d45b78b330cca 0x2544162847f06fa 0x15cc239803711d6 0x21c666890300ea) (w 0x43c08284931266 0xdf603b87cd0212 0x2eb43f781d90751 0x1f34087881506fa)) (q (w 0x25f4171437d80ee 0x240c1be8a930d1a 0xd9c4998087199a 0x1dc3e688710926) (w 0x40e081826500de 0x169a049c97b0125 0x9960498903022e 0x9944a485911161))) (q (q (w 0x1f3443880931206 0x1bc081892500ee 0x40e5ca8b928127 0x2a4a132c6511265) (w 0x1d9c07a86971666 0x1d41c086071bfa 0x173417c868285c7 0xdf6011890a86cf)) (q (w 0x143455c43819162 0xe6e14e85568727 0x32221d2c55116b5 0xbe416943bf826a) (w 0x24bc07343c38572 0x5be040816e81cf 0xf2e4928a571229 0x32ca1f0cb3316d1)))))) (q (q (q (q (q (w 0x17ac55343e78dba 0x152c0bf89cc87d7 0x31ac560417f8c2a 0xff6624825487f3) (w 0x722200c55319e9 0xa2207c1cd08c2 0x177c19042f585ea 0x104e2ef89028643)) (q (w 0xaa220bcad10051 0x104a059c2490166 0xd2c04942a98c92 0x2bea049c9250796) (w 0x177c16c85ad00de 0x1f32037c0290552 0x87449d42a980ee 0xd2e2f18908843b))) (q (q (w 0x12ca037c64900dd 0x179403744198e96 0x106e68f86fc80df 0x2462213c33f1239) (w 0x35147114455929e 0x11d462d445b88de 0x46608c87bc88cf 0x74a23ec5e910c1)) (q (w 0x33e43d841d38c82 0x374c16387088933 0xcdc36642c780e6 0xdee1bd8b0c897f) (w 0x12b41ec85211439 0x1e9453244ad895e 0x1d42568105125a 0x14cc4dc8a16895b)))) (q (q (q (w 0x21e04380288987 0x24a432085e702e5 0x138e2f48a9489b7 0x31ea272c5e71141) (w 0x219a278c50f0a3a 0x179c45d44f98bce 0x148e609848a8a1f 0xb522a3c0e7124d)) (q (w 0x1e41da4549857a 0x122a2adc169071e 0x15ae267830910f6 0x12222c3cb5f0051) (w 0x29ea2c5c4730972 0xa141d145238a46 0x1a543b786f10c3e 0xf2a142c3370d1e))) (q (q (w 0x17b43de43378c82 0xfe61fc80288b1f 0x2e1a2c8c5e91189 0x7b43c945978262) (w 0x169e0058e508b37 0x21ea2e3cd4710e1 0x21622eac48b0c1a 0xce43f145c78b8e)) (q (w 0x17a443845d7916e 0x5522fcc8610bdb 0x442d3460b821e 0x68c08986c08b4f) (w 0xcee19d85648c2b 0x195e3be86711965 0x94232cc365148d 0xff4175425186b6))))) (q (q (q (q (w 0x312c1c18a61013a 0x1b8c3418a63027e 0xff62fb85951036 0x197e0eb8ad10572) (w 0x19d63c38a6f1b99 0x1a063c38a6f11b5 0xa2355c5eb10e1 0xc7c30d43498692)) (q (w 0x1b3e70a8488863f 0x1b762fa84731181 0xb3e10f8347059d 0x322a32bc65716c9) (w 0x178c43046f98262 0x193c2ef886e8e87 0x1d362f18ac28e93 0xb44014475f8bbe))) (q (q (w 0x1e963af88628f27 0x21ba408c5d30919 0x192443847438e86 0x20be1f685969057) (w 0x20aa429ca430841 0x4ec25547498e92 0xc446f882dc90bb 0x75c606871285bb)) (q (w 0x7bc0d1487d8e32 0x16120f7c39d0742 0x7bc1ac82f30456 0x216472c86850e1a) (w 0x18140a6886b10b6 0x1d043b386f30896 0x181c3b287390eba 0x2a8a43fc7d510d2)))) (q (q (q (w 0x19d443e887f03c6 0xf641f983f508be 0x1c1c301814319ea 0x11cc2a986070eca) (w 0xfd602a8a9c83c7 0x30a22fcc3b10e1 0x6bc507487d8a66 0x2745e380ab07a2)) (q (w 0x219a1e8c1d71826 0x165443785e10b1a 0x21fe31b831290cf 0x18dc439488b90e6) (w 0x181c43e888a911b 0x216c435874910b2 0x14f431481ee9117 0x222229ece590e1a))) (q (q (w 0x1294715831104da 0x1f5428d89d31be2 0x2b0c43184730a7a 0x15fc5d5802910c2) (w 0x21ac42d85e50bc6 0x1bcc30283d91036 0x1ce43ae87410ece 0x1fdc42c86070eca)) (q (w 0x21cc292852110e2 0x219c434814d0c6e 0x181c3b287070cea 0x21c444583d90e92) (w 0xbcc0f18d7c894b 0xd6408d81050c06 0x18dc0f7883110e6 0x13d4430870d1776))))))) (q (q (q (q (q (q (w 0x534435885b1512 0x21a4302840307b2 0x1d043b386f310ce 0x21c444587f70eba) (w 0x159468f874d10c6 0x1ce4252856708ca 0x1d2442c86070eca 0x36a179c06300d6)) (q (w 0x17c17987d503ae 0x19d4201886700aa 0x222c3fb83d90e0e 0x2182179c6070eca) (w 0x55c1dc8481178e 0x159427782f30816 0xf643a68863094a 0x1ce438387670d2e))) (q (q (w 0xbce2ef86070eca 0xc4a205c84d1521 0x11cc6554313963e 0x12e423e448188fa) (w 0xf2223ec8710902 0x17c52f44818996 0x45c01c87f712d6 0x1f54327885910b6)) (q (w 0x1fdc193840a894b 0xbec15c865f05a2 0x1e1c05184a510ae 0x120442f83df1832) (w 0x165443484e90faa 0x193c42c814d0052 0x17dc5a3440b90c6 0x193c082811710ae)))) (q (q (q (w 0x25dc67c8228894b 0x102c39e87330d2e 0x10d42528c6110d6 0x218c2ca88690052) (w 0x102e31d8aa88453 0x8a623e88710452 0xe746aa863b0235 0x124428c8abd0716)) (q (w 0x298c41a85cd187a 0x1a9465582d105a6 0x8a43d784cf061a 0x193c42c85950c0a) (w 0x332454842298052 0x2af41c58d5510ae 0x173461e84910a32 0x32ac16882d314c6))) (q (q (w 0x1ebc267830d0d4a 0x193c42c85950c0a 0x264c23e802910c6 0x126a265c2290dd2) (w 0x21ac3ea80ed07ca 0x16544348c61086a 0xf9623e886310e2 0x217c46b8cf10331)) (q (w 0x55400d83e50902 0x132c2528c6102a2 0x1ba437689770cba 0x21ac42d80290452) (w 0x11f4431843510e2 0x73a0ccc59510d2 0x14a410641cf89e6 0x21c42f581988453))))) (q (q (q (q (w 0x215c2fb86828333 0x193c59d8c63020a 0x6660cc85f887cb 0xe3a23eca750051) (w 0xc9c601438f83ba 0x19644a18029061a 0x20a4616810510ae 0x12e432788590c0a)) (q (w 0x3094519448188e6 0x1fdc38988570e5e 0x11840958135026e 0x34c45f28c9f0aa6) (w 0x1574438848109c2 0x11cc25c81990bea 0x21cc2fc8bcd09de 0x34c2240c85f0c76))) (q (q (w 0x132e270849b8aa6 0xb40188b750d01 0x31e4082813b0e26 0x1fdc26588291982) (w 0x217c24087af02b6 0x157432788590b2a 0x13bc2df83b90332 0x18ec43985f9179a)) (q (w 0x4ec66684f88277 0xa209dc8710bf2 0x30ac42f4199857a 0x310a15ec59510d2) (w 0x122c24885db0aee 0xc34267856b0baa 0x30a2240c0290c0a 0x318c50143018602)))) (q (q (q (w 0xa427d8d8107ca 0x13bc2d482bc87cb 0xf94430852d0902 0xc9c3b98a90857b) (w 0x215c17d82b905a2 0x1ebc6f985030072 0x216442d8029057a 0xe63fb85eb0c9e)) (q (w 0xff215ecd67140d 0x29bc17d82b903ae 0x2aa46c1896b10ae 0xf7c327885910e6) (w 0x218c2ca886910be 0x1ebc252863b0f5e 0xe42f580290902 0x1f54277813b10c6))) (q (q (w 0x21c427d88610a06 0x52c60f42d18b52 0xa4186817102d6 0x6e44ea84cf0bd6) (w 0xc360c6860510c2 0x1294431840b13d1 0x1ebc355802907cb 0x218c01c85ed061a)) (q (w 0xc3616888710276 0x46a1f2c3e510c5 0x193c42c8359158e 0x21644398aa917e2) (w 0xf943d7863b0c9e 0x17ac43180390052 0x4ec168830d0b8e 0x243a01cc64f10e2)))))) (q (q (q (q (q (w 0x164a09dc9510046 0xc1401442d187be 0xb2607b82c8860b 0xde454e81c70365) (w 0x71e1a780288367 0xa210ac2150051 0xb4c01443098612 0xc364b3802885a7)) (q (w 0xa217dc2fb0051 0xd1c014433d867a 0xb5616a8028868f 0xa216bc2d70051) (w 0x8640144307860e 0xbde17b80288433 0xa217cc2f90051 0xaec01442b98572))) (q (q (w 0xd061a080288577 0xa210dc21b0051 0x884014421f843e 0xc3e162830e8443) (w 0x89a111c2c50445 0xb340144227858a 0xd3e1a98028859b 0xa21a8c3510051)) (q (w 0x1c6c01443539496 0xff6518802887cb 0xa2205ca550051 0xdfc01444818dc6) (w 0x1296531802886ff 0xa21a1c3430051 0x2c2c01444cb9502 0x14f657f802889f3)))) (q (q (q (w 0xa22b5cb410051 0x1e1401441fd83fa 0x164e5bc80288aff 0xa22e3cb910051) (w 0x2ee401445d5975e 0x18a65c780288bf3 0xa232ccb970051 0x2eb4014465f963a)) (q (w 0x1a0653f80288ceb 0xa2352cc6b0051 0x2c2401446ab99b6 0x1c6e4d180288dc7) (w 0xa2333c6670051 0x15c014472f9442 0x1d264cf802880af 0xa23a6cc510051))) (q (q (w 0x34fc01447859a5e 0x1e7e3cf802890cf 0xa22dcc5b90051 0x221c01447eb8fd6) (w 0x222e65b8028910f 0xa2448cd6b0051 0x272c01448c19476 0x236e69c80289197)) (q (w 0xa2485c9c50051 0x369c01448219042 0x24766f880289223 0xa2490cded0051) (w 0x25c401441018202 0x15d62ba8028925b 0xa23f9c7f30051 0x237401442038406))))) (q (q (q (q (w 0x20d641a802891bb 0x319a4abc9570051 0x24ec01442c5858a 0x259660180289277) (w 0xa2310c6210051 0x1a0c01446358c6a 0x1dd63ba80288d07 0xa2315c62b0051)) (q (w 0x294401446198c32 0x26604c802892cf 0xa203bc0770051 0x21ec0144035806a) (w 0x52e0a5802890f7 0xa216dc2db0051 0xaa401443c38786 0x24e04980288553))) (q (q (w 0xa21b3c3670051 0x87401445498a92 0xa61678028843b 0x2012079c0f31245) (w 0x1772167c023125e 0xb5230bc6170576 0x61a1a0c2bb0682 0x11cc367418789ce)) (q (w 0x34ec17244e7896a 0x25c63a08b628d9f 0x4144ad87eb1151 0x33fc5138b630456) (w 0x16344a383df0b0a 0x179c49e85eb10de 0x1ccc4bb87410b42 0x24f43f685030ad2)))) (q (q (q (w 0x26844898d210bce 0x22a23f5c5e90f96 0x26ac2ba88131736 0xa1c032822b158a) (w 0x17cc3d08573162e 0x396427a870d08da 0xd44da82290ace 0x212c473894d09d2)) (q (w 0x1d141ef840308fe 0x1dec4bb87330e42 0x219c3e94035946a 0xddc2f382e9127a) (w 0xae42ea84a512b2 0x2d8c2c288a90456 0xd4461805710de 0x1d141ef89311096))) (q (q (w 0x17ec5d240358e42 0x15d65ec8900850f 0x25d225fc32d097d 0xc322c2c473096e) (w 0x197424c430d85f2 0x126637486ed12ee 0x12641ce871f19c5 0x13d4295870d0e1e)) (q (w 0x2dbc6ab45d58a02 0x338c3638de51482 0x1c7c2378b3706be 0x17540c08b71073a) (w 0x347c22c45d58a56 0x264c39e868508b3 0x1c7c346869716e2 0x3b46ab45f388de)))))))) (q (q (q (q (q (q (q (w 0x256c2748b6a92e7 0x1ec434b85f30e7a 0x25cc473894d0932 0x365c56288128933) (w 0x12f424545f39326 0x33345fe497588e6 0x5436e851312b2 0x22c44ba85110a12)) (q (w 0x1b764ba8ccd0a26 0x25e6239899d0851 0x25e441f85e7109d 0x25d4289846300a2) (w 0x12f42a184b10dba 0x1fe21f6c59f07da 0x144432683ed0642 0xc864ba85130a12))) (q (q (w 0x24521f6c2b31509 0x14b44d744b18bbe 0x347c38744bd823e 0x253c32585828a13) (w 0x21d445546dd8926 0x24544998815124a 0x1ff443a8582907f 0x224a43ac64b116a)) (q (w 0x171a325c8750c96 0x202444f81430bca 0x20fc32589191172 0x99613288c48c97) (w 0x295a325c64b0dba 0x178c32546dd925e 0xd641b4837506e2 0xdd62c6808686e3)))) (q (q (q (w 0x204260813502d1 0x534690896482d3 0x1924121464b860a 0x398c32588b710eb) (w 0x22dc18287930bb6 0x177c32789228c97 0x22dc325830b124a 0x11a4293870c8c97)) (q (w 0x248a293c5690aca 0xfa24bac9250c82 0xfa61ce846f0e3e 0x25d4491859d173d) (w 0x25e61a7879292eb 0x2aaa4c0c97d1a9d 0x2474121498d8332 0x17f4493424392ea))) (q (q (w 0x22741ac836b05b6 0x9be4ba826f13c6 0x1e541598073169d 0x1d44731806d11ea) (w 0x232c10482210bb6 0x25d432582d70f26 0xd64576827c85b7 0x97c1ce831d0456)) (q (w 0x1d4402f84770cce 0x1e540ee87d702ce 0x1d9c37986bb1566 0xa2c11089970c0e) (w 0x25d432588370412 0xa2e40382db064e 0x1e541598bdf12e9 0x80c403875100da))))) (q (q (q (q (w 0xa2c29e82d30332 0x201c32582db064e 0xa2c2d088628517 0xa2c137864a8517) (w 0x149a16dc32704df 0x385422586070c66 0x249458f850b1232 0x247c3f185d70346)) (q (w 0x122c277839911a2 0x23d43258975091a 0x18dc49345279cc6 0x181c48c887d0a7b) (w 0x175c49285270992 0x9f4149826f0486 0x1e4c10f85db0576 0xe6414582db05ae))) (q (q (w 0x234441b891f0c96 0x90e4ba82b112ea 0x25d2137c5df12e9 0x2fd4491428b90ea) (w 0x11dc23a85a685b7 0x115622a8d1c88eb 0x174202cc05900b5 0x9244b3405b8b96)) (q (w 0x1aca293c2b90e9a 0x3b40ac45a78c92 0x14dc0f841598f62 0x12d4239831283e3) (w 0x87c16a43138f4a 0x172e604823a8a6f 0x126a2e8c09d17d1 0x14cc1b7449b8a9a)))) (q (q (q (w 0x175e28c8b7286df 0x18ce3038bc917b9 0x21c428d80ab1c91 0x192e3af88630bbe) (w 0x33d424d80a301b1 0x75c38980b105e6 0x21ac43e87f70e32 0x21cc42f847310b6)) (q (w 0x334c3d7864b10fe 0x1d7c43185df10e2 0x192e303831310ca 0x21c4669860505b9) (w 0xb763af88630bbe 0x162660c85210b11 0x180c23987650e72 0x21c466987af14de))) (q (q (w 0x11b43af88630bbe 0xe6416e864b0f0e 0x181c189886510be 0xb742ef845e85bb) (w 0x117e2ef882a85bb 0x33d46838521176d 0x1a5c39c87f702aa 0x1d9c3b2887d10ae)) (q (w 0x21ac303806705e6 0x11446f464b90b6 0x3b4325814f0d12 0x32c43b2870701ea) (w 0x1f54033885703c6 0x1d7c431847305ba 0x2164303887d0fee 0x21ac43f887308be)))))) (q (q (q (q (q (w 0x216c189886510be 0x9f2325c5df10e2 0x1894671861304fe 0x924434834303de) (w 0x1c3438988a7049e 0x37c2328405088a 0x148424d86890ace 0x17c0358a6f00c6)) (q (w 0x396467a81431062 0x1a14658864b02ae 0x1d0439c87f703c6 0x21f442b86f30d2e) (w 0xbcc3b3875d0eca 0x21fc439860700ce 0x21ac22f88590bca 0x218c239885b1036))) (q (q (w 0x217c2ef88710ebe 0xb743ea831310ca 0x46c0f7886881bf 0x1c3455d85ff07b2) (w 0x2fe424d8c9f0b2e 0x273c1dc84431962 0x177c43884731662 0x1d043b386f30976)) (q (w 0x189c72c87070eba 0x1ce416e87d50d0a 0x21f43fb81310eca 0x219442f886b0c0e) (w 0x37c3d7885b0626 0x21c4446875f10c6 0x177c4388c3b0bbe 0x37c2cf8e4881bf)))) (q (q (q (w 0x219208dcdd501bf 0x21bc08d80390c9a 0x19042f6403981be 0x1d0a06fc03910c2) (w 0x37201cc0df0072 0x4d40b340df8482 0x66c4f1411b80f2 0x1e00381468337)) (q (w 0x20120a3c5f11225 0x313c49141e38bc6 0x2ec13e41ef9202 0x211a13fc4231836) (w 0x1ee41b342dd8046 0xf0c63b860d0922 0x6d60da86e885e7 0x196046808f00c9))) (q (q (w 0x23e034866108b5 0xe4042807b11d1 0x11c437a86c8810b 0x178c3de43138e1e) (w 0x2dec01186a086cf 0xe2465d445b8926 0x1f0a22fc1450492 0xd9c3e5449b8b1e)) (q (w 0x10c603984308b1f 0x17b608481130ca9 0x183648b892f124d 0x2822325c5e31135) (w 0x1143444667864e 0x1aec676808e808b 0x2d12350c6f30d2e 0x38a364c0751596))))) (q (q (q (q (w 0x54472c806b1666 0x1bd634a873902ae 0x248a389cb7f0c5d 0xbe444e42b18562) (w 0xfc462647438486 0x267419083b1155a 0x1d242cf87f30cbe 0x12ec5988957060a)) (q (w 0x161c53d43f188e6 0xfc459884730976 0x61c35543f18516 0x1a941d88349067a) (w 0x1be459889cf12ae 0x147a19ec3050976 0x3134270890b0616 0x1b9c0f9804f1392))) (q (q (w 0xc1409a8c3f02da 0x273c59884430976 0xcf41e983f083e7 0xcf61458b3103e6) (w 0x24c21f8c5e900ed 0xcf619e864f0696 0xe2221c5d90f25 0x194419e421b8436)) (q (w 0x13862ed8792867b 0x171a10ec3470439 0x7cc1fc451f8c6a 0x1da0f9c3050976) (w 0x171e2ef85878c92 0x171c352c3990ec5 0x147e09b851e8dcf 0x1b9c03b81f3092d)))) (q (q (q (w 0x125a0f9c5c70516 0x204a373c6f90976 0x140c18286e71b1a 0xc2c1a480770fda) (w 0x24f428f88a903e6 0x256c425833d0516 0x4dc3c241f38b8e 0xcf62f385868517)) (q (w 0x4ae095813511d1 0x18fc327833d03e5 0x13c27084ae83e7 0x230219ec13502da) (w 0x742257cacf188a 0x1b3c60687891b3e 0x2dc1a481f30926 0x1e840ef884b05ca))) (q (q (w 0x138642583790aba 0x11b43f58d2713d1 0x140c295814d1202 0x3074474451f8fda) (w 0x147c266865f02de 0x77c2ae891300ae 0x25641a4830503e6 0x25644ad85e90616)) (q (w 0x5be1a384e10616 0x212c00e821f17f9 0x19244ac83051276 0x134c0968dd8899b) (w 0x9ce2498273187e 0x8c03b85df0999 0xc140f981df04e6 0x72139c3051196))))))) (q (q (q (q (q (q (w 0x8041828273043a 0x19241f8401d9276 0x7600e84cc8403 0x62e0d6818b0b71) (w 0x62a0d6c5a50071 0x62e0f4893b051a 0x200a10ec64f0039 0x228a139c8991332)) (q (w 0xa3624e83df1046 0x9cc14689611655 0x342c31787771426 0x266c44f42738926) (w 0x1634139428d9012 0xd641cb8225051a 0x221c16582738752 0x134c0b0847f00ae))) (q (q (w 0xc1431f890b0926 0x7cc49d802b043a 0x30fc46584a682c3 0xc14324807702c2) (w 0x9ca0b0c93b0056 0x15c16586591622 0x59c0b884d308fe 0x124c10e864f02c2)) (q (w 0x18fc49d830503e6 0x1fb42818d8c82c3 0x177c10ec8a91026 0x7a4165828d04e7) (w 0x7cc31f816103be 0x3ca0b0c93b0572 0x7cc24981610bc6 0x3ce18287930b0e)))) (q (q (q (w 0x3ca0b0c21d12b5 0xa3449a40f38c9e 0x16b407941df83e6 0xaec0c5827283d3) (w 0x7a4465892d0b3e 0x193c00e81df060a 0x256a00ec63f01e6 0x18fc327801d0bbe)) (q (w 0x7632885870cb2 0x12442458c1710f5 0x5be0b7893081e7 0x344c328862703bd) (w 0x193c0b0418b8ca2 0x7418580770692 0x1dc2ef863f0316 0x5ba0b0c01d0616))) (q (q (w 0x7432885c70c7e 0x244a0b0c64f02c2 0x534100818b8232 0x3120efc5c702c2) (w 0x3cc60b857f0a4e 0x24044d0859f0fe6 0xc2c0f98493029a 0xf0c02b847f0692)) (q (w 0xb941bd834706ee 0xc1400e81df12ae 0x193c2e381610572 0x342c01a8a2680af) (w 0x24f408082cb02de 0xc2c03b84930bce 0xd243f683c308fe 0xdec327894707be))))) (q (q (q (q (w 0x740ef895705ca 0x171c0b082b9060a 0x193c49881f300ae 0xe200ec6510b8e) (w 0x16ac01c403580fe 0x1fe1198a3c80af 0x316450859f1131 0x3ce28b850b0021)) (q (w 0xe8c1af82af0d99 0x5862378d65073a 0x1f2a0b7c5e71015 0xe0c5da41df9c96) (w 0xae439784a50412 0x7ce2ef82a883d3 0x200a0e4c0b10391 0x8766fe82018b3e))) (q (q (w 0x1d9c34b8a930401 0x80616780870c0e 0x804139c6471011 0x19044098039020a) (w 0x78e28d81e28403 0x10d440185210831 0x337c2108a930aca 0x3c46b98b530d12)) (q (w 0x1fd43ff880f01fa 0x30f404840f1900e 0x174c6c480f1100a 0x82467681e30c4a) (w 0x18dc6ef8629102e 0x1aec34b8039069e 0x1ce43ae89930ece 0x191c40486070eca)))) (q (q (q (w 0x204c0a682cf100e 0x2a4c5d3868881e3 0x2cdc076859f1006 0x1a5c3a080f10fa2) (w 0x181c40687670eba 0x202404383750c32 0xae416c82010c8e 0x201c30187ff0732)) (q (w 0x19044098039059e 0xb3c10e808681e3 0x204c01c80f104e6 0x9f2078c8150c82) (w 0x236c10a85710586 0x13e4445834306a6 0x7f4400813d08f6 0x180c07882f71032))) (q (q (w 0x190440982cf100e 0x3c615c88150fea 0x181a07ec5a10dfd 0xd72061c5330186) (w 0x23220f1cdfd01ea 0x27c436341fd98ea 0x227401182788403 0x9ce28d84f0843b)) (q (w 0x1c9a13cc64d094d 0x191c427428d8c8a 0x212a13cc3b104f2 0x179c38a42c38c82) (w 0x1bfc4258985059f 0xc162ce82e58762 0x1a141f4434789da 0xd3c1858017104e)))))) (q (q (q (q (q (w 0x1ce416a8d93064e 0x1d941ee86f30e0e 0x1cec30385bb0ece 0x1d6401c860f00ea) (w 0x16342d088450312 0x1c5c2ef85e5109e 0xc1447483470b3e 0x81413c876905ca)) (q (w 0x1c441dc8bd70762 0x81c37f42058756 0x81e39882c3040a 0x1cc213cc64d0ed1) (w 0x8c47442c38c92 0x8145988ceb0ea2 0xb9610383b50e62 0x10bc01186410f1d))) (q (q (w 0x1cc410384250852 0x37f42cf8c40860b 0x8145604347810e 0x1d5a1aec3050ea2) (w 0x12cc39d860300ce 0xed41d98711050e 0xd1c07e803886ef 0x23a4212842f0852)) (q (w 0x81c172875b0c82 0x1cc41028c730ed2 0x1cea07ec3050ea2 0x5546838b690c6e) (w 0x15942908377020a 0x1d9423486970e72 0x1c443038d110ece 0x1da432088e90756)))) (q (q (q (w 0x1c5c161872d18e6 0x1d6c076835d096e 0x1d44048801705ca 0x3f424784ef060a) (w 0x81410383b50e62 0x1d9c350873a802f 0x181c3ac863701de 0xe42c682091bfa)) (q (w 0xedc38885a10af2 0x23a444082050756 0x5c161872d0c82 0x5e39882e50eb6) (w 0x1d4400b88e31881 0x10bc2148205060a 0xe200bc207084a 0x1b7409d40fd8b5a))) (q (q (w 0x81e260882e8277 0x1b72161c553197d 0x360436e42e58906 0xc062fb8300860b) (w 0x2a3a1a3c3331069 0x14a40e5435d8b66 0xbce00e82f28397 0xb1a1bbc1e70ab5)) (q (w 0x85401c42c78566 0xdee2d08038842b 0xe21cbc5990071 0x22401c408d811a) (w 0x1ee03d80388113 0xe210cc2190071 0xbdc01c42ff85fe 0x8fe11f803885ef))))) (q (q (q (q (w 0xe2123c2470071 0xc1c01c4245848a 0x94e12b82528073 0x89212ac25704a9) (w 0x95c111422584ae 0x89e12b82268447 0xc4204bc257012d 0x95c04a430784ae)) (q (w 0x95e12b830e812b 0x234a146c0170519 0x5c393828d0b3a 0xa3631a8592802f) (w 0x2ce2187c5df002d 0x1554143431189e6 0xeae2f580168753 0x1c9a1d8c5e9002d))) (q (q (w 0xc3c47483b10b7e 0x86c16743b1840a 0xb3e00b85eb002e 0xece15c82f90f25) (w 0x153a1d8c3b10ea1 0x62410283b519d6 0x5c18788e9029a 0x3574327872c8313)) (q (w 0x16543ac863b0e76 0x62613c81890eb6 0x9d41f28255059d 0xc8c30d831f05d6) (w 0x27cc1da842f0bba 0xae42fb82fb0c76 0x18741db81890eae 0xeac4748595002e)))) (q (q (q (w 0x5c2ef81898762 0x8165c5882c802f 0x37946fe8d8b02a9 0x2b7a13ac075075a) (w 0x1904462427988ee 0xc3e2398a8c859f 0xc7e1ef811118b9 0x103427b844f0625)) (q (w 0x25dc382819f12c2 0x1a3c34686930d3a 0x2c3a0cfc3df02ae 0x97c40981050456) (w 0x1a5c35d8e4502aa 0x199437d84370e12 0xce40cf80f501da 0x11dc1da8959006e))) (q (q (w 0xae424786470b9a 0x157421a82090446 0x212c4a6857308fe 0x194446183df11ce) (w 0x1f2c4bd88a900ea 0x251c26289010992 0x14441e7830f1246 0x34642bc419f898e)) (q (w 0x28c05287ed033e 0xf3c22284490136 0x29606384c70a22 0x98c11a8027164d) (w 0x284c5128cf1159a 0x1c0c13b807507be 0x96c08880ae804f 0xb540c48209006e))))))))) (q (q (q (q (q (q (q (q (w 0xae4053867904f2 0xebc19987ed0d96 0xa7c32389590ed6 0x2acc1d08327062e) (w 0x34422982b3129a 0x19f4224809b0196 0x1e8415980270dda 0x1d44bd88a9014a)) (q (w 0x1f2c473857308fe 0xc3c49189470992 0x13144808511079e 0xdec26386511186) (w 0x37402480d8814b 0x2962c680a48093 0x93c13e817d002d 0x176471640a78496))) (q (q (w 0x91c38e810505de 0x23ca057c9770c02 0x304c63e40c78046 0x3054286817e8197) (w 0x5a065c5850196 0x1242068c12d024e 0x62206cc519079e 0x49e2ed84770602)) (q (w 0x7da096c2190785 0x5f60b6816b011a 0x2cc20bfcc351899 0x1904499419f87a6) (w 0x91e10c82d68447 0x49e1e18127179d 0x92e1a68c5f0311 0x5fa127c3c50901)))) (q (q (q (w 0x13c626417f88e6 0x17d42ca84730a82 0x98e0168ac084b7 0xb4a13cc2f9110d) (w 0xe44b481990436 0xbb41518254861f 0xa8e160813d1b0a 0x136a111c5eb0445)) (q (w 0x375c0c44313835a 0x7340e8817702f2 0x4cc094818882ef 0x20240828af28267) (w 0x22e441d877504f2 0x17dc31d89350c9e 0x17c1f68796862f 0x5ae0b5816d03ba))) (q (q (w 0x20240b581051739 0x39c48484cf1336 0x22e41848317113e 0x16a447b83130c9e) (w 0x18ec49a85951256 0x86c397416b8446 0x24c424984548447 0x327416f416b82d6)) (q (w 0x1ec1164313855e 0xda42e1862c80f7 0xa1c26b84aa845b 0x14645e3431787fe) (w 0x2c00b43239c2a 0xeaa005c0150022 0xd4a008c0350112 0x4a43414015842a))))) (q (q (q (q (w 0x9140a28098806b 0xd4400a408985ee 0x5ac48c401585ee 0x4a66b284208133) (w 0x2a10ac3f5070d 0x18dc57e434d8ef2 0xe1e01c824286a3 0x7c21d5c0b90015)) (q (w 0x1a5c6238c6d0872 0x1ce43ae89770ece 0x3c00b43ad8eca 0x1f02004c0130012) (w 0x8d46f4400f8132 0x8d615282548027 0x9f21d7c1e716e5 0x2c5416a43b18c2e))) (q (q (w 0x71e0e38536876f 0xf161a7821f14cd 0x17b40a786a90859 0x14c11a43dd90da) (w 0x224c00e87b280a7 0xc3609b830c846b 0x18243308a491b0d 0x20c1a643e585b2)) (q (w 0xcf41fc434d8ba2 0xcf625d89cf0c46 0xa1a1f6c14119a1 0xfc61ec8405147e) (w 0x2a202c0710da1 0x18dc0f9440d8a16 0x5c051807a8833 0x106203dc3d10016)))) (q (q (q (w 0xdec45844198bca 0x75c03d44258c6e 0x10b631b8d1c80f7 0x12dc06583c90e95) (w 0x121c5f240cb8012 0x273406584110332 0x167c4fc84a90ae2 0x18dc23985fb096e)) (q (w 0x8645d140cb8012 0xbdc15c868305a6 0xfd61fa8cf48793 0x240a208c5e10fcd) (w 0x340c676442f8c6e 0x1bec32a86af0026 0x16ec01283c70dee 0x1aec0aa83f101c2))) (q (q (w 0x30c43b384690d2e 0x181c2b989491bfa 0x23ac043807506ea 0x17ec24986370552) (w 0x10941a8847308fe 0x32a009c5e5085e 0x17941a8801307de 0x15bc31583b08027)) (q (w 0x7fc02a80b71c2a 0x11cc2fd84b303a2 0x17441e840b78012 0x85405b40cb83ae) (w 0x5c66181410966 0x11cc2fd81d70196 0x2de00484850ad6 0x4e21685df0025)))))) (q (q (q (q (q (w 0x2b041dc85bb03e5 0x12d421285e51092 0x17ec00988af07b2 0x2124190841306a2) (w 0x2f1a009c3510026 0x12ec65540cb9c2a 0x17940f9414188e6 0x13bc065808683e7)) (q (w 0x1d9439c85650bca 0xd4424984190c0e 0x4c2a585510a42 0x4c2a2842d084a) (w 0x70407281748027 0xeac06d41758386 0x58a0e0c1d70ef2 0x37820e1c5b50d46))) (q (q (w 0x50c05c8a9d0aa6 0x10820ffc00903ae 0x856292846902c2 0xdd657084950d15) (w 0x1bc432e87390415 0x17c0e0420b8dda 0xeae6fa81570f42 0x1df414c86a702e9)) (q (w 0x9a42e1837509be 0x11942e089a882eb 0x1d1c5d542698a5e 0xdec49e42998e7a) (w 0x329425943758bde 0x1e3c5f583f31c82 0x17fc4808a2916da 0xf1e1cb89468763)))) (q (q (q (w 0x1ee38c81ff00f5 0x1e84720846d180d 0xa6c2ab43f19202 0x10662cf8b128827) (w 0x159c39989931b11 0xdd2212c4650a5e 0x1bd4378442d8c82 0x1634589442f834e)) (q (w 0x2db41e78b128873 0xcc40da81a6888b 0x113e2778bcc836b 0xe0c13e82bf05d9) (w 0x113c58242bf8012 0x10b621683750bd6 0x62454c80ab1279 0x3bc34480370086))) (q (q (w 0x19740348a9302ae 0x1d44738493144a 0x1a62a98c548087 0x11943858bf30985) (w 0x130a0c4c6fd0a0e 0x107423489a90826 0xe6c6b4441d86d6 0x8f21cdc36b17aa)) (q (w 0x1df435d86a70082 0x18c432b80418d62 0xe6c15584130d86 0x1d44a6893d041e) (w 0xca4197836b1202 0x251c2c6895b15b2 0x62420f84dd0c6e 0x2b641978329083a))))) (q (q (q (q (w 0x256c23f88e7129a 0x17ac4ac85210c6e 0xfc211ec42d1202 0x2db40a9c00902a6) (w 0x14843f6823d1026 0x106427785eb12b2 0x113e2f58b6a847b 0x18c432b820f0081)) (q (w 0xaac209893d0d86 0x107c26e839b0b1a 0xcbc194841d0312 0x256c2998ad906d6) (w 0x239c4a685eb089e 0xfbc480807508fe 0x1062168947047a 0xfc45f581530015))) (q (q (w 0xec20a9c3ef1452 0x14bc37e8435087a 0x256c0a985250abe 0xfbc02088130c6e) (w 0x25342778947047a 0x2564239847f11ce 0x2fda020c7ed0bd6 0x54e0c4872b087a)) (q (w 0x6263798697011d 0x1c4c3be810d020e 0x9a40a984dd166a 0x1d456c836b0652) (w 0x196c113829082a7 0x11245bb8069068a 0x2db40eb83d10146 0xfc40a988130aa6)))) (q (q (q (w 0x13bc290863712b6 0x256423f88e7129a 0x10b448087ed0bd6 0x54a107c0090082) (w 0x13c04a41538a66 0x2ac06081c108c6 0x245148e2b0196 0x13bc1f8804f9626)) (q (w 0x204c3f68959029a 0x83c227895b02a6 0x239c23f80411202 0x30621685eb129a) (w 0x55c163804f0f41 0x10f41f187090d2e 0x14942af852f0dfa 0x256c0a988130182))) (q (q (w 0x240403a820f089e 0x239c4a6842d09de 0x11fc0a685eb12b2 0x10620c80410fda) (w 0x1d436b858d1279 0xfa2027cbbd1202 0x18dc378895b0532 0x1d40ab86950d2e)) (q (w 0x1064473894d1202 0xcc407b804f128e 0x13bc020850109ea 0x51c2f58959085a) (w 0x244c23982168083 0x17c402084ef0926 0x13bc5e689148083 0x17c42f580410c82))))))) (q (q (q (q (q (q (w 0x2aca027c1d30083 0xa8a060c83d0d22 0x362fa8595001a 0x11e42a683f51471) (w 0x1aca065c00903ae 0x74e49881538c8e 0x256a020c04f0082 0x10436d404f8c7a)) (q (w 0x1043b1420f8c82 0x341c59981548083 0x1e847208770842f 0x10435942279202) (w 0x150c2734041841e 0x1ac4ed420f8a7e 0x1434005423d8782 0x11b453942918a32))) (q (q (w 0xa8e48087a11c82 0x256a163cbe90f1d 0x25342178345889e 0x3dc461833111ce) (w 0x1eb21cdc7cb0fda 0xb241ce85651cb2 0x1a5c4ec86f10e7a 0xec6198868f0d2a)) (q (w 0xe741d1835f0409 0x264c36c86eb0592 0x67434d869f0d3a 0xec035868901ca) (w 0x10cc1d8815102ae 0xd1407b8a710662 0x239c4a680410926 0x169c3f6839b1186)))) (q (q (q (w 0xee48089310f96 0x158414a84690251 0x2cd41ce8a2b0ad2 0x264c378873d140a) (w 0x1a3434a869712fa 0x11a42b4406b86ca 0x2ccc3788b690e72 0xd94656839d146e)) (q (w 0x11a46f18e2a81cb 0x15a42b087a10a4a 0x239c4a688510aca 0x44c2e541298012) (w 0x28ac5838a051716 0x1ccc37986711326 0xcbc19481290e7a 0xeac07d80ef01ca))) (q (q (w 0x17ac4ac851b1452 0x1044a9881300d6 0x230c1a288e7129a 0x28a41d5419d9262) (w 0x1044c1806b1026 0x256407f88e7129a 0x17a44ac8dbd0bd2 0x24c4461819d1226)) (q (w 0x28a403d419d9202 0xa6c083840480f7 0x1a5c1d0815102ae 0xcbc19d873d0de6) (w 0x2b641b5853319d2 0x204c03d86b2820f 0x239c02082a3020e 0x11420442059202))))) (q (q (q (q (w 0x1cdc34b8703198e 0x3904428846d0e7a 0x124c0dc807b0f42 0x116454890111ce) (w 0x1014363845d02a9 0x1bcc34b8a170536 0xcbc194833b0e7a 0x2b641b5853319d2)) (q (w 0x146c372804480f7 0x3bc03d88130d66 0x2534020820501f6 0x240449888c311ce) (w 0x1161a2819d1152 0x28c4e883b90891 0x704275878f00be 0x204c0a18a9f03fe))) (q (q (w 0x256431b895b020e 0x135c07f85e90546 0x239c02080451226 0x180c48089311186) (w 0x169c01d819d1152 0x1d8a01dc4190f96 0x17ac4ad89590762 0x240403a8157089e)) (q (w 0xec473894d0082 0x10643e580f71262 0x169c46140458fda 0x119410a895a80f7) (w 0x1cf44ac85690c6e 0x1a5434b85eb0de2 0x240403a80d502ae 0x3fe473894d0082)))) (q (q (q (w 0x17ac4ac851b1779 0x1ec20c80fe820f 0x3fe01d89310f96 0x4a20cec96319d1) (w 0xcbc19486f10e72 0x1ac0728a8b011e 0x1ae48088e7129a 0x15942b485610429)) (q (w 0x1c6402186ed0e6e 0x146c4ad806b1152 0x239c4a680410c6e 0x2a021c1b91202) (w 0x10c359406b8646 0x1cf408681888087 0x204c1a28ce9033a 0x10448080750086))) (q (q (w 0x1ec08388e7129a 0x11407f80fb01de 0xee01d89310f96 0x7fc020ca9f0015) (w 0xec0a340438c06 0x176c0298cba8077 0x9f2022c05519ea 0x241bc40538012)) (q (w 0x396004840a811f 0xd0a077c0090709 0x241da40fb8012 0x41e004842881ff) (w 0x1d2a094c0090d01 0x2432d42058012 0x9f60048382842b 0x222214ac0091181)))))) (q (q (q (q (q (w 0x2471542a38012 0xc8e00488d48593 0x18d2074c00901d1 0x241bb43438012) (w 0x6ce00481b2868b 0xa321bbc009119d 0x2413f428d8012 0xde600484ae84ff)) (q (w 0x7a2179c00905e5 0x240bb41e98012 0x92e004824a82ef 0xea004c009014d) (w 0x74201dc6b30c8e 0x329c4ad40a7808a 0x17ac4ac863706ea 0x251c03d87ed0662))) (q (q (w 0x10cc222881283a3 0x18dc079895b0912 0x348423987ed00f6 0x1acc249803b029a) (w 0x124c0a68d21193e 0x2aec301813708e6 0x744454803b13ae 0x54c21c81471262)) (q (w 0x334c35940f38832 0x278423d834482a7 0x3cc0a9803a83a3 0x50c053403b828e) (w 0x8bc5c58260814f 0x83c288800a81e7 0x4d464f41478a86 0x19041f54107820e)))) (q (q (q (w 0x14a01dc03b0b3a 0x294638415382f2 0x10842d88988814b 0x54a107ce1911ae) (w 0x365c474840f0166 0x54e05c8a9d181a 0x2eda117c0e71225 0x38dc0ab8d071c6a)) (q (w 0x23b408580f70a56 0x24044a688e71b7a 0x1acc01d89230f96 0x1de446c8e2e81ef) (w 0x75c04281c101ba 0x24041ef837b044e 0x14ac3a78dfb1246 0x2164ac8dbd1246))) (q (q (w 0xcc602f81c11c81 0xec26a85eb0109 0x1f2c49880f70fda 0xa7c0564085928e) (w 0x1bf426e81bd037e 0x239c46b81971a3e 0x83a056c52d129a 0x19dc0568c611a3e)) (q (w 0x1c413386a70e66 0x2f0c4c3872512ee 0x38c44b7896d1c32 0x21440981110a5a) (w 0x2534473894707be 0x24c401d89011246 0x352042c4390f96 0x11a439584210b62))))) (q (q (q (q (w 0x20cc0c48724815b 0x25ac50e810b015a 0xf7c36e852b1c32 0x3dc6de80750396) (w 0x239c4ac82c5128e 0x240403d8923129a 0x21449887cb0076 0x2b61e98810810b)) (q (w 0x17ac6d185eb0109 0x3de1c48c84810b 0x2912042c4190109 0x59a085cab30d22) (w 0x62604688770fa6 0x5da0cbc01102cd 0x14ac0da408f811e 0x6f63918c18836b))) (q (q (w 0x1e84164808d159d 0x146c1b2852b037a 0x1fb40ea89590e9e 0x266c4098901036a) (w 0x256c03d803b1246 0xab411d41bd810a 0x19c46b383a1140a 0x306439e87330de6)) (q (w 0xe4c00881c10f42 0xc9c19783291536 0x4841b2852b037a 0x25643a7851b1b4a) (w 0x24040da87ed03aa 0x248c4cd8813129a 0x2144ad807b0076 0x59c2c680648023)))) (q (q (q (w 0x13460c412183aa 0x95c4a381210f42 0x6d43f680111a86 0x36944cd81051026) (w 0x14ac1cc80851202 0x1ec1b282d91246 0xec4ac874f12b6 0xaf2008c5eb0832)) (q (w 0x2340b3404d8a56 0x1ccc60c87a103ba 0x24044ad852b1ace 0x204c0978397128e) (w 0x248c4ad807b0866 0x4445482ff0076 0x1c640cb408d810a 0x48617f812f03aa))) (q (q (w 0x30643d081e70311 0x256419387330a36 0x204c3b08ad919b2 0x1ec07389130242) (w 0x248c480895b0a56 0x4445482ff0076 0x23604687ed010a 0x486039846d184d)) (q (w 0xec4918bef1201 0x8a4210418992b6 0x1ccc0b08e590d0a 0x26dc55941978dd2) (w 0x8a40f041b59832 0x264c2958e590d0a 0xf6c51341bd832e 0x5843aa852b0542)))))))) (q (q (q (q (q (q (w 0x1cf437989771326 0x25340cb8189037a 0x1ec480808d11ce 0x58601d892312b6) (w 0xb1a041c0831bd5 0x28320c4c1af0ef2 0x146c16441978712 0x2c40bc89c2837b)) (q (w 0x284474827d00a6 0x20c0cb8189013a 0x4bc07389130e32 0x6d440987a10f02) (w 0x256c295808515b2 0x248c48080111152 0x1ec046855d0076 0x386a0c4c1610fda))) (q (q (w 0x1cc2368c190566 0xc8c0db87a10136 0xacc261409b83aa 0xfdc07f41bf88da) (w 0x123c68c847708ea 0x284004858d07ae 0x175c43b81b1036e 0x204c0df87a103ce)) (q (w 0x256c29586010136 0x23448080111152 0x1d3c28d8923064e 0x1ec0c4833312b2) (w 0x2140b087ed0076 0x6f404181968013 0x146c09781d51536 0x285459a409b8e9e)))) (q (q (q (w 0x33c623872b1066 0xdac66c82690e66 0x4843d0809b1026 0x256436e8009128e) (w 0x1fb40c483270666 0x239c480808d02c2 0x1ec2ae8085129a 0xec491895b0a56)) (q (w 0x113c20c80111152 0x4628189b48013 0x1fa004c00903a5 0x106c2b2403b87be) (w 0x13fc2348a1a80f7 0x9e01386ec80ff 0x2502042c6410011 0x22046c9050b3e))) (q (q (w 0x2604285eb1782 0x2163dd859f0f85 0x1bd2004c5e50011 0x252204dc2d90c12) (w 0x192445f40cf884e 0x58c4aa89510d46 0xc0c21b40ff8b6a 0x11b42c4412f829e)) (q (w 0x25740098924829f 0x231c00988b682c3 0x1ce4038814e8313 0xf433040718eca) (w 0x1d043b386970d96 0x24ca01ec6070eba 0x874455414f929e 0x6de2c188c4832f))))) (q (q (q (q (w 0x1a145e5820d0e19 0xb0441241bd9cb2 0x187a0e0c603027a 0x11a427f8407087e) (w 0x78628b840c83a7 0x33c49b8ccd1219 0x4c48d420d91f6 0x1b142b2420f9282)) (q (w 0x8ee13e8884843b 0x80212bc5531c05 0x1bc44c420188de 0x4ec0b142679166) (w 0x23d436e88f2853f 0x4ee09d891e8543 0x18b2156c3510c19 0x23ca160c5c306e2))) (q (q (w 0x31c47a42c59092 0x23d40098904818f 0x1fc400987e2858f 0xbfe1a889168593) (w 0x5a181c4ff0f05 0x8142a982c310ba 0x123428581e1079a 0x81623984b7177a)) (q (w 0xb0e25d847306e5 0xc8e1a88547122d 0x130409882070081 0x226c2cd88b48083) (w 0x184c1248394840f 0x37bc31282ef05da 0x8164df820485db 0x202a194c3f30b2d)))) (q (q (q (w 0x2c7a197c8030b3e 0x2a199cc211c4a 0x5a1a2c3930bae 0x28404e827d0392) (w 0x27638c817b035e 0x38541518d19156d 0x27604e82910ab2 0x2863ec8d7b0fd1)) (q (w 0x165c1978533143d 0xd94119866d07b2 0x12ec23f80c5041a 0x2403b89cf03c2) (w 0x6f40d183e8818b 0x11bc0e1868502f7 0x11a437989930e72 0x34443b3875d0eca))) (q (q (w 0x1edc05080c50c0e 0x13bc6698493029a 0x1dc4e781e10896 0x188c16a40a18012) (w 0xb2c67d8c9f0b9e 0x11cc25d847f0142 0x4c03b89cf03c2 0x39f451740c58012)) (q (w 0x1ff403481dd0172 0x374c674878b13da 0x181c3b287070e72 0xdec06288b3118e) (w 0x167c00e85730b1a 0x13bc669819f0282 0xee403b89cf03c2 0x31600480131662)))))) (q (q (q (q (q (w 0xe41878821020d 0x11cc25d859f0436 0x24aa083c009033e 0x22e444f89351af6) (w 0x4c421858d018a 0x1dc4e781e1020e 0x5a062c009003a 0x17fc1df83f31106)) (q (w 0x180c09b8278835f 0x2400980c5026f 0xc9c5e782d4818b 0x8cc2398a090012) (w 0x327c2e788c3128e 0x19044ad812b1152 0x41c2cf801d0c6e 0x67c4e781e1035e))) (q (q (w 0x41e00484bb08e6 0x2418485f50679 0x327c30181068393 0x78406281c90256) (w 0x12ec23989cf033e 0x33a062c00900ee 0x65c6bd81078b1a 0x742c1824305f2)) (q (w 0x1dc011838708fe 0x8c29e8009018a 0x83600480c500ee 0x86e004834f1931) (w 0xdec2cf839f1081 0x1adc02f81e88487 0x204c0ee8d6702ce 0x1f4c17c804d06d6)))) (q (q (q (w 0x251c09087a110ce 0x136004852b0b1a 0x90c45483b3064e 0xdec2cf88410c82) (w 0x19046de405f8012 0x18e202fc97500be 0x22a405f88131336 0x2a941bb82f30436)) (q (w 0x144c32183331316 0x25d402f80990992 0x1904461405f8012 0x1dc062820d00be) (w 0x252202fc009003a 0x14c0eb8345049a 0xaec3d18b45002e 0x7b4104821f0442))) (q (q (w 0xb5c3c9890b0886 0xc9c2b586f30d76 0x181c4f187ef0ece 0x20541bd830705c6) (w 0x181416c83e706ca 0x1f341cc895111d6 0x240c0b0892500be 0x1aa05fc0090b3e)) (q (w 0x1ae2c681ff0196 0x6f434486ad0425 0x1ac3f78b370e3e 0x3c43d1815501c2) (w 0x1bcc34b86bb0e72 0x1d9c3b2887d00e2 0xf2430380751bfa 0x22ac2c686031292))))) (q (q (q (q (w 0x25444758573017e 0x58402f87cd0732 0x167c481892508e6 0x22c48140bf8012) (w 0x16342cf8493019e 0xb44083408b817e 0x2fc249805f0f9a 0x370a062c59f1206)) (q (w 0x2415c89b10dc6 0x16ec6c982748197 0x205406582f700ea 0xeb434b87070e72) (w 0xf7c30387670eca 0x3140cb858d019e 0x11fc2b9859f1206 0x17c3e6895111d6))) (q (q (w 0x22c4ae80bf0926 0x2d3430a408b8012 0x1a5c51580eb05c2 0x278c3b386f30ce2) (w 0xf205fc3650c0e 0xcac59b8dfd01da 0x66c4a483c91716 0x180c1b58a17109a)) (q (w 0x1bcc34b89930b1a 0x1d9c3ae88ab107e 0x1fbc4818607017e 0x24940b08a110642) (w 0x254447587cd08fe 0x22c499839900be 0x171466b40c58012 0x32e02f87cd018a)))) (q (q (q (w 0x32c4ae808b0ac5 0x32e17b82228117 0x314249808b032e 0x94097408b8012) (w 0x9dc6fe83df02aa 0x1c1c3b3869700ea 0xbc4075c6070eca 0x124c2c680cf0116)) (q (w 0x1f3423f8573018a 0x40a045c8eb00be 0x19d416a85cf00e2 0x23144a888eb05c6) (w 0x3cc119867108e6 0xa04104875d1326 0x1aec03a8d53168a 0x99400486070ece))) (q (w 0x1f342cf890313ce 0x17c0b089250116 0x1b8c5d1407186f6 0x180c15c828d05ea) (w 0x231449280711156 0x38c0090116 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,207993875794555023565875363844),(3,819742003801809029),(4,53),(5,14631420108),(6,9187446923794593243177),(7,123159664394264),(8,4612122919274128392221),(9,17114521721),(10,1139511322648936488),(11,9798992004),(13,153933305790469),(14,12953264180),(15,1589821251701121029),(16,84634842762101855451463685),(17,139102516093015),(19,53337362666673230615353401468113985561),(20,8449478081654073696308),(26,74356022284786945731223604),(28,101715093651496),(29,255041945181172799619887079432),(30,20106723626700437163576500530079481860),(31,118209782169747),(32,9076766470348660269209),(33,534855084261184393301579710609),(34,38219808106123012211099813100884451369),(35,139101643276352),(36,87970662154375),(38,2765604133675090775905312147333487063172874281),(39,136354542370936),(41,12483674284),(42,126457260597391),(43,2039848),(44,9076694405056833142919),(45,140202968072382),(47,125908376821884),(48,3800452665380647936007),(50,76472970765273749857050711),(51,38387859362247612328812569),(52,8449613206687674048671),(53,567041525614722248163667976337),(54,828749752879423623),(55,106115153993800),(56,9298190454570592706646),(59,138548733771828),(61,58488547095799759462919609156178034716),(62,74960817123383302285303928),(63,4612122909927340032008),(65,9150274191577006022776),(66,83569595187224),(67,8412152194057900466201),(68,968374534258720808),(69,9298190454570592706625),(70,139646433263688),(71,4503172828855548908593704898429048),(72,1139528917520515229),(73,76170222711481077169332276),(74,7379382251952721133609),(75,900803498022608937),(76,123159664861280),(77,8701468188776658315394179276152852),(78,2832506376084213563665117738055216659877249169),(79,9187478466036428816584),(80,2564878376060960833524475815034623685948874793),(82,1031448024021835896),(83,4665503919204469264050270221099049),(85,1031445275377049733),(86,1130529415048634501),(87,124830114099735459160317992),(89,855784546259574919),(90,65893984215284271065137287),(91,42373787587153794746062845087786868788),(95,2576165633192496947563574451216409),(96,2398346968101550194705),(97,38387859362265205253349407),(99,9335016381576574042184),(101,125906362728488),(102,53171655395067583412431608611286155295),(104,87421443301508),(105,57127648642045178941653128),(106,29319919527911915526496276),(108,1031443076219510941),(111,7822320315490957926536),(113,8032705751221024314995693410861085),(114,103915527053364),(115,712789),(116,69823915677937673894011027),(117,2454426607916300511811306757890073),(119,140200551833772),(120,55314185976978668372869145),(121,115463336817702502918332424),(123,68009715129624356646543510),(124,9408965512752537133215),(125,139100905914420),(126,1646632),(127,1720514703954632790),(128,77078171616918100075544628),(133,2398346968101550211089),(138,41209942242894065477437570340572766281),(140,1121512867729408024),(141,7932928701997742432391),(142,1720444882952609847),(144,31133418946813199529615377),(145,455610297135048691024593666064),(146,1585320400450560031),(147,5050854845788916636192962673311796),(148,828760199649271860),(149,9150553418602596302968),(150,824242853374230568),(153,824242854582845560),(155,1144032515134267444),(157,117656066662507),(160,118211795853465),(163,8449622218285310992597),(165,7969952807727420973108),(167,1008874494372872279),(169,41210266798592877144161911945387188344),(172,1012754948353606347544638758937),(173,572010485164548127),(175,38386973832963681350393873),(177,7181353014),(180,968384431541919879),(181,123155570753623),(183,125354929791006),(185,138555176222816),(186,1728750012462785400515650242660890895220494952491670298652),(187,4503165401215313196312055503683704),(189,263426902535312881537689075282192319652310701941530653),(190,4543794599350173914218779511013416),(191,609136020532996767301737037958),(192,176480139878479),(193,4611978777144930140165),(195,995397782834741403),(196,864760405808562240),(197,954863734370238488),(199,2398355975300804935697),(200,1860056469454905366),(204,12013690932),(206,38386973855462985776152584),(207,1031442526463271045),(209,14905446628856040898589),(210,547235391754325852236236857479),(211,1441221704109490231),(213,46525130010744942251767835077227503641),(214,16711983144),(215,69823436044574059863941252),(217,66498041382292556925345937),(218,29319919442339125835145233),(219,7896071222853985009728),(222,1002837821979234539649605582877),(223,38386973769913285627600913),(224,7932969247590541787283),(225,1720444883825246273),(226,1004390137809961096),(227,1031422182813835316),(228,1139547609352544409),(229,436896997912944648),(231,563003285842878534),(232,40878426359450087089496431792110092433),(233,940933566386220318443000348732),(239,136354743910424),(240,139103053717710),(241,20106723552424035064771149813984239641),(246,11806488200064608313361),(247,846825948168123464490605592598),(248,6937277362911205783907758458003481),(249,16912424984),(253,2576128490155799620174094440783916),(254,109959283499049),(256,3568500369119495732698076815473187578810982425),(257,1031448573777059892),(258,1139528917520556191),(259,792345705295452409891708895273),(261,794789545334485120562950823961),(263,1026889992394014806),(264,7859218300090709098629),(266,1139531663682142365),(267,983009018693486864887382687748),(268,90718635196456),(269,139104999874717),(270,12987476218922887028830),(271,125905692565556),(272,125905155432500),(273,1031425482018947112),(274,1026915284114505769),(275,614078711089732126324959002649),(276,1585320400987480137),(278,1720444883556638767),(279,136353669906519),(280,99135496259598196402364441),(282,819690320177823768),(284,108209708004933900502892550),(285,7932924208294994952351),(286,3579051196402100281349),(287,100617059360808),(288,116561655931021),(290,100616522227752),(291,846777893941313576),(293,40878142403239150834437712643332538488),(295,9187446939737511731252),(296,14352044306644888641580),(297,1035927981531652137),(298,1035923583015108649),(299,64987400612104734696980625),(300,138555109081189),(301,616559429491437895252769423497),(305,972895731307323525),(306,138546787385408),(307,900786450759942198),(308,4685936918815461417022),(309,307041168527758110209454997532),(311,14362320982),(313,1139532215585316948),(317,168797668231353639991157475904853425307652),(318,105015642783903),(319,7637789810615183966353),(322,1265580220942393389),(323,9408839394920943370390),(324,1771072099553237975048),(325,9076766458802043297844),(328,121510330744989),(330,9408623198495705374772),(331,1396146124343336982),(332,237501424607311),(335,68177841971254),(336,963886881912619080),(340,138546787024920),(342,1139528367697019001),(344,136353804877910),(348,12282388532),(350,31133308234815862762618940),(351,74355727132373220223869078),(352,115457101804704689570971695),(353,8523395679382884524182),(354,9335065929424113926216),(355,900789202827526216),(356,702630819223224348),(357,139649050722388),(358,103916265316404),(359,136902083575872),(361,101167016476724),(362,103366039732276),(363,103366442385460),(365,136354744418390),(366,139103522725975),(369,21103948867120188807617410311779491865),(370,1585320401457307733),(372,855785096552431766),(374,345768926617057690994241821697799831601287),(378,106115288719412),(379,101717106917416),(380,101717107744820),(381,136901614297140),(382,4575283477618826264620),(383,116556689252436),(384,9187451426844129304711),(385,123315045764145496264917058),(386,436896998315253785),(387,9150449853405433364521),(388,136901614051380),(389,139101174472756),(390,9076766462650870865972),(392,1585335794821455903),(393,1000349247404609903721594560550),(395,347129224992735438205502181885393776066694),(397,139102448779348),(399,15237474523479363805209),(401,117661972283513),(402,76471568700152851159310493),(404,8523368657784717697177),(408,614084153322131401784275705865),(411,136903560691836),(413,4685968444013859799102),(414,76473634857100590621859892),(415,1139537157682937943),(416,102815344336948),(417,1031430430359216180),(418,64382900799802073435840657),(419,828760196360183869),(420,106115556941876),(421,123159530381408),(422,65892360843259539761537157),(423,139100905775156),(424,17114497145),(425,846777897297674292),(426,194072325898302),(430,32946918338680239438708780),(435,116558434082840),(439,1720444883153936415),(444,77074924674694859090624564),(445,1876008),(446,1139536058171293783),(447,1148524020133707828),(448,125352446558295),(453,1135012671898640540),(455,7969709596305985249413),(456,119687567144357779625852969),(457,8080633274370245255325),(466,9408956492909435781240),(467,138551418126456),(468,9408807868623033196694),(471,8117490733720444018833),(473,103366375186484),(475,66497856856305024539598900),(478,2398324448454548594696),(479,8523368657784918974599),(481,100616321048628),(482,9335083920729994043444),(483,136347495743528),(485,138552828133500),(490,954875284611965060),(491,1026932878649892996),(494,49183464248426962298819205536252354581),(496,21103644608692608973194863281422131204),(498,122414069795498687861932036),(499,572010482681241625),(502,74357129229057803783757959),(504,41210530531823794999465498281520119833),(508,65289927318511757613383732),(509,1035945575865450695),(510,9076626847212521046068),(511,1035941177416278150),(512,7933045821429597528223),(514,1480779323962796200058800211902473),(520,125354795540508),(523,106115154288692),(528,15053020595190753755202),(530,572013784035090505),(533,1135030266232430748),(535,172881056634355380324332343279085395582996),(536,2693517402824985853969),(544,126034501605920164077404172),(550,139098421985304),(555,2150098845719558013830939430526982),(556,4259921471595618310082185879825943910806831148),(557,83571004596248),(559,7932924208295196221575),(563,120411020501149),(567,1441221704109383721),(568,262472305868950137102397882384),(570,117112150016204),(574,1121500773102043188),(576,136901479923764),(578,1148538315798208669),(587,136353669947512),(588,65967969625543085155113219779864010777),(589,125358553890840),(593,16644735101),(594,101167016550452),(598,4990007617582793082260205609492505),(600,138552693170260),(606,31133418915280304348643359),(607,15089999660526313381934),(613,103366442541108),(616,977365239832674376),(620,139654621462654),(621,136904500314208),(625,15302557821),(626,125356540403766),(628,1585335794821480477),(644,980554900497293909560847351874),(647,125357211492416),(657,68916741670855888661446813),(670,139102583242838),(676,103365100068916),(688,12987079838376689000521),(693,968361341596360756),(698,84633957858870501090467860),(702,7748613367485390272491651124600837),(704,138003474981060),(705,9335016377178527531072),(709,1121517267924459716),(711,136353670168600),(712,138551350698048),(713,9076667383459068690484),(727,1117019166727536681),(731,4685864843627626627097),(733,4464440867097980248089),(734,1747456585514975276),(735,136903627808964),(746,172881056634404904272801227475779668123673),(747,7859236316688711655569),(761,8377249239881553192331087629180993),(764,1139516820879081524),(772,1491011),(773,1261038134314082312),(780,1139536611752910900),(784,139105066745908),(793,4464548955138304450577),(805,116560447348790),(814,3449113),(817,15089828501747556081668),(818,1842008532686258180),(819,851250152923914278),(820,1878051627853185044),(821,188574767759422),(822,463909248687333417),(823,188570405363750),(824,3547447),(825,154485075001366),(829,67962582286406772106685809587392741382),(831,3481873),(833,9076662876560906436660),(834,1585336894333083677),(835,125354527137816),(837,262470492037476332793191841836),(842,3514649),(843,3547417),(844,3350811),(850,16980123768),(851,3547423),(853,968358592548855860),(861,3547433),(862,3481897),(864,1002816059322052934992117514246),(867,1783483730447679532),(868,31132533327431984753090580),(874,11252991316006586122306),(878,8322211925),(881,1031425481684066356),(889,3547457),(890,71282427402458384919758670520064876564),(894,2515281262251981731506388558430236),(897,3449161),(898,3481929),(899,3514697),(902,14942340130748496445506),(903,14610298737421724516418),(905,4685896367174139985942),(908,959367336615452819),(909,564565947324812473158914457652),(911,1441187617906696221),(916,2951807851951399550984),(924,3514721),(927,1585320401255981085),(928,3383655),(929,8449572640197643255860),(930,3481959),(935,1139547059529613432),(949,11806479192864413949969),(951,3416445),(953,572004985794428959),(960,725163654659670032),(967,1117012568181407864),(969,103366442500148),(975,1139511321576022068),(981,572004985794191385),(984,983009019209995691254937231378),(987,548888),(996,1585320400853246025),(1006,58488567378209363114513462012817031212),(1020,9150598491986426708088),(1038,732916119748294632478486085668),(1039,16643711061),(1041,572008833883758614),(1042,74356059178275094828253334),(1044,1121518367436087446),(1052,4685968447312595968073),(1059,15302557817),(1064,1585320401322975249),(1065,17614096571487847502513097820594167829),(1066,824242854582845526),(1075,1031424930250530868),(1084,8301967182756440096913),(1086,113945944449108413187104799),(1091,9372053976120137269300),(1095,968384431474811025),(1096,8523220017003157962804),(1098,9408807852129016660127),(1099,138553766936697),(1112,16913301625),(1125,103366442246196),(1134,693320777726945318909342064648),(1136,9408695262138332397718),(1138,136352394887288),(1140,1116972980930379896),(1143,9076811514592278274198),(1144,136353803845717),(1151,1441221704109482013),(1160,1139511871801630772),(1166,1139527816062410804),(1168,1139511871331786804),(1180,4611978777144930369544),(1185,571992890830938134),(1186,16979329088),(1193,4685909894467978453023),(1199,1441187618913443871),(1202,65289853518031261231677492),(1204,1026939476592099475),(1205,3468379737509561810952),(1206,3579060201952221798408),(1208,1860043275650916393),(1209,423386195674996755),(1210,14362280022),(1212,1139511872741154868),(1213,3800421132487614603289),(1214,3383607),(1215,3579091739246523285552),(1216,1860043275114045481),(1221,138003475005653),(1222,7859029134062751211572),(1223,9408839395470833500310),(1225,3383679),(1229,69824827285535),(1232,977347095474798616),(1235,572010485298987070),(1237,1720444882952658999),(1238,64987179143083960426365063),(1241,1720444884026351671),(1246,2398355975300804952081),(1255,120960709206169),(1257,1139529467276443805),(1265,66524816064572),(1266,950360688727212182),(1272,119996218156275477900419097),(1274,292768064666525734),(1276,118211795820677),(1277,136903559987286),(1278,1139536064413335652),(1280,136903425769556),(1281,1121498015665127448),(1282,1396185707835744294),(1284,571992890830938150),(1285,2629929),(1288,123709488275613),(1289,3449175),(1291,1441221704109391903),(1293,3579082725450735730696),(1297,1139527817807560893),(1298,3449129),(1300,1139531116677685405),(1301,1441221704109449264),(1302,572010484359241759),(1303,5152281742740121736583994464714894),(1307,3579091739246523301948),(1312,1787965337157812228),(1319,3579082725450735714312),(1324,139654687867004),(1330,2951807853050911178760),(1332,116561118437440),(1333,136353670496320),(1339,1589797059492626440),(1340,2287643984011888607240),(1341,8412688192243150422148),(1342,4685909874125201203225),(1345,1585335794821341257),(1346,38387195094807876034961416),(1347,5571380628855558709256),(1349,1261038134985170951),(1353,1261048030589820950),(1355,117112082825309),(1358,779210707002597518),(1359,9076784491345179041942),(1367,29319845655362830996938769),(1369,1441187618913329169),(1370,136903425753172),(1375,139654687866976),(1378,1720444882482896927),(1380,38385793097212930845515784),(1383,788217906391556232),(1385,963857191877664901),(1386,8523409190731657134287),(1388,572010483352567839),(1389,9150553435095270719608),(1399,8523224525002509770911),(1400,196825936879654),(1403,9076811516241478590614),(1406,16913170553),(1409,136352931709030),(1411,1396185707835744278),(1414,8523251547150365376687),(1421,999912930018582673),(1425,11806335077677747380245),(1426,9298194926832661831741),(1431,1720444882482872351),(1432,118211795779737),(1433,14647012062339038109700),(1434,1720444883154198590),(1435,1261030437598470149),(1438,130868544510761266101559304),(1441,4685909895569302102071),(1442,89464311009554755215458329),(1444,572010485097603134),(1446,1396149973036507155),(1448,108313439338637),(1449,1585336894333083733),(1456,9150553421901131186296),(1459,5866771760305258201224),(1460,119688342092277903713206338),(1461,140204376555640),(1462,9150589481488032718968),(1466,623989487800123290906336002184),(1467,788217906391556236),(1473,564567156693471051244406833309),(1477,210015244132399),(1499,8032705751221024315005589015511069),(1507,120960709206212),(1509,122408425186410819356295234),(1510,136903963369685),(1512,1720568580225638479),(1513,207993875794555024665588318212),(1514,4685968444011913281567),(1515,108312969494662),(1517,1441220604597854239),(1518,12101501001654058819601),(1520,136903559970902),(1527,15237582618668124790857),(1528,572008834085142588),(1529,14905446628855839596585),(1530,125358687854678),(1533,2398355979150169522184),(1534,136354743689336),(1535,28412155085388391460806675),(1536,4685896368825488072733),(1542,87970662170757),(1548,1585320401457192977),(1563,17613609744133712665672854680073576454),(1564,995348850271772694),(1579,4058747618660606066710),(1584,563003285842878486),(1592,1031448024223228109),(1599,138555109965948),(1602,68009715161149554038136982),(1603,8523251547150365376678),(1608,11437553330685045162015),(1610,1031445275242807429),(1615,9076770979996205965462),(1619,4685936901222000156713),(1629,7932955736241568268438),(1630,8191327264457945718919),(1635,1261048029516054545),(1636,14093884482798926438455),(1637,7969880750134456926341),(1642,9371954918371362455710),(1647,123314344747336099095494722),(1649,14905541226988472623148),(1651,31133418915280303409061913),(1652,1585336894333091871),(1658,8191322758108935544991),(1666,4989943235330579381096770045665353),(1670,138555109965944),(1675,136354744500320),(1677,1261055726500126728),(1679,193520556818509),(1680,977398225181523992),(1682,9076798001594171441305),(1683,972878685320454167),(1684,9298059812248247607377),(1685,122113314174702019078856733),(1686,1031443076353794181),(1694,1648378493358686257),(1696,990909029500002437),(1697,314467903397401870129397424169),(1710,38387195238940657437827097),(1712,479138676269290048863062506744817391812612),(1715,1860043277261791305),(1716,22065294563946132607909913),(1719,2535563670948496279326200072478766),(1720,119688342114800850189107244),(1721,15089819494548301324294),(1723,4685864846374794895368),(1725,4686017986906349297705),(1727,38387453493357689371549721),(1734,572010485164466207),(1735,12101960372664676982809),(1737,12987985061900783788040),(1738,8302007711856162234521),(1739,9150409306713055330424),(1740,9150287705672744869909),(1744,9150598493085333971064),(1745,136354542354552),(1752,138553498271829),(1753,4685909891719199383577),(1754,138555176239228),(1755,572010485164728342),(1757,136354743648341),(1758,139104864944248),(1759,138555109081173),(1762,139104864895072),(1769,12101501001654058950673),(1773,9150296695277598728215),(1774,139098422444056),(1775,139102919295133),(1779,136354744402004),(1783,139102986404019),(1787,614079012693997729824914202665),(1788,136354810757222),(1790,544975689837912084),(1795,125356540370998),(1797,139103254282336),(1800,15237582615368918556697),(1802,1031444175731146949),(1804,423386198627786759),(1812,1540300897656692758),(1819,1265568126448885833),(1821,125354929758238),(1823,1860034479222349855),(1829,125354527105048),(1831,1265581318641999894),(1833,2150158270771006118245676664365097),(1836,1585320400316342301),(1837,7527122850374470475918),(1848,1860180168674123855),(1854,7527059799979888705681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d744ae8e1104c9 0xbd445586070c7e 0x22c46284930126 0x2402f87cd00e2) (w 0x22e00482d480e3 0x17c042c5730109 0xc1c48e87de8127 0xb64302839900ce)) (q (w 0x234023800911fa 0x24c00985730b3e 0x11e1bd807100be 0x2d44046c0d703f1) (w 0x16400b80950ad6 0x1a467a80a7008a 0x50c301847307a6 0x24e00482b904fa))) (q (q (w 0x2f1c0f08af10801 0x186411d822b0126 0x1d743a082b908e6 0x3c4062c0090c0e) (w 0x99c037887d019f 0x8c16388c9053e 0x181c44c88fb11ee 0x167c2c6847f058a)) (q (w 0xdec023805f010a 0x1132023c00900e2 0x1f3c2c687c51af6 0x3143d440858026) (w 0x100c32487b510fa 0x4c3e787c70f6e 0x16343e286070aba 0x11c03880850f66)))) (q (q (q (w 0x1f02042c05f06f6 0x1c402f80850c8e 0xf7411987e8810b 0x37f454982e3123a) (w 0x18141cc81c3060e 0x1a5c20181fd0046 0x1d744c987670d76 0x3b600482d90c0e)) (q (w 0x22fc48e82e30fb5 0x2416c8605060e 0x7f42b980ed0c92 0xf7454940ed8806) (w 0x1a5c20181fd1bfa 0x2430387670d76 0x15cc076894b0466 0x100c02f80ce81db))) (q (q (w 0xe64038858d0aba 0x241bd8047010a 0x68c67189e2819f 0x100c0fe81bd0e3e) (w 0x1bcc23787650e72 0x1f62081c6070ece 0x41e0048307123a 0x18643f480930121)) (q (w 0x41c15c80f1019e 0x18141cc887d0206 0x1574303840303fa 0x2142c680ed053e) (w 0x1c41bd8013008e 0xa083c00900be 0x4be004818d0afa 0x4bc3ed8b371ac1))))) (q (q (q (q (w 0x4345e383b90b76 0x37f454984ef01c2 0x7f423f853319d2 0x1d9c35d86970806) (w 0x1d9439c875d1326 0x3143fe412f8c0e 0x100c44988bd025e 0x4c2c680ed0aba)) (q (w 0x3b4324829f020e 0x21402f80130b1a 0x316038804706f6 0xc9c1a781e30591) (w 0x62415c80cf05aa 0x31416588ad1296 0x1634076829f0c92 0x1c4011805f08fe))) (q (q (w 0x21420181fd0026 0x316004837b008e 0x2fc183891d0fc9 0x100c0fe86050732) (w 0x2fe4a2800905b2 0xd3c048857705a9 0xf2076c009019f 0x1f9459b871f11fe)) (q (w 0x37f40aa80e101da 0x1bcc20181fd00ea 0x24d430387670d2e 0x191c2c6892b0026) (w 0x227c4a280090572 0x24d449582c1017e 0x3fc02f86470b1a 0x181c3ae8993018a)))) (q (q (q (w 0x4c1bd8047010a 0x86a009c0710046 0x1f8c01ec51b1316 0x160a023c0230206) (w 0x4ec1bd80470c92 0x1354038847f018e 0x17c30280130b3e 0x8c009853d0aba)) (q (w 0x191c48c404780e2 0x1c40118013008e 0x2c223858a8027 0x96c64f8069038a) (w 0x20540828a9f1052 0x12b45648a791a52 0x8cc239890300ea 0x252425c85f5035a))) (q (q (w 0x5cc02f87cd0b2a 0x167c1b2801312b2 0x4c4ac8db5118a 0x1a600983a6808f) (w 0xbec127800d0495 0x1a402388ab0572 0x256425c85f5035a 0x3772006c0090026)) (q (w 0x11e006801300be 0x82436484571411 0x44c54282ab05ae 0x1d41b2823314f2) (w 0x282c1ee40698012 0x1a4193842f034e 0xc1c53c891d0fda 0x15cc16c823306ca)))))) (q (q (q (q (q (w 0x1d4473894d00be 0x18dc4ad80471186 0x2404006858d128e 0x241bd80130b3e) (w 0xae4067800c80d3 0x2400980691152 0xf3c13f878e80e3 0x18945e386110c26)) (q (w 0x170c0868456810b 0xcec51b819d01aa 0x6fc3d0808509de 0x204c0fa853306d6) (w 0x1d4473894d00be 0x11c461855d06f6 0x18dc4ad859f1202 0x1c43f6858d128e))) (q (q (w 0x1a445482b90c32 0x216004800d0026 0x29c02280950119 0x7845b680a907da) (w 0x24c13e848f0a2e 0x18641108adb010a 0xdec239805f05aa 0x342c6855d0b3e)) (q (w 0x1a445482b90c06 0x11600480710026 0x3cc3428e5902f5 0x1af4378873d0532) (w 0x1a4c34a86971326 0x9a413d40858d1a 0x14cc1b5810d146e 0x204c0498a22811b)))) (q (q (q (w 0x18640228327011a 0x21459b81571526 0x22a415c80710fda 0x16344ad894700d2) (w 0x34239805f0c6e 0xdec03a88e7129a 0x240402388c30aba 0x371400480130b3e)) (q (w 0x34320800d0026 0x3400986a4808b 0x32c454400d808a 0x37e40048d5d008b) (w 0x248c02f87cb1b8a 0x11e0098959001a 0x11c034cb6b12b5 0x2fc2023c0131186))) (q (q (w 0x55c360845719c6 0x1bcc34b871f08de 0x12644b98bb70e7a 0x239c4a6852b1c32) (w 0x1fb46de807180ea 0x13542cf8901007a 0x17c3e5859f0aba 0x230c4ac800d1246)) (q (w 0x25646e280470026 0x4c4ac86a50026 0x25ac08286828027 0x167c48183df00ea) (w 0xbec2fb852b06f6 0x345f08d5d1156 0x1f340b985951292 0x2400988c500be))))) (q (q (q (q (w 0x11e31d8012801b 0x11c4ae864f0019 0x1904009400d8026 0x357444c400d801a) (w 0x2a4a009c8fb11ee 0x177c00640479c9e 0x329a046c7cb00bf 0x157432940a78672)) (q (w 0x2a6006861d0c4e 0x385205fc5df1185 0xefc00b80e9035e 0x67c59884bb08e6) (w 0x31e05387ec818b 0x177c49889471422 0x34137800d018a 0x3405f80a906f6))) (q (q (w 0x316004898c817f 0x32e0ee8acf145d 0x14846d08ddb093d 0x13240f585150ada) (w 0xf7c119866f018e 0x16344808365128e 0x31c42cf805f001a 0x2a6054816b0992)) (q (w 0x2fc054805f1185 0xd12054c08d06f6 0x23205fc0090692 0x2a600480a9003a) (w 0x31400b807906f1 0x12140ea834d01a2 0x4ac4c740798012 0x11cc0a0819f074a)))) (q (q (q (w 0xe82063c9751a42 0x347c5ed82291ca6 0x14b463086e90e66 0xb6430480991c7e) (w 0x13c1b1811f0926 0x2534480801d1186 0x33e004800d0b3e 0x11b403982b30075)) (q (w 0x34611989f48077 0x1a2a074c3df12e1 0x1db4380871f03a6 0xd841ad80e90dd2) (w 0x440e7852901a2 0x1e8403c87ed0672 0xb6430483df0076 0x74461895b129a))) (q (q (w 0x24040068df90012 0x124c04c80cf1026 0x256c063863d0b3e 0x234054837b00be) (w 0x108407a86648077 0xe745418d6e80f3 0x1bc439e822d166a 0x1a3434a86971326)) (q (w 0xe64329408d884a 0x51a04cc6270c3a 0x2a625a8af711de 0x3430e86270ca5) (w 0x12ca063c3991422 0x2cf408287091b1e 0x11b415982891ad2 0x204c2aa80b70f42))))))) (q (q (q (q (q (q (w 0x240403a8233077a 0x24c42cf847306f6 0x256c2fd803b1422 0x37e4004805f018e) (w 0x6cc12b40b780be 0x1e842eb80bf034a 0x9438380171ba6 0xf745e986bf0032)) (q (w 0x24c416c860908fe 0xe4c2b582331422 0x4143f6834903b2 0x1f72012c0090226) (w 0xa041b681fb0a4a 0x3cc1308a8305be 0x25f44c986bd0e7a 0x55c34686930d2e))) (q (q (w 0xb6430484250d92 0x2534012823300ea 0x24c41198a7d1026 0x19ca012c7ed1422) (w 0x2d8404740c78466 0x2db405c8a9d181a 0x331c3d085d7017e 0x204c0ec8025018e)) (q (w 0xd24508893114fa 0x239400482330fda 0x15cc05b88c31bf2 0x1fb4480837b001a) (w 0x9602f859f0076 0x1ba434686c11a55 0x44c08482d90c12 0x4141d483d912e2)))) (q (q (q (w 0x187c54185bc811f 0xa143b7873d04a2 0x55453c868f0d2e 0xef44ad8813011e) (w 0x1d44a68339014e 0x23e11985031202 0x1ce45418b6909d1 0x2cdc1ee8b330d7e)) (q (w 0x1d416c860902ae 0xada05bc0090466 0x6f4140846d0da6 0x3cc5a282610ad2) (w 0x1a5c4c986bd0e7a 0xb64304868d0d26 0x55205fc23300ea 0x140c03a80bf016e))) (q (q (w 0x15cc04788c311ca 0xec012894d001a 0xdec02f859f1202 0x23e02f89231bf2) (w 0x13c05386511185 0x24c4012837b001a 0x9602f8923011e 0x251c56a87f90915)) (q (w 0x23c49884b5004a 0x9602f892308e6 0x24041bd897b1bf1 0x17c2cf803b004a) (w 0xee3288930804b 0x23e00487430f7d 0x5a05bc009026d 0x2a4696813d028a))))) (q (q (q (q (w 0x2382054c603096a 0x2415c8249027e 0xd1404b805c817f 0x3dc12480bd07f6) (w 0x14540d8817900a6 0x240202ec13f03b6 0xbe4111859f009a 0x248c1d9832712b6)) (q (w 0x744618101016e 0x2402f80251152 0x3c2648d94809b 0xbe43b98813009a) (w 0x230c4ad83b3064e 0x40405b8923003a 0x17c3e580251152 0x94022404d8012))) (q (q (w 0x12fa022c00900be 0xc0c196869902ea 0x56c56c84ff09e6 0x26204bc53306d6) (w 0x9445489230152 0x199204cc00d00be 0x6ec32e867f0042 0x14c418180e1021a)) (q (w 0x42c06086ed0dde 0x11b455981b5155e 0x6a405d8c0c8043 0x34a055c0ab0522) (w 0x238401f82a50342 0x2ac56d88e9012a 0xc9c01087a10166 0x341a082d500a6)))) (q (q (q (w 0x53448088e7129a 0x1340548931008a 0xae40e380ef0b3e 0x24012805f1152) (w 0x2f6c72980cc8043 0x1bbc6c98311024a 0x1afc35e87070e72 0x2b6c470822b04be)) (q (w 0x253401082090442 0x2404022807511ce 0x2a4498859f009a 0xae40e380ef001a) (w 0x24012805f1152 0x2a5c2368a1a8043 0xea404987a107b2 0x84409814300d6))) (q (q (w 0x1d40a682b9038e 0x11cc2c68901008a 0x24c41cc859f009a 0x17c01288a90152) (w 0x30dc4bf40218012 0xc54143852101aa 0xae4077835700b2 0x51401b83990c06)) (q (w 0xa3c024403f8012 0x1fb4473894d007e 0x396a01fcaaf0f42 0x12cc18b80550846) (w 0x32ec1ac8a370a42 0x15600486030572 0x34b410184a100b5 0x95402a8adb05ce)))))) (q (q (q (q (q (w 0x163430e838b007e 0x140c55787a108e6 0x240400687ed0672 0x7d42cf8931008a) (w 0x22a405480210372 0x1340a6802500be 0xae416a80090732 0x2402f80251152)) (q (w 0xc44092835c807f 0x1c1c39c861f1b26 0x97c35c86bf0ede 0x3bc56d88e10456) (w 0x82410f82211272 0xae44738573007e 0x134480804500ea 0x1fb428183390b3e))) (q (q (w 0x2a4498800d0042 0x2402f80251152 0x9b40498bc6807f 0x1641ff82550856) (w 0x50c1c688950752 0x16342cf800d0c3a 0x180c026814d0572 0x9402f88a90152)) (q (w 0x2b6c34140558012 0x154409803f0dc6 0xae404c895b0042 0xe644918603008a) (w 0x24012805f1152 0x20943718ada8043 0x8446182f50052 0x22a415c89230c06)))) (q (q (q (w 0x86004802500be 0x31404e827d02a5 0x1fb408281d7038e 0x14ac038896b044e) (w 0x157424982b90c4e 0x251c1ef896d1026 0x8401288a90b1a 0x167c480804500ea)) (q (w 0xfe004805f009a 0x2fc07c80ad11d1 0x119c38c82950f1e 0x17f415c81c701b2) (w 0x9402f88a9071a 0xd7430f40558012 0x56434782850ede 0x1543f683390a06))) (q (q (w 0x13542b9803f12b6 0x204c0a684930aba 0x73c210870f12da 0x253447383df00fe) (w 0x16344a3800d0396 0x84026804500ea 0xfe02f859f1202 0xae402e83b711d1)) (q (w 0x240ed87190a2a 0x5dc23a8c9480ab 0x2940ed8515190a 0x368402a80e5150e) (w 0xae40e380a504fa 0x1d40a6858d128e 0x842498901008a 0x94454804d0b3e))))) (q (q (q (q (w 0x2402f803f1262 0x1660c2878e80ab 0x9e15980270ed5 0x7940e6887900b1) (w 0x10ec30f40599b42 0x14d4238876f0a0a 0x25ac532868f0a72 0x164029405b82aa)) (q (w 0x325404a405984fa 0x2e406e87f908ea 0xb5472d828f0162 0x29473e8059043e) (w 0x17c45482b90b3e 0x794026814d004a 0x1e8402d81050012 0x1543f68339004e))) (q (q (w 0x11fc2b98d771026 0x1d4473894d001a 0x841ef804d008a 0x16344a3859f1202) (w 0x13c02f803f1262 0x9e02f803f1262 0x1844b9807901a9 0x14ac21281cf00fe)) (q (w 0xec1ef80750a06 0x114473894d001a 0x167c4808021009a 0x105c3f6858d128e) (w 0x17c45480271186 0x1a32006c009004a 0x365c4098d1b063e 0x1b8c006895b06fe)))) (q (q (q (w 0x8401388c305ea 0x167c480804500ea 0x22a42c689470572 0x24026805f004a) (w 0x56c406400d8b3a 0x1e04091402189de 0x350c64887bb0612 0x9600486050466)) (q (w 0xc240f38d271045 0x63401287c50f36 0x57c1b2859508fe 0x33243be86710a56) (w 0x29c3ef40258012 0x2c940d340279a86 0x1df43798025004e 0x962ca861d1992))) (q (q (w 0x26843e28d43001d 0x60c67140278926 0x108433184bf17e2 0x1fc4b585c30e1a) (w 0x14ac41c8425039e 0x2bf201dc3df00ea 0x35ec486403f801a 0xfc24b4045922e)) (q (w 0x136004800d0552 0x13e006858d0089 0x13a02ac1bd1a55 0x13e006864b0bc6) (w 0xb43d081e701b9 0x9041ea87051ba6 0x15e428e86df0772 0xb542ec8def140a)))))))) (q (q (q (q (q (q (q (w 0x240068901069e 0x15e404180de805b 0x2400685d90332 0x1bcc39c805480b3) (w 0x1cd41dd866880b7 0x13f469580550e1a 0xb5202ec3651692 0x774333800900b2)) (q (w 0x56c40984310f42 0xd9401687ed09fa 0x2404119800d1226 0x7440b280da805b) (w 0x189400580bb0b92 0x2e0f383af042a 0x2c02cc4ef02b5 0x17e48081bf0f42))) (q (q (w 0x2c428e8b6d0195 0x15ac00b800b0106 0x87c6ef805f1026 0xb4110812b059a) (w 0x251c11984310f42 0x256c1b289010b1a 0x2e00483991152 0x64c1dd84690881)) (q (w 0xcac38682fd0e6a 0x1c7c02a846f00ba 0x2d2427e81a71a56 0x6f4189405586ca) (w 0x25f4512873904ba 0x15437486ed0de2 0x82400587ed04d2 0x24044a38233005a)))) (q (q (q (w 0x256c1b2859f0b1a 0x13c489894d1152 0x342b9804d0c3a 0x2142005c37b0c12) (w 0x13603982b314ee 0x13e48985e90551 0x3400583510c6e 0x178c022400b8012)) (q (w 0x192c00683510b1a 0xdec0278045801a 0x46a027c009001a 0x8cc02687a103ce) (w 0x5c277858d128e 0x25e449082211bde 0x244808911069e 0x774512881c80bb))) (q (q (w 0x204c3d0812b0dda 0x134104822100aa 0x8cc016826902b6 0x1874480894d0ae6) (w 0x13f431b895b06ca 0x1743f6800d1226 0x167c0278df90012 0x182400580451152)) (q (w 0x163c00682b106f6 0x74534400b801a 0x341b38009001a 0x230a022c00b005b) (w 0x11400ec7cb003a 0xcfa005c0090016 0x167c1508d430b1a 0x124c00685df0796))))) (q (q (q (q (w 0xdec191800d0c96 0x116005800d0926 0x114005800d045d 0x2c00e802d0017) (w 0x1884312400b8012 0xb6004801d869e 0xb4022c0670fc1 0x245c2ef8915121e)) (q (w 0x81a016c00d06a2 0x1d9c1ec86f31636 0x163448686070cda 0x269c29083e7100a) (w 0xe64183802d09de 0xd4448b836506f6 0x136005814d001a 0xb402682730089))) (q (q (w 0x245c48785df122a 0x341bd830706a2 0xb6005814d0732 0x26cc1198bd11a79) (w 0x70c5158bf30626 0x178c01640458ea6 0x12c2016c00d0c96 0x3445a800d0c92)) (q (w 0x6aa016c02d0bc6 0x744ac404d96a6 0x3448984ef09f6 0xb424b401d8012) (w 0x214c0c7404f801a 0x1e8202ac46b137a 0x15a4297805500fa 0xd945a4894d0aca)))) (q (q (q (w 0x34489863712b6 0x2a2c1f2831280ab 0x1bcc33886971456 0x8cc02a873d003e) (w 0x2534489858d128e 0x18dc4ad89531026 0x1bc40224055801a 0x1a3434a897d1326)) (q (w 0x15843e4804d1796 0x8c45b440458aca 0xf945f98a41023a 0x1c0c5158b4d1516) (w 0x1bcc33886971326 0x1cf43998737003e 0xd9402a8901008a 0x256431b892112b6))) (q (q (w 0xc1c00e804f0dba 0x253400689130732 0x53430488a906f6 0x76004802d0016) (w 0x7e0068dbf1225 0x744618649005a 0x2ccc583401d805a 0xcac5158b8b0d8e)) (q (w 0x1bc4370877b066a 0x240411e86f5085e 0x34489894d0b3e 0x256c2f48b6a808b) (w 0x1160068913008a 0x1144618649003d 0x36643f686091152 0x244c005814d003a)))))) (q (q (q (q (q (w 0xaa2005c02d001a 0x2a00ec0090c82 0x1b745f0400b8b3a 0xb600482d2803f) (w 0xbd2022c0090f25 0x2415c404d8012 0x156004821e809f 0xc2a02ec0090441)) (q (w 0x241a7405f8012 0x1ae004835280c3 0xff2038c00908f9 0x2450140738012) (w 0x1f600484a480f3 0x132a03fc00901f5 0x242b540838012 0x25600485928127))) (q (q (w 0x9aa04cc0090bf1 0x24001409d8012 0x2960048bd28007 0x4a2043c009010d) (w 0x2435540a98012 0x2b600486e28157 0x1202058c0090e35 0x2443340b38012)) (q (w 0x2ee004879e8173 0x224205ec009110d 0x2446e40bf8012 0x31600489648183) (w 0xd0a063c0091195 0x2434140cb8012 0x33e0048618819b 0x52a03bc00900ed)))) (q (q (q (w 0x241e140d18012 0x35600483f881a7 0x152206cc0090551 0x2448e40dd8012) (w 0xa6004802881bf 0xbea070c00905f1 0x2418440e58012 0xe6004803881d3)) (q (w 0x862076c00901e1 0x2417b40ef8012 0x3ce004812681e3 0xeca07bc0090515) (w 0x2412340f98012 0xd6004803481f7 0x22200ac0090029 0x2412740898012))) (q (q (w 0x406004812c81ff 0xf12083c0090469 0x2419e41098012 0x26004830c8237) (w 0x476005800d0695 0x2c48486411b61 0x2c08e8931001a 0x191c01f89588017)) (q (w 0x128a01fc00b0c9a 0xfc005864d001a 0x3432383ca8017 0x4762f4801e807f) (w 0x1d3a091c17312b1 0x244a00fc3cb003e 0x164176412585fe 0x1ac02a82bf100a))))) (q (q (q (q (w 0xd407b801700fe 0xe6405c80e110aa 0x245c00586030926 0x22a01ac00d1212) (w 0x23ca05cc00b009e 0x97c03a81278b3e 0x82402a823b0456 0x2c006837b009e)) (q (w 0x1f8408181268253 0x201409480b900c2 0x181c3b3887d0d76 0x58c48480350f7a) (w 0x245c46682d90926 0x2c006837b0c6e 0xd600689150c8e 0x245401a86411225))) (q (q (w 0x187457e4035801a 0x2e60068913006a 0x25e0ad8503012d 0x30403883590119) (w 0x109404b88050286 0x18ec32689171212 0xb6424981630c06 0xd42c6890d119a)) (q (w 0x3942d188f300ea 0x3405c811906f6 0x1c62f180358016 0x15413e815b1025) (w 0x1fb403f84fd00d6 0x38405d800901ee 0x24c400580350c06 0x1ce44f885088013)))) (q (q (q (w 0x1bb437885c10cba 0x2d242998a1717aa 0xc94029405586d6 0x13c049801708be) (w 0x4346b9857480a7 0x1df43898cdf0d2e 0x14cc1b7831902b6 0x239c480820b073a)) (q (w 0x21404e406b86d6 0xe74157806b0402 0x82c02a826908de 0x240403a88e706d6) (w 0x28c5bb821480ab 0x10c0eb81090a3a 0x15d2021c00b0286 0x239c6cc87ed010a))) (q (q (w 0x1ae3e5890100ea 0xdec15980430f41 0x8ac067823a8087 0x240403a804f17f6) (w 0x14a042c37b0016 0xd64067808b00ba 0x1ac0308043010a 0x167c26b80551026)) (q (w 0x58c1bd804f001a 0x16344a382d90926 0x243e589310016 0x26038803512b2) (w 0x26004807100d1 0x2600480711b45 0x167400485e90069 0x243c06181248013))))))) (q (q (q (q (q (q (w 0x341e586dd0e9e 0x2c16c808f0f6e 0x62a01ac009001e 0x1dec39c82e50bbe) (w 0x23c296800d158a 0x24007800b05b2 0x10e00684d8801f 0xd400780e70249)) (q (w 0xb64004808f001a 0x39c08c400f8016 0x24047800d001e 0xfa007c00b05b2) (w 0x1dca007c00f0012 0x1ef409280e1068e 0x24047804f001a 0x3c073800b05b2))) (q (q (w 0x2c16c8009011e 0x24073808e801f 0x2c006811905b2 0x24478400f801e) (w 0xd43d58906806b 0x1eac0068009001e 0xab400f4035801e 0xd409285e90796)) (q (w 0x7c200fc009001a 0x1ddc27f86971426 0x2cbc48489a70efa 0x241c29d8ab50c9a) (w 0x1634006890f121a 0xdac00f800f0012 0xd600f8009023a 0x2afa01fc00d1401)))) (q (q (q (w 0x27ec00783050c76 0x7c01a803f0012 0x2400682b0801f 0x3942fb8072803f) (w 0x17a45f040358016 0x240068907003e 0x39c439f84588013 0x1c7c18d89930a56)) (q (w 0x1d94379873908de 0x1f8430387670eba 0xdec48780090176 0x49457e800b001a) (w 0x2c006818b0f7a 0x7e004881f0f6e 0x15cc46680eb024d 0xdec2c6800d121a))) (q (q (w 0x7c004800d1226 0x5a00fc009103e 0xd409f8139015a 0x3c027800d100a) (w 0x39c005801f01ca 0x26425840098012 0x2540a2801700ba 0x13401481c10c06)) (q (w 0x22d448389130196 0x24005804f001a 0x20c02f8dbe801f 0x2c2f188c3009a) (w 0x29aa007c00f0012 0x242200fc009001a 0x7c037865117de 0x181c3ae83510086))))) (q (q (q (q (w 0x2c2c6800d121a 0x3c11785e3001e 0x19042c8400b801a 0x24005800d116a) (w 0x25d2004c00b0c9e 0x9b405a400b97ea 0x2044d681f704a6 0x89406e400d82d2)) (q (w 0x2ac0c38271063a 0x32007c009139e 0x5c09a8cbd08c2 0x360a089f9001e) (w 0x5fc2e786230115 0x29ec5988033000a 0x273c28581e1001a 0x16ba002c00908e6))) (q (q (w 0x78400680090af6 0x15ec4e780390a16 0x29ec31180fa801b 0x244e7847301fa) (w 0x4d431180d4801f 0x164e7800f000a 0x230a007c00902dd 0x2400fc8bb0bc2)) (q (w 0xa40ad800e8053 0x146c014c0d9001f 0x3201ac9cf09de 0x844e7400d8976) (w 0xfe02c89ce8043 0x148401f8b430ff5 0x842ff83f31a4a 0x864e781e109de)))) (q (q (q (w 0x840838d8d0ff9 0xa44e784ef001a 0x77c4e784ef006a 0x13bc007400d8012) (w 0x46a007c0d9139e 0x3c4e980050bfe 0x340ef84730976 0x345c004800b0012)) (q (w 0x178448940058012 0x240028de6801b 0x3e2ef8bfc800b 0xf9c70340218012) (w 0xa60048e3b0012 0x2ffc48080630005 0x6c0a8821d032a 0x1a344af89530c16))) (q (q (w 0x14cc1aa81910dd2 0x22a44098365021e 0x1ff2001c6090052 0x201a00dc89307ce) (w 0x2012014c89d07ce 0xa4001889b07ce 0x2468b80050036 0x1600488b08007)) (q (w 0x78419485e10141 0x18744e784bb0072 0x6e00480051c96 0x29ec02085cf0161) (w 0x50425d81311996 0xa600484731662 0x211c004801b1c96 0xe3c53d401b8012)))))) (q (q (q (q (q (w 0x1ba40f687a1111e 0xe416189471302 0x504098802916da 0x1f2c1b284731a42) (w 0x2400d88a91226 0x6c004800a8037 0x12005c009003e 0x18cc3cc401b840a)) (q (w 0x6c2f0800911f2 0x2445c181d70772 0x6c239851b00c2 0x19c208401b8012) (w 0x181c3ae89930386 0x381c002801b0012 0x81412c401b8012 0x2ff201ac009127a))) (q (q (w 0x64052403f8012 0x1a5c21a815707ae 0x1ca438486fd0226 0x2f74292852f149e) (w 0x75c3d083f108da 0x2445c183310772 0x11cc0c6851b1452 0x244ac8901129a)) (q (w 0x5540008b328033 0x68c20286c70d82 0x19c434b8b4d1716 0xe741958a2b0506) (w 0x2e2c0d1400186ca 0x28ac000873d037a 0xa5a000c365073a 0x2c8c0d1856507c2)))) (q (q (q (w 0x26c0de8e5901ea 0x1df43bd86710e72 0x253400c87ed0002 0x28ac01f80351202) (w 0x61b2839d064e 0x664ac80610031 0x396407a821701c5 0x1fb2020c7390136)) (q (w 0x19745a680410032 0x1ba437686f112fa 0xd4480803f0002 0x6c454894d06ca) (w 0xc00580870c12 0xb6c0048de70012 0x146c5c140018012 0x24000801e8007))) (q (q (w 0x2403080028003 0x240008d168007 0x189c05b8e4a8003 0x2b6471d400b8012) (w 0x21c0788045064e 0x66004804f0016 0x2c04380f10199 0x6400481430c06)) (q (w 0x66077802c8017 0x3c400c8adb0199 0x2c05b87cb010e 0x189c000804f0c06) (w 0x1fc022400b8012 0x5413e82e9047e 0xb6a00dc0f1009e 0x332005c0090016))))) (q (q (q (q (w 0x22400c8017027a 0x7e301804f01e2 0x2e004800b1a2d 0x2dc00f80870f69) (w 0x400588b9116e 0x5f2000c0090c4e 0x178c000400b8072 0xe840648154803f)) (q (w 0xd54374868d0ace 0x36ea016c3650322 0x60048001003e 0x7e06380fb002d) (w 0x1600086490009 0x192400280091a19 0x1602b80018002 0x2448d85e717c1))) (q (q (w 0x2f34215809e806b 0x11cc25c8a7a807f 0x16a400040418012 0x5c40d480c48087) (w 0x21c13187bb01d2 0x1424580430082 0x2400084b908e6 0x1e9c05387b2809b)) (q (w 0x21c3da80d90f8a 0x242ca80e900a7 0x1dc053889880ab 0x21c3dd81c9016e) (w 0x10c45988fb0fbe 0x1654313864f009a 0x10e00480050002 0xd9411984310efd)))) (q (q (q (w 0x1ed43e287b316ea 0x16540748087000e 0x1e00480050002 0x21c3da89430f65) (w 0x31419381a902e2 0xc464f8105000e 0x16fc29180ff04c6 0x144e9848b0082)) (q (w 0x425c84730bea 0x1e00480430806 0x3352018c0e500a9 0xa601489cf0856) (w 0x181402780ff0495 0xa402984b90bea 0x1654313803f0062 0x425c8969000a))) (q (q (w 0x400386410012 0x432780430806 0xa6043849a800f 0x53432084e301b1) (w 0x2401440318012 0x1c00080050062 0x1426d8000800b 0x600080350012)) (q (w 0x2449e837d03e5 0xe422d87ca800b 0x1084353867a800f 0x1c9462b829d046e) (w 0xf7c25e826908da 0x28b407e890103de 0x14ac24984f50a02 0x1fb44a682d90c12))))))))) (q (q (q (q (q (q (w 0x204c08f88c306ca 0x204c08f8db70002 0x4011800701be 0x7e03f801e8053) (w 0x1940ee806d159e 0x359c3998c190f42 0x8c01480fd1202 0x2400080070a56)) (q (w 0x1b7400680230f96 0x179c000800501b2 0x6da003c001000a 0x22ec46185e70bc6) (w 0x424980071aba 0x8c1e340078012 0x379a003c001000e 0x1b7406c80070012))) (q (q (w 0x400285e70002 0x124c6d981b6800b 0x114436a40078dba 0x159c15a8d1f1c52) (w 0xa0c14d83550cd6 0x35fc1b28943005a 0x14ac4a688c30b6e 0xa608b82d90c12)) (q (w 0x1401485df000d 0x2416e40058002 0xaf4268400781b2 0x204c005894706d6) (w 0xc9c03f801b017e 0x2ec08080f90266 0x1c46187cb1152 0x429580d90dba)))) (q (q (q (w 0x225a003c021000a 0x2e00482dd0012 0x5c5a88049044d 0x24044b4848907be) (w 0x5344f280fd09aa 0x124c3a7801901be 0x240788015009e 0x8fc122801e802f)) (q (w 0x13bc00b401f81e2 0x204c0fa81111b6e 0x37c0a6852b0036 0x124c3a7801f01e2) (w 0xdc11c40178002 0x1c840a486b50e8a 0x7bc4b483df037a 0x1ccc07e84d51202))) (q (q (w 0x5c08285f31b2e 0x2534473814d0a56 0x1fb402780191186 0x124c3a780f101be) (w 0x5e00488a90002 0x1e84028804b01b5 0x24044b48c190292 0x1ccc0fa80fd09aa)) (q (w 0x321c05782ef04fa 0x7c00b89470c02 0x5402780f101be 0x2c4ac88a90e9e) (w 0x534002852b0926 0x160048001000e 0x240028bfd0bbe 0x24271400580ae))))) (q (q (q (q (w 0x2e00484e4800f 0x1f9c47c83df0021 0x462f38009126e 0x75400185d30435) (w 0x1df402d877a8007 0x240400187ed1356 0x14ac4cd88131bee 0xe0008023129a)) (q (w 0x350400ac1051871 0x540b640178422 0xa9c68240158922 0x13c24785cd01ae) (w 0x4843d0862301c2 0x8c48080f900fe 0x57408a8a2c8033 0x2bbc05f8b0d1026))) (q (q (w 0x240400a8019128e 0xcc017802b002e 0x34c03e807f044a 0x22a402780e101f2) (w 0x8c46187cb0006 0x1429587b701b2 0x1c3a001c0090002 0x347c36e807b0f62)) (q (w 0x660048c7e802f 0xf420a85810435 0xd7c1c8401b8a36 0x17541498a3712fe) (w 0x7e295832700fe 0x18942c084151315 0xcd42ea897e8053 0xa2016c52b055e)))) (q (q (q (w 0x25342958499003e 0x35c200fc02311ce 0x13bc51b833b0656 0xb42958499003e) (w 0x7e01188e7129a 0xa61b4835f0d8d 0x1fb424c802d003e 0x2534473852b0036)) (q (w 0x2cd400b401b8046 0x6044c9865d0e72 0x11bc37486ed0de2 0x14ac4b98c010d8e) (w 0x12640168029005a 0x5e4a688e70a56 0x4011801b1605 0x6c26a803c8037))) (q (q (w 0x6401180170fda 0x5e000814d0926 0x5c46180231189 0xe00280010006) (w 0xc1e5800d13f9 0x2400084930dba 0x3600e80038042 0xb6408b80470025)) (q (w 0x38dc06040138002 0x17dc072807501da 0x2524455890319ce 0x4c32085950a56) (w 0x14000800d0b52 0xc16780030b2a 0x4e2d48002801b 0x401284cf004d)))))) (q (q (q (q (w 0x5e23f86050b2a 0x3cc5eb80d10029 0x2c02780d30602 0x2430284cf12d2) (w 0x4c00b80790d0e 0xc00280010a56 0x228a005c009001a 0x182444c88a50076)) (q (w 0x14ac00840139b66 0x1e6c3c6803a8023 0xa945b387910f3a 0xac085835905d6) (w 0x4145f88ad3005e 0x1f405e8327044a 0x4405980a9008a 0x4c02785f701ca))) (q (q (w 0x189c005814d0b52 0x14000852b0926 0x2400680030b2a 0x14004850e800b) (w 0x124c19b4005801a 0x40018005000e 0xc32480188007 0xc3278009001e)) (q (w 0x40a78e0a8007 0x24a42f380031266 0x24fa000c0090006 0x177c00480010c8e) (w 0x24f432680008007 0x1784001c0090006 0x15743238122800b 0xc2f38001000a)))) (q (w 0x24f41c0820e8003 0x1784001c0010012 0x140008068800b 0x2964001c0030bce) (w 0x44a085e70002 0x1863b0012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h58 h74 h116 h120 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u128 (R u120 (R u116 Z2890 116) 120) 128)
  have u118 := (R u128 (R u120 (R u116 Z2896 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2902 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2903 116) 120) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713732 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3968,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z862 65) 85),Z1817,(R u121 Z3040 121)⟩,⟨⟨Z176,Z4040,Z176,Z176⟩,(R u21 Z1077 21),Z2135,Z3399⟩,⟨⟨Z477,Z4111,Z477,Z477⟩,Z1430,Z2344,Z3652⟩,⟨Z656,Z1587,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3896⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3985,(R u1 Z40 1),(R u1 Z40 1)⟩,Z929,(R u37 (R Z1888 u5 5) 37),(R u128 Z3188 128)⟩,⟨⟨Z287,Z4057,Z287,Z287⟩,(R u21 Z1144 21),Z2203,Z3458⟩,⟨⟨Z532,Z4128,Z532,Z532⟩,(R u85 Z1487 85),Z2382,Z3721⟩,⟨Z700,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u120 (R u116 Z2686 116) 120),Z3915⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4004,(R u1 Z99 1),(R u1 Z99 1)⟩,Z968,Z1931,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z346,Z4074,Z346,Z346⟩,(R u121 Z1277 121),Z2258,Z3515⟩,⟨⟨Z556,Z4147,Z556,Z556⟩,Z1532,Z2412,Z3784⟩,⟨(R Z748 u16 16),Z1727,Z2823,Z3931⟩⟩,⟨⟨⟨Z149,Z4023,Z149,Z149⟩,(R (R Z1014 u28 28) u52 52),(R u101 Z1999 101),Z3325⟩,⟨⟨(R u1 Z408 1),Z4092,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u101 Z2304 101),Z3578⟩,⟨Z600,Z1558,(R (R Z2456 u44 44) u64 64),Z3861⟩,⟨Z810,Z1774,(R u58 (R u57 Z2948 57) 58),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3972,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R Z1840 u44 44),(R u128 (R u116 Z3083 116) 128)⟩,⟨⟨Z181,Z4044,Z181,Z181⟩,(R u21 Z1085 21),(R Z2164 u122 122),Z3427⟩,⟨⟨Z515,Z4115,Z515,Z515⟩,Z1436,Z2356,Z3660⟩,⟨(R Z669 u69 69),Z1596,(R u116 Z2630 116),Z3901⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3991,(R u65 Z62 65),(R u65 Z62 65)⟩,Z934,(R u101 Z1894 101),Z3231⟩,⟨⟨(R Z298 u69 69),Z4062,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1180 u88 88) u119 119),Z2217,Z3488⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,Z1501,Z2387,Z3742⟩,⟨Z713,(R Z1653 u88 88),(R u120 (R u116 Z2690 116) 120),Z3919⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4011,(R u65 Z115 65),(R u65 Z115 65)⟩,Z979,(R (R Z1957 u104 104) u118 118),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z372,Z4079,Z372,Z372⟩,(R (R Z1309 u25 25) u28 28),Z2262,Z3522⟩,⟨⟨Z560,Z4152,Z560,Z560⟩,Z1538,Z2417,Z3810⟩,⟨Z771,Z1749,(R u121 Z2935 121),Z3935⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R u21 Z1044 21),Z2022,Z3331⟩,⟨⟨(R u65 Z446 65),Z4098,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1388,(R u101 Z2316 101),Z3614⟩,⟨(R Z613 u74 74),Z1562,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3866⟩,⟨Z815,Z1788,(R u58 (R u57 Z2952 57) 58),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3976,(R u65 Z27 65),(R u65 Z27 65)⟩,Z899,Z1846,(R u121 Z3137 121)⟩,⟨⟨Z187,Z4049,Z187,Z187⟩,(R (R Z1128 u88 88) u118 118),(R (R Z2169 u74 74) u122 122),Z3434⟩,⟨⟨Z519,Z4119,Z519,Z519⟩,Z1445,Z2366,Z3666⟩,⟨Z681,Z1600,(R u116 Z2676 116),Z3906⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3995,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u101 Z1901 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z331,Z4066,Z331,Z331⟩,Z1196,Z2221,Z3500⟩,⟨⟨Z545,Z4138,Z545,Z545⟩,Z1512,Z2391,Z3756⟩,⟨(R Z720 u74 74),(R u101 (R u65 Z1692 65) 101),Z2700,Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4015,(R u65 Z125 65),(R u65 Z125 65)⟩,Z983,(R u37 Z1961 37),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z379 u16 16),Z4083,(R Z379 u16 16),(R Z379 u16 16)⟩,(R (R Z1337 u74 74) u122 122),Z2269,Z3546⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4158,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1544,Z2425,Z3823⟩,⟨Z775,Z1756,(R u121 Z2939 121),Z3940⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,(R u85 Z1062 85),(R Z2035 u56 56),Z3339⟩,⟨⟨Z463,Z4102,Z463,Z463⟩,Z1392,Z2330,Z3618⟩,⟨(R Z617 u74 74),Z1571,Z2537,Z3875⟩,⟨Z821,Z1800,(R u58 (R u57 Z2956 57) 58),Z3960⟩⟩⟩,⟨⟨⟨⟨Z35,Z3981,Z35,Z35⟩,Z923,(R u116 Z1864 116),(R u121 Z3150 121)⟩,⟨⟨Z193,Z4053,Z193,Z193⟩,(R u21 Z1132 21),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3449⟩,⟨⟨Z525,Z4124,Z525,Z525⟩,(R u21 Z1455 21),Z2373,Z3689⟩,⟨(R Z692 u16 16),Z1606,(R u120 (R u116 Z2680 116) 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3999,(R u1 Z89 1),(R u1 Z89 1)⟩,Z957,(R u37 Z1907 37),(R u128 Z3293 128)⟩,⟨⟨Z335,Z4070,Z335,Z335⟩,(R u121 Z1265 121),Z2252,Z3509⟩,⟨⟨Z550,Z4142,Z550,Z550⟩,Z1516,Z2399,Z3762⟩,⟨Z724,Z1712,(R u101 (R u85 Z2746 85) 101),Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,Z995,(R u37 Z1971 37),Z3319⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4087,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1341,Z2276,Z3566⟩,⟨⟨Z596,Z4165,Z596,Z596⟩,Z1553,Z2429,Z3848⟩,⟨Z806,Z1765,(R u121 Z2943 121),Z3945⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u85 Z1069 85),(R u121 Z2102 121),Z3388⟩,⟨⟨Z472,Z4106,Z472,Z472⟩,Z1423,Z2340,Z3635⟩,⟨Z647,Z1582,(R (R Z2592 u118 118) u122 122),Z3884⟩,⟨Z829,Z1811,(R u121 Z3036 121),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),Z1818,(R u121 Z3041 121)⟩,⟨⟨Z178,Z4041,Z178,Z178⟩,(R u21 Z1078 21),(R u58 Z2136 58),Z3415⟩,⟨⟨Z484,Z4112,Z484,Z484⟩,Z1431,Z2345,Z3654⟩,⟨Z657,Z1591,(R (R Z2617 u49 49) u52 52),Z3897⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3986,(R u1 Z43 1),(R u1 Z43 1)⟩,Z930,(R u101 Z1889 101),(R u128 Z3200 128)⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,(R u85 Z1166 85),Z2204,Z3460⟩,⟨⟨Z533,Z4130,Z533,Z533⟩,(R u85 Z1488 85),Z2383,Z3722⟩,⟨Z705,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u116 Z2687 116),Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4006,(R u1 Z102 1),(R u1 Z102 1)⟩,Z969,(R u101 Z1936 101),(R u128 Z3302 128)⟩,⟨⟨(R Z349 u69 69),Z4076,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1280 121),Z2259,Z3517⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,Z1533,Z2413,Z3787⟩,⟨(R Z749 u16 16),Z1728,Z2824,Z3932⟩⟩,⟨⟨⟨Z150,Z4024,Z150,Z150⟩,(R (R Z1015 u28 28) u52 52),(R (R Z2009 u104 104) u119 119),Z3326⟩,⟨⟨(R u1 Z411 1),Z4093,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u101 Z2307 101),Z3579⟩,⟨Z610,Z1559,(R (R Z2457 u16 16) u44 44),Z3862⟩,⟨Z811,Z1775,(R u58 (R u57 Z2949 57) 58),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3973,(R u65 Z23 65),(R u65 Z23 65)⟩,Z895,(R (R Z1842 u44 44) u52 52),(R u128 (R u116 Z3095 116) 128)⟩,⟨⟨Z182,Z4045,Z182,Z182⟩,(R u85 Z1107 85),(R (R Z2166 u74 74) u122 122),Z3428⟩,⟨⟨Z516,Z4116,Z516,Z516⟩,Z1437,Z2361,Z3661⟩,⟨(R Z670 u69 69),Z1597,(R Z2646 u119 119),Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3992,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u101 Z1895 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z300,Z4063,Z300,Z300⟩,Z1187,Z2218,Z3491⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,Z1503,Z2388,Z3746⟩,⟨Z717,Z1659,(R u120 (R u116 Z2691 116) 120),Z3920⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4012,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,Z1958,(R u128 Z3306 128)⟩,⟨⟨(R Z374 u16 16),Z4080,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1319,Z2263,Z3524⟩,⟨⟨Z564,Z4153,Z564,Z564⟩,Z1539,Z2420,Z3816⟩,⟨Z772,Z1752,(R u121 Z2936 121),Z3937⟩⟩,⟨⟨⟨Z156,Z4028,Z156,Z156⟩,(R u21 (R Z1059 u5 5) 21),Z2026,Z3333⟩,⟨⟨(R Z455 u74 74),Z4099,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1389,(R u101 Z2317 101),Z3615⟩,⟨(R Z614 u74 74),Z1563,Z2465,Z3868⟩,⟨Z816,Z1791,(R u58 (R u57 Z2953 57) 58),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3978,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,Z1848,(R u121 Z3138 121)⟩,⟨⟨Z190,Z4050,Z190,Z190⟩,Z1129,Z2170,Z3436⟩,⟨⟨Z520,Z4121,Z520,Z520⟩,Z1446,Z2367,Z3668⟩,⟨Z688,Z1601,(R u116 Z2677 116),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3996,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,(R u101 (R Z1904 u69 69) 101),(R u128 Z3241 128)⟩,⟨⟨Z332,Z4067,Z332,Z332⟩,Z1199,Z2222,Z3501⟩,⟨⟨Z546,Z4139,Z546,Z546⟩,Z1513,Z2392,Z3758⟩,⟨Z721,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4016,(R u65 Z126 65),(R u65 Z126 65)⟩,Z984,(R u37 Z1962 37),(R u128 Z3313 128)⟩,⟨⟨(R Z400 u88 88),Z4084,(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R Z1338 u74 74) u122 122),Z2270,Z3550⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4159,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1545,Z2426,Z3824⟩,⟨Z776,Z1758,(R u121 Z2940 121),Z3942⟩⟩,⟨⟨⟨Z160,Z4033,Z160,Z160⟩,(R u85 Z1065 85),(R u121 Z2093 121),Z3341⟩,⟨⟨Z466,Z4103,Z466,Z466⟩,Z1393,Z2332,Z3619⟩,⟨Z618,Z1572,Z2541,Z3880⟩,⟨Z822,Z1808,(R u58 Z2972 58),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,Z924,(R Z1866 u104 104),Z3155⟩,⟨⟨Z247,Z4054,Z247,Z247⟩,(R u21 Z1133 21),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3451⟩,⟨⟨Z528,Z4125,Z528,Z528⟩,(R u85 Z1475 85),Z2374,Z3708⟩,⟨(R Z693 u16 16),(R (R Z1627 u16 16) u28 28),(R u116 Z2681 116),Z3911⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4000,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,(R u37 Z1908 37),(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z336,Z4071,Z336,Z336⟩,(R u121 Z1268 121),Z2253,Z3510⟩,⟨⟨Z551,Z4143,Z551,Z551⟩,Z1525,Z2401,Z3763⟩,⟨Z742,Z1723,(R Z2775 u56 56),Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1001,(R u37 Z1972 37),Z3321⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4088,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,Z1358,(R u37 Z2278 37),Z3572⟩,⟨⟨Z597,Z4166,Z597,Z597⟩,Z1554,Z2432,Z3854⟩,⟨Z807,Z1770,(R u121 Z2944 121),Z3946⟩⟩,⟨⟨⟨Z173,Z4037,Z173,Z173⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3390⟩,⟨⟨Z473,Z4107,Z473,Z473⟩,Z1424,Z2341,Z3641⟩,⟨Z648,Z1584,Z2594,Z3885⟩,⟨Z830,Z1812,(R u121 Z3037 121),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3970,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),Z1825,Z3052⟩,⟨⟨Z179,Z4042,Z179,Z179⟩,(R u21 Z1080 21),(R (R Z2139 u41 41) u44 44),Z3417⟩,⟨⟨Z512,Z4113,Z512,Z512⟩,Z1432,Z2349,Z3656⟩,⟨Z660,Z1592,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3899⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,Z932,(R u101 Z1890 101),(R (R Z3209 u118 118) u122 122)⟩,⟨⟨Z289,Z4059,Z289,Z289⟩,(R u85 Z1167 85),Z2205,Z3465⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,Z1496,Z2385,Z3724⟩,⟨Z706,Z1635,(R u116 Z2688 116),Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4007,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u101 Z1938 101),(R u128 Z3303 128)⟩,⟨⟨(R Z352 u69 69),Z4077,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1288,Z2260,Z3519⟩,⟨⟨Z558,Z4149,Z558,Z558⟩,Z1536,Z2414,Z3789⟩,⟨Z759,Z1732,(R Z2829 u56 56),Z3933⟩⟩,⟨⟨⟨Z151,Z4025,Z151,Z151⟩,(R u116 Z1031 116),Z2016,Z3327⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2310 101),Z3602⟩,⟨Z611,Z1560,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3863⟩,⟨Z812,Z1782,(R u58 (R u57 Z2950 57) 58),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z896,(R (R Z1843 u44 44) u52 52),(R u128 (R u116 Z3096 116) 128)⟩,⟨⟨Z184,Z4047,Z184,Z184⟩,(R u85 Z1108 85),(R (R Z2167 u74 74) u122 122),Z3432⟩,⟨⟨Z517,Z4117,Z517,Z517⟩,Z1440,Z2362,Z3663⟩,⟨Z671,Z1598,(R u120 (R u116 Z2674 116) 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3993,(R u65 Z65 65),(R u65 Z65 65)⟩,Z941,(R u101 Z1896 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z323 u5 5),Z4064,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1190,Z2219,Z3495⟩,⟨⟨Z543,Z4135,Z543,Z543⟩,Z1504,Z2389,Z3747⟩,⟨(R Z718 u74 74),(R u37 (R u1 Z1666 1) 37),(R u120 (R u116 Z2692 116) 120),Z3921⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4013,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u37 Z1959 37),(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨(R Z375 u16 16),Z4081,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1325,Z2264,Z3525⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,Z1540,Z2421,Z3820⟩,⟨Z773,Z1753,(R u121 Z2937 121),Z3938⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,(R u85 Z1060 85),Z2029,Z3335⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,Z1390,Z2325,Z3616⟩,⟨(R Z615 u74 74),Z1566,(R Z2483 u104 104),Z3873⟩,⟨Z817,Z1796,(R u58 (R u57 Z2954 57) 58),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3979,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u116 Z1858 116),(R u121 Z3143 121)⟩,⟨⟨Z191,Z4051,Z191,Z191⟩,(R u21 Z1130 21),Z2188,Z3437⟩,⟨⟨Z521,Z4122,Z521,Z521⟩,Z1447,Z2368,Z3670⟩,⟨Z690,Z1603,(R u120 (R u116 Z2678 116) 120),Z3908⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3997,(R Z87 u74 74),(R Z87 u74 74)⟩,Z946,Z1905,(R Z3263 u119 119)⟩,⟨⟨Z333,Z4068,Z333,Z333⟩,(R Z1205 u56 56),Z2250,Z3505⟩,⟨⟨Z547,Z4140,Z547,Z547⟩,Z1514,Z2394,Z3759⟩,⟨(R Z722 u74 74),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,(R u37 Z1969 37),Z3317⟩,⟨⟨(R Z401 u104 104),Z4085,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1339 u74 74) u122 122),Z2274,Z3551⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4160,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1546,Z2427,Z3825⟩,⟨Z804,Z1760,(R u121 Z2941 121),Z3943⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u85 Z1066 85),(R u121 Z2096 121),Z3352⟩,⟨⟨Z470,Z4104,Z470,Z470⟩,Z1421,Z2333,Z3620⟩,⟨(R Z643 u5 5),Z1573,(R (R Z2564 u49 49) u52 52),Z3881⟩,⟨Z826,Z1809,(R u121 Z3028 121),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,(R u37 Z1873 37),Z3158⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,(R u21 Z1142 21),(R (R Z2195 u44 44) u59 59),Z3452⟩,⟨⟨Z530,Z4126,Z530,Z530⟩,(R u85 Z1481 85),Z2375,Z3716⟩,⟨(R Z694 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R u120 (R u116 Z2684 116) 120),Z3912⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4001,(R u1 Z91 1),(R u1 Z91 1)⟩,Z962,(R u37 Z1910 37),(R u128 (R u120 Z3298 120) 128)⟩,⟨⟨Z343,Z4072,Z343,Z343⟩,(R u121 Z1271 121),Z2254,Z3512⟩,⟨⟨Z554,Z4145,Z554,Z554⟩,Z1527,Z2408,Z3764⟩,⟨(R Z746 u16 16),Z1724,(R Z2776 u56 56),Z3929⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R (R Z1011 u28 28) u52 52),(R u101 Z1995 101),Z3322⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4089,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,(R (R Z1362 u25 25) u28 28),(R u37 Z2285 37),Z3575⟩,⟨⟨Z598,Z4167,Z598,Z598⟩,Z1556,Z2435,Z3858⟩,⟨Z808,Z1771,(R (R u121 Z2945 121) u122 122),Z3948⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3394⟩,⟨⟨Z474,Z4108,Z474,Z474⟩,Z1425,Z2342,Z3645⟩,⟨Z650,Z1585,Z2613,Z3886⟩,⟨(R u21 (R u1 Z836 1) 21),Z1813,(R u121 Z3038 121),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3971,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),(R (R Z1839 u44 44) u52 52),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z180,Z4043,Z180,Z180⟩,(R u21 Z1081 21),Z2154,Z3424⟩,⟨⟨Z513,Z4114,Z513,Z513⟩,Z1434,Z2354,Z3658⟩,⟨(R Z668 u69 69),Z1595,(R (R Z2619 u52 52) u59 59),Z3900⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z933,(R u101 Z1891 101),Z3211⟩,⟨⟨Z291,Z4060,Z291,Z291⟩,(R u85 Z1169 85),Z2206,Z3467⟩,⟨⟨Z539,Z4132,Z539,Z539⟩,Z1500,Z2386,Z3733⟩,⟨Z707,(R u128 Z1648 128),(R u116 Z2689 116),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4008,(R u1 Z104 1),(R u1 Z104 1)⟩,Z971,(R u101 Z1940 101),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,Z1305,Z2261,Z3521⟩,⟨⟨Z559,Z4151,Z559,Z559⟩,Z1537,Z2415,Z3792⟩,⟨Z764,Z1737,(R Z2830 u56 56),Z3934⟩⟩,⟨⟨⟨Z152,Z4026,Z152,Z152⟩,(R Z1036 u88 88),Z2020,Z3328⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1373,(R u101 Z2311 101),Z3613⟩,⟨(R Z612 u74 74),Z1561,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3864⟩,⟨Z814,Z1785,(R u58 (R u57 Z2951 57) 58),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,Z898,(R (R Z1844 u44 44) u52 52),(R u121 Z3132 121)⟩,⟨⟨Z185,Z4048,Z185,Z185⟩,(R u85 Z1110 85),(R (R Z2168 u74 74) u122 122),Z3433⟩,⟨⟨Z518,Z4118,Z518,Z518⟩,Z1442,Z2365,Z3665⟩,⟨Z677,Z1599,(R u116 Z2675 116),Z3905⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3994,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R u101 Z1898 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4065,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1193,Z2220,Z3496⟩,⟨⟨Z544,Z4136,Z544,Z544⟩,Z1511,Z2390,Z3752⟩,⟨(R Z719 u74 74),(R u37 (R u1 Z1672 1) 37),(R u116 Z2697 116),Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4014,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u37 Z1960 37),(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨(R Z378 u16 16),Z4082,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1336 u122 122),Z2265,Z3545⟩,⟨⟨Z567,Z4157,Z567,Z567⟩,Z1543,Z2424,Z3821⟩,⟨Z774,Z1755,(R u121 Z2938 121),Z3939⟩⟩,⟨⟨⟨Z158,Z4031,Z158,Z158⟩,(R u85 Z1061 85),(R Z2034 u56 56),Z3337⟩,⟨⟨Z462,Z4101,Z462,Z462⟩,Z1391,Z2329,Z3617⟩,⟨Z616,Z1569,(R u121 Z2516 121),Z3874⟩,⟨Z820,Z1799,(R u58 (R u57 Z2955 57) 58),Z3959⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3980,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u116 Z1860 116),(R u121 Z3144 121)⟩,⟨⟨Z192,Z4052,Z192,Z192⟩,(R u21 Z1131 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3439⟩,⟨⟨Z522,Z4123,Z522,Z522⟩,(R u21 Z1449 21),Z2372,Z3672⟩,⟨Z691,Z1605,(R u120 (R u116 Z2679 116) 120),Z3909⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,Z956,(R u37 Z1906 37),(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z334,Z4069,Z334,Z334⟩,(R Z1206 u56 56),Z2251,Z3508⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1515,Z2395,Z3760⟩,⟨(R Z723 u74 74),(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z989,(R u37 Z1970 37),Z3318⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4086,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R (R Z1340 u74 74) u122 122),Z2275,Z3564⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4161,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1550,Z2428,Z3830⟩,⟨Z805,Z1761,(R u121 Z2942 121),Z3944⟩⟩,⟨⟨⟨Z164,Z4035,Z164,Z164⟩,(R u85 Z1068 85),(R u121 Z2100 121),Z3384⟩,⟨⟨Z471,Z4105,Z471,Z471⟩,Z1422,Z2339,Z3632⟩,⟨Z645,Z1580,(R u116 Z2583 116),Z3883⟩,⟨Z827,Z1810,(R u121 Z3029 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,Z927,(R u37 Z1879 37),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z286,Z4056,Z286,Z286⟩,(R u21 Z1143 21),(R (R Z2196 u41 41) u59 59),Z3454⟩,⟨⟨Z531,Z4127,Z531,Z531⟩,(R u85 Z1482 85),Z2379,Z3719⟩,⟨(R Z697 u16 16),(R (R Z1630 u16 16) u64 64),(R u120 (R u116 Z2685 116) 120),Z3913⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,Z967,(R u37 Z1911 37),(R u128 (R u120 Z3299 120) 128)⟩,⟨⟨Z344,Z4073,Z344,Z344⟩,(R u121 Z1274 121),Z2255,Z3514⟩,⟨⟨Z555,Z4146,Z555,Z555⟩,Z1529,Z2409,Z3783⟩,⟨(R Z747 u16 16),Z1726,(R Z2777 u56 56),Z3930⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R (R Z1013 u28 28) u52 52),(R u101 Z1997 101),Z3323⟩,⟨⟨Z406,Z4090,Z406,Z406⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z2299 u41 41) u61 61),Z3577⟩,⟨Z599,Z1557,Z2437,Z3860⟩,⟨Z809,Z1773,(R u58 (R u57 Z2947 57) 58),Z3949⟩⟩,⟨⟨⟨Z175,Z4039,Z175,Z175⟩,Z1076,Z2117,Z3395⟩,⟨⟨Z475,Z4109,Z475,Z475⟩,Z1428,Z2343,Z3649⟩,⟨Z651,Z1586,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3895⟩,⟨(R u21 (R u1 Z842 1) 21),Z1814,(R u121 Z3039 121),Z3967⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
