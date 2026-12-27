import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2752700 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863905425) (lf 15772450916) (lf 123705863905425) (lf 123705863905425)) (lf 1026937276964839618) (lf 136904835899561)) (node (node (lf 24740957921293) (lf 10200834072) (lf 24740957921293) (lf 24740957921293)) (lf 6789194545579406164104) (lf 14966972559) (lf 958547)) (node (node (lf 117108525670533) (lf 1597603) (lf 117108525670533) (lf 117108525670533)) (lf 132503030849681) (lf 14832853147) (lf 141304224751857)) (node (node (lf 981886983952621714) (lf 131953610063926) (lf 981886983952621714) (lf 981886983952621714)) (lf 4094074925) (lf 6510338141) (lf 3473717))) (node (node (node (lf 4630814725) (lf 3342703) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275589) (lf 16913358972) (lf 55528894275589) (lf 55528894275589)) (lf 4899528773) (lf 62129722662957)) (node (node (lf 113810124972175) (lf 16644243480) (lf 113810124972175) (lf 113810124972175)) (lf 1053944579064430754) (lf 123709085573265) (lf 2040039)) (node (node (lf 47832447049751) (lf 16107462768) (lf 47832447049751) (lf 47832447049751)) (lf 11363716799950764785700) (lf 105180088500219139439820828) (lf 3350935)) (node (node (lf 103914654638229) (lf 1925187) (lf 103914654638229) (lf 103914654638229)) (lf 139100905971869) (lf 1153045214564843680) (lf 3473729))) (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 30239321546759) (lf 1679437) (lf 1957999)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 102762974726246480931749908) (lf 8389615675)) (node (node (lf 118209782210711) (lf 126455112319016) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711958) (lf 139103053717709) (lf 3244315)) (node (node (lf 122606218076311) (lf 16107044936) (lf 122606218076311) (lf 122606218076311)) (lf 69823216672799) (lf 129757741613220) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 98965710602256) (lf 40134925950983) (lf 40134925950983)) (lf 26940786663461) (lf 15906480269) (lf 13577312605488510992464)) (node (node (lf 46732801187861) (lf 123155906297886) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 6510272597) (lf 139104060407996)) (node (node (lf 828750302635278472) (lf 12080472116) (lf 828750302635278472) (lf 828750302635278472)) (lf 833265998702641304) (lf 123710025195735) (lf 3162407)) (node (node (lf 53328528777241) (lf 126458199326806) (lf 53328528777241) (lf 53328528777241)) (lf 565315) (lf 57731273269289) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 139653278580836) (lf 319523) (lf 319523)) (lf 1630279) (lf 1117020816129425576)) (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 8560118009301034123400) (lf 62128917192783) (lf 1007667)) (node (node (lf 7822122132367603810436) (lf 14228414548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 132503030800529) (lf 68725987057755) (lf 1157564759124410608)) (node (node (lf 33537319477269) (lf 589891) (lf 33537319477269) (lf 33537319477269)) (lf 8389107757) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 11074084997) (lf 3457393) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 139654083887216) (lf 125906229469349) (lf 125906229469349)) (lf 7047094345) (lf 68726792429613)) (node (node (lf 113811198828687) (lf 10469269532) (lf 113811198828687) (lf 113811198828687)) (lf 7315234853) (lf 132505178579089) (lf 2089175)) (node (node (lf 100615582834835) (lf 16912769148) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447589) (lf 123709890978005) (lf 3514795)) (node (node (lf 8117288054694580748428) (lf 2031811) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1135011022429847708) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3359103) (lf 4764917767) (lf 4764917767)) (lf 88858040197222780681601030) (lf 6241755205) (lf 69826572574799)) (node (node (lf 10134659219) (lf 138548935098396) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 14295793812) (lf 2072701)) (node (node (lf 18143619768329) (lf 16644374568) (lf 18143619768329) (lf 18143619768329)) (lf 12819292327) (lf 9298167940976811278492) (lf 3440925)) (node (node (lf 8191075032088930599054) (lf 117661971955796) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1144019321196298414) (lf 13208364209916567371846) (lf 3490133))) (node (node (node (lf 40133852274697) (lf 116557896908816) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331929636) (lf 6376005711) (lf 13577312604388730732592)) (node (node (lf 99516071190675) (lf 16644292638) (lf 99516071190675) (lf 99516071190675)) (lf 3288719377) (lf 6510272537) (lf 1720444884832075838)) (node (node (lf 50029859676187) (lf 138550545711156) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 140202833862871) (lf 3408169)) (node (node (lf 6509830169) (lf 16644751446) (lf 6509830169) (lf 6509830169)) (lf 1614019) (lf 62129453998121) (lf 3293533)))) (node (node (node (node (lf 1335443) (lf 3309929) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 16644882534) (lf 1368227) (lf 1368227)) (lf 56630687883271) (lf 909419)) (node (node (lf 918828892453707908) (lf 116558433779736) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 53331750395921) (lf 13651140117477859147826)) (node (node (lf 30238650343447) (lf 15033720928) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 68725987057749) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 14362001475) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723570810909) (lf 123710025113761) (lf 3522871))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 139104396091621)) (node (node (lf 82209907429036952849072136) (lf 100066027552796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12685025453) (lf 6107603027) (lf 1761463)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 103366442524820) (lf 121510733455517) (lf 3211529)) (node (node (lf 1302559) (lf 17047249022) (lf 1302559) (lf 1302559)) (lf 4228309039) (lf 107598678076773038304034852) (lf 3375433))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 96218610196615) (lf 14027432133) (lf 110620845065368920025317422)) (node (node (lf 1220629) (lf 92369580261406) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 6376054867) (lf 14020088513050138345532)) (node (node (lf 101715094462601) (lf 12080144436) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 53332690001951) (lf 3490079)) (node (node (lf 1318945) (lf 14227955796) (lf 1318945) (lf 1318945)) (lf 4228358193) (lf 13208364209366475784230) (lf 3473751))) (node (node (node (lf 84122371432583) (lf 126453501706256) (lf 84122371432583) (lf 84122371432583)) (lf 97318121824421) (lf 7449731087) (lf 9445818464107210014928)) (node (node (lf 117110136283283) (lf 11275624488) (lf 117110136283283) (lf 117110136283283)) (lf 3288702993) (lf 5704851481) (lf 141304358887615)) (node (node (lf 120407194837147) (lf 12214403126) (lf 120407194837147) (lf 120407194837147)) (lf 12685107355) (lf 140202833862815) (lf 3162411)) (node (node (lf 88521357631633) (lf 126458870415456) (lf 88521357631633) (lf 88521357631633)) (lf 55531042054213) (lf 132506789404901) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3162479) (lf 1409359877) (lf 1409359877)) (node (lf 29139809902597) (lf 16108052592) (lf 29139809902597) (lf 29139809902597)) (lf 1035945575865442498) (lf 1958123)) (node (node (lf 9961593105863934074886) (lf 126454038577176) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 62127843385361) (lf 7852564565)) (node (node (lf 30238650327059) (lf 15436374118) (lf 30238650327059) (lf 30238650327059)) (lf 3691405331) (lf 68725987057693) (lf 3260675)) (node (node (lf 86322065875085) (lf 15301640259) (lf 86322065875085) (lf 86322065875085)) (lf 139100906021045) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113556504708) (lf 1695939) (lf 139104127590605)) (node (node (lf 7674566190327676371080) (lf 116558702215196) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218149) (lf 1744981) (lf 141303956185273)) (node (node (lf 100615985488019) (lf 116559507521576) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 123709890928797) (lf 3178773)) (node (node (lf 86441664369572614550765582) (lf 15301640264) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8523341855) (lf 130307497435301) (lf 3195211))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 46731190542357) (lf 13087522846) (lf 46731190542357) (lf 46731190542357)) (lf 16040452263) (lf 5839052823) (lf 139104127525053)) (node (node (lf 6789122479188201341064) (lf 117659824472116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 69825364418639) (lf 3195173)) (node (node (lf 2214846489) (lf 138552693194836) (lf 2214846489) (lf 2214846489)) (lf 1441185969645944864) (lf 57731273498697) (lf 3211609))) (node (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (lf 97318121808009) (lf 14027448463) (lf 9445818464106941382832)) (node (node (lf 99516071190661) (lf 12215148598) (lf 99516071190661) (lf 99516071190661)) (lf 62125695639569) (lf 6376104027) (lf 141304359002337)) (node (node (lf 837756402579759250) (lf 125356540198966) (lf 837756402579759250) (lf 837756402579759250)) (lf 4094124085) (lf 9371954918371161194654) (lf 3326251)) (node (node (lf 123705863954577) (lf 16644833376) (lf 123705863954577) (lf 123705863954577)) (lf 97926090784102505085681668) (lf 132506789404841) (lf 3391845))))) (node (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 1008894837821505680) (lf 131956697071716) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 954875284410613892) (lf 136905372803241)) (node (node (lf 42333143965709) (lf 10939990040) (lf 42333143965709) (lf 42333143965709)) (lf 8560118009301034123428) (lf 8781650092566125265038) (lf 958515)) (node (node (lf 117110136348821) (lf 589859) (lf 117110136348821) (lf 117110136348821)) (lf 97318390276241) (lf 14967070875) (lf 141304224751841)) (node (node (lf 1286173) (lf 16644489270) (lf 1286173) (lf 1286173)) (lf 4094074909) (lf 6510338081) (lf 3506485))) (node (node (node (lf 78582687194285503361908741) (lf 3375473) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88255274378863047984037892) (lf 17047576702) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 40136939708425) (lf 68727060930637)) (node (node (lf 113811198713999) (lf 138548666662936) (lf 113811198713999) (lf 113811198713999)) (lf 3288703013) (lf 132505178595473) (lf 2040023)) (node (node (lf 47832446984199) (lf 2031651) (lf 47832446984199) (lf 47832446984199)) (lf 11363716799950764785684) (lf 105181121531399715726983196) (lf 3416479)) (node (node (lf 121508719763613) (lf 16107044931) (lf 121508719763613) (lf 121508719763613)) (lf 139100905906333) (lf 1153045214430625952) (lf 3506497))) (node (node (node (lf 2617368583) (lf 3441021) (lf 2617368583) (lf 2617368583)) (lf 56628540153895) (lf 5436448837) (lf 69826572574823)) (node (node (lf 1543675923) (lf 15771861020) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 121510330671253) (lf 8523833435)) (node (node (lf 7896026205551422750854) (lf 11275165736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1396146124410372118) (lf 121510330736797) (lf 3277083)) (node (node (lf 105014032031887) (lf 2031688) (lf 105014032031887) (lf 105014032031887)) (lf 69823216607263) (lf 1062977070777794724) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 100065222246416) (lf 22541666164741) (lf 22541666164741)) (lf 26940786663433) (lf 8707854109071898083468) (lf 13577312605488510992432)) (node (node (lf 46732801122309) (lf 125354929586206) (lf 46732801122309) (lf 46732801122309)) (lf 3288719401) (lf 5839167561) (lf 1153060608667254972)) (node (node (lf 828750302635262088) (lf 15772057652) (lf 828750302635262088) (lf 828750302635262088)) (lf 1116994424628740264) (lf 140202833862875) (lf 3227943)) (node (node (lf 2214830097) (lf 14362173526) (lf 2214830097) (lf 2214830097)) (lf 581699) (lf 62129454227529) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 15435915366) (lf 417827) (lf 417827)) (lf 56630151028807) (lf 1117024664621465768)) (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (lf 8560118009301034107016) (lf 53331750395977) (lf 811091)) (node (node (lf 7822230220957683957892) (lf 14362001443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 797232803100295312) (lf 68725718605909) (lf 1157564759124410592)) (node (node (lf 51129505521685) (lf 1597512) (lf 51129505521685) (lf 51129505521685)) (lf 8389107741) (lf 123710025212113) (lf 3424567))) (node (node (node (lf 13221568645) (lf 3482023) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 16913465468) (lf 99517413499013) (lf 99517413499013)) (lf 5436416009) (lf 110016382146554406048989228)) (node (node (lf 927837190414786694) (lf 10940022812) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 132506252353681) (lf 2089143)) (node (node (lf 118207768879251) (lf 17046683683) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447573) (lf 139103322218715) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 16912449603) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 107598678076773038304280644) (lf 3227973))) (node (node (node (lf 4765048839) (lf 3383707) (lf 4765048839) (lf 4765048839)) (lf 88859811084653856798556166) (lf 7315497029) (lf 69826572574767)) (node (node (lf 10403094675) (lf 139648446742556) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 120960574849172) (lf 14020088513050675347548)) (node (node (lf 88520954929301) (lf 138549740404776) (lf 88520954929301) (lf 88520954929301)) (lf 855785096552431766) (lf 1826911) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 123159530176596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019321196298398) (lf 13208364209916567371814) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 117657408552976) (lf 40134926016521) (lf 40134926016521)) (lf 10920940888539839889416) (lf 7449747535) (lf 132507057856721)) (node (node (lf 117108257235091) (lf 138549069316126) (lf 117108257235091) (lf 117108257235091)) (lf 7583703087) (lf 5839069209) (lf 1720444884831944766)) (node (node (lf 10404369013426366930962) (lf 139650057355316) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4094124083) (lf 123710025162911) (lf 3424553)) (node (node (lf 6509830161) (lf 138552827412566) (lf 6509830161) (lf 6509830161)) (lf 1630403) (lf 13282160193960349040712) (lf 3211615)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 98530627489893313900199942) (lf 876643)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 62127843418129) (lf 8389566565)) (node (node (lf 47830836387863) (lf 15301640227) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 53332555767837) (lf 3195139)) (node (node (lf 88521223397525) (lf 14362894422) (lf 88521223397525) (lf 88521223397525)) (lf 68723570745373) (lf 141302345474257) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855906) (lf 1695949) (lf 132507057823917)) (node (node (lf 82209907429036952849055752) (lf 10469531676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 5704933395) (lf 17249018089)) (node (node (lf 100615582834823) (lf 11274838056) (lf 100615582834823) (lf 100615582834823)) (lf 101167217803412) (lf 139103053766813) (lf 3244303)) (node (node (lf 52228882882575) (lf 14227767368) (lf 52228882882575) (lf 52228882882575)) (lf 4228309023) (lf 130307766132933) (lf 3408201))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 127005338443943) (lf 14832771277) (lf 110621361574202983892762670)) (node (node (lf 29139004465171) (lf 98966650126366) (lf 29139004465171) (lf 29139004465171)) (lf 11879702671) (lf 5839151127) (lf 114852565098911132447113276)) (node (node (lf 101715631349909) (lf 13087703092) (lf 101715631349909) (lf 101715631349909)) (lf 101717107875993) (lf 69825498701855) (lf 3522847)) (node (node (lf 18144022470681) (lf 15772319828) (lf 18144022470681) (lf 18144022470681)) (lf 1441185969645944864) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 92918464454791) (lf 15771762704) (lf 92918464454791) (lf 92918464454791)) (lf 101716705222823) (lf 14027448519) (lf 9445818464107210014896)) (node (node (lf 86321931657349) (lf 12080021539) (lf 86321931657349) (lf 86321931657349)) (lf 7583703085) (lf 6510157849) (lf 1153061708313116862)) (node (node (lf 102814874558611) (lf 116560447045686) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 122610245099679) (lf 3244331)) (node (node (lf 123705863954589) (lf 15033262176) (lf 123705863954589) (lf 123705863954589)) (lf 55530236715013) (lf 136904835916005) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 2031723) (lf 55528894308389) (lf 55528894308389)) (lf 1035941177349128326) (lf 1941613)) (node (node (lf 87420906365063) (lf 10201423896) (lf 87420906365063) (lf 87420906365063)) (lf 1925295) (lf 62128917192721) (lf 7852564533)) (node (node (lf 47832446984211) (lf 876579) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 68725718556749) (lf 3293443)) (node (node (lf 103914386186389) (lf 15302418532) (lf 103914386186389) (lf 103914386186389)) (lf 139100906021021) (lf 1013431976714698912) (lf 3375425))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 1794255) (lf 8855504637150434525356)) (node (node (lf 7674638256168252850316) (lf 117658213859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12684992653) (lf 6241820693) (lf 140754200363192)) (node (node (lf 118208171532435) (lf 117659019165736) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680295) (lf 139103322218701) (lf 3277079)) (node (node (lf 88521357615255) (lf 15435874376) (lf 88521357615255) (lf 88521357615255)) (lf 69823216705591) (lf 129757943210180) (lf 3244363))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 8486322021408760414342) (lf 15906480325) (lf 9372022478413690945710)) (node (node (lf 29138736029701) (lf 10603790366) (lf 29138736029701) (lf 29138736029701)) (lf 12819226767) (lf 52232641372183) (lf 140754468831452)) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (lf 136901614280873) (lf 69825364418591) (lf 3227941)) (node (node (lf 2214846481) (lf 139652204838996) (lf 2214846481) (lf 2214846481)) (lf 175926021586976) (lf 57731273498665) (lf 3227993))) (node (node (node (lf 92919001325701) (lf 139647641436176) (lf 92919001325701) (lf 92919001325701)) (lf 128104984289445) (lf 16040714439) (lf 9445818463007429755056)) (node (node (lf 117108257235077) (lf 548899) (lf 117108257235077) (lf 117108257235077)) (lf 7583703057) (lf 8255152219) (lf 141304358969585)) (node (node (lf 981871590655615122) (lf 126456051843126) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124061) (lf 9371954918370892693662) (lf 3375413)) (node (node (lf 88521223381137) (lf 138553498501216) (lf 88521223381137) (lf 88521223381137)) (lf 125908377247941) (lf 136904835915945) (lf 3424613))))) (node (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 16644866148) (lf 1335331) (lf 1335331)) (lf 1026932878448541828) (lf 1117024664621465828)) (node (node (lf 86321394720901) (lf 92369177608216) (lf 86321394720901) (lf 86321394720901)) (lf 8560081976655523119240) (lf 1712209) (lf 1007715)) (node (node (lf 117110136283269) (lf 1335368) (lf 117110136283269) (lf 117110136283269)) (lf 132503030833321) (lf 122060556427418) (lf 141304224686305)) (node (node (lf 51129237069845) (lf 138550679928886) (lf 51129237069845) (lf 51129237069845)) (lf 8389107765) (lf 6510321697) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3408241) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 16644964464) (lf 99517413531813) (lf 99517413531813)) (lf 5436416071) (lf 68727060930605)) (node (node (lf 113810124955783) (lf 139648178307096) (lf 113810124955783) (lf 113810124955783)) (lf 4094042157) (lf 132506252353741) (lf 2039991)) (node (node (lf 84023517438318590189256710) (lf 2031779) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363716796102272647188) (lf 105181121531399715726917660) (lf 3449251)) (node (node (lf 121508719730829) (lf 16107724912) (lf 121508719730829) (lf 121508719730829)) (lf 851282596235411612) (lf 6913040483) (lf 3522881))) (node (node (node (lf 4764852231) (lf 3473789) (lf 4764852231) (lf 4764852231)) (lf 56628540203047) (lf 6241787981) (lf 62129856897103)) (node (node (lf 1812111379) (lf 131951865233436) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 14765695172) (lf 8523833403)) (node (node (lf 1253401) (lf 15771959336) (lf 1253401) (lf 1253401)) (lf 1396149973036613654) (lf 139103053717661) (lf 3326235)) (node (node (lf 122606218043535) (lf 16912449608) (lf 122606218043535) (lf 122606218043535)) (lf 105015911309471) (lf 1892455) (lf 3391829))) (node (node (node (lf 40134925950981) (lf 9664225296) (lf 40134925950981) (lf 40134925950981)) (lf 57727649128485) (lf 1695823) (lf 13577312605488510795824)) (node (node (lf 83418980732527781374738436) (lf 126454441230366) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941189333009) (lf 5839167513) (lf 2089087)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 1116994424628641944) (lf 123710025195679) (lf 3309863)) (node (node (lf 6509830173) (lf 15772336214) (lf 6509830173) (lf 6509830173)) (lf 680003) (lf 62129454227497) (lf 3178845)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 811043) (lf 15772467302) (lf 811043) (lf 811043)) (lf 56630687899719) (lf 1925227)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 385069) (lf 62127843418185) (lf 811059)) (node (node (lf 1237015) (lf 14362632278) (lf 1237015) (lf 1237015)) (lf 1080961229026328744) (lf 51133398294557) (lf 1157564759124345056)) (node (node (lf 85837127663781805736280084) (lf 14227767363) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33538661785629) (lf 141302345490653) (lf 3473719))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 17047683198) (lf 125906229502117) (lf 125906229502117)) (lf 99135754491495030974873608) (lf 110016824881924623630434348)) (node (node (lf 927837191354310790) (lf 92369446043676) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234829) (lf 1080978823360118928) (lf 1892567)) (node (node (lf 87421443301511) (lf 17046986878) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 123709890977949) (lf 3383707)) (node (node (lf 8117414157133615939724) (lf 16913031292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228341815) (lf 107598678076773038304280612) (lf 3293509))) (node (node (node (lf 9597689991) (lf 3408255) (lf 9597689991) (lf 9597689991)) (lf 88859811120685952352403462) (lf 7315628109) (lf 69826438291535)) (node (node (lf 10403111059) (lf 10603487262) (lf 10403111059) (lf 10403111059)) (lf 7449468943) (lf 120960574849172) (lf 14020088513050675347516)) (node (node (lf 101715094462613) (lf 139649252048936) (lf 101715094462613) (lf 101715094462613)) (lf 101717107974313) (lf 69825498701915) (lf 3359007)) (node (node (lf 8191210140627843104910) (lf 125358553464916) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1144019321196232862) (lf 13208337187768711561254) (lf 3359063))) (node (node (node (lf 40134926082057) (lf 123154966773776) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331929608) (lf 7449731143) (lf 141303419347121)) (node (node (lf 99516339626131) (lf 139648580960286) (lf 99516339626131) (lf 99516339626131)) (lf 3288703017) (lf 6510256201) (lf 1720444884026638398)) (node (node (lf 87421711769747) (lf 12214362166) (lf 87421711769747) (lf 87421711769747)) (lf 94905178124558541550665754) (lf 140202833862863) (lf 3457321)) (node (node (lf 87046200935750735069642768) (lf 139652339056726) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1613893) (lf 13282160193960348811304) (lf 3318163)))) (node (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 29140078370853) (lf 139653412798566) (lf 29140078370853) (lf 29140078370853)) (lf 127008023109831) (lf 1007723)) (node (node (lf 25840603766799) (lf 123155503644696) (lf 25840603766799) (lf 25840603766799)) (lf 1532077) (lf 62128917192777) (lf 8389566549)) (node (node (lf 30238247673863) (lf 15302156388) (lf 30238247673863) (lf 30238247673863)) (lf 3557187603) (lf 68725987057741) (lf 3227907)) (node (node (lf 103914654638235) (lf 15033172035) (lf 103914654638235) (lf 103914654638235)) (lf 95509714816837451367415836) (lf 141302345474209) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 1679555) (lf 139104396091597)) (node (node (lf 79724190736521) (lf 13087506460) (lf 79724190736521) (lf 79724190736521)) (lf 12684992677) (lf 5839151123) (lf 17249018041)) (node (node (lf 118207768879239) (lf 13087604776) (lf 118207768879239) (lf 118207768879239)) (lf 103366241058964) (lf 123709890928845) (lf 3457297)) (node (node (lf 86441664369572614550798358) (lf 14362001480) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341879) (lf 130307766132901) (lf 3490121))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (lf 100616656707719) (lf 15906513101) (lf 140203907735759)) (node (node (lf 46732801122323) (lf 100066161770526) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 6376054855) (lf 14020088509751603462204)) (node (node (lf 101715094446217) (lf 12080185396) (lf 101715094446217) (lf 101715094446217)) (lf 136901614297257) (lf 69825364451415) (lf 3293473)) (node (node (lf 18144022470673) (lf 131955623329876) (lf 18144022470673) (lf 18144022470673)) (lf 175926021685296) (lf 1908841) (lf 3539287))) (node (node (node (lf 92919001325703) (lf 131951059927056) (lf 92919001325703) (lf 92919001325703)) (lf 128104984289447) (lf 14966989007) (lf 8892402629997261095088)) (node (node (lf 99516339658901) (lf 12080930868) (lf 99516339658901) (lf 99516339658901)) (lf 3288670225) (lf 1549285556453179416) (lf 141304359002361)) (node (node (lf 120407060603027) (lf 117659958689846) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637210) (lf 140202699612319) (lf 3260715)) (node (node (lf 88521357598865) (lf 15772418144) (lf 88521357598865) (lf 88521357598865)) (lf 55531042086981) (lf 128108608659625) (lf 3539297)))) (node (node (node (node (lf 2483200005) (lf 3244399) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969221) (lf 2031851) (lf 55528088969221) (lf 55528088969221)) (lf 1035945575395639430) (lf 68727060930661)) (node (node (lf 113809185431687) (lf 15771828248) (lf 113809185431687) (lf 113809185431687)) (lf 1532067) (lf 101553310987325458780586000) (lf 7852433461)) (node (node (lf 30238650327047) (lf 1925283) (lf 30238650327047) (lf 30238650327047)) (lf 33538661834789) (lf 68725718556701) (lf 3318163)) (node (node (lf 103914386186381) (lf 15435874371) (lf 103914386186381) (lf 103914386186381)) (lf 103915996946589) (lf 1153045214564941984) (lf 3408193))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (lf 30239724216359) (lf 1794243) (lf 9298240007368015970476)) (node (node (lf 7674638256168252850312) (lf 123155772080156) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906349229) (lf 5704818709) (lf 8523849851)) (node (node (lf 100615985488007) (lf 123156577386536) (lf 100615985488007) (lf 100615985488007)) (lf 11437260579116744491030) (lf 123709890863261) (lf 3293463)) (node (node (lf 122606352326807) (lf 876616) (lf 122606352326807) (lf 122606352326807)) (lf 69823216705567) (lf 129757943210148) (lf 3260747))) (node (node (node (lf 7305658333200028598407) (lf 9663963152) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8486322024707295297670) (lf 13758931085) (lf 1974385)) (node (node (lf 46732801155093) (lf 116558836432926) (lf 46732801155093) (lf 46732801155093)) (lf 16040452239) (lf 12617996332616565440534) (lf 140754468831420)) (node (node (lf 828750302635278484) (lf 125356405981236) (lf 828750302635278484) (lf 828750302635278484)) (lf 136901614280857) (lf 69825364353055) (lf 3260709)) (node (node (lf 6509830175) (lf 123159664394326) (lf 6509830175) (lf 6509830175)) (lf 175925887369248) (lf 62129454243913) (lf 3277145))) (node (node (node (lf 92919001391241) (lf 85772107743256) (lf 92919001391241) (lf 92919001391241)) (lf 128104447385737) (lf 13893165199) (lf 1007733)) (node (node (lf 117110136316053) (lf 1597475) (lf 117110136316053) (lf 117110136316053)) (lf 97318524493969) (lf 104576584825608357357961242) (lf 141304358969569)) (node (node (lf 981886983952629915) (lf 12214689846) (lf 981886983952629915) (lf 981886983952629915)) (lf 8389107771) (lf 9371950412022486253726) (lf 3391797)) (node (node (lf 123705863938201) (lf 139653010145376) (lf 123705863938201) (lf 123705863938201)) (lf 117111747289221) (lf 136905372803301) (lf 3457381))))) (node (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 138553766936676) (lf 303139) (lf 303139)) (lf 1026937276495052932) (lf 1080992019110461608)) (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 8560118005452542083208) (lf 62127843434569) (lf 1007699)) (node (node (lf 6641530511650192507012) (lf 14227767331) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 1810525) (lf 141303956250849)) (node (node (lf 51131384569883) (lf 139650191573046) (lf 51131384569883) (lf 51131384569883)) (lf 4094009373) (lf 6510223393) (lf 3359031))) (node (node (node (lf 10000343173) (lf 3441009) (lf 10000343173) (lf 10000343173)) (node (lf 99517145063557) (lf 138554572243056) (lf 99517145063557) (lf 99517145063557)) (lf 44535120437257) (lf 68726792429645)) (node (node (lf 113811198697607) (lf 86871887822876) (lf 113811198697607) (lf 113811198697607)) (lf 7315267629) (lf 123709085556881) (lf 2089191)) (node (node (lf 87421443301523) (lf 16912449571) (lf 87421443301523) (lf 87421443301523)) (lf 11363716799950764670996) (lf 105181121531399715324264476) (lf 3457285)) (node (node (lf 6936696433977169445004) (lf 2031683) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1135011022429913260) (lf 1876069) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 56628540137479) (lf 7315529805) (lf 62129856897071)) (node (node (lf 82814444134824463330082835) (lf 16644276252) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449485359) (lf 14765695124) (lf 8255135803)) (node (node (lf 18143619768341) (lf 131952670539816) (lf 18143619768341) (lf 18143619768341)) (lf 11437260579116744491030) (lf 139103053652125) (lf 3391773)) (node (node (lf 7010483411371519295630) (lf 17046683720) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 105015642808479) (lf 61029942616163) (lf 3424597))) (node (node (node (lf 22541666230281) (lf 9664266256) (lf 22541666230281) (lf 22541666230281)) (lf 10920688686960707141640) (lf 5436465223) (lf 13577312605488242360368)) (node (node (lf 86321931657363) (lf 131951999451166) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 6510272585) (lf 1720444884832075870)) (node (node (lf 32437673631771) (lf 16644472884) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 123710025162959) (lf 3375401)) (node (node (lf 2214797329) (lf 131955757547606) (lf 2214797329) (lf 2214797329)) (lf 811075) (lf 57731139051561) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3260777) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 131956831289446) (lf 1351843) (lf 1351843)) (lf 56630687948871) (lf 893035)) (node (node (lf 774704907479523460) (lf 10201137176) (lf 774704907479523460) (lf 774704907479523460)) (lf 10994736881380318609442) (lf 62128917192781) (lf 679987)) (node (node (lf 30238247673875) (lf 15033172003) (lf 30238247673875) (lf 30238247673875)) (lf 1080961229026328720) (lf 68725718605853) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 14228676692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723570810925) (lf 141302345490641) (lf 3506487))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 139654889193596) (lf 125906229436549) (lf 125906229436549)) (lf 745549) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 11879686309) (lf 5839167571) (lf 1892535)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 103366442524836) (lf 139103053766869) (lf 3178761)) (node (node (lf 8117414157133615890572) (lf 17046683715) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 8523341883) (lf 107598678058756990325784612) (lf 3227975))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 100617059377319) (lf 7315496973) (lf 69826438291503)) (node (node (lf 84672462880915) (lf 10940039198) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 1761367) (lf 14020088513050675216444)) (node (node (lf 101715631349911) (lf 100067638165556) (lf 101715631349911) (lf 101715631349911)) (lf 101717107974297) (lf 69825498701911) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 126458065109076) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1144019320927797406) (lf 13208364209916567142438) (lf 3424599))) (node (node (node (lf 79791760533807327459983364) (lf 125353990062096) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10920940892388331913224) (lf 7449862223) (lf 141303419314353)) (node (node (lf 117108525670547) (lf 11274616867) (lf 117108525670547) (lf 117108525670547)) (lf 26941055115281) (lf 6510256153) (lf 17249067199)) (node (node (lf 102815008792731) (lf 13087719478) (lf 102815008792731) (lf 102815008792731)) (lf 12819341499) (lf 123710025097375) (lf 3522857)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 55530505183301) (lf 13282160193960214593576) (lf 3375457)))) (node (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 16107044971) (lf 55528357437477) (lf 55528357437477)) (lf 118211393151111) (lf 1941739)) (node (node (lf 43432789811215) (lf 125354526933016) (lf 43432789811215) (lf 43432789811215)) (lf 1925293) (lf 53331750363153) (lf 8389566517)) (node (node (lf 47832447000599) (lf 15435874339) (lf 47832447000599) (lf 47832447000599)) (lf 3959873587) (lf 53332555702301) (lf 3252619)) (node (node (lf 121506840682651) (lf 15033983072) (lf 121506840682651) (lf 121506840682651)) (lf 103916399665309) (lf 141302345375905) (lf 3277117))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 8412526037914533249156) (lf 1794253) (lf 139104396091565)) (node (node (lf 6493974569610265067656) (lf 10469572636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11611185293) (lf 6107586579) (lf 16712016057)) (node (node (lf 118209782161559) (lf 11274879016) (lf 118209782161559) (lf 118209782161559)) (lf 846777897163456660) (lf 139103322218709) (lf 3490067)) (node (node (lf 86441664369572614550798350) (lf 15033172040) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 8523341871) (lf 128108474179749) (lf 3162443))) (node (node (node (lf 11208417415) (lf 83572547584016) (lf 11208417415) (lf 11208417415)) (lf 8486322024707362447522) (lf 14027432077) (lf 132507191861423)) (node (node (lf 29139004497941) (lf 10603749406) (lf 29139004497941) (lf 29139004497941)) (lf 11745419407) (lf 6376054807) (lf 141304224522429)) (node (node (lf 101715631349897) (lf 116560312827956) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297241) (lf 69825364451359) (lf 3178789)) (node (node (lf 2214846493) (lf 16644735060) (lf 2214846493) (lf 2214846493)) (lf 175926021685280) (lf 62129454243941) (lf 3178841))) (node (node (node (lf 84122371432581) (lf 16644177936) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222821) (lf 16040730831) (lf 9445818464107209818288)) (node (node (lf 117108525703317) (lf 12214255651) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 1549291054011318296) (lf 141304359002353)) (node (node (lf 102815008776339) (lf 123157516910646) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 122609976598687) (lf 3309867)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 55531042021381) (lf 136905372803303) (lf 3375461)))) (node (node (node (node (lf 4630683653) (lf 3285391) (lf 4630683653) (lf 4630683653)) (node (lf 55528894341157) (lf 16912449643) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 62129722662989)) (node (node (lf 96217938927759) (lf 131951596797976) (lf 96217938927759) (lf 96217938927759)) (lf 1925307) (lf 132506252353743) (lf 2089209)) (node (node (lf 47830836371463) (lf 16107044899) (lf 47830836371463) (lf 47830836371463)) (lf 11363464594523139899412) (lf 68725718491165) (lf 3326211)) (node (node (lf 121508719730843) (lf 15436636262) (lf 121508719730843) (lf 121508719730843)) (lf 139100905971885) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (lf 56628003282983) (lf 1053962173398220994) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 125354795368476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 15906218125) (lf 7852433429) (lf 8389615707)) (node (node (lf 118208171532423) (lf 125355600674856) (lf 118208171532423) (lf 118208171532423)) (lf 1396149973036711974) (lf 139103322218653) (lf 3162395)) (node (node (lf 87421577519247) (lf 1925192) (lf 87421577519247) (lf 87421577519247)) (lf 69823216672815) (lf 127558718357668) (lf 3293515))) (node (node (node (lf 1122313) (lf 92368640737296) (lf 1122313) (lf 1122313)) (lf 1384489) (lf 15906611405) (lf 62129856946225)) (node (node (lf 29139004465157) (lf 117658348077086) (lf 29139004465157) (lf 29139004465157)) (lf 8781505959783715618958) (lf 122060220711062) (lf 140754468700348)) (node (node (lf 828746454143238280) (lf 126455917625396) (lf 828746454143238280) (lf 828746454143238280)) (lf 136901614182553) (lf 105784551419033653416149022) (lf 3309861)) (node (node (lf 2214830105) (lf 125358687682646) (lf 2214830105) (lf 2214830105)) (lf 1597507) (lf 62129454243881) (lf 3293529))) (node (node (node (lf 756683911430455428) (lf 86871619387416) (lf 756683911430455428) (lf 756683911430455428)) (lf 128105521225897) (lf 16040845519) (lf 958563)) (node (node (lf 99516339626117) (lf 1335363) (lf 99516339626117) (lf 99516339626117)) (lf 132503030849705) (lf 14967087323) (lf 141304358904033)) (node (node (lf 981886983818403986) (lf 15772074038) (lf 981886983818403986) (lf 981886983818403986)) (lf 68723570860061) (lf 1843297) (lf 3424565)) (node (node (lf 123705863938193) (lf 126459138850916) (lf 123705863938193) (lf 123705863938193)) (lf 125908377182341) (lf 132506789388457) (lf 3539301))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28c60eb83b307ad 0x1b84519c545118d 0xcda51ac3770706 0x8ae07f822b073a) (w 0x1baa51bc227066d 0x28ee1e08a398d7a 0x1fe2343c6870dd5 0x28f641287f99082)) (q (w 0xc4434e80dd0645 0x1f3642587cc947f 0x28ea520c84b0f0d 0x210441f4a438aa6) (w 0xefc11e833e948b 0x1d5c3b98223051e 0x1c3c38a87110e2e 0x190c3744a478002))) (q (q (w 0x18c401a84049493 0x292e36d84c5098e 0x64e0c980cb02f1 0x6a40d783710301) (w 0x1bac3448340949b 0x1ca4427878f149f 0x1c963e787d30e4a 0x1d443b82f51291)) (q (w 0x159421f4a5180e2 0xc441a04a538ade 0x212c4244a558242 0x1bac52cc83d14af) (w 0x296e35e855b0d9e 0x2976093812d0029 0x1b2c52fca451049 0x7dc0b04a618cc2)))) (q (q (q (w 0x29962d285c894c7 0x131a533c8410e8d 0x1b745174a6981fa 0x1dfc41b874894d7) (w 0x29b6420879c8e93 0x20ec3dc47478e8e 0x212442587ee8f73 0x1cb4417869094df)) (q (w 0x29c637a86ba905f 0x29ce1ac835d1291 0x1dfa53ac1f702b5 0x29043bd477f906e) (w 0x1fc63f987f094ef 0x1f1a53cca6d0ef9 0xd7c4b347c7906e 0xa82539ca73125e))) (q (q (w 0x83c11282291402 0x29ee1da86ea844b 0x1b7a53ec84b0f35 0x212c41e4a7f8df2) (w 0x2a0e520879a9503 0x22b2542c3db067e 0x22e2543c8c706be 0x722544c8af01fa)) (q (w 0x1e1c19f4a8b83de 0x2a3e188831e951b 0xc7e1938683063d 0x1a7c193c6a313d9) (w 0x24e407e892e9523 0x2a5642588229527 0x3f44eb4a979002 0x1c7439e4a9992ce))))) (q (q (q (q (w 0x1cf654183da8e3b 0x25a2394c7290e95 0x276a3a5c9d901fa 0x1efa54dc96b01fa) (w 0xa3c21887770fda 0x2a7e35189b4953b 0xddc36f4aa19386 0xa3c39087789547)) (q (w 0x2a9612a834a8ef3 0x1b7a553c68d0b5d 0x29bc51d4aa98742 0x3dc4ab4a6f8b12) (w 0x131a544ca8901ea 0x21043be4aab8a8a 0x24944d48014955b 0xd4c1af89829353))) (q (q (w 0x2ac631a86e2955f 0x1fcc3c14ab38a8e 0x93c1a54ab58f92 0x29f653e8848849f) (w 0x29e41ee4ab787b6 0x1f263f987c89573 0x2aee0fe81ef11c1 0x56a55ec61b0dc5)) (q (w 0x15ac26f4abf83fa 0x2b0e42588009583 0x1b0c3754ac58fee 0x2b1656285cc958f) (w 0xa3a564c53b0b31 0x14dc53f47778eee 0x7dc2b885a094ff 0x24f41af89f89597)))) (q (q (q (w 0x212654a8848959b 0x1ba254ac5010b39 0x14fc5544acf9092 0x5d60ba850495a3) (w 0x52569ca7d1491 0x4ac467c8cf11b2 0x237a46cc131026a 0x2364486899314ba)) (q (w 0x242452e88dc91b3 0x2a0c1eb4a5d931e 0x2b5e3bf884295ab 0x1b3a56cc8371085) (w 0x2ae418f4adb95ae 0x1b3a55cc21b05ee 0x2a0c19e4add8a0e 0x20f219ec3b31462))) (q (q (w 0x16143674adf9482 0x212c3cd883d07ae 0x1af41da833f0f0e 0x1b3c56f833e95c3) (w 0x255a56fc6bd076a 0x2222571c89106ba 0x253a572c88706a2 0x2b96572835706ba)) (q (w 0x2b9e44784ed1121 0xf5a574c3b5067d 0x2b5419f4aeb8f36 0x29b441f4aed876a) (w 0x1da2578c3d715df 0x58a579c77d1082 0x20dc3cf4af581e6 0x116c31e4af78ed6)))))) (q (q (q (q (q (w 0x139c27089b295f3 0x137439587d495f7 0x1a5c5704afd8f22 0x1ee440d4ae1870a) (w 0x1f3a40dc6510862 0x20dc3c547cf906e 0x1bac19f878b909e 0x2c06035885695ff)) (q (w 0x1dcc581c8350e29 0xae431e4b058002 0xa82583c5bb0b7e 0x20dc3b54b09873e) (w 0x2c261cc8b088ed7 0x10c40008b030f75 0x1c8c41f86ce9607 0x2c3618883209617))) (q (q (w 0x16b2587c83f0d99 0x1cb45464b118d0a 0x2a161da8a848e5b 0x14ce0b885330a09) (w 0xcfa546c3b507b5 0xc4419f4b138d1a 0xe6c1d182a0962b 0x7241b983c88747)) (q (w 0x1c8438f43c9839e 0xacc3368af88e3f 0x8a42de828b0b7e 0x1a2c2d5472186b6) (w 0x1f4e3f987d295f3 0x2c5258bc0ed0661 0xed457f4b19876a 0x154c1e08afe9637)))) (q (q (q (w 0x179c2d74b1d8d7a 0x20f43674b1f8436 0x2c8e57886ce9643 0xc8c592ca7907ad) (w 0x19e41598670964f 0x2ca6338863f0567 0xf74595caef0d99 0x9b2596c3850d2e)) (q (w 0x18943664b2f85ee 0x2c3e3918b0e9663 0x1b323dac7f30f69 0xc445764b338cbe) (w 0x2cde3e38842966b 0x1c5638b87150001 0x270238bc16f0395 0x257259cc9b90c3a))) (q (q (w 0x1b2a59dc95507e2 0x1cac3b74b3d8896 0x1e4639587908edf 0x1cac3c24b3f867e) (w 0x2c16582828e8f0b 0xcca5a0c22d065d 0x1dcc1474b4386a2 0x2d1634285aa8ee7)) (q (w 0xa823ddc7bb0861 0x1b525a3c39d072e 0x20ac4144b4995de 0x2d2e0b885049053) (w 0xad411945758aea 0x36445b43298652 0x2d363fc876881b3 0x1e94334872b1059))))) (q (q (q (q (w 0x2d3e15a83308e57 0x219a5a8ca7715d1 0x2bb25a9c4950936 0x2140d74b5586ee) (w 0x2d66088834496af 0x2ba45adc6890dd5 0x1c44387800096bb 0x1c46415876c8e1f)) (q (w 0xd123b6c38b07ad 0x29b43e24b5f8766 0x44e08988d48f8b 0x131a536c3110685) (w 0x2d8e0688b618a0e 0x2bb41da86831645 0xe143664b658d7a 0x179c1354b678d2e))) (q (q (w 0x2b5458a4b698436 0x2db604380ba96d7 0xc8c5b7c6890d9d 0x1c8e391877d107e) (w 0x2ea39fc8390e7d 0xffc266477d860e 0x2dc60b680ce907f 0x1e1c5b9c84b0ecd)) (q (w 0x2dd60b881aa8f0f 0x5725bbc35f0d75 0xecc58a4b7983a2 0x2c96592832096f7) (w 0x1b2a5bec3b90dd5 0x1ee43f54b7f8c3a 0xdc41d347b98862 0x1fae0b681c8874f)))) (q (q (q (w 0x198a5c0c2fb07b1 0xb9c5c1c6e71092 0x1af453d42e78c96 0x25625c3c54f170b) (w 0x2e26443895709ca 0xd125c5ca770645 0x2e3e1ed8b8d9506 0x27b25c8c56b0b35)) (q (w 0xfb42664b9389d6 0x1a1428385ab172b 0x2e66239859a972f 0x22525cdc4eb136d) (w 0x138c4db4b9d89d6 0x2df62ad8b7c973f 0xc945d0c68d0b59 0x2e96036826c9747))) (q (q (w 0x2b3c3314ba78bd2 0x2ea629b84c4959f 0x1aec36e85b5065d 0x2eae32186e68b6b) (w 0x2eb60b381691539 0x213a5d7c8490ccd 0xa541e64bb1906e 0x2b643fd43cd8522)) (q (w 0x2ece35e8a2c95b3 0x19e036806710cd 0x172c3668a811001 0x2a0634985a50c3a) (w 0x2ed6326864f1539 0x209a5dbc68b0b99 0x209e4028663106e 0xeec1df85551539))))))) (q (q (q (q (q (q (w 0x1b9c23484470c4a 0x213c33386630dd2 0x201442588371046 0x1af412185cf1002) (w 0x208c3334bb98c86 0x209e41385ca9777 0x2a025dec05102c1 0x209a5dfc6bd0c86)) (q (w 0x2f062d286430c3a 0x3e40b180290665 0x2f162ad8a3a9787 0x1f441a3868f09b9) (w 0x28f433143478f1a 0x2f2634285c8978f 0xf04090855b068d 0x1fee41b87fa868f))) (q (q (w 0x20125e5c61b0db9 0x152c2d04bb19762 0x258c52988d2979b 0x20ac4034a5392a6) (w 0x2f3e24f85a0900f 0x16825e8c56b0b41 0x16725e9c49f0ace 0x20025eac5610a5a)) (q (w 0x2545d6480196e6 0x2dce30e86cc812b 0x25625ebc4850b45 0x2b643694bd989c6) (w 0x2ad426045b18b62 0x1ff641587fc956b 0x2f6e0b0802702b9 0xcda1bac16f06e9)))) (q (q (q (w 0x6aa5eec0270052 0x18c436e4bdf82de 0x2f8e07e84c897c3 0x2f963658a5f0cd1) (w 0x2425f3c4550b45 0x1c7c0004be988c2 0x6440408bac8e3f 0x2f92040c1d5031a)) (q (w 0xbe443d4beb8d7a 0x27c0e74bed9452 0x296e1dc8a5a97df 0xcca5f8c2990751) (w 0x12142d04bf3845e 0x2fde53e86ec97eb 0x19da5fcc64307b2 0x16942e54bfb8c36))) (q (q (w 0x2d3e5a7833297fb 0x2ffe00280030285 0x300642987d309b9 0x300e2ad83b917f1) (w 0x301617b82f510e9 0xe2c28e869514b5 0x14741c58a5a980f 0x1e963d387a49813)) (q (w 0xf62605c85507b2 0x12643344c0d8772 0x304625580be981f 0x304e20685a50b99) (w 0x1b3a60ac2f510ed 0xbe45134c178d7a 0x13ac4e14c1990f2 0x30765d886ec9837))))) (q (q (q (q (w 0x307e20686430b9e 0xf62402c8371009 0x14dc263483783ae 0x308e2a5859c9843) (w 0x58c612c02b0991 0x302c5be4c2781f6 0x1d4a614c3b90d7a 0x4bc0ae47538f4e)) (q (w 0x30ae2838c228f4f 0x1ba2616c5b30db5 0x1af45be4c2f8d7a 0x26141c588b09863) (w 0x284c1c588c09867 0x27141c588b6986b 0x30c41dc8ab6986f 0x30ee2ad8a389873))) (q (q (w 0x95a12dc21104b5 0x186432d42578422 0x10661f584188cb7 0x100220dc3eb0835) (w 0xfa4201440187d2 0x10161f484048807 0x972203c3e9080d 0x84412c425d8422)) (q (w 0x10761f5841c84b3 0x18ea32cc6190cb1 0x185c31e463b8c2e 0x18fe30b863e8c7b) (w 0x8c211ac20f0469 0x83c11b4231841e 0x8e61078238846f 0xca2119c20f0465)))) (q (q (q (w 0x183c3174329841e 0x18b6307862c8c5f 0x922315c60f0c55 0x82412642498412) (w 0x92e104824a849b 0xfe2209c3e30825 0x184432943f987c2 0x194630886508ca7)) (q (w 0x304a111c2070445 0x1a6c58f4c138bb2 0x30f60908b5e963f 0x2efa5e0c5d71781) (w 0x10f45254bbf8bae 0x16c634985b09497 0x2ed260fc5dd183d 0x175c5404bb58c22))) (q (q (w 0x2ee62ef8bb89503 0x2523c207148d 0x1c4c000471b8e36 0x638c80008e27) (w 0x31a011c7270045 0x1dc414740c78e6e 0xa3e3ba828e8e33 0xdb2393c79306d9)) (q (w 0x1edc218436d8f2a 0x1dc63de84308e6f 0x10c23bac7bf0861 0x1f8c27e44318f82) (w 0x1e4e418869089fb 0x1d32348c8330d21 0x212c393474d9096 0xdb6420836c8e4f)))))) (q (q (q (q (q (w 0x1e4a27ec84109f9 0x20ac39a47939082 0x8e41580228e6b 0x31a3a8c7f30ea1) (w 0x20e43b040c78fe6 0x1e5641c88188ec3 0x1cda38cc8390e31 0x20ec3ac47379072)) (q (w 0x1c4e41d87128eb3 0x1d8a3adc8350eb5 0x20d43d54763906a 0x1ebe41a87ae8f57) (w 0x1d723dbc8350fb5 0x207c407475d903e 0x640f80008f7b 0x1dc2147c81f051d))) (q (q (w 0x1fb43aa4771903e 0x1eb63f687ac8eab 0x1fa23dfc7ed0fbd 0x1fb438d47c18fda) (w 0x1dd63f687748e37 0x523a2c7990e89 0xfa400a44398872 0x1e6647e801487d3)) (q (w 0x521efc3df0029 0x10d400a43eb87d6 0x10f621e8014886b 0x523edc9350029) (w 0x262c00a47df9336 0x1fa64c780148fc7 0x523f6c9ad0029 0x269400a47f39362)))) (q (q (q (w 0x20664c98014901f 0x5240fc96f0029 0x223400a482b933e 0x20ce4cb80149063) (w 0x5241ac9530029 0x4c21f4015916a 0x20e6480843e8027 0x10fa004c009087d)) (q (w 0x247441c400f801e 0x8161028798887f 0x1f6a1efc8ff07bd 0x24543ef479991e2) (w 0x1f7e48287e28fb7 0x1fb23f1c9090fd1 0x24b43f947e99252 0x1fce490880e8fdb))) (q (q (w 0x207a407c90d1031 0x2464415481991f2 0x20ae4418830903f 0x20d2418c9111065) (w 0x22ac00a483391ea 0x20d621b8a4a802b 0x2e8a390c6010e41 0x2a0c1e948398436)) (q (w 0xc8241dc3b314aa 0x2322420c21b154e 0x2c12425c383070a 0x86418ac3150626) (w 0x8d2446c31f0646 0x22ae1998b4f0052 0x1a6c55687f91081 0x3c00989a89083))))) (q (q (q (q (w 0x26a245aca1d0012 0xc8247cc1330252 0x210c3c287fb1742 0x179430e86cd108e) (w 0xd0247ec6970436 0x2dca480c3b30242 0x1e441a0491d8d26 0x254e1148332926b)) (q (w 0x25be2b1856d001d 0x18ec4c5c2bd0dbd 0x24740c386ca931f 0x21343a98a45036a) (w 0x156c1e08bc510aa 0x8e20c3c61d0d7a 0xf0452a4993855e 0xbec30e8c0e932f))) (q (q (w 0xa9c2258a9c9337 0x267e2d685af0c1e 0x26964aa840d12bd 0x26b64b2864312bd) (w 0x26c61dc83b3130d 0x22ba525c2270665 0x1b6a553c3850716 0x127c2cc498f931e)) (q (w 0x263a5d0c56d16e7 0x14dc36d84c508b6 0x61e34981869747 0x291436a8b971239) (w 0x266c30e88250ff2 0x2540dc4b978d26 0x2560dc8097036a 0x295241dc3831075)))) (q (q (q (w 0x2f161d983111716 0x303e09981291065 0x1a143c087fd0b59 0x1a6c2f288fd0642) (w 0x1b8a61fc61d0436 0x1a2461f4c418a8a 0x2bdc13448fd91fa 0x310e3628a7a987f)) (q (w 0x2fa622c4f31385 0xcc1974c47890a 0x312e3d483f89893 0x16b42d58737043a) (w 0x144428a84950912 0x1b5433486850d7e 0x1fe45228829123a 0x17941ee879d0f42))) (q (q (w 0x313617b861d0d26 0x2c0e25984b11605 0xcbc22f82b90c75 0x1c52627c6dd0dbe) (w 0x90c2e54c51821e 0x2b1a629c5a50c86 0x123c218454d8a9a 0x187c33044898912)) (q (w 0x315e1218bfc98ab 0x198a62cc2f707b9 0x9a262dc60f0c22 0x14ca62ec209040e) (w 0x4ec06745338ae6 0x3186076816d18bf 0x318e3ba88150c5d 0x43c632c3190681)))))))) (q (q (q (q (q (q (q (w 0x319e2f28a04821f 0xe561ca828f0f2d 0x2423cbc2af0469 0x90c2e64c6988ba) (w 0x1bb2636c5a518d7 0xf7a637c3c10aa6 0x131a638c0f1020a 0x31d62a28c738206)) (q (w 0x22d263bc105098d 0xcfa2b9c5770ae6 0x9041a14c798d12 0x2400787ec98f7) (w 0x186c3304c7d9446 0x320632185c898ff 0x21c05b4c838b4a 0xef43754c858136))) (q (q (w 0x8342d68912877b 0x4546284c87840e 0x31460888340822b 0x293a644c7530369) (w 0x1fbc3c88a4f94ae 0x18742d547ef8fea 0xf9c4cc89ab0feb 0x1b3450f4c8b87c2)) (q (w 0x247250fc60f0c2a 0x3442634c8d8d7a 0x11740188404991f 0x40c0d784cb1923) (w 0x324e2bb84de8997 0x4ee09d813f1351 0x325616282c70dd1 0x183c39b88130c59)))) (q (q (q (w 0x32661dd833e992f 0x3262316c2a70c59 0x184c2d64c99862e 0x186416c8b089937) (w 0x1a342e642118422 0x12602485cc85b3 0x327616382c317f9 0xfe2024c0470091)) (q (w 0x16942d54c9f8886 0x328e1bb83d69943 0x1d8640987610499 0x1b3264dc60f1935) (w 0xdc1f44ca5968a 0x18de31b8234994f 0x1f6a654c01d04d5 0x32ae0048013001e))) (q (q (w 0x18e10e806304dd 0x137a653c20f194d 0x1ba2656c4090a96 0x11642a44caf8d8a) (w 0x128c05d4cb18992 0x20543154cb38142 0x20843284cb58eea 0xb8c1768776996f)) (q (w 0x24007880e9973 0x9b265dc9e50026 0x32fe1ed8cbd95ee 0xf5a660c7a507ad) (w 0x2fdc1ed4cc38f3e 0x4ec2b984de97ef 0x293e5208a4e998b 0x9aa663c80104d9))))) (q (q (q (q (w 0x169412185af169a 0x332e52b86ea9993 0x110c3658ad90b55 0x1732666c6930c4e) (w 0x16942ed8c5708da 0x1164202446d8486 0x3c4667c4c70992 0x2bc460b4cd1800a)) (q (w 0x16c2669c3b515e3 0x16c610b83890c52 0x132422c80090809 0x1e444054cd5898e) (w 0x14641c58b2299af 0x2cae59583d69647 0xf4a396c72d0ecd 0x33661368af795ee))) (q (q (w 0x31f6511801318f9 0x2d765208a5716b9 0x173266dc8550dd9 0x176c2d28243198e) (w 0x33763518c44998f 0x2ea66fc6f50db9 0x29041a04ce18602 0x154c5274ce38f36)) (q (w 0x2d241ee4ce58766 0xf725a4c3890c4a 0xed45274ce795de 0x293c3cd83da949f) (w 0x90c5c74ce9876a 0x33b61218cbe99d7 0xcc2626c3771899 0x4341a24c499892)))) (q (q (q (w 0x1af456983da99df 0x2f2e1bb8bca95a7 0x16b45fe82610cc5 0x1af43734cf19052) (w 0x33d604481ae99e7 0x33de31a85410db5 0x33e6180809f0175 0x337467dc4f31369)) (q (w 0x154c1dc8bf699bb 0x33fe08888de99fb 0x1b746248637065d 0xfbc31385aa8c6f) (w 0x116c2024d018d26 0x104e02584129a07 0x34161d88245067d 0x454683c2470685))) (q (q (w 0x4563bb87730e36 0x342605e80250175 0x2d7a685c4511169 0x940484b5f8222) (w 0x1622686c0bb017a 0x3d41984d0f8922 0x190c35e8a609a23 0x72416d80aa94c3)) (q (w 0x1e4c42640ab8396 0x190c35e8b829a27 0x2134522891c9707 0xf2c14c83ce9a2b) (w 0x61e09081868797 0xf3e30e86bd159d 0x2b3e093812d0f31 0x133268bc7050db5)))))) (q (q (q (q (q (w 0x18c436d4d198a6e 0x347645581629a37 0x130268fc54b14f5 0x210c3e387fb15f2) (w 0x2cdc2604af98daa 0x2b761bb8adc966f 0x2c2e35e8b0b1099 0x348628c83911472)) (q (w 0x3cc691c07702c5 0x7d409681609a4b 0x102c2e44d2780e2 0x190c376440b8c8a) (w 0x34ae1dc85531a53 0x8d231bc637189d 0x58a696c0370b6e 0x8d2697c15d009e))) (q (q (w 0x16f2698c333169e 0x16ea319c633045a 0x1a844a04d338be6 0x1a4c3fa4d358c86) (w 0x212433047f58b4a 0x34b65a78d2c9093 0x1b8a69bc2cf04b1 0x2ec43744d398a6e)) (q (w 0x2d061ce8b409a77 0x34f61dc855b183d 0x34fe2d285d70b59 0x6f60de81c10351) (w 0x23f20e0c3b5135d 0xd42634d41870a 0x13c44c44d43898a 0x1c0c2ce4d459116)))) (q (q (q (w 0x352627689889a8f 0x1ec57a4d4b932a 0x167437e81c095eb 0x353627589888383) (w 0x13726a7c3b307b5 0xf7a392c55b0e4a 0x350c2638d518196 0x13a44ca4d538a02)) (q (w 0x355e27389889aab 0x54c2ce4d599322 0xf5459986e89ab7 0x20bc3ce884d107a) (w 0xf9418883850f26 0x2cce1da86bd07ce 0x30026aec4e11329 0xf8c0908c310ab6))) (q (q (w 0x7dc2ce4c0187ca 0x1c1c6b0c88b1abf 0x295c52489a309ca 0x14741c58c17107a) (w 0x300446b81711166 0x1a5427086bd132a 0x358e1da85010a06 0x265438184e51ac1)) (q (w 0x1c0c6af4d6189c2 0x3596272888a9abf 0x358628085031ac1 0x7746a3cd471329) (w 0x1f543a981b503a2 0x235c090855b09ba 0xf8c6b189ab1ac2 0x1404281816507ca))))) (q (q (q (q (w 0x13ac4454d61876a 0x35846a9898c9ac7 0x1a7c35089af133a 0x354e4b686a31322) (w 0xf7a6a8c0fb1aa1 0x20bc5754d6181f2 0x1bfc4d786bd076a 0xf942cd859903a2)) (q (w 0x2bae1c2831107ce 0x73a6a9cd53134d 0x32243ea40a98152 0xe144178b209913) (w 0x2c861f383e50622 0x29325ccc5671731 0x7dc0bd4d67811a 0xf8c3924d6983fa))) (q (q (w 0x1372392c12107ca 0x32261f283e31912 0x35ae009800907bd 0xe2c60b4d6d893e) (w 0x35c61ff84c89adf 0x73a6b9c5371319 0xc8a6bac5a108f2 0xae41184d7781c2)) (q (w 0x35ee0b688b29af3 0x35f61f383e318d5 0x35826b6c4a51ad9 0x15bc0544d618196) (w 0x35fe2b886f28153 0xf7a6c0c5450dc1 0x1f526c1c0cb0202 0x35ec46b4935926a)))) (q (q (q (w 0x361627989889af7 0xf7c6c3c5371a85 0x4842a88c889b13 0x362e07d8aaa9913) (w 0x434499835f02bd 0x29043fc8341163e 0xe0c1eb879b0f3a 0x262419a89510622)) (q (w 0xffc0158ca71332 0xf7c07d83e707c2 0xdc44d783b50992 0x22cc0bf869f03ca) (w 0x361444580fb1b16 0x36261ef8d89132a 0x1a7426087c507ad 0xf841f280e10706))) (q (q (w 0x36246a4898c8f8b 0x35264b68d53134e 0x168c2b784550011 0x16726c5c7031abe) (w 0x363627289910ad6 0x36344458d8b0db5 0x6040bf81f30a7e 0x362e38189a106e2)) (q (w 0x1c0c6c6c53f0dbd 0x222a6c8cd8b1b1f 0x31241ae8d9389e2 0x21940f187c512a2) (w 0xed42d089890942 0x35123e2c5070ade 0x14ec00487c503ee 0x5ec34f89af0dbe))))))) (q (q (q (q (q (q (w 0x1c0c6c58d911166 0x36244c68d49132a 0x269c6a9896d1342 0x1c0c56847c587be) (w 0x352625085a09a8b 0x26326c4c7850ffd 0x35744c64d4b9a96 0x1b7c26387031abb)) (q (w 0x14ec2a08d5c9b17 0xd741984d5d9b16 0x7740f28d7a9b23 0x36562b78d489af7) (w 0x75c0f188d710ca 0x1d240c64d9783a2 0x1a7407087498646 0x36444a883110706))) (q (q (w 0x26346cb84e51116 0x1c0c29f85371166 0x5942838d57132a 0x4c0658d8b0196) (w 0x268435189911aba 0xc446284d5d8196 0x7d403e815898a3 0x355e6ab89949b17)) (q (w 0x334065815d03ee 0x32c6108d569b2f 0x1f2428384c09aaf 0xc8c38187830db6) (w 0x138434e80e1132a 0xf841f28d57131a 0xd744a8831106ee 0x38455a83229aaf)))) (q (q (q (w 0x2ad61f083e50d3a 0xd741d282bd1aad 0xdc40b688b31b2e 0x152c2a88d469aaf) (w 0x24043c787d309ba 0x6540cf89510622 0x235c0be81210742 0xdc41f283e31aae)) (q (w 0x1e3e3b4826e82fb 0x5f46a3c6a31321 0x30846aa417d9aba 0x1a8c4c884e5131a) (w 0x1f140be888b0196 0x5f64d38d5312da 0x1a5c1c880d70e91 0x116426447498622))) (q (q (w 0x32c665884c68f8b 0x32c23e2c7c5098d 0x7843a4895118e2 0x26ac45989950a32) (w 0x354465841e182ca 0xc820f0c1e11116 0xe1410d8b1f1b12 0xd7449989510622)) (q (w 0x26240b1869306be 0x65c1ff802b1332 0xf9c1f084c70992 0x269c0be89ab12da) (w 0x26ba0cbc3df1b06 0x361444543df8d3e 0x354c0be81e1032e 0x24ca0cbc99512da))))) (q (q (q (q (w 0x32246a347499afa 0x235c0b28d7b0766 0x25b40f0819702da 0x26540be89a71aa6) (w 0x7862f08d7c832f 0xf5a0cbc1971a95 0x180c3a44b1f99c6 0xbd41ed47498baa)) (q (w 0x32264d08d6c98e3 0x2c844d1850715d6 0x2544575c6971666 0x2baa658c6bd06ba) (w 0x17744c44aeb8d7a 0x268c6a5c6a1133a 0x26ac65886bb0e0e 0x29526a8c3df0baa))) (q (q (w 0x26441d9812115fa 0xf8c2b8856911ae 0x2e126aac54b07ca 0x35544d786bd1a26) (w 0xc441f383e50a96 0x32c41ef4d138d2e 0x32c61ae89511a26 0x1672689c69f134d)) (q (w 0xdc41d481fd033e 0x17226abcd91169e 0x190c5248d5d9762 0x26726b6c3e707c6) (w 0x360e6b68d7b8d42 0x35846ab87071346 0x1af41da8aeb12a2 0x32c46a88d13135e)))) (q (q (q (w 0x269c0be89ab032e 0x322a575c96d1aa6 0x360a689c9990d26 0x269c6a589ab0d7a) (w 0x352e4b6817d076a 0x1a8435d87491339 0x20146a589a30e0e 0x32c435e8a7b109e)) (q (w 0x269c0be89ab032e 0x2bac2a5896d1aa6 0x26220bec9a707be 0x1d264c8819789c6) (w 0xf8c3218d5d1755 0x2642575c6bd07ce 0x2624658c6a309d6 0x1214283859a9a97))) (q (q (w 0xf6c33486cb03a2 0x1ff43d28825108a 0x187464587ff0ff2 0x35464d589990d26) (w 0x269c0be8d4b1115 0xf8c08b84dc82fb 0xf046284d4b87ca 0x355e29a84cc9aa7)) (q (w 0x16826aec539098d 0x2d7c25588d703f2 0x202c17a879110ca 0x35f41218cc70c0e) (w 0x97c2ea83e30b8a 0x105c26f4d619332 0xf6a6bec13f082f 0x35b26c1c3b303ba)))))) (q (q (q (q (q (w 0xed46b64d858bbe 0x366631885bc9b2f 0x366e2d58a3d0cc1 0x1672599c6971665) (w 0x138c4c64d9d83e6 0x36861da83409b3f 0x17746cb4da38622 0x26bc4d589a30d7a)) (q (w 0x365e37e87030e0e 0x1aec36f832b1841 0xd746b24da58a6e 0x32c44454d658d76) (w 0x138c4c68c2101fa 0x116c36d4da7932a 0x36a629b8ba9080a 0x5e408385031abd))) (q (q (w 0x1b7c1b8819b02fe 0x369c6cb80030016 0x30844ca8537133a 0x18d42024d5f932a) (w 0x12940074da78c62 0x16742d1850308ea 0x357e6af8d9e9b57 0x2c6b4812d039d)) (q (w 0x15bc05283731ac6 0x14e4007817b02fe 0x1404271898d0a6a 0x5ee4ca800b1342) (w 0x268c4d785dd15d5 0x16746d5854b0ae2 0x2684275888b03ee 0x235c60083de8a03)))) (q (q (q (w 0x357c4d5817b0a02 0x26444ce89951b2e 0x202c3c88ae882f7 0x36142e886890a03) (w 0x90c1f383e30c86 0x36944c64aeb876a 0x35cc2cc4d5f9aca 0x2bae57589329acb)) (q (w 0x1a8c0be817b1311 0x35620bdc6a112da 0xc8a0bdc17b0d46 0x2aaa0bec3110d2e) (w 0x65436f4d5981ee 0x35ce18887929ad3 0x35726cfc1df07ad 0x12942cd4da581ee))) (q (q (w 0x5ee0bd89a69b57 0xf5a54ac5031529 0x3c6444dad83b2 0x4ac07480ce9913) (w 0x35ae0078d6a9b5f 0x322624f89a11911 0x48426e4db188a6 0x2f4c2b7899111ae)) (q (w 0x36ce2a583e507c6 0x16826b5c9a11ad5 0x36c66d88d6b1b66 0x159c20bc135082d) (w 0x36d615f863c9b67 0x35aa6dbc5610a09 0x1bca6dcc5610ace 0x2c826ddc47508ee))))) (q (q (q (q (w 0x2bf44cb4b218d7a 0xddc37049978242 0x36f622884c495fb 0x26ac46b8c011a8d) (w 0x1bf438181f7135e 0x35ea6dfc5990b36 0x302446b4dc19b2e 0x168435181f71322)) (q (w 0x1a5434f89af1b82 0x14f44c688b31356 0x26246df85350a76 0x263435187489813) (w 0x7dc2be47498a6a 0x10cc2d186a30afb 0x26226dfc69f086e 0x36fc350899d1b2e))) (q (q (w 0x268a3a4cc090e92 0x1c1c4d789ab1666 0x24d2604c6fd0e06 0x351c1888d4b022e) (w 0x222c6aa89af076a 0x24d62a5896d134e 0x222a6aac2f719d1 0x1d266a387491a9a)) (q (w 0x269a598c3891661 0x351a3a4c96d0e92 0x26726a6c98d09ca 0x1a7c35089af1902) (w 0x269c1f383e30baa 0x45c6d14c819586 0xd6c44589511b7f 0x1744121893306be)))) (q (q (q (w 0x26bc4c8899d0c86 0xf8c34f86a30d42 0x320435d85d187ce 0x269c4b68a411586) (w 0x370635089a69903 0x1e4c3c888030ba1 0xf9434b86bd0d22 0x35922e8c31107ce)) (q (w 0xd7c44584e5126a 0xf8c2e485df1266 0x1a8c4c886bb07ce 0x24d64d38dc1133a) (w 0xd7c44581171b41 0x24d4405879115d6 0x1aec18885d11356 0x269c351899112da))) (q (q (w 0x17466e0899d0c86 0x17444a8835b15d5 0x37044ce89a70d76 0x17464d383df12da) (w 0x199a49ac3df134d 0x2194575c2fb0932 0x15bc46b4d658402 0x13fc26e8d6b0242)) (q (w 0x35942d085a30a96 0x26444c48cb11116 0x172440487d30d46 0xf941f189350c86) (w 0x1d244d3896d07ce 0x17442ea8c811046 0x235a2e8c9a71af6 0x159449ac9af132e))))))))) (q (q (q (q (q (q (q (q (w 0x152c1f283e30ac6 0x15bc2b68934932f 0xf941f189971ad6 0x24d66dc89910a96) (w 0x1e441a283b507bd 0x90c08b8d4b0faa 0xd6c1ae89331116 0x36e44c8893512a2)) (q (w 0x1b44c443df8a96 0x22ca49ac5fd1ac2 0x2d9446b838b03e6 0x26446af89ab1802) (w 0x24d434f86a3135e 0xd74499888b0486 0x2c8249ac1d106b6 0x1a7c4d589af0d2e))) (q (q (w 0x3534590c5070a6e 0x25b44a889a71116 0xe0c55a898c9803 0x30040fe88b31642) (w 0x25441888507134e 0x1684283893512da 0x1a844ce83df0b32 0x269c3a485d11346)) (q (w 0x7dc6b143df92da 0x168c2b28db09167 0xd1c46b88b30b42 0x1a8c34f8991135e) (w 0x90c40488070fa6 0x180c4c4893303c2 0x1a844ce83df0d76 0x25b41f185d11346)))) (q (q (q (w 0x18f21efc749134e 0x16f419785d1857a 0x24cc4cc835b0452 0x35b46c285d50bae) (w 0x18f64d586bd1346 0x26bc4a883b51af6 0x1bf438187071812 0x269c4b6874907be)) (q (w 0x2b0c0f08d7a87bf 0x17a4035842d0f62 0x12844d1898910ca 0xf841f18d6b1912) (w 0x65c4c64749890a 0x1a8c28289910a52 0x25b43a489a702f6 0x1c920cbc3df134e))) (q (q (w 0x15944d788d70782 0x11d44c88d6b0ac6 0xf7c4b681971b72 0xd6c4cb8950832f) (w 0xd7c6c9898c8e4b 0x254434d8c8a8e93 0x180407e8da91332 0x359435d8163184e)) (q (w 0x17c4c6888b06be 0x208c21684e309d6 0x202456187f90f6a 0xf8c2ee85c91006) (w 0x1a8c4c883e707c2 0x267434f89af0c86 0x12144c483e78d42 0x269c0cb893307be))))) (q (q (q (q (w 0x1aec29487488f6b 0x322430185051312 0xf7c0bd87b51346 0x5ee4d381971266) (w 0x30240e0863d12a1 0x1c0c38385930b2e 0x26bc1ef896d02f6 0x269c350899d0d3e)) (q (w 0x26241f389a282f7 0x35ac39286bb0c06 0x26440bd84750b1e 0x25b40cb89330d46) (w 0x5ee1ef8485134e 0x262424283e7134d 0xf7c0bd84a51346 0x115422986da832f))) (q (q (w 0xf9c68989aa87cf 0x2b0c0f0899d1a66 0x10b43d987b10ff2 0x65c49985e900d6) (w 0x269c4b683e107c6 0x262422a8451090a 0x129c43284a51346 0x35420cbc3df02f6)) (q (w 0x267469989990bc6 0x70435e82fb1b2e 0x165c2c789af1356 0x21940cb86fd0e06) (w 0x115425389891346 0x5ec2298451094a 0x5ee4d3896d07be 0x5ec4ca84e71a8d)))) (q (q (q (w 0xbdc333417b9312 0x7061c286d4832f 0x336a0f0c3850641 0x4341a043df8f22) (w 0xf9e07b84c687c3 0x10b62548089017d 0xf5a2cbc25f0c11 0x5ec4d3460983ca)) (q (w 0x16fc6bc85ba82f7 0x1c960fe815c8c7b 0x1d2610080d102b1 0x1ec64d386a502f5) (w 0x1ece29b86f90db5 0x57a3dac0fd0665 0xf4a3e9c02b006a 0x3a4199480985ea))) (q (q (w 0x1d8c12648658452 0x27ac27189d8849b 0x4c3f1488b938a 0x22ce4e9800f0012) (w 0x235e07480f90fc5 0xd0c1d680c31609 0x196249ac33f1a0a 0x13e421842d585aa)) (q (w 0xdc118496d889a 0x16f42dd82b5132f 0x26763808d1a9333 0x17242e682c90491) (w 0x102e2ee840a9347 0x26ae0f581dd10b5 0x1b824d7c6830681 0x38c38f4ab58746)))))) (q (q (q (q (q (w 0x14ac6db4b2181aa 0xdce1b9817e9803 0x25b2604c36f0541 0xc8c366801d0e3e) (w 0xc8a640c3210d9e 0xdcc0e44315862a 0x322e09b84de9913 0x1d6c0918c7b0445)) (q (w 0x32c63bb87730e36 0x786103820b03c1 0x4dc4668b1d11ed 0x336e10582090262) (w 0x242a689c6a511ed 0x7440ad4d478d46 0x1e6c13383db00be 0xed43c68a410e22))) (q (q (w 0x23bc47b82f715d2 0x82c104835f06ae 0x2ba46894d4b840e 0x353610582090f22) (w 0x23ba6a8c4e71205 0xbec17b885d00fa 0x1a8c6a8890a9abf 0x358e34f892a9ac3)) (q (w 0x29246b2c6a1122d 0x23346a683b910aa 0x1af46a5815d03ee 0x1bf448f89271256) (w 0x358448787070e06 0x1e6c1ea4d4b81a2 0x233469e89029a9b 0x82409b812f1216)))) (q (q (q (w 0x1e4442a8a489a7b 0x34f447b8ae9076a 0x82c10486a1122e 0x1bf448f892b0d7a) (w 0x77461c4d3d8e0e 0x4bc58d88f69ac3 0x153c6b08b1b919a 0x82435e8cdb1216)) (q (w 0x1c441334d618416 0xd0c03d878d11de 0x4bc09388f7040a 0x434103820b0412) (w 0x1cf2133c04f00be 0x358a39ecc3d0766 0x34f669e890f1ac2 0x3586485813711ed))) (q (q (w 0x154c0ee8d5119d2 0x1bd4381892b121e 0x99c4668d3d124e 0x2d0c4794267821a) (w 0x8141eb8029070a 0x23dc42a81290f4a 0x7741dc8b1d16fa 0x1af4027820b0412)) (q (w 0x153c58d8cdb1216 0x24ac35e8cdb1216 0x1c1c37d8927121e 0x99c6af891f0e02) (w 0x782133c20b0412 0xd7447941e18d2e 0x7dc493816303c2 0x2ab46a8890f0e06))))) (q (q (q (q (w 0x23dc48583430f12 0x82c104812f0262 0x355258dc267021a 0x243c48f855303ba) (w 0x1bd438187011256 0x1e2455681e1124e 0x23bc47b83b3068a 0x2c76104835f06ae)) (q (w 0x247c0fd82fb10b9 0x249c1c187011152 0x1e6c0f083db07ae 0xd143c48a41155a) (w 0x344c0e882090766 0x233458e826702c6 0x23da58ec10d1636 0x8243528d9116aa))) (q (q (w 0x28dc4774b558416 0x2d5251bc2f706ee 0x1c0c495890f03ba 0x23cc58d88cd0dea) (w 0x28dc1ed4b55963a 0x290448f879b07ae 0x24ac1d983450df6 0x4ac66d88f7040a)) (q (w 0x4341048137026a 0x23cc1ae8b1b119a 0x28de5aa8927163a 0xf5c0fd838b1151) (w 0x290417d879b10ba 0x8241d98c3d0e7a 0x3134477473d83a2 0x8bc1138d911226)))) (q (q (q (w 0x4cc0948b43040a 0x246c47d873d11ee 0x328c6c8420583a2 0xee461888550f4a) (w 0x81448f86fb1256 0x2c6c4668a371216 0x2d544938b1d11e6 0x30e46b0420583a2)) (q (w 0x21741c582fb067a 0x80448f892b1152 0x243c38386fd03fa 0x82c10481d1040a) (w 0x249c58d88cd021a 0x23cc1ae816316aa 0x3446a58267163a 0x1e6c52b8b7c840b))) (q (q (w 0x13ac48142678cfa 0x13a4487433d9216 0x82420685cc8e7b 0x2d34643420d841a) (w 0xbdc349861d18ba 0x17ec2f988ef1226 0x414525485d8baa 0x23ee1f885ae919b)) (q (w 0x2f2489c1d707ad 0x248a48dc4ab0402 0x1a8c4914a378d4a 0x2c7629b8a689637) (w 0x1754106c20d1205 0x24ac48b85011687 0x1c0c34f86bb0d42 0x2c6c485820b0412))))))) (q (q (q (q (q (q (w 0x2c6e4918a3711ee 0x2c6e58d835d1245 0xcf25a6cae91ac5 0x2c6c44089230d46) (w 0x2c6e6a8890e867b 0xcf6351890b067a 0x2d3610582091699 0x248a1b2c25f06c9)) (q (w 0x30742e5433d867a 0x17dc42e891e96ab 0x240e2f0890290bb 0x100a5bec61b0b79) (w 0x2d3447b4c1d88b6 0x2d0c48b4b4d946e 0x190c6b2485d90ba 0x1ba435d8707123e))) (q (q (w 0x1a7c49586bd076a 0x1e44403885510ba 0x28dc47b8b4d0f1a 0x1a8c485833d124e) (w 0x245c481820c867b 0x201c1ad88ef0d42 0x220408b83430f1a 0xcf4351890b06ba)) (q (w 0x82c1048a3711ee 0x248c351890b1636 0x23cc55681e0841b 0x1e245a641e1841a) (w 0x24aa0f0c92303c2 0x2af219ec69f1632 0xafc31d485d86ee 0x3634454463b88c2)))) (q (q (q (w 0xc9419080e106ee 0x23cc34e82070416 0x290419e48ef841a 0x1a9447b88ef0ef6) (w 0x824270890f0e06 0x249c491820d11e6 0x290458c433d83c2 0xddc068831f0ef6)) (q (w 0x1b7c26388f71256 0x1c0c29b86a50d3e 0x83447982070412 0x784493833d120e) (w 0x1b7c2a288a891df 0x19f419083770706 0xed43c48aff155a 0x23dc495854f15d2))) (q (q (w 0x82c10486a50d3e 0x241c10688f3040e 0x243c0f08927067a 0x3445ca433d91de) (w 0x1cf6477873c9153 0x2bfc556867d0649 0x82457483b50f12 0x83447982070416)) (q (w 0x1cf444082051a26 0xcf437a892b0a9e 0x23bc48781e1124e 0x11d42d141e19246) (w 0x81e1dc83d6840b 0x82635e88470d9d 0x196a0f0c1e11a8d 0x82e339867b08ee))))) (q (q (q (q (w 0x19ea106c0370805 0x168219ec635094a 0x2eaa201c2010956 0x78449144779762) (w 0x19ee2308db483c3 0x2e8239ec0fd11ad 0x114c6de48818dfe 0x23be307896c91af)) (q (w 0x1ed2432c35910c9 0x14bc41a48f386ba 0x23de2ef8c52906b 0x20ea481c5d71905) (w 0x178c4cd483b83ae 0x242e37c8ba2920f 0x2c8a487c60f18c5 0x1114666491783ca))) (q (q (w 0x248e0ee8cfc923f 0x329241cc69b1071 0x176c66449278d26 0x25b61798b489257) (w 0x15e62bc843b0af5 0x34822bdc5db18ad 0x1a6c2d7499b8d2e 0x2aa251bc5a50436)) (q (w 0x2c044474aa98a8a 0x18ec0d7406780ce 0x30c0248b048c77 0xc9419082c506d2) (w 0x1e1458a834304d2 0x90c18887910ede 0xa9419042c583c2 0x1dbc3c282c504d2)))) (q (q (q (w 0x9a2152c2430622 0x176c64e82cb0e5a 0x1c6a162c57b0486 0xd0c00f80490186) (w 0x1fe452083250b5e 0x1a6c3b48767155a 0x169419c817b0622 0x78412185db0436)) (q (w 0xa9400c83248597 0xce40bd83110f0a 0x1afc2598690854b 0x197c316871b07f2) (w 0x267c00d84230896 0xa943ff85af0b5a 0xb2c1358269007e 0x1ddc38c87ad1026))) (q (q (w 0x11b419c817b0d36 0x169412185db0b9a 0x184410d8311058a 0x1a42162c1e10af6) (w 0x1a42165c6c7096e 0x1eac36083f91606 0x78422587bb192e 0x1c3c2588c4a87f3)) (q (w 0xfe436382cb0d22 0x112c32f82a7058a 0x1ffc2d785ad0846 0xce40bd869b054a) (w 0x9a42bd861108da 0x176c2e6826b007e 0xfe0f085a50486 0x3f45f18d2d0f69)))))) (q (q (q (q (q (w 0x116410642a586ba 0x18c44ce85bb0b7a 0x36242d7420d8bfa 0x172a165c69b064a) (w 0x16dc20243f99626 0x10342e44423806e 0x32aa236c5a508b3 0xd6468844b39402)) (q (w 0x1d412a8286896f 0x2c001810a8b6f 0x304c66b83428217 0x46c18c83428c5b) (w 0x1b1e07c8d228d23 0x1cb609580e902b9 0x1eae2a9855113d9 0x1eac46f854f11d9))) (q (q (w 0x1eb6588891c8f57 0x267e24d84971381 0x167255ec31115c1 0x14fc3704205840a) (w 0xb0c164866695c3 0x2c0667183d48587 0x3022582c3b50622 0x6a40d582db0576)) (q (w 0x49216dc1cb1516 0x2a2e1a0833f008e 0x2c4e078895319a1 0x16e02b805b09bd) (w 0x14e027805309bd 0x2a7258dcbaf0dd9 0x16bc2d6844b0c42 0x4841a2444b83c2)))) (q (q (q (w 0x15543734b238782 0x7e40e44b438d86 0x15542ac8a9c9693 0x1e941ea4b4d83c2) (w 0x12840044ba1908e 0x7845d64ba3894e 0x2060f08080975b 0x2ed25d7c1e11771)) (q (w 0x7844464bb583c2 0x1c3e0f0870e911b 0x1c4a000c1e10001 0x784581471383c2) (w 0x1c7e0f0871e9607 0x1c6a38ac1e10e29 0x7843bb471b83c2 0x2560f080948eef))) (q (q (w 0x1dca3bcc1e10ef1 0x78438c477383c2 0xa3e0f0828e8e33 0x32e254ec1e11539) (w 0x7841ca4bb983c2 0x4560f08114872b 0xc5249ac1e11269 0x784640431583c2)) (q (w 0x2c860f08b209813 0x36b20f0c1e11961 0x1a945124c4b8772 0x13b44e14c4d9302) (w 0x1d412a828898a7 0x317635889e898af 0x260c631c9c309ce 0x1a94350897a9903))))) (q (q (q (q (w 0x321e28b85889907 0x1624334844d1539 0x270c5028495043e 0x192c3248a110bea) (w 0x20a42ea861117f2 0xf643d187f10f42 0x16ac2268588992f 0x87c54e83ef0916)) (q (w 0x270c502864d0c9e 0x28942fc85ff1422 0x1e8c3fc87f1192e 0x175430883d90f3a) (w 0x39c07989a887df 0x2d6c0ee8b268bf3 0xee42a986eb0cfa 0xa0417083ee992f))) (q (q (w 0x260c58c823b050e 0x19f42a686ed18c6 0x154c37586c50d0a 0xf5c3cd8a410426) (w 0x318e3d881dd0772 0x13b428384c713ad 0x21dc4e184970b12 0x36645124c9d80fa)) (q (w 0x92c1f78a050c86 0x1dcc3b282a3043e 0x47416487150e36 0x2abc5278b190186) (w 0x22845158c9d18c6 0x153451c86ed0c22 0x1bac36286850cfa 0x84c12f80d10aa6)))) (q (q (q (w 0x1fc43cd8a41003a 0xee464b83d70f46 0x231a125c7b103ba 0x35c51589d71556) (w 0x154c51c824b01ba 0x92e64b80d10772 0x6d40db80410e3d 0xfbe06f818501a6)) (q (w 0x318e0da8041036d 0xc8264ecb2102d6 0x1bac33e824b0efe 0x330c1dc855316b6) (w 0x270a125c3b903ba 0x474523477f89ce 0x1ac44c18a4f0186 0x86c10a877f13d2))) (q (q (w 0x18445ad87b11292 0x154c37586c50dda 0x743cd8a410772 0xf5c3ce8aad0642) (w 0x19f45ad81dd0496 0x325c1dc85530dd6 0x291e35288b08497 0x27145238aab1365)) (q (w 0x37406b84f318a2 0x27aa06ec0d10772 0x26144808a478d46 0x154c1dc8b5b0d4a) (w 0x328e38d877698a3 0x3142652c6a51309 0x8344f34c519482 0x321a655c6a313be)))))))) (q (q (q (q (q (q (q (w 0x2640b584f5092e 0x1ccc3a087bb0fc2 0x1f7224bc7150e3e 0x1d0627a85ef0f7a) (w 0x25d23f0cb610b11 0x32c63518c878d4a 0x123c27a87b70f75 0xd7c4444cb9892a)) (q (w 0x33266958c829987 0x180c3528cc30d75 0x332449b8c4d0e02 0x6d2626ccb109ce) (w 0x1ce2062c0c3018a 0x1cfe072816b0e7e 0x184438c82151899 0x6e416686eb0d8a))) (q (q (w 0x154c1dc86ed03ba 0x10c2e68c82989b 0x13d424b8429084a 0x10e23882cd0c22) (w 0x1ccc3dd84910131 0x10c26e80450e2a 0x6142c48c4d0fae 0x6e416684710e7e)) (q (w 0x18443438ce5036a 0x2b0c3e6801d0d0a 0x37462881dd018a 0x1bb42a6874d1482) (w 0x154c51c86eb0d8a 0x17bc4d140438772 0x1dcc328821f042a 0x9b2022c81d0c22)))) (q (q (q (w 0x1d5c04cc2230bd6 0x17b42d54497901a 0xb2424b85eb8436 0x114146864f058e) (w 0x1eec223849100de 0x18442358c9f0912 0x11640687a90e5e 0x1eec244c471036d)) (q (w 0x1142c48517030a 0x1c5438d871f0eca 0x240427384d9023e 0x1534376861116b6) (w 0x1bac36286850cfa 0x774062873901ca 0x11600e83b90aa6 0x6141f784890861))) (q (q (w 0x320a1f7c6110a2e 0x1eec38a811d0092 0x162423584290916 0x39402284f507de) (w 0x1a1430887390fae 0x153437580dd003a 0x77406286ed1472 0x262022c3b90aa6)) (q (w 0xa3432782c70bd6 0x8543a080488133 0x2643b98651043e 0x1f743db87590f7a) (w 0x122c22184f50fb2 0x11ac65c8737088e 0x6dc39f81850b12 0x47c023803d0082))))) (q (q (q (q (w 0x10c02287950e1e 0x74342867d0c22 0x3740ee80c51586 0x1bb42a6874d1482) (w 0x154c51c86eb0d8a 0x87c65540418772 0x26401e81b88087 0x1ef414782c9059a)) (q (w 0x318c0b587430eba 0x1bc04c40458c22 0x1d7c40887310592 0x1c5438d87130ee6) (w 0x111c2488043008a 0x10e3088553091e 0x10c21887451939 0x12f4070858908d6))) (q (q (w 0x12e427684e10976 0x19f43088c510082 0x290406e801d0d0a 0x28e42a686eb0d8a) (w 0x7743a680c50dda 0x1fc43d883b90aa6 0x1e7c3d187f90ed6 0x7741eb879b0f3a)) (q (w 0x2c941258c970772 0x1bac33e8b5b03ba 0x2282020c3b90aa6 0x86c49d4043988a) (w 0x8ec140404593be 0x26632d86748093 0x104062ccc110a9 0x2d52020c1dd0772)))) (q (q (q (w 0x3762d286430bae 0x1d7a08fc70f0e5d 0x9220b5c2230e36 0x1bb2124c7730ec6) (w 0x1254333424b8ab2 0xb1e2a786ec851f 0xb3634f86a11429 0x4c004800f1061)) (q (w 0x1a342e543ef93ea 0x110e10d83248853 0x24e4244c4f1126d 0x124627889d68917) (w 0x125e09a805302b5 0x12f639b87e50a41 0x145e356841b09bd 0xc84191801d02d5))) (q (q (w 0x117c22a859a82d7 0x17ae5418a308a43 0x35da2f6c3b30682 0x213a2f7c69d0706) (w 0x1ba413486518ed6 0x1af432185df0486 0xc4408b83408cb7 0x1b7630b86dc8e5f)) (q (w 0x58a398c0fd0661 0x2c52399c1610192 0x90c5ac47378486 0x1d0635e8a488e7f) (w 0x2ed23a1c643079d 0x1d163748a390aae 0x288a3abc6251539 0xaac16247598d3e)))))) (q (q (q (q (q (w 0xc4439b83210776 0x1d9c5618a41155a 0x86c3b487f90b5a 0x9a43aec5db0b4a) (w 0x1d8e07d81628ebf 0x1d961378af30641 0x1e565108d811185 0x1b6a3d4c2130b79)) (q (w 0x265c2dd47bd8c2e 0x1f3630b82970b7a 0x5723ebc12702b9 0x15c5de47d981d6) (w 0x1f763508a1c80af 0x16f23f2c13702c1 0xa7c14d8a01044a 0xe143ca42258c2e))) (q (q (w 0x1e5630b83770706 0x31ca26dc4db0689 0xcc0b1480d8a72 0x2872408c2770472) (w 0x1a944bf481d8d3e 0x268e53c83d4932f 0x28843a1c5d70e85 0x2bce38387031432)) (q (w 0x68c1d44b5993ea 0x9e40b183310dae 0xa5c47980fd14d2 0x9e61af86bb053e) (w 0x1a5c5c285591811 0xc444d0860d0d7a 0x27d432182c6853f 0x288438087031432)))) (q (q (q (w 0x295c5568a45053e 0x1e6c3ce811b0246 0x258c3ca83d5160a 0x27944bf83b504f2) (w 0x283417086a30d4a 0x9e61af86bb0fba 0x193414fcb2111dd 0xc8c3668c17048e)) (q (w 0x291458a86e914f6 0x1e745208a57155a 0xed418883d50f36 0x2c861c286bd0d3a) (w 0x3d41d44bbd9442 0x26fa604c32f0666 0x288c13c89d309c6 0x287435189e5103a))) (q (q (w 0x22742748b58989b 0x1a8c1da89e5189a 0x89435d86a512fe 0x288c50e82e106b6) (w 0x2d663ee8a0d103a 0x45c4e987951609 0x2792626c2e109ca 0x31ce6268c518d46)) (q (w 0x7d44fa87ab17ed 0x204438186a303a2 0xd7c03e86bb050e 0x1a944bf8c73113a) (w 0x190c3a1830f1442 0xb8414d82970cba 0x207451187dd141a 0x169c5ac8963143a))))) (q (q (q (q (w 0x25fc3808bbc861f 0x9e435286bb13a6 0x283417089a106be 0x287440e8a230fba) (w 0x265a408cb5912c6 0x2864408889d18e6 0x287440e8a23061e 0x265a187cb5912c6)) (q (w 0x1c0c4fa4811876a 0x274c59084e11442 0x2794626889d04f2 0x9dc4bf86bb0d46) (w 0xc3c50085bd0d4a 0x288c5ac89631022 0x268430b8a1d103a 0x9e63ee8a0d05c2))) (q (q (w 0xc3e4f284e7137d 0x1aec38386a313ea 0xa6c14b830d1023 0x13a425589f49643) (w 0x1a8c35a89e50ce2 0xd7444e86170c32 0xc2c3e68b2116b3 0x2c8614d8297061a)) (q (w 0x90c10d869b0ebd 0x2d64185475f8bb6 0x258c14d8297061a 0x25145908a010ebe) (w 0x204417087dd141a 0x265c14d8297061a 0xfc451b427984f2 0x9e613c8a1c9023)))) (q (q (q (w 0x288a037c11f00dd 0x230a08fc279103a 0x13cc4df427981ea 0x1afc28586ca9643) (w 0xb6616c833e96b3 0x22725dec4e313a5 0x2272639c35709d6 0x331c4b1806d06ba)) (q (w 0x1f7450682e10ebe 0x325c639897e992f 0x28044a2881d1446 0xc344df840d0bfa) (w 0x283408f829b052e 0x33bc0b04c738fba 0x202c44e87910402 0x331c609805f00da))) (q (q (w 0x1a944bf8243076a 0x207451182e118e6 0x17f4500830b128a 0xa5c18689bf081a) (w 0x1f74506811f0536 0xa5c27389f4852f 0x2ef214bcc51137e 0x1c0c3de830b8a6e)) (q (w 0x198c4fa861d1442 0x11645618823051e 0x16944df85d505c2 0x286432186011402) (w 0x288c08f82970c06 0x31443ee8a0d103a 0x1e4426d411f943a 0x136e3bc8820852f))))))) (q (q (q (q (q (q (w 0x1f7414d86a504b9 0x22723dec11f143a 0x138427489d311e6 0x287240ec6a313ca) (w 0x47c13982750d76 0x1a7c51183b515e6 0x9d41128a1d05c2 0x47c3de825512fe)) (q (w 0x27d213ac7dd141a 0x47c1388275103a 0x337c5114271943a 0xddc1c283b51442) (w 0xb8430b83dd07b6 0x2ba43ac4275943a 0x287411d879b1482 0x9c44b18311023e))) (q (q (w 0x9d40e880568f7b 0xa6c19c825d0f7a 0x258c08f82730fba 0x15e50e899704e2) (w 0x25fc5118c4d13c9 0x2874352869f0d46 0x15c44e827112c6 0x15c352825680af)) (q (w 0x28743ee811f0536 0x47e30b85bc80af 0x258c39b86a11419 0x95e1af835d128a) (w 0x190c376854f18a1 0x19cc50c86a1141a 0x9c630b861900ae 0x14dc4e984e518a1)))) (q (q (q (w 0x95c44e827113ea 0xf5c3cd8a4114ae 0x185c36d86dd06ee 0x288c352897f076a) (w 0x3532138ca210d3e 0x95c4a28a4105ee 0x230a12bc37706be 0x7a40ef89f50a7e)) (q (w 0xed41388257113a 0x1b7436d869f1446 0x15c3398a191442 0x1a944bf86170c32) (w 0x9c656a872e84af 0x314213ac3b50eb1 0x9d40f4829b84e2 0xe141af889d12fe))) (q (q (w 0x1a9412b835b12c6 0x227413a829a8eb3 0x258c1c2897f06be 0xa6e352825706b6) (w 0xc8c4e980d11ab9 0x1a5c4bf8311147e 0x27d41ad8963070a 0xa6c0ef88c30eb2)) (q (w 0xd7c44e86a504ae 0x29043978c508537 0x22744b1829b0ef6 0x25fc13a835f06b6) (w 0x84c08f429b8d4a 0x288c5e0865b1402 0xbdc50682430d3e 0x9d414d89450d42))))) (q (q (q (q (w 0x15c3398a1904ae 0x1a944bf86170c32 0x1cc44b142578d76 0x1e941eb83770f2a) (w 0x1bb4461885503ca 0x1a944bf83b51ab2 0x28643508a0d0c86 0x1a8c4f2854f0e02)) (q (w 0x1c0c4fa86f51446 0x13844e9427584ae 0x1c0c4fa86a313ca 0x280213ac27504ae) (w 0x1f344b182f70ebe 0xd7c1ae897f128a 0x1bd4511827506ae 0x1a8450687011432))) (q (q (w 0xbdc4a2427584ae 0x1c0c59089f48537 0x9d613a889d04ae 0xa0a32dc6a3061d) (w 0x30c0b547598426 0x1cdc19183410187 0x2cc448e82470622 0x1af434b83851632)) (q (w 0x291442a87850f22 0x1e561da8741109a 0x24741ea82250535 0xe2c13c8d90844b) (w 0x25fc3ca896306ee 0x288c3508a0d0d4a 0x27d43838a190dfa 0x95c13a8a210cb6)))) (q (q (q (w 0x1e544b182251342 0x215442687a5148a 0x28344bf83b50e82 0x28644d086a10d4a) (w 0x1bf451186bd0e0e 0x288412b865b13ea 0x1d642d6422584ea 0x175c3a182f7128a)) (q (w 0x15c34985a50c3a 0x1af4524884d0ff2 0x2514114811e84f3 0x1e541218a0112c6) (w 0x1e441a2823b04f2 0x1c1c50c8a4910aa 0xed408b84e913ea 0x1a8c506897f13ca))) (q (q (w 0x288c35e86a10d4a 0x288412b89a10d3e 0x1ad4112889d04ea 0x1fec678411f84ae) (w 0x20f442188451586 0xc2c4fa42258b4a 0x185c36d8c5109ce 0xf445244257937e)) (q (w 0x208c428891d0cc6 0x200c5618807148a 0x9d635e86430c3a 0x190c13a846d18a1) (w 0x95c510869f1446 0x180c50c89bf0baa 0x17ec50686011402 0x2a5c22c4257823e)))))) (q (q (q (q (q (w 0x132407b854884f3 0x1acc12b429b898a 0x265a12bc11f128a 0x21cc03582f5198e) (w 0x103418789f50956 0x28344df825713ca 0x47c2fe8a010bee 0x185c50c86190cee)) (q (w 0x57202bc6a300ae 0x1acc02b430b81ee 0x187c54e4057823e 0xddc1ea430f8c42) (w 0x288462787a507a3 0x23dc3a189631016 0x28344bf83b50ebe 0x47c35086b30d4a))) (q (q (w 0x95c02b82f70cba 0x11b6500869f1446 0x28843d283d10db9 0x10342e78baf1016) (w 0x25fc4f283b50486 0x190c35986a50d46 0x11b42f98a0d137e 0x2684306869f1446)) (q (w 0x15c17b811f0baa 0x1a6c190405784ae 0x1adc02b42578436 0xed46764057823e) (w 0xf465d0891c823f 0x90c3a08651174d 0xf52236c2f7076a 0x106a2a4c74114fa)))) (q (q (q (w 0xc5c19f460d80aa 0x186629c8b908c2f 0x9ba328c7191025 0x16ba32dc21705da) (w 0x32ba36ec21d07ee 0x90438a4719875e 0xbdc33442418ee6 0x1ef617b83d48eb3)) (q (w 0xdb23e6c6bd1755 0xbac3bb47dd8626 0xedc1d787769027 0x20865e48a48903b) (w 0xac0b148738c86 0x230e080883e913b 0x2eac47bc6850b95 0x142454e49458c86))) (q (q (w 0x258e09187148a13 0x25fe1ea82611629 0x28724cbc0fb02bd 0x439d405780ae) (w 0x7ac63840019516 0x1dd410b87768e77 0x11bc23486669343 0x6260c483d488d3)) (q (w 0x14924dfc70515a1 0x1b32292c7710fce 0x1b0436647718c52 0x1f9e3308a168d83) (w 0xc7a4e9c2fb0cd1 0xc7a4f2c21b0706 0x1dc24fac381043e 0x9845fe47718712))))) (q (q (q (q (w 0x280618b877684c3 0x2a72506c37d0d81 0x1dca50cc40f047e 0x64654424d849a) (w 0x7dc100885a8033 0xb961728772943b 0x288610a8381063d 0x9ba1dec6c50779)) (q (w 0x192c3764a23854e 0x17604d805c9517 0x2a5e28d850b0f75 0x22da172c2ef05c9) (w 0x229a177c9b70a7e 0xe3418f4ad183ee 0x46c063438d842a 0x2bce12185ce818f))) (q (q (w 0xa82590c11b18c9 0x15c39042a180ae 0xe8e02b83a28e43 0x2c1a5a3c057168d) (w 0x15c5944b0780ae 0x2c2602b8b089653 0x3a004c0570011 0x15c009400f80ae)) (q (w 0x25be02b896e8027 0x2ad25d3c05719a9 0x15c5d14ab580ae 0x15e02b82da9747) (w 0x1bc1318c9905c9 0x9a2037c7b10e2a 0x20ca131c21305c2 0x4f41a542db8012)))) (q (q (w 0x2ef61d8877685cb 0x207a626c0130fd1 0x31460048013001e 0x4c632c00f05b5) (w 0x24009879898e7 0x32662d285ac992f 0x4b40528c89039d 0x32260428038814b)) (q (w 0x3136004800f1899 0xc840b582a307a9 0xde41c0877682d7 0x327e1c588ac993b) (w 0x2aee55d8ad11179 0x2b460f781f510b1 0x2b4445381fb10b5 0x32a603e816295a3)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,10920940888539839766533),(17,128450877253388956818538501),(31,59488956659663841706005026728650768388),(32,572010483016966175),(33,16644243553),(34,8412679160296561352741),(36,6789194545579271716903),(41,122060220211335),(43,36890539414285154468593473806165786772),(45,122060220457095),(46,59847953106111429574983815),(49,89464348029139843910148101),(51,83572547723273),(55,3456788386828373837507289138230258900228161540),(64,3166850113202627131669033295454382120826470417),(74,3189150858733424164177580376726053472253952017),(76,5152328797761643523430703074508974),(82,4503234736435614099234905578946695),(84,68009715161149554038136982),(85,549707643026093256057979797638),(97,3434472668208656014157661867579379355255742470),(98,210560637960224),(99,1062178850868946647605405974547),(108,702608275946020885),(110,38387564200851427920691238),(133,954862087519248519),(135,1396149973036507155),(137,6715326459403781218327),(138,3456759802610970293228846808983953707041439748),(143,314468205850073573737623715848),(157,1117010915759415428),(181,3568538478916780642101172875009921033351348230),(186,999920078253432979),(189,1491011),(190,11363757332347545362452),(195,2576175538829464527169595507990557),(196,11806195456741503901717),(201,837758051981418645),(203,13577312605488242360361),(222,67405731727066671241920652),(224,14020088509751603462197),(240,28317776298909169624835092882556359134184931999748),(258,1153045214430617760),(259,1441221703773716511),(260,15938558905564990767164),(261,633902075796053850299794063534),(262,1139547611097506004),(264,1139542110049312935),(273,10773348923201055662084),(274,7727885295236613814003110897295401),(277,828761848849604741),(280,810742502202318980),(281,1026919682631073957),(282,1026915284316102788),(283,1026919682362613892),(284,1026919682631049348),(288,17613609726801645310645872814238875652),(292,262460819745340580137078677510),(293,14093884489945752133694),(294,262474118076966323544475885574),(295,7010591510958125162646),(299,11363649245956354228265),(300,1035923583082487942),(301,1035927981128999046),(302,1035927981531652230),(304,886398317425758372751909134373),(305,10921269719486788083750),(307,1445725307226742815),(312,26296424243129542303285273),(314,108505778346419773464436837),(316,111527465611576750140743753),(327,111225344864159682557190192),(331,130869725246509817381969958),(333,76170591758968490332553369),(335,2211017883516157902312198535028742),(336,102266259734690),(338,9187528004530670469273),(345,9445818464106941382829),(353,13577312602188096593959),(354,886396201694690895436865437737),(355,14093884489946423287870),(357,257522057164172478927826354196),(358,16711139430),(362,1144046262788145329),(364,886458763716739087169086742566),(365,65894058146388948185825332),(370,7010591510957521100935),(371,314473646385435442613234032681),(375,1139532208202645532),(389,7859141725703172726934),(391,2292182188181463838263381710028846),(394,419247152002633912475140212974032112369668),(399,1387141674136010772),(403,139654687866966),(404,1026924631305814181),(414,77380587593332632860598448),(419,128150822743997068924469279),(434,1116994424628510761),(438,126035017979635242799349786),(441,981889732597473426),(442,855787295844065437),(454,11363433064927097757716),(458,307041168527758110209454997532),(465,1139514621251829917),(467,1135011022027194523),(478,1720444882952609823),(484,628940642055360348704992313486),(485,139650796011678),(486,139650795937950),(487,314474553079809160784839688240),(488,37783433377473434231472176),(495,1400689310483333182),(496,1396198901773951026),(499,120960574529689),(500,887298196832829572),(501,896305396087570564),(503,1008926177124515936),(508,886458763938104537795170590758),(512,125358554316997),(513,9445818456959444263057),(514,125358017388676),(515,125358554259588),(517,13208377720165357969481),(521,12027664488512367419431),(523,999917328669024391),(524,126458200178887),(525,126457663250566),(526,126458200121478),(529,128106796458149),(532,13208364209916566986790),(534,72845344589573134576918664),(536,15053020595190753755202),(538,923326993851793540),(540,932334193106534532),(542,986377388634980484),(543,119860593524899),(545,93091568209844249846685716),(549,32519705027659348935003224510071125509804759826468),(556,108202919607636519910301769),(564,13577312602189103489072),(566,314474553079777618541930684441),(571,13245334269153927553118),(580,92364681314329),(581,116559507161113),(584,136353669521433),(587,8191322730618124664967),(601,1026940575633997924),(603,846776247090651289),(606,2150173130585465956269840052797468),(613,68916889244796382031904925),(621,1652879341253935148),(638,126035018123768025208995866),(640,1616862088905768998),(644,20771337609745775615891122542405337132),(651,999917328601890950),(656,1067476821644779680),(658,2515281263158786803703400460992540),(665,1139531116677685405),(676,38388006967746290587762736),(678,1720444883154198590),(697,1117015317564457119),(698,1148538865956675741),(700,1144037465621446814),(701,13208364209366676987945),(702,628941550262556261794629034137),(715,1117020816129425449),(728,309521885896220996390659399721),(730,77380587629359778128920757),(731,70124486763719268796407943),(744,1135039063399170237),(757,1400652473152299037),(758,2213857014314522877974),(759,1387155418031472669),(764,1116979029519540358),(772,1441205211233746973),(774,126457663250575),(779,1396149973305188390),(780,68010010412655666762342557),(789,13429734148748914294828),(790,255046176679795867854066466838),(791,13429788191944442740780),(793,1085495068914524333),(795,77380587534761645697310888),(797,594282856124500891624589729940),(798,8560320682280120287364),(799,1135037413527748780),(808,1643872141999194156),(809,13503584176538181550126),(812,1144046262788145326),(813,10920940921525658525704),(829,138554573168781),(835,1720444882952806462),(840,1396163716931960851),(864,14020088509751603200059),(867,6789217058628868120709),(878,881448370657337264749968433157),(903,1751936540138848260),(904,3481897),(905,1769950938648330244),(906,1787965337157812228),(907,67102393593621030745907350),(908,210015244632123),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,77682782190775287533609096),(913,126035128903311657187844116),(914,8301863581822666064020),(915,124826092160020613624643610),(916,3514653),(917,11843318661460032880688),(918,7932928713543084351635),(919,11437373172956055117849),(920,959370087072440473),(921,828750302635253896),(922,3481873),(923,11437445230550093045801),(925,1441205211233591313),(926,815235655193903188),(927,93695551328666361425813529),(928,14093884498193834369086),(929,38388006967746293205024816),(930,519972560685230346670207241320874834755615),(931,2629917),(932,68008866444275232283885589),(933,9297848145814540156980),(934,3383583),(936,3514655),(937,3547423),(938,3318049),(939,20771479616327491572077834781940203566),(940,13577312604388730732585),(941,3252517),(942,735374771010397199157640470569),(943,38387195256937462955900969),(944,13466582570659865747462),(945,7859141725702904152197),(946,2353017023687608002572683399430152),(949,3449129),(950,1441220604396306461),(951,3547433),(952,14020088513050675290157),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527466643500),(956,1842030525603495980),(958,72845455256526777146785932),(959,16643792983),(962,3547445),(963,2548009),(965,3137847),(967,15348159470078624301064),(968,3547447),(969,15385134060406556999730),(970,38388006967746290856157237),(971,1026918033095172228),(972,756685010740740136),(978,3547457),(979,6789226065828525580436),(980,129757943210021),(981,1144031963700273247),(982,63145550647122476797166260155119534116),(983,3252551),(984,67),(985,1148557009039925461),(986,959367887847719065),(987,3252569),(988,12950091770787864870978),(989,14610298737421724516418),(990,1441214007326769193),(991,3318105),(992,3318109),(994,14295867540),(995,3449173),(996,3514709),(998,14093884498193834369118),(999,3449175),(1001,887310291930628229),(1003,6789122482486937550995),(1004,7859141725702904266899),(1005,1026900988382969956),(1006,126035017979635242799374362),(1007,80273342496840),(1008,106393331105648845116801056),(1009,954843394345042004),(1010,7932928714642595979400),(1011,111230030337156604477898832),(1012,1134987379439861884),(1013,67101286662874168734933134),(1014,1143994578694602878),(1015,13023973324872827199510),(1016,3514721),(1017,1080944183911415920),(1018,107599010140684363347304516),(1020,3416421),(1021,3449189),(1022,3481957),(1024,2941225),(1026,3449191),(1027,3481959),(1028,11806195463339110563857),(1030,123709353795741),(1031,963850593599782998),(1032,881444743842984925567394422825),(1033,14905478176593219559468),(1036,819735405523927094),(1037,2271904730338006202848682145497134),(1038,1819524075560099884),(1039,1035908187637710950),(1040,7748766872050630666602952947974206),(1043,279807698323500495343442067494),(1044,3481969),(1045,684627416702812184),(1047,15237560107816880586802),(1048,1008886589873487968),(1049,810728206269186100),(1050,1153060609002791125),(1051,11806195463339580317725),(1052,881506399244266231986032812052),(1053,3209981195945246973981),(1055,1031445275242299525),(1056,126034354072493372836585513),(1060,14130714927699797540944),(1061,138548934582325),(1070,1153060607592603709),(1074,1031423831812808851),(1081,945894393560867997995703517246),(1088,1148550411231920335),(1093,138552828133500),(1094,419247152002633912475140212974033521770502),(1102,7268845915344198598789),(1108,120960573808661),(1109,8412544059460069523593),(1113,981901280825409620),(1114,136354073264332),(1121,1031445275242373253),(1126,959367887847760005),(1127,711649014467035166),(1131,14295900365),(1132,689133764974657566),(1143,15053034108739421585474),(1145,1121513417351659673),(1147,13208422760010325221414),(1148,1116993323170717828),(1149,881448370657337264749968695332),(1150,4612194980714644938793),(1152,1396163716932059167),(1153,13208440776058035019846),(1155,13577366650332836864017),(1157,9408979020254294057173),(1159,307042076661112988414421516332),(1161,1441185969645805597),(1163,4612235521360111583261),(1165,72846082459332233862955144),(1166,14020088513050473963580),(1167,37783433336941040001228877),(1169,572017632325533727),(1171,940942028867007175288410374204),(1173,287233222680611878381157646344),(1178,421967749342159458715783104809592705564676),(1186,945894393560867997995703713830),(1193,1031425481885687956),(1201,119989097627488584571437060),(1206,4612208498112744235040),(1207,1148541615004549255),(1215,792375319181330021054232731685),(1221,1153060608734363821),(1223,9445872508401713119436),(1225,1026919682966593668),(1227,7859141721854412128389),(1228,8707908163811224748200),(1229,38388006895683748747452445),(1230,1139547611097506012),(1231,131947905556497),(1232,17614319690372888063741565640026431525),(1233,169878707732528),(1234,1035926876180766772),(1236,136349240836228),(1237,86871083065377),(1238,8855473082259450224692),(1239,1396180210076278806),(1240,139650191056927),(1247,1139543211976859805),(1257,13577312604388730732561),(1266,11363649242107258052628),(1274,1387164214124453908),(1280,14905446623357811671084),(1286,1711436585663037499),(1292,144296839210555928168030771995941166981159),(1294,1013398437112299536),(1295,1711506404651393084),(1296,1387137825308483604),(1297,89464532510089730620424200),(1304,1441184869798633501),(1305,1139547059999383580),(1306,9335169523761287766069),(1307,107598235332395619655786537),(1308,1720444885033271358),(1309,14093884498192558907423),(1310,3023205),(1311,11363577188362450542617),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,138555176222806),(1316,14093884496544566927422),(1317,828761848581095557),(1318,544759509646406076895413289100),(1319,1860056471401062422),(1320,1116976829422428209),(1321,8302039248048467902494),(1322,11437373172956055117855),(1323,3383679),(1324,3137917),(1325,38388006981251043833643039),(1326,7822108621017824526366),(1327,3121521),(1328,2576175539736601708340871393149008),(1329,8301863582922177691784),(1330,13208364209916567396422),(1331,3416349),(1332,120960574726297),(1333,9445877009799632109692),(1334,1396146124611698710),(1335,2576175533993503016825790451154975),(1336,1148557009912398008),(1337,101715093651496),(1338,8301750989632757203080),(1339,2548021),(1340,2629941),(1341,1720444884831944759),(1342,3137857),(1343,1148557008301629628),(1344,309521886228302928163606331430),(1345,2629943),(1346,4685720720192743718944),(1347,833251703238492188),(1348,689132662241525788),(1349,14093884491595489198127),(1350,1441221703438303264),(1351,11363464595622852853780),(1352,16711139414),(1353,6198795141428650868776),(1354,1153045214363123867),(1355,119688268305299409180672066),(1356,1116976830227316788),(1357,9371635122109512581172),(1358,262470492037476332793191841836),(1359,16710811720),(1360,704584),(1361,140754468700221),(1362,7010591510957722353799),(1363,98966516506685),(1364,1153060607123431581),(1365,139102516387988),(1366,3416373),(1367,101716168220726),(1368,9445872508950931939516),(1369,9445872508949925167261),(1370,9335115471767049879709),(1371,210560637861920),(1372,34155880916661280966967316),(1373,725163659088871452),(1374,4686035998005652791334),(1375,8301741982433502462088),(1376,1013428126947205270),(1377,3383655),(1378,13171443699621292458022),(1379,1720444882952871998),(1380,9445872500154973159629),(1381,9445881507353287975065),(1382,1008908031625003048),(1383,6198822165229935296552),(1384,725163654659670032),(1385,38388006967746290587664416),(1386,170978219360288),(1387,3121461),(1388,3121509),(1389,11400650854583918886972),(1390,14020520895449146540148),(1391,314474553190408536241461411878),(1392,1139540463197847709),(1393,9187433413538822389784),(1394,1121498015665127448),(1395,116558433886232),(1396,1396185707164614694),(1397,13577312605488242302993),(1398,4685743240939793858592),(1399,3121473),(1400,38388006981251042155921440),(1401,108202919607636518030991401),(1402,6789163015433608175749),(1403,1337603178216423456),(1404,20771540461079818391499963723638341652),(1405,14227873879),(1406,139104060407869),(1407,38387896201690914952200230),(1408,2287666511357552230422),(1409,262468981064678267941168398340),(1410,4685743240939995267094),(1411,9298240004618901356740),(1412,1139514621721690274),(1413,14130777986341454708796),(1414,11363716799950899028004),(1415,15385147574505182167100),(1416,107598936367221066481573924),(1417,959367887847760019),(1418,1396149973036736550),(1419,846777897163399315),(1420,1396185707164639270),(1421,314470926191642825358326612016),(1422,1139534415078531225),(1423,2287666511357552099350),(1424,1396163717401862163),(1425,11437553330685045162015),(1426,35061136435334504106983456),(1427,35061136435334504106950676),(1428,633901471333153050184327495884),(1429,37783433390988081404280864),(1430,4612235516959112167456),(1431,10920981455571303841800),(1432,14020088513050675388461),(1433,4686036006802551136309),(1434,4685743240939995185184),(1435,115154464377296429972488212),(1436,1080989263283986504),(1437,1026919676791791668),(1438,114852565098911131373248581),(1439,1950092727203282982),(1440,1031425481885720733),(1441,1720444884026613847),(1442,107598936367221066481573956),(1443,851279847053607069),(1444,68010268423848631332905102),(1445,999920078253449373),(1446,2576128491667288936085707345477676),(1447,101167217877140),(1448,1391682107537244198),(1449,79172421296209),(1450,314470019275912684102266372134),(1451,66497856775238581375606917),(1452,14020088509751603454037),(1453,1720444882952634419),(1454,15237582613717973393446),(1455,1396146123605008409),(1456,14295400541),(1457,14294949909),(1458,38388006873147058443042848),(1459,1711436586065690677),(1460,89464237222577360865640456),(1461,2287666511357753475104),(1462,62870636653085369849487502),(1463,14020088509750529458227),(1464,716158662482231443),(1465,9445818456959444811983),(1466,66499000599473590939918484),(1467,1153058409375146137),(1468,828746454143238177),(1469,1396146124611698719),(1470,127558718095469),(1471,114852565098911132782731356),(1472,11806425148020893155345),(1473,314474553079800153585719427120),(1474,1720444885033271351),(1475,14093884498192760496183),(1476,963886880570671156),(1477,11474397264393022095380),(1478,1445689568937689110),(1479,2287643989510319243286),(1480,8302025743298779676831),(1481,1144031961552592921),(1482,120960574455877),(1483,4320519713612535568409846216097809),(1484,8302025743298712887456),(1485,123151745474585),(1486,1008889885857865801),(1487,123151745474645),(1488,209461126332464),(1489,1013429776952729733),(1490,89464347903039054343880729),(1491,1026940576103776404),(1492,139103322153156),(1493,14093884496544566927454),(1494,2150128559605231334346751075393563),(1495,172884213875445638383925584918761343156265),(1496,3137895),(1497,139654620749947),(1498,314470321470415540720478142508),(1499,13208337187767704928294),(1500,1819512527466668073),(1501,15200626083974682902576),(1502,14905446627756328017964),(1503,38388006967746293205008422),(1504,38388006967746293204910118),(1505,828761847977156741),(1506,35062058772539289297477652),(1507,13171484235866900856880),(1508,13208422760010325221446),(1509,140754467790909),(1510,1153045213624926303),(1511,9445818456959444705440),(1512,9445746393866908729503),(1513,9445818456958974943392),(1514,9445746396066401747101),(1515,1153045214430232657),(1516,963869282008637492),(1517,828750302635278469),(1518,846777897163235461),(1519,66497856896837421320347796),(1520,1153060609002873020),(1521,117111143178393),(1522,2535603292889062655211326757535792),(1523,9445800442560800989344),(1524,1067447680156934276),(1525,2576175539736601708340870654853168),(1526,9372026932528314458153),(1527,67102393539577835217404049),(1528,1135011021691650204),(1529,1031425481885515909),(1530,1153045214564450385),(1531,4685968442362444513312),(1532,314470925933343354736590848032),(1533,9445818464105330507885),(1534,13208364209916567396390),(1535,963870386419851397),(1536,1139534415481462938),(1537,314470925933311828438882189343),(1538,131951059410985),(1539,4686035992510107738141),(1540,76169189653278906742243481),(1541,1724912746170286112),(1542,11806488197315359408159),(1543,6752319063033396625460),(1544,72846082459336082153635976),(1545,13208332683068834390054),(1546,136349105922089),(1547,14020097521899197399100),(1548,9298239956233342033961),(1549,16643711001),(1550,130306356584580),(1551,314470925933343368481358725158),(1552,139103322153108),(1553,1153045214430232671),(1554,117107921592453),(1555,959367886438342789),(1556,38388006850629059836379167),(1557,1153045210403168349),(1558,9445872504553489531077),(1559,1720444885033402430),(1560,1720444885033213983),(1561,1135007172124975158),(1562,1135033560404377661),(1563,138548934672445),(1564,4686035992507624718367),(1565,14093884498192089202719),(1566,1396163716931960863),(1567,11843278096073809510436),(1568,9445872506201682968733),(1569,1720444882952609847),(1570,16643792921),(1571,6493974569610130817105),(1572,103366442524805),(1573,1441221703773708313),(1574,1135026966690889852),(1575,77380587588826831726772405),(1576,1035947774888738918),(1577,16643792981),(1578,111225344864159682825683021),(1579,70124486763723117422649479),(1580,1441214007192395808),(1581,1657386792460812336),(1582,16644497494),(1583,968361341395042451),(1584,968373436358566035),(1585,86441664369572614550798343),(1586,8043708269822869651508),(1587,1117018059497611305),(1588,887303695062114436),(1589,108202698242201285109932073),(1590,108202698242202934377373737),(1591,14093884489946423025695),(1592,1441185968370745361),(1593,981897982156111924),(1594,139102516584605),(1595,120960574726277),(1596,1396183508611162150),(1597,11437229051169969717255),(1598,1144034165945630846),(1599,13577871053491706593360),(1600,16643792950),(1601,16710942774),(1602,435807185773826451725500874887),(1603,136903559659574),(1604,59243416400319521383055493),(1605,999917328065290393),(1606,14020097521898996146236),(1607,14765694997),(1608,15302434957),(1609,968387732626989206),(1610,1720444884831576111),(1611,8043708269822064246824),(1612,107598678076773038438522916),(1613,13134604256868827963428),(1614,1819512527668027438),(1615,756690507694317608),(1616,107598678076773038438522948),(1617,262463237744553761983627837444),(1618,138555176222774),(1619,108312969494662),(1620,6789163015433339699345),(1622,118207567093831),(1623,1720444884026376251),(1625,72845418376549429549342860),(1626,2271899778577775274351287710793772),(1627,15053047628335000698926),(1629,981902380337037398),(1630,11843278096073809510408),(1631,31434358922440823179313160),(1634,9150553446643297149060),(1635,31133566412661804285370376),(1637,1860056473280430142),(1639,125358620967044),(1640,125358621237395),(1641,38388006981251042021662752),(1643,2941239),(1644,257510268735388608101024530440),(1646,6510264345),(1648,72845455265533976401526924),(1651,209460992016416),(1653,31132127499066211769253910),(1654,257522660298858163390787092488),(1657,1720444885033402462),(1658,66498484090639526938181777),(1659,1153060609002741965),(1660,72845455265533977341075596),(1661,117654254436377),(1663,7895918079571503816727),(1664,107599010100150317097787465),(1665,130307430326404),(1666,1396172513025081391),(1667,11437445226701466550279),(1668,7674638256168252850309),(1669,1117012568382750917),(1670,515044718053547161499015979150),(1671,106389051217826614702506001),(1672,846777897163399321),(1674,14130768977492731273276),(1675,1139543212715417820),(1676,1139534415078654100),(1677,1153060609002873052),(1678,68915560935096890342711444),(1679,1720497661725851703),(1682,6789122481387425898629),(1683,828749752879423623),(1684,14093884491596093440062),(1685,14093884491596093464607),(1687,828750302635262087),(1688,8412544059460069523588),(1689,1121526065091354820),(1690,9187235223271327522856),(1691,1035925232349929606),(1692,9445872506202488479932),(1693,1616862093402554430),(1695,107598678099293235598630948),(1696,563012082606710825),(1697,14765695109),(1698,1139547610023370909),(1700,9445746397715132317841),(1703,1441182120549810207),(1705,11437553313092724842521),(1707,1013427027905642644),(1708,139102516387993),(1709,77379554490089512451121301),(1710,123709353599124),(1715,4462669916623847844076646281920645),(1716,9445872497402100031643),(1719,14020097521899197399069),(1720,125908376780933),(1721,126035018222850514941829173),(1722,633893310382754741953678794902),(1723,93091568137790504300855325),(1726,999917328669073543),(1727,9445881514501254660255),(1728,1139540462392541341),(1729,1441205210763886623),(1731,139103322153093),(1733,55616823417926319323906193),(1735,1139547610023428253),(1738,9445746389465640984721),(1740,1139543212447015076),(1741,2353039321721917269672125079879748),(1742,9445746397716004724893),(1743,1441185969645789209),(1744,1396185707164614678),(1745,1396185707164639254),(1746,123709353599129),(1747,1139543212782297220),(1749,8892344075504718553248),(1751,968373436022988947),(1753,1013428127551135879),(1757,1153061706366836926),(1759,11437553330685045284889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752700,get4 s2752700 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752700 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a92655c3a30dbd 0x5bc1504aa58266 0xe8c0d781ab010e 0xf1c1e282a09963) (w 0x12de1d084b6878b 0x5265cc3111201 0x33060048013001e 0x325a02bc16d00ad)) (q (w 0x2f7c1504c97801e 0x9541724bdf8746 0x15e093805685cb 0x330e12880750501) (w 0x292202bc01100ad 0xf1c1274cc98d0a 0x2c241688280849f 0x15942b78c72999b))) (q (q (w 0xf1438b82a099ab 0x336e32586628e2f 0x57266fc0750fbd 0x26a2671c12f03ee) (w 0xe209cc13d0272 0x333233dc5c30cf6 0x4cc0844ccd865a 0x270a084c0c90006)) (q (w 0x2472672c4e30d4a 0xc5c5a64ce994be 0x49c09689a899df 0x33f629688b499e3) (w 0x344e25084a71169 0x1c14690c4ab0b45 0x34b62b788b49a47 0x263c36d84550b3d)))) (q (q (q (w 0x19da69ec6f90ae2 0x1d44d44d478cae 0x32160398c849a97 0x2f226a6c7051a35) (w 0xb440e74bc98c86 0x355627189c29aa3 0x298a6afc1271031 0x1aea6b0c075025a)) (q (w 0x35963018d638e0e 0x1fb25a2cb4516fd 0x1d43f44d6b80ea 0x1c8435d4d6d80f6) (w 0x15f42cc4d798c02 0x10cc21b84550b46 0x20b22bec98f0db6 0x208c5754d7b8f4a))) (q (q (w 0xcee19d87409b0b 0x2efc41e8a57105e 0x26ec1bb85a5123a 0x35944e086a1065e) (w 0x362634f89c70d7a 0x295c417833b17f9 0x190c69f87f71586 0x84c35089bb0b4a)) (q (w 0x27044dc8b391b12 0x1a7c4e386bd1aca 0x35e403d8cde8677 0x25c434a833b10ca) (w 0x133c25c888b136e 0xcee27184e1095e 0x152c46d81f70399 0x219c0f18bf91806))))) (q (q (q (q (w 0x330c66682e105fa 0x3c58480a704a2 0x1f7c0bf800d00ea 0x22dc19980e901f2) (w 0x300a053c39906ee 0x7dc43388db05f6 0xcb40b181d10402 0x14ec1da80a704fa)) (q (w 0x313c2be83770a56 0x1a843008d451376 0x1c0c6b286bb1382 0x133c4db8971138e) (w 0x138c19d80a78d3e 0x5fe6aa8ce509c2 0xd0219dcc9519b5 0x1c0435d482f8f12))) (q (q (w 0x198a601c6031673 0xd460e42a38546 0xccc60ec5bf0b7a 0xd0434486e8992b) (w 0x337e66b8bfc999b 0x172a642c3031909 0x1d5a672c647048a 0x138c44747578c46)) (q (w 0x5fc6c4c4e51af3 0x14b429e801282ff 0x36466bd83da9b1b 0x25526c9c6850895) (w 0x5fe0bf8d9789c6 0x11ae334846b0cc5 0x29cc1ad84e51141 0x29cc5c4825f02fe)))) (q (q (q (w 0x97c26784b902fe 0x1a9e3538a1082ff 0x22d25c4c53d19f9 0x28a267ec5630ada) (w 0x36346324da98d3e 0x14ec6394c658a5a 0x49c3f94dad8a56 0x336e1758cda9b63)) (q (w 0xed451f8a770e5d 0x36d62068902947f 0x5aa6dbc16d1351 0x5826dcc7a50f0a) (w 0x7f407980e71ad6 0x357a6dec35f0e4a 0x49c3f64d5f825a 0x34ec5fe4dc1825a))) (q (q (w 0x37161098d3e9b87 0x2a726e3c2cf04b9 0x18aa6e4c51b0a16 0x1d543bb46518ca2) (w 0x372e24f88b48eab 0x373660b8a59170d 0x35926e7c4a50b45 0x200c6094dd186be)) (q (w 0x375655685ee9ba7 0x6a26cec5711b39 0x180435d4dd782e2 0x37543c44dd99372) (w 0x126e24d86669bab 0xf526edc6391169 0xbf41504ddd8e56 0x14ec45a4ddf8606)))))) (q (q (q (q (q (w 0xec46514de18a56 0xeb45de4ca3875a 0x378e1dc8d28977b 0x27025fcc2fb17f1) (w 0x12342924de59806 0xbbc2d3857c9bcf 0xbbe1af8dd9136e 0x9226ecc6a512e1)) (q (w 0x37a61d783b705e6 0xfa6f5c6a11375 0x335c0374ded9586 0x1d7c3ae826b007e) (w 0x1be12183110436 0x1d763c883b50e6d 0x1ffc3fb876f1bd9 0xc442d2821b0b5a))) (q (q (w 0xe361c6888c8ebf 0x20e618f885d1071 0x364a42ec69d1ae5 0x1bb4375864b0c92) (w 0x178c512488d877a 0x1b7401f4d73940a 0x1e343fc8711100e 0x86c2d286990f12)) (q (w 0x295c4a24d938622 0x20c04049459586 0x3c3ef4ded8322 0x35d26f7c0130012) (w 0x176c64c4d758ade 0x37c632b86709933 0xf5c6f9ca7d16b5 0x2f826fac3b515da)))) (q (q (q (w 0x17f438086311332 0x1b9c1d78bb49333 0x295c53d46e78dd6 0x37e61e281ce9bef) (w 0x34a26fdc5f10b79 0x263a3aec75d10aa 0x34fa5f3c6db17ce 0x15bc2cc4bc7978e)) (q (w 0xd5c09781609bfb 0x380638d8c9c9bff 0x1b6a3d3c3570f4d 0x263a701c6390a8e) (w 0x7f42d1498f88aa 0x380608d8e009c0b 0x1b6a1d2c36f0749 0x9e4505498f931e))) (q (q (w 0x9e6308861318b6 0x3272309c3110bdd 0x14fc6554c5b85d6 0x168429d8cd4993b) (w 0x381e0fb87030b46 0x2d5a704c2150641 0x37cc5934b5781e6 0x60628181809be7)) (q (w 0x295c5568b5b0645 0x382e1ea879b0f3a 0xc441da89a30645 0x383e03889a89c1b) (w 0x2a92634c03118d1 0x4bc6af4aa586a6 0x16de1a985b69abf 0xcf251bc5db146d))))) (q (q (q (q (w 0xd4c62b433d8e0a 0x18660f9861898af 0x9d21f2c3e51605 0x179c40842758bae) (w 0x1b7634c86dc9023 0x702063c319018d 0x1a4c5bf41c18d2e 0x254e1ad89529607)) (q (w 0x1d5a052c00b0149 0x183c18747578c1e 0x1d7e2ed875e861f 0xfa5bfc5d7178d) (w 0x177c112403f8436 0xf8e1f18a18844b 0x112a04ac1d50129 0x40c198444b9936))) (q (q (w 0x350c2024a198742 0x131422d86bb0b66 0x2f1e38185370db6 0x3212063c4b5018d) (w 0x10ec05244b583e2 0x15e0738056814b 0x1d7a642c5db1b25 0xe84688475f8d36)) (q (w 0x308e0e88c229937 0x2d5442a868d167d 0x336259fc6431a52 0x219c02f81e305ea) (w 0x1f7c0968d2714c6 0x2f0c11a833301d2 0x17845074b5583ee 0x128464b4cd98bd2)))) (q (q (q (w 0x364e34f89c69a23 0x156c6f14e1189c6 0x2e7e2708b9e9c27 0x384a70ac52b0af9) (w 0x1cda52aca550f16 0xddc6c74a7794ee 0x2ab42f78323116e 0x1a844dd87370f12)) (q (w 0x25c434e8311076a 0x2e7c352893712aa 0xfa6c7c4e31c22 0xf4a708cac30e22) (w 0x13642e64e178f36 0x38663c48803068a 0x236c2ad81d71be9 0x18dc1bb839f16aa))) (q (q (w 0x90c1da8c9b116e 0x2bca5aac4e3126e 0xf5426a879b1586 0xddc32182f7167e) (w 0x2d5410685b51382 0x25c44dd83b50486 0x138c25c8937138e 0x175435086a50d3e)) (q (w 0xd745cf87030d76 0x29522dacd8f1b12 0x12844334a55876a 0x7dc2b782fb0b42) (w 0x29541c188db1c1a 0x38542be853b1bde 0xbbc30089c71bca 0x1c0c5bb8dd91bd6))))))) (q (q (q (q (q (q (w 0x1a7c601869d173e 0x133c6c4835f12aa 0x2d562da84e109c6 0x29e44786a5014d) (w 0x13842da8b5506b6 0x34b22dac4e309ca 0x2fbc38b4b558aca 0x177c1344717878a)) (q (w 0x136e26d865297df 0x632329c5f902b9 0x37cc1eb418d8e8e 0x12617080488e8f) (w 0x20146d184d91205 0x34b642a884f0f22 0x135c2e48cd71b45 0x175c6968d2909aa))) (q (q (w 0x34b61da85a50c86 0x35526c7c6c31539 0x6241ed45b58b6a 0x379603b815a8313) (w 0x57c11a81f717fd 0x22ac1998b4f02c6 0x223a11ac35d0d4a 0x30fc0c440d981b2)) (q (w 0x27044dd82f70486 0x6261da8937116e 0x90c03781230685 0x3540718311190a) (w 0x26e44aa89bb0bb6 0x138c27289c7137a 0x1a844b88937097e 0x2552037c4e30d4a)))) (q (q (q (w 0x16d225fc8b701c2 0x362037c69f00de 0x133c0378d45046a 0x16d42718b9f01a2) (w 0x3661da875c80df 0x25c44aa89bb1382 0x16742a589c7126e 0x267444786a503fa)) (q (w 0x12fc38186a10a7e 0x1bc2da84e309ca 0x62211ac69f173e 0x271c4b883330426) (w 0x1a7c35d820d0baa 0x1a946a2888f06ba 0x138c03786a1046a 0x34425c870309ca))) (q (q (w 0x1be6aa8b9f0b6a 0xb620c4cd510791 0x1f543e88791100e 0xb6647b8a48846b) (w 0xed432783df1a09 0x25bc00982da87bf 0x1c0c5cf42db8ac6 0x300c4aa80e105de)) (q (w 0xd7c27084e30d3e 0x1bc2da84cf1b12 0x138427180a685df 0x1bc177835b09ca) (w 0x29e584833080df 0x1672037c06f1aa9 0x12fe29582ef8aca 0x368a2dacb090dbd))))) (q (q (q (q (w 0x1fe441c475d821a 0xc523e8c21b155a 0x1a6c4fa831f0442 0x1f56273888e862b) (w 0x325a41cc4a10b35 0x22524fac52f0a82 0x3bc5554c8589ce 0x351601984cc9557)) (q (w 0xf6a4c5c98b0db5 0x2e262dc3d718b6 0x6fe0b881bf1746 0x35462b780a1039d) (w 0x27e2168c2d10541 0x99c3a34d898d4a 0x3302133c3b91896 0x33062a2852f0a82))) (q (q (w 0x37ce29b853f1171 0x6fe04281f3037d 0x1dde1bd83870eed 0x1d1a70ac4510809) (w 0x1a944504e1b8772 0xecc0ec82709c3b 0x110e34d844284e3 0x31ca70fc4e91735)) (q (w 0x3832710c20511ae 0xfa2711c38105e6 0xfec21f800f0026 0x8540f04e2587fe) (w 0xce40bd83110436 0x5d60ba801283c3 0x392089c1170225 0x3963d8870f0e72)))) (q (q (q (w 0x1d62387c1f11961 0xbec42f4739890a 0x3ec4184cb185ee 0x26c05c4e2781d6) (w 0x352e03d8d4a9c53 0x2ea2091c12318f5 0x31ee009843f07d2 0x20d4252800f0012)) (q (w 0x1c1429b85a3040a 0x1f4445488409c57 0x2104454831e8fa3 0x22a63bc8cb69083) (w 0x95a65bc4051751 0xc4412b49a39346 0xe0c51986de9c5b 0xa9435d4a3386ee))) (q (q (w 0x38be29784c4854b 0xfa718c0eb0fe5 0x1c44403844301be 0xc443c4878d155a) (w 0x21dc03489c29c67 0x350c68184c480d3 0x642214e358db6 0x32643ff876f0f0a)) (q (w 0x1a6c2ed821b0ebe 0x95a00cc2430622 0x1d7e18880191796 0x2006609880116d1) (w 0xa925b4c35f1805 0x116c26642a586ba 0x2a8c29b87d09797 0x90c60947d18a6e)))))) (q (q (q (q (q (w 0x8741f985ae9547 0x15041f745af8bce 0x23342024c038a5e 0x14dc6a18cb69827) (w 0x32de34684589933 0x2f9a397cb8b0e5d 0xbd441d4b8b82a6 0x38de29b8e3497cf)) (q (w 0x26ea71cc4eb126d 0x127c6fe4e3b89d6 0x38f629b898e9bfb 0x38ba71fc5371a35) (w 0x14dc36f4c2d985a 0x2f5e0e88bd69c83 0x33644e085df1375 0x24dc2ee894099b3))) (q (q (w 0x1d7a721ccd9128e 0x3712722c80b0f0a 0xc241444dc58ff2 0x1d7e53b875e9c8f) (w 0x392614883011a19 0x3432725c2e307b5 0xedc7254d0d8142 0xc0618082a09c97)) (q (w 0x36024a2c2431289 0x299231dc5450c76 0x39226c0c645081e 0x3dc2664e49813e) (w 0x393e03b87de9c9b 0x38c21e1c3c30dd9 0x46c4b14e3181f6 0x183c30887e68237)))) (q (q (q (w 0x258e04d87ec8fcf 0x2552728c0210b55 0x8042cd4e539546 0x395e54d88a49cab) (w 0x341a489c3831225 0x2ef43b9871b0236 0x4845274d07875a 0x13546944e598ab6)) (q (w 0x3ac6b54e5b9206 0x2b0c52b8e5a9ad7 0x397629b8d4c9cb7 0x2b0c52b8cc908b1) (w 0xffc2e04cc98c86 0x391455145c1845e 0x397e3bf89f89c8b 0x25544e383b50ebd))) (q (q (w 0x1d7e4dd89b9126e 0x27bc49e8e4512b5 0x1a7c3af84e713e2 0x153c06c475f9cbe) (w 0x24dc4aa89c71382 0x27da06cc9bb136e 0x27bc4ad89fd1a5a 0x1c0406c84e713e2)) (q (w 0x3663af8e5f0dea 0x25dc37ac4e712e1 0x36606c8e5f0d4a 0x2e723afcb9b1129) (w 0x13a44474b9b89ce 0xbd4035878e973b 0x281443b821b0fa2 0x1c1471b478f8e0a))))) (q (q (q (q (w 0x15f629b857c8fa3 0x9bc51b8427032d 0x2b0c3b787f91046 0xbdc6da880b1006) (w 0x28b4512821b0c86 0x15f43818a051292 0x109e72184cf1216 0x22842bec7031c69)) (q (w 0x36429b87d1084e 0x15f4508442789d6 0x109e06c8537084e 0x14dc213857d1385) (w 0x15f44b3442781b2 0x36606c8537084e 0x36472f82a51909 0x1b5c263442789d6))) (q (q (w 0x1dbe07e835d0662 0x3642138e5f1736 0x3641528b9c884f 0x2e6e21389b71386) (w 0x26dc5cd876f1739 0x36606c84271386 0x362213c4eb1141 0x2bf41ea4b9b9c6e)) (q (w 0x186c3108775103a 0x198c5a1848d090e 0x1e944118851032e 0x36d44058ac3100e) (w 0x289451682f70c86 0x28144a48a111c86 0x1be44d38a1b1386 0x14dc5cd87030e0a)))) (q (q (q (w 0x1a8472f40d981b2 0x139c5ce4afd81b2 0x2e6e35080d89687 0x2e760f281eb10b1) (w 0x2552642c4e7116d 0x2b1c4464e3789ce 0x2b1e27387de911b 0x39164a683b51261)) (q (w 0x36c2730c4e7138d 0x38c40b1815d00ee 0x5726d8c1f51a4e 0x109c4e14e3186ae) (w 0x2ae2732cb9b1cc7 0x3442d18a3303a2 0x2c746108e3d12ce 0x2bf429b8a251cca))) (q (q (w 0x28ce5cd8949140a 0x80458e878f12cd 0x252450285e71c56 0x2bf45cd89c3084e) (w 0x2c7473244279466 0x1abc4c1478f95fa 0xe0c55cce0d1467 0xbdc06880f7118e)) (q (w 0x1e3c4b38c210d36 0x1be45128a2d1cca 0x28144a484270e0a 0x36606c8afd1736) (w 0x109e50b84950fcd 0x2d9a3c7c3851655 0x26f230ac60f0c2a 0xee43c74427884e)))))))) (q (q (q (q (q (q (q (w 0x8f4120478f83b2 0x2a5c28780e48483 0x3963d887150f76 0x1f9e4fd8707144d) (w 0x211c374865f16cd 0x38343bd878514ae 0x1af434b83110646 0x20e62b788388cbf)) (q (w 0x284a54bc21316f9 0x290439b8afd8d42 0x1ea41344b7d8f36 0x179433147a98e22) (w 0x9146e14b9b8c3a 0x6540bc43bf877e 0x3360dd80cd06e2 0x10dc21d88350959))) (q (q (w 0x270a0ddc9d7032b 0x399625c8dc38922 0x7dc2cc88a10376 0x6ee295859d03f2) (w 0x399e4da84f11125 0x6544e44e698d46 0x2242734ce690d46 0x1bc0ca89b309d6)) (q (w 0x7dc2cc81bb1cd2 0x656295859d03f2 0x5e426f800b0835 0x1ab436f8371019a) (w 0x30020bccc01019b 0x6ee295859d1ad2 0x14ac2ce843b0199 0x3360dd8c01032a)))) (q (q (q (w 0x312a0ddc4ab1cd1 0x190c330882d0f4a 0x1a7c4f089ed0bba 0x186c0dd89e70d42) (w 0x26d436f86db06ee 0x3344f488df1126 0x6542958599090a 0xd744ac41bb80de)) (q (w 0x186c33580190d76 0x1b6c4ba893b13c2 0x277c3528dd10d42 0x368a6b4cd4d13d2) (w 0x37564c183111baa 0x80425681791ad1 0x10ec03781bb03fa 0x14ac2cc859d086e))) (q (q (w 0xdc40c94179832a 0x64e2958c210a0a 0x1f3c429868709b9 0x10340da874f0ea2) (w 0x5941e0855b0242 0x14144ed8973139e 0x275c34f86a50d42 0x64c46e89c91366)) (q (w 0x16740e880cd0dbe 0x3360bc81950a56 0x5e60f381d910b5 0x64e4ab806f12b1) (w 0x32820cac7f91941 0x1bc48441bb87e2 0x1bc459443b921a 0x3c20d46879976))))) (q (q (q (q (w 0x3c63d474f88e6 0x1d462538ba31166 0x3522429c8d70959 0x158406648b38ace) (w 0x1b4433e86d49213 0x15d629885748da3 0x2bc41eb8a83135d 0xdf45a646d5876a)) (q (w 0x2ef45804ba38712 0x201413085ac9603 0x2e0c426884f0ff2 0x1a4c2d287cd0c86) (w 0x49c72742618c3a 0x57469788db10ce 0xe3c7044b8382c6 0x2a5429c8372871f))) (q (q (w 0xdc41d443738b3a 0x1af41e84371833e 0x1bc4b943a9876a 0x205c31743d192ea) (w 0x123c62a48178ef2 0xe2c5448330952b 0x26ca62ac31b06ee 0x332c3cd4c7b89ce)) (q (w 0x35261eb867d1997 0x1026b4c3830081 0x2bdc1374e09870a 0x276a137c2f500d6) (w 0xe141ea4af78d3e 0x39a617b85489c9f 0x26621984510131 0x18f2397c3110e5d)))) (q (q (q (w 0x14b421f463d8bfa 0x2f1c351843a887f 0x83c1498c088877 0x29dc5864293853a) (w 0x2a8a14ec21b076a 0x244253bc73719ae 0x29dc4788dd109ce 0x1a9440c48f1876a)) (q (w 0x302600680070022 0x1cf2478c8f11209 0xd74199829300de 0x1a8c486820f001a) (w 0x24b44788c088527 0xa4c41986a3121a 0x1a7c0088007001a 0x2416350891891e3))) (q (q (w 0x5aa478c92511e2 0x2c645908737048e 0x211c3d287910f0a 0xed435e83110d9a) (w 0x207c34f892d1812 0x24a434b83850d42 0x17f42de861b0c62 0x23fc10788f1122a)) (q (w 0xa4c41986a3121a 0x44003800d124a 0x10ec563891082d7 0x24a4351890d06be) (w 0x20cc47f8c090f2a 0x1c00689250526 0x83e0b589210022 0x1e44403885505b1)))))) (q (q (q (q (q (w 0x90c39b85df0f1a 0x30241da820f0f32 0x3414988330c86 0x5ac4908011000e) (w 0x1a7c3f6416b924a 0x34492816b041f 0x24144418011000e 0x14f421f416b924a)) (q (w 0x10ee3dc855e8527 0x16a426685070da1 0x1f14202443f87da 0x16a6326843a8abf) (w 0xc4406a80e30001 0x2ac23e81c881ab 0x11cc20d40ab89be 0x214426887cc81c7))) (q (q (w 0x36d440188070f26 0x982268c5a50d7a 0x364414742618bb6 0x172c20985c8851f) (w 0x1dec70887808827 0x14e426647b98622 0x23c6229859c9107 0x243247fc4eb0fbd)) (q (w 0x33a4331490589d6 0x18742eb86430d7a 0x1f7c35189049223 0x34003801102d6) (w 0x168c0d086de920b 0x24863528360922b 0x1c482c9051351 0x1672003c00d0022)))) (q (q (q (w 0x462b0800d8a52 0x24b617d81e707b9 0x2c7a560c1311581 0x16aa563c311070a) (w 0x1a8c4d44c09883e 0x384635188b49b23 0x2512209c7af0825 0x14e426247af8bbe)) (q (w 0x39ae3008b06928b 0xfa45f184eb1055 0x10d421c8d911976 0x39b63ef8007087a) (w 0x32ec73684e30fc5 0x10f421a84391b22 0x1f7a736c7df000e 0x10e46c88cbb09c6))) (q (q (w 0x39be003843d086a 0x1e4c69f831d0d99 0x36d440187f9148a 0x169430e86970d7a) (w 0x39c65d483ee863b 0x39ac40f831d0fb5 0x2ea435087ed0fd2 0x197427383ef0d3e)) (q (w 0x10e46c88cbb07d2 0x1f7c003843d086a 0x39bc3f18e6d1066 0x36442688cba863b) (w 0x1c21e84350872 0x83c3ef86810d1e 0x39ac3ed87e9063a 0x197400383e9086a))))) (q (q (q (q (w 0x83c350881e841f 0x36442738cba841f 0x10f421a8439063b 0x83c73887df000e) (w 0x10d421c83e9087a 0x83e73787e3000e 0x1e145618cb70645 0x190c3678847107a)) (q (w 0x207c34f87ed0d7a 0x23f42598b070be6 0x3443f483910d2e 0x13245d480150a0e) (w 0xfa432e8945098a 0x10d421c8d911976 0x39b44198007087a 0x1e642f48e6f0fc6))) (q (q (w 0xfba107c7df041e 0x10d421c820f063a 0x83e3ef8007087a 0x26a218ec64308b1) (w 0x7dc052420f841e 0x76c61c40a58ade 0x12ce27289d687df 0x332268c5e91449)) (q (w 0xcec3bc45f38df2 0x203a19dc37f0726 0x203a340c0e901f2 0x203a3ccc07700e2) (w 0x367247ec07500f6 0x29143684b078dfa 0x316265bc79d1873 0x1322735c6d115de)))) (q (q (q (w 0x95a211c7c50846 0x2dbe5568a4516de 0x27b4738c4e3138d 0x31f44ed84731582) (w 0x1674229852d0a72 0x39344ed4e738b42 0x14f470284511ce2 0x15942b789ed18fa)) (q (w 0x31f2726ce730ad6 0x1b3a739c56f11ae 0x291456185cd0d0a 0x90c13687690ece) (w 0xe443508a15081a 0x141c29b8a2f0d2e 0x2fb40358e730b3a 0x28a44e385e910f6))) (q (q (w 0x12842538c7c8b9b 0x261c2e6832697db 0x232c15286a512d6 0xc9e5f6825f1c9a) (w 0x131c2a0840517c5 0x120a2e6c229044e 0x1dbc15245798af2 0x39844f645cd8b9a)) (q (w 0x34c401b8be28edf 0x290461e4bed86ba 0x370413488ed0ece 0x1c342ca815d05ee) (w 0x90c54885e11452 0x1c1c27389fc84d3 0x1a94548898704d2 0x1a841178a15138e))))))) (q (q (q (q (q (q (w 0x17341ae821317da 0x9a626382a5129a 0x89c2afc55f17c5 0x276c54d82690452) (w 0x147c54e426992d6 0xdfe1bf83930a1e 0xe4e3518b93138d 0x28b413485cd914a)) (q (w 0x2a6e2758a9084d3 0x271a5c9c5cd1459 0xae41054bed89d6 0x1d92105c291055e) (w 0xbdc2f48697070a 0x1c1c3818a29145e 0x393635289868ecb 0x3512536c24314d9))) (q (q (w 0x17f41054d45806e 0x2fc23c80b68417 0x1dbe351876e9cc3 0xe0c5178c411195) (w 0x1a5c5354c41870a 0xad46208213161a 0xad618d82310572 0x28a4535c2f717dd)) (q (w 0xad43c087110416 0x84c3508a150486 0xc6c1188237129a 0x2dc07589628417) (w 0x2c9211bc1f502b6 0x82a15ac697070a 0x27f438185371a8a 0x8dc43d49638ede)))) (q (q (q (w 0xadc3b2805f00d6 0x8c41058dc1055e 0xc6c1098d45138e 0xc443b789fd129a) (w 0x1fb435a87d8846f 0x2940fb820b1b82 0x14e4294853518fa 0x82e3b789fd046e)) (q (w 0x1ad42d0849f064d 0x82c07d802902c6 0x14d42948c7d0ade 0x240447681f7046e) (w 0xe14586877b1482 0xc444b18a2f0d2e 0x1dbc4fe894d0426 0x8de17b8e4e8417))) (q (q (w 0x2e4c726820b1521 0xf846de420b945a 0x75c3bd88cb1482 0xe144d882b5161a) (w 0xabe4c383110d2e 0x37040b08d6b02b9 0x3ec0148162856f 0x2ffa15bc1f7056e)) (q (w 0x1a9415743278d4a 0x23b41af8bc7145e 0xabe1af8213056e 0x28b4157876f13f9) (w 0x28b413485cd0416 0x11fc26f420b93b6 0x14d46e7426988f6 0x15e0f78056855f))))) (q (q (q (q (w 0xade0d483a7035d 0xe9e1c581e307b9 0xf8638385fd0d75 0x166223dc4871bcd) (w 0x28b22e6c49f0e0e 0x14c426347658ede 0x28dc1218ac48edf 0x1ee24b1c5db0b4a)) (q (w 0xc4412b896307e6 0xfce07b888284af 0xc440ef80d7164d 0x2e1423786e89107) (w 0x34c0238a5701ca 0x2c7c28f879b003a 0x334c1eb82b5164e 0x220c35e831115da))) (q (q (w 0x761c58697076a 0x1a7c4fe8bc7145d 0x2edc26e496395ee 0x17841a38235100e) (w 0x4842ad894b0486 0x36d45034235881a 0x25a43a5880512a6 0x289c7098a55109e)) (q (w 0x2bf41dc82351ba2 0x22721a3cbc7138a 0x16566a184c90b2a 0x2f1c4b183471949) (w 0x12e45e381f711d6 0x2df41e943478afe 0xed442582f503c6 0x252c43c889d9192)))) (q (q (q (w 0x3dc3f48d6d00e2 0x5745ed80eb0e96 0x258c5e3834702c2 0x23aa1a3c57f0972) (w 0xbec0eb88791a4e 0xed41888e0d164e 0x27ac0868346958b 0x21543c886a31b46)) (q (w 0x190c562867d0dd2 0x1a846e88a13144e 0x3ec07587e901a2 0x15fc4b183b51192) (w 0x3dc25c874b1096 0x4342f64ac5978e 0x80403888eb02c2 0x252c44e88791a4e))) (q (q (w 0xc44464884b158a 0x3ec3a580f70fd2 0x12e44b18bc701d6 0x29dc4f548798afe) (w 0x27145038a131296 0xf843508d650d46 0xf5244ecbc7144e 0x58a464c2f716fa)) (q (w 0x23ac09381f71ada 0x227443c834714aa 0x15fc25c8963076a 0x291c5e386a11426) (w 0x212c4644347978e 0xd1c6ae889d1296 0x12e44b18879076a 0x2f1c6528bc70afe)))))) (q (q (q (q (q (w 0x1f146098be2868f 0xd1c3a5896912a6 0x1e8243cc4b9178e 0x177c1da83d50f52) (w 0xddc2e88d310486 0x1f142ca8a13130a 0x1a8435283310d66 0x1c1c25c874b12c6)) (q (w 0x25a415287e705ee 0x21e44a5857f068e 0x76c6384347978e 0x31a423085c28b2b) (w 0x2a9c73546b38122 0x1f9e27589588e97 0x131a43cc6a112bd 0x12e428385191512))) (q (q (w 0x23261fd8d56913b 0x32fa2a4c3b50a91 0x21844b1c06b03c6 0x31cc6dd84a10756) (w 0x16744aa85350a52 0x15244b585711596 0x90c0fb82f70bbe 0x31ca562c6a112be)) (q (w 0x16842ce849f0a52 0x2594592c2af19aa 0x7dc55386b5158a 0x3882562ca73115e) (w 0x1c0c29b8e07097e 0x29643a04b7d83ee 0x1c1c0fb8b249727 0x255c3518bd8964b)))) (q (q (q (w 0x25aa592c955164a 0x2c2c5c24bb78d3e 0x5145728b0b954e 0x304e6cb895897df) (w 0xed45c94c418d46 0x2e4e35e895d1606 0x269449782f7175d 0x25ac4af8b930c02)) (q (w 0x1a7c1a386a1129e 0x256462089570d4a 0x25844a886bb0d46 0x16725c9cb2512ca) (w 0x3dc29c88c919aa 0x51457281f7158a 0x3812562cb7d12d2 0x2fac55384850a72))) (q (q (w 0x310630e86930752 0x2a9c61ccc391049 0x167424285390eb2 0x31044b585711596) (w 0x2b144ae861d0bca 0x2b940fb8b7d12d2 0x2c944b282f7028a 0x31ca562cb9314e6)) (q (w 0x2dda5c9c4a70942 0x1e2c5914c418c02 0x25ac4ac8c3118d3 0x2c94469869f0d46) (w 0x253c620892f0486 0x31f6350895f0d4a 0x25a435183470325 0x11ce23984de994b))))) (q (q (q (q (w 0x159c1028599029e 0x3516035811e99ab 0x2cfc5d7829710a9 0x25942ef82f70e82) (w 0x90c4b0895118fa 0x1a844af8c41125e 0x25ac1da86a312b2 0xa5e352894f0d3e)) (q (w 0x177c469855b167d 0x26640c9896516fa 0x25641da829712d2 0x90c34f86a312d6) (w 0x31044af894f125e 0x2ba214bc6a10d4a 0x190c12185df0852 0x13742238b4c8853))) (q (q (w 0x434333866306ce 0xa240b082e11bbe 0x914100807d1662 0x218433f868b0476) (w 0x2694575831d0b9e 0x25844a888f512aa 0x291432185c50d7a 0x214441487cf109a)) (q (w 0x180453986a312b2 0x213c4028429125e 0xed43a088550f22 0x1bf44b5870312d2) (w 0x10a614b870712ca 0x259421485dd12a9 0x253a14bc2970e0e 0xa5e14b84298d4a)))) (q (q (q (w 0x111e21b853d1acd 0x255214bc29710f1 0x8040b148798bc6 0xbec14588610066) (w 0x394a47ac07b05c2 0x2b25bec78d100e 0x246c33c848105ba 0x2184255840300ee)) (q (w 0x120600182e105ea 0xe233ccd3b0af5 0x11842d1803982a6 0x19c4119845b08be) (w 0x3512119cb290566 0x12ac430895503b6 0x117c0ab85a28567 0xacc59486710466))) (q (q (w 0x1b2459288d30902 0x19e432085db06be 0x29cc0a28ae5076a 0x257c34f896b0d7a) (w 0x1c1c14b895d0d42 0x2b941da8679135a 0xa5c4ae814514e6 0x25ac35e86a112be)) (q (w 0x90c21442338d3e 0x25942eb827517fa 0xa5c4ae86bb0e0e 0xa1c1098b7e8567) (w 0xacc497807b11ea 0x175c13a8bfd0476 0x1c1c4b289ad0c3a 0x1a7c4b582330d76))))))))) (q (q (q (q (q (q (q (q (w 0x257c14b895d0d26 0x361c0c942338d42 0x8ce11989690d46 0xace4ac80d90325) (w 0x11542d181570071 0x1b6c194845b08c2 0x33544848c730dbe 0x1c0c652835f0566)) (q (w 0x257a01cc969052e 0x1ac2048415198e 0x53c43084df05ea 0x181a0abc5670402) (w 0x25540ab8bd30d5a 0xe429b8dad0326 0x32944a7835f14e6 0x25744b487030d4a))) (q (q (w 0x8ca01cc233052e 0x33b44af41578d6e 0x241c6bd85948567 0x76c15985f712ca) (w 0x25542ea82f500d6 0x111c63242b38766 0x2fa194c00501e6 0x1dc2558163005a)) (q (w 0x24bc17a88610402 0x6ea016c2e11ba2 0x1b444ab88430ff6 0x2bd40b18aa701f6) (w 0x17ec03d820112be 0xbdc17d892f10c2 0x175401689650c3a 0x257401c86930466)))) (q (q (q (w 0x2cec57c402d852e 0x3ec0798957154e 0x11864ae869301a2 0x1264240cbeb176d) (w 0x1a4c0b1807710c2 0x11844aa8157005a 0xe4283895d0c3a 0x118614b82330baa)) (q (w 0x21845538c39120d 0x1874230820103fa 0x141c01c829712ba 0x32dc1d3446192aa) (w 0x23d61dc8af08d6f 0x7f4553869f12d6 0x257401c869303a2 0x2c944698507052e))) (q (q (w 0x2bc257cc46112ca 0x218419481db154e 0x1a4c2d08403093e 0x141c14b895d0072) (w 0x1c1c59288d30772 0x21846928aa68653 0x21543d2859507aa 0xee4194854b0dd6)) (q (w 0x374449780390d7a 0x255a194cb2511a6 0xca45db4af197b2 0xb4230896515f2) (w 0xb60ab89550a0e 0x1af451d8a591605 0x14740e8874a82af 0x19a2194c1fd115e))))) (q (q (q (q (w 0xbe424c837719d2 0x1dc0128861035e 0x9635e80f30c3a 0x2d5c0d7808d0959) (w 0xea42d1820506ee 0x58c57286b905ee 0xa5c4ae8145004a 0xb401c82330baa)) (q (w 0x3cc0fe865d12aa 0x81422382da804b 0x25ac37e8d9d0b3a 0x140fe80f3004a) (w 0xb46a14025805a 0x175439c859a811b 0x1874194802d0466 0x1af458188451052))) (q (q (w 0x255c28e829712ba 0x944578039011a 0xf0409b894e85b7 0x2fbc37588d302ba) (w 0x256416d854b0ad6 0x1a2c26080d109c6 0x295c3e387fb0b56 0x1af4581883d1086)) (q (w 0x255434982330baa 0x257430e83291676 0x2344ab851d052e 0x9601288af0072) (w 0x1bf42ce856917b1 0x255c194802512d6 0x18744aa802d011a 0x9601c829712ba)))) (q (q (q (w 0x36d416dc6a312b1 0xa5c4ae895504ea 0x8cc2fd895f0072 0x94497869f12d6) (w 0xbe66cb8956804b 0xe2c47a4461811a 0x22bc0e8851d0b57 0x31cc2528e050b46)) (q (w 0x11844ac85670ac2 0xe4349808d12ae 0x234c016829712ba 0x944b28707164a) (w 0xfbc6458958811b 0x218415982f5129e 0x2342e684030836 0xe4001829712ba))) (q (q (w 0x24bc11985f7005a 0x1c1c59288d31ba2 0x965db802512ca 0xb61008b930b45) (w 0xe61218b7d1645 0x37444b281d7030d 0x1a844af8039125e 0x25a44578a53129e)) (q (w 0x14dc29c85350d4a 0x2edc14b895d05f2 0x2c2c214408d85b6 0x25743498bb70a96) (w 0xfcc5784233852e 0x129463984050ac2 0x1c1c2d1820512aa 0x7f40468025052e)))))) (q (q (q (q (q (w 0x20f452b8d1e8567 0x8cc15989651606 0xa5c4ae8bb70d7a 0x2a243588c128567) (w 0x253c5728c0f0e4a 0x51411981830566 0x2a9c68a4233804a 0xa5c4ae86bd170a)) (q (w 0xace2148bb70a96 0xace159808d07cd 0x19241be83891b91 0xb9c1da83cf0752) (w 0x3722173c5e505ee 0x1af417342f98c92 0x10a415989570c3a 0x25742a58bb70466))) (q (q (w 0xb9e4a88961052e 0x1924330848712a9 0x2cc466d837d1b92 0x21445228829123a) (w 0x15ac4698a3b109a 0x25844a8817f12b2 0x187435e86930a96 0x255c173892f10f2)) (q (w 0xa5c4ae84290566 0x3482119c233176e 0xbd41f742b38402 0x2e1453e859485cf) (w 0x24bc5db854b0782 0x218459288d31ba2 0x8cc4b287070566 0x23a119c429011a)))) (q (q (q (w 0x118c70286e30576 0x31cc20384a50c6a 0xa5c0c989090ace 0x25a438182b3004a) (w 0x131a047c08d0466 0x2340478e2b02a6 0x23e1198969194a 0x23414b8b8b1841)) (q (w 0x8cc4b48703194a 0x1b0c4d043ef811e 0x1fe453d8c43111a 0x1e74325864914ae) (w 0x76c2ca8bf70f36 0xb4469844110c2 0x24242b3856b18e6 0xfbc4ab81930d32))) (q (q (w 0x23c4b282f70bca 0x32944a78a73076a 0x8cc4b487030d4a 0x25442a58bb7011a) (w 0xb614b895d12c2 0xb42cc8297131d 0x2a9c28e86b6811b 0xbec04689690c3a)) (q (w 0x8040fe8861115e 0xb414b895d0b3a 0x1ada046c95712ca 0x21844578aa705f6) (w 0x257430e820103fa 0xbdc497408f852e 0x2fac530895f0bf6 0x1684242869f12d6))))) (q (q (q (q (w 0xb435d85d5011e 0x23428389570d32 0xa5c4ae89690c3a 0x1214240423392ca) (w 0x179419482f70b42 0x25a430e823314e6 0x255c34c8965005a 0x234283829712ba)) (q (w 0x2343518192811b 0x14dc6ad8c20811b 0x2a9c1d98ddc8327 0x7dc0fe848511a6) (w 0x234a119c59d0b32 0x2b14457874b03ae 0x187411985070a72 0x179417b819312d2))) (q (q (w 0xb414b895d14e6 0x234352894f12ca 0x23c5fa8a608327 0xd1c30e8693005a) (w 0x17544b2829712ba 0x257c34f896b0d76 0x23e04681930d42 0x141c2cc8e150989)) (q (w 0x9414b808d011e 0x4ac419408d805a 0x253c01c896a811f 0x1a8c4ac86a50d3e) (w 0xa5c4ae86a112be 0x2c944698dd1125e 0x4d40474039811a 0x23e13a8902811b)))) (q (q (q (w 0x137c356840912be 0x2694532408d811a 0x257c4d685d704ea 0x1c0c4b4808d12b2) (w 0x94016870712ca 0x1bf44b5829712ba 0x1622012c6a10072 0x2eb40da402d8fde)) (q (w 0x2361da80dc8073 0x1dca06ecd7b0cc5 0x31e433c41938826 0x15ec40587910486) (w 0xed41218b3e836b 0xed40da42338bbe 0xb6e71b82da852f 0xca63c8880507f1))) (q (q (w 0x221c4aa86a30fcd 0x9616d895b004a 0x299216dc3b915a5 0x210c56187fb1812) (w 0x9021f7c5a5107a 0xca44274241862e 0x1b4a194c6e910aa 0x302c51c43f98a0e)) (q (w 0x104e2a98a6e880b 0x259a214c3b50dd1 0x295c4104025804a 0x38a2230c6431586) (w 0xaec048448180e2 0x55e2ad81568123 0x209215dc0fb1849 0x241c30e8195832a))))))) (q (q (q (q (q (q (w 0x331a2c4c6930bb2 0x3dc55f45cd85ea 0x17ee0bb8c5e8bef 0x375a33cc5311695) (w 0x1bdc67b46d38a62 0x1ce60ff859a8def 0x209a39dc3b50e75 0xed432183290d0a)) (q (w 0x1fe452289268e97 0x175c0ca86628f8f 0x178c57541958c86 0x1407984468fcf) (w 0x3d4447444783fa 0x240a3f7c955116e 0x228a3fdcde31762 0xb42410c94b06be))) (q (q (w 0x391a158c36f0562 0x148a168c07d06be 0x1fca1b7c527085e 0x3994450442f841e) (w 0x270c27989f88a47 0x27a23f9c8a10a4f 0x15945a448279cc6 0xe7c19a483382e2)) (q (w 0x306c4f4439f845a 0x236c61889c69087 0x1b82430c9c5136a 0x2cbc4f348798a82) (w 0x397c4f448879276 0x22be2ad8bf6911b 0x234e07680ff085d 0x23d6448806f1125)))) (q (q (q (w 0x249e43681db11c1 0x13464a484d11385 0x24be4eb806f13d1 0x253e4e184911141) (w 0x254607580fb0871 0x255e2948535192d 0x1b324acc2f5074d 0x256e1c483d5054e)) (q (w 0x22d24aec1f71bfd 0x305a4b0c5290a6a 0xed41c583d515de 0x5be0b781cc92cb) (w 0x17ca4b3c5371805 0x7ec5ab45f38ac6 0x263e0fc8d5092d7 0xb424d2c7031c81))) (q (q (w 0x1a545ac42d18c06 0x1e565998794935b 0x6ea529c52f1859 0x12843a841bb8d32) (w 0x205e30788168ea3 0xe3a47dc69911f5 0x177418e438f8d2e 0x22a630888a8863b)) (q (w 0x1c5a01fc311007d 0x1ad471a471783e2 0x29be2ee8cc894cb 0x157a04cc45b0131) (w 0x1a4c5b7455f81fa 0xfbe2ec83ee954f 0x1e3a35bc38b0d6d 0x7546f6478f8d2e))))) (q (q (q (q (w 0x3563d880d483ab 0x2fc05c82d30159 0x2afe24f848285a7 0x5b4562c009085d) (w 0xa445f84ad382e2 0x2be637f8aca95e3 0x2c9635f84f90d9d 0x2ca64ef806f1399)) (q (w 0x29f66188a7d1895 0x6ba597c7071a41 0x2c0a599c53f0742 0xda41a04b038d7a) (w 0x14e4583436986d6 0x12842538dee86d7 0x2b7c6158afe9677 0x25c41888243076a))) (q (q (w 0x1af449b89bb0d4a 0x1a5c1c281f70e0e 0x291470c4b3f8d42 0x1fbc28e838b0d9e) (w 0xed45e185a51a62 0x26e42ea86950486 0x1aec4d989711376 0x1a9455086a107c2)) (q (w 0x2cfc4aa835d054a 0x1af449b814503ee 0x21544304b3f8e0e 0x2cfc46d8b230f22) (w 0x90c4d9806f138a 0x24dc15286a31542 0x1a7c4e38d650e0e 0x23342af486186ba)))) (q (q (q (w 0x2a840bf8c411366 0x25541ae86bb0baa 0x5fe0bf8a9e967f 0x175c4dc82291929) (w 0xd744d9817f0baa 0x1a844dd87071382 0x10a4124417f92aa 0xbcc0258a570e32)) (q (w 0x2444047883d05d6 0x30dc4dc8c8d1502 0x5fc07e8d5d12a6 0x97c35089bb0c86) (w 0x1af438389c1137a 0x1a7c4e38703138a 0x15244dd417f92aa 0x254e35289710d42))) (q (q (w 0x34bc0b180291cd9 0x2c5c3f781fd066e 0x5141bb838b186e 0x1c0c4e2895506ba) (w 0x5fc49b82f712a6 0x1c0c38389c51382 0xca20bfc69f138e 0x190c35e87ef876a)) (q (w 0x218403789c1138a 0xa944dd89b30486 0x25c435085d5126e 0x1a9455086bb167e) (w 0xd7434f89c702fe 0x1c1469c417f92aa 0xed4062842890c3 0x3bc263495383be)))))) (q (q (q (q (q (w 0x2a060f18c7092ab 0x23c62b588f117a1 0x26144c3808f12f1 0x2cfe2558ce09543) (w 0x168c5a4c4a718a1 0x2d2e0ff8bd51166 0x273c5e380f71241 0x1c0c5a589e100de)) (q (w 0x1c0c50849218a7e 0x1bc4f08bd51697 0x12845a44b5783fe 0x2d245a585a29693) (w 0x2d2e0ff853f16ae 0x2d5e25085670b35 0x377c03982510509 0x1b6c1cd89210b72))) (q (q (w 0x10f44d28c9d14a6 0x2d2471e81011c5e 0x2aa46918955098e 0x273c50887030b46) (w 0x14fc48c81ff1696 0x226406882668737 0x3564610837703b6 0x159436f8a1511ca)) (q (w 0x1674628854b0be6 0xe6c438853f040a 0x28443818aa912be 0x99e4f0806f139e) (w 0x99c61081a11349 0x1bc4e78a1111ae 0x14fc381891513c2 0x1bc4e784c71422)))) (q (q (q (w 0x2844351853f13c2 0xe6e1dc88ae84cf 0x22be1da869f145d 0x281a006c5650019) (w 0x8cc50989a31a66 0x129c2288a271832 0x31345178455094a 0x1674102854b0ae2)) (q (w 0x1403f44558622 0x25440e4815b06e6 0x11e42508d75014a 0x11542c58453189a) (w 0x24a40fb88af001a 0x20841af86a5130a 0xd744b4884b028a 0x13ac4e24373868e))) (q (q (w 0x167422985a088ab 0x162e27189c488f3 0x228a425c3471115 0x222c457c4eb068e) (w 0x333248ac9eb138a 0x202c403879110a2 0x13ac4514919876a 0x24a627589ea9243)) (q (w 0x32a24a8c4610f35 0x1a8c48a495f8402 0x79c17d8a8c922b 0x27ac22a882094a7) (w 0x2bf222ac9150d46 0x115412f88eb046a 0x208634f8a2f076a 0xed422a8a7715f9))))) (q (q (q (q (w 0x1ad41b985a2922b 0xfec46483f3029a 0xd744b48915140e 0x138c4ec83470a6a) (w 0x7dc2b2856f189a 0x248434f8a2f1042 0x313424f8a26829b 0x16742e785350c86)) (q (w 0x7dc403800d0b42 0x8d439b88eb0f1a 0x284c12185e1081a 0x115412f86b50d42) (w 0xd744b483b5029a 0x276445789d91242 0x212c1ab898509c6 0x1a7c51789eb138a))) (q (q (w 0x186c3d4414d8d46 0x177c12182f70e96 0x228c3518928846b 0x6d20a6c9c5029a) (w 0x36c01f43738c86 0x1c443c48aad0886 0x292a06dc78d100e 0x14b42824455869a)) (q (w 0x1e944bf417182e2 0x3414683474b8f22 0x208617a8cbe8f53 0x29a2425c4e71389) (w 0x53451548af8a52 0x139c52348eb93f6 0x24564e288eb1456 0x1b021d3c2fb074d)))) (q (q (q (w 0x1b061be83af1742 0x8fe323823f0b95 0x172e1be8317163d 0xc021fec3fd0999) (w 0x14744b24301860e 0x372436549218d2a 0x25a628e8cd29253 0x25fe42a87a50e75)) (q (w 0xe241768ce70ee1 0x25fc5c347718d26 0x18261da860892ff 0x37923bec0870ef9) (w 0xafc5f4498581e6 0x976028825c857f 0x183239cc5390e71 0x15b45e7447d88fa))) (q (q (w 0x1bcc15886768c1b 0x32ec2b68655093e 0x18c45f0852b0a76 0x32ea158c90d1a9a) (w 0x2cf2379c52b0a76 0x13c44e44a278892 0x18ca523c9b5145f 0xeec1b645f18be2)) (q (w 0x33e21b6c6c5062e 0x27c0f881cd033a 0x7363828ac8833b 0xeee2db899318ad) (w 0x56c0ae807d06c5 0x18ce2988b748b6f 0x264e54e82eb1969 0x1d2e3c2874b1619)))))))) (q (q (q (q (q (q (q (w 0x2eaa525cbb118d5 0x3ac2174aa99792 0xff2564cc211b0e 0xc6412043fd8a6a) (w 0xc661a787b48483 0x10ba57ec127085d 0x1cda077c10101de 0x5c206dc31101b6)) (q (w 0x117c31f41018aca 0x144027834a82e3 0x117e2728972809f 0x73a59ec4eb12e1) (w 0x13cc4e2405980b2 0x33ec44948a39146 0x2d2e3448b669693 0x27725acc14d13f5))) (q (q (w 0x1af43c74b6f80de 0x2dd625385a28f1f 0xd82371c53f0dc5 0x139444443618636) (w 0x2dfe271897096fb 0x34723bcc3890ef1 0xc8a5c5c1fd01ea 0x38e449d4b4b9696)) (q (w 0x2e861dc8e0a9727 0x22ea5d7c4e51365 0x21025d8c8b900de 0x239a10dc21b155a) (w 0x2a9a420c8751b62 0x2702553c21b0a0e 0x2f264fb8bb789ce 0x2f6649b84e71275)))) (q (q (q (w 0x13be27984ef1365 0x83a5f4cd4113d5 0x58c697812900ee 0x83e07b81fb1c62) (w 0x27245f5c4ed1369 0x1fe452287ac97df 0x223d6c61d0d26 0x305a5f8c53d0a5a)) (q (w 0x122c4424ad795ae 0x2fd627289cc8917 0x2e6a5fec1d91c35 0xaf431f4b9b85ee) (w 0x1fe45228b448c7f 0x27f25a2c61d0d26 0xe140be4c038eca 0x172e1d685ca9813))) (q (q (w 0x2c7a57ecafd02b9 0xed432f4c0b8766 0x368c02380d4981f 0x10460b88470f22) (w 0xe1434e83b5157a 0x2dbe5b789ca81ab 0x136e1da83b109b5 0x5ec1a082410689)) (q (w 0x35ec48342418672 0x268c3154c13874e 0x206c40a828d05c6 0x13e4226846f0eea) (w 0x168a146cb850dd2 0x2d9a315c5371c7a 0x215460b8a1f051a 0x5ec35e874b108e))))) (q (q (q (q (w 0x1a5c1c283110672 0x205627189c0851b 0x2f0c217481b93ce 0x924d1c127025a) (w 0x4c464943318662 0x1f1c21f87ac943f 0x120221fca450c3a 0xed4146448183ea)) (q (w 0x1d2c0918ca2851b 0xc4419c817b0f22 0x349c3638afc8f5b 0x3dc4564afd83ea) (w 0x1a4c5888b669833 0xa36364828c9623 0x309603780d91399 0x26822a3c5471499))) (q (q (w 0x1a1433485ad091e 0x29ec621830f0cfa 0x295c3fc88290a9a 0x1e84308864b0c92) (w 0xf6c5fb879b0f3a 0xed417b833902f6 0x268627689c8891f 0xfae5f88d8d07d5)) (q (w 0xb5432c82dd0175 0xb7608b8cfe85ab 0x252a32cc38b0f79 0x13ac45d47bd993e) (w 0x13ac45b4bf1916e 0x30e627589c0985b 0x2b12620c38b1175 0x33744ee4ac5801e)))) (q (q (q (w 0x36342968ac49887 0x4c562452d8a7a 0x2dd60ff8b74958b 0x2dd45ea88b31589) (w 0x3745464c4d83fe 0x6a404284ac81bb 0x10a20d4c00315a6 0xdfc5814ad38f16)) (q (w 0x9021bfc6bd123a 0x267c43a491d9482 0x1a4c1da8916933f 0x277c4f588bb0d7a) (w 0x315e3248756922f 0x2c2a441c3831105 0x2b4c6d14b0b8636 0x211c5884ad38d7a))) (q (q (w 0xc843c087850ffa 0x303a190c3850d2e 0x2a5c15a4b11870a 0xad61c286971656) (w 0x26da54bc3b3158d 0x158c5624c0f89d2 0x317e5ba859d040a 0xdfa632c4e313a9)) (q (w 0x190c2eb8d81077e 0x1e544dd437f8d7a 0x31c634f89c70d42 0x223c197837712a5) (w 0x940bf835b0452 0x25c41bf89b918e2 0x190c4de89890d4a 0x213c402884d148a)))))) (q (q (q (q (q (w 0x1a7c4e386bd1756 0x152c35089bb1382 0x26261ad802486ff 0xdfe45b837f153d) (w 0x1f34638ca591919 0x305c0c583228f9b 0xe2c34b8311003a 0xdfe1bf814c98e7)) (q (w 0x26cc54fc4e5153d 0x1e54012880d18f3 0x1a844dd8dd906fe 0x27040a6869f138e) (w 0x223c3ca817e86ff 0x37644dd89c706fe 0x1a7c350814d1382 0x26cc03789b486ff))) (q (q (w 0x26d263ecbc70d46 0x354c6df88db0ad6 0xed437688550f22 0xd6c4b8888f004a) (w 0x190c63e835506be 0x1a844dd89c1138e 0xdfe1bf854b0d3e 0x2992645c6bd1659)) (q (w 0x2e145ac85371cba 0x946d1879110aa 0x26d44b8835b022e 0x15fc35186a51aca) (w 0x223c34f89c70a96 0x223a649c37f1ba2 0x26cc1bf8dd1153e 0x1e540a6437f9926)))) (q (q (q (w 0x5fc6e88c7d1382 0x271c35089bb06be 0x2a7e35289710d3e 0x223a63ec4e51369) (w 0x1cba63cca9f18f2 0x22dc4da8539191e 0xe1434b88830d46 0xed41ad802518f2)) (q (w 0x1a7c4e3835512e2 0x27043cd8a528e5f 0x219c6df849f1482 0x235c59d89b51bde) (w 0x14dc06685990d46 0x943978b590e06 0x15fc1aa835b12e2 0x31e434f89c706fe))) (q (q (w 0x22dc61b8d9e819b 0xed442a87a5101a 0x35944e086430852 0x53435e86a11376) (w 0x271c63c80cd178e 0x37621adcdd90d3e 0x26ec1ad80250f2a 0x5346b289c10d42)) (q (w 0x271c63c80cd178e 0x2a7c44740cd8d3e 0xbec60640cd819a 0xdfe29c895486b7) (w 0x2c9a397c3b5158d 0x37a2441c311076a 0x337c58c49558822 0x29ae1218a6a953f))))) (q (q (q (q (w 0x2cba563c69f1299 0x14f45ba4b2f83fe 0x2cee4598bd5192e 0x21ca5eac3011a11) (w 0x92439c8551016 0x1cc401242a5854a 0x1fd62eb87f48e63 0xb2e1fb82210595)) (q (w 0x921fbce250989 0xa8c2d64c0d9892 0x1dbc68842a38c42 0x3dc1fd859b1893) (w 0x22b444283f30a72 0x76c0eb81d910be 0x31e649c893d03a2 0x1b2445687bd12d1))) (q (q (w 0x324e3518948991f 0x217a64bc1d70039 0x7440ed87071676 0x325c4418947115a) (w 0x25044a183850f2a 0x75c647485f8d42 0x122a4a1c695115a 0x217c012894301ea)) (q (w 0x12e434a84e31276 0x24ea245c93701a2 0x1ef453e885f9926 0x44439780250206) (w 0xe144414a7d8d92 0x29f44428a930d2e 0x221253ec93901a2 0x29f40ec81d71832)))) (q (q (q (w 0x20340124a7d9272 0x12262448a7c901b 0x382449e848b1291 0x122444280f5004a) (w 0x2522244ca7d1286 0x1226244848b958e 0xe14081c1030049 0x1c224a1c6c90f7a)) (q (w 0x29f64a689471a6a 0x24c20e6c4a50399 0x12262448a938d4a 0x2f62391c6970e45) (w 0x3d40124b3b8d46 0x30660fa8de481eb 0x58c0ae82bb159d 0x76c16d4acf94e6))) (q (q (w 0xff607d83fc85b7 0x921cec39d0049 0xcbc012435d86ba 0xcce1998024865f) (w 0x92115c22b0049 0x3f4012435186a2 0xcd619a802481fb 0x41a19bc3370049)) (q (w 0x3fc01241078636 0x3b6076802481ff 0x92074c0e90049 0x3e401240f181e2) (w 0xcae195802481f3 0x92082c1050049 0x89c012435986b2 0xd361a68024844f))))))) (q (q (q (q (q (q (w 0x921a7c34f0049 0xe640124397872e 0x8a611480248733 0x92116c22d0049) (w 0xc6c1b1422f845e 0x8c618d823086c7 0x9211cc31b0471 0xe84012432d865a)) (q (w 0x29a653480248743 0x92390c7210049 0x2f740124b47968e 0x2f8e5f1802497bb) (w 0x925a7cb4f0049 0x2f0c0124b099612 0x2fce5f980249787 0x9263acc750049))) (q (q (w 0x313c0124c6198c2 0x22ae4558024989f 0x92265c4cb0049 0x8440124c8f99a2) (w 0x18de31b80248423 0x925a0cb410049 0x2c740124c979b5e 0x1cf639e8024963b)) (q (w 0x92466c8cd0049 0x219401247b58f6a 0x23ce479802490cb 0x92396c72d0049) (w 0x2c4c01246c78d8e 0x42e18d810a9627 0x924dfc9bf0049 0x12dc0124b17962e)))) (q (q (q (w 0x325664a8024896f 0x9250cca190049 0xc6c4cc4c9b9936 0xe9618d83a49333) (w 0x92053c0a70049 0x16d401245c18b82 0x315662a80248b6b 0x9231ec31b0c79)) (q (w 0xc6c15b455f8abe 0x327e6988024856f 0x921cfc39f0049 0x22bc01248d391a6) (w 0x2cce5998024915f 0x9222ac4550049 0x1a0401243198632 0x16de18d85b68d03))) (q (q (w 0x922f8c5f10049 0xc6c1dd4b8b9716 0xeee4d180248637 0x924d1cafd0049) (w 0x12a405f402598ee 0x275c35089ce8953 0x2a5e0908a9695fb 0x10ea63bc3111aed)) (q (w 0x1ba451c8ca388de 0x3cc6444ca58d7a 0x12144248d289913 0x190c2ce85a30a96) (w 0x22ec33e89529953 0x32a40e881a11106 0x3441bb86db0c36 0xed43218c21134a))))) (q (q (q (q (w 0x210c3ca89eb0a6e 0x1c0c4ee8a2f0bba 0x1e544f589dd1086 0xc940688d8a9953) (w 0x10a4637867d11be 0x1a844f44c6f8622 0x1d241924cb793c2 0x2924637867d13ba)) (q (w 0xa041098cb70c86 0x2c646d1823b021a 0x295c5208311076a 0x1bc46f432580fa) (w 0x1bc4f0474991ba 0x31644a44c6f95fa 0x33363ce83a69993 0x372454e83f51689))) (q (q (w 0x26b630e8a45135a 0x2f25a2c3970669 0x2d1c0ff82cf05ae 0xee417d8404859f) (w 0x275c4b083f685af 0x334621b84330d2a 0x141c28e83f713ad 0x10dc2198cd10d9e)) (q (w 0x22847128be299a3 0x1b3c34a84f313ae 0x33444fc85191336 0x281421b84330d7a) (w 0x28e44268a45191a 0x266e5618c6a8867 0x22d23bcc37d0ef1 0x2d92229c4ff08a6)))) (q (q (q (w 0x1a5436744ff8486 0xe946dd4b658716 0x16644c58639116a 0x1be453f87b30be6) (w 0x20fe07d883e8b33 0x1e6c52b8a7b1465 0xe0c27c84fb07ba 0x61455c44fb945a)) (q (w 0xc4c1ec879b0e4e 0x1dd4187881d0d8a 0xe0c34d89a71436 0x28b427d8621089a) (w 0x2ab45228b4a8627 0x1af43a243d98d2e 0x147c27c843a89f7 0x1b1617a811e8877))) (q (q (w 0x10ba2d4c50f0b51 0x2a8c612472782da 0xd744e483e11366 0x1d166e889390d46) (w 0xf403283b11c01 0x200453b862d04ae 0xf61888243081a 0x24e44c689d11366)) (q (w 0x2722032c9d71ba2 0x26644e680650d46 0x100a032c9d71ba2 0x2ba44348b5b0a96) (w 0x1e4442883b51502 0x201c4ed88b90f4a 0x1d1434f8c9b1016 0x24e4121806506ba)))))) (q (q (w 0x19638289d71ba2 0x2b0c19f868d18d5 0x3e41ac83368c5b 0x361c6d38ba88e8b) (w 0x1bc2c5480190c2 0x137c0a783328b17 0x207610086c6829f 0x5740b080e70f31)) (w 0x85610a8a2290c3 0x21a65e98de10b45 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,421964425521710937570674693505602948218884),(3,163),(4,119860593524869),(6,9445746396066267529375),(7,119860593524871),(8,9445746396066402181280),(9,119860593524883),(10,702641815212294172),(12,3984960646211910934569),(14,38388006936194704312893469),(17,128450877253388956818538501),(18,120960574332980),(22,2576106208444534829790038247866390),(28,26125523834744543262775689672621798926481331822614),(30,2150190464163756860812310352404521),(31,886454532439467932373360123908),(32,572010483016966175),(33,16644243553),(34,8412679160296561352741),(36,6789163017631221293095),(39,855785096552194183),(41,122060220211335),(43,8191345248066774179987),(44,67102725648525156399825031),(45,122060220457095),(46,59847953106111429574983815),(49,89464348029139843910148101),(50,626470505961023880916586102839),(51,83572547723273),(52,136349105725449),(55,16979255381),(64,3166850113202627131669033295454382120826470417),(70,38387564200851427920633894),(71,4686036006804967432262),(72,918838238302544004),(74,389300641935232441916208542080267184160785),(76,628946386297930151885222052014),(82,8301967165713808564359),(83,9334881259296853753908),(84,68009715161149554038136982),(85,549710363109187388973622886534),(97,3434472668208656014157661867579379355255742470),(98,210560637960224),(99,15827698258648691277843),(102,136904298537032),(106,21104029974474172029588657176305664021),(108,1139536064345866327),(109,31133566376633007601950745),(110,314470926191660845252716396576),(113,126457864577158),(114,20771337599837721755763337266649415684),(116,84122639949876),(118,86321663205428),(119,1080981019094589574),(120,117107988783156),(122,86321931657268),(124,84122639835188),(126,117108257234996),(127,86321663090740),(128,123709756268701),(129,117108525670452),(130,117107988668468),(131,5756068780064155664437),(132,7822243731756700311687),(133,954848892909838389),(135,1396149973036507155),(137,819741999438700567),(138,3456759802610970293228846808983953707041439748),(141,14647106643980540108804),(143,314468205850073573737623715848),(145,11437373169107428777991),(156,1116993323573371012),(157,1117010915759415428),(166,138555177050236),(167,549710364511162460422177718324),(171,314474553079768621790184005663),(181,1335320),(183,67102393593621030745907342),(184,1135037413527888044),(186,8191345273908451582099),(188,86871082541081),(189,1491011),(190,11363757332347545362452),(191,1121520012541624372),(192,1004404982089474194),(195,2576175538829464527169595507990557),(196,628940642055373859503874424974),(198,97019691495217125602312212),(201,3991983132392807325053002493891056829720805420),(202,314471832996706020120186093616),(203,13577312605488242360361),(206,4888610422728648514998616997470353),(212,39881302521181483182598833949612605573),(218,38387453520386983515840553),(221,107598382910852910686052425),(222,67405731727066671241920652),(223,557121078272726585324201902213),(224,1711436585126035509),(230,1139543211977195725),(234,386578382959305066761281567924922548912145),(240,421967749017621098016838501415330152333316),(258,1153045214430617760),(259,1441221703773716511),(260,15938558905564990767164),(261,139649050722388),(262,1139547611097506004),(263,616558521653239920082172387441),(264,1139542110049198132),(266,89464532510094128935411720),(269,1032508491542867359161358131241),(273,10773348923201055662084),(274,943345372953688209717109497897),(275,92919806599220),(276,125905424130100),(277,828757449729155124),(278,125905692565556),(279,125905155432500),(280,774711505958502453),(281,4685981958111276490793),(282,1052319159539291687197358874665),(283,11806479219254102499369),(284,1026915284114505781),(287,108203030288100962167283753),(288,767554863178799545422083964932),(292,262460819745340580137078677510),(293,14093884489945752133694),(294,262474118076966323544475885574),(295,6789226074075533926550),(299,255046176163273525740431646761),(300,1035923583082487942),(301,1035927981128999046),(302,1035927981531652233),(304,38388006967746293205286953),(305,10921269719486788083750),(307,1139537164662710374),(308,131406069620886),(311,257513593355233567821487407121),(312,3210003715043230998553),(314,13245334270803194994789),(316,69517404073944176476626992),(326,38388006963242140734758953),(327,279807698175895001061283725344),(329,1013431426018992285),(331,4685968447312864141353),(333,76170591758968490332553369),(334,314471832627739589806016340009),(335,2211017883516157902312198535028742),(336,102266259734690),(337,7464808182514804135206361469042733),(338,9445854479155769581620),(343,9445818456958840709280),(344,633902378470253128074651156566),(345,9445818456959310045329),(346,574473393843824876743790313504),(347,623988277066311086771828523061),(349,117108257136773),(351,130302598029444),(353,13577312602188096593959),(354,886396201694690895436865437737),(355,14093884489946423287870),(357,257522057164249040121491521541),(358,16711139430),(359,4564057201005875482563798098837556),(360,9187564009137426866321),(361,515045321926098099812703469702),(362,628946084324630586615332479116),(363,314474553079737078996915183633),(364,7748766872050630666602952947908646),(365,38388006967746289648001041),(366,963857185367072791),(370,7010591510957722427527),(371,4686035992507154948113),(375,9445746396616425996447),(380,172884213875458018691234231915361341915180),(384,1085469776657268881),(389,7859141725703172726934),(391,279807395833728110513388732462),(393,23204104099472386215173388121670664734123590156317),(394,6247244631740855176926266120110086),(396,959367336950964276),(397,574473093752404004852573700149),(398,108203546837467422681391177),(399,1387141674136010772),(400,37782916828106973113630756),(402,37728445619676787190445349257563676024375404322869),(403,1121513965563863173),(404,314473646274736963220564008998),(405,103916265185332),(406,103914923008052),(407,103366442385460),(408,103366442254388),(409,101166076821556),(410,103365100077108),(411,846777896022474804),(413,4561022405703231608063906567169634357429641245),(414,9335137996365679403184),(419,9187491975733852708988),(422,101717107875892),(423,101717107744820),(424,136901614297140),(428,101716168220724),(429,96718751551104801592041489),(430,136901614051380),(432,833265997897203765),(433,1116994424628641845),(434,1116994424628510761),(436,1396149423549374486),(437,9408960997608440193181),(438,15385156547615750807578),(439,12839492374438441811996),(440,1135028614817218715),(441,38387564200851425773150249),(442,855787295844065437),(447,123709353599123),(454,419247152002633912475140212972383449022470),(455,11363757328498919055401),(457,139654687866905),(458,307041168527758110209454997532),(459,103916399468596),(460,139100906020916),(461,4685968438513214160927),(462,103915459944500),(463,1139536611417161780),(464,139100905775156),(465,1139514621251829917),(466,860291444220592181),(467,1441220607818833937),(468,38388006967745190941876272),(477,72542338299360237419946036),(478,1720444882952609823),(479,314473646274736963223181254703),(481,14093884489946221633567),(482,860288145685758111),(484,628940642055360348704992313486),(485,139650796011678),(486,139650795937950),(487,314474553079809160784839688240),(488,1139528367697477686),(492,15385147566804842225684),(495,4685936917164583174191),(496,1121528813736173752),(497,17614360255194815450199064448174727207),(498,32039670540121858879045636),(499,120960574529689),(500,887298196832829572),(501,68010231742054406217244806),(503,943345372842998735326683996233),(505,1013427027301343385),(507,1031445275578376398),(508,114856106887287382635020348),(510,1013427027905290373),(512,125358554316997),(513,9445818456959444263057),(514,38388006882155357545037856),(515,125358554259588),(517,13208377720165357969481),(521,314474552489432272435614580767),(523,999917328669024391),(524,126458200178887),(525,126457663250566),(526,126458200121478),(529,128107400175764),(531,1657456611449176161),(532,1720444884832075831),(534,72845344589573134576918664),(535,131951194325124),(536,15053020595190753755202),(537,41210226077775693732192014200958582813),(538,923326993851793540),(540,932334193106534532),(541,20771337607270500553677534112361201693),(542,986377388634980484),(543,1032506373524700886170258415676),(545,11363649242107862130708),(547,8301958157964865118341),(549,3969690555134157295794631275832246199942234148),(553,1117015317967151310),(554,824251650474549300),(556,108202919607636519910301769),(559,954863182399586329),(560,124826276857169123924820030),(564,13577312602189103489072),(565,13577312604388730724400),(566,314474553079777618541930684441),(569,999917328803684502),(571,13245334269153927553118),(572,1153045214564819104),(573,20605326109423714648438051064108302364),(574,15436669071),(576,7674561691126296838279),(580,9187235235366760153119),(581,11275321384),(583,2576145825548438628967520579952672),(584,136353669521433),(587,8191322730618124664967),(589,111225344864159682556985361),(596,72845344589573133771571336),(601,136353669636121),(602,6383334645262242160775),(603,1139503624994627636),(606,2150173130585465956269840052797468),(607,9445872500154771439775),(613,68916889244796380622594100),(616,136355549347945),(621,274854729019061315146927759404),(631,14227873817),(637,63473212974265539158703144723340951583),(638,126035018123768025208995866),(639,314474552710793190325012996128),(640,1616862088905768998),(644,20771337609745775615891122542405337132),(651,999917328601890950),(656,1067476821644779680),(657,16644243541),(658,2515281263158786803703400460992540),(659,16644833305),(662,1080987620459790493),(665,1139531116677685405),(675,5131989433544352968066905574359180),(676,38388006967746290453504048),(678,1720444883154198590),(687,1026937823297568820),(697,1117015317564457119),(698,1148538315798208669),(700,5152321366493966170438770516803726),(701,13208364209366676987945),(702,9335174022963675234517),(708,37783101291044111924101137),(709,8322211925),(714,1441185968370737169),(715,1117020816129425449),(716,42374274429361396112182415818377887797),(724,11602063193991935350354824634216382410221104119837),(725,38388006981251040142417949),(727,107598678045244540498288645),(728,309521885896220996390659399721),(730,9445872497402972487732),(731,614073271513988318780764332085),(736,1062975420436095028),(741,562982392705581078),(742,31133566412661803815411720),(744,1135039063399170237),(757,1400652473152299037),(758,2213857014314522877974),(759,1387155418031472669),(760,1085494519158644788),(761,140204712927451),(763,8301994186211859808392),(764,1116979029519540358),(765,968376734893375635),(772,11806488217657130016797),(774,9445881516150522241184),(777,1387155418165714973),(778,208915598762037),(779,1396149973305188390),(780,8302003224201131188381),(789,77380587588826834210037920),(790,8377402720568368475406257415856166),(791,13429788191944442740780),(793,66196547783641049131622548),(795,77380587534761645697204276),(797,626470203840253964546456395924),(798,75264524633086272212074549),(799,1135037413527748797),(808,277331515939669825596911108140),(809,74960189938588396257722502),(812,11806479219254102401053),(813,10920940921525658525704),(815,314474553079592963810383011860),(828,999919528094982301),(829,5111761501465224958596606862622853),(832,7895895596213285339188),(835,9335034403677772824780),(840,1396163716931960851),(851,17114792038),(857,70126146921143557438939268),(859,4612172457767900258321),(864,4686036008454570074160),(866,314468205850073569888728915976),(867,6789122479187865673780),(872,1711436585126035516),(873,66196547657539709675143308),(874,38388006873147058442993686),(878,107598235323386772274356229),(881,9445872506202488275101),(883,7748194942240954539450896461873196),(889,9335065932723589333078),(890,100062068400182),(891,1148557009375371469),(903,626464157218677831915835392145),(904,3481897),(905,1769950938648330244),(906,1787965337157812228),(907,549700692145365843257385468049),(908,210015244632123),(909,1823994134176776196),(910,3318039),(911,1842008532686258180),(912,77682782190775286728032308),(913,15385147558008749203476),(914,8301863581822666064020),(915,8855153314043402436740),(916,3514653),(917,11843318661460032880688),(918,7932928701997742448692),(919,4686035974915774218262),(920,959370087072210996),(921,828750302635253896),(922,3481873),(923,11437445230550093045801),(924,8302034749398522765457),(925,11806488217656794357777),(926,689132665597231156),(927,93695551328666361425813529),(928,14093884498193834369086),(929,38388006967746293205024816),(930,6936736970222039244852),(931,314471832295522556093642571796),(932,1139528367697281054),(933,130870499897164874715144233),(934,3383583),(935,1035947775090065607),(936,9335065931073985847380),(937,3547423),(938,1301598570319036460),(939,309519165997544756919495245870),(940,13577312604388730732585),(941,3252517),(942,1396198906136027189),(943,123155503644759),(944,13466582570659865747462),(945,7859141725702904152197),(946,17046683745),(949,3449129),(950,1441220604396306461),(951,120410818715796),(952,4612235513110284541984),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527667970077),(956,1842040974185308206),(958,72845455256526777952116878),(959,16643792983),(962,3547445),(963,2548009),(965,3137847),(967,4686036004052832346137),(968,3547447),(969,15385134060406556999730),(970,4686036006804967055413),(971,1026918033095172228),(972,7895895594564756512854),(978,3547457),(979,9187302795410767290516),(980,421967749342211455522458759613479662010372),(981,1144031963700273247),(982,589388335463155137688551321162955620499460),(983,124826276857168573564903465),(984,67),(985,1148557009039925461),(986,959367886706778164),(987,3252569),(988,93393320049403090404974596),(989,14610298737421724516418),(990,1134999475543580712),(991,3318105),(992,3318109),(994,14295867540),(995,126035128867289459990233148),(996,3514709),(998,38388006967746293205286972),(999,3449175),(1000,1139543212178546901),(1001,887310291930628229),(1002,83569393983512),(1003,6789122482486937550995),(1004,7859141725702904266899),(1005,1026900988382969956),(1006,126035017979635242799374362),(1007,80273342496840),(1008,106393331105648845116801056),(1009,954843394345042004),(1010,7932928714642595979400),(1011,13577312605488040976401),(1012,1134987379439861884),(1013,67101286662874168734933134),(1014,1143994578694602878),(1015,38387896273771601955577894),(1016,3514721),(1017,16644833432),(1018,13134644792563942072388),(1020,3416421),(1021,38387564200851427920756767),(1022,3481957),(1024,1139543211977121980),(1026,3449191),(1027,3481959),(1028,11806195463339110563857),(1030,123709353599028),(1031,963850593599782998),(1032,107598198429891477224464425),(1033,14905478176593219559468),(1034,131948912238677),(1035,37480722248663321169739820),(1036,819735405523927094),(1037,131955757547605),(1038,8301863579623105798196),(1039,1035908187637710950),(1040,31434358890913976117501960),(1043,16644751512),(1044,3481969),(1045,684627416702812184),(1047,1873531533537984534),(1048,1008886589873487968),(1049,68010157743385838343037070),(1050,1153060609002791125),(1051,11806195463339580317725),(1052,8302025738897511932049),(1053,3209981195945246973981),(1055,1031445275242340485),(1056,72543408318599602343493648),(1057,16644751385),(1060,14130714927699797540944),(1061,138546787393623),(1065,1080981022584717456),(1070,126035018141778574823579701),(1071,11274993704),(1072,529893953305510283450122379350),(1074,1031417233669251124),(1076,633901773822875877823273894048),(1081,130568674500338612504674366),(1084,1139540462392680636),(1088,1148550411231920335),(1089,38387674687635794681921556),(1091,732933046702085125956226564104),(1093,138552828133500),(1094,16644833494),(1102,7859002094869243732020),(1105,138548666663009),(1108,33854018585804027250196524),(1109,8412544052311901675572),(1111,1013430326977044532),(1113,9445746393866841620625),(1114,136354073264332),(1121,1031445275242373253),(1124,1031448024021835924),(1126,959367887042158644),(1127,711649014467035166),(1129,1080950232232017972),(1131,14295900365),(1132,689133764974657566),(1141,16912449632),(1143,15053034108739421585474),(1144,9445746393866707402911),(1145,1121513416210718772),(1146,1139528367697231896),(1147,13208422760010325221414),(1148,1116993323170717828),(1149,107598235323386772274618404),(1150,7895967656007152246870),(1151,657599221734236185),(1152,1396163716932059167),(1153,13208440776058035019846),(1154,89619996655748),(1155,13577366650332836864017),(1156,1153060607929049303),(1157,9408979020254294057173),(1159,307042076661112988414421516332),(1160,38388006967746293205008432),(1161,1441185969176043549),(1162,2064508),(1163,623990696467458787327173378103),(1164,1616862092596797462),(1165,72846082459332233862955144),(1166,1022570511271587882051303555076),(1167,37783433336941040001228877),(1168,4686035991408582983709),(1169,572017632325533727),(1171,1008893187614048289),(1172,4237311749177358828784596970818876761342066732),(1173,287233222680611878381157646344),(1174,1441214007192264721),(1175,139104865665236),(1178,421967749342159458715783104809592705564676),(1185,7859069662059672608808),(1186,123709353918621),(1191,16644735128),(1192,97020983006032652906577982),(1193,38387896273747409478328345),(1194,172882219891467661308025218158220500336679),(1195,8302030245798761267240),(1196,1441220602986995729),(1197,114859759342613977125863469),(1198,9187491959239500570760),(1199,8301863588419735814289),(1200,1117016417478811854),(1201,257513593355179524626093154321),(1202,38388006981251041686061085),(1203,1139532216055480416),(1204,314474553190377011044069670941),(1205,8117414155484079988869),(1206,4612208498112744235040),(1207,1148541615004549255),(1215,38388006895679899986894865),(1218,5903665252851260727429),(1220,136901614182452),(1223,8301967182756440096913),(1225,18112881625602677411431079099358388268),(1227,7859141721854412128389),(1228,9335174030110768824373),(1229,124825428261902436262141993),(1230,1139547611097506012),(1231,1080943082923106385),(1232,963886875000094793),(1233,72542338294853338922098740),(1234,1139547610023633084),(1236,136349240836228),(1237,86871083065377),(1238,4649875533854591027643909413584288548213080108),(1239,1396180210076278806),(1240,139650191056927),(1247,1139543211976663092),(1257,13577312604388730732561),(1266,11363649242107258052628),(1274,9335047913926496157736),(1280,14905446623357811671084),(1286,1711436585663037499),(1292,1139527816062410804),(1294,1013398437112299536),(1295,968387732626989209),(1296,1387137825308483604),(1299,14020088513050675093573),(1303,963886874261790745),(1304,1441184869798633501),(1306,9335169523761287766069),(1307,13134545706772720951337),(1308,1720444885033271358),(1309,14093884498192558907423),(1310,3023205),(1311,38386604889072259125649433),(1312,3383607),(1313,14093884498192760234015),(1314,3416445),(1315,117661971955737),(1316,14093884496544566927422),(1317,115758484614792717451845673),(1318,544759509646406076895413289100),(1319,1860056471401062422),(1320,1116976829422428209),(1321,11806488226452887248913),(1322,38387564200843728721977375),(1323,3383679),(1324,3137917),(1325,38388006981251043833643039),(1326,7822108621017824526366),(1327,3121521),(1328,2576175539736601708340871393149008),(1329,8301863582922177691784),(1330,9335174022963339632825),(1331,3416349),(1332,120960574496820),(1333,10920981455022487576612),(1334,11437445226701668032534),(1335,124826276857168573095288894),(1336,1148557009912398008),(1337,101715093651496),(1338,8301750989632757203080),(1339,255046176679795871702692831273),(1340,2629941),(1341,1720444884831944759),(1342,77682855991268427694989352),(1345,2629943),(1346,4685720720192743718944),(1347,833251703238492188),(1348,689132662241525788),(1349,14093884491595489198127),(1350,1441221703438303264),(1351,11363464595622852853780),(1352,16711139414),(1353,136900472389672),(1354,111225344864159682825822285),(1355,4612077861835095932959),(1356,1116976830227316788),(1357,136897653973017),(1358,262470492037476332793191841836),(1359,314470019275912685748916494374),(1360,628949710696143916159818317878),(1361,108202661339699891323461673),(1362,855784545856987271),(1363,1032506372676056076587421311017),(1364,945894393560867997995703713862),(1365,139102516387987),(1366,3416373),(1367,101716168220726),(1368,9445872508950931939516),(1369,9445872508949925167261),(1370,9335115471767049879709),(1371,210560637861920),(1373,725163659088871452),(1374,4686035998005652791334),(1375,72846562295392469364818062),(1376,1013428126947205273),(1377,3383655),(1378,131956026753228),(1379,136900472979496),(1380,9335133488916955603078),(1381,9445881507353287975065),(1382,1008908031625003048),(1383,527413237523670071582745067560),(1384,725163654659670032),(1385,4686036005152478371862),(1386,170978219360288),(1387,11400659863432441069628),(1388,3121509),(1389,11400650854583918886972),(1390,14020520895449146540148),(1391,314474553190408536241461411878),(1392,1139540463197847709),(1393,9187433413538822389784),(1394,1121498015665127448),(1395,116558433886232),(1396,1396185707164614694),(1397,13577312605488242302993),(1398,4685743240939793858592),(1399,3121473),(1400,138551150108828),(1401,108202919607636518030991401),(1402,6789163015433608175749),(1403,136903425769556),(1404,9408924968811085684889),(1405,14227873879),(1406,14227914836),(1407,38387896201690914952200230),(1408,1000287590490664064107285938198),(1409,14020097521898996146268),(1410,4685743240939995267094),(1411,9408960997608909955229),(1412,1139514621251829812),(1413,386275680264019897912207532085),(1414,11363716799950899028004),(1415,15385147574505182167100),(1416,4686036006801745813524),(1417,959367887042273332),(1418,1396149973036736550),(1419,846777895552704564),(1420,1396185707164639270),(1421,314470926191642825358326612016),(1422,1139534415078301748),(1423,2287666511357552099350),(1424,1396163717401862163),(1425,11437553330685045162015),(1426,14020088509750731038780),(1427,35061136435334504106950676),(1428,1139536064413335652),(1429,37783433390988081404280864),(1430,4612235516959112167456),(1431,9187564039927376355473),(1432,14020088513050675388461),(1433,76472859846120726573711412),(1434,4685743240939995185184),(1435,115154464377296429972488212),(1436,1139547611097530552),(1437,136900472741928),(1438,100061397041177),(1439,72846082454832482526281868),(1440,1031425481348718644),(1441,10201342039),(1442,842263300809064500),(1443,851275997957562420),(1444,117657945514070),(1446,2576128491667288936085707345477676),(1447,101166680801332),(1448,1391682107537244198),(1449,79172421296209),(1450,1117016417612955807),(1451,8302025743298712567953),(1452,138555176222816),(1453,1720444882952634419),(1454,15237582613717973393446),(1455,1396146123605008409),(1456,14295400541),(1457,14294949909),(1458,14020088513049064546333),(1459,1711436586065690677),(1460,1139547611097014425),(1461,2287666511357753475104),(1462,62870636653085369849487502),(1463,1139533865390080096),(1464,716158662482231443),(1465,9445818456959444811983),(1466,9445746396615486447761),(1467,1153058409375146137),(1468,828746454143238177),(1469,1396146124611698719),(1470,819738700904308790),(1471,100061397295158),(1472,11806425148020893155345),(1473,55616491349508640773226512),(1474,1720444885033271351),(1475,14093884498192760496183),(1476,1117016417478754461),(1477,68917073581621733206728756),(1478,1445689568937689110),(1479,2287643989510319243286),(1480,8302025743298779676831),(1481,117659018788889),(1482,120960574455877),(1483,4320519713612535568409846216097809),(1484,8302025743298712887456),(1485,13577366650333441073193),(1486,85771571437601),(1487,15033098325),(1488,314471832295513545045761581076),(1489,2576175536713622981926657091674158),(1490,89464347903039054343880729),(1491,1026940576103776404),(1492,139103322153156),(1493,14093884496544566927454),(1494,2150128559605231334346751075393563),(1495,116554071605273),(1496,1139528367697264668),(1497,139654620749947),(1498,314470321470415540720478142508),(1499,131948912320599),(1500,1819512527466668073),(1501,15200626083974682902576),(1502,1819512527802261548),(1503,38388006967746293205008422),(1504,38388006967746293204910118),(1505,828750302635139124),(1506,35062058772539289297477652),(1507,1139547610023633080),(1508,131956428636247),(1509,1067474072261730452),(1510,1153045213624926303),(1511,9445818456959444705440),(1512,9445746393866908729503),(1513,9445818456958974943392),(1514,596749969941091719748711989381),(1515,1153045214429585441),(1516,117659019255848),(1517,828750302635278469),(1518,846777894210412596),(1519,5131994375935777747448446611333268),(1520,1153060609002873020),(1521,117111142948916),(1522,2535603292889062655211326757535792),(1523,26296165957179614920155153),(1524,76170222351147474696445993),(1525,117654254436437),(1526,139646433157145),(1527,117661972045910),(1528,117658213384217),(1529,1031425479670800436),(1530,1026937269984616473),(1531,4685968442362444513312),(1532,314470925933343354736590716945),(1533,9445818464105330507885),(1534,314471832295513545044620681236),(1535,963870386419851397),(1536,1139534415481462938),(1537,17047486590),(1538,131951059410985),(1539,4686035992510107738141),(1540,1387177408398270484),(1541,2213857014314590003222),(1542,103366442131508),(1543,123151141371929),(1544,72846082459336082153635976),(1545,4612194980715517157393),(1546,136349105922089),(1547,14020097521899197399100),(1548,5866753748655930482821),(1549,16643711001),(1550,1044961021859758229),(1551,314470925933343368481358725158),(1552,139103322153108),(1553,1153045214429700129),(1554,1139536061325410391),(1555,959367886438342789),(1556,38388006850629059836379167),(1557,1153045210403168349),(1558,85767745667097),(1559,1720444885033402430),(1560,1720444885033213983),(1561,1135007172124975158),(1562,1135033560404377661),(1563,138548934672445),(1564,131948912238617),(1565,14093884498192089202719),(1566,1396163716931960863),(1567,11843278096073809510436),(1568,963856090553565245),(1569,123159664312345),(1570,16643792921),(1571,6493974569610130817105),(1572,4564069586452262520522745436053544),(1573,1441221703773708313),(1574,77380107905922524633079953),(1575,77380587588826831726772276),(1576,1035947774888738918),(1577,16643792981),(1578,6789090938593217060916),(1579,2576175538829833561149505236582446),(1580,1441214007192395808),(1581,122113314206249756928679968),(1582,16644497494),(1583,633902377990565719612000018577),(1584,968361341596360756),(1585,86441664369572614550798343),(1586,1080980466318368841),(1587,1117018059497611305),(1588,14130777965446639697951),(1589,108202698242201285109932073),(1590,108202698242202934377373737),(1591,1139537163924963430),(1592,14130777986341253455932),(1593,940927521831035338323241902109),(1594,139102516387892),(1595,93091568137790504435097629),(1596,567043639574231178335804989471),(1597,116554742816852),(1598,117653449015321),(1599,13577871053491706593360),(1600,16643792950),(1601,16710942774),(1602,85768417239068),(1603,136903559659574),(1604,59243416400322270162124933),(1605,4686036004052832485408),(1606,14020097521898996146236),(1607,125358620958772),(1608,15302434957),(1609,14429782056),(1610,8560320691076481712180),(1611,968358592548855860),(1612,1139536065151541452),(1613,1139511871331835956),(1614,9445872500151751557277),(1615,8412544052311901634612),(1616,107598678076773038438522948),(1617,2251609938311388875172779078991902),(1618,519972560685190730473846523740230540312606),(1619,108312969494662),(1620,35559425033071745622833910847916908569),(1621,9445872497402972487837),(1622,118207567093831),(1623,1720444884026376251),(1624,92368641335345),(1625,72845418376549429549342860),(1626,2271899778577775274351287710793772),(1627,14362132566),(1628,1396163716932083743),(1629,981902380337037398),(1630,11843278096073809510408),(1631,31434358922440823179313160),(1632,1139532216055480348),(1633,55617081744409742328144007),(1634,9150553446643297149060),(1635,31133566412661804285370376),(1636,11807033192248261443616),(1637,1445725307562344510),(1638,1873566172046401553),(1639,125358620967044),(1641,38388006981251042021662752),(1643,2941239),(1644,131956831232041),(1645,13577375657532561621039),(1646,6510264345),(1649,8301863596116719902868),(1650,108203030288100962167349295),(1653,31132127499066211769253910),(1654,257522660298858163390787092488),(1655,21103644603738430964414112925221240876),(1656,1116980129031184516),(1657,1720444885033402462),(1658,66498484090639526938181777),(1660,72845455265533977341075596),(1662,1148554259522642124),(1664,107599010100150317097787465),(1665,130307430326404),(1666,1396172513025081391),(1668,7674638256168252850309),(1669,1117012568382750917),(1670,4219253766397522424581977686638737),(1671,106389051217826614702506001),(1673,1117016417277452433),(1675,1139543212715417820),(1676,1139534415078654100),(1677,1153060609002873052),(1683,828749752879423623),(1684,14093884491596093440062),(1685,14093884491596093464607),(1686,38387564200851427450871861),(1687,828750302635262087),(1691,1035925232349929606),(1694,631425893449098665299302154399),(1695,107598678099293235598630948),(1696,563012082606710825),(1697,14765695109),(1699,77380144848943670346776751),(1700,4685999967559836205088),(1701,1116985626589282441),(1702,1139543212245655772),(1703,1441182120549810207),(1706,16643711061),(1708,139102516387993),(1710,123709353599124),(1711,716156463525953590),(1712,8301863588420138508423),(1713,1121528813937500344),(1716,572010482547023901),(1719,14020097521899197399069),(1720,125908376780933),(1721,1117024664284897353),(1722,77379554422519023688474774),(1724,83568722878488),(1726,999917328669073543),(1727,9445881514501254660255),(1728,108203030288100962368938063),(1729,1441205210763886623),(1730,15200626083974682845201),(1731,139103322153093),(1732,15033884768),(1734,1013431426018943123),(1735,2576170584952838601561957374214188),(1736,118207298977924),(1737,16711139400),(1738,9445746389465640984721),(1740,1139543212447015076),(1741,2353039321721917269672125079879748),(1742,9445881507354093281437),(1743,1441185969645789209),(1744,1396185707164614678),(1745,1396185707164639254),(1746,123709353599129),(1748,136905304817776),(1749,8892344075504718553248),(1752,72543408318602903630782576),(1753,1013428127551135879),(1754,108203546837467422882717769),(1755,9150301219222755262596),(1756,589388335341408687189638689899076500209670),(1757,1153061706366836926),(1759,11437553330685045284889),(1761,16644735001),(1762,126036604642849102045700197),(1763,1035927981732978822),(1765,9150670551779823460556),(1766,314474553190431071833931874359),(1768,1121528813467279513),(1769,15348154995619142377510),(1770,74960116002953724585811990),(1772,16710697014),(1773,9335169524312118608078),(1774,34156139369251541321482288),(1776,1139547060267884750),(1777,14093884491596093440031),(1781,16710942792),(1784,77380144848956864553672879),(1785,1139534415614607388),(1786,4685896366076239069216),(1787,1860056473280430135),(1788,549700692145365843807275499662),(1789,1085497268072390820),(1790,9445818456959310487711),(1793,1153060608197370013),(1794,9445746396615687774361),(1796,572025878662783007),(1797,314471832295522556093642702868),(1798,38387674687635794682052628),(1799,9150274191577006022788),(1800,119861197521100),(1802,125358352932996),(1803,1855517135364030496),(1804,1029997548557217048855180664870),(1806,12282167320),(1807,15033098265),(1809,38387674926326574932664340),(1810,1031444175731146949),(1811,8265100695865148883040),(1812,62870046294216368882516103),(1813,1139543211977121952),(1814,11363649245956488470569),(1817,93997782959210404992327709),(1818,1153060608130384085),(1821,126450683011097),(1823,9445872508951536083157),(1824,1153060607929000124),(1825,131956831748201),(1826,1144014372185038888),(1828,596749970605233053198351302801),(1829,1441221702901375008),(1831,1441220604396478512),(1832,881448370804924729788666781701),(1834,8302034753246813429905),(1835,9371617095063800545304),(1836,1860056470931300383),(1837,124826276857168574034927678),(1838,1139543212245655765),(1839,16644833367),(1840,7637744768020833730696),(1841,16644243543),(1843,117657945423957),(1844,38388006967746290587762729),(1847,80273342496853),(1848,139646433157205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752700 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ee1d081030c75 0xf5c6d183690729 0xda61da87a50f22 0xe561888383163d) (w 0xed458f868912a5 0xdce1da83729173 0x1c0c3838be913cd 0x26361218abc9317)) (q (w 0x32dc4f4893b190e 0x28ce1ae83329447 0x28ca53fc69f13d9 0x10fc4e44a819632) (w 0x241c2c4882507e2 0x16262ee895f10d6 0x2a7a483c6010b7d 0x27b43218e0d0092))) (q (q (w 0x277c352869f12ea 0x27241c1869d120e 0xcc01a86811176 0xc06880f301f6) (w 0x37444f385dd06be 0xce35089e1019a 0x58c0af81f7064d 0xce1af8033006b)) (q (w 0xe1445d86e313d5 0x38b4024c3770706 0x262c00c87b90c36 0xd41ab835d12ea) (w 0x24ec00b86a113c2 0x115c0de40358066 0x38145ff85651976 0x14fc0ad859d040a)))) (q (q (q (w 0x6f6352870303fa 0x1dec5208b191521 0x278412183110bde 0x8bc51943278d42) (w 0x6f445d832708af 0x308435289c912ea 0xd44ef80331276 0x43453a88de837b)) (q (w 0x1596188834316f6 0x2ab463b8d711391 0x277c34b85650f12 0xcc49d8243006a) (w 0x27ac1c586a113c2 0x8d44f345ef837a 0x1ae437e870713da 0x2b7a11ac6a113c2))) (q (q (w 0x8d453f8b851856 0x22ec42a81fd02c6 0x15942f7878d0f22 0x27844ba82430622) (w 0x1a5c019893b0d42 0xd44ef8457070a 0xb6a11ac1bd13d6 0x279c4f6886b180a)) (q (w 0xf8434f88df0402 0x8d41ab895d02c6 0xd44ef81bd13d6 0xcc49d86a113c2) (w 0xbdc7068c86806b 0xf8434f89e713da 0x25d20dec69d0706 0x3440de8357064e))))) (q (q (q (q (w 0x26d20dec9c91176 0x27943c087fd1022 0x22ec4e481bd13be 0x34407980fb0d02) (w 0x2784019893b006a 0x27b2019c0030d42 0x1d9c520869f1502 0x9c02f82f504da)) (q (w 0x143cc886b0052 0x25d412189b50bc2 0xcc03d893b0d4a 0x28da002c6a113c2) (w 0x1c443fe826b0036 0x12471687810f72 0x176c12180190c36 0x24ec022898b190e))) (q (q (w 0x6e4ef86a113c2 0x37444f387951521 0x1a944ba86a113c2 0x1f241f284c08067) (w 0x184c07087830596 0x14fc37988bb08ca 0x186c30f86db0a0e 0xd6188869b13c6)) (q (w 0xbec3c2832510d5 0x6543ff87f705c2 0x2a7c12380350376 0x272454883f10c86) (w 0xcc4f583470e06 0x17644f386a512ea 0x6c0668dd106be 0x27844ef85a50d36)))) (q (q (q (w 0x363a00dc9e90d42 0x123452b8a49195e 0x1fdc17582f3090e 0x1a640dd81951b36) (w 0x190c2ec85a507e2 0x3f46ae8c408067 0x313a01ac35d068e 0xcc30e89eb0e06)) (q (w 0x278c1bb80351392 0x277c35089e11322 0x3341ae869f13da 0x23ea01acdd113ce) (w 0x21ac10987e7147a 0x17642d2895f1466 0x1a844f08643019a 0x1a7c4f68dd113ce))) (q (q (w 0x75c0c6404586ba 0x358446f8a31175a 0x119402280d10d02 0x2c2428386f30582) (w 0x12dc62786db1176 0x187c31089eb0e06 0x278c019861b0c3a 0x1a844f08991121a)) (q (w 0x37444f380cd13be 0x1a7c4f683b5006a 0x3f42c4403386ba 0xd401989c9068e) (w 0x27840668dd113ce 0x27b41da89df0d42 0x279a019c35d0d3e 0x278438381b50c86)))))) (q (q (q (q (q (w 0xb8441b40358d42 0x1f2c33b88df0f4a 0x1bcc260849f014a 0x11645d86db0a0e) (w 0x74443587a51011 0x6ec2d182b30ffe 0x176c30d866b0db2 0x75c70b404986ee)) (q (w 0x19dc46f8a4105c2 0x1a3c24f80a515d2 0x12436d80450de6 0x90c1da863706ee) (w 0xdcc4f388bb0d32 0x24ec14b864107e2 0x1a3c59b404593be 0x310428e8adf182e))) (q (q (w 0x26d41f8804513d6 0x34434080350d76 0x1a645c58c9f1176 0x24ec121855f1392) (w 0x1a844f083b50066 0x1a7c4f689df000a 0x27a400d8c8706ba 0x6e6388740800b)) (q (w 0xca4344850111ed 0x190c01ac3b50067 0x1a7c4f38cd913da 0x1a944ba824307c2) (w 0x23da022c6a113c2 0x1263c68329100e 0x6361da8b190c86 0x26644f385df1522)))) (q (q (q (w 0x1a844f0893b0486 0x2bfc2838c22837b 0xed435e8adf15da 0x27ac1c2869714fe) (w 0x1141ae8311037a 0x278435289750486 0x1fba022c93b0d42 0x190c64381bd8486)) (q (w 0x27b44f386bd0bbe 0x1c0c37e870713d6 0x1a844f0893b008a 0x1c82022c9e9000a) (w 0x1e5411ac86511fa 0x1aec4ba870313d6 0x180435289e713da 0x1146e8835f0d3e))) (q (q (w 0x27a435089e1000a 0x7ac168886a800b 0xc4455e82b50476 0x1af41da800513ba) (w 0x27a411a89e90c06 0x2b5c19140458d92 0x1444188838501aa 0x8d65f589dc81ab)) (q (w 0x23342af4297800a 0x1141af82971392 0x1b2437280050e1a 0x2bd466742cb93d2) (w 0x237c4e481ef01ee 0xb2c70480d5122e 0x1c3402289df0d26 0xd7c00289dd028a))))) (q (q (q (q (w 0x11637286c913d2 0x1e544f3860316ed 0x3564f486a113c2 0x2ddc165c4231465) (w 0x3544d082d181fa 0x27744f48045136a 0x2a444f44045800a 0x27a40228a7e81ab)) (q (w 0x58c07d880e808b 0x1f40fa8d270e66 0xbec0f5828e85b7 0x7ec0868860851f) (w 0x21541c088bb06d2 0x77469580411ad2 0xa3c43582db11be 0x27744f1818d048a))) (q (q (w 0x27b432183b5000a 0x279c2ee835f0d3e 0x1a844f089eb16d2 0x8a4667404193d2) (w 0xbf40a18bff1986 0x2c4c47e815f05b6 0x1b5c3a2414381fa 0x6c446c8227004a)) (q (w 0x58c0af81430406 0xb4458980a711fa 0x24340208a1901fa 0xa5c4e48339000a) (w 0x27a402289eb06be 0x27a46438025936a 0x1165ff8bda8083 0x277439d8b5d0f35)))) (q (q (q (w 0x10449d8243000a 0x29e4f486a113c2 0x50e38082a517dd 0x22ec1198d6913ce) (w 0xf04053886b03f6 0x24ec4f486a113c2 0x144ee85530082 0x27ac54889e9190e)) (q (w 0x1a7c4f440a793d2 0xa5e1c28b6a851f 0x3102168c6a513d1 0x1cec6fa886b03f6) (w 0x90c52188550f4a 0x27b43d582d112ea 0x27840d880a7051e 0x144ee89e90d42))) (q (q (w 0x29e0e880411276 0x1a7c4f6811f190d 0x27842f082f503a2 0x21ac03589e90d42) (w 0x24ec05388df03ea 0xfa053c9b50082 0xc442218a37003e 0x7c4cc89de803f)) (q (w 0x2ab43fc8711100e 0x6343c4878d13ce 0x25d412180d51632 0x27a435089e105a2) (w 0xb1201fc0411276 0x29045618b15075a 0x6471686290ef6 0x288c54840198486))))))) (q (q (q (q (q (q (w 0x144ee803f13d6 0x26d201fc9e90082 0x1a844f0803f0bc2 0xfe020893b13d2) (w 0x144ee814313d5 0x279c4f4803f0082 0x2a2426389c881ab 0x277428385190a22)) (q (w 0x195c2bc4143800a 0xc0465984a30146 0xaec03f841d1976 0xe5c5a38543034a) (w 0x131c0b18d2f0df6 0x272415287310ede 0x10400286a1121a 0x3d44f4835d014e))) (q (q (w 0x27744f3803f09da 0x13fc4ba41a5800a 0x79414789ed05a2 0x27840d288bb1882) (w 0x144ee89e90d42 0x3540a180411276 0x2e3a06ac9b5007e 0x50e08688d903ba)) (q (w 0x3d465f81e51175 0x29c0b0815d00be 0x27742ef803f06ba 0x90c06a82f7000a) (w 0x27a435089e11276 0x1140a141a58082 0xd7405381a50776 0x144ee865d007e)))) (q (q (q (w 0x24ec12180d505ee 0x25d44f486a113c2 0xed454840418082 0x1a944ba89e90082) (w 0x12439b404193d2 0x3d40b140458486 0x29e1218b348093 0x35608982dd12e9)) (q (w 0x44e36b8df11611 0x50e2ab855d0979 0xcd20d2c1f90b35 0x2034456422d845a) (w 0x1a9449889530f2a 0x250432186bd110a 0x2b3a147c9490d42 0x7dc498879501fa))) (q (q (w 0x252435089410d4a 0x1a944a4428f851e 0xb6e2758884858b 0x16740fb82dd926e) (w 0x1c1c649893b05d7 0x324c5c943259292 0x7dc1b4c885064f 0xc944ab849f0b42)) (q (w 0x252414789470e0e 0x14e453482dc851f 0x24ec14787bd070a 0x252456386c91926) (w 0x1c0c29b82ea851f 0x324c49d828f029a 0x4841ca428f9292 0x22b454982dd8766))))) (q (q (q (q (w 0xc9c4428a6903fa 0x2524649893b03a2 0x3122175c28f11a2 0x32c44a187bd094e) (w 0x1e941dc839b07ae 0x324c49d8c3110aa 0x36d449b43259296 0x20141928c79127e)) (q (w 0x25344a38c31109e 0x1bf43838a7d1296 0xbac2cd859d0e06 0x24ec35089410972) (w 0x23444a4857f1926 0xee406242eb851e 0x24ec24580c59862 0x1ef44a581d71926))) (q (q (w 0xbac29b8539115a 0x2f62147c28f11a2 0xa3e147893d1926 0xc74188867f0645) (w 0x20141ae80d106ee 0x213c5e38c21134a 0x21cc694893d0f0a 0x152c4a68e4509ce)) (q (w 0x103432e8e43051e 0x2504649893b126e 0xb1449889490d42 0x24dc16d89490d3e) (w 0x19c2162cc931276 0x346c4fa847508fe 0x1c0414785fd0c62 0x3644a482c5128e)))) (q (q (q (w 0x368a162cc931276 0x21343c8879309a6 0x391435e8a3910aa 0x152c649893b129a) (w 0x25042d28693051e 0xb144a589490d42 0xa9434f89310622 0xda449f89490d4a)) (q (w 0x1e445908db885b7 0x2e1457f8855048e 0x391434b83850622 0x221435282a51262) (w 0x24cc4a686bd064e 0x24ec4a486a11282 0x252c147854b1926 0xa9616d85a7058a))) (q (q (w 0x255c71284890999 0x15c42b6856311a2 0x252c14782db054a 0x25241628b3b127a) (w 0x1fd44a18b94854b 0x1fe44a3858d0f9a 0x1c1c53e8cf3109a 0x24f415286fd129a)) (q (w 0x252c147854b1676 0x25243508941058a 0xe14061832285b7 0x2cc426e8a69008e) (w 0x1a3433f868b110a 0x103422c84eb0b9e 0x201416d89371c86 0x213c3c28a450f9e)))))) (q (q (q (q (q (w 0x33cc35e8855109a 0x29f42c6894d128e 0x24f415286fd0e0e 0x152c162894b1676) (w 0x2504649893b051e 0x30e49989490d42 0x24e449b84e310bd 0x12c12440c38186)) (q (w 0x198c15583d48097 0x332c103424985e6 0x14745b242078772 0xa961db8a8a851f) (w 0xaae04280ff035d 0x32d4328846f0e31 0xb6e603858a858b 0x2ac2175c49508f5))) (q (q (w 0x13ac4d943258a76 0x22d43508c50864f 0x19427588f486d3 0xe0603789b315fa) (w 0x1cc21cbc5611169 0x26245e3439b86b2 0x5721ddc8f51142 0x1cf40fb8bc314ba)) (q (w 0xd6458e87491ac2 0x1bdc44088b486b3 0x7dc71543e58a6e 0x115e29f83e68887) (w 0x27546278d2d13b5 0x1c0c032835f0d3e 0x13ac4978afd11ea 0x231a22ccb291392)))) (q (q (q (w 0x210c450838308ae 0x115e1bb8e410e06 0x210c22b839b0775 0xddc22c8e410e06) (w 0x13c401288928737 0x15f44f4402580de 0x944e485370777 0xc8c0688c2088af)) (q (w 0x1166188879d155a 0x26c05e84a71931 0x131c07d80eb1352 0xb8417d887700fa) (w 0x289451683b507aa 0x23a40fb84431a7a 0xd7c5e3447b8a6e 0x11ec34d845888ff))) (q (q (w 0x116623f8a05163a 0xdfc3b78c911499 0x34446381d11a32 0x1a6c5e285ed163e) (w 0x6c450285370622 0x116453481210766 0x11fc29b80250736 0x156c3fd439b88ae)) (q (w 0x27544ed8d2d06b2 0x2bf46e8869f081a 0x941cd8b29125e 0x14dc532435988ae) (w 0xd6445088f5178e 0xeea1acc45709d6 0x28ba1cdc53701b2 0xd641cd88f509d6))))) (q (q (q (q (w 0xd7453889da8737 0x171401e83730c0e 0x274457e892f13aa 0x1bc06c8381184a) (w 0xce40bd839b000a 0x376a002c3590186 0x1be43d985f3040a 0x1664534403d8a6e)) (q (w 0xf431c81fd19fa 0x1201ec5370f66 0x24bc38285371a36 0x397a1c0ce5f099e) (w 0xe6e267892f1842 0xeee29b8d4d01b1 0x2a941e683a51c81 0x3ec07589a90776))) (q (q (w 0xe044c18a690736 0x38ac41a81fd07ca 0x13ac45084430e0a 0x133c4978e5f0a6e) (w 0x192418980808703 0x11043348a2d0c96 0x35cc48587e70c0a 0x269c502831b1932)) (q (w 0xbec24c80d11436 0x1e84414879d14ce 0x231c1c18a251702 0xeac29b8a6901ee) (w 0x3ec07589a9154a 0x28b45378a108103 0x1e6c040803d0d5e 0x74410088771702)))) (q (q (q (w 0xeac6b0816111d2 0x28945528aaf1a96 0x3ac4d488f90702 0x3dc463838301f6) (w 0x228429b898314d2 0x133c4978e5f09d6 0x288422788168103 0x37741de82a50166)) (q (w 0x1ac52b8aad0e6a 0x1e841dc855b0932 0x23a443b879b0f3a 0x7440fb82011992) (w 0x18ba189c0c305ee 0xb0c04186430ec2 0x9b40598aeb0cd2 0x1dac39a88291442))) (q (q (w 0x1e743cf87a1155a 0x78c24c806b1992 0x20e06182f70706 0x19f41d785550dd5) (w 0x19241c68817121e 0xe0c33486670c96 0x20a43cd8a5705ee 0x1e745568a210f42)) (q (w 0x19f41d786ea8167 0xa94554838d049a 0x10ac2cd826d0a96 0xbdc1c18485084a) (w 0x1dac3cd8a571586 0x1e745568a210f3e 0x11342278190849b 0x20a412686690166)))))))) (q (q (q (q (q (q (q (w 0x33243ce87a114ce 0x30c17b8a1b134e 0x13ac45083830626 0x5940e441919cbe) (w 0x11342278b55031e 0x20a433480b30882 0x1e743d0824d14ce 0xe0c72f8a1b134e)) (q (w 0x140c1fb40b385ee 0xf541d581c7039e 0x23a4052809b0166 0x20c43b819103ae) (w 0x169c01e8a2d0626 0x30c06c84d105ee 0x26a41c1803b0102 0x3dc07588f9118e))) (q (q (w 0x289436480d101f6 0x228429b8a690702 0x260c267892f09d6 0x2abc4af40819cbe) (w 0xbdc17d80c310ee 0x133c610892e8107 0x1b82040ce5f0102 0x2dc2538091057e)) (q (w 0x75c16e4091817a 0x1e6c33e8df68167 0xf5c44184d701b3 0x63e18883b5163e) (w 0x1acc5aa84a70901 0x9fc13b83030312 0x349c04d83630122 0x63c0f1887700e2)))) (q (q (q (w 0x2cc47481f719e2 0x3ac46389a90706 0xe6c0688a9901ee 0x1441f803d145a) (w 0x228429b80810672 0x24bc03784eb1cbe 0x11dc481403d899e 0x2c5c60689a88103)) (q (w 0xb94492824f168e 0x3fc22a4191869a 0x26a20c8c1910272 0x2dc061807900e6) (w 0x27a205bc2e105ee 0x93e098824d807a 0x9de6468a591861 0xb62152c2c50dcd))) (q (q (w 0xb0e3218ac314ae 0x1b3a013c0270991 0x1ac41042d996c6 0x6ee2ec81ba85bb) (w 0xb964ed806f13d9 0x2ca2181c2c30ecd 0x26d206dc0db041a 0x52448c4313800a)) (q (w 0x23dc54688870293 0xb0c0de879b0ece 0x279c2ef82f70c86 0x10444986a113c2) (w 0xc4a18dc25f076a 0x44c5f043818bfa 0x14dc37980db093e 0xed41898631133a))))) (q (q (q (q (w 0x1c040208893121a 0x36e35089e10702 0x36c4f682b10625 0x944e440db8e02) (w 0x30c06683591cba 0x2d22012cc8701b6 0x944ee80db8082 0xac668d8e34804b)) (q (w 0x399a11ac2351391 0x2dd456243598082 0x90c18d8a908703 0x30c01286a113c2) (w 0x310a18dc6a512ea 0x26240208893178e 0x8d611a838d8636 0x272411a84f10199))) (q (q (w 0xc6c0208893071a 0x8d642486e8819b 0x26d406d8ca9190d 0x279c34f89ed019a) (w 0x27840208893004a 0x12644e940258d42 0x157404b81b6819b 0xc6e01289e8812f)) (q (w 0x30a145c28b0185 0x3a419942298452 0xe6e5a9899e871b 0xcc21d2ccd718d5) (w 0x1b1c43b43bb81d2 0x4ac09a89a8877b 0x113e30d846287cb 0x90c0cb82c31045)))) (q (q (q (w 0x2c3a22ac643076a 0x2c7c3ce86830d12 0x1d4061445787ae 0x291416c817c80eb) (w 0x1f6a16cc697155a 0x30a12bc81904ae 0x26c6db4287850e 0x28420e5c1cf0396)) (q (w 0x75c42d44598bba 0xef44d4446383c6 0x20c40f28014877b 0x7940ee88a688ef) (w 0x11fe07a815c88f7 0x3a400a81d7119d 0x1dc42d448781f2 0x122645388cf03c6))) (q (q (w 0x76c00a807710b1 0x58c094848903ae 0x560e8815d1a5e 0x1c43528463118d) (w 0x3f4243810902c2 0x561a781d1002a 0x231c084c1e310ed 0x7440b080710d4a)) (q (w 0x118e00a812f069e 0x10e421e86a51169 0x5ac07c80e9086a 0x542318ce3028a) (w 0xd3c6714015869e 0xf12231c01501ea 0x2de2243c04f169e 0x5600a80f5069e)))))) (q (q (q (q (q (w 0x74447481db0779 0x5409981290d4a 0x272a00ac463069e 0x77446743bd895e) (w 0x26ac49344639062 0x4a423186c70913 0xd3c0e8812f0266 0xa41994463802a)) (q (w 0xd3c0e880f902b2 0x2dc4418402988c6 0xd3c07a8159090e 0x5720acc14502d6) (w 0x121e0e88463069e 0x3a423bcd2708ed 0x22f40f1886d090e 0xd3c0e888e102b2))) (q (q (w 0x5660148463002a 0x3a423d84771739 0xa400a834f01ea 0xd3c231815916f2) (w 0x77423f88bc8053 0x54231802903ae 0x38a200ac1d1069e 0x71c0078199094e)) (q (w 0x4041a48051131e 0x6fc0d340298136 0x3872028c08517ba 0x3a600a8d8903d2) (w 0x1284253852d0351 0x3fc0428d09167e 0x22ac05c4159813e 0x64407f8bf3010a)))) (q (q (q (w 0x1a9408081391a26 0x1420d3c3c7013e 0x1a9409c405181fe 0x69c0038b4700a2) (w 0x3fe6bc889280a3 0x69e47481d91141 0x74407480510d4a 0x5470e4051802a)) (q (w 0x79c35288768353 0x14602881bf8352 0x13c5aa80891c51 0x26c3be83c50e2e) (w 0x22d20e3c4ab124a 0x9640808cf90112 0x1abc1a5898f0322 0x26a21a4c1c70956))) (q (q (w 0xf145a3822b162e 0x71c1a4822b878e 0x249411541c7924a 0x2dc40ac89a88457) (w 0xd2c0c882591a6e 0x71c469822b0d5e 0xa4167833082b3 0xcba014c34b009e)) (q (w 0x2d0425a8b6d0f2e 0xa41e383c5168e 0xc04d88331a26 0x1a94474892502b2) (w 0x1440df81a903b2 0x2282001c1d101d2 0x1a94014c8c703be 0x2ec2001c0150006))))) (q (q (q (q (w 0xd44014404f978e 0x166a028c0150006 0x15ac29988771a26 0x6a40f3835103a2) (w 0x3a600180510a7e 0x21dc49781030e1d 0x79c001835101d2 0x144148853f0352)) (q (w 0x2b1431c887881d3 0x40c3198bdf0152 0x4f429f83a1125e 0x18ec49740a9878a) (w 0xbc39340a98152 0x234c59983350356 0x2a2017c53f0742 0x3a44df802f0d62))) (q (q (w 0x144001835103a2 0x2e240d6402f800e 0xc1c3be8cb30386 0xf1c1e28b47010e) (w 0x33e415040878956 0x2d543be83750112 0x26a409c81cb0136 0x2a604384ab0556)) (q (w 0x27c59f808916a9 0x27e2558b47033a 0x28409c816f17a9 0x14f45c48b55131e) (w 0x3b40d540e98956 0x27c07480a902da 0xd440e88877010e 0x6a40f380510006)))) (q (q (q (w 0x21e0018351124a 0x365429682ef0701 0x1aac384805103a2 0xc1a8802f010e) (w 0xd440d481e710ee 0xd444fc402f8006 0xc0d481e9005e 0xc1a881a6805f)) (q (w 0xc92001c015005e 0x7ec4c240158e0a 0x14621b8546805f 0x1fb2043c90507d1) (w 0x33041218e331632 0x131440c87db0d3e 0x2da435280c30c7a 0x21c21788b506d2))) (q (q (w 0x1c21a843d0872 0x27e0438be30fd2 0x21c26284e912cd 0x10e43f4809f1056) (w 0x3644407409f800e 0x3844343409f813e 0x10d43f4843d013e 0x2b9a04fc0070872)) (q (w 0x15dc6be40a989de 0x3b623a845281d3 0xfaa09cc5d71b01 0x7e441c413d8526) (w 0x5be03b8c8882b3 0x8fa027c6a3009d 0xd5c10741918bbe 0x6a63078650833b))))))) (q (q (q (q (q (q (w 0x31520dfc1d91a9d 0x193c1df41c3870a 0x72e3078cb4838f 0x136a0f3c6971615) (w 0x7fc62f41e98c22 0x8ae3258c56841f 0xd6a11fc38507b1 0xe1432f425983b6)) (q (w 0xb3e0ed82d68527 0x782089c6d90225 0xa9c4c941e18432 0xb5e1888b00854f) (w 0x1aec177c35f0185 0xd2630180c2864b 0x30a182c3050185 0x17fc06143518c02))) (q (q (w 0xd7e2fa80c286b7 0x30a1aac3550185 0xbfc06143098612 0xbf617e80c285ff) (w 0x30a13fc27f0185 0x9ec061427384e6 0x1f603e80c284f7 0x30a03dc07b0185)) (q (w 0x1cc061407980f2 0x89e11380c280e7 0x30a1a9c3530185 0x944061434d869a) (w 0x94e12980c284a3 0x30a13ec27d0185 0x2624061425584aa 0xa0e14180c286d3)))) (q (q (q (w 0x30a140c2810185 0xa1406142898512 0x96e12f825a8187 0xc32118c25f0461) (w 0x97c305428584be 0x1fe12f807e861b 0xd8a1b0c25f06c1 0xae4118425f84be)) (q (w 0x1cc215cc5bb0b7e 0xd246b14363869e 0x13b43ef437585de 0x21c21a829b0fc6) (w 0x5140b5843d0d92 0x10bc4d483751062 0x643ed4381813e 0xd7440c82b9070a))) (q (q (w 0x207c043809f06ae 0x661c089a90d42 0x1f8c35184e1101d 0x1aec38388310536) (w 0x1b24043842f0032 0x5ac21e8435013e 0x203a00cc1451352 0x2f8c3f18d9109c6)) (q (w 0x95a0b5c7df010e 0x1a8440f840d0d4a 0x5ac04f83850fbe 0x10bc00c85fd0702) (w 0x1a8c01f40199352 0x664d4816b0032 0x21c2648945020d 0xfe73787e30032))))) (q (q (q (q (w 0xfc41884f30fbd 0x20aa01fc0191056 0x203a043c01911fe 0x21e4d480870d46) (w 0x21418481ff1821 0x41e18484a8813f 0x5ae50d86a11415 0x95e18282ff0541)) (q (w 0x2140b780510801 0x7ec12783e50256 0x5be2b3839680a3 0x13605f804d0175) (w 0x1ccc0b08133010d 0x93e03a80868267 0x21a14dc07d02c1 0x33b215cc12d024e))) (q (q (w 0xc162ee806d05ee 0x31aa1abc69f13f1 0x2904561834309b2 0x46c16b43438486) (w 0x1afc31187bb0eea 0xe1434b86cf0da2 0x7861d681e08237 0xb5e2a183fb0999)) (q (w 0xc4471683430ef5 0x29aa1a1c5db0b4a 0xcfc3488d0503c2 0x1dec3c08a410e22) (w 0x27e20f0c2430622 0x1f410143818d46 0x265a1cbc15f02ba 0x2b7419843bf80f6)))) (q (q (q (w 0x11f40e743c5898e 0xe9439b43c789be 0xf667138162874b 0x7ec1dc859510d9) (w 0xd5c4fe88bd1576 0x34a4656846087d3 0xffc5f143eb94ae 0x58412f80f88803)) (q (w 0x17644db443582b6 0x10de4fc86a113e2 0x291428e8695182d 0x3f43ce8abb1396) (w 0xed40c783d7018a 0x744068835713fa 0xe2c07a88bc831f 0x1a8c4ee818f070a))) (q (q (w 0x1a944bb815f02c2 0x344604418f93f2 0x1e240e88aad02b6 0xd741218737052e) (w 0x1a844f8818f05de 0x27e43528977076a 0x2c320c7c35713fa 0x1e245828aad04ca)) (q (w 0xd7439b83850d2e 0x1e4a132c3b505de 0x1e242e382d9077a 0xe1434b8da315a6) (w 0xd5c4fe86bd0622 0x10e607c8bf2877b 0xb8c6fa844d1699 0x90c27f82ed08ae)))))) (q (q (q (q (q (w 0x8a41bb8ceb0b96 0x58c199833103a2 0xb6c47042e3876a 0x21c45e89cb025a) (w 0xb8c06480f501fa 0x1a8c4ee83bd0872 0x26540c7810d04ca 0x27c41ab89fd13e6)) (q (w 0x27bc35289770d42 0xc92064c9f9086e 0x17742f089f70e02 0x26dc2ea86a113e2) (w 0x3264fc80c913f6 0x1aea096c7630265 0x4ce1ae80fd0596 0x1c446cc82630ce5))) (q (q (w 0x19043c685fd0c62 0x29dc022873713de 0x26dc4ee8b6f0266 0x90c1ab89fd076a) (w 0x27c438086a512ee 0x9b2022c6a30d42 0x1154161842b0ece 0x63e17b83b50486)) (q (w 0x63c131c6a512ed 0x27c44db826593ee 0x27ec022835713fa 0xb2e4fc86a10192) (w 0x98a022c04504c9 0xd5c4fe8a6f076a 0x3682132c6a113e2 0x10a41f58689021a)))) (q (q (q (w 0x27743588977076a 0x190c5208a5704ca 0x1a844f8835713fa 0x349c0fa83d885c7) (w 0x8a452a8976877b 0x8ec1a882870d4a 0xee43fd8c1f13de 0x10341de88e10ab6)) (q (w 0x21b41c089dd16de 0x190c171882315d6 0x1a844f8835713fa 0x2b344fc89fb0192) (w 0xd2419242e38596 0xb8c4db43bd8e02 0x27ec16583bd13ee 0x10946cd42cb93f2))) (q (q (w 0x1a4c047861d0842 0xd444db89ef0b4a 0x1974321870d064a 0x27f436486a113e2) (w 0x3f41e242e386ae 0xa221e2ca4505b2 0xf541ecc23b05c2 0x70c1e2879d1c32)) (q (w 0xed44ee8b9f1396 0x1af435289770d46 0xd24566835713fa 0x169406482e313ee) (w 0x1a4c4fc86a113e2 0x8a447942e38596 0x368426b8a38886f 0xb641888789109a))))) (q (q (q (q (w 0xed44e581c3086e 0x1a944ee8977173e 0x1af417189ef0d46 0xb2c566835713fa) (w 0x25a445e42e393f2 0x57c0b080f503a2 0x36244bb835713fa 0xb2c34a89f906ba)) (q (w 0x74402488bc887b 0x1e6c60b83d70a3a 0xd143c48a41148a 0x27f41da843d021a) (w 0x36244bb824306ae 0xd7417186a113e2 0x10f6165869513f2 0x58c0868b8d07d1))) (q (q (w 0xed445e80f502be 0x25dc121835713fa 0xb8c35089f11b12 0xd121f4c9f906ba) (w 0x58c08681d115aa 0x10f44e580fd02be 0xb2c1ae83e90716 0x90c1ab89fd076a)) (q (w 0x1a844f88d8912ee 0xb121f4c2e313f2 0x1e6c5b3895b089a 0x29044238855164a) (w 0xa743a58aff15be 0xe1434b83110e6e 0x6f4327864307d2 0x36244bb83b50486)))) (q (q (q (w 0x32416586bd05c6 0x1a844f889f3132a 0x3261ab89fd13f2 0x3e607c8227066d) (w 0x277214ec6d714d1 0x26dc27589f90d46 0x324171c8950597 0xfa655b86e88193)) (q (w 0x9a21ec3eb0f35 0xc0c13640278056 0xcfa015c2f70bbe 0x1d9c1e28a410d06) (w 0x70c109826b0ed2 0x72a0e1c35d11e6 0x1e6c5b3895b089a 0x2bfc520884709f2))) (q (q (w 0xc4439b874b15be 0x19340e18697070a 0xed4121818f037a 0x1af4064805f132a) (w 0x26dc2f0835713fa 0x22544fc86a113e2 0x27745cf89cb0596 0x63e4fc82630702)) (q (w 0x27ec4db85e10089 0x27e435089f1031e 0xb2c44a835713fa 0x13645278766808b) (w 0x176c663826d09aa 0x323c4e5418f8486 0x26dc5cf883114ee 0xbd4436807700e2))))))))) (q (q (q (q (q (q (q (q (w 0x27e435089f1031e 0x169c6c48977076a 0x27f41658895008a 0x2774064805f06ae) (w 0x1f43af40458702 0x1141c089dd0192 0x272c7138cce831f 0x32403a807b173e)) (q (w 0xb8c022838113ba 0x1f5c24441c38b4e 0x10dc18882b503a2 0x2b341a889cb1c4e) (w 0x1ec4188e5f173e 0x70c4f782e300ea 0xe044ee80c90d7a 0x27f41da818f008a))) (q (q (w 0x9946c240c986ae 0x27dc4db85dd0c86 0x1141ab89fd077a 0x1a844f8818f10da) (w 0x1d7c1c089dd13f2 0xe044ee80c913f6 0x25dc3528e5e808b 0x1161c089dd008a)) (q (w 0x3261458dc7050d 0x21a0c7c48d121d 0x1d403d827d071a 0x2ee45de86168387) (w 0x1d540f641cb85da 0x30ba0f6c38b06fa 0x632131c3b70c9e 0x21a0c6c5df0486)))) (q (q (q (w 0x26004800f0026 0x2dca007c53b0a56 0x165c12b40138ace 0x366212bc6710cee) (w 0x167a132c35b0452 0x22135c5290ac6 0xabc004427d893e 0xb2e5e98008856b)) (q (w 0x465e980110569 0xb8e006856f0011 0xfa176c2170481 0x1f9201fc07500f6) (w 0x274562430386a6 0x27602680bd0112 0x27425384a11589 0xd5e17d849a867f))) (q (q (w 0xfa024c1fd0091 0xcda093c163024e 0x16fc60e845b0ba2 0xe061af82290b7a) (w 0x198c33082e1188d 0x10de0fd8cf4878b 0x6fa116c39d0459 0xc1ed41bf85ee)) (q (w 0x146c0d44237846e 0xada0d4c6cf0d9a 0xc441c7439d81a2 0x19041d58d7e88a7) (w 0x116e1c2874a88ab 0x1ce0398079085d 0x30a03cc52f0011 0x106a217c22906b6))))) (q (q (q (q (w 0x41a02cc47d00b2 0x3ec00c41078112 0x3ee07e87c48033 0x37e211cc35b0471) (w 0x128c050877d0aee 0x50600381f10282 0x7c65da83c31539 0x10a1e1c6a318a5)) (q (w 0x1a8c1e189d71ab2 0xf0e35889828087 0x281434d841b9106 0x11d62b983fb08c7) (w 0xd6c23bc2131b31 0x1a6c5568a05151e 0x260c30488830f3a 0x3440f283830d62))) (q (q (w 0x231c3548a2d098e 0x121e3548a2c88ff 0x102430483b512a1 0xe0c35884df1306) (w 0xe0c3568a1108ea 0x35a4474813b03ca 0x350c26384c501a2 0x231c23f8a25090e)) (q (w 0x11644e1413b93ae 0x11fc51286ad08eb 0x231c28989d70276 0x220a021c0430a0e) (w 0x4ee1c189530cfa 0xe0c30480d91105 0x10e351804281b3 0x231c23fc3e71141)))) (q (q (q (w 0x444605448993ae 0x122662284888917 0x28ac28c85110a0e 0x122a021c6a30086) (w 0xd5435d448b8622 0x125616c884c891b 0x144428c86a30911 0x90c57644898a0e)) (q (w 0x1ac405389828937 0xe0c0f286a9145a 0x28445158d59118e 0x122402189d70d5a) (w 0x1a8c6298c451142 0x29e35289728087 0x261a244c6a512f1 0x99c4f844a98d3e))) (q (q (w 0x1a5c1c28ba084cf 0x29043ae83ea895f 0x113429244b5876a 0x130666583d6896f) (w 0x128625084a70011 0x39a42a483b911a9 0x1ccc04344c985ee 0x134e31a8d1689a3)) (q (w 0x1356462818d1161 0x200438281a10021 0x6341e140119842 0x1304226814289b7) (w 0x23a40d383b90f1e 0xe1445089a71436 0x1ab450841438d7a 0x2e44299875089bb)))))) (q (q (q (q (q (w 0x316c277c1d1034e 0xed43cd8a5310ee 0x28443588983096a 0x28943e086ad08b2) (w 0x1aa4008836f145a 0x60c50d85070d92 0x27e44eb89c31142 0x22d21b7c6a30086)) (q (w 0x1864252849f0cf2 0x275c0c181430ad6 0xdbc515804313f2 0xb641e141438d46) (w 0x313443b892d0f3a 0x1af40a18a250e12 0x275c45085070dca 0x28ac1c2804313f2))) (q (q (w 0x1a8c24386a306de 0x21a0a1c6a30a46 0x7fc730833f010a 0x224004433f80e6) (w 0x7fc689833f017e 0x29e472741ff80e6 0x66c5708a2b1812 0x125c0e483ab01a2)) (q (w 0x260c071847d00b2 0x289417d86b10d5a 0x2443b84a50a42 0x166c5cc81011a26) (w 0x7f42b58ac10262 0x1674252816e80b3 0xada0cdc70510d2 0x2ec0aa80ad0522)))) (q (q (q (w 0x2b6044842d009a 0xb84183839d095d 0x13405686528177 0x28ac47480890176) (w 0x21dc0ed84c0815b 0xee41f280ad0177 0x28b422384a50d7a 0x152c2b3856902de)) (q (w 0x28ac1c2805911d2 0xa32056c1fd0336 0x1e6c4c18a410e6e 0x21dc1dc85950d62) (w 0x166c37f84ab145a 0x16447480ad0b3a 0x7f40cd8a2b0cba 0x2ec03e8106815b))) (q (q (w 0x5bc51686bd0772 0x23a40fe854b0ad2 0x157414f40bb870a 0x1cbc59584c1008e) (w 0x260c188888315da 0x1af41dc81db0d62 0x1bfc2558a2d10ee 0x2b405d859d0b36)) (q (w 0x1a740cd8a2b070a 0x7f44d383e713ae 0x27e40a1805911d2 0x11e35185070086) (w 0xee42a584bb1c15 0x1a7402c8a2d11d2 0x31343848d5913ae 0x10c4fc85690a0e))))) (q (q (q (q (w 0x11c51282f70286 0xa1402640bb8d46 0x6042fc82950532 0xddc0d681af0196) (w 0x50c02c81fd0176 0x158468980470a0e 0x10c4fc816f0112 0x169442e404d8d46)) (q (w 0xf1425886c3102e 0x2c6c426882305d6 0x190c6f183df096a 0xde44e18a1108b2) (w 0x382c71183110ba6 0xb8413f827300aa 0x2e416980d11306 0x5840ad8303017e))) (q (q (w 0x275c34e804d00fa 0x1c2416a86c91ab2 0x286c6268d130112 0x152c0fe8183134e) (w 0xee422085610ace 0x28942b48a2d11d2 0x5bc22383e5008e 0x10c4fc850700b2)) (q (w 0x1372026c6a30286 0x152c5fb80b98c86 0x76c2b48a2d0772 0x27e40a1805911d2) (w 0x21dc17d85070086 0x1a8c0238a25009a 0x260c0c684dc809b 0x1a8c0238a250d62)))) (q (q (q (w 0x2eea05dc6a3090e 0x190c25a8199016e 0x116426f85b700aa 0x1ab41f280871422) (w 0x88a02ac983144a 0x84c3ad80510b4e 0x2ab41b68b0d0ee6 0x2c14160878905e6)) (q (w 0x4341bb83a31b46 0x5c079802f12d6 0x5d40b2898300aa 0x1f44e18c010606) (w 0x286c5ab8d13094e 0x1a742cd8485144a 0x1b943848d5913ae 0x5e00381fd0b3a))) (q (q (w 0x199427c855d096d 0x20a426e86431bc6 0xf6c3cd87a114ae 0x5c43b81db05f6) (w 0x1b941dc87090d92 0x23a40c189a71436 0x16740238a2500b2 0x141c026859b090a)) (q (w 0x10c4fc81fd0176 0x1a8c24386a30286 0xee46a48bfc808f 0x15a42b58a2d11d2) (w 0x35c01483830a96 0xf0a026c8c71142 0x22028ca1b003a 0x1c140e689090026))))))) (q (q (q (q (q (q (w 0x231c01480508027 0x121c351804700a3 0x11c02680131456 0x141c351804313f2) (w 0x2844321813a809b 0xa435886ad1306 0x15646388a101ae 0x1a8c0268a25008e)) (q (w 0x5ba026c6a3090e 0x375205bc01309a6 0x118a05dc10d026e 0xa6a065cba91c4a) (w 0x1a743a340d78402 0x152c1c180cb13ae 0xee40eb85610ace 0x275a065c56b11d2))) (q (q (w 0x3ce06880e11842 0x744170809110ed 0x208c1eb83d515d6 0x12d423e86430f36) (w 0x137c5088475076a 0x4d402986ad1306 0x2b243588d871386 0x32c512838313ae)) (q (w 0x24646380b701e6 0x38a083c3830835 0x1ac435685b70216 0x7440f1859b10ee) (w 0x1a7405d84df020e 0x3cc06580910972 0x13402388c70a0e 0x2ee02186a313f2)))) (q (q (q (w 0x318c376847101c9 0x1e6c3a68a57036e 0x244c06980df030a 0x23a40eb83b90e8e) (w 0x10c4fc854b0ad6 0x1340a283831436 0x2ec515851f0d2e 0x1363518047118e)) (q (w 0x78c2cd84ab10ed 0x1ac44c1801d03a2 0x27e450d8507009a 0x231c05d8a2b0086) (w 0x10ca026c6a3008e 0x15ac0b788e90772 0x28944e183830a96 0x260c0e8801c8197))) (q (q (w 0x1c2406586b10b3a 0x1b9405d8a2b009a 0x11c4638a1b0a0e 0x121c02186a313f2) (w 0x190c11a40438d46 0x15842b383f6808f 0x2ee2ae8a9c809b 0xf92065c64b05f1)) (q (w 0x33940c940e580f6 0x1a5c56d817c81e7 0x150c2988008820f 0xe1434b8cd28217) (w 0x4ee00382a0826f 0x2ad20a1c0071611 0x1c64e4175800e 0x6060038caa82fb))))) (q (q (q (q (w 0xc020c2c0070b69 0x1c0894193800e 0x1e00382568227 0x1565128055090d) (w 0xf5c2428c7f1469 0x294c43b84ef0e72 0x190c25a879b1046 0x1ab41da8a1108b2)) (q (w 0x13451686b11306 0x289445089d70d52 0x15429187f30a7e 0x28d444141999386) (w 0xf0c3f98c2101a2 0x340c70a8619034e 0x1a6c3f98d871752 0x270c4508491140a))) (q (q (w 0x666243819900aa 0x260c3548bb3020d 0x10c26386b101a2 0x12443f98539070a) (w 0x1540cc81ad9456 0x4a02ac9c31142 0x12440ccc537009a 0x1544e188a10fe6)) (q (w 0x28ac0288486836f 0x275a0dbc1b700a3 0x148c02887f30fa2 0x3532028c055036e) (w 0x1fcc0d681b78a7e 0x14402a89c31142 0x22840088490835b 0x51c09b40118fe6)))) (q (q (q (w 0x1ac44c18c091b46 0x305c42387910f0a 0x228402186a9145a 0x1a6c0088a2b070a) (w 0x15402881ad140a 0x3ac01f40119386 0x12d43cd860880a3 0x116450883c30706)) (q (w 0x6b627689d680ab 0x270c4638055090d 0x15635689f9144a 0x184c4eb85370121) (w 0x1e5425a8a2b0ef6 0x4402a8a25118e 0x270c22c8a11090e 0x15635683c3144a))) (q (q (w 0xc7a111c7b70ee5 0x18243ce8aad08ee 0x37c00042358706 0x8d2000c31101a6) (w 0x418a8a0506b6 0x91c1228a41155a 0x1824576879b0f3a 0x1aa45168d69076a)) (q (w 0x5144d38a1b099e 0xc441c180550022 0x121a11ac8c703ca 0x95e0f28a1b003a) (w 0x1aa411a849b1459 0xc441c182571456 0x28b211ac8c703ca 0x4435485370122)))))) (q (q (q (q (q (w 0x460440918972 0x211c12387910f0a 0x7460b8adf03ae 0x1a5c1888383076a) (w 0x244000ca2b090e 0x269c50d8043099e 0x2464638011028a 0x7dc43b81d511d1)) (q (w 0x11942b38bd30806 0x10c38280b71bc2 0xe0c02a89a71436 0x34140008011118e) (w 0x1dec3c18a410e52 0x2444eb80e10c26 0x269c50d8043099e 0x27e418888c7028a))) (q (q (w 0xf0c0088a11046a 0x39c01f40018d5a 0x2aa02ac16102ba 0xfc03a857302da) (w 0x1ac40ad85430b6e 0x23a40f7813108fe 0x356407b8a2b1c12 0x6b40008011028a)) (q (w 0x26341e140919386 0x40088d591456 0x28b404881ad1422 0x2464fc86a91386) (w 0x2ae08e81190e29 0x1fc42a68d0f03e1 0x1e6c3d1864d14ae 0x77417a85951246)))) (q (q (q (w 0x5d205bc3b90aa6 0x2fc1e282fd0c36 0x31340b7858f0112 0x2bac43b807d002e) (w 0x12d451588230a7e 0x1ac44c186430f2a 0x4008809103fa 0x270c5088a250bba)) (q (w 0x56c07485f8802f 0x7f402c81311712 0x121a02cc0110002 0x1fac01f4017802e) (w 0x15ac560805908fa 0x24400081fd0262 0x2b5c60440598022 0x2e240cd8a2b070a))) (q (q (w 0x3442fc869d1b66 0x10c2fb815b13ae 0x386008800103fa 0x382073c53f0335) (w 0x21dc03e809f07ca 0x260c021813703b6 0x7f40738a2b0d62 0x23a424380010022)) (q (w 0x5e048801700b2 0x289450884db1459 0x305202cc6a9002e 0xeac12f83d50282) (w 0x17e409883c702ba 0x1e945c48567082e 0x10c1c28c17108e 0x5c05686a9145a))))) (q (q (q (q (w 0x1640738a2b0d2e 0x4048801103fa 0xee439b83c2813f 0x211c3c8809f11d2) (w 0xe1434b8a2d182e 0x1640738a2b0d52 0x7f45088043002e 0x600880010122)) (q (w 0x2008c5530059 0x20ba000c6a30d5a 0xed408382d9028e 0xe1418886bd026e) (w 0x190c1f78a60802f 0x273a016c61d1606 0xf04008404389e2 0x2f44478874e8023))) (q (q (w 0x116c10440599582 0x162048c3b5070a 0x10f41ed405983ee 0x2b61c18608813f) (w 0xa2a048c6970121 0x2bfa070c28304ba 0x284a073c3a50d0a 0x11146cd4107851a)) (q (w 0x156404041198892 0x46208ec6bd081e 0x44214119889a 0x2d540d241379142) (w 0xbec0ff88768283 0xf720a3ca2505c2 0x90c073416d8e56 0x39e188840d0bc2)))) (q (q (q (w 0x5d62bf80011119 0x1af46e685850981 0x8da0d2c697070a 0x6b635e82f71996) (w 0x26c00cc0eb0031 0x7c603b8e0e83ab 0x58a0ffc4a31a19 0x46a104cd270032)) (q (w 0x8d61c283dd15de 0x7d40ad81d50179 0x344c2564257825e 0x14dc2d1820511ae) (w 0x79c2508bcc84bb 0xa4c0f1818b10ee 0x3412e8a2b003a 0x23a40fb8a251436))) (q (q (w 0x44f488c70166 0x4dc0ba89f9076a 0x9ce01e870883cf 0x270c27189d703ce) (w 0x79e516800113d2 0x37c11a427f9306 0xbec1d58b2712da 0x11946dd869703c6)) (q (w 0x22d42838a2b10ee 0x1674565825d1a26 0x286c4d3800d08f2 0x7dc1c18a250622) (w 0x275c05988e90ae2 0x44f489c309c6 0x97609b817513f2 0x21dc04d86ef039d)))))))) (q (q (q (q (q (w 0x3024556879d074e 0x260c0ad80d10032 0x7dc2b886f91456 0x5d44fc883f19e2) (w 0x55426341cf826e 0x33c20aac137039e 0x1c8a141c15b1ae2 0x25b43ce823501be)) (q (w 0x21dc0f182fb074e 0x29400c828300fa 0x554283896108ca 0xe0c5128a1b134e) (w 0x275c05988e903ee 0x4dc4f489c309c6 0x97437c8a2b0d2e 0x9fc4c18001118e))) (q (q (w 0x204a0aac17513f2 0x211c334871b141a 0x1e0c3c28825018e 0x64604823f0076) (w 0x594263869701a2 0x166c24284a10a0a 0x88410f857103ee 0xee188861d0642)) (q (w 0x34c1d687a903d1 0xb8460483d50cc6 0x1e943c887851052 0x2844238845017a) (w 0x25842c981c108ca 0x88403e803b0a0e 0x304c1908877043e 0x269c5028d730c3a)))) (q (q (q (w 0xe0c51283111436 0x4dc05988e903ee 0x27a44e184e313ae 0x231c12e86f91456) (w 0x27e413f89830002 0x1f6401f403b82ea 0x7dc41f81cf19e2 0x31e09b817513f2)) (q (w 0xa0c0ae807b19e1 0x31c4b080a50032 0x275c12e803b02aa 0x7dc51289c309c6) (w 0x260c46380b311d2 0x27e409b800113d2 0x342a01dc27f02ea 0x31e00685a3040a))) (q (q (w 0x230c01f8cf10bed 0x31c38480051556 0x14e40fe89830002 0x5d44fc803b07e6) (w 0x2e145154155826e 0x156c3c8803d10aa 0x28b40aa88e91972 0x556000898313d2)) (q (w 0x21dc5028d73172d 0xfc68983850506 0x1be402b859b1456 0x28942ba8d9d0ae2) (w 0x27e429c89c303fa 0x15e09b80f702ea 0x16742d1845119f9 0xdfc3b781468383))))) (q (q (q (w 0x70437c8a2b1c9e 0x32e41d98a410f36 0x3dc0aa805711d2 0x260c4f4853907e6) (w 0x27e401d81fd0002 0xee4e1813702ea 0xec02bc4e313ad 0xee00089e91386)) (q (w 0x1f448d81d50b6d 0x372a0a3c1f70612 0x1bfc57c82af001a 0x25842cd415583ee) (w 0x246c0a381c50142 0x21dc255830900fa 0x554516801d03c6 0x286c0fb84431456))) (q (q (w 0x5d44fc803b1306 0x2cc4744147826e 0x260c00089e9028e 0x1b4c6e5859a828f) (w 0x7f41fe803116aa 0xc607b83f30a72 0x33c42fb837f007d 0x4dc0ba89f90062)) (q (w 0x28b437f81c08063 0x32e43c888551862 0x38ac515803111d2 0x231c0fe853907e6) (w 0x4dc00089e9028e 0xec4c1817513f2 0x44f489c300ae 0x63)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1761333),(1,12281348129),(2,9335079445721493610551),(3,5192910949640875522083311016607930),(4,14631420108),(6,9445746396066267529375),(7,139103322218702),(8,314466089824173472353328816150),(9,9335137992517187502295),(10,1139543211977056444),(11,64379985930474260426825753),(12,117108257235078),(13,38388006967746293205024828),(14,38388006936194704312893469),(15,7261984144513478249273217291558953),(17,128450877253388956818538501),(18,139104932773974),(19,14295310469),(20,136349912072225),(21,38387564200829983886983176),(22,2576175539736601690325922993635401),(23,707149264204210309),(24,136351656091688),(25,38387453524891682654838822),(26,4685968447862754172966),(28,26125523834744543262775689672621798926481331822614),(30,139104864624713),(31,689131016530862120),(32,14362550358),(33,1035944469373460505),(34,1835104),(35,314473646385435442613838282814),(36,8301863581822665949236),(37,262464748901864310168371920935),(38,8449622218285445210325),(39,9335174021311655804956),(40,7859002108066067292200),(41,122060220211335),(42,55616491367525793296457768),(43,136353669636169),(44,77379738971039950930436249),(45,122060220457095),(46,59847953106111429574983815),(49,89464348029139843910148101),(50,626470505961023880916586102839),(51,83572547723273),(52,136349105725449),(55,16979255381),(57,1080944184649654312),(58,84121834545192),(60,1139532216055480524),(61,84121834528808),(62,84122371432488),(63,648593671881523241),(64,38387896287281850947977286),(65,74961702540072292561895473),(67,9798992004),(70,38387564200851427920633894),(71,4686036006804967432262),(72,4686035995256873721897),(74,389300641935232441916208542080267184160785),(75,708140088780875086135868735505),(76,628946386297930151885222052014),(78,4868318109604165922084120947654791),(79,4361089485184458960587253675851808),(82,8301967165713808564359),(83,136903425425462),(84,14228324449),(85,14647012062339440762884),(86,11806488217656794456093),(89,391843407708020765),(91,172881056756109266926182776045955352616977),(92,1117010913611620463),(93,21103644603739337658778825546034151455),(97,8560081975006121230376),(98,4686035992508430024735),(99,633900261816956549955713237151),(100,574473698252265853157117050920),(101,21104030014093996422269803700605632556),(102,13577312604388730675217),(106,963870386418819095),(107,8301863579623441440808),(108,314466089897847857557971116052),(109,14362091606),(110,314470926191660845252716396576),(112,574473698252265859756737200168),(113,126457864577158),(114,9150553418602596343848),(115,2576121063724821755387402550419497),(116,118211392823431),(118,136354408931537),(119,1080981019094589574),(120,117107988783156),(121,32702359277124525600797663009032324197346728927276),(122,86321931657268),(124,6936804518167793008680),(125,117111746928692),(126,117108257234996),(127,117657945415704),(128,123709756268701),(129,117108525670452),(130,117107988668468),(131,623991297720436953685980258345),(132,136349105791005),(133,121510330744989),(135,1396149973036507155),(137,626470506219318860588716105780),(138,3456759802610970293228846808983953707041439748),(140,287236245327364463160044789837),(141,34712057837009096456689305059443095843228386426884),(142,38388006967746293205229647),(143,314468205850073573737623715848),(145,11437373169107428777991),(147,455610297356558275535551504424),(150,7859141738347757772936),(153,1153058408099946548),(155,16644243509),(156,13208377720165559361615),(157,12483674284),(158,8302030241950000717958),(160,74961702841846459052318865),(161,139100905914420),(164,108505778278833888451305481),(166,138555177050236),(167,549710364511162460422177718324),(170,77078171670984389375025305),(171,314474553079768621790184005663),(172,1013430876330254481),(181,876646),(182,34156139369251541187166240),(183,1117016417613045964),(184,1135037413527888044),(186,16643792949),(188,86871082541081),(189,1491011),(190,1153060607928680605),(191,1121520012541624372),(192,1153060607593136285),(194,1153060607593136180),(195,2576175538829464527169595507990557),(196,628940642055373859503874424974),(198,4685981958108659228713),(199,20605326116852563699248948854506668076),(200,13208377720165357707305),(201,132503634845841),(202,314471832996706020120186093616),(203,13577312605488242360361),(204,9335137994716412043477),(205,76473708761177075257893024),(206,75263491408231120134873201),(210,314474552489441283483629969461),(211,136350046289953),(212,517249969382001811363074206090262185623596),(214,55313042283376089105940521),(218,38387453520386983515840553),(219,1139543212245655709),(221,13134568225872584286281),(222,38387896273771601955577897),(223,11806425144171327381529),(224,77380661411830276464091296),(225,8597011484801921089576),(227,38387896246749454301323311),(229,122112945239815046927032358),(230,1139543211977195725),(240,765081100343942785382335553577),(243,9372063014103904870453),(244,33551454981412405790564396),(246,20771337607260222950027690909901193232),(248,1116976830026489993),(255,4888573283318027548572236979077265),(258,1153045214430617760),(259,4686022485557838610463),(260,64382089016961490490630280),(261,139649050722388),(262,1139547611097506004),(263,77380661375801479444799633),(264,1139542110049198132),(266,89464532510094128935411720),(269,1032508491542867359161358131241),(273,1553800149451784236),(274,943345372953688209717109497897),(275,90718635196456),(276,125905154768936),(277,314474553079813667132507963450),(278,1031419432960950324),(279,125905155432500),(280,774709854475821097),(281,4685981958111276490793),(282,11419241678046407489865993677816843468706047852548),(283,96720817640513391661809705),(284,72846377589229610902921256),(288,767554863178799545422083964932),(292,111232981829720296198225965),(293,14093884489945752133694),(294,139104865665097),(295,689131016531509288),(296,96218475716648),(297,127005338427432),(298,100616522227752),(299,527425327630493009757667991688),(300,11806488226453222842385),(301,1035927981061619753),(302,77380661411838511727157277),(303,1116994424627699753),(304,38388006967746293205286953),(305,1720444885033345071),(306,1139543212244238376),(307,1139537160098857056),(308,131406069620886),(309,77380661308244186030014624),(311,257513593355233567821487407121),(312,3210003715043230998553),(313,9482770504547610320969),(314,13245334270803194994789),(315,38388006967745192753856543),(316,69517404073944176476626992),(317,128104984256552),(318,1085491219885859020),(320,6789194543930004275240),(323,8560118003803140194344),(324,8560118009300832550952),(327,1711436586065502237),(331,4611965271844411719712),(334,9482765981703107452980),(337,7464808182514804135206361469042733),(338,34894767854671820327086543111449218076512329515052),(339,2211045120312826832450082897870897),(341,66497856775238581174181940),(343,9445818456958840709280),(344,1153060609002799317),(345,9445818456959310045329),(346,77380144799409572406739104),(348,87421443301508),(349,117108257136773),(351,130302598029444),(353,124826276857169123924754470),(354,4259615214973147842881896816383645245340237868),(355,14093884489946423287870),(357,77380144799409572540940448),(358,16711139430),(359,38388006967741342650982417),(360,14362796118),(363,1031441426414805140),(364,126038375570817519389696053),(365,572004987136368669),(366,31434764813860839572635665),(369,77379554494589265062920351),(370,1144053407936053374),(371,4686035992507154948113),(374,6287809450948010921296975135686660),(375,136901614051368),(382,97318524297256),(383,132503030849576),(386,279805581411854907006263754777),(388,132503030603816),(389,7859141725703172726934),(390,1117024664621465641),(391,279807395833728110513388732462),(393,9335079445721493717047),(396,959367336950964276),(397,16980295766),(398,108203546837467422681391177),(402,1153058409375014952),(403,116554071703577),(404,314473646274736963220564008998),(405,103916265185332),(406,103914923008052),(407,103366442385460),(408,103366442254388),(409,101166076821556),(410,103365100077108),(411,846777896022474804),(413,4561022405703231608063906567169634357429641245),(414,9335137996365679403184),(417,31133566489225747199598633),(419,9187491975733852708988),(420,136905372803112),(422,101717106917416),(423,101717107744820),(424,136904835899432),(425,101717107744808),(426,136901614297128),(427,13577312605488242499601),(428,14362001493),(429,132506789388328),(430,136901614051380),(431,128108608659496),(432,833265996822650921),(433,959370087005102132),(434,1116994424628510761),(436,136901613223976),(437,9408960997608440193181),(438,15385156547615750807578),(440,1135028614817218715),(441,4685981958111746252841),(442,1121528813467148328),(448,623994323872435739228702670888),(454,828752501658509364),(455,11363757328498919055401),(457,139654687866905),(458,2287643992258695634966),(459,554652754017426409053639311400),(460,139100906020916),(461,131951059804241),(463,1139536611417161780),(464,139100905775156),(466,257522661627091298389806456873),(467,1441220607818833937),(468,38388006967745190941876272),(477,846777895284269108),(478,1139547611096883240),(479,7859141721854412103720),(481,16644759606),(484,628940642055360348704992313486),(485,139650796011678),(486,139650795937950),(487,314474553079809160784839688240),(488,1139528367697477686),(492,8560117987302747471911),(496,1121528813736173752),(497,17614360255194815450199064448174727207),(498,1117010915356762244),(499,120960574529689),(500,4686022494354065981472),(501,1022603457747123634779745738814),(505,1013427027301343385),(508,114856106887287382635020348),(510,1013427027905290373),(512,1031441422924947508),(513,9445818456959444263057),(514,38388006882155357545037856),(515,125358554259588),(517,13208377720165357969481),(521,314474552489432272435614580767),(524,126458200178887),(526,126458200121478),(529,128107400175764),(531,1657456611449176161),(532,1720444884832075831),(535,72846230033291969760231464),(536,15053020595190753755202),(538,614073271513988318779958927401),(539,66498484090637877402304657),(540,1031425480006344756),(541,20771337607270500553677534112361201693),(543,1032506373524700886170258415676),(547,8301958157964865118341),(549,3969690555134157295794631275832246199942234148),(551,8117504253867792105581),(553,11363757329598632009769),(554,9445881507349999247423),(555,37782916638933248909770774),(556,1117019159009239113),(559,954863182399586329),(560,124826276857169123924820030),(564,13577312602189103489072),(565,13577312604388730724400),(566,314474553079777618541930684441),(569,999917328803684502),(573,86871888371745),(574,15436669071),(576,7674561691126296838279),(579,16644759678),(580,136904499298358),(581,2213857015963857444889),(582,1153058409375260712),(583,2576145825548438628967520579952672),(584,136353669521433),(586,115762506104093171404693557),(587,8191322730618124664967),(592,123709689569425),(596,136901412503606),(601,136353669636121),(606,2150173130585465956269840052797468),(607,9445872500154771439775),(608,4686022485557973057568),(612,450657931555789204720649207849),(613,68916889244796380622594100),(616,6789122479187261702276),(618,594266230737731162357490851868),(622,16644759654),(637,63473212974265539158703144723340951583),(638,126035018123768025208995866),(639,314474552710793190325012996128),(644,20771337609745775615891122542405337132),(651,999917328601890950),(657,16644243541),(659,16644833305),(665,1139531116677685405),(687,1026937823297568820),(697,1117015317564457119),(701,13208364209366676987945),(709,8322211925),(714,1441185968370737169),(715,1117020816129425449),(724,11602063193991935350354824634216382410221104119837),(725,38388006981251040142417949),(727,107598678045244540498288645),(728,309521885896220996390659399721),(736,1062975420436095028),(741,562982392705581078),(742,31133566412661803815411720),(744,1135039063399170237),(757,1400652473152299037),(760,1085494519158644788),(765,968376734893375635),(772,11806488217657130016797),(774,9445881516150522241184),(778,208915598762037),(789,77380587588826834210037920),(790,8377402720568368475406257415856166),(799,1135037413527748797),(812,11806479219254102401053),(813,10920940921525658525704),(829,5111761501465224958596606862622853),(851,17114792038),(859,4612172457767900258321),(864,4686036008454570074160),(866,314468205850073569888728915976),(867,6789122479187865673780),(872,1711436585126035516),(874,38388006873147058442993686),(878,107598235323386772274356229),(890,100062068400182),(904,3481897),(905,1769950938648330244),(908,210015244632123),(910,3318039),(911,1842008532686258180),(914,8301863581822666064020),(918,7932928701997742448692),(920,959370087072210996),(922,3481873),(923,11437445230550093045801),(924,8302034749398522765457),(925,11806488217656794357777),(927,93695551328666361425813529),(928,14093884498193834369086),(929,38388006967746293205024816),(934,3383583),(935,1035947775090065607),(937,3547423),(939,309519165997544756919495245870),(940,13577312604388730732585),(946,17046683745),(949,3449129),(950,1441220604396306461),(951,120410818715796),(952,4612235513110284541984),(953,1783483730447679532),(954,14942340130748496445506),(955,1819512527667970077),(956,1842040974185308206),(959,16643792983),(963,2548009),(965,3137847),(968,3547447),(970,4686036006804967055413),(978,3547457),(979,9187302795410767290516),(982,589388335463155137688551321162955620499460),(983,124826276857168573564903465),(984,67),(986,959367886706778164),(991,3318105),(995,126035128867289459990233148),(998,38388006967746293205286972),(1000,1139543212178546901),(1001,887310291930628229),(1002,83569393983512),(1006,126035017979635242799374362),(1008,106393331105648845116801056),(1016,3514721),(1018,13134644792563942072388),(1020,3416421),(1026,3449191),(1027,3481959),(1030,123709353599028),(1034,131948912238677),(1037,131955757547605),(1038,8301863579623105798196),(1043,16644751512),(1044,3481969),(1053,3209981195945246973981),(1056,72543408318599602343493648),(1061,138546787393623),(1065,1080981022584717456),(1076,633901773822875877823273894048),(1093,138552828133500),(1102,7859002094869243732020),(1105,138548666663009),(1108,33854018585804027250196524),(1111,1013430326977044532),(1113,9445746393866841620625),(1114,136354073264332),(1116,314470017652382996545465950230),(1124,1031448024021835924),(1131,14295900365),(1141,16912449632),(1143,15053034108739421585474),(1145,1121513416210718772),(1146,1139528367697231896),(1147,13208422760010325221414),(1152,1396163716932059167),(1153,13208440776058035019846),(1156,1153060607929049303),(1160,38388006967746293205008432),(1162,2064508),(1166,1022570511271587882051303555076),(1167,37783433336941040001228877),(1168,4686035991408582983709),(1172,4237311749177358828784596970818876761342066732),(1173,287233222680611878381157646344),(1175,139104865665236),(1178,421967749342159458715783104809592705564676),(1186,123709353918621),(1191,16644735128),(1193,38387896273747409478328345),(1194,172882219891467661308025218158220500336679),(1196,1441220602986995729),(1197,114859759342613977125863469),(1200,1117016417478811854),(1201,257513593355179524626093154321),(1202,38388006981251041686061085),(1206,4612208498112744235040),(1207,1148541615004549255),(1215,38388006895679899986894865),(1222,38388006922706995309355049),(1223,8301967182756440096913),(1229,124825428261902436262141993),(1230,1139547611097506012),(1233,72542338294853338922098740),(1234,1139547610023633084),(1236,136349240836228),(1238,4649875533854591027643909413584288548213080108),(1239,1396180210076278806),(1240,139650191056927),(1280,14905446623357811671084),(1286,1711436585663037499),(1292,1139527816062410804),(1294,1013398437112299536),(1295,968387732626989209),(1299,14020088513050675093573),(1305,1121486477437599796),(1308,1720444885033271358),(1309,14093884498192558907423),(1311,38386604889072259125649433),(1312,3383607),(1314,3416445),(1315,117661971955737),(1316,14093884496544566927422),(1317,115758484614792717451845673),(1319,1860056471401062422),(1320,1116976829422428209),(1321,11806488226452887248913),(1323,3383679),(1324,3137917),(1325,38388006981251043833643039),(1327,3121521),(1329,8301863582922177691784),(1332,120960574496820),(1333,10920981455022487576612),(1334,11437445226701668032534),(1337,101715093651496),(1341,1720444884831944759),(1343,136903559987286),(1345,2629943),(1346,4685720720192743718944),(1347,833251703238492188),(1350,1441221703438303264),(1352,16711139414),(1354,111225344864159682825822285),(1355,4612077861835095932959),(1356,1116976830227316788),(1357,136897653973017),(1358,262470492037476332793191841836),(1360,628949710696143916159818317878),(1361,108202661339699891323461673),(1363,1032506372676056076587421311017),(1364,945894393560867997995703713862),(1365,139102516387987),(1366,3416373),(1369,9445872508949925167261),(1371,210560637861920),(1375,72846562295392469364818062),(1376,1013428126947205273),(1377,3383655),(1381,9445881507353287975065),(1384,725163654659670032),(1388,3121509),(1391,314474553190408536241461411878),(1393,9187433413538822389784),(1394,1121498015665127448),(1396,1396185707164614694),(1397,13577312605488242302993),(1398,4685743240939793858592),(1400,138551150108828),(1401,108202919607636518030991401),(1403,136903425769556),(1405,14227873879),(1406,14227914836),(1407,38387896201690914952200230),(1409,14020097521898996146268),(1411,9408960997608909955229),(1414,11363716799950899028004),(1416,4686036006801745813524),(1422,1139534415078301748),(1424,1396163717401862163),(1425,11437553330685045162015),(1428,1139536064413335652),(1429,37783433390988081404280864),(1430,4612235516959112167456),(1431,9187564039927376355473),(1432,14020088513050675388461),(1436,1139547611097530552),(1438,100061397041177),(1441,10201342039),(1442,842263300809064500),(1444,117657945514070),(1446,2576128491667288936085707345477676),(1448,1391682107537244198),(1449,79172421296209),(1450,1117016417612955807),(1452,138555176222816),(1453,1720444882952634419),(1455,1396146123605008409),(1456,14295400541),(1459,1711436586065690677),(1470,819738700904308790),(1471,100061397295158),(1472,11806425148020893155345),(1473,55616491349508640773226512),(1474,1720444885033271351),(1475,14093884498192760496183),(1476,1117016417478754461),(1479,2287643989510319243286),(1485,13577366650333441073193),(1489,2576175536713622981926657091674158),(1490,89464347903039054343880729),(1491,1026940576103776404),(1492,139103322153156),(1493,14093884496544566927454),(1495,116554071605273),(1496,1139528367697264668),(1499,131948912320599),(1503,38388006967746293205008422),(1504,38388006967746293204910118),(1506,35062058772539289297477652),(1507,1139547610023633080),(1508,131956428636247),(1509,1067474072261730452),(1511,9445818456959444705440),(1515,1153045214429585441),(1517,828750302635278469),(1520,1153060609002873020),(1521,117111142948916),(1522,2535603292889062655211326757535792),(1523,26296165957179614920155153),(1526,139646433157145),(1528,117658213384217),(1530,1026937269984616473),(1532,314470925933343354736590716945),(1533,9445818464105330507885),(1537,17047486590),(1538,131951059410985),(1540,1387177408398270484),(1543,123151141371929),(1545,4612194980715517157393),(1547,14020097521899197399100),(1548,5866753748655930482821),(1549,16643711001),(1550,1044961021859758229),(1551,314470925933343368481358725158),(1552,139103322153108),(1553,1153045214429700129),(1555,959367886438342789),(1556,38388006850629059836379167),(1558,85767745667097),(1559,1720444885033402430),(1560,1720444885033213983),(1561,1135007172124975158),(1562,1135033560404377661),(1563,138548934672445),(1564,131948912238617),(1565,14093884498192089202719),(1566,1396163716931960863),(1567,11843278096073809510436),(1568,963856090553565245),(1570,16643792921),(1573,1441221703773708313),(1574,77380107905922524633079953),(1577,16643792981),(1580,1441214007192395808),(1582,16644497494),(1584,968361341596360756),(1586,1080980466318368841),(1587,1117018059497611305),(1588,14130777965446639697951),(1589,108202698242201285109932073),(1590,108202698242202934377373737),(1591,1139537163924963430),(1593,940927521831035338323241902109),(1594,139102516387892),(1597,116554742816852),(1598,117653449015321),(1600,16643792950),(1601,16710942774),(1602,85768417239068),(1603,136903559659574),(1605,4686036004052832485408),(1606,14020097521898996146236),(1610,8560320691076481712180),(1611,968358592548855860),(1613,1139511871331835956),(1616,107598678076773038438522948),(1617,2251609938311388875172779078991902),(1618,519972560685190730473846523740230540312606),(1619,108312969494662),(1627,14362132566),(1628,1396163716932083743),(1630,11843278096073809510408),(1631,31434358922440823179313160),(1634,9150553446643297149060),(1635,31133566412661804285370376),(1638,1873566172046401553),(1639,125358620967044),(1641,38388006981251042021662752),(1644,131956831232041),(1645,13577375657532561621039),(1646,6510264345),(1649,8301863596116719902868),(1653,31132127499066211769253910),(1655,21103644603738430964414112925221240876),(1656,1116980129031184516),(1660,72845455265533977341075596),(1662,1148554259522642124),(1664,107599010100150317097787465),(1665,130307430326404),(1668,7674638256168252850309),(1673,1117016417277452433),(1676,1139534415078654100),(1683,828749752879423623),(1684,14093884491596093440062),(1687,828750302635262087),(1695,107598678099293235598630948),(1696,563012082606710825),(1697,14765695109),(1699,77380144848943670346776751),(1706,16643711061),(1708,139102516387993),(1711,716156463525953590),(1716,572010482547023901),(1719,14020097521899197399069),(1721,1117024664284897353),(1722,77379554422519023688474774),(1724,83568722878488),(1729,1441205210763886623),(1731,139103322153093),(1734,1013431426018943123),(1737,16711139400),(1743,1441185969645789209),(1744,1396185707164614678),(1745,1396185707164639254),(1746,123709353599129),(1748,136905304817776),(1749,8892344075504718553248),(1752,72543408318602903630782576),(1753,1013428127551135879),(1754,108203546837467422882717769),(1759,11437553330685045284889),(1761,16644735001),(1762,126036604642849102045700197),(1769,15348154995619142377510),(1772,16710697014),(1781,16710942792),(1785,1139534415614607388),(1786,4685896366076239069216),(1789,1085497268072390820),(1790,9445818456959310487711),(1793,1153060608197370013),(1796,572025878662783007),(1798,38387674687635794682052628),(1807,15033098265),(1813,1139543211977121952),(1818,1153060608130384085),(1821,126450683011097),(1823,9445872508951536083157),(1824,1153060607929000124),(1828,596749970605233053198351302801),(1829,1441221702901375008),(1832,881448370804924729788666781701),(1834,8302034753246813429905),(1835,9371617095063800545304),(1836,1860056470931300383),(1837,124826276857168574034927678),(1839,16644833367),(1841,16644243543),(1844,38388006967746290587762729),(1848,139646433157205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752700 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc67180510259 0x4126403b86a6 0x28b20a3c9c300a3 0x28ac61481c58d56) (w 0x21dc17d8383039f 0x27a4512812d0402 0x27e401d88e903ae 0x4dc018835302ea)) (q (w 0x275c46381470002 0x20c61081ce83ab 0x75c0ea803f01d6 0x44f488c70706) (w 0xec4748a250672 0x5d44fc803113ae 0x4a401f4083826e 0x20c0fe8055025a))) (q (q (w 0xd4c0ba89f913ae 0x270c27181370062 0xa22041c00113d2 0x30a417082810472) (w 0x44f48a2d079a 0x20c09b803106a6 0x9541a586ab11d2 0xec1df815f0032)) (q (w 0x7f4463838303a2 0x27e40188353025a 0x252041c13702ea 0x215428f82f10ea6) (w 0x30c42ad8a5b1852 0x20c08681c50772 0xe0c0a38a2b0d2e 0x8040fe8877118e)))) (q (q (q (w 0x286c4d3812d03a2 0x23a41a9800113d2 0x5d44fc80310076 0x1f7454e4083826e) (w 0xba41788753012e 0x2154426850f0a3e 0x30c452d86bd1852 0xe1434b81db0772)) (q (w 0x5940fe88c7038a 0x3084067815d1456 0x1f4075812910ee 0xec4748083007e) (w 0x44f48a1b134e 0xc41a9817513f2 0x27a44e18057026e 0xc2c4eb40318002))) (q (q (w 0x97c0f384e303fa 0x5d44fc813713d2 0x44c189c30062 0x14e40e083f28077) (w 0x20e12f8030807f 0x7c45568ccd10ed 0x57406880eb1812 0x1be40fb8a631456)) (q (w 0x27a4059825d11d2 0x4dc0ba89f9144a 0x44c1803b0106 0x231c0fe830a8077) (w 0x27e409b80830076 0x44f4805702ea 0x309c678403b9386 0x27a405988e903ee))))) (q (q (q (q (w 0x97c000803b1306 0x4dc0ba89f90062 0xec6d288c68077 0x15c0ba89f9026e) (w 0xee00089c313d2 0x8044748be710ed 0x4dc00089e903ee 0x20e018817513f2)) (q (w 0x6434b8a511c19 0x5840ae8a2b01a2 0x97c1c180831c56 0x27e44c18031118e) (w 0x57204ac13702ea 0x2540fe80f704be 0x4dc0ba89f90062 0x2ab45228c72812b))) (q (q (w 0x368471587891456 0x27e450d88c70106 0x4346d2831102ea 0x27e401d8983012a) (w 0x21da04ac13702ea 0xabc17a8cfd0806 0x44f480831076 0x55447486ff0062)) (q (w 0x20e09b817513f2 0x20c46381fd007d 0x4dc04a8a2d0dfe 0xec4c1817513f2) (w 0x270c00089e900ae 0xfe0288a2a8077 0x7440fb88e9018a 0x27e409b800113d2)))) (q (q (q (w 0x1312028ca2d02ea 0x27e40a38709018e 0x275c1c1805102ea 0x1e9411b40839386) (w 0x305c6ba88470756 0x14dc51587090d2e 0xec041850712c2 0xc417b817513f2)) (q (w 0x275c516838300a2 0xfa028c9c3144a 0xc41dc855b035a 0x27a4516803b1386) (w 0x4bc028403f8002 0xec09b803f11d2 0x9cc0634051944a 0x14e40fe89c313d2))) (q (q (w 0x4dc0ba89f907e6 0xf451540838002 0xfc04188e8807b 0x275c5128051118e) (w 0x27a4271803b0d56 0xf201fc9c30002 0x804474887705ce 0x4dc00089e903ee)) (q (w 0xf60ba89f90062 0x854287851f0549 0x2a9c3b58263182e 0x1e743cf8a57148a) (w 0x78c4ac8c8b0f36 0x1a5c1c886bd05ea 0x138c4eb8e2b1456 0x5d44fc8a1b134e)))))) (q (q (q (q (q (w 0x44f4803f0cba 0x28b4508803d0bc2 0x270c018806b118e 0x86c6e9405190ee) (w 0x19bc11885c3140a 0xafc045845d0476 0x7c4240805d04ae 0x44f480eb0032)) (q (w 0x270c01885e10076 0x12ac0a083fd0566 0x5d44fc8137007e 0x33c0bb819280bb) (w 0x165c0f88cf90132 0x1334464815b08ba 0x5640a0841900ba 0x14425580310002))) (q (q (w 0xfc7158a2b0722 0x270c5168a11007a 0x231c09b817513f2 0x1760eb80c48063) (w 0x295c2418641185d 0x28441e841d0756 0x305c052856f131e 0x4bc018850712c2)) (q (w 0x1a5c1c8805d11d2 0x138c4eb8e2b1456 0x28b401e800113d2 0x14425589c3118e) (w 0x5d44fc803b007e 0x1abc01d4031826e 0x1aac01d40318062 0x14dc49740318062)))) (q (q (q (w 0xabc67e84028077 0xc201ec2010dfe 0x27a402b813707ce 0x15a01fc9c30002) (w 0x44f489c30a72 0x5d44fc8031007e 0xfe0f1801c8063 0x21ac43684e710cd)) (q (w 0x20e5a18b4880a3 0x256022808b8002 0x376204cc3510b79 0x7d40288bf9076a) (w 0xe0c6b4854f11b6 0x139c4dd89c1138e 0x1040228c8503a2 0xc43508001012a))) (q (q (w 0x186c04c8a0880a3 0x427380408133 0x2fe41778b82818f 0x3641da818d01a2) (w 0x153c0f283830062 0x37646b480010082 0x31c4dd89c1138e 0x1a840008041190a)) (q (w 0x14404a80450062 0x822028c0310d3e 0x7d4063c07d05de 0x276c45288ed10f6) (w 0x168c29a82e281b3 0x4a6020889281d7 0x25d45ac879514fd 0x1a84000802513c2))))) (q (q (q (q (w 0x364a096c57f0062 0x25c408b8395076a 0x14409681df09d6 0x1e546c9412d8062) (w 0x4b461c89e6825f 0x1a94018412d8002 0x2f1a096c12d026f 0x1a8444c8c6f05de)) (q (w 0xf5c5eb86608283 0xed4230879b1046 0x1b6c452861b0c86 0x2f1c17788890d3e) (w 0x5042ee87030a6e 0x141a88324828f 0x10340a383d111ea 0x12b20a0c7030282))) (q (q (w 0x168c10288d70942 0x30844728153097e 0x31bc0598537178e 0x4a435088991906) (w 0x51e01887030002 0x208c46a87af11d9 0x186c0b6875903ae 0x152c171896f0db6)) (q (w 0x168c2ce848511ae 0x30841b081530032 0x1c0c1c18537178e 0x1a7c172415985ee) (w 0xf440bbc18d02eb 0x50466c814702b2 0x15fc01886a116b2 0x50600081290706)))) (q (q (q (w 0x1a7c438803f1429 0x23944e781f7018e 0x22644bd80b309c6 0x62063c6a11416) (w 0x357c531815d00ea 0xf620a3c1f7184e 0x218c60f840500fa 0x156c16789b103ae)) (q (w 0xd44177814711aa 0x1b943ca8aa11112 0x31c20686c90706 0x304c04c816c828f) (w 0x82c24c82fb03c6 0xe0c059869f01b2 0x177425c81470952 0x138c4b94099818e))) (q (q (w 0x138c57b40d98f2a 0x31c04c80d981b2 0x2c440c5801c8133 0x1a844bd82cd0122) (w 0x295c5a68aa8803b 0x1e6c31286231586 0x1af417b8c59165a 0x31e73483b7075e)) (q (w 0x3425080eb0b41 0x1dc6af40eb83ee 0x349c00c815d02c6 0x78c43180eb0d6a) (w 0x132444481f7018e 0x1de3d883830f2a 0x62c3ab83ad052d 0x191c3678b670a1e))))))) (q (q (q (q (q (q (w 0x31ac57986850c8a 0x37c3d6880b108e 0x7841c7832301a6 0x1a5c1c183110486) (w 0x7420680770952 0x1a8417b82790f62 0x7406c89ce803b 0x50404c8cd909c6)) (q (w 0x4a402880310d42 0x56200ec001025a 0x26cc5e382ef19b2 0x26ec2bf8b590b16) (w 0x223c09780310d42 0x1a8400e89bb12e2 0x4b409480510062 0x214a00ec1370002))) (q (q (w 0x239c2d1820501d6 0x2f1c61080b302a6 0x1a944ea89810a6e 0x15fc5ac858b0e06) (w 0x17442040778062 0x285c1c18da9007e 0x1ac65e8958807f 0x239c0758875180a)) (q (w 0xfc17782430166 0x1ad466c86a1141e 0x1a84632803f05de 0x227c03b80311382) (w 0x40968129003a 0x1a944c0403f80a2 0x76018801d007e 0x21f201fc4e5139d)))) (q (q (q (w 0x2d640278a8717e2 0x235c4b740778afe 0x13542d1859d1196 0x230435281530032) (w 0x308402787030d42 0x64616887c8033 0x162c5d88df300ee 0x445d857f16b2)) (q (w 0x6600e80510062 0x22c43ca869f1195 0xc435088c10d4a 0x6600e88c50032) (w 0x26ea00ec02513d5 0xbf4061402589ce 0x72027c3510302 0x114018800109d2))) (q (q (w 0x646ac888e80a3 0x1e2c163405180a2 0x190c18883b51b42 0x74273805080ef) (w 0x14600080450062 0x2660f7812700a9 0x7402280511095 0x1e9a028c0010062)) (q (w 0x1a8401240b383de 0x236c07b80b2818f 0x29aa059c88f12e2 0x272a069ca6d0f0e) (w 0x742c5805109d2 0x5d206cc0010062 0x27643508c6f00ee 0x400e858b014e))))) (q (q (q (q (w 0x7bc02a40778062 0x1dc086812111ba 0x23d4053801905de 0x400e858b13b2) (w 0x36405381770062 0x1444ec8c6f1396 0xc400e858b0d42 0xc400e8bc90002)) (q (w 0x68431540518002 0x1cc02740559c82 0x380c4a284ad0b72 0x94436d82050b46) (w 0x1544d2817d0342 0x3bc55587030a7e 0x1a941b0404f9842 0x13c5e3814500ab))) (q (q (w 0xc400c8051029a 0xc400e858b064e 0x3dc02a40778002 0x5345e38c21009e) (w 0xd4400289b2809f 0x1560538703064a 0x275447a80a702ee 0x5341338077009e)) (q (w 0x742c580510afe 0x6401886a10002 0x185452f8426809f 0x1de0a2808a80a3) (w 0x51404140d9808a 0x3dc177809881bf 0x364a04cc88f11b6 0xc427380991c12)))) (q (q (q (w 0x11402781290032 0x24d204cc00101b2 0x46c42387910246 0x34c10c823481d7) (w 0x135c2c180b312da 0x1ec434b85510b02 0x1422069c4e705ee 0x8d41d683b10a2a)) (q (w 0x161407540ef852e 0x3024586821901de 0xc4412181e108a6 0x3ae17b83850d2e) (w 0x31643d187f10fc1 0x2cc0ce81dd0736 0x119406980eb12e2 0x139c4dc82d70012))) (q (q (w 0x31c04580f70ede 0x33641c28d4100a2 0x1ec401880190d42 0x364022804f0252) (w 0x4a2028c0990002 0x1440008045176e 0x5e4245405181b2 0x1bf41b5820f11be)) (q (w 0x44f0879513da 0x14429c80310d42 0x26602783850032 0x236c3ca8b07138d) (w 0x26413884eb1376 0x6402885390d42 0x26602783850062 0x2ce0188001190d)))))) (q (q (q (q (q (w 0x26405984eb1bb1 0x76c54b40998062 0xdac107887f10ae 0x14e43ca88a50dfa) (w 0x2222059c6a11132 0x369405980c78d4a 0xc400080990252 0x266028804f0032)) (q (w 0x3694059cc39113d 0x14404c800113ce 0x138c4dd40198032 0x641ac89c880a3) (w 0x1e5457b40998002 0x1a844e786a512e6 0x34e02780190062 0x3762028c6a100a1))) (q (q (w 0x1443ca80eb89c6 0xc4027809901a6 0x26427180d2809f 0x13e018804f1b26) (w 0x3022021c0431375 0x146188824316a2 0x6404cc81513a9 0x66027800113ce)) (q (w 0x21341eb8c231709 0x5c16c85070f3a 0x1c1c3528975076a 0x6435e807713ba) (w 0x2724018801d070a 0xc40008a7f0002 0x5e00089b509e2 0x1af4027c2d90f11)))) (q (q (q (w 0xac2069c3851b7e 0xc400c814d0a6e 0x5c27580d91366 0x1a7c06989c681b3) (w 0x36400b84eb0062 0x36600b84eb1366 0x7cc0808dfd0569 0x2cf400b40ef8a72)) (q (w 0x641a4848d01b2 0x139400b40d98062 0x162c1c28a3e81ef 0x36607b80d88237) (w 0xc406c87071c3d 0x2206cc0170032 0xabc00682e3179e 0x48e275801681ef))) (q (q (w 0x26da093cdeb0061 0x162c5ac89b3178e 0x4b40698970825b 0x3641b0812300ee) (w 0x1de0188017028a 0x1dc4b8811b1365 0x48c6c980170246 0x15144ce40178062)) (q (w 0x238a03bc0190062 0x22da069c9ef01ee 0x3ba03bc9b900ee 0x1a9400b40d98e0e) (w 0x1af424a40178062 0x271208dcb85070a 0x223a091c88f077a 0x41c50a412d802e))))) (q (q (q (q (w 0x6432e80310d42 0x41c4c689c6820f 0x1c1c71f412f8d92 0x50629b8e35026f) (w 0x5045ac41478e0e 0x11401880190e0e 0x141c61182968283 0x1a5c1da8adf01ce)) (q (w 0x39e12183850622 0x31a0a9c1f701ed 0x54a063c031002e 0xdd444741538e0e) (w 0xc400c8017008a 0x1af40278ae882b3 0x90c1c28311138e 0x13e0ac86c9020e))) (q (q (w 0x29c38380e715ed 0x409486a1139e 0xc400b889106ea 0x4dc002416d8032) (w 0x1e2426b8da2826f 0x1af41c282d90236 0x4a40ac813716b2 0x22242bf88a50002)) (q (w 0x25438386bb06aa 0x5c01880190692 0x2546bc8890812b 0x25600080170252) (w 0xdd402284e70245 0x5c09480190062 0x153c1da81a50002 0x640188375008a)))) (q (q (q (w 0x376400080170252 0xdd402284e70eca 0x4a400c8031012a 0x31a04ac001002e) (w 0x229404a814101ce 0x224409486a11132 0x5c04580450e0e 0x4b400c80310002)) (q (w 0x400b81291af2 0x2b403b89c48117 0x1c44403879b003e 0x1e345208aad0ff2) (w 0x25409387370f12 0x400b812909ce 0x4a200fc765076a 0x1de000801718f6))) (q (q (w 0x4a4273801f1bb1 0xc403b8001002e 0x7c0978dd8803f 0x5c094803109ce) (w 0x273a00fc0950002 0x2d640a083d100ca 0x7c02286a50d42 0xc404580190002)) (q (w 0x1a141fc84c680cb 0x1e241d280d1148a 0x32e41d98bc50c36 0x82c47685fd0b7a) (w 0x10342f080e71412 0x1c1c04a81070686 0xe1434b86c90252 0x22c032816d02a6)))))))) (q (q (q (q (q (q (q (w 0x400b801f008a 0x218a03bc0310032 0x296c17385070566 0x54c03b898711aa) (w 0x19434b838502da 0x1c1c35280950252 0x400b801f008a 0x66018808b0032)) (q (w 0x6400f804f1365 0xc400c8dd900ca 0x24425d80508033 0x6403781070b16) (w 0x25400080170252 0x4a400c84e3138e 0x6200fc001002e 0x400b812901d6))) (q (q (w 0xc434f801f0062 0x5e18d89ea8003 0x1e200cc4a504f9 0x99c460401f8a82) (w 0x162c4d940319426 0x1834004404f936a 0x1bfc0fb800d055e 0x14620a8a1e801b)) (q (w 0x22032c071010d 0x1bfc30682af04d6 0x1c610084ab00df 0xf2203bc00104c9) (w 0x29cc19940799c92 0x407e82290117 0xb8461f8d828123 0x108c43b84a30cea)))) (q (q (q (w 0xdec19a80b70426 0x154c6fa8377070e 0x270c2f082431436 0x49204ac00103ca) (w 0xb845c7811f00c2 0xcd438e84230cea 0x178412183770eee 0x1e6a030c001076a)) (q (w 0x2bb4304868d1336 0x17ec09d82c100c2 0x102407189a90182 0x2544748cc501d2) (w 0x286c26787b103ca 0x28444e185e10486 0xf944c18269073e 0x1aa435188c7145a))) (q (q (w 0x3ec07e81450c62 0x1ab404885071ab2 0x42008a69003e 0xbdc1da809e80c3) (w 0x7944c18061144a 0x2c744fc8d59118e 0x284404889c30bc2 0xf943548a2d0d5a)) (q (w 0x1ac400086a30802 0x1c040994061922a 0x139c00089c3012b 0x2560008094813f) (w 0x139c4e082331375 0x1a9437a40ad8a9e 0x1dfc35080ad016f 0x33c204fc091013e))))) (q (q (q (q (w 0x1dfc02040ad8b82 0x82c14e83368183 0x3041ae81330d3e 0x10407e84b9013e) (w 0x3084022409f8002 0x18400080fd013e 0x4341f54061922a 0x1b842618334813f)) (q (w 0x18445140c18002 0x2282063ca2b16b2 0x3a603080e78d46 0x41e35180eb988a) (w 0x16cc06182e101b9 0x30e00082290c36 0xf5c45c809f0f35 0x190c06180c106ee))) (q (q (w 0xed43568a1108b2 0x16c5128a2d03be 0x26a402688c700a6 0x2ea40cc86a901e2) (w 0x30846c38537101a 0x270c4c1810713f2 0x8a435880e90d46 0x19d2026c001018e)) (q (w 0xc1450840538326 0x289451683b50d5a 0x66435480291306 0x3ac4fc880d0d62) (w 0x13406380611386 0x136351800101d2 0x16e0268061104d 0x269204fc4e70089)))) (q (q (q (w 0x46108bc70656 0x1843ea801c8183 0x31c02d80c1008a 0x13400e8e1f009a) (w 0x136063805b0182 0x8a445080fd0115 0x7c443b405b8002 0x13fc0ad80cf03d6)) (q (w 0xcd41bb81a3033e 0x444e8a6901fa 0xe2c0f284fe80c3 0x19c407684728117) (w 0x42c03084230b72 0xca4320808b118e 0x1ab450882430bc2 0x3f435e89c307ca))) (q (q (w 0x10045f18a69076a 0x186000804d113a 0x1374060c6430379 0x1844e18a250bd2) (w 0x16c020804d0d7a 0x1b24372857f0e16 0x1e44744061809a 0x7440f181d710ee)) (q (w 0x11f4512838b09fe 0x178406088c70e9e 0x284440688af09be 0x270c4fc816f07ca) (w 0x3ec20085070d5a 0x1af4372833914d2 0x16c0208001009a 0x284084406180c2)))))) (q (q (q (q (q (w 0x10742838abf09fe 0x7dc5aa80a50b36 0x231c1c5805d11d2 0x28440de86411b4a) (w 0x2424f84cf0d7a 0x37ea03cc001115e 0x9bc35b82130c36 0x30e1c581e305ea)) (q (w 0x39241e4866d0159 0x30c43b80a103fe 0x2d542d0859b0a0e 0xe2c02e88e903ee) (w 0x1e42f88da5118e 0xed402686e50672 0x22bc004849f1386 0x1dfc02280fd1192))) (q (q (w 0x170403f40798002 0x1adc086861b02b6 0x2bc0f182f50daa 0x4026838b01fa) (w 0x19b40568188815f 0x2bc43b80a103fe 0x2942d0859b0a0e 0x17447481f716aa)) (q (w 0x17c46d288c70716 0x127c03c85e11422 0x243728339009a 0x11407e88c9115e) (w 0x1e600089c30efe 0x2b60fe85390409 0x141c68980af10ed 0x2d5405282050b42)))) (q (q (q (w 0xe2c02e88e903ee 0x1e438480ad118e 0x2402686e50d92 0x11407e88c9115e) (w 0x16c03080010efe 0xffc33d405b9142 0x1e6354812880c3 0x1ce45128659118d)) (q (w 0x165443b803d1a26 0x1a9a01ec001115e 0x1e6c5208c3d0486 0x28b467e83b3007a) (w 0x3f40268e5f1192 0x2904316403d8002 0xe9c0358cbc815b 0x182057c2f70bd2))) (q (q (w 0x263c6788151045e 0x28456584830de2 0x2bc43b8d131346 0x1714121830d083a) (w 0x2d544e1804d0d92 0x2944638155144a 0x3f446488b51b4a 0x397c3538001115e)) (q (w 0x1e4267803d11d2 0x228402d8091145a 0xd0411e8a00807b 0x311401e405b868a) (w 0x17ac5af406193f2 0x1a4184842e8123 0x1b42034c00100be 0x4442de861b0876))))) (q (q (q (q (w 0x15fc19c817b009a 0xaa41568022814b 0x1c7c03483ed01a2 0x91c26284c7058a) (w 0x143c28f88ef0476 0x1b5422b83450a0e 0x295c522810f014a 0x1e6c3ce87a11482)) (q (w 0xf5c260864d0c9e 0x169c35e83b512a6 0x8a41ad8a1b02f6 0xe2c01e81450052) (w 0x2034463804d0672 0x28943568a1100c2 0x27a4243800113d2 0x1af405c89528047))) (q (q (w 0x231c026838b007a 0x1842438001101a 0xf460d802313d2 0x186000880c8047) (w 0x401e880d0a4d 0xa9c5954069918e 0xc5c237851f09f2 0x13fc6fa8cbf0d06)) (q (w 0x77c1da8aed037a 0x90c19c817b0716 0x1b450d80a58d7a 0x169c24389c30bc2) (w 0x1a4011803d009a 0x306c4f484dd13d2 0xf66408023807a 0x23a401e8ce30089)))) (q (q (q (w 0xddc1a7804d018a 0x27a40018a2d06c6 0x260c07e86ab0d62 0xf600088a10046) (w 0x260a034c553040d 0xf460d802318ba 0xf62048c6a8047 0x222444c80c1113d)) (q (w 0x2e63518128815f 0x30cc26440c38046 0x31e3518022818b 0x2bc42e8866d01c1) (w 0x16fc2de810307f6 0xd4419786bb0666 0x134364822906d2 0x33e00080230d42))) (q (q (w 0x22ec06f880d13b9 0x27b403685e1014a 0x1342d3869f136a 0x8c35089e113c6) (w 0x31c4ba80cf0002 0x2b445c140a58186 0x139c591888f06ba 0x40c01280010486)) (q (w 0x1e444bf86a10306 0x960008b8710aa 0x139c45b85190115 0x230461a86088117) (w 0x21543d280250116 0x9635086c9170e 0x7e442b80670d89 0x17443f80f703a2))))))) (q (q (q (q (q (q (w 0x1784030887d0716 0x1c1c0998899111e 0x43508025008a 0x13ac0308c0e8117) (w 0x13401180cf0116 0x2a0c6cf40c3814a 0x90c45b8c37068a 0x38ec063c11709d6)) (q (w 0x294364808b0186 0xed402680cf0d42 0x94026408b8046 0x30144b140c38046) (w 0x1744738db110ea 0xd746d288c50716 0x336405780c102fe 0x1a8412180c3008a))) (q (q (w 0x1af406780a50046 0x404583b5009a 0x58c15d82b88187 0x17447281f702ba) (w 0xd746d288c1186a 0x226401280fd008a 0x1a8402686c90186 0x406780a50046)) (q (w 0x21543a089c08187 0x13ac12183450f22 0x1a8471d804d022e 0x22c06183b50046) (w 0x23ca045c0cf014a 0x12e434f88a50416 0x30e04580010046 0x8c068c69f17d9)))) (q (q (q (w 0x22e05280c30116 0x25c457283e1013d 0x29204fc0010046 0x357a061c08b0dea) (w 0x7dc0ae81630576 0x36944c38c330992 0x260406180450d3e 0x222457280fd013e)) (q (w 0x33c052804d0d92 0x8c350808b12f6 0x2cf4052404d8002 0x8a026c04d0116) (w 0x322011c04d0d4a 0xcba026c08700f6 0x1d414382510286 0x94c0a1408b8002))) (q (q (w 0x13403d80f9050e 0x41c6808b010e 0x27e0f288c08117 0x275a052c5df0181) (w 0xa1a060c02318a6 0x162c02040c384a2 0x83444f89d50d46 0x31ea064c9150046)) (q (w 0x138435180410046 0x2a406086a30082 0x1b1c04340a98046 0x407a81fb1a5e) (w 0x8c60e83368183 0x90c16140cf8002 0x1a2454240dd876a 0x37e12182f7014a))))) (q (q (q (q (w 0xf82070c58b0039 0x3a6000802315c6 0x275a075c0231365 0x8c4ea89cb01d2) (w 0x419740e98152 0x3c6000833281db 0xcd2083c0010661 0x408141098002)) (q (w 0x42e000832a8207 0xe62082c0010209 0x4117411b8002 0x496000832c8247) (w 0x2a62093c0010741 0x4572412d8002 0x5060008be2825f 0x31820a1c0010285))) (q (q (w 0x426541518002 0x556000821082a7 0x1ed20acc001192d 0x4534416d8002) (w 0x5de00088f282eb 0x32520bcc0010e59 0x472b417d8002 0x60e00081848303)) (q (w 0x1cc20c2c00118e9 0x42af418b8002 0x666000889c831b 0xc620bfc00102fd) (w 0x450c419d8002 0x6860008b1c833f 0xd3a0d2c001115d 0x41ae41ad8002)))) (q (q (q (w 0x73e00089a28383 0x3f207ac00101e9 0x415540fd8002 0x786000881c83ab) (w 0x2d120f3c0011465 0x40a741eb8002 0x7be0008c9a829f 0xda2089c0010225)) (q (w 0x411441f58002 0x7fe0008a7283f7 0x89a102c0010775 0x400142078002) (w 0x826000834c8007 0xe32099c0010265 0x40e1420d8002 0x3e600080f88387))) (q (q (w 0x10e2024c0010091 0x41c0420f8002 0x856000822c8423 0x30a000c00101f5) (w 0x33c026814300ea 0x1360fd81ff041a 0x245406480771449 0x2a40db804480eb)) (q (w 0x12ac4344077922a 0x30e38286a30402 0x1e841e9837717c1 0xbd4035826d0e22) (w 0x17840eb80c310ee 0x16446389c311d2 0xed402287051212 0x1a8c03b82430b8a)))))) (q (q (q (q (q (w 0x2a4074858b0082 0x23d202cc075122a 0x2454011805901ce 0x1d63518a2480b3) (w 0x162c02c807793ce 0x1a8c243405981d2 0x2292020c58b0082 0x8c02088f50d52)) (q (w 0x10602c80e9122a 0x7ec0ff802302f9 0x7d40be405986b6 0xd6c02c88a10193) (w 0x11202cc02303f6 0xbc03240cf8152 0x2b02017c0f502b6 0x76c16e403d807a))) (q (q (w 0x7ac0c980be80cb 0xbc1f28123010a 0x6a2042c0f503e2 0xc5c3d28a4512b6) (w 0x2bfc1bb8855109a 0x36342a581af1476 0x11f405a80a309be 0x56c09d819305be)) (q (w 0x4ac12d821502e6 0x12ac042800b02b2 0x6c41e5806510ee 0x1b944e186950b4e) (w 0x7f435183b50d7a 0xdc4084400b81ea 0x38c14881230b36 0x125c1e481c900fe)))) (q (q (q (w 0x54423e815b005e 0x23a456081310ad6 0x1b240fe80f50016 0xf2005c6e50d46) (w 0x1a3441e88e91586 0x334c56f8c1703ae 0x2c463851d0716 0x1af40de86410c9e)) (q (w 0x178412186950b8a 0x1a8c24386a31386 0xf66348c3a8017 0x355403fc1c107c1) (w 0x90c05640858252 0x33c00580848147 0x2e074804100b2 0x3a400580ff01ce))) (q (q (w 0x2894351881a8017 0x334a005c0e90016 0x1a5428e838b03ae 0x21435184dc8083) (w 0x166067800b01d2 0x16444c86a11141 0xd7c04540598016 0x902042c1fb03fe)) (q (w 0x7fc108408b8156 0x1a8451240ab8046 0x2e0058059141e 0xed46258a830e7d) (w 0x1e440e583d480b3 0x16465288550f4a 0x19343ba84310ef2 0x142c1da82430c9e))))) (q (q (q (q (w 0x8c6e140ad8a36 0x272205ac6a30016 0x291c00540bf864e 0x8c05f84e50046) (w 0x260a005c0b50016 0x38e00580b58d46 0x25d44c1807f16f9 0x2604011897301c6)) (q (w 0x2e054800b12ee 0x1b0c1248469031d 0x1e6c41181970cc6 0x3743218233014a) (w 0x1fe2f482f7076a 0x137c09a820f010d 0x152c34285c90812 0x295c3218d290dd2))) (q (q (w 0xf9406b40a99586 0x2bac06bc87703c2 0x270c2ea80a91046 0x7fc351804d041a) (w 0x2844005864303f6 0xed404286a31142 0x33c48a86a31142 0x231c0608876809b)) (q (w 0x20f4411828f15d6 0xed432184590152 0x8344eb8a111386 0x7ec01181ff0d46) (w 0x1a8c00588a10d7a 0x2ac4504085809a 0x197402686c9010a 0x622026c6a30016)))) (q (q (q (w 0x8c4a740858136 0x13602681450d46 0x26e447817f1385 0x26a054c6a31421) (w 0x2c0bd85a700fe 0x2ae054804d019e 0x294015814911ed 0x90c32185df01be)) (q (w 0x2c0118043076a 0xae35680ab009a 0xdec021c16706d9 0x12c40b484fc8157) (w 0x30636185570a1a 0x155c598822b1251 0x8f45278a450c92 0x1e6c3ce85cb07d2))) (q (q (w 0x4440df81d9171e 0x1a5417b83b50d7a 0x1af405289ba81bb 0x37e026800b0056) (w 0x37e06f86a11385 0x1af402680a50151 0x2f92054c00b0056 0x167411584850a0e)) (q (w 0x2e142a585570b42 0x38e1da86bd185e 0x7f44598b891899 0x2c40d985ca81d3) (w 0x295c39a8b8501c6 0x16540ed879b0f42 0x3a443b806b0932 0xed406e88a103fa))))))))) (q (q (q (q (q (q (q (q (w 0x1a5435e80a502d6 0x197437287090bd2 0xbdc49088c70d92 0x167424b813c8163) (w 0x15ac07a8ac100a2 0x2c4474852303e6 0x2a43508709118e 0x29457e892101be)) (q (w 0x19740bd802305ee 0x1b24067804d0dca 0xae005802b0d7a 0x24ba026c09b019d) (w 0x132054c88b01c2 0x13601580eb18fa 0xac01180570251 0x1340118491009a))) (q (q (w 0x15c1a880c880af 0x72058c02303f6 0x760948cb708da 0x169c445807f18dd) (w 0x2c402b86a102f6 0x8c005802b009a 0x2960528afc80ff 0xac02684e30039)) (q (w 0x2c402b86bd014a 0x2e03f80230016 0x7f402480e502b9 0x27a200ec1ff01ea) (w 0x2c015ca2d0d52 0x13601189d71aaa 0xf6a02bc1e31701 0x13203fc3b303ae)))) (q (q (q (w 0x39c44ed40a58d46 0x294094800b0046 0x31f2005c04d0d3e 0x29400580bf09e2) (w 0x13605a800b8046 0x21c09f80850139 0x49c29f84a103aa 0x15ac0a880730a66)) (q (w 0x2dfc4ba407383f2 0x2c011804d12e6 0x1364f486b10017 0x138c270809b0089) (w 0x8e01189d6810b 0x8c272804d010a 0x2e00586a5009a 0x80c08484a30225))) (q (q (w 0x50401b8597086a 0x5d400f8ccf004e 0x260a011c00b01fa 0x422008c4850022) (w 0x165c28380110226 0x434474800b0b8a 0x7c66780370046 0x3f40ba814103fe)) (q (w 0x4600585c508f6 0x80c32b84a3000d 0x50c08d86d70db2 0x333c15d80f902c6) (w 0x2c0ba801f01fa 0x58c2518202800f 0x165c08382bb0226 0x5d400f8007199e))))) (q (q (q (q (w 0x13d2003c00b01fa 0x1e947258a1b0446 0x28e41c4837d10aa 0x7744d8855300d2) (w 0x31aa00fc6bd0dca 0x201420985a5084a 0x17844278983140a 0x26c42a9801f1472)) (q (w 0x2c37288e903ba 0x245400fc6ad1422 0x141c0ff85450047 0x4426e402782ea) (w 0x1a41c588c68023 0x4401140378d7a 0x5d40ff8507004e 0x68c0b140119142))) (q (q (w 0x3f466782bb01f2 0x23a2011c00b02ea 0x1a4c6b74027806e 0x9e23d8026806f) (w 0x5d4283801f0045 0x1a00fc915004e 0x228400f8d590d5a 0x1140948a250022)) (q (w 0x1e0228c4513ae 0x50409887d3199d 0x333a008c00b01fa 0x1e6c39d88771832) (w 0x284420485db0146 0x15cc0ff86ad09be 0x3f400081310022 0x275c50288a1076a)))) (q (q (q (w 0x3114094800b1306 0x3c2000c045000e 0x2003c105040e 0xe5a000c9e90d62) (w 0x329c0b6401f83fe 0x3f400f81350256 0x460ff80110282 0x228400881ff0045)) (q (w 0x441b984dc8023 0x31140058a051306 0x1144f489d70002 0x27e462989e90d62) (w 0x602280db0d46 0x16a2008c103199d 0x1640198df50c4e 0x1a4c1c58b2b09fe))) (q (q (w 0x90c1da85db0d7a 0x225c1b98898803f 0x90c01a40238016 0x397c00040278c86) (w 0x7d41a48b38806b 0xd448a84e71382 0x1c008404d8002 0x66443e40118016)) (q (w 0xdc43e40598a32 0x29140c6800b112e 0x42a78b85109a 0x7d40088059000e) (w 0x13a402680350016 0x2bec00040078002 0x2003c0070023 0x1e0038035016e)))))) (q (q (q (q (q (w 0x2ba426c8a4b16b5 0xde12183b5068a 0x223a026c00b1371 0x245427389c1012a) (w 0x470f80350002 0x139c0128dd880b3 0x16401a80070002 0x13a012c0011c3e)) (q (w 0xda02cc4cf09ce 0x16942ed8b850f16 0x13844e68afd014e 0x402c800b0a9e) (w 0x1e0128035000e 0x79a012c00b1409 0x396c3fb8d3f0426 0x20c35089bb01fa))) (q (q (w 0x236a01bc4e7099e 0x22dc01cc1cf0072 0x161c17989bd16a6 0x4e43318a9509b2) (w 0x153c3218081008e 0x336c0fa84e70cba 0x139c35080fd1376 0x20144148083030a)) (q (w 0x215442788510ea6 0x133c01b867d14f6 0xed419c817b0a9e 0x136401c8866806f) (w 0x1d4c40281391206 0x208c42a884f06ae 0x23472d8d29048a 0x5ec32e854f0c86)))) (q (q (q (w 0x7941da84e70672 0x1a8407e88b71376 0x20c0fa818509ce 0xdc307861f0c42) (w 0x1346f585d7099e 0x4003803509ce 0xdcc04f848e806f 0x61402680370bca)) (q (w 0x42a784e7122a 0x2dc01a86a1000e 0x223a01bc0350002 0x427484e70266) (w 0xdc364870d006a 0x4437280070cba 0x1a8c5024001808a 0x3082003c00b13be))) (q (q (w 0x2f1c29b86df0216 0x1c26780251652 0x280c0008a070e0a 0x1ec15c40118016) (w 0x273201ac15d02c6 0x4cc01bc9b909c6 0x2c0008707112e 0x7d41a486ba8073)) (q (w 0x1e6c3b688be809b 0x34c52080ef03a2 0x90c01e834511c6 0x4383857f009a) (w 0x45c1da86a113fe 0xe45fa800b0072 0x445018007140a 0x2c50284890016))))) (q (q (q (q (w 0x460ff81ee800f 0x8140048db3010d 0x24240ff801501f2 0x2f6c12740398e0a) (w 0x7dc098817902c2 0x2424165405983fe 0x7f455980698e0a 0x1dca040c705024e)) (q (w 0x73403440838116 0x351a046c56b03ee 0x1c1400786d9093e 0xf940af40958286) (w 0x5541408207024a 0x18d419e86770386 0x66c009816f0b22 0xe40a182ff012a))) (q (q (w 0x1a8c0ff8a250e0a 0x53c0a584de8027 0x24ac66382130812 0x73403486ad1422) (w 0x68435189d70d32 0x290402180828073 0x85c10e879b0f3a 0xddc160826f07a6)) (q (w 0x5bc00780150306 0xfc403580390ace 0x231c0ed82f51386 0x20450d89d710ee) (w 0x68438286a30186 0x26a007c3b50002 0x260c00780158bce 0x289404686b111d2)))) (q (q (q (w 0x448a80130d46 0x5d2007c7b1000e 0x75c4eb8cd30a0e 0x23a446380410716) (w 0x4e0008059003a 0x7600386930d46 0x7401cc6a30785 0x75c27f401d801e)) (q (w 0x231c2838a110716 0x403081750d5a 0x10dc0b78e548087 0x1a607a86a30956) (w 0x8f4454874d012d 0x1941f4879b023e 0x21dc17a859500d6 0xed40d5816500d2))) (q (q (w 0x40fe80f50d46 0x1b2c56c81ba80cb 0xb8455b406b8d26 0x186c313867509f6) (w 0x6d42cb864100d6 0x1af43b883b50b8a 0x2e2424f84dd0016 0xddc1be80650a0e)) (q (w 0x270c00386bd0ee2 0x10c4eb8041118e 0x145a032c0010d46 0x166c02d849f021a) (w 0x15743ba8a41092e 0x142c28d879b0a96 0x334c1eb84c10a0e 0x1a4c35e877100ca))))))) (q (q (q (q (q (q (w 0x3d450d83b5000e 0x275c02088c703fa 0x19600086a30086 0x2134203844f0f8d) (w 0x5bc51d84470112 0x1a472a83770a96 0x6c44e183f10956 0x2c00086a313ae)) (q (w 0x1fe436e808a80d3 0x13ec42a884d0f22 0x71c03587730c4e 0x14a040c6bd0b4a) (w 0x204320861b06ce 0x28442cb81b500d6 0x1a428385b10d5a 0x21dc25589c307e2))) (q (q (w 0x1af4003806503b6 0x1044638a1b076a 0x4351804313ae 0x36ac00440418016) (w 0x331c50880511712 0xbc02f887705ea 0x3d4080815102b6 0x4c40fb856b0d46)) (q (w 0x333a004cac10812 0x4b40ad802f8576 0x1372021c00b13ae 0x147460b883d0146) (w 0x24463838b0086 0x7dc0988ac10812 0x1a8c00a804111d2 0x3c34980010f62)))) (q (q (q (w 0x1d41da801d000e 0x3e07a87248013 0x4a407380090071 0x124400587d08013) (w 0x15fc47586a31386 0x23ac18d80010012 0x13ea00ac0010afe 0x291442a86cb0c4e)) (q (w 0x6f43c48791015a 0x1af4000857f0e7e 0xed419c817b0d26 0x40308490803b) (w 0x10600480399386 0x143c31482c90175 0x2444a984c10a3e 0xe2c66980439656))) (q (q (w 0x4442e58041118e 0x240a288e9034e 0x5ec00386930d7a 0xed400a8a1b0672) (w 0x284428f85a88083 0x1ab466989530982 0xe446380290716 0x42bf80410362)) (q (w 0x5ec34986bd028a 0x1c0048a1b0672 0xf0c35183b5002a 0x172c02140418d46) (w 0x1a4c35e838b0b56 0x10e1e0811103a6 0x130428f850f1945 0xe2c1da8cd312a6))))) (q (q (q (q (w 0x514000857f0052 0x231c4d38a1b0d7a 0x1c1c02640519306 0x402089e9009b) (w 0x21ac29c8b2e80a7 0x33ac00e82f51392 0x7642e580530ee2 0x1af400480070002)) (q (w 0x32dc4f489e3002a 0x25d406a83c10082 0x7602088df0012 0x291a026c04d0001) (w 0x27a4352801d01b2 0x7600080090082 0x42bf81df003d 0x5400e88bb009a))) (q (q (w 0x32dc4f18991000e 0x244f486a512ea 0x17644da40098082 0x1c0208cb70012) (w 0x3f401a400980ee 0xe2c02e401583ee 0x1b6c6a18d02803b 0x3f4382803b1a32)) (q (w 0x7448a401f8016 0x5446388e9003e 0x7fc26780011b4a 0x3554004401f9142) (w 0x7e004801f13ae 0xd64c180051385 0x7e00f8c1b0011 0xe2c0838103118d)))) (q (q (q (w 0xbc0b1404186ee 0xbe00580fd03ee 0x5d44974053835a 0xee26780010076) (w 0x1a343df85af09ed 0x256c480824100b6 0x1e6c41e87f70f22 0x30c472c812110aa)) (q (w 0x1af400480010afe 0x16e1da80070d26 0x305a02fc0610001 0x28e44268a4516c2) (w 0x3422032c38b01fa 0xbd466788770142 0x141c4b0896505c2 0x64032854b0b36))) (q (q (w 0x23a40fb805f118e 0x12e407e81a500b6 0x24543498a1b0002 0x1c004801f0076) (w 0x7e00588a1076a 0x7c02dcd5513ad 0x231a00fc0091306 0x369402088e900ba)) (q (w 0x14e0d6800100a6 0x7c029808513ad 0x24450803b122a 0x13400fc0091836) (w 0x13627188dc8077 0x2ba45c2826319dd 0x1af43498d0112b6 0x1e443fc8a4510a2)))))) (q (q (q (q (q (w 0x200c403814d0f4a 0x90c1da81371016 0x226c44485a51546 0x26c09985e71132) (w 0x1a8400484cf000e 0xec000801f0e0e 0x141e8405d82f6 0x33bc5c240658016)) (q (w 0x21444ad8ae91a02 0x1e943c887f9148a 0x71c4058803100e 0x27442d28aa30486) (w 0x1af42f3800915fa 0x138c1da80070d26 0xec000809b0012 0x1c27180a6800f))) (q (q (w 0x17404d8065029a 0x7c00484cf0002 0x36446d400782f6 0x26ec12180c7007a) (w 0x40a3814d0d42 0x2459e84eb076a 0xee003803b003e 0xf60a68065009d)) (q (w 0x1c2758baf0011 0x7a003c0090076 0x2312003c0070d4a 0x289200ec8e7003a) (w 0xbc00e401f800e 0x240e083471b4a 0x76000801f000e 0x2ca00fc10b1c81)))) (q (q (q (w 0x2640048007003a 0x9c003c009000e 0xc435681288013 0x319c000857f0012) (w 0x25d200ec00b000e 0x231a00ec01d016a 0x2454450801d0022 0x7600583128023)) (q (w 0xbec41687a500fd 0x26c06b802795d6 0x40ff80070c86 0x334055830e8063) (w 0x1e743d080c11052 0x9c03f864b0c92 0x26c06b800705f6 0x7fc3d8803115fa))) (q (q (w 0x400e81a1004a 0x9c2f1809a804f 0x22840008007004a 0x2426e40279306) (w 0x1c01dcc670063 0x260c000801d0016 0x23a448a8011004e 0x1c01d80588023)) (q (w 0x22840058001003a 0x464c18011122a 0x1a4c6b980310025 0x19740008a050136) (w 0x44094800b000e 0x4a2008c9831142 0x27fa008c0110d62 0x4e00589790012))))) (q (q (q (q (w 0xbdc0048c350751 0x2e40084027800e 0x1d0452c828e8023 0x22fc4ff89cd076a) (w 0x2c35e800712f2 0x2ea468186e08063 0x124400585371b0e 0x23ac625804f86ee)) (q (w 0x1664e180010afe 0x1cc463804f1b3d 0x294c43b805911d2 0x15fc475865d0dca) (w 0x1c1da89c30002 0x394408a404f9306 0x1b0c151844b061e 0x292438c86890cfa))) (q (q (w 0x1fe4414810f0816 0x1e845208ac314ae 0x914027879b0f3a 0x1c32185a50066) (w 0xed450d8a0502f6 0x137400589c31306 0x178c4e140338022 0x2c50280070066)) (q (w 0x2c00389830076 0x231c02180508067 0x260c50d817b0022 0xee0058a050d26) (w 0x2cc45818a0d0195 0x1e7452b8a45185e 0x187434986bd0f36 0xe401d4043800e)))) (q (q (q (w 0x4635880110066 0x264b9800915f9 0x27aa008c6a30021 0x760088001003a) (w 0x1fd2019c01113d1 0x119c3fc80f3083e 0x11c179884d06fa 0x9d43a187410036)) (q (w 0x190c2eb85a5011e 0x187401986a113c2 0x277c003801d0d7a 0x2c1da801113c6) (w 0x44168801112ea 0x1c324824a8023 0xddc13b401d8022 0x1c2ef80128067))) (q (q (w 0x2c50286a113fe 0x128403e80bc8027 0xb8443780930402 0x48461482590372) (w 0x238c1c5855b03ae 0x36940d28015117e 0x21543a987a50022 0x7d45e3814d0e82)) (q (w 0x281435089ff0002 0xe60058007076a 0x3684346831d1371 0x201401c8897022e) (w 0x1d0442a884f0f22 0x4c0fa8bc7029a 0x25e435083b513fe 0x440038001140a)))))))) (q (q (q (q (w 0x7fc45040398016 0x2f1c01a403b83ea 0x133c0fa8034809f 0x13c00580010022) (w 0x2c00884cf0002 0x1f0c0108712806b 0x127459087f50b5a 0xbec48f87910ff2)) (q (w 0x1d0c0238855109a 0x42bf83b50852 0x47430e86930d7a 0x9d46da85a50c86) (w 0x44003808f0822 0x9d46da809a8043 0x23ac01c8011000e 0x11e000857f006a))) (q (q (w 0x5461a827711c9 0x1c35088991b4a 0x42bf88eb0022 0x61c4c1404f8076) (w 0x369447488c703ae 0x4400388a1002a 0x15fc01a88eb0072 0x13a028c03b0002)) (q (w 0xd401c8051008e 0x11c60d8010808f 0x30d40ef8456809f 0x175c01040519182) (w 0xed408b80510043 0x15fc475861d0022 0x6a028c0070002 0x2efc488808f12aa)))) (q (q (q (w 0x144619897d12f6 0x11c02786a100be 0x42bf803511d6 0xe40bd8011000e) (w 0x260c002809a806b 0x2c0008011099e 0x704011812e808f 0x231a011c0070d42)) (q (w 0x23ac1d4838b00c2 0xe42bf8983008e 0x1c01a82f70002 0xbc062897a808f) (w 0x1af402f80af004e 0x1a840118bc711d6 0x432e857f008e 0xe400380350bca))) (q (q (w 0x3084381801e8047 0x112a00fc00106ca 0x18c346831705da 0x26bc6d0801d0aaa) (w 0x295c52787f90ed6 0x1e743cf823d1482 0x45c5468b8f0f36 0x286c4c18029076a)) (q (w 0x4400f8bc7033e 0xe42f2800102f6 0x514003803505ee 0x184013401d8046) (w 0x15fc47580070bca 0xfc0010d42 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1835135),(1,1499169),(2,9335079445721493610551),(3,1040496),(4,7822239212210999689257),(5,229),(6,9408924968811421229209),(7,1013411081765462166),(8,1040470),(9,100064081772585),(10,8301994201055669461032),(11,14362312790),(12,132506252427473),(13,38388006967746293205024828),(14,139102516592767),(15,76171514073606891759919145),(16,38388006967746293205057591),(17,117110203211800),(18,2031716),(21,16644030550),(22,2576175539736601690325922993635401),(24,69521056867069333007736932),(25,57126431012798033337966623),(26,117110203211816),(27,125358553464919),(28,117110203211876),(29,12415467544),(30,9187491976285487808636),(31,1035944469373575193),(32,1117009817925296189),(33,794795893228150356480465846334),(34,1835104),(36,1013411081765462152),(37,262464748901864310168371920935),(38,954849988260208670),(41,74961259953325262072946775),(42,626472923812672149813138718760),(43,11806425148020893130769),(45,16644735063),(51,83572547723273),(55,9408924968811421630624),(56,9408924968811421180049),(60,17113464856),(61,84121834528808),(62,84122371432488),(67,9798992004),(71,4686036006804967432262),(77,15100084248),(84,117661972267093),(101,21104030014093996422269803700605632556),(104,136897654087705),(118,12617973924),(120,12349374612),(122,10537345173),(123,9445818456958840340639),(126,14295441557),(140,287236245327364463160044789837),(142,38388006967746293205229647),(148,14362001432),(150,136349710721108),(169,8412706206640183181469),(171,314474553079768621790184005663),(181,876646),(184,1135037413527888044),(186,14765695129),(187,136903493189785),(189,1491011),(192,1143996227424780312),(197,117110606332057),(200,13208377720165357707305),(202,314471832996706020120186093616),(206,117110270623897),(208,139103322153113),(210,123709756711065),(226,16644497534),(240,1013411081496961157),(243,136900204765332),(244,33551454981412405790564396),(246,20771337607260222950027690909901193232),(250,16711622696),(255,12416393256),(258,103366442295443),(260,12416639016),(261,139649050722388),(274,943345372953688209717109497897),(304,38388006967746293205286953),(311,257513593355233567821487407121),(314,13245334270803194994789),(317,128104984256552),(348,87421443301508),(365,572004987136368669),(413,4561022405703231608063906567169634357429641245),(428,14362001493),(434,1116994424628510761),(437,9408960997608440193181),(441,4685981958111746252841),(457,139654687866905),(468,38388006967745190941876272),(487,314474553079809160784839688240),(497,17614360255194815450199064448174727207),(505,1013427027301343385),(536,15053020595190753755202),(543,1032506373524700886170258415676),(554,9445881507349999247423),(555,37782916638933248909770774),(559,954863182399586329),(565,13577312604388730724400),(579,16644759678),(601,136353669636121),(606,2150173130585465956269840052797468),(616,6789122479187261702276),(701,13208364209366676987945),(709,8322211925),(742,31133566412661803815411720),(799,1135037413527748797),(813,10920940921525658525704),(864,4686036008454570074160),(904,3481897),(952,4612235513110284541984),(959,16643792983),(968,3547447),(995,126035128867289459990233148),(998,38388006967746293205286972),(1020,3416421),(1027,3481959),(1141,16912449632),(1160,38388006967746293205008432),(1162,2064508),(1166,1022570511271587882051303555076),(1238,4649875533854591027643909413584288548213080108),(1294,1013398437112299536),(1299,14020088513050675093573),(1314,3416445),(1352,16711139414),(1357,136897653973017),(1361,108202661339699891323461673),(1377,3383655),(1455,1396146123605008409),(1474,1720444885033271351),(1485,13577366650333441073193),(1489,2576175536713622981926657091674158),(1490,89464347903039054343880729),(1491,1026940576103776404),(1493,14093884496544566927454),(1503,38388006967746293205008422),(1504,38388006967746293204910118),(1509,1067474072261730452),(1522,2535603292889062655211326757535792),(1530,1026937269984616473),(1533,9445818464105330507885),(1537,17047486590),(1549,16643711001),(1552,139103322153108),(1561,1135007172124975158),(1562,1135033560404377661),(1566,1396163716931960863),(1568,963856090553565245),(1587,1117018059497611305),(1590,108202698242202934377373737),(1606,14020097521898996146236),(1616,107598678076773038438522948),(1627,14362132566),(1646,6510264345),(1683,828749752879423623),(1687,828750302635262087),(1706,16643711061),(1721,1117024664284897353),(1746,123709353599129),(1754,108203546837467422882717769),(1762,126036604642849102045700197),(1839,16644833367),(1841,16644243543),(1848,139646433157205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752700 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x8940c88a271745 0x9d40ca82611222 0x25f44bd86430b4a 0x5ec350801f004f) (w 0xe430e86930d7a 0xbdc2bf801d11d6 0x401a8011000e 0xd9402083a8803f)) (q (w 0x74475801f1306 0xd417b8023028a 0x1c000857f0072 0x275c02a8890803b) (w 0x42bf858b11d6 0x4200fc011099e 0x8e00e89d71aaa 0xa600580370021))) (q (q (w 0xae410280330099 0x34bc04d807b010e 0x3d40fe8049001e 0xec00880070002) (w 0x8444c400f803e 0x7c0038029001e 0x3c44440298d42 0x740bd802912f2)) (q (w 0x1a007c00b0046 0x349c26840218042 0x226450e807d03c2 0xb6c02b88e510e2) (w 0x273c4608c350086 0x41da802102d6 0x1b2401d80070022 0x12a014c6a1003e)))) (q (q (q (w 0x2efc1db83af05e6 0x30cc047801b1222 0xc4014897d12f6 0x1b2401186a1001e) (w 0x740bd8007003e 0x742598010801f 0xf4000401b801e 0x4200fc011099e)) (q (w 0xfa014c00b17ea 0x1a8400880290042 0x3c0bd801108be 0x3e00e801b003e) (w 0x1a6417b817b004d 0x242c5861d0d7a 0x1c008801d0bca 0x8c350800f0026))) (q (q (w 0x124c27281ec8037 0xf6c4268b851746 0x10c4d6815717ca 0xe2432586490196) (w 0xdcc1d483cf02d6 0x1874360801b076a 0x242c586990d7a 0x3c17b80130bca)) (q (w 0x1c000857f003a 0x398a004c17b0022 0x23ac4eb853702ea 0x44000857f0b16) (w 0x21346e280ec801f 0x1af43e68bab06ee 0x1c007861d0d26 0x3232009c00b140a))))) (q (q (q (q (w 0x214421884bd0676 0x4642aa8a451046 0x4c4018ac3100e 0x4742d28db5005a) (w 0x44000857f0c86 0x1a4c35e89a71436 0x35cc502800f0c3a 0x600580070cba)) (q (w 0x4009c6af1421 0x2410484b91386 0x398a000c01100b6 0x3c004801100a6) (w 0x15541fa83e28037 0x9840478bc1032a 0x6c4eb8a1b0022 0x1af400480030ee2))) (q (q (w 0x187400082f70d82 0x28140078693000e 0x1a9400480130016 0x121c09440018012) (w 0x4b46108e5f0002 0xe25c89151142 0x121a003c1ff0315 0x275c05480098002)) (q (w 0x401540038006 0xe0018c1b001f 0x16a008c77f001d 0x115a009c8a11b4a) (w 0x2f2a00dca250c3a 0x2c31f82bd02e2 0x28b432a8ba6803b 0x3c200fc0010016)))) (q (q (q (w 0x7c338867704f6 0x1bfc00c8007003a 0x4841d981d70036 0x3f40d2801511d2) (w 0xec4c18a2d0d92 0x4c463838b1142 0x940078011008a 0x3c02d80010006)) (q (w 0x40e2800f1836 0x12e410581768007 0x2a4400140078002 0x60407840118002) (w 0x400181f50416 0x1a7c00080111ce2 0x44e340118006 0x441c980028027))) (q (q (w 0xe001869f0002 0x270a008c0011805 0x1e2009c0130d3e 0x54a00ac04509ce) (w 0x54009401b8016 0x13a466e40118022 0x275a008c011008a 0x764ed80158d3e)) (q (w 0x22940c081e71459 0x247200fc0010416 0x9bc3cd8217043a 0xecc463838b07a6) (w 0x7f42f382f50242 0x28ac43b88e903a2 0x1bc50d8a051306 0x1c40068c210032)))))) (q (q (q (q (w 0xc07e81a50d3e 0x19c2e6400d8016 0x21fc07b81f910ae 0x10344058791187a) (w 0x1a8444c82431546 0x3444b88891142 0x7c37f801500f2 0x2c00180110026)) (q (w 0x82c0ce88a4801b 0x66355800113b6 0x2a6c516400d801a 0x7e00680130002) (w 0x21ac65084ab17f5 0xb8417a84210c82 0x201c1368c6d0af6 0x1e243c687f90e22))) (q (q (w 0x90c2ec806d16be 0xc4ef80170d26 0x11541e940218016 0x1c4456187a10af6) (w 0x21ac17a8ba50ece 0x3dc62081d103f2 0x90c01088df06d6 0x32dc4ef80170bb2)) (q (w 0x1aa437f89e912ea 0x54275800b0006 0x4400f800d0026 0x34355801e801b) (w 0x28a434f8a24801b 0x27fa006c001001a 0x319c2f285df0d42 0x229200ac00b0006)))) (q (q (q (w 0x1e34f8001000e 0x5e00081a11149 0x1600580051305 0x245400286a9002d) (w 0x7a4215865a800b 0x2e6c334846b075a 0x200c41283d51546 0x1f1c005c79d0ed2)) (q (w 0x7f400d83ed06ee 0xbdc00a853907e6 0x2a00bc0030c3a 0x5c463838b087e) (w 0x3f430e82f7002a 0x9445089830006 0x4c0068005001e 0x3a001c9d70022))) (q (q (w 0x4c001800589d6 0xe00980050032 0x400180070039 0xc0008a90800b) (w 0x1c00080d0800f 0x27a2000c003000a 0x44e1800909c6 0xe00083590d46)) (q (w 0x26a002c4e30001 0xc002801109ca 0x2 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h60 h64 h100 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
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
  have good : Claims4 f s2752700 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z821,Z4143,Z821,Z821⟩,(R Z1759 u100 100),Z2688⟩,⟨⟨Z261,Z3920,Z261,Z261⟩,Z1036,(R u101 Z1999 101),(R u57 Z2917 57)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1218,(R u101 Z2311 101),Z3301⟩,⟨⟨(R Z670 u69 69),Z4061,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u32 Z1511 32),(R u44 Z2436 44),Z3568⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3825,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z903,Z4159,Z903,Z903⟩,(R u44 Z1820 44),Z2766⟩,⟨⟨Z335,(R Z3937 u60 60),Z335,Z335⟩,(R u85 (R Z1075 u69 69) 85),Z2046,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z531,Z4010,Z531,Z531⟩,(R Z1310 u28 28),Z2351,Z3328⟩,⟨⟨Z709,Z4092,Z709,Z709⟩,Z1545,(R Z2486 u108 108),Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,Z944,Z1905,Z2806⟩,⟨⟨Z406,Z3954,Z406,Z406⟩,Z1129,Z2142,(R u57 Z3112 57)⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,(R (R Z1364 u28 28) u59 59),Z2372,Z3445⟩,⟨⟨Z763,(R Z4110 u100 100),Z763,Z763⟩,Z1572,(R (R Z2592 u113 113) u122 122),Z3670⟩⟩,⟨⟨⟨Z151,Z3901,Z151,Z151⟩,Z990,(R u101 Z1941 101),(R Z2880 u64 64)⟩,⟨⟨Z478,Z3972,Z478,Z478⟩,Z1182,(R u44 Z2224 44),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z616 u108 108),Z4044,(R Z616 u108 108),(R Z616 u108 108)⟩,(R Z1441 u96 96),Z2409,Z3498⟩,⟨⟨Z790,Z4126,Z790,Z790⟩,(R u37 (R u1 Z1666 1) 37),Z2657,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z4147,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1765,(R Z2697 u100 100)⟩,⟨⟨Z288,Z3924,Z288,Z288⟩,Z1040,Z2019,(R u57 Z2925 57)⟩,⟨⟨Z507,Z3996,Z507,Z507⟩,Z1227,Z2332,(R Z3312 u96 96)⟩,⟨⟨Z683,(R Z4079 u100 100),Z683,Z683⟩,(R u32 Z1515 32),(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3829,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z4164,Z924,Z924⟩,(R u44 Z1835 44),Z2771⟩,⟨⟨Z346,Z3941,Z346,Z346⟩,(R u21 Z1083 21),Z2053,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z541,Z4014,Z541,Z541⟩,Z1325,Z2356,Z3337⟩,⟨⟨Z719,(R Z4098 u60 60),Z719,Z719⟩,(R Z1550 u96 96),Z2560,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,(R u1 Z103 1),(R u1 Z103 1)⟩,Z957,(R u37 Z1910 37),Z2814⟩,⟨⟨(R u65 Z434 65),Z3959,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1142 21),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨Z570,(R Z4031 u60 60),Z570,Z570⟩,(R u123 Z1385 123),Z2379,Z3454⟩,⟨⟨Z772,Z4114,Z772,Z772⟩,(R Z1601 u96 96),(R Z2615 u59 59),Z3713⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R Z1011 u28 28),(R u37 Z1960 37),(R Z2885 u64 64)⟩,⟨⟨Z488,(R Z3978 u60 60),Z488,Z488⟩,(R u32 Z1190 32),(R u44 Z2230 44),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z622,Z4048,Z622,Z622⟩,(R u21 Z1449 21),Z2414,Z3509⟩,⟨⟨(R u32 Z796 32),(R Z4130 u60 60),(R u32 Z796 32),(R u32 Z796 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2666,Z3747⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3799,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z4151 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1785,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3929,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),Z2026,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z518,Z4000,Z518,Z518⟩,(R u57 Z1239 57),Z2341,Z3318⟩,⟨⟨Z697,Z4083,Z697,Z697⟩,Z1519,Z2470,Z3579⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,Z930,(R u37 (R Z1888 u5 5) 37),Z2790⟩,⟨⟨Z378,Z3945,Z378,Z378⟩,(R u85 Z1104 85),(R u57 Z2070 57),(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z545,Z4018,Z545,Z545⟩,(R (R Z1337 u89 89) u122 122),Z2362,Z3352⟩,⟨⟨Z724,Z4102,Z724,Z724⟩,(R u32 Z1558 32),Z2567,Z3652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,Z968,(R u101 Z1932 101),Z2829⟩,⟨⟨Z459,Z3963,Z459,Z459⟩,(R u85 Z1157 85),(R u44 Z2171 44),(R Z3182 u64 64)⟩,⟨⟨Z599,Z4036,Z599,Z599⟩,Z1424,Z2389,Z3465⟩,⟨⟨Z777,Z4118,Z777,Z777⟩,(R u32 Z1608 32),(R Z2620 u59 59),Z3721⟩⟩,⟨⟨⟨Z172,Z3911,Z172,Z172⟩,Z1016,(R u37 Z1974 37),Z2906⟩,⟨⟨Z495,Z3982,Z495,Z495⟩,(R u32 Z1196 32),(R u44 Z2238 44),Z3246⟩,⟨⟨Z648,(R Z4053 u100 100),Z648,Z648⟩,(R u85 Z1481 85),Z2418,Z3517⟩,⟨⟨Z805,Z4134,Z805,Z805⟩,Z1726,Z2674,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3818,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z4155,Z897,Z897⟩,(R Z1812 u100 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z323 u5 5),Z3933,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),Z2030,(R u57 Z2954 57)⟩,⟨⟨Z524,Z4004,Z524,Z524⟩,(R u57 Z1251 57),Z2345,Z3323⟩,⟨⟨Z702,Z4087,Z702,Z702⟩,Z1533,(R Z2482 u108 108),Z3613⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z934,(R u101 Z1894 101),Z2796⟩,⟨⟨Z401,Z3950,Z401,Z401⟩,(R u85 Z1109 85),Z2117,Z3096⟩,⟨⟨Z550,Z4023,Z550,Z550⟩,Z1341,Z2368,Z3412⟩,⟨⟨Z749,(R Z4106 u100 100),Z749,Z749⟩,(R u32 Z1563 32),Z2586,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,(R u101 Z1936 101),Z2856⟩,⟨⟨Z472,Z3968,Z472,Z472⟩,(R u85 Z1168 85),(R u44 Z2179 44),Z3204⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,Z1434,Z2399,Z3489⟩,⟨⟨(R u32 Z783 32),Z4122,(R u32 Z783 32),(R u32 Z783 32)⟩,(R (R u32 Z1630 32) u64 64),Z2650,Z3726⟩⟩,⟨⟨⟨Z179,Z3916,Z179,Z179⟩,Z1027,(R u101 Z1988 101),Z2910⟩,⟨⟨Z499,Z3986,Z499,Z499⟩,Z1201,(R u37 Z2278 37),Z3293⟩,⟨⟨(R Z665 u69 69),Z4057,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u32 Z1501 32),Z2431,Z3525⟩,⟨⟨Z812,(R Z4138 u60 60),Z812,Z812⟩,Z1734,Z2680,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z827 u96 96),Z4144,(R Z827 u96 96),(R Z827 u96 96)⟩,(R Z1760 u100 100),Z2691⟩,⟨⟨Z262,Z3921,Z262,Z262⟩,Z1037,Z2009,(R u57 Z2918 57)⟩,⟨⟨Z504,(R Z3993 u100 100),Z504,Z504⟩,Z1220,(R u101 Z2317 101),Z3302⟩,⟨⟨Z671,(R Z4062 u60 60),Z671,Z671⟩,(R u32 Z1512 32),(R u44 Z2442 44),Z3569⟩⟩,⟨⟨⟨Z61,Z3826,Z61,Z61⟩,⟨Z906,Z4161,Z906,Z906⟩,Z1822,Z2767⟩,⟨⟨Z336,Z3938,Z336,Z336⟩,(R u21 Z1077 21),Z2047,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z532,(R Z4011 u60 60),Z532,Z532⟩,(R Z1311 u28 28),Z2352,Z3331⟩,⟨⟨Z713,Z4095,Z713,Z713⟩,Z1546,(R Z2487 u108 108),Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,(R u1 Z100 1),(R u1 Z100 1)⟩,Z945,(R u37 Z1906 37),Z2811⟩,⟨⟨(R u1 Z408 1),Z3956,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),Z2161,(R u57 Z3117 57)⟩,⟨⟨Z564,Z4028,Z564,Z564⟩,(R (R Z1365 u28 28) u59 59),Z2373,Z3446⟩,⟨⟨Z764,(R (R Z4111 u60 60) u100 100),Z764,Z764⟩,Z1573,(R Z2593 u122 122),Z3690⟩⟩,⟨⟨⟨Z155,Z3902,Z155,Z155⟩,Z995,Z1957,(R Z2881 u64 64)⟩,⟨⟨Z479,Z3973,Z479,Z479⟩,(R u32 Z1187 32),(R u44 Z2225 44),(R Z3210 u122 122)⟩,⟨⟨(R Z617 u108 108),Z4045,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1442 u96 96),Z2411,Z3501⟩,⟨⟨(R u32 Z791 32),Z4127,(R u32 Z791 32),(R u32 Z791 32)⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 (R u1 Z847 1) 21),Z4148,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1771,(R Z2698 u100 100)⟩,⟨⟨Z289,Z3926,Z289,Z289⟩,Z1041,Z2022,(R u57 Z2926 57)⟩,⟨⟨Z510,Z3997,Z510,Z510⟩,(R Z1229 u96 96),Z2335,(R Z3313 u96 96)⟩,⟨⟨Z684,(R Z4080 u100 100),Z684,Z684⟩,(R u32 Z1516 32),Z2463,Z3575⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z4165 u60 60),Z926,Z926⟩,(R u44 Z1836 44),Z2776⟩,⟨⟨(R Z349 u69 69),Z3942,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),Z2057,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z542,Z4015,Z542,Z542⟩,Z1326,Z2358,Z3339⟩,⟨⟨Z720,Z4099,Z720,Z720⟩,Z1553,Z2562,Z3635⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R u1 Z104 1),(R u1 Z104 1)⟩,Z959,(R u37 Z1911 37),Z2815⟩,⟨⟨(R u65 Z437 65),Z3960,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),(R (R Z2168 u105 105) u122 122),(R Z3179 u64 64)⟩,⟨⟨Z592,Z4032,Z592,Z592⟩,(R Z1388 u89 89),Z2382,Z3456⟩,⟨⟨Z773,Z4115,Z773,Z773⟩,(R Z1602 u96 96),(R Z2616 u59 59),Z3715⟩⟩,⟨⟨⟨Z160,Z3908,Z160,Z160⟩,(R Z1013 u28 28),(R u37 Z1961 37),Z2897⟩,⟨⟨Z489,Z3979,Z489,Z489⟩,(R u32 Z1191 32),(R u44 Z2232 44),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4049,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1452 21),Z2415,Z3510⟩,⟨⟨(R u32 Z797 32),Z4131,(R u32 Z797 32),(R u32 Z797 32)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2668 u60 60),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,Z4152,Z883,Z883⟩,Z1787,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R u85 Z1061 85),Z2027,(R u57 Z2951 57)⟩,⟨⟨Z519,Z4001,Z519,Z519⟩,(R u57 Z1242 57),Z2342,Z3319⟩,⟨⟨Z698,Z4084,Z698,Z698⟩,Z1520,Z2475,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,Z931,(R u101 Z1889 101),Z2792⟩,⟨⟨Z379,Z3947,Z379,Z379⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u123 Z3083 123)⟩,⟨⟨Z546,Z4020,Z546,Z546⟩,(R (R Z1338 u89 89) u122 122),Z2365,Z3385⟩,⟨⟨Z742,(R Z4103 u100 100),Z742,Z742⟩,(R u32 Z1559 32),Z2579,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u101 Z1933 101),Z2832⟩,⟨⟨Z465,Z3964,Z465,Z465⟩,(R u85 Z1158 85),(R u44 Z2174 44),Z3183⟩,⟨⟨Z603,Z4037,Z603,Z603⟩,Z1428,Z2392,Z3467⟩,⟨⟨Z778,Z4119,Z778,Z778⟩,(R u32 (R Z1627 u28 28) 32),(R Z2643 u113 113),Z3722⟩⟩,⟨⟨⟨Z173,Z3913,Z173,Z173⟩,Z1020,(R u101 Z1985 101),Z2907⟩,⟨⟨Z496,Z3983,Z496,Z496⟩,(R u32 Z1197 32),(R u44 Z2241 44),(R Z3261 u125 125)⟩,⟨⟨Z650,Z4054,Z650,Z650⟩,(R u85 Z1487 85),Z2421,Z3521⟩,⟨⟨Z807,Z4135,Z807,Z807⟩,Z1728,Z2675,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z898,(R Z4156 u60 60),Z898,Z898⟩,(R Z1814 u100 100),Z2753⟩,⟨⟨Z331,Z3934,Z331,Z331⟩,(R u85 Z1068 85),Z2031,(R u57 Z2955 57)⟩,⟨⟨Z528,Z4005,Z528,Z528⟩,Z1288,Z2346,Z3325⟩,⟨⟨Z703,Z4088,Z703,Z703⟩,Z1536,(R Z2483 u108 108),Z3614⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z936,(R u101 Z1895 101),Z2802⟩,⟨⟨Z403,Z3951,Z403,Z403⟩,(R u85 Z1110 85),(R u44 Z2130 44),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z551,Z4024,Z551,Z551⟩,Z1352,Z2369,Z3427⟩,⟨⟨Z751,(R Z4107 u100 100),Z751,Z751⟩,Z1566,(R (R Z2588 u113 113) u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,Z986,(R u101 Z1937 101),Z2858⟩,⟨⟨Z473,(R Z3969 u100 100),Z473,Z473⟩,(R u85 Z1169 85),Z2188,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z613 u108 108),Z4041,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1435,Z2401,Z3491⟩,⟨⟨(R u32 Z785 32),Z4123,(R u32 Z785 32),(R u32 Z785 32)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2651,Z3727⟩⟩,⟨⟨⟨Z181,Z3917,Z181,Z181⟩,Z1028,(R u101 Z1996 101),Z2911⟩,⟨⟨Z500,Z3989,Z500,Z500⟩,(R u32 Z1202 32),(R u37 Z2284 37),Z3295⟩,⟨⟨(R Z666 u69 69),Z4058,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1503 32),Z2433,Z3563⟩,⟨⟨Z814,Z4139,Z814,Z814⟩,Z1755,Z2682,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,(R Z4145 u60 60),Z830,Z830⟩,(R Z1761 u100 100),(R Z2694 u100 100)⟩,⟨⟨Z284,Z3922,Z284,Z284⟩,Z1038,Z2011,(R u57 Z2923 57)⟩,⟨⟨Z505,(R Z3994 u100 100),Z505,Z505⟩,Z1221,(R (R Z2325 u105 105) u125 125),Z3304⟩,⟨⟨Z678,Z4063,Z678,Z678⟩,(R u32 Z1513 32),(R u44 Z2448 44),Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3827,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,(R Z4162 u60 60),Z920,Z920⟩,(R u44 Z1823 44),Z2768⟩,⟨⟨Z344,Z3939,Z344,Z344⟩,(R u21 Z1078 21),Z2051,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z534,(R Z4012 u60 60),Z534,Z534⟩,(R Z1312 u28 28),Z2353,Z3333⟩,⟨⟨Z717,Z4096,Z717,Z717⟩,(R Z1547 u96 96),(R u57 Z2490 57),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,(R u1 Z101 1),(R u1 Z101 1)⟩,Z954,(R u37 Z1907 37),Z2812⟩,⟨⟨(R u1 Z411 1),Z3957,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1131 21),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨Z565,Z4029,Z565,Z565⟩,(R (R Z1366 u28 28) u59 59),Z2374,Z3449⟩,⟨⟨Z768,(R Z4112 u100 100),Z768,Z768⟩,Z1591,Z2594,Z3708⟩⟩,⟨⟨⟨Z157,Z3904,Z157,Z157⟩,Z1002,Z1958,(R Z2883 u64 64)⟩,⟨⟨Z481,Z3974,Z481,Z481⟩,Z1188,(R u44 Z2227 44),Z3211⟩,⟨⟨Z618,Z4046,Z618,Z618⟩,(R Z1445 u96 96),Z2412,Z3505⟩,⟨⟨(R u32 Z793 32),Z4128,(R u32 Z793 32),(R u32 Z793 32)⟩,(R u37 (R u1 Z1677 1) 37),Z2660,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z4149,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1773,Z2700⟩,⟨⟨Z291,Z3927,Z291,Z291⟩,(R u21 Z1044 21),Z2023,(R u57 Z2927 57)⟩,⟨⟨Z512,Z3998,Z512,Z512⟩,(R Z1230 u96 96),Z2336,(R Z3314 u96 96)⟩,⟨⟨Z694,Z4081,Z694,Z694⟩,Z1517,Z2464,Z3577⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z4166 u60 60),Z927,Z927⟩,Z1841,Z2777⟩,⟨⟨(R Z352 u69 69),Z3943,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1086 21),(R Z2060 u100 100),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z543,Z4016,Z543,Z543⟩,Z1331,Z2359,Z3341⟩,⟨⟨Z721,Z4100,Z721,Z721⟩,(R u32 Z1554 32),Z2563,Z3639⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,(R u65 Z115 65),(R u65 Z115 65)⟩,Z962,(R u37 Z1913 37),Z2823⟩,⟨⟨(R u65 Z443 65),Z3961,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u21 Z1145 21),(R (R Z2169 u108 108) u122 122),(R Z3180 u64 64)⟩,⟨⟨Z594,Z4033,Z594,Z594⟩,Z1422,Z2385,Z3460⟩,⟨⟨Z774,Z4116,Z774,Z774⟩,(R Z1603 u96 96),(R Z2618 u59 59),Z3716⟩⟩,⟨⟨⟨Z161,Z3909,Z161,Z161⟩,(R Z1014 u28 28),(R u37 Z1970 37),Z2900⟩,⟨⟨Z491,Z3980,Z491,Z491⟩,(R u32 Z1193 32),(R u44 Z2234 44),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z645,Z4051,Z645,Z645⟩,Z1470,Z2416,Z3512⟩,⟨⟨Z799,Z4132,Z799,Z799⟩,Z1712,(R Z2672 u60 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z894,Z4153,Z894,Z894⟩,Z1808,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z308,Z3931,Z308,Z308⟩,(R u85 Z1062 85),Z2028,(R u57 Z2952 57)⟩,⟨⟨Z520,Z4002,Z520,Z520⟩,(R u57 Z1245 57),Z2343,Z3321⟩,⟨⟨Z700,Z4085,Z700,Z700⟩,Z1525,Z2477,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z932,(R u101 Z1890 101),Z2793⟩,⟨⟨Z380,Z3948,Z380,Z380⟩,(R u85 Z1107 85),(R u57 Z2080 57),(R u123 Z3085 123)⟩,⟨⟨Z547,Z4021,Z547,Z547⟩,(R (R Z1339 u89 89) u122 122),Z2366,Z3395⟩,⟨⟨Z747,(R Z4104 u100 100),Z747,Z747⟩,(R u32 Z1560 32),Z2580,Z3658⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,Z970,(R u101 Z1934 101),Z2840⟩,⟨⟨Z469,Z3965,Z469,Z469⟩,(R u85 Z1159 85),(R u44 Z2175 44),(R Z3184 u64 64)⟩,⟨⟨Z605,(R Z4038 u100 100),Z605,Z605⟩,Z1429,Z2394,Z3473⟩,⟨⟨Z779,Z4120,Z779,Z779⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2647,Z3724⟩⟩,⟨⟨⟨Z175,Z3914,Z175,Z175⟩,Z1022,(R u101 Z1986 101),Z2908⟩,⟨⟨Z497,Z3984,Z497,Z497⟩,(R u32 Z1199 32),(R (R u44 Z2247 44) u60 60),Z3291⟩,⟨⟨Z651,Z4055,Z651,Z651⟩,(R (R Z1496 u89 89) u125 125),Z2424,Z3522⟩,⟨⟨Z808,Z4136,Z808,Z808⟩,Z1729,Z2677,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3821,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z899,(R Z4157 u60 60),Z899,Z899⟩,(R Z1815 u100 100),Z2764⟩,⟨⟨Z333,Z3935,Z333,Z333⟩,(R u85 Z1069 85),Z2033,(R u57 Z2956 57)⟩,⟨⟨Z529,Z4008,Z529,Z529⟩,Z1293,Z2348,Z3326⟩,⟨⟨Z705,Z4089,Z705,Z705⟩,Z1543,(R Z2484 u108 108),Z3615⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,Z941,(R u101 Z1898 101),Z2803⟩,⟨⟨Z404,Z3952,Z404,Z404⟩,(R u85 Z1111 85),(R u44 Z2132 44),(R u57 Z3106 57)⟩,⟨⟨Z555,Z4025,Z555,Z555⟩,(R Z1362 u28 28),Z2370,Z3428⟩,⟨⟨Z757,(R Z4108 u100 100),Z757,Z757⟩,Z1569,(R (R Z2589 u113 113) u122 122),Z3666⟩⟩,⟨⟨⟨Z139,Z3898,Z139,Z139⟩,Z988,(R u101 Z1938 101),Z2859⟩,⟨⟨Z475,Z3970,Z475,Z475⟩,(R u85 Z1171 85),(R Z2196 u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z614 u108 108),Z4042,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1436,Z2402,Z3493⟩,⟨⟨(R u32 Z787 32),Z4124,(R u32 Z787 32),(R u32 Z787 32)⟩,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2653,Z3729⟩⟩,⟨⟨⟨Z184,Z3918,Z184,Z184⟩,Z1031,(R u101 Z1997 101),(R u57 Z2915 57)⟩,⟨⟨Z501,Z3990,Z501,Z501⟩,Z1214,Z2299,Z3296⟩,⟨⟨(R Z668 u69 69),Z4059,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1504 32),Z2434,Z3564⟩,⟨⟨Z816,Z4140,Z816,Z816⟩,Z1756,Z2684,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u1 Z836 1) 21),Z4146,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R Z1762 u100 100),(R Z2696 u100 100)⟩,⟨⟨Z287,Z3923,Z287,Z287⟩,Z1039,Z2017,(R u57 Z2924 57)⟩,⟨⟨Z506,Z3995,Z506,Z506⟩,Z1224,Z2329,Z3307⟩,⟨⟨Z681,Z4064,Z681,Z681⟩,(R u32 Z1514 32),(R u44 Z2453 44),Z3572⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3828,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z923,Z4163,Z923,Z923⟩,Z1831,Z2770⟩,⟨⟨Z345,Z3940,Z345,Z345⟩,(R u21 Z1080 21),Z2052,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z539,Z4013,Z539,Z539⟩,(R Z1314 u28 28),Z2355,Z3334⟩,⟨⟨Z718,(R Z4097 u60 60),Z718,Z718⟩,(R Z1548 u96 96),Z2541,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z956,(R u37 Z1908 37),Z2813⟩,⟨⟨Z429,(R Z3958 u60 60),Z429,Z429⟩,(R u21 Z1133 21),(R (R (R Z2166 u105 105) u108 108) u122 122),(R u57 Z3124 57)⟩,⟨⟨Z566,Z4030,Z566,Z566⟩,(R Z1367 u59 59),Z2375,Z3452⟩,⟨⟨Z771,(R Z4113 u100 100),Z771,Z771⟩,Z1596,Z2595,Z3710⟩⟩,⟨⟨⟨Z158,(R Z3906 u100 100),Z158,Z158⟩,(R Z1010 u28 28),(R u37 Z1959 37),(R Z2884 u64 64)⟩,⟨⟨Z486,Z3977,Z486,Z486⟩,Z1189,(R u44 Z2228 44),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z621,(R Z4047 u60 60),Z621,Z621⟩,Z1447,Z2413,Z3508⟩,⟨⟨(R u32 Z794 32),Z4129,(R u32 Z794 32),(R u32 Z794 32)⟩,(R u37 (R u1 Z1678 1) 37),Z2663,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3797,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4150,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1782,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z294 u69 69),(R Z3928 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 (R Z1059 u5 5) 21),Z2025,(R u57 Z2928 57)⟩,⟨⟨Z515,Z3999,Z515,Z515⟩,(R Z1232 u96 96),Z2339,Z3317⟩,⟨⟨Z696,Z4082,Z696,Z696⟩,Z1518,Z2469,Z3578⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z929,Z4167,Z929,Z929⟩,(R u37 Z1875 37),Z2778⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,(R u85 Z1103 85),(R u57 Z2067 57),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z544,Z4017,Z544,Z544⟩,(R (R Z1336 u89 89) u122 122),Z2361,Z3351⟩,⟨⟨Z723,Z4101,Z723,Z723⟩,(R u32 Z1557 32),Z2565,Z3645⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,Z967,(R u37 Z1915 37),Z2824⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3962,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R u85 Z1156 85),Z2170,(R Z3181 u64 64)⟩,⟨⟨Z597,Z4034,Z597,Z597⟩,Z1423,Z2388,Z3463⟩,⟨⟨Z775,Z4117,Z775,Z775⟩,(R Z1604 u96 96),(R Z2619 u59 59),Z3719⟩⟩,⟨⟨⟨Z163,Z3910,Z163,Z163⟩,(R Z1015 u28 28),(R u37 Z1972 37),Z2903⟩,⟨⟨Z492,Z3981,Z492,Z492⟩,Z1194,(R u44 Z2236 44),(R u123 Z3244 123)⟩,⟨⟨Z647,Z4052,Z647,Z647⟩,(R u85 Z1475 85),Z2417,Z3515⟩,⟨⟨Z804,Z4133,Z804,Z804⟩,Z1724,(R Z2673 u60 60),Z3758⟩⟩⟩,⟨⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z896,Z4154,Z896,Z896⟩,Z1809,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z309,Z3932,Z309,Z309⟩,(R u85 Z1064 85),Z2029,(R u57 Z2953 57)⟩,⟨⟨Z522,Z4003,Z522,Z522⟩,(R u57 Z1248 57),Z2344,Z3322⟩,⟨⟨Z701,Z4086,Z701,Z701⟩,Z1532,Z2481,Z3602⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,Z933,(R u101 Z1891 101),Z2794⟩,⟨⟨Z400,(R Z3949 u100 100),Z400,Z400⟩,(R u85 Z1108 85),(R u57 Z2083 57),(R u123 Z3087 123)⟩,⟨⟨Z548,(R Z4022 u100 100),Z548,Z548⟩,(R Z1340 u122 122),Z2367,Z3408⟩,⟨⟨Z748,(R Z4105 u100 100),Z748,Z748⟩,(R u32 Z1562 32),Z2583,Z3661⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3895,(R u65 Z128 65),(R u65 Z128 65)⟩,Z984,(R u101 Z1935 101),Z2842⟩,⟨⟨Z471,Z3967,Z471,Z471⟩,(R u85 Z1167 85),(R u44 Z2177 44),Z3200⟩,⟨⟨Z608,Z4039,Z608,Z608⟩,Z1430,Z2398,Z3488⟩,⟨⟨(R u32 Z780 32),(R Z4121 u60 60),(R u32 Z780 32),(R u32 Z780 32)⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2648,Z3725⟩⟩,⟨⟨⟨Z178,(R Z3915 u60 60),Z178,Z178⟩,Z1026,(R u101 Z1987 101),Z2909⟩,⟨⟨Z498,Z3985,Z498,Z498⟩,(R u32 Z1200 32),(R (R u44 Z2249 44) u60 60),Z3292⟩,⟨⟨Z656,Z4056,Z656,Z656⟩,Z1500,Z2426,Z3524⟩,⟨⟨Z810,Z4137,Z810,Z810⟩,Z1732,Z2678,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3823,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z901,Z4158,Z901,Z901⟩,Z1819,Z2765⟩,⟨⟨Z334,Z3936,Z334,Z334⟩,(R u85 Z1073 85),Z2045,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z530,Z4009,Z530,Z530⟩,(R Z1309 u28 28),Z2349,Z3327⟩,⟨⟨Z707,Z4090,Z707,Z707⟩,Z1544,Z2485,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,Z943,(R u101 (R Z1904 u69 69) 101),Z2804⟩,⟨⟨Z405,Z3953,Z405,Z405⟩,(R u85 Z1112 85),(R u44 Z2133 44),(R u57 Z3111 57)⟩,⟨⟨Z556,Z4026,Z556,Z556⟩,(R (R Z1363 u28 28) u59 59),Z2371,Z3441⟩,⟨⟨Z761,(R Z4109 u100 100),Z761,Z761⟩,Z1571,(R (R Z2591 u113 113) u122 122),Z3668⟩⟩,⟨⟨⟨Z141,Z3900,Z141,Z141⟩,Z989,(R u101 Z1939 101),Z2863⟩,⟨⟨Z476,Z3971,Z476,Z476⟩,Z1180,(R (R Z2218 u105 105) u108 108),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z615 u108 108),Z4043,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1440,Z2404,Z3495⟩,⟨⟨(R u32 Z789 32),Z4125,(R u32 Z789 32),(R u32 Z789 32)⟩,Z1659,Z2654,Z3730⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3919,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1033,(R u101 Z1998 101),(R u57 Z2916 57)⟩,⟨⟨Z502,Z3991,Z502,Z502⟩,Z1215,(R u101 Z2304 101),Z3298⟩,⟨⟨(R Z669 u69 69),Z4060,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1510,Z2435,Z3566⟩,⟨⟨Z818,Z4141,Z818,Z818⟩,Z1758,Z2686,Z3783⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
