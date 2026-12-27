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
private def s2743821 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659958689846) (lf 57349) (lf 57349)) (lf 97318121808009) (lf 712777) (lf 3383707)) (node (node (lf 96217938927759) (lf 15772450916) (lf 96217938927759) (lf 96217938927759)) (lf 1080961229026328720) (lf 122610245099679) (lf 3342667)) (node (lf 7896026205551422750854) (lf 8523341879) (lf 1925227) (lf 92368640737296)) (node (lf 88521357631633) (lf 6241755205) (lf 811059) (lf 15771877406))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 14832853147) (lf 3178789)) (node (node (lf 1220629) (lf 139654889193596) (lf 1220629) (lf 1220629)) (lf 103366241058964) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 102815008776339) (lf 4094042145) (lf 110016824881924623630434348) (lf 10200834072)) (node (lf 1368227) (lf 6375989319) (lf 1892567) (lf 14362001443))) (node (node (node (lf 1543577607) (lf 15301640264) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 121510733455517) (lf 3457327)) (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 1062977070777794724) (lf 3375473)) (node (lf 121508719763613) (lf 97926090784102505085681668) (lf 69826572574767) (lf 138548666662936)) (node (lf 125906229436549) (lf 53331750395921) (lf 139104127525053) (lf 100066832859176))) (node (node (node (lf 40134925950983) (lf 123159664394326) (lf 40134925950983) (lf 40134925950983)) (lf 3288719401) (lf 69825498701855) (lf 3277117)) (node (lf 30238650327047) (lf 33538661785629) (lf 7047274537) (lf 3219847)) (node (lf 8191210140627843072142) (lf 1035941177349128326) (lf 132507192107217) (lf 15771861020)) (node (lf 127005338443943) (lf 51132995510293) (lf 141304224686305) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 12214689846) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 794709) (lf 3178773)) (node (node (lf 1187857) (lf 15435915366) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 1843297) (lf 3490133)) (node (lf 10330320810210796666888) (lf 69823216705567) (lf 1007723) (lf 9664266256)) (node (lf 123705863954577) (lf 14027432133) (lf 958565) (lf 11274616867))) (node (node (node (lf 4630683653) (lf 15436636262) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 68725718605909) (lf 3227943)) (node (lf 29139004497941) (lf 1396149973036711958) (lf 107598678076773038304280644) (lf 3539301)) (node (lf 981871590655615122) (lf 175925887369248) (lf 139104396091597) (lf 100065759117336)) (node (lf 29139809902597) (lf 14966989007) (lf 8523849851) (lf 15301640227))) (node (node (node (lf 4765048839) (lf 16107044936) (lf 4765048839) (lf 4765048839)) (lf 7449485359) (lf 123709890928797) (lf 3375413)) (node (lf 117108257235077) (lf 1548349) (lf 13208364209916567371846) (lf 3482023)) (node (lf 1302559) (lf 1026932878448541828) (lf 132507192058063) (lf 10940022812)) (node (lf 30239724216359) (lf 132506252353743) (lf 139104060407996) (lf 116559507521576))) (node (node (node (lf 92919001325703) (lf 15772336214) (lf 92919001325703) (lf 92919001325703)) (lf 3288703017) (lf 69825364418591) (lf 3440961)) (node (lf 84023517546408279781031942) (lf 103916399665309) (lf 7047258153) (lf 3441021)) (node (lf 2214846493) (lf 1679555) (lf 132506789224625) (lf 10940039198)) (node (lf 1384489) (lf 14765695124) (lf 3162371) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 6510157849) (lf 3277079)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11363716799950764785700) (lf 123710025212065) (lf 3211615)) (node (lf 828746454143238280) (lf 105015911309471) (lf 68727060930661) (lf 125353990062096)) (node (lf 123705863905425) (lf 15906480325) (lf 8389566549) (lf 12214255651))) (node (node (node (lf 11074084997) (lf 16107724912) (lf 11074084997) (lf 11074084997)) (lf 4094009381) (lf 68725718556749) (lf 3457321)) (node (lf 46732801187861) (lf 101717107974313) (lf 107598678076773038304034852) (lf 3539303)) (node (lf 51129505521685) (lf 680003) (lf 8855504637150434525356) (lf 116558433779736)) (node (lf 55528894275589) (lf 13893165199) (lf 8523833403) (lf 1925283))) (node (node (node (lf 13355786375) (lf 123159530176596) (lf 13355786375) (lf 13355786375)) (lf 4228243471) (lf 139103053717709) (lf 3522869)) (node (lf 117110136283269) (lf 33539064504349) (lf 1908841) (lf 3375481)) (node (lf 86441664369572614550798358) (lf 56629748359175) (lf 9372022478413690945710) (lf 10469531676)) (node (lf 56627600613383) (lf 123709085556881) (lf 1720444884832075870) (lf 126455112319016))) (node (node (node (lf 756683911430455428) (lf 125359358771296) (lf 756683911430455428) (lf 756683911430455428)) (lf 7583703057) (lf 140202833862875) (lf 3342661)) (node (lf 87421443301511) (lf 139100905971869) (lf 7047028777) (lf 3408255)) (node (lf 2214830105) (lf 1794255) (lf 9445818464107209818288) (lf 10603749406)) (node (lf 10920940892388331929636) (lf 1761367) (lf 3252619) (lf 15772057652)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 1794139) (lf 3293467)) (node (node (lf 10134659219) (lf 17046683755) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 9445746397716005126304) (lf 3375457)) (node (lf 10404369013426366930962) (lf 860289795624386718) (lf 68727060930605) (lf 138548129792016)) (node (lf 319523) (lf 1695823) (lf 7852433461) (lf 589859))) (node (node (node (lf 13221666949) (lf 17047249022) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 123709890978005) (lf 3244331)) (node (lf 99516071190675) (lf 101717040857256) (lf 129757943210180) (lf 3211631)) (node (lf 103914654638235) (lf 1613893) (lf 69826572574823) (lf 126454038577176)) (node (lf 99517145063557) (lf 1712209) (lf 14020088513050675216444) (lf 16912769148))) (node (node (node (lf 13356032135) (lf 15772319828) (lf 13356032135) (lf 13356032135)) (lf 12819243183) (lf 9298167940976811278492) (lf 3473719)) (node (lf 1237015) (lf 8389107765) (lf 57731273498665) (lf 3473785)) (node (lf 88521357615247) (lf 127008023109831) (lf 13577312605488510992464) (lf 117658213859356)) (node (lf 88859811084653856798556166) (lf 1080978823360118928) (lf 1153061708313116862) (lf 138549740404776))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 132503030833321) (lf 123710025162911) (lf 3162443)) (node (lf 118207768879239) (lf 4228341815) (lf 132506789388457) (lf 3539327)) (node (lf 6509830169) (lf 1053962173398220994) (lf 958563) (lf 117658348077086)) (node (lf 97318121824421) (lf 122060220711062) (lf 3326211) (lf 12214362166))))) (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (lf 128104984289445) (lf 5839069209) (lf 3293455)) (node (node (lf 113810124972175) (lf 131956697071716) (lf 113810124972175) (lf 113810124972175)) (lf 3691421747) (lf 122609976598687) (lf 3490125)) (node (lf 1253401) (lf 4228243487) (lf 893035) (lf 98965710602256)) (node (lf 123705863954589) (lf 7315497029) (lf 679987) (lf 131951999451166))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 14967070875) (lf 3227941)) (node (lf 29138736029715) (lf 846777897163456660) (lf 1876069) (lf 3391845)) (node (lf 120407194820755) (lf 175926021685296) (lf 110016824868412175078228012) (lf 10939990040)) (node (lf 1351717) (lf 7449731143) (lf 1892535) (lf 14362632278))) (node (node (node (lf 2617319431) (lf 15435874376) (lf 2617319431) (lf 2617319431)) (lf 3288719399) (lf 139103053766813) (lf 3178801)) (node (lf 99516339658901) (lf 12819341499) (lf 1892455) (lf 3408241)) (node (lf 8117288054694580748428) (lf 125908377247941) (lf 69826438291535) (lf 139648178307096)) (node (lf 6641602578041397330052) (lf 62127843418129) (lf 140754468831452) (lf 11274838056))) (node (node (node (lf 13745036271621) (lf 125358687682646) (lf 13745036271621) (lf 13745036271621)) (lf 62125695688745) (lf 69825364451415) (lf 3277119)) (node (lf 47832447049751) (lf 68723570810925) (lf 7584161893) (lf 3375485)) (node (lf 8191210140077751713934) (lf 4899528713) (lf 141303419347121) (lf 131951865233436)) (node (lf 100616656707719) (lf 102762974726246480931749908) (lf 141304291885296) (lf 12080185396)))) (node (node (node (node (lf 1204357) (lf 15772074038) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 696393) (lf 3293461)) (node (node (lf 82208726765350394861289480) (lf 15772467302) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3691405331) (lf 53332690051105) (lf 3211609)) (node (lf 6789122479188201341064) (lf 69823216672815) (lf 1941739) (lf 116557896908816)) (node (lf 88521223381137) (lf 14832771277) (lf 958549) (lf 11275624488))) (node (node (node (lf 4630814725) (lf 1925187) (lf 4630814725) (lf 4630814725)) (lf 3288703013) (lf 68725718605853) (lf 3309863)) (node (lf 29138736029701) (lf 1396146124410372118) (lf 107598678076773038304280612) (lf 3359079)) (node (lf 981886983952629915) (lf 1597507) (lf 139104396091565) (lf 10201096216)) (node (lf 55528894308389) (lf 16040730831) (lf 8389615707) (lf 15302156388))) (node (node (node (lf 9597689991) (lf 16912449608) (lf 9597689991) (lf 9597689991)) (lf 4228243495) (lf 139103322218701) (lf 3391797)) (node (lf 117110136316053) (lf 4094124085) (lf 13208364209916567371814) (lf 3359091)) (node (lf 52229017165851) (lf 1630279) (lf 132507192058031) (lf 92369446043676)) (node (lf 56628003282983) (lf 123709085573265) (lf 1153060608667254972) (lf 117659019165736))) (node (node (node (lf 84122371432581) (lf 131955757547606) (lf 84122371432581) (lf 84122371432581)) (lf 7583703085) (lf 69825364353055) (lf 3522881)) (node (lf 87421443301523) (lf 139100906021045) (lf 57731139051561) (lf 3539325)) (node (lf 2214846489) (lf 1794253) (lf 9445818464107210014928) (lf 92369580261406)) (node (lf 26940786663461) (lf 14295793812) (lf 3187075) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 589891) (lf 1335431) (lf 1335431)) (lf 385069) (lf 794649) (lf 3293463)) (node (node (lf 7674638256168252833928) (lf 16108052592) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363716799950764785684) (lf 1153045214564942032) (lf 3244383)) (node (lf 828750302635278472) (lf 140200551866527) (lf 62129722662989) (lf 126453501706256)) (node (lf 725166411895472272) (lf 13758931085) (lf 8389566517) (lf 12215148598))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 68725718556701) (lf 3522857)) (node (lf 46732801122309) (lf 101717107974297) (lf 130307766132933) (lf 3178861)) (node (lf 33537319477261) (lf 811075) (lf 9298240007368015970476) (lf 117657945423896)) (node (lf 88253503491431971867082756) (lf 16040845519) (lf 2072701) (lf 16107044899))) (node (node (node (lf 13355835527) (lf 125358553464916) (lf 13355835527) (lf 13355835527)) (lf 7449600047) (lf 121510330736797) (lf 3359031)) (node (lf 6641530511650192507012) (lf 68723570860085) (lf 62129454243941) (lf 3408249)) (node (lf 86441664369572614550798350) (lf 56630687948871) (lf 1974385) (lf 13087506460)) (node (lf 56628540203047) (lf 132505178579089) (lf 1720444884832075838) (lf 11275165736))) (node (node (node (lf 86321394720901) (lf 126458870415456) (lf 86321394720901) (lf 86321394720901)) (lf 91882494582086001678942224) (lf 123710025195679) (lf 3211591)) (node (lf 100615985504407) (lf 851282596235411612) (lf 132506789404901) (lf 3441023)) (node (lf 2214830097) (lf 1925327) (lf 9445818464106941382832) (lf 13087522846)) (node (lf 10920940888539839889416) (lf 6376054855) (lf 3260675) (lf 131953475846196)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 6376104027) (lf 3490079)) (node (node (lf 10403094675) (lf 17047576702) (lf 10403094675) (lf 10403094675)) (lf 103366442524836) (lf 1153045214564843680) (lf 3490145)) (node (lf 87421711769747) (lf 1144019321196298414) (lf 68726792429645) (lf 139647641436176)) (node (lf 417827) (lf 5436465223) (lf 2089191) (lf 1335368))) (node (node (node (lf 13221798021) (lf 14227767368) (lf 13221798021) (lf 13221798021)) (lf 15906218149) (lf 139103322218715) (lf 3260715)) (node (lf 117108257235091) (lf 101717040758936) (lf 129757943210148) (lf 3244399)) (node (lf 103914386186389) (lf 55530505183301) (lf 62129856897103) (lf 10201423896)) (node (lf 125906229469349) (lf 62127843434569) (lf 14020088513050138345532) (lf 17046683683))) (node (node (node (lf 7305658333200028598407) (lf 131955623329876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226767) (lf 1826911) (lf 3506487)) (node (lf 30238650343447) (lf 4094009373) (lf 7584161895) (lf 3506553)) (node (lf 105014166282395) (lf 118211393151111) (lf 13577312605488510992432) (lf 123155772080156)) (node (lf 88859811120685952352403462) (lf 5704933395) (lf 141304359002353) (lf 139649252048936))) (node (node (node (lf 17043571204103) (lf 138553498501216) (lf 17043571204103) (lf 17043571204103)) (lf 132503030800529) (lf 140202833862863) (lf 3195211)) (node (lf 118209782161559) (lf 8523341883) (lf 128108541542568) (lf 83572547584016)) (node (lf 6509830161) (lf 1679437) (lf 958515) (lf 123155906297886)) (node (lf 101716705222823) (lf 5839167561) (lf 3350935) (lf 13087719478))))) (node (node (node (node (node (lf 155655) (lf 125356540198966) (lf 155655) (lf 155655)) (lf 128105521225897) (lf 712729) (lf 3440913)) (node (node (lf 113810124955783) (lf 138553766936676) (lf 113810124955783) (lf 113810124955783)) (lf 3959857203) (lf 140202699514015) (lf 3342673)) (node (lf 18143619768341) (lf 8523341871) (lf 909419) (lf 100065222246416)) (node (lf 88521357598865) (lf 7315628109) (lf 13651140117477859147826) (lf 138549069316126))) (node (node (node (lf 4630618117) (lf 15302418532) (lf 4630618117) (lf 4630618117)) (lf 1532067) (lf 122060556427418) (lf 3309861)) (node (lf 29139004465171) (lf 1499191) (lf 59930430971941) (lf 3424613)) (node (lf 120409073901723) (lf 175926021685280) (lf 139104396091621) (lf 92369177608216)) (node (lf 29140078370853) (lf 7449862223) (lf 1761463) (lf 15033172003))) (node (node (node (lf 2617434119) (lf 876616) (lf 2617434119) (lf 2617434119)) (lf 4228259887) (lf 123709890928845) (lf 3211569)) (node (lf 117108525703317) (lf 12685107355) (lf 61029942616103) (lf 3441009)) (node (lf 8117414157133615939732) (lf 125908377182341) (lf 69826438291503) (lf 86871887822876)) (node (lf 8412490009117514285188) (lf 62127843385361) (lf 140754468831420) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 126458199326806) (lf 40134926016521) (lf 40134926016521)) (lf 3288719377) (lf 69825364451359) (lf 3375425)) (node (lf 47832446984199) (lf 68723570810909) (lf 62129454227529) (lf 3391869)) (node (lf 1318945) (lf 12175328519692063703106) (lf 132507057660081) (lf 138548935098396)) (node (lf 8486322024707362447522) (lf 121510330671253) (lf 141304291885280) (lf 116560312827956)))) (node (node (node (node (lf 1335429) (lf 131953610063926) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 696345) (lf 3211543)) (node (node (lf 82209907429036952849072136) (lf 131956831289446) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1482805) (lf 6510321697) (lf 3227993)) (node (lf 720660063086346376) (lf 69823216672799) (lf 1958123) (lf 117657408552976)) (node (lf 123705863938201) (lf 15906513101) (lf 958517) (lf 12080021539))) (node (node (node (lf 9463472261) (lf 1925315) (lf 9463472261) (lf 9463472261)) (lf 4094042157) (lf 68725987057749) (lf 3375401)) (node (lf 46732801155093) (lf 1396149973036613654) (lf 107598382910851810972958756) (lf 3424615)) (node (lf 981886983818403986) (lf 565315) (lf 139104127590605) (lf 13087473688)) (node (lf 55528088969221) (lf 14027448463) (lf 8389615675) (lf 15435874339))) (node (node (node (lf 10134560903) (lf 17046683720) (lf 10134560903) (lf 10134560903)) (lf 3154436111) (lf 123709890863261) (lf 3424565)) (node (lf 117108525670533) (lf 4094124061) (lf 13208337187768711561254) (lf 3391859)) (node (lf 52229017165847) (lf 56630151028807) (lf 140203907735759) (lf 98966515908636)) (node (lf 30239321546759) (lf 132505178595473) (lf 2089087) (lf 123156577386536))) (node (node (node (lf 92919001325701) (lf 138552827412566) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 105784551419033653416149022) (lf 3547567)) (node (lf 100615582834835) (lf 103915996946589) (lf 7584161865) (lf 3359103)) (node (lf 2214846481) (lf 1925325) (lf 9445818464107210014896) (lf 98966650126366)) (node (lf 22542605918217) (lf 120960574849172) (lf 3195139) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 1597512) (lf 1597575) (lf 1597575)) (lf 483373) (lf 598041) (lf 3522841)) (node (node (lf 1204243) (lf 16912449643) (lf 1204243) (lf 1204243)) (lf 11363716796102272647188) (lf 1013431976714698912) (lf 3277151)) (node (lf 828750302635262088) (lf 105015642808479) (lf 62129722662957) (lf 15771762704)) (node (lf 1008894837821505680) (lf 15906611405) (lf 7852564565) (lf 1335363))) (node (node (node (lf 13221601413) (lf 16913031292) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 68725718491165) (lf 3162411)) (node (lf 83418980732527781374738436) (lf 101717107875993) (lf 128108474179749) (lf 3309933)) (node (lf 51131384602653) (lf 1614019) (lf 9298226494919463764140) (lf 123155503644696)) (node (lf 88255274378863047984037892) (lf 14966972559) (lf 14020088513050675347548) (lf 16107462768))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 91277957943850287122137102) (lf 139103053717661) (lf 3408183)) (node (lf 7822122132367603810436) (lf 4094074925) (lf 7047274597) (lf 3424633)) (node (lf 86441664369572614550765582) (lf 56630687883271) (lf 62129856946225) (lf 10469572636)) (node (lf 56628540137479) (lf 132506252353681) (lf 1720444884831944766) (lf 15771959336))) (node (node (node (lf 112710479126669) (lf 15033262176) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849705) (lf 123710025162959) (lf 3227975)) (node (lf 118208171548823) (lf 1135011022429847708) (lf 128108608659625) (lf 3473791)) (node (lf 6509830173) (lf 1794243) (lf 9445818463007429755056) (lf 10603790366)) (node (lf 10920940892388331929608) (lf 6376054807) (lf 3293443) (lf 138550545711156)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 6376087579) (lf 3522847)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 103366442524820) (lf 1153045214430625952) (lf 3514795)) (node (lf 120407194837147) (lf 4228358193) (lf 68726792429613) (lf 85772107743256)) (node (lf 811043) (lf 6376005711) (lf 2089175) (lf 14227767331))) (node (node (node (lf 7231862348606289805445) (lf 14362001480) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12684992653) (lf 123709890977949) (lf 3309867)) (node (lf 117108525670547) (lf 4228358203) (lf 127558718357668) (lf 3285391)) (node (lf 121506572230805) (lf 55530236715013) (lf 62129856897071) (lf 15771828248)) (node (lf 125905424130181) (lf 62127843434513) (lf 14020088509751603462204) (lf 17046986878))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 8781505959783715618958) (lf 69825498701915) (lf 3522871)) (node (lf 30238650327059) (lf 8389107757) (lf 62129454243881) (lf 3539321)) (node (lf 8191075032088930599054) (lf 127008023044231) (lf 13577312605488242360368) (lf 125354795368476)) (node (lf 100617059377319) (lf 1744981) (lf 141304359002337) (lf 100067638165556))) (node (node (node (lf 9961593105864873598982) (lf 139653010145376) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 797232803100295312) (lf 123710025097375) (lf 3244363)) (node (lf 118208171532435) (lf 4228309039) (lf 131957033582760) (lf 85771570872336)) (node (lf 87046200935750735069642768) (lf 6241787981) (lf 1007715) (lf 125354929586206)) (node (lf 97318121824393) (lf 712789) (lf 3416479) (lf 12214403126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 6510256201) (lf 3522833)) (node (node (lf 927837190414786694) (lf 139653278580836) (lf 927837190414786694) (lf 927837190414786694)) (lf 3557187603) (lf 9371954918371161129118) (lf 3391829)) (node (lf 2214797321) (lf 8523341855) (lf 876643) (lf 9664225296)) (node (lf 123705863954585) (lf 100344827939109294114897932) (lf 1024117) (lf 139648580960286))) (node (node (node (lf 2483200005) (lf 15435874371) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 1810525) (lf 3211559)) (node (lf 46732801122323) (lf 1396149973036711974) (lf 59930162274341) (lf 3457381)) (node (lf 837756402579759250) (lf 175926021586976) (lf 132507057823917) (lf 98966247473176)) (node (lf 55528357437477) (lf 14027448519) (lf 25233883240) (lf 15033720928))) (node (node (node (lf 4764917767) (lf 1925192) (lf 4764917767) (lf 4764917767)) (lf 3288719375) (lf 139103322218709) (lf 3244337)) (node (lf 99516071190661) (lf 12819325083) (lf 61029808365639) (lf 3457393)) (node (lf 8117414157133615890572) (lf 954875284410613892) (lf 110620845065368920025317422) (lf 10469269532)) (node (lf 1368103) (lf 101553310987325458780586000) (lf 140754468700348) (lf 11274879016))) (node (node (node (lf 84122371432583) (lf 14362173526) (lf 84122371432583) (lf 84122371432583)) (lf 7583703087) (lf 69825364418639) (lf 3408193)) (node (lf 84023517438318590189256710) (lf 95509714816837451367415836) (lf 7047258185) (lf 3416479)) (node (lf 18144022470673) (lf 1695949) (lf 141303419314353) (lf 139648446742556)) (node (lf 8486322024707295297670) (lf 14765695172) (lf 141304291786976) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 138550679928886) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 794697) (lf 3227927)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11363464594523139899412) (lf 12986944728738600452128) (lf 3178845)) (node (lf 828750302635278484) (lf 96114251522628260181950494) (lf 1941613) (lf 123154966773776)) (node (lf 123705863938193) (lf 14832738501) (lf 8389566565) (lf 12080930868))) (node (node (node (lf 10000343173) (lf 16107044931) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 68725987057693) (lf 3424553)) (node (lf 29139004465157) (lf 855785096552431766) (lf 107598678058756990325784612) (lf 3457383)) (node (lf 1286173) (lf 581699) (lf 139104127590573) (lf 10201137176)) (node (lf 55528894341157) (lf 16040714439) (lf 8523833435) (lf 15436374118))) (node (node (node (lf 11208302727) (lf 117661971955796) (lf 11208302727) (lf 11208302727)) (lf 7449468967) (lf 139103322218653) (lf 3506485)) (node (lf 117110136348821) (lf 8389107771) (lf 1071984270166769830) (lf 3252619)) (node (lf 86440483642843358226989070) (lf 56630687899719) (lf 132507191861423) (lf 100066027552796)) (node (lf 56628540153895) (lf 132506252353741) (lf 69826438225983) (lf 125355600674856))) (node (node (node (lf 92919001391241) (lf 139652339056726) (lf 92919001391241) (lf 92919001391241)) (lf 7583703081) (lf 123710025195735) (lf 3293509)) (node (lf 118207768879251) (lf 139100905971885) (lf 7584161833) (lf 3383707)) (node (lf 6509830175) (lf 1695939) (lf 8892402629997261095088) (lf 100066161770526)) (node (lf 57727112241189) (lf 120960574849172) (lf 3227907) (lf 12080472116)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 12691792315561036808216) (lf 3244315)) (node (node (lf 1543675923) (lf 16913358972) (lf 1543675923) (lf 1543675923)) (lf 11363716799950764670996) (lf 1153045214564941984) (lf 3318163)) (node (lf 1269787) (lf 140200551768223) (lf 68727060930637) (lf 131951059927056)) (node (lf 303139) (lf 15906480269) (lf 7852564533) (lf 1597603))) (node (node (node (lf 11074183301) (lf 17046683715) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 86321931657363) (lf 101716973658265) (lf 130307497435301) (lf 3342701)) (node (lf 88521223397525) (lf 1630403) (lf 1957999) (lf 125354526933016)) (node (lf 99517413531813) (lf 8781650092566125265038) (lf 14020088513050675347516) (lf 16912449571))) (node (node (node (lf 13355901063) (lf 14227955796) (lf 13355901063) (lf 13355901063)) (lf 11879702695) (lf 139103053652125) (lf 3424567)) (node (lf 7822230218758660702340) (lf 4094074909) (lf 57731273498697) (lf 3449251)) (node (lf 88521357615255) (lf 98530627489893313900199942) (lf 62129856913457) (lf 116558702215196)) (node (lf 88858040197222780681601030) (lf 1080987069898670284) (lf 1720444884026638398) (lf 131952670539816))) (node (node (node (lf 918828892453707908) (lf 15772418144) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030849681) (lf 140202833862871) (lf 3293511)) (node (lf 100615582834823) (lf 1564735) (lf 132506789404841) (lf 3506559)) (node (lf 2214797329) (lf 1925339) (lf 1007733) (lf 116558836432926)) (node (lf 10920940892388331913224) (lf 52232641372183) (lf 3318163) (lf 139650057355316)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 14967087323) (lf 3293473)) (node (node (lf 84672462880915) (lf 139654083887216) (lf 84672462880915) (lf 84672462880915)) (lf 101167217803412) (lf 6913040483) (lf 3539297)) (node (lf 120407060603027) (lf 4228358177) (lf 110016382146554406048989228) (lf 86871619387416)) (node (lf 1351843) (lf 7449747535) (lf 2089143) (lf 14228414548))) (node (node (node (lf 1105927) (lf 15033172040) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 139103053766869) (lf 3326251)) (node (lf 117110136283283) (lf 4094124083) (lf 129757741613220) (lf 3342703)) (node (lf 103914654638229) (lf 55531042021381) (lf 69826572574799) (lf 131951596797976)) (node (lf 125906229502117) (lf 62127843418185) (lf 141304224522429) (lf 98967321215016))) (node (node (node (lf 13745036271623) (lf 139652204838996) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 69825498701903) (lf 3522875)) (node (lf 47832446984211) (lf 8389107741) (lf 7047274569) (lf 3187075)) (node (lf 8191210140627843104918) (lf 963883583311200390) (lf 13577312604388730732592) (lf 126454307012636)) (node (lf 96218610196615) (lf 6241820693) (lf 141304358904033) (lf 12080144436))) (node (node (node (lf 87420906365063) (lf 126459138850916) (lf 87420906365063) (lf 87420906365063)) (lf 1080961229026328744) (lf 140202833862815) (lf 3293515)) (node (lf 118208171532423) (lf 4228309023) (lf 131957033566376) (lf 86871082516496)) (node (lf 88521357631641) (lf 7315529805) (lf 1007667) (lf 126454441230366)) (node (lf 101716705222821) (lf 794711) (lf 3547567) (lf 116560447045686))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x228e0b482ff0649 0x229620784091075 0x229e42783ff10a1 0x229c20483fd10c1) (w 0x22a62d485d4914f 0x1b9c35148ab861a 0x13342c082aa8d47 0x22be3778652915b)) (q (w 0xa9a458c6e70dc9 0x6d410b830b0392 0x17ac2f886210c72 0x22ce00385e90bde) (w 0xd2245ac5390ba5 0xf9c1f485250072 0x26c09348b78b86 0x15fc1544137826e))) (q (q (w 0xa0c15448b98baa 0x1bb245ec0e31177 0x175437188bf8dde 0x23062d484690b72) (w 0x230e07580f10035 0x1faa361c8b10d85 0x23163f987f50a4a 0x216c42e852510a5)) (q (w 0x23260c38112918f 0x1b42465c49f0991 0xfa2466c6ed0dde 0x1b9c33348cf8196) (w 0x234e370867a91a3 0x1b2e30086cb0b09 0x1572326c6d70c99 0x15e42d348d589b6)))) (q (q (q (w 0x2366457864891af 0x1922343c6e70d0d 0x1a7434d46018c02 0x236e468864a8d37) (w 0x6dc0dd88810451 0xc042ea48dd833e 0x2386377866491bf 0xf8a471c5dd0b8d)) (q (w 0x22bc33243e38b16 0x1d34065875691cb 0x183630680e691cf 0x936128824d054d) (w 0xa52128c17f02b9 0x15ec14748e98506 0x32c3df428f852e 0x1bbc36042978f92))) (q (q (w 0x14942e546c18d56 0x17de2fb861291d7 0x184e3fb80cb10bd 0xd9431e86970cfd) (w 0x2fc14e48ed842e 0x23c616485c691df 0x18fe10b85fb0c7d 0x23ce32586e70da5)) (q (w 0x12ba47ac1e3055d 0x5fc08648f78b02 0x183e367860e91f3 0x239c06180c50fc9) (w 0x23ee22a83e891cf 0x192a47ec2370451 0x14a42e548ff8dce 0x193a22bc4571203))))) (q (q (q (q (w 0xa72327c6890d3a 0x2384376468985e2 0x6340bf877a91c3 0x241628785ca9207) (w 0x19a4483c6d70da9 0xc9c485c5a71213 0x243e0c6810c921b 0xfe2488c2d70ea9)) (q (w 0x1bbc355491388f2 0x24562d785d48d57 0x85a48bc44b0925 0x111c471463d8c7a) (w 0x61c23f849a9233 0x247621084969237 0x6a2a8c3af0aa1 0x3bc3b4c7690ee6))) (q (q (w 0x1de23b9c0f501f2 0x1dcc3d1881d1186 0x247e47283249187 0x1ba2490c64d0dd1) (w 0x24842dc49238dae 0x249e0b28328924b 0x16e2494c8af0dc5 0x19943718325091a)) (q (w 0xc0415386530dde 0x24a4153448d8b52 0x194e2d483010b72 0xa9a377c301054d) (w 0x1b9248fc301123e 0x24a619288d191a2 0x24ae31786d70cd1 0x123616c85930919)))) (q (q (q (w 0x1ae2496c9250521 0x151c497c36511a6 0x5bc18383269263 0x1bcc36b86569267) (w 0x24d62ea82a70caf 0x1c31c86cf0bdd 0x24e61778228926f 0xfb2317c6d70c5d)) (q (w 0xbac49c493b884e 0x24f614182909273 0x109249fc57d0955 0xa9a221c11d0886) (w 0xa0c15349418b02 0x574163831a9287 0x17ec2fc494582c2 0x17ee2d485b48bf3))) (q (q (w 0x16e24a3c3011285 0x144440649498dc6 0x24a42dc494b900a 0x253e46d8324929b) (w 0x23442db49518526 0x255628c85b692a7 0x18524abc5550b6d 0x17bc00346158bfe)) (q (w 0x144442445ef8be2 0xe0c2da45f19082 0x18ce2ff863292b3 0x8a232ec5ff0cb9) (w 0x17fc328495b83c2 0x194649b82168bff 0x12a231cc639042d 0x19f41b249378afa)))))) (q (q (q (q (q (w 0xbb417482288cfb 0x1b1e36486c685db 0xa524aec2390539 0xab24afc599015a) (w 0x15fc2ea496181b6 0x1a4b2c6ef12c7 0x25822f4c5eb0bd2 0x1b2431845eb861a)) (q (w 0x65c0cd895e8c63 0x259e17f82ac92bf 0x25a6050842707d1 0x16da4b5c3450979) (w 0xd7a4b6c59305b2 0x15fc2dc435f866e 0x192c372829312df 0xd141f745fd8bfa))) (q (q (w 0x1b9608d809e8c97 0x43a4b8c11d0289 0xbfc4a1497382ca 0x253e4a7829092eb) (w 0x1a424bbc3070ba9 0xca2348c36511a6 0x8e417a48d384da 0x25ee2d488de92f3)) (q (w 0xab24bec8d90525 0x12524bfc32711ca 0xce41f7498188f2 0x26161d384949307) (w 0x12aa4bbc46912ed 0xf9a4c3c2950b02 0x14e42e84989888e 0x263636b86f29317)))) (q (q (q (w 0x23b24c7c34307cd 0x1b124c8c5430a8a 0x132c356855b0dae 0x264e02781128d8b) (w 0x13224cac4691155 0x1b5c35249978afa 0x180630086ec8d4b 0x1aba376c98d0d59)) (q (w 0xf2424d46af8d92 0x266623c849a931b 0x266e1e484750935 0x1a9a4cec5110b6d) (w 0xbc08746a78d92 0xb0c4bc499f8226 0x1b524bcc29f053a 0x138442146d59246))) (q (q (w 0x162c42e492389e2 0x23c03849a18b0e 0x171444b407180ee 0x216c29c88549347) (w 0x23f612c88fc934b 0x157a4d3c0cb07d5 0x1272361c5b50d86 0x17e400349a9871a)) (q (w 0x26ae23783f88bf3 0x23024d6c47707f1 0x70414f48c1860e 0x26c61dc849a935f) (w 0x132a4d9c8e10bad 0x257414f49b5893e 0x2c004810092bb 0x26de29c855a8203))))) (q (q (q (q (w 0x1c5e137826d0e2d 0x157a335c66d0cd5 0x127c26649b9878a 0x16a42dc49bb869e) (w 0x1ab636b86ac937b 0x125a36bc44707d1 0xcc1f549bf88b6 0x1876336861c9383)) (q (w 0x25da4e1c5a90ba5 0xb7c3a749c58b52 0xb7c3af49c7901e 0xb7c3aa49c9911e) (w 0x13bc42449cb9096 0x6840f249cd89e2 0xd8619b836083cb 0xd221a3c335068d))) (q (q (w 0x6840f34349866a 0x14c6285853083cf 0x14d2299c50b0a65 0x67c0e245358a16) (w 0x70e0cf81c2838b 0x23f22a8c50d0aa1 0x140c29148fd833e 0x148628185208a47)) (q (w 0x75a28fc5030a3d 0x6640ed41d78332 0x7660cc81d883b7 0x6ca1abc32f06ad) (w 0xcb41a041b3832e 0x151e28285468683 0x6d2250c5070941 0x163447441b5832e)))) (q (q (q (w 0x135e26b89ba91d3 0x22da4b3c0e312cd 0x14144c848b786ea 0x22ce0cb88b29323) (w 0x1a2fac5f5000d 0x17cc00345ed8bda 0x17ce31a8216800f 0x85a31ac637042d)) (q (w 0x190412a42178c76 0xb0632f82c084ab 0xd9231bc67906c9 0x19fc1b2463b8cf6) (w 0xd9634083648c83 0x12821c3c683070d 0x1b342c244a18d42 0x1b2412a45858dce))) (q (q (w 0x186e34e861a84ab 0x181a1c3c69d070d 0x19b416046078cda 0x17ce36f85f28583) (w 0x17b231bc6df0c6d 0x1b8431a45ed8dc2 0x18ee370863a8c6b 0x18a2311c6cf0c45)) (q (w 0x1b3c33a46298d9e 0x19b6367868c8cbf 0x85a003c6bd000d 0x1a5c30142178d7a) (w 0x182e34b860a8c07 0x187a30cc6970c31 0x1a5c337461f8d2e 0x19d634b86768cdf))))))) (q (q (q (q (q (q (w 0x19022fac6970be9 0x20b400d46418d2e 0xdbe1b7801a8cef 0x6a19ac3350035) (w 0xcdc00d432b8656 0xda61b4801a866f 0x6a1bac3750035 0x209400d46798f8a)) (q (w 0x19fe40a801a8cf7 0x6a340c8190035 0x20e400d4683906a 0x1a5e418801a8d1b) (w 0x6a34ec81d0035 0x20a400d46a18ff6 0x1b26396801a8d7b 0x6a366c8210035))) (q (q (w 0x1d4c00d46cf8fc2 0x6600c83788037 0xde236fc79706f1 0x541bc400f801e) (w 0xde63d886de802b 0xcaa33bc7b10ced 0x674250432b8f2a 0x19e63c586788943)) (q (w 0x19fa33dc7ab0cf5 0x1e7c340467f8f36 0x1a0e3dc86828d03 0x1a5a346c7bd0d19) (w 0x1e8c34e46978f6a 0x1a863c986a08d3b 0x1b2235ec7af0d79 0x1e9c36646c98e46)))) (q (q (q (w 0x1b3e3c786ce8d9b 0x22da00dc7490035 0x6ac4c346df86d6 0x1b9e48583288dc3) (w 0x1cb60d588f70521 0x1d923a4c3071219 0x21023a9c2d705b2 0x19423c5c4f109d2)) (q (w 0xa4c0d48287050a 0x1a8c3964793851e 0xcd2396c59711fe 0xaa23cac0f701da) (w 0x26723cbc2ff01c6 0x1974154479f8b1e 0xa0c18689950df2 0x6ec14f47ab81c6))) (q (q (w 0x14c411f85c68f6b 0x169c47982928a63 0x242419247bd8506 0x1f8616b86e68f8b) (w 0xc1c3e2c7c50b4d 0x2ec06486788ff7 0x9c428889b88cf3 0xff4200883a902b)) (q (w 0x162c2c488529033 0x1fcc29c87ec903b 0xc1c17f88109043 0x20a6138890c904b) (w 0x2032416c90b1145 0x221a418c80509c6 0x1dd241ac84d09ce 0x210241cc77d09ce))))) (q (q (q (q (w 0x1ff245bc4e309da 0x20ea479c80509ce 0x1d3247bc85309ce 0x170a486c2d905be) (w 0x162444245318a62 0xf2424949878b0e 0x1ff24dcc47b133b 0x1faa4ddc77505fe)) (q (w 0x14c24e7c5890b1a 0x111c2e183e70722 0x1f8c27387ea93a3 0xa0c4be88bc93a7) (w 0x16c446f48bd85fe 0xde01b829a92fb 0x7460e581d10ca1 0x26d2328c45d1229))) (q (q (w 0x36c45c49d5839e 0x9bc19449d7861a 0x140c282855a93b3 0x110e240844293b7) (w 0x277608d80fd013d 0x148e32086b50a45 0x1b624efc28b0551 0x85c33049e18c62)) (q (w 0x73c26642e785ce 0xc3423085d68cc3 0x2fc068832a93c7 0x279e06783e893cb) (w 0x15fc15349e988aa 0x27b60e682aa93d7 0x226c00780150d19 0x27c629c84c893df)))) (q (q (q (w 0xc242ea49f3893e 0x24ee050893a93eb 0x22e24fbc0db0551 0x1a6432e88b9917e) (w 0x144425446998d3e 0xcb419988231066 0x14242db88948d3f 0x16a43cf48958a06)) (q (w 0xe4c01a834893f3 0xd6067814707da 0x16e21c9c48307f1 0x9242e943ed8b5a) (w 0x90c4f585ad848a 0x141c25549eb848a 0x27f62c084cc93f7 0x13324ffc2cf07d9))) (q (q (w 0x1a9c36c4a01808e 0x28060228a008d4f 0x54a501c49f0951 0xe1425841538232) (w 0x16c42ea4a058702 0x143c2e14a0785f6 0x27ee28189fa9413 0x282e28e822d0b6d)) (q (w 0x16da506c2fb0649 0xec19a4937926e 0x54e1238152941f 0x91e28e893f1415) (w 0x7da505c02703e5 0x67c50749e193c2 0xd2c22d83f8941f 0x1f603e808a9423)))))) (q (q (q (q (q (w 0x174a045c303064d 0x1abc36c43038b62 0x15241ac83b69427 0xede2418083079a) (w 0x152632086b50a3d 0x283250ac6bf0a8d 0x9a431e4a0d859e 0x5434e4a1784c2)) (q (w 0x28664348019001e 0x7d2187c663061d 0xc92331c3271256 0x19a41924a1b8cd6) (w 0x26ce4d98326943b 0x175245cc8af1171 0xe8c2664a1f917e 0x73c24f84d913aa))) (q (q (w 0x3641a583f88747 0xfac1c7834893ab 0x2c05f8a2187d2 0x24a649489bc9447) (w 0x19743584a258602 0x10bc16f894c8d63 0x254e4a98324929b 0x117e22f845d0c81)) (q (w 0x27ba256c5790959 0x25924f7c89b0032 0x22bc1544965917e 0x2fc19b4a278cca) (w 0x22e618088b89453 0x198a515c0bf07d5 0xdc14e4663839e 0x28b62d485d0806f)))) (q (q (q (w 0x170a517c075028d 0xa82518c52908a2 0x9940454a3387ca 0x36c17f82a88117) (w 0x28de1c88348946b 0xa9a51cc04906ad 0xaaa51dc2fd03a6 0xe6c2644a3d83aa)) (q (w 0x3940ec439b873e 0x2440168076873f 0x30c14e402d811e 0x57412d8086947f) (w 0x29061b8847302be 0x170a378c5850de1 0x111c1f74a438bc2 0x291e29285c2948b))) (q (q (w 0x12a2524c2c50259 0x1ac08a4a4b8a1e 0x44a527c0c1149b 0x2946033818501e2) (w 0x1f42529c5390bad 0x44252ac7c709be 0x13408a4a5781f2 0x6fc25d4a59821e)) (q (w 0x13b43eb45278a4e 0x297622385ca94b7 0x12aa52fc6ed0ba5 0x1b42530c49f09a6) (w 0xe41f44a63915e 0x27941f44a6587ce 0x299e04d832a93cb 0x299a4abc9570ba5))))) (q (q (q (q (w 0xe40694a678192 0x10841f483e70136 0xcac06683e894d3 0x47e5348421023e) (w 0x205a353c6a70951 0x178440986df0816 0x1a9c2d34a698842 0xcb42c484e30d4f)) (q (w 0x102c4094a6b8666 0x204a537c81714db 0x299c1f44a7189da 0x126253ac42114e7) (w 0x20b253bc5e107aa 0x29d45374a7985be 0x29ee20a881294eb 0x279408f4a7d8e56))) (q (q (w 0x29d4395840d102e 0x103c409411f8842 0x12ba53ac81f13cb 0x7043e1882309d2) (w 0xa7415082b70346 0x29fe199832d0656 0xa0c16c86cb1291 0x12524a4c3330662)) (q (w 0x11d44c24a818772 0x6340c38128930b 0x29ce5398a6e9507 0x1762542c4011025) (w 0x64163854d08f6 0x206a543c1290256 0xcaa544c3fd0b3a 0xf24545c019001e)))) (q (q (q (w 0x2a3e415838b151b 0x205c2228449150d 0x20ac2ef891b1512 0x23c10c8076950f) (w 0x27400c8083128a 0x292453f400b8016 0x22a412f845b0016 0x19ac45f86a50646)) (q (w 0x1b8c37487710e0e 0x5a40b987df0dd6 0x24a44a485b902ca 0x1d442c385a905be) (w 0x111c22284491066 0x20dc18084271056 0x29d45398a8f150e 0xf8a005c7f9023e))) (q (q (w 0x2c416b82930c9e 0x162c19683310506 0x2e0058a6e80ef 0x206a047c34507d5) (w 0xcb62ce811f8802 0x1b4c45889bd106e 0xb7c40984ed0b4e 0x111c22488330ea2)) (q (w 0x29cc2138a6d102e 0x2e005882f14ea 0x162c4198447102d 0x1dc3ef464f8b0e) (w 0xcac3a88817018e 0x2c04d813d14ce 0x29d453984270c9e 0xeb40b0400b8ff2)))))))) (q (q (q (q (q (q (q (w 0x4f6058829280ef 0x16141d6c6d30b4d 0xcbc33046a58b52 0xf3c54649498666) (w 0x153424285d89493 0x299e22a85c8890b 0x174a005c00b14f9 0x1b4437a85a70aee)) (q (w 0x14e426486ab0d5e 0x206c2d0882709b6 0x29ce199832f080a 0x126a53fc44714c9) (w 0x17fc3544a878796 0x614037810a8d53 0xfa41c783ea9513 0x2a3613d8092871f))) (q (q (w 0x2a3e2c282830fbd 0xc9a513ca270649 0x20ac5244a9184da 0x1bb637684c89493) (w 0xccc1978539116a 0x208c2c7869e9527 0x26c60b289b08d3f 0xfa254ac44507dd)) (q (w 0xd6c1fc4a978892 0x4a400a80ff1533 0x2a6e008844f0896 0x2a7617f816f064d) (w 0xbfc0a8861b0cb5 0x12ea32dc0db146a 0x60c24b4a358a4a 0x2a8618082a8953f)))) (q (q (q (w 0x111c2e14aa38506 0x14942948348954b 0xea41e78014954f 0x2aa624b849d0846) (w 0x2aae14185930525 0x2ab614980a107d5 0x23ea557c2d70525 0x10841f448fb818a)) (q (w 0x108c23c81289563 0x2acc2108a9a9567 0x29ac4114ab58022 0x143c00a882f0a5a) (w 0x171c2e4835b0bc2 0x4b407f82c507f2 0x2ad40088ab30252 0x29cc41741299056))) (q (q (w 0x167441b8a690602 0x1322094c72b0252 0x136c29c85a71426 0x1f7c2d0858d104e) (w 0x20bc206881713d2 0xcbc2ee85e1106e 0x29a640d881f0666 0x125c539c1390b8d)) (q (w 0x4a43958a69089e 0x279440f8a851036 0x237a094c7f90016 0x196c30d857f0dee) (w 0x36c0b582ff02a2 0x11e423b8771106e 0x45c395812908b6 0x206c4f2881f0ff2))))) (q (q (q (q (w 0x17845544117950a 0x5464d485ca8253 0x4455988fb14dd 0x132436088d48c37) (w 0x20dc383853904e2 0x17741dc83d1105e 0x5424b84950252 0x20ac1978a831536)) (q (w 0x137c1ad80110666 0xfe4409835d104e 0x15dc2d3412981f2 0x1ef232dc301116a) (w 0x1d44050858d05ae 0x233c47d8ab10fbe 0x4a42108a6d102e 0xd74409882709be))) (q (q (w 0x45c07c861b07f2 0x1fe40058a851036 0x1b4a08bc9e5103e 0x205c2d388cf151e) (w 0x16a44098a6d09be 0x16742d08837104e 0x4a62c383330662 0x20cc0948a851035)) (q (w 0x5c419241298842 0x4a60948a7c8c37 0xa4a08fc0f9023d 0x31454b46c18506) (w 0x1c1e1fc8ab30def 0x20bc55983cf0929 0x137c54980c5088a 0xd6c413810d002a)))) (q (q (q (w 0xc04383835d00a2 0x205c2ce88370b52 0x20ac200840b1036 0x1cac08f80111506) (w 0x2c094881314f6 0x20cc4f2881f0ff2 0x108c48e400b822e 0x47e0b58324822f)) (q (w 0x29f453688cf102d 0xd7600a8a488253 0x1aac211c6d10b4d 0x3bc05c809e8e0f) (w 0x247600a8a8a91ab 0xe2c1e4882b06b9 0x2476415891c86bb 0x206a383c64f0e0d))) (q (q (w 0x204c20089a98b42 0x13a43838949104e 0x4a43fc88230f86 0x45403683488e0f) (w 0x32c15b89a7088a 0x1054205872b102e 0x29e441947c39026 0x61c22387510ee2)) (q (w 0x102c3958817031a 0x1f0c40984e7082a 0x193c3fc88230e0e 0x3e454c464f8252) (w 0xcac3e1c4750e0f 0x269c46a891d068a 0x205c40d8439088a 0x105420584010e56)))))) (q (q (q (q (q (w 0x2c094864f1026 0x90612085328253 0xc8a327c46f0849 0x11c421249498602) (w 0xea41d585d893cb 0x20dc19688128757 0x169c36985850b52 0x163414183330662)) (q (w 0xcb653884471066 0x137c20089a9104d 0xcc435245859026 0x20b43b846a58666) (w 0x206c202872b1236 0x1a9441b85df0b3a 0xb94196882f0b0a 0x111c22488330ea2))) (q (q (w 0x1616537858d0506 0x10e41ae832d105d 0xcb62c28a6d102e 0x3e40778a650655) (w 0x1004395881b07f2 0xea41d38813082a 0x137c2d088268657 0x1d443b882d7105a)) (q (w 0x11d424a818d030e 0x1054200872b1036 0x204c196832b0b1a 0x1bc4455432b8fbe) (w 0xd7619983310b52 0x16343de82c90b91 0xe441a1882309ce 0x1b5c40983e70142)))) (q (q (q (w 0x24741ae88330b0b 0x11dc2378771106e 0x116c542881b08f2 0x1f7c196858d0506) (w 0xd763fc81290656 0x1ef2352c4251239 0x204c41184e705b2 0xfa41f380a10686)) (q (w 0xd74212891d0b1a 0x4a43ef832d0656 0x1612378c00b0ff2 0x1bc441986a5065a) (w 0xcb4005832b06ba 0x29bc3fc81290fbe 0x4a616e89548017 0xcae13883c50ab9))) (q (q (w 0x20ca196c23f0a65 0x9bc2ae435d8d3e 0x161616c85bc8a67 0xfa234fc2d90521) (w 0xbc447546a5818a 0x13ee0f484fa8de3 0x29d2395c1750649 0x364155400b8016)) (q (w 0x1724287855e8ea3 0x1fe62f088ea8ee3 0x206a40bc44507cd 0x2c40984010b4a) (w 0x208e2ee85c29037 0x32c14f4827888e 0xcc01c8110905f 0x20de1b584869067))))) (q (q (q (q (w 0x22ae0dd80b9053d 0x2172475c2d90649 0xfee425886d07f6 0x5400780190d01) (w 0x31c340491d90b2 0x9d410749558172 0x106c1b2420f83c2 0xec0e149a9870a)) (q (w 0x8e625c82391493 0x1324266824f03ad 0x5ec0b786fe94d3 0x29be2bd82a894db) (w 0x29c605380b30bf1 0x3c00a80190d91 0x10ec3274a758e7a 0xb1e163812c8c9f))) (q (q (w 0x29e626f84ed1119 0x23e253dc2c30451 0xb1c0ae48f981e2 0x3944f681b4858f) (w 0x18f431c85f50c46 0xa4411985bc93db 0x29f645888ff05c6 0x164c0cb819b0d3d)) (q (w 0x1e7420587988d3f 0x2a1620087989507 0x5a43e24a8b8f42 0x10043d04a8f85be) (w 0x2a6620787989527 0x284e2d38a130995 0xc9254dc1690ff5 0x6440484aa982d2)))) (q (q (q (w 0x14943d4409187aa 0x2ace2c385890f6e 0x1eea545c5a51515 0x2a943ce4ab58b3a) (w 0x2a962f0858b1566 0x1e263c484f10f31 0x28d2559c447119d 0x134427387a90376)) (q (w 0x2ad23c4c7890f32 0x1ea60cd81990dde 0x1ea455ac8af0845 0x2a2c3c88aa50f12) (w 0x196435784ca8f13 0x1eb4377853909b6 0x1ecc2ce85a10f76 0x6740cd81990f12))) (q (q (w 0x1e645498a8b0f22 0x1ea60f482ba8f13 0x1e243d9ca990f49 0x1eec1a589ac8f13) (w 0xaac37784cd01b2 0x66c0cc88af0d56 0x195c2e9419d833a 0x2a4e1c88346935b)) (q (w 0x1b42544c2b71511 0x1edc2c385a7033a 0x1e8454587910f12 0x137c3cc419d950a) (w 0x16843d687b3033a 0x1e320ceca850f42 0x169a34fc19d0d3e 0xb24482478989de))))))) (q (q (q (q (q (q (w 0x1eb605089828f33 0xc923d9c3a90939 0x1b408a4905860e 0x1d1c47d8a829307) (w 0x1e462d287908e8f 0x2a0e29483cf0ae9 0x126a0a8c44b02a1 0x1e72545c19107aa)) (q (w 0xa544af80a10dae 0x1e342c681970336 0xb243fd479d833a 0xb5c3a387b692bf) (w 0x66c32482910d3e 0x6743c6858d032e 0x22bc3778790832f 0x66c0cc8197033b))) (q (q (w 0x6720cbca850f42 0x2a143d0819b0332 0x104c3ce87a48333 0x664324869f0f6e) (w 0x1e820cbc1970e42 0x65c3dd8a850b3a 0x66619984a0832f 0x25520cdc3970481)) (q (w 0x177c4dc419d8196 0xe5e26a89b48483 0x26a2107c4f7041d 0xadc45544a18a06) (w 0x1b7e21f86de8d3f 0x2052390c4d313e5 0x5b404544e589ca 0x1d1e2ee89d08117)))) (q (q (q (w 0x2532291c5030a45 0x136c32d478d82ea 0x1e462c687e08cb7 0x24da370c5970dc1) (w 0x8ac123479d8b1e 0x1e862c687bc848f 0x1bc2123c58f048d 0x248c52a46f1889e)) (q (w 0x1ede0d882948f4b 0x165c14a86a9095d 0x1eee4a084ca8d53 0xd22122c249048a) (w 0x172a3dec03b096a 0x28fa295c52b05de 0x3bc34647e1856e 0x344514481581f2))) (q (q (w 0x22ae0638a4c81a3 0x24de07780b9021d 0x22dc44184e71091 0x24fe49f879e9107) (w 0x25061ff840f1079 0x125a246c2830919 0x113c2e447b38f66 0xf3c2268498929b)) (q (w 0x90c127855c92ab 0x96c11e8a7a9353 0x57c1288143028a 0xa9c02280e68287) (w 0x1641fc41458552 0x1441fc423d80aa 0x23342d34251809a 0xe0c28a88ec84b7))))) (q (q (q (q (w 0xe0e0cb84af0956 0x23362d784630ba1 0x65c231846711d9 0x1bac33583229373) (w 0x26424e8c12904d6 0x65c3c94991832e 0x7460cb81d08f27 0x1a2f4c1970bd1)) (q (w 0x65c2f64007832e 0x17e60cb85f88bdb 0x17d22f7c1970bdd 0x65c31e45f5832e) (w 0x18fe0cb863e8c7b 0x17ca31cc1970c71 0x65c31a45f3832e 0x85e0cb82168c6b))) (q (q (w 0x285a476c19711d9 0x65c17349f3832e 0x285e0cb8a7085cf 0x47a0cbc19713d9) (w 0x23ec3af411f860e 0x258c0b7895093db 0xc1c23085d50aee 0x17d431581d89453)) (q (w 0x38412784c50c57 0x118445c8947012e 0xad43fe4a4d915e 0x65252ac40f0e5e) (w 0x3ec088810f00de 0x1224452894111f6 0x103c397840f0ffa 0x103c5268a551096)))) (q (q (q (w 0x175c0a4881b0b4e 0x11842ea85771152 0x199401381e90142 0x28a41928669120e) (w 0x2956209816f060e 0x15dc52a864d0521 0xc1c23089630baa 0x1936183816f143a)) (q (w 0x1f02243c41f090d 0x29343e58a1d8b4a 0x293640d85a707fe 0x103c52ac5a51079) (w 0x7bc4a1840f0ffa 0x175c52685a707fe 0xc1c23085d50aee 0x19a44838665115e))) (q (q (w 0x199c47f8291004e 0x258c0b7864d064a 0xc1c23085d50aee 0x17d431e41ef9452) (w 0x19b6336867c8c9b 0x1aee2a385ef0d75 0x7bc50dca1b0df1 0x15ba0f7c16f060e)) (q (w 0x189211bc23b046e 0x54a514c1b50bea 0x17d42f7863d0c2e 0x18e431481d682a7) (w 0x3c00a86cc83af 0x27ca30bc8770032 0x2936192832905f2 0x151418589ad1285)))))) (q (q (q (q (q (w 0x6ac14a4a7183a6 0x6860d0895a94f7 0x944086495b899e 0x1a3c21b4a8581f2) (w 0xd841fc44378c6e 0x9c51446378b42 0x1562347c2910526 0x22fc29f85d1073a)) (q (w 0x174636c86c70da2 0x26ba514c2490a8d 0x12524d7c0c70566 0x228a1cac395071a) (w 0x2a6617f82a911ca 0x4f62cc82d70279 0x206441e840b109d 0x2ade2058846954b))) (q (q (w 0xd7a55cc50b0b89 0x284474435f80a2 0x3640f6810b1577 0x17414182a91286) (w 0x2afe065829c957b 0x2b0608980990229 0x2582561c1cf1285 0x16a445a4961839e)) (q (w 0x22a42328990958b 0x3e433b4ac78ba6 0x23b2564cac10226 0xc341564acb8a32) (w 0x3ec3c0880b039e 0x7d2566c0d901ea 0x32408a4acf839e 0x2b4e20d88ec95a3)))) (q (q (q (w 0x1d8256ac415108d 0x12ea533c89714ce 0x142c2e14ad78346 0x6ac25d888095b3) (w 0x2b6e28581f70346 0x292625d8a490971 0x19da56ec0a10f41 0x4b256fc0b9018e)) (q (w 0x264a570c0c30172 0x5a43a4405580aa 0x2b8e20788769327 0x2b9607780bb0221) (w 0x211a573c9070b4d 0x2bae4348ae98802 0x14c4a24aed8b42 0x6040964aef80ae))) (q (q (w 0x15c0298aef02c6 0x89c18d83770022 0x5ac3a4412d8446 0x220446e84ba82c7) (w 0x60628582270446 0x1b74368865d12c9 0x25964a6876091bb 0x2bc6449827b0e29)) (q (w 0x224c2f38ac51345 0x21dc0bd871504f6 0x1734576888b0a16 0xe6c51d88ec8bcf) (w 0x15f42d7837f046a 0x26dc2ae83030afe 0x140426d8539116a 0x2bb4445825f1056))))) (q (q (q (q (w 0xc0445f86ab115e 0x225c16c87f086ff 0x1d8439e894d0fc2 0x9ec38a817302ee) (w 0xb242f3837f1126 0x142c1808949064e 0x1b7433588bf04be 0xaba1cdc6d90d8e)) (q (w 0x299a2f3c2b501e6 0x142c16482d705b2 0xfde1fb82ac8fc3 0x268e11882350955) (w 0x97c4a4859d1135 0x1a449b867694cf 0x102c4d3885895e7 0xdb403688470692))) (q (q (w 0x2bde56a873c95eb 0x11244f34af595ea 0x32c52b867693cf 0x2adc42c4a5795ca) (w 0x6e45758a57156f 0x2b5439e82b7041a 0x6060c084a315ea 0x202a52bc4df108d)) (q (w 0x19ac5338af58b4a 0x1f8452b85a70dba 0x1fc42c68aed1116 0x60655b8aeb0302) (w 0x299e16582d50c7d 0x128246dc8db0645 0x26f40ea8543142e 0x174c46f82930b6e)))) (q (q (q (w 0x22fc47f88b11286 0xc8c3328667115e 0x16a42cc83010506 0xb641474af985b2) (w 0x73c4fe86ee95f7 0x1b4435586dd0cba 0x202c567836313fb 0x211c20088690b4a)) (q (w 0x169c36e863304be 0x15ac2f088970b0e 0x1434285827d07aa 0x21dc111821f04fe) (w 0x2bb444587d509c2 0x17b430643638302 0x103c423460d8516 0x15aa1b1c36315fb))) (q (q (w 0x142c28683d50bbe 0x9fc1b1889b15c6 0x88c10f818104fa 0xb7c3b04181908e) (w 0xd8e2c485a684ff 0x21da571c59d15d5 0x1b4257fc47915fa 0xe6e571889b0736)) (q (w 0x13e4068812d0501 0x1fc442c8881053e 0x16342c5858907f2 0x80c57f839b0b4e) (w 0x134411187b1043e 0x3461528ae30302 0x2bb41b9812d06c1 0x87c13e82a515c6))))))))) (q (q (q (q (q (q (q (q (w 0x344096c3f90446 0x15ec2bb89348407 0x116c140c8dd0b4e 0x1f540e782030737) (w 0x222c0c084d101a2 0x2b8c44d830115da 0x2b3c083832681a3 0x196445786310cca)) (q (w 0x225a083c1cf055a 0x161c43b885914fe 0x80e2d38413081a 0xc9c1bf817715e1) (w 0x1b6433586c71292 0x1f5410186dd0da2 0x3fc39e8677020e 0x34406c80f501fa))) (q (q (w 0x222c0c084d104be 0x2b8c44d830115da 0x116c0e788dc81a3 0x15a413d849b0faa) (w 0x21dc44987150ace 0x24cc1bf816502da 0x19ac3638949064e 0x97c36e86d10db2)) (q (w 0xc04576888b0302 0x1f5207ecae31136 0x196c0e7889309f2 0x199445788bf0dde) (w 0x27a43b08169064e 0x225c3f888591102 0x161c2c6858b0b12 0x97c07e85a70af6)))) (q (q (q (w 0x2bb4445818109a2 0x3f6571889b0602 0x15dc49a845b0259 0xc0426885a70af6) (w 0xaec07a8ae31136 0x8143ea81cf054a 0x60407e878101a2 0x2372083caed1116)) (q (w 0x41c4fe812d9422 0xaec3ea80f5039e 0x3f43c080d1040a 0x60426882a50602) (w 0x2b8c44d8aed1116 0xfda068caeb15ea 0x1b744fe88dd0cba 0x79a07ec1cf0602))) (q (q (w 0x156089805501f6 0x1004083c5a510d1 0x88c0f28181908e 0xa8a0f2c0d115da) (w 0x1fc40658ab305ea 0x5940c687610f22 0x21a443b885900aa 0x137c200840f0816)) (q (w 0x97c1138223043e 0x2b5439e8aed1116 0x7940fc81fb03fa 0xd8202ac84701a2) (w 0x16a42db405980b2 0x796037871481a3 0x7e628a851311d9 0xa420fdc3bf0abd))))) (q (q (q (q (w 0x198a0fec1ab0b2e 0x24ac0fb42038602 0xaee0298360840b 0x26021bfc3f902c2) (w 0x17cc35943f78892 0x7460e884cc8acf 0x12ba2b4c5f513e5 0xc0a32cc1ad067e)) (q (w 0xbc44a6466385f6 0x7342f746b38a16 0x9bc2af473d8c72 0x211e13783228f63) (w 0x22062d5841b0b69 0x23b2495c44715b1 0x16a44c54933845a 0x161c12d88a8926b))) (q (q (w 0x262e13583229303 0x189a4f4c50b097d 0xdf42af49f38c6a 0x16d41be855895ab) (w 0x1b1c36988b10a2e 0x27cc0ec437d8db2 0x18f24f9c5410ab3 0x22d256cc30505f6)) (q (w 0x32c0874997932e 0x5cc1924aeb90b2 0xfe4577863695e3 0xdcc07a818708f2) (w 0x2b22577caf70446 0x64403782b71156 0x20a413787150faa 0x17844494ac995ee)))) (q (q (q (w 0xc9c1648ab91592 0x2bbc3c081691146 0x162c2d386dd0cd6 0x2ba44348ab310b2) (w 0x2bdc0c0880b0602 0x225c35987610b9a 0x61c1fe8aea8d67 0x22fc4e2878101e6)) (q (w 0x1acc2c385a70da2 0x41e0838af70566 0x26e428b8ad50b69 0x20ac2808323059e) (w 0x1b6436386dd0cd6 0x150436988b10252 0x1b4445f85a90ba6 0x125a3b0c5870b4e))) (q (q (w 0x1d842aa85b5084e 0x16cc2e685530bc6 0x16a42e986d31162 0x161c2d386d1117e) (w 0x13cc51145b588b6 0xf54035856f0cee 0x32c086804b010e 0x142c1b982230a1a)) (q (w 0x88c4a28af700aa 0x1aea025caf7030e 0xa2c0e481cd003a 0x3c415482ad0cee) (w 0x216402580d901d6 0x20ac07e888b07fa 0x116c36e865d0b9a 0x224c2d485d3074a)))))) (q (q (q (q (q (w 0x26543c081870b6a 0x1b4445f897b15ee 0x202c18085870b4e 0x21a025c6b3020e) (w 0x88c544810b00d2 0x2b8457b82b706e6 0x2bdc1bb894502be 0x21e11182270636)) (q (w 0x71c03681b9040d 0x3ac07882ad0cee 0x1f5415b808701b2 0x26543c081870096) (w 0x19742e68af700aa 0x25ec22d83010dba 0x1b4445f81071016 0x12e35985870b4e))) (q (q (w 0xd2c4fe85a11115 0x21c1fc87d500ab 0x116c2e680f5030e 0x22fc083880b12f6) (w 0x1acc2c385a70da2 0x21e57b804b10d2 0x25ec22d805507f1 0x41c405804b10d2)) (q (w 0x161c2d386d1117e 0x267c57940558d66 0x1543ea82b70226 0x15657b804b10d2) (w 0x18e42a382dd13a1 0x7342fc85ef0d7e 0x161c4158501159a 0xaa414582890b52)))) (q (q (q (w 0xc0406c82ad049e 0x3e40778677003a 0xadc4c1420795ee 0x2b7c33b82070faa) (w 0x197402a80f901de 0x174c4bd83a50dba 0x16a4083880b0602 0x161c2d386d1117e)) (q (w 0x2bdc02588690d66 0x63413f89048097 0x21c3c0804b02ca 0x169c36e866b15ee) (w 0x1d22025c6b30b0e 0x6443c0871504e2 0x163457b8165030e 0x43202ac04b0fe2))) (q (q (w 0x2524050827103ca 0x3643358af70f42 0x1b7432e83010552 0x21e141858d0b4e) (w 0x41e16482d712c9 0x224c2f0892b156d 0x81e4f985d683cb 0x1fc42858107010d)) (q (w 0x13fa043c0550096 0x2b6c3f0834713d2 0x267c55e89490386 0x21c3ea82b904de) (w 0xdb410f855300aa 0x2bdc2ff86330cd6 0x197418082a901b2 0xa0c2c685a70dba))))) (q (q (q (q (w 0x12c3f885a51016 0x225c574886903ca 0x285c21b405590ee 0x106c25080450262) (w 0xaa42e98325074a 0xc044a3897b0f42 0xe140c0880b0506 0x16a416c85b7137a)) (q (w 0x197445888bf00aa 0x1b7436986d10cd6 0x163441585010b4e 0x12e43b804b0fe2) (w 0x226a02ac0cd0c95 0x12e52b804b15c6 0x12e0258aed1115 0x132a043c26d0f21))) (q (q (w 0x3942f741078afa 0x79617c86388303 0x87e19181eb1285 0x1842025cafd0095) (w 0x2a42003c145000e 0x2cc2f7414582f6 0xe941ce855c8447 0x9fe28e85b6844f)) (q (w 0x157a1a3c5e10de1 0x167c448436d84e2 0xb5c14743738b46 0xa3a1cec1ab06ef) (w 0x9fa250c2d5035e 0xacc344427f85ba 0x9bc4ed44ff8186 0xd4c0e588ec8a03)))) (q (q (q (w 0x7e00f8a0a8a17 0x14363a082b3101d 0x14760c381910dfd 0x16d60d282d5051d) (w 0x175a2d8c5b113e9 0x69445945f98a82 0x19f2308c1ab0506 0x1c0a325c4310852)) (q (w 0x61c3a246778122 0x694170828e8d13 0x1ace14286ca85c3 0x1aee3f485e10fe5) (w 0x1afe407859f1141 0x1bc640185e11019 0x8a238ac0df13bd 0x12c17642298096))) (q (q (w 0x1d8602588fc85db 0x3a3c0c04b1271 0x12c00a400f8096 0x660258018802b) (w 0x256a0a1c04b0285 0x12c0d047d58096 0x68607586828097 0x18f23f0c00f0d9d)) (q (w 0x6435047f185fa 0x64341480b801e 0x1a5610b86949057 0x643f0c0150fc1) (w 0x21a624f84aa90b3 0x58218bc3170451 0x2160788085058e 0x20aa163c57f0521))))))) (q (q (q (q (q (q (w 0xc8a415c00f002a 0x21de148868f0456 0x222e16582d50c79 0x16e2449c2df0e95) (w 0x67c14f42c7858e 0x6441ea8a8c912f 0x240c344875a9137 0x5fc0c286fc8d13)) (q (w 0x1d140c586fe9167 0x1bc08a48b39166 0x240e28884b091fb 0x1b3247ac0f711e9) (w 0x8a2495c0b70182 0x8a249cc27504f2 0x1e5a188c3150622 0x5400d495b8506))) (q (q (w 0x50a4b2c00f0032 0x6bc14841438236 0x64437e41af85aa 0x544054983831a) (w 0x265612581d89017 0x12ae0d1850f0955 0x174a0a1c0eb0285 0x5c0a149d18a82)) (q (w 0x276e11982908287 0x277e2e98a290645 0x156a4f4c5ad0645 0x1a433f49f38a82) (w 0xa4c11881b493eb 0x61c0874231852a 0x66c01e4a0b81e6 0x14443f9403d8982)))) (q (q (q (w 0x2407b80d48337 0x1e044bc40998132 0xf5424e40d5853a 0x48c52044c18bc2) (w 0x285e2f08a4692f3 0xa8a514c25902c1 0x1c22176c0c305da 0x16b44f94a4182ee)) (q (w 0x12ec01c8a92948f 0x295e14f8039897a 0xaa4544c57f0ba5 0x2b2a546c65d117e) (w 0x113400c4a938a2e 0x15f41c14ab7887a 0x2ae612785d28707 0x1f8255ec44f153d))) (q (q (w 0x21623f0c43d156e 0x27a2564c43b0896 0x3c40d049e9860a 0xd3e1a787208343) (w 0x2b2e33585ff10ed 0x79a52fca5f1369 0x10a4476425784ae 0x159c28f4acd8862)) (q (w 0x2b5630f863c8acf 0x2a7a56dc3cf0939 0x7543264a9f88fe 0x99613289b28c9b) (w 0x294a3f8c2f90fe1 0xc842af49b3860e 0x18460d4861095bf 0x1e4a561c3011585))))) (q (q (q (q (w 0x1e6437042e185c2 0x14fc1c146e1851e 0x16c42eb85d50a82 0x1e664e687c68707) (w 0x6400780150cfd 0x136626c886895c3 0x258a434c54f0ad5 0xc4c18b4ae391c2)) (q (w 0xc5e27984ba8627 0x14c2574c5f51115 0xb0c179438d871a 0xe361c685c28587) (w 0x26fa09ec2830279 0x6941484531831a 0x2b8e571895095d7 0xa4a030c06103e9))) (q (q (w 0x2bb6141830111b6 0x2a0a47ac2b511e9 0x161c2fd4a838bc2 0x140627785008bf7) (w 0x226a1fbc18307ed 0x1634360489b80de 0x1e262c387888d83 0x26da3dbc5970f6d)) (q (w 0x138456749b789b6 0x16562ca8658959f 0x240a0d7c597035d 0x164c2c246598b1e) (w 0x240e00889788b0b 0x2124bcc59314f9 0x140c54940858022 0x7e628181f894fb)))) (q (q (q (w 0x352122c1d30489 0xcbc28540d5912e 0xbc4067829c865f 0x2161b880848a17) (w 0x28fa0a1c0b70285 0x5944df489785e2 0x28fe23489b2937f 0x1332549c2350ab5)) (q (w 0x7c2358c2a70d62 0x2b8c1924aef89ba 0x2bce1e5849895c7 0x22d2514ca291289) (w 0x1e2c3e34af5820e 0x2bdc27387ce95ef 0x296c3cc47cf8f16 0x8e418b4799939a))) (q (q (w 0x221c26a88908473 0x296e3c085c6862f 0x2bde27384d51085 0x2bdc42084df10fd) (w 0x83c1af87d495ef 0x1a3a107c2210a96 0x2a8a10ac2150596 0x136c42147d581b2)) (q (w 0x1a8c3704afd9092 0x76a370c1ab11fe 0x8e43fc40438086 0x12520edc4f30a4a) (w 0x152c2b942398796 0x2c0618289d095ff 0x33603980cd028d 0x51e23e808302c1)))))) (q (q (q (q (q (w 0x2c0e119822b0abd 0xc3a582c4010e5d 0x113c3ab4217842e 0xb6c31e430f888e) (w 0xefc1c34b07859a 0x2b8a19dc5130676 0xc843b84387860e 0xa1414947718592)) (q (w 0x2c2e1e5891c9613 0xb54147822b0651 0x29ee2cb8a7a961b 0x2bb616a826b15d9) (w 0x3941fa8a07040d 0x81e1808aa3128e 0x251a587c4051609 0x29da1cfcaa3073e))) (q (q (w 0x6419a4a77831e 0xd141a18379002a 0x6ac0d281969623 0x65e152800b0506) (w 0x69621f845110b1 0x18aa179c2c505e5 0x251c072826f04ce 0x19743358aa31292)) (q (w 0x18e4314839e9627 0x17a430480b4873f 0x7244a145e99036 0xee43d846098616) (w 0x2c562e1849d0a1e 0xa4c170857f1601 0x2c5e05285f485c3 0x2c6605d80c90d99)))) (q (q (q (w 0x1a8400d82d70d81 0xa440138b129637 0x17fc141858d0d82 0x2c4e32e8aa301be) (w 0x2622405c3cf1015 0x3c00c8379066a 0x1ecc36f83cf002a 0xde62f08447093a)) (q (w 0x1b8637087ad0e59 0x1eb639687ad051d 0x262250ac63f1429 0x23ec3ad4b1d8692) (w 0xc3c3d9891c963f 0x2c8616482d702a2 0x12fa46dc8db03f9 0xb5c3a74a339466))) (q (q (w 0x86410e83189647 0x2c96200883e8633 0x111c47884470dc1 0x2c9e0c883788dc3) (w 0x12ba594c4011099 0xcf627581ad067a 0x12be21f84510c2d 0x100436f8a3115c1)) (q (w 0x111c1208b289463 0x111c5328b1c8483 0x233c47d82f2963b 0xbce22388e313ca) (w 0x6341d588cf0585 0xb0e23d87b30926 0xe321d5ca7915f9 0x111c2e3438d888e))))) (q (q (q (q (w 0x29e61ff8b2493cb 0x9de10c82770059 0xc9a526cb071499 0x293417e8afd84c2) (w 0xb6041802c949b 0x162426c81eb072d 0xe5e1828afc83d7 0x7aa021c04303e1)) (q (w 0x1b4c35189b70a72 0x1b6436386d10d56 0x85e129821683d7 0x1b643638a09136d) (w 0x14ec1a988ca84a7 0x9de040827686a7 0x136616d82690651 0x1e8229dc06b0cfd))) (q (q (w 0x17a2465c1350262 0x93c1cf4a09804e 0x37c0c0439f8bae 0x60617c863481bf) (w 0x1d8a57ec4e70eb9 0x2bfa583c75509da 0x213257fca5b04ea 0x1f8a592c89109be)) (q (w 0x34a595c7ed09be 0x3f42d34b2d8136 0x2cc65598b0e965f 0x1ff2599c4010fc5) (w 0x10043e34b358802 0x1c0c3708710966f 0x23c437346e18bc2 0x1b4c59b86e104da)))) (q (q (q (w 0x178422389cf0b4e 0x285c1bc819102ca 0x1e9453c8b0f088e 0x2412370ca791662) (w 0xb2449348f191e2 0x249e13788e3162a 0x1b1c49382531099 0x169c36e86d90cd6)) (q (w 0x21243f1826f0b1a 0x111c3cc84010f8e 0x29e45988a790dc2 0x2334331832e84a7) (w 0x145428987210996 0x1b440f586ab117e 0x162424f85390b4e 0x21244228841109a))) (q (q (w 0x1b843cc84010f8e 0x7ae53c82530bba 0x12e2197c1910929 0x11f423985139622) (w 0x143c1dc8187092a 0x28fc4db85330eea 0x1b4436c88bf0d8e 0x249e29c826f088e)) (q (w 0x163458ac8cf0fc5 0x213422389270b4e 0x10043e38b0f1092 0x1e6412985dd03d6) (w 0x7ae53c86e109fa 0x7ac129c4011085 0x1b86309874283d7 0x249e3fe834f1019)))))))) (q (q (q (q (q (q (q (w 0x28f2554c2d71551 0x1fc431c85f501be 0xd3c3ba40df85f2 0x28c21a7c7830f0e) (w 0x23c2120c5e10482 0x11a407188b90cca 0x5940c382410eea 0x100422385e106f2)) (q (w 0xfd452988488fe3 0x1b4432e88bf1546 0x10042c685a70dba 0x38c45c4a318602) (w 0xfcc52948b988d2 0x22fc42483f38e42 0x169c598c6d10d56 0x210418084010b12))) (q (q (w 0x29e43f88747109a 0x23c23f8cb0f0802 0xde40b285e1088e 0x16242d386dd0cd6) (w 0x61c20087751082 0x29e41208b0f06f2 0x111c46787f691e3 0x29e43a38b289673)) (q (w 0x135c33f4b3b91e2 0x267c08781c70176 0x3cc2f382b511ea 0x17341a78927030e) (w 0x1b4435582f7060e 0x2cc21a7c5890b4e 0x16241a785a70802 0x179e2008840869f)))) (q (q (q (w 0x9ac4db434f869e 0x23341aa81d703f2 0x1b1c3908353136a 0x1b4436c86ab117e) (w 0x169c18282fb0a72 0x1cfc39d881b03d2 0x22fc1f943538b12 0x16241a984230d56)) (q (w 0x2cec1a787370e7e 0x29e40f587f111e2 0x285a1a7c40515ee 0x2c444c44353888e) (w 0x238c2ee82c305e6 0xb0e413852f088e 0xd3c53c8b29161e 0x3244fa88c885e7))) (q (q (w 0x1dd450580f30176 0x21243fe8a3f056a 0x22fc17984011462 0xd4c2c685a70da2) (w 0x2c3c0f5834f14f2 0x137c1a9883e83d7 0x100458a42f38756 0x111c1ff82f303d6)) (q (w 0x7ae587834f14f2 0x1d1a10ac2850429 0x7ac12942418482 0x21c4273883e83d7) (w 0x3141ce875485e7 0x21043f186d70142 0xc14191434f8f8e 0x17fc200834e86ab))))) (q (q (q (q (w 0x2c3c4e785a70dba 0x1734120434f94f2 0x281c1cf424194f2 0x251c18081af07ea) (w 0x1f8c42682831546 0x9042008841108a 0x22fc0f481eb0986 0x1b74368865d0bfe)) (q (w 0xd3e1a789cf0b4e 0x10041cfc5a30ff9 0x2acc1a781eb07e7 0x296a1a7cb0f14f2) (w 0x82a110c2250442 0x133c107835f0532 0x2bfc49c854b0792 0x171c559872314b6))) (q (q (w 0x14ac110804b09ee 0x2b8a025c5e1088e 0x11a418384011222 0x1b5c0508241106a) (w 0x5940c681871072 0x2c3c4e789d306f2 0x12c1a7888314f2 0x220c53c81eb07e2)) (q (w 0x12e202834f0f9e 0xe7a107c0970bd1 0x212440d84c31626 0x169c36e82c3109a) (w 0x76c3f1858d0f32 0x12c53c81eb088e 0x1d520edc401161e 0x1f8c0ed82d70d4a)))) (q (q (q (w 0x10045878a79088e 0x29e42238b0f119e 0x1be446c820683b7 0x16345898aed0d82) (w 0x3143aa82d7073e 0xb0c42686d70142 0x10044228b151092 0x111c2618b0f1036)) (q (w 0x12c53c835303d2 0x190a025c1db03d6 0x1bf20edc2730be6 0xe0a0f5c17502f6) (w 0xb2c1484207922a 0x18ac31381b10c6a 0x3940d7859703b2 0x17fc4a187150552))) (q (q (w 0x254a072c2830cba 0x169440441b185b2 0x1b542d341d990ce 0x22642ce88668443) (w 0x140c284896c8483 0x14142708a128533 0xc1c0d842c38a0e 0x72439e41b182d6)) (q (w 0x192c21585e8869f 0xd7e40d85ef0cfa 0x12521c1c43907d1 0x8e21cfc4730872) (w 0x1dc24a423988fa 0x2b5c0f8407788fa 0x74c52f44698c62 0x4e409344cf8616)))))) (q (q (q (q (q (w 0x2760ab809d058a 0xdac1b886df07b1 0x12c20287308273 0x105439844f787fa) (w 0x62409c883b0a0f 0x10ec2498497030e 0x14be20687328a57 0xd8412e80130451)) (q (w 0xdc41fc85a100b2 0xf642b28561154a 0x4940ab815b02b2 0x62409c836b06e2) (w 0x171c11f8493092e 0x14ba02cc43b0b86 0x61c27b80590c9e 0x16621d84970a56))) (q (q (w 0x49c1fc801106c1 0x16842e382c5013a 0x125c539864e8023 0x102c397409d8876) (w 0x420abc40d024f 0x16421d849706e2 0x1fea008c09d0c9e 0x4e4552409d85ae)) (q (w 0x124c24b81910273 0x4da0acc0110876 0x1b5c3f3842505d6 0x171c552843b0096) (w 0x4421d849700b2 0x2994596842480b3 0x1641468aa50dae 0x124c0ac8139031e)))) (q (q (q (w 0x46008843b092e 0x1f9a02cc173010d 0x1b5a043c7e507fa 0x174a09bca7f01a6) (w 0x13a44314139820e 0xff448e41598f96 0x541b0415b9432 0x11d4543423f874e)) (q (w 0x13de237801084bb 0x14ae2dd85770b79 0x14be16e82cf1371 0x1dd438480eb0a75) (w 0x14ee08a810f14b2 0x2baa2a5cb11102d 0x1674346456185c6 0x165e278867e8acb))) (q (q (w 0x1a022ddc40f0cfd 0xff43ff45bd8812 0x29bc2d345c39002 0x199433488af120e) (w 0xb7c473829c8bd3 0x1992315c28d0592 0xb5c0f74643943e 0x19f616c83228c97)) (q (w 0x1b561fe804b10a1 0x21e3f3804b010d 0x16a436fc25b0ba5 0x16843d747218b0e) (w 0x1cf420087a28e7b 0x5c009800d0cfe 0x1e3c47382a08e7b 0x67c16482d905be))))) (q (q (q (q (w 0x1e661c284368e8f 0x14aa348c69108d9 0x19fa3d7c3ef084e 0x4c00680170802) (w 0xce425387ae8f9f 0x1e6e26f879a894f 0xfa421389bd0ac9 0x1a043a386c10142)) (q (w 0x16340098017001a 0x1b5c20787a68e8f 0x1ee447d8b1b0142 0x19fc2d286a10e8e) (w 0x4c00b800d0d02 0x1b7436985ff1162 0x1cf42c6879b0b4e 0x4c00680170d3a))) (q (q (w 0x111c22482f48e7b 0x233c15085bb0f4e 0x1a0439e878f033a 0x5c112819f0436) (w 0x169a10dc013001a 0x169a112c4e113fa 0x73c1808225025a 0x896205867e825b)) (q (w 0x86c009800d002e 0xbd6391821b8f9e 0x1a391c5430d21 0x1cf614180a70166) (w 0x191e0b6864704e5 0xd82111c0a70445 0x28e42644747874e 0x11241f7479b8996)))) (q (q (q (w 0x1e9e1c5849687df 0x343d7c4150cfd 0x3617a8013002e 0x11bc009c439092d) (w 0xc044ab8948802f 0x244a3e7c5870b52 0x89434047f181ea 0x3419a8989119b)) (q (w 0x136c29c872091b3 0x167435e868d11c7 0x236646c86830b42 0x1bcc2c384db15cd) (w 0x23c62d088a90d7a 0x1c8434188fb0b79 0x1af434684db0a72 0x29d44b285a10b3a))) (q (q (w 0x236430b817902ea 0x341b4836f06ea 0x1a84180868c8b7b 0x16e230bc5a50b3a) (w 0x185c2de48d98852 0x6c16b86ce8b7b 0x289a47ac8fb134e 0x1a02488c28305b2)) (q (w 0xc942d388f50b16 0x1be4379866b120e 0x1a0c26d8a5311eb 0x116c2d088f10d7a) (w 0x167434685bd066a 0xdbc1b487af14ea 0xfe2478c00d06ea 0x15fc32e82a901b2))))))) (q (q (q (q (q (q (w 0x23d432d88b50dba 0x136c29c87210d06 0x29d42de8337066a 0xdd41b783690f5e) (w 0x167434688f1001a 0x16942d086a10d7a 0x11241f345bd8c2e 0x16f42008a188c2f)) (q (w 0x341ba836906de 0x61c04248b58cfe 0x1774008408588fa 0x89c29f8a2c8023) (w 0x2b642fc863c91e3 0x2e4063869c8bf3 0x3b407b869c91eb 0x1a4036869c9227))) (q (q (w 0x177c2248a9e922b 0xe3c3de83ea923b 0xb1e45882c68f7b 0x1aa640882830d51) (w 0x23fc458896f03f9 0x5ee0bd88d283fb 0xca2163c8ff058d 0x1332469c26d02da)) (q (w 0x18c435586d911ae 0x9bc577462d8c5a 0x164c16c894e8c63 0x19f6137867c91af) (w 0x21ba3cfc57f0f3d 0x25a414749279652 0x17fc36982d9058e 0x2841bb49578dba)))) (q (q (q (w 0x228447d86d70ece 0xdde36e85ff12ae 0x2c924abc4150e85 0x2ce4450496f8b42) (w 0x27ba4dac5870b1a 0x11d42378b11102e 0x21f44da85a6902f 0x213420a840f0e86)) (q (w 0x21324b7c85f12de 0x103c43e49d392ae 0x23fc369896e93df 0x184c2d2881111d2) (w 0x184e0d180a113a6 0x6fc086876100e1 0x61c0b081210376 0x20b41bb87870fee))) (q (q (w 0x26d40d182df12de 0x1b5c45084490ece 0x1694408838f047e 0x27c1d885a1164a) (w 0x10e4588835b0d1a 0x205440b83f907d2 0x217c30983eb0076 0xdde207884c80e3)) (q (w 0xfe2038c07110fa 0x255a1d7c3af0766 0x3a038c84d00e2 0x21321d9c4530882) (w 0x1d863708613882a 0x1d8440ac03b1441 0x1aa23b0c85f00e2 0x68c44885a5093e))))) (q (q (q (q (w 0x20540508339110e 0xc5c3b0885f00e2 0x8da18bc0710b42 0x27ba10cc2190aa2) (w 0x28457d45519312 0x1aa420a86e08d53 0x1b742ff884d0346 0x221c2c488350b4e)) (q (w 0x217c18b83eb00e2 0x1aa62228ada80e3 0x213403885511141 0x1c6493885f062e) (w 0x50a18bc9e10b4d 0x1d44086414382fe 0xca20f6c05d03da 0xfa22a8c2df02e6))) (q (q (w 0x23ec45047518882 0x1d8616c82d70ece 0xfa21f7c0c507dd 0x8ac1474815817e) (w 0x2a44a84817845a 0x174a41ac28302e2 0x22fc1af897b074a 0x199401380a5008a)) (q (w 0x235c4a88a27086a 0xa0c48f8a25064a 0x164c18088350b52 0x11e431b435f85be) (w 0x235e0b68a90906b 0x1f8a493c45b0c6d 0xe2c42c495789da 0xfa220fc41f0752)))) (q (q (q (w 0xf74213842f11ce 0x25be1a18a94885f 0x24a23a3c74707f1 0x3bc3674929860e) (w 0x1a6424749b581f2 0x197435687ba8d33 0x2b2456d88588f77 0x21624e9c4f71336)) (q (w 0x125a4f0c3c9079e 0x1f864cd89550fc2 0x29824aac4790306 0x162428a89b70456) (w 0x27be144834e8a2b 0x174c37c87bb0de5 0x27d60b687488f77 0x1fa4509c40f0fc5))) (q (q (w 0x1f9a4aac955143f 0x1db44aa8a319666 0x19ac2a8874d13ea 0x25562c385a70dba) (w 0x1d3448681730dcd 0x28fe20a87e29473 0x1f840c68a5b8e4e 0x2ccc3f38a1f08ee)) (q (w 0x97c4aa87f71472 0x152c42c47e18b0e 0x25562d08b2a8a97 0x239a4abc9570fe5) (w 0x17ec21383e905be 0x161c28783dd0b6e 0x154c25188c50b52 0x23142c389550442)))))) (q (q (q (q (q (w 0x1fa251cc5530946 0x1c0c1ea8a5f881e 0x86431681f300ca 0x12ec52481cf0346) (w 0xfe42d2834b0fba 0x1efc2d087ed12aa 0x26d42ce87f71472 0x287a0f9c7e3068a)) (q (w 0x2c440f9821988de 0x7cc20a872683e7 0x16743fb41f38fc6 0xea411f83f88c5b) (w 0xebc25d8a49046e 0x28fc39389b51472 0x16840f983710c5a 0x2b920f9c343068a))) (q (q (w 0x12ec2b7820103fe 0x8de11085fa8403 0x80428788c50b0e 0x1b3c05d83e9084e) (w 0x25541d78707074e 0x16743fb85530946 0xd144da83f903e6 0x158c3f087028403)) (q (w 0x231425b820b04f6 0x1fd21a1c5530946 0x1db42e489930b0e 0x239c2128125058a) (w 0x24e40ff811107ca 0x4961ee878f04be 0x2bc20ffc35314bd 0x244473870305be)))) (q (q (q (w 0x4942b685e50706 0x14dc1ee806900a6 0x260422d83f90e42 0x18dc4aa87f70fea) (w 0xc044bd845b0976 0x1b7433585b31622 0x161c2d386d1117e 0x26d42ce87f712aa)) (q (w 0x1fd2092c1f3068a 0x1f743f1812503fe 0x11bc52f41258b4a 0x8f40348342858b) (w 0x2c4409282c50c6e 0xd144da87e312aa 0x11d452f412583e6 0x1f8c092820103e7))) (q (q (w 0x1f9453f89b4824b 0x102c1fc87270fd2 0x1f8c0438415081e 0x1fa2100c41f074e) (w 0x69456487e50812 0x102c3f142018402 0x255a162c7e5047b 0xd0e162843913c2)) (q (w 0x1f9c1a183ff0fd1 0x16843f3434392aa 0x20b21c1c7e30802 0x1c821d4c587121a) (w 0x1db43fb830d1042 0x16943f8859d0fba 0x105420087270fce 0x21644f083a70fc6))))) (q (q (q (q (w 0x8043fa838b0872 0x284c3f483830686 0xc042e94201858a 0xd0e47d8a5a858b) (w 0x14e435588bf132d 0x196c2bc86ec8707 0xc041c186d10b4e 0x16941fc87dd0696)) (q (w 0x1fdc09b8539136a 0x11bc327859d0136 0xd0c1eb808709b6 0xdc41008a6507d2) (w 0x243204dc55306d6 0x26f2066c2c9019a 0x294a09bc5870442 0x97c4c9425b84b6))) (q (q (w 0x15ac2b8874d09a2 0x14dc50b8201089e 0x1fd429283070bae 0x21c0c389d28687) (w 0x280451e436b8fea 0x1204241885886e3 0xf5e1a584c8874f 0x172a1b3c367106d)) (q (w 0x21640b2852912be 0x2b2427b89d30eda 0x284c3f486bb06d6 0x21c3f587e309ce) (w 0xdae2a985b3139e 0x11dc00889e10925 0x297c2ed80871592 0x463f1836b0fee)))) (q (q (q (w 0x21e24d8201092d 0x1124100c3a90e99 0x2ec36b83e90fea 0x3244e0436b8d9e) (w 0x109c486813687cb 0x1b5c1f4811b0fea 0xdac05d809f0eda 0x1f744aa83e50d9e)) (q (w 0xfbc100436b8b4a 0x29fc019876d0fea 0x1f741b589b501ea 0x26021b5c9550b4a) (w 0x273c096441f861a 0x11d43f6854b0fba 0x16844d587bf0b4a 0x3e4034805104a2))) (q (q (w 0x1fa4316895506d6 0x66c3f5412d9426 0x33402a889b0b6e 0x45415c844900e6) (w 0x32420787e90322 0x161c2d386d31162 0x462039c7dd0402 0x1ec0aa814f083a)) (q (w 0xb7431e86190bea 0x1c0c0b6808b0f8a 0xa2c100812f00e6 0x1874154857f0512) (w 0x17a42d386dd0cba 0x743f787df05fe 0x36409685870fba 0x3d43b680fb136a)))))))))) (q (q (q (q (w 0x29fc52f407392aa 0x1f8c4da80730fea 0xf9c10c8b1080e7 0x161c3fa81a5139e) (w 0x1efc27c812480f7 0x133426481cf1042 0x16843f6857912aa 0x285c52f408b939e)) (q (w 0x161c3fa87e3139e 0x33432d87f2819b 0x1aac35786d10dea 0xfe43ee834b0116) (w 0x6941f3807b0b4a 0x1fd42ce87f700e6 0x1ee2d087ed0b0e 0x1abc37a86d90cb5))) (q (q (w 0x7cc1fc834b0992 0x22e3f687f31042 0x1f8c066844714bd 0x1f7404585870fea) (w 0x16843f1807b0b4a 0x25542ce87f70af2 0x28dc521407b80e6 0x29fc22389890686)) (q (w 0x1fd450987e90d76 0x1ec36888bf1152 0x16743fb830d0aa6 0x263c008408b8fba) (w 0x25ec3fa40cd88a2 0x1db41d38483019a 0x22fc3ee845b0116 0x1fdc03d85a70da2)))) (w 0x66c9550b3a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,421964425521710937570674693505602948218884),(5,1491011),(6,163),(7,119860593524869),(8,76473450448202800123027508),(9,9445746397715938058400),(10,119860593524871),(11,9445746396066402181280),(12,119860593524883),(13,702641815212294172),(15,10920940888539839766533),(22,4219253766397522424581977686638737),(26,68916889244796382031904925),(27,103366442524805),(28,1044961021859758229),(30,5111761501465224958596606862622853),(33,49187399129987718660769329979488239625),(37,16980287575),(42,1031445275242373253),(44,468403501056368657),(48,89464347903039054343880711),(56,139649050722388),(57,7933059317382052503604),(59,68010194853064910488985750),(61,7933059317382052225076),(62,370272078236985594391291418254612587675654),(66,8301967165713808564359),(67,9445746397713320378420),(69,62644757894457239471197651095599349791),(71,125908376780933),(72,72846082459332233862955144),(76,7822243731756700311687),(77,626463856426280646732292087860),(78,38387674885793077365301277),(102,596754504483056126561243832372),(104,14020097521899197530172),(106,7047484998005965422740),(111,3456759802611396243639982158753626492445540356),(114,589386673847065438610858651662851745628200),(126,113945944440104513876451369),(128,963870386419851397),(131,13208422760010325221414),(139,1153045214363123867),(143,1441221703773708313),(147,10201243672),(148,14020088513050675388461),(150,7933059317382052388916),(155,572025879132864572),(156,945894393560854487196821340198),(158,1387155418165714973),(161,8191345248066774179987),(162,1441205211233591313),(163,68009715161141307633746065),(168,9445872500153832145056),(169,1753254225954763819422961832527388271059811970501207703556),(171,1245269),(172,1026938374059794518),(173,981902380739707084),(177,4685995469456827211801),(189,1441205211099373585),(192,14499618258134516482092),(203,421967749017621098016838501415330152333316),(204,224307217989731),(206,815235655193903188),(208,9297875169613139968124),(215,1387164214124494893),(216,314474553411877577905177616409),(217,10773132750418941878276),(218,10773348923201055662084),(225,810742502202318980),(226,1026915284316102788),(232,3991977687542609296293890848450006720660520964),(235,262460819745340580137078677510),(236,7181353014),(237,277330607474187983474303238160),(242,14610298722576773791788),(243,1035927981531652230),(245,85771571437601),(246,6287943164191462237342469626044425),(247,572010483016966175),(252,279807395833728110513388732462),(253,111225344855152481960271920),(254,1032479775975969645672121409577),(255,76473450452710248040439860),(256,54407417829816441959251999),(257,314468205850073573737623715848),(258,11843278096073809494024),(259,34897321296803364116982549395270428462564669423647),(263,25388475337674377253666820),(266,6247269390239409425124506778877958),(267,311994441502403637526588129310),(269,1335449),(271,792375319181330021054232731685),(272,25569427560),(273,14647097636781151133702),(274,80273342496853),(275,13577312602189103489072),(276,102266259734690),(280,6247705149970195509013553187291140),(283,4686036008454570442844),(284,8302025738897511932049),(286,12080291892),(287,1035947775090065607),(288,8456593494),(290,108210298305266000844955695),(291,114861087508177387602190381),(294,1396146124410445839),(296,122060220211335),(297,15435874391),(298,128452426897000134244352014),(299,1035927981732978822),(301,38387674926353516323389502),(302,9445746393866841620625),(306,38387453479833145385943057),(315,596749970605233053198351302801),(319,14020088513050675290157),(320,4685941420764680347686),(327,1387141674136010772),(331,6198795141428650868776),(332,208915598762037),(349,126457663250575),(352,130870721258093759498174490),(353,522476387559612454),(354,1720444884832075831),(355,126035128903311657187844132),(368,34896786078918599382027141051723780887536350691334),(371,307041168527758110209454997532),(374,55617266207344130883035289),(377,125359358812256),(378,1335320),(385,1720444884026376251),(391,1139534415614607388),(392,860288145685758111),(393,1148522919883980959),(395,4280113025852893331464),(396,105015575683230),(405,13577312605488242302993),(406,1135039063399170237),(407,8302034753246813429905),(410,887298196832829572),(411,896305396087570564),(413,129661463572743782413180940),(414,107598678045244540498288645),(416,11953868503918762827780),(419,9335137994716411764893),(420,125358017388676),(423,2150098843603716459575852614696964),(425,1139543212245655765),(426,1441221703773847599),(427,12027664488512367419398),(430,13135216812939207835715),(431,38388006936194704312893469),(432,126457663250566),(433,25233784933),(434,15053020595190753755202),(435,1144037465621373086),(436,923326993851793540),(438,13577312604388730732561),(439,932334193106534532),(440,886458763716739102561779728391),(441,12281954406),(442,986377388634980484),(443,17046683745),(444,1139543211977121952),(446,933444573054567718107344601165),(447,569519521387291336055482212502),(449,124826276857169123924820030),(451,314471832295513545044687839252),(454,77380587588826834210037969),(455,14295867540),(457,968387732626989206),(458,1067476821644779680),(459,1441221702901375008),(461,8227819871205901918246),(462,11363649242107258052628),(463,8302021238599640678559),(465,13208332683068297371689),(468,54407417829816441959079965),(469,16108011625),(470,27918237800),(471,131406069620886),(473,995412629462950021),(475,8892371093253319286929),(491,13208765033582005379170),(497,12544200348022960848916),(498,117108257136773),(502,14020088509750529458235),(503,1013427027301343385),(505,15502860342),(507,8302003224201131188381),(509,138552828133500),(527,4686036001856560750623),(529,27649802344),(535,7859002094869243732020),(539,2150173130585465956269840052797468),(545,1139531116677685405),(555,9445872508949925167261),(559,122408425186410819356295234),(564,1052320368576251128479289253926),(578,9445881516149314142367),(579,9371954918371362455710),(582,4686035998005652791334),(592,1387164214124453908),(595,940898810617582739228304310309),(597,107603142445550652047007842),(598,107598714970261185723138084),(599,9335061429123894853728),(608,9335137992517052792977),(615,314473646274736963223181254703),(619,13208332683068834390054),(620,1441176622521909277),(626,13577366650332836864017),(635,1153060607929049303),(637,128108541542441),(639,1139511323186667673),(640,202317723689001),(643,116558433779785),(645,1139527816062607517),(646,9297992278594801811480),(649,8707908163813171175630),(650,111234310058345647269781549),(654,1013398437112299536),(655,13429734148748914294828),(656,13429788193594314162220),(657,307042076661112988414421516332),(659,1085495068914524333),(661,1711436585126035516),(663,2576175536713622981926657091674158),(664,9445746396612265189471),(665,13577312605488242360361),(666,1135037413527748780),(669,55616491349508640773226512),(675,13503521126143398363182),(676,2271899778577775274351287710793772),(680,1441220603456757777),(684,262474118076930293647676858374),(688,93091900318791571029205033),(690,968354193227153534),(691,277331515939669825596911108140),(692,262463237744567271133242507268),(706,1711436585126035509),(714,107598235323386772274356229),(715,657599221734383657),(726,1720444884831576111),(728,1720444882952609823),(730,1387137825308483604),(733,80273342496865),(734,968354193227153521),(737,117661972742198),(744,113945944521174806136946767),(755,15301640279),(756,1445712659151773718),(757,11437553313091718209561),(758,1769950938648330244),(759,1787965337157812228),(760,1080989263283986504),(761,1751958533056086060),(762,1823994134176776196),(763,3318039),(764,1000371008844342418965220769836),(765,1711437685778645084),(766,126035128903311657187844116),(767,3547445),(768,3137845),(769,3318031),(771,3547409),(772,11437553313092724973609),(773,3318037),(774,1744450650623841049373604325670916),(775,3252503),(776,421971238626495623837783361260723659489286),(777,17046683673),(778,3547417),(779,123709353918621),(781,1441185969645789209),(782,3547423),(783,3318049),(785,3252517),(788,3252519),(789,6789217054778697875517),(791,3449129),(792,10920981455021548027940),(793,3547433),(794,1769972931565568044),(796,1783483730447679532),(797,14499618272979467206722),(798,1819512527466643500),(799,1842030525603495980),(800,14942340130748496445506),(801,1445725307562344510),(803,980482362844958496335333695519),(805,572010482547023901),(806,17614360195764928077432756408097587204),(808,1720444883154198590),(809,314474553190408536241461411878),(811,3137847),(812,107599010140684363212816420),(813,14095005895600561250359),(814,3547447),(815,3252551),(816,108202698242201285109932073),(817,210015244632123),(821,3547457),(822,12728730841903350251586),(823,3318085),(826,3318087),(827,4888617841905886818996068230266896),(828,7859069664260307075112),(829,1026900988382969956),(830,11806479219254102499369),(831,80273342496840),(832,954843394345042004),(833,1134987379439861884),(835,3416405),(836,725163659088871452),(838,1143994578694602878),(839,419247151880939454853230208444748456411142),(840,2150173131189928875084353894891550),(842,1580821747216007212),(843,1080944183911415920),(844,2576106208444534829790038247866390),(845,3514721),(846,963850593599782998),(847,1031423831812808851),(848,819735405523927094),(849,3416421),(850,120960574529689),(851,4280131071041755430980),(852,9445818456958840709280),(853,3383655),(854,3449191),(856,257522661627091298389806432294),(857,124826092403235885767155765),(861,9482765963555997745204),(862,1035908187637710950),(863,138546921832502),(864,1387141674270367764),(865,2535603292889062655211326757535792),(866,279807698323500495343442067494),(867,3481969),(868,684627416702812184),(869,15237560107816880586802),(870,1008886589873487968),(871,810728206269186100),(874,139103254085719),(875,139103322153108),(879,4686022497655822549054),(880,9371617095063800545304),(882,716158662482231443),(883,522474735406546976),(887,1396185707164614694),(888,9482765964655509372982),(891,123709353599129),(899,999917328669024391),(906,1396163717401862163),(907,131951059410985),(912,572025879535616062),(913,172881887584468717800025651669693069017118),(917,1441205211233746973),(918,126034354072493372836585513),(926,421964425907086625676175469955228434079750),(931,8486502191235196960902),(932,4685995469456827219999),(936,120410818715796),(937,138548934582325),(944,9371905340286177878069),(948,711649014467035166),(952,911200341589206863991125024801),(953,968358042658701342),(960,1139514621721690274),(964,206716575555625),(965,15301681193),(966,4612235521360111583261),(968,468403501526155293),(969,419247152002633912475140212974033521770502),(970,7268841412844082880644),(971,1396163716932059167),(972,2211045119104011747347490360803356),(973,7261909808262209505806627541467208),(974,940942028867007175288410374204),(975,14020088508101865996339),(976,468407350286786580),(978,15436415081),(979,9445746397715266904224),(980,101717040627753),(981,4686035992508094652447),(982,69292256807204661012440982612533911588),(983,80273342496793),(984,13577312604388730732585),(985,1153045214430617760),(986,1031425481885687956),(987,11363649242107861958661),(989,314473646274736963220564008998),(990,128107400175764),(993,1013428127551135879),(994,522474735540863008),(999,945901049773382152848377610295),(1002,1396198906136027189),(1016,1013428126947205273),(1020,9335137994716412084412),(1021,4685995469457632526367),(1029,72846082648514208632062006),(1034,120960574726291),(1035,1387137825576951828),(1036,1736791),(1037,67),(1038,15302557813),(1041,1148557009039925468),(1042,139650191056927),(1043,1148557009039925461),(1044,4280153589037274497041),(1045,1135026966690889852),(1046,4280113032450902581277),(1047,959367887847719065),(1048,1080989267109158966),(1049,887310291930628229),(1050,8302003220349552083078),(1052,125354929627166),(1059,1441214007326769193),(1076,77380144848956864553672879),(1083,3568538478916780642101172875009921033351348230),(1088,14020088509751603486811),(1089,16107995241),(1093,1819512527668027438),(1097,756690507694317608),(1098,1711506404651393084),(1099,1139511872942481561),(1105,1441184869798633501),(1106,1736801),(1107,15034138836),(1108,1720444885033271358),(1109,6789217058628868120709),(1110,886458763716739087168616841238),(1111,3383607),(1112,3416445),(1113,725163654659670032),(1114,80273342496881),(1115,15301746793),(1116,1860056470931300383),(1117,1396149973036736534),(1118,35062058772539289297477652),(1119,3383679),(1120,38388006981251043833643039),(1121,689133764974657566),(1123,8744711522236567945300),(1124,8301863582922177691784),(1125,3837341632337058996253),(1126,116558031536260),(1127,120960574726297),(1128,3121473),(1129,1441184868859109393),(1130,968373436022988947),(1131,1441185968370737169),(1132,114852565098911131306205244),(1133,30527664611779644701933609),(1134,13909417040410885677094),(1135,1720444884831944759),(1136,3137857),(1137,572025879736934462),(1138,2629943),(1139,689132662241525788),(1140,1387138925356941332),(1141,1441220604396478496),(1142,262470492037476332793191841836),(1143,959370087072440467),(1144,945897415875471082712038236208),(1145,125356540239926),(1146,7896021699202881994838),(1147,125358553505876),(1148,5866771764703707332743),(1149,139102516387993),(1150,6789163015433339699345),(1151,3416373),(1152,9445872508950931939516),(1153,68010157747890537482051728),(1154,1441221703773716511),(1155,3449209),(1156,3088705),(1157,21542895720),(1158,98966516506685),(1159,8301741982433502462088),(1160,4611965271844411670550),(1161,7896030706402270937174),(1162,7895967656007152246870),(1163,9445872500154973159629),(1164,1148557008301629628),(1165,9445881507353287975065),(1166,9408924968811421229213),(1167,4685743240939793858592),(1168,3121461),(1169,15435898921),(1170,11400650854583918886972),(1171,968387179649744991),(1172,38388006981251042021474335),(1173,8264848494286016135264),(1174,309521886338902304169849667620),(1175,13540387581146570522690),(1176,2271904730338006202848682145497134),(1177,2150158270771006118243477641109550),(1178,14093884498193834369118),(1179,7932928713543084351635),(1181,117111142457365),(1182,11363716799950899028004),(1183,63145550647122476797166260155119534116),(1184,1753185),(1185,1396149973036736550),(1186,628940642055360348704992313486),(1187,1396185707164639270),(1188,1441221703773904944),(1189,8855464076159572877366),(1190,1139540463197847709),(1191,35061136435334504106983456),(1192,35061136435334504106950676),(1193,37783433390988081404280864),(1194,118209580441652),(1196,114852565098911131373248581),(1197,1396163716932083743),(1198,101167217877140),(1200,93695551328666361425813529),(1201,1720444882952634419),(1202,981897982155915292),(1203,1396163716931960863),(1204,14294949909),(1205,1044961021926867077),(1206,1711436586065690677),(1207,1031448024021835924),(1208,66499000599473590939918484),(1209,828746454143238177),(1210,1396146124611698719),(1211,1720444884831887391),(1212,15385147558008279416877),(1213,1720444885033271351),(1214,1720444882952609847),(1215,2287643989510319243286),(1216,572025879132880958),(1217,1013398437112283152),(1218,8302025743298712887456),(1219,16913301621),(1220,139103322153156),(1221,1441214007326769197),(1222,9445818456959444705440),(1224,314470321470415540720478142508),(1225,4685995469456827211805),(1226,10847144917140509089798),(1228,9445746393866908729503),(1229,9445818456958974943392),(1230,9445818456959444811983),(1231,828750302635278469),(1232,16913170549),(1233,107598678058756990325727277),(1234,8855473099851636269140),(1235,117111143178393),(1236,13577312602188096593959),(1238,1400689311288770622),(1239,1031424932129742981),(1240,1153045214563803169),(1241,14093884491596093440031),(1243,13577375657532561612848),(1244,2576128491667288936085707345477676),(1245,100066161918015),(1246,14020097521899197399100),(1247,1153045214429700129),(1248,117107921592453),(1249,1720444885033402430),(1250,1720444885033213983),(1251,1135007172124975158),(1252,1135033560404377661),(1253,138548934672445),(1254,16106987561),(1256,14093884496544566591535),(1258,122060219670551),(1259,115463853326531619520241689),(1260,1441214007192395808),(1261,93091568245876895357747245),(1262,968361341596369043),(1263,63478060952964682481458105457817665596),(1265,14093884489946423025695),(1266,1153060607929000124),(1267,123709353795741),(1268,14094753694022032130095),(1269,14094708658021262041135),(1270,9335088446319585181724),(1271,2150098842696874520912291057254404),(1272,108203546837467972772839494),(1273,111225861386506744799559727),(1274,4685995469456827211793),(1275,11437260579116744433689),(1276,14020097521898996146236),(1277,13134604256868827963428),(1278,113945944440104512735600681),(1279,1711436585662906427),(1280,13208337187768711176199),(1281,107598678076773038438522948),(1282,107598678058756989990314020),(1283,210015244501051),(1284,25388807397082652290990086),(1285,8301863596116719902868),(1286,1441221708136013856),(1287,108312969494662),(1288,118207567093831),(1289,12080390196),(1290,277332120402588641210264829996),(1291,1139543212245655772),(1292,981902380337037398),(1293,210560637960224),(1294,118208774717480),(1296,125358620967044),(1297,125358621237395),(1298,38388006981251042021662752),(1299,2287666511357552099350),(1300,628940642055373859503874424974),(1301,117111143178387),(1302,1720444885033402462),(1303,66498484090639526938181777),(1304,14362771508),(1305,71335072961461508537491620),(1306,1139543212447015076),(1309,1396172513025081391),(1312,79169669308441),(1314,1139534415078654100),(1315,945897415875457571913424764975),(1317,107603142224867673034735684),(1318,122113314174696520581120029),(1319,6789122481387425898629),(1320,828749752879423623),(1321,14093884491596093440062),(1322,12281626696),(1323,8560320691076481851556),(1324,828750302635262087),(1325,12080840756),(1326,9445872506202488479932),(1327,123157382504500),(1329,3088695),(1330,14765695109),(1331,1842030525804879918),(1332,7261830578286269596025549368918022),(1333,62129655554115),(1334,86871083065377),(1335,1396180210076278806),(1336,4686022490505305563183),(1338,981897982155882520),(1339,76473450434700800018325649),(1340,1835095),(1341,11363649242107862130708),(1342,309519165997544756919495245870),(1343,139103322153093),(1344,1013431976714305617),(1345,9335137996365679403184),(1346,8191322730618124664967),(1348,1720444884026376243),(1349,9445818456959444263057),(1350,130881457555906122228359190),(1351,4612208493162928529437),(1352,1441185968370745361),(1353,111225344864159680141066285),(1355,123709353599124),(1356,2213857014314522877974),(1357,4685995469457632518173),(1358,1441205210763886623),(1360,1396185707164614678),(1361,1396185707164639254),(1362,1753300),(1363,1139543212782297220),(1364,1441185969176043549),(1365,11363757332347545362452),(1366,93095147306071149387358258),(1367,11363716796102272589844),(1368,120410818699412),(1369,1139534415078531225),(1370,20871807080),(1371,1013431426018943123),(1372,14093884496541143916583),(1373,1387190602537803812),(1374,9445872500154972758173),(1375,959370087072440473),(1376,828750302635253896),(1377,11437553339481138307113),(1378,14093884498193834369086),(1379,519972560685230346670207241320874834755615),(1381,589388335341408687189638689899076500209670),(1382,2535563671855448907461402672087084),(1383,10920936392637465042952),(1384,7859141725702904152197),(1385,2150170654704944627616125928456236),(1386,1301598570319036460),(1388,1819524075560099884),(1390,671093523109830709),(1391,111225344855152482161500193),(1392,119860593524808),(1396,262463237855265752722788368388),(1400,1441185969645789201),(1401,77379554490089513927573649),(1402,7748766872050630666602952947908646),(1403,15436906601),(1404,314474552710761668426156384304),(1406,1026906483994468380),(1408,1720444884832100399),(1409,13577312602188096577573),(1410,10201260056),(1411,131951865176092),(1412,11363716799951167463444),(1413,68010121088617062100770900),(1414,11807303344999421444116),(1415,1245271),(1416,1031444175731146949),(1419,122406174444905658178387972),(1420,8265100695865148883040),(1422,1139536065151541452),(1423,9335061424721820909596),(1424,5192923324204827119539711298215989),(1425,819740898182479925),(1426,139653412798569),(1427,9335137992516582973585),(1428,17046683735),(1431,38387674885820568847179817),(1434,12214526006),(1435,11275001896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743821,get4 s2743821 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743821 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8c0b9825f0ced 0x1e3416f87e90f8a 0x4662d386dd0cd6 0x4643a688e711f1) (w 0x61c22c411980a6 0xe3c1f48ab10236 0x49605d809f021a 0x5940bf890d1449)) (q (w 0x324532810d084e 0x16a408c81250d9e 0x46618083dd0b66 0x4963f186d714bd) (w 0x1b3c38381ff0021 0x1f8c09280c90176 0x1f7409681190fea 0x25542ce87f700f6))) (q (q (w 0x4603980cd07f2 0x2792066c0c5121d 0x20b43fa82c90d76 0x1fa4066874d0402) (w 0x443b6808b08c2 0x1cc09687dd0b4e 0x1ec2ce87f712aa 0x1f72008c5a50aa6)) (q (w 0x4b406682010b4a 0x2602045c95500e6 0xc1c04587e908c2 0x22e2ce87f712aa) (w 0x1fa423c8187010d 0x178c045876d1426 0x21e2d980110b3a 0x1fb41c4809b047d)))) (q (q (q (w 0x11e40c385a1092a 0x22e4c484470fe2 0x22fc1c18a111365 0x1db43f683070846) (w 0x284c3f4808b0b42 0x443f980870fea 0x1cc2ce87f700f6 0x342008ca5b12aa)) (q (w 0x63c24a40738b0e 0x1eec2be86c480f7 0x1e72043c3010a72 0x1cba045c6a31162) (w 0x26e3f187550186 0x34607b80ed0d01 0x164c094857f0ac1 0x22c436e85ff0233))) (q (q (w 0x8c1a041258da6 0x4b6025884a8047 0x53e18382ff0d7d 0x15dc3cb89770d7d) (w 0x22fc48385a70af6 0x5563328669115e 0x9bc0aa814f064d 0x53e025889d0fb2)) (q (w 0x1a5a0c7c2df0ead 0x102c424419b916a 0x7ce20a883c834b 0x2c3c0f941ff8e66) (w 0x86658787328403 0x1cca1a1c4510b91 0x1dea1b5c73107fa 0x212a1d3c70f02da))))) (q (q (q (q (w 0x108e436841d8802 0x18d419883330d65 0x8bc2a386b90c76 0x106c1248557070a) (w 0x26f44b68895074a 0x17542e983230b4e 0x22fc33386d30dd6 0x16cc32488ff0bfe)) (q (w 0xcc616c85a90b0e 0x15541d2841b1261 0xc8c2ea85d30492 0x1b4445f86dd0cd6) (w 0x25b41c285b3112a 0x161c16c89bd0b52 0xdba199c6d31162 0xe7a22cc0bb0192))) (q (q (w 0x2ad43774481830e 0xab2241c57f0aee 0x161c18685a714c6 0x277c1c2892e8927) (w 0x16a42c381370b6e 0x19ac2d485b90836 0x22fc36988b10dba 0xe942c385a70da2)) (q (w 0xc9225bc7211302 0x26541554105820a 0x8bc2db44cd8552 0x26f2117c2dd0646) (w 0xc0416f832311a2 0x12be22384ae8a53 0x8022a3c0fb1225 0x6240a342018206)))) (q (q (q (w 0x152e2278a76828f 0xb1a2aac5051429 0x163c0fe42c78b26 0x6c62c981b083fb) (w 0x81a2abc81b0e79 0x2524400420793f6 0x1354442456190de 0x137c4034563911e)) (q (w 0x137c3af456d8ffa 0x13c43ec45db8eaa 0x177c48d46199096 0x18de2d286a08c5b) (w 0x19262d5841b0b71 0x20fa327c3fd10a5 0x3e436646778816 0xaf4154469781de))) (q (q (w 0x111457042bf857e 0x178452e46af8872 0x12541e485e28d67 0x286c16246b98f66) (w 0xfa235dc1710602 0x5cc54840bd817a 0x11e43d389988d7f 0x44c02888348d8b)) (q (w 0x1b3e07a87f1030e 0x1bb61fe804b10a9 0x23ec39c84151085 0x102c421470390aa) (w 0xf2c23a84948e0f 0x1c0e38387028e4f 0x2152376c6ed10c9 0x45c415473d8816)))))) (q (q (q (q (q (w 0x177c0af84850d52 0x4a08bc47f030e 0xe2c24d401388e6 0x64447e438b892e) (w 0x21c2878468890b 0x21e26e81cf04de 0x162c4c3808f10b9 0x197435588ac88d3)) (q (w 0x10923a6c6dd0da2 0x212a08ec11d087a 0x452212c85d0816 0x24240a2476d830e) (w 0x19ac10f41458b4e 0x103c425421f8cba 0x37e51d80de8f1f 0x6823cec2c90f89))) (q (q (w 0x19c34141a187ca 0x3bc34147a780d6 0x1efe21187b381f2 0x48413b831b028d) (w 0xe7c04f896f1056 0xf543d38a230c5a 0x4860c3810d0566 0xbdc18081171141)) (q (w 0x10042d0886c822f 0x18bc567888f1096 0x2341e2884a8637 0x228423f816100f2) (w 0x5cc35f82f70602 0x9bc18d86050cd2 0x61c086805d113a 0x143415b87d90196)))) (q (q (q (w 0x279c3b240798206 0x6fc150407980f2 0x178c19183130592 0x11f40a3849b05ee) (w 0x27c0918b110796 0x1c643d38a231456 0x9bc18d866900f2 0x40c28687b9113a)) (q (w 0x43402e82b70fb2 0x205203cc0cb030e 0x4343d381210892 0x1d92046c0cb030e) (w 0xc6c33486bf152e 0x174046871904da 0x40c286810d022e 0x61c06582b70fb2))) (q (q (w 0x3d4200886c811b 0x108a046c84b011a 0x1e6046807901ea 0x233a046c439119d) (w 0x96413e4117888a 0x15cc25985348243 0xc641f581210ae2 0x11ec2a68a8b0bb2)) (q (w 0x1ac2090c3c90bbe 0x27f42d3857b0af2 0x11a455a4123839e 0xfe406c87b3055a) (w 0x73c45081230696 0x11d4447859d037f 0xbfc20e886d0b42 0x1e43ec86190f0a))))) (q (q (q (q (w 0x32c081850d056e 0x21ec04681171056 0x9662ce886c80f3 0x32c1528121029e) (w 0x186404681171056 0x167c40741178292 0x11243b28169022e 0x43a08bc87b119e)) (q (w 0x32c0c3876d0342 0x1e12090c07910f6 0x1efa08bc121022e 0x32c087811507ca) (w 0x6fc447414f80f2 0x21b42d285a1101e 0x1c6418388d702aa 0x22840a781910922))) (q (q (w 0x32c3ec8619022e 0x4843c288cf10f6 0x261c2b187fa822f 0x1674450414f8f6a) (w 0x1c640b385a1029e 0x10744368765090a 0x1e1408b829d0592 0x233c22480790242)) (q (w 0x1e63c780cb10f6 0x45e16481650dcd 0x235a090c0790849 0x53e17f85a71212) (w 0x162426a849f0d4d 0x59e138855082ab 0x8f43f280111461 0x14f40e584ca8023)))) (q (q (q (w 0x6fe180872a8343 0xab211ec427026d 0x73c27089fd13aa 0x9c636e865d0602) (w 0x20a203dc44900f5 0x16da13ec2ff02da 0xc4e1df851715be 0x263215dc3b10575)) (q (w 0xb94360431988f6 0x13221cfc0b10637 0xe044ac43b18742 0x11c423d8a188703) (w 0x73c24187ba8797 0x13cc29344458602 0x11ee025864e88d3 0xae2241c5e1122d))) (q (q (w 0x1216086810f00de 0x2d438a82fd03c9 0x6d431286230c16 0x102c42040b5804e) (w 0x1106220897083cb 0x87e2ff821f1279 0x20ba248c28b13dd 0x11cc08e44b38566)) (q (w 0x74c1228254823b 0x916185824d0a8a 0x15140e989eb04a9 0x216a0e9c30b049a) (w 0x1932126c04b07fa 0xa0c45d82ab0496 0xb9421989248497 0x227212ac58d073e))))))) (q (q (q (q (q (q (w 0x884039424d849a 0xe7e2c682e50443 0x11ce43783fd10bd 0x14363ac83fd0ead) (w 0x136027804d055d 0x1cc293c233051d 0x4843a0453585c6 0x153636a88608a7b)) (q (w 0x58223dc47b10c5 0x15fc4b6405780ae 0x6c62d481b08aa3 0xa4a2b1c2dd0c7d) (w 0x11e455e45518aa2 0x6ac47f87ac8ae7 0x176421381fc8bb3 0x1a8c458893e8bb3))) (q (q (w 0x3a302c5110b1e 0x26f221ec44d087a 0x5ac1c3460b9242 0xece1d98a64870f) (w 0x288230cc0bf0541 0xb6455543b38766 0x189612180e48c47 0x2a8c2abc0450aad)) (q (w 0x7bc4de86eb0cba 0xb642cc8301091a 0xaa42ab82a683df 0x124415645578506) (w 0x1246152800b0552 0x84c13088db0a3d 0xe9432089310d6a 0x25ec2e9841b070a)))) (q (q (q (w 0x23b40fc81fa8427 0x16bc2a0853f1346 0x17542eb85770afa 0x7e6152800b12fa) (w 0x7ee223838d0939 0x5400c85bd02b5 0x56e2258447001e 0x26f444a821312d9)) (q (w 0x16a410f86eb0df2 0xb6414182a50016 0xa7400842138b26 0xe3607a8392853b) (w 0x144404584a70c09 0xc0410943939162 0x224c3ec42138b66 0x100e2018848894f))) (q (q (w 0x1a4228fc2df0eb1 0x195c16245bd8b5e 0x181629f8a7c8bab 0x1562316c5590ddd) (w 0x1754551464d8596 0xbfc48845d58b52 0xb8c4ed85b68c9f 0x4c414946578b26)) (q (w 0x164c141835f137a 0xf8429546a785be 0x23fc458808b0526 0x112405e408b8b26) (w 0x22c43cf808a817b 0xc044a8408b8a22 0x73c318452b8506 0x1ac655f80108c63))))) (q (q (q (q (w 0x1f1a35acb1107cd 0xdc00846d5881e 0x1cae2d087a4806f 0xc0436e8a8d0da1) (w 0x1f6c25381368edb 0xfa421384490b3a 0x129e36b87d90e56 0x5a41af46798cf2)) (q (w 0x3142ce874b0fb6 0xf743e984a7052e 0x279c00842978ed6 0x33e0678010894f) (w 0x17f2241c3cf0905 0x30c00845fd8b26 0x10f455b80d68187 0x16b42ae40d78892))) (q (q (w 0x8cc4db443d8a82 0x5c40548b0c8467 0x1e3e1e88b0a8abb 0x2a923cfc4791549) (w 0x1e7c24a878f0886 0x110e0978189061e 0x116604284590dad 0x5cc06587910021)) (q (w 0xf441c4870d148a 0xf4422c8a1887a3 0x12543d184190eb2 0x9bc277845b088e) (w 0x1de40c3837910d6 0xf4637b846308ca 0x12541c486b91431 0x1de40c3844907de)))) (q (q (q (w 0x20f21c4c86d0a3e 0x241c2d3845989e2 0x161c1c486490dd2 0x173422d841910da) (w 0xe261e8846308ca 0xf464b282df1055 0x420dbc1b70021 0xa7c008429b8536)) (q (w 0x32e0658010853f 0x42150c2a10021 0xa3406942a38546 0x2e605c801081a7) (w 0x4205fc0bf0021 0xadc00840c7818e 0x6e60dc8010856f 0x42158c2b10021))) (q (q (w 0xba400842b38566 0xbae175801085d3 0x420ddc1bb0021 0xa3415c41c18382) (w 0x70e14681c28573 0x42178c2f10021 0x233c00842ef85de 0x19264d380108833)) (q (w 0x42374c95d0021 0xd400847818f02 0x1e3e5118010806b 0x423cfc8d50021) (w 0x67400847a39566 0x1e964178010833b 0x4234fc69f0021 0x24dc0084347868e)))))) (q (q (q (q (q (w 0x1eb645580108f4f 0x423d9c9af0021 0x35400844ff89fe 0xbb6176801081ab) (w 0x423daca570021 0x225c008450b8a16 0x1eee51980108f73 0x42315c62b0021)) (q (w 0xa341d447bf91de 0x23604680108753 0x42090c1210021 0x12cc008407980f2) (w 0x14f629e80108967 0x12123e9c8f50021 0x18640084485851a 0x4623480108c33))) (q (q (w 0x24a06bc28d01ad 0x105441d409387a6 0xf4e071864e851b 0x1a42234c4e11301) (w 0x16a42e988a9074a 0x1b4445f88f08c9f 0x24ca3eec6d90d8e 0x156c44082bd0b5a)) (q (w 0x1b4c45882210ba2 0x28b439086d90d8e 0x169c1be86d1117e 0x27215ec5a90b0e) (w 0xff43bb409d8b1a 0xba415047df8096 0x4ae210812a85d3 0x17d2210c2cf0ac5)))) (q (q (q (w 0x16e2030c34f00c2 0x15421a7c2df0b22 0x158e2c988ff1162 0x21343f0c59d0401) (w 0x1f963a987a08fc7 0x17f62d385fd0da5 0x2b1a3f3c3570cc1 0x17b434547e98b52)) (q (w 0x260421587228bdb 0x4da391c1370e42 0x1c8e16f8723086a 0x1aac15385810cc1) (w 0x198636e86d10cba 0x1acc53f8aa71311 0x21b42d2880e8d67 0x1fb60c887ac8fd7))) (q (q (w 0xaaa330c1cf0cc1 0x1552155c1cd01c2 0xb542ac47ef88d6 0x8562ff82151596) (w 0x1fce14182d7144d 0x25d23fac38b1431 0x26fa3fbc8a311ca 0x182c1494815884e)) (q (w 0x10b414182d903de 0x10b617f877883df 0x267a305c8c3021d 0xc6c3ac41018202) (w 0x45218dc0a1018a 0x1a7e065869f122a 0x2a5c410c94110c1 0x20b4400482b8196))))) (q (q (q (q (w 0x43c43685470b0e 0x13c420788610f46 0x1a7c3e580cb107a 0x40234fc82b0eb2) (w 0x4060a4869f0f66 0x40608082c90d61 0x19a4317845903ed 0x2184386817b04da)) (q (w 0x4440c3818500ba 0x1ac416480cb021e 0x1de40d181c11186 0xa7a0bdc0cb053e) (w 0x5ec3e581c18376 0x32c0e0417b8196 0x13c42c3882c8383 0x1b5c41e875910da))) (q (q (w 0x12cc4108801152e 0x7043e5817b0196 0x19410288d288b3 0x21840c8870d04da) (w 0x5ec08084f1081e 0x11640d181c10f96 0x32c14e82c9107a 0x5ee06181148203)) (q (w 0x39a080c1011549 0x1bbc15680470516 0x183c0e784e10cc2 0x1b7432e86390aaa) (w 0x5641b141c18602 0x112443d415990c6 0x1532102c2d90ea6 0xb7c5124459888e)))) (q (q (q (w 0x16fc43487808c1f 0x161c3d180788c5f 0x16743ed40798b1a 0xde40b2809c8cc3) (w 0xa5c3e0469f8f46 0x198434f87d90b4a 0x198637b81490e96 0x2a1446482b90195)) (q (w 0x11e407a867904a2 0x1dac34fc1870b4a 0xae408946618cc2 0x1f6412880f90f46) (w 0xa9434f82970cf2 0x168452987d0852f 0x116c23b87db061a 0x169c36888bf052e))) (q (q (w 0x1f5c34f876b00f2 0x287214bca1d0cc2 0xa5c0c8870104fa 0x1dac03c86610fae) (w 0x1c9203cc72b0d3e 0x1e63e38079082a 0x1e603c8b370f95 0x1e603c86d50f99)) (q (w 0x2aba14bc453145d 0x38c3f944538b1a 0xc1c50d40e385fe 0x102c3e34661938a) (w 0x75a03cc0790f92 0xb2c58440498092 0x156c11a83228cf3 0x190c482423584d6)))))))) (q (q (q (q (q (q (q (w 0x10cc1a7426b860e 0x156e115893c869f 0x41a2abc0ad0aad 0x1aac29c843d1352) (w 0x1b6436386d1117e 0x11942358364887b 0x15f4339879a86cb 0xc0e18185d30c6a)) (q (w 0x41e2d68243020d 0x19ce4a180451175 0x1a7e2be8a4b0b91 0x24020adc43b02b5) (w 0x11f457946d58896 0x141e20585068e03 0x1c9628381571075 0xa9400580610c79))) (q (q (w 0x1cae15b86b080c3 0x6023a5c18706f1 0x133445d862705fa 0x25e1418005012e) (w 0x1d640c0c44f0d49 0x804200873305ae 0x13343958218899b 0x13361648aa50402)) (q (w 0x10643d080a10dad 0x111c20a84e70e66 0x102c2668863109e 0x2c9c38644cd8802) (w 0x1a96137826d10d6 0x17841bc811713c9 0x61c2168326822f 0xcec348442d82ca)))) (q (q (q (w 0x1d640b481350266 0x6041938389044e 0x1584437830103f2 0x21ac21681fb0bba) (w 0x22fc36386a5022e 0x1b6c36c866b0d46 0x56436e86d30da2 0x2c552804b10ce)) (q (w 0x11ec2c48489054a 0x7fc266807909e2 0x163443b41178802 0x4ce152800b0506) (w 0x38a09ac5390655 0x2ae44a140e382d2 0x56618588af117e 0xdf433183051371))) (q (q (w 0x22fc29c8ac5126a 0x1b4c45881290da2 0x139c39741818b52 0x7ee26f872e83f3) (w 0x7fe58785a50e65 0x14e435588bf15e9 0xbe01783ea844f 0x22a0fcc1f90e6d)) (q (w 0x25a42dc408b85b2 0xcee2d588d88617 0x2a3a1bec4ed0e5d 0x109c46043898b0e) (w 0xcce1808332899b 0x158614180a908a5 0x20f21b6c3c506d9 0xd4c40083c5822e))))) (q (q (q (q (w 0xd4e1a98aa48b57 0x1a9608082b31001 0x15c426885370dbd 0x2743ac45758aea) (w 0x1de40b2818d10de 0x1d2c1bc859f0832 0x218c273848908b2 0x2a941a981171002)) (q (w 0x84403c4379907a 0x6ee0dd80788423 0xa7a36fc5a11245 0x2bf43aa472b8172) (w 0x1dae05c829c8ea7 0x2aaa034c06900f1 0x164c47f88b10616 0x164e20787fc8617))) (q (q (w 0x250a106c20d00f1 0x1f9a312c65d0c4a 0x15521d1c49f0746 0x1f0616287b3874a) (w 0xc5a3e3c57f12c6 0x9c10740438086 0xc5e45f864e841f 0x1bfa093c1270e61)) (q (w 0x3423e4c17302d2 0x3dc00d879507de 0xff438540d181da 0x5d400d47958e1a) (w 0x5bc3a247cb8d9a 0x10143ac47cd82ea 0x1ddc20587748fa3 0x1f66061810e8faf)))) (q (q (q (w 0x2e400d81690ed1 0xff43bc47db818e 0x1ac37f47e78eee 0x1bfe3a2876902e6) (w 0x5b400d806b0df9 0x45407686ff02d2 0x1bfe0b2810f14b2 0x169403387c90a19)) (q (w 0x32c3ed80990226 0x26615981650dfe 0x32c28681730f29 0x19c026831501aa) (w 0xacc04c80850d9e 0x3cc15981650226 0xff43e940858132 0x31c05c819d0c6e))) (q (q (w 0x2640428a0b054a 0xacc50540858566 0xc4204cc0850186 0x25ca026c04d0dd2) (w 0x35604280c30566 0x3462a383fd01a1 0xf943ca816d0fcd 0x35407d80d100d6)) (q (w 0x214097810305ea 0x21406181150132 0x1da2035c2b302ca 0xe9a042c6cd02de) (w 0x3b404287ad14da 0xacc0b280f301ee 0x5cc3ad408580d6 0x42c018829e8133)))))) (q (q (q (q (q (w 0x2141598165018e 0x13437286cc8063 0xbd415980c30216 0xacc087404d8206) (w 0x1f2a068c165010a 0x34405c80d594a2 0x1343ad81730e1e 0x1ac15981650ef6)) (q (w 0x7aa026c031010a 0x30c05c87cd01aa 0x25cc018806b0566 0xc61598085009a) (w 0x5a40b787d90eb5 0xacc03580850062 0x16943e8403182ca 0xc40ff404d82e2))) (q (q (w 0x1c92026c04d00d7 0xc602684a70062 0xc4026c415107d 0x29d2018c06b02f2) (w 0x178422b846f08ea 0x1b52035c2f10a96 0x12c2e140858bc2 0x1ebc17a40d19002)) (q (w 0x16741bb40d5866a 0x26242dd86cc8217 0x1a020bcc68301aa 0x19fc0bc819d8816) (w 0x7ae23b83ca82f3 0xcea11cc1890471 0x62438042f58b22 0x9fe2c7827e8313)))) (q (q (q (w 0x159a0d0c4dd0341 0xb6431543158a06 0xcee2a284ce866b 0xea21d3c5030a91) (w 0x5a404e43a9825e 0x41e1248106813b 0x158a1e5c5410c09 0x1384222447785b2)) (q (w 0x13762d489e8899f 0x1a7a2a4c5c10c5d 0x6a40cb454b8aee 0x9e613c8078832f) (w 0x1e20dbc1b700f1 0x13d403c44f989f2 0x9ee13d807889eb 0x1e213ac27500f1))) (q (q (w 0x1b403c406f80de 0x6e60dc807880db 0x1e215ac2b500f1 0x77403c42b18562) (w 0x77e0ef807883bb 0x1e20f0c1e100f1 0x78c03c41bd837a 0xade15b807883c7)) (q (w 0x1e2104c20900f1 0x7a40e240798416 0x70e0f481c2838b 0xae2105c1e909f9) (w 0xa242b441e983d2 0xbfc15682a701ba 0x13f614481c08573 0x124c20f80d9124d))))) (q (q (q (q (w 0x158e20a86c88927 0xfac06980d707cd 0x1da4249856481af 0x103c36680d70fe2) (w 0xdbc19b817901aa 0x73c466867f09a2 0x13cc35e85a50d42 0x158a06bc19b09f2)) (q (w 0x19fc46680d70c92 0x6ec25e40d781aa 0x192420886c88927 0x101c34044f381aa) (w 0x129c0ce440789e6 0x1674346822107a2 0x16cc20386cd0b0e 0xdbc1ba836902f2))) (q (q (w 0x35c06a84b90a1e 0x12f411d81c2833b 0x35c06a819d0972 0x70e2b1867e833b) (w 0x6762cb819d0cfd 0x68c47489210bf5 0x143c05084270d1a 0xfac1f3859d097a)) (q (w 0x102c31b86810a26 0x124c1b7837502f2 0x19fc06a80d7033a 0xfbc1d4801a81af) (w 0x139c0bc80d50c92 0x1da406b867b0cfe 0x35e31b83370fe2 0x12f20cec59f00e1)))) (q (q (q (w 0x35c34e436989f2 0x35e20784010d9a 0xd8c36982d90bb1 0xb1c49d828e86df) (w 0x19fc0cf80d6858f 0x35e06a819b06d2 0x18dc3f883a90ed1 0x1a720cdc33702f2)) (q (w 0x19ec273819b0802 0x1b341f7801b01ae 0x86c06a867f081e 0x35e2ec81788037) (w 0x143c2c2893b08ed 0x19ec16381a3097e 0x1b4c2ff88b101ae 0x35416c85a70dba))) (q (q (w 0x6c2cb81790b0e 0x35e15986b08037 0x233406a801b0c91 0x5e618688ba8037) (w 0x3541f5861701a5 0x34e11286810036 0x34c36684110cfd 0x76a069c01b0d92)) (q (w 0x6c0e140d58b5a 0xa2412787c68337 0xb1413f82a9055a 0x24a0cfc5a90602) (w 0x9d4114409384f6 0xc0da41c384f2 0x17dc2f980e70c42 0xa5444582cb05aa))))))) (q (q (q (q (q (q (w 0x155c15481d50526 0x17fc32e8283054e 0x13b441e40e78b32 0x21b4110886e83b7) (w 0x8962158a7c8437 0x2b0408980f70335 0x1d04025873081ef 0x9e6034819a849f)) (q (w 0xb1e06889c5101d 0x210a19bc04b1075 0x16943fe43698b42 0xf461eb83f886eb) (w 0x174c06c845b0afa 0x197418688bb04b6 0x1b4445f86ab0dba 0xf5e29c858d0b4e))) (q (q (w 0x101e3aa840b0ead 0x44a208c2d51315 0x102c1b4449380de 0x12e62d0873886d3) (w 0x200a25fc0d91175 0x2ad406c80fb02f2 0x104c02640fb8b1a 0x3c4075819a82f3)) (q (w 0xdbe274836e81d7 0x13ce53c859d10c1 0x2182289c58d0bf9 0x10cc289456394f2) (w 0x159616b85138162 0x12ca2b3c67710a1 0x1bc0ca45698372 0x1b4a2c2c111021e)))) (q (q (q (w 0x1e841b180a10726 0x13d40de896a8b2f 0x22fc54489f68b33 0xc3436e86d10cba) (w 0x15dc4d68a6e8b77 0xc3406d85bb0b4e 0xfe415d81608aef 0xc1c46b870e82c3)) (q (w 0x62e3ad86890316 0x44408980a1073a 0x21f21cec4f310fa 0x159a0c5c4f30316) (w 0x17ee08885bb8196 0x21ca2fec5a50ac5 0x185e26f86058b42 0x26f2315c83f0ac6))) (q (q (w 0xfa443d8427040a 0x1b4c06288fb1162 0x18ac04e85a70eb6 0x1dec279887d0b1a) (w 0x15bc25a87ba8c57 0x12bc29283af079a 0x97c137887b10f2 0xc9c38783890592)) (q (w 0x192446b818b064a 0x13c40b285630832 0x73c30243af907e 0x241c2d3857b0dde) (w 0xebc3328669115e 0x44408682b709e2 0xc043bd862b0196 0x13cc43e85fd1006))))) (q (q (q (q (w 0x21ca1d7c83f0ac6 0x168413680650406 0xadc0b281850e1e 0x21f40658111021a) (w 0x158c2fe880309e6 0x1f12088c3af107e 0x16340b2868905ae 0x12d6229875a895f)) (q (w 0x12bc08680a1018a 0xa0c2d386dd0bfe 0x200c18081110b1a 0x524279887d0bfa) (w 0x158c41f8617075e 0x294c50883828223 0x4442b343af917e 0x15be1a286488223))) (q (q (w 0x13cc43e80fb0ace 0x158c07a877b0d2e 0x21442cc887281f7 0x20fc20584f109be) (w 0x158c088869701f6 0x31a088c2f301f7 0xbce086811303d2 0xa8c2bdc1650f39)) (q (w 0x31c0dc82b7022a 0x28449584b48b33 0x185e06e8ae8896b 0x4340b284af0f8a) (w 0x19cc12280d9096a 0x21d440f82831546 0x197436c85890602 0x1b4435586dd0bfe)))) (q (q (q (w 0x21c42fe880306c6 0x18be279887d01f6 0x73c138845b11b9 0x21cc31785990c6f) (w 0xc04004801d0b42 0x200c08883630b12 0x21f407d88710bfa 0x4ac2e4400989e6)) (q (w 0xa840e2821d0476 0xb24387887b030a 0x1f1409786bf05be 0x2e408681650316) (w 0x1b7433585890f3e 0xd8c18080090d2e 0x21c42fe88030222 0x2e6279887d01f6))) (q (q (w 0x73c1d1833d0571 0x6143bd8605093e 0xc9c35f86750e1e 0x207c0b2818b149a) (w 0xfc42c4830110ea 0x1a8c36e865d0cd6 0xd8c36886ab0da6 0x21c42fe88030222)) (q (w 0xfc279887d01f6 0x4ac2dd810c8257 0x2434b80b90d9a 0x2e40f4839c8173) (w 0xd8c36e85ff0cd6 0x3ec43885fd0222 0x214205cc0090d2e 0xed4205848707ce)))))) (q (q (q (q (q (w 0x16c1b3883f0692 0x19744a381c707f2 0x3ec43883630dba 0x200c00486970222) (w 0x16e279887d0bfa 0x102c42880c50765 0x1d6c02d835b107e 0x3ec088877b013a)) (q (w 0x159a02dc4f310fa 0x114c43d875b11f6 0x12bc08680a10c46 0x17fc180805b0292) (w 0x21c408883630dba 0x1a5c279887d01f6 0x17f440182830012 0x214405987b680b7))) (q (q (w 0x1d6c2ac88fb0c5e 0x27416589eb10f6 0x12bc3e2832711d6 0x16c25a810d02ca) (w 0xa0c4a38673035e 0x19ac2c4830110ea 0x22fc36e85ff0cba 0x200c08883630da2)) (q (w 0x21f407d88710bfa 0x2e4004869709e6 0x16c15b85fa80b7 0x2600486970172) (w 0x197445888bf033d 0x16e36e86d30da2 0x3da004c0090ac5 0x6e415140b995a2)))) (q (q (q (w 0x13439a40c7818e 0x1e2004c009009b 0xba07bc1c70346 0xe6c1fc402f8066) (w 0x21cc09181cf0696 0x13c401786970b42 0x20fc20a87350012 0x21f42d288030602)) (q (w 0x6ec14f403389e6 0x2bc207dc2b70f1e 0x1b743ad866b05ae 0x137c04f85a70236) (w 0xc0431585a110e6 0x13cc43e85a51006 0x1634037870f0d2e 0x2403686cd01f6))) (q (q (w 0x105439a8b190066 0x23ec04c4033907e 0x2604136887b0406 0x1a403386df0e1e) (w 0x116c2d0887300ba 0x1694401830104a2 0x13cc43e80330012 0x158c2b38009809a)) (q (w 0x84412b820c8067 0xc043e784b6809b 0x28ec31288768133 0x87c33983230e2a) (w 0x197433582fd0506 0xa4474409f8bfe 0xb4c58440298056 0x3ee0a687c48057))))) (q (q (q (q (w 0xb7c1678ad502f9 0xc142a289c28223 0x8a40db82108257 0x66a027c1df009e) (w 0x61600780150032 0x2b3a0c5c44b0876 0x2672032c06504da 0x13ec0e1419f88ea)) (q (w 0x28d20d7c56b0ae2 0x34a0dcc4f90376 0x3e0078019002a 0x126200cc04f0411) (w 0x612027c43908e2 0x1aa40c241c38792 0x8264cd81848407 0x5e4cd80170405))) (q (q (w 0x34e034806d01a5 0xac417781b70535 0x80e036819a836f 0xba413a80190422) (w 0x1cac27c80c305da 0x4ca00cc1bb056e 0x4ce4ba82ff03aa 0x40210ec7030ebd)) (q (w 0x16745524101856e 0x95e1a981168453 0xd4407081d50e99 0xac18a847684eb) (w 0x5ee0c6817a8573 0xc94339822d0c99 0x5bc17f8a9d0486 0xdf439f424392ea)))) (q (q (q (w 0xe4419682a285d3 0x6ec25d84bd0072 0x2294428403989ea 0xbbe0b4879085db) (w 0x72445d8617043d 0x1974155897505fe 0x293c38242ab8506 0x208a196c1e90e9e)) (q (w 0x272c416433d8a5a 0xa2c1ed86ca86a3 0xb7401889d886b7 0x49636e866b024a) (w 0x162c16c890b0645 0xdf616983ec86cf 0x7f439683e1051d 0x24b20d5c2d90356))) (q (q (w 0xb6410f41fd85b2 0x1d8c16b882c8737 0xd0a1cec58d0f06 0x2841c886c10592) (w 0xd0e228838f07ce 0xd821c8c43f0309 0x1cba02bc2bb00ae 0x221d1c40f0826)) (q (w 0x1d404940098826 0x6e064801a80eb 0x21ea049c0cb071d 0x32616c82d7163e) (w 0x7621c7c8fb1095 0xed62848505058a 0x57e0af811b01a5 0x85e29982170cf9))))))))) (q (q (q (q (q (q (q (q (w 0x2c321edca0101d1 0x15521f0c66b0bfe 0x13d425d42498492 0xfb62ce884c87cf) (w 0xeba03bc07706fd 0xdfe18088af0faa 0xc9203cc1bd00f1 0x169440241bd8c86)) (q (w 0x178409f80168873 0x270a09fc6d70d66 0x1bc03a443b917e 0x13dc0cf818480eb) (w 0x124a21fc5e10906 0x11d435a444b8322 0xd34236447188de 0x11d60068780869b))) (q (q (w 0x1522188c00d0621 0x3400c4487801a 0x3600681ae8033 0x6be2238471087d) (w 0x34a249c44f142d 0xa0c53d44998176 0x2940578006895f 0x3742f740078506)) (q (w 0x118434c40af81c2 0x12d6331804881c3 0x8fa070c30d01c1 0x61c3f889990d8a) (w 0xc362d28810847f 0x20320dfc2d7037d 0x9740c544bb8b4a 0x1e642db44bd8322)))) (q (q (q (w 0x992279c5a9137a 0x17d431c8ad90a8a 0x17e02f80630bde 0x1fc00dc0bb0035) (w 0x1e627c807880c7 0x432016c3cd0059 0x18c242407f82be 0x61c13d806f0122)) (q (w 0x33405e80d280c7 0x282c24c80b88177 0x34a0afc2b5030e 0x5a433040ed81da) (w 0xc8c47089c284cb 0xd7e0b9835e8647 0x98e291826313e5 0x148e0c8806f0171))) (q (q (w 0x1e4a201c4030e7d 0x282449e452d89ba 0xca299c2830526 0x4141494549881e) (w 0x8b454941058b1a 0x1566376888e845b 0x158e3b2804b0eb1 0x1d5c3bb84430e15)) (q (w 0x76416288988887 0x23b2284c5090a0a 0x16943a7426384c6 0xc240a582c08acf) (w 0x1b7416982850b62 0x52e2d486d1117e 0xeec1df85bd14a5 0x13b421e83051602))))) (q (q (q (q (w 0xa3a160c6d1117e 0xd32119c8170466 0xc0416283830b5e 0x132a169c539117e) (w 0x8ca184c4c90092 0xb82116c539045a 0x16342a842338b1a 0x1604580830885c3)) (q (w 0x1cca1a6c5390afe 0xeee20a84010972 0x16342d3837f0da1 0x1ca21dfc59d0e86) (w 0x1ccc1df84cb8b4a 0x1cfc17484010776 0x167440843bf882a 0x167443244ed9002))) (q (q (w 0x11bc0c245519122 0x96612c88a08ae3 0x16663bc859d0f0d 0x16c6430859d10f9) (w 0x70a21fc447087d 0x4fc3f541c3879e 0x110c3f545b78ace 0x19cc57481048887)) (q (w 0xa0c12283011542 0x203a051c0a30156 0x149c17040ab81a2 0x163433c40d185c6) (w 0x237c07d8556820b 0x1b7432e83011546 0x16342d386d1117e 0x16342ad894881f7)))) (q (q (q (w 0xd0c58e42d585aa 0xefc2a482e1835e 0x1b7420a87330bfe 0xeec26f858d0b4e) (w 0x1ccc3a084cb0a0e 0x3ec10742e3882a 0x1a9c311893d0ce6 0x16a42c683011546)) (q (w 0xb8c26580fb85b2 0x1b4c32e85ff1162 0x1cec2c685a70dba 0x16743a183bb09be) (w 0xb8e20084150e66 0x223a1a1c4510721 0xb441494391843a 0x2142142c58d050a))) (q (q (w 0x167443142d18886 0x168410043bb910e 0x227a1dfc2e31086 0x64a221c86b0b3a) (w 0x5c541847904f6 0x2c742f0843f027e 0x20ea09fc4d11106 0x114641e819387fa)) (q (w 0x15140e583050271 0xf6c084413989c2 0xc242fb85cf00be 0xd340838ad901aa) (w 0xc942bf8581050e 0x114c04e82850f22 0xb5c0b885610aba 0x17fc30a866b0152)))))) (q (q (q (q (q (w 0x22fc1da86ab0dba 0x17e2c685a70da2 0xc0c2eb857d0761 0x35618083b5058a) (w 0x72e42485e10b8d 0x35429c8033061e 0x28c36082450592 0x19ac36c828305aa)) (q (w 0x1aac36e85ff0cba 0x1b4445f83f1076a 0xd5a051c58d0b4e 0x3561848a690a86) (w 0x3a418382270395 0xa4c01082c90212 0x1b742ff8615052a 0xfc42c685a70da2))) (q (q (w 0x352001c0010006 0x18d4313863d0cea 0x89c2db884881ab 0x5ac0bb831f05a2) (w 0x3542c082930006 0xc3c355800103ae 0x17fc082863d0bee 0x22fc1f883b50dba)) (q (w 0xe2c685a70da2 0x178435988c70b95 0xd3414788490592 0x18840018231036a) (w 0xfc41da86ab0be6 0x17fc08286d1117e 0xc3c2c685a70dba 0x21242db82d08007)))) (q (q (q (w 0xf84116816302ee 0x17fc0198003102e 0x169c36c86c70dba 0xfc402f80a30b1a) (w 0x3a636b883a8007 0xe00180a1107e 0xdec1a0852102a9 0x178427b819f030a)) (q (w 0x4019830f1092 0x35433786b70a72 0x128431e863f0612 0x1aac36e85ff020a) (w 0x1b4445f83f1076a 0x35624f858d0b4e 0x20fc05082e301d1 0x17c051800301aa))) (q (q (w 0xb8c1df841307e2 0x11b432f86928007 0x16bc26483a10f36 0x174c2eb81630afa) (w 0x1aac2a28107060a 0x16342d386d1117e 0x17c206800280bf 0xefc171841307e2)) (q (w 0xc202883c8007 0x6bc09f400385c6 0x104c01988491076 0xefc00184db05c6) (w 0x2104249884880bf 0x103402f40a38eaa 0x10141a9886a80bf 0x136c02f854d08f6))))) (q (q (q (q (w 0xefc209800309aa 0x197456183748007 0x163427085a70dba 0x35619b883c80bf) (w 0x204c001840d00be 0x352001c2e3077e 0xb8c001840d07da 0xc171884a8007)) (q (w 0x17e1f6883c8007 0x3a63b3859d0eb1 0x342083c22910bd 0x1b4c45886dd0bfe) (w 0xe0428d8a0281a3 0x5de2cd884c8213 0x2a5c41d41b59086 0x2b405480a10eaa))) (q (q (w 0x2a6209803305c6 0x1034458881309e5 0x199c281846508d6 0x163408f81b1070e) (w 0xf5452040ad85b2 0x125c3fe85e30a56 0x60c23c85a50892 0x1dd43aa883b07ee)) (q (w 0x16cc2c680ad107a 0x2b620685cd05b2 0x14ac0d8c3751079 0xb8c2c680ad02e2) (w 0x101405482d90826 0x17c20980330006 0x14b2001c2e3080a 0xae2054c58d05b2)))) (q (q (q (w 0x17fc369858d01a2 0x14d41d340ad8dba 0xf7c23588ff1162 0x6f433383850852) (w 0x163448289531252 0x1cba068c3070b52 0x11da001c00305c6 0xb6428883930142)) (q (w 0x75e1fe824e8397 0x1b7436985ff0355 0x6ae2c684e90b4e 0x218a116c58d1559) (w 0x1694118c83d09ce 0x93e3838854848b 0xa162d185a510c9 0xa1e019837910d9))) (q (q (w 0x8c2048c27b0121 0x852147caf70b42 0xb544a38673012e 0x1b8c335865d02b2) (w 0xf9c28780730dd6 0xcc414882930346 0x206c2c6830105b2 0x1ce2d482830946)) (q (w 0x1cc0acc59b10dd 0x21ac400828710ce 0x856142828f0006 0xa5602f840b10bd) (w 0x21da10ac5a10429 0x195416a8673012e 0xcc418582930cce 0x206c2c6830105b2))))))) (q (q (q (q (q (q (w 0x222425185a90506 0x1cf204bc8430e7a 0x210c04b888f035e 0x1544432888d100e) (w 0xa14147821510e6 0x76e2d081db012f 0x76c04b85530755 0x1ff420587fe812f)) (q (w 0x274003845283b7 0x17fc00181031036 0x197418086730506 0x8562c685a70dba) (w 0x169440380fb0722 0x1b4c32e85ff1162 0x40c2c685a70dba 0x154444480970006))) (q (q (w 0x16340e583ac850b 0x36405d8aa48397 0x197410a8aa10eb2 0xc2c685a70dba) (w 0x168c4008283012e 0x25e432815910ca 0xcc04b82850b42 0x39205dc3f3012f)) (q (w 0x12944b686eb013e 0x24f42008841108a 0xccc16c83310b4e 0x25c40d858d0b52) (w 0x25c025841d0602 0x206404b40bb8176 0x10040da40bb8176 0x1f9205dc0970176)))) (q (q (q (w 0x39600180a1018a 0x107403984011089 0x25c02585a3166a 0x100404b40738176) (w 0x44a039c07302ee 0x2ee001810f0932 0x94c04b80731031 0x5de1218073812e)) (q (w 0xa4a0dac40f00bd 0x40c2c68291041e 0x16844a0420f8006 0x165a121c4c300e6) (w 0x22bc003425389c6 0x247c2958665008a 0xb5c32581bf0fe6 0x40c40d858d02ea))) (q (q (w 0x11618082830006 0x2c0c34780a50169 0xee42ef884904a6 0x206c2c68495092e) (w 0xb6414183dd0206 0x11fc00181870c46 0x18f205ac95b0eea 0x11244ff8755162e)) (q (w 0x27c32e80b5084e 0x1b4c458881b108a 0x24f401386d90d8e 0x16342d386dd0bfe) (w 0x12c42582d90f42 0x1406f8672813f 0x2114141881b013e 0x17fc49e80270cba))))) (q (q (q (q (w 0x1e842c685a70dba 0x16025884b05b2 0x109c2be83710169 0x24f400289790cae) (w 0x17fc45886ab0d8e 0x1b4c36886d90cba 0xa0c2c685a70dba 0x12c42582d9108a)) (q (w 0x1aa418c8ae0800b 0x27e2ef81870026 0xfbc3a883191621 0x22f43aa81650142) (w 0x27c3ba80e307a6 0x1457b83ab0bbe 0x1004426884b05b2 0xc4a080730066))) (q (q (w 0x1602582430b1a 0x3341dd808f01d5 0x50c22180d30396 0x11fc0018449123a) (w 0x83c154408f90de 0xa0c1d482ff04ea 0x169c36e85ff0cba 0x2d616c858d09be)) (q (w 0xdb424b81910e19 0x209c19e850f03d6 0x110c22c81170bba 0x2184437828710da) (w 0xc643fa40df8006 0x59c48184430bbe 0x1214086870d01a6 0x11fc0018187054a)))) (q (q (q (w 0x232c19440e390de 0xbe412589790456 0x29407180d91176 0x1de4013808f0eb2) (w 0xb6431180b5127a 0x250443080df0636 0xa0c1ee80031036 0x197433586d310ce)) (q (w 0x1b6436386dd0bfe 0x154402f84df0b4e 0x16121858d000a 0xc05c80ed0175) (w 0x1aa418c8184811f 0x4e2ef81870026 0x1ff405cc59f1099 0x21ba05dc0050802))) (q (q (w 0x1440080e38b3e 0x232c21b40058176 0x140c1c2846708c6 0x88409b89810f8a) (w 0xc0416c881b0b1a 0x34c075810c8177 0x31422480bd00aa 0x1e202ac003030e)) (q (w 0x3ac078808103ce 0x1bc031809104f6 0x1543aa835f0e12 0xeac26f88450eea) (w 0xc3d580bb15ee 0x2cd403983dd0486 0x107400283ff0066 0x10043ba40738096)))))) (q (q (q (q (q (w 0xb640b2815f0cc2 0xcc00182b5011e 0x1074039800507fe 0x122c18b40738096) (w 0x260436883850836 0x1f142d38221026e 0x206c2c684df016a 0x20f418082d910ce)) (q (w 0x594482407987ba 0x21840af808f0ef2 0x169c36e866b1282 0xb642c6883d09be) (w 0x219403c8801056a 0xc0398243000a 0x250437b886080f3 0xc10a80818ac6))) (q (q (w 0x20f426f800500f2 0x23e121807310ca 0x148c43581350e19 0x1b1c4a08861050e) (w 0x142c685a70db2 0x1e404780ab056a 0x219441e84df0006 0x1142002c24300e6)) (q (w 0x102401940738802 0x7f407b865280f3 0xb6414185a90b1a 0x160028aa4811f) (w 0xd940a5822f0c7d 0x206c2c683070ff6 0x1b7433582d90b52 0x24a2048c6d31162)))) (q (q (q (w 0x1c29940bd82d2 0x34c17b80950ce6 0x61c23c810d02c2 0x96405a859901ea) (w 0x42c2d883ed0dae 0x13b43b086c10142 0xfc4081881b1122 0x169c36e85ff0cba)) (q (w 0xf74121859d0b1a 0x34a003c0050006 0x1d940bf810d13ba 0x85400180e50f0a) (w 0x197455180d907e2 0x142c685a70dba 0xb843b140b5800e 0x1b742ff800311f6))) (q (q (w 0x39410283e881db 0x19cc10780c901da 0xc0410a8aa306fe 0x17fc32e86d10506) (w 0xf742c685a70dba 0x141f880970006 0x40c07d87fc8193 0x22c436e85ff0cba)) (q (w 0xed420780030da6 0x16342d386d1117e 0x3b600283f1000e 0x103c05a88fb0ea9) (w 0x1c1f8821501da 0x1d7205ac0050006 0x23ec2e4839d0a4a 0x109c1c281551096))))) (q (q (q (q (w 0x191413983c1091e 0x54c4c886350052 0x11844f180dd03a6 0x5bc0bb83d7153a) (w 0xb2416580b50292 0x2a8c3398651041e 0xa0c180821505aa 0x197433586d91036)) (q (w 0x1a6c36e85ff0c3a 0x103c00183dd0db6 0x169c36888bf076a 0x141f880070b1a) (w 0xa620787fd01da 0x1d2c1a589f11019 0x2742c0876f0fe2 0x2843a78b230526))) (q (q (w 0x32440786d711f6 0x1aac36e85ff0006 0x1c2c685a70da2 0xcc00283f1012e) (w 0x2444c040b58052 0xb642dc8385060e 0x22c42d4896d0b1a 0x1c8c3a740918da6)) (q (w 0x15c12882f7019a 0x61c23c898506c2 0x2443b787f101ea 0x4ac16c85b9084e) (w 0xed405a85a901f6 0x17fc32e81031036 0x22fc36988b10dba 0x90c2c685a70da2)))) (q (q (q (w 0xfc404b80070006 0x1e00280290066 0x13dc5904029914a 0x15e107885b0bc2) (w 0x13dc24e83cf001d 0x102c42485e11336 0x634212844f00ae 0xc019837f080e)) (q (w 0x25c00385ff0da2 0xfc410a82830052 0x197418086731546 0x142c685a70dba) (w 0x12740cf880a80af 0x200c40686f109ee 0x12541dc843c816b 0x1044331845b0092))) (q (q (w 0x14e44d98383044e 0x1d3c227818d016a 0x1b74335809d060e 0x1b4445f83b5012e) (w 0x200c1f8858d0b4e 0x8fa024c003000a 0xebc37880b589ee 0x61c23c816105ee)) (q (w 0x200c024876f01ea 0x1b440018057101e 0x25c121858d0b4e 0x12600283f10052) (w 0xa5202bc40b00bd 0xfc4024859d000e 0xbdc03b4049800a 0x1a2432780f508f2)))))))) (q (q (q (q (q (q (w 0xe142b284270ede 0x200c09b82f50122 0xb64095896d0ffe 0xc081881b01f6) (w 0x22c436e85ff0cba 0x169c36888bf0da6 0xfc404b82430b1a 0xa400385a9000a)) (q (w 0x1b4c45880490532 0x191a03bc58d0b4e 0xd9c0458247015e 0xbfc09982a911d6) (w 0x22c4351866b1036 0xa0c51d82d90da6 0x188c05980a70cba 0x16342d386dd0bfe))) (q (q (w 0x11e417b807e8117 0x22c2cc855701ea 0x188c07480a1031a 0x217c27685b1027a) (w 0xa404b804900ee 0x1b7432e85ff000e 0xfc42c680030b4e 0x176a003c0050b3a)) (q (w 0x90c00188a5071e 0x141f8804509be 0x1d7c47d88a48053 0xc0228029111e) (w 0x1c00283f10486 0x212c051883e8053 0x25c26d84df09aa 0x1c00283f10052)))) (q (q (q (w 0x9c2f684168093 0x75406e852b0162 0x1fdc54c8169129e 0x206c2c6804905ae) (w 0xc0414180030206 0xfc4014809709be 0x2d2013c007000a 0xeac41f87750bc2)) (q (w 0x25c26f80271096 0xfc412180030052 0x90c2b68007000a 0x18041074027800e) (w 0x75426285d51386 0xa6180828305b2 0x114014840f1085 0x40c2c681ef091a))) (q (q (w 0x90c00283f10006 0xcba014c027000e 0x23c21387270ae2 0x1c2403783d500ea) (w 0x2be412f80d102da 0x20fc0c686f71076 0x90c40d85db0756 0x136c26a82d909a2)) (q (w 0x141f8809709be 0x131421d40458006 0x11455487f70cca 0xfc404b830105b2) (w 0x10a43274045800a 0x39c04786f90862 0x15408d883b01a6 0x25c18081031036))))) (q (q (q (q (w 0xaec0ae884507e2 0x11e40c382430fe2 0xc3ba80f5107e 0x18c3844049800a) (w 0x176c12a835f1076 0x11e415d8a290092 0x1dd43f880f5030e 0x2bdc1d5883f108a)) (q (w 0x135426f8a71008a 0x90c0018029012e 0x1344002859d07e2 0x15b401385a9000e) (w 0x1c59280070486 0x1694002859d0486 0x2b0c3af4005800a 0x1662003c0050e9e))) (q (q (w 0x9e44c84ed0556 0x3ec10a89ed111d 0x197400181031586 0x1b4c45886dd0bfe) (w 0x169c36888bf076a 0x164c1f880050b1a 0xfc40da85a1114a 0xd52014c5a50066)) (q (w 0x16343c9800504c2 0x11600285b51036 0xcb43b7826d13e9 0x142c680031546) (w 0x19740cd801d004e 0x1b7406c80ef01ea 0x7a42d3810f14b2 0xfc4002881b0b1a)))) (q (q (q (w 0xa40c6812f0b3a 0xf3c2f1401d8006 0x261424b8495001e 0x11e400187f10b3a) (w 0x762d2801c801f 0x203c3c2814f0e31 0x1c12013c0050b1a 0x1b7440d82ab13ea)) (q (w 0x1f5c002858d0b4e 0x178438b81f70352 0x11bc00a802702a2 0x44c02e806704a2) (w 0x1f0c062818d03d2 0x114164863301f2 0x206c1f883b50152 0x19ac2da819b007e))) (q (q (w 0x1b742ff86d1117e 0x304002858d0b4e 0x740508003016e 0x15a013c5a50052) (w 0x1674013885f07e2 0x9e001801d018a 0xe5409d894d001d 0x14c00a815d089a)) (q (w 0x9c3f88479023a 0x3040cd87c301f2 0xa40c6801d016e 0x2aec087400f8006) (w 0x235c15589830352 0x206c04e83070e9e 0x1b742ff866b0006 0x56002858d0b4e)))))) (q (q (q (q (q (w 0x763a282150edd 0xc1c00a84bf0e9d 0x19740f4801d013a 0x1b4445f83b50dba) (w 0x1694002858d0b4e 0x561f88029001e 0xc3200ec0590009 0x3a416b858d105a)) (q (w 0x542ce83f10b32 0x16040e84015801e 0x114c40380950002 0x66c02281050b6a) (w 0x14405082d7042a 0x2324087899f000e 0x3c40d81e90b42 0x1fc41a5818701ea))) (q (q (w 0x19ac0148003002a 0x1aac36e85ff0cba 0x169c36888bf076a 0x16941f880050b1a) (w 0x13b456e810e800f 0x1694002800303d2 0x61c00380e905ae 0xfc4007801501ea)) (q (w 0x12003c0030052 0xe32003c0070dbe 0x12c3c2400f86b2 0x250200ac0070ef2) (w 0x2aa40404027800e 0x19ac00182ff0f2e 0x16342d386dd0cba 0x158a014c283000e)))) (q (q (q (w 0x87c08782d7018a 0xc551830101b2 0x197400380050b1a 0x1260038422808b) (w 0x12402580df01a9 0x9c0198187008a 0xc0f48029002a 0x169c36c86c70dba)) (q (w 0x2ac1ee80050b1a 0x40c07d4015800e 0x1b742ff865d0006 0xa636988b10532) (w 0x8b40c383450c15 0xdbc17f88630b32 0xc6c014839b05b2 0x169c36e85ff000e))) (q (q (w 0xa0c00180050b1a 0x4544e0819a8053 0x254052868914b2 0xbf417c893d032e) (w 0x1e5c16c862301ca 0x1b742ff865d0736 0x16cc002858d0b4e 0x7a401482830006)) (q (w 0x169c36988b10532 0xcc00a80050b1a 0x10044004015804e 0x5600a87fd000e) (w 0x1634015896906f9 0x1b4c45886dd0bfe 0x1c00a88a68053 0xc143886a8057))))) (q (q (q (q (w 0x122440c8045800e 0x3ea024c0150056 0x1974001810310ce 0x1b4c45886dd0bfe) (w 0x11cc2e1858d0b4e 0x12400380150452 0x1441fe80ba80a3 0xac24484730092)) (q (w 0x1c00a85c30452 0xf0c1de82628093 0xd6c0be85af0ee2 0x6a430881990556) (w 0x187c11188e9095e 0x299c445844f0c72 0x87c193850d0596 0x9bc10a83fb039a))) (q (q (w 0xb5456189470602 0x206c433884f01f6 0x19ac36880030206 0x1b1c36988b10bfe) (w 0x182424480490db2 0x170c114802b08e6 0x169c36e865d002a 0xae002858d000e)) (q (w 0xaa024c40101a9 0xca00ac0151032 0x146003802b9282 0x213c43688fb0005) (w 0xfc1194053800e 0x22fc36b80a10036 0x169c36e86d10bfe 0x219c002881b0b1a)))) (q (q (q (w 0x114427886d0006 0x14c3ac82d70912 0x54071800700a2 0xf74552401b800e) (w 0x1d6200dc0070036 0x1c00180510dee 0x6ac1ef80ac807f 0x10c436e866b09ba)) (q (w 0x22fc42782d9026e 0x142c685a70da2 0xfc11484730036 0x1f7453e4045800e) (w 0x193c17d804504de 0x19ac45f84dd0122 0x10a421886dd0da2 0x11cc10d81370b4e))) (q (q (w 0xb6401f8229109e 0x206c2c680510912 0x16cc0038867000a 0x25bc50c403f8036) (w 0x2b411c84810142 0x137421384350ef2 0x6c1728137013a 0x22fc36e866b0946)) (w 0xf542c685a70da2 0xcc01f801d0e1a 0x1c4358003004e 0x8b))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1245237),(2,434216),(3,1761333),(4,123159732461593),(5,1491011),(6,633898146676459637213073375418),(7,1040449725315408025),(8,1085494519158644788),(9,9408924968811421229209),(10,12214665269),(11,9445818456958974992544),(12,8892362054164602585128),(13,68176700948533),(14,57178161651729),(15,10920940888539839766533),(17,11953868503918762827785),(19,794677),(20,1697974165896126517),(21,1835222),(22,4888573283318027548572236979077265),(23,14295310469),(24,12281348129),(25,1835104),(26,68916889244796380622594100),(27,103366442131508),(28,623994323872435739228702670888),(30,5111761501465224958596606862622853),(31,57180376440860),(33,49187399159698885837442717665382965284),(34,69218862057931652828151861),(36,139102582923348),(37,16980287575),(38,574473698252265853157117050920),(39,77380661308244186030014624),(43,8456421461),(45,933445177628139969417761447958),(47,8456421448),(48,3300654586387551407578436753094382396029157380),(50,10920936402533539454993),(52,84121834545192),(53,5132046384832818330974456249745432),(54,84121834528808),(56,139649050722388),(57,14363033687),(60,1835093),(61,8302034749398522765457),(62,370272078236985594391291418254612587675654),(66,1139543211977056444),(67,1052319159539291687197358874665),(70,1013430326977044532),(73,117111746928692),(76,520014601475679303397355394375278836285495),(77,671075930386694168),(79,77077913344503162709680200),(85,117659959001142),(86,933444572685560758694324846612),(87,14647012062339440762884),(92,12281954376),(94,38388006981251042021466141),(95,117107988783156),(97,86321931657268),(99,6936804518167793008680),(101,117108257234996),(103,117108525670452),(106,139102582898760),(107,959370087005102132),(112,314466089824173472353328816150),(113,117660026126422),(116,85770363387932),(117,87421443301508),(126,113945944440104513876451369),(128,8449572640197643239464),(130,169328750534676),(131,14228111444),(132,7708197100479039342841568797958221),(136,20771337607260222950027690909901193232),(139,9335079445721493610551),(140,114859316620751256066301993),(143,1441221703773708313),(144,138548733771828),(145,38387232159441056570990633),(146,13909669259035871125545),(147,14228324376),(148,14020088513050675388461),(150,117106310570056),(155,572025879132864572),(156,14094924830806597034025),(159,626466576952123677159287758888),(162,4280113052792337539089),(163,8301967182756440096913),(167,4280113029701183987729),(168,9445872500153832145056),(170,59380540940356),(171,1245269),(172,127007955337302),(173,1139534415615606897),(177,4685995469456827211801),(188,1835033),(189,8301863581822665949236),(192,62642445476903897112291241387849605186),(194,14631420108),(196,9445746396615620681873),(197,139103322218702),(199,954848891298807869),(201,14227791944),(205,9798992004),(206,100616387936340),(208,13208377720165357707305),(210,16107044949),(215,9335137994716412043477),(216,5771952182),(217,10773132750418941878276),(218,8456511574),(219,1139511322648936488),(220,1139543212244238376),(221,125905154768936),(222,4686022485557973057568),(224,282116493962399353027904520014592402561219094099771416),(225,132506252427473),(226,1026915284114505769),(235,83571205922840),(236,7181353014),(237,14228570166),(238,100617059360808),(239,96218475716648),(240,127005338427432),(241,100616522227752),(242,15301640277),(245,1148541615004549206),(246,6287943164191462237342469626044425),(249,14362001433),(252,125354526973976),(253,83569930985496),(255,12282167320),(256,1753113),(257,689131016531525672),(259,4259926916113691908810741788105534876766470175),(260,77380144799409572540940448),(261,131957033582633),(262,8560118003803140194344),(264,8560118009300698333224),(265,38388006963242140734758953),(267,275399523937203129763014915681840055220586931456122910),(268,14362542104),(269,628949710179337841771832590396),(270,139103656787996),(272,4686036008454570442812),(274,2535581007851997329148947311476765),(275,124826276857169123924754470),(276,2089172),(279,114859759342613977125863469),(280,125358687723606),(282,111232981829720296198225965),(283,4686036008454570442844),(286,995365345026703420),(287,77379738971039950930436249),(288,8456593494),(290,125356607348822),(292,33854018585804027250221100),(294,131949717749847),(295,15436775526),(299,9335137992516649426999),(300,138546921832534),(301,38387674926353516323389502),(302,9445746393866841620625),(306,4686035992508430016541),(309,4686022485557838610463),(312,113949449821391272542658601),(315,596749970605233053198351302801),(316,689131016531509288),(317,132503030603816),(318,4280153589036804726801),(319,1711436586065633325),(320,4685941420764680347686),(323,8892294497969222975574),(326,14227767321),(331,64382863906313925882445969),(333,103366442385460),(334,103366442254388),(335,101166076821556),(336,103365100077108),(337,846777896022474804),(344,101717106917416),(345,101717107744820),(347,101715093651496),(350,314474553079809162984198832194),(351,1396149423549374486),(352,513166913103383048076600531757064463441950),(353,522476387559612454),(355,115460311799385590881239071),(361,4605580299914049595469388222275059528826806302),(371,307041168527758110209454997532),(372,131951596740632),(373,139100906020916),(374,15034122324),(375,468403501526147101),(376,139100905775156),(377,55012028439702429993312297),(392,105015642783903),(393,63145794036039534116643751904680681505),(394,33853944789819433645621292),(396,9445881516150522241184),(401,4686036005152948191280),(405,13577312605488242302993),(410,828746452464992317),(413,38387896246749454301323311),(416,11953868503918762827780),(417,139103053717710),(419,9335137994716411568180),(420,125358017388676),(423,1711436586065502237),(424,623968932186909668134944497693),(425,1139543212245655766),(429,124826092403235885968449555),(430,13135216812939207835715),(433,25233784933),(434,123315119551120690450546719),(436,14429241429),(437,117661972496408),(439,959335446885081129),(441,12281954406),(443,17046683745),(444,9335137992516650082390),(448,14020088513050675093573),(449,124826276857169123924820030),(452,563007132186959901),(453,1153045214564819104),(454,968387732626989209),(456,126452159528988),(457,1032506373524700886170258415676),(459,1441221702901375008),(463,4686036004056255078429),(465,1245281),(469,16108011625),(471,1022603457747123634779745738814),(473,1026937826854543508),(474,210015244607574),(475,8892371093253319286929),(477,125352782102614),(482,9335079445721493717047),(485,314474553079813667132507963450),(488,886432171444096440866301599842),(497,12544200348022960848916),(498,117108257136773),(502,14429438024),(503,1013427027301343385),(509,138552828133500),(513,131951596798039),(515,14228357148),(524,120960574496820),(527,4686036001856560750623),(528,1842040974185308206),(534,792349635115928326032622805040),(535,7859002094869243732020),(540,125358754791478),(543,9335137992517187461333),(544,66196547783641049131622548),(545,131949851967574),(546,4685968447862754172969),(549,8301863579623441440808),(552,14363033672),(555,9445872508949925167261),(556,1139532216122646624),(559,122408425186410819356295234),(564,4686036001306804994089),(568,8449622218285445210325),(569,139652339761278),(570,139100905914420),(577,1139543211977195725),(579,626470506219318860588716105780),(584,767554863178799545422083964932),(595,123709353599028),(597,107603142445550652047007842),(598,107598714970261185723138084),(601,959367336950964276),(602,63473212937128244489984954718591713319),(603,2576175538527417616293709780336700),(604,118207701368856),(605,131955824656438),(606,77380587521268990837203089),(608,9335137992517052792977),(613,118207700975640),(614,66797837569716715063312415),(615,572017632728244265),(619,13208332683068834390054),(620,1441176622521909277),(622,14094753694022233456687),(626,13577366650332836864017),(630,100064014549046),(633,4237314471934754689756865842958575123026116636),(634,128108608659496),(635,1153060607929049303),(636,132506789388328),(637,128108541542441),(638,282116493962399353027904520013685560622555532542328856),(639,1139511321576022068),(640,202317723689001),(643,14228324425),(644,210023767433302),(645,1139527816062410804),(649,4612154439521905582109),(650,111234310058345647269781549),(654,1013398437112299536),(655,963856090553565245),(660,38388006981251041686061085),(663,2576175536713622981926657091674158),(664,9445746396612265189471),(669,55616491349508640773226512),(670,138546787024920),(675,824242854582845526),(676,1835081),(677,881489780646695517812570234948),(680,126452293746774),(682,33854018585804027250196524),(684,126458199507046),(691,118207969411100),(692,7859137218253643218984),(695,1031441422924947508),(697,9445872500154502996125),(698,5192893616968061177324143782035518),(699,4685968447859532750873),(701,851268848044539966),(706,554652754017426409053639311400),(713,12214607926),(714,107598235323386772274356229),(716,86869875015710),(725,76473450434696401502257238),(726,1720444884831576111),(728,123153758814294),(737,117661972742198),(744,113945944521174806136946767),(748,1032506372676056076587421311017),(755,15301640279),(756,1445712659151773718),(757,11437553313091718209561),(759,1787965337157812228),(760,1080989263283986504),(761,1751958533056086060),(764,1000371008844342418965220769836),(767,3547445),(769,3318031),(771,3547409),(774,1744450650623841049373604325670916),(775,38388006981251041685930013),(777,17046683673),(780,959370085729984564),(781,1441185969645789209),(788,3252519),(790,421971238626584755520611895132466763333638),(792,10920981455022487576612),(793,3547433),(795,113949191170644276509335593),(796,1783483730447679532),(797,14499618272979467206722),(798,1819512527466643500),(799,1842030525603495980),(800,14942340130748496445506),(804,117111142948916),(812,107599010140684363212816420),(813,14095005895600561250359),(814,3547447),(816,4686035992508430024735),(817,210015244632123),(821,3547457),(822,12728730841903350251586),(830,11806479219254102499369),(835,3416405),(840,2150173131189928875084353894891550),(842,1580821747216007212),(849,3416421),(850,8449572640197643255860),(852,9445818456958840709280),(853,3383655),(854,3449191),(855,1013431426489106504),(857,1139543211977121980),(860,76776087717974078922547360),(861,38387896273747409478328345),(863,1441185968370720785),(865,2535603292889062655211326757535792),(867,3481969),(875,139103322153108),(879,14429265961),(880,9371617095063800545304),(883,522474735406546976),(887,1396185707164614694),(891,123709353599129),(899,15435874389),(912,572025879535616062),(913,172884213733463819398538863880952267128861),(914,1736856),(917,828752501658509364),(931,8486502191235196960902),(932,4685995469456827219999),(937,125354795409436),(949,846777895284269108),(950,1697926885889466390),(952,911200341589206863991125024801),(953,968358042658701342),(964,206716575555625),(965,15301681193),(966,4612235521360111583261),(977,1139534415078301748),(978,959367886706778164),(979,7932928701997742448692),(980,101717040627753),(984,13577312604388730732585),(985,33854018585813373099032620),(986,8560320691076481712180),(988,1139511871331835956),(990,128107400175764),(991,959370087072161844),(992,63473212966840619965446290012455157804),(993,1013428127551135879),(994,522474735540863008),(998,86871888371745),(999,945901049773382152848377610295),(1003,14228373534),(1006,113945944534685604750417968),(1007,139098824826910),(1008,2088985),(1009,8456306713),(1012,63473212974265539158703144723340951583),(1014,8301863579623105798196),(1015,2576143351784017126993728188547103),(1016,1013428126947205273),(1020,9335137994716412084412),(1021,4685995469457632526367),(1034,1153045206041075745),(1037,67),(1038,15302557813),(1042,139650191056927),(1044,4280153589037274497041),(1046,4280113032450902581277),(1048,1080989267109158966),(1049,887310291930628229),(1052,125354929627166),(1059,1441214007326769193),(1098,1711506404651393084),(1105,1441184869798633501),(1106,1736801),(1108,1720444885033271358),(1111,3383607),(1112,3416445),(1113,725163654659670032),(1115,15301746793),(1116,1860056470931300383),(1119,3383679),(1131,1441185968370737169),(1135,1720444884831944759),(1137,572025879736934462),(1142,262470492037476332793191841836),(1145,125356540239926),(1147,125358553505876),(1149,139102516387993),(1154,1441221703773716511),(1155,3449209),(1164,1148557008301629628),(1169,15435898921),(1184,1753185),(1186,628940642055360348704992313486),(1188,1441221703773904944),(1189,8855464076159572877366),(1193,37783433390988081404280864),(1200,93695551328666361425813529),(1203,1396163716931960863),(1207,1031448024021835924),(1211,1720444884831887391),(1213,1720444885033271351),(1215,2287643989510319243286),(1216,572025879132880958),(1217,1013398437112283152),(1219,16913301621),(1220,139103322153156),(1225,4685995469456827211805),(1229,9445818456958974943392),(1231,828750302635278469),(1232,16913170549),(1233,107598678058756990325727277),(1234,8855473099851636269140),(1240,1153045214563803169),(1244,2576128491667288936085707345477676),(1245,100066161918015),(1249,1720444885033402430),(1250,1720444885033213983),(1251,1135007172124975158),(1252,1135033560404377661),(1253,138548934672445),(1254,16106987561),(1256,14093884496544566591535),(1258,122060219670551),(1259,115463853326531619520241689),(1260,1441214007192395808),(1276,14020097521898996146236),(1277,13134604256868827963428),(1278,113945944440104512735600681),(1282,107598678058756989990314020),(1283,210015244501051),(1285,8301863596116719902868),(1286,1441221708136013856),(1287,108312969494662),(1296,125358620967044),(1298,38388006981251042021662752),(1315,945897415875457571913424764975),(1322,12281626696),(1324,828750302635262087),(1333,62129655554115),(1335,1396180210076278806),(1340,1835095),(1342,309519165997544756919495245870),(1343,139103322153093),(1344,1013431976714305617),(1346,8191322730618124664967),(1349,9445818456959444263057),(1357,4685995469457632518173),(1360,1396185707164614678),(1362,1753300),(1382,2535563671855448907461402672087084),(1383,10920936392637465042952),(1385,2150170654704944627616125928456236),(1403,15436906601),(1410,10201260056),(1411,131951865176092),(1415,1245271),(1428,17046683735),(1431,38387674885820568847179817),(1434,12214526006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743821 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a2c0f581910d51 0x1c34022886f0bbe 0x9c019803f003a 0x116003886b0006) (w 0x14022836f10c5 0x17e2022c0070036 0x19042ff88bf020a 0x1b44098842b0d22)) (q (w 0x1f7428b85190dba 0x169c37382ef026e 0x206c2c6886f0436 0xb942d9800710ce) (w 0x14137801b007e 0x1442cf801480a3 0x213a013c027008a 0xfc17280270a26))) (q (q (w 0x61200dc0070036 0x6a013c441052e 0xc37b803f94f2 0x1aa40278184808b) (w 0x1d52027c5df0632 0x11600d80450802 0xc52028c12d0035 0x2b409884d9141a)) (q (w 0xe7c09b84dd086a 0x1b4445f86dd0cd6 0xb94002858d0b4e 0x14417285d90172) (w 0x16342d386d3008a 0x892029c015000a 0x4dc26e87dd05f6 0x1b4445f881b073e)))) (q (q (q (w 0x1b74335867d05ca 0x14137858d0b4e 0x85c3578a8080ab 0x11fc3848029028e) (w 0x1dd40798055109a 0x276417b82ef02ca 0xa9400e867d04de 0x1b64363866b002a)) (q (w 0x17fc08c8003007e 0xb9444a80530dba 0x1b4c458804500a2 0x6c02580050b4e) (w 0xe00d84010b1a 0x560c883d5009d 0x6a00ec00701a9 0x6c20080030326))) (q (q (w 0xc278801c8007 0x213200dc3dd000a 0x13bc491859b0426 0x13c400d884b09c2) (w 0x248a00dc0050006 0x13c400d87fd0b46 0x1c55280050006 0x9c2002c1b90007)) (q (w 0x1184140400788b6 0x48c1a5838d0eea 0x1ff44218301039e 0xc09084190686) (w 0x76491840f0037 0x2512014c59d06ee 0x1201fc08304ee 0xc09085a10052))))) (q (q (q (q (w 0x14615b829e808b 0x14e00180cb0376 0x4843d180450065 0x14e426740458006) (w 0x200c43e887910e6 0x14c3d180450052 0xc2ce81210b42 0x116420c40298b4a)) (q (w 0xc01481211282 0x1162448a788053 0x1d0402ac4151095 0x1522031c02900b3) (w 0x12c399872f035e 0x1db406c83ae80cf 0x1be29c83010da2 0x1ab453789d50991))) (q (q (w 0x15e437c86f30cba 0x14e403785a70cb6 0x11c418085a10e72 0x16743a18549088e) (w 0xba439f804b0e66 0xa4031872f00ce 0x12c01487330996 0x6bc0bc402980c6)) (q (w 0xf42033c0630052 0x15e437980ff0d5a 0x15dc2d3865b0eea 0x210c1d5853900de) (w 0x2fc238819b0b42 0x2436b8a7f088e 0x2124031804b00be 0x105401480670006)))) (q (q (q (w 0x10543fe40098052 0x2403ac5a500cf 0xf7406a40098052 0xa420a80630012) (w 0xe8c06580508013 0x1cca014c0030376 0x1c8a028c0030202 0x7ec253871d0712)) (q (w 0x14c39d87350e72 0xc02880090b42 0xa9400583010052 0xa40298b048053) (w 0x2a1430c819a8053 0x116c23082c91166 0x32c4c08137028a 0x16a42c3878d085e))) (q (q (w 0x16843a340638006 0x1ef454287730ad6 0x118429b850f1166 0x8dc0a2806308b6) (w 0x1e3436f89810e42 0x15bc06585a90b0e 0xc040018009085e 0x9c41e5888c80c7)) (q (w 0x116c22e82cf0b42 0x26043908237026e 0x2c2c389cd0b4e 0x242178301054a) (w 0xa44a080630006 0x16cc2e684890bca 0x129c4e440638012 0x169c22d827110e6)))))) (q (q (q (q (q (w 0x16cc4918981026e 0x168400185870602 0xc0048419084e 0x1d6421380bc80ef) (w 0x1ec24a81c10a3e 0x1c341e482890322 0x1514032886b054e 0x1c8443388e3039e)) (q (w 0x19744c0845b0732 0x1b74335822f0c66 0x1b4c45883010b52 0x1ee27885870b4e) (w 0x147c0c684490d71 0x22c445f807b0132 0x1b4c368845b0cd6 0x169c0c289810dba))) (q (q (w 0x161c046896f09e2 0x1dc4338861107a 0x2c00485b30602 0x32c01485cd054a) (w 0xa82031c00300c6 0x15540e481f10346 0x8bc16482cf0492 0x19ac31988b1096e)) (q (w 0x141436e86d301fa 0xa9400587210b4e 0xc2c383010b52 0x97c016870880ef) (w 0x109c512852902e6 0x1dd40c3847d092a 0x1bdc3aa89cb04ca 0x1dc27889230022)))) (q (q (q (w 0xe642d985530792 0x32c4b7808d030a 0x4600180090b0e 0x26c41678a7d0abd) (w 0x19ac36383271292 0x150436e86d904de 0x169c03b845b08c6 0x178c4e689810e42)) (q (w 0x2c2d985870022 0x6141cc85cd054a 0xcc065896f011a 0xc1808009008a) (w 0x12da008c02900c6 0x129c38e827105be 0x260422d840f0e6a 0x154c39784f10b4e))) (q (q (w 0x161c39d82a50016 0xc39983010012 0x129c22f8734805b 0xb3c189871d0c7a) (w 0x211c193872f05be 0x19ac45886c7045e 0x1b7436986d90a82 0x1e2413789810e42)) (q (w 0x2c016873f139a 0x161c39d85a9054a 0x2c3c00183010012 0x3a2008c0290022) (w 0xfa014c003094e 0x11f4437871b01ea 0x20b42cc851d0026 0xa94014812f05be))))) (q (q (q (q (w 0x2340c283c90b0e 0x4c43740298006 0x53c2a885990b42 0x16c44b7802900ca) (w 0x1b7431980cb036a 0x161c02f84f10b4e 0x972016c0030012 0x16742f1871b0322)) (q (w 0x4a40d08060807f 0x15fc2c082890516 0x8401f842d03da 0x16cc0328631159e) (w 0x18cc32e866b0482 0x1aac36988b10dba 0x161c27885a70da2 0x56201fc44304de))) (q (q (w 0x61401f85510b42 0x6d42d8808d12de 0x24065805f005a 0x14c1ff802d8006) (w 0x53c384403f8022 0x166c00a87751246 0x11600485870026 0x43407583450079)) (q (w 0x68c02e8775030e 0x18c4567820b12ce 0x32c2d984c3039e 0x18cc32e884904de) (w 0x161c4e685a70dba 0x210a01ec0030012 0x11401e805d8b36 0xcc200802d109a)))) (q (q (q (w 0x44029802d007e 0x1d0c2ce8218805b 0x238a008c02d0022 0x5e4008402d8602) (w 0x1a4445785ea807b 0x10ac21a84c50cca 0x1f1430d81bd0a86 0x272c0b886bb144a)) (q (w 0x16a418088430eaa 0x17c42285a1094e 0xa9400585b3107a 0xc24480090b0e) (w 0x1014008803d082a 0x1f044bd40118022 0xf62d48397141a 0x10540bc84a70ea9))) (q (q (w 0x21c421403f8006 0xc253404580be 0x18e2d0875880c3 0x14e2d280530e51) (w 0x6ec3fe84b30e5d 0x14c02884010006 0x10644e3823c80a7 0xc2d9872909da)) (q (w 0x2425385a500f7 0x14c0d8854909e2 0x1a94399407f8006 0x1fe008807f0006) (w 0x2cd2040ca7d0f61 0x2132041c07f0022 0xb24213859f026e 0x2406b84191246))))))) (q (q (q (q (q (q (w 0x100439780030b46 0x1fc008808300a6 0x4600880670013 0x2952029c4050011) (w 0x14c0048011082a 0x46230826a8013 0x1360cd806d0099 0x8340ef84750535)) (q (w 0x11d2029c00300d2 0x1b4063820d03c2 0x1cac029819b009a 0x1c4c040538006) (w 0x1e18084e10b4e 0x11203fc3010c6d 0x2445240458416 0x3f4003884e8107))) (q (q (w 0x14f44d084e10b4e 0x1cc408383470032 0x105a00cc0030012 0x6f434584df07ea) (w 0x5cc31d87c512fe 0x1c2c2a1842b086a 0x9ec0e383230a52 0x63c108820d04be)) (q (w 0x14f44d080690b52 0xadc002872b009a 0x215c00581bb09f2 0x1cc408383010986) (w 0x20c42880190eae 0x1c8a026c0030012 0xc042c38389165e 0x17a446b406989c2)))) (q (q (q (w 0x2a2c3eb80d90e16 0x20ec12b87f107f2 0xd2c034853d0bc2 0x1384140812308b6) (w 0x643ab804d039e 0x215c00581070602 0x24398808310a2 0x1cc1bc40198006)) (q (w 0xc004853d0b42 0x21542d08aa4809b 0x2442d80190012 0x1a6001829a8033) (w 0xa82039c0030539 0xc15140878006 0x23e00180ce8117 0xbaa048c0030365))) (q (q (w 0xc17840958006 0x2660018648812f 0xd204ec00308e9 0xc17340358006) (w 0xde00180368143 0x1062051c0030f49 0xc3d340a58006 0x2a600184fe814f)) (q (w 0x1b82056c0030f69 0xc3df40b18006 0x26e001809a8167 0x14f205ac0030965) (w 0xc28540b78006 0x2ee00187a28173 0xaca046c0030119 0xc06140bd8006))))) (q (q (q (q (w 0x30600180ca817f 0x1ee2061c0030fd9 0xc24340c58006 0x32e00181ba8193) (w 0x1daa066c003056d 0xc03540cf8006 0xc6001803080d7 0x35a068c0030561)) (q (w 0xc06340d38006 0x35e001817a818f 0x15a206ec003036d 0xc01c40df8006) (w 0xe00180928073 0x6405b80050349 0x138403f85a68127 0xff414380e58b16))) (q (q (w 0x39e04980830032 0x2407380e506d5 0x21aa073c0930032 0xff404980e701ca) (w 0xff402b40938032 0x3b62ce874281cf 0x24e04980e70031 0x32c06680090159)) (q (w 0x2439240ad89f2 0x20c01940ad815a 0xfc407280568107 0xe0400f83e280af) (w 0x2b3431c87e90bde 0x160c14480470382 0x1bbc156822f06b6 0x1a1c45888bf098e)))) (q (q (q (w 0x150c335865d0c66 0x1b4c36889fd0a8a 0x16a418084cf0dba 0xb0c1fe84730b4e) (w 0x73c2c8822909c2 0x2b402b80090016 0x6200fc0190126 0x1fe200fc01f034a)) (q (w 0x53c1648713097a 0x248c11f877f105a 0x178427b804d0722 0x16842c58739016e) (w 0x1605b800506a6 0x1c8416782dd0f65 0x2892023c4b71302 0x7c1b4404d82d2))) (q (q (w 0x68c04340578032 0x724164863303e2 0x11c25b86dd04c2 0x147c05f83010b4e) (w 0xc0441e84f1096e 0x15c028847310ce 0x2c004822907fa 0x7c04180050b22)) (q (w 0xb7c02640058032 0x49a00fc5910866 0x14a002c009000a 0x13606580cd09ea) (w 0xe2028c0af0921 0x69201cc009019a 0xa32002c019000a 0x1400cc009081a)))))) (q (q (q (q (q (w 0x14e20a805e800b 0x1402bc00903b5 0x281c0a682be800b 0x364225870a8127) (w 0x19743638a6f0656 0x169c32d86f90dea 0xeac4d2883b00de 0x334041855310aa)) (q (w 0x20e0048301000a 0x2dc0048731009a 0xeac03785a6815b 0x2b42c580050aa6) (w 0x55a057c0ad0e0e 0x2b405b80af009a 0xb2405f808a809b 0x22fc1a787cf0ebe))) (q (q (w 0x1b4c368866b1162 0x20c01685a70dba 0x161c2d480cb000a 0x142a983ab019a) (w 0x20c01687388107 0x49a041c005009a 0x1342d980830072 0x6400285530012)) (q (w 0x21544d284ce8033 0x1b6420580448073 0x2401c858b0b4e 0x1427783f10aa6) (w 0x5342eb40058032 0x1b4445f83010eda 0x162d080048033 0x7244e8857f0ddd)))) (q (q (q (w 0xe645f88af0602 0xf2c1dc84270d85 0x116c232849b092e 0xc042d489c312f6) (w 0x1360048aa4808b 0x20e02f8005800a 0x14045c3fd020d 0x41c20580830012)) (q (w 0x41a002c009000a 0x1402b40098816 0x8d409c80a0800b 0xc1c4c988e3108e) (w 0x198c29c84ef04de 0x168440340578a72 0x1aac45f86c700ae 0x1b7436886d90cd6))) (q (q (w 0x2044404858b0b4e 0xe0c25a822680af 0x12041c8bf0a72 0x322002c04d0b4a) (w 0xbcc0ca8087079a 0xbc04c803b09f6 0x30405283431442 0x3842c9404d800a)) (q (w 0x32404340ad8772 0x130c27d8427015a 0x1fc1b140ad800a 0x2b43be876f09aa) (w 0x288401d804d01b2 0x29404c80cd0686 0x1426187cd0182 0x153c1e6800c8077))))) (q (q (q (q (w 0x2542df85c1032a 0xf940638115013a 0x2941a180c11442 0xf340ca400d800a) (w 0x1cc1f280c9022a 0xd0c0068a2109f6 0x3600280c1014a 0x11a2026c5491085)) (q (w 0x1ce2e6882508c2 0x1df43b7858f000d 0x107a039c073000a 0x201c3bf84e908c2) (w 0x1ce002807310fe 0x2b605b80958b42 0x2be05280cd08aa 0xee01d85a10099))) (q (q (w 0x16a4008840f1395 0x2bc01d80ac8023 0x45201dc3a3019a 0x28841f280c70282) (w 0x13600280a50182 0x1dbc3a285890c1d 0x29421380110efa 0x132008c7cd000a)) (q (w 0x4605b8011012a 0x4447d85a10019 0x2122006c03b0746 0xcc4a0800d0a92) (w 0x36019841305da 0xeca008c0cd0745 0x3044218755001e 0x22cc179403b800a)))) (q (q (q (w 0x1e2c1a48145005e 0x1ea404c800301ea 0x261c2d4878d0022 0x141808149016e) (w 0xd0c007801c8023 0x762d980a5019a 0x2882008c0110746 0x30404c80f51066)) (q (w 0x441d1802f800a 0x464a088a50b26 0x4204ac4ad0961 0x36019800d0826) (w 0x4605980370335 0x42006c5a50019 0xabc0ee81e3013a 0x4606880dd0622))) (q (q (w 0x36019800d1281 0x28a04ec0cd0b09 0x27407c80ef141e 0x33401780990182) (w 0x264066804c8133 0x13bc039801a809b 0x341d1804d0b42 0x1e34016803a8037)) (q (w 0x7405b89870b52 0x1ff4002802f0602 0x103c00683a30036 0xcc4a088a502f2) (w 0x7607c819a8037 0x4201dc5a50035 0x37c05b87790a8e 0xb244ec89f9120a)))))))) (q (q (q (q (q (q (q (w 0x19ac018873301a6 0xd8c36988b10dba 0x46002886309c6 0x6c01d884f02f2) (w 0xd9446f400d801a 0x3603c800c8037 0x3201dc5390889 0x794429400d94f2)) (q (w 0x136002800d0176 0x1ce00284151081 0x14039804d0e6d 0x1df2026c005110a) (w 0x184017875d0712 0x102c4294079800a 0x3344208af700f2 0x161c18084c3000e))) (q (q (w 0x344318737009a 0x29641014079800a 0x21fa04cc0d7014e 0x1443180790b42) (w 0x14431843900e6 0x45403680ea80f3 0x1df40c3806d821e 0x1bdc3ae82df04ca)) (q (w 0x1cdc060800d019a 0x119c4c0409d800a 0x304180878b00ee 0xff4429809d0e6e) (w 0x28e002804d00f2 0xcd450586610ef9 0x28c4028031017a 0x214c39b80c1009a)))) (q (q (q (w 0x1403c800d07fa 0x1f12026c079080a 0x4fc2bd407982ca 0x16ac35980170176) (w 0x1cfa051c0050bc2 0x13a403c40ad8176 0x1acc05180170592 0x162405685e10b56)) (q (w 0x13542c48108802f 0xd9421084f280f3 0x34244838908ca 0x22c439085051302) (w 0x1d12057c5a70da6 0x33401740b380c2 0x2cc03087590e3a 0x22c403c80af0e46))) (q (q (w 0x1b4c28285430d46 0x135419d85a70e42 0x162440d800d0912 0x2ce2d4830107ba) (w 0x105a031c0630ebd 0x10ac281846b0cda 0x254c0de84e7086a 0xb7c0b48389144a)) (q (w 0x162440d848900c6 0x2cc2d4830107ba 0x1dfa064c00d00c2 0x12da065c02f0b42) (w 0x33406588670462 0x7e425b40cb800a 0x18c16f881b0e76 0x5c05b80b300c2))))) (q (q (q (q (w 0x3402682a50602 0x18c16f80cb000a 0x206c05980610192 0xa941808017016e) (w 0x13f2059c00d009a 0xcec03c86ef015e 0xe94282881b039e 0x197418089810e42)) (q (w 0x22c413f86a30dba 0x162427485a70da6 0x21a057c04d0b52 0x18c0d18087811e) (w 0xb2416f81c903e2 0xf425b80470642 0x22c445f827f015e 0x1b44282866b0c66))) (q (q (w 0x169c39086dd0da6 0x2dc2d480b309d2 0x341528301002e 0xf7402685891036) (w 0x18e1438732802f 0x2b403180bb0995 0x1de2056c489016e 0x147c3fd80c11416)) (q (w 0x169401880d10e66 0x2be006806100f6 0x914059c00511e5 0x2be0028589015e) (w 0x8f203dc06100f5 0x1ccc05e80a5066a 0x2bc274807b0b4a 0x341ee8017015a)))) (q (q (q (w 0x3340624017809a 0x6143e1819a815b 0x2be04280c7019e 0x178441684f70592) (w 0x2b4066885b0eae 0x13dc06680ae818b 0x62c26040af8bc2 0x5940b6899b0dfa)) (q (w 0x2bc16488a30f8a 0x169c36e866b0bc2 0x8fc3eb40c9815a 0x32e00685e109ee) (w 0x29c089899f04f1 0x376066818701ea 0xc0406280c90349 0x316006804d0b12))) (q (q (w 0x3143c185a10195 0x31600b800d01ba 0x3262f084f70411 0x2dc00b80c50e49) (w 0x32e2d08af6818b 0x31606280df800a 0x322031c06310d5 0x178404b818d08ae)) (q (w 0xb240a880c8812f 0x874389882d0322 0x38646b85a10bc2 0x3842d0823f0efd) (w 0x1b7433585e109ee 0x14431c40e18b4e 0x264c16d82cd04c2 0x1b7432e8301105a)))))) (q (q (q (q (q (w 0x168444640518b4e 0xc04006807f01c2 0x1342c484e90b4e 0x15f4287857481c3) (w 0xcfc2ca81ad012a 0x1c744c9805104be 0x235c37d806b07aa 0x1b7433583011036)) (q (w 0x13a42d386d30d46 0x14600685e10b12 0x1c741db86bf0df5 0x15cc2418739030a) (w 0x19ac180807f09ee 0x3423c85e10dba 0x1cfc39880510e3e 0x1b4445f850901c2))) (q (q (w 0x173406284e90b4e 0x2dc00b804d0b12 0x146006848900c6 0x1d3c3b782c91535) (w 0x2b42d280af01be 0x162425d800d01ba 0x322035c725009a 0x1c141648191010a)) (q (w 0xc1c46b81690f8a 0x1d3c2d386dd0cd6 0x1fe00680970b4a 0x11e40c384830191) (w 0x342d2807f0ede 0x13427485890976 0x342f085c480ff 0x1ac03f8724810b)))) (q (q (q (w 0x122405b806300a2 0x80a028c017001a 0x63406b8a85014e 0x101a031c0cd017e) (w 0x260422d80630712 0x3743eb800d0602 0x63404c406b801a 0x20e400f809b0ea6)) (q (w 0x13403588f709ce 0x1400680dd019a 0x116c0318566803f 0x3418383891302) (w 0x1ae00680dd0fae 0x7c03585a50165 0x23b200fc051002e 0xe94232804700f2))) (q (q (w 0x1d2439089810b5a 0x1b4445f86a3060e 0x9fc36e866b141a 0x16242d386d31162) (w 0x2a92035c04d0b52 0x183200fc017003e 0x7c437780210082 0x9840e4814d03ea)) (q (w 0x25ec023803d00b6 0x19ac40d8301000e 0x9fc36e86330cba 0x1442d486d31162) (w 0x169c36888bf076a 0x1e026858909d2 0x5c00385a503b5 0x1e00b8aa5003e))))) (q (q (q (q (w 0xaa403c82890fd1 0x1974035814d00b6 0x22c413f86a30dba 0x25ec18085a90da6) (w 0x16242d386d1117e 0x1c392401f809a 0xf945104007802e 0x1cc4030871c802f)) (q (w 0x146c11b8431086a 0x162010c589001a 0x1c081800d0146 0xa94180804d0b12) (w 0xf600381030e4a 0xe5c13482bf0fdd 0x58c2bb811f13ae 0x1974335816b01b6))) (q (q (w 0x169c36888bf0dba 0x2584026858909d2 0x169c36e865d0602 0x106026858909d2) (w 0x10fc20a84790ee9 0x104392800d00aa 0xf60038103007a 0xfa020c40d000d)) (q (w 0x141400f84890e46 0xc04152800b0e42 0x340038041051a 0xfe2d089c8803f) (w 0xa34030801f096e 0x3439085050082 0xa940058301000e 0x1401e80cb0b66)))) (q (q (q (w 0x7c03a8006803f 0x7c1008006803f 0x1c20a8848803f 0x3345824007803e) (w 0x1bdc552401f800e 0xf6003800d07e2 0x5940b984010a75 0x1e1406082df0f8a)) (q (w 0x22e43ef87770e8a 0x169c36883fd0602 0x106003804d0b12 0x11e1f882c70edd) (w 0x2dc21382c9026d 0x14602580a501a6 0x17842e284ab00d1 0x1fec1fd857d0592))) (q (q (w 0x1443bb89c512ee 0xfc402080470062 0x1b4c351800d07fa 0x16242d386d1117e) (w 0x1b2020c007009a 0x122028c1870182 0x144552404987e2 0x341f8803d0082)) (q (w 0x1c5828007003e 0x1437b88f6807b 0x166002883880ab 0x16419a82650ea5) (w 0xff402a804b016e 0xff447b8005001a 0xb7c1324055800a 0x15402888f680b3))))))) (q (q (q (q (q (q (w 0x156002800d07fa 0xf402a800503f1 0x1a00fc007003e 0x114200fc01f080a) (w 0x2dc02583f1022e 0x21201ec005001a 0xdc03481c50476 0xde00287c50592)) (q (w 0x11442d184d70ab1 0xdc17b82af038e 0xc4054804101e6 0x12c01e80ab017a) (w 0x1aac1f881d7016e 0x162427485a70da2 0x1c2028007009a 0x25ec2338076806f))) (q (q (w 0x13a42d386d1117e 0xf6003804d0b12 0x1c3d480c1166a 0x16e587800680ab) (w 0x7c01b8055017a 0x1c7c37b804080ab 0x5c08a4041801a 0x5e00280c1030e)) (q (w 0x3402a804100b6 0x1b4445f8037138a 0x162400f84e90b4e 0xfc45528007009a) (w 0x7e0038405000e 0x170a01bc0bd002d 0x1d8a020c005022e 0x14437b878300b2)))) (q (q (q (w 0x304126803d019a 0x1c00683fd10b6 0x13343c1403d803e 0x2f401b80a5066a) (w 0x1624126803d101a 0x341fe885b009a 0x1c201801f000e 0x7e01d8007803e)) (q (w 0xde002881d0b4d 0x1c3439980d90895 0xd8c414806f0eda 0x134c29c800d0b12) (w 0x184283403b800e 0xf6006871d0e5e 0x13600285a110c5 0x81c2c0814d1541))) (q (q (w 0x24c05081a71346 0x22fc01c8505108e 0x64335865d0d46 0x1d2436e86d30da2) (w 0x9bc183858906c6 0x7c1c8804d000e 0x6600384ef1036 0x200405d80570ffd)) (q (w 0x342e684ef0032 0x6601e80b7000e 0xe600280ad0eb9 0x112a020c0411079) (w 0x1bf405380c3003a 0x2c1c2c4827d1306 0x154c05d8041015a 0x3401c80cd000e))))) (q (q (q (q (w 0xe4056874e8073 0x6605b803d0032 0x7201cc0050789 0xb24061844b019e) (w 0x22dc41487fb0e22 0x3341838007103a 0xea00ec005001a 0xee0668169060e)) (q (w 0x3e422585a10e25 0xb2406780c70336 0x1c2c488290ff6 0xf600680cd060e) (w 0xe405d801d0076 0x742718169001a 0xe40b480070176 0xdec00d401d801a))) (q (q (w 0x262419c83490a96 0x14006844714fe 0x1a8c45f863f0e4a 0xb2416d82cd04ce) (w 0x1fec4c986d30da2 0x1cec271858906c6 0x206c003801d0e6e 0x20a00dc00502d2)) (q (w 0x264c36882db04ce 0x16241b187fb007a 0x201440088f30e52 0xc1c003801b03b2) (w 0xda00dc00502d2 0x19a4483800d0176 0xc1c137832709de 0x1cda00ec169000e)))) (q (q (q (w 0x241c00e800506c6 0xc1c13783270cd2 0x6c00384ef02d2 0x1f5a00cc0b70032) (w 0x2dc006871f0176 0xee43b8401b8032 0x93c007815b092a 0x19ac3638847064e)) (q (w 0xc0401b86dd0db2 0x9bc05d818708f2 0xe406e801f000e 0x1c06e84ef001a) (w 0xb4a00ec00d0072 0x145416086630d2a 0x34244853904b6 0x22fc36986a30602))) (q (q (w 0x169c36c86c70da2 0x12e400384e30b12 0x7439b873b0e5e 0x2dc40d800d0072) (w 0x66002801b0032 0x6439480bb03b5 0x1f1200cc00d016e 0x344c08137102a)) (q (w 0x147c21385308037 0x7610d82371302 0x7e0068063007d 0x1df443f800f07b1) (w 0x1ec408885110112 0x26c424d838b008a 0x7c137832702ca 0x116c33588bf0d8e)))))) (q (q (q (q (q (w 0x1b4436c82cf05ba 0x260428285410dba 0x22dc39085a70036 0x154c244802d130e) (w 0xc042d9881b000e 0x16cc2f18005001a 0x3e2e680070aa6 0x8c42c485110039)) (q (w 0x34180800f10c6 0x154c00c85b30bc6 0x3e00285cd000e 0xb3c16e8acd0ffd) (w 0x88403d85410a7e 0x23cc2c48237057a 0x340ec88051296 0x6440d80070aa6))) (q (q (w 0xb74569401b800a 0x26042a0853f059e 0x8dc15e82210042 0x1cec2c4851109c6) (w 0x6c180800f0e6e 0x1440d80070032 0x1c0088aa4801f 0x210a007c00f0b4a)) (q (w 0x3c003841500de 0x1cc27183630b42 0x3c0338007001e 0x7cc00740118b4a) (w 0x1884048400f8022 0xff402440118be6 0x3c202800f016e 0xff404e88528033)))) (q (q (q (w 0x6e0028019001e 0x442c080010c59 0x22c41c08a050952 0x15044dc865d0d46) (w 0xb7436e86d30a0a 0x169c3908981059e 0x144427182370442 0xb42c385a9001e)) (q (w 0x461808019000e 0x4400dc4050035 0x26c40404011801e 0x1b1c4238327059e) (w 0x150422d84630cd6 0x260436e86d90fba 0x13bc3c4826f0e42 0x3c00683010022))) (q (q (w 0x16cc00385530bc6 0x9a008c5cd0032 0x1ff427287050312 0x1b1c04780470306) (w 0x109c16489c7117e 0x8dc11086d10db2 0x20c44a585c30b4e 0x340058011100a)) (q (w 0x178c2c3800f07e2 0x642d980070aa6 0x3a005c0050b9a 0x9403e40118036) (w 0xf1c1a080230002 0x22a418e855f0802 0x14bc33886850c06 0x27ec50284210c7a))))) (q (q (q (q (w 0x341fe84890cb2 0x271416e82cf0b0e 0x6428885a9148e 0x600384e3001e) (w 0x1b1c00081a300d1 0xb2430386a3117e 0x1b4c36886d90ba2 0x29ac2d382210dba)) (q (w 0x4428884e3046e 0x161c2d4800701a2 0x600580310032 0x2f439880870e39) (w 0x18a402181a300d2 0x14040c08639080a 0xb7c167839706ba 0x18cc35186c70592))) (q (q (w 0x1b6409286e70cd6 0x1e2413786dd0da6 0xa94018800109de 0x3c1fe80070016) (w 0x1400c85870b66 0x142f383ba8003 0x3b439940078002 0x3600080cd0017)) (q (w 0x16c2007c0010369 0x110c00782ff0146 0x1c27685890b32 0x4605b804b0002) (w 0x6600081b50065 0x6448c80b10dad 0x1664074882d0592 0x134c1ee84ed0b12)))) (q (q (q (w 0x400680b9000e 0x4605b80110096 0xaa005c0010015 0x34005802f002e) (w 0x33400b8a788033 0x46008801903ae 0x400880e7020d 0x42ce86128023)) (q (w 0x5c01c8178802f 0x1014000825909da 0xbfc1c440118022 0x14437b859901d2) (w 0x17c00480178002 0x2c276800f0b62 0x34003801109aa 0x2600080530002))) (q (q (w 0x41c39786f714f1 0x1004000800907fa 0x1443ba400f8012 0x272c3aa80cd1146) (w 0x19ac2d984010e5e 0xcc26a83630dba 0x41c008800f07fe 0x4003800907fa)) (q (w 0xe2420089ba8033 0xffc01980510ede 0x1ca4066800f0e9e 0xff408380110032) (w 0x4004800709aa 0x38a003c009080a 0x2d2004c0010b4a 0x41ee81ff033a))))))))) (q (q (q (q (q (w 0x400380090116 0x101400080e28013 0x1e00385a50012 0x21bc00385a11121) (w 0x459440098002 0xe42a440098012 0x242ce880100be 0x5c2a4400f8002)) (q (w 0x3c436805f0462 0x8a44008733001a 0x1400080090b3a 0x1c200805c801b) (w 0x22006c009001a 0xdca004c00d0fc2 0x1e0008009000e 0x17a004c0011099))) (q (q (w 0x13a006ca790002 0x2340c688490386 0x1e2c2c48350801f 0x1ff43aa809f0eea) (w 0x3c424884101aa 0x1c004859d001a 0x1cbc004859f000a 0x3e00487e11076)) (q (w 0x1401a40118a92 0x1b743198064802f 0x22442c485a70052 0x2ec2d08003016e) (w 0x13ac408874310de 0x140008007110e 0x44007885f0802 0x53c2cc40038002)))) (q (q (q (w 0x5400985890e1a 0x1e2c276800b0776 0x1400080070b3a 0x5600081068027) (w 0xc00a84010025 0x1d0a001c011001e 0x442f8071016a 0xe00180118b3e)) (q (w 0xe0018415001d 0x3c00184010885 0x13bc00340038002 0x55419c83ee801f) (w 0x1b4c1c985f11396 0x3541b180c1016e 0x3c2a988410e5e 0x1400683ed0006))) (q (q (w 0x174004400d8002 0x1f8c0008107001a 0x362a480098002 0x4e00080050775) (w 0x5600080bb0e85 0x1600281170155 0x2dc002859d0029 0xce40aa8890800b)) (q (w 0x2c443783eb0b42 0x560008013020e 0xb2428f8449002d 0x1b4c3358393085a) (w 0x1ec2d380c10dba 0x9bc007800b0b3a 0x144400a80070b1e 0x3408380050026))))) (q (w 0xe00080030012 0x105400184010011 0x22001c0110012 0x17a001c003082a) (w 0x102c001800107fa 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h60 h64 h100 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743821 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4055,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1027,(R u60 (R u44 Z2231 44) 60),Z3341⟩,⟨⟨Z334,Z4143,Z334,Z334⟩,(R Z1232 u96 96),Z2421,Z3670⟩,⟨Z564,(R u32 Z1560 32),Z2700,Z3900⟩,⟨Z805,(R u37 Z1910 37),(R u57 Z2927 57),Z3976⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u101 Z2311 101),Z3488⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,(R (R Z1339 u89 89) u122 122),Z2511,Z3774⟩,⟨Z656,(R u32 Z1620 32),Z2777,Z3920⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1969 37),(R u123 (R u121 Z3039 121) 123),Z3997⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4106 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z2362,Z3540⟩,⟨Z496,Z1470,(R Z2593 u122 122),Z3826⟩,⟨Z713,Z1734,Z2815,Z3938⟩,⟨Z929,Z2026,Z3204,Z4018⟩⟩,⟨⟨⟨Z151,Z4124,Z151,Z151⟩,(R u32 Z1187 32),Z2392,Z3602⟩,⟨Z529,Z1517,(R u60 Z2656 60),Z3868⟩,⟨Z775,(R Z1814 u100 100),Z2888,Z3956⟩,⟨Z969,Z2135,Z3304,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1037,(R u60 (R u44 Z2235 44) 60),Z3412⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,(R u57 Z1248 57),Z2435,Z3713⟩,⟨(R Z586 u28 28),Z1569,(R u37 (R u21 Z2720 21) 37),(R Z3906 u100 100)⟩,⟨Z812,(R u101 Z1932 101),(R u60 (R u57 Z2948 57) 60),Z3981⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4090,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2335,Z3501⟩,⟨Z471,(R (R Z1364 u28 28) u59 59),Z2562,Z3783⟩,⟨(R Z666 u69 69),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2793,Z3924⟩,⟨Z897,(R u101 Z1986 101),(R u57 Z3106 57),Z4001⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4110 u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1133 21),Z2368,Z3563⟩,⟨Z500,Z1500,(R Z2615 u59 59),Z3830⟩,⟨Z724,(R Z1761 u100 100),Z2838,Z3942⟩,⟨Z941,Z2045,(R (R Z3209 u122 122) u125 125),Z4023⟩⟩,⟨⟨⟨Z175,Z4128,Z175,Z175⟩,(R u32 Z1193 32),Z2401,Z3616⟩,⟨Z538,Z1532,(R u60 Z2662 60),Z3876⟩,⟨(R u32 Z780 32),(R u101 Z1890 101),Z2904,Z3962⟩,⟨Z989,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3317,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1041,(R u44 Z2241 44),Z3427⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R Z1310 u28 28),Z2465,Z3752⟩,⟨(R Z615 u108 108),Z1591,Z2764,Z3910⟩,⟨Z821,(R u101 Z1937 101),(R u57 Z2952 57),Z3985⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1081 21),Z2346,Z3512⟩,⟨Z478,Z1422,Z2567,Z3792⟩,⟨Z684,(R u37 (R u1 Z1677 1) 37),Z2802,Z3929⟩,⟨Z903,(R u101 Z1997 101),(R u57 Z3118 57),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1143 21),Z2372,Z3570⟩,⟨Z505,Z1506,Z2647,Z3858⟩,⟨Z747,Z1775,Z2858,Z3947⟩,⟨Z946,Z2052,(R (R Z3232 u59 59) u64 64),Z4027⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4133,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u32 Z1202 32),Z2411,Z3641⟩,⟨Z543,Z1545,(R u60 Z2667 60),Z3882⟩,⟨(R u32 Z789 32),(R u101 Z1895 101),Z2909,Z3967⟩,⟨(R Z1011 u28 28),Z2170,Z3322,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),Z2276,Z3447⟩,⟨⟨(R u65 Z434 65),Z4160,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1325,Z2485,Z3758⟩,⟨(R Z643 u5 5),(R Z1600 u96 96),Z2768,Z3916⟩,⟨(R u21 (R u1 Z842 1) 21),Z1958,(R u57 Z2956 57),(R Z3993 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4102,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),Z2356,Z3521⟩,⟨Z488,(R (R Z1442 u96 96) u124 124),(R (R Z2588 u113 113) u122 122),Z3820⟩,⟨Z700,Z1712,Z2811,Z3933⟩,⟨Z923,Z2011,(R Z3181 u64 64),Z4014⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1157 85),Z2379,Z3577⟩,⟨Z512,(R u32 Z1513 32),Z2651,Z3862⟩,⟨Z752,Z1808,(R Z2880 u64 64),Z3951⟩,⟨Z959,(R Z2060 u100 100),(R Z3261 u125 125),Z4032⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1221,Z2415,Z3661⟩,⟨Z547,(R u32 Z1554 32),Z2686,Z3886⟩,⟨(R u32 Z796 32),(R u101 (R Z1904 u69 69) 101),(R u57 Z2916 57),Z3971⟩,⟨Z1016,(R (R Z2218 u105 105) u108 108),Z3327,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1028,(R u44 Z2232 44),Z3388⟩,⟨⟨Z335,Z4144,Z335,Z335⟩,(R u57 Z1239 57),Z2426,Z3677⟩,⟨Z565,(R u32 Z1561 32),(R u37 (R u21 Z2710 21) 37),Z3901⟩,⟨Z807,(R u37 Z1911 37),(R u57 Z2928 57),Z3977⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u101 Z2317 101),Z3491⟩,⟨Z462,(R Z1340 u122 122),Z2541,Z3776⟩,⟨Z657,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2778,Z3921⟩,⟨Z883,(R u37 Z1970 37),(R u123 (R u121 Z3040 121) 123),Z3998⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4107 u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1130 21),Z2365,Z3545⟩,⟨Z497,(R u85 Z1475 85),Z2594,Z3827⟩,⟨Z719,Z1755,Z2823,Z3939⟩,⟨Z930,Z2027,(R (R Z3205 u122 122) u125 125),Z4020⟩⟩,⟨⟨⟨Z152,Z4125,Z152,Z152⟩,Z1189,Z2394,Z3610⟩,⟨Z531,Z1518,(R u60 Z2658 60),Z3873⟩,⟨Z776,(R u44 Z1827 44),Z2900,Z3957⟩,⟨Z970,Z2142,(R (R Z3312 u96 96) u124 124),(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4060,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1038,(R u60 (R u44 Z2237 44) 60),Z3418⟩,⟨⟨Z374,Z4149,Z374,Z374⟩,(R u57 Z1251 57),Z2439,Z3726⟩,⟨Z612,Z1571,(R u101 (R u85 Z2736 85) 101),Z3907⟩,⟨Z814,(R u101 Z1933 101),(R u60 (R u57 Z2949 57) 60),Z3982⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4092,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1077 21),Z2339,Z3505⟩,⟨Z473,(R (R Z1365 u28 28) u59 59),Z2563,Z3784⟩,⟨(R Z668 u69 69),Z1659,Z2794,Z3926⟩,⟨Z898,(R u101 Z1987 101),(R u57 Z3111 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4112 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1140 21),Z2369,Z3564⟩,⟨Z501,(R u32 Z1501 32),(R Z2616 u59 59),Z3833⟩,⟨Z728,Z1765,Z2839,Z3943⟩,⟨Z943,Z2046,(R Z3210 u122 122),Z4024⟩⟩,⟨⟨⟨Z178,Z4129,Z178,Z178⟩,(R u32 Z1197 32),Z2402,Z3619⟩,⟨Z539,Z1533,Z2663,Z3879⟩,⟨(R u32 Z783 32),(R u101 Z1891 101),Z2906,Z3963⟩,⟨Z990,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3318,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4079 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u60 (R u44 Z2242 44) 60),Z3428⟩,⟨⟨Z405,Z4155,Z405,Z405⟩,(R Z1311 u28 28),(R Z2482 u108 108),Z3753⟩,⟨(R Z616 u108 108),Z1595,Z2765,Z3911⟩,⟨(R Z824 u96 96),(R u101 Z1938 101),(R u57 Z2953 57),Z3986⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),Z2348,Z3515⟩,⟨Z479,Z1423,Z2579,Z3810⟩,⟨Z685,(R u37 (R u1 Z1678 1) 37),Z2803,Z3930⟩,⟨Z904,(R u101 Z1998 101),Z3158,Z4009⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1144 21),Z2373,Z3572⟩,⟨Z506,Z1507,Z2648,Z3859⟩,⟨Z748,Z1782,Z2859,Z3948⟩,⟨Z954,Z2053,(R (R Z3233 u59 59) u64 64),Z4028⟩⟩,⟨⟨⟨Z284,Z4134,Z284,Z284⟩,Z1205,Z2412,Z3644⟩,⟨Z544,(R Z1547 u96 96),Z2674,Z3883⟩,⟨(R u32 Z791 32),(R u101 Z1896 101),Z2910,Z3968⟩,⟨(R Z1013 u28 28),(R u44 Z2175 44),Z3323,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u37 Z2278 37),Z3465⟩,⟨⟨(R u65 Z437 65),Z4161,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1336 u89 89) u122 122),(R Z2486 u108 108),Z3762⟩,⟨Z645,(R Z1601 u96 96),Z2770,Z3917⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1959 37),(R u123 (R u121 Z3036 121) 123),(R Z3994 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4103 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1109 85),Z2358,Z3522⟩,⟨Z489,(R (R Z1445 u96 96) u124 124),(R (R Z2589 u113 113) u122 122),Z3821⟩,⟨Z703,Z1724,Z2812,Z3934⟩,⟨Z924,Z2017,(R Z3182 u64 64),Z4015⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,(R u85 Z1169 85),Z2382,Z3578⟩,⟨Z518,(R u32 Z1514 32),(R u60 Z2652 60),Z3863⟩,⟨Z753,Z1809,(R Z2881 u64 64),Z3952⟩,⟨Z962,(R u57 Z2074 57),Z3292,Z4033⟩⟩,⟨⟨⟨Z305,Z4139,Z305,Z305⟩,Z1227,Z2416,Z3663⟩,⟨Z548,(R u32 Z1557 32),(R (R Z2697 u100 100) u124 124),Z3895⟩,⟨(R u32 Z797 32),Z1905,(R u57 Z2918 57),Z3972⟩,⟨Z1020,(R u44 Z2225 44),Z3328,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4057,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1033,(R u60 (R u44 Z2233 44) 60),Z3394⟩,⟨⟨Z344,Z4146,Z344,Z344⟩,(R u57 Z1242 57),Z2428,Z3696⟩,⟨Z566,(R u32 Z1562 32),(R u37 (R u21 Z2716 21) 37),Z3902⟩,⟨Z808,(R u37 Z1913 37),(R (R u57 Z2929 57) u59 59),Z3979⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4088,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1069 85),(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨Z465,Z1341,Z2554,Z3778⟩,⟨Z660,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2790,Z3922⟩,⟨Z894,(R u37 Z1972 37),(R u123 (R u121 Z3041 121) 123),Z3999⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4108 u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1131 21),Z2366,Z3546⟩,⟨Z498,(R u85 Z1481 85),Z2601,Z3828⟩,⟨Z720,Z1758,Z2824,Z3940⟩,⟨Z932,Z2030,(R (R Z3206 u122 122) u125 125),Z4021⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,(R u32 Z1190 32),Z2398,Z3614⟩,⟨Z532,Z1519,Z2659,Z3874⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z2901,Z3959⟩,⟨Z984,Z2161,(R (R Z3313 u96 96) u124 124),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4061,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1039,(R u60 (R u44 Z2239 44) 60),Z3424⟩,⟨⟨Z378,Z4150,Z378,Z378⟩,Z1288,(R u44 Z2448 44),Z3727⟩,⟨(R Z613 u108 108),Z1572,(R u101 (R u85 Z2742 85) 101),Z3908⟩,⟨Z816,(R u101 Z1934 101),(R u60 (R u57 Z2950 57) 60),Z3983⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1078 21),Z2341,Z3508⟩,⟨Z475,(R (R Z1366 u28 28) u59 59),Z2564,Z3787⟩,⟨(R Z669 u69 69),(R u37 (R u1 Z1666 1) 37),Z2796,Z3927⟩,⟨Z899,(R u101 Z1988 101),(R u57 Z3112 57),Z4003⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4113 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1141 21),Z2370,Z3566⟩,⟨Z503,(R u32 Z1503 32),(R Z2618 u59 59),Z3835⟩,⟨Z731,Z1771,Z2840,Z3944⟩,⟨Z944,Z2047,Z3211,Z4025⟩⟩,⟨⟨⟨Z181,Z4131,Z181,Z181⟩,(R u32 Z1199 32),Z2404,Z3620⟩,⟨Z541,Z1543,(R u60 Z2664 60),Z3880⟩,⟨(R u32 Z785 32),(R u101 Z1892 101),Z2907,Z3964⟩,⟨Z992,(R (R Z2168 u105 105) u122 122),Z3319,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4080 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u60 (R u44 Z2243 44) 60),Z3439⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R Z1312 u28 28),(R Z2483 u108 108),Z3754⟩,⟨(R Z617 u108 108),Z1596,Z2766,Z3913⟩,⟨(R Z827 u96 96),(R u101 Z1939 101),(R u57 Z2954 57),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4100,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),Z2349,Z3517⟩,⟨Z481,Z1428,Z2583,Z3816⟩,⟨Z687,(R u101 (R u65 Z1692 65) 101),Z2804,Z3931⟩,⟨Z906,(R u101 Z1999 101),(R Z3179 u64 64),Z4010⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1154,Z2374,Z3574⟩,⟨Z507,(R u32 Z1511 32),(R u60 Z2649 60),Z3860⟩,⟨Z749,Z1785,Z2863,(R Z3949 u100 100)⟩,⟨Z956,Z2057,(R (R Z3234 u59 59) u64 64),Z4029⟩⟩,⟨⟨⟨Z288,Z4135,Z288,Z288⟩,Z1215,Z2413,Z3645⟩,⟨Z545,(R Z1550 u96 96),Z2677,Z3884⟩,⟨(R u32 Z793 32),(R u101 Z1898 101),Z2911,(R Z3969 u100 100)⟩,⟨(R Z1014 u28 28),(R u44 Z2177 44),Z3325,Z4048⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u85 Z1062 85),(R u37 Z2291 37),Z3467⟩,⟨⟨(R u65 Z443 65),Z4163,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1337 u89 89) u122 122),(R Z2487 u108 108),Z3763⟩,⟨Z648,(R u32 Z1608 32),Z2771,Z3918⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1960 37),(R u123 (R u121 Z3037 121) 123),Z3995⟩⟩,⟨⟨⟨Z87,(R Z4104 u100 100),Z87,Z87⟩,(R u85 Z1110 85),Z2359,Z3524⟩,⟨Z492,(R u21 Z1449 21),(R (R Z2591 u113 113) u122 122),Z3823⟩,⟨Z704,Z1728,Z2813,Z3935⟩,⟨Z925,Z2021,(R Z3184 u64 64),Z4016⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1180,Z2385,Z3579⟩,⟨Z524,(R u32 Z1515 32),Z2654,Z3864⟩,⟨Z772,Z1811,(R Z2884 u64 64),Z3953⟩,⟨Z967,Z2117,Z3293,Z4034⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4140,(R Z326 u5 5),(R Z326 u5 5)⟩,(R Z1229 u96 96),Z2417,Z3665⟩,⟨Z551,(R u32 Z1558 32),(R (R Z2698 u100 100) u124 124),Z3896⟩,⟨Z799,(R u37 Z1907 37),(R u57 Z2923 57),Z3973⟩,⟨Z1021,(R u60 (R u44 Z2226 44) 60),Z3331,(R Z4053 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1036,(R u44 Z2234 44),Z3399⟩,⟨⟨(R Z349 u69 69),Z4147,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1245 57),Z2432,Z3708⟩,⟨(R u44 Z583 44),(R u32 Z1563 32),(R u37 (R u21 Z2719 21) 37),Z3904⟩,⟨Z810,Z1931,(R u60 (R u57 Z2947 57) 60),Z3980⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4089,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),Z2329,Z3500⟩,⟨Z469,(R (R Z1363 u28 28) u59 59),Z2560,Z3780⟩,⟨(R Z665 u69 69),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2792,Z3923⟩,⟨Z896,(R u101 Z1985 101),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z4000⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4109 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1132 21),Z2367,Z3547⟩,⟨Z499,(R u85 Z1487 85),Z2606,Z3829⟩,⟨Z723,(R Z1760 u100 100),Z2829,Z3941⟩,⟨Z936,Z2033,(R (R Z3207 u122 122) u125 125),(R Z4022 u100 100)⟩⟩,⟨⟨⟨Z172,Z4127,Z172,Z172⟩,(R u32 Z1191 32),Z2399,Z3615⟩,⟨Z534,Z1525,(R u60 Z2661 60),Z3875⟩,⟨Z779,(R u101 Z1889 101),Z2903,Z3960⟩,⟨Z988,(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3315 u96 96) u124 124),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1040,(R u60 (R u44 Z2240 44) 60),Z3425⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R Z1309 u28 28),(R Z2459 u64 64),Z3742⟩,⟨(R Z614 u108 108),Z1579,Z2753,Z3909⟩,⟨Z818,(R u101 Z1936 101),(R u57 Z2951 57),Z3984⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4095,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),Z2345,Z3510⟩,⟨Z476,(R Z1388 u89 89),Z2565,Z3789⟩,⟨Z671,(R u37 (R u1 Z1672 1) 37),Z2797,(R Z3928 u100 100)⟩,⟨Z901,(R u101 Z1996 101),(R u57 Z3117 57),Z4004⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1142 21),Z2371,Z3569⟩,⟨Z504,(R u32 Z1504 32),(R Z2643 u113 113),Z3854⟩,⟨Z745,Z1773,Z2842,Z3945⟩,⟨Z945,Z2051,Z3231,Z4026⟩⟩,⟨⟨⟨Z184,Z4132,Z184,Z184⟩,(R u32 Z1200 32),Z2409,Z3639⟩,⟨Z542,Z1544,(R u60 Z2665 60),Z3881⟩,⟨(R u32 Z787 32),(R u101 Z1894 101),Z2908,Z3965⟩,⟨Z993,(R (R Z2169 u108 108) u122 122),Z3321,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u44 Z2245 44),Z3445⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1314 u28 28),(R Z2484 u108 108),Z3756⟩,⟨Z618,Z1599,Z2767,Z3914⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1941 101),(R u57 Z2955 57),Z3992⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4101,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),Z2351,Z3519⟩,⟨Z486,Z1434,Z2586,Z3817⟩,⟨Z698,(R u101 (R u65 Z1698 65) 101),Z2806,Z3932⟩,⟨Z920,Z2009,(R Z3180 u64 64),Z4013⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1156 85),Z2375,Z3575⟩,⟨Z509,(R u32 Z1512 32),Z2650,Z3861⟩,⟨Z751,Z1787,Z2866,Z3950⟩,⟨Z957,(R Z2058 u100 100),(R (R Z3236 u59 59) u64 64),Z4030⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4136,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1218,Z2414,Z3649⟩,⟨Z546,Z1553,Z2680,Z3885⟩,⟨(R u32 Z794 32),(R u101 Z1901 101),(R u57 Z2915 57),Z3970⟩,⟨(R Z1015 u28 28),Z2188,Z3326,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z2304 101),Z3473⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4164,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,(R (R Z1338 u89 89) u122 122),(R u57 Z2490 57),Z3764⟩,⟨Z651,(R u32 Z1609 32),Z2776,Z3919⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1961 37),(R u123 (R u121 Z3038 121) 123),Z3996⟩⟩,⟨⟨⟨Z88,(R Z4105 u100 100),Z88,Z88⟩,(R u85 Z1111 85),Z2361,Z3525⟩,⟨Z495,(R u21 Z1452 21),(R (R Z2592 u113 113) u122 122),Z3825⟩,⟨Z709,Z1732,Z2814,Z3936⟩,⟨Z927,Z2023,Z3200,Z4017⟩⟩,⟨⟨⟨Z146,Z4123,Z146,Z146⟩,Z1182,Z2390,Z3596⟩,⟨Z528,(R u32 Z1516 32),(R u60 Z2655 60),Z3866⟩,⟨Z773,(R Z1813 u100 100),(R Z2885 u64 64),Z3954⟩,⟨Z968,(R u44 Z2130 44),Z3298,Z4036⟩⟩,⟨⟨⟨Z331,Z4141,Z331,Z331⟩,(R Z1230 u96 96),Z2418,Z3668⟩,⟨Z556,(R u32 Z1559 32),(R (R Z2699 u100 100) u124 124),Z3897⟩,⟨Z804,(R u37 Z1908 37),(R u57 Z2925 57),Z3974⟩,⟨Z1026,(R u60 (R u44 Z2229 44) 60),Z3339,Z4054⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
