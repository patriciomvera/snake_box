import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2753180 : Store4 := (node (node (node (node (node (lf 155653) (lf 26941055115281) (lf 105785658228184424664121374) (lf 3539301)) (node (lf 1220629) (lf 95509714816837451367415836) (lf 1007723) (lf 10604118046)) (node (lf 828746454143238280) (lf 118210990497927) (lf 13872496543863466164312) (lf 117661971955796)) (node (lf 125906229502117) (lf 5839151123) (lf 3244331) (lf 125906229502117))) (node (node (lf 4630683653) (lf 6863008549520194945170) (lf 15504023779) (lf 3539321)) (node (lf 86321931657349) (lf 8523341855) (lf 69826438291535) (lf 100066832859176)) (node (lf 88521223397525) (lf 128107132035271) (lf 114852565098911132447113276) (lf 15033303136)) (node (lf 127005875298439) (lf 14295908548) (lf 3375425) (lf 127005875298439))) (node (node (lf 13355901063) (lf 1499191) (lf 57731273252903) (lf 9664708624)) (node (lf 30238650343447) (lf 1728707) (lf 811091) (lf 136351522422836)) (node (lf 18144022437905) (lf 7315497029) (lf 3162371) (lf 1925246)) (node (lf 1433773) (lf 1108007568553951382) (lf 3539273) (lf 1433773))) (node (node (lf 110511187370117) (lf 136901614182553) (lf 62129454227529) (lf 100066027552796)) (node (lf 118209782145159) (lf 125907571875973) (lf 8389566517) (lf 14362894422)) (node (lf 319523) (lf 13893165199) (lf 3375385) (lf 319523)) (node (lf 11611185293) (lf 51133398294557) (lf 3408215) (lf 11611185293)))) (node (node (node (lf 1597573) (lf 97318457409704) (lf 123710025162911) (lf 3506535)) (node (lf 46731190542357) (lf 103915996946589) (lf 2056427) (lf 12215148598)) (node (lf 32437673631771) (lf 7896134315035445444742) (lf 16712122552) (lf 123159664394326)) (node (lf 8412526037914533249156) (lf 14295916691) (lf 3375413) (lf 8412526037914533249156))) (node (node (lf 11074117765) (lf 11363716799950764785684) (lf 107598678076773038304280612) (lf 3506557)) (node (lf 117110136316053) (lf 105015911309471) (lf 7584211053) (lf 123156577386536)) (node (lf 846764701413228692) (lf 936859236700815496) (lf 16980476092) (lf 15772450916)) (node (lf 1384489) (lf 14295793812) (lf 3522881) (lf 1384489))) (node (node (lf 40134925950983) (lf 11437512780695877238806) (lf 108203214755541699262988326) (lf 98966247473176)) (node (lf 47832447000599) (lf 55530505183301) (lf 2056439) (lf 116560447045686)) (node (lf 2214797329) (lf 15906480325) (lf 3252619) (lf 16644030584)) (node (lf 1532067) (lf 48934106603593) (lf 3260747) (lf 1532067))) (node (node (lf 87420906365063) (lf 4094124083) (lf 136904835916005) (lf 125354795368476)) (node (lf 1253401) (lf 8412634141899923931268) (lf 8523800679) (lf 16644595832)) (node (lf 1466531) (lf 62127843385361) (lf 3522841) (lf 1466531)) (node (lf 1433647) (lf 68725718556701) (lf 3178845) (lf 1433647)))) (node (node (node (lf 1597587) (lf 3557187603) (lf 123710025113761) (lf 3342701)) (node (lf 46732801187861) (lf 851282596235411612) (lf 68726792429645) (lf 15302156388)) (node (lf 120407194820755) (lf 40136939708425) (lf 8389615707) (lf 15772336214)) (node (lf 30239321546759) (lf 51133264076869) (lf 3506485) (lf 30239321546759))) (node (node (lf 13221798021) (lf 103916265447573) (lf 130307766132901) (lf 85771570872336)) (node (lf 117110136283269) (lf 499745) (lf 7584194641) (lf 100067638165556)) (node (lf 86441664369572614550798358) (lf 1695949) (lf 115457101795695841518534718) (lf 15435915366)) (node (lf 10920940888539839889416) (lf 103366625961301253300994070) (lf 3260741) (lf 10920940888539839889416))) (node (node (lf 40133852274697) (lf 9076653869361651925142) (lf 9076870068535266394278) (lf 125354526933016)) (node (lf 87421443301523) (lf 55531042086981) (lf 2056419) (lf 126456051843126)) (node (lf 88521357598865) (lf 7449747535) (lf 3416479) (lf 88521357598865)) (node (lf 7315267629) (lf 48933972287513) (lf 3211601) (lf 7315267629))) (node (node (lf 1543675923) (lf 1548349) (lf 136904835899593) (lf 138548935098396)) (node (lf 10330573011789929414664) (lf 56630687899719) (lf 7986798647) (lf 117661166649416)) (node (lf 55528357437477) (lf 123709085556937) (lf 3178789) (lf 55528357437477)) (node (lf 7449468967) (lf 53332690001999) (lf 3211615) (lf 7449468967)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 123709957996704) (lf 3391859)) (node (lf 117108257235091) (lf 4228309039) (lf 1067481769849749676) (lf 16644333688)) (node (lf 1286173) (lf 99135754527523827993837576) (lf 16980599003) (lf 14362329174)) (node (lf 56628540137479) (lf 102762974726248130400632852) (lf 3473719) (lf 56628540137479))) (node (node (lf 2617434119) (lf 846777897163571348) (lf 1062977070778040484) (lf 109960827043856)) (node (lf 17044108140563) (lf 680003) (lf 974947) (lf 123157382692916)) (node (lf 8191210140627843072142) (lf 1053962173398220994) (lf 1040481) (lf 917611)) (node (lf 101716168335497) (lf 103367511432038389123694614) (lf 3375433) (lf 101716168335497))) (node (node (lf 79791760533807327459983364) (lf 136901614297257) (lf 57731273498665) (lf 10201579544)) (node (lf 118209782145171) (lf 117111747322053) (lf 1728691) (lf 138550679928886)) (node (lf 123705863938193) (lf 14966989007) (lf 3383707) (lf 123705863938193)) (node (lf 7315234829) (lf 14967070875) (lf 3473749) (lf 7315234829))) (node (node (lf 12013707411) (lf 4094074909) (lf 1049465172316979368) (lf 100066161770526)) (node (lf 101715094462601) (lf 56630687883271) (lf 16712130743) (lf 13422649416)) (node (lf 55528894275589) (lf 5839167571) (lf 3408169) (lf 55528894275589)) (node (lf 16040583343) (lf 52232909938719) (lf 3375461) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288670225) (lf 123710025195735) (lf 3359079)) (node (lf 46730922074131) (lf 103916399665309) (lf 1941739) (lf 10604232734)) (node (lf 828750302635278472) (lf 127008023109831) (lf 136905775456441) (lf 14227996756)) (node (lf 125906229436549) (lf 6107586579) (lf 3260715) (lf 125906229436549))) (node (node (lf 4630814725) (lf 1482805) (lf 8634112179769926238370) (lf 3187075)) (node (lf 117108525703317) (lf 69823216705591) (lf 69826438291503) (lf 13087604776)) (node (lf 103914654638235) (lf 114912455614601) (lf 16980590828) (lf 15033417824)) (node (lf 6715398561535624495238) (lf 14295908500) (lf 3408193) (lf 6715398561535624495238))) (node (node (lf 13356032135) (lf 11437260579116744491030) (lf 61029808365607) (lf 85772107743256)) (node (lf 47830836387863) (lf 1859779) (lf 811059) (lf 12080627764)) (node (lf 2214846489) (lf 7315628109) (lf 3187075) (lf 16643981424)) (node (lf 1417379) (lf 1108003719927611542) (lf 3162443) (lf 1417379))) (node (node (lf 7379454317793297612932) (lf 833265998702641304) (lf 62129454227497) (lf 109961632350236)) (node (lf 6715326495144419672198) (lf 125908377247941) (lf 7852564565) (lf 15302418532)) (node (lf 811043) (lf 14966972559) (lf 3408153) (lf 811043)) (node (lf 15906218149) (lf 53332555767885) (lf 3473751) (lf 15906218149)))) (node (node (node (lf 1204359) (lf 97318457409680) (lf 123710025097375) (lf 3539303)) (node (lf 29138736029701) (lf 139100905971885) (lf 1941613) (lf 1597603)) (node (lf 50029859676187) (lf 8486430125394151096454) (lf 136905708339384) (lf 125358687682646)) (node (lf 1368103) (lf 14698602707) (lf 3391797) (lf 1368103))) (node (node (lf 13221601413) (lf 11363716796102272647188) (lf 107598678058756990325784612) (lf 3383707)) (node (lf 99516339626117) (lf 105015642808479) (lf 62129856946257) (lf 126455112319016)) (node (lf 846763051944411276) (lf 1044945627757707400) (lf 8523735135) (lf 15301738596)) (node (lf 22542605918217) (lf 1761367) (lf 3547567) (lf 22542605918217))) (node (node (lf 22541666164741) (lf 11437512784544503480342) (lf 108203214782563847118569510) (lf 100065759117336)) (node (lf 47832446984211) (lf 55531042054213) (lf 2023651) (lf 117659958689846)) (node (lf 6509830169) (lf 13758931085) (lf 3293443) (lf 16912466044)) (node (lf 1053944579064430754) (lf 48934106603545) (lf 3293515) (lf 1053944579064430754))) (node (node (lf 927837191354310790) (lf 4094124059) (lf 128108608659625) (lf 126454307012636)) (node (lf 18143619768329) (lf 1630279) (lf 8523800663) (lf 1032259)) (node (lf 1859747) (lf 101553901350691461298487312) (lf 3490077) (lf 1859747)) (node (lf 3288719399) (lf 105181121531399715726917660) (lf 3244381) (lf 3288719399)))) (node (node (node (lf 873787397950718084) (lf 3959873587) (lf 15101313232) (lf 3285391)) (node (lf 46732801122309) (lf 1564735) (lf 110016824881924623630434348) (lf 1925283)) (node (lf 120409073901723) (lf 57729259986953) (lf 8389615675) (lf 14362214486)) (node (lf 56628540153895) (lf 64327403610133) (lf 3522869) (lf 56628540153895))) (node (node (lf 1105927) (lf 101716973625493) (lf 128108474179749) (lf 86871082516496)) (node (lf 6641530511650192507012) (lf 1441185969645944864) (lf 974965) (lf 13087703092)) (node (lf 88521357615255) (lf 1794253) (lf 1040509) (lf 15435956326)) (node (lf 10920940892388331929608) (lf 103367511432038939215151126) (lf 3293509) (lf 10920940892388331929608))) (node (node (lf 40134926016521) (lf 9076626847213796245654) (lf 9076843046387410583718) (lf 126454038577176)) (node (lf 87421443301511) (lf 55531042021381) (lf 2056403) (lf 12214689846)) (node (lf 123705863954585) (lf 6375989319) (lf 3482023) (lf 123705863954585)) (node (lf 4094009381) (lf 6376104027) (lf 3342673) (lf 4094009381))) (node (node (lf 82814444134824463330082835) (lf 4094124085) (lf 136904835899561) (lf 10470015004)) (node (lf 10330573015638421454856) (lf 47833655336967) (lf 7986667575) (lf 123158724870216)) (node (lf 29139809902597) (lf 123709085556881) (lf 3309861) (lf 29139809902597)) (node (lf 7449600047) (lf 69825498701911) (lf 3318163) (lf 7449600047)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 15101198496) (lf 3539315)) (node (lf 99516339626131) (lf 4228309023) (lf 1135037413930401964) (lf 1032227)) (node (lf 51131384569883) (lf 99135754527527676485877768) (lf 16980598971) (lf 125359358771296)) (node (lf 88858040197222780681601030) (lf 102762974708232082422267924) (lf 3506487) (lf 88858040197222780681601030))) (node (node (lf 4764917767) (lf 828761849185206420) (lf 1044961022799544484) (lf 117657408552976)) (node (lf 30238247673875) (lf 811075) (lf 974931) (lf 125356405981236)) (node (lf 8191210140077751713934) (lf 1679437) (lf 1024113) (lf 1925232)) (node (lf 128105521160357) (lf 135804653068439) (lf 3408201) (lf 128105521160357))) (node (node (lf 84122371432583) (lf 136901614297241) (lf 62129454243913) (lf 86871887822876)) (node (lf 100615985488007) (lf 125907840344261) (lf 1126035161941164210) (lf 12214845494)) (node (lf 123705863905425) (lf 14027448463) (lf 3178761) (lf 123705863905425)) (node (lf 12685025453) (lf 1126021967331868826) (lf 3490133) (lf 12685025453))) (node (node (lf 14161191059) (lf 8389107765) (lf 893035) (lf 117658348077086)) (node (lf 101715631349909) (lf 98530627489893313900199942) (lf 16577781975) (lf 13422690376)) (node (lf 88255274378863047984037892) (lf 6107603027) (lf 3457321) (lf 88255274378863047984037892)) (node (lf 3288719401) (lf 69825364418639) (lf 3391845) (lf 3288719401))))) (node (node (node (node (lf 1106053) (lf 7583703081) (lf 123710025195679) (lf 3408231)) (node (lf 46732801122323) (lf 139100906021045) (lf 1958123) (lf 11275624488)) (node (lf 828750302635262088) (lf 127007486173319) (lf 16712122600) (lf 136353669906516)) (node (lf 6641602578041397330052) (lf 14430150867) (lf 3309867) (lf 6641602578041397330052))) (node (node (lf 10000343173) (lf 11363464594523139899412) (lf 1876069) (lf 3219847)) (node (lf 99516071190661) (lf 69823216672815) (lf 131407143362735) (lf 109962437656616)) (node (lf 103914654638229) (lf 128107132035269) (lf 139105000063164) (lf 126459138850916)) (node (lf 8486285992611741450374) (lf 117112082825364) (lf 3440961) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 11437512784544503578662) (lf 108203214782563847118798918) (lf 86871619387416)) (node (lf 30238247673863) (lf 1613893) (lf 679987) (lf 13087719478)) (node (lf 2214846481) (lf 14027432133) (lf 3195139) (lf 16912449648)) (node (lf 1532077) (lf 1108007568553853078) (lf 3195211) (lf 1532077))) (node (node (lf 112710479093893) (lf 1116994424628740248) (lf 57731139051561) (lf 117658213859356)) (node (lf 7895918115861830975622) (lf 125908377182341) (lf 7852564533) (lf 917571)) (node (lf 1351843) (lf 1712209) (lf 3473689) (lf 1351843)) (node (lf 15906349229) (lf 68725718556749) (lf 3490135) (lf 15906349229)))) (node (node (node (lf 1597575) (lf 3691421747) (lf 1004422578034032798) (lf 3178861)) (node (lf 46730922074117) (lf 139100905971869) (lf 68727060930661) (lf 13423108168)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 16712007864) (lf 126458199326806)) (node (lf 30239724216359) (lf 14430134419) (lf 3424565) (lf 30239724216359))) (node (node (lf 11074183301) (lf 11363716799950764670996) (lf 107598678076773038304034852) (lf 3506559)) (node (lf 117108525670533) (lf 105015844126878) (lf 62129856946225) (lf 11275206696)) (node (lf 846764701413179532) (lf 1044949476249747592) (lf 69827243532351) (lf 138553766936676)) (node (lf 26940786663433) (lf 52232641372183) (lf 3178821) (lf 26940786663433))) (node (node (lf 40133852209157) (lf 93696104730988573316399126) (lf 128108608413863) (lf 109961363914776)) (node (lf 47832447049751) (lf 46734143692805) (lf 2023635) (lf 123157516910646)) (node (lf 88521357631641) (lf 15906480269) (lf 3326211) (lf 88521357631641)) (node (lf 1417261) (lf 48934106505241) (lf 3342667) (lf 1417261))) (node (node (lf 114910844690577) (lf 12819341499) (lf 136904835915977) (lf 10469859356)) (node (lf 10330320810210796666888) (lf 47834058006599) (lf 8523800631) (lf 1597566)) (node (lf 1351717) (lf 123709085573321) (lf 3359007) (lf 1351717)) (node (lf 4228259887) (lf 1826911) (lf 3277149) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 3691405331) (lf 123709957996704) (lf 3482023)) (node (lf 83417800140907063963435012) (lf 4228341815) (lf 139104127590605) (lf 917539)) (node (lf 837756402579759250) (lf 57729259970569) (lf 8523833435) (lf 136353804124246)) (node (lf 56627600613383) (lf 102762974726248130400632900) (lf 3359031) (lf 56627600613383))) (node (node (lf 1543577607) (lf 103915996881045) (lf 130307497435301) (lf 100065222246416)) (node (lf 7822122132367603810436) (lf 565315) (lf 958547) (lf 109963242962996)) (node (lf 8191075032088930599054) (lf 1794255) (lf 1040505) (lf 138553901154406)) (node (lf 10920940892388331913224) (lf 103367511405016791359471638) (lf 3211591) (lf 10920940892388331913224))) (node (node (lf 40134926082057) (lf 9076653868811560468630) (lf 1908841) (lf 10201423896)) (node (lf 118208171548823) (lf 97926090784102505085681668) (lf 2056371) (lf 12214730806)) (node (lf 123705863954577) (lf 7449731143) (lf 3514795) (lf 123705863954577)) (node (lf 7315234853) (lf 6376087635) (lf 3375445) (lf 7315234853))) (node (node (lf 10134659219) (lf 4094124061) (lf 128108474212521) (lf 92369580261406)) (node (lf 10330573015638421438472) (lf 56629748359175) (lf 16712130791) (lf 125357748158536)) (node (lf 55528894308389) (lf 123709085524113) (lf 3309863) (lf 55528894308389)) (node (lf 12819226791) (lf 53332690001951) (lf 3514795) (lf 12819226791)))) (node (node (node (lf 4630618117) (lf 12550856883) (lf 6913040483) (lf 3252619)) (node (lf 117108525670547) (lf 8523341879) (lf 62129856897103) (lf 1335422)) (node (lf 85837127663781805736280084) (lf 99135754527527676485861384) (lf 2072701) (lf 126458870415456)) (node (lf 100617059360903) (lf 102762974726248130400518164) (lf 3522871) (lf 100617059360903))) (node (node (lf 4765048839) (lf 846776247694688404) (lf 1062975421309026468) (lf 9664552976)) (node (lf 47830433718291) (lf 1614019) (lf 974899) (lf 126455917625396)) (node (lf 1318945) (lf 6241787981) (lf 991345) (lf 16913358972)) (node (lf 8560081976655523119240) (lf 1108007568553951430) (lf 3457353) (lf 8560081976655523119240))) (node (node (lf 110511187370119) (lf 136901614280873) (lf 62129454243881) (lf 92369446043676)) (node (lf 118208171532423) (lf 125908377215173) (lf 8121131093) (lf 13423370312)) (node (lf 725166411895472272) (lf 14966972615) (lf 3391763) (lf 725166411895472272)) (node (lf 15906250925) (lf 53332555817045) (lf 3539285) (lf 15906250925))) (node (node (lf 10403111059) (lf 4094009373) (lf 909419) (lf 123155906297886)) (node (lf 720660063086346376) (lf 98531217821735768159698950) (lf 16577781943) (lf 138551887888456)) (node (lf 99517145063557) (lf 5704933395) (lf 3522857) (lf 99517145063557)) (node (lf 26941189333009) (lf 52232641437727) (lf 3457381) (lf 26941189333009))))) (node (node (node (node (lf 1204357) (lf 62125695639569) (lf 123710025162959) (lf 3457383)) (node (lf 29139004497941) (lf 139100906021021) (lf 1925347) (lf 12080930868)) (node (lf 17044376608787) (lf 127008023044231) (lf 136905708339384) (lf 14228111444)) (node (lf 8412490009117514285188) (lf 14698586323) (lf 3326251) (lf 8412490009117514285188))) (node (node (lf 11074084997) (lf 11363716799950764785700) (lf 107598678076773038304280644) (lf 3416479)) (node (lf 117108257235077) (lf 69823216672799) (lf 131407344681134) (lf 117659019165736)) (node (lf 720662262378037388) (lf 128106595131529) (lf 16980590780) (lf 15301697636)) (node (lf 8486322024707295297670) (lf 117112082825364) (lf 3506497) (lf 8486322024707295297670))) (node (node (lf 22541666164743) (lf 11437512784544503578646) (lf 108203214782563847118798886) (lf 92369177608216)) (node (lf 47830433718279) (lf 46734412161093) (lf 111830139851395718072385586) (lf 109963377180726)) (node (lf 2214830105) (lf 15906513101) (lf 3227907) (lf 1032304)) (node (lf 1532079) (lf 53332287348821) (lf 3244363) (lf 1532079))) (node (node (lf 918828891648401540) (lf 4228358203) (lf 62129453998121) (lf 123155772080156)) (node (lf 7896026205551422750854) (lf 7822338331541218279556) (lf 7852433461) (lf 1597552)) (node (lf 1368227) (lf 44535388905489) (lf 3490073) (lf 1368227)) (node (lf 15906218125) (lf 51132995575837) (lf 3539287) (lf 15906218125)))) (node (node (node (lf 1335443) (lf 3959857203) (lf 1843297) (lf 3244397)) (node (lf 46732801155093) (lf 139100905906333) (lf 62129722662957) (lf 14362632278)) (node (lf 120407194837147) (lf 1646665) (lf 2056315) (lf 14362173526)) (node (lf 56628003282983) (lf 1744981) (lf 3473717) (lf 56628003282983))) (node (node (lf 13221666949) (lf 103916265447589) (lf 130307766132933) (lf 83572547584016)) (node (lf 117110136348821) (lf 4228358177) (lf 7584211025) (lf 11275321384)) (node (lf 1302559) (lf 12175328519692063703106) (lf 69826438225983) (lf 15301853284)) (node (lf 10920940892388331929636) (lf 103367511432038939215151174) (lf 3227973) (lf 10920940892388331929636))) (node (node (lf 22541666230281) (lf 9076653869361651925158) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 47832446984199) (lf 55530236715013) (lf 2023603) (lf 125356540198966)) (node (lf 123705863954589) (lf 5436465223) (lf 3350935) (lf 123705863954589)) (node (lf 4094042157) (lf 66526426865737) (lf 3178833) (lf 4094042157))) (node (node (lf 7674638247921714299016) (lf 12685107355) (lf 136904835915945) (lf 10469900316)) (node (lf 10330573015638421454868) (lf 56630151028807) (lf 7986798679) (lf 116561655005256)) (node (lf 29140078370853) (lf 123709085573265) (lf 3490079) (lf 29140078370853)) (node (lf 7449485359) (lf 53332690034775) (lf 3342685) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 15101313184) (lf 3359091)) (node (lf 99516071190675) (lf 4228341791) (lf 139104127590573) (lf 1335408)) (node (lf 981886983952621714) (lf 99135754527527676485877828) (lf 8255135803) (lf 138552827412566)) (node (lf 56628540203047) (lf 102762089264516544363790356) (lf 3408183) (lf 56628540203047))) (node (node (lf 4764803079) (lf 846777897163571364) (lf 1062977070778040516) (lf 9664225296)) (node (lf 1237015) (lf 581699) (lf 958515) (lf 117659824472116)) (node (lf 8191210140627843104918) (lf 1794243) (lf 1040497) (lf 15436071014)) (node (lf 101716168335525) (lf 103367511432038939215052822) (lf 3342663) (lf 101716168335525))) (node (node (lf 79790579942186610048679940) (lf 136901614297269) (lf 57731273498697) (lf 10201464856)) (node (lf 118207768879239) (lf 97926681079912863791333380) (lf 1859795) (lf 136351656640566)) (node (lf 123705863938201) (lf 14027448519) (lf 3547567) (lf 123705863938201)) (node (lf 7315365933) (lf 16846151899) (lf 3391829) (lf 7315365933))) (node (node (lf 10403094675) (lf 4094074925) (lf 136904835670185) (lf 98966650126366)) (node (lf 101715631349911) (lf 56630687948871) (lf 16712130775) (lf 126457259802696)) (node (lf 55528088969221) (lf 941365585509941392) (lf 3375401) (lf 55528088969221)) (node (lf 16040452263) (lf 69825364451415) (lf 3342691) (lf 16040452263)))) (node (node (node (lf 2483200005) (lf 12282388627) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 117110136283283) (lf 4228243487) (lf 62129856897071) (lf 98967321215016)) (node (lf 85837127663781805736230924) (lf 114912455614661) (lf 8389501021) (lf 15033262176)) (node (lf 127005875364007) (lf 117112149942421) (lf 3277117) (lf 127005875364007))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 1892455) (lf 9664593936)) (node (lf 17044108140551) (lf 1630403) (lf 1007715) (lf 12080513076)) (node (lf 2214846493) (lf 6241755205) (lf 925793) (lf 1032299)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 3490121) (lf 10994736881380318609442))) (node (node (lf 84122371432581) (lf 136901614280857) (lf 57731273269289) (lf 98966515908636)) (node (lf 118209782210711) (lf 117111478853765) (lf 8389566565) (lf 14362001475)) (node (lf 303139) (lf 16040714439) (lf 3178773) (lf 303139)) (node (lf 12684992677) (lf 68725718605909) (lf 3359063) (lf 12684992677))) (node (node (lf 7748434236364146507923) (lf 33538661785629) (lf 876643) (lf 125354929586206)) (node (lf 828750302635278484) (lf 118211393167559) (lf 16577650871) (lf 13422805064)) (node (lf 125906229469349) (lf 6107619411) (lf 3162411) (lf 125906229469349)) (node (lf 3288703017) (lf 69825364418591) (lf 3506533) (lf 3288703017))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca3a6c21704a1 0x189c2fd474f86f2 0xedc25d83b08bf7 0x15842ac85df0763) (w 0x19e1a58066876f 0x139c3a8c08f0451 0x18ac2ef4753841a 0x9223abc5b90eab)) (q (w 0x181c2cd84490986 0x178c2f285530aaa 0xbc422f81930762 0x18ac2ca455389e6) (w 0x91c3adc5610eb3 0x1d76047820d01de 0x6fc152818d0489 0x15242b8858102f6))) (q (q (w 0xc2a085470a86 0xf2c077457189da 0x1dc08a475f8192 0x9bc08b41218242) (w 0x15823b0c127025a 0x101419c47638eaa 0x13141d947658816 0x134c1d14767897a)) (q (w 0x91a3b5c5230ed3 0xe623b6c0cd041a 0xf123b7c3790792 0xbfc1dfc3bf099a) (w 0x22407643c5880e 0x9742854771828e 0x1dd60a981028ee7 0xe8a3bbc41d0889)))) (q (q (q (w 0x97c28647798152 0x1de63bc87050ef7 0x9843bec4770a19 0x1b0435a869f0eff) (w 0x177c31585d48d3f 0x1e0631385a28d83 0x131a3c1c6c10735 0x141230bc5590c2e)) (q (w 0x1e1e27a878588da 0x178a2c6c61f0b19 0x162230fc6070c2a 0x1df436347898eb2) (w 0x130421546d78dae 0x1b5e36b86a08f17 0x162a3c6c6270bad 0x1e0611282b30f02))) (q (q (w 0x15462a8858b0455 0xe823c7c4090781 0xc041df42d985b2 0x1e4e12e877c8f23) (w 0x8b23cac7590b41 0xacc25b85a50b1a 0x1654122458d8f02 0x1e06106822a8b4b)) (q (w 0x89611684b70449 0x15aa116c4f70e31 0x2a438345558aaa 0x2a4381456b8d86) (w 0x17cc2e540a98d7e 0x172e0df832f0b0a 0x14223cbc4f70a11 0x86c11c479989f2))))) (q (q (q (q (w 0x1e6e23b850a8437 0xe5e1cb84b50739 0xe760df854f0b0d 0x10aa2c3c3850745) (w 0xa34293479d8986 0x1e86313858a8f3f 0x1a6634c86e90025 0x176c374c5f50b21)) (q (w 0xe6c3d2c22b0f47 0x1ea6273820d0f4f 0x1eae2fe86150bb1 0x8e23d6c42b0736) (w 0x17d42ed47af851a 0x55c0a6867c8bb7 0x1ec624585288cfb 0xf6a301c62b0c05))) (q (q (w 0x14dc3a147b38a32 0x13141cd47b58e92 0x16162c281be8f6f 0x14123d7c2170f5d) (w 0x113622687b989ea 0x1eee32482570c95 0x1eec12d825f0d61 0x1ef614e82448f77)) (q (w 0x162c3dfc6270af1 0x118c11381af0f83 0x179a3e1c175040a 0xee62ce83b90aae) (w 0x6ba3e2c4c50451 0x14c31747c782da 0x1f2630e85468c5f 0x72a3e5c0030b02)))) (q (q (q (w 0x171a142c2850516 0xa2e19780030f92 0x171a3e4c20d044d 0x85c11d47cd8c3a) (w 0x175c31385ba8f9f 0x1f4e24a84388fa3 0x13b43eac20d0489 0xa1c14781ca8faf)) (q (w 0x15362a7854c850f 0x72a2a7c4c1084d 0x8ec11c82a903be 0x17923ecc2170e9a) (w 0x1f762cd87db8bea 0x6ba10dc09b0435 0x1eba3efc46302ea 0xa743eb47e18156))) (q (q (w 0x1f8e28c84da8faf 0x1f961bc84f3075d 0x6ca3b6c4f30ed9 0x1f7412447e7840a) (w 0x16fe2fa85be8fd3 0x3d42b4c5570ad1 0x1fb616583948fd7 0xa32fc0890cbd)) (q (w 0x16922a3c5490a8e 0x158c07a45498ab2 0x175e3df85d68b4b 0x1efe02a84650631) (w 0x1fbe36782cb0d8d 0x15f23f8c217046d 0x155c2ce457d8aae 0x1e0604787808b3b)))))) (q (q (q (q (q (w 0x6fa2abc5570b25 0x95c3e745938f96 0x16062c081be8f97 0xcba3e7c4650e55) (w 0xa0c0e545c78b8e 0x118418b42838512 0x135411e42898596 0x1d1a3f9c28d0f3e)) (q (w 0x189c2b147f58a7e 0x17ec2dd458b8b16 0x1f7e10287de8fef 0x8e23fcc5fb0af1) (w 0x77c11c47fb805a 0x139c047822a8ffb 0x1ef627687bc8fff 0x16f2400c28d0cdd))) (q (q (w 0x200e2b285bd8c2a 0xe6a32fc08f0cbd 0x95c3f847d18fa2 0x201e12b874c900b) (w 0x92a404c4970871 0x141a276c4ed0182 0x1d6c079480b89ea 0x203e3c68562901b)) (q (w 0x15062a185410005 0x15ea2a1c2570a0d 0x20462b2857b8c2a 0x3243af87630769) (w 0xed2409c37909e6 0x155c3ff48158fd2 0xe6440780ee902f 0x206e06280f29033)))) (q (q (q (w 0x92a40ec10f0671 0x90a40fc4f30536 0x1fd2121c24b097a 0x794148424b8a72) (w 0x208e172843a9043 0x15662ac85950491 0x1ba62b386e90451 0xb941d448258966)) (q (w 0xe2410f84da904f 0x1fe086807e843f 0x4362ca862b0aed 0x14322cac4f31029) (w 0xa6c3ea481584c2 0x20ae1c283c09053 0x13cc12687dd0769 0x20b612f850a849b))) (q (q (w 0x8a2417c53b0da9 0xd8440e48318f12 0xafc3b28139026e 0x4e62be81ae826f) (w 0x10a21b0c62b0bf1 0x13b23b2c22b0986 0x13b614e80c1101a 0x119c0d9881101e9)) (q (w 0xf2c409480d80aa 0x207602a81b29027 0x12fc298483388ce 0x13042224835888a) (w 0x2243304837876a 0x42408585ca9073 0x7040e282ac9077 0x11a42108452907b))))) (q (q (q (q (w 0x14072483f89ea 0x101c1de40e5800e 0x85c3fd88049083 0xe2c20183bc8ff7) (w 0x3641c683c2900b 0x1e2c1cd484389fe 0x18e23c5c4e30596 0xe6a31cc055009e)) (q (w 0x11c4285484589c6 0x8640c38236908f 0x10c12941c5838a 0xd7c25348498082) (w 0x128425185ca9097 0x1d5e3ab83188947 0xed2426c46d0a15 0xbc41e4876f0d82))) (q (q (w 0x1122360c37909de 0x179426185f50c12 0x93627783b5049a 0x109a2f2c3710835) (w 0x122c292484f8f56 0x181e30a860690a3 0x17f2429c403082d 0x11a428545fd8c2a)) (q (w 0x135411c461589ea 0xe6c040852710ab 0x1354428842c90af 0x8fe11f823902da) (w 0x1bea428c19f049d 0x177a42cc71305e2 0xb2c1da842b06c2 0xc721b0c41d05e2)))) (q (q (q (w 0xd1c20d45df86d2 0x15362a6800290b7 0xc7242ec403077d 0x81c320485f80a6) (w 0xbc412648618e8e 0x1bfc1bc83c910c7 0x219636d87070e32 0x219e36a80cd0d01)) (q (w 0x94a434c26d0559 0x7d610b874d03ea 0x21a2435c41d088d 0x8ea3a6c74d03ea) (w 0x1407347fd8ffa 0x14dc36a40e7800e 0x21b6264852690d3 0x18fa3e8c7d10631))) (q (q (w 0x16a2437c2050406 0x107422445a98b56 0x1f643a645ab85e2 0x1d3610b823903ea) (w 0x93a2d5c4ef0b55 0x14dc32c403f807e 0xfb420b47d98cae 0x21ce17883ae90e3)) (q (w 0x16ba43ac42f0a45 0x1f3616b832f0f9a 0x21de29a853d0e8d 0x1cb221ec4d10879) (w 0x61a396c6fd0596 0x19a014c02903c2 0x594014402b8056 0x19e0b482208053))))))) (q (q (q (q (q (q (w 0xc2a0f0c2bf0619 0xb0c2114221857e 0xc2615f83088587 0xba2173c2bd05cd) (w 0x59c0d142e9857a 0x69e0b381a68347 0x129a0d2c1670349 0x120c24c430b890a)) (q (w 0x108e241849a861b 0x6120c3c165030d 0x5940c4418582ca 0x126627c88068313) (w 0x150a24dc4f70a09 0x121442544a789f2 0x124e23d8492890b 0xb5a0b0c1610335))) (q (q (w 0xadc17d419b856a 0xbee15b82fc85af 0x107a16ac2b505a9 0x57c0bd42fd88fe) (w 0x107e273878082f7 0x21322a1c2570ff5 0x115c2d5478189ea 0x1fee066881e8b57)) (q (w 0x71209bc14f026d 0x50c27641c58392 0x201e274883489db 0xd82251c47d0945) (w 0x57c2b8436189de 0x152e2a5800282bf 0x1ca001c5450005 0x15fc0df40738aba)))) (q (q (q (w 0x6fe2c181be8a8b 0xcba2aec5c3065d 0x172419745718b8a 0xcbe2e6832e8aff) (w 0x131a17ec5f705f9 0x186c26345838c32 0x15b6315856c898f 0x160a039c62700e5)) (q (w 0x17d42b345838c4e 0x15be2fa856e8acf 0x15722a2c6230a89 0x1894001455d8c46) (w 0x15c631285708007 0x16c22d7c61d0b5d 0x184c0df45b18c26 0x15fe309857e837f))) (q (q (w 0x152a2d9c5f30b65 0xb04009454b8be6 0xaf615e80128583 0x4a15fc2bf0025) (w 0x1a8c0094337866e 0x171637180128b87 0x4a2e4c6dd0025 0x1b9c00945cd8dda)) (q (w 0x17d637080128be7 0x4a2fbc6c50025 0x4419c40138d66 0x184e34583388023) (w 0xce2004c0090671 0x1a4c309400d801a 0x5ae0b582c28673 0x170a0b1c16305f9))))) (q (q (q (q (w 0x1a442e242c38d0a 0x170e34685c885fb 0x17ca2e2c69d0b99 0x1a3c2fa45c98d2e) (w 0x17ce34485f68b9b 0x1f0a009c6870025 0x115c1b045f589ca 0x17de0ba876486c3)) (q (w 0x1db4309c7950565 0x5d421646198536 0x5d43ce82268c37 0x84410785928c3b) (w 0x89411481730c47 0x1ff401381868c4b 0x17ec30e40278476 0x91a30ec4e50f42))) (q (q (w 0x91a313c29b019a 0x794293462b8b3a 0xd242698685861a 0x1a1e3b583a30752) (w 0x11ec0e883410b95 0x1af22e5c4290856 0x1bfa344c6b505e2 0x1b6a345c72f0596)) (q (w 0x148a346c2a10536 0x9e430c46918d0a 0x834418876c8c33 0x8da351c29b0d27) (w 0x7160e28219005a 0xa2a359c5ad05a9 0xe5a362c37d06f6 0x8a236ec0f5101e)))) (q (q (q (w 0x1b863d0878d0f6e 0x1b8e0c781950b25 0x8e401681e3030d 0x14a429384d5046e) (w 0x8640e282388dcf 0x2ee05d8546838b 0x91a10cc19310d5 0x2e407746ed842a)) (q (w 0x6fc2cf40b98106 0x64c22441bf8502 0xc722cfc41d0503 0x17123b2c0550596) (w 0x1e563a08009001a 0x2fe02380bf01e5 0x1e4205dc0c50175 0x183424940dd81ba))) (q (q (w 0x173a3c8c47b0aba 0xa8c12245cf8aba 0x1ede0e884928f3b 0xa12109c2130f39) (w 0x11fc214419f833e 0x1d040cf87368f3b 0xec224416782ce 0x7bc0f5886a833f)) (q (w 0x12c04680f483d7 0x67e01c819e83df 0x10b23e1c41d084d 0x149a40fc33f0686) (w 0x109a11ec23d09aa 0x15418d43438686 0x1e7623d879c8637 0x6c240dc0471035)))))) (q (q (q (q (q (w 0x3417e4831803e 0x6d217ec0090022 0x6ca41ac1770096 0x20440da484b8af6) (w 0x11fc213484d81ea 0x4415f486b88f6 0x7ec0ff858490f3 0x2400685cc83f7)) (q (w 0x1ba2e6c7110022 0x3841e1471180d6 0xe5243dc4ff0602 0x15a4079487d86f6) (w 0x2206278821890ff 0xc762b285bd0639 0x6c2167c2cf0631 0xd5422447f98ff2))) (q (q (w 0x13c420e84590432 0x27c1d142198326 0x1fc42a1818686ab 0x7bc2a3488384ae) (w 0xba205cc0bf0172 0x167430540bf8012 0x3cc3ad824283df 0x15262a485768c17)) (q (w 0x1d6e3a080110f29 0x21aa3cac3850741 0x119c3e748858bf6 0x204640880f28f9f) (w 0xc0443c48878366 0x13c4140487985fe 0x4400685c88503 0x7dc0d148898e76)))) (q (q (q (w 0x5aa0d1c453089e 0x1d64121416b890e 0x121e155885083ef 0x214629382310745) (w 0x109a17dc5b705f5 0x16de26f82c90922 0x912445c34905d1 0x65e2788299032e)) (q (w 0xd461a8834f0889 0x2236060829b0485 0x1062226c44d08a1 0x2246205888f86da) (w 0x1aba449c5370d59 0x1e3a44ac6ad0a6e 0x17c08240d581aa 0xf041ae822080bf))) (q (q (w 0x13dc1c683c30f1f 0x5440698102871b 0xbbc222405b80b6 0x10cc0c34151893a) (w 0x16b40cd449d8062 0x1ff40c345ad8a82 0x138c3f648978476 0x11a421084368fdb)) (q (w 0x226e1c283c29133 0x20fa44ec4ef0e9d 0xfc24c489f8342 0x16aa01fc21709f2) (w 0x7543c844998c06 0x16ae30f844883ab 0x107422b82cb0f59 0xb741d0461f89c6))))) (q (q (q (q (w 0x228e02885de9143 0x20de3aa8603106d 0x226a427c84f0735 0xf541cc48a581c2) (w 0x3241da43d587a6 0x1e0e3c183b4914f 0x22a61d0802f0745 0x105a455c4710a09)) (q (w 0x52c07748ad82ae 0x22c609e8416915f 0x8a2459c153082d 0xb7c1d448b58f46) (w 0x1943b048b7815a 0x1d86204841680cb 0xf0a45cc0910451 0x78c0c248bb89f6))) (q (q (w 0x18ae31585e6917b 0x1b9209cc1390c01 0xdbc20c48bf8a6e 0x230e2ab86009183) (w 0x23161e0835d0785 0x8a2463c4f70781 0x1baa464c6170b12 0x11a43dc48bf917e)) (q (w 0x23362df83189197 0x233e1de80410781 0x14223f9c16d0fe5 0xe1446748d184c2) (w 0x9c429348d389ee 0x235e0a7841691ab 0x104a46cc29d048d 0x10bc28248db87da)))) (q (q (q (w 0x1dae3b583a9099a 0x1ef246ec3a30d0e 0xe1416c47bd8b3a 0xe1405183a291bf) (w 0x132426988ce91c3 0x2396091852691c7 0x372473c85b0a51 0xf6420b40dd8812)) (q (w 0x23ae16e83a891d3 0x10ea476c3890745 0x102c20a48ef8842 0x23c620187b2882b) (w 0x148a45ac8b50735 0xd1c479c3a109a6 0xdb420948f5868a 0x23e60a9840c91ef))) (q (q (w 0xa9c06683b90ed9 0x108e0f284228773 0x1e523b6c80f01e1 0x96c28548fb85ba) (w 0x23fe1c583c091fb 0x135c21d88bd086d 0x22f627f825489af 0x23f212dc25b0f31)) (q (w 0x143247ec4f908e2 0x23c3af490188aa 0xa5403885929207 0x65e12281970492) (w 0x582482c0310309 0x586222844903e2 0x91a0a8c45b02a1 0x23c20f8c4b70966)))))))) (q (q (q (q (q (q (q (w 0xdc400644b38716 0x1d9c12348f186da 0x1d543ac80c909e6 0x79413681ca920f) (w 0x2222484c5270a46 0x8a239dc73b0012 0xde41b046238c46 0x222612b879886c3)) (q (w 0x3d234ac5370d29 0x1a5434d490b809e 0x1a6e12f87968d2b 0xc22486c34905cd) (w 0x142a184c45106be 0x1ec21afc4f904b2 0x79c186490f84e2 0x15442bc4911869a))) (q (q (w 0xd661ac841a8aa3 0xcaa3d1c7a30731 0xaec0b1432b85d6 0xfe12b803e82c7) (w 0x121a15dc385118d 0x13fc452448789fa 0x189e279862689fb 0x186230dc4e50c35)) (q (w 0x2c1c64619827e 0x229627988a6871b 0x1b821b0c3c906c1 0x11943b246e189ce) (w 0x20de27788368ecb 0x22022fbc4e50bed 0xe241aa488188b2 0xd86271836086ab)))) (q (q (q (w 0xcba3b2c3d10ec9 0x10aa1eec3dd07c6 0xf8e20e817509ca 0x229e05787690f3d) (w 0x18be31c862f0c99 0x18e629489110259 0x99c038819f0b25 0x6bc115822703da)) (q (w 0x15f42ab87d50492 0x64c278820d0b3a 0x73c11341ed8d2a 0x15f42ab81ed035e) (w 0x6ba0e7c193041a 0x11640f581f30a92 0x7ae440819309e2 0x840cf80710a95))) (q (q (w 0x1d64115842b0492 0x15e42bb87a10bf6 0x107445f820d09ca 0x64c22c817509e2) (w 0x5c11540218d2a 0x22fc1068557039e 0x14441be84c680e3 0x12b43db854b05aa)) (q (w 0x172c00d83110682 0x1c4300842b0852 0x840d881af006e 0x16142a285b30c1a) (w 0x112410c88bf09ca 0x1074278819308b2 0x11f40ba820d03d6 0x131a010c6951102))))) (q (q (q (q (w 0x131a0cfc5170706 0x16bc28982d50d8a 0x1a541a085c70f22 0x15041bd86b2839f) (w 0x73c28b819f098e 0xd0425681d10042 0x180421584290622 0x86445f84e500e2)) (q (w 0xdc0d7888108fa 0x64c22c84490362 0x1c634a841d09e2 0x8aa0b1c1630c2d) (w 0x1a542d6419f82f2 0x1c0a78116839f 0xa40c3812b025a 0x4ae28c879e822f))) (q (q (w 0xed20e8c3490a51 0xbc41e68381017a 0x230c21541eb89de 0x1d3a0f6c4e50456) (w 0x9120f9c0ef0ec6 0x1112133c26704d2 0xb5620e826985e2 0xbf21bdc0c901e1)) (q (w 0xbdc14542fd8e52 0x1a5444e83af017a 0x15c42f884008517 0x13bc17883b48703) (w 0x32c10a82488707 0x15042af80948803 0x29402f40958d2a 0x2961ac841680bf)))) (q (q (q (w 0x32406580cf0129 0x4d60aa8134812b 0x148a1acc20f0ea1 0x20ea222c691092e) (w 0x1a5425144ad8d2a 0x144634a86248947 0x1502289c6950dc5 0x1a5400145178d2a)) (q (w 0x150634a86c48007 0x151a2a2c6950a99 0x1a542a545478d2a 0x152e34a85848a93) (w 0x16021cec6950739 0x1a540fd454d8d2a 0x6fe34a81be83f7 0x2ea05cc6950171))) (q (q (w 0x1a540cb40bb8d2a 0x157e34a8622832f 0xd7c28584f50da1 0x161617a84488b03) (w 0x11bc23b88590e65 0x1c2c0ba86a68b27 0x10a41a084928b5b 0x5d4272841d07c6)) (q (w 0x16be28b855a8683 0x1cda2d9c35f0db5 0x3240f945cb89ea 0x1fd439145f189e6) (w 0x14dc29c87208c1b 0xcba312c60d0c47 0x5d411546958a8a 0x1b1626a85228d67)))))) (q (q (q (q (q (w 0x7ca371c3cb0e9d 0xa420f9c1430186 0x22e2394c1c1038e 0x1a523a8c4e704f2) (w 0x29c1d44763858e 0x94194479185be 0x91a16fc2df0752 0xca610684f30192)) (q (w 0x90a3dbc1930fa9 0x3c23eac1930182 0x13dc423483b8ad2 0x2166238850c908f) (w 0x82134c4c304d1 0x1edc11382a303ae 0x1d643d084e9041a 0x17ec21485770c06))) (q (q (w 0x116420e81750af2 0x4e609c84289173 0x89a463c8b9035d 0x5d410681b50f82) (w 0x1224291491189ca 0x241421b44838906 0x1dc15f44898872 0xe144544905805e)) (q (w 0x14cc241873c9227 0x139446344838e82 0x1cf622c819302ea 0x1d0610782110a25) (w 0xb5202cc5af00b1 0x8da255c2890956 0x1540da45af899e 0xba617483a0918f)))) (q (q (q (w 0x24561e8808f0dc1 0x245e21387f7062d 0x24660ba84e5044d 0x21f616583df10f9) (w 0x3c22e7c5cf06d5 0x10aa48dc0bd0106 0x171a48ec17705a6 0x247e2a383f707f6)) (q (w 0x248605e80c70a89 0x1512164c2c9122d 0x5bc2884917807a 0x2b44134923844a) (w 0x24960498546904f 0x24842a282f90769 0xb441a183949243 0x15fc2f683ea8687))) (q (q (w 0x100423e8694872b 0x6d22bfc1931102 0xf40d84881809e 0x6c18887cc924f) (w 0xf541da80f106a6 0xe641cd833f0dc6 0x144c3ef401b86f2 0x5d413c82248623)) (q (w 0xf56102874686a7 0x1f3616682ed0d29 0x153200bc0171061 0x9dc11241fd83fa) (w 0x75c249483182de 0x75e0ba85f7044a 0x186e30d890f0c39 0x15742d882ed0335))))) (q (q (q (q (w 0xcfc1f585e90bda 0x15760a282b28337 0x16c61f283df0b8d 0x15320fec20103f9) (w 0x73a100c297053e 0x73e1cc839b067e 0x1f3214fc4050eb5 0x1d6a2f6c2c705e6)) (q (w 0x54c32d47cd8a32 0x249e01b89269253 0x6c230dc5fb0c35 0x249c1da8039006a) (w 0xe62898446806b 0x892493c0450365 0x145a13fc16f04fe 0x66c2f483b50196))) (q (q (w 0x112a2f4c33f07d6 0x14be0c987b70a5e 0x91c0c9852d02c5 0xf4c1f541638492) (w 0x12418c481f903e 0x134421b404985e6 0x14b6296861689a3 0x14b4376c0cb0dd9)) (q (w 0x125c0c2452d842a 0x72e24181ca9257 0xa0a143c483050d 0x120c09b42838906) (w 0xa162418284826f 0x223a6c4830e99 0x120c00640098906 0x462418010801b)))) (q (q (q (w 0x21e205fc483017d 0x120c48448798906 0x120e24188f09213 0x1640d6821303f9) (w 0xe0a02cc8bf0a8e 0x2400941ad816e 0x2400885f28027 0xdc41b6875a83fb)) (q (w 0x4400680128427 0x2400882c28027 0x17ce20e84288587 0x23c6358808f0c95) (w 0xed2496c0370769 0x3343fd86ed122e 0xe061c0832f0536 0x152a235c46b11dd))) (q (q (w 0x19ca477c27304ee 0x1ebe04080890f5e 0x5a60b481650475 0x1afa48bc41d0855) (w 0x1922497c657011e 0x197e32f86430122 0x24c635d808f0ca1 0x199e33e89290ccd)) (q (w 0x2332216c48d0859 0x72a304c609008a 0x14a2154c2ab0552 0x20e4325467d83be) (w 0xb0e00682c29073 0x1d8a0fec00d03f9 0x2342a24763859a 0x10741a148cd8106))))))) (q (q (q (q (q (q (w 0x4a1a1c5fb0f1a 0x5ea009c4050816 0x5ee115822903a6 0x74e237830908a5) (w 0xc2633980890cb1 0x16ca19fc33f0729 0x202a229c6ff08ee 0x11cc253492988de)) (q (w 0x2043d649338e5e 0x8de11b823902da 0x1d7a3b6c76d0735 0x24d61bc839b101e) (w 0xe522d5c5ab1149 0x1f6c00d493785a2 0x165c2cd878d0ace 0x72e24b81ca9273))) (q (q (w 0x25249dc2f11025 0xe6c2158383003e 0x16e43c685fb0eaa 0x107417883170b76) (w 0x23e4209401f86f2 0xcc419983470836 0xa2204ac6910a46 0x1074178842b0fee)) (q (w 0x1eac42b428989c6 0x1bea11fc4e3047e 0x16e637f842b8a6e 0xcba3d5c4e3109d) (w 0x165c12347f7919a 0x20ee41d85e6909f 0x20441c828d047d 0x180c2de84aa847f)))) (q (q (q (w 0x1eac1cd85d50bb2 0x107417886d5047e 0xde449486d109de 0x24d211fc2cb09c6) (w 0x2152255c089028e 0x198c42ac79f051a 0x151247cc0810112 0xbe419787590a5a)) (q (w 0x20641e983fb0ac2 0x51c2f8875f1026 0x14b606484f306f2 0xf843ac87550701) (w 0x204c40c856105ee 0xde40a3875f0be2 0x19a21c0c0c909e6 0x2156040808910aa))) (q (q (w 0x10ec21c802f1219 0x243626584cf0476 0x24f617c81990499 0x108e21c82db0845) (w 0x143426484730129 0x229249fc5090873 0xc7407947578eae 0xbac41f868881e7)) (q (w 0x1d5412188a50316 0x3242ee85d50b3a 0x181c3168806863b 0x12841d785e30fb6) (w 0x1ed217bc2f707f6 0x14ec3a344a190ee 0x1e6436a48078a66 0x250e12d86da9283))))) (q (q (q (q (w 0x9744a089458a6e 0x252629b8656928f 0xa124a3c9470fb1 0x12824a5c0b703ea) (w 0x2dc3c14947928e 0xa1433781f50112 0x10741658237051a 0x164c37d872b09c6)) (q (w 0x14dc3a286970e66 0x24a41bc83ab09d6 0x11cc27c821704ba 0x1d2a0fac4a708ee) (w 0x1a2c11b4783851a 0x24a439b841d0f06 0x11dc239821704ba 0x1dda11bc4e3094e))) (q (q (w 0xe6c25485d50c06 0x13bc20e80890f56 0x1cd4396867105e2 0x19c627183790dfa) (w 0x1eac30184a905a9 0xe6c277841d0baa 0x1ebc39b86ff0d16 0x8dc33884e306f2)) (q (w 0x24a423983790e8e 0x7d449984a708ee 0x24343b941f584ba 0x1b3c11bc47302fe) (w 0x1b643be86c7047e 0x128412e880703ea 0x7d61c7894701d2 0x97428484f90dad)))) (q (q (q (w 0x21dc0fa83c90f6a 0xb2c42b41f58352 0x14dc3a2423f89c6 0x97428644a98a66) (w 0x1b5e29d874a8ce3 0x1cd6254872d8e8e 0x189228fc51f084d 0x9743bbc3ab127e)) (q (w 0x1ebe25087350f07 0xb2c11f84ab1001 0x1caa11fc3cb06f2 0x1e340f8823f046e) (w 0xe0c2f385e10b3a 0x1df41e580c90df6 0x14dc3d787330cae 0x24a41bc838f053a))) (q (q (w 0x7d4250873504ba 0x20060a3893a8f5f 0x215e28484c90129 0x12c421349338756) (w 0x1e342fd823f0963 0x12ac452801f0bc2 0x1cdc178841d0cb2 0x22fc1bc84e30596)) (q (w 0x8de12e8236803f 0x1e0c494801f0e5d 0x9743be82370e6a 0xb441c0401f871e) (w 0x1ebc00f86fe847f 0x128412e877d03ea 0x7d61e58658803f 0x1cd43d78783003e)))))) (q (q (q (q (q (w 0x9a4123401f8942 0x179c2f1859d0c0e 0x1b0a134c4f30706 0x7c1c0c6bf0a6e) (w 0x1e0e0bc87a8803f 0x1d8a3d7c1570cdd 0x176c00d493b87f6 0x16242c887550ace)) (q (w 0x24fe265843a8037 0x22d2351c6a30d05 0x50c07748b589ce 0x25362998672928f) (w 0xd7a3f5c7eb0bb9 0x13cc368494f88e6 0xa6c3ae495189de 0x14dc3a549538286))) (q (q (w 0x11bc39949558e8a 0x74e27a81d292af 0x16f40af80190631 0x176413b82730b3a) (w 0x1ea41cd88b50bba 0xe6a00cc20d09ce 0x1e3411581cf0046 0x1d3a0afc4e70f42)) (q (w 0x3341fa86270fba 0xe6c49b839887eb 0x139c3d0878d0ea2 0xed4011819a8c4f) (w 0x1d44115839b0732 0x166c3d0878d0fb6 0x139c1bc82470b2e 0xb4c3c14023841a)))) (q (q (q (w 0x91e315874e8337 0x158c2f0892d01e1 0x189c427462b818e 0xde41fd83f7053a) (w 0xbe42ca4783841a 0x83446c41998332 0xfdc14e80228f53 0xffc0f9402389e6)) (q (w 0x134429141f389d6 0x235a16dc49505b6 0x155c3a944d187da 0x1b8c12382af0bce) (w 0x834279808f0be2 0x162c48142af8192 0x1b8e10681470ea2 0x1e841ce82770ea5))) (q (q (w 0x158c1ee82950532 0x22bc1f8875d1032 0x1e0c01142778296 0x1e6214ac0c90047) (w 0x205432b429984b2 0x1f6c1da859307bb 0xde41d587a90b36 0x23c14c86d509d6)) (q (w 0x98433380fe87e3 0x199e32b80910102 0xfcc1ff83f1016e 0x14dc250801f011e) (w 0x2dc066866687e3 0x1b54106829d048e 0x23c27584a10532 0x14e429b83f1003e))))) (q (q (q (q (w 0xc5c1b3805687e3 0x16ec2ad832f0632 0x66c31385170a8a 0x83445f87630032) (w 0x33c06583ad0033 0xde41fd83f70046 0x1cd428e801f0352 0x15e45f83f109d6)) (q (w 0x1f5a0cdc9571029 0x18b42c185310886 0x17843ed85150b3a 0xbdc3f280190bce) (w 0x33c065819b05e2 0xa7437d8057048e 0x9843bf8941041a 0x139c0d4837901d2))) (q (q (w 0x1cd4250851d003e 0x1b5200cc3f109d6 0x15e250829900ae 0x66e4ab835f0da9) (w 0x51c19f432f8942 0x1e3407788bf0736 0x1b042f385e10ad2 0xcfe27383790706)) (q (w 0x584261841d02f5 0x1342a485730aea 0x155c30185bd0632 0xe6c2ee85d50bb2) (w 0x2f406384e70ec6 0xde419782f1067e 0x13ac28e801f0352 0xfec39a88bf07e2)))) (q (q (q (w 0x15c14a805707ee 0xfc4275851d003e 0x195a02bc735117e 0xabc0cd40198032) (w 0x1b544a7872a82c3 0x17843c6839b0596 0xabc0b082f1075e 0x139c1bc80570032)) (q (w 0xfc427584a1003e 0x13e43cd86fa80af 0xaba0b0c6d504b2 0x15c00c8161052a) (w 0xfc4275851d003e 0x14e439a84a1117e 0x146414885268033 0x10400681c7026e))) (q (q (w 0x74c182848503f2 0x12540db883f08a2 0xb1444c843b092e 0x13d41bc83ab0736) (w 0x15e210892908de 0xcfa00cc5370031 0x23c06183f907fa 0x5ee0618946826f)) (q (w 0x6425082990db5 0x6de46886588337 0x24433941f98b96 0x6dc1308438852b) (w 0x92c1d587230cb2 0x6de00c87350942 0x1b8c33984d1055d 0x32427989530d06))))))))) (q (q (q (q (q (q (q (q (w 0x139c1bc8276860b 0xabc04788bf09e6 0xc1439142778192 0x66c0db827784ee) (w 0xb9a00cc01f0032 0x11ac3e981d3000a 0x1c20cdc16d0316 0x162416981b78c06)) (q (w 0x107445c822b03da 0x74e10684e702ea 0x162182c7e90765 0x22e40d8807103de) (w 0x64c10681750e7a 0x666067819880b3 0x1d54301852f075d 0x1e9a18cc4eb0eb2))) (q (q (w 0xcbe27381750596 0x16243aa88710765 0x1e941cc433f86f2 0xe6c08d85e886cf) (w 0x1cc3ed82290732 0x166c1fb87a10f1a 0x32c20083050b2e 0x13ac27383790002)) (q (w 0x13e43684001841a 0x1b1a08dc5071016 0x177a1d6c6d10f0e 0x15f40db43f180a6) (w 0x5d421486010bf2 0x1a0a0dbc20d083a 0x64c12643f3819a 0xfe635686d510ce)))) (q (q (q (w 0x1eb21fec0cd10c9 0xcbe19784398986 0x24e43d08175083d 0x139c06483290b2e) (w 0x6ac0784443811e 0xc142f3841f0ad2 0x324106874f0036 0x114604784e706f2)) (q (w 0x1582235c83b0e9d 0x6ac1ce80f102c6 0xa94124841f02de 0x110c49c801b0546) (w 0x13ac1bc80c9041a 0xcba00dc08f09ce 0x58e27381750596 0x6e275801b08a1))) (q (q (w 0x1d8a151c83b0705 0x10140fe42a5856a 0xffc1538246865f 0x9fe13f8510848f) (w 0x155c2fd848b0bed 0xecc2f385e10a52 0x892153c4eb06f2 0x1d3c13885e70aae)) (q (w 0xa9e0ba84eb054e 0xe76112890f0bed 0x107e20288e907b5 0x110e39382cb0f55) (w 0x139c04987a3033d 0x3360668246833f 0x91e06781910609 0x67a066c20d0199))))) (q (q (q (q (w 0x139c04982d30872 0x10dc495843a833f 0xb840c1843a886f 0x10dc00a81ce8873) (w 0xb142ed80cf0196 0x8a445a8591067e 0xde439086d5041a 0x1c200ac4250446)) (q (w 0x17ec2bd8607123a 0x107427185970b32 0xcaa19fc20d02ea 0x1ec42fb42e185c2) (w 0x170a195c7a10bf6 0x11460088009001a 0x58a268c58b0449 0x21b4282416388ca))) (q (q (w 0x145627c85048a0f 0x17f4490861103ad 0x17742ec82110aae 0xb44169839906ce) (w 0x139c0ba841d0f5a 0x75e22c808f06f2 0xa7422c833f0f6d 0x14be22c85f28a2f)) (q (w 0x148c2c7848b0bfa 0x14c62738175044a 0x3ac12a82930b19 0x46440f82a7016e) (w 0x6bc0e6818b0522 0x18440fd8341036a 0x24843ce85490bde 0x18ac108820f03ae)))) (q (q (q (w 0x23243aa857b0bfa 0x163c3d082b505a6 0x1354287851b0b12 0x107429882250f5a) (w 0x14741bc817508b2 0x23c27584e704e2 0x5ec195856281d7 0x7ec09c41d7811e)) (q (w 0x9cc10885490a26 0x155c11288310ffe 0x14a4245852f0c02 0x107427387ad05a6) (w 0x15e40ba85e1006a 0xd622c83790656 0x19620fdc3ed1161 0x247c1d742a784b6))) (q (q (w 0x15a43aa862b1236 0xde42ee85d50f1a 0x51c3f542b589d6 0x151620584128683) (w 0xed41d780c71275 0x8442f684eb06f2 0x15843d087550452 0x51c1f080f50ac6)) (q (w 0x2943e643b589ce 0x15ce3c386fe8ab7 0x1cdc375873f0621 0x89413983118e8e) (w 0x155c418857d02ea 0x15d627383990bba 0x67c23184590e65 0x5d41b382110aea)))))) (q (q (q (q (q (w 0x123c0cb419f89ce 0xd9e12d86d4832f 0x6dc4a145758cae 0x1d1c39b865908c6) (w 0x15d22c1c5290916 0x19ca2c5c7330a2e 0x155c0ba822504f2 0x6640cb45c38bba)) (q (w 0x83419f8193036e 0x65e33589510cc2 0x1a0c0ccc14f0835 0x160c28c81d70426) (w 0x75e37f84e70a4e 0x1f7c297848f0a25 0x15ec2fe8211041e 0x16242c7850f0c2e))) (q (q (w 0x75c13882250a62 0x1cfc20e87ad05a6 0x118c0ba87370dd6 0xde427385730e8e) (w 0x75c277873683af 0x10aa0ebc72f0ae6 0x75c2efc4f50f0a 0x1b5427c80ea8bd3)) (q (w 0x162c22c81d3006a 0x13ac39c86e50e66 0x75c01ac40f0a6e 0x179420282fc81d7) (w 0x74e0a788d71122 0x7cc367825b0ca1 0x1bd40e9867f019a 0x75c27585e901d6)))) (q (q (q (w 0x236c14540eb8c4a 0x1784315821307c2 0x146437f86730e7e 0x13bc1bc85270656) (w 0x83c0e6831083af 0x2324148857b0422 0x894287851b0b1e 0x10740eb82710a62)) (q (w 0x22fc0ba873709de 0x170c1cd82d105a6 0x67c3a3846309ce 0x1b6a0cfc3790ae6) (w 0x1f7c39b8193054e 0x9c4112858f0af6 0x1d1c169819f0b06 0xde40ba85c30736))) (q (q (w 0x67e397857309ce 0xd40ebc5370e55 0x1894075819f0bbe 0x148c42d8690806b) (w 0x2542f2855a81d7 0x67e37f865902ae 0x189401a808f0756 0xa9e29b858a8517)) (q (w 0x96c33f80cd0d9d 0xa9c37a893103a6 0x23c14584eb0bbe 0x65a0e9c625006a) (w 0x19b412d84630f0e 0x197c33786630cd2 0x24404988bf03a6 0xd62738379006a))))) (q (q (q (q (w 0x179405284050585 0x15120cbc14f11ae 0xd444a41d386da 0x13c0a4884c806b) (w 0x20d42eb839a8517 0x152447742fd85a6 0x72e28d81ca8623 0xcae36d84f91155)) (q (w 0xb142bd87c7127d 0x9c411488b50b1e 0x11740c9820d0a4e 0x141426485cb0656) (w 0x814273837908e2 0x143e01a87470dfe 0x18402e807f0b89 0x171202ec14d01fa))) (q (q (w 0x3e4069859505c2 0x1a0c02e80b701a2 0x8341fa84cd099e 0x254436d85050326) (w 0x11c447e88590e6e 0x1bfc32c86730ae6 0x1254291405d86f2 0x23c040805c80c3)) (q (w 0x10141f9405d8122 0x64c3ad83ed060a 0x1cdc16d80a5082e 0x11c4279820d02ae) (w 0xcac32c86730ae6 0xde402e87230dfe 0x143c048808f006a 0x57c2cb405d8d5e)))) (q (q (q (w 0x22ac27c86d480ff 0x109439c86e50036 0x31c023846a8037 0x216427c8262808f) (w 0x14dc00d40d19156 0x403f401b8856 0xa740c987b7048e 0x1ce42ba8733041a)) (q (w 0x22fc275851d06f2 0x1fe26488d48003 0x11c43dc85370001 0x621285390036) (w 0x1c8400a81530d01 0x22cc33c401589ce 0x14dc00a401b8d9a 0x98c03f800107fe))) (q (q (w 0x141428684cb09f2 0x22fc29c84eb08e2 0x601a805d0856 0x54c448841f0585) (w 0xb6c35080cd0cea 0x34426484cd09f2 0x1a9435484711156 0x13ac01a85390002)) (q (w 0x101439d400180ba 0x18434081d3082e 0x1c8433780cd02ae 0x141426484eb0aea) (w 0x13e4131853708e2 0x24423885050a1a 0x42158539011e 0x17c2000c05d006a))))))) (q (q (q (q (q (q (w 0x436140158296 0x17629b86be806b 0x4e20b85e50025 0x435f85370069) (w 0xd61a386908003 0x19bc0ab88cb01d5 0x1cba03fc091125e 0xde40b180d39196)) (q (w 0x16ec1f8864081d7 0x9c43ad861d06e6 0x18e4397868b0a32 0x29446580950836) (w 0x24432c867302ae 0x1c8c0758081011e 0x119c3fa830f0756 0x55c20d40eb8e8e))) (q (q (w 0xd9432c867301f3 0x58c144808f0122 0xde4397868b02ea 0x14a20a6c467061e) (w 0x57e14385270396 0x246c28882730a25 0x81402a80471066 0x155c418857d0ad2)) (q (w 0x1e341cd82cd0bce 0xbc427783af0bc2 0xc42023c37909ce 0x154c06782290196) (w 0x196412d86db041a 0x1e341cd82cd008e 0xebc2f385e10aae 0x1cfc37584e706f2)))) (q (q (q (w 0x1a0a023c2f109de 0x1cfc28e813711ae 0x57c0f4804707da 0x1fd4391869d029a) (w 0x4de3a380eb0e6e 0xfb409b88ad0cb1 0x1a740af81e9008e 0x1cdc3fa8723029a)) (q (w 0x112a09bc74701d6 0x178c24f818f0c0e 0x119c1bc83af008e 0x9fa023c2f109de) (w 0x31c0c785630f42 0x51c151880d01ea 0x53613c820500aa 0x250c30c88b30d05))) (q (q (w 0x11c1f6814d0cb2 0x139c1bc81370ce6 0x1c8c102873f0dd6 0x1d1c07587370fea) (w 0x4de2be8926808f 0xebc05b85e701fa 0x8340c983ed060a 0x96c0ab86db082e)) (q (w 0x23c04886590ce6 0x13bc17880470102 0x1cdc3918467040a 0x3ac3fa83790e8e) (w 0x3ae2778872808f 0x148a07ec26d0521 0x11c3574035806a 0x10da0a6c623008f))))) (q (q (q (q (w 0x91e00281cb85ce 0x58c02388cb03ad 0xed43b7426d86f2 0x3d42b1878d0dc2) (w 0x195c13c8055028e 0x139c39c86e50cde 0x19f4404427f8a6e 0x58c0eb4287892e)) (q (w 0x1d54075416386f2 0x248c1f5858907ee 0xad447785eb0ede 0xb1c16685490a8e) (w 0xa8c3e880c7017a 0x117c178805503d2 0x1b94399865702be 0x14741bc86970e72))) (q (q (w 0x14dc08c816309ce 0x1ef42f340bd881e 0x1b54075820d0326 0xfb429b80c78e66) (w 0x2f412d8157082e 0x16243a840bd86f2 0x117c178820d0632 0xde4399866f0daa)) (q (w 0x58e10687508233 0x9fc12d85370231 0x11c0a6826d017a 0x46629b892e817b) (w 0x217a136c0bd008e 0xdcc30e863f0b76 0x18e41b2873b04e2 0x55c16580f9014a)))) (q (q (q (w 0x1fc337872b0a32 0x115446580910102 0x11c13685370f72 0x21c203fc14d017a) (w 0x14dc33780c702ae 0x53403f811904b6 0x11c1bc80bd0122 0x1582023c0471126)) (q (w 0x11c361407f920e 0x11c35f85370002 0x11641f140018002 0x2f62798400808f) (w 0x1502063c4f30dd9 0x13bc16a414d8572 0x9fe273835884db 0x2472144c4f10f6d))) (q (q (w 0x138c43e42b589c6 0xb0e26f842c8573 0x17b2163c3cb0be1 0x3044a942b7856e) (w 0xb56067893c859b 0x33216dc4e905ed 0x5a43a640cd89d6 0xb8627187ac82d3)) (q (w 0x6da173c3cb1269 0xf3415141b788b2 0x1c60ba80708547 0x86a17bc2190afd) (w 0x10bc342421b851a 0x13341d083490a1a 0xc1628484c90a46 0xcfa136c45704d9)))))) (q (q (q (q (q (w 0x13940db431188b2 0xbde27882f6836f 0xfc12980db0559 0x220c2e281c10342) (w 0x1f8410b84f5038a 0xfe12b828d0436 0xfc2e28849113d 0x95c27a87e10436)) (q (w 0x1e0437f403f842e 0x15442640db84ae 0x251432c41a1828e 0x1d1c33982050342) (w 0x95c12087f102da 0x4fc15941a18f9e 0xa4c2ee86830b52 0xa14127839b090e))) (q (q (w 0x19cc0b3868b09c6 0x85c21f872f0d3a 0x6843a3820504e2 0xc3c01f825709ea) (w 0xfc23484a6807f 0x41bc80db0d5e 0x36e02a837a807f 0x19640b3c25f0a11)) (q (w 0xe6c2ee856901b6 0xde4397868b09c6 0x1b6c2b9830f09ea 0x1d1c10288328343) (w 0x2294175883f0316 0x15842b287550af6 0x20b432c41c581b6 0x1b6c0d08469038a)))) (q (q (q (w 0x6862b984f506f2 0x21120e2c53f0d99 0x684357421b8596 0x94201fc001007e) (w 0x60405a82a900ea 0x95c3f885430472 0x126205ac21709f2 0x187c3e885d50356)) (q (w 0x1cbc34584e30436 0x117c178830f06f2 0x68644480008303 0x180c17c82d305ed) (w 0x204c17383430eb2 0x52c1f785630ac2 0x138c1bc8015115e 0xb1a00ac0c908b2))) (q (q (w 0x106c209813d07da 0x12aa0a5c12b0426 0xbf40a58673047e 0x543918747040a) (w 0x138c37f873f06f2 0x215c391401588b2 0x196412f87470a7e 0x561d5872f002a)) (q (w 0x6cc25b804b039d 0x1d642bd80bd0492 0x15842b282f90f1a 0x51c3af88130ac6) (w 0x814312814b0ce6 0xde4064874708ba 0x5421286ff0326 0x196412f8858817b))))) (q (q (q (q (w 0x5637f8015017a 0x2f602a80c90545 0x1b6c1d5868d07f9 0x105c24a829e8297) (w 0x54c0d5c523014a 0x13240a581b38d06 0x196412f86250a12 0xc3c22f8181017a)) (q (w 0x1abc36d8193002a 0x22fc1bc838f0e6e 0x401f81a112a2 0xfe14686e6802b) (w 0xa343f884310a51 0x73e47381fc8303 0xe52109c9450da9 0xad4296889d07a6))) (q (q (w 0x17ec1a187db0732 0xb6c2cb859b0f1a 0x138c20e84590486 0x1c7438f871b0326) (w 0x32429c829d06f2 0x94629b8732847f 0x1f6c3af81fb1139 0x64c121859b0ace)) (q (w 0x8fc064829d04a2 0xdd419641fb8a3a 0x51c02282eb0c62 0x1d7c07888a50292) (w 0x90c2cd85670fb6 0x13243cf82510326 0x7ec23886231156 0xa7445f83790f0e)))) (q (q (q (w 0x7ee21588690192 0x97c1d588570c45 0x1dec4a4423f9292 0x6840fd823f08e2) (w 0x520d0c001002a 0x5444981a10856 0x19bc1a0821a8343 0x11a401f85370e56)) (q (w 0x129c12b805506f2 0xa8c4a580b4807f 0x3a439986970d02 0x60429b84f904ae) (w 0x95c253803f08f2 0x1541878379071e 0x1cc201fc86903e6 0xbac15b8727107e))) (q (q (w 0x7c4452818b0736 0x1d5410d8243018e 0x15841fb878d0eb2 0x36c05e846b0ac6) (w 0x15401f829d0192 0x252201fc4eb06f2 0x2d6434803f04b6 0x142427a84790a19)) (q (w 0xfc187894904be 0x11a44168948817b 0x2f605e803f09ea 0x179c05b81370ee9) (w 0xbc4075855307f2 0x14dc12087330326 0x1822063c29d06f2 0x32c2258103054a)))))))) (q (q (q (q (q (q (q (w 0xbc416a8153016e 0x1ccc34082690326 0xfec29b852b0e72 0xde406383ff07ee) (w 0x1722063c29d09d6 0x2dc02d80ff012e 0x64c178824d07f2 0x21bc399815b00be)) (q (w 0x143422a80c7040a 0x189405e894904be 0xde405a8241053a 0x117c399403f807e) (w 0xfc449405b88ce 0x5600080150342 0x5201fc6f90031 0x9dc361405f88a6))) (q (q (w 0x196402f80978e7e 0xfa02fc01504c2 0x1bfa01fc45508ee 0x17e00a805f0efa) (w 0x17c00a853702c1 0x120423f84c6816b 0xabc19480230b3a 0x13ac1bc820d09ce)) (q (w 0x32429c88bf053a 0x158422081f68047 0x4c09e875f1026 0x19dc3c3801f0d7a) (w 0x7cc01186b90d6a 0xa7428e80c90a72 0x143413089488027 0x17c05a8013007e)))) (q (q (q (w 0x9843bb4013802a 0xfc338801280bf 0x11fc2214013802a 0x115405ac01908f6) (w 0xde436d85b3129e 0x31e4358018817b 0x1d542fe88a50626 0x86c3b685d50bb2)) (q (w 0x3241bc82cb09c6 0x2f604b80bc8197 0x3ae13082590c95 0x643a3845b03f1) (w 0x1cfc00a8013017a 0x52402880f4817b 0x4de12c88688207 0xd7c2c0845b0da9))) (q (q (w 0x4de00c813702c3 0x4de09b835f0da5 0xde422a84730169 0x16740f8839a816b) (w 0xe0c15185e7062a 0x1af20c0c0c906f2 0x1aec18e81810f72 0x8c065829d003e)) (q (w 0xc3c1bc851d026e 0x115c08d4023816a 0x2d40b0411b816a 0x1b4a075c02301d6) (w 0x3ac00c865504b6 0x11841ee40eb8046 0x8aa09bc023016a 0x16742ab87d70336))))) (q (q (q (q (w 0x108432280570bba 0x194c10684e7019a 0xe3c40a86490ca2 0x116c32b40578756) (w 0x195400c813700ae 0x8c0758625102a 0x4c05a830f017a 0x32c3294023802a)) (q (w 0x17f4063811b08ae 0xb2c271821b0bb2 0x2004334405786f2 0x15c36786510e4a) (w 0x205449484c90f3e 0x97411b8773094e 0x4c18780b50046 0x17d2009c38f002a))) (q (q (w 0x8340c9867304f2 0x1b0c39b8747033e 0xeac3c384250d5e 0xf240fa86ff1286) (w 0x9c435140158796 0x1b6c0ab85270356 0x18640d9402384b6 0x1d1c10280230ce6)) (q (w 0x1b0c36d872f09ce 0x96c28284c90d5e 0x1bfc238872e8047 0x5432c802300af) (w 0xf1c1e583c90e46 0x9c428340158026 0xa242cb87a10452 0x2d61e589488047)))) (q (q (q (w 0x6a05ec5370ae9 0x54c44885e5065e 0x1e1c27582a68037 0x32e28c8094818f) (w 0xf2c02e80c71125 0xf242158013002a 0x1942063c013002a 0xa22066c64d01a2)) (q (w 0x4bc00d40d18f12 0xa7410680228037 0x1e1c12884e7017a 0x4c00a83cb1126) (w 0x75a011c01500ba 0x54063802308e2 0x239c28c84508047 0x9c40ab80a50a4e))) (q (q (w 0x1e843a882290cc6 0x232c37b82890b2e 0x1bd4273820d053a 0x8c35286b50d8e) (w 0x189406380cd04b6 0x4c1e583c9002a 0x180c2bd8070802b 0x4c1e587d88047)) (q (w 0x189442c8932817b 0x2f41e485b904be 0x16e200ac013002a 0xf2405e82610efa) (w 0x1932009c0150026 0x1e4c2dc40158efa 0x132426a8254817b 0x4e00987b4818f)))))) (q (q (q (q (q (w 0x6ba075c1ef0891 0x15642b0411b88ba 0x4de43486da825f 0x13cc2d584c30b29) (w 0x71436a41618192 0x66e42a86508303 0x8f428d81e3022d 0x1e7c146812b0a52)) (q (w 0x61c0a980e6822f 0x8ec3fe81050202 0x96c28484cf004e 0x14dc337402784be) (w 0x4164a4808901cf 0x20408b83ab004e 0xeac08b80270612 0x431280130102))) (q (q (w 0x61e26485048257 0x8f429484310f3e 0x117c43141a1851a 0x41418441b38326) (w 0x400980810342 0x96c10941058256 0x1d540d680fe8343 0x6bc341857702a6)) (q (w 0x1d1c0c982050296 0xe3c35780570e6e 0x219a0a5c45506f2 0x2dc07f81530a6e) (w 0x3fc0d9825081ff 0x224c14e808106f2 0x5b40d0814b0856 0x216430a84cf0476)))) (q (q (q (w 0x97c12d85090a1a 0x2040958425020a 0x600086250026 0x13ac3268787054d) (w 0x196432386510c92 0x4162ef857281ff 0x6c095c0cb0819 0x29420b840f0d8e)) (q (w 0x14dc39d401b82ae 0x1794065819f0297 0x32e0ab80a50756 0x64c02c80cf0491) (w 0x214049820d0622 0x1bd435a86f708b2 0xf2c06586ff0df2 0x4aa02cc3930792))) (q (q (w 0x6c02c86a5032e 0x105c052810512a2 0x3fc12d83ab02ae 0x198200dc3cb0792) (w 0x1ad202cc6b10122 0x1b0a065c6630122 0x24433540cf852a 0x24433441058d7a)) (q (w 0x145c35f412b8d76 0x96c02c84f30a6e 0xf240658787020a 0x24434f40598256) (w 0x6c06780590cba 0xf2c312801301fe 0x196200dc0010792 0xeac00d8027016a))))) (q (q (q (q (w 0x41e586250102 0x1094066401b8026 0x1661288736804f 0x1a343fd81450c25) (w 0x6ac43086410d06 0xf6409340b584b6 0x14dc21d873b0056 0x165c3d0822702da)) (q (w 0x64c02e820d0fae 0x4dc02c8193016a 0x105c05288cb04b6 0x132c07c837508e2) (w 0x9c40ab85e5088a 0x225445584c90a4e 0x39a013c5b9004e 0x9c067805d0122))) (q (q (w 0xe4c1e483cb0102 0x4312801b0026 0x21642158056804f 0x9c3ec825f0a1a) (w 0xf2c1e4801b084a 0x25a000c7b50002 0x11541af88f100ba 0x4009808f003e)) (q (w 0x6e00981190cb2 0x6c1e581190cb1 0x6e000805f0026 0xfc47c88150029) (w 0x6c12e877d0026 0x22433540158002 0x32432a401f8ca6 0x66c22b83610032)))) (q (q (q (w 0x8ec41c816d003e 0xd7c26484cf0f3e 0x4c04088150ee6 0x24a43be838f046e) (w 0x54000801b04ba 0xb2c44286048027 0x1cc4393826d09c6 0x4c22a801908fa)) (q (w 0x1df411b8929002a 0x400d825d071e 0x4c1e480bc8027 0x21dc3da80010036) (w 0x1e842fd839c8003 0xedc077401382ea 0x660098578802b 0xb41d4401b836a))) (q (q (w 0x9e04e88ec803f 0xae172801f1045 0xfe13a827d0a95 0x98a02ec4e50d65) (w 0x4415e405f88de 0xb941718339001a 0x2d64658686812f 0x149c291821d1041)) (q (w 0x1a4a05ec0c704aa 0x134c17440c7896a 0x11a420d809511ea 0x14143c380a701f6) (w 0x25627a80b5060a 0x2d60da87c10449 0xe82010c6030041 0x12d411440cb870e))))))) (q (q (q (q (q (q (w 0x1e843aa83b30ece 0x33607785630ac2 0x32a067c60f0925 0x209207fc505085e) (w 0x33606680ef097a 0x3416080b3074d 0x25c19c80110012 0x222c1d04105892a)) (q (w 0x17208cc5231152 0x18042be8557002e 0x11640ba81b70a5e 0x5e0c9820d09ca) (w 0x9e404384d101e9 0x13242668118810f 0x92426080ea824f 0x146439d40eb8b2a))) (q (q (w 0x58426280ea8257 0x51626983a081d7 0xba20b0c8c30449 0x32407541979152) (w 0x1a42075c19305e2 0x1f34348412b8256 0x5441bf86948337 0x2ca0a8c38303d6)) (q (w 0xc34294419f80ea 0x6ae1b884128343 0x5120d6c4d3032d 0x6be29485271116) (w 0x1f620d9c2310162 0x14141d58479012a 0x2562508625024e 0x6de31b863d0a25)))) (q (q (q (w 0x716437862f0369 0x104c20d81550819 0x65c28c833111ea 0x9438841198232) (w 0x1ca40598209000a 0xcc420d815502b2 0x1a4401a81e5069a 0x134c1c485270a46)) (q (w 0x712012c6870232 0x22540ba80130af2 0x204012838101d2 0xeac04a80e90d0e) (w 0x6cc34340258c4a 0x962508305004a 0x1cac04ac5370e5d 0x6b2012c0250233))) (q (q (w 0x1b6a0d6c03511ea 0x14dc39b41c58a6e 0x542c982f103d7 0x4dc06485b9079a) (w 0x106c1f6813d0fb2 0x1a1c04081ad0826 0x9414c826108de 0xc141d581270a0a)) (q (w 0xe8a00ac4a10c4a 0x81430c40258ed6 0x7be3a386730d06 0x1a0417880c70771) (w 0x7bc29b829d0e66 0x2a429b856a818f 0x25c2028895018e 0x16e4293843704e2))))) (q (q (q (q (w 0x141426484cb026e 0x28c05380810002 0x294465825b12a2 0xc1407d841707da) (w 0x28e31284a1004a 0x29e28c80ff0a45 0x29c054c14b0eb5 0x29447a80a30a06)) (q (w 0x9418280fb0836 0x28e2508625002a 0x29e28c88750195 0x14a4293842f0289) (w 0x25c08288f2818f 0x3419c82c08197 0x9c41384d300c2 0x9e04b80cb0742))) (q (q (w 0x32e34085370d05 0x30c1d880cd0d11 0x3d42b087550196 0x16e444a83cd00aa) (w 0x3361f6840b0fb2 0x16f418d82f100b1 0xf3402a80f50aca 0xd943ec85b9112a)) (q (w 0x29409e80cd0826 0x29c0638271004e 0x28c13184f90a0a 0x9404088cb060a) (w 0x28e2508625002a 0x31e29380c7030d 0x1fe14d807f02f5 0x32c2058405012d)))) (q (q (q (w 0x82a03fc3ed00fe 0x1140d381bd00da 0x1ca405980f30016 0x104c09e812506ca) (w 0x3241e6807f082e 0x10d43ec81370b72 0xac14383a1058a 0x132426584cd0a46)) (q (w 0x11cc4a788150a0a 0x20406382310146 0xc1400a88cb004a 0x1bda00ac4a10c4a) (w 0x9602d86fb08ba 0x1ab4352845b0d55 0x4ec0ae4045804a 0x1ecc013836f06b6))) (q (q (w 0x2cc07e807700ea 0x1fc20b8413024a 0x1f6409b85b9079a 0xe840408045102a) (w 0xac14383a310a2 0x133427c81270a4e 0x1ee428284c90996 0x1894182801508aa)) (q (w 0xb6434840158942 0x512013c4c9099a 0x179420d8691064a 0x1664027884a8057) (w 0x140f082de808b 0x87c09283310166 0x16e0b585270d22 0x1b60d282ad0179)))))) (q (q (q (q (w 0x1b40e087290341 0x2c03a801103a6 0x6da036c6870166 0x20d41078211009e) (w 0x15e40f6813901da 0x107427281750ac6 0x4641c080590026 0x734065886f0186)) (q (w 0x53c294848b061a 0xb14036812502b2 0x146416c83a11152 0x104402d84d30a36) (w 0x98c09e80810756 0x3ec3c387d9112a 0x1a1c18285050056 0x128400a8625004e))) (q (q (w 0x66c29b812a80b7 0x5402d88f70356 0x1bc0ae405b8c4a 0xaf400681d306c6) (w 0x70c0ee81e70826 0xe841868325064e 0x149c269851905b2 0x27c11880b10a52)) (q (w 0xac07d805b114e 0x9c34383050a0a 0x11542508625002a 0x5425080270a0a) (w 0x11dc01385048057 0x9e00a84a10056 0x9c45084cd1155 0x1c1a00ac4a1002a)))) (q (q (q (w 0x13cc07540278a6a 0x14dc381402b879a 0x4036c70700b7 0x14dc3834015802a) (w 0xae22f802a80ef 0x196201fc549007d 0x134167407f8ad6 0x28e1038880809b)) (q (w 0x5e39b80170e5d 0xb2c0f684c505c1 0x1ce2058c17508ca 0x1f141cc40bd8a6e) (w 0x2f605e873e8187 0x1f413781230229 0x31e293807d8266 0xc8401a84390d31))) (q (q (w 0xcd41bb40cd81ba 0x228401a40eb8666 0xa42075c51901d6 0x132c2938445019a) (w 0x44408988ff077e 0x146419984b3018e 0x3362098417029e 0x1c14075c38701d5)) (q (w 0x1c54066837681fb 0xccc19a80fd0002 0x33620b81550826 0x13dc11685370e25) (w 0xddc07fc0351156 0x5428c8333066a 0x105c0aa8413019a 0x19b)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979255381),(1,1769950938648330244),(4,119860593524869),(6,119860593524871),(8,119860593524883),(9,126039851215756278637076500),(10,2072663),(11,69521646910651719469146153),(12,89772076627317403395891220),(13,5131707151779376492692357985239048),(15,117111143047301),(16,1022569606016082725675769102377),(17,8621046651157975999391358970568708),(18,126457259827241),(19,14228070484),(20,125355601207437),(21,3800421132487614603289),(26,139104999997649),(28,32702415028987521927355516847590045967915260461060),(31,262463237855234218179547938820),(34,93997819614000074572636177),(35,13134545706772720951337),(36,812120101089538250969568321543),(38,812120101569158100485778120709),(43,1121524408776425544),(44,1884262),(45,14228119636),(46,11363649242107862130708),(47,75264229494182245739954328),(48,139105000005837),(50,539803820480350808250998997125),(51,837769598330101906),(54,1736788),(56,7261835529744121302002566739337220),(57,126033542186047456325828627),(59,14228004948),(62,103914654621847),(63,671105619348324376),(67,26598323548540835773751304),(74,15301746788),(75,1031444175731146949),(81,89464680084040120937947153),(82,15101190304),(83,1139538814199095509),(84,14631420108),(88,250093509865237177021342490644),(90,257509664014224383754369138696),(92,8052809885671217246535492279984153),(93,14647012062339038109700),(94,107),(95,8412697195593711812805),(97,6896781871368011104488712401494036),(99,1139548155484004503),(101,1294366),(102,9335065933273680306296),(103,14610379814311725465644),(104,11400551742402673942569),(105,136904700837988),(106,9076811512392851906713),(109,693273021577906737622934560788),(110,1013428127148531847),(114,963857191877664901),(115,10470023196),(117,1139531116543877264),(121,2109588500407897874208609993408520),(124,123709018054809),(126,76473708662089082261667924),(127,9335178538107100799062),(129,10330573038178409807889),(134,2548009),(139,76472970819332340091953300),(141,89464680079540369936924708),(144,837758051981418645),(151,10367601624420723245078),(154,68010268423848631332905102),(155,1490998),(156,2353026940507877404979661744947236),(166,32039670540121858879045636),(168,17979715912355764201961123476976003599418238700724046560018436),(175,1139536611484385437),(176,1607818055877165076),(177,1387155418165714973),(179,136905707921561),(180,9076626847213997441172),(181,15436906723),(192,15033876534),(194,810742502202318980),(196,1026919682362613892),(203,1026937827123364040),(204,123709018071197),(207,6641530511650326749316),(209,609136625549358428175966994566),(213,123709957972169),(214,1139536064346202312),(215,9335079439123485261956),(217,76472970765299591065018517),(223,307041168527758110209454997532),(226,12214738998),(229,42041541452770861791971978035911262340),(231,626465669999464003016945041462),(232,139101979844796),(234,307042983687519092713074475045),(235,15301861476),(245,15435964518),(246,257522057164172478927826354196),(254,981897982156128310),(256,1783483730783207455),(268,13208332683068297371689),(269,102762421305909871135760404),(272,1035941177416278150),(274,1387141674136010772),(278,136905774579798),(286,1139514071965794452),(289,1396149973036613654),(291,42041541452770861791971978035911262343),(293,97),(296,15436079206),(301,16711606425),(307,11437512783995016241190),(319,11363577188362718978073),(320,108202698242201285109932073),(321,851279847053607069),(324,11437445230550093045801),(325,257518126310462717474587705361),(330,702630816807034901),(332,16711606441),(340,860288145685758111),(346,107598235323386772274356229),(348,102763306808175503287689289),(349,1121518367436087446),(350,887298196832829572),(351,896305396087570564),(353,107599010140684363212816420),(356,19275996696640531701773554442796867654),(358,35666558688424741988196377),(363,12027664488512367419398),(364,117112082899145),(381,15053002578593220976646),(386,139104932765880),(388,702645113209921557),(389,16040706222),(411,986377388634980484),(412,119860593524899),(424,108203214755541699263078479),(425,11363649242107258052628),(426,14295670931),(435,136899466231862),(448,1474612),(454,9187514494832574906515),(459,12544200349672429617172),(470,1121496369619075126),(479,122060220711062),(482,1013428127551529110),(490,8456118313),(522,1013424279260496031),(529,623991905946996016830192525476),(542,1130533264211607716),(546,139104999801005),(550,75264709141079201391853767),(577,1013429776953188487),(578,16040648878),(579,8523224525002509770911),(580,71335183677961894102401192),(589,16712007895),(590,1049447026616762533),(592,248),(593,314470321470415540720478142508),(596,2064511),(598,2150128559605231334346751075393563),(600,881448370989392170525762658372),(601,1139534415481462938),(619,70126147096801536703266948),(630,38386641647440321484890120),(638,968391031162069127),(648,419247152002633912475140212974033521770502),(649,2150190453584585897409895756611588),(650,16712007863),(651,314472437090649410864499040297),(655,881451091183166767883663155268),(663,107598678076772488547999780),(675,1787965337157812228),(678,1783483730447679532),(679,107598678076773038304157764),(680,10957888426480662511636),(682,3514653),(683,3547445),(686,11806195463339580317713),(687,419247152002633912475140212974032112369668),(691,3514649),(692,3547417),(693,689132665060360244),(694,3383583),(695,3514655),(696,14499618272979467206722),(701,3481897),(702,3547433),(706,886400735277397600362601693191),(707,14430150804),(710,18740564052032768300023828),(719,886400735277397602011667947561),(722,15348087403687419478024),(726,8412679160296561352741),(727,1112492474403037348),(728,119688268305299409180672066),(731,107599010100150317097787465),(732,1638472),(734,3481929),(735,3514697),(738,80273342496894),(739,14610298737421724516418),(740,80273342496880),(741,136905774579814),(742,981902380337037398),(743,2271892347914856037619194541916176),(749,3514709),(754,123708817088672),(762,34155880916661281571020838),(765,3416421),(766,3481957),(769,3383655),(771,3481959),(773,217896187293743957622208512008),(774,1835134),(781,126039851215756279643807785),(785,1835135),(786,224),(815,810733705034899477),(835,139103523479700),(837,1026930674659663941),(838,12214329375),(845,136903627546777),(866,16980476083),(875,16912466033),(878,227807566732794247322431291400),(880,126033763704625420093005844),(884,10367592619970448998420),(916,103915929854108),(918,2064510),(922,252),(925,119860593524848),(928,2150190453584401461496005454520324),(936,1387155418031472669),(938,3383639),(939,17281749012675380203244990994883747848),(940,3383607),(941,119860593524862),(944,123709487841439),(946,99135643833552435346219033),(948,16846069908),(952,10330559503190271901704),(956,8560235105639050707028),(958,136902688047273),(963,16711999689),(965,7221379649562506678158902086107156),(966,3416405),(967,609136020496080754009288392838),(968,117111478493317),(970,14430150852),(971,16711868600),(975,139104999612573),(976,3416373),(983,1013398437112971292),(984,16980082797),(986,2031736),(988,16712007911),(989,1121498015665127448),(991,812119194395110487953636663321),(993,107598678076773038438522948),(996,11363716799950899028004),(997,1121496924677243028),(1002,93695551328666361425813529),(1004,1245208),(1007,10920981453922841731110),(1009,9335160511064878760114),(1011,10920981455571303841800),(1014,102762421323925919114084425),(1015,8412616117598292582454),(1017,1139510222064353317),(1019,2150158272886700134584116373004294),(1020,13171443665532405186568),(1022,828761849185280148),(1025,2695449),(1026,1108009218089869510),(1027,125),(1030,2292130184724220264900957787332628),(1031,2793753),(1032,10957762314144546209800),(1035,15975263202941212065817),(1037,84628054247701536751951879),(1038,89464347903039054343880729),(1044,11437512780696078565407),(1045,1108007568553975958),(1047,12214837302),(1049,89464679944432381115809817),(1050,89464348029139843910148101),(1051,1022571721747150195846537592854),(1052,6715317487940734992405),(1054,12819210398),(1056,9076811512392852299974),(1057,118210789040275),(1059,1121522215726686392),(1065,123709756727456),(1070,1013430327111630998),(1078,16980566204),(1079,9664077865),(1083,121),(1084,65894390187793823386845316),(1085,968389382095954055),(1087,15975276702193544249352),(1091,2109588490735310590562870363340808),(1092,16711606453),(1093,1067478469435760772),(1094,1396146123605008409),(1095,1013431975842226336),(1098,1376296),(1099,68915560935102388437680260),(1101,1108003720128938134),(1104,125908377288905),(1105,812122821762932697843544301585),(1108,14295908485),(1115,117111478526085),(1117,1040449725517054102),(1118,7932955736241568268438),(1119,67),(1120,1013431975841890449),(1122,1108003719927685270),(1123,89464347903039054343864345),(1125,16711999717),(1126,15089819494548301324294),(1127,1108007568553951367),(1129,1121518367436087431),(1131,123709957595293),(1134,139104932765844),(1135,118211795853513),(1136,118211795460249),(1137,138003609215111),(1138,1139548155484020891),(1139,1139534414541717664),(1141,125908377215124),(1147,123709957988553),(1149,125908511531209),(1151,1108007568822427798),(1152,16711614569),(1154,7342691439533838475398),(1156,1139548157497426082),(1157,84628054184646193696636945),(1158,611612505554079163135789801636),(1160,257522055762161382530610438152),(1161,14430150789),(1162,126033652970117782307250201),(1163,107598678058758090038738980),(1164,11363649245956354228265),(1170,119989023840511190087385094),(1172,136904701313193),(1175,810731503327289365),(1183,1112516666678870180),(1185,136899466346550),(1186,136899466240054),(1188,10201587736),(1190,10470006812),(1194,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753180,get4 s2753180 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753180 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xcda082c53d0e25 0x23fc49f81650306 0x3741df831f0642 0x33400a8035020a) (w 0xa4409981110826 0x79420b814f0226 0xddc28c85270a46 0x105c0aa8333066a)) (q (w 0x12cc08241118826 0x33400a81110227 0x149c0918112819b 0xdd40ae80010a32) (w 0x44606684170826 0x402089c1c90229 0x10ec0908291045e 0x149c01a844504de))) (q (q (w 0x132c18f83210646 0x12cc06383c1077e 0x33428c83330716 0x40620b81570826) (w 0x4460008111020a 0x104c1ba815d082d 0xefc00582208233 0x149c137807d022a)) (q (w 0x105c47284b280fb 0x408241158a32 0x13ec06388fe820b 0x414259807d80fa) (w 0xcd4088837702b2 0x105c20985190666 0xcd403e40c7819a 0x12cc06684170a32)))) (q (q (q (w 0x14dc38c407d822a 0x403e81058e26 0x149c091815c8223 0xdd407f87150966) (w 0x104c20b85190222 0x4460638001019a 0x146407f81010e29 0x44406380010826)) (q (w 0xcd4088815b06ee 0x31e20984170666 0x48207fc0150e01 0xe1c1d183db04de) (w 0x1f429380ff0a32 0x31c06684170a32 0x5743bc829080fb 0x149c1ba80fd08e2))) (q (q (w 0x14641998445006a 0xf6c1378123004e 0xdd407580cd082e 0x149c209807d018e) (w 0xe2c07f40278a32 0x1f41ba80eb004e 0x18ca013c0c70826 0x44a03ec1490286)) (q (w 0x10c12a40c7801e 0x33617f83bc8087 0xe1448980b30745 0x3f616587c281d7) (w 0x153a066c4070199 0x17ec294839b0916 0x101c44740ff8f1a 0xd5c00682208203))))) (q (q (q (q (w 0x44e20388c08223 0x113a013c403004d 0x45627a842108d2 0x48605884c10435) (w 0x126a091c5370d2d 0x48c34e412788e2 0xd4417783168247 0x21604289248257)) (q (w 0x482099c3570441 0x8c2c74121811e 0x482011c20d0b12 0x4940d7412187a2) (w 0x1a1c0d680b30836 0x63c3d085108277 0x242a0a2c56302de 0x1ec4213414b8292))) (q (q (w 0x59629b85c4829f 0x13bc3aa860302a1 0x36c407821a82a3 0x233a06dc3c906f2) (w 0x100c467417b880e 0x1cec00481648307 0x61e1b884830022 0x66e1b783730eb5)) (q (w 0x6861d184cd0a11 0x1b0c383856b04be 0x68612e81a0834b 0x1340a884af0591) (w 0x17e42ff88370b7e 0x1d2c26f848d0852 0xf34064874710da 0x1bfc38c86db05e2)))) (q (q (q (w 0x1df43cb82990a12 0x8d42e280331202 0x1cdc20e81a1013e 0x5b4375873f1252) (w 0x5fc397817d04ba 0x69432c86c30e0e 0x13d4284404d8e92 0x133424e83a4813f)) (q (w 0x8bc11a85090a1a 0x6d20a8c74903be 0x66c20a417d9022 0x4a4014810f012e) (w 0x190405783a9025a 0x50c0a486730d06 0x4e2014c13d028e 0x137c2468129883a))) (q (q (w 0xac3a38057040a 0x1c642e586db0326 0x11543cb85091112 0x4a2096c3050e96) (w 0xf340be41298326 0x4b4357413980aa 0x3241ea8138825b 0x5b41d183850e32)) (q (w 0x1234094413988aa 0x2374102874b09be 0x15c3c387370e8e 0x8cc36d81390dfe) (w 0x5b422a812d04ae 0xe8a014c0290d5e 0x14341198505099a 0x172a014c6590052)))))) (q (q (q (q (q (w 0x1c8a094c22d0056 0x1340a8824b0052 0x1c1c3a486c3034a 0x62401883a88053) (w 0x1c64015873708d2 0x88c28283a3070a 0x1542026c6af0252 0x64c3a581b109c2)) (q (w 0x10c40ef87370a52 0xb40c4818508d2 0x141402684550102 0x88c0b6820d0252) (w 0x2d2026c6af00aa 0x1d2c3a3827b040a 0x13e4282852908aa 0xb40c281e303be))) (q (q (w 0x1abc111816d0102 0xc421981888253 0x21e0a38086825b 0x4a4282812d0751) (w 0x15402686db09f2 0x622026c6af0446 0x4a61d488eb0062 0x11c416e84d71141)) (q (w 0x1bfc094802d0312 0x1d241118659009a 0x7e018801e805b 0xc613d85290e95) (w 0x13843a587690a49 0x5b411287c90102 0x6140f181df0062 0x81408d40318446)))) (q (q (q (w 0x163c2bd8747009b 0x232c39b81930062 0x88c0c486af02da 0x1d240168943003e) (w 0xb600a872c803f 0x46e3cb80318e32 0x46c0dd849b0061 0x1c1c014801f0e92)) (q (w 0x100c04b83a0803f 0x7a014c385080e 0xc0c420401f90ee 0x10740f6403189f6) (w 0xe3409d411b82ea 0x994131849b08de 0x6e403141299226 0x2c035806f04aa))) (q (q (w 0x1ca40ae81db107a 0x146c092829101d6 0x148c29486c50836 0xcc4489888b0746) (w 0x1e540cb834b068a 0x4a427f83c10812 0x13040a74063870a 0x17ec48a839b04e2)) (q (w 0x23fa035c4e70f1a 0x113408a406f8806 0x1d2a075c4210b96 0xbfc0044115860a) (w 0xd5c1df412590f2 0x101c052841301ee 0x19619980648253 0x67a002c0050165))))) (q (q (q (q (w 0x18c46e813b013a 0x3ca031c7971226 0x20aa079c3690282 0x4ba096c4ff01be) (w 0x131440d80c50322 0xf5c26d40c58976 0x1e603a80790782 0x4be27b83850779)) (q (w 0xafa09cc3071175 0x4bc46982bb00ea 0x160058004825f 0x4ee1d0890507b5) (w 0xe14454812f0b0d 0x1c05080648283 0x5942e4406582ae 0x53e1c587e28143))) (q (q (w 0x43e08784050269 0x4d635387e70e25 0x2820a8c1430cb5 0x3aa04dc09b0156) (w 0x4b2055c43f08d2 0xe2c0c140eb8812 0x3f627180fc825b 0x46a038c20d00e1)) (q (w 0x80c145411b88b2 0x596278851682bb 0x3ca0c1c3cd0ead 0x23c035405180a2) (w 0x13741e7850080d7 0x62612e892881e7 0x238c1de83710441 0x134c26483310826)))) (q (q (q (w 0x6860b383808323 0x1d820d2c4090281 0x3ec20d415382a6 0x20cc0868242834f) (w 0x1740458070821b 0x181c2bd85970f42 0x130c40b40718b32 0x5d409080b10bba)) (q (w 0x1e2a045c3d1011e 0x231c2bc878d0bf6 0xe02058c3d108ca 0xb4c01141219112) (w 0x6be29987188047 0xd3c0d8c2b50299 0x1d943df84c1018a 0x1e342fd85bd0436))) (q (q (w 0x1b742b1856507ce 0xb2c232814701ea 0xf942e740c580aa 0x86c260851e836f) (w 0xf7c0db41b9872e 0x62c3fc8916836f 0xaa4243824f0e1a 0x1ff40b6828301ca)) (q (w 0x1f2c0b48239112e 0x1a3c12b821709f2 0x1732072c4250352 0x1a408780a511ce) (w 0x19ec14681170136 0x50c05b863b0cca 0x3c40a5813d028e 0x1541e881a901ea))))))) (q (q (q (q (q (q (w 0x22c35b824b0e12 0x6bc38b8569084a 0x22408b866480d3 0x6bc38b80690102) (w 0x1adc12587090352 0x1c22034c4250116 0x1adc332824b022e 0x6a4040808f0112)) (q (w 0xcf40a640a5884a 0x86c1cb8177069e 0x177405887650f7e 0xcc03482050b82) (w 0x1adc08b87130136 0x10940d4870f0116 0x1c5c05283d10596 0x3cc44487148137))) (q (q (w 0x1884365821b0976 0x199403480c50bba 0x29412587090136 0xf44232870f0e2e) (w 0x6e204dc08b0d6e 0x138c03485dd0c02 0x26c1e882cb08ca 0x13042db81b0814b)) (q (w 0x16c43f640b188ca 0xd3c01d80b10a8e 0x177430087650f7e 0x20c04680690b82) (w 0xf44165870f0dbe 0x16dc3fb403b8136 0xbea058c41d05ea 0x13043f640f1919a)))) (q (q (q (w 0x4d2087c5b707ca 0x1b2c12485990af6 0x12e4079871501ca 0x3a427181a90986) (w 0x20404586b700aa 0x188404486650076 0xae405880f1007a 0x119404d86010bba)) (q (w 0x1b7c3b2834f0e1e 0x29403485c10f7e 0x221a072c2cb07a2 0x12341b581490406) (w 0x15c42e880e5084e 0x2c4078803d021e 0x1d943df82b9069e 0x92c2e085dd0c02))) (q (q (w 0x26c052803b00d2 0x1c3c36f83d100aa 0xee165846509c6 0x111a01ec0b90401) (w 0x492034c49f031e 0x22432b409b8672 0x13d40b340a58cde 0xee01d87008163)) (q (w 0x396096817b0019 0x282078c385032d 0xe141d189130132 0x174011811a81e7) (w 0x2740504023841a 0x23c011405d815a 0x8340388288815b 0x210c0378124821f))))) (q (q (q (q (w 0x53a06cc4ff01b2 0x9cc13f406780ce 0x49629d86d88237 0x74209ac46f0f71) (w 0x237407887950462 0x1e1c00a82630d96 0x1b6407488cb026a 0x5436c40f1905e)) (q (w 0x3ca0a5c6d50a76 0x3ca0a6c3850272 0x52c365814d01ae 0x106a078c0f10c96) (w 0x44c0fe80f386e6 0x186c2bc414b82b6 0x52c31a8053036a 0x1fbc0c08175004e))) (q (q (w 0x118c21f846d075a 0x1b6410280f10d92 0x4d435086d50a76 0x232c36780e90f76) (w 0x1fcc41c414b8f72 0x15f408188c70102 0x228c36c85c10ad2 0xe041e884630a76)) (q (w 0x536102864b0116 0xe6c3b284c10961 0x15943c685fb0b7a 0x20e40a380f50ac6) (w 0x138c23181170cc2 0x22c1c083d100aa 0x45e35086cf0c96 0x138c07a80ff0ac5)))) (q (q (q (w 0x4f408981ce81ff 0x45c040823101fe 0xf4402a8463004e 0x22c0a686350702) (w 0x49436786a10c96 0x1fbc12586cd0d96 0x232c36a81350d8e 0x1b2c0a580f10d92)) (q (w 0x88c13141178f0e 0x52e29d8954824b 0x1b2408b814d8002 0xe02078c6d501e2) (w 0x3c404f41178d36 0x53e20488d681e3 0x1dc04a808b0b71 0x22243ec8381112a))) (q (q (w 0x3c412d81351196 0x96c03140778f0e 0x231a04ac8890f0e 0x1bc400982050af2) (w 0x1a9c385864f0b5a 0x11540408381012a 0x141446e80151112 0x255412d878700ee)) (q (w 0x3c446584f50a76 0x2543814077826a 0x195c37d87130116 0x1cac12d8787002a) (w 0x25635687350702 0x27a0b3c5330e8d 0x232c03b809504ae 0x52a03bc0f1026a)))))) (q (q (q (q (q (w 0x1dc3124095802a 0x1bfc045865880ef 0x1482045c6af0e5e 0x16dc24884bf0562) (w 0x23340db85d306d6 0x1efc3b2804905da 0x176c2de85fd0c52 0x11941e884e30bb2)) (q (w 0x439a40498292 0x9ec48c409f8e32 0x17f4161874681e3 0x5d407882cb0b1e) (w 0x1dc10686ff08ca 0x1c03340d381a6 0x122424a81cb0eb6 0x10840e081c7094a))) (q (q (w 0x68c1988246800f 0x1c21084850616 0x90427a84690156 0x1e04f838f00ee) (w 0x190413880531221 0x3e43ad819b11ce 0x9c23281570252 0x66c20d40678f2e)) (q (w 0x2444029864102b6 0x9c033867304f2 0x1d1c102853f0e46 0x1c397808b08ca) (w 0x27c0d480d30e96 0x1e03b82230dfe 0x1e00381350d5d 0x1cfc18480c50ce5)))) (q (q (q (w 0x142029c3d101d2 0x56406586410182 0x1d6c47383470332 0xa3429484d30062) (w 0x1cbc34580530f3e 0xf4439680271196 0x624357846700ee 0x1c1c0809f0e8e)) (q (w 0x2c432c40518dfe 0x1834003838100a2 0x237439640078f0e 0x14e003870700a3) (w 0x20d41598107007d 0x15b42bd85a70262 0x15842b28567031a 0xa6c39780ed021a))) (q (q (w 0xfb43418097016e 0x694018812d0272 0x51c01687190282 0x171433980550066) (w 0xe7c01780af00fe 0x119c10280530102 0x88c0c483550d5e 0x1a7403b88bf09ea)) (q (w 0x1d1c3c386ff0e7e 0xbe00387070c1a 0x1d2c18281a700c5 0x25c05f83450a76) (w 0x1a740a080310806 0xbc30687470f0e 0xbe0038707073e 0xbc38c80150dad))))) (q (q (q (q (w 0x1c38380510e8e 0xb43ca8718805f 0x1e003802f0e0e 0x6cc131402d8a66) (w 0x1e1c46e83051196 0x1a017c0770482 0x104a019c077053a 0xd61e084d3006a)) (q (w 0xd601a80f7082d 0x9c413c87af11cd 0x56c43782b2807f 0x157431f4051827a) (w 0x14420d837310de 0xfc48c87a10b46 0x101c204873b0d02 0x1c4c3958027006a))) (q (q (w 0x142444a80150a6e 0x13d40d0820d1196 0x106a01ac00700ee 0xb44aa403f835a) (w 0x18940198135006a 0x3ec01f402d8fb2 0x54254403391ba 0x3a401784a8806b)) (q (w 0x1c1c08189005a 0xfe04480c4805f 0x21fa028c623000d 0x16c43f685dd0092) (w 0x60c17682f30a8e 0x36c165808d0106 0xde40a687390e56 0x115445f800112aa)))) (q (q (q (w 0x324028840f08d2 0xb41e6805500ee 0x12404a87028093 0x5343774049805e) (w 0xbc3c380490df6 0xee01d870a8093 0x2040be816d0479 0x1a0407f886f0182)) (q (w 0xd1c0cc813d02b2 0x134c018873b11ce 0x9c146879f0a52 0x3ca029c02d00ee) (w 0x44c054406782b2 0x19e0ac806710a6 0xfc33780530e69 0x15416585370e72))) (q (q (w 0xb41e88077000e 0xb42dc803b03ae 0x1154003805b000e 0xbc3c3804908d2) (w 0x62444a80510702 0x1bf2003c7b90702 0x17c284402f8a66 0x1dc12084f50f72)) (q (w 0x1c111802d01d2 0xb612e8380800f 0x13dc00ac0150209 0x1cd42dc84770a0a) (w 0x6ac47b80a88077 0x1260c9804c807f 0x7b2026c4f71009 0x1e52028c2d302f2)))))))) (q (q (q (q (q (q (q (w 0x97c1c04053812e 0x1de11d838080bf 0x2ca041c2570701 0x5fc1c0408b8446) (w 0x2561118184811b 0xe0204fc3550701 0x88c32f40ab8b5e 0x2c6111892e815f)) (q (w 0x67a059c90d0701 0x88c03140bf8446 0x16111800480c7 0x61a062c0210aed) (w 0xb6406c40c986da 0x462065c385001e 0x22dc3c880090806 0xe1427f80cd01d6))) (q (q (w 0xe1443d80a111be 0x4ec00840098196 0x22c1e283bf001e 0xe1426488a9017e) (w 0x26c1e1400f91be 0x33407280e300de 0xce420183da80df 0x38c15e83c5018e)) (q (w 0x3204dc06f0992 0x3618083c510ba 0x26c00683bb0231 0xe1403788a90742) (w 0x23fa004c8df0012 0xf140088403001e 0x237c005809f00ea 0xe1445480a08017)))) (q (q (q (w 0x26005800901ba 0xe8415e80d70019 0xe143c880990246 0x13dc250400b91be) (w 0x3407280a0801b 0x2c00488b7013a 0xe141d188df070a 0x91426182808013)) (q (w 0x44aa400b8c06 0x3e2678076801b 0x30a008c6e901dd 0x1be27387a10f1a) (w 0x3e02f800f0341 0x5cc26180690abd 0x17e112822902de 0x40a020c0410085))) (q (q (w 0x4b41104043811e 0x442026c4f7009a 0x134c1de84130322 0x1de299800c80eb) (w 0x13600383350099 0x9c08085e50eb5 0x1a9405686f68133 0xee00386ef0076)) (q (w 0x1324203803100e9 0xaac45e403189a6 0x161204dc0e1033a 0x8440b9805f0a26) (w 0x89425e84c3041e 0x3f202fc45f0452 0x438c409d88ae 0x23444a40018e0e))))) (q (q (q (q (w 0x51c09f8644811b 0x27c0a88642813f 0x1a622e8068813f 0x14203cc07b00f1) (w 0xf4402140518126 0xce01983048087 0x1d2031c00900c5 0x98444a40758992)) (q (w 0x2252049c50d00f7 0x11dc44a40a188e6 0x30e23a8894815b 0x2252063c2591129) (w 0x6a404a402d805a 0x32e0d48478812b 0x1aa066c1a90249 0x32c03d406b87a2))) (q (q (w 0x34e00385090a0a 0x226a06bc01512a9 0x14dc39140d98f1e 0x24e056809281b7) (w 0x1c8206cc38501b1 0x5cc05a40db81b6 0x4ac0ea404b8096 0x27620e809d122e)) (q (w 0x157a035c2cb00d5 0x17f404e4085810a 0x1b842c785bb0c0a 0x27616584e70452) (w 0x23ec054816b00f1 0x22c06c88c511be 0x161c280bf000a 0x1e60ba8161008d)))) (q (q (q (w 0x12045c28f0129 0x1c1c285871152 0xd7427e400589ee 0x32c05380cd00a6) (w 0x14e003849b0f2e 0x17402980090c49 0x1b409181410b0e 0x14c470806c80a7)) (q (w 0x176050850480a7 0x18c312409589ee 0x2d603680a7812a 0x2d405fc07b0f2d) (w 0x1e4397405380a6 0x14e0298734816b 0x14a401884950151 0x65404282710a4e))) (q (q (w 0x15ec08d881d0a9a 0x15940b781730f42 0xf44021815d0ac6 0x49c0af86fb03d2) (w 0x141422a802709ce 0x18fc372886f09ee 0x6a018c12300ce 0x13c018872b02ea)) (q (w 0x115431f80b10cae 0x19c43784f70a0a 0x13e29b801b817a 0x5cc0ca87a10abd) (w 0x20342b1827102de 0x10c29481e902ba 0x15c24a815f07a2 0x101c054872f0c82)))))) (q (q (q (q (q (w 0x141422a802709ce 0x53c03e808f09ee 0x9c402f407d8246 0x149c0b787a10c06) (w 0x1d40ae85630ac2 0x15c06483d10086 0x23c03e84130c82 0x139c00386eb0cb2)) (q (w 0x13dc2828455004e 0x2f400d806710de 0x23c00c80a280bf 0x17c0ba86590c82) (w 0x1154033801b009e 0x10f200cc4f70a0a 0x1841a288e70116 0x2a40698065092a))) (q (q (w 0x55c07c81290192 0x9c3cb84f70032 0xf441664019829e 0x1b5437d804f89e2) (w 0x1b1a030c6570d02 0x13c37f403b8076 0x14dc32c86db0d06 0x1ec06380ad00c2)) (q (w 0x1e5c282814f0032 0x13dc00380590c4a 0xdcc054404f80a6 0x13c39a405386de) (w 0x16002806c809f 0x4cc020809b1211 0xefc06484d309b2 0x102406f84130782)))) (q (q (q (w 0x48c01384f7000e 0x1d0425184468083 0x180c3a8811b0986 0x5cc2b185610f42) (w 0x15404380f502de 0x14ba032c4e907a2 0x7fc2fe80b9019e 0x16342c785630722)) (q (w 0x5d41a9801300f2 0x19437d81270e56 0xf841f382790542 0x1b9432b866f0d02) (w 0x2bc27380070e66 0x2f427b850508aa 0x1e5c0668041013e 0x6540a240658a6e))) (q (q (w 0x154406808701ea 0x81413c84e707a2 0xf4247852e80eb 0x163c2b183910bfa) (w 0xd4c00980790b1a 0x81403a805702ea 0x1cdc375868304f2 0x19433986590e8e)) (q (w 0x115405e8041013e 0x25543cb8505019a 0x2bc27384f7000e 0xfa44a640138c4a) (w 0x272009c013007b 0xf9c13c820d07a2 0x1cac37d84e907c2 0x22fc399866f0daa))))) (q (q (q (q (w 0x19605789490a6e 0x181405d812b0b8d 0xf4402880110b76 0x834278841d00d6) (w 0xf841f38279028e 0x1b6c397868b0dfe 0x19cc32c87370e7e 0x28405688bf00ca)) (q (w 0x1e5c28280c708aa 0x139c27b800712aa 0x1401e8013015e 0x25c0194005809e) (w 0x4a401387950012 0x12a402d80118f2e 0x25c05a401381b6 0x101c20182c50102))) (q (q (w 0x9e40a087950b0e 0x4c33987070e6e 0x2fc09180db000e 0x58c14e80d08027) (w 0x96c07381370067 0x1a0a01ec00704a2 0x148c41484d301aa 0x1cbc2c484950eb2)) (q (w 0x13c40c9802302c6 0x96c09480a90db6 0xfa44aa8797004e 0xf433982950e6e) (w 0x2fc31284f7000e 0x92c02780050026 0x10c40188a2800b 0x1600287b48027)))) (q (q (q (w 0xe2011c123025d 0x107427484a3003a 0x424083804708b2 0x47408f81d90216) (w 0x180c2fe85550a5e 0x16242c7859105a2 0x139c048822500f2 0x1184392401d82ea)) (q (w 0x32c282403988b6 0x14140508062807b 0x1c0f5404389ee 0x5540298418808f) (w 0x4c34186410812 0x1341e8868b059a 0x13c429b87230e0e 0x11c0e280070072))) (q (q (w 0x1422009c0a7012a 0x1f6427b8013018e 0x58a009c7b50496 0xe5c33785dd0aae) (w 0x1b5403082cb029e 0xf4405080c70e56 0x1c0c2828509011e 0x1c32b87330e42)) (q (w 0x1400980a709ee 0x4e39a824b0f6a 0xbe37f8043005d 0x284063803b0de9) (w 0x13dc01785050a12 0x1ed400986f30c9a 0xa401140138496 0xe1431283a31226))))))) (q (q (q (q (q (q (w 0x13dc01e87b50047 0xa63da80070026 0x19ca017c14700e9 0x1c1c047802f00be) (w 0x1c29b87370dd6 0x1692017c7b5017a 0x23c13c814700de 0xe4018866e8073)) (q (w 0x1ccc381808f07a2 0x32c21280bd005e 0x15400384f70a0a 0x1400980290c4a) (w 0x16e43ec87350f6a 0x4c05f87b48027 0x58c00c86728053 0x1a0c41485970f42))) (q (q (w 0x64c3da801302a6 0x4438384f10052 0x251429b874b0e6e 0x1ed400386250a76) (w 0x64337402f8026 0x1d1400887030066 0x1c3998029100e 0xd9c3da80130e8e)) (q (w 0x1ed4009802f0c4a 0x1ed4056849a8023 0x43c39540138022 0x312014c6570e66) (w 0x123c3ef85f504ce 0x5c038819309e2 0x196439b87470e5e 0x14dc014402f841a)))) (q (q (q (w 0x334423802f053a 0x72014c0070482 0x6c337401d84f2 0x1043408143003a) (w 0x1b9400387330cae 0x1cac39a80090e06 0x14dc39086d5024e 0x4c01480bd000a)) (q (w 0x6e12587b50022 0x144a00cc0190f69 0x14bc08e848f020e 0x15ec2fe85550fbe) (w 0x16342c78591052e 0x19cc13c83530096 0x264341813d0032 0x5d429d89550082))) (q (q (w 0x139c04781270e5e 0x117410280090e0e 0x1bac3a387230db6 0x92c00d86590e6e) (w 0x1c0028029017a 0x1600980110f6a 0x4e3da81270021 0x8200cc00700b1)) (q (w 0x1f7c2fa857704e6 0x5c0c9872f091e 0x1c4a2820d0a6e 0x1400980190126) (w 0xd9a00bc7b50022 0x1c84004870302ca 0x5c3a3872b0a72 0x4400280930032))))) (q (q (q (q (w 0x201c06b80130f6a 0x1cdc01586fe800b 0x1643b80048023 0x4e37d80090e05) (w 0x128200bc005022d 0x2a00cc0d70046 0x4c389400b8eb2 0x140d086588027)) (q (w 0x201c00c401b89ee 0x7600681048033 0x6fa010c0190e05 0x140554023800a) (w 0xae00280b28053 0x482017c00500fd 0x140414031800a 0x3e002800e8067))) (q (q (w 0x232016c0050059 0x21dc3a14005800a 0x21dc00b87428073 0x3401dc6570e26) (w 0x13c4005400d8042 0x108c49f400b8326 0x59c00640298052 0x1ccc0038038801b)) (q (w 0xf612587208073 0x1d0a015c02b00b9 0x1d0a020c877024e 0x2a021c877012a) (w 0x2dc2b083bf05d6 0x2940a3860b01ea 0x235c0c980e90cde 0x15427686810812)))) (q (q (q (w 0xf440218193004a 0xf421f80410df6 0xa7400680190e06 0x1c0a005c7470072) (w 0x1c4c3a3801900ee 0x14dc005c6d50016 0x960168796801b 0xb402e84cb0051)) (q (w 0x1d22014c0c3000a 0x1c8a01cc877001a 0xaa01ec24b001a 0xb404a80010052) (w 0x6400280390142 0x49c01c4001801a 0xe4006801a800b 0x43402b85048037))) (q (q (w 0x64c212829b0182 0xa610280070e6e 0x6c014814f0d05 0x2c000803909ee) (w 0x2032014c03d001a 0x51c00286ff07a2 0x81401483090ce6 0x6438387370326)) (q (w 0x4003800d0016 0x600d80e90072 0x52a002c53b0039 0x2c000800d802a) (w 0x40e2800a8003 0x2e00c806c8003 0x425080330f2d 0x84299801c8003)))))) (q (q (q (q (q (w 0x143a385370002 0x1cac000c0010016 0x1d0c0128712800b 0x1143ea400b90ee) (w 0x1b54437863f0326 0x1c399803100ce 0x21dc3a182a10076 0x1a0400587130c4a)) (q (w 0xdf40838072802b 0xb5c2da8003042a 0x8642cf8771006e 0x17ec3038567056a) (w 0x165c2cc859b0112 0xc3c06087d50026 0x141401880cb0daa 0x107438984f70dca))) (q (q (w 0x19bc00080070e66 0x1a04150800b002a 0x13a4312803b000a 0x21dc3a180070e66) (w 0x141401f80ca8007 0x102400384f7004e 0x2c25480010e26 0x189443b87430006)) (q (w 0x1164016850a8007 0x13dc399800308aa 0x21dc3898743000e 0xe29b8035000a) (w 0xc250802d0229 0x160018707100e 0x1425080250039 0x2e0018746800b)))) (q (q (q (w 0x1d22002c8070009 0x19640178877001e 0x32007c003003e 0x189400186ff0012) (w 0x2600187070016 0x32c001822d0a09 0x400280070017 0x362508009061e)) (q (w 0x32c00885150db5 0x40028003000e 0xc3c250800f001a 0x9c01f40098012) (w 0x1bfc312880712aa 0x9ac011400d8006 0x4c41598171095a 0x168402480690432))) (q (q (w 0x1d642bd86070ade 0xcec40385990b36 0x1a340608143111a 0x101c20186830152) (w 0x1bac39f83ed0812 0x1d1c102872f083a 0x1436d819309e2 0x2a007c0010006)) (q (w 0xeac007800d061e 0x5c32c80070e6e 0x1400084a10c4a 0x625080310006) (w 0x2400088070039 0x0 0x0 0x0))))) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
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
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h64 h108 h110 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753180 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1194,Z2406,Z3783⟩,⟨Z459,Z1525,(R u37 (R u21 Z2720 21) 37),(R Z3977 u120 120)⟩,⟨(R Z615 u108 108),Z1800,(R Z3076 u28 28),Z4114⟩,⟨Z927,(R u57 Z2080 57),Z3521,Z927⟩⟩,⟨⟨(R u1 Z44 1),Z1282,(R u121 Z2516 121),Z3864⟩,⟨Z496,(R u32 Z1563 32),Z2823,Z4018⟩,⟨Z698,Z1850,Z3183,(R Z4137 u120 120)⟩,⟨Z982,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3614,Z982⟩⟩,⟨⟨(R u65 Z129 65),Z1341,Z2604,(R Z3917 u127 127)⟩,⟨Z518,(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z4047⟩,⟨Z782,(R u37 Z1911 37),Z3317,(R Z4161 u127 127)⟩,⟨(R u85 Z1060 85),(R Z2219 u108 108),Z3660,(R u85 Z1060 85)⟩⟩,⟨⟨Z182,Z1440,Z2659,Z3945⟩,⟨Z558,Z1754,(R u57 Z2953 57),Z4084⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1997 101),Z3432,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1108 85),Z2336,Z3718,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1230 u96 96) u120 120),Z2415,Z3791⟩,⟨Z472,Z1543,(R u101 (R u85 Z2746 85) 101),Z3986⟩,⟨Z621,Z1813,(R (R (R Z3101 u108 108) u122 122) u128 128),Z4124⟩,⟨Z933,(R u121 Z2100 121),Z3563,Z933⟩⟩,⟨⟨(R u65 Z67 65),(R Z1311 u28 28),Z2563,Z3878⟩,⟨Z501,Z1591,(R u64 Z2861 64),Z4025⟩,⟨(R Z720 u110 110),(R Z1866 u108 108),(R (R (R Z3210 u110 110) u122 122) u128 128),Z4143⟩,⟨Z989,(R (R (R Z2169 u108 108) u110 110) u122 122),Z3619,Z989⟩⟩,⟨⟨Z151,(R Z1365 u28 28),Z2618,Z3923⟩,⟨Z522,Z1724,(R u121 Z2935 121),Z4054⟩,⟨(R u32 Z794 32),(R u101 Z1937 101),Z3322,(R Z4166 u127 127)⟩,⟨(R u85 Z1069 85),Z2225,Z3666,(R u85 Z1069 85)⟩⟩,⟨⟨Z331,(R u21 Z1452 21),Z2675,Z3953⟩,⟨Z565,Z1761,(R u57 Z3010 57),Z4098⟩,⟨(R u85 (R u65 Z873 65) 85),Z2030,Z3439,(R u85 (R u65 Z873 65) 85)⟩,⟨Z1129,Z2348,Z3742,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1245 57),Z2470,Z3817⟩,⟨Z478,(R Z1547 u96 96),Z2770,Z4002⟩,⟨Z657,Z1822,(R u57 Z3111 57),Z4128⟩,⟨Z944,Z2128,Z3569,Z944⟩⟩,⟨⟨(R u65 Z71 65),Z1326,Z2580,Z3896⟩,⟨Z505,(R u64 (R u32 Z1622 32) 64),(R u64 Z2873 64),Z4034⟩,⟨Z747,(R u101 Z1889 101),Z3237,Z4148⟩,⟨(R Z1013 u28 28),Z2192,Z3637,(R Z1013 u28 28)⟩⟩,⟨⟨Z159,Z1390,Z2642,Z3932⟩,⟨Z539,Z1729,(R u121 Z2939 121),Z4058⟩,⟨Z808,(R u37 Z1961 37),Z3331,Z808⟩,⟨(R u21 Z1080 21),Z2238,Z3690,(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z408 1),Z1500,Z2687,Z3959⟩,⟨(R Z589 u28 28),Z1773,(R u57 Z3014 57),Z4104⟩,⟨Z896,Z2048,Z3488,Z896⟩,⟨(R u21 Z1142 21),Z2387,Z3752,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R (R Z2486 u108 108) u128 128),Z3835⟩,⟨Z489,(R u32 Z1558 32),(R Z2802 u120 120),Z4012⟩,⟨Z671,Z1842,(R u121 Z3137 121),(R Z4132 u127 127)⟩,⟨Z956,Z2140,Z3577,Z956⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u122 122),(R Z2589 u122 122),Z3906⟩,⟨Z513,(R u37 (R u1 Z1677 1) 37),(R u57 Z2920 57),Z4041⟩,⟨Z775,(R u101 (R Z1904 u69 69) 101),(R u64 (R u32 Z3274 32) 64),(R Z4154 u120 120)⟩,⟨Z1023,Z2196,Z3652,Z1023⟩⟩,⟨⟨Z163,Z1429,Z2651,(R Z3939 u127 127)⟩,⟨Z554,Z1749,(R u121 Z2944 121),Z4063⟩,⟨Z818,(R u101 Z1986 101),Z3341,Z818⟩,⟨(R u21 Z1086 21),(R u101 Z2317 101),Z3712,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1512 32),(R Z2696 u120 120),Z3965⟩,⟨Z599,Z1785,(R u121 Z3029 121),Z4108⟩,⟨Z903,(R u57 Z2067 57),Z3509,Z903⟩,⟨(R u85 Z1170 85),Z2395,Z3775,(R u85 Z1170 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1199 32),Z2409,Z3784⟩,⟨Z463,Z1532,(R u101 (R u85 Z2736 85) 101),(R Z3980 u127 127)⟩,⟨(R Z616 u108 108),Z1808,Z3087,(R Z4120 u120 120)⟩,⟨Z929,(R u57 Z2083 57),Z3522,Z929⟩⟩,⟨⟨(R u1 Z45 1),Z1288,Z2537,Z3866⟩,⟨Z498,Z1566,Z2824,Z4021⟩,⟨Z700,Z1851,(R (R (R Z3205 u110 110) u122 122) u128 128),(R Z4140 u127 127)⟩,⟨Z983,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3615,Z983⟩⟩,⟨⟨(R u65 Z130 65),(R Z1362 u28 28),Z2607,Z3918⟩,⟨Z519,(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),(R Z4049 u127 127)⟩,⟨(R u32 Z783 32),(R u37 Z1913 37),Z3318,(R Z4162 u120 120)⟩,⟨(R u85 Z1061 85),(R Z2220 u108 108),Z3661,(R u85 Z1061 85)⟩⟩,⟨⟨Z191,(R Z1441 u96 96),Z2660,Z3949⟩,⟨Z559,Z1755,(R u57 Z2954 57),Z4088⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1999 101),Z3433,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1109 85),Z2340,Z3721,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1232 u96 96) u120 120),Z2417,Z3792⟩,⟨Z473,Z1544,Z2753,Z3992⟩,⟨Z622,Z1814,(R (R Z3102 u108 108) u122 122),Z4125⟩,⟨Z936,(R u121 Z2102 121),Z3564,Z936⟩⟩,⟨⟨(R u65 Z68 65),(R Z1312 u28 28),Z2565,Z3881⟩,⟨Z502,Z1596,Z2862,Z4027⟩,⟨(R Z722 u110 110),(R Z1868 u108 108),(R u64 Z3219 64),(R Z4144 u120 120)⟩,⟨Z992,Z2170,Z3620,Z992⟩⟩,⟨⟨Z155,(R Z1366 u28 28),Z2619,Z3924⟩,⟨Z528,Z1726,(R u121 Z2936 121),Z4055⟩,⟨(R u32 Z796 32),(R u101 Z1938 101),Z3325,(R Z4167 u127 127)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2227,Z3668,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u21 Z1455 21),Z2677,Z3954⟩,⟨Z570,Z1765,(R u57 Z3011 57),(R Z4101 u127 127)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2035,Z3456,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1130 21),Z2353,Z3745,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1248 57),(R (R (R Z2482 u108 108) u110 110) u128 128),Z3823⟩,⟨Z479,Z1553,Z2777,Z4008⟩,⟨Z660,Z1828,(R u57 Z3112 57),(R Z4129 u120 120)⟩,⟨Z945,Z2133,Z3570,Z945⟩⟩,⟨⟨Z88,Z1328,Z2583,Z3897⟩,⟨Z506,(R u32 (R Z1627 u28 28) 32),(R u57 Z2914 57),Z4037⟩,⟨Z751,(R u101 Z1891 101),(R u64 (R u32 Z3268 32) 64),(R Z4150 u120 120)⟩,⟨(R Z1014 u28 28),Z2193,Z3639,(R Z1014 u28 28)⟩⟩,⟨⟨Z160,Z1391,Z2644,Z3933⟩,⟨Z543,Z1732,(R u121 Z2940 121),Z4059⟩,⟨Z810,(R u37 Z1969 37),Z3335,Z810⟩,⟨(R u21 Z1081 21),(R u37 Z2278 37),Z3696,(R u21 Z1081 21)⟩⟩,⟨⟨Z429,(R u32 Z1501 32),Z2688,(R Z3960 u127 127)⟩,⟨(R Z590 u28 28),Z1774,(R u57 Z3015 57),Z4105⟩,⟨Z897,Z2052,Z3495,Z897⟩,⟨(R u21 Z1144 21),Z2388,Z3756,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3841⟩,⟨Z491,(R u32 Z1559 32),(R Z2803 u120 120),(R Z4015 u127 127)⟩,⟨Z681,Z1843,(R u121 Z3138 121),Z4133⟩,⟨Z957,Z2141,Z3578,Z957⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u122 122),(R Z2591 u122 122),Z3908⟩,⟨Z515,(R u37 (R u1 Z1678 1) 37),(R u57 Z2921 57),Z4042⟩,⟨Z776,Z1905,(R u64 (R u32 Z3279 32) 64),(R Z4155 u120 120)⟩,⟨Z1030,Z2215,Z3653,Z1030⟩⟩,⟨⟨Z172,Z1430,Z2653,Z3940⟩,⟨Z555,Z1750,(R (R u121 Z2945 121) u122 122),(R Z4064 u127 127)⟩,⟨Z821,(R u101 Z1988 101),Z3351,Z821⟩,⟨(R u85 Z1104 85),(R Z2325 u110 110),Z3713,(R u85 Z1104 85)⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1513 32),(R u37 (R u21 Z2710 21) 37),Z3971⟩,⟨Z603,Z1787,(R u121 Z3039 121),(R Z4110 u120 120)⟩,⟨Z906,(R u57 Z2070 57),Z3512,Z906⟩,⟨(R u32 Z1187 32),Z2399,Z3776,(R u32 Z1187 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u32 Z1200 32),Z2412,Z3786⟩,⟨Z469,Z1533,(R u101 (R u85 Z2742 85) 101),Z3982⟩,⟨(R Z617 u108 108),Z1810,(R (R (R Z3099 u108 108) u122 122) u128 128),Z4121⟩,⟨Z930,(R u121 Z2093 121),Z3524,Z930⟩⟩,⟨⟨(R u65 Z63 65),(R Z1309 u28 28),Z2541,Z3868⟩,⟨Z499,Z1571,Z2851,Z4022⟩,⟨Z709,Z1856,(R (R Z3206 u122 122) u128 128),Z4141⟩,⟨Z985,(R (R Z2167 u108 108) u122 122),Z3616,Z985⟩⟩,⟨⟨Z141,(R Z1363 u28 28),Z2615,Z3919⟩,⟨Z520,Z1712,(R u57 Z2928 57),Z4052⟩,⟨(R u32 Z785 32),(R u101 Z1932 101),Z3319,(R Z4163 u120 120)⟩,⟨(R u85 Z1062 85),(R Z2221 u108 108),Z3663,(R u85 Z1062 85)⟩⟩,⟨⟨Z291,(R Z1443 u96 96),Z2663,Z3951⟩,⟨Z560,Z1758,(R u57 Z2955 57),(R Z4095 u120 120)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3436,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1111 85),Z2346,Z3722,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u57 Z1239 57),(R Z2434 u127 127),Z3810⟩,⟨Z474,Z1545,Z2764,Z3994⟩,⟨Z645,Z1817,(R (R (R Z3104 u108 108) u122 122) u128 128),Z4126⟩,⟨Z941,(R u121 Z2106 121),Z3566,Z941⟩⟩,⟨⟨(R u65 Z69 65),(R Z1314 u28 28),Z2567,Z3885⟩,⟨Z503,(R (R Z1603 u96 96) u127 127),Z2863,(R Z4030 u120 120)⟩,⟨(R Z723 u110 110),(R Z1869 u108 108),Z3227,Z4146⟩,⟨Z995,Z2188,Z3632,Z995⟩⟩,⟨⟨Z156,Z1367,Z2630,Z3928⟩,⟨Z531,Z1727,(R u121 Z2937 121),Z4056⟩,⟨Z804,(R u101 Z1941 101),Z3327,Z804⟩,⟨Z1076,Z2232,Z3670,Z1076⟩⟩,⟨⟨Z399,(R u85 Z1475 85),Z2681,Z3955⟩,⟨(R Z586 u28 28),Z1770,(R u57 Z3012 57),(R Z4102 u127 127)⟩,⟨Z883,Z2042,Z3460,Z883⟩,⟨(R u21 Z1131 21),Z2382,Z3746,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1251 57),(R (R Z2483 u108 108) u110 110),Z3830⟩,⟨Z480,(R u32 Z1554 32),Z2796,(R Z4009 u120 120)⟩,⟨(R Z665 u69 69),Z1834,(R u57 Z3117 57),Z4130⟩,⟨Z946,Z2138,Z3572,Z946⟩⟩,⟨⟨(R u1 Z90 1),Z1331,Z2586,Z3902⟩,⟨Z507,(R u37 (R u1 Z1666 1) 37),(R u57 Z2917 57),Z4038⟩,⟨Z772,(R u101 Z1895 101),(R u64 (R u32 Z3271 32) 64),Z4152⟩,⟨(R Z1015 u28 28),Z2194,Z3644,(R Z1015 u28 28)⟩⟩,⟨⟨Z161,Z1393,Z2647,Z3934⟩,⟨Z545,Z1734,(R u121 Z2941 121),(R Z4061 u120 120)⟩,⟨Z812,(R u37 Z1970 37),Z3337,Z812⟩,⟨(R u21 Z1083 21),(R u37 Z2287 37),Z3707,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z434 65),(R u32 Z1503 32),Z2689,Z3963⟩,⟨(R Z591 u28 28),Z1775,(R u121 Z3027 121),Z4106⟩,⟨Z898,Z2055,Z3505,Z898⟩,⟨(R u85 Z1166 85),Z2389,Z3763,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1274 121),(R u57 Z2490 57),Z3854⟩,⟨Z492,(R u32 Z1560 32),Z2812,(R Z4016 u127 127)⟩,⟨Z694,Z1844,Z3158,Z4134⟩,⟨Z979,Z2143,Z3579,Z979⟩⟩,⟨⟨(R u1 Z104 1),(R Z1339 u122 122),(R Z2592 u122 122),Z3912⟩,⟨Z516,(R u101 (R u65 Z1692 65) 101),(R u57 Z2922 57),Z4043⟩,⟨Z777,(R u37 Z1907 37),(R u64 (R u32 Z3282 32) 64),Z4159⟩,⟨Z1038,(R Z2217 u108 108),Z3656,Z1038⟩⟩,⟨⟨Z176,Z1435,Z2654,Z3943⟩,⟨Z556,Z1752,(R u57 Z2949 57),Z4080⟩,⟨(R Z824 u96 96),(R u101 Z1995 101),Z3403,(R Z824 u96 96)⟩,⟨(R u85 Z1106 85),Z2330,Z3715,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 Z1514 32),(R u37 (R u21 Z2716 21) 37),Z3972⟩,⟨(R Z613 u108 108),Z1791,(R u121 Z3040 121),Z4112⟩,⟨Z923,(R u57 Z2074 57),Z3515,Z923⟩,⟨Z1188,Z2400,Z3780,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1201,Z2413,Z3789⟩,⟨Z471,Z1536,(R u101 (R u85 Z2745 85) 101),Z3984⟩,⟨Z619,Z1811,(R (R Z3100 u122 122) u128 128),(R Z4123 u127 127)⟩,⟨Z932,(R u121 Z2096 121),Z3525,Z932⟩⟩,⟨⟨(R u65 Z64 65),(R Z1310 u28 28),Z2562,Z3875⟩,⟨Z500,Z1572,(R (R Z2856 u120 120) u127 127),Z4024⟩,⟨(R Z719 u110 110),Z1860,(R (R (R Z3207 u110 110) u122 122) u128 128),Z4142⟩,⟨Z988,(R (R Z2168 u110 110) u122 122),Z3618,Z988⟩⟩,⟨⟨Z149,(R Z1364 u28 28),Z2616,Z3922⟩,⟨Z521,Z1723,(R u57 Z2929 57),Z4053⟩,⟨(R u32 Z789 32),(R u101 Z1934 101),Z3321,(R (R Z4164 u120 120) u127 127)⟩,⟨(R u85 Z1066 85),Z2224,Z3665,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1449 21),Z2666,Z3952⟩,⟨Z564,Z1760,(R u57 Z2956 57),(R Z4096 u120 120)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2024,Z3437,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1112 85),Z2347,Z3724,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1242 57),Z2435,Z3813⟩,⟨Z475,Z1546,Z2766,Z3998⟩,⟨Z648,Z1818,Z3105,Z4127⟩,⟨Z943,Z2117,Z3568,Z943⟩⟩,⟨⟨(R u65 Z70 65),Z1325,Z2579,Z3895⟩,⟨Z504,(R u32 Z1609 32),(R u64 Z2867 64),(R Z4033 u127 127)⟩,⟨Z724,(R u37 (R Z1888 u5 5) 37),Z3231,(R Z4147 u127 127)⟩,⟨(R Z1011 u28 28),Z2191,Z3635,(R Z1011 u28 28)⟩⟩,⟨⟨Z158,Z1389,Z2641,Z3930⟩,⟨Z532,Z1728,(R u121 Z2938 121),Z4057⟩,⟨Z807,(R u37 Z1959 37),Z3328,Z807⟩,⟨(R u21 Z1078 21),Z2237,Z3689,(R u21 Z1078 21)⟩⟩,⟨⟨Z402,(R u85 Z1481 85),Z2682,(R Z3957 u120 120)⟩,⟨(R Z588 u28 28),Z1771,(R u57 Z3013 57),Z4103⟩,⟨Z894,Z2046,Z3465,Z894⟩,⟨(R u21 Z1133 21),Z2383,Z3749,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),(R (R (R Z2484 u108 108) u110 110) u128 128),Z3833⟩,⟨Z488,(R u32 Z1556 32),Z2797,(R Z4010 u120 120)⟩,⟨(R Z670 u69 69),Z1839,(R u57 Z3124 57),Z4131⟩,⟨Z954,Z2139,Z3574,Z954⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u122 122),(R Z2588 u122 122),Z3904⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u57 Z2918 57),Z4040⟩,⟨Z773,(R u101 Z1898 101),(R u64 (R u32 Z3273 32) 64),(R Z4153 u127 127)⟩,⟨Z1017,Z2195,Z3651,Z1017⟩⟩,⟨⟨Z162,Z1424,Z2650,(R Z3936 u120 120)⟩,⟨Z547,Z1735,(R u121 Z2942 121),Z4062⟩,⟨Z816,(R u101 Z1985 101),Z3339,Z816⟩,⟨(R u21 Z1085 21),(R u101 Z2316 101),Z3708,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1511 32),Z2693,Z3964⟩,⟨Z597,Z1782,(R u121 Z3028 121),Z4107⟩,⟨Z899,(R Z2060 u120 120),Z3508,Z899⟩,⟨(R u85 Z1168 85),Z2394,Z3774,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1277 121),Z2511,Z3861⟩,⟨Z495,(R u32 Z1561 32),Z2813,Z4017⟩,⟨Z697,Z1845,(R u64 Z3172 64),Z4135⟩,⟨Z980,Z2152,Z3602,Z980⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),Z2594,(R Z3914 u120 120)⟩,⟨Z517,(R u101 (R u65 Z1698 65) 101),(R u57 Z2923 57),(R Z4046 u120 120)⟩,⟨(R u32 Z780 32),(R u37 Z1910 37),(R u64 (R u32 Z3284 32) 64),(R Z4160 u127 127)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2218 u108 108),Z3658,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z178,Z1436,Z2657,Z3944⟩,⟨Z557,Z1753,(R u57 Z2951 57),Z4083⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1996 101),Z3412,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1107 85),Z2335,Z3716,(R u85 Z1107 85)⟩⟩,⟨⟨Z455,Z1517,(R u37 (R u21 Z2719 21) 37),Z3973⟩,⟨(R Z614 u108 108),Z1796,(R u121 Z3041 121),(R Z4113 u127 127)⟩,⟨Z924,(R u57 Z2076 57),Z3517,Z924⟩,⟨(R u32 Z1193 32),Z2401,Z3782,(R u32 Z1193 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
